import OMAReductions.R_oeis_a325480_R1_H3_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235 (certificate checker and soundness lemmas)
-- The certificates below cover all width-28 and width-30 seeds.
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

theorem r28 : ownerRemainder 28 = 23 :: [11,13,5,7,17,19] := by decide

set_option maxHeartbeats 0 in
abbrev top28_0 : Free.Cover 28 (Cert.seedSt 28 0) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,0),(2,27)] 0 0 55 0x100000000000003ffdffe112f00000000000004002000000000000000001ffdffe122f200000000000006fff7fe012f11000000000000077ff7fe110f0000000000000000a0200000000000000073f17de121f1100000000000007dffefe012f11100000000000007f7fdfe114f10000000000000002005010000000000000795fcae022f1200000000000007fdffee012f100000000000000080044100000000000007f77fba022f1200000000000003ffdffe012f100000000000002108420000000000000005ef73de123f111100000000000007efff7e012f1100000000000006ffffde015f111111111100000000000007effff4014f00000000000003f29f94012f100000000000007ff7ffa012f1211100000000000005eefbbc015f = true := by decide +kernel
  have h2 : Free.Cover 28 ([(3,0),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover (Cheap.HC.of h1) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,0),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h2
  exact h2

theorem seed28_0 : checkOwnerSeed 28 0 = true :=
  Free.cover_seed r28 (by decide) top28_0

set_option maxHeartbeats 0 in
abbrev top28_1 : Free.Cover 28 (Cert.seedSt 28 1) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,1),(2,27)] 0 0 55 0x200000000000007fefff4012f200000000000003ffdffc012f110000000000000614c0c0200000000000001ea193c025f1100000000000005ffffbc114f000000000000008010000000000000000153feffd221f111200000000000005fffdfd014f100000000000005bf2df9012f200000000000016fff7fd012f10000000000000018008800000000000001767ef75121f1100000000000017dffefd012f111300000000000015f7effd012f11111300000000000017f3ffdd012f10000000000000083081020000000000000064f50c025f1200000000000017fdffed012f200000000000017fefff5012f2200000000000017bf7efd014f112000000000000177feffd011f1100000000000001010008200000000000016def6f5022f200000000000017dffbfd011f11300000000000007fffddd114f00000000000017bbfddd012f1100000000000017efff7d012f1200000000000016ffffdd015f00000000000017ffffed010f200000000000017fe7ff5112f00000000000002d110502000000000000152e6fa5025f200000000000015fffff9010f100000000000000101000200000000000007e7effc025f = true := by decide +kernel
  have h2 : Free.Cover 28 ([(3,1),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover (Cheap.HC.of h1) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,1),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h2
  exact h2

theorem seed28_1 : checkOwnerSeed 28 1 = true :=
  Free.cover_seed r28 (by decide) top28_1

set_option maxHeartbeats 0 in
abbrev top28_2 : Free.Cover 28 (Cert.seedSt 28 2) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,2),(2,27)] 0 0 55 0x3000000000000014a4a10000000000000016b5b5a8222f100000000000027ff7ffa012f00000000000000002001200000000000033ffdffa022f100000000000035ffeffb012f200000000000036fff7fb012f11000000000000377febfb012f200000000000037bffdfb012f100000000000037dffefb012f00000000000000080080200000000000037e7ff7b022f100000000000037f7ffbb012f22200000000000035fbf7eb014f200000000000037fdffeb012f2200000000000017fefff3012f200000000000027ff7ffb012f200000000000037ffbff9012f2400000000000037efdfbb014f200000000000035ffeffb012f341100000000000034dff7f9012f100000000000037dffbfb011f300000000000037effdfb011f200000000000037dffefb012f200000000000037efff7b012f100000000000037f7ffbb012f100000000000037fbffdb012f100000000000037fdffeb012f111000000000000010a4400200000000000036759bf1024f100000000000017ffbff9012f00000000000004002000200000000000003ffdffa022f = true := by decide +kernel
  have h2 : Free.Cover 28 ([(3,2),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover (Cheap.HC.of h1) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,2),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h2
  exact h2

theorem seed28_2 : checkOwnerSeed 28 2 = true :=
  Free.cover_seed r28 (by decide) top28_2

set_option maxHeartbeats 0 in
abbrev top28_3 : Free.Cover 28 (Cert.seedSt 28 3) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,3),(2,27)] 0 0 30 0x11100000000000057fbbbf4015f1111100000000000027ff7ff2012f00000000000047dff9f2015f12100000000000073dfff73015f100000000000075ffbff7011f11000000000000100002102000000000000677efde7025f100000000000077bffdf7012f200000000000077dffff3015f200000000000077effff5015f20000000000000081001020000000000007776ffe6025f200000000000077fbffd7012f100000000000077f9fff7015f100000000000077fe7ff7015f2200000000000000040020200000000000067fb7fd3022f111100000000000075ffb7f7011f211100000000000076fff7d7014f00000000000004002001200000000000070fbc7d6022f1100000000000077bffdf7012f100000000000077fbfef7015f100000000000024000400200000000000053fffa77025f11200000000000025000480200000000000052effb55025f1000000000000777fffe7015f1111100000000000032dfff53015f2100000000000017efeff5015f1300000000000007bff7f6011f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,3),(2,27)] 0 30 55 0x100000000000037dffbf0011f111100000000000037c5fef0215f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,3),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,3),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_3 : checkOwnerSeed 28 3 = true :=
  Free.cover_seed r28 (by decide) top28_3

set_option maxHeartbeats 0 in
abbrev top28_4 : Free.Cover 28 (Cert.seedSt 28 4) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,4),(2,27)] 0 0 28 0x12000000000000f3ffdfee012f000000000000000010082000000000000f5ffefe7022f1000000000000f6fff7ef012f1000000000000f77ffbef012f1000000000000000002082000000000000f7bbfde7022f2000000000000f7dffeef012f12000000000000f7efdfaf014f000000000000060410202000000000000f1f3efcf024f00000000000080000020200000000000077fbffcf022f2000000000000b7fdffef012f11000000000000f3fefdef015f000000000000204001022000000000000d7bf7eed024f12000000000000f7ffbbed012f2000000000000b7ffdfef015f2000000000000f5ffefef012f1300000000000016fff7ed112f000000000000022600212000000000000f599f7cc024f000000000000f7fffbef015f2000000000000f7bffdef012f12000000000000f7dffeed012f1000000000000f7efff6f012f1000000000000f7f7ffaf012f21100000000000077fbefcf012f100000000000020010080200000000000057faff67022f000000000000018142002000000000000367ebdeb024f00000000000000084000100000000000017f7bfed022f11111000000000000075fbe6e014f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,4),(2,27)] 0 28 55 0x111000000000000400120400000000000000376edda0224f1000000000000b7fdffe8012f000000000000000100082000000000000d7feffe4022f111000000000000e77ff7ae015f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,4),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,4),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_4 : checkOwnerSeed 28 4 = true :=
  Free.cover_seed r28 (by decide) top28_4

set_option maxHeartbeats 0 in
abbrev top28_5 : Free.Cover 28 (Cert.seedSt 28 5) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hClass 28 [23,11,13,5,7,17,19] 1 [(3,5),(2,27)] 1 4378874184 0x1050051480 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,5),(2,27)] 4378874184 0 31 0x1000000000001a7ffffd8110f3000000000001d7dfffd8014f32000000000001d7feefdc113f3300000000000042000000200000000000195ce7bdc122f000000000001e7ffffde110f1000000000001e5ffffdf110f1000000000001f73fffdf114f2000000000001f6bfffdf115f2000000000001f6dfffdf115f1000000000000f7efbfc0311f21112000000000000b1015880000000000000006ae0757124f22333000000000001f7f7ff5e114f3000000000000000084002000000000000b5e77b5e122f000000000000421084010000000000001b5eb7bde122f1000000000001f7bdffdf114f22200000000000080004040200000000000021080a10100000000000152d6b58d032f3000000000001e7ff7fdf110f3000000000001f7bfdfdf213f11000000000001f7bfdddf213f00000000000050028014000000000000127b95dcb121f1000000000001f7bff7df114f2000000000000811408800000000000001766bf35f121f1000000000001f7bffddf114f1000000000001f7bfff5f114f333000000000000023000012000000000000b5cf7bce122f100000000000027ffffdb110f200000000000016ffffdd115f3200000000000006ffdfde214f1000000000000009080002000000000000056f5bde122f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,5),(2,27)] 4378874184 31 55 0x3113100000000000177fbf7d0111f00000000000041000400200000000000134ee73d0122f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,5),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h2).app (Cheap.HC.of h3)) (Cheap.CC.of h1)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_5 : checkOwnerSeed 28 5 = true :=
  Free.cover_seed r28 (by decide) top28_5

set_option maxHeartbeats 0 in
abbrev top28_6 : Free.Cover 28 (Cert.seedSt 28 6) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,6),(2,27)] 0 0 30 0x1111100000000000007acca0c3000000000000d05335a0020f000000000002d77fdaac015f1000000000003e7fdffbe011f2000000000003f3ffff3f015f000000000000401084211000000000003b5ef7b9e023f5000000000001f6ffff8f310f000000000003f6ffff9f015f2000000000003f57fffbf115f000000000002001002801000000000001f7affd3f022f112000000000003f5f7ffbf115f2000000000003d7fbffbf110f22000000000003b7fdffaf012f1112000000000002f7ffdfbf015f12111000000000001008220102000000000002b759d7ab025f2000000000003d7fffbbf015f000000000000014008001000000000003f6bff5bf022f11000000000003b77fff3f110f11000000000003d7fffb3f014f200000000000211708b041000000000001e60f3039022f211100000000000001400a00100000000000176bbb59d022f000000000000f7ffffaf010f100000000000057ffffb4210f11113000000000000008004000000000000000040c2021200000000000013709b84132f200000000000035ffffbb115f22000000000000077fffbe010f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,6),(2,27)] 0 30 55 0x1114000000000001e7fefc80215f000000000000004210801000000000002f7bdef20023f200000000000357ffffb0110f000000000000010208102000000000003b6fdf7a8022f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,6),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,6),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_6 : checkOwnerSeed 28 6 = true :=
  Free.cover_seed r28 (by decide) top28_6

set_option maxHeartbeats 0 in
abbrev top28_7 : Free.Cover 28 (Cert.seedSt 28 7) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,7),(2,27)] 0 0 26 0x1000000000007f5ffef7f012f1000000000000008000402000000000007f67ffb3f025f2000000000007f77ffb7f012f2000000000007f7bfff5f015f000000000000100040012000000000007e7dfbf7e024f2000000000005f7efff7f012f13000000000002040010202000000000005f377ef5b024f2000000000007f7fbff7d015f32000000000007e7fdff3f011f1000000000007f7feff5f011f2000000000006f7ff7f7f015f2000000000007f7ffbf7d012f12000000000007f3ffdf7e012f2000000000007d7ffef7f015f000000000002410000002000000000005b6fff77f022f2000000000007f77ffb7f012f11000000000000508100042000000000007a73ef97b024f1000000000004002200002000000000003f7d5fe7f022f11000000000003f77ffb3f015f00000000000080040000200000000000177fbff5f022f1000000000000000400022000000000000f7dbff6d025f3000000000000208102202000000000000577efd55022f00000000000010008000100000000000027ff7f7b022f100000000000017ffbf7d012f1100000000000007fdfb7e015f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,7),(2,27)] 0 26 55 0x1000000000000800444000000000000003777bbb00222f1000000000005f7ffbf40212f000000000000000800402000000000006f7f7ff20022f00000000000002060020100000000000775f9ff50022f000000000000000200102000000000007b7fdff68022f1000000000000004281042000000000007d7b57e78024f100000000000067fff776114f000000000000000080042000000000007e7ff7f72022f000000000004103060410000000000003e3cf9f3e224f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,7),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,7),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_7 : checkOwnerSeed 28 7 = true :=
  Free.cover_seed r28 (by decide) top28_7

set_option maxHeartbeats 0 in
abbrev top28_8 : Free.Cover 28 (Cert.seedSt 28 8) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,8),(2,27)] 0 0 28 0x80210842100000000000f73def6bd023f2100000000000bf5dffeff112f141300000000000c006006002000000000003771bf8df022f22000000000007f7bffcff012f11100000000000010000201200000000000fe7f5fcfe025f00000000000020000080100000000000fd7fbfe7f021f1111100000000000400800010200000000000bf67b7ecf025f3000000000000108420001000000000000677b9ef7222f00000000000ff5ffbef7011f00000000000ff7ffdeff115f200000000000ff5ffeeff012f33500000000000f777ff6ff210f1200000000000ef7ffd6ff014f300000000000de77bd6f7113f1115000000000006f7fffc7f110f00000000000001000020200000000000fe2fffc5f025f1112000000000007b7f7fe7f110f122000000000002002040042000000000005f2c7be58025f11000000000003f7efdebf014f000000000000204080020000000000001d7bf7edd124f3000000000000f7dffeef112f00000000000077fffef7115f00000000000000421080100000000000037bdee7b023f1200000000000017bf7efd114f00000000000002108420100000000000005ef7ade023f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,8),(2,27)] 0 28 55 0x111000000000007d6fffa00215f100000000000001000800200000000000bf6dff680022f1200000000000df7dfbec0015f1300000000000ef7dffae0011f100000000000f77fff6f0110f00000000000a005402a0200000000000576abf450022f00000000000fb7fffef8115f00000000000000010008100000000000fd7fefef4022f1300000000000200100080100000000000de7ef7e7a022f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,8),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,8),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_8 : checkOwnerSeed 28 8 = true :=
  Free.cover_seed r28 (by decide) top28_8

set_option maxHeartbeats 0 in
abbrev top28_9 : Free.Cover 28 (Cert.seedSt 28 9) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hClass 28 [23,11,13,5,7,17,19] 1 [(3,9),(2,27)] 1 70061986952 0x10500514880 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,9),(2,27)] 70061986952 0 25 0x333300000000000000006000200000000001bd6f79def122f22333300000000001bd677bdef112f23333300000000001bd6b7bdef112f300000000001ff3dffdff114f1300000000001fb7effdf0114f00000000000200000080000000000001df3effd7f121f300000000001ff76ffdf7114f300000000001ff5efedff011f200000000001ff7eff5f7114f5000000000005f7effd7f111f000000000000f7effdef010f200000000001f336fe56d015f400000000001ef7f7fdff110f4300000000000f77fdfdf0114f333200000000000020200010200000000001b56d5bdaf122f300000000001ff3ff7dff114f34322500000000000ff3ffbcff213f3000000000019d6f7bcef112f300000000001ff3ffddff114f300000000001ff3fff5ff114f100000000000ef7fffcff110f1000000000002f7fffdbf110f331000000000000200000102000000000001d6f7bdcf122f33313000000000000408100040000000000000b77ef9eb222f000000000000d6f739ef112f300000000000037bffdfb111f300000000000007fffdfd115f2 = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,9),(2,27)] 70061986952 25 55 0x5000000000007f7bffc00211f33341000000000017f3fff500213f000000000000040840002000000000003d2f5b500122f300000000001af7fffd80110f500000000000df7fff800313f313500000000001df7fff1c0313f000000000004002040002000000000009d6d7b5c0122f00000000001ef7fffde0110f22100000000001f37ffbdf0114f100000000001f57fffcf0110f11300000000000f77f7fdf0014f11200000000001f67ff7df0011f2100000000001f77ffb5f0114f100000000001f77fff8f0110f00000000000f77fffcf0010f00000000000077fffde0010f00000000000001000020200000000000b165160c0025f300000000001ed7fffdfc110f200000000001fe3fffdff115f233300000000001fb57efdfb113f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,9),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h2).app (Cheap.HC.of h3)) (Cheap.CC.of h1)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_9 : checkOwnerSeed 28 9 = true :=
  Free.cover_seed r28 (by decide) top28_9

set_option maxHeartbeats 0 in
abbrev top28_10 : Free.Cover 28 (Cert.seedSt 28 10) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,10),(2,27)] 0 0 21 0x143000000000037f7f7bb00312f11300000000003f77f7bbf0312f1100000000000421004210000000000003bd4f7b9ef123f111111100000000000421004210200000000003bd6f7b1ef123f111140000000000001777fbfd212f100000000002225c440b8215f100000000000040000010100000000003fb7fdfbef022f1200000000002004000000100000000001ff3ff7bef021f400000000003df7ffbbff015f400000000003ef7ffdbff015f11200000000003ff5f7ebff112f4000000000000177febfd111f200000000003f77e7ebfc015f333200000000003ff7eff2ff314f200000000003ff7ff72ff314f33000000000037b5ef73de113f00000000000a025010801000000000015f5afe97f022f00000000000210842008100000000000de77bdaf7023f1000000000003d7fffb00214f1000000000006f7ffbb60311f000000000000100040012000000000007e7dfbb7e023f1400000000000073fffb77114f000000000002f7dbfb77111f3000000000003f77ffbbf112f2000000000000210842001000000000000d6f7b9ef023f3000000000000777ffbf7112f00000000000001020008000000000000036fdfbf3124f3000000000000177ffbfd112f3000000000000077ffbfe112f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,10),(2,27)] 0 21 55 0x100000000001ff7fef800211f1000000000037d7fffb00214f1400000000000040020000100000000000102081000000000000003695f4ab00232f00000000001000800000000000000002bf77ffb80122f00000000000010842100100000000003de77bdac0023f000000000008122448802000000000036e5dbb360024f400000000003f57fffbf0115f4200000000003fb7f7f3f8015f00000000000401084210100000000003bd6f7b9ec023f300000000003fe7fffbde010f121000000000008401080213000000000017b5ef79de123f12100000000003fe5eff8bd015f00000000000010000220200000000003fe6fff9df025f200000000002ff77ffbff112f1300000000003ef7dffbff011f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,10),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,10),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_10 : checkOwnerSeed 28 10 = true :=
  Free.cover_seed r28 (by decide) top28_10

set_option maxHeartbeats 0 in
abbrev top28_11 : Free.Cover 28 (Cert.seedSt 28 11) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,11),(2,27)] 0 0 20 0x100000040200000000007ef7f7f7bf022f2200000000007f77fbf7df012f00000000004081000408200000000003f76fdf3f7024f00000000002040800204200000000005fb77ef5fb024f1000000000030244001022000000000047d3bf76fd024f4200000000007df7ffb7fd012f411200000000007bd7efd7bf014f100000000000204080020200000000007df3e7e7df024f00000000001000800040200000000002ff77ff3bf022f000000000008004200002000000000017f7bdf5ff022f000000000006002000002000000000009f7dff6ff022f000000000002001100002000000000005f7eef77f022f000000000001000800082000000000002f7f7f7b7022f24100000000000157fbf7df012f111000000000000000040022000000000000f5ebb7ed024f111111100000000000076f571f3014f00000000000010008000200000000000027ff77fb022f1100000000000017ffb77d012f00000000000004002000200000000000003ffd7fe022f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,11),(2,27)] 0 20 55 0x100000000003ff7fef000211f400000000005ff7ffb400212f400000000006ff7fff200215f000000000000124002002000000000077e5bff500022f11400000000007bf3efd780014f00000000002100421080000000000005cf7bde740223f400000000007ef7fff3e0215f100000000000000040020200000000007f77ebf7d0022f000000000028008102002000000000057b77ef5f8024f411111100000000000202011100200000000007c81fe44fc025f11100000000005fe7eff7f6015f100000000004200081020200000000003df3f7e7de024f00000000004000001000200000000003ff5ffe7ff022f00000000002000010000200000000005ff6fef7ff022f00000000001000000400200000000006ff77ff3ff022f211000000000077f7bfd5ff012f1000000000008100040812000000000077e7cfb77e024f111100000000007bf7efd79f014f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,11),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,11),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_11 : checkOwnerSeed 28 11 = true :=
  Free.cover_seed r28 (by decide) top28_11

set_option maxHeartbeats 0 in
abbrev top28_12 : Free.Cover 28 (Cert.seedSt 28 12) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,12),(2,27)] 0 0 25 0x20000000000fff6ffefdf015f20000000000f7f77fefff110f220000000000f7f7bfedff012f0000000000210042008400000000000def79def7b123f2200000000007ff7efeffd015f41120000000000080001000020000000000b7f3f6ef7e025f100000000008044002011100000000007fb3fdcfee022f400000000008000002011100000000007ff3fecfee022f000000000002001000001000000000005f7eeef7f022f0000000000f7f3feef7f015f20000000000ff77ff6fff115f20000000000fff7ffaffd012f0000000000050000800020000000000faf7ff4fff025f41111112222000000000010024200480000000000067e48ce491225f200000000003fd7ffebff015f200000000001ff5ffedff112f00000000000481084250300000000000b56f7acac023f12200000000000fd7bf6efd014f2000000000004000180002000000000003f3fe6f7f025f2000000000001004200840000000000000f7bdef5b123f2200000000000002200040200000000000035dfefbb025f2300000000000005ffeffe112f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,12),(2,27)] 0 25 55 0x14400000000007bf7efc000214f10000000000bff5ffe800012f40000000000d7f7ffec00110f100000000000000a2000020000000000eff35dee00025f0000000000f7f7ffef00110f1110000000000fbd7ff6b80015f150000000000f5f3ffee00314f110000000000fdf3bfef40014f15100000000001df3ffec40314f0000000000100090048020000000000e5f72fe940022f40000000000fe77ffefe0115f111130000000000080481009020000000000f7623eed40025f4111130000000000fbb7ff6ff8014f1300000000006803420a102000000000086a43561a8022f00000000008401084210100000000007bd6f7adec023f20000000000410008200020000000000bee7f7cdfe025f20000000000ff73ffefff115f20000000000fff5ffefbf015f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,12),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,12),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_12 : checkOwnerSeed 28 12 = true :=
  Free.cover_seed r28 (by decide) top28_12

set_option maxHeartbeats 0 in
abbrev top28_13 : Free.Cover 28 (Cert.seedSt 28 13) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,13),(2,27)] 0 0 22 0x40040010020000000001fbf79fdeff022f230000000001fdf7efdf7f012f0000000000010000004010000000001fef7f7dfbf022f30000000000008000002020000000001ff37fbdfdf022f0000000000004001001010000000001ffb7fcdfef022f0000000000002010000820000000001ffd7eedff7022f0000000000102040013a20000000001efd7bf5ec5024f430000000000fff7ff9ffd012f411110000000000fdf1f7cfdf014f00000000002101080208200000000005ef6f7d5f7022f00000000000091031008200000000003f66fccbf7024f00000000000c6318c431200000000001394e719ce023f000000000008220410022000000000007d5fbcefd025f1000000000002001004101000000000005f7ef5b6f022f000000000001000800012000000000002f7f7dfbe022f00000000000080040000100000000000177fbdfdf022f000000000000409600001000000000000b769dfef022f100000000000030018000100000000000047fe5bf7022f000000000000025294a1100000000000035ad4b5a023f300000000000017ff9ffd012f3300000000000003f7dffe012f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,13),(2,27)] 0 22 55 0x40000000000fff7ff8000212f3100000000013ff7fed000211f0000000000040010000000000000001bbf7efd800224f40000000001dff7ffd800215f00000000004294a5080020000000001ad635ad600023f10000000001f7f7ffdb00215f10000000001fbf7efdf80214f40000000001fdf7ffdbc0215f30000000000000048004020000000001fef3b7dfa0022f20000000001ff77ffdbf0215f0000000000200081020020000000001dfb77eddf8024f0000000000001001000820000000001ffc7fedff4022f0000000000000000810420000000001ffe7ff5efa022f400000000012200081020200000000005df3f7cfdf024f220000000001bff5ffcfff012f0000000000200000080020000000001dff6ffd7ff022f0000000000204001020420000000001dfb77eddfb024f10000000000302000810220000000001cf57bf5efd024f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,13),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,13),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_13 : checkOwnerSeed 28 13 = true :=
  Free.cover_seed r28 (by decide) top28_13

set_option maxHeartbeats 0 in
abbrev top28_14 : Free.Cover 28 (Cert.seedSt 28 14) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,14),(2,27)] 0 0 29 0x2230000000001ffe7ff3ffa012f0000000000000100080010000000003dff2ffb400022f20000000002fdf3ffbfc0312f220000000003ff73fbbfdf012f120000000003ddf3fbbe7f015f221130000000000002001000810000000003bf55faafd7022f30000000003fff6ffbffd010f220000000000004002001020000000000048024012010000000003eb3759bacf032f140000000003dff7dfbfff110f0000000000020000008010000000003fdf7efbf7f022f400000000000fb7f7beff011f0000000000410000200120000000003bef7f79efe025f00000000008421080210000000000037bd6f3bdef123f20000000002fff7fdbfff010f40000000003f7f7febfff015f40000000003dff7ff3fff110f40000000001dff7ff9fff110f210000000000100080040010000000000aff57fabff022f200000000007ff7ffb7fd112f200000000003fd7ffbbff015f41100000000001f77fbadf0014f2141000000000001e7fbbddf114f00000000001777bbbddf012f00000000000ff7ffbeff015f21222211000000000000377ebdfb014f00000000000001080210000000000000016f7bded123f300000000000007ffbffc112f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,14),(2,27)] 0 29 55 0x40000000001dff7ff8000110f40000000002fff7fda000010f100000000037df7ffb000115f40000000003bff7f7b800015f0000000000048124080020000000003db76dbb400022f0000000000210042100000000000003cef7bdae00223f21111000000000377e7efbc00215f20000000003fbf7ffb780010f0000000000401084210010000000003bde77b9ec0023f30000000003fef7ffbde0010f230000000002ef77ffbe00311f50000000003df75ffbff0210f100000000036f74ffbff0111f40000000003dfb7ffbff8110f220000000003fdd7ffbfc0214f40000000003ffd5ffbbfc114f330000000003e9d5ffbfe4111f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,14),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,14),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_14 : checkOwnerSeed 28 14 = true :=
  Free.cover_seed r28 (by decide) top28_14

set_option maxHeartbeats 0 in
abbrev top28_15 : Free.Cover 28 (Cert.seedSt 28 15) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hClass 28 [23,11,13,5,7,17,19] 1 [(3,15),(2,27)] 1 79195932936 0x12707209080 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,15),(2,27)] 79195932936 0 31 0x2222224340000000007fff3bf7dff113f40000000007fff3df7fef310f40000000007fff3ef7ff7110f40000000007fff3f77ff7110f30000000007f7f3fe7fff014f20000000003fff3ff3ff7110f40000000000fff3ff6dff113f00000000003ff3ff7bff313f300000000001bf3ff7dff214f300000000000bf3ff7eff214f33000000000010500408282000000000441a18220d2122f2230000000007fbf5f77fff214f330000000003001000400600000000004bee5f72fb9121f40000000007bff6ff7fff110f30000000007fef77f7de0010f0000000007fef77f7fff114f30000000007fef7f77fff114f40000000007bff7fb7fff110f50000000007bff7f67800014f0000000007bff7fe7fff110f30000000003bff7ff3fff110f40000000001bff7ff5fff110f40000000000bff7ff6fff110f00000000003fe7ff7bfe113f300000000003fe7ff7bfb111f233000000000007e7ff7f7b111f21000000000001c7ff7fdc110f133000000000001d7bf7edd113f3333000000000000400000202000000000000b5ef7bce122f21300000000000017bf7efd113f300000000000007ff7ffa111f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,15),(2,27)] 79195932936 31 55 0x10000000003fef7ff0000114f0000000001084210000020000000004f7b5ef4000122f3140000000000410208000020000000004bee5f72000121f100000000077ef7ff7000114f420000000005bfe7ff7800211f4000000000108421400002000000000697a5eb6800122f50000000002dff7ff0000311f10000000007ddf7ff3c00110f110000000003dff7ff3c00110f00000000001ff7ff7800314f0000000002048440100000000000001d9533f2800225f40000000007b7f7ff7f00110f10000000007bbf7ff7f80110f40000000007faf7ff7fe0115f450000000007fd77ff7bc0313f4320000000007ff75ff7fb0014f43300000000000f77ff7ef0014f400000000000767ff7f70211f400000000000077ff7fd0213f0000000001000080000020000000006f4352f7a50122f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,15),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h2).app (Cheap.HC.of h3)) (Cheap.CC.of h1)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_15 : checkOwnerSeed 28 15 = true :=
  Free.cover_seed r28 (by decide) top28_15

set_option maxHeartbeats 0 in
abbrev top28_16 : Free.Cover 28 (Cert.seedSt 28 16) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,16),(2,27)] 0 0 22 0x1000000000002000000801000000000ffdf7eeff7f022f414000000000ffdf7f6fec0314f4000000000ffff776fffe010f11200000000003ff7f6fbfe114f240000000000008004002010000000002811400a0452000000000c6c63621b18032f000000000400200000080000000000bffd7fafff7122f000000000080100000401000000000f7fe7fcffbf021f422000000000001400a005010000000005fea7f47fab022f4120000000003fdf6febfdf015f1411111222200000000010192201244200000000007c604e8d09025f20000000000f7f7feefff010f400000000007fb7fef7f8014f00000000001084200042300000000006f735ef7bd123f00000000000100421084100000000001ef7bce57b323f200000000005fb77ef5fb114f2000000000037f7fefbff115f24000000000007f7fefeff115f222000000000000f7feffef010f000000000000408002040000000000000377efdf3124f100000000000017febff8312f14000000000000377efbfb012f00000000000017defbfb015f200000000000017fefff5112f2 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,16),(2,27)] 0 22 55 0x4210042000010000000003def7bc0000223f4000000000bffd7fe8000012f000000000010842000002000000000def73dec000123f4000000000efff7fea000012f4000000000f77f7fef000115f000000000fbff7fef800211f000000000140020050000000000000e9ff5feac00222f4112000000000eeff77eba00012f23000000000bf7d7feff00112f10000000008401084210020000000007bde77adec0023f4000000000ffef7fedfe0015f000000000400200000000000000000bff57fefff0122f2000000000fffb7feff78010f4000000000084010842100000000000f7bc6f6bdec123f21000000000080001000002000000000f77c7eef9fc025f000000000080000200401000000000f7fe7fcffbe021f000000000080000020011000000000f7ff3fedffe022f22311333000000000def71def7bd113f000000000008000020041000000000ff7f6fedffb021f2111330000000004000000001020000000008fff71effe3025f2000000000ff7f7beffff115f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,16),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,16),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_16 : checkOwnerSeed 28 16 = true :=
  Free.cover_seed r28 (by decide) top28_16

set_option maxHeartbeats 0 in
abbrev top28_17 : Free.Cover 28 (Cert.seedSt 28 17) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,17),(2,27)] 0 0 19 0x4220000000000a102001818200000000175ef5f9c7e6024f000000000400200020082000000000bffd7fcdff7022f0000000002001204102420000000005ffe5f96fdb022f41110000000003bf77ddbfef015f0000000000a004000001200000000015ff3fddffe022f0000000000400200000010000000000bff5fdefff022f0000000000162458b1621000000000069d3a5469d224f00000000001000800000100000000002ff77dfbff022f000000000008004000001000000000017f7bdfdff022f00000000000400218000100000000000bf7dc7eff022f11112000000000000800010002000000000007679daf7e024f000000000001000800002000000000002f7f5ffbf022f00000000000080040000100000000000177f9ffdf022f000000000000f05135e0000000000000007acca0f220f400000000000022010002100000000000055fcffd5022f000000000000008102001000000000000377cfdfb024f1100000000000017fcbffd012f00000000000004002000100000000000003fddffe022f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,17),(2,27)] 0 19 41 0x44000000001eeff7fda000012f12000000001f7ff3fdd000012f000000000100000040000000000001ebff7fdb800222f000000001000000004000000000000fdff7fdf800225f000000000000008004002000000001feff77dfa00022f24000000000ff7f7fdfb00215f41000000001fbbf7fcff80211f14000000001fbdf7fcffc0211f4000000000204000020400000000001dfaf7eddfa0224f2000000000040010014002000000001faf76fdebf0024f00000000118c2318c6302000000000e7394e539c8023f2000000000400040100082000000001befd3fcfff4022f2122000000001dffe7bd7ffa012f41000000001080000020012000000000f3ff3fddff6022f000000000091002408102000000001f6ef5d9f7ef024f000000000200200010802000000001dffd6fdef7f025f23000000001feff77dfbff012f000000000008000002002000000001ff7f7bdfdff022f43000000001ffbf7ddfeff012f22000000001ffdf7edff7f012f000000000001000000402000000001ffef7f5ffbf022f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,17),(2,27)] 0 41 55 0xffff7fc0000215f0000000000a040100000200000000175fb7ed0000022f000000000000240100002000000001bffd3fc8000022f414000000001dfbf7cdc000014f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,17),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,17),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_17 : checkOwnerSeed 28 17 = true :=
  Free.cover_seed r28 (by decide) top28_17

set_option maxHeartbeats 0 in
abbrev top28_18 : Free.Cover 28 (Cert.seedSt 28 18) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,18),(2,27)] 0 0 28 0x2000000003fdff3fbffff115f2215000000003dfff5ebffff210f333000000000040000010002000000003f3df1ebcf7e022f1222323000000002effd77bf37f111f2000000001ffff7bbffff010f41000000003efff7dbfffb015f0000000008421080210800000000037bde76bdef7123f21000000002ffff7d20000010f1423000000003fff77f3eff0014f2000000003fdff773ffff214f30000000003dff7f3bfff214f2323000000000062031018802000000000e8c7463a31d022f3000000000080100000001000000001f7fe7f9ffbf021f000000000210842008421000000000def73daf7bd023f0000000000008000002000000000007ff77fb7fdf122f00000000008421080210100000000037bd6f3bdef023f20000000001dff7fbdfff115f10000000000f7d7fbeffc110f4000000000077f7fbe7ff110f30000000000ffd7fbe77f111f2400000000001ff7fbfbff115f224000000000007d3fbff7c114f2000000000007d7fbf77f111f2000000000000108021080000000000001e77bded7123f000000000000f7fbffef010f200000000000000421080100000000000037b9ef7b023f000000000000108021080000000000000077bdef5123f1 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,18),(2,27)] 0 28 55 0x421004000001000000001bdef7b80000223f4000000002fff77fa0000112f10000000037dff7fb0000115f000000000021004200001000000003bdef7b98000023f000000000040120080002000000003dbfe5fb4000022f4000000003efff7fba000012f4400000000000a045020002000000003e75f3ab9000022f13000000002fbf77fbf800112f000000000040000100001000000003f9ff7fafc00221f2150000000007cff7fb7e00214f000000003101800840000000000000cee67f33e00222f2211111111000000001200024000002000000000cc3f1987f00025f0000000000a0001080002000000003f5bf7eb7f80025f0000000008401080210020000000037bde77bdec0123f000000000420004210801000000003bdef7b9ef60023f5000000003f7f77faf000010f100000000000f77fbfef0110f000000000020000010002000000003f5f77ebeef0025f3000000003fffb7fbff78010f22215000000003dffd5fbfffc210f44100000000007ed5fbf7ec213f33000000003a7fd1fbf778111f433000000003fff67fbedfe015f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,18),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,18),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_18 : checkOwnerSeed 28 18 = true :=
  Free.cover_seed r28 (by decide) top28_18

set_option maxHeartbeats 0 in
abbrev top28_19 : Free.Cover 28 (Cert.seedSt 28 19) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,19),(2,27)] 0 0 14 0x42200000000017ff3f7dffe012f1111110000000000202010000820000000000df92e7cd77025f44441111111111122120000000000196344b1a6215f300000000001000810000200000000002ff756fbff022f100000000001040810004200000000000fb776ddfb024f00000000000400200000200000000000bf7d7feff022f000000000002001000001000000000005f7e7ff7f022f3000000000002f7f7ffbf012f00000000000080040000200000000000177f3ffdf022f313000000000000b7f5dfef012f200000000000057f7fff0214f1100000000000000000041200000000000057f6efb6022f00000000000010808000100000000000027777ffb022f111100000000000017b3bfdd015f00000000000004002000200000000000003f7dffe022f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,19),(2,27)] 0 14 30 0x400000100082000000007bffd7f6fff4022f2411400000000000007f7bffc012f000000002000400028002000000005fe7a7f3d7f8025f4000000000080000020012000000007f7df3f7dffe022f000000000040000011002000000007fbff5f7eeff022f1000000002040800204082000000005fbf66f5fbf7024f000000000050000005002000000007faff777faff022f0000000008102000810220000000077efd7b77efd024f400000000080400000100200000000777bf7d7feff022f14123000000007dfbe7e7dfbf014f000000001000804000202000000002fff77b3ffdf022f0000000008004000001020000000017ffb7f5ffef022f4242000000000bffc7f6fff7012f4441112200000000000000800420200000000076bd7177add024f440000000001000000000210000000002fbf7f5bffd022f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,19),(2,27)] 0 30 55 0x11000000000a142000000000000000035ebd7a00000224f1000000005efff7f40000212f2000000006efff7f60000212f10000000037bff7f00000311f11111110000000023e7d5f30000215f43000000007bbff7f68000211f2000000006dfff7f7c000215f4000000007efff7f7a000012f2000000006f7ff7f7f000215f0000000028008102000020000000057bf76f5f800024f000000004000610008002000000003fdf96f7f400022f0000000008002240800020000000077efd5b77e00024f24000000006ff7f7f7fb00215f41000000007fbbf7f6ff80211f21000000006ffdf7f7fbc0215f24000000007efef7f7bfe0212f24123000000006fef73f3ffd0012f4400000000080000020010200000000757fb7f5ffe8022f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,19),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,19),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_19 : checkOwnerSeed 28 19 = true :=
  Free.cover_seed r28 (by decide) top28_19

set_option maxHeartbeats 0 in
abbrev top28_20 : Free.Cover 28 (Cert.seedSt 28 20) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,20),(2,27)] 0 0 22 0x400000000100421084000200000000ef7bd6c7b000023f423400000000000017cffefd112f00000000010000000004200000000be7f77cfeef9025f444111312000000000003800070002000000007b2c77658fec025f2000000003dfff7ebffff010f0000000008244120091020000000017dbb6cdf6ef022f24450000000001bff7ef5fff110f20000000005fbf7ef5fbf114f220000000000040020010010000000002fbf7cfbefd022f40000000001fef7efdfff015f0000000000020000008000000000000fdf7efef7f122f00000000000080000200300000000007d77eff5c0221f300000000007df7eff77f112f200000000003ff7effbfd115f3112400000000001800c004001000000000007b72db9ed022f00000000000ff7effeff015f22431000000000001f7e7ffcf310f11000000000001f7efff8f310f00000000000077e3ff9f012f3000000000000f7efff6f112f2100000000000037efff7b112f200000000000017edbffd111f00000000000000080a01000000000000017e5f5fc121f2 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,20),(2,27)] 0 22 43 0x8021004200001000000007bdef7ad8000023f400000000fdfbf7efc000114f100000000400c00018000000000000bf73f7ee7000225f00000000000002001000100000000ffbff5efe800022f200000000f7dff7effc00110f400000000ffeff7efde00010f41115000000001ef7f7edff00010f400000000bee7f7cdfe00215f200000000f7fbf7efff80110f00000000084010842100100000000f7bde76bdec0023f00000000210842008420000000000def6b5ef7bc0123f22300000000010000000400000000000fa7f77eff9f0121f300000000ffffb7efff78010f2330000000003001000c004000000000d01680a405a020000000028e9474a3a50132f23300000000008004002000100000000fd7fe3ef5ffa022f2200000000dffff3efff7f015f2200000000effff5efffbf015f200000000f7fff6efffff110f00000000020400002040000000000fdfbf76fdfbf124f442200000000001800800600200000000dfe6f727f9bf022f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,20),(2,27)] 0 43 55 0x1000000007f7ff7e00000115f00000000bffff7e80000015f100000000dffff3ec0000015f14110000000037fff7eb0000110f00000000060200c00000000000000b1ddf62b0000225f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,20),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,20),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_20 : checkOwnerSeed 28 20 = true :=
  Free.cover_seed r28 (by decide) top28_20

set_option maxHeartbeats 0 in
abbrev top28_21 : Free.Cover 28 (Cert.seedSt 28 21) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hClass 28 [23,11,13,5,7,17,19] 1 [(3,21),(2,27)] 1 286973898555404 0x105005148800c0 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,21),(2,27)] 286973898555404 0 23 0x433333300000000001040000820200000000bdef33cef79d122f1000000002ffff7dbffff110f000000000004000001000000000001ffbf7ddfeff121f43330000000002401400200a2000000000daf63ded7b5122f333333320000000001ef73deb7bd112f420000000000fff7dfdffb115f23400000000007f77dff3f0313f33300000000004000012000200000000002f73ded7bd122f33300000000003ff75ffbff313f4332200000000000000012000200000000002f731ed3b9122f200000000001ff7dffdfb115f000000000000f7dffeef111f00000000000ff7dffeef114f331000000000007f75fff6f310f1333000000000002000001002000000000005735ef63d122f33000000000003e7dfffba214f3000000000000000001041000000000003f7dbfebb324f33300000000000077dfffb3214f300000000000363daf7b5112f2000000000001f7dfffdb115f223133300000000000003def7bc112f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,21),(2,27)] 286973898555404 23 43 0x100000001edfff7dfc000110f300000001ff3ff7dff000114f400000001febff7dff800115f200000001fedff7dffc00115f23300000001bfeff6dffe00314f3300000000400080000000200000001bdef72def600122f00000001bff7f7d80000314f33300000000101004080800200000001ade773d6f700122f233300000000401000000800200000001bdeb73def780122f200000001ffbdf7dfffc0114f200000001effef7de0000010f400000001fffeb7dffde0110f500000001fffee7df7fe0114f1400000000007ef7dfb7e0311f33000000014114200285000000000002eea85dd70a0225f400000001efff77dffff0110f33300000000400000001000300000001bfff97dfeff8123f33000000000ff7d7defffc014f334000000000001d7dffedc211f00000000400002000000200000001bdef11def79c122f22100000001fffff35ffff7110f333000000008104000041020000000017e6bf35f9afc121f400000001ffbff5dfe800011f100000001ffbff5dfffef114f3300000001ffbff75fffef114f = true := by decide +kernel
  have h4 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,21),(2,27)] 286973898555404 43 55 0x312000000013ff7f7d00000314f3000000004100800000002000000013ce773d00000122f100000001affff7d80000110f2000000019dfff7dc0000314f500000001cff7f7dc0000313f13000000004010400000002000000019de733dc0000122f00000001effff7de0000110f300000000f7ffb7c00000111f1400000001e7fff7de0000010f1120000000177fbf7df0000011f200000001f7ffb7dd0000111f11140000000016fff7dd0000311f0000000026eb85dd0000215f = true := by decide +kernel
  have h5 : Free.Cover 28 ([(3,21),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4))) (Cheap.CC.of h1)
  rw [Free.seed_map] at h5
  exact h5

theorem seed28_21 : checkOwnerSeed 28 21 = true :=
  Free.cover_seed r28 (by decide) top28_21

set_option maxHeartbeats 0 in
abbrev top28_22 : Free.Cover 28 (Cert.seedSt 28 22) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,22),(2,27)] 0 0 19 0x4000000001010800000202000000002faf77bbffdf022f42421200000000084210842108100000000021084210842000000000118c6318c631233f000000000400200000081000000000bffd7befff7022f140000000000102000010220000000007ef57bf5efd024f0000000000081028008120000000003f7e797bf7e024f00000000005294a5094a20000000001ad631ad6b5023f0000000000400200000210000000000bff5bfeffd022f00000000000010000001100000000003001040010200000000004fe6bbf7ee032f100000000000581020008100000000003a36bdfbf7024f3000000000017f7bffdff012f00000000000400200001100000000000bf79ffefe022f000000000000102040011000000000007e79fbf7e024f000000000001000800001000000000002f7b7ffbf022f100000000000080041000100000000000177bbcfdf022f1000000000000400208002000000000000b7bde7ef022f0000000000002010a142000000000000057af5eb5224f00000000000010008000100000000000027bf7ffb022f100000000000017bfbffd012f00000000000004002010100000000000003bfdfee022f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,22),(2,27)] 0 19 38 0x100000000400000000003efdff7bff800225f00000002000000800600200000001ffeff73ff800022f2000000010306041830000000000027cf1f3a7cf00224f000000008000402021002000000037ffbb79fde80022f222300000002bffdf7afff40012f00000000200004080040200000003dffef3b7ffa0022f00000000100000040020100000000000220000050200000003effd57bbff80032f400000000142000810200200000003ebdeb73efdf8024f00000000040000010088200000003fbffd7beff74022f00000000020000008004200000003fdffe7bf7ffa022f00000001280090004a00200000002d7ff63bfb5ff025f400000000408100040c90200000003bf7cf5bbf36f024f4300000003ffdff6bff7ff012f00000002001000000400200000001ffeff73ffbff022f000000008004040001202000000017ffbf39ffedf022f400000000400300000080200000000befcf7afff7f022f2000000003001800000402000000004ffe77b7ff3f022f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,22),(2,27)] 0 38 55 0x400000001ffbff7800000211f00000000200810000000200000002dff7e7a00000022f1000000037efff7b00000212f100000003befff7b80000212f100000003cffff7bc0000215f00000000000080040000200000003efff77ba0000022f00000000038014000000000000003f47fe3bf0000222f400000003fafff7bf8000212f00000000000010008000200000003fdffe7bf4000022f400000003fefff7bfa000212f000000008421000210000000000037b5ef7bde000223f00000001020400102000000000002fdbbf7afd800224f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,22),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,22),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_22 : checkOwnerSeed 28 22 = true :=
  Free.cover_seed r28 (by decide) top28_22

set_option maxHeartbeats 0 in
abbrev top28_23 : Free.Cover 28 (Cert.seedSt 28 23) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,23),(2,27)] 0 0 16 0x44320000000004ffe77f7ffb012f4110000000003ff577fafff015f00000000008004000001200000000017ff37fdffe022f42111200000000007fd73feb9f015f1000000000008000000082000000000020010800021000000000057f657f7f5032f300000000002ff77ffbff012f300000000000040410804200000000001f373ef5fb024f211100000000000ff577fafb015f41112000000000004210842102000000000002d635ad6b023f1111000000000003f66fddbf014f2000000000001f77ffe9f214f000000000000800404402000000000001777bfa9f022f11000000000000f75fffaf015f000000000000202120001000000000000575edff7022f0000000000000018000820000000000003767fff3025f11000000000000177faffd012f100000000000000284084200000000000007579f7a024f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,23),(2,27)] 0 16 31 0x80000020010200000007f7ffb77dffe8022f423300000003fbffd77efff4012f00000000020000009004200000007fdffe77f6ffa022f200000000008000002001200000007fe7ff37fdffe022f300000000004000001000200000007ffbff57fefbf022f000000030a018400c280200000004f5fe727f3d7f025f00000001000800000280200000002fff7f73ffd7f022f442000000017ffbf75ffeff012f442200000000bffdf76ffb7f012f1000000000100000000021000000002021000082402000000005eded7777dbd032f1000000000091020008902000000003f6ef56bf76f024f4000000000040810004082000000000fbf767dfbf7024f142000000000efdf77effbf015f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,23),(2,27)] 0 31 48 0x4402000002000000077ffbb7500000022f00000000000200100000200000007bffdf7680000022f00000000004a81040000200000007dfb576780000024f14200000007efff77720000012f100000001600c000400002000000069773f77b0000121f100000001102440110000000000006e9dbb76e8000224f21111140000000088022048800000000000274e9d3274000224f200000007eefff77fe000215f200000001600c000410002000000069773f77be000121f4400000000a000c12200002000000075fbf36597800024f00000004000001000800200000003ffdff67ff400022f00000002000200000400200000005ffedf77ffa00022f300000001000000400200200000006fff7f73fbd00022f24400000007ff7bf73dff80015f2400000007effdf77ffbc0215f00000000202010082040200000007dfdee777dfa0022f21100000000204001024400200000007de3f767dbbb0024f = true := by decide +kernel
  have h4 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,23),(2,27)] 0 48 55 0x11100000000047202000000200000001fa8cf5000000025f1000000008025400000002000000056fdab7400000025f1100000000001004000000200000006fdebf3600000024f = true := by decide +kernel
  have h5 : Free.Cover 28 ([(3,23),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,23),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed28_23 : checkOwnerSeed 28 23 = true :=
  Free.cover_seed r28 (by decide) top28_23

set_option maxHeartbeats 0 in
abbrev top28_24 : Free.Cover 28 (Cert.seedSt 28 24) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,24),(2,27)] 0 0 25 0x4002000000800000000003ffdff67ff7ff122f1400000003f7ffb6bd0000012f000000000000000008012000000000001f6bff7de121f00000000024000080009200000003f5bff6b7ffd6025f4200000001f7fff6dfffdf115f00000000108420084210000000000ef7bd6e7bdef123f341121000000000ec000d0003b200000000313ee627dcc4025f10000000008004000001010000000017ffb6fdffef022f2000000000ffff6fefffd110f20000000007fff6ff7ffd110f40000000003dff6ffbfff010f40000000001fef6ffdfff015f0000000000210042008410000000000def6bdef7b023f200000000007ff6fff7df115f200000000003ff6fffbdf115f31000000000017f6bffdff012f12000000000007f6ffff5f115f4000000000003f6fff7bf112f1000000000001f6feffdf011f1000000000001e6fefddf015f000000000000f6ffffef010f100000000000076fbffd7012f00000000000076ffffd7115f3100000000000016ffdffb111f100000000000000108000200000000000016ef7efd025f00000000000006003000100000000000000ffcffe022f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,24),(2,27)] 0 25 42 0x21400000007fdfff67bc000110f0000000004003001800020000000df9efc67e4000022f30000000ffefff6ffa000012f30000000fef7ff6ee0000114f20000000fff7f76eff000114f30000000000000400200020000000202101080800010000000ded6f627b5000032f30000000fffbff6ff7800010f0000000008000004000020000000ff7dff6fbfc00025f00000008420084210800100000007bdef72def600023f1211124140000000020820410400020000000d1f75a2eeb400025f20000000000000080100010000000fdffbf67fef80021f0000000040000010008010000000fbffdf6efff40022f0000000084200042108010000000f7bdef6bdef60023f0000000c00250004b000200000003ffda76fb4ff0025f222100000007bfffb67ffff8010f1120000000df7efb67dfbe8012f000000008e045023811c10000000f71fb86dc7ee0022f0000000108420084210810000000ef7bde67bdef6023f120000000fdffff2ffff7f015f4141200000007effef4ffdfbf015f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,24),(2,27)] 0 42 55 0x11100000007dffef6000000012f1111000000039ebf72000000215f0000000bfffff6800000010f120000000dffeff6400000012f0000000008421080000010000000ef7bde6600000023f210000000010008000000010000000022851420000020000000b4d5a62d00000032f00000008021084200000100000007bdef72d80000023f1200000008004002000000200000002009004800000100000005df2ef0740000032f20000000fe7fff6fe0000115f221111111200000007f6fff67f0000312f00000000210842000000300000000d6f7b4ef0000023f10000000077fff6e70000110f0000000e933dd2670000215f110000000bfbdff6ff8000112f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,24),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,24),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_24 : checkOwnerSeed 28 24 = true :=
  Free.cover_seed r28 (by decide) top28_24

set_option maxHeartbeats 0 in
abbrev top28_25 : Free.Cover 28 (Cert.seedSt 28 25) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,25),(2,27)] 0 0 15 0x22000000000188302000812000000000277c5dfbf72024f3000000000080040000012000000000177f1ffdffe022f0000000000c000000000200000000003ff5ffefff022f200000000007ff5fef6ff214f31000000000000000040c0100000000002001808400200000000005ff47e223f032f00000000000044002200200000000003fb1ffd9ff025f1000000000008004000102000000000017f5bfddef022f100000000000500102850000000000000af5ebd6af224f3100000000000210120200200000000000565edfd5f022f11000000000003f57ffbbf015f3100000000000175fbffdf012f000000000000e5ffffee110f11000000000000008408002000000000000e57bd7cf024f00000000000021010080200000000000054feff77022f100000000000010080800200000000000025f6f7fb025f00000000000014a529482000000000000015ad6b5023f1100000000000005fdfbfe015f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,25),(2,27)] 0 15 29 0x32220000001bfdffe5ff7ffa012f0000001000800000200120000000fff7ff1ffdffe022f44420000000befdff4fff7ff012f100000000102040050204200000007efdfb17afdfb024f1200000000200010000800200000003df7fe5bff7df025f414442222000000016000b00058002000000000fbe05df03ef025f00000000400200000080200000000bffdf5efff7f022f122000000000004000080002000000002009008000501000000005ff2f4773fa7032f332000000002fff75fbffdf012f420000000008004000001020000000013ffb5fdffcf022f42000000000400a000020820000000003ff55fefcf7022f4420000000000102040010220000000005cfd5bf7e7d024f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,25),(2,27)] 0 29 43 0x2041000020000001ffbffd5be8000022f20000000000001000800020000001efdffe5ff4000022f0000000028101488000020000001fd6efe177e000025f21140000001fbf7af5fbf000014f2300000017ffbff5ffe800012f0000000400000100080020000001bffdff4fff400022f230000000200000080040010000001dfbeff57ff800022f330000000100008040020020000001eff7775bfbd00022f211141141000000004040a04a0100200000016b9bb55a59c00024f0000000040000010008010000001fbffdf5efff40022f40000000040801004180020000001fbf7ee5fbe6e0024f0000000010000004002020000001fefff75fbffd0022f0000000008000002001020000001ff7ffb5fdffe8022f0000000004000001040820000001ffbffd5fefbf4022f = true := by decide +kernel
  have h4 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,25),(2,27)] 0 43 55 0x100000007fffbf4000000014f11111111100000006cd9b34000000214f111110000000080000400000020000001667dfb1000000024f0000000000200100000020000001bffdff4800000022f00000004318c61000000200000019ce7394c00000023f110000000000800040000020000001efd7bf5a00000024f00000000000400a0000010000001f7ffbf5500000022f0000000000022010000020000001fbffdd5e80000022f0000001000c08100000020000000fdf3f74fc0000024f100000008002040800000200000017ef5fb57e0000024f10000001bf7ffb5800000112f150000001fe7fff5ee0000110f11111111100000002040304000000200000019c1cc103f0000024f = true := by decide +kernel
  have h5 : Free.Cover 28 ([(3,25),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,25),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed28_25 : checkOwnerSeed 28 25 = true :=
  Free.cover_seed r28 (by decide) top28_25

set_option maxHeartbeats 0 in
abbrev top28_26 : Free.Cover 28 (Cert.seedSt 28 26) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,26),(2,27)] 0 0 15 0x20000000003dff3ffbfff010f0000000000108021084200000000001ef73ded7bd123f0000000000210042008410000000000def3bdef7b023f44111400000000007fd3ffd7fc212f11111100000000000010000004300000000007fe3ff77fb022f11500000000001ff3fff5ef310f12000000000007f2fff77f112f121000000000062834c5069215f100000000000c006041021000000000013f39fbcfd022f00000000000ff3fffeff015f112000000000001200824012000000000006d3e7da7c025f3000000000003d3ffffbf010f00000000000080210842000000000000173def79d123f1000000000000100002002000000000000e37ffdef025f00000000000000002001200000000000073ffdff6122f00000000000000210842000000000000033def7b9123f1100000000000013dffefd012f00000000000013effefd015f00000000000002108420100000000000001ef7bde023f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,26),(2,27)] 0 15 31 0x421080210842010000003bdef7b1ef7bd8023f00000008010000040080100000037feffd3fbff7c021f220000001000020000400020000002f7ffde3ffbdfe025f0000000421084010842110000001bdef7b1ef7bde023f100000002001000000400200000001040820410208100000004fbe7d33ef9f7032f000000008421000210841000000037bdef3bdef7b023f200000001effff3dfffff010f00000000008000002001000000000ff7ff3efdffe122f43444314000000003bfff3f3ffff110f22122000000000009000120002000000004f9471f28f3e025f4000000000010200204002000000003fcfd3f9fbff025f3331222000000001bdef3bdef7b013f3323222000000000def73def7bd013f0000000001084010042130000000006f7b1ef7bde023f210000000000442008048120000000007bbd1f77a3e025f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,26),(2,27)] 0 31 43 0x10000003ffbfff37f8000015f40000003ffdfff3fbc000010f2230000003f7efdf3f7e000014f40000001000220004400020000002fff5df3ebb000025f00000000040020010000200000008000002001000100000037fbbfd1fee800032f0000001084010042100010000002f7bdef3bdec00023f40000003fffeff3fdfe00015f22220000003fbff7f3f80000014f21140000003ffff5f3fffb00010f43413434000000003201900c800010000001c0ce063033800222f0000000210802108420010000003def7bd2f7bd80023f222000000010008004002002000000001800c006000010000003ea7f533a9fd40032f0000001000800000200000000002fff7ef3ffdfe0122f0000003bffff73800000114f2110000000dffff72fffff0210f23200000002081040820410100000039e7cf3279f3c0022f = true := by decide +kernel
  have h4 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,26),(2,27)] 0 43 55 0x120000001f7fffe0000000014f111110000001404a02000000020000000a3a51d0000000122f1120000002fdfbf72000000014f100000017ffbff0000000112f111111000000028100500000002000000055ee8a3000000025f110000003bffdff2800000012f40000002dffbff2000000111f30000002dff7ff3c00000112f10000000400008000000020000003affff53e00000025f333120000003f7fff63f00000114f3000000373def73d00000113f130000003fbffdf3e80000012f0000000010000200000020000003fcffff1fc0000025f10000003fcffff3fe0000115f100000037f7fef3000000111f10000003f97fff3f80000314f320000003ff7eff3fd0000014f33300000037b5ef73de0000113f = true := by decide +kernel
  have h5 : Free.Cover 28 ([(3,26),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,26),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed28_26 : checkOwnerSeed 28 26 = true :=
  Free.cover_seed r28 (by decide) top28_26

theorem seed28_27 : checkOwnerSeed 28 27 = true :=
  Cert.seed_zero (by decide)

set_option maxHeartbeats 0 in
abbrev top28_28 : Free.Cover 28 (Cert.seedSt 28 28) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,28),(2,27)] 0 0 16 0x14111210000000000060400408020000000006d963db2f7a025f20000000003dfe7ffbffe010f0000000000080020408000000000001f7e7df9f7e124f2100000000000000420084000000000000067bdef72123f0000000000080001000020000000000f767beeff6025f33311400000000003fe7f7f7fe014f1400000000007de7ffb7fe014f12222000000000040420210102000000000038a5c52628122f200000000003de7fffbfe010f000000000008002040800000000000017e7dfbd7e124f00000000000400200000100000000000be7dffefe022f11000000000007e3fff77e114f000000000000040020002000000000003001800401000000000004e2e7d73e032f1000000000003e7fdffbe011f1100000000000067ffffd6110f000000000001e6bfffd6015f000000000000e7ffffee010f10000000000000084210000000000000006773def6123f11200000000000027ffff76010f00000000000000620004200000000000063959f72025f200000000000025fffffa010f100000000000007fffedc314f00000000000007ffffdc110f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,28),(2,27)] 0 16 34 0x80000000020000000007f7ffde7fffdc0125f0000005022800408a04020000002fdd7ee3f75fa0022f10000005ffbff64000000111f220000003ffeff67ffe000110f210000003dffff63fffff0010f20000000003ff67ffbdf0214f10000000001ff67ffddf0214f000000049c246127093010000004b625b02d896c0022f0000000421080210842010000007bdef7a5ef7bd8023f0000004210840108421010000003def7bc6f7bdec023f121200000010008004002000200000004082041020810100000003f71fa0fdc7ee032f3320000000bffdfe6fff7fe012f000000008000000002000000000077fffe77ffdfe125f000000008421000210841000000037bdee7bdef7a023f200000001ffffe7dfffde110f1333331111130000000001fee7f7dffe014f30000000000ff67f7effe014f21100000000000007e7fffc014f000000000210008084042000000005c26e13709b8122f3000000003dffe7fbfffe010f4120000000017ffa7fdffee012f2000000000fffe7fefdfe115f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,28),(2,27)] 0 34 55 0x11110000005fbefbe4000000015f10000006ffffde6000000015f100000057ffbfe4000000112f11000000108401000000001000000677bdee7000000023f111000000008180000000002000000477e18e7000000025f130000007bffdfe6800000012f10000007dffffa7c00000015f20000007effffc7e00000015f2000000777fffe7f00000110f00000007bfffe7780000114f0000007fbfffe7780000010f21230000000010008004000010000005fcefe67f00000022f20000000000100002000020000007fefefe5fc0000025f300000077b7ffe7000000314f00000077f7ffe7ff0000110f20000007ffbffe77f8000015f130000007efdffc7ffc000014f30000004000000000800020000003ff9ffc7fe4000022f20000007f7effe7ffe000115f0000002108420084200000000005ef73de77bd000123f112240000007fff5fe7fef000010f40000007fffd7e7fbfc00114f11333000000041c00e107080010000006ac35602b0d400022f1223330000007b7f77e7fdfe00111f1 = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,28),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,28),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_28 : checkOwnerSeed 28 28 = true :=
  Free.cover_seed r28 (by decide) top28_28

set_option maxHeartbeats 0 in
abbrev top28_29 : Free.Cover 28 (Cert.seedSt 28 29) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,29),(2,27)] 0 0 18 0x33420000000017ef97fdffec012f332000000000bf7d7fefff4012f0000000005400201500800000000002bfd5fe2ff4222f3400000000027fd7ffbffc012f414210000000001fbd7efdfb0014f0000000000480200000010000000000b7d5ffeffc022f42000000000004020051001000000000030c1008400200000000004914ff227c032f00000000001000800000200000000002fd77ffbfc022f000000000008004000002000000000017d7bffdfc022f3200000000000bd7dffefc012f11111000000000007c7df3f3c014f41000000000002d7f7ffbc012f111111000000000001d3f7ab9c014f00000000000040020000200000000000097fdffec022f11000000000000010a4400200000000000056759bf4024f11100000000000000522028200000000000017a58fd0025f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,29),(2,27)] 0 18 33 0x20100008004020000007fdfeed7f7ffa0022f0000000010000004002020000007fefff57fbffd0022f0000000008000002001020000007ff7ff97fdffe8022f0000004002100000800420000003ffdefc7ff7ff8022f1110000000099020008142020000003f66fcc3f7eb9c024f00000008004000001000200000017ffbfd5ffeffc022f4110000000102008000408020000000efddf56efbf74025f1200000000102040014204200000007ef9f977eb5f8024f200000001000800000200200000002fff7d7befdfc022f32000000008004400001002000000017feb97dfdefc022f44111200000000009000080400200000000fd6bd7e79bb8024f430000000001080084088030000000002f75773b77c221f00000000040c103020c000000000079f3c7c79f3c224f000000001001800004202000000002ffe57fbfbdc022f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,29),(2,27)] 0 33 47 0x21110000005fbf7ed5f80000014f0000000202011100000020000007dddfec6fc0000025f1430000007fefff56fa0000012f12111100000001810c1038000000000003c70f1c3c70000224f130000007ffbefd7fe8000012f2140000000080000020000020000007e7dfbd7cfc000024f220000007fbeffd77fe000015f210000002461010204000020000005b8c7ed5fbf000024f10000000001000084080030000000002bfd77bb000221f00000030a0008103800020000004f5fbb56fc3800024f100000008100044814000200000077eddf937ebc00024f20000000200000080040020000003dffefd77ffa00022f230000000140148040020020000007ebf6356bffd00022f00000000c0080020010020000007f3ff3d7dffe80022f10000000040000010008010000007fbff9d7efff40022f = true := by decide +kernel
  have h4 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,29),(2,27)] 0 47 55 0x1110000000200010000000020000003dfe9ed0000000025f310000004ffeffd4000000012f0000000000800400000020000006fff7fd2000000022f1300000000045002000000200000077faafd1000000022f0000000000200100000020000007bffdfd6800000022f10000000004081000000020000007dfbe7c7c00000024f30000000000480040000010000007efbb7d7a00000022f1130000004000d10040000020000003f7e2ad7900000022f = true := by decide +kernel
  have h5 : Free.Cover 28 ([(3,29),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,29),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed28_29 : checkOwnerSeed 28 29 = true :=
  Free.cover_seed r28 (by decide) top28_29

set_option maxHeartbeats 0 in
abbrev top28_30 : Free.Cover 28 (Cert.seedSt 28 30) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,30),(2,27)] 0 0 26 0x220000001fefffb5ffffb8015f1332200000000030000600008200000007f8efb71dffe0025f00000001000800000200100000002fff7b7bffdf8022f400000001fcffb7dfc000114f200000000ffffb7cff7f8214f3000000007fffb7d7ff78210f2200000001fdffb7c7f6f8111f400000000ff7fb7effff8015f000000001020008102000000000006fdfb776fdf8124f322000000002fff37fbffd8012f2000000001fffb7fdff78110f412000000000000800400201000000000bff17faffd0022f40000000007ffb7ff77f8115f40000000002ffb7ffbff8012f20000000001ffb7ffdf78110f0000000000210042008010000000000deb7bdef78023f00000000007fb7fff7f8115f200000000003f97fffbf8015f200000000001fb7fffd78110f00000000000020408000200000000000f97bf7ef8024f000000000007b7ffff78110f1000000000001848c244010000000000003373db98022f1000000000000b77fffe8015f100000000000017ffffb0010f111111100000000000037fff7e0310f100000000000010028010200000000000004dc26e0122f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,30),(2,27)] 0 26 49 0x1000000081020008000000000000776fdfb7700000124f00000008021084200000100000077bdef33d80000023f20000007ddfffb7fc0000115f0000004200842108000010000003def7b96f60000023f10000005ff6ffb4000000011f0000005ff7ffb7ff0000110f0000000008000002000020000007ff3ffb7fd8000122f2230000005ffeffb7ffa000012f230000007bf77fb7800000211f00000004210a0210800000000007bdc75b5ef4000222f30000006bfd7fb7f7f000111f222220000006fdfbf36fdf800014f234000000001000800400001000000400a001002800020000003be5df26f97400032f20000000008000002000000000007ff7f7b7fdff00122f00000008102000810200000000077efdbb77efd80124f0000002108401084210010000005ef7bda77bdec0023f0000000200000000080000000007dfffeb7fff7e0125f212111100000000000737ffbf70312f100000006802010041a0020000007959df233be560025f0000000421080210842000000007bdef795ef7bd8123f0000000200000000080000000007dffffa7fff7f8125f00000008102000810200000000037efdfb37efdf8124f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,30),(2,27)] 0 49 55 0x1210000006ff7ffb6000000112f100000057bfffb4000000314f00000057ffffb7000000110f0000000000200100000020000000010008000000010000007befdf36800000032f0000007dffffb7c00000115f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,30),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,30),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_30 : checkOwnerSeed 28 30 = true :=
  Free.cover_seed r28 (by decide) top28_30

set_option maxHeartbeats 0 in
abbrev top28_31 : Free.Cover 28 (Cert.seedSt 28 31) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,31),(2,27)] 0 0 22 0x100000000400000000001efff77dffbf0225f400000000104600230410000000000ef9977ccfbe0225f35000000000bff77f6fff0110f200000000010a240018202000000006ef553f6e3d0024f1000000002083020008102000000001f7c75dbf7e0024f420000000008004001001020000000016ff37fcffc0022f000000000400200000002000000000bff57fefff0022f10000000000102040030020000000007ef47bf7cf0024f20000000003ff77ffbbf0215f00000000008004000010200000000017f73ffdfe0022f0000000000020408042020000000000fd73f7ebd0024f500000000007b57fff7f0110f200000000007d77bff7f0111f120000000000140010a000000000000006b57af56b0224f00000000000000800040200000000003f777ffbb0025f00000000000800400000200000000001777bffdf0022f00000000000400200000200000000000b77dffef0022f00000000000300100000200000000000477efff70022f00000000000100080000200000000000277f7ffb0022f1100000000000177fbefd0012f111111114100000000000071e3c780214f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,31),(2,27)] 0 22 37 0x22220000006dffef777ffa00012f40000001100000040120020000006efff777bbed00022f0000000080000030010020000007f7ffb77cffe80022f10000003dfffd73ffffc0010f0000000040000010008020000007fbffd73efff40022f0000000289004480a24020000007d76fe337f5da0025f220000000040002000100020000007f3fff17ffcff0025f110000000408100040810020000007bf7af57bf7eb0024f22420000003ffdbf67ff7ff0012f00000001280010004a0020000003ed7ff63ffb5f0025f31100000000448100041c1020000001fbb5a55fbe3e0024f0000000400200000080020000000bffdf76fff7f0022f00000002001000000400200000005ffef777ffbf0022f300000001204800200200200000002dfa7779ffdf0022f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,31),(2,27)] 0 37 52 0x10000002010a051000000200000057ee5f26000000024f10000000288112000000020000007975ee57800000024f0000002014000000000000000005dcbff77c00000221f3140000007dd7ef77400000012f0000000000084040000020000007efff737a00000022f0000004401020600000020000003b7efd71f00000024f0000000004020010000020000007fbbfd77e80000022f21330000002000004000000020000004fdfbf36f40000024f230000007f6fff77fa0000012f2110000000326480132000000000006cd1b366cd0000224f0000000210081020000020000007debf767df8000024f0000004008001000800020000003ff5ff67ff4000022f310000002000000000400010000005feef777ffa000022f211134440000005fbf7e35f37000014f00000008000002001000200000077ffbf75ffe800022f0000000430000100080020000007bcfdf76fff400022f = true := by decide +kernel
  have h4 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,31),(2,27)] 0 52 55 0x102001000000020000003efdff60000000022f10000005ffeff74000000012f1120000006fdf7f72000000012f = true := by decide +kernel
  have h5 : Free.Cover 28 ([(3,31),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,31),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed28_31 : checkOwnerSeed 28 31 = true :=
  Free.cover_seed r28 (by decide) top28_31

set_option maxHeartbeats 0 in
abbrev top28_32 : Free.Cover 28 (Cert.seedSt 28 32) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,32),(2,27)] 0 0 23 0x1300000000002400048000200000001fedaf7db7fe0025f00000000210842008420100000000def6b5ef7bc0023f2000000005ff6f7f7ff00212f1000000004004000081000000000003ff2f7f67ee0225f000000001000800000202000000002ffe77fbffc0022f0000000000400200100010000000003001008c0400000000001cbee5f52fa0232f4000000000ff6f7feffe0015f0000000000002100052000000000007fed6ff7ac0225f1111111111100000000023e73c7ae60215f0000000000200042108000000000001def7bdcf60123f21220000000000204081020020000000000dcb376edc0024f3200000000007e77ffb7e0312f111300000000007ef7f7f7a0012f1100000000000ef7ffb6e0312f100000000003e73c7e660215f100000000003ed7fffbe0015f000000000008024010002000000000016f5bfede0022f100000000000ef7ffdee0115f000000000000000800400000000000006f7f7ff20122f11000000000000f7ffdfc0115f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,32),(2,27)] 0 23 37 0x40000007fffeef7ffde00010f240000005fbff6f4000000111f211212110000000421000210840020000007bdef6b5ef7b00123f10000000020000008000010000001fdff6f5f7ff00222f44120000000007f6f7f77f00212f444000000158ee2b1dc5600215f0000001084200042108000000006f7bdaf7bdef00123f221400000000e004003801c020000003f1df8e7c77e00022f221200000008100040810000200000077efde377efc00024f11442100000002800050000a0020000007959de233be560025f0000001084200042108000000006f7bdeb7bdef60123f240000007ffbfed7feffe0012f0000002108420084210010000005ef7bce77bdee0023f30000003dfffef3ffffe0010f0000000020000008004000000001fdffef5f7ffa0122f0000000020000008004000000000fdffef6f7ffa0122f00000000200000080040000000007dffef777ffa0122f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,32),(2,27)] 0 37 55 0x30000003ff7fef0000000111f20000002040800200000000000004fbf7ef4000000124f00000077fffef7000000115f0000007bfffef7800000010f20000000000200400000010000007effdef3e00000021f4000000777ffef7f00000115f00000008021084200000100000077bdee73d80000023f20000000000020040000010000007feffcf7be0000021f2200000077fbfef7ff8000115f340000007fddfef7f7c000112f40000007ffefef7fde000010f0000000020000008000000000007fdf7ef7f7f000122f22223230000006f7bdef7bdec00113f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,32),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,32),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_32 : checkOwnerSeed 28 32 = true :=
  Free.cover_seed r28 (by decide) top28_32

set_option maxHeartbeats 0 in
abbrev top28_33 : Free.Cover 28 (Cert.seedSt 28 33) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,33),(2,27)] 0 0 31 0x400000008102000810200200000077efddb776fdc0024f0000000014000001000020000007febfdd7feffc0022f3320000003ffdfde7ff7fc0012f3320000002fff7df3ffdfc0012f00000008004000001000200000017ffbdf5ffefc0022f320000000400208000280020000000bffdc76ffd5c0022f200000002001800000400200000005ffe5f77ff3c0022f00000001000800000200200000002fff5f7bffdc0022f3100000001ffbdf7deffc0211f442200000000fdf9f7efdf80214f000000000204001020400000000007df9f7e7df80224f000000001000000004000000000002ffdf7fbfbc0225f000000000040910004002000000001fbd66fdfbc0024f3000000000fbdf7feffc0211f4411400000000007020400900200000000018dc7b756c0024f440000000002fdf7ffbf80012f40000000001fdf7ffdbc0215f40000000000fdf7ffebc0215f3100000000003df7fef7c0211f00000000000002400100200000000003df5bffac0025f100000000001df7fefdc0211f300000000000df7fefec0211f4000000000005f7fffb40215f1000000000001f77fff80014f1111000000000001b76edd80214f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,33),(2,27)] 0 31 48 0x41120000010000007f7ff9e6d00000022f30000007fbffdf7e80000012f0000001040408100000010000006f9fbd76fc0000024f0000000000408004000020000007fefbd77fa0000022f14000000648091a442000020000001b776c13ad0000024f440000000008002001000010000003ff3fdd7f68000022f10000003ffcddf0000000013f130000003ffddde7ff4000112f40000001100040010000010000006efdd9f7ef4000024f0000002000000080400010000005ffefdf77fa000022f0000003001400600200010000004ffe3df1ffd000022f000000294a1094a52800200000056b5ad635ad000023f0000000400000100080010000007bffddf6fff400022f40000000200000080040020000007dffedf77fba00022f11440000001204801124400020000006dfb75c69b8f00024f0000000080000020018020000007f7ff9f7dffe00022f0000000020002008104020000007fdffcd7f7ef80022f31000000001001000c000020000007fe7fc37f3ffc0022f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,33),(2,27)] 0 48 55 0x310000003f7efdf0000000014f0000004001000000000010000001ffefdf4000000022f10000000020408000000010000006f5fbd76000000024f100000030000080000000200000047effd77000000121f1440000007bffddf4800000012f0000000000100080000010000007dffedf7400000022f1110000001efffdf5e00000010f0000007efde9f5e00000014f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,33),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,33),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_33 : checkOwnerSeed 28 33 = true :=
  Free.cover_seed r28 (by decide) top28_33

set_option maxHeartbeats 0 in
abbrev top28_34 : Free.Cover 28 (Cert.seedSt 28 34) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,34),(2,27)] 0 0 29 0x300000077fffbe7ffff80010f0000000210802108420000000003def7bd2f7bd80123f33340000001feffbd5ffff80114f13220000001def7bd4f7bd80113f20000000040080000000010000000fbff3f6ffdf80021f00000001260024400480200000006d9fbd33ffb00025f000000008000002001000000000037ffbf79ffe80122f00000000050000800000200000001fafbf75fff80025f300000000000080001000200000000ff7b77efef80025f4000000007ffbf7f77f80115f11000000000420008000002000000003adbf75bff80025f310000000017fbb7fdff80012f3000000000fbbf7feff80011f0000000007fbf7ff7f80115f20000000002000040000020000000001f9f7bfbf80025f1000000000089122448800000000000172e5cb9700224f20000000000f3f7ffef80010f1114100000000000040020000100000000007b93fc9780222f000000000012009000802000000000029f76ffb00022f1100000000000040020000000000000000004006000100000000001b93fc9d80232f100000000000bf7dffe80012f11100000000000280140000100000000000167eb3f00222f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,34),(2,27)] 0 29 46 0x20000000020000080000000000007fcffbf77e0000121f22220000007efdfbf7efc000114f20000000080000020000000000007f7f7bf7dff000122f22400000077ffbbf5ffe800012f0000002000000000800000000005fffdbf7ff7c00125f0000000080000020000000000007f7febf7dffe00122f22210000000204001020400000000007dfbf2e7dfbf00124f11110000000001f3f6ffdf00111f5000000000073f7ffb700312f00000060240004818000200000015caf2b15e5700025f22222200000007fff9f77ffb80110f4440000005ef7b9e77bde80013f00000008000000002000100000077fffaf7ffdf80025f33333320000007bfff377ffff00310f130000006ffffb57ffff80010f1444440000003020020400c0800000000029fd053fa0a00225f220000007dfffbb7fff780015f0000000080000020010000000007f7ffbd7dffe80122f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,34),(2,27)] 0 46 55 0x10000003fdffbf0000000111f0000005ffffbf4000000115f0000004210802000000000000002def7bd6000000123f1110000004022011000000020000000210508200000010000003549aa45000000032f0000007bfffbf7800000010f30000007d7ffbf7c00000112f20000005efffbf7e00000115f2314000000077ffbf7500000211f30000005f5ffbb7300000111f0000000080000020000000000007f3ffbf7d80000122f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,34),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,34),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_34 : checkOwnerSeed 28 34 = true :=
  Free.cover_seed r28 (by decide) top28_34

set_option maxHeartbeats 0 in
abbrev top28_35 : Free.Cover 28 (Cert.seedSt 28 35) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,35),(2,27)] 0 0 30 0x4320000007dfbf7d7feff00012f0000004002000400800020000003ffdf7e3ff7f00022f21420000000044202210110020000003fb357d1afec00025f232200000016ffb7f5ffef00012f0000000400200000080020000000bffd7f6fff700022f400000002081004000400200000005f7e7f36ffb00022f31200000001ffb7f7beff00211f00000000100000000400000000001eff7f7dffb00225f1400000000ffb7f7eeff00211f42000000006ff7f7f7fb00215f000000001080800000002000000002f7777fbff00022f000000000c004000800020000000013f7b7fd7f00022f000000000400200000002000000000bf7d7feff00022f20000000007f7f7ff7b00215f340000000002f7f7ffbe00012f40000000001f7f7ffdb00215f0000000000400200000020000000000b7f5ffef00022f11000000000006043860000000000000071e3c78700224f4000000000037f7ffbb00212f1000000000017f7ffbd00212f111114000000000003d7af5e00214f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,35),(2,27)] 0 30 44 0x130000005014006002000020000002fe3f297fd0000022f40000000240001020000020000007dbbf7e7dd8000024f0000004000001000800020000003ffdf7e7ff4000022f40000004090020408000020000003f6ef5f3f76000024f22122121141112124124444000000294a5294a52000213f00000008020002081000200000077fdb7f5f7e800022f1140000000a9010408100002000000746fc7b67afc00024f0000000200200080040020000007dffc7f77ffa00022f0000000080400020010020000007f7fb3f7dffe00022f240000007fbff5f7efff00012f0000000030000008000020000007fcff6f7f7ff00022f10000001020400102040020000006ddfb776fdfb00024f1220000007bf7f7b7fdff00012f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,35),(2,27)] 0 44 55 0x2001000000010000003ffdf7e0000000022f11111100000000a000500000002000000574ba3a4000000025f11120000006fddb776000000014f11111111111111000000316d10b6000000215f0000000008102100000020000007bf7e7d6800000024f0000000000550080000020000007dffa2f7400000022f30000007efff7f7a00000012f10000000000060020000020000007f7ff177d00000022f0000000000020010000020000007fbff5f7e80000022f220000007fdff6f7f40000012f1140000002004100208000020000001febc7f5e60000025f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,35),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,35),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_35 : checkOwnerSeed 28 35 = true :=
  Free.cover_seed r28 (by decide) top28_35

set_option maxHeartbeats 0 in
abbrev top28_36 : Free.Cover 28 (Cert.seedSt 28 36) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,36),(2,27)] 0 0 34 0x2108401084200010000005ef7ade77bde00023f0000001020800408200010000006fdf6ef3f7de00022f40000007fffef77ffde00110f20000007fffefb7fdfe00115f0000004406201101880010000003bf9cfc6fe7600022f21420000007f7defe7bffc00015f211220000003fdf8ff3f3fe00015f20000001fffeff5fdfe00115f20000000fffeff6ffde00110f500000007feeff77fc000210f40000000200000000040020000000024c126093000100000005da2ed1768a00032f200000003dfeff7bffe00010f100000001feeff7dffe00015f300000000f7eff7effe00010f100000000608c141182000000000001f23e3e67c00225f1310000000017efb7fdfe00012f000000000200842008002000000000def73def600023f0000000000400001000010000000007aff7fe7e00221f40000000003eff7ff9e00110f40000000001eff7fdde00115f0000000000040010200000000000000ebf7efce00224f00000000006bf7fff600010f1400000000000104082000100000000006af3d79600222f00000000000400102000000000000002bf7efda00224f11400000000000104082000100000000000af3d79c00222f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,36),(2,27)] 0 34 55 0x222200000075ffeff7000000112f00000008420084000000000000073bdef73800000123f2220000000200000080000000000007dbfeff7780000122f0000000000040080000010000007fdfebf77c0000021f0000000080048024000020000007f6feb77da0000022f0000000842008420000000000007735ef73d00000222f30000000017eff7fd0000214f0000007f77eff5fd0000111f40000007ffbeff7fd8000115f2240000005ffeeff7ffa000012f22320000007fff6f77eff000114f1100000001ff6ff7cff000114f100000077bd6f73def000113f31400000002000000800000200000008000002001000100000075f7afb57de800032f20000007fffcff7ffdc00110f40000007fffe7f7ffde00110f2121440000005fefabf5f77e00015f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,36),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,36),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_36 : checkOwnerSeed 28 36 = true :=
  Free.cover_seed r28 (by decide) top28_36

set_option maxHeartbeats 0 in
abbrev top28_37 : Free.Cover 28 (Cert.seedSt 28 37) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,37),(2,27)] 0 0 29 0x10000007f7fdfe7fffc00015f13332322123242220000000108421084200010000000a5294a5294800023f320000000bffdff6fff400012f33100000000420200404000000000007b1ddf63fbc00225f400000003fddff7bffc00015f00000000c8064012000020000000137d9b7cdfc00022f1415000000007fd7f7b7fc00012f1111110000000007def7f77c00112f2300000000005ff6f7f400012f000000002fd2b5f65400215f000000000002000040002000000003fddf7fbbc00025f0000000008004000000020000000017dfb7fdfc00022f3000000000f9ff7fefc00211f100000000040a0085400000000000003d1f77a3c00225f0000000003dff7ffbc00010f00000000008a445200002000000000155b3addc00022f10000000000d777ffec00114f10000000000002101480000000000000d7d6bea400222f44400000000005bf7efd400214f2100000000000ff77ff800012f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,37),(2,27)] 0 29 50 0x220000007effdfd7e00000015f0000000100004400000000000007e7fdfb3f00000121f00000008100040800000000000077afdfb7780000124f00000008100040800000000000077cfdfb77c0000124f240000001000800400000010000006fef5f73fa0000022f10000007ef7dff5e00000010f40000005ff7dfb7ff0000010f20000007ff7dfd7fb0000214f340000007ef7df93fe0000111f40000007ffbdff7fb8000115f0000004010009004800010000003feddf67fb4000022f31000000000c006003000020000005ff2df97fca000022f2140000005402001500a00020000002bf95fc2fe5000022f1110000000204001020000020000007d7bd7e7d00000124f211114410000001100022000440020000002e6f85c5f4b800025f40000007fffdbf7fff400010f0000003000040000c00020000004fffd9f7ff3c00025f130000002000000010000010000005ffbdf77effc00021f21220000007dfbdfb77ff400015f300000000010000040000100000077fedfd7fbfc00021f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,37),(2,27)] 0 50 55 0x130000005bffdff4000000112f3330000006f7bdef6000000013f240000007bffdff6800000112f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,37),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,37),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_37 : checkOwnerSeed 28 37 = true :=
  Free.cover_seed r28 (by decide) top28_37

set_option maxHeartbeats 0 in
abbrev top28_38 : Free.Cover 28 (Cert.seedSt 28 38) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hClass 28 [23,11,13,5,7,17,19] 1 [(3,38),(2,27)] 1 3417381050253312 0xc2417079000000 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,38),(2,27)] 3417381050253312 0 37 0x3333350000007fffb777dff800213f33300000000bfb7f7eff800314f30000000002000001200020000005ed5b5676ad800122f40000007fffbf77ff7800110f30000007fffbfb7dff800114f3130000007fefbfd5fe0000014f130000007fffafd7f7f800214f1300000006ffbfd77ff800114f3240000005deeaed7577800114f20000007fffbfe7f7f800115f300000003ffbff79ff800114f333400000001100000882000200000000e7bde753d800122f334340000000010001100200020000000067bce673d800122f000000002000810200002000000001fbf76f9f800123f4000000001fbff7fd7800110f12000000000fbdf5fef800114f2000000000100042000000000000000ebf71dee800225f30000000007bff7df7800114f30000000003bff7dfb800114f00000000008011090000100000000013fe6f6d800220f10000000000bff5ffe800111f41500000000003ef7df7000213f1400000000000212802000300000000003de57bd000022f400000000003af5ebd000213f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,38),(2,27)] 3417381050253312 37 55 0x333330000001ef7bde0000000112f223330000000100020080000020000005cf7bde7400000122f3320000007efbbff7600000014f3330000005ef3bde7600000112f222240000007ffdbff7ff4000110f40000007ffebff7ff6000110f22350000007fff2ff7bff000113f33440000000040020020000020000005eb72de75bd000122f32240000007bff9f77fff800310f50000007fff9fb7ffb800110f33330000000040020020000020000005eb79d275bd800122f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,38),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h2).app (Cheap.HC.of h3)) (Cheap.CC.of h1)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_38 : checkOwnerSeed 28 38 = true :=
  Free.cover_seed r28 (by decide) top28_38

set_option maxHeartbeats 0 in
abbrev top28_39 : Free.Cover 28 (Cert.seedSt 28 39) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,39),(2,27)] 0 0 36 0x110000000204003061400020000007ddb73c79eb000024f0000000080000020000020000007f7f7bf7dff000022f0000004081000408100020000003f7e7df3f7e000024f220000007dff7ef7ff7000015f0000000010000004000020000007fef7f77fbf000022f2220000001000008001000020000006ff77f37fcb000022f340000007ffb7fd7fef000012f0000004002000100800020000003ffd7fe6ff7000022f220000002fff7ff3ffd000012f324200000017ff3ff5bfe000012f0000000082004040200020000000f7d7fb6bfd000025f100000000102060010000200000007ee5f977ef000024f00000001000804000000200000002ff77f3bff000022f4300000000080041024000000000001f65fb6ddb000222f414400000000fd7bf7ebd000014f000000000100000040000000000007e7ff7f7b000222f4000000002f7ff7fbf000215f00000000080041000000200000000177fb6fdf000022f334300000000033ff7feb000211f4400000000017bf7efd000214f400000000007ff7ffa000212f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,39),(2,27)] 0 36 55 0x2001000000010000003ffd7fe0000000022f0000000400221000000000000005bff5de4000000121f10000000020408000000010000006fdf3e76000000024f00000022014002000000100000055fe3ff5000000022f0000000080200100000010000007b7f5ff6800000022f00000044310c63000000200000039ce7394c00000023f0000000000080040000020000002010002000000010000005eef77d7a00000032f0000000000040020000010000007f7f7bf7d00000022f0000000000020010000020000007fbf7df7e80000022f40000000000010008000020000007fdf7ef6f40000022f40000000000008004000010000007fef7f67fa0000022f3211410000003022050304000000000004e953a74e90000224f0000002202110308800020000005df96ef4f70000025f0000004000001000800020000003ffd7fe7ff4000022f222400000055fe7ff7ffa000012f0000001020008302000020000006fdf3f74fdf000024f0000000400008100000020000007bff5f76fff000022f220000000400020001000020000005bff6df7f6f000025f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,39),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,39),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_39 : checkOwnerSeed 28 39 = true :=
  Free.cover_seed r28 (by decide) top28_39

set_option maxHeartbeats 0 in
abbrev top28_40 : Free.Cover 28 (Cert.seedSt 28 40) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,40),(2,27)] 0 0 35 0x111120000006bfefd77ffa000015f1400000077eeff77000000111f33150000007ffeff57fde000210f50000000ffeff76fde000210f23000000002eff77fbe000111f230000000002ff77fba000111f000000767efd56f1a000111f2140000007dfaffb77fe000015f120000006ffefdd7ffe000110f200000001feffd7dfa000312f20000000104000080000020000006efafdd75fa000025f300000077feffe7ffe000010f30000003dfefff3ffe000010f330000001feefff5fe0000212f1120000001f2e7fe5efe000015f0000000210842008400010000000dee7bd6f7a000023f200000007fefff77fa000112f000000008421000200001000000037adef7bde000023f000000004a0001400000000000001b4fff69fe000225f00000000200842008000200000000def7b5ef6000123f4000000007efff7f7a000112f4000000003efff7fba000112f000000000040000100001000000001ebff7fce000221f3000000000ebff7fee000211f10000000000068600400020000000006f951ff2000025f0000000000210042000000000000002def7bda000223f100000000007ff7efc000014f1110000000000fff3dfc000214f10000000000fff7d7c000214f1400000000007eb3f58000212f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,40),(2,27)] 0 35 55 0x20000005ffefff4000000112f23400000077defbf7000000011f3400000077feff97000000211f300000073def7b5000000113f30000005bfefff7800000112f0000004010842100000010000003dee7bd6c00000023f110000007efeefd7e00000015f300000000100080000000200000049024c126000001000000166cb365900000032f0000000420084210000000000007b9ef7b5e80000123f30000005fdefff7fc0000112f30000005feefff7fe0000112f40000007ff6fff7fd0000110f12330000007fbcf7f7ffc000314f13340000007bdcf7b5ef4000113f2214100000000007ff7fec000110f0000003000260004c000200000047be58f7eb0000025f40000007ffebff7ff6000010f0000000450028114000010000007baedd76ebe000022f40000007ffeeff7ffc000010f20000007ffef7f7dfe000115f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,40),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,40),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_40 : checkOwnerSeed 28 40 = true :=
  Free.cover_seed r28 (by decide) top28_40

set_option maxHeartbeats 0 in
abbrev top28_41 : Free.Cover 28 (Cert.seedSt 28 41) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,41),(2,27)] 0 0 39 0x1020008102000020000006fddbf76fdc000024f0000000400000100000020000007bfddff6ffc000022f2140000007f7deff5ff8000011f40000000100000040000020000007efdf7f7bf4000022f2200000077fdfbf7fdc000015f220000007bfdfdf7fec000015f2440000007fd5fef7f7c000012f40000000010000004000010000000040000041000020000007facff77bac000032f200000008102000850000200000077eddfb772c000024f30000000004000001000020000005ff9ffd7fec000022f20000004000000000800020000003ffdffe7ff0000022f240000000081020008000020000003f7cfdf3c7c000024f0000000040c1008c000020000001fbd3ef573c000024f0000000400204000000020000000bfddfb6ffc000022f400000007edfff77fc000215f00000000008800040000200000003fd77f7bbc000025f400000001edfff7dfc000215f100000000fdfbf7efc000214f4000000006dfff7f7c000215f3000000000dff77fac000112f000000000081020000002000000003d7ef5fac000024f4000000000dfff7fdc000215f1000000000dbff7fec000211f10000000005ffe7ff4000012f30000000000fff7ff8000212f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,41),(2,27)] 0 39 55 0x30000003ffdffe0000000012f30000005ffcfff4000000012f0000000000800600000010000006ffd7ff0000000022f31111110000006575fb37000000111f110000000100008100000020000007aedfd76800000025f0000000000100080000010000007dfdeff7400000022f0000000000080040000010000007efdf7f7a00000022f0000000000040020000010000007f7dfbf7d00000022f0000000000020010000010000007fbdfdf7e80000022f0000000000010008000020000007fddfef7f40000022f4000000088020408000002000000776ddfb76e0000024f0000000400104602000020000007bf5efb1fd0000022f240000007ff9ffd7fe8000012f3240000005ff4fff7ff8000012f00000046310c6318c000200000039cc7394e70000023f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,41),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,41),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_41 : checkOwnerSeed 28 41 = true :=
  Free.cover_seed r28 (by decide) top28_41

set_option maxHeartbeats 0 in
abbrev top28_42 : Free.Cover 28 (Cert.seedSt 28 42) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,42),(2,27)] 0 0 40 0x240000006ffb7ff2000000112f10000000000020040000010000007feb7df7be0000021f1111110000000210042108000030000001deb7bd4f78000123f114440000000468008500000000000004b011960a30000225f20000007ffbbff7ff0000010f20000007ffbdff7fb8000015f40000007ffbeff7fd8000015f140000007ffbf7d7fe8000112f1220000007fbbfdf7ef8000012f200000077fbfef7ff8000015f320000005ffbff77ef8000011f30000007dfbffb7ff8000015f20000007ffbffd7fe8000112f220000007f7bffe77f8000015f30000003dfbfff3ff8000010f10000001ffbfff57f8000115f30000000f7bfff6ff8000010f300000000200004000000000000007dbff737f8000124f1000000020020100000000000000057bdf676f8000121f400000001000820010000200000002faf7d7be8000022f400000001fbfff75f8000115f400000000fb7ff7ef8000015f4000000000022000400000000000003bddf7f38000225f40000000039fff7fb8000010f0000000002040010000000000000019fbf7ed8000224f000000000021004200000000000000bdef7bc8000223f0000000000002001000020000000003ffd7fe0000122f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,42),(2,27)] 0 40 55 0x221400000077fbffd7000000112f0000007bfbfff7800000010f10000007dfbffd7c00000112f0000001080210040000000000006e7bdef7a00000123f220000007fbbffd7f80000112f10000007fd3fff7bc0000110f10000000100092048000020000007ed3f697b40000022f1100000008000102000000200000067ebfcf5fe0000025f3333500000003f3fff7b70000210f50000000012fff7fd0000312f0000006f73def7bd0000113f0000005010809404800010000002fe97f63fb0000022f20000005ffafff7ff8000012f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,42),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,42),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_42 : checkOwnerSeed 28 42 = true :=
  Free.cover_seed r28 (by decide) top28_42

set_option maxHeartbeats 0 in
abbrev top28_43 : Free.Cover 28 (Cert.seedSt 28 43) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,43),(2,27)] 0 0 39 0x2200000077f7bff5ff0000012f0000000400000100000020000007bf7dff6ff0000022f0000000200400080000020000007df7aff77f0000022f140000000204001020000020000007d73f7e79f0000024f0000000020000080000020000007fd7fbf77f0000021f220000007fb7fdf7ef0000012f0000002040800204000020000005fb77ef5fb0000024f1114240000006fd7bf72fd0000014f20000007ff7ffb7fd0000012f0000000004040201000020000007ff3fbd5fe0000022f20000004002000000000020000003ff5ffe7f70000022f0000001000800000000020000002ff77ff3ff0000022f111111112422000000018100c080000020000001262c935640000025f0000000400200000000020000000bf7dff6ff0000022f24100000004f7eff77f0000012f400000003e7fff7bf0000215f0000000084210042000000000000173def79d0000223f0000000084210042000000000000073def7ad0000223f0000000011108084000000000000066ef77730000222f20000000027fff7fb0000215f20000000016fff7fd0000212f10000000007bff7fe0000211f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,43),(2,27)] 0 39 55 0x11110000003776fdf0000000014f1130000005f96fff4000000012f0000000000a00400000020000006ff75ff2000000022f00000000004022000000200000077f7bfd5000000022f0000000000200100000020000007bf7dff6800000022f0000000000100080000020000007df7eff7400000022f11140000006ef5fbf7600000014f2410000007f77fbf3d00000012f140000007fb7fdf7e80000012f0000000080010008000020000007f57fef7f40000022f0000000000008004000020000007fe7ff77fa0000022f110000006ff3ffd7ff0000010f40000007ff3bfd7fe0000012f0000004200001000000020000003df5ffe7ff0000022f210000005ff6ffe7ff0000012f11420000001000480024000020000006ff637f31b0000025f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,43),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,43),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_43 : checkOwnerSeed 28 43 = true :=
  Free.cover_seed r28 (by decide) top28_43

set_option maxHeartbeats 0 in
abbrev top28_44 : Free.Cover 28 (Cert.seedSt 28 44) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,44),(2,27)] 0 0 41 0x2000100000000010000005feeeff7fe0000022f0000002040010204000020000005faf7ef5fa0000024f2200000077efbff5fe0000012f00000008008040800000200000077ef5fb77e0000024f0000000408002040000020000007be7efd7be0000024f1111440000000000008400000020000007deb7763ce0000024f220000007f6ffbf7de0000012f0000004081000408000020000003f6efdf3f60000024f3240000007dcffef7f60000012f20000007fefff77fa0000012f00000046218c23180000200000039ce7394e60000023f40000007febffd7fe0000012f2120000003fedffe7be0000012f000000294a5290a40000200000016a5ad635a0000023f10000000040910024000020000001eaf6ef5da0000024f0000000400200000000020000000befdff6fe0000022f200000002001000000000100000000000014100000200000005efefe36a0000032f00000001000800000000200000002eff7f7be0000022f000000008004000000002000000016ffbf7de0000022f44100000000edf3f7ee0000014f4000000006efff7f60000212f000000002ffff7fa0000215f1111000000000bdef7bc0000213f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,44),(2,27)] 0 41 55 0x81020000000010000003f6efdf0000000024f10000005feefff4000000012f00000004000a0000000010000006beff5f6000000025f300000000004082000000200000077cfbf75000000022f00000002002001000000200000079efdff6800000022f21140000003deffde7800000111f1110000007aedfbf7e00000014f0000000000040220000020000007f6ffbf5d00000022f10000002001c10200000020000005fac3ef5f80000024f140000007fcffef7f40000012f210000000080204012000020000007d675fb7ec0000022f0000000000002400000020000007febffd3fe0000022f0000004000001000000020000003fedffe7fe0000022f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,44),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,44),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_44 : checkOwnerSeed 28 44 = true :=
  Free.cover_seed r28 (by decide) top28_44

set_option maxHeartbeats 0 in
abbrev top28_45 : Free.Cover 28 (Cert.seedSt 28 45) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hClass 28 [23,11,13,5,7,17,19] 1 [(3,45),(2,27)] 1 10135478576087040 0x24022a002800000 = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,45),(2,27)] 10135478576087040 0 42 0x20000007fdefff3fc0000115f20000000000200100000020000007bdf5ff6800000021f120000007fdf7ef7bc0000114f0000001000400100000010000006fdf3f76fc0000023f300000007df7ff37c0000111f00000000100002100000100000073cb7e756c0000025f10000007fdfbff7bc0000110f0000000401084210000000000007bdee7b5ec0000122f30000006fdffbe6000000213f30000007fdbfbf77c0000014f420000007fdffaf7f40000211f000000040318c210000000000006bd8e035ec0000122f30000007fdffef7bc0000110f20000007fdfff73fc0000115f40000007fdfffb7bc0000110f320000007fdffed7f40000111f0000007fdfffe7fc0000114f330000003fdfffd3fc0000114f320000000001080000000020000003bdef791ec0000122f20000001fdffff1fc0000115f10000000fdffff6bc0000110f100000006defff7600000113f100000007cefff77c0000113f300000007d3fff77c0000114f00000007dbfff77c0000014f300000007ddfff73c0000014f3200000007cfeff77c0000313f331000000005feff7740000111f5000000000ffff7780000313f0000000440020230000020000000280e5b5400000122f1300000003dffef7b40000111f00000000004081000000200000000dfbf76ec0000123f000000000108421000002000000001ef7b5e80000122f = true := by decide +kernel
  have h3 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 1 [(3,45),(2,27)] 10135478576087040 42 55 0x220000006fdffff2000000115f230000007ddffff7800000110f3330000000001080000000020000007adef7b5e00000122f320000007f5bfff7700000014f34330000000001000010000020000007b5af6b5e00000122f3340000000400004200000020000007b9ef7b5e80000122f33330000000000084000000020000007bcef7b5ec0000122f320000007b57fff7f00000310f320000006fd7fdf7fc0000014f20000007fd7fef3fc0000214f3500000003c7fff7bc0000313f100000000d7fff3ec0000214f0000000000084000000020000007b56f4b5ac0000122f3330000000400000210000020000007bdaf7b5ec0000122f = true := by decide +kernel
  have h4 : Free.Cover 28 ([(3,45),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h2).app (Cheap.HC.of h3)) (Cheap.CC.of h1)
  rw [Free.seed_map] at h4
  exact h4

theorem seed28_45 : checkOwnerSeed 28 45 = true :=
  Free.cover_seed r28 (by decide) top28_45

set_option maxHeartbeats 0 in
abbrev top28_46 : Free.Cover 28 (Cert.seedSt 28 46) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,46),(2,27)] 0 0 43 0x20000007fbbfff7780000015f0000005e9dfdf4000000010f0000005e9dfdf4000000310f10000005e9df7f4000000311f212220000005eb5bde7600000013f220000007ebdfbf7e80000014f100000008021084200000000000077bd6f73d80000123f10000007fbfdff7f80000115f13110000000200004000000020000003d9ff7b3f80000025f20000000c008180100000200000053bf7a77e80000025f20000006fbffdf7f80000015f11111400000001881031000000200000078376f06e80000025f0000000421080210000010000007b9ef7b5e80000023f00000008021084200000000000077bdef53d80000123f0000002000810200000000000005fbf7ee5f80000124f10000000421084010000010000001b9ef7b5e80000023f220000000bbfdff6f80000012f1100000007bfff77780000110f00000004082041000000200000003001800400000100000000a6c736380000032f100000003bdfff7b80000015f00000001bffff7d80000115f111110000000029014000000010000000012be95f00000222f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,46),(2,27)] 0 43 55 0x120000006fbffff6000000115f111200000077bff7f6000000011f000000102123040000002000000279cc4f3000000025f120000007bbfdff6800000012f10000007dbffdf7c00000112f40000007ebfffd7e00000015f0000002000810200000000000005f3f7ef5f00000124f0000000000080500000000000007f9ff7f2f80000121f1120000007dafffb5f80000015f300000077b7ffb7000000112f1211111111144400000071a61e35c00000215f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,46),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,46),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_46 : checkOwnerSeed 28 46 = true :=
  Free.cover_seed r28 (by decide) top28_46

set_option maxHeartbeats 0 in
abbrev top28_47 : Free.Cover 28 (Cert.seedSt 28 47) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,47),(2,27)] 0 0 44 0x10000007e77ff77f00000014f10000000414106040000020000007b63ef16b00000024f20000007f7bffd7f00000012f310000006f7dffb7f00000011f20000007f7efff7700000015f0000001000000400000020000006f7f7ff3f00000022f120000007f7fbfb7d00000015f0000000400000100000020000007b7fdff6f00000022f0000000408002040000020000007b77efd7b00000024f0000000100000040000020000007e7ff7f7b00000022f40000007f7ffbf7d00000012f220000007f3ffdf7e00000012f1140000007d7f7ef7b00000015f2120000007f6dff77d00000012f210000007f77ffb3f00000012f4110000003f7bbfd7f00000012f10000004002000000000020000003f7df7e7f00000022f110000003f77ffb3f00000015f0000000040810040000020000001f3f7ef5b00000024f0000000400200000000020000000b7fdff6f00000022f21000000057feff7700000012f21000000027ff7f7b00000012f1000000017efff7d00000212f13000000004102000000001000000003ef9f7c00000222f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,47),(2,27)] 0 44 55 0x110000003f7fcff0000000111f110000005f7fcff4000000111f0000000000800400000010000006f7f7ff2000000022f1000000000040060000002000000776fbff1000000022f110000000008102100000020000007b33efd6800000024f0000000000100080000020000007d7feff7400000022f110000000000a00000000020000007e7f57f7a00000022f120000007f3fff97f00000015f20000000202010100000020000007d5dfee6f00000025f220000003f6fff77f00000012f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,47),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,47),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_47 : checkOwnerSeed 28 47 = true :=
  Free.cover_seed r28 (by decide) top28_47

set_option maxHeartbeats 0 in
abbrev top28_48 : Free.Cover 28 (Cert.seedSt 28 48) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,48),(2,27)] 0 0 49 0x40020000010000007e7ffbf7c00000022f21100000076bbfdf7e00000012f10000007edffef7e00000012f130000007eeffdf7a00000011f100000008122040800000000000076e5dbb7600000224f20000007efbffd7e00000012f110000006efdffb7e00000011f20000005efefff7e00000012f2141140000005ebf76f5a00000014f0000000004000220000020000007efbbff5c00000025f20000007effdff3e00000011f20000005effeff7e00000015f20000007efff7f7a00000012f1110000007e5dfbf7e00000014f20000007ebffdf7e00000012f20000007cfffef7e00000015f0000000090000000000020000007e6fff77e00000022f10000000a182031800000200000074a7df86600000024f0000004448108040000020000003ab7ef57a00000024f0000000224090020000020000007cdbf6e7c00000024f000000088102804000002000000367efd73a00000024f1110000001efbef75e00000015f220000000affdff6e00000012f00000002041000000000200000004fbeff7600000022f200000002fff7f7a00000012f100000000ffbff7c00000211f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,48),(2,27)] 0 49 55 0x11130000003e7efdd0000000014f10000005efefff4000000012f0000000000800400000020000006eff7ff2000000022f00000000004022000000200000076ffbfd5000000022f1110000007adffde7800000015f00000044318c63000000200000038ce7394c00000023f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,48),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,48),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_48 : checkOwnerSeed 28 48 = true :=
  Free.cover_seed r28 (by decide) top28_48

set_option maxHeartbeats 0 in
abbrev top28_49 : Free.Cover 28 (Cert.seedSt 28 49) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,49),(2,27)] 0 0 50 0x20081040000020000007cdff7e7800000022f1000000040024000000002000000796fdbf7c00000022f20000007dbffdf7c00000012f10000001001408100000020000006ddeaf76c00000024f20000007defff77c00000012f10000007df7ffb7c00000012f20000007dfbfff5c00000015f1110000007cfdfbf5c00000014f2300000075feffd7c00000011f0000001000000400000020000006dff7ff3c00000022f0000007dffbff7c00000011f00000008100040800000200000075efdfb7400000024f20000007dffeff7400000012f0000000100000040000020000007cfff7f7800000022f20000007d7ffbf7c00000012f120000007cbffdf7c00000012f0000000020000400000020000007ddffef3c00000022f110000005dfbff77c00000011f00000008142000800000200000075ebdfb7400000024f10000007dfbffd7c00000012f30000004002000000000020000003dfdfee7c00000022f0000000128009000000020000003cd7ff63c00000025f0000000040810100000020000001dbf7ef4c00000024f110000000dfdf7f6c00000015f100000005ffeff7400000012f41111100000000f5ebd7800000214f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,49),(2,27)] 0 50 55 0x100000008202410000000200000035dfdae0000000025f140000005dfefff0000000012f11140000006ddfbf66000000014f00000000004002000000100000075ffbff5000000022f300000000002001000000200000079ffdff6000000022f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,49),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,49),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_49 : checkOwnerSeed 28 49 = true :=
  Free.cover_seed r28 (by decide) top28_49

set_option maxHeartbeats 0 in
abbrev top28_50 : Free.Cover 28 (Cert.seedSt 28 50) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,50),(2,27)] 0 0 52 0x100000071fffff7000000310f11111100000013fffff5000000310f000000002000040000002000000618fecb1000000025f100000079ffbff7800000011f0000000021084200000000000007adef7b5800000123f0000000000200100000000000007b7fdff6800000122f110000007bdffef7800000012f30000007beffdf7800000011f1130000003020060500000020000004bd6e972800000025f11120000007bff7fe7800000011f11121320000007bdef7b5800000113f1111111100000012009004800000100000068cf6673000000022f20000007bf7ffb7800000012f20000007bfbffd7800000012f0000000021084200000000000007bdef7a5800000123f220000000004202100000020000002bfb5fd2800000022f10000001bffff75800000115f10000000bffdff6800000112f111111100000003ff7fe7000000011f11131100000003fffff5000000310f00000001294725000000215f = true := by decide +kernel
  have h2 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,50),(2,27)] 0 52 55 0x120000003bfdffe0000000012f10000005bffdff4000000112f0000000084210000000010000006b7bdef6000000023f = true := by decide +kernel
  have h3 : Free.Cover 28 ([(3,50),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,50),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed28_50 : checkOwnerSeed 28 50 = true :=
  Free.cover_seed r28 (by decide) top28_50

set_option maxHeartbeats 0 in
abbrev top28_51 : Free.Cover 28 (Cert.seedSt 28 51) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,51),(2,27)] 0 0 55 0x100000037fff7f0000000015f11100000057fbbbf4000000015f100000073fffff7000000010f100000075ffeff7000000012f12100000076eff777000000012f1121000000776fefe5000000015f11111200000077dfff73000000114f00000057cefe77000000012f00000042008421000000000000035ef79d6000000122f00000077effdf7000000011f1111111300000077f7ff97000000112f00000000004001000000200000014f7b396000000025f12200000037fdffe7000000012f12200000000004002000000200000067ff3ff1000000022f1111100000044000080000000200000033fbd777000000025f1100000077bffdf7000000012f00000077fffef7000000015f00000020040000000000100000057fbff77000000021f200000000200100000000200000077d7feb7000000022f000000058010900000002000000727fef47000000025f00000077ffffe7000000010f100000037dffff3000000015f1100000017efeff5000000015f100000003ffff76000000014f00000007bffff6000000014f1111100000003be9df4000000012f = true := by decide +kernel
  have h2 : Free.Cover 28 ([(3,51),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover (Cheap.HC.of h1) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,51),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h2
  exact h2

theorem seed28_51 : checkOwnerSeed 28 51 = true :=
  Free.cover_seed r28 (by decide) top28_51

set_option maxHeartbeats 0 in
abbrev top28_52 : Free.Cover 28 (Cert.seedSt 28 52) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 5 [(3,52),(2,27)] 0 0 55 0x20000002ffff770000000114f0000002fffff70000000010f110000004ffdffb4000000111f1100000067dffef6000000012f111000000021002420000002000000658fecb0000000025f0000006bfffff6000000010f10000006dffeff6000000012f20000006efffff4000000010f120000006f7f7fe6000000015f20000006fbffdf6000000012f20000006fdffff2000000015f100000000020a4000000000000006ff5f5b6000000121f20000006ffbffd6000000012f10000006fbdfff6000000015f120000006fff7fd6000000110f30000006dffbff6000000011f22200000067efdfb6000000014f20000006dffeff6000000012f0000000084210000000000000006f7bd6f6000000123f11200000067fffef6000000015f20000006fffff56000000110f10000006dffffb6000000015f110000006ffffdd6000000214f0000006fffff96000000110f0000006ff9fd96000000111f120000002fff7ff2000000012f110000000ffdffb4000000111f = true := by decide +kernel
  have h2 : Free.Cover 28 ([(3,52),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover (Cheap.HC.of h1) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 5) (st := [(3,52),(2,27)]) (q := 17) (rest := [23,11,13,5,7,19]) rfl)
  rw [Free.seed_map] at h2
  exact h2

theorem seed28_52 : checkOwnerSeed 28 52 = true :=
  Free.cover_seed r28 (by decide) top28_52

set_option maxHeartbeats 0 in
abbrev top28_53 : Free.Cover 28 (Cert.seedSt 28 53) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,53),(2,27)] 0 0 55 0x10000000081020000000020000001f3efdf0000000024f1210000004bfff5f4000000015f100000040102044000000200000017eddfb0000000024f10000005bffdff4000000012f110000005dff6ff4000000012f4110000005ebdfbf4000000014f20000005f7ffbf4000000012f20000005fbffdf4000000012f20000005fdffef4000000012f0000000020001000000020000005fcfffe4000000025f10000005ff7ffb4000000012f10000005ffbeff4000000015f220000005efdfbf4000000014f0000005ffefff4000000012f220000005fbf7ef4000000014f200000057ffbff4000000012f20000005bffdff4000000012f20000005dffeff4000000012f111110000000000004400000020000005df3f6a0000000024f10000005fdffbf4000000011f20000005fbffdf4000000012f20000005dfffef4000000015f11110000004fdfbe74000000014f10000005ff7ffb4000000012f10000005ffbffd4000000012f0000004002000000000020000001ffdffe4000000022f1310000000fef7ff0000000012f = true := by decide +kernel
  have h2 : Free.Cover 28 ([(3,53),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover (Cheap.HC.of h1) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,53),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h2
  exact h2

theorem seed28_53 : checkOwnerSeed 28 53 = true :=
  Free.cover_seed r28 (by decide) top28_53

set_option maxHeartbeats 0 in
abbrev top28_54 : Free.Cover 28 (Cert.seedSt 28 54) [23,11,13,5,7,17,19] := by
  have h1 : Cheap.hRange 28 6 [23,11,13,5,7,17,19] 6 [(3,54),(2,27)] 0 0 55 0x11111110000001bcf6de0000000015f10000002fff7ff0000000012f1100000037ff3ff0000000012f10000003bffdff0000000012f110000003dffef70000000012f20000003efff7f0000000012f0000000000048000000010000003f7ffb70000000022f20000003fbffdf0000000012f10000003fdffef0000000012f120000003feffd70000000012f10000003ff7ffb0000000012f2120000003dfbf7e0000000014f20000003ffdffe0000000012f20000001ffefff0000000012f30000002fff7ff0000000012f200000037ffbff0000000012f210000003bdfdff0000000012f10000003dffeff0000000012f210000003ef7f7f0000000012f110000003efdfbf0000000014f110000003f7efdf0000000014f2110000001fbf7ef0000000014f1110000002fdfbf70000000014f20000003ff7ffb0000000012f10000003ffbffd0000000012f10000003ffdffe0000000012f = true := by decide +kernel
  have h2 : Free.Cover 28 ([(3,54),(2,27)].map (Fast.decS 28)) [23,11,13,5,7,17,19] := Cheap.node_cover (Cheap.HC.of h1) (Cheap.CC.zero (N := 28) (U := [23,11,13,5,7,17,19]) (m := 6) (st := [(3,54),(2,27)]) (q := 19) (rest := [23,11,13,5,7,17]) rfl)
  rw [Free.seed_map] at h2
  exact h2

theorem seed28_54 : checkOwnerSeed 28 54 = true :=
  Free.cover_seed r28 (by decide) top28_54

theorem r30 : ownerRemainder 30 = 23 :: [11,13,5,7,17,19,29] := by decide

set_option maxHeartbeats 0 in
abbrev top30_0 : Free.Cover 30 (Cert.seedSt 30 0) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,0),(2,29)] 0 0 27 0x10000000000001bffdffe012f111110000000000000debf7ee014f110000000000001effdf7e015f10000000000001f7ffbfe012f10000000000001fbff7fe011f0000000000001000408020000000000000fdfbf7e024f20000000000001feffff6015f20000000000001ff7fffa015f20000000000001ffbfffc015f0000000000001ffdfffe015f20000000000001ffefff6012f2220000000000001fbf7efc014f100000000000008100040200000000000017efdfbe024f10000000000001fff6ffe015f10000000000001fbff7fe011f10000000000001fdffbfe011f1111000000000000088100042000000000000177ea9f8024f210000000000001dffeefe015f20000000000001fefff7e012f20000000000001ff7ffbe012f20000000000001bfffdde014f0000000000000004000220000000000001ffbfddc022f4110000000000001fdd7fee012f1110000000000000102041020000000000000efdcbe6024f110000000000001ff7effa015f211100000000000017ef3ffc012f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,0),(2,29)] 0 27 59 0x800420000000000000fff7ffa022f111100000000000000100280200000000000017e73d7c022f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,0),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,0),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_0 : checkOwnerSeed 30 0 = true :=
  Free.cover_seed r30 (by decide) top30_0

set_option maxHeartbeats 0 in
abbrev top30_1 : Free.Cover 30 (Cert.seedSt 30 1) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,1),(2,29)] 0 0 25 0x110000000000005efbf7fd012f20000000000005f7ffbfd012f20000000000005fbffdfd012f10000000000001000408120000000000004ddfbf7c024f10000000000005feffdfd011f0000000000000080500000000000000005f772ffd221f20000000000005ff77fbd012f20000000000005ffbffdd012f121120000000000005cedfbf5014f1220000000000005fbf7efd014f200000000000057ffbffd012f2111120000000000005bff07fc012f0000000000005fffeffd015f20000000000005efff7fd012f10000000000005fdffbfd011f22120000000000001f7efdf9014f10000000000005fdffefd012f0000000000000010800020000000000005fef7f7d022f20000000000005ff7ffbd012f1111100000000000048000004200000000000013b5efd9024f0000000000004002000020000000000001ffdffed022f10000000000005ffefff5012f210000000000004fff7ff9012f130000000000001ffd7ffc014f0000000000000480200020000000000001b7e5ffc022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,1),(2,29)] 0 25 59 0x2001020000000000001ffdffec022f1111100000000000004028201200000000000049fc64fc025f200000000000004008000200000000000053ff3ffd022f111210000000000005bf7afcd014f10000000000000004081020000000000005dfbf6ed024f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,1),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,1),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_1 : checkOwnerSeed 30 1 = true :=
  Free.cover_seed r30 (by decide) top30_1

set_option maxHeartbeats 0 in
abbrev top30_2 : Free.Cover 30 (Cert.seedSt 30 2) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,2),(2,29)] 0 0 23 0x12000000000000debffdfb012f11112000000000000cfdfbd7a014f2000000000000dfeffff3015f2000000000000dff7ffbb012f220000000000005ffbffdb012f211120000000000005efcfbf3014f12000000000000cfff7ffb012f22000000000000d7ffbff9012f11121000000000000d7afdfab014f3000000000000ddffeffb012f1000000000000d7fff3fb014f000000000000004000010000000000000ddbff7fa121f1000000000000d4fff7fb012f1000000000000dfdffbfb011f2000000000000dfbffdfb012f11000000000000dfd7fefb012f2000000000000dfefff7b012f1000000000000dff7ffbb012f111111111000000000000dfbfff5b114f1000000000000da57e31b014f111000000000000dbdffdeb015f11000000000000df7efff3012f111111110000000000005effffe9110f0000000000005fb27ae9014f111111111000000000000049fbd7a014f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,2),(2,29)] 0 23 59 0x1110000000000005ffbbfd8012f210000000000009ffdffea012f11000000000000ceff7ffb012f113000000000000d7f7bff9012f1000000000000d9ffeffb012f111111000000000000d9f66f9b014f211000000000000080020401000000000000d5efdfbb023f110000000000008dafedfb012f111000000000000dcfffe7b015f1000000000000df7ffbfb012f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,2),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,2),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_2 : checkOwnerSeed 30 2 = true :=
  Free.cover_seed r30 (by decide) top30_2

set_option maxHeartbeats 0 in
abbrev top30_3 : Free.Cover 30 (Cert.seedSt 30 3) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,3),(2,29)] 0 0 15 0x80000022000000000001d7ffbff5022f1411111111110000000000008020401020000000000000b9d05c6025f13000000000001df7feff5011f11000000000001d6ff73f7014f13000000000001d6fff377014f000000000001defff7f7012f2000000000001df7ffbf7012f10000000000015feffdf4214f10000000000015feffdf7011f120000000000004200200020000000000019dfddef6025f1000000000001dfefff77012f22000000000000dff7ffb7012f1000000000000c004400020000000000011ffabfd7022f11000000000000003400022000000000001ddcbfee5025f000000000000100080001000000000000cfff7ff3022f111111110000000000005ca67ef5014f1111110000000000000f5fb776014f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,3),(2,29)] 0 15 32 0x4002020000000000015ffbffd4022f1100000000000196ff7bf6014f1200000000000196fffb76014f10000000000019fdfff76110f110000000000000201118000000000000019ccee676222f11000000000000002040812000000000001cfdf9f74024f1000000000000001020402000000000001d7efdf37024f1000000000000000020012000000000001dbbfdff6022f1111000000000001ddfc6ff7012f2120000000000001080084020000000000014e7fb737025f000000000000010004002000000000001de7ffbf7022f2000000000001dfbffdf7012f000000000000010401002000000000001dedbfef7022f2000000000001dfefff77012f11000000000000080004042000000000001c7f7f3f3025f24000000000001df7bff77111f20000000000015f7bffd7012f220000000000019ffdffe7012f000000000001dffefff7012f212000000000001cffb7ff3012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,3),(2,29)] 0 32 59 0x1111000000000000dff7bbb0012f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,3),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,3),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_3 : checkOwnerSeed 30 3 = true :=
  Free.cover_seed r30 (by decide) top30_3

set_option maxHeartbeats 0 in
abbrev top30_4 : Free.Cover 30 (Cert.seedSt 30 4) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,4),(2,29)] 0 0 17 0x2000000000003dffeffe7012f22000000000003cfff7feb012f22000000000003d7ffbfed012f120000000000039f7fdfef114f1000000000000040000012000000000003d37fdfe6022f2000000000003ddffefef012f22111000000000002ddfbf7a7014f2000000000003df7ffbef012f2000000000003dfbffdef012f1000000000003dfdffeef012f21000000000001dfefff6f012f000000000001000800001000000000002dff7ffaf022f411111111000000000001d9d66fc7014f1000000000001dffeffe7012f21000000000000cfff7feb012f3310000000000000c006800100000000000013fd976d022f110000000000000008000410000000000000132008820000000000001ec4ef62035f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,4),(2,29)] 0 17 59 0x1000802000000000001dfefff60022f1000000000000000a00402000000000002dfd5ffa8022f1111111110000000000010008000010000000000025ff7ffac022f10000000000015ffeffe4312f00000000000356ad5aa4214f0000000000008002000020000000000031ffdffee022f000000000000000080042000000000003cfff7feb022f000000000000000040022000000000003d7ffbfed022f22000000000003dbffdfee012f1000000000000000048002000000000003ddffa7ef022f1000000000003defff7ef012f211000000000002df7f7bef012f000000000000002002012000000000003df9ffdee022f1000000000003dfdffeef012f222000000000003d7efdfaf014f22000000000002dff7ffaf012f220000000000035ffbffcf012f20000000000039ffdffef012f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,4),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,4),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_4 : checkOwnerSeed 30 4 = true :=
  Free.cover_seed r30 (by decide) top30_4

set_option maxHeartbeats 0 in
abbrev top30_5 : Free.Cover 30 (Cert.seedSt 30 5) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,5),(2,29)] 0 0 15 0x21110000000000075effaf5f015f12000000000000000050002000000000007dbff8fde022f21000000000007ddf7efdf012f2000000000007defff7df012f10000000000008102400820000000000035efdbbd7024f00000000000000c000002000000000007df3ffddf022f4112000000000006dfbf7edd014f1000000000005dffbff50311f1000000000005dfefff5f012f41111000000000003d7ef9f9f014f10000000000004002040020000000000039ffdfacf022f12000000000001dffeffd6012f11000000000000001040002000000000000cfef3fdb022f1111110000000000005fb76ecd014f1120000000000001bffdfde012f10000000000000008000420000000000001ef5df5a025f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,5),(2,29)] 0 15 32 0x10000000000075ffbffdc012f11110000000000038fffffce210f0000000000079ff9fbce012f21111000000000007cfcfbf5e014f222000000000005d7ffbfdd012f22000000000007dbffdfde012f11000000000007dddfefdf012f2000000000007defff7df012f220000000000075f7fbfdf014f110000000000004000040020000000000071f7f9adf022f122000000000007dfbf7edd014f21122000000000007cf9fbf5e014f2221000000000003d7efdf9f014f2421000000000006dff7fe9b012f40000000000075ffbffdf012f222210000000000075efdfbd6014f1000000000006040202012000000000001dbbcfdde025f22000000000007cfff7fdb012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,5),(2,29)] 0 32 59 0x83020402000000000003d7cfdf80024f1111110000000000004000009020000000000059ba5ef40024f2111111110000000000001204090000000000000048d32c698225f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,5),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,5),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_5 : checkOwnerSeed 30 5 = true :=
  Free.cover_seed r30 (by decide) top30_5

set_option maxHeartbeats 0 in
abbrev top30_6 : Free.Cover 30 (Cert.seedSt 30 6) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,6),(2,29)] 0 0 13 0x2211200000000000ddbe7ef9f014f400000000000fdefff7bf012f1200000000000fdf7ffbb7012f41000000000007dfbffdbf012f00000000000400200000200000000000bdfdffebf022f21100000000000ddfefbf3f012f0000000000000030080010000000000009004020220000000000074fcbf59d032f11000000000001020508002000000000002d9f2f7af024f11000000000001dfdeffb7012f000000000000100090001000000000000cfff6fbb022f10000000000004fffffbd210f11110000000000000f3f7ebd014f30000000000000400200020000000000001affdfbe022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,6),(2,29)] 0 13 30 0x1200000000000fcfff7fbb012f00000000000000004022200000000000fd7ffbf9d022f1200000000000fdbffdfbe012f100000000000fddffefbf012f11400000000000fdeeff79f012f100000000000040010204200000000000f9f76fdbb024f11200000000000edfbf7f9f015f000000000008181040812000000000007c7cfbf3e024f21000000000004080020002000000000003d76fdfbf024f200000000000edff7ffbf012f2111000000000007cffbf7bd015f00000000000040000010200000000000f9ffdffaf022f00000000000fdffeefbf014f200000000000fdffeefb7012f200000000000edfff7fbf015f000000000008102000852000000000007cfdfbf3a024f4211111000000000000040000013000000000001dbffdfb6122f1000000000000deffdfbb111f00000000000bd667df33014f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,6),(2,29)] 0 30 59 0x1000000000007dfffef80215f1100000000000002800000200000000000bdd5ffea0022f100000000000cdff7ffb0012f11111200000000000dcfff7fb0012f1111000000000005dffeff90312f200000000000cd9b36680214f1100000000000ed7f7ffb8012f100000000000200040020200000000000d5fbbff9c022f11100000000000081004080200000000000f1cff9e3e025f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,6),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,6),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_6 : checkOwnerSeed 30 6 = true :=
  Free.cover_seed r30 (by decide) top30_6

set_option maxHeartbeats 0 in
abbrev top30_7 : Free.Cover 30 (Cert.seedSt 30 7) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,7),(2,29)] 0 0 13 0x300000000000002000800200000000001fddffe77e022f100000000001fdefff77f012f41200000000000081024008200000000000f5ef9bb57024f21000000000017dfbffd7f012f00000000000400200000200000000001bdfdffe7f022f00000000000100080020100000000000edff7ff1f022f1000000000005dffbff50311f0000000000079fffff5e210f1111111130000000000059a37675b014f10000000000004002200020000000000039ffddd6f022f1000000000000000020041000000000001dffedf73022f1000000000000110080001000000000000ceef7f7b022f100000000000057fbff7d211f11100000000000057fcbf7d012f0000000000000400204010000000000001bffdf3e022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,7),(2,29)] 0 13 31 0x1111000000000008048102042000000000017187efc7a024f2300000000001fcfff7f7b012f400000000000000004002100000000001ed7ffbf7d022f22240000000000001affff7e214f00000000000edbffdf7e012f100000000000008001100200000000001fd57fee7f022f4200000000001f5efff77f012f100000000000040110204200000000001f9f6e7d7b024f200000000001fdfbfff5f015f2200000000001bdfdffe7f012f200000000001ddfefff7f012f00000000000100000040100000000001edff7ff3f022f22000000000017dffbff7d015f122200000000001f5efdfb77014f41200000000001ddffaff77012f2200000000001fcfff7f7b012f00000000000008000002200000000001fd7ffbf7d022f4111112000000000008408002012000000000013936ddd36024f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,7),(2,29)] 0 31 59 0x11400000000000fdfbf7e00214f000000000000004002002000000000017dfbffd40022f100000000001b5ffbff60311f1100000000000000380100200000000001b5fc1fe60022f4200000000001d9fffdf70014f1000000000004052a102020000000000099ad1ef50024f00000000000014080040200000000001ecbf7ff38022f00000000000008040020200000000001f57fbff5c022f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,7),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,7),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_7 : checkOwnerSeed 30 7 = true :=
  Free.cover_seed r30 (by decide) top30_7

set_option maxHeartbeats 0 in
abbrev top30_8 : Free.Cover 30 (Cert.seedSt 30 8) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,8),(2,29)] 0 0 7 0x100000000000b414cd68010000000000041eb3283c320f1111112300000000000052002800200000000000b097594ba025f1111111111111110000000000058d32c699215f111000000000003dfffeeef014f120000000000004010200020000000000029debc6e7024f111000000000001dddefef7012f000000000000100080001000000000000cfff7efb022f00000000000008005000100000000000057ffaefd022f0000000000000400200010000000000001bffdefe022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,8),(2,29)] 0 7 23 0x200000000003fdfbffedf015f200000000003bdfdffeff012f00000000000200000080200000000003ddfeffe7f022f2412200000000003d9bf7eedf014f300000000003fdffbfe7f011f2200000000003f9ffdfeef012f200000000003fdffefef7012f42200000000001fcfff7efb012f2200000000003fd7ffbefd012f4141111300000000000fdf7fdebf014f200000000000040800000200000000003a176f56b7024f111100000000003fd6ffea7f015f4200000000001fdefff6ff012f12100000000003dd7fefaff015f441111200000000001f9f6eecfb014f1000000000017dffefe40312f141200000000001fdfdffe6f014f120000000000020000003020000000000118fdfbe4e024f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,8),(2,29)] 0 23 59 0x100000000001000400000000000000000fdfbf7e00224f100000000002fdffefe80212f1000000000037dfffeec0215f00000000000080204000200000000003b5fdfbee0022f41100000000000084081020200000000003d5bf72e50024f100000000000200080040200000000003cdfb7feb8022f300000000000014040020200000000003f4bfbfe5c022f21110000000000010000a00020000000000369ffb4efc025f00000000000000008004200000000003fcfff7efb022f1300000000003fd7ffbefd012f11300000000003fdbefdefe012f21200000000001fddffceff012f00000000002000000800200000000001fdefff6ff022f00000000002048010204200000000001f977efcfb024f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,8),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,8),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_8 : checkOwnerSeed 30 8 = true :=
  Free.cover_seed r30 (by decide) top30_8

set_option maxHeartbeats 0 in
abbrev top30_9 : Free.Cover 30 (Cert.seedSt 30 9) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,9),(2,29)] 0 0 12 0x11200000000000142040011200000000007e9cfbe5ec024f411200000000007fd7f7f9ff114f00000000006fdf57f9ff012f100000000000400200000200000000003bdfdfdcff022f00000000000200100006200000000001ddfeffd79022f00000000000100080000200000000000edff7fdbf022f2000000000006ddfffddf210f11000000000007dfbff5df114f30000000000008014008010000000000075debd557022f0000000000004002000010000000000039ffdfdef022f1000000000001dffefdf7012f3000000000000100080002000000000000cfff75fb022f1110000000000000040a12810000000000004fbf14d5024f300000000000006002002100000000000019bfddfc022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,9),(2,29)] 0 12 27 0x2111113000000000007dbfffdd7110f100000000005fd9afecd7015f22000000000001000408002000000000002ddfbf5ef123f00000000003fddffedef012f112100000000007fde7fed3f015f00000000001000000400200000000006fdf7ff9ff022f2000000000077dfbffdff012f2112232000000000077cddfbd6e014f2200000000007ddfeffd7f012f3200000000007f9ff7fcff011f100000000000080000020200000000007f5f7bfddf022f2200000000007bdffdfdfe015f200000000007fdffefdf7012f1200000000007fcfff7dfb012f2200000000007fd7ffbdfd012f41111111222000000000008102004002000000000063c5cad89d024f00000000004006000000200000000003fd9ffedff022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,9),(2,29)] 0 27 59 0x2081000200000000003fddf7ec00022f1100000000000100012000000000000005edbf6dd00222f11100000000004200010080000000000002dddeeed00222f0000000000425294a50020000000000358d6b58c0023f00000000000000200100200000000007bdfdffce0022f100000000000008100080200000000007dd7e7fd70022f400000000000000080040200000000003edff7fdb8022f100000000005f5ffefd00312f11000000000044010a0418200000000001b5ed5b9e4024f210000000000079fffddde114f00000000000000020010200000000005f9ffdfdce022f323300000000007fcbff7deb012f00000000000000004002200000000007fd7ffbdfd022f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,9),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,9),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_9 : checkOwnerSeed 30 9 = true :=
  Free.cover_seed r30 (by decide) top30_9

set_option maxHeartbeats 0 in
abbrev top30_10 : Free.Cover 30 (Cert.seedSt 30 10) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,10),(2,29)] 0 0 9 0x300000000000000005000100000000000400200000200000000003bdfdfaaf7032f44111100000000001fdeffdb7f114f00000000000810214001200000000000746de1b7e024f300000000000100080000200000000000ed7f7fbbf022f2000000000007d5fffbdf214f0000000000008004000220000000000000000025010000000000075dfbf98d032f2310000000000039efdfbef012f1130000000000010001020010000000000005efcf9f7024f0000000000001000c0001000000000000cfff3bfb022f114100000000000000c8004800000000000005f16f8b5122f0000000000000400200010000000000001bffdbfe022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,10),(2,29)] 0 9 23 0x220000000000f7dfbff9ff012f0000000000081000408120000000000f7cfdfbb7e024f211220000000000fbd7e7dbbf014f220000000000efdff7fbfb015f30000000000ffdffbfb7f011f30000000000ff9ffdebfe314f30000000000ff9ffdfbef012f220000000000ffdffefbd7012f44241111120000000000000040010020000000000005fbf7afd124f0000000000020001000020000000000d457ea2bf5025f220000000000ffd7ffbbfd012f100000000007fdffbd800311f44411330000000000001fdfdbfe211f00000000003b9befdbbe012f110000000000ffdbffe9ff015f100000000008102050010200000000007eddf8f3ef024f411111122300000000000000201001200000000005f9c5ae8ba024f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,10),(2,29)] 0 23 37 0x40000000000efdfffeb80215f21100000000008000c010400000000000067df33eb80225f111110000000000010000900000000000000fadafd6960225f410000000000008408102020000000000ed5bf76bd0024f4230000000000f6dff7fbb8012f1120000000000ff5ff9fbdc012f10000000000001002001020000000000ff8dfdfbee022f0000000000000000800620000000000ffcfff7bf9022f2430000000000ffd7ffbafd012f00000000008000002001200000000007fdbffdbfe022f2214111300000000001fddfffa7f114f100000000007ed9eaf36f014f220000000000dfdefff3ff012f20000000000efdf7ffbff012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,10),(2,29)] 0 37 59 0x100000000001200489000000000000006ddbb76800224f200000000002081020000200000000001f5efdfa00024f450000000000d7dfffeb00010f111410000000000dfd7ffbb00012f10000000000c7cf9f3a00214f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,10),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,10),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_10 : checkOwnerSeed 30 10 = true :=
  Free.cover_seed r30 (by decide) top30_10

set_option maxHeartbeats 0 in
abbrev top30_11 : Free.Cover 30 (Cert.seedSt 30 11) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,11),(2,29)] 0 0 10 0x1112000000000077dfbfb5ef012f00000000000480200020100000000003b5fdff6df022f42100000000001ddfeef77f012f1100000000000408912000100000000000bd76ad7be024f110000000000008204000010000000000071df9f7df022f0000000000004002000010000000000039ffdf7ef022f12000000000000dfff77f7014f000000000001dffe77f7012f11111100000000000008009400100000000000057f423fa025f111000000000000001401a800000000000005ecaf655122f1111110000000000001fb5d7ec111f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,11),(2,29)] 0 10 23 0x220000000001f7dfbff5ff012f50000000001f7dfdfe7c0314f12122320000000001f5cfd7b76e014f211120000000001df4fefb7f7015f220000000001fedff7f7bf012f421200000000017eddfbf7ef014f130000000001ff9ffdf7ef012f20000000001ffdffef7f7012f14120000000001bfddff77ff110f11220000000001ef55b776fd014f24220000000000efd7ffb7fd012f00000000001000408000200000000016fdfbf5400323f1110000000000421084010800000000001bdcf6bd6f7122f3200000000017f1befd7be012f12200000000013fddffe7ff012f410000000000ff8ffff3fe214f20000000000ffcf7ff3ff214f30000000000ef9f7fd3ff012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,11),(2,29)] 0 23 34 0x500000000017ddffef400114f110000000000210802108010000000001dcd7bde770022f11100000000003dcffff6f0214f300000000017dd6abf670012f0000000001fedfff77f8014f0000000000000008004010000000001fedff777b8022f2130000000001f75ffbf7dc012f20000000001fb9ffdf7fe014f1100000000003f8ffff6fe214f30000000001ff9ffde6ee012f2330000000001ffcfff76fb012f21220000000000ffd7efb7fd012f210000000000081000408110000000001f7cbdfb77e023f2300000000017fdb5fd7fe012f222111111100000000017ac9f975ef014f20000000001dfdefff7ff012f220000000001efdf7ff3ff012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,11),(2,29)] 0 34 59 0x1111110000000000444000200020000000000b09bf7c000024f11000000000003060400002000000000178d9ebf400024f10000000000008004000010000000000004210100020000000001bf19ebe600032f110000000000040001010000000000001dbdedef600222f0000000000000080040020000000001efdf7ff380022f10000000001f7dffbf7c0114f20000000001f7dfbbf5c0012f120000000000400400000020000000001bbdbdff6e0022f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,11),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,11),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_11 : checkOwnerSeed 30 11 = true :=
  Free.cover_seed r30 (by decide) top30_11

set_option maxHeartbeats 0 in
abbrev top30_12 : Free.Cover 30 (Cert.seedSt 30 12) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,12),(2,29)] 0 0 11 0x410000000000efdf7febff012f41000000000002000000802000000000008004008501000000000065dfbfa52f032f300000000000400200000100000000003bdfdfeefb022f00000000000200100000100000000001ddfefef7f022f00000000000100080000200000000000080220000100000000000e5fd5efbf032f1110000000000018c30c6182000000000006538729c3125f110000000000005002000020000000000038ffdedaf022f1000000000001d7efeff7114f11000000000000010000041000000000001d2feeff3022f1000000000000100080001000000000000cfff6efb022f000000000000088040001000000000000577faffd022f111111110000000000001e5e4f7c111f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,12),(2,29)] 0 11 23 0x220000000003f7dfbfedff012f440000000000210042008410000000003ded79def7b023f1113000000000108100040a120000000002d747cf2756024f220000000003fddfefef7f012f44220000000003bcdff7efbf012f220000000003ff5ffbefdf012f44300000000037f9ffdefef012f20000000003ffdffeeff7012f0000000002011000000420000000001fecfff6ffb022f111120000000000081020008120000000003f7cf86af6e024f1410000000003ff9fffcffe114f150000000003efdf7fcfff110f1150000000003efdfff4fff110f00000000007fdfffcdff314f13220000000001020408080020000000000f193654536024f20000000000ffdfefe7ff115f200000000012001a0000020000000000dfde4fe7f7022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,12),(2,29)] 0 23 34 0x20000000000000410008020000000002fddbefef70022f410000000003fedffeeff8314f000000000188020c08182000000000266ddb2e7e0024f4130000000003ef5ffbefdc012f242111140000000000019dffeff6212f30000000002030101a08020000000001549eaa4f54025f130000000000080020408120000000003f7cfd7af7a024f2222200000000000fd7ffefbf214f0000000000010080000020000000001ead76fcfbf024f223300000000037fdbffcf7e012f2110000000000090000000020000000003b6ddfb6fff022f0000000002008000408020000000001ff5effaf7f025f230000000000001f7feffe110f0000000003efdf7febfe012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,12),(2,29)] 0 34 59 0x1ffdfffe000215f0000000002ffdfffe800215f211111100000000017adafd6c00215f0000000003bfdfffee00215f20000000003dfdffeef00212f0000000000010080040020000000003eedf7feb80022f00000000000408c0020020000000003f3d73fedc0022f0000000001008805402000000000002fb57faafc0222f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,12),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,12),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_12 : checkOwnerSeed 30 12 = true :=
  Free.cover_seed r30 (by decide) top30_12

set_option maxHeartbeats 0 in
abbrev top30_13 : Free.Cover 30 (Cert.seedSt 30 13) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,13),(2,29)] 0 0 7 0x41111111121120000000000004200010020000000000039931dc98025f50000000000071fffdfdc214f112000000000007d7ffdbdf014f140000000000000200008520000000000075dfb9a52022f43110000000000039f7cdfef012f14000000000001dbffddf7014f3000000000001dffedcf7012f110000000000004081020020000000000008f7ed5fb024f11110000000000000002008020000000000005fbd5e3d024f10000000000001dffdffe115f300000000000019ffdbfe012f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,13),(2,29)] 0 7 16 0x441220000000007ef5fbf5efd014f10000000004081020008120000000003f7cf9f9f7e024f41444111222000000000004000002402000000000231dbf7c98d024f4110000000001ffcfffc7ff114f0000000000000088000020000000001dfde77c7ff022f0000000000180080400020000000000e7df7f9bff022f1200000000007fdbff5dff114f2000000000008004000012000000000077dfbb5df6022f42100000000000401020081200000000003b5cfd9e7e025f141400000000000fdfffdb7f210f00000000001d5fefdb7f012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,13),(2,29)] 0 16 28 0x22211120000000005f3d3ebdfbf014f21200000000008000400020200000000077ddbbedddf025f0000000000400000100020000000007bfddffcfff022f42211210000000006bf5edddbf7014f42411400000000007fdf7fddfe315f20000000007df1f3eddfb014f111140000000007efdfbf5e7d014f0000000000040000010020000000007fbdfdfdeff022f220000000007fddfefdf7f012f0000000001020400102020000000006fddbf7cfdf024f4100000000008102000810200000000037eddbbd7ef024f0000000000021084000010000000007bdcf79de00022f220000000007bf9ffddfef012f4420000000003f7dffedff7012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,13),(2,29)] 0 28 41 0x10000000006ffdffbd800211f400000000000000408000000000000076fdfbf5c00224f40000000007bfdfffce00215f10000000005dfdeffd000112f11140000000000100800010000000000005cbd7af5e00224f1410000000000081c00000020000000007e7c3bf5e80024f210000000000000040120020000000006f7dfbfc5c0022f20000000007fbdfffcfe0215f10000000000000010008020000000007fddfafdf70022f0000000000a002040810200000000075eddfbd7e8024f221211111111111100000000001f5ffbdf7c011f0000000000000400020000000000001f808fc447c225f000000000000000a809020000000007ff9ff55f6e022f2420000000007ffcfff57ff114f20000000004ffcfff5ffb012f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,13),(2,29)] 0 41 59 0x410000000002ffdffbc000211f40000000005ffdfffc000215f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,13),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,13),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_13 : checkOwnerSeed 30 13 = true :=
  Free.cover_seed r30 (by decide) top30_13

set_option maxHeartbeats 0 in
abbrev top30_14 : Free.Cover 30 (Cert.seedSt 30 14) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,14),(2,29)] 0 0 11 0x10000000000100080004110000000000efdf7bbbbe022f000000000008004000001000000000077dfbfbdff022f300000000000400200000200000000003bdfdf9eff022f42411113000000000001000402201000000000002c7dbbc5e024f100000000000110080000100000000000ecef7bfbf022f4312111230000000000020408100020000000000058b56ad5a124f4310000000000039efdbfef012f30000000000008001000010000000000015ffebff5022f000000000000100880801000000000000cff73f7b022f11110000000000000010004010000000000005faf3eb5024f310000000000001dffbff6111f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,14),(2,29)] 0 11 20 0x213000000000ffedbf7bfbf012f42000000000204010200812000000000df3def9bf7c025f444300000000077f9ffdbfef012f4111000000000400000000080000000000bffdffcbff7122f130000000000820040002020000000007795bbcbdde025f000000000a001000000420000000005ffcfff3ffb022f4450000000007efcfff9fff110f1111112322200000000022408900044200000000059b420f0782024f0000000000400200000010000000003bfddffafff022f320000000001dfdbffb7ff210f230000000000200100000010000000001dfd2ffb7dd022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,14),(2,29)] 0 20 32 0x21120000000007ff5fff9ff8115f213000000000400000900842000000000bbf5ef49b30024f0000000008200402001020000000007df9bfdbfee022f44000000000fffcfff3fdf110f3000000000000000004402000000000dffcfff3bbb022f000000000100010000022000000000effd6ffbffd022f222000000000f7fdbff9ffe012f23000000000fbfddffafff012f212000000000fdfceffb7ff012f44000000000fffd77fbffe110f1000000000fefd77fbbff012f22000000000ff7dfbfbdff012f22000000000ffbdfdfbeff012f22000000000010000800042000000000fcfdfe7bff3025f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,14),(2,29)] 0 32 59 0x1440000000007efdfbf0000214f4000000000bffdffea000212f1000000000dffdfffa000215f1000000000effdfffa800215f111141000000000040002000000000000000f1f57cfa800225f43000000000ebfdffbbe00211f4000000000fdfdfffaf00215f000000000400000100000000000000befdffebf80222f000000000000004002002000000000ff7dfbfbdc0022f1000000000200089020402000000000df9d76f9fa0024f4210000000004101060018000000000003e5cf9f3e70224f22242000000000ffed7ffbbf8014f0000000000000308004020000000001eed4f7bfb8022f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,14),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,14),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_14 : checkOwnerSeed 30 14 = true :=
  Free.cover_seed r30 (by decide) top30_14

set_option maxHeartbeats 0 in
abbrev top30_15 : Free.Cover 30 (Cert.seedSt 30 15) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,15),(2,29)] 0 0 12 0x40000000000200100000010000000001cfdeff77ff022f4411110000000000408102000810000000000a65edd6af7024f12000000000008004010401000000000077dfbd6dbd022f300000000000400200000200000000000000100200100000000003bdfcf7cfb032f00000000000208100100100000000001dd7ef7e7f022f000000000009025903001000000000006dda67cbf022f1000000000004c8860000100000000000317796fdf022f0000000000004006000810000000000039ff97fe7022f4000000000001dffe7ff7012f3000000000000024012000000000000000cdbf6dfb122f1200000000000040000200100000000000017ff3dfd022f10000000000000082004010000000000001f7d3fbe025f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,15),(2,29)] 0 12 22 0x23000000001ffbdfdf7eff012f42000000000002000000803000000001ffdd7ef7f7f122f4122000000001dfbd5ee5fbf014f000000001ffedff77ff8214f43000000001ffedff37fbf012f000000001000804000202000000000fff5fbb7fdf022f441332000000000000000000a02000000001fbf5efd7b17024f42000000001bffdffe7ff7012f50000000007ffdbff3fff115f000000000100084000022000000000effd3bf3ffd022f441130000000001ff9fff57ff114f20000000000001fff5ffe315f00000000040002011000100000000020000444432200000000017bd99a02cc032f30000000000400200000810000000003bfddff6f77022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,15),(2,29)] 0 22 35 0x2000000001ffbcfff77e0014f000000000000012003202000000001ffbcedf7cc0022f2150000000017fddfef7ff0010f3000000000010080040002000000001f6d97ef3f70022f1000000000000000804402000000001ffeddf77bb8022f000000001000400400242000000000fff1ffb7fd8022f0000000018000002041020000000007ff9ffd7bee022f213000000001dffcfbf7ffb012f223000000001effd7ff3ffd012f000000000080000020012000000001f7fdbff5ffe022f000000000040000010002000000001fbfddff6fff022f211310000000004000200010020000000019efdcf77e7b025f4000000001fffde7f7ffd010f3000000000010000006002000000001fefde7f79ef022f22000000001ff7dfbf7dff012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,15),(2,29)] 0 35 59 0x3440000000000208500000020000000017cf5abf4000024f4000000001bffdffe6000212f11000000001cffdffb7000211f0000000008100040000000000000016efdfbf7800224f4000000001f7fdfff6c00215f000000000000020010002000000001fbfddff6e00022f1000000001fdfdfff6f00215f4140000000017efdfbf7e80214f000000001004084002002000000000ff3d7bf7dc0022f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,15),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,15),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_15 : checkOwnerSeed 30 15 = true :=
  Free.cover_seed r30 (by decide) top30_15

set_option maxHeartbeats 0 in
abbrev top30_16 : Free.Cover 30 (Cert.seedSt 30 16) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,16),(2,29)] 0 0 11 0x100080000010000000000efdf7efbff022f0000000000084040000010000000000779fbefdff022f00000000000408a20001100000000003bd75cfefe022f00000000000100200000200000000001200900020100000000000cdf4eff5f032f00000000000006c00320100000000000fd93efc9f025f111111111140000000000005ffeffd5212f0000000000025000280020000000000050fc287c1125f1111000000000001050282811000000000002cadc656e025f1110000000000008142042010000000000015e98f3d7024f30000000000001000c4001000000000000cffe3bf3022f00000000000008005000100000000000057feaffd022f3100000000000017feffde111f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,16),(2,29)] 0 11 20 0x425000000003bffdbf6ffff110f3000000001ffedbf6ffbf012f423000000002fff5ffaffdf012f0000000008004000001020000000037ff9ffcffef022f000000000200100002042000000001dffcffe7dfb022f43000000000100084000022000000000e7fd7bebff9022f441450000000007f7dffecfc0314f411150000000006ffdffcdfff010f132120000000000a1008402002000000000402d760d837024f111122320000000000401030000820000000002bdcbc6e7c3024f4130000000001dfdefef7df012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,16),(2,29)] 0 20 32 0x2000000001000002400202000000002ffd5fdaffdc022f0000000008000002005020000000037ff9ffcffae022f2100000000040c002040812000000003be3cfdabf7e024f441121343000000000100020000002000000003cfbd5ced8bf024f00000000280610020a0120000000017f9cbfcf5fe025f00000000294a5094a52920000000016b58d6a5ad6023f4442123000000001faf5efcfbf7014f23000000003fefdf7efbff012f23000000003ff7dfbefdff012f22000000003ffbdfdefeff012f33000000003ffddfeaff7f112f2000000000204080020c02000000003dfbd7eadf3d024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,16),(2,29)] 0 32 59 0x4000000001bffdffe0000212f311111111000000003667df32c000215f340000000039ffdffef000212f4000000003effdffee800215f000000000000040020002000000003f7fdbfedc00022f4000000003bbfdffefe00212f4000000003bdfdffeff00212f000000000000008004002000000003fefdf7efb80022f000000000000004006002000000003ff7dfbef9c0022f2000000000100802001002000000003ebb5fdefee0022f420000000007fddffedff0114f3000000000180140c52202000000001e3dcbf28cd0024f15000000003efedffcfff8010f3300000000018002140a502000000003e7eddc8f428024f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,16),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,16),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_16 : checkOwnerSeed 30 16 = true :=
  Free.cover_seed r30 (by decide) top30_16

set_option maxHeartbeats 0 in
abbrev top30_17 : Free.Cover 30 (Cert.seedSt 30 17) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 0 21 0x34343322333000000007bde97adef4b112f1000000003ffbdff40000214f000000003fffdff5ffff116f445000000007f77dff9fc00113f33335000000007effdfe9ffff210f5000000000effdff9bfff210f322000000005b5ed7a9af7b112f3000000003effdffcffff110f4000000001effdffd7fff110f4000000000effdffdbfff110f20000000003ff9ffdeffe313f30000000003ff9ffdefef111f40000000001efdffdf7ff115f23300000000007f9ffdfdef111f20000000000011840104c300000000001e47bdef30222f1400000000000fdffdfb7f214f300000000001f5efdfb77113f5000000000009dffdffb0213f33400000000000fdbfdff3f014f3200000000000fdfedffbd014f00000000000040000010000000000000f9ffdbfaf221f300000000000400000001000000000000bdffdfebe223f3340000000000005ffdffbc213f00000000000cd3adae39112f230000000000039ffdffef111f3440000000000011efdfbf6212f30000000000019ffdffe7111f3333000000000000d7bdef7b112f22 = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 21 27 0x22413000000001effdbfd7fff210f33000000000f2201e4403c00000000050c9ca193d43125f44423000000007ff7ddfdfbc0314f24000000007fff9dfdffbe310f34000000007fffdcfdfffe315f35000000003fffddf5ffff215f3340000000000ffddfdfaff113f3333000000006ad694b56b4b112f33333333000000007bded6bdef7b112f1000000003ffbdf7c0000214f000000003fffdf7dffff116f0000000004610c0000003000000003b9ed3bc0000222f000000003fffdfbdffff116f4443334000000007fffdf9dfffe315f5000000007effdfd5ffff210f30000000000408100040810000000003bf5eddebf7222f33000000006aded7956f7b112f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 27 34 0x45000000007ff5dffcffc0113f432000000007ff9d7fdfff0213f43340000000000fddffdebf0313f300000000006ddffdfdf0214f4000000000019dffdff70213f000000000400020000002000000007bd0d4bde970122f2000000003ffedffdfff8116f1000000003fff4ffc0000115f000000003fff5ffdfffc116f2000000003fff9ffdfffe116f224422000000000200000080003000000007df7cffd7fc0121f000000000200000080003000000007dfecffd7ff8121f5000000007fff8ffdffde110f0000000008420084210800000000077bdc779def7122f1111000000007fffcff5ffdf110f0000000008420084210830000000037bdcf78def7122f0000000002000000800430000000005ffcffd5ffb121f20000000001ffcffdf7df110f40000000000ffcffdf3ff114f400000000007fcffdf5ff114f400000000003fcffdf6ff114f00000000000000008004200000000000fcffd7fbb121f4000000000003cffdffee214f4000000000001cffdfff6214f10000000000000ffdffde110f0000000029a68534d0a6015f224000000007fffd7ddffef110f3000000000fefd7fdbfff214f33000000000c004001001800000000072fb97dcbee5121f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 34 43 0x3140000000001040820400020000000072fb97dca000121f4000000007cffdffdf000210f42000000003dfbdffdf000215f3000000006dffddfdf000014f434000000000802010400001000000006479dcf13000222f000000005effdffd0000110f420000000076ff9ffdf800211f5000000007efbdfedf800213f4000000000421084010002000000005a5e97ada800122f000000004001020400003000000002f7eddf98000123f5000000007f6fdffddc00010f5000000007f77dfbdfc00011f115000000003b7fdffcfc00311f00000000037fdffdec00314f00000000007fdffdf800115f0000000008021100400000000000067654cfca800225f433000000000021000010002000000007b9ed7bdee00122f4000000007edfdffdff00110f3000000007fafdffdfa00314f33340000000007efdffddb80314f3000000004e2000251000200000000318ed798cf00122f2000000003ff7dffdffc0116f4334333000000007bdad7bdef60112f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 43 59 0x3bffdffc0000311f3300000000001098c000002000000003bce473c0000122f000000004461086000002000000001b9ed79d0000122f40000000004210a4000002000000006bdad5bd8000122f40000000004290840000020000000073d6d6bdc000122f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,17),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 1) (st := [(3,17),(2,29)]) (q := 11) (rest := [23,13,5,7,17,19,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_17 : checkOwnerSeed 30 17 = true :=
  Free.cover_seed r30 (by decide) top30_17

set_option maxHeartbeats 0 in
abbrev top30_18 : Free.Cover 30 (Cert.seedSt 30 18) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,18),(2,29)] 0 0 11 0x4000000000018009100001000000000067df6afbff022f00000000002008000800200000000001806c000801000000000047d13bf57f032f00000000000440208000100000000003b9fdb7eff022f00000000000204100000100000000001ddbebff7f022f1111111200000000000f9cabf71f111f30000000000000010100020000000000004083800010000000000071f686fdf032f10000000000004002020110000000000039ff9f9ee022f0000000000000c0300001000000000001d3f8fff7022f000000000000100280001000000000000cff97ffb022f100000000000008024018100000000000057e9bfe5022f0000000000001dfbfffe115f1111111131000000000000102040802000000000000080001420000000000000050a1428134f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,18),(2,29)] 0 11 19 0x8004000001010000000077ff9ff9ffef022f4422000000000004002000001000000003bfbdfdaebf7022f44115000000001fbfdff97fff110f32220000000004201000000020000000013cfcfb176dd024f45000000000fdfd7fbbfff110f2000000000effd7fbbffd012f4311300000000007fdffbdd7f211f222000000000080040000012000000000110108a0400100000000064f4b50d956032f420000000003bfddfbefff012f4413112200000000000008002000200000000010280000400100000000007455bbd1ee034f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,18),(2,29)] 0 19 31 0x80010020010200000000f7ff8ff9ffee022f300000000020000008004100000000fdffcffb7f7b022f4230000000005ffd7fbdfff210f3000000000100100040122000000005effc7fb97ed022f230000000005ffdbfbdfff210f300000000ff7fdbfbdffe012f23400000000ffbfddfbeffe012f444441140000000000ffd6fbfbff014f200000000db3f1ef9fbf7014f00000000001000000400200000000ffefdf7bfbff022f2200000000fff7dfbbfdff012f40000000080040000010020000000077fbdfdbfeff022f42200000000bffddfebff7f012f42300000000dffedff3ffbf012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,18),(2,29)] 0 31 47 0xbfffdffa0000215f400000000ddffdffb0000010f11200000000deffd7fb0000012f1100000000d5ebd7ab0000214f100000000010080000000200000000eebf5ffb8000022f400000000b7ffdffbc000215f4400000000faffdffae000012f44114400000000ed7bdef3b000213f000000000a140850a000000000000f4ebd7ab5800224f00000000400000001000000000000bf7fdffbec00225f400000000febfdffbfe00211f400000000fedfdffbff00211f00000000400000001000000000000bfefdffbef80225f1141000000008400102048802000000007bf7cecb3340024f2300000000bffbdffbefe0215f223000000002005002000002000000009ff8dfcbff70022f200000000200000080040200000000dbfedff3ffb8022f2400000000ffff5fdbfff8115f00000000101008000024200000000efaf57dbffd8022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,18),(2,29)] 0 47 59 0x2102041800002000000005efddbe00000024f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,18),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,18),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_18 : checkOwnerSeed 30 18 = true :=
  Free.cover_seed r30 (by decide) top30_18

set_option maxHeartbeats 0 in
abbrev top30_19 : Free.Cover 30 (Cert.seedSt 30 19) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,19),(2,29)] 0 0 10 0x5000000000067dff7fdc0214f1000000000000000010402000000000077dfb7edbf022f00000000000402200000200000000003bddd7feff022f00000000000200100000100000000001ddfe7ff7f022f300000000000040100000100000000000e9fe7ffbf022f344000000000007dff7ff5b214f20000000000008804020a100000000000557f3f954022f0000000000004002000010000000000039ff5ffef022f1000000000000040100001000000000001dbf2fff7022f000000000000100080001000000000000cff77ffb022f1111111111100000000000000808040000000000000008304418200000000000046003300135f10000000000000400200010000000000001bf79ffe022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,19),(2,29)] 0 10 17 0x4442000000003aefdff6fff7012f3000000000280101000052000000001d7fcfe37ffa022f000000000100080001021000000000effd7f7befd022f44150000000003ffddf7dfff115f11111323223200000000022408910044200000000059a54060381024f0000000000400200000010000000003bfddf7efff022f0000000000200100000010000000001dfdef7f7ff022f44111120000000000000200010010000000000010100808020000000000ecc4f6727b035f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,19),(2,29)] 0 17 28 0x1100000001024400102040200000000fdbbd767dfbd024f00000000008000002201200000001ff7fdbf7ddfe022f4300000001ffbfddf7efff012f00000000002000000800200000001ffdfdef7f7ff022f4300000001ffefdf77fbff012f222200000000fff7dfb7fdfe012f443000000017ffbdfd7feff012f411200000001028408002060200000000dd7bd7e71f9b024f00000000100080008020200000000efff5ff37fdf022f44411130000000006ffdff5dfff110f22222000000000000100040002000000005fbf4ea583f5024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,19),(2,29)] 0 28 41 0x40000010000000000001faffdff6f800222f0000000000400c002000200000001ff3fd3f7dc00022f1400000000200083020400200000001dfbd5cb5fa00024f2400000001bfdfdff7ef00215f00000000040000010000000000001fbefdff6ff80222f00000001000200400200200000000fff5dfb7fdc0022f11300000001060008112040200000000f9fbd7a6d6a0024f000000004000001000c0200000001bffddfe7ff30022f00000000c6308c6318c020000000139ce5394e738023f200000000100010040020200000001efbf4ff3ffdc022f241100000000122001816684200000001adcd9c76997a024f24100000000420000008004200000000bcffcff77fdb022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,19),(2,29)] 0 41 59 0x400000000fbffdff00000212f4000000013fffdff40000215f00000001bfffdff60000215f4400000000110088040000000000001caff57f20000222f00000000000090240000200000001efff4fd38000022f00000000402840020000200000001b7d79ff5c000022f400000000004100000000200000001fbbedff6e000022f1200000001fdffcff77000012f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,19),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,19),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_19 : checkOwnerSeed 30 19 = true :=
  Free.cover_seed r30 (by decide) top30_19

set_option maxHeartbeats 0 in
abbrev top30_20 : Free.Cover 30 (Cert.seedSt 30 20) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,20),(2,29)] 0 0 21 0x14500000001ff77dfe7ffc0214f4500000000ffffdfa7ffff115f2200000000dff6dfa7fdbf012f00000000084210802108100000000f7bdcf6bdef7023f000000004002000000802000000003ffddfedff7f122f000000000210842008421000000003def5bcef7bd023f000000000080000000020000000001f7fdfef7ffd125f50000000003ffdfefa000210f5000000000fdf5fefbffc110f20000000007ffcfefbfff210f40000000007dfdfef9fff110f33000000000bff4fef9def111f20000000000020000008000000000003fddfefef7f122f4200000000017fdfeff7fd115f24111400000000007f5fefddff211f220000000000011808c0461000000000076c3a61db0022f200000000003fdfeffefd115f0000000000084200842100000000000179def7b5e123f00000000000fdfefffbf010f21111000000000000010842002000000000003dee7bdcf123f0000000000039e6ff7cf015f000000000000108421001000000000001cf6bdef7023f30000000000005feffffb016f210000000000001fefff7e112f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,20),(2,29)] 0 21 27 0x2200000003dfffdbefff7f015f1000000037fefddec0000111f4444200000002fffbddefffe0110f211113333333000000034bb9c9673d2e015f4200000003ffdfdeeff7ff012f212200000001fffddf6ffff0215f320000000000c006003001100000001bf2dd96fcb7e022f000000008421080210841000000037bded7adef7b023f1300000003fdffdfcfe000015f400000003feffdfcbf800311f200000003efbfdfcffe00110f300000003fff7dfcfff80015f100000000400000000080100000003bffddfcfff70022f1100000000421084010842200000001bdef5bc6f7bd123f000000000004000001002000000003ffbdfcefeff122f000000000004000001002000000001ffbdfcf7eff122f2112200000003ecb1dd863fb2015f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,20),(2,29)] 0 27 33 0x2241400000000fffedfebffb8310f33300000000ffde9febd3f8015f2300000003ffbf5fefee00115f30000000001484200842020000000006b51def5bd0322f4400000003fbfd5fefdde0211f00000000204000020408300000003dfbf5eedfbf4124f400000003ffff5faffefc110f40000000001ff5feff5fc211f30000000000000000220000000000000035fefddec221f300000003febd5eaff5e8016f22400000003fffd9fefffb0310f30000000007ff9fefbffe210f3300000001ff7d9fefb7fc015f2330000000000c006003001100000003fd3fc9ef4ffa022f2221400000003ffffd7afffef110f33300000000010000004002200000002fcf7c7af3df9022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,20),(2,29)] 0 33 38 0x222300000003fbdfdfebe000114f2131100000000081000408100000000003f7cfdf8f7e00323f5000000007f5fdfedff00214f43400000000001fdfebfe00311f0000000331d98fcc7e00212f00000000028000420000200000003fd6fdfadff80025f21300000002fff7ddefffc0010f13300000002561290858480000000000a9a54d2a6940222f22243000000004002000000802000000002001000800401000000031bf8dfc6fe20032f2200000000401084210000300000003bded5bcef000023f4422400000003fffddf6fffb0310f112000000007ffddfedffe0115f120000000000fddfeffbf0110f100000002f929df253be0015f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,20),(2,29)] 0 38 47 0x100000000108002000000200000003af7fd5ee0000025f1000000039fffdfae0000110f11114000000010008004000001000000029af5d7ae0000222f400000003ef7fdfef8000014f14400000001ef7bdee78000013f4400000000122091048000000000003e1df4eea4000222f400000000022011008000200000003f9dfceee6000022f24500000003fcffdfebf000311f1500000003bdffd7eff000014f500000003fdffdfcfe000115f4000000000084010800002000000000d7bdee7b000322f0000000008004002000000000000370fb97ccb000222f14000000001effdfeb7800311f00000002020040600800200000001fcfb9f8f7000025f211111500000000177fdfef7c00210f300000002000040000800200000001d77b1aef6400025f300000003f7bfddefc000112f00000000081000408000000000003f7addfaf7e00324f500000003ffbfdeef7e00110f500000003ffbfdf6f7e00110f000000000084010802001000000000f3bdee7bc00323f300000003f7bdde6fbc00016f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,20),(2,29)] 0 47 59 0x100000001bbffdfe00000311f00000001fbffdfe00000311f100000001bbff5fe00000111f100000002001000000000300000000ffefdf680000022f00000002fbffdf680000015f000000027fffdfe80000314f3000000023fffdfec0000314f11111000000037fffd6ec0000110f5000000027fffdfac0000314f000000023af5d7ac0000212f = true := by decide +kernel
  have h7 : Free.Cover 30 ([(3,20),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 5) (st := [(3,20),(2,29)]) (q := 17) (rest := [23,11,13,5,7,19,29]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed30_20 : checkOwnerSeed 30 20 = true :=
  Free.cover_seed r30 (by decide) top30_20

set_option maxHeartbeats 0 in
abbrev top30_21 : Free.Cover 30 (Cert.seedSt 30 21) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,21),(2,29)] 0 0 11 0x41220000000000408102000820000000000af5ed5fbd5024f4000000000008004000001000000000073df9ffdff022f300000000003bdfdffeff012f00000000000202100000200000000001dddcfff7f022f300000000000edfdfffa8214f1300000000000edfd77fbf012f30000000000075fdfffcc214f3110000000000040002010420000000000035dd9bedb022f0000000000004202000010000000000039dddffef022f40000000000000001002010000000000019fdeffd7022f110000000000008200204020000000000004081020010000000000000d1eddbb034f10000000000005ddbfffd114f400000000000009004000100000000000054dfbfbd022f0000000000000400210020000000000001bdfdefe022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,21),(2,29)] 0 11 17 0x444000000003f7fdfd6ffff110f2000000003befdfd6fff7012f4222000000001dffcfdf7fbb012f440000000003ff5fdfafff114f000000000100080002022000000000affd7dfadfd022f4140000000007ff8fdfdfff114f140000000007ff9ddfdfff114f1322000000000014000447222000000000769c9d888dc022f320000000000400206000020000000003bfdd59effe022f30000000000200510000020000000001df9acff7ff022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,21),(2,29)] 0 17 26 0x4300000000014000005000200000007feafdddfabff022f00000001204080020408200000006dfbf5eddfbf7024f444440000000000fedf5ffbff011f00000005ddefdf5ffbff012f424423200000003f7ef9f9f7efd014f44200000000000005000000200000003bffddacfff7f022f4500000001dfffdf97ffff010f00000000200100000040200000000dffedf97ffbf022f44142200000000efef1fdbbfdf012f44443000000007fff5fddfff8015f1112322000000000000020018002000000005daf545de376024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,21),(2,29)] 0 26 34 0x242200000000001ddfdfff60214f00000000100010400000200000007afbdcf8fff70022f42111000000030a248512c288200000004f5525a893d50025f00000000100000040020200000007efff5fdbffdc022f100000004210802108420300000003def79d4f7bde122f500000007dfff9f9ffffe010f23300000000708000001100200000007877f9f1deaee022f42424221200000004fbf6cfdfbf76014f300000000010000004002200000007feffd7dfbbfd022f00000000421000010840300000007bdef5bdef7bc122f100000000008000002001200000007ff7f5b9fdffe022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,21),(2,29)] 0 34 59 0x100000003feffdfc00000211f400000005bfffdfd00000215f41111100000000280000000000000000002d7af5e980000224f1000000077bffdfdc0000212f200000007bbffdfde0000212f100000006deffdfd80000311f1111111000000068f9f57cf0000215f4300000007eeffdfdb8000211f200000007b7ffdfdfc000215f400000007fbffdfdee000012f4400000007bdffdfdfe000215f00000000a002040810002000000075efddbd7e800024f5000000007f7fdf9dfc00114f000000000e0050018000000000007f17f8fdc7c00222f00000000200089024400200000007dfbf56ddba00024f2400000007bfdfdfdfef00215f41300000007feefdfdbff00211f2400000001400000400200200000002bff7df9efdc0022f2300000004085081428400000000003d7ab5e9d7ae0224f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,21),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,21),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_21 : checkOwnerSeed 30 21 = true :=
  Free.cover_seed r30 (by decide) top30_21

set_option maxHeartbeats 0 in
abbrev top30_22 : Free.Cover 30 (Cert.seedSt 30 22) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,22),(2,29)] 0 0 20 0x100000001dfbfdfb70000114f00000001dfffdfb7ffff110f000000008421080210840000000007bded7b9ef7b123f1000000007befdfbde000314f4000000005fdfdfbdff00210f5000000007efedfbdfff8110f3000000005fffd7bdffff210f322000000007bded7bdef7b113f25000000003f7fdfbaffff110f0000000008100200408010000000017efddbabf7f026f44220000000017efdfbf7efd114f43000000000ff7dfbfbdff112f0000000000020000080030000000007f5dfbfd7c0221f30000000007f7dfbfddff112f420000000001ffdfbfeff7115f0000000000210802108010000000001dcd7bde770222f210000000000001fbef7fe114f0000000001fddfbff7f6111f0000000000210802108400000000000ded7bdeb7b123f2232122000000000017cf9fbf7e013f100000000000108021004000000000001ed7b1ef7b222f400000000000fdfbfdf7f115f500000000001bdfbff77f010f2300000000001ddf97d77a111f000000000008000002000000000000007dfbffdbf122f23000000000003dfbffdef112f000000000000010042102000000000001deb7bde7022f000000000000002028050000000000001df97d7f2121f2230000000000001fbff7fe111f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,22),(2,29)] 0 20 28 0x420000000fbfffd7bffeff015f50000000dffdfdbbfff00110f1000000003000020000c020000000fcfdfd9bbff3f025f230000000fefbfddbffe00114f300000000208104082041100000007df3ed9b7cfbe022f0000000040080000000030000000f3ff7debc0000120f20000000f7fffdebffffd010f440000000200100000000000000000dfdefdf3ff000122f50000000fbffddf3ffff0110f3334000000000001df3ffbf7112f0000000ef9fddf3fbbe7015f444144411322312200000000008800110002200000007ec30dd861fb0025f0000000000b000060002200000003ff4fdfa9fffd025f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,22),(2,29)] 0 28 39 0xb001802801600200000004ffa7dd3fe800022f450000000ffbdfdfbee000312f11500000001fbdfdfb7ff00010f40000000efb9fdf37fb00215f410000000201000880440020000000dfaefd73ebb80022f30000000cc003980073002000000033ff447be8cc0025f0000000084210802108000000000f7bdad7bdef60123f2222300000007fff5dfbfffc0215f2300000007fffddbbffff0215f3333300000007e9f1dbbbe1f0111f223300000007ffeedfbddff8015f250000000ffffe5fbffef8110f330000000510820000082000000000a6f7c5fbfb7d4121f2223330000000002001000800410000000ef5f78fbd7dea022f420000000f7fffcfbffdff015f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,22),(2,29)] 0 39 51 0x20400c0800000200000009fbff1f200000025f50000000cfbffdfb00000312f20000000dfbdfdfb00000312f10000000cffcfdfb00000215f0000000020000400000020000000edfffdbb80000025f5000000077fffcf800000115f420000000777ffdfb80000016f20000000fbfffdfbc0000016f410000000fd7ffdfbf0000110f1110000000080100000000030000000f5fefddbf0000021f100000000010842000000300000003def79daf0000023f10000000ec777d8ae0000215f0000000002020200000020000000fedfdddbf8000025f0000000100300006000000000000ef7cfdfb9c000225f30000000ffbffdfbfc000016f15000000007dffdfbde000115f0000000100200004000000000000efdcfdfb9f000225f40000000408100000800010000000bf6efdf3f7800324f0000000100010008080010000000efefecf37f000026f0000000210040108400020000000de77bdeb78000123f3330000000200000310000020000000df777dcafb800026f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,22),(2,29)] 0 51 59 0x1003000000000000000006ffcfdf800000225f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,22),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 5) (st := [(3,22),(2,29)]) (q := 17) (rest := [23,11,13,5,7,19,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_22 : checkOwnerSeed 30 22 = true :=
  Free.cover_seed r30 (by decide) top30_22

set_option maxHeartbeats 0 in
abbrev top30_23 : Free.Cover 30 (Cert.seedSt 30 23) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,23),(2,29)] 0 0 11 0x30000000000efdf7ffbff012f341220000000000090024000010000000000569f5afdf9024f11200000000000a020500022000000000015dd6afef5025f000000000002c0100000100000000001d1f6fff7f022f00000000000100080010200000000000edf77ffaf022f4111111310000000000005f7bffdd112f1000000000000002100800000000000004081020401000000000003870e1c18234f000000000000c002800020000000000031f7d7fef022f1000000000001df7efff7012f000000000000100080001000000000000cf7f7ffb022f111120000000000005f3f7ef8014f0000000000000c0020001000000000000137fdffe022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,23),(2,29)] 0 11 19 0x42000000001100800000a0100000000eeef5f7bff57022f442420000000010000060200010000000067ff9f1dc7ef022f42000000002000004080101000000001bffdf3e7fe7022f4232000000001dffcf7f7bfb012f222000000000500080000231000000000affd77fa7cc022f0000000004000001000020000000003dfdf7edf00322f140000000007ff8f7fdfff114f11222200000000000000408000100000000024489100440200000000059a422e53aa034f41140000000003bfdd6fcfff012f3220000000001dfde7ff7fe012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,23),(2,29)] 0 19 26 0x2423400000017efbfdd7fefbf012f20000001020408202040820000000fdfbf5c7cfbf7024f220000000100080020020010000000efff7df1fb9ff022f4000000006fffdf5dffff110f000000000400000002001000000048006020021012000000037bf9dd5ddcfe032f444441500000003f7ffdd6fffff110f1212220000000002040102008120000000339cb9c65ce72025f200000000000088000000100000000200100100040200000001dffe5767fdbf032f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,23),(2,29)] 0 26 33 0x222213000000003ffedf7dfff8210f1100000014208a10450820200000001df30cf1877c8025f22210000000000075f7fefdc314f0000001febff5f7bffdc012f22224114400000000003f9f7ffdfe015f300000001200c002200002000000164f539b5c7dfa024f3400000017ffffce7fffdf110f300000002040a0020408120000001dfbf5ce5fbf6e024f0000000001000000400220000001ffeffd77fbffd022f0000000084210802108410000000f7bded33def7b022f0000001000800000200120000000fff7fdb3fdffe022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,23),(2,29)] 0 33 43 0x22140000000efbff9f7ee000012f430000000480240101000000000001b79dbde5ef000222f40000000a8002040810002000000157efddb776800024f440000001fbf7fdf7fec00215f0000000040000000100000000001fbfbfdf7fee00225f2240000000004180001060000000001cfbc7df3ef900222f250000001fffeedf77ff80114f0000000202000000040020000001df9eedf7ffb80022f30000000b000008440200200000014fff7d73bddc0022f222400000000003bdf7feee0211f0000001d7ffbdf5ffee0012f110000001ffffd9f7fff70010f1330000001240180010008020000000dbfe51f6dbf50022f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,23),(2,29)] 0 43 59 0x400880400000020000000bff77db000000022f00000000004082000000200000017ffbf5d400000022f1111111111140000000b972e5c200000214f10000001dffefdf700000012f110000000408110240000000000001ab76edd380000224f2111110000000040100008000000000000f3e67df300000225f10000001fbfffdd7e0000314f30000001fbffddd6e0000012f10000001ddfffcf700000114f2110000000fdfffdf3f0000110f0000000000100001000000000001cdbe7df3e0000222f0000000000008004000020000001fefff5f7b8000022f12111440000000000100008000000000000fb667df33c000225f = true := by decide +kernel
  have h7 : Free.Cover 30 ([(3,23),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,23),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed30_23 : checkOwnerSeed 30 23 = true :=
  Free.cover_seed r30 (by decide) top30_23

set_option maxHeartbeats 0 in
abbrev top30_24 : Free.Cover 30 (Cert.seedSt 30 24) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,24),(2,29)] 0 0 10 0x18084000002000000000067d6bffdff022f400000000000400300000100000000003bcecffeff022f100000000000200104100200000000001ddeef3e7f022f1100000000000100080000200000000000012042000100000000000eccf39f3f032f412000000000005defeffdf014f10000000000000008405010000000000075ef29f8f022f0000000000004002000010000000000039efdffef022f1000000000000008080001000000000001de7e7ff7022f0000000000001000a0401000000000000ceff5fbb022f40000000000000040812010000000000005cbf7edd024f10000000000000400200010000000000001affdbfe022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,24),(2,29)] 0 10 19 0x100080000020100000000efff5efbffdf022f34000000000421084010840000000007bded6b9ef7b122f0000000000020000800020000000028004009001a10000000057dd1ef07fe5032f22000000000400000000081000000003bffdefeff75022f12000000000200100000241000000001dffceef7fd3022f4311222000000000080800000082000000000b774edfbf56024f3420000000007ffdeff5ffd210f20000000004084000000010000000000c10410084120000000001361aef57ba032f10000000000440200000010000000003bbdcf7efff022f30000000001dfdefff7ff012f420000000000100080000410000000000edde7ff9fb022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,24),(2,29)] 0 19 26 0x10000001fbfffdc000000314f44300000017ffbfdcffefff012f0000000080000000000200000001f7fffce7ffffd220f2410000000000001e7fffbe114f0000000200100000040010000001dffefce5ffb7e022f400000001000c0000420020000000efbf3debfbdff022f44222000000008084040001002000000073f79dadefcf7022f4200000001fff7deefffc0115f00000000404200000080200000003beb5deefff7f022f500000001ddffdef70000214f442300000000000fdef7ff3f214f00000000000000004002200000001d3fedef7bfbd022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,24),(2,29)] 0 26 35 0x80001020010020000003f7ffbcedffee0022f20000003fbffddefe0000314f20000000210840008421010000003def795ef7bde0322f331000000000005deffdfd0211f00000000002810008140200000037bf954eef7e10022f3000000086000800800402000000379ffe5ef77fb8022f0000000010000004026020000003fefff5efbfd9c022f20000000008000002001420000003f77ff9efdffea022f110000000204080020428120000003dfbf7cadf3d7e024f4414131130000003efdf3d6efcdbf014f22330000002fff7fdaffdffe012f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,24),(2,29)] 0 35 46 0x2141110000002000800044000000000001b976edcbb0000224f140000003fefff5efb8000012f0000000000004002000020000003ff7ff9efdc000022f340000000000500000000020000003fdbafdefee000022f21114440000000040080481100020000003ebde3d26cc000024f00000028000008004000200000017feffd6ffb800022f0000000040000000100000000003fbf7fdeffec00225f200000008000002001800200000027ffbfdcffe600022f2230000000008005003000000000003ff1df8efc7f00222f0000000208030080840020000003df7ecde7f7b80022f2230000000c000000020000200000032fff7debdfdc0022f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,24),(2,29)] 0 46 59 0x11111110000001eaf9f56000000215f10000000000800400000020000002fff7fd8800000022f13300000003001800000000000000034fbe7de000000222f0000000080204000000020000003b7fdf9ee00000022f140000000c003040c00000000000031e7cf9e300000224f00000010060c0c10000020000002ef9f3d2e80000024f2110000000428008040000000000002b57af5ebc0000224f0000002001a50a04000020000001fbe5ad4fa0000024f = true := by decide +kernel
  have h7 : Free.Cover 30 ([(3,24),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,24),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed30_24 : checkOwnerSeed 30 24 = true :=
  Free.cover_seed r30 (by decide) top30_24

set_option maxHeartbeats 0 in
abbrev top30_25 : Free.Cover 30 (Cert.seedSt 30 25) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,25),(2,29)] 0 0 8 0x300000000001fddfffb7b210f3200000000000200101000200000000001dddefea5f022f00000000000100080000200000000000eddf7ffbf022f2000000000007dd7ffedf214f0000000000008004800010000000000075d7b7fdf022f1000000000003d5dfffef114f00000000000050020040200000000000385fdffaf022f11000000000001ddfebff7012f111111110000000000004048202020000000000009187d9c3025f10000000000004dfbfffd114f300000000000008004080200000000000045ffbf6d022f111111110000000000000000104020000000000000d9dab3a024f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,25),(2,29)] 0 8 15 0x34000000000fffd5ffbffb210f142000000000effd5dfbbfd012f50000000003fdddffdff0115f3111122220000000001b1004c8910000000000064c993244c9224f340000000003bfddf7efff012f3240000000001dfdcffb7ff012f0000000000100082000010000000000efdd7dfbff022f342211400000000003fddffddff115f200000000000200000020200000000001d9d3edddb024f411112200000000002fd9bf76bd014f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,25),(2,29)] 0 15 22 0x444142400000000003f5ddffeff010f000000000480000000091000000037b7b5dddf6f6022f00000000400200000182200000003bffdddeffe7d022f422000000018302040010202000000003cfdd9f6e7df024f00000000100088000420200000000efff55fbfbdf022f333220000000073f79dfdffef012f41112000000000002400020002000000003ff91dfc9ffe025f4000000001ffed5ff7fff114f000000000200100000041000000001dffc5ff7ffb022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,25),(2,29)] 0 22 32 0x42200000000ffff5dfbfff8210f20000006fefff5dfbffdc012f0000000008000002401020000007ff7ff9dfdbfee022f40000004002000000800620000003ff9ffcdff7ff9022f30000002001000000400220000005ffeffd5ffbefd022f44420000007dfff7d9ffffc0110f330000006fff57d9ffdffe012f300000000007fdcfffd7f114f0000000400200000090220000003bffdfdcfff4fd022f44320000001dffefcd7ffbff012f412220000000efff7ddbfed7f012f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,25),(2,29)] 0 32 40 0x22330000006fff7fd9ffd400012f00000008000800001000200000077ffb7ddffee00022f30000000400500104090020000007bff8fdcfaf600022f0000000200020080040020000007dffeddd7ffb80022f0000000100000040020020000007efff7ddbffdc0022f30000000080804120810020000007f7f7b9c5f7ee0022f221215000000000fedddffbff0211f40000006081000409123020000001f70f9d8f6acc0024f23330000007fdffeddf7ffa8012f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,25),(2,29)] 0 40 47 0x21400000003bfffddee0000114f0000005fbffdddce0000012f10000007ddbffddf00000214f1120000007fdbfdddff0000214f1133300000005c0308010000020000007815cc55630000121f21140000000822285081000020000007785d7897e0000024f2122111130000001ff7ffdcffc000015f44400000000000880220000000000069d3a74c9d0000224f140000007ffbefddfee000012f230000003ffdffcdfff000215f430000003ffdffcdbf7000012f2211111141000000108008408420002000000666cf314799800025f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,25),(2,29)] 0 47 59 0x1110000003ffdf7cc000000012f0000000304180000000000000005cfbe7dd000000222f1150000006dffffd9800000010f11111100000000e8005400000000000006111f888800000225f12111111400000002000500000000200000041bf60dd800000025f130000007bffdfdce00000012f10000000000100080000020000007dffeedd700000022f30000000000080040000020000003efff7ddb80000022f12000000777ffbddfc0000014f40000007f7f7bdddc0000012f = true := by decide +kernel
  have h8 : Free.Cover 30 ([(3,25),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app (Cheap.HC.of h7))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,25),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h8
  exact h8

theorem seed30_25 : checkOwnerSeed 30 25 = true :=
  Free.cover_seed r30 (by decide) top30_25

set_option maxHeartbeats 0 in
abbrev top30_26 : Free.Cover 30 (Cert.seedSt 30 26) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,26),(2,29)] 0 0 8 0x3111100000000000850204009200000000001589df2776024f11112200000000000409102400200000000000bd24f539b024f31200000000000010000008100000000000080044c0020000000000074bfb9356032f1000000000003d3ffffcf110f0000000000004003000010000000000039bfcffcf022f431111111000000000000527d7b77014f4000000000000daffdffb111f1000000000000dbf7fefb114f000000000000100280002000000000000cbfd5efb022f00000000000008004000100000000000053ffbffd022f121110000000000000bdfbf7c014f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,26),(2,29)] 0 8 16 0x4434331122000000001669dbbf76fd014f000000000100480000021000000000eff93ffbffd022f4340000000007fddbffddf0214f411300000000003f9bffdeff114f230000000000001bffdff6210f00000000000080040002200000000005903000040100000000052408ebdeb8032f220000000000400201000010000000003bfd9feef3f022f0000000000200100000020000000001dfdafff7ff022f0000000000100080000010000000000efdb7ffbff022f400000000000401084010200000000003bdaf7bcef122f00000000004880c0040010000000000371b3ff8ff022f2000000000000880000a2100000000000401e00001200000000003b521ffe54032f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,26),(2,29)] 0 16 23 0x44420000000ef7f7dbbffdff012f43441222300000000000fdb5fffbf014f22000000021408500040852000000016b658bcf8f28024f242200000003befddbefff7f012f44432100000000000fdbf7ffbf310f2000000000001020000002000000007efcd9f76f9f024f300000000100080001120200000000efff1bfbeedf022f4411115000000001effdbfd7fff110f22000000003240c100244c200000000443f0ad55aa3024f432000000003bffdbfefdf7012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,26),(2,29)] 0 23 30 0x400200000080042000000bffdffcbff7ffb022f000000040000000000103000000fbfffed3ffffe8120f10000008102060010204020000007efdf8d3efdebf024f3200000008014080001000200000077febf59f7ebff022f4444444441121221121000000000000dafff7fb112f20000000202010000808020000000ce9c650e33a71025f4420000000080000000000810000000040000210000020000001d3fefd96ffbf7032f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,26),(2,29)] 0 30 38 0x2000000044104130209002000000f9bedbc8fdf600022f000000020000008004002000000fdffefdb7ffb80022f3000000010000014002002000000fefff7d8bffdc0022f2300000005fffbdbdfffe0210f3000000ff7ffbdbdffee0012f33000000004040101000802000000ffbfbdcbeff970022f400000007fffedbdffdf8110f000000002180100800402000000ffde7ecbd7ffb8022f22000000084210002108400000000f7bdef4bdef7bc123f1100000042891a006841a00000000b972e54b972e5c224f12113000000108008000420022000000ed3ff69bfb4ffc025f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,26),(2,29)] 0 38 48 0x14003000002000000ff7febdbcc0000022f31000000000002001000002000000ffadfddbee0000022f2000000ffdbffcbff0000114f1100000001dbffdbf70000010f0000000400200100000010000009080840021000000000006b5b5adad60000232f3000000000000800400002000000ffefff5bf98000022f2000000fff7ff9bffc000214f433000000eff7ff9be5c000012f230000007ffbffdbfee000012f221110000000000108021000030000000005ef5bded000223f00000008104000020000200000076edbbd3edd000024f0000002000004800c0002000000dffeff93ff3800022f3000000100000000020002000000efff7fdb7fdc00022f2000000210802108420003000000def6bdcb7bd800122f334000000f7febfd9ffea00012f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,26),(2,29)] 0 48 59 0x10000007ffbffd8000000012f11111000000310038800000002000000867dc31a000000025f11111111111111000000108421000000003000000cf7bded3000000023f400000014a59a52000000215f1000000efff7fdb800000012f213000000b7ffbfd9c00000012f4000000100020010000002000000ebffdfdaa00000022f100000001ffffdbe00000110f0000000500b0008000002000000f8ff4fcb600000022f3000000000008004000002000000f6fff7dbb80000022f = true := by decide +kernel
  have h8 : Free.Cover 30 ([(3,26),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app (Cheap.HC.of h7))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,26),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h8
  exact h8

theorem seed30_26 : checkOwnerSeed 30 26 = true :=
  Free.cover_seed r30 (by decide) top30_26

set_option maxHeartbeats 0 in
abbrev top30_27 : Free.Cover 30 (Cert.seedSt 30 27) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 0 7 0xed7ffffb8310f00000000000040000100200000000000f97f7febf021f0000000000000100000c100000000000ed6f7ffb3022f142000000000007d3ffffd7010f11111000000000007d7bfdfdf114f11000000000000112004882000000000004c053c357024f2100000000000000208000100000000000397dd7fef022f31000000000000000440002000000000001d3fabff7022f111111110000000000005797afcb015f1100000000000000008400200000000000057ef3bfd022f1111111111000000000000002044102000000000000135429aa025f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 7 15 0x32000000000200000000012000000000cffd7ffbffc022f20000000007ffd7fbdbff214f320000000000ffd7ffdbef210f2200000000011080800000000000000042c01610b0810000000002c3561a90d5232f0000000000400200000010000000003bfd5ffefff022f10000000000200120004020000000001dfd6df77bf022f10000000000100080000010000000000efd77efbff022f44111111300000000001fd3fffd7f114f100000000000017effdfe111f000000000024408100042000000000019921af97a024f111111200000000002fd72f7afd014f31100000000001dd7e7ff7f012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 15 23 0x20000000fdfffc7bfffff110f0000000100080000020010000000efff7c7bffdff022f44200000003ffff57dffffc115f1223000000000001d7dffef7112f0000000244a8128140852000000053a57415e8f72024f33200000003bffdd7efff7f012f4200000000200100000040100000001cffed7f7ff3f022f422200000000100080000020200000000220000000840100000000cdfd57f9d39f032f4000000007ffbd7fdffa0310f20000000018004040101010000000067fb97bdefee022f000000000400000000281000000003bffd7feffd7022f3000000000200100010042000000001ddfc7ff6ffb022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 23 30 0x10000004002000000800420000013ffdffc7ff7ffb022f21000000ffafffd3fe0000214f000000421004010840002000000bdef7bd2f7bc00322f22000000efbf7fd3ffdffe012f44440000000421080010842030000007bdef795ef7bde123f12120000000000108421004210000000001ef51def7bd023f10000000002008010000020000005fbd7e05abb7ef024f120000000000c6108c43182000000000739c6739ce7123f0000001020488002440820000002f5fb756ed9bf7024f120000001bffefd77fff80210f220000001dffefd77fbbff012f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 30 37 0x22223000001efffafd7fffe00310f114330000000424021201090020000014bdaa5c552f680025f233000001fefff7d7bffdc0012f233000000080000001080002000001f77ffbd7cf7ee0022f000000004000001000802000001ffbffdd7efff70022f000000002000000800402000001ffdffed7f7ffb8022f2000000003fff57fefff8115f000000001000001410202000001ffefff57eaefdc022f2222000000000fff97ffbffc115f2000000100000000002002000000eff7ff97fdbdee022f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 37 45 0x810400002000001ffefff56fb8000022f2000001000000400200002000000fbf7ff97fdc000022f240000000000a00000000020000017ffb5fd7fee000022f1241114430000017efd6bc7afd000014f23000001dffeffd7ffb800012f000000100000040020002000001efff7fd3ffdc00022f2233000000000804000008002000001f7e7bbd5ffe600022f2000000fffddfd7fff000215f13000000041002010009002000001fbeddd96fef600022f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 45 54 0x1111111000000100050810000000000001cb972e54000000224f000000000080040000002000001efff7fd3800000022f00000110c631844000002000000e739ce53800000023f21114000000000204010000002000001f3f1ebd6a00000024f3000000000010008000002000001fdffefd5700000022f000000000008804000002000001fefff757b80000022f000000000804002000002000001ff77fbd7dc0000022f1000000200083420400002000001dfbd7c95fa0000024f23000001ef9fffd7800000314f15000001ff9fffd7be0000110f11141113000000efdfffd3ff0000310f1144430000002401000000000000000018b162c50b10000224f = true := by decide +kernel
  have h8 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,27),(2,29)] 0 54 59 0x11000000001830400000000000000f3e7cf90000000224f1110000017efbfdd4000000012f12000001bfffcfd6000000114f000000008004000000001000000004200100000002000001bf39ebc6000000032f = true := by decide +kernel
  have h9 : Free.Cover 30 ([(3,27),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app (Cheap.HC.of h8)))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,27),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h9
  exact h9

theorem seed30_27 : checkOwnerSeed 30 27 = true :=
  Free.cover_seed r30 (by decide) top30_27

set_option maxHeartbeats 0 in
abbrev top30_28 : Free.Cover 30 (Cert.seedSt 30 28) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 0 8 0x200108000200000000001dcfef7f7f022f300000000000100080000200000000000ecfb7ffbf022f44111111120000000000044890000420000000000008225eecb024f0000000000004042000020000000000038fbdffef022f441000000000000cffcfff7012f31000000000000cfbf7ffb012f1111111111110000000000000800140010000000000004703ab81225f1111110000000000000afcfd7e015f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 8 15 0x4000000000100080000021000000000effc7fdbffd022f444444311111122222000000000021020108102000000000090c58e038d024f4130000000003bfcdff6fff012f3340000000001fbcfffd7ff110f0000000000200100000020000000001d7ceff97ff022f40000000000180080010020000000000a7cf7ffaff022f110000000000080440008010000000000778bbff57f022f500000000002fcffff680214f2100000000002bcfdffeff012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 15 21 0x3100000000400202000080200000003affdcdafff7f022f144111121212200000000400000001000100000000004000200010200000001b6aacb556daa035f300000000084200802108300000000f7bd4f7bdef4222f12200000000efff4efbffde012f4000000003fffcfddffff115f20000000020000008000010000000008004000801020000000057ff8fd55fef032f42000000003bffcffefff7012f32000000000020004000002000000001ddfcfbf7ffb022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 21 27 0x2112000000efff7fcbffdffe012f100000008004200001000100000077ffbdcdfdefff022f300000000ffffcefbffdf210f0000000400200000080010000003bffdfcefbf7ff022f0000000200100000040020000001dffefcf7ffbff022f430000000080200000100010000000100080000061020000000e5fd5cfbfe9ef032f32000000028004018401002000000057ffbce53deff022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 27 37 0x28000008004002000003fd7fefcf7ffb80022f34000000010000044002002000003fefff7cb9efdc0022f000000008000002001002000003ff7ffbcfdffee0022f2000001fffff5cfffffc0215f000000004000801000a02000003ffbff54fefff50022f2000003efdffecfff0000310f33000003ffdffecff7ffb8012f000002041000000440202000001fbefff4ffbbfdc022f2000001000800000200102000002fdf7ff8ffdffee022f44222000000010008000000001000000000000040280002000001defef7c3f93ffd032f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 37 42 0x30000024008800080a0002000001bff57fcd7f5000022f000000a5284a4294a00020000035ad6b58d6b5800023f3000000100000040820002000003efff7fc3f7dc00022f221212111441400000080100008200400200000077cc3bc61df200025f230000037bffdfcc000000112f3000003b7ffdfcfc00000114f22214111111134443340000001002000000a400000000162c58b062c5800224f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 42 48 0x1000000000004002000002000003ff7bfbcfdc0000022f21112000003ffbfdfcffc0000115f3111000001108088404400002000002af255782aa0000025f222111114000000110044c91200002000002ae53aa02cd0000024f1000002102000800400002000001efcfff0ffb8000022f2244000002fff7ff8f7dc000012f1211240000039001c800e4000020000006bf235c91ae000025f = true := by decide +kernel
  have h8 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,28),(2,29)] 0 48 59 0x12000000014041000000002000001feafbe40000000022f1000000000800400000002000002fdf7ff88000000022f21110000037fdfffcc000000014f1111100000100001000000000000000069d3a74c000000224f1000000008106040000002000003bf7ef9c8000000024f1000003d7feffcf000000011f11100000100c089020000002000002d73762cd000000024f11000002448802040000000000001ab76edcb800000224f11100000102d022408000002000002e10fdd8f400000024f210000001024010400000000000036bdb7ecbe00000222f13000000000000012000002000003fdffefce500000022f21100000090024508180000200000266fdb2c7e00000024f = true := by decide +kernel
  have h9 : Free.Cover 30 ([(3,28),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app (Cheap.HC.of h8)))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,28),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h9
  exact h9

theorem seed30_28 : checkOwnerSeed 30 28 = true :=
  Free.cover_seed r30 (by decide) top30_28

theorem seed30_29 : checkOwnerSeed 30 29 = true :=
  Cert.seed_zero (by decide)

set_option maxHeartbeats 0 in
abbrev top30_30 : Free.Cover 30 (Cert.seedSt 30 30) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 0 12 0x411100000000001f9efff77e112f00000000008502040058200000000015a9dbb7726024f0000000000100180000020000000000ef9e7ffbfe022f120000000000090040080020000000000769dbff57e022f00000000000400200000200000000003b9fdffefe022f00000000000a1020420020000000000158fdfbd7e024f200000000000408306000200000000000b97cf9f9e024f1110000000000028004400020000000000051f3abfde022f10000000000039ffdffee012f11200000000000197fffbf6014f10000000000000010092020000000000019f6ef296022f110000000000008fff7ffa012f100000000000008404004200000000000017bf9ff8022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 12 19 0x44441150000000007ff9ffbdfbe310f2220000000000580028001620000000033a799d3cce8025f41122000000002042830444a82000000005f9d14f8ba54024f32000000003bff9ffefff6012f3000000000200100000242000000001dfe8fff7fda022f422000000000100080400022000000000cff97fbbcfc022f441200000000077f9bffdffe012f111220000000000001fffdffc114f00000000050b0028d8a000000000002648993064c224f420000000000400200000010000000002bf9dffeff6022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 19 26 0x420080010800030000007bdef79def7800123f420000003ffffd9dfffff0115f0000004488000448912200000003b76ed99b76edc224f4420000003bffdf9efff7fe012f20000000200180100040020000001dffe79e7ffbfa022f3320000000011000000000020000000eeef79fbffdfe022f4443444441123000000007fff9fddffbe310f2222222200000000002088408004000000002c58b160c58b0224f00000000410200000080200000003befd9fefff7e022f444211220000000010000080000020000000166fd9b77efdc024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 26 34 0x1000000000000800000202000000004000001000801000007ffbff51fefff50032f1000005fdfffe90000000114f41000004002000000804401000001ffd7fe9ff7bbb8022f3000002001000000400202000005ffefff1ffbffd4022f20000000003ff8fffefde110f20000004002000000a0042000003bffdff8fff4fda022f332000000000fff97ffbffc215f2000001000022000018002000000dffedd97ffa7fc022f0000000210840108421010000000def7b9ab7bdee322f2000000100084000020002000000efff7b9bbedffe022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 34 39 0x221000002c0012000b0000020000013ffc9f9e4ffe00025f3000003bfffdf80000000114f2222215000007fffedf9fffb800110f11434414000001020048012000002000002d42e86965aed00024f222221144440000000008000400020020000071fe78f93c7f980025f2000000010000104022001000007febff78fbfddc0022f23000005fffdfb9ffff000110f2000000008000002001001000006ff7df39fdffee0022f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 39 46 0x2314440000040000010008000020000009104081481000010000036e53b68a540000032f1115000000ffefff9bff0000115f4000004080020008100002000003f76d9f9b3e8000024f000001004000000200002000006ffb7ff9ffdc000022f2240000077bfbff9ffee000012f23000000400040100080001000007bfedbf8ffd7000022f1114000000408002040810002000003bf76bd9bb7e800024f21133000000000002101040002000007efff758bef9800022f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 46 55 0x1000000000200100000001000007b7fdff8e000000022f111000007dfffe79f000000114f000000000001010000001000002000100080000002000005ddf6f696000000032f4134000007effe7d9b800000012f000000000040020000001000007f7ffbf9dc00000022f241114000005f9f76f9fa00000014f0000000010840000000020000003def7b9ef00000022f000000000010808000002000007fdffef1e700000022f000000100a00000000002000006000108004000001000001eef4f79fb80000032f14000007ff7ffb9fdc0000012f2000007ffbbff9ffe0000114f000000000002001000002000007dfbbfd9fee0000022f = true := by decide +kernel
  have h8 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,30),(2,29)] 0 55 59 0x2041000000001000003ffdfbe80000000022f111114000004000001000000002000001ffdffe90000000022f11112000004fffffd90000000010f11000001f111f880000000215f1000000000a02000000002000006fff4fd98000000022f10000077ffbff9c000000012f = true := by decide +kernel
  have h9 : Free.Cover 30 ([(3,30),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app (Cheap.HC.of h8)))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,30),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h9
  exact h9

theorem seed30_30 : checkOwnerSeed 30 30 = true :=
  Free.cover_seed r30 (by decide) top30_30

set_option maxHeartbeats 0 in
abbrev top30_31 : Free.Cover 30 (Cert.seedSt 30 31) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 0 12 0x10000000000200100000020000000001df5efef7fc022f20000000000400502202820000000000bf5afddad4024f31100000000007f5bffddfc114f0000000000400000002020000000000375fbfdddc022f1100000000003b5fdffefc012f41111120000000000000000106020000000000174fdeae18024f00000000000100080000200000000000e5ff7ffbc022f10000000000071fbfffdc114f1100000000000100d0000020000000000061f2affdc022f11111110000000000004a102508000000000000105ce82e4225f10000000000015ffefff4012f0000000000001000800020000000000004fff7ff8022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 12 19 0x3200000000002a00000000200000000efd55ffbffdc022f2000000001500080500280000000006aff57f8bfd4222f3420000000039ff5ffefff4012f3242000000001dff4ffb7ff8012f41111112000000000488024401202000000000336599b3ccc025f444140000000007fe5fffddf8010f11150000000007ff5dffdfbc310f11114100000000001000408100000000000006f5fbf5cfc324f1100000000001f5bffdf7c112f0000000001f808fc447c215f0000000000400200000020000000003bf5dffeffc022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 19 26 0x11120000000007ff5dffdff8110f200000020408100050a9020000005fbe7a59fad16c024f20000000400300200080020000003bffcf5cfbf7fc022f333130000000000075f7fff9c114f00000008122040110284200000017e45f1d6efd58024f333100000001001901000200200000006fda65cbffdfc022f4500000007ff9f5fdfff00114f3000000000420021022003000000003bdd5dceddfc221f100000004101040c08300000000003e7cf1f1e7cf8224f200000000400600001080200000003bff95fe7ef7c022f11130000000000035ff7ffe8114f00000000832e040150202000000017cd158b6afcc024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 26 34 0x4000001000802000007ffbffd5fefff70022f200000007fffe5fdffef8210f000004002080000a00402000003ffdf7e5fd5ffb8022f22122000006fff7bf1ffdffec012f1141112212000000022c0106008b002000000fd927e493f649c025f000000200100000040042000001dffeff57ffbff8022f1000000f7feff5bc00000011f000000108401084210001000000ef7bde53bdef00023f1212000000518102010810282000000a67edd4af76ed0024f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 34 40 0x2224000004100000040020001000002cffd3f5bffdc00022f2000001020000000000001000000280000020010002000002d5ffbf5dffee00032f221143000000000042000000002000001050000450009001000002faed8d1afaf600032f4000007ffffcf5fffdf00110f000000030000108884002000007fcffcf4f777b80022f1000002000000000040002000000010000004002001000005feffe75fbfbdc0032f000000421080010842002000007bdef3b5ef7bc00122f000000008000082001001000007ff7fbb57dffee0022f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 40 46 0x115000007f7dfff5f800000110f25000007ff9fff5fbe0000110f1112000003ffdfbf5fff0000315f114414443400000080820408180000200000665053344000000024f13000002010000000400002000005feef3f5ffb8000022f2221444000000000000008100002000005f9f7ef5f3e0000024f0000008000000801000010000077ffbff57fee000022f2410000004001001808900010000073ff8ff47e76000022f22000000200400021020001000007dffabf5defd800221f3000000421084010840002000001bdee7b56f7b800322f44000007dfee9f577fb800012f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 46 55 0x200100000002000007bffdff4e000000022f1111000003dffbff4f000000211f000000008500480000001000007df6ab707000000022f000000000080040000002000007efff7f5b800000022f211000004001020408000002000001f76f9f1f400000024f333000000000120010000001000007fbeedf5cc00000022f21113000004010000040000001000002040164091000002000000f8f88b52600000032f22111330000057efdfb57680000014f134000000010002000000001000007fe7ff95bdc0000022f144000007ffbffd5bee0000012f = true := by decide +kernel
  have h8 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,31),(2,29)] 0 55 59 0x11111111100000004a40240000000200000272193900000000025f111111000005ebf7ab50000000014f000000080040000000002000000000800400000001000006f7f7bf18000000032f310000073ffbff5c000000012f = true := by decide +kernel
  have h9 : Free.Cover 30 ([(3,31),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app (Cheap.HC.of h8)))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,31),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h9
  exact h9

theorem seed30_31 : checkOwnerSeed 30 31 = true :=
  Free.cover_seed r30 (by decide) top30_31

set_option maxHeartbeats 0 in
abbrev top30_32 : Free.Cover 30 (Cert.seedSt 30 32) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 0 12 0x200100400020000000001dedeffb7f8022f1140000000000100080000010000000000eedf7d7bb8022f4111100000000000000010008100000000007edffeddf0322f00000000000004004020200000000005a9b7e9dd8024f41100000000000000050200200000000002edfba7cf8024f00000000000200100000200000000001cdfefff78022f11111111100000000000000880000200000000000e9877cc38025f111112000000000006dfdffbd8011f1111111110000000000068d1a3448214f11111000000000000c8000000200000000000211dbf7e8024f1000000000000dffefff0012f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 12 20 0x4200000000200000000140200000001dfbedff7fea8022f4110000000000065ffbffd8112f00000000408082024890200000000bd7c5df9b748024f331210000000010008010400020000000065fe1fedbfe0022f43220000000000000a0000002000000003b7ed5feffe0022f000000000200100000002000000001dfecfff7ff8022f44111100000000003040440b10000000000074e9d3a34e8224f11111124200000000019202000020000000000066cd9b346c8224f410000000000400200000020000000003baddf7eff8022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 20 28 0x10000009102048091204820000016efdfa576e9fb0024f000000100080000020002000000efff7edbffdff8022f34200000030608408840a1820000000b9f7ad57bf5c0024f340000001021408002042820000002fd69e5efdfbd0024f3330000000000fedf7ffbb8114f20000000104080041000800000001cfbe6df3ef9f0222f344200000001000a0000020020000000edf54dfbffdf0022f3122000000008024100205002000000073fdacdddbad8022f4444411224120000000080204000200820000000135da9aed4d70025f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 28 36 0x100020001000000010000004002002000007fefff6cfbfddc0032f2144000007ff7ffad7dffee0012f31000000000ffcdfff3ff0214f00000010c400011000801000007ef3bfcdee7bf70022f000002108400084210001000005ef7bde57bdef00222f000002001000000400202000005ffefde5ffbffd8022f24242420000067ff7fe9ff9fbe8012f110000005802000000a0002000003a7fdfecfff5af8022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 36 41 0x4000000000200040000002000002210000080040001000005defcfed3dfb800032f2000000100000040020001000007e7ff7edbffdc00022f4000000080000020010001000007f7ffbedddfee00022f21000007effddedffff000310f0000008000000000020000000077fffdcdffffd00220f14000004042000010008002000003fbcddc9efef700022f222222214141000000000feeddffbf80111f40000000420021001080020000059a9ecc4f66a780025f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 41 47 0x134000007ffbffcdfae0000012f2000007efdffedf800000010f221111113000003ffdff6dfff0000010f1313444400000020018006040000200000740d81650480000024f21000002010000820400001000005fe6fde5dfb8000022f223000007fbf7fcdfe00000014f21114344000000002204010000002000004fb55ca98bf4000024f23000007fcfbfedff80000214f30000077efbfedffee000012f22224340000000000080080000020000004400205000900010000078b5dd68f5e4000032f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 47 56 0x110000077fbbfedc000000012f000000000200100000001000007bffdfece000000022f111000000004000120000002000007dfbefe45000000022f000000000080040000001000007efff7edb800000022f1000000000040020000002000007f7ff3eddc00000022f1000007fb7ffcdfe00000114f13000001400000000000002000006bb7fdedee00000022f2400000000001000c000001000007bdefeedf300000022f000007fefffe5ff80000114f000000000028004000002000007feffd65fb80000022f221000007ff3ffedffc0000314f111140000014001020408000020000043b2e3c9af40000024f = true := by decide +kernel
  have h8 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,32),(2,29)] 0 56 59 0x1000003ffdffec0000000012f111111000005abb7eed0000000014f111000000020408100000002000006f9f3f2c8000000024f = true := by decide +kernel
  have h9 : Free.Cover 30 ([(3,32),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app (Cheap.HC.of h8)))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,32),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h9
  exact h9

theorem seed30_32 : checkOwnerSeed 30 32 = true :=
  Free.cover_seed r30 (by decide) top30_32

set_option maxHeartbeats 0 in
abbrev top30_33 : Free.Cover 30 (Cert.seedSt 30 33) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,33),(2,29)] 0 0 14 0x130000000007fd5fffdef0010f000000000084000842101000000000779def79de0023f120000000000400042800000000000007ad5ebd5af0224f10000000000c002000000200000000033dddffebf0022f20000000000a001000000200000000015ddefff5f0022f0000000000100080020020000000000eddf7ff9f0022f111100000000002040810010200000000005d8f567de0024f100000000003d9ff7fef0111f10000000000040020000020000000000399bdffef0022f1100000000001ddfefbf70012f1111111111111141000000000001468d1a30214f1000000000000020110800000000000005ddeeef50222f000000000001060d08002000000000000d9f2f7e0024f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,33),(2,29)] 0 14 22 0x3400000007efdddfdfff00110f342000000040400010008000000000037bd9dedef6f0222f4100000001820c080260602000000027de1d76d9f90024f441200000000281100200040200000001d2ecdfd3ff30022f00000000120080000820200000000edfd5ffbf7d0022f3330000000008084008801020000000062f59ff57fe0022f312000000000000018000002000000003bfdde7eefb0022f1000000000a081008004020000000015f5cfd77fb0022f3000000000100082000002000000000eedd7dfbff0022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,33),(2,29)] 0 22 31 0x222000007dffefd9ffff800110f2000000007ffd9ffddff0114f2000006fff6fd9ffdffe0012f000000008100040000003000003bf7efdca000000223f3232000003bf7cfdcfff7ff0012f12000000240100000050002000001dbfefdd7fdadf0022f000000100084000220002000000efff79dbfddff0022f00000008004000001000200000077ffbdddffeff0022f30000003fffbddefffa00210f00000008440002111080000000037bbbddceeef70222f3120000000020000010200020000001ddfeddf6fdbf0022f20000000ffffddbbfffe0215f20000000100080000020020000000efff5dbbf7df0022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,33),(2,29)] 0 31 38 0x22400000004000001044e002000006bbffdddeebb100022f24444000007fdffeddf37fb80012f0000008421004210840030000037bdef58def7bc0122f40000000007f5dfffdbc0210f000000030000004002002000007fcfff5cfbfddc0022f000000400000008000002000000008000022001001000007bf7ff9dd5ffee0032f33000007fd7ffcdffc0000114f322000003ff5ffcdff7ffb0012f231122000005bf6ffd5ffbffd0012f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,33),(2,29)] 0 38 43 0x22122111111144444000000e7b871dc39e000015f13000000000000005000002000004400080100080001000003bff57dceaf7000032f000000200000080040001000007dffefdd7ffb800022f000000421004010800002000007bd6f79def40000122f22000000100000060020001000007ef3e7dd9ffdc00022f222221114440000040a0205010280002000001747cb81e5d1e00025f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,33),(2,29)] 0 43 50 0x21000007f5fffcdfc00000114f00000000001000800000100000000a000002000002000007d55feddf500000032f000000001008004000002000007feeff5dfb80000022f2211113330000008020040000000020000053f5e78cbd40000024f211143433000007cfbf7cd9d80000014f2314000000008020010000002000004021201848800001000003dd05dc5a760000032f2324000005ff6ffd5ffb8000012f24000007ffd7fddfef0000110f3000001000000480200002000006ff97fd96fdc000022f = true := by decide +kernel
  have h7 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,33),(2,29)] 0 50 59 0x2001000000002000003ffdffcc0000000022f412000005fefffd50000000014f111000005eaf6edd0000000014f411000006fbf7fd98000000012f10000077ffbfddc000000012f1111000003affffdce000000310f000007bf7dfcce000000012f4110000010801000a000000100000653defdd5000000022f222111130000000a000400800000200000785d7a95e000000024f000000805000004000000000007772ffddf800000221f2000007f3fbfddfc00000214f11400000073fffdddc00000214f3000004002010040000001000003f75aadd9800000022f23000000000021010000002000006fbffdcde600000022f = true := by decide +kernel
  have h8 : Free.Cover 30 ([(3,33),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app (Cheap.HC.of h7))))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,33),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h8
  exact h8

theorem seed30_33 : checkOwnerSeed 30 33 = true :=
  Free.cover_seed r30 (by decide) top30_33

set_option maxHeartbeats 0 in
abbrev top30_34 : Free.Cover 30 (Cert.seedSt 30 34) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,34),(2,29)] 0 0 16 0x11000000001dfbcfff7fe0012f000000000100080000002000000000efbd7ffbfe0022f14150000000007fb9dffdfe0114f1111200000000076addbb56e0214f0000000000420210080020000000003b9ddefe7e0022f10000000000a102140200200000000015addabf5e0024f0000000000100080000020000000000ebdf7ffbe0022f31000000000073dfbffde0012f100000000000000280000200000000003bdf57fee0022f1200000000001bdcffff60114f1200000000001bdfffef60014f000000000019ddeeef60212f00000000000100080020200000000000adff7ff80022f1000000000001dffeffc0312f10000000000039fffdfc0014f1111110000000000000001030000000000000019b366cc0224f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,34),(2,29)] 0 16 28 0x2000000200101000040002000001dffefad7febfe0022f4300000010009100006000200000067ff6adbff9fe0022f300000008004040109000200000077ffb39def6fe0022f000000100a280414028020000002ff5d3daebfd60025f30000000200100000040020000001dfeebdf7ffbe0022f0000000101080000024020000000efef3dfbffda0022f322000000040420010008000000000037bdbdedef6e0222f00000000400000001000000000003bffbdfefefe0225f4200000001bffbdff7efe0215f300000000100080000020200000000eff95ffbffc0022f0000000008004000000020000000077fb9ffdffe0022f443000000003ffbdffcffa0310f00000000006201a800002000000003a99de54ffe0022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,34),(2,29)] 0 28 37 0x230000000fffebdf7fff80310f44000007fdffebdf77fb80012f20000000100000040020020000077efff3dfbffdc0022f4000007fbbff9dfe00000112f0000008010000040080020000077feff99fbff7e0121f44000000418100040810202000007ba7ef99ad7efc0024f33000004002000100800402000003fbdfdacff7ffa0022f000002001000000400202000005ffeffb5ffbffc0022f33141000004081028008102002000001f7ef531b7efce0024f1000001bffffbce000000210f222000003bffdfbcfff7ee0012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,34),(2,29)] 0 37 45 0x2000000808400001000005ffeffb5f7b8000022f140000007ff7fbddefc000110f30000000ff7fbdf7fc000310f444000003002000400600001000004ffd3fb9d584000022f2430000077ffbfbdffea000012f200000048000090008000100000797fdfb4fff7000022f2000000201003080040001000007d7eef8d7ffb800022f000000100000040020002000007efff7bdbffdc00022f22144400000400020001000000100000377bdbbdeddee00025f22220000008102000810200010000077efd9bd7efde00223f000000080000000200001000007f7ffcbdffdff00224f44444000001400000041400001000002b2ff8bda6af300022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,34),(2,29)] 0 45 53 0x2114000000e7fffbdb800000214f000007efff2bdb800000012f4000000004040020000001000007f79fbbddc00000022f000000000020010000001000007fbffdbdee00000022f21000000104018009000002000005edbde3df600000022f000004000008004000002000003fefff3dfb80000022f13000002080400000000001000005f77afbdfdc0000022f000000002000100000002000000220011000800001000007dd9feacff60000035f1221000007ffdbfbdfbf0000110f111000005ffdffadfff0000210f3300000008008002000000100000010c040051100000000003631b18d8c60000232f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,34),(2,29)] 0 53 59 0x1002001000000002000002ffdffac0000000022f1110000001010028000000010000052fedf950000000022f111000000020408100000002000006fdab73c8000000024f11110000077ffaabdc000000012f1000006bfffdbd8000000114f000000000200140000001000006bffdfbca000000022f11111111111111140000040a0a0105000000200000280a14050000000125f = true := by decide +kernel
  have h7 : Free.Cover 30 ([(3,34),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,34),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed30_34 : checkOwnerSeed 30 34 = true :=
  Free.cover_seed r30 (by decide) top30_34

set_option maxHeartbeats 0 in
abbrev top30_35 : Free.Cover 30 (Cert.seedSt 30 35) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,35),(2,29)] 0 0 18 0x3110000000006000001800000000000071f78ffc7fc0222f4000000000000400081002000000003bf79ffe7ec0022f000000000320100000002000000001cd7cfff7fc0022f000000000100080600002000000000ef7d7f9bfc0022f20000000007f79fefdfc0114f20000000004420201008000000000003b5ddeecf40222f0000000001408200000020000000002b75dffefc0022f000000000060010001002000000000197defff6c0022f0000000000100082000020000000000e7df7dfbc0022f11000000000011000489000000000000066ddbb74c0224f115000000000033dffdfec0014f2000000000035dffefec0014f10000000000014400204000000000000368bf45e80222f10000000000061020400020000000000118fdfbf40024f1111111400000000000000c100000000000000003972e5c80224f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,35),(2,29)] 0 18 28 0x200100000040002000001dffef7d7ffbfc0022f1000000084210802100003000000f79de75bde0000123f112222000000c80864003202002000000379393c9cde4c0025f30000003040830406080020000004ebf74d9f9f7c0024f0000003ffdf7defff000114f0000000400200000080020000003bfdd7defff7c0022f0000000200100000040020000001dffe7df7ffbc0022f33420000000ebfe7dfbffdc0012f3112200000000183000808100000000003e7c79f1e7cc0224f00000000400000001000000000003bff7dfefefc0225f1200000001bff7dff7efc0215f00000000100080001000200000000eff75ffbefc0022f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,35),(2,29)] 0 28 38 0x2440000004100001000020020000008400000508080010000073abfd7cae7e500032f000000020000008007002000007fdffe7df7ff880022f3000001002000008010000000006ffdff35f7fefc0121f444000007ff7ff35fdfbec0012f3000004210840108421000000003def7b4cf7bdec0122f000000004004003000802000007ff9ff0dfcfff40022f31344000002ffdff6dff7ff80012f22000007feeff75fff8000114f4000000004000000000802000005ffaff75ffbff40022f335000000007ff79ffddfc0114f000006fff7f79ffdffc0012f12000001020400002244802000002fdfb77cfddb340024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,35),(2,29)] 0 38 45 0x22211111440000004100208810000020000069ecb4745a78000025f11000006fff377d8000000014f1210000000077f7dbfdc000114f000006fff7e79ffdc000012f230000010000000200000010000067ffbf7ddfee000022f0000004000001000800020000008005000800000010000073ff8f7c7ff7000032f000000200000080040002000007dffef7d7ffb800022f2214000007efff77d9ffdc00012f4000000480000020010002000007b7ffb7ddfeee00022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,35),(2,29)] 0 45 53 0x14000000effff7db800000114f000007efff77d3800000012f000000200000008000002000000000040020000001000007d7ffb7dd400000032f22111000001fbfff7d7e00000010f1000000000040010000002000001fbf7a6d6a00000024f14000004000010448000001000003fdfee799700000022f3000007fefff7dfb80000012f13000000000104002000001000007fb7ef3cfdc0000022f1000000040102001000002000007fbbcf5dfee0000022f3000007dfdff7cf000000114f4000007ffcff7cfff0000114f11000000004044000000001000005100001148800002000002cf8f924b770000032f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,35),(2,29)] 0 53 59 0x3bffff7c0000000210f1000000002001000000001000003bedff6c0000000022f1111000001fffff750000000210f000005020020000000001000000fc6fd750000000022f4000000000820400000001000006fff7d788000000022f10000010000040000000010000067ffbf3dc000000022f1000000008342040000002000007bd7cb5da000000024f000007cffff7df000000010f1111000000dfffe7db000000114f00000140020040000000200000000e1018800000010000068b1ca613000000032f = true := by decide +kernel
  have h7 : Free.Cover 30 ([(3,35),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,35),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed30_35 : checkOwnerSeed 30 35 = true :=
  Free.cover_seed r30 (by decide) top30_35

set_option maxHeartbeats 0 in
abbrev top30_36 : Free.Cover 30 (Cert.seedSt 30 36) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,36),(2,29)] 0 0 25 0x400200000080020000003bffcfdefff780022f300000002000000000400200000015ffefdf7ffb80022f0000000100080008020020000000effe7dfb7fd80022f341200000000102040408300000000003e7cf9f1e7c80224f0000000310218808c400200000000efce57e73b80025f00000000200100000000200000001dfeedff7ff80022f100000000100480100000200000000efea5febff80022f0000000028004000000020000000057ef9ffdff80022f4000000003befdffeff80212f4140000000000020200000020000000017edddbf7e80024f0000000008000040810000000000007efdfbf3e80224f0000000004000001000000000000003efdffedf80222f0000000003efdfffef80215f10000000001efdfffe780215f10000000000000088000020000000000efdf57fb80022f113000000000000008100000000000000067df3ef980222f400000000002fdfffee80215f400000000000fdfffef00215f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,36),(2,29)] 0 25 33 0x33000002108420084210000000005ef7b8ed7bdee00122f4000003ffdfaedff7ff80012f332000000000000000810002000005ffefef5ff3ef80022f213244000006fff3ef9ff57f80012f3310000020c002000c183000000001f3e7cf8f3e7c80224f1000000040800004081001000001fbf7ef97bf7e80223f200000020012000a040002000000dffecf975fbf00022f3250000000007efdbffcf80314f000000201000001000002000000cfef6fdbefdf80022f142200000020c0c30006080020000005f3f2ccdb97580024f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,36),(2,29)] 0 33 42 0x4000000402020100080001000007bfddcfcfff6000022f4000000200000080040002000007dffeefd7ff9800022f000000100000040020001000007efff6fdbffdc00022f000000080000020810002000007f7ffafddf7ee00022f2140000009100000440000010000000400000110180020000072affcfdaa7e300032f000000010000004002002000007feffe7dfbffd80022f000000008000002001002000007ff7febdfdffe80022f3312000003ffffcddfffff00315f14444000000000400800000002000007bf7acd5be7e780024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,36),(2,29)] 0 42 50 0x221400000000200008000000100000528040810200000200000291dae7c7900000034f10000000c0406020000001000007f2fbe95df80000025f4000007fb7fef9fe00000114f000000000004002000001000007fb7febdfdc0000022f000000010002001000001000007febfeddfee0000022f2000004000001000000002000003bfdfeede000000122f3000007dddfefdf000000212f211111000000020000008000000000007fddfef5f7f0000222f40000001ddfefdf7f0000212f444000004020a010500000020000018c94c65a630000125f000000000002000200001000002000000800400002000005ffefed5ff98000032f221144140000000100400010000020000000a0008008000001000005f0f725df234000034f2240000077efbefdffee000012f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,36),(2,29)] 0 50 59 0x1000000048002400000001000000410a20800000002000003ba35cd00000000035f1000000001880c00000001000005ffa76f10000000022f11000002040000080000002000004fbf7ef90000000022f40000071fffefdc000000214f0000000084080000000010000073f7be7dc000000022f310000012002011000000010000069df9eece000000022f11000001dfffefd7000000214f40000021210c0820000000000005c5ee2f51000000122f213000000002040810000002000005efd7af5a800000024f12112000007b7ffcfdfc00000014f143000000000408000000002000000110200000000001000003a6e1c79d400000034f000000000020010000001000007fbffcfdee00000022f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,36),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,36),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_36 : checkOwnerSeed 30 36 = true :=
  Free.cover_seed r30 (by decide) top30_36

set_option maxHeartbeats 0 in
abbrev top30_37 : Free.Cover 30 (Cert.seedSt 30 37) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,37),(2,29)] 0 0 25 0x3220000003bffdfdeffb700012f0000000200900000040020000001dff4fdf7ffb00022f0000000040000000100000000000fbfdfdfbfef00225f4200000007bfdfdfdfef00215f00000000420200000000200000003bddddfefff00022f3000000003001008200002000000014fdedf75ff00022f00000000500080000000200000000afdf5ffbff00022f44000000003fdfdffdef00215f4000000000000010004002000000003bdfdefefb00022f4000000001fdfdfff6f00215f34000000000edfdffbbf00211f44111200000000000800e1810000000000003c78f1e1c00224f40000000003dfdffeef00212f40000000001dfdffef700212f11100000000004012104900200000000008ecd6fb200022f400000000005fdfffed00215f100000000001fdffbfe00211f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,37),(2,29)] 0 25 33 0x21000007edffdedf800000114f242000003efdfd6dff7ff00012f34000007b7ffdf5fc00000110f34000005f7efdf5ffbff00012f3000001000800100200002000002fff7df8ffdff00022f2000003efdfdfcfff0000310f112000001511088885444002000002aecd5746abb300025f232000000fffedfd7fff800115f222000000040000000001002000001d3fedfd7fbae00022f112144000000100008002202002000000af7ed5dbd5ed00024f141200000021508100860c0020000005ca75cdd79e300024f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,37),(2,29)] 0 33 41 0x2232114444000003bf76dddaf76800014f000000010000040000001000007eeff5fdb800000221f30000007fff5fdbfffc00015f441000007efff5fdbdddc00012f2222211114400000408220411020800200000077cc1bc61df200025f000000020100008004002000007fdfecfdf7ffb00022f244000007feffd7dfbffd00012f500000000005bdfffed00314f00000000c000002001002000007ff3fdbdfdffc00022f11000000408100040810002000007b77ecddbf7ef00024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,37),(2,29)] 0 41 47 0x121140000048212410920000020000027d2d1e969e0000025f221113000005ffdfdbdfff0000010f114000005081000402000002000000140850810200001000002a3060a1acd0000034f4000002000000800400001000005f7efdf5ffb8000022f24000007fff7df9fefc000110f44000006fff7df9ffd4000012f22214144400000001c000000400002000006ec3bd7cf59a000024f40000037ffddfdc000000114f5000001fffddfd6fff000114f440000044000001000a00020000033ffddfc6ff1000022f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,37),(2,29)] 0 47 55 0x1000000000200100000001000007bffdd7ce000000022f1000002108401080000001000005cd7bded7000000222f11000000004400100000001000005ddbadfc7000000022f11000000000080040000001000007effa5fdb800000022f134000000000114000000002000007f7fe8bcdc00000022f21143000000024080000000001000005f9b74fdea00000024f000000408100040000002000007bd7edddbf00000023f000000000018008000002000000088000002000001000007f57fc5df500000032f31144000005feffc7cfb80000012f25000000077fdfdfcc0000214f000007ff7fdbdfdc0000012f = true := by decide +kernel
  have h6 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,37),(2,29)] 0 55 59 0x11111000003f7efd680000000014f000000281000900000002000005d7efdf40000000022f000000020408100000001000006fdfbd7c8000000024f0000077fbfdfdc000000014f110000000011000000000020000010020010000000010000067f8aded8000000032f = true := by decide +kernel
  have h7 : Free.Cover 30 ([(3,37),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,37),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed30_37 : checkOwnerSeed 30 37 = true :=
  Free.cover_seed r30 (by decide) top30_37

set_option maxHeartbeats 0 in
abbrev top30_38 : Free.Cover 30 (Cert.seedSt 30 38) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 0 18 0x433000000007fbfcffdfc00014f3000000007fbfdfddfa00314f30000000000020080200020000000037bdcf59de00122f435000000003f9fdffeee00313f5000000003bafdffefe00311f3000000003fbbdffefa00314f350000000037bfdefefe00014f5000000003fbfdfdeee00313f5000000003fbfdffaee00313f2000000003fbfdffc7e00210f0000000003bfdffeee00313f0000000001bfdffef600311f40000000013800248c0001000000002009dc902400222f3000000001fbfdfdf7e00114f000000000fbddfffbe00014f32000000000fbfdfbfba00314f40000000008001004200020000000007bdcf339e00122f320000000007bfdfdfda00314f00000000000a0084040020000000007b5cf5bda00122f0000000000008102040020000000003bf5efdea00123f31150000000001bfdf9ff600213f0000000000001004200020000000001bdce3bd600122f10000000000bfdff7fa00115f3200000000003fddffec00011f3000000000008148024002000000000035c97bd800122f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 18 27 0x2000000ffffbfdbfffc00116f3333440000002008001004000020000005ef73dcd7b9e00122f20000003fffbfdefffc00116f100000000003fcf7ffc00115f0000001fffbfdf7ffc00116f30000000fffbfdf9ffe00114f3330000000007bfdfdfda00314f00000000080250040000200000006f7bd8f5bde00122f00000000200081020400200000003dfbf5eedfa00123f00000001bfbfdff60000214f300000001febfdff7f800214f300000001ffbf9ff7f600014f300000001ffbfdfd7fe00214f3000000001fbfdff77e00210f00000001000200802000200000000b6bd8f535e00122f500000000ffbfcffb7e00210f3300000000080200000000200000000f7bdcf7bde00122f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 27 32 0x33333000007ffffaf5ffffc00215f3433430000000001bf5ffff200314f000003def7ad4f7bd600112f331000007fcffbf9ff00000114f3333000007ffffbd9ffffc00215f350000003fffbf9edffe00213f433000000007fbf9ffdf600114f4000003dcf3bd8e79de00112f000002000000000800000000001ffffbfcff7fe00125f33333000001feffbfd7f00000214f3333000000004000000010001000001ffbf9fd7ffee00323f0000008000000002000030000017fffafd7fdfe00024f4000001efffb7d7fffe00310f3000001ffffbdd7fffc00215f4000001efffbf57fffe00310f40000007bffbfd5fffe00110f50000003fffbfd6dffe00213f30000001fbfbfd77ffe00114f300000007ffbfd7d7fe00214f423000000007fbfd7f5fe00214f230000000001bfd7fef600311f2000000282001141020002000000c083844041c200122f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 32 39 0x3333250000077fef9fdfdf8000213f3150000008080004020200030000077f3f1f9fdfcc00223f32000007ffff9edfff7e00210f334443000001dee71ccf739e00112f100000000002fdfdffc00214f000007ffffafdffffc00116f3333000002000000000800001000005ffff37dff7fc00224f2000007ffff97dfff7e00210f000000200000000080003000007dfffb3dfff7e00024f33444350000000003b7dffbee00113f5000000000037dfffec00313f000003def711cf7b8c00112f1111000000000033dedbfc00214f000007ffffbbdffffc00116f100000000003ddfff7c00210f000007ffffbddffffc00116f333333343000003def7bccf7bde00112f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 39 59 0x3000003f7ffbfc0000000111f2230000057fffbfdc000000115f4000005afffbfde000000214f2000005bfdfbfde000000214f4000007bfff9f5e000000113f000007afdfbf5e000000113f222224000006f5ffbfd8000000211f33000005f9ffbfdfe00000214f32000007fdefbfddf00000014f32000005fdfbbfdff00000214f3000007edffbddff00000014f3000007f9ffbf5ff00000014f3340000000dffbfdf700000310f000002d8e3bd4d700000112f33000004feffbfd8000000214f33000000080000020000000000007f6fdbfddf80000221f34000007faffbf5ff80000014f33000002def5bd4f780000112f2223000007ffefbfdfff0000110f222235000007ffedbfdfff0000210f35000007fffd3fdfff7000210f33300000001fdbfdff7f000214f45000000000dbfdfff3000210f4000003dee53dcf739000112f3000007fffebfdfff7800110f22325000007ffef3fdfff0000210f33350000003fff3fdef7fc00214f3400000001ff3fdff77c00210f34000003dce73dce73dc00112f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,38),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 1) (st := [(3,38),(2,29)]) (q := 11) (rest := [23,13,5,7,17,19,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_38 : checkOwnerSeed 30 38 = true :=
  Free.cover_seed r30 (by decide) top30_38

set_option maxHeartbeats 0 in
abbrev top30_39 : Free.Cover 30 (Cert.seedSt 30 39) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,39),(2,29)] 0 0 27 0x2000000419303008818002000000be6c7cdb77e000024f331124220000000080040091100020000004f3f7adc4ae400024f40000000400200000080020000003bfb5fdefff400022f0000000208180000040020000001df767df7ff800022f43400000007fe7fdfbbfc00211f4200000007bf7fdfdfec00215f100000000c002000000002000000033f7d5feffc00022f00000000400000001000000000001bf7fdff7ec00225f00000000040000010000000000000fb7fdffafc00222f00000000080040000000200000000777f9ffdfc00022f4400000000337fdffefc00012f000000000200100000002000000001d7fcfff7c00022f1000000000118008c10000000000000e67df33ac00225f3100000000067fdffbdc00211f00000000037fdfffec00215f400000000017fdfffe400215f100000000007fdffef800212f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,39),(2,29)] 0 27 37 0x222214440000002000400010000020000059bf32fdfae7c00024f3000000010000084000002000007fedf77d7bffc00022f3444000007ff7f7bdf57fc00012f4000007faff7ddff80000114f2000000004000001000002000007febf7ddfebfc00022f3232000003ffdf3edff7fc00012f1000005bfff7f50000000110f212000005ffef6f5ffbfc00012f14000000008000000020002000007ff3f7f9fffcc00025f120000010a2428002040002000002f5db55cfd7bc00024f332120000019ffe3fd7ffbc00012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,39),(2,29)] 0 37 45 0x25000007ffe77fdffe8000210f000002000001800400001000005efe77e5ffb8000022f2000000421004010840000000007bde77b9ef78000222f4000006fff77f9ffdc000012f21321114000001028008102840002000006e92b53c6d7a000024f000000400000100080002000007bffd7fcfff7000022f234400000008000200000000200000757fe7dd7ffb800022f3000005efff3fd0000000212f21440000057ffe3fdf5ffc00015f2141000007feff5f5fffbc00014f144000004081000408500002000003f76f5b1f32dc00024f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,39),(2,29)] 0 45 53 0x311000001002040810000002000006cfdd1f5e800000024f000000000068020000001000007f7ff17ddc00000022f000000000020010000002000007fbff5fdee00000022f000000000010008000002000007fdff6fdf700000022f0000000c1008004000001000007f2ef77dfb80000022f15000000073f7fdfdc0000314f000000000010001000001000007ff7f6bdfcc0000022f222211114100000000100008000000100000300010000c000002000000bd2c5e962e0000035f2224000007fddf7fcff00000114f15000007ffdb7fdffe0000115f111144000000204000024000000000000508142850a0000100000489122448910000234f = true := by decide +kernel
  have h5 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,39),(2,29)] 0 53 59 0x11000000000140000000001000001081420400000002000000f7e21f80000000034f30000002001000000000020000008010408000000010000054fee3f50000000032f000000000800400000001000006fff77f98000000022f110000077ffb6fdc000000012f000000000300100000001000007bffc7fce000000022f000004000000040000002000000011112080000001000003deee6dd3000000032f = true := by decide +kernel
  have h6 : Free.Cover 30 ([(3,39),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,39),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed30_39 : checkOwnerSeed 30 39 = true :=
  Free.cover_seed r30 (by decide) top30_39

set_option maxHeartbeats 0 in
abbrev top30_40 : Free.Cover 30 (Cert.seedSt 30 40) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 0 21 0x335000000001effdf6f7800213f00000000200800000000200000003def79def7800122f3433400000000000802000000200000001def39de77800122f34200000000febfdff9f800210f3443410000000006ffdff9d800210f00000000100000880000100000000ce33de639800222f3000000007effdf7df800114f0000000020084a9080002000000001ef7956e7800122f345000000001effddff6800313f3000000000010400008002000000001ee39def7000122f000000000002040810002000000000efddbf7a800123f30000000006bedfffd800314f3320000000006ffcf7fd800213f30000000000000a00800020000000006b785ef5800122f40000000002ffdfdfe800115f10000000000efdf7ff000213f4000000000008c210800020000000000e71cef7000122f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 21 32 0x31000002080004000000003000005d7befb5f000000223f333000007fff6ff5fdfc000214f5000007fffedf5ffdf800210f3355000003ffbeff4fffe800313f34500000000feff5f7bf800213f340000075bd6d70deb6800112f2000007fffeff9fdff800115f0000000000ffcffff000114f000003fffeffcffff000116f2000001fffeffd7fff000116f2000000fffeffdbfff000116f33343444340000007bce779de73800112f30000003ffeffde7ff800114f0000001fbeffdf7e0000213f3334340000000400000200000020000001b9ef79d4f7800122f33340000000020004010000020000000bdef79daf7800122f333433000000004000440080002000000039ef399cf7800122f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 32 39 0x333333440000077bdeb79def7800112f333332000003fff6dfdfffc000315f32000007fffedddfdff800214f3330000000efedfdfbff800314f3440000037b56d59dab7800112f00000000008401084000200000000006bdef7b000322f000007fffeefdffff000116f10000000000f7df7ff000214f000007fffef7dffff000116f333334340000077bdef39def7800112f3333333440000073bdef59def7800112f333000000080000000020000000007f7febedfffd800124f3000007fffededfdff800214f33334440000077bde969def4800112f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 39 59 0x22333330000067bdef798000000112f2222334000003f6feffdfc00000315f33000003f7fe7fdfc00000014f333400000772de779d400000112f332000007fbeeffdde00000014f2000007fbfe7fdfc00000214f3330000077bce779de00000112f2224000007ffbeffdffc0000110f222223335000007fff6fddffdc000210f330000001ff6ffdf7fc000213f340000037ad6f59d6f4000112f4000007fffaffdffde000110f23335000007fffcbfdffdf000210f33343440000077adcb79d6f5000112f332115000007fffe3fdfff7800010f150000007ffe7fddfef800110f300000007fe7fdfdff800214f4100000000027fcfffe800314f00000577ba3bdd5de800114f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,40),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 1) (st := [(3,40),(2,29)]) (q := 11) (rest := [23,13,5,7,17,19,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_40 : checkOwnerSeed 30 40 = true :=
  Free.cover_seed r30 (by decide) top30_40

set_option maxHeartbeats 0 in
abbrev top30_41 : Free.Cover 30 (Cert.seedSt 30 41) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,41),(2,29)] 0 0 27 0x3111422000000024401800000002000000bd38fc5be7e000024f200000048004400001000200000037fdbbddfee000022f0000001ffdffde000000214f20000000400241002000020000001bfddbcefcf000022f3410000001fddfbdf7f0000111f4120000000000500142000000000000bd5af5e3d7000224f0000000100080000800020000000efdf7dfbf7000022f00000000040000010000000000007f9ffdfdef000222f4200000003bdffdfefe000215f00000000200104000000200000001ddfedbf7f000022f00000000400000001000000000000bdffdffbe000225f000000004000000010000000000003dffdffde000225f41000000003cffdffaf000211f4410000000015efdfbf7000214f11000000000ddfdeffb000012f11114000000000d9f57cfa000215f1140000000005efdfbf5000214f40000000001ffdffee000212f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,41),(2,29)] 0 27 38 0x231211140000007ffddfdbfff000015f444000000000000810000002000003f76dcb1a7af000024f32000007fdfdefdf7ff000012f34000007fefdf7dfbff000012f000000008000002000002000007ff7dfbdfdff000022f0000008100040810000010000077ebdf9d7ee0000223f4000007ffbdfddfeff000012f33222000000000002000400002000003bfddfcdff2f000022f312000005ffedff5ffbf000012f000001000800040200002000006fff5ff9bfdf000022f242000003bffdf7cfff7000012f3242000001dffcffd6ffb000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,41),(2,29)] 0 38 48 0x1000000ff7dff9bfc0000114f000000000004002000002000007ff7dfbdbdc0000022f4000000000002001000001000007ffbdfd9fee0000022f215000000ffddffdbbf0000110f000004000001008800001000001000040d80400002000002efddba03730000032f000006000000800600001000001ffedff5ff98000022f000001000000400200002000006fff5ff9ffdc000022f22400000020000000400000200000757f9ffdfbee000022f3244000007dffcffd5ffb000012f33000006fffd7ddffff000010f24000007effd7ddbffd000012f32000003fffdbfcfff7000110f24000007f7fdbfcdffe000012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,41),(2,29)] 0 48 59 0x11000000087030c00000001000003378dcf00000000024f111000005fdedff50000000112f1000000040810400000001000005b975ef90000000024f1111110000000204081000000020000067c7965c8000000024f0000000004004000000010000077ff9ff9c000000022f000000080000100000002000007b7fdffce000000022f110000008805000a000000100000757d8ff55000000022f000000020080040000001000007edfd7fdb800000022f000000000040020000002000007f7fdbfddc00000022f1100000010000081000000000000489102448800000200000362cd9b16600000134f1000000000010008000001000007fdfdefdf500000022f144000007fefdf7dfa80000012f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,41),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,41),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_41 : checkOwnerSeed 30 41 = true :=
  Free.cover_seed r30 (by decide) top30_41

set_option maxHeartbeats 0 in
abbrev top30_42 : Free.Cover 30 (Cert.seedSt 30 42) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,42),(2,29)] 0 0 31 0x300a18010c020002000004ff5a7f8f3fc000025f1222000001420089002040002000002bdf976cfdd0000024f33000001fffaffd7ffc000215f2000001dffaffd7ffa000012f000000100080000020002000000effb7fdbffc000022f400000008004000000000200000077fbbfdddfe000022f240000000300180040000000000003cfbe7de3ee000222f0000000200100120000020000001dfbefde5fe000022f00000003012a0000000020000000cfad5dfbfe000022f400000007fbffdfdee000212f400000003fbffdfeee000212f500000001dbffddf70000214f100000000010000040000200000001dafedff3e000022f100000000bbffdffbe000215f4000000007bffdffce000212f34141245000000001bffdffa6000312f00000000136eddbb6000214f340000000003ffdffec000212f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,42),(2,29)] 0 31 43 0x235000007ffe9ffdfff0000015f10000008100040910200020000075ae9fbd2efc000024f235000007fffaf7dffde000110f244000007dfeaf7d7bfa000012f2244000007effb7fdbfec000012f24000007f7fbbfddffe000012f3224000005fbfbdfdefde000012f32000007fdfbefdf7fe000012f231424000006fdfbf7cf9fa000014f000000008000002000002000007ff7bfbdfdfe000022f34000000000080000020001000000200020080000002000007dfbb5dd7efc000032f22000000010000800040002000007fcfbfe5fff2000025f1121422000006efdbbf56fde000014f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,42),(2,29)] 0 43 53 0x80040000001000007effb7fdb800000022f000000000040020000001000007f7fbbfddc00000022f000000000020010000001000007fbfbdfdee00000022f330000000009100080000010000037df2efdf700000022f3314000007fefbdfdbf80000011f0000000000080040000010000067eebd7dfb80000022f30000000000040020000020000000100021000000010000077e7bf9cfdc0000032f3000006ffbbfddffe0000010f4000007ffbbfddfee0000012f150000003f9bffdeff0000314f4000004100001148a00002000003efdbbeca650000022f3224000005ffabff5ffb8000012f4000001000000400200001000006fff3ff9efdc000022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,42),(2,29)] 0 53 59 0x2001000000001000003ffdbfec0000000022f30000000012008000000010000057fe9ff50000000022f000000004800c00000001000006ffb3ff18000000022f30000077ffbdfdc000000012f2111000001084210840000001000006b5a96b5a000000023f140000075dfbffdf000000211f111110000079cabf75f000000111f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,42),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,42),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_42 : checkOwnerSeed 30 42 = true :=
  Free.cover_seed r30 (by decide) top30_42

set_option maxHeartbeats 0 in
abbrev top30_43 : Free.Cover 30 (Cert.seedSt 30 43) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,43),(2,29)] 0 0 31 0x32000001000000000200002000004fff7ff9ffcc000022f345000003fff5ffceffc000014f2000003bfd5ffcfff4000012f1000000142050014280000000001ebd7af56bd4000224f000000100081000000002000000eff77edbffc000022f311120000007ff3ff5dffc000114f422000000082043000a0000200000073d68c5dd18000022f0000000400200000000010000000002010200000020000003bf5dedcffc000032f310000001df7efdf7fc000012f4120000000bf7efdfbf4000214f400000007b7ffdfdfc000215f43300000000b7fddfebc000112f00000000409102008000000000003b76eddab4000224f400000001b7ffdff7c000215f100000000f6ffdffbc000211f10000000077ff9ffdc000012f10000000033ffdffec000212f140000000016ffdffb4000211f3 = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,43),(2,29)] 0 31 44 0x2340000077fd3ffdffec000012f21000000400000100080002000007bfb5efcfff4000022f4000000200000080040001000007dff6ffd7fe8000022f000000100000040000002000007eff77fdbffc000022f2140000077fb7bfdfdfc000015f3244000000040000010000002000005f9f7dfdcfdc000022f22000007dff7efdff7c000015f332000005ffb7f7deffc000011f2121000000001000080000002000007f7e3fbd5fdc000025f342000002010000010400002000005feb3fddeebc000022f332000003ffd7fedff7c000012f33000002040010004080001000005fbe7ef5fbf0000223f20000057fe7ff5ffbc000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,43),(2,29)] 0 44 52 0x40020000001000007f7f7bfddc00000022f1000000000030010000001000007fbf7cf5ee00000022f4000000000010008000001000007fdf7efdf300000022f2144400000080220408100000200000776d5fad7080000024f3000000000004002000001000003ff77fbdfdc0000022f2000007ffb7ff9ffc0000115f000000000002021000002000007ffb7fd9dee0000022f31144000000000000108000001000004100045040800002000002efd7ba03730000032f3000002040010004080000000005fbe7ef5fbf0000223f2000005ffe7ff5ffb8000012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,43),(2,29)] 0 52 59 0xa020010000000010000035fd7fec0000000022f11113000004000220000000001000000f975cfd0000000024f3000006fff7ff98000000012f210000077ff3ffd8000000012f000000040200180000001000007bbf5ffc6000000022f21111100000008100040000000100000000408102000000200000757a46a99000000034f2211111130000000400020000000020000074ab7a55b800000025f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,43),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,43),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_43 : checkOwnerSeed 30 43 = true :=
  Free.cover_seed r30 (by decide) top30_43

set_option maxHeartbeats 0 in
abbrev top30_44 : Free.Cover 30 (Cert.seedSt 30 44) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,44),(2,29)] 0 0 26 0x21111400000000408100000000300000000af7eddfb8000123f00000064032019008000200000012ec9744bb0000022f0000003f6fffdefc0000110f11440000000500288044000020000003a6bd35e9a8000022f4111410000000400008000000000000001aebbb5f770000225f0000000202004000000020000000dedff9fbf8000025f41200000000008000100000000000006ef77dfce8000225f0000000041420a000000200000003aebdd5ef8000022f00000000205102800000200000001cfaedd778000022f00000000008401080000000000000ef7bdef38000223f45000000006effdfdd8000014f1000000006f7fcffd8000011f11400000000080040000000100000000627f93fc8000222f000000000084010800000000000002f7bdef68000123f4214000000000001800c000000000000009fe4ff20000222f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,44),(2,29)] 0 26 41 0x2000007ffeeffdffd8000010f000004000000001000002000003ffef7fdfef8000025f22000007f7efbfddff8000012f314000001044802411200001000004fba7dd1ee98000022f122000007feeff7dfbf8000012f22000000020010008000001000007fd6febdf5f8000022f33311122000007cde7f99eff0000015f322000003ffcffedff78000012f334000007bfeffb5fff8000110f22000000404202101080001000005bf2df94fcb0000022f332000007efedff9ff78000011f3000003f7efffcfff8000010f31000001006060040c00002000000f78f9ed3f38000025f32000000ffcffddbff8000115f0000002100001108000010000005eeffdcaf78000026f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,44),(2,29)] 0 41 51 0x1000007fbefffdde00000115f100000005efff5fd00000211f000007fdefffdfd00000110f4000007feefffddf80000115f3322000007ff6fdfcffc0000114f4000007f76ffedffc0000014f250000000f6bffdfbc0000312f000005ef6bded7bc0000013f1212000007ffaffbdf7e0000110f40000079faff3d7fe0000015f35000007fdcfffdfd00000210f3350000003fcfffdedf0000210f500000001cfffddf70000214f000007bdcf7bdef70000113f33000007ffe5ffdfef8000110f1130000000fe7ffdfaf8000110f4000003ffe57fdeaf8000015f240000077febffdffe8000012f23220000008100040810000020000077eadfbd7ee0000123f5000007ffcdffdffb0000110f1000002108401084200001000005ef69ded7bd8000022f3000007efedfddfff8000014f2000007ffedfedfbf8000114f244300000000edffdff78000314f4400000003001800c0000020000033889c4ce260000022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,44),(2,29)] 0 51 59 0x110000000c0001800000002000003f3e77e40000000025f2222000007bfefffdc000000016f331000004080020400000000000003d7efdd9f000000223f10000055feefcdf000000111f000004000882010000002000003efe77dde800000025f000002000000800000000000005f7efff5fc00000122f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,44),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 5) (st := [(3,44),(2,29)]) (q := 17) (rest := [23,11,13,5,7,19,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_44 : checkOwnerSeed 30 44 = true :=
  Free.cover_seed r30 (by decide) top30_44

set_option maxHeartbeats 0 in
abbrev top30_45 : Free.Cover 30 (Cert.seedSt 30 45) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,45),(2,29)] 0 0 32 0x2000007fedfef5fff0000114f000002001000080400002000005ffcfef57fb0000022f2000001000800000200002000006ffd7ff9fdd0000022f000000400200000000002000003bfddffcfff0000022f000000421004010800001000001bdcf7bd6f70000022f2000001ffcfdfd7ff0000114f000001224110100000002000000dd9e4fc7ff0000022f000000100080000000002000000efdf7fdbff0000022f40000005fdbffdd000000312f1112200000001000a4098000020000005e9f749d610000024f40000003f9fffdeff0000215f0000000200100000000020000001ddfefdf7f0000022f0000000210840108000000000000dcf7bdeb70000223f4000000004442021000000000000079bbdddce0000222f2000000039fffdfef0000215f100000001dffedff70000012f100000000deffdffb0000211f1000000001fffdffd0000215f410000000000108142000000000000017af5ebc0000224f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,45),(2,29)] 0 32 44 0x1080000400200002000006f7d7ff9ffd0000022f2140000077fdbff9ffe0000012f30000001fddffde7f0000114f0000008100440810000020000077eddbbd76f0000024f00000300008000c000002000004ffde7fdf3f0000025f000000100000040000002000007efdf7fdbff0000022f1000000080000020000002000007f7debfddff0000022f3000007fddfdedff00000014f44000004081000408100002000003f5cfdf9e7c0000024f000000020000008000002000007fddfefdf7f0000022f22000007fedff7dfbf0000012f2222420000077eddfbd7ed0000014f1214224000007bf5efdcaf70000014f111220000000a0004000200002000007e5cff2d7f90000025f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,45),(2,29)] 0 44 53 0x234000007efdf7f9b800000012f000000100040800000001000005e7dfbf50000000223f400000777dfbfdfc00000014f4000005f7dfbfddc00000012f221111440000010000008000000020000043bd7ef59a00000024f2450000001d9fffdf700000314f000007fddfefcf700000012f14000007fedff7dfb80000012f000000100040810000001000007ed5fbf5ef00000223f4000000000004002000002000007fd5ffbcfdc0000022f000000000002001000002000007ff9ffddfee0000022f214000007bfcfff5fff0000010f4000005ffceff5ffb0000012f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,45),(2,29)] 0 53 59 0x3000002040001000000002000001fb9ffec0000000022f11000005ffdeff50000000114f4000005ffcfff40000000012f211111111000000048402400000002000002e1597098000000025f10000073fdfff5c000000010f11310000073e5bfddc000000012f2111111111000001000080000000002000002b5955ada000000025f10000005fdfefdd000000114f000000000100880000002000007dfdeff55000000022f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,45),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,45),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_45 : checkOwnerSeed 30 45 = true :=
  Free.cover_seed r30 (by decide) top30_45

set_option maxHeartbeats 0 in
abbrev top30_46 : Free.Cover 30 (Cert.seedSt 30 46) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,46),(2,29)] 0 0 33 0x4002000000800002000003ff9ffedff60000022f000002001000000400002000005ffafff5ffa0000022f222000002000000010000002000004ffb7ff9efc0000022f000001400200000800002000002bfbdffcff60000022f321000001dfbefbd7fe0000012f14000000030801800000002000000fcb77e5bbe0000025f3142000000000000d0400000200000077bfbf0da60000022f0000000400200000000020000003bbfdfdefe0000022f100000008102042000000200000015afdf9d7e0000024f24120000000000204000000020000000bb7cf9f9e0000024f400000007bbffdfde0000212f00000003bfffdfee0000215f111400000001af7bdef60000213f00000000bfffdffa0000215f000000003fffdffc0000215f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,46),(2,29)] 0 33 49 0x1000000000008044000002000007febff79bb80000022f14000007ff3ffbdfdc0000012f21000004020081004800002000003f59d7edfb60000022f000002000000900400002000005ffafff4ffa0000022f2214000002ffb7ff9ffc0000012f210000077fbbbfdffe0000012f32000007bfbdffcffe0000012f232000007df9effd7fe0000012f314000007fbbf7fcffc0000011f132000006f7bfbfddfe0000012f000007fbbfdfdfe00000314f0000003fbfdfdefe0000314f000007fbbfdfdefe0000012f22000007fdbfefdf7e0000012f000001020400102000002000006fdbbf7cfde0000024f22000005febffbdff80000110f1240000077ebdfbd7ee0000014f2000007ffbffddfee0000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,46),(2,29)] 0 49 59 0x110000000d1020400000001000003e2afdf00000000024f1000000001000900000001000005feafff40000000022f000000420448100000001000006bdbbb7c8000000024f0000000004000800000010000077fbbffd4000000022f11000000008502040000002000007af3a7dda000000024f4000003dfbffdc0000000212f111100000104a492520000002000002d319698c000000125f4000000000080040000001000007e7bf7fdb800000022f2000000000140020000001000003f7bebfddc00000022f22000000000020010000001000005f3bfdfdee00000022f000000000010088000002000007fdbfefd7700000022f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,46),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,46),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_46 : checkOwnerSeed 30 46 = true :=
  Free.cover_seed r30 (by decide) top30_46

set_option maxHeartbeats 0 in
abbrev top30_47 : Free.Cover 30 (Cert.seedSt 30 47) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,47),(2,29)] 0 0 27 0x1111224000000bf7afddad40000014f2110000007f5fefddfc0000111f11111111220000005f147e0df00000014f110000003b7fdfdefc0000012f1000000177ffbdf400000212f111111442000000176fde8e180000014f320000000f7ff7dfb80000014f0000000e7ff7dfbc0000012f1111000000077dfb8fdc0000012f15000000035bffdfec0000312f1111111111142200000003162c58a00000214f21000000015ffedff40000012f000000001000800000002000000006fff5ff80000022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,47),(2,29)] 0 27 43 0x2230000055f7bffdffc0000012f3112000007bf6dbfcffc0000012f22000007df7effd7fc0000012f320000003f7f7fdefc0000210f000007ef7f7fdafc0000012f2112000007777fbbdfdc0000015f21000002100401084000000000005ef7bde97bc0000222f2000007fb6fdf9efc0000012f3224000005fb77efdfbc0000014f222000007fe7ff7ddbc0000012f32000007df7ffbdfdc0000012f22000007ff3ffddfec0000012f31000005fd7ffed0000000114f22000001ff5ffedff40000012f321424000007ef5fbf5ecc0000014f332000006df77ff9ffc0000012f32000003bf7dffcffc0000012f31000001df7fff97000000214f32000001ff6bffd7fc0000114f12000001ff6fbfd7fc0000114f20000019b7abfd7bc0000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,47),(2,29)] 0 43 52 0x40040020000001000007f37fbfddc00000022f000000000080100000002000007bb7f7fce000000121f000000000820010000001000007bb77dfdee00000022f1132000007fd7fe7d7700000012f24000007fe7fdfdbf80000011f1350000000e3fffdfb80000314f0000077e7fd5dfb80000012f224000007bf3ffddfec0000012f000003ff5fffc0000000015f23000007ff57ffcffc0000114f5000007ff5fdfdfbc0000110f40000077f5ffedffc0000010f15000000011fffdff40000314f000003df57dedef40000012f221111111000003f32fdf8e7c0000014f221141000005fb77afdfb80000014f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,47),(2,29)] 0 52 59 0x2801000000001000003ff57fec0000000022f000000201000800000001000005df6fff50000000022f000000100421000000001000004ef7bded0000000223f1111111000006ff7ffdd8000000010f1000004f3367998000000015f30000067f7fff98000000214f130000000006500000000010000065f79abdc000000022f000000000200100000001000007bf7dffce000000022f11000007df7fef5f000000114f10000008801000a0000001000007577eef51000000022f321111111000000000080040000000000007ef7f7bdb800000122f11000007262f9357800000015f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,47),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,47),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_47 : checkOwnerSeed 30 47 = true :=
  Free.cover_seed r30 (by decide) top30_47

set_option maxHeartbeats 0 in
abbrev top30_48 : Free.Cover 30 (Cert.seedSt 30 48) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,48),(2,29)] 0 0 32 0x2001000000000002000005feefff5ff80000022f1000006feffdf98000000211f114000007defeff9ff80000110f2200000000a000000000002000006fe54ff9f380000022f1000000440200000000002000003bafdf7cff80000022f50000003affffd6f80000110f000000200100000000002000001defeffd6f80000022f1000000100082004000002000000eeff7d5bb80000022f00000008015000000000200000076feafddf80000022f0000001020458200000020000002edfba5cf80000024f0000000222100000000020000001cddefdf780000022f40000000ebfffdfb80000215f1411111111111100000004a59a52c80000215f00000000400205000000200000002bffddae80000022f00000000200100400000200000000dffedfb00000022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,48),(2,29)] 0 32 45 0x23221144000003d6efcf9f580000014f221124000007daf7eddbf00000015f20000077efbffdff80000012f34000003fefdffdef80000015f000000200000080000002000007defeffd7f80000022f000000100000040000002000007eeff7fdbf80000022f321120000057efebfdf580000015f3224000007f2ffdfde780000012f000000020000008000002000007fcffefdf780000022f3111244000006f8fbf7c7d80000014f3000007fe7ffb9ff80000014f42000007fe7bfbdfd80000012f12000007febffddfe80000012f33000007fedffedff00000215f112000003fed5fedff00000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,48),(2,29)] 0 45 56 0x110000077ef3ffdc000000012f1000000000200100000001000007befddfce000000022f1111000001debfffd7000000314f3000007defaefd5000000012f000007eeff7fdf800000110f31000000eeffffdb000000115f4000007eeff7dda800000012f21400000076ffffddc00000210f000003f6ffbfd9c00000012f114000007faf7dfdee00000012f000000000010008000001000007fcffefdf700000022f1000000000004002000002000007fe7dfbdfd80000022f2111444000007debf5eddd00000014f222000007fecfffcff80000114f10000008401084210000030000017adef795e80000122f4000004004003020800002000001fa8efcd5b00000022f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,48),(2,29)] 0 56 59 0x2001000000001000003fedffec0000000022f000000401100800000001000005beeeff50000000022f1000004021408100000002000002fc6bf7c8000000024f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,48),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,48),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_48 : checkOwnerSeed 30 48 = true :=
  Free.cover_seed r30 (by decide) top30_48

set_option maxHeartbeats 0 in
abbrev top30_49 : Free.Cover 30 (Cert.seedSt 30 49) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,49),(2,29)] 0 0 33 0x2000007f5fffedff00000015f1000007f9ffff5ff00000015f000004081020000000002000003d5efdf9f000000123f000007ddffff9ff00000010f1000003fd7fffcff00000015f11000001fdbfbfd7f00000015f1000000006000080000002000000fd9fbfd3f00000025f10000003cffffdc000000314f10000007cffffddf00000314f111110000007cfffdddf00000110f14200000020090048000000200000014b4b585a00000022f100000035fbffdec00000312f100000000180002000000200000035e7fedcf00000025f120000001dfbf7df700000312f20000000044300800000020000001dbac7d7500000025f100000005dfffdf800000110f10000000cffffddb00000010f10000000dffbddfb00000014f110000000ddfffddb00000110f00000004042001000000000000000fb97dcb00000222f411100000004fbbfdf500000215f00000001044000800000000000000fbbfdf600000225f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,49),(2,29)] 0 33 50 0x7fcffffdff00000015f2000007fd7fffcff00000015f12225000007f5dfffdf800000110f11111111115000000fddfffdbb00000110f10000007ddbffddf00000312f100000421008440100000000000210474208e00000225f2000007fdefffddf00000015f25000007fdf7fedbf00000210f3000007bdf7fedfd00000011f1000000000000404000002000007fdfdff9fb00000025f1212000003fcff7fdfe00000015f130000067dffdfdc000000114f2113000006fdffdbdff00000114f22000007797bdbded00000012f2000007fdffefdf700000012f212000007bdfef7dfd00000015f22000007fd7ffbdfd00000012f112000002100040000000002000005ecefbdddf00000025f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,49),(2,29)] 0 50 56 0x1120000077dfff7d8000000210f0000000040020000000020000077cbbf5dc000000022f112000007bdef7bde000000013f211111000001000004000000002000006dddffbdf000000021f1111115000003cdffffcf000000310f1140000001dffffde000000015f00000308006500000000200000401078040000000025f11114000001000020000000002000002edfb5ddf000000025f1112100000015feffdf400000311f000007f4fafedf400000015f5000007f1ffffd7c00000110f1121000007f1f7fe5ee00000015f = true := by decide +kernel
  have h4 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,49),(2,29)] 0 56 59 0x4000003fdfdefc0000000211f134000003fdfffe80000000214f000003fdfd3ec0000000111f4000005fdfdefd0000000211f000000300100000000002000005cdfe7fd0000000021f34000005fdfffe90000000214f000005fdfd3ed0000000111f11115000002edffffc8000000310f000006fc7ddfc8000000015f = true := by decide +kernel
  have h5 : Free.Cover 30 ([(3,49),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 5) (st := [(3,49),(2,29)]) (q := 17) (rest := [23,11,13,5,7,19,29]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed30_49 : checkOwnerSeed 30 49 = true :=
  Free.cover_seed r30 (by decide) top30_49

set_option maxHeartbeats 0 in
abbrev top30_50 : Free.Cover 30 (Cert.seedSt 30 50) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,50),(2,29)] 0 0 35 0x22000007fb7ffbdfc00000012f000007ebfffddf800000114f21000007fb7ffd9fe00000014f000000020010000000001000007e9bfed9fe00000022f331124000000020800040000002000004f9f67edb200000025f112000000112040010000002000006eadfbd5ea00000024f31000006fbf7ff9fe00000012f2400000132840a012000002000002c97bf5ce000000024f000000200100800000002000001dbfeff57e00000022f114000000204890000000000000000dbb76ed9a00000224f100000028104400000000200000053efabdde00000022f20000000000880000000020000003bff57dee00000022f40000001bbfffdf600000215f10000000bfbffdfa00000212f1411100000001ef7bdec00000213f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,50),(2,29)] 0 35 52 0x40820000001000007f3ffbf5dc00000022f14000007f9ffefdf600000012f3114000007daeff7dfa00000012f000000000004002000002000007fb7ffbdfc00000022f000000000002020000002000007fbbffddde00000022f23000007fbdffecfe00000114f44000003fbdffed7a00000012f000002000000800000002000005fbefff5fe00000022f1000001000000400000002000006fbf7bf9fe00000022f20000077bfbffdfe00000012f34130000007bfdffdce00000114f40000004000001000000020000053bfdffc5600000022f000002001000088000002000005fbeeffd7600000025f000000100000040000002000007ebff7fdbe00000022f220000077bffbfdfc00000015f2000007fbffdfdee00000012f000000020000008000002000007f9ffefdf600000022f322000003fafff7dfa00000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,50),(2,29)] 0 52 59 0x2001400000001000003fbdffe80000000022f4000000001080800000001000005fbef7e50000000022f000000030800400000001000006f8f7ff98000000022f130000077bfbffd8000000012f000000000200100000002000007bbfdffce000000022f110000005bfffddd000000214f000000000100980000002000007dbbeff45000000022f11112111000007e33bf39d800000015f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,50),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,50),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_50 : checkOwnerSeed 30 50 = true :=
  Free.cover_seed r30 (by decide) top30_50

set_option maxHeartbeats 0 in
abbrev top30_51 : Free.Cover 30 (Cert.seedSt 30 51) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,51),(2,29)] 0 0 35 0x24000007f77ffbcfc00000012f1000005f7fff9d0000000214f112000000400800008000002000005b7b3fdde400000022f111000007f4fffe5fc00000015f000002001000000000002000005f7efff5fc00000022f11111112000003b5ef5f1f400000014f112000001020408440000002000002f1f9f78ac00000024f11400000081020704000000200000176fdb8c3800000024f111000000408102080000002000000b71e7dd3c00000024f111111111000000004a4005000000000000034a59a50c00000225f1111111400000023d7af5e800000214f00000002001010000000200000015ffefcf400000022f41100000003f7efdf800000214f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,51),(2,29)] 0 35 52 0x21141114000004e3f7efd7000000014f1000007e5fffedf800000114f1114000007e5bf6fdf400000012f24000007f6fff7df800000012f2111114000007b73abddbc00000014f21000000200081020000002000006d7be7eddc00000024f222000007f7dff7df800000110f1400000377dff6df800000012f2000007f7efffd7c00000015f22000006f7f7ff9fc00000012f11000007d7fbff5fc00000011f22000007b7fdffcfc00000012f22000007d7feffd7c00000012f000000204001020000002000007d7bf7eddc00000024f2000007f7ffbfddc00000012f000000040000010000002000007f3ffdfdec00000022f22000007f5ffefdf400000012f122000007f2fff7df800000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,51),(2,29)] 0 52 59 0x2201000000001000003f7ddfec0000000022f1000000201000800000002000005d7afff50000000022f1111000000220408100000001000006d5fad708000000024f1400000777fbffcc000000012f3000000000200100000002000007b7fdfece000000022f1000000000100080000001000007d7beffd7000000022f34000000000080040000002000007e7ff7fd8800000022f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,51),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,51),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_51 : checkOwnerSeed 30 51 = true :=
  Free.cover_seed r30 (by decide) top30_51

set_option maxHeartbeats 0 in
abbrev top30_52 : Free.Cover 30 (Cert.seedSt 30 52) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,52),(2,29)] 0 0 33 0x21000007e6fffedf800000015f32000005efefff5f800000012f0000008421080200000010000076bdef79d800000023f2000003edffffcf800000310f212000002001080840000002000001aded6f4b000000022f33110000000400200100000020000014bfadfd6800000022f141000000eedeffdb800000015f111111120000006ffdff9d800000011f11110000006feffddd800000011f110000006fffffd5800000310f1400000064a11c94000000215f20000000fffffde800000016f110000000260130000000020000000d8fec5f000000022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,52),(2,29)] 0 33 50 0x111114000003042260c40000002000004e8d09f1a000000025f000004200842108000001000003cef7bdcf000000023f312000005ef7fbfcf800000015f2000002001000800000002000005efaffd5f800000022f000005efdfffd0000000210f113000007ef9ffddf800000012f44000000c080181000000020000052f5ba5cb000000025f12000007eff7ffde800000015f12000007effdff9f800000011f12000003efff7fdf800000015f11000007eeffdfdf800000014f3000006efffd7df800000114f2000000004002000000002000007eabfd5de800000022f12000007affff7df800000015f1000006effffdd8000000110f1000007efdffddf800000310f1111230000006fbffddd800000112f1000000008000100000002000006ed47dd88800000025f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,52),(2,29)] 0 50 59 0x1000003efff7fc0000000015f1000005effffdd0000000115f11000006effdff98000000211f000000400200100000001000006aff5ff88000000022f10000006fffffd8000000310f0000076fff7fd8000000112f000002008421080000000000005af7bded6000000123f000006cfffffd8000000210f2000007cefffddf000000214f10000008100040800000020000074efdfbd7000000023f11000007cfffff9f000000210f000003cfffffcf000000210f000006ceec7f8f000000111f1000007e7feffdf800000011f2000007ebffffd7800000010f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,52),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 5) (st := [(3,52),(2,29)]) (q := 17) (rest := [23,11,13,5,7,19,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_52 : checkOwnerSeed 30 52 = true :=
  Free.cover_seed r30 (by decide) top30_52

set_option maxHeartbeats 0 in
abbrev top30_53 : Free.Cover 30 (Cert.seedSt 30 53) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,53),(2,29)] 0 0 40 0x2000006dfff7fdf000000015f12000007d7ffbfdd000000012f2142000007dbbfdfce000000012f2000007ddffefdf000000012f11000007deffd7df000000012f2111000007d73ffb9f000000015f1111120000000000010100000020000031f7efcda000000024f000004002000040000002000003dfdffedb000000022f000002001000000000002000005dfefff5f000000022f21000006dff7ff9f000000012f0000004022004000000020000039fddff8f000000022f1000000004200000000002000001dfbcffd7000000022f2111111000000deffdfdb000000011f1111000000d3a74e99000000214f00000008408140000000200000057bf7e9d000000024f110000000000005000000020000001bffdf8e000000022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,53),(2,29)] 0 40 56 0x10000075ffbffdc000000012f11111111000004080204000000002000003867dc31e000000025f000006cfffffd8000000110f14000006cfff7fdb000000012f12000007d7ffbfdd000000012f1000000000020010000002000007dbffdfdc000000022f211111000003ddffefcf000000112f0000008010000100000020000045deb77ce000000024f2000007defff7df000000012f0000004001020400000020000079f7efddb000000024f000007dfafffdf000000114f2000007dfaffddf000000012f1214114000005cfdfbd5c000000014f000002000000800000002000005dfefff5f000000022f22000006dff7ff9f000000012f20000075ffbffdf000000012f220000079ffdffcf000000012f2000007dffeffd7000000012f = true := by decide +kernel
  have h3 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,53),(2,29)] 0 56 59 0x10000004020010000000020000039f5ffec0000000022f11000000001004800000002000005dfabfb50000000022f2000006dfff5fd8000000114f000000000800400000002000006dff7df98000000022f = true := by decide +kernel
  have h4 : Free.Cover 30 ([(3,53),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (Cheap.HC.of h3))) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,53),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h4
  exact h4

theorem seed30_53 : checkOwnerSeed 30 53 = true :=
  Free.cover_seed r30 (by decide) top30_53

set_option maxHeartbeats 0 in
abbrev top30_54 : Free.Cover 30 (Cert.seedSt 30 54) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,54),(2,29)] 0 0 45 0x22000005bfefff5e000000012f1000007bef7ffde000000015f132220000073efdfbd6000000014f3000007b7feffde000000011f22220000079fbf7edc000000014f22000007b7ffbfdc000000012f1000003beffdfc0000000111f211000000850a140000000010000013af5cbd6000000324f000002bfbf5fd6000000015f1000007bffff7de000000015f20000079ffffbde000000015f1000006bdfffdde000000110f11000002011008800000002000005bcafe55e000000022f000000021084000000000000007bdef7ade000000123f0000079fffff5e000000110f1000007bbffdf5e000000012f110000000010000200000020000079aeffb5c000000025f12000003bffdffce000000012f1000000bffff7d0000000214f10000013ffff7d4000000214f11000001bfdffed6000000011f0000003ff7fed6000000111f000000010020000000001000000beffdfda000000021f110000003ffdffdc000000115f11100000003402048000000000000034ad9694000000225f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,54),(2,29)] 0 45 59 0x8102000000000000003bf7efdc0000000124f000000008102000000000000005bf7efdd0000000124f10000063ffffdd8000000110f1110000063fefcfd8000000015f10000053fffff50000000210f110000053ff7fedc000000111f10000059fffff50000000210f1120000079f7ffbde000000012f1111000000004008080000002000005963fb2c6000000025f000007afffffde000000010f11000000020805000000000000007b5f67ade000000121f2000007bbffffd6000000010f3000007bddfffda000000110f124000007bdddff9a000000015f2120000073efbf7de000000012f2000007bf7fffce000000015f1000007afdfffde000000310f3000007bbdfffda000000114f3000003bedfffde000000315f1000007bfdcffde000000014f1111000003bf5fffce000000014f100000282141080000000000000528c9474a000000122f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,54),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 5) (st := [(3,54),(2,29)]) (q := 17) (rest := [23,11,13,5,7,19,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_54 : checkOwnerSeed 30 54 = true :=
  Free.cover_seed r30 (by decide) top30_54

set_option maxHeartbeats 0 in
abbrev top30_55 : Free.Cover 30 (Cert.seedSt 30 55) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,55),(2,29)] 0 0 45 0x221200000377efdf9c000000014f220000067ff7ff9c000000012f0000077ffbffdc000000012f1220000077efdfbd4000000014f200000777feffdc000000011f130000077bff7fcc000000011f200000777ffbfdc000000012f0000037fffdfc0000000015f111111400000377cfda8c000000014f20000077dffefdc000000012f10000077efff7dc000000012f10000077f7ffbdc000000012f111110000073f7ef9d8000000014f310000037fdffedc000000012f211140000076bdfbf58000000014f110000067ff7ff9c000000012f111110000000041000000000020000033ebce7cc000000022f110000015ffeffd4000000012f1100000003020c40000000200000118bdf394000000024f110000006fff7fd8000000012f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,55),(2,29)] 0 45 59 0x11111111100000353e6d780000000014f40000057fbff7d0000000011f10000000100010000000020000000010008000000010000057eafbe50000000032f10000000008004000000020000067df7ff98000000022f1210000072fffd7dc000000015f10000065fffefd8000000114f140000000040810000000020000065fb77ecc000000024f0000056fffffd0000000110f110000056fff7fd8000000012f200000377fdffdc000000014f100000777fdbfdc000000012f10000000000280000000020000077bff57dc000000022f110000077df7efdc000000012f20000077efff7dc000000012f20000077f7ffbdc000000012f0000000080004000000020000077f3fff9c000000025f110000001100408800000020000076edbbf50000000024f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,55),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,55),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_55 : checkOwnerSeed 30 55 = true :=
  Free.cover_seed r30 (by decide) top30_55

set_option maxHeartbeats 0 in
abbrev top30_56 : Free.Cover 30 (Cert.seedSt 30 56) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,56),(2,29)] 0 0 53 0x1000006efff7fd8000000012f11000006f7ffbdd8000000012f1000006fbffdfd8000000012f21000006fdffedd8000000012f2000006fefff7d8000000012f2000006ff7ffbd8000000012f11000006bfbfdfd8000000015f3000002ffdffbc0000000111f1000002ffdffed8000000012f212000004f7efff58000000012f2000006fff7ff98000000012f20000067ffbffd8000000012f21220000067efdfbd0000000014f211000006bf7efdd8000000014f21000006ef7f7fd8000000012f1210000027ffdbfd8000000015f21000006fbdfdfd8000000012f2000006fdffefd8000000012f1000006fefff7d8000000012f21000006ff7fbbd8000000012f11000006ffbfddd8000000012f2111000006dfbe7ed8000000014f31000004ffefff58000000012f1000006fff7ff98000000012f11000002bffdffc8000000012f11000000dffeffd0000000012f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,56),(2,29)] 0 53 59 0x22000002ffdffec0000000012f111110000047bf76fd0000000014f111111110000026f3db798000000015f22000006bffdffc8000000012f11000000010842000000002000002def7bdc8000000122f2000006dffcffc0000000012f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,56),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,56),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_56 : checkOwnerSeed 30 56 = true :=
  Free.cover_seed r30 (by decide) top30_56

set_option maxHeartbeats 0 in
abbrev top30_57 : Free.Cover 30 (Cert.seedSt 30 57) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,57),(2,29)] 0 0 47 0x1000005ffbeffd0000000015f000004000001000000002000001ffdffed0000000022f2000005ffefff50000000012f120000057ffbffd0000000012f2120000057efdfbd0000000014f111000005fdbefed0000000015f11000005effe7fd0000000012f2000005f7ffbfd0000000012f2000005fbffddd0000000014f000005fbffdfd0000000012f2000005dfffefd0000000015f22000005fefff7c0000000012f11111000005e7dff3c0000000015f111111111100000004a4005000000020000014a59a500000000025f324000001ffd7fed0000000012f1000005ffefff50000000012f111000000100040800000003000005efdfbf10000000024f111000001000180000000002000004f70e7b80000000025f000000400200000000002000001bffdffc0000000022f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,57),(2,29)] 0 47 59 0x2041000000001000001ffdfbec0000000022f111000004efff77d0000000015f10000057ffbffd0000000012f11000005bffedfd0000000015f1000004dffeffd0000000112f111120000049fb77ed0000000014f1000005efff7fd0000000012f1000005f7ffbfd0000000012f2000005fbfffdd0000000015f2000005fdffefd0000000012f12000005febfff50000000015f1000005ff7ffbd0000000012f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,57),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,57),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_57 : checkOwnerSeed 30 57 = true :=
  Free.cover_seed r30 (by decide) top30_57

set_option maxHeartbeats 0 in
abbrev top30_58 : Free.Cover 30 (Cert.seedSt 30 58) [23,11,13,5,7,17,19,29] := by
  have h1 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,58),(2,29)] 0 0 55 0x4000003bffdffc0000000012f111111000003dfbf2e80000000014f1000003efff7fc0000000012f11000003f7fbbfc0000000012f1000003fbff7fc0000000011f2000003fdfffec0000000015f12000003fefdf7c0000000012f12000003fe7ffbc0000000012f000003ffbfffc0000000015f12213000003ffdffe40000000112f000002efdfbb40000000014f1000003ffebffc0000000015f11111000003bff8ffc0000000012f21000001ffbeffc0000000015f21000003efff3fc0000000012f2000003f7ffbfc0000000012f0000000a1000400000002000003f5efdf80000000024f1111000001fbf5efc0000000014f411000001feffe7c0000000012f111210000027efdf9c0000000014f1000003ffbffdc0000000012f1000003ffdffec0000000012f1000001fffffb40000000010f12000001fffeff40000000014f1000001014000000000002000000feaefb40000000022f111000002ff7f7f80000000015f = true := by decide +kernel
  have h2 : Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 6 [(3,58),(2,29)] 0 55 59 0x11111000001ebf7ebc0000000014f11000000080040000000002000002f7f7bf80000000022f11110000037efdf3c0000000014f = true := by decide +kernel
  have h3 : Free.Cover 30 ([(3,58),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] := Cheap.node_cover ((Cheap.HC.of h1).app (Cheap.HC.of h2)) (Cheap.CC.zero (N := 30) (U := [23,11,13,5,7,17,19,29]) (m := 6) (st := [(3,58),(2,29)]) (q := 19) (rest := [23,11,13,5,7,17,29]) rfl)
  rw [Free.seed_map] at h3
  exact h3

theorem seed30_58 : checkOwnerSeed 30 58 = true :=
  Free.cover_seed r30 (by decide) top30_58

end A325480Modular

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2.H2 := by
  constructor
  · intro i hi
    interval_cases i
    · exact A325480Modular.seed28_0
    · exact A325480Modular.seed28_1
    · exact A325480Modular.seed28_2
    · exact A325480Modular.seed28_3
    · exact A325480Modular.seed28_4
    · exact A325480Modular.seed28_5
    · exact A325480Modular.seed28_6
    · exact A325480Modular.seed28_7
    · exact A325480Modular.seed28_8
    · exact A325480Modular.seed28_9
    · exact A325480Modular.seed28_10
    · exact A325480Modular.seed28_11
    · exact A325480Modular.seed28_12
    · exact A325480Modular.seed28_13
    · exact A325480Modular.seed28_14
    · exact A325480Modular.seed28_15
    · exact A325480Modular.seed28_16
    · exact A325480Modular.seed28_17
    · exact A325480Modular.seed28_18
    · exact A325480Modular.seed28_19
    · exact A325480Modular.seed28_20
    · exact A325480Modular.seed28_21
    · exact A325480Modular.seed28_22
    · exact A325480Modular.seed28_23
    · exact A325480Modular.seed28_24
    · exact A325480Modular.seed28_25
    · exact A325480Modular.seed28_26
    · exact A325480Modular.seed28_27
    · exact A325480Modular.seed28_28
    · exact A325480Modular.seed28_29
    · exact A325480Modular.seed28_30
    · exact A325480Modular.seed28_31
    · exact A325480Modular.seed28_32
    · exact A325480Modular.seed28_33
    · exact A325480Modular.seed28_34
    · exact A325480Modular.seed28_35
    · exact A325480Modular.seed28_36
    · exact A325480Modular.seed28_37
    · exact A325480Modular.seed28_38
    · exact A325480Modular.seed28_39
    · exact A325480Modular.seed28_40
    · exact A325480Modular.seed28_41
    · exact A325480Modular.seed28_42
    · exact A325480Modular.seed28_43
    · exact A325480Modular.seed28_44
    · exact A325480Modular.seed28_45
    · exact A325480Modular.seed28_46
    · exact A325480Modular.seed28_47
    · exact A325480Modular.seed28_48
    · exact A325480Modular.seed28_49
    · exact A325480Modular.seed28_50
    · exact A325480Modular.seed28_51
    · exact A325480Modular.seed28_52
    · exact A325480Modular.seed28_53
    · exact A325480Modular.seed28_54
  · intro i hi
    interval_cases i
    · exact A325480Modular.seed30_0
    · exact A325480Modular.seed30_1
    · exact A325480Modular.seed30_2
    · exact A325480Modular.seed30_3
    · exact A325480Modular.seed30_4
    · exact A325480Modular.seed30_5
    · exact A325480Modular.seed30_6
    · exact A325480Modular.seed30_7
    · exact A325480Modular.seed30_8
    · exact A325480Modular.seed30_9
    · exact A325480Modular.seed30_10
    · exact A325480Modular.seed30_11
    · exact A325480Modular.seed30_12
    · exact A325480Modular.seed30_13
    · exact A325480Modular.seed30_14
    · exact A325480Modular.seed30_15
    · exact A325480Modular.seed30_16
    · exact A325480Modular.seed30_17
    · exact A325480Modular.seed30_18
    · exact A325480Modular.seed30_19
    · exact A325480Modular.seed30_20
    · exact A325480Modular.seed30_21
    · exact A325480Modular.seed30_22
    · exact A325480Modular.seed30_23
    · exact A325480Modular.seed30_24
    · exact A325480Modular.seed30_25
    · exact A325480Modular.seed30_26
    · exact A325480Modular.seed30_27
    · exact A325480Modular.seed30_28
    · exact A325480Modular.seed30_29
    · exact A325480Modular.seed30_30
    · exact A325480Modular.seed30_31
    · exact A325480Modular.seed30_32
    · exact A325480Modular.seed30_33
    · exact A325480Modular.seed30_34
    · exact A325480Modular.seed30_35
    · exact A325480Modular.seed30_36
    · exact A325480Modular.seed30_37
    · exact A325480Modular.seed30_38
    · exact A325480Modular.seed30_39
    · exact A325480Modular.seed30_40
    · exact A325480Modular.seed30_41
    · exact A325480Modular.seed30_42
    · exact A325480Modular.seed30_43
    · exact A325480Modular.seed30_44
    · exact A325480Modular.seed30_45
    · exact A325480Modular.seed30_46
    · exact A325480Modular.seed30_47
    · exact A325480Modular.seed30_48
    · exact A325480Modular.seed30_49
    · exact A325480Modular.seed30_50
    · exact A325480Modular.seed30_51
    · exact A325480Modular.seed30_52
    · exact A325480Modular.seed30_53
    · exact A325480Modular.seed30_54
    · exact A325480Modular.seed30_55
    · exact A325480Modular.seed30_56
    · exact A325480Modular.seed30_57
    · exact A325480Modular.seed30_58
