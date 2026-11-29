import OMAStatements.S_oeis_a280416

/-! Chai Wah Wu's recurrence and generating function for OEIS A280416 (Rule 262, x-axis from the origin to the
right edge, read in base 2). The automaton part (light cone, band, axis pattern from time 30, the packed
snapshots and the kernel-checked transitions up to time 30) is copied from the merged
proofs/oeis-a280414.lean (same rule and cells, read in base 10); with base 2 the axis value is 1 at even
times and 7 at odd times from time 30 on. -/

namespace Rule262
open OMA.S_oeis_a280416

lemma outside_plus (t : ℕ) (x y : ℤ) (h : (t : ℤ) < x+y) :
    cell 262 t x y = false := by
  induction t generalizing x y with
  | zero => simp only [cell, decide_eq_false_iff_not]; omega
  | succ t ih =>
    have h0 := ih x y (by omega)
    have h1 := ih (x+1) y (by omega)
    have h2 := ih (x-1) y (by omega)
    have h3 := ih x (y+1) (by omega)
    have h4 := ih x (y-1) (by omega)
    simp [cell, h0,h1,h2,h3,h4]

lemma outside_minus (t : ℕ) (x y : ℤ) (h : (t : ℤ) < x-y) :
    cell 262 t x y = false := by
  induction t generalizing x y with
  | zero => simp only [cell, decide_eq_false_iff_not]; omega
  | succ t ih =>
    have h0 := ih x y (by omega)
    have h1 := ih (x+1) y (by omega)
    have h2 := ih (x-1) y (by omega)
    have h3 := ih x (y+1) (by omega)
    have h4 := ih x (y-1) (by omega)
    simp [cell, h0,h1,h2,h3,h4]

lemma mirror_y (t : ℕ) (x y : ℤ) : cell 262 t x (-y) = cell 262 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -y+1 = -(y-1) by omega, show -y-1 = -(y+1) by omega]
    rw [ih, ih, ih, ih, ih]
    congr 1
    omega

def out (c e w u d : Bool) : Bool :=
  (262 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+u.toNat+d.toNat))

def band (t : ℕ) (d y : ℤ) : Bool :=
  if d=0 then decide (y=0)
  else if d=1 then decide (t%2=1 ∧ (y = -1 ∨ y=0 ∨ y=1))
  else if d=2 then decide (
    (t%4=2 ∧ (y = -2 ∨ y=2)) ∨
    (t%4=1 ∧ y=0) ∨
    (t%4=3 ∧ (y = -2 ∨ y=0 ∨ y=2)))
  else if d=3 then decide (
    ((t%4=0 ∨ t%4=1) ∧ (y = -1 ∨ y=1)) ∨
    (t%4=3 ∧ (y = -3 ∨ y = -2 ∨ y = -1 ∨ y=1 ∨ y=2 ∨ y=3)))
  else false

lemma band_neg (t : ℕ) (d y : ℤ) (h : d<0) : band t d y = false := by
  simp [band, show d≠0 by omega, show d≠1 by omega, show d≠2 by omega,
    show d≠3 by omega]

lemma band_far (t : ℕ) (d y : ℤ) (h : y < -3 ∨ 3 < y) : band t d y = false := by
  have h0 : y≠0 := by omega
  have h1 : y≠1 := by omega
  have h2 : y≠2 := by omega
  have h3 : y≠3 := by omega
  have hn1 : y≠ -1 := by omega
  have hn2 : y≠ -2 := by omega
  have hn3 : y≠ -3 := by omega
  simp [band,h0,h1,h2,h3,hn1,hn2,hn3]

set_option maxHeartbeats 1600000 in
lemma band_step (t : ℕ) (d y : ℤ) (hd : d ≤ 3) :
    band (t+1) d y = out (band t (d-1) y) (band t (d-2) y)
      (band t d y) (band t (d-1) (y+1)) (band t (d-1) (y-1)) := by
  by_cases hn : d < 0
  · simp (disch := omega) only [band_neg, out]; decide
  · have hd0 : 0 ≤ d := by omega
    by_cases hlo : y < -4
    · simp (disch := omega) only [band_far, out]; decide
    · by_cases hhi : 4 < y
      · simp (disch := omega) only [band_far, out]; decide
      · have hy0 : -4 ≤ y := by omega
        have hy1 : y ≤ 4 := by omega
        have ht : t%4<4 := Nat.mod_lt _ (by decide)
        have hp : (t+1)%4=(t%4+1)%4 := by omega
        have h2 : t%2=(t%4)%2 := by omega
        have h2p : (t+1)%2=((t%4+1)%4)%2 := by omega
        simp only [band, hp, h2, h2p]
        interval_cases d <;> interval_cases y <;> interval_cases h : t%4 <;> decide


lemma depth_off (t : ℕ) (d y : ℤ) (hd : d<0) :
    cell 262 t ((t:ℤ)-d) y = false := by
  by_cases hy : 0≤y
  · exact outside_plus t _ _ (by omega)
  · exact outside_minus t _ _ (by omega)

set_option maxHeartbeats 1600000 in
lemma band_correct : ∀ t : ℕ, 2≤t → ∀ d y : ℤ, d≤3 →
    cell 262 t ((t:ℤ)-d) y = band t d y := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht d y hd
    by_cases hn : d<0
    · rw [depth_off t d y hn, band_neg t d y hn]
    · by_cases hb : t=2
      · subst t
        by_cases hlo : y < -3
        · rw [outside_minus 2 _ _ (by omega), band_far _ _ _ (Or.inl hlo)]
        · by_cases hhi : 3 < y
          · rw [outside_plus 2 _ _ (by omega), band_far _ _ _ (Or.inr hhi)]
          · have hd0 : 0≤d := by omega
            have hy0 : -3≤y := by omega
            have hy1 : y≤3 := by omega
            interval_cases d <;> interval_cases y <;> decide
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
        have hn2 : 2≤n := by omega
        have ih' := ih n (by omega) hn2
        change out (cell 262 n ((n+1:ℕ)-d) y)
          (cell 262 n (((n+1:ℕ):ℤ)-d+1) y)
          (cell 262 n (((n+1:ℕ):ℤ)-d-1) y)
          (cell 262 n (((n+1:ℕ):ℤ)-d) (y+1))
          (cell 262 n (((n+1:ℕ):ℤ)-d) (y-1)) = band (n+1) d y
        rw [show ((n+1:ℕ):ℤ)-d = (n:ℤ)-(d-1) by push_cast; ring,
          show (n:ℤ)-(d-1)+1 = (n:ℤ)-(d-2) by ring,
          show (n:ℤ)-(d-1)-1 = (n:ℤ)-d by ring]
        rw [ih' (d-1) y (by omega), ih' (d-2) y (by omega),
          ih' d y hd, ih' (d-1) (y+1) (by omega), ih' (d-1) (y-1) (by omega)]
        exact (band_step n d y hd).symm


lemma mirror_x (t : ℕ) (x y : ℤ) : cell 262 t (-x) y = cell 262 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega]
    rw [ih, ih, ih, ih, ih]
    congr 1
    omega

def lookup (a : Array (Array Bool)) (x y : ℕ) : Bool :=
  ((a[x]?).getD #[])[y]?.getD false

def square (N : ℕ) (f : ℕ → ℕ → Bool) : Array (Array Bool) :=
  Array.ofFn fun x : Fin N => Array.ofFn fun y : Fin N => f x y

lemma lookup_square (N x y : ℕ) (f : ℕ → ℕ → Bool) :
    lookup (square N f) x y = if x<N ∧ y<N then f x y else false := by
  by_cases hx : x<N <;> by_cases hy : y<N <;>
    simp [lookup, square, hx, hy]

def prev (x : ℕ) : ℕ := if x=0 then 1 else x-1

def grid : ℕ → Array (Array Bool)
  | 0 => square 1 fun x y => decide (x=0 ∧ y=0)
  | n+1 =>
    let a := grid n
    square (n+2) fun x y =>
      out (lookup a x y) (lookup a (x+1) y) (lookup a (prev x) y)
        (lookup a x (y+1)) (lookup a x (prev y))

lemma cell_nat_prev_x (t x y : ℕ) :
    cell 262 t ((x:ℤ)-1) y = cell 262 t (prev x) y := by
  by_cases hx : x=0
  · subst x; simpa [prev] using mirror_x t 1 y
  · have hx1 : 1≤x := by omega
    simp only [prev, if_neg hx]
    congr 2
    omega

lemma cell_nat_prev_y (t x y : ℕ) :
    cell 262 t x ((y:ℤ)-1) = cell 262 t x (prev y) := by
  by_cases hy : y=0
  · subst y; simpa [prev] using mirror_y t x 1
  · have hy1 : 1≤y := by omega
    simp only [prev, if_neg hy]
    congr 2
    omega

lemma grid_correct (t x y : ℕ) : lookup (grid t) x y = cell 262 t x y := by
  induction t generalizing x y with
  | zero =>
    rw [grid, lookup_square]
    by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      simp_all [cell]
  | succ t ih =>
    rw [grid, lookup_square]
    split_ifs with hb
    · simp only [ih]
      rw [← cell_nat_prev_x, ← cell_nat_prev_y]
      rfl
    · symm
      apply outside_plus
      push_cast
      omega


lemma axis_step (n x : ℕ) :
    cell 262 (n+1) x 0 =
      out (cell 262 n x 0) (cell 262 n (x+1 : ℕ) 0)
        (cell 262 n (prev x) 0) (cell 262 n x 1) (cell 262 n x 1) := by
  change out (cell 262 n x 0) (cell 262 n ((x:ℤ)+1) 0)
    (cell 262 n ((x:ℤ)-1) 0) (cell 262 n x 1) (cell 262 n x (-1)) = _
  have hp := cell_nat_prev_x n x 0
  norm_num only [Nat.cast_zero] at hp
  rw [hp, mirror_y n x 1]
  simp only [Nat.cast_add, Nat.cast_one]

lemma inert (u : Bool) : out false false false u u = false := by
  cases u <;> decide

lemma boundary_block (n : ℕ) :
    out false (band n 2 0) false (band n 3 1) (band n 3 1) = false := by
  have h : n%4<4 := Nat.mod_lt _ (by decide)
  have h2 : n%2=(n%4)%2 := by omega
  simp only [band, h2]
  interval_cases h' : n%4 <;> decide

lemma band_at (n x : ℕ) (y : ℤ) (hn : 2≤n) (h : (n:ℤ)-x≤3) :
    cell 262 n x y = band n ((n:ℤ)-x) y := by
  convert band_correct n hn ((n:ℤ)-x) y h using 1 <;> congr 2 <;> omega

lemma zeros_from30
    (hbase : ∀ x : ℕ, x+3≤30 → cell 262 30 x 0 = false) :
    ∀ n : ℕ, 30≤n → ∀ x : ℕ, x+3≤n → cell 262 n x 0 = false := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x hx
    by_cases h30 : n=30
    · subst n; exact hbase x hx
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
      have hm : 30≤ m := by omega
      have ih' := ih m (by omega) hm
      by_cases hend : x+2=m
      · rw [band_at (m+1) x 0 (by omega) (by omega)]
        have hd : ((m+1:ℕ):ℤ)-(x:ℤ)=3 := by omega
        rw [hd]
        simp [band]
      · have hc : x+3≤ m := by omega
        have hp : prev x+3≤ m := by
          unfold prev
          split_ifs <;> omega
        rw [axis_step, ih' x hc, ih' (prev x) hp]
        by_cases he : x+3=m
        · have hband2 := band_at m (x+1) 0 (by omega) (by omega)
          have hband3 := band_at m x 1 (by omega) (by omega)
          have hd2 : (m:ℤ)-(x+1:ℕ)=2 := by omega
          have hd3 : (m:ℤ)-(x:ℤ)=3 := by omega
          rw [hband2,hband3,hd2,hd3]
          exact boundary_block m
        · rw [ih' (x+1) (by omega)]
          exact inert _


def mask (n x : ℕ) : Bool :=
  if x=n then true else if x+1=n ∨ x+2=n then decide (n%2=1) else false

lemma axis_pattern
    (hbase : ∀ x : ℕ, x+3≤30 → cell 262 30 x 0 = false)
    (n x : ℕ) (hn : 30≤n) : cell 262 n x 0 = mask n x := by
  by_cases hx : n<x
  · rw [outside_plus n x 0 (by omega)]
    simp [mask, show x≠n by omega, show ¬(x+1=n ∨ x+2=n) by omega]
  · by_cases h0 : x=n
    · subst x
      rw [band_at n n 0 (by omega) (by omega)]
      simp [mask, band]
    · by_cases h1 : x+1=n
      · rw [band_at n x 0 (by omega) (by omega)]
        have hd : (n:ℤ)-(x:ℤ)=1 := by omega
        rw [hd]
        simp [mask,band,h0,h1]
      · by_cases h2 : x+2=n
        · rw [band_at n x 0 (by omega) (by omega)]
          have hd : (n:ℤ)-(x:ℤ)=2 := by omega
          rw [hd]
          simp only [mask,if_neg h0,if_pos (Or.inr h2),band]
          have hr : n%4<4 := Nat.mod_lt _ (by decide)
          have hr2 : n%2=(n%4)%2 := by omega
          rw [hr2]
          interval_cases h : n%4 <;> decide
        · rw [zeros_from30 hbase n hn x (by omega)]
          simp [mask,h0,h1,h2]

lemma mask_sum (n : ℕ) (hn : 2≤n) :
    (∑ x ∈ Finset.range (n+1), if mask n x then (2:ℤ)^(n-x) else 0) =
      if n%2=1 then 7 else 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  rw [show m+2+1=m+3 by omega, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range m,
      if mask (m+2) x then (2:ℤ)^(m+2-x) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := Finset.mem_range.mp hx
    simp [mask, show x≠m+2 by omega] <;> omega
  rw [hz,zero_add]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  have h0 : m+2-m=2 := by omega
  have h1 : m+2-(m+1)=1 := by omega
  simp [mask, h0,h1]
  split_ifs <;> norm_num

end Rule262

namespace Rule262
open OMA.S_oeis_a280416

def packed (n : ℕ) : ℕ := ([1, 7, 68, 4958, 1048657, 1124345273, 4399120515137, 72907576994976227, 4722366553239463411972, 1241567999648454314789558158, 1298075452573746192583286063125505, 5448507178424410101623110201009226427905, 91343852333514063905230189514660322548816105473, 6131104619559778115173919316975995285539806317408598017, 1645504563451188228454487784356688777471158153213932540854091777, 1766927946675354359494185739970772198356797716181976680937001137577058305, 7588550360256760923265816430464753607871273873283649956568688797088956606582161409, 130371794457013490945347976380745996578650337773534504689826372700448931369801744756591263745, 8958978968841587144715176231794959361981368913995245917030265318724361105883433752049596921492163264513, 2462632432913602025881839346790199941116775460079672038954711731125656255811386969895919660287239268502988202573825, 2707685248164858261894182987140430663913726288061310699505727315015998816238090303912226003616933024253201065300525930551181313, 11908534176501200555538193189179639280762157498775599477607883101324194435561874791806334453767870988479087897616895483569465858314150084609, 209496998905364988206503000497182417904386571861627782296349992528202004351354056897416734420344076938423356972801851386243256033757707357817733304549377, 14742043358041709268640039309810772038285879165025631853459633325574669603266582005554955517348128314336727804400983323640256150098490803333420281704456559436211683329, 4149515568880992958512627537216285331303762790647008508386220318405590149674455527181878886304249982881893586159252841204618293763143226069941873144740932946849031808024914480332801, 4671939401297085924705374339112020376946900900722788827045144227380108185232511538848222969208985129978643112587654986793328069611784382034219336577416795393253936765360645964061247542905704284161, 21040543606193498700903151976648418550761083448405408652801653318367857646287754891240421809818836773952613807696240630014462488319647926426384918845665991627855830553381877530254881691792294491823655077292277761, 379032741614123731733362347928412151223780394100425727896086616498258285274614057961687282294570746950575539821264350947865126076455660655981481581525904060444116462725499942388899438285375656322019512226289738861609097153740801, 27312187117075883106631073287796022035768018755218072341551437796034414123212448209722398969226708276282085449043269903227765840257071265401872972841750754076081422329300631855126270828311183366898560573213614357963542102051834943304750833074177, 7872201988275395564559053648707139702746795212509725484128551563091458078915700786830417709929794368796275865101989986142444974389030907763177476856307498334128890367080003996476053553413243723993077970520873554538464939462466406334975910024339895984941086801923, 9076030935533343897020532643465169016127682122764050314072320672653515629533784520063907773403943579941564194324673625294175449871199049006703641988352190556205548691344178496114279835814764119324931610869451731537425474019295827050705064585262605222735685651827390353200723787776] : List ℕ).getD n 0

def snapshot (n : ℕ) : Array (Array Bool) :=
  square (n+1) fun x y => (packed n).testBit (x*(n+1)+y)

def bit (n x y : ℕ) : Bool :=
  if x<n+1 ∧ y<n+1 then (packed n).testBit (x*(n+1)+y) else false

lemma lookup_snapshot (n x y : ℕ) : lookup (snapshot n) x y = bit n x y := by
  rw [snapshot,lookup_square]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma transition_bits : ∀ n : Fin 30, ∀ x : Fin (n.val+2), ∀ y : Fin (n.val+2),
    out (bit n x y) (bit n (x+1) y) (bit n (prev x) y)
      (bit n x (y+1)) (bit n x (prev y)) = bit (n.val+1) x y := by
  decide +kernel


lemma transitions : ∀ n : Fin 30,
    square (n.val+2) (fun x y =>
      out (lookup (snapshot n) x y)
        (lookup (snapshot n) (x+1) y)
        (lookup (snapshot n) (prev x) y)
        (lookup (snapshot n) x (y+1))
        (lookup (snapshot n) x (prev y))) = snapshot (n.val+1) := by
  intro n
  change (Array.ofFn fun x : Fin (n.val+2) => Array.ofFn fun y : Fin (n.val+2) =>
      out (lookup (snapshot n) x y)
        (lookup (snapshot n) (x+1) y)
        (lookup (snapshot n) (prev x) y)
        (lookup (snapshot n) x (y+1))
        (lookup (snapshot n) x (prev y))) =
    (Array.ofFn fun x : Fin (n.val+2) => Array.ofFn fun y : Fin (n.val+2) =>
      (packed (n.val+1)).testBit (x.val*(n.val+2)+y.val))
  apply congrArg Array.ofFn
  funext x
  apply congrArg Array.ofFn
  funext y
  simp only [lookup_snapshot]
  calc
    _ = bit (n.val+1) x y := transition_bits n x y
    _ = _ := by
      rw [bit,if_pos (by constructor <;> omega)]

lemma grid_snapshot (n : ℕ) (hn : n≤30) : grid n = snapshot n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [grid, ih (by omega)]
    exact transitions ⟨n,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma base_grid : ∀ x : Fin 28, lookup (grid 30) x 0 = false := by
  rw [grid_snapshot 30 (by decide)]
  decide +kernel

lemma base30 : ∀ x : ℕ, x+3≤30 → cell 262 30 x 0 = false := by
  intro x hx
  have hg := grid_correct 30 x 0
  norm_num only [Nat.cast_zero] at hg
  rw [← hg]
  exact base_grid ⟨x,by omega⟩

lemma a_eventual (n : ℕ) (hn : 30≤n) :
    a n = if n%2=1 then 7 else 1 := by
  unfold a
  simp_rw [axis_pattern base30 n _ hn]
  exact mask_sum n (by omega)

theorem recurrence (n : ℕ) (hn : 32≤n) : (a n : ℚ) = a (n-2) := by
  rw [a_eventual n (by omega), a_eventual (n-2) (by omega)]
  rw [show (n-2)%2=n%2 by omega]


def evaluatedA (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), if lookup (grid n) k 0 then (2:ℤ)^(n-k) else 0

lemma evaluatedA_eq (n : ℕ) : evaluatedA n = a n := by
  simp only [evaluatedA,a,grid_correct,Nat.cast_zero]

def initialValue (n : ℕ) : ℤ := ([1, 3, 1, 7, 17, 39, 65, 199, 65, 455, 1025, 2055, 4097, 8199, 16385, 32775, 65537, 131079, 262145, 524295, 1048577, 2097159, 4194305, 8388615, 16777217, 33554439, 67108865, 134217735, 268435457, 805306375] : List ℤ).getD n 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma initial_grid : ∀ n : Fin 30, evaluatedA n = initialValue n := by
  have h : ∀ n : Fin 30,
      (∑ k ∈ Finset.range (n.val+1),
        if lookup (snapshot n) k 0 then (2:ℤ)^(n.val-k) else 0) = initialValue n := by
    decide +kernel
  intro n
  simpa only [evaluatedA, grid_snapshot n (by omega)] using h n

lemma initial (n : ℕ) (hn : n<30) : a n = initialValue n := by
  rw [← evaluatedA_eq]
  exact initial_grid ⟨n,hn⟩

open PowerSeries

private lemma recurrence' (n : ℕ) (hn : 31 < n) : (a n : ℚ) = a (n - 2) := recurrence n (by omega)

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by rw [initial 0 (by norm_num)]; rfl)
private lemma v1 : (a 1 : ℚ) = 3 := by exact_mod_cast (show a 1 = 3 by rw [initial 1 (by norm_num)]; rfl)
private lemma v2 : (a 2 : ℚ) = 1 := by exact_mod_cast (show a 2 = 1 by rw [initial 2 (by norm_num)]; rfl)
private lemma v3 : (a 3 : ℚ) = 7 := by exact_mod_cast (show a 3 = 7 by rw [initial 3 (by norm_num)]; rfl)
private lemma v4 : (a 4 : ℚ) = 17 := by exact_mod_cast (show a 4 = 17 by rw [initial 4 (by norm_num)]; rfl)
private lemma v5 : (a 5 : ℚ) = 39 := by exact_mod_cast (show a 5 = 39 by rw [initial 5 (by norm_num)]; rfl)
private lemma v6 : (a 6 : ℚ) = 65 := by exact_mod_cast (show a 6 = 65 by rw [initial 6 (by norm_num)]; rfl)
private lemma v7 : (a 7 : ℚ) = 199 := by exact_mod_cast (show a 7 = 199 by rw [initial 7 (by norm_num)]; rfl)
private lemma v8 : (a 8 : ℚ) = 65 := by exact_mod_cast (show a 8 = 65 by rw [initial 8 (by norm_num)]; rfl)
private lemma v9 : (a 9 : ℚ) = 455 := by exact_mod_cast (show a 9 = 455 by rw [initial 9 (by norm_num)]; rfl)
private lemma v10 : (a 10 : ℚ) = 1025 := by exact_mod_cast (show a 10 = 1025 by rw [initial 10 (by norm_num)]; rfl)
private lemma v11 : (a 11 : ℚ) = 2055 := by exact_mod_cast (show a 11 = 2055 by rw [initial 11 (by norm_num)]; rfl)
private lemma v12 : (a 12 : ℚ) = 4097 := by exact_mod_cast (show a 12 = 4097 by rw [initial 12 (by norm_num)]; rfl)
private lemma v13 : (a 13 : ℚ) = 8199 := by exact_mod_cast (show a 13 = 8199 by rw [initial 13 (by norm_num)]; rfl)
private lemma v14 : (a 14 : ℚ) = 16385 := by exact_mod_cast (show a 14 = 16385 by rw [initial 14 (by norm_num)]; rfl)
private lemma v15 : (a 15 : ℚ) = 32775 := by exact_mod_cast (show a 15 = 32775 by rw [initial 15 (by norm_num)]; rfl)
private lemma v16 : (a 16 : ℚ) = 65537 := by exact_mod_cast (show a 16 = 65537 by rw [initial 16 (by norm_num)]; rfl)
private lemma v17 : (a 17 : ℚ) = 131079 := by exact_mod_cast (show a 17 = 131079 by rw [initial 17 (by norm_num)]; rfl)
private lemma v18 : (a 18 : ℚ) = 262145 := by exact_mod_cast (show a 18 = 262145 by rw [initial 18 (by norm_num)]; rfl)
private lemma v19 : (a 19 : ℚ) = 524295 := by exact_mod_cast (show a 19 = 524295 by rw [initial 19 (by norm_num)]; rfl)
private lemma v20 : (a 20 : ℚ) = 1048577 := by exact_mod_cast (show a 20 = 1048577 by rw [initial 20 (by norm_num)]; rfl)
private lemma v21 : (a 21 : ℚ) = 2097159 := by exact_mod_cast (show a 21 = 2097159 by rw [initial 21 (by norm_num)]; rfl)
private lemma v22 : (a 22 : ℚ) = 4194305 := by exact_mod_cast (show a 22 = 4194305 by rw [initial 22 (by norm_num)]; rfl)
private lemma v23 : (a 23 : ℚ) = 8388615 := by exact_mod_cast (show a 23 = 8388615 by rw [initial 23 (by norm_num)]; rfl)
private lemma v24 : (a 24 : ℚ) = 16777217 := by exact_mod_cast (show a 24 = 16777217 by rw [initial 24 (by norm_num)]; rfl)
private lemma v25 : (a 25 : ℚ) = 33554439 := by exact_mod_cast (show a 25 = 33554439 by rw [initial 25 (by norm_num)]; rfl)
private lemma v26 : (a 26 : ℚ) = 67108865 := by exact_mod_cast (show a 26 = 67108865 by rw [initial 26 (by norm_num)]; rfl)
private lemma v27 : (a 27 : ℚ) = 134217735 := by exact_mod_cast (show a 27 = 134217735 by rw [initial 27 (by norm_num)]; rfl)
private lemma v28 : (a 28 : ℚ) = 268435457 := by exact_mod_cast (show a 28 = 268435457 by rw [initial 28 (by norm_num)]; rfl)
private lemma v29 : (a 29 : ℚ) = 805306375 := by exact_mod_cast (show a 29 = 805306375 by rw [initial 29 (by norm_num)]; rfl)
private lemma v30 : (a 30 : ℚ) = 1 := by exact_mod_cast (show a 30 = 1 by rw [a_eventual 30 (by norm_num)]; rfl)
private lemma v31 : (a 31 : ℚ) = 7 := by exact_mod_cast (show a 31 = 7 by rw [a_eventual 31 (by norm_num)]; rfl)

private lemma recD (m : ℕ) : (-1 : ℚ) * (a (m + 32) : ℚ) + (1 : ℚ) * (a (m + 30) : ℚ) = 0 := by
  have h := recurrence' (m + 32) (by omega)
  rw [show m + 32 - 2 = m + 30 by omega] at h
  linarith

set_option maxHeartbeats 0 in
private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 2 - 1 : PowerSeries ℚ) = 805306368 * X ^ 31 + 268435456 * X ^ 30 - 671088640 * X ^ 29 - 201326592 * X ^ 28 - 100663296 * X ^ 27 - 50331648 * X ^ 26 - 25165824 * X ^ 25 - 12582912 * X ^ 24 - 6291456 * X ^ 23 - 3145728 * X ^ 22 - 1572864 * X ^ 21 - 786432 * X ^ 20 - 393216 * X ^ 19 - 196608 * X ^ 18 - 98304 * X ^ 17 - 49152 * X ^ 16 - 24576 * X ^ 15 - 12288 * X ^ 14 - 6144 * X ^ 13 - 3072 * X ^ 12 - 1600 * X ^ 11 - 960 * X ^ 10 - 256 * X ^ 9 - 160 * X ^ 7 - 48 * X ^ 6 - 32 * X ^ 5 - 16 * X ^ 4 - 4 * X ^ 3 - 3 * X - 1 := by
  have el : ∀ S : PowerSeries ℚ, S * (X ^ 2 - 1 : PowerSeries ℚ) = PowerSeries.C (-1 : ℚ) * (S * X ^ 0) + PowerSeries.C (1 : ℚ) * (S * X ^ 2) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (805306368 * X ^ 31 + 268435456 * X ^ 30 - 671088640 * X ^ 29 - 201326592 * X ^ 28 - 100663296 * X ^ 27 - 50331648 * X ^ 26 - 25165824 * X ^ 25 - 12582912 * X ^ 24 - 6291456 * X ^ 23 - 3145728 * X ^ 22 - 1572864 * X ^ 21 - 786432 * X ^ 20 - 393216 * X ^ 19 - 196608 * X ^ 18 - 98304 * X ^ 17 - 49152 * X ^ 16 - 24576 * X ^ 15 - 12288 * X ^ 14 - 6144 * X ^ 13 - 3072 * X ^ 12 - 1600 * X ^ 11 - 960 * X ^ 10 - 256 * X ^ 9 - 160 * X ^ 7 - 48 * X ^ 6 - 32 * X ^ 5 - 16 * X ^ 4 - 4 * X ^ 3 - 3 * X - 1 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (-1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (-3 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (-4 : ℚ) + (X ^ 4 : PowerSeries ℚ) * PowerSeries.C (-16 : ℚ) + (X ^ 5 : PowerSeries ℚ) * PowerSeries.C (-32 : ℚ) + (X ^ 6 : PowerSeries ℚ) * PowerSeries.C (-48 : ℚ) + (X ^ 7 : PowerSeries ℚ) * PowerSeries.C (-160 : ℚ) + (X ^ 9 : PowerSeries ℚ) * PowerSeries.C (-256 : ℚ) + (X ^ 10 : PowerSeries ℚ) * PowerSeries.C (-960 : ℚ) + (X ^ 11 : PowerSeries ℚ) * PowerSeries.C (-1600 : ℚ) + (X ^ 12 : PowerSeries ℚ) * PowerSeries.C (-3072 : ℚ) + (X ^ 13 : PowerSeries ℚ) * PowerSeries.C (-6144 : ℚ) + (X ^ 14 : PowerSeries ℚ) * PowerSeries.C (-12288 : ℚ) + (X ^ 15 : PowerSeries ℚ) * PowerSeries.C (-24576 : ℚ) + (X ^ 16 : PowerSeries ℚ) * PowerSeries.C (-49152 : ℚ) + (X ^ 17 : PowerSeries ℚ) * PowerSeries.C (-98304 : ℚ) + (X ^ 18 : PowerSeries ℚ) * PowerSeries.C (-196608 : ℚ) + (X ^ 19 : PowerSeries ℚ) * PowerSeries.C (-393216 : ℚ) + (X ^ 20 : PowerSeries ℚ) * PowerSeries.C (-786432 : ℚ) + (X ^ 21 : PowerSeries ℚ) * PowerSeries.C (-1572864 : ℚ) + (X ^ 22 : PowerSeries ℚ) * PowerSeries.C (-3145728 : ℚ) + (X ^ 23 : PowerSeries ℚ) * PowerSeries.C (-6291456 : ℚ) + (X ^ 24 : PowerSeries ℚ) * PowerSeries.C (-12582912 : ℚ) + (X ^ 25 : PowerSeries ℚ) * PowerSeries.C (-25165824 : ℚ) + (X ^ 26 : PowerSeries ℚ) * PowerSeries.C (-50331648 : ℚ) + (X ^ 27 : PowerSeries ℚ) * PowerSeries.C (-100663296 : ℚ) + (X ^ 28 : PowerSeries ℚ) * PowerSeries.C (-201326592 : ℚ) + (X ^ 29 : PowerSeries ℚ) * PowerSeries.C (-671088640 : ℚ) + (X ^ 30 : PowerSeries ℚ) * PowerSeries.C (268435456 : ℚ) + (X ^ 31 : PowerSeries ℚ) * PowerSeries.C (805306368 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 32 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 32 := ⟨n - 32, by omega⟩
    have hr := recD m
    simp
    linarith

end Rule262

theorem OMA.solution : type_of% @OMA.S_oeis_a280416.main :=
  ⟨Rule262.recurrence', Rule262.generating_function⟩
