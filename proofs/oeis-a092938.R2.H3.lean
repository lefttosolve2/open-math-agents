import OMAReductions.R_oeis_a092938_R2

/-! Step oeis-a092938.R2.H3: every prime `3 < q ≤ 10^6` has a prime `p < q` with `2q - p` prime.

For each `n` the kernel checks that `n` is not prime or that some odd prime `p ≤ 601` has `p < n`
and `2n - p` prime; a Python search shows `601` suffices. Primality below `1415^2 = 2002225` is
coprimality with `1414!` (with `22!`, `37!` and a list for small numbers); it is the test of the
merged certificate `proofs/OeisA262403.conjecture_2.R1.H1.lean` with larger bounds. The range
`[4, 1415)` is one kernel check with the general test; `[1415, 1001415)` is split into 100 kernel
checks of 10000 numbers using a lean test (`gcd` with `1414!` and raw `Nat` operations, which the
kernel evaluates with GMP). The checks run in 4 theorems, sequentially within each theorem, so
that only 4 kernel caches are alive at a time. -/

namespace A092938Cert

private def bigFact : ℕ := 414388600979438922437953560892797025790427244357373563561409783875090341328043455055618530482779454025698028980929939400549682988988372667124299638065015578988565587480636113160968576620151141581479877751009615529923451880384994396840076559266117200789391065920425887715270730407108539901759488888200186476958583481572479288639097855322408428437104347446726852530081108027888246309549820769022959751204355364964834709203594427204408381739297768290276497679325455536323526741775473504350052041419640585660693352032979689814135840083094113246007474343896229466163642552408782776094065717179017397214542587014077277376620980307617938748680168466965704498404635555589384392126982026214711649343685973846212990930711537209693894108762015610898429538227854817218820118592394681869899952460529830693347766206628509801844864405935278996770097817573239592888251961019613298931276908102789687972570759926630539685518500045229139902607954857220880618013314632443565357279427468981750122467834255287667339602732812503828096580959455097031391428499001402685553023383802792049819470896906030921925557978932218765949412305686571432556131061635536330271957529363568265193157613915161296845089187977924249106716275725417196755710220749773245448342201275736971638652654029543708301141487982792010023044233400137985263745676973794062541288083683927900580378507893767140446414476792290470031554953393605538629428156712468399846933564462812793197015070774797226389920993913256705450228719787496378885984297170268983684143799798264474936602563585436754781999926861219891716702580745072411592205823071983810234369515938081045149497199477762927877530830664129660838916746642767709594635026317380745523361880741334648640832596603676348251623219925499445150440364384603786626542410519933082824947640775095814189699291029459414831370965472507832307235297199130958933640052497729281503973926028306074065317297280634183703359137165872814545516095990501682621758949758630419979322058748040373916653505891847979607840830159584795026847057354107301735677805851713657753439965313916617648640970361340219286687105606113418165620658589674037042617700447956394239880402635106038267239684493475354073686603389175708386450712416127086456352728643486428817988681256604118712516364240620849739616039963598251558567152288859078367600536444479132728896044899283504314398893710813072049157750439872672069051877488746376725509747603959366446545635936904393105854510024362740638632600772626452172174547734038928634991862897463270929612056520138147179763617379324968393098481228344103390897740294934643335555621570805083259606357406326140417819856452317388695256248348465890146057584151547023857497150748898027695728127079360108345166745476608998089969370735073064486969038588976711861827189361546443053648723785294525579942559703055563679619174106992081168745096861747017185435950879089012199641751482684104944878364643937177536316206401844024290786441207999758742104471067944937083257806717966656480081005242269577206970404659398390151911571146310693763541488000479463043627106606095484024170766567060515557141336072241696378362373079765257113505716295586454757347092627351129315425858268759821062904479572676295911178572059754082332281235900161249835023715946185048616191813999100974974612338910990787318872900849127627172496715284037328556865460084110785142740494771420254316665599983578896293190356532565732547869978222096608612034023052214988055327080191363628307007831752007677814081634098165099469067080475507298653587903535382528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem bigFact_eq : bigFact = Nat.factorial 1414 := by decide +kernel

/-- `n` is coprime to `B!` iff `n` is prime, for `B < n < (B + 1) ^ 2`. -/
private theorem coprime_fact_iff (B n : ℕ) (h0 : 2 ≤ B) (h1 : B < n) (h2 : n < (B + 1) * (B + 1)) :
    n.Coprime B.factorial ↔ n.Prime := by
  constructor
  · intro hc
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ B := by
      by_contra hcon
      have h3 : B + 1 ≤ n.minFac := by omega
      have h4 : (B + 1) * (B + 1) ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul h3 h3
      omega
    have hd := Nat.dvd_factorial (Nat.minFac_pos n) hb
    exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one
      (hc ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd)
  · exact fun hp => hp.coprime_iff_not_dvd.mpr (fun hd => (by omega : ¬ n ≤ B) ((hp.dvd_factorial).mp hd))

private def smallPrime (n : ℕ) : Bool := decide (n ∈ [2, 3, 5, 7, 11, 13, 17, 19])

/-- Primality test, valid below `2002225`. -/
private def test (n : ℕ) : Bool :=
  if n ≤ 22 then smallPrime n
  else if n ≤ 528 then decide (n.Coprime (Nat.factorial 22))
  else if n ≤ 1443 then decide (n.Coprime (Nat.factorial 37))
  else decide (n.Coprime bigFact)

private theorem test_eq (n : ℕ) (hn : n < 2002225) : test n = true ↔ n.Prime := by
  unfold test
  split
  next h =>
    have small : ∀ i : Fin 23, smallPrime i.val = true ↔ i.val.Prime := by decide +kernel
    exact small ⟨n, by omega⟩
  next h =>
    split
    next h' =>
      rw [decide_eq_true_eq]
      exact coprime_fact_iff 22 n (by norm_num) (by omega) (by omega)
    next h' =>
      split
      next h'' =>
        rw [decide_eq_true_eq]
        exact coprime_fact_iff 37 n (by norm_num) (by omega) (by omega)
      next h'' =>
        rw [decide_eq_true_eq, bigFact_eq]
        exact coprime_fact_iff 1414 n (by norm_num) (by omega) (by omega)

/-- The odd primes up to `601`. -/
private def plist : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]

private theorem plist_ok : plist.all (fun p => decide (p ≤ 601) && test p) = true := by decide +kernel

private theorem plist_prime (p : ℕ) (hp : p ∈ plist) : p.Prime ∧ p ≤ 601 := by
  have h := List.all_eq_true.mp plist_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(test_eq p (by omega)).mp h.2, h.1⟩

/-! ### Small range `[4, 1415)`: general test. -/

private def search0 (n : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps => (decide (p < n) && test (2 * n - p)) || search0 n ps

private theorem search0_sound (n : ℕ) : ∀ l : List ℕ, search0 n l = true →
    ∃ p ∈ l, p < n ∧ test (2 * n - p) = true := by
  intro l
  induction l with
  | nil => intro h; simp [search0] at h
  | cons p ps ih =>
    intro h
    simp only [search0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨p, by simp, h1, h2⟩
    · obtain ⟨p', hp1, hp2, hp3⟩ := ih h
      exact ⟨p', by simp [hp1], hp2, hp3⟩

private def low : ℕ → ℕ → Bool
  | _, 0 => true
  | a, l + 1 => (!test a || search0 a plist) && low (a + 1) l

private theorem low_sound : ∀ l a, low a l = true → ∀ n, a ≤ n → n < a + l →
    (!test n || search0 n plist) = true := by
  intro l
  induction l with
  | zero => intro a _ n h1 h2; omega
  | succ l ih =>
    intro a h n h1 h2
    simp only [low, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih (a + 1) h.2 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem low_ok : low 4 1411 = true := by decide +kernel

private theorem small_case (q : ℕ) (hq : q.Prime) (h1 : 4 ≤ q) (h2 : q < 1415) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime := by
  have hg := low_sound 1411 4 low_ok q h1 (by omega)
  rw [(test_eq q (by omega)).mpr hq, Bool.not_true, Bool.false_or] at hg
  obtain ⟨p, hpl, hpq, htr⟩ := search0_sound q plist hg
  exact ⟨p, (plist_prime p hpl).1, hpq, (test_eq _ (by omega)).mp htr⟩

/-! ### Large range: lean test with raw `Nat` operations. -/

/-- Primality for `1414 < n < 2002225`. -/
private def isP (n : ℕ) : Bool := Nat.beq (Nat.gcd n bigFact) 1

private theorem isP_iff (n : ℕ) (h1 : 1414 < n) (h2 : n < 2002225) : isP n = true ↔ n.Prime := by
  rw [← coprime_fact_iff 1414 n (by norm_num) h1 h2, ← bigFact_eq]
  unfold isP Nat.Coprime
  constructor
  · exact Nat.eq_of_beq_eq_true
  · intro h; rw [h]; rfl

/-- Lazy search for `p` in the list with `2n - p` prime. -/
private noncomputable def srch (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih => isP (Nat.sub (Nat.mul 2 n) p) || ih) l

private theorem srch_cons (n p : ℕ) (ps : List ℕ) :
    srch n (p :: ps) = (isP (2 * n - p) || srch n ps) := rfl

private theorem srch_sound (n : ℕ) : ∀ l : List ℕ, srch n l = true →
    ∃ p ∈ l, isP (2 * n - p) = true := by
  intro l
  induction l with
  | nil => intro h; exact (Bool.false_ne_true h).elim
  | cons p ps ih =>
    intro h
    rw [srch_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, by simp, h⟩
    · obtain ⟨p', hp1, hp2⟩ := ih h
      exact ⟨p', by simp [hp1], hp2⟩

/-- A factor `2, 3, 5, 7`, or not prime, or a witness. -/
private noncomputable def good (n : ℕ) : Bool :=
  Nat.beq (Nat.mod n 2) 0 || Nat.beq (Nat.mod n 3) 0 || Nat.beq (Nat.mod n 5) 0 ||
    Nat.beq (Nat.mod n 7) 0 || !isP n || srch n plist

private theorem good_sound (n : ℕ) (h1 : 1414 < n) (h2 : n ≤ 1000000) (hp : n.Prime)
    (hg : good n = true) : ∃ p ∈ plist, isP (2 * n - p) = true := by
  have hd : ∀ d, 2 ≤ d → d < n → Nat.beq (Nat.mod n d) 0 = false := fun d hd hdn => by
    cases h : Nat.beq (Nat.mod n d) 0
    · rfl
    · exact absurd (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)))
        (by omega)
  have hi : isP n = true := (isP_iff n h1 (by omega)).mpr hp
  unfold good at hg
  rw [hd 2 (by norm_num) (by omega), hd 3 (by norm_num) (by omega), hd 5 (by norm_num) (by omega),
    hd 7 (by norm_num) (by omega), hi] at hg
  simp only [Bool.false_or, Bool.not_true] at hg
  exact srch_sound n plist hg

/-- `good a && good (a + 1) && ... && good (a + l - 1)`. -/
private noncomputable def chunk (a l : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih a => good a && ih (Nat.succ a)) l a

private theorem chunk_succ (a l : ℕ) : chunk a (l + 1) = (good a && chunk (a + 1) l) := rfl

private theorem chunk_sound : ∀ l a, chunk a l = true → ∀ n, a ≤ n → n < a + l → good n = true := by
  intro l
  induction l with
  | zero => intro a _ n h1 h2; omega
  | succ l ih =>
    intro a h n h1 h2
    rw [chunk_succ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih (a + 1) h.2 n (by omega) (by omega)

private theorem extend {S A B : ℕ} (hA : ∀ n, S ≤ n → n < A → good n = true)
    (hc : chunk A 10000 = true) (hB : B = A + 10000) : ∀ n, S ≤ n → n < B → good n = true :=
  fun n h1 h2 => if h : n < A then hA n h1 h else chunk_sound 10000 A hc n (by omega) (by omega)

private theorem join {S M B : ℕ} (h1 : ∀ n, S ≤ n → n < M → good n = true)
    (h2 : ∀ n, M ≤ n → n < B → good n = true) : ∀ n, S ≤ n → n < B → good n = true :=
  fun n hs hb => if h : n < M then h1 n hs h else h2 n (by omega) hb

private theorem start (S : ℕ) : ∀ n, S ≤ n → n < S → good n = true := fun n h1 h2 => absurd h2 (by omega)

set_option maxHeartbeats 0 in
private theorem part0 : ∀ n, 1415 ≤ n → n < 251415 → good n = true := by
  have h0 : ∀ n, 1415 ≤ n → n < 11415 → good n = true :=
    extend (start 1415) (by decide +kernel) rfl
  have h1 : ∀ n, 1415 ≤ n → n < 21415 → good n = true :=
    extend h0 (by decide +kernel) rfl
  have h2 : ∀ n, 1415 ≤ n → n < 31415 → good n = true :=
    extend h1 (by decide +kernel) rfl
  have h3 : ∀ n, 1415 ≤ n → n < 41415 → good n = true :=
    extend h2 (by decide +kernel) rfl
  have h4 : ∀ n, 1415 ≤ n → n < 51415 → good n = true :=
    extend h3 (by decide +kernel) rfl
  have h5 : ∀ n, 1415 ≤ n → n < 61415 → good n = true :=
    extend h4 (by decide +kernel) rfl
  have h6 : ∀ n, 1415 ≤ n → n < 71415 → good n = true :=
    extend h5 (by decide +kernel) rfl
  have h7 : ∀ n, 1415 ≤ n → n < 81415 → good n = true :=
    extend h6 (by decide +kernel) rfl
  have h8 : ∀ n, 1415 ≤ n → n < 91415 → good n = true :=
    extend h7 (by decide +kernel) rfl
  have h9 : ∀ n, 1415 ≤ n → n < 101415 → good n = true :=
    extend h8 (by decide +kernel) rfl
  have h10 : ∀ n, 1415 ≤ n → n < 111415 → good n = true :=
    extend h9 (by decide +kernel) rfl
  have h11 : ∀ n, 1415 ≤ n → n < 121415 → good n = true :=
    extend h10 (by decide +kernel) rfl
  have h12 : ∀ n, 1415 ≤ n → n < 131415 → good n = true :=
    extend h11 (by decide +kernel) rfl
  have h13 : ∀ n, 1415 ≤ n → n < 141415 → good n = true :=
    extend h12 (by decide +kernel) rfl
  have h14 : ∀ n, 1415 ≤ n → n < 151415 → good n = true :=
    extend h13 (by decide +kernel) rfl
  have h15 : ∀ n, 1415 ≤ n → n < 161415 → good n = true :=
    extend h14 (by decide +kernel) rfl
  have h16 : ∀ n, 1415 ≤ n → n < 171415 → good n = true :=
    extend h15 (by decide +kernel) rfl
  have h17 : ∀ n, 1415 ≤ n → n < 181415 → good n = true :=
    extend h16 (by decide +kernel) rfl
  have h18 : ∀ n, 1415 ≤ n → n < 191415 → good n = true :=
    extend h17 (by decide +kernel) rfl
  have h19 : ∀ n, 1415 ≤ n → n < 201415 → good n = true :=
    extend h18 (by decide +kernel) rfl
  have h20 : ∀ n, 1415 ≤ n → n < 211415 → good n = true :=
    extend h19 (by decide +kernel) rfl
  have h21 : ∀ n, 1415 ≤ n → n < 221415 → good n = true :=
    extend h20 (by decide +kernel) rfl
  have h22 : ∀ n, 1415 ≤ n → n < 231415 → good n = true :=
    extend h21 (by decide +kernel) rfl
  have h23 : ∀ n, 1415 ≤ n → n < 241415 → good n = true :=
    extend h22 (by decide +kernel) rfl
  have h24 : ∀ n, 1415 ≤ n → n < 251415 → good n = true :=
    extend h23 (by decide +kernel) rfl
  exact h24

set_option maxHeartbeats 0 in
private theorem part1 : ∀ n, 251415 ≤ n → n < 501415 → good n = true := by
  have h0 : ∀ n, 251415 ≤ n → n < 261415 → good n = true :=
    extend (start 251415) (by decide +kernel) rfl
  have h1 : ∀ n, 251415 ≤ n → n < 271415 → good n = true :=
    extend h0 (by decide +kernel) rfl
  have h2 : ∀ n, 251415 ≤ n → n < 281415 → good n = true :=
    extend h1 (by decide +kernel) rfl
  have h3 : ∀ n, 251415 ≤ n → n < 291415 → good n = true :=
    extend h2 (by decide +kernel) rfl
  have h4 : ∀ n, 251415 ≤ n → n < 301415 → good n = true :=
    extend h3 (by decide +kernel) rfl
  have h5 : ∀ n, 251415 ≤ n → n < 311415 → good n = true :=
    extend h4 (by decide +kernel) rfl
  have h6 : ∀ n, 251415 ≤ n → n < 321415 → good n = true :=
    extend h5 (by decide +kernel) rfl
  have h7 : ∀ n, 251415 ≤ n → n < 331415 → good n = true :=
    extend h6 (by decide +kernel) rfl
  have h8 : ∀ n, 251415 ≤ n → n < 341415 → good n = true :=
    extend h7 (by decide +kernel) rfl
  have h9 : ∀ n, 251415 ≤ n → n < 351415 → good n = true :=
    extend h8 (by decide +kernel) rfl
  have h10 : ∀ n, 251415 ≤ n → n < 361415 → good n = true :=
    extend h9 (by decide +kernel) rfl
  have h11 : ∀ n, 251415 ≤ n → n < 371415 → good n = true :=
    extend h10 (by decide +kernel) rfl
  have h12 : ∀ n, 251415 ≤ n → n < 381415 → good n = true :=
    extend h11 (by decide +kernel) rfl
  have h13 : ∀ n, 251415 ≤ n → n < 391415 → good n = true :=
    extend h12 (by decide +kernel) rfl
  have h14 : ∀ n, 251415 ≤ n → n < 401415 → good n = true :=
    extend h13 (by decide +kernel) rfl
  have h15 : ∀ n, 251415 ≤ n → n < 411415 → good n = true :=
    extend h14 (by decide +kernel) rfl
  have h16 : ∀ n, 251415 ≤ n → n < 421415 → good n = true :=
    extend h15 (by decide +kernel) rfl
  have h17 : ∀ n, 251415 ≤ n → n < 431415 → good n = true :=
    extend h16 (by decide +kernel) rfl
  have h18 : ∀ n, 251415 ≤ n → n < 441415 → good n = true :=
    extend h17 (by decide +kernel) rfl
  have h19 : ∀ n, 251415 ≤ n → n < 451415 → good n = true :=
    extend h18 (by decide +kernel) rfl
  have h20 : ∀ n, 251415 ≤ n → n < 461415 → good n = true :=
    extend h19 (by decide +kernel) rfl
  have h21 : ∀ n, 251415 ≤ n → n < 471415 → good n = true :=
    extend h20 (by decide +kernel) rfl
  have h22 : ∀ n, 251415 ≤ n → n < 481415 → good n = true :=
    extend h21 (by decide +kernel) rfl
  have h23 : ∀ n, 251415 ≤ n → n < 491415 → good n = true :=
    extend h22 (by decide +kernel) rfl
  have h24 : ∀ n, 251415 ≤ n → n < 501415 → good n = true :=
    extend h23 (by decide +kernel) rfl
  exact h24

set_option maxHeartbeats 0 in
private theorem part2 : ∀ n, 501415 ≤ n → n < 751415 → good n = true := by
  have h0 : ∀ n, 501415 ≤ n → n < 511415 → good n = true :=
    extend (start 501415) (by decide +kernel) rfl
  have h1 : ∀ n, 501415 ≤ n → n < 521415 → good n = true :=
    extend h0 (by decide +kernel) rfl
  have h2 : ∀ n, 501415 ≤ n → n < 531415 → good n = true :=
    extend h1 (by decide +kernel) rfl
  have h3 : ∀ n, 501415 ≤ n → n < 541415 → good n = true :=
    extend h2 (by decide +kernel) rfl
  have h4 : ∀ n, 501415 ≤ n → n < 551415 → good n = true :=
    extend h3 (by decide +kernel) rfl
  have h5 : ∀ n, 501415 ≤ n → n < 561415 → good n = true :=
    extend h4 (by decide +kernel) rfl
  have h6 : ∀ n, 501415 ≤ n → n < 571415 → good n = true :=
    extend h5 (by decide +kernel) rfl
  have h7 : ∀ n, 501415 ≤ n → n < 581415 → good n = true :=
    extend h6 (by decide +kernel) rfl
  have h8 : ∀ n, 501415 ≤ n → n < 591415 → good n = true :=
    extend h7 (by decide +kernel) rfl
  have h9 : ∀ n, 501415 ≤ n → n < 601415 → good n = true :=
    extend h8 (by decide +kernel) rfl
  have h10 : ∀ n, 501415 ≤ n → n < 611415 → good n = true :=
    extend h9 (by decide +kernel) rfl
  have h11 : ∀ n, 501415 ≤ n → n < 621415 → good n = true :=
    extend h10 (by decide +kernel) rfl
  have h12 : ∀ n, 501415 ≤ n → n < 631415 → good n = true :=
    extend h11 (by decide +kernel) rfl
  have h13 : ∀ n, 501415 ≤ n → n < 641415 → good n = true :=
    extend h12 (by decide +kernel) rfl
  have h14 : ∀ n, 501415 ≤ n → n < 651415 → good n = true :=
    extend h13 (by decide +kernel) rfl
  have h15 : ∀ n, 501415 ≤ n → n < 661415 → good n = true :=
    extend h14 (by decide +kernel) rfl
  have h16 : ∀ n, 501415 ≤ n → n < 671415 → good n = true :=
    extend h15 (by decide +kernel) rfl
  have h17 : ∀ n, 501415 ≤ n → n < 681415 → good n = true :=
    extend h16 (by decide +kernel) rfl
  have h18 : ∀ n, 501415 ≤ n → n < 691415 → good n = true :=
    extend h17 (by decide +kernel) rfl
  have h19 : ∀ n, 501415 ≤ n → n < 701415 → good n = true :=
    extend h18 (by decide +kernel) rfl
  have h20 : ∀ n, 501415 ≤ n → n < 711415 → good n = true :=
    extend h19 (by decide +kernel) rfl
  have h21 : ∀ n, 501415 ≤ n → n < 721415 → good n = true :=
    extend h20 (by decide +kernel) rfl
  have h22 : ∀ n, 501415 ≤ n → n < 731415 → good n = true :=
    extend h21 (by decide +kernel) rfl
  have h23 : ∀ n, 501415 ≤ n → n < 741415 → good n = true :=
    extend h22 (by decide +kernel) rfl
  have h24 : ∀ n, 501415 ≤ n → n < 751415 → good n = true :=
    extend h23 (by decide +kernel) rfl
  exact h24

set_option maxHeartbeats 0 in
private theorem part3 : ∀ n, 751415 ≤ n → n < 1001415 → good n = true := by
  have h0 : ∀ n, 751415 ≤ n → n < 761415 → good n = true :=
    extend (start 751415) (by decide +kernel) rfl
  have h1 : ∀ n, 751415 ≤ n → n < 771415 → good n = true :=
    extend h0 (by decide +kernel) rfl
  have h2 : ∀ n, 751415 ≤ n → n < 781415 → good n = true :=
    extend h1 (by decide +kernel) rfl
  have h3 : ∀ n, 751415 ≤ n → n < 791415 → good n = true :=
    extend h2 (by decide +kernel) rfl
  have h4 : ∀ n, 751415 ≤ n → n < 801415 → good n = true :=
    extend h3 (by decide +kernel) rfl
  have h5 : ∀ n, 751415 ≤ n → n < 811415 → good n = true :=
    extend h4 (by decide +kernel) rfl
  have h6 : ∀ n, 751415 ≤ n → n < 821415 → good n = true :=
    extend h5 (by decide +kernel) rfl
  have h7 : ∀ n, 751415 ≤ n → n < 831415 → good n = true :=
    extend h6 (by decide +kernel) rfl
  have h8 : ∀ n, 751415 ≤ n → n < 841415 → good n = true :=
    extend h7 (by decide +kernel) rfl
  have h9 : ∀ n, 751415 ≤ n → n < 851415 → good n = true :=
    extend h8 (by decide +kernel) rfl
  have h10 : ∀ n, 751415 ≤ n → n < 861415 → good n = true :=
    extend h9 (by decide +kernel) rfl
  have h11 : ∀ n, 751415 ≤ n → n < 871415 → good n = true :=
    extend h10 (by decide +kernel) rfl
  have h12 : ∀ n, 751415 ≤ n → n < 881415 → good n = true :=
    extend h11 (by decide +kernel) rfl
  have h13 : ∀ n, 751415 ≤ n → n < 891415 → good n = true :=
    extend h12 (by decide +kernel) rfl
  have h14 : ∀ n, 751415 ≤ n → n < 901415 → good n = true :=
    extend h13 (by decide +kernel) rfl
  have h15 : ∀ n, 751415 ≤ n → n < 911415 → good n = true :=
    extend h14 (by decide +kernel) rfl
  have h16 : ∀ n, 751415 ≤ n → n < 921415 → good n = true :=
    extend h15 (by decide +kernel) rfl
  have h17 : ∀ n, 751415 ≤ n → n < 931415 → good n = true :=
    extend h16 (by decide +kernel) rfl
  have h18 : ∀ n, 751415 ≤ n → n < 941415 → good n = true :=
    extend h17 (by decide +kernel) rfl
  have h19 : ∀ n, 751415 ≤ n → n < 951415 → good n = true :=
    extend h18 (by decide +kernel) rfl
  have h20 : ∀ n, 751415 ≤ n → n < 961415 → good n = true :=
    extend h19 (by decide +kernel) rfl
  have h21 : ∀ n, 751415 ≤ n → n < 971415 → good n = true :=
    extend h20 (by decide +kernel) rfl
  have h22 : ∀ n, 751415 ≤ n → n < 981415 → good n = true :=
    extend h21 (by decide +kernel) rfl
  have h23 : ∀ n, 751415 ≤ n → n < 991415 → good n = true :=
    extend h22 (by decide +kernel) rfl
  have h24 : ∀ n, 751415 ≤ n → n < 1001415 → good n = true :=
    extend h23 (by decide +kernel) rfl
  exact h24

private theorem up_all : ∀ n, 1415 ≤ n → n < 1001415 → good n = true :=
  join (join (join (part0) part1) part2) part3

end A092938Cert

open A092938Cert in
theorem OMA.solution : OMA.R_oeis_a092938_R2.H3 := by
  intro q hq hq3 hq1
  by_cases hs : q < 1415
  · exact small_case q hq (by omega) hs
  obtain ⟨p, hpl, hpr⟩ := good_sound q (by omega) hq1 hq (up_all q (by omega) (by omega))
  obtain ⟨hpp, hp6⟩ := plist_prime p hpl
  exact ⟨p, hpp, by omega, (isP_iff _ (by omega) (by omega)).mp hpr⟩
