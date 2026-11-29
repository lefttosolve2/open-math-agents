import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1

/-! Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H1.R1.H3.R1.H1: largest element 154, second largest in [151,151].
The search engine below is reused from the merged proof of step
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1 (N = 149); all credit for the engine goes to its authors. The
certificate tables and the search slices for N = 154 were recomputed for this step.

Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
The bounds part (rank, envelope, certified stages) is adapted from the merged reduction
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1; all credit for it goes to the authors of that
reduction. The search itself is a scalar free-mask descent written with raw Nat
operations so that the kernel evaluates it quickly. -/

namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- Glue. cb are the certified envelope bounds, sb the bounds used by the search. sb may
exceed cb at r = 8 up to f8 (a known lower bound for the second largest value b) and at
r = 7 up to f7 (a known lower bound for some element of C). If no search state of the
root exists for any admissible set, the set N, b, C has a subset-sum collision. -/
theorem collision_fast {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (hrej : ∀ A : Finset ℕ, Ctx A N sb → ¬ St A 8 N (fcommon F0 (Nat.pow 2 N)))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x) :
    ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  exact hrej A c (st_start c hmem)

/-- Slice of the search: second largest value b fixed. If the set N, b, C had distinct
subset sums, its third largest value a (the largest element of C) would be a free
candidate at the node of N and b, and the search state below it would exist. -/
theorem slice_core {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x)
    (hno : ¬ ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C),
      S ≠ T ∧ S.sum id = T.sum id) :
    ∃ a, Ctx (insert N (insert b C)) N sb ∧ a ∈ C ∧ (∀ x ∈ C, x ≤ a) ∧ sb 7 ≤ a ∧
      (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)).testBit (1450+a) = true ∧
      St (insert N (insert b C)) 6 a
        (fcommon (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) (Nat.pow 2 a)) := by
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  have hne : C.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem C hne
  have hbN : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hPA : insert b ({N} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨hbA,singleton_subset_iff.mpr hmem⟩
  have hF : FreeSound (insert b ({N} : Finset ℕ)) (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) :=
    free_insert (free_insert free_empty (notMem_empty _)) hbN
  have haP : C.max' hne ∉ insert b ({N} : Finset ℕ) := by
    intro hp
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ ha)
    · have := mem_singleton.mp hp; have := (hlt _ ha).2; omega
  have hl := hbound C hCA hne (by omega)
  rw [hC] at hl
  refine ⟨C.max' hne,c,ha,fun x hx => le_max' C x hx,hl,
    free_allowed c hPA hF haP (hCA ha),
    C.erase (C.max' hne),insert (C.max' hne) (insert b {N}),?_,
    (erase_subset _ _).trans hCA,insert_subset_iff.mpr ⟨hCA ha,hPA⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hC]
  · refine disjoint_left.mpr fun x hx hp => ?_
    have hxC := mem_of_mem_erase hx
    rcases mem_insert.mp hp with e | hp
    · exact (mem_erase.mp hx).1 e
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ hxC)
    · have := mem_singleton.mp hp; have := (hlt x hxC).2; omega
  · intro x hx
    exact lt_of_le_of_ne (le_max' C x (mem_of_mem_erase hx)) (mem_erase.mp hx).1


namespace St154

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (0,5,416,0x2b0000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0200000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200)
  | 1,2 => (0,9,416,0x200000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101012301000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025020000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101280300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c0300000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0400000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200)
  | 1,3 => (0,17,416,0x19000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101190100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001902000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010119030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190400000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101031c0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d0500000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101011f0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002206000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010124070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002260700000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101032a0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c0700000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0600000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200)
  | 1,4 => (0,33,416,0x140000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101011501000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016020000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101170300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001804000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010119050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190500000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101031806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218070000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101170800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001808000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010118090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170a0000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010103180a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002180b0000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101190b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061a0a00000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010103051a0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002041a0c00000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101031b0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c0d00000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101011e0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200c0000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101210d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002230d0000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010103260c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020204290a00000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101032a0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c0b00000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0800000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200)
  | 1,5 => (0,63,392,0x1020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010104050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050600000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101050706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408070000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010103090800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a0900000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010b0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0a00000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010e0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0c0000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101100d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004120d0000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010103130e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002140f0000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101160f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101051910000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004060a190f00000000000000000000000000000000000000000000000001010101010101010101010101010101010101010305091710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040816110000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010105161200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061512000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101030514130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204141400000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101031414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214150000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101151500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001514000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010114150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141600000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101031416000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214170000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101151700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061616000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101030516170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204171700000000000000000000000000000000000000000000010101010101010101010101010101010101010101010303031916000000000000000000000000000000000000000000000000000000000000000000000000000000000002020204080a1a140000000000000000000000000000000000000000000001010101010101010101010101010101010101010101030709191500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061916000000000000000000000000000000000000000000000101010101010101010101010101010101010101010103050719160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020406191700000000000000000000000000000000000000000001010101010101010101010101010101010101010101010103051a1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202041b1600000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101031b1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c1700000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101011e1600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002014000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010120150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002211500000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101032314000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020426120000000000000101010101010101010101010101010101010101010101010101010101010101010101010103030305290f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020204291000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101032a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c0f01010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101012f0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0a0000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101230600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00)
  | 1,6 => (0,79,240,0x201230000000000000000000000000000000000000000000000000001010103230000000000000000000000000000000000000000000000000000000004240000000000000000000000000000000000000000000001010101010506240000000000000000000000000000000000000000000000000004060a0923000000000000000000000000000000000000010101010101010305090a24000000000000000000000000000000000000000000000000000202060b25000000000000000000000000000000010101010101010101010105070d25000000000000000000000000000000000000000000000000000004060e260000000000000000000000000101010101010101010101010103030510260000000000000000000000000000000000000000000000020204040413250000000000000000010101010101010101010101010101010103030314260000000000000000000000000000000000000000000000000202020416260000000101010101010101010101010101010101010101010103090d19250000000000000000000000000000000000000000000000080a0e10141923000000000000010101010101010101010101010101010105090d0f131624000000000000000000000000000000000000000000000004060a0c10142500000000000000000001010101010101010101010101010305090b0f1326000000000000000000000000000000000000000000000204080a0c10142600000000000000000000000101010101010101010101010105070b0f11270000000000000000000000000000000000000000000000000406080c0f280000000000000000000000000001010101010101010101030507090d0f280000000000000000000000000000000000000000000000020204060a0f29000000000000000000000000000001010101010101010101030303070e290000000000000000000000000000000000000000000002020204080a0f28000000000000000000000000000101010101010101010101010307090f29000000000000000000000000000000000000000000000000000004060e2a000000000000000000000000000101010101010101010101010305070f2a000000000000000000000000000000000000000000000000000204060f2b000000000000000000000000000000010101010101010101010103050d2b000000000000000000000000000000000000000000000000020202040d2a000000000000000000000000000000000101010101010101010101030c2b000000000000000000000000000000000000000000000000000000020d2b000000000000000000000000000000010101010101010101010101010d2a000000000000000000000000000000000000000000000000000000000f28000000000000000000000000000101010101010101010101010101010f29000000000000000000000000000000000000000000000000000000000e2a000000000000000000000000000101010101010101010101010101030f2a000000000000000000000000000000000000000000000000000000020f2b000000000000000000000000000001010101010101010101010101010e2b000000000000000000000000000000000000000000000000000004060f2a000000000000000000000000000101010101010101010101010103050f2b000000000000000000000000000000000000000000000000000202040f2b00000000000000000000000101010101010101010101010101030303112a0000000000000000000000000000000000000000000002020204080a142800000000000000000001010101010101010101010101010101010507132900000000000000000000000000000000000000000000000000040608142900000000000001010101010101010101010101010101010303050507162800000000000000000000000000000000000000000202040404060606192600000101010101010101010101010101010103030305050507090d0f1a2300000000000000000000000000000000000002020204040406080c0e18240000000000010101010101010101010101010101010103030305090b172500000000000000000000000000000000000000000002020204060a0c1825000000000000010101010101010101010101010101010101010307091626000000000000000000000000000000000000000000000000000004061626000000000101010101010101010101010101010101010101030507091825000000000000000000000000000000000000000000000000020406081726000000000101010101010101010101010101010101010101010305071826000000000000000000000000000000000000000000000002020204061a25000101010101010101010101010101010101010101010101030303051b23000000000000000000000000000000000000000000000000020202041a24000101010101010101010101010101010101010101010101010101031b24000000000000000000000000000000000000000000000000000000021c23000000000000000000000000000101010101010101010101010101010f2100000000000000000000000000000000000000000000000000000000111e00000000000000000000000001010101010101010101010101010101101f00000000000000000000000000000000000000000000000000000002111f00000000000000000000010101010101010101010101010101010103121e00000000000000000000000000000000000000000000000002020204151c000000010101010101010101010101010101010101010101030303051919000000000000000000000000000000000000000202020202040404061a1500000000000101010101010101010101010101010101010103030305171600000000000000000000000000000000000000000000000002020204161600000000000101010101010101010101010101010101010101010103171500000000000000000000000000000000000000000000000000000000191400000000000000010101010101010101010101010101010101010101151600000000000000000000000000000000000000000000000000000000121800000000000000000000000001010101010101010101010101010101101a000000000000000000000000000000000000000000000000000000000f1c)
  | 1,7 => (28,104,216,0x70b024e00000000000000000000000000000000000000000606080c0e054d0000000000000000000000000000000000000003050505090b064e00000000000000000000000000000000000202040404060a0c084e0000000000000000000000000000010101030303050709090b0b4d000000000000000000000000000002020204060608080a0a0a0f4b00000000000000000001010101010101010105050707090909104c0000000000000000000000000000000000040406060808080a124c00000000010101010101010101010103030505050707090b0d154b00000000000000000000000002020404040606060a0c10161a19490101010101010101010103030305050507090d0f17191d1f2319460000000000000000000002020204040406080c0e14181c1e221547000000000000000101010101010103030305090b1315191b1f1248000000000000000000000000000002020204060a1014161a1e1049000000000000000000010101010101010103070d1113171b1f104900000000000000000000000000000000000000080a0e10141c104a0000000000000000000000000001010101010105090d0f13170c4b00000000000000000000000000000000000004060a0c1012160a4b0000000000000000000000000000000000010305090b0f1115084c00000000000000000000000000000000000204080a0c101216084c000000000000000000000000000000010105070b0d111315190a4b00000000000000000000000000000000000006080a0e101418074c0000000000000000000000000000000000000000090d0f1115054d0000000000000000000000000000000000000000080c0e1216054d00000000000000000000000000000000000000000307090d11054e000000000000000000000000000000000000000000080a0c10044e000000000000000000000000000000000000000007090d0f13054d000000000000000000000000000000000000000006080a0c10054e0000000000000000000000000000000000000000050507090d054e0000000000000000000000000000000000000404040606060a074d00000000000000000000000000000003030305050507090d0f0a4b00000000000000000000000000000000000000040406080c0e064c0000000000000000000000000000000000000000000005090b034d00000000000000000000000000000000000000000000000a0c024d00000000000000000000000000000000000000000000000009014e00000000000000000000000000000000000000000000000406024e00000000000000000000000000000000000000000000000009014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006014d00000000000000000000000000000000000000000000000305024b00000000000000000000000000000000000000000000000004014c00000000000000000000000000000000000000000000000103024c00000000000000000000000000000000000000000000000002034b000000000000000000000000000000000000000101010101010649000000000000000000000000000000000000000000000000000a460000000000000000000000000000000000000101010101010107470000000000000000000000000000000000000000000000000005480000000000000000000000000000000000000000010101010305480000000000000000000000000000000000000000000000000205490000000000000000000000000000000000000000000101010104490000000000000000000000000000000000000000000000040605480000000000000000000000000000000000000000010101030505490000000000000000000000000000000000000000000002020405490000000000000000000000000000000000000101010103030307480000000000000000000000000000000000000002020204080a0a46000000000000000000000000000000000001010101010105070847000000000000000000000000000000000000000000000406080847000000000000000000000000000000010101010103030505070a46000000000000000000000000000000000002020404040606060c4400000000000000000001010101010103030305050507090d0f104100000000000000000000000000000002020202040404060a0c104200000000000000000001010101010101010103030303030709104200000000000000000000000000000000020202020204080a0c12410000000001010101010101010101010101010305070709090b153f000000000000000000000000000000040406060808080a0a0a193c0101010101010101010101030305050707070909090b0d0f131939000000000000000000000000020204040406060608080a0c0e153b00000000000000010101010101010103030305050507070709123d00000000000000000000000000000000020202040404060606103f000000000000000000000101010101010101010101030303050f41000000000000000000000000000000000000000000000202020b4300000000000000000000000000000000000101010101010101084500000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000101010101054900000000000000000000000000000000000000000000000000024b)
  | 1,8 => (131,132,24,0x3019a)
  | 2,1 => (0,9,304,0xe000000000000000000000000000000000000000000000001010101010101010101010101010e010000000000000000000000000000000000000000000002020202020202020202020202020e0200000000000000000000000000000000000000000202020202020202020202020202020210030000000000000000000000000000000000000000000000000000000000000000000000031503000000000000000000000000010101010101010101010101010101010101010101010101180400000000000000000000000202020202020202020202020202020202020202020202020219040000000000000002020202020202020202020202020202020202020202020202020202021d030000000000000000000000000000000000000000000000000000000000000000000000002400)
  | 2,2 => (0,17,304,0xc000000000000000000000000000000000000000000000000010101010101010101010101010d010000000000000000000000000000000000000000000002020202020202020202020202020e020000000000000000000000000000000000000000000002020202020202020202020202020e030000000000000000000000000000000000000000000000000000000000000000000000000e040000000000000000000000000000000000000000000001010101010101010101010101040e040000000000000000000000000000000000000000000002020202020202020202020202020e050000000000000000000000000000000000000000000002020202020202020202020202030e060000000000000000000000000000000000000000000000000000000000000000000003040e060000000000000000000000000000000000000000000001010101010101010101010101040e070000000000000000000000000000000000000000000202020202020202020202020202040f0700000000000000000000000000000000000002020202020202020202020202020202020512060000000000000000000000000000000000000000000000000000000000000000000000031507000000000000000000000000010101010101010101010101010101010101010101010101180700000000000000000000000202020202020202020202020202020202020202020202020219060000000000000002020202020202020202020202020202020202020202020202020202021d040000000000000000000000000000000000000000000000000000000000000000000000002400)
  | 2,3 => (0,33,304,0x500000000000000000000000000000000000000000000000000000000000000010101010101060100000000000000000000000000000000000000000000000000000000000202020202020207020000000000000000000000000000000000000000000000000000000000020202020202020703000000000000000000000000000000000000000000000000000000000000000000000000070400000000000000000000000000000000000000000000000000000000000101010101010107050000000000000000000000000000000000000000000000000000000000020202020202050705000000000000000000000000000000000000000000000000000000000202020202020203080600000000000000000000000000000000000000000000000000000000000000000000000409070000000000000000000000000000000000000000000000000000010101010101010101040a080000000000000000000000000000000000000000000000000202020202020202020202060c080000000000000000000000000000000000000000000000020202020202020202020203060d090000000000000000000000000000000000000000000000000000000000000000000003040e0a0000000000000000000000000000000000000000000001010101010101010101010104060e0a0000000000000000000000000000000000000000000000020202020202020202020202040d0b0000000000000000000000000000000000000000000002020202020202020202020202020e0b0000000000000000000000000000000000000000000000000000000000000000000006090e0a0000000000000000000000000000000000000000000001010101010101010101010104070e0b0000000000000000000000000000000000000000000000020202020202020202020202050d0c0000000000000000000000000000000000000000000000020202020202020202020303030d0c0000000000000000000000000000000000000000000000000000000000000000000303040d0d0000000000000000000000000000000000000000000001010101010101010101010104050e0d0000000000000000000000000000000000000000000002020202020202020202020205060e0c0000000000000000000000000000000000000000000000020202020202020202020203060d0d0000000000000000000000000000000000000000000000000000000000000000000303060e0d0000000000000000000000000000000000000000000101010101010101010101010404060f0c000000000000000000000000000000000000020202020202020202020202020204040407120a000000000000000000000000000000000000020202020202020202020202020202020205120b000000000000000000000000000000000000000000000000000000000000000000000003150b000000000000000000000000010101010101010101010101010101010101010101010101180a00000000000000000000000202020202020202020202020202020202020202020202020219080000000000000002020202020202020202020202020202020202020202020202020202021d050000000000000000000000000000000000000000000000000000000000000000000000002400)
  | 2,4 => (0,58,280,0x60106000000000000000000000000000000000000000000000000000000000000000004020700000000000000000000000000000000000000000000000000000000000001010503080000000000000000000000000000000000000000000000000000000000020202050409000000000000000000000000000000000000000000000000000000000202020203050a000000000000000000000000000000000000000000000000000000000000000408070a000000000000000000000000000000000000000000000000000001010101010408070b000000000000000000000000000000000000000000000000000002020202020206070c000000000000000000000000000000000000000000000000000002020202020306070d000000000000000000000000000000000000000000000000000000000000030408070d000000000000000000000000000000000000000000000000000001010101010406070e000000000000000000000000000000000000000000000000000000020202020204060f000000000000000000000000000000000000000000000000000002020202020202070f00000000000000000000000000000000000000000000000000000000000000000007100000000000000000000000000000000000000000000000000000000101010101070610000000000000000000000000000000000000000000000000000002020202050b0e070f00000000000000000000000000000000000000000000000000000202020203090c071000000000000000000000000000000000000000000000000000000000000004070a0711000000000000000000000000000000000000000000000000000001010101040508071200000000000000000000000000000000000000000000000000000202020205050607120000000000000000000000000000000000000000000000000000020202030303070713000000000000000000000000000000000000000000000000000000000003030407061400000000000000000000000000000000000000000000000000000101010104050907140000000000000000000000000000000000000000000000000000020202020202060715000000000000000000000000000000000000000000000000000000020202020609061500000000000000000000000000000000000000000000000000000000000407080c071400000000000000000000000000000000000000000000000000010101010405080c0815000000000000000000000000000000000000000000000000020202020202050509091600000000000000000000000000000000000000000000020202020202030303070c0b1600000000000000000000000000000000000000000000000000000000030304070a0c170000000000000000000000000000000000000001010101010101010101040407080e17000000000000000000000000000000000000000202020202020202020205060a0c0e1600000000000000000000000000000000000000000002020202020202020305080a0c170000000000000000000000000000000000000000000000000000000003030606080c170000000000000000000000000000000000000001010101010101010104040606060e16000000000000000000000000000000000000000202020202020202040404070d100e14000000000000000000000000000000000000000202020202020202020202050b0e0e150000000000000000000000000000000000000000000000000000000000000006090b1600000000000000000000000000000000000000000001010101010101010104070a0c160000000000000000000000000000000000000000000000020202020202020205080a170000000000000000000000000000000000000000000000020202020202030303060a170000000000000000000000000000000000000000000000000000000303030404040c160000000000000000000000000000000000000000000001010101010101010404050b170000000000000000000000000000000000000000000202020202020202020205060c170000000000000000000000000000000000000002020202020202020203030306070e160000000000000000000000000000000000000000000000000003030304040407080e140000000000000000000000000000000000000000000101010101010104040405080c150000000000000000000000000000000000000000000202020202020202020405080c150000000000000000000000000000000000000002020202020202020202020505080e140000000000000000000000000000000000000000000000000000000303030606080f12000000000000000000000000000000010101010101010101010104040406060609120f00000000000000000000000000000002020202020202020202020202020404040712100000000000000000000000000000000202020202020202020202020202020202051210000000000000000000000000000000000000000000000000000000000000000003150f000000000000000000010101010101010101010101010101010101010101010101180d000000000000000002020202020202020202020202020202020202020202020202190a0000000002020202020202020202020202020202020202020202020202020202021d060000000000000000000000000000000000000000000000000000000000000000002103)
  | 2,5 => (3,86,128,0xa0b021f00000000000000000007080b1014051e0000000000000000040507081014061f0000000000000002020505060d1107200000000000000002030303070b0f072100000000000000030304070b0f1407210000000000000001010404080c1207220000000000000000020202060a0f06230000000000000002020206090a0e0723000000000000000000000407080c07240000000000000000010405070b10062400000000000000020505090e1014072300000000000000030303070c0e1207240000000000000000000406090a0e05250000000000000000000407080c0e05250000000000000000000205060a0c0526000000000000000000030508080a05260000000000000003030606080808072500000000000000010104040606060726000000000000000000020404040705260000000000000000000202050e1405250000000000000000000c12151b1e0723000000000000000101070d13191c0724000000000000000002050b0e1417062500000000000000000203090c12150626000000000000000004070a0d1316072600000000000000000405080b111406270000000000000000020505060c0f062800000000000000030303060a0d1007280000000000000003030304080b0e0729000000000000000001040508090c0629000000000000000205060609090a0728000000000000000203060707070b0729000000000000000000040707080b052a000000000000000000050508090d052a000000000000000000050606060a052b0000000000000000000606060a0d052b00000000000000040404080b0c10072a000000000000000404050508090d072b000000000000000000050606060a052b0000000000000000000606090d10052a000000000000000407080c0f10140728000000000000000405080c0d1014072900000000000000000405090c0d11062a00000000000000020206090a0e14072a0000000000000000000407080c11072b00000000000000010405070a0a0e072b00000000020202050508080b0f140a2a0000000002020303030606060a0f0a2b0000000000030303040404080d100c2b010101010101040405070a0a0d0e0e2a0202020202050508080a0c0e12140e2800000202030303060606090a0e100c2900000000030304040407080b0e100a2900000101040404050609090c0c0e0c280202020204040707070a0a0c0c0c0e26020205050508080a0a0a0d1016190e23000000030306060808080b0e14170b240000000000040404060606090f12092500000000020202040404070a10130a250000000000020202020202050b0e0926000000000000000000000000060907260000000000000001010104070a0d0725000000000000000202020205080b0726000000000000000202030303060907260000000000000003030304040407072500000000010101010404040505050a230000000000020202020202050506092400000000020202030303030306070a2400000000000303030304040407080c2301010101010104040405050508090e21020202020202050505060606090a0e1e000000020202030303060606070a0b1f000000000003030303040406070a0a1f000001010101010404040406070a0c1e020202020202020204040407070a0e1c02020202020202020205050508080e1a00000000000000000000030303030b1c00000000010101010101010101010a1e00000000000002020202020202020820000000000000000000020202020205220000000000000000000000000000042400000000000000000000000001010226)
  | 2,6 => (44,126,72,0x220149000000001c2028034900000014191e25044a00000e11121a1e054b0b0d0f10141b1f074b0a0b0d0e11181c074c000b0b0c13171e064c090a1115192328074b070b0f13171e23074c00000e12161b21054d00001014181c22054d00000e0e12161c054e00000c0f13171c054e0a0c101417181c074d08080c1014161a074e0000001013161a044e00000000161d22034d0000001d222428044b000000001e2024034c000000001b1e22034d00000000000022014d0000000000000000000000000000000000000000000000001c014d00000000000000000000000000000000000000000000000016014d00000000141414034b00000000121212034c00000010101013044c00000000111417034b000000151b242a04491619252b2e34370746141720262c3235074700001e24272d3005480000001f25282e044900001a2023292f0549000000151b1e2a044a00000013191c22044b00000e14171d20054b00000000151b1e034c00000000161c1f034c000014171a2023054b00000015181e21044c0000001013191c044d00000e11141a1d054d0000000c0f1518044e000009090a1013054e07070a0d111417074d0707070a0e1114074e000000090d1013044e000000000d0e11034d0000000b0e0e0f044b000000000c0c10034c000000000c0d10034d00000000000012014d00000000000000000000000000000000000000000000000015014d00000000000000000000000000000000000000000000000015014d00000000141519034b00000000111216034c0000000b0e0f13044c000000000c0c10034b0000000f12161904490e111216191a1e07460e0f1216171a1e074700000f1316171b05480000101314181e054800000e1112161a054900000c101314180549090c101114181e074806060a0d0e1218074900070b0c0f1318064906090a0e11111507480407080c0c0f120749000005070a0a0d054b00000005050808044d00000000030306034f000000000000030151)
  | 2,7 => (169,170,24,0x1b019a)
  | 3,1 => (0,17,288,0xd00000000000000000000000000000000000000000001010101010101010101010101010e01000000000000000000000000000000000000000002020202020202020202020202020e02000000000000000000000000000000000000000003030303030303030303030303030e03000000000000000000000000000000000000000003030303030303030303030303030e04000000000000000000000000000000000000000004040404040404040404040404040e04000000000000000000000000000000000000000004040404040404040404040404050e05000000000000000000000000000000000000000003030303030303030303030303050e06000000000000000000000000000000000000000000000000000000000000000004060f06000000000000000000000000000000000101010101010101010101010101010101051207000000000000000000000000000202020202020202020202020202020202020202061507000000000000000000000303030303030303030303030303030303030303030306061806000000000000000000030303030303030303030303030303030303030303030303031907000000000000040404040404040404040404040404040404040404040404040404041c07000000000000040404040404040404040404040404040404040404040404040404041c06000000000303030303030303030303030303030303030303030303030303030303031e04000000000000000000000000000000000000000000000000000000000000000000002200)
  | 3,2 => (0,33,288,0x600000000000000000000000000000000000000000000000000000000010101010101010701000000000000000000000000000000000000000000000000000000020202020202020702000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000003030303030303030804000000000000000000000000000000000000000000000000000404040404040404040905000000000000000000000000000000000000000000000004040404040404040404050b05000000000000000000000000000000000000000000000303030303030303030303060c06000000000000000000000000000000000000000000000000000000000000000000060d07000000000000000000000000000000000000000001010101010101010101010101050e08000000000000000000000000000000000000000002020202020202020202020202080e08000000000000000000000000000000000000000003030303030303030303030303070e09000000000000000000000000000000000000000000030303030303030303030304040d0a000000000000000000000000000000000000000000040404040404040404040405090d0a000000000000000000000000000000000000000000040404040404040404040505060d0b000000000000000000000000000000000000000003030303030303030303050606090e0b00000000000000000000000000000000000000000000000000000000040606060a0a0e0a000000000000000000000000000000000000000001010101010101010105070707070e0b000000000000000000000000000000000000000000020202020202020202060707080d0c000000000000000000000000000000000000000000030303030303030303060608090d0c000000000000000000000000000000000000000000030303030303030303030307090d0d000000000000000000000000000000000000000004040404040404040404040407090e0d0000000000000000000000000000000000000004040404040404040404040404080a0f0c000000000000000000000000000000000000000303030303030303030303030305090f0d00000000000000000000000000000000000000000000000000000000000000040408100d00000000000000000000000000000101010101010101010101010101010101050509140c00000000000000000000020202020202020202020202020202020202020206060909180a00000000000000000000000303030303030303030303030303030303030303030606170b00000000000000000003030303030303030303030303030303030303030303030303190b000000000000040404040404040404040404040404040404040404040404040404041c0a000000000000040404040404040404040404040404040404040404040404040404041c08000000000303030303030303030303030303030303030303030303030303030303031e05000000000000000000000000000000000000000000000000000000000000000000002200)
  | 3,3 => (0,62,240,0x3010300000000000000000000000000000000000000000000000000000303020400000000000000000000000000000000000000000000000000040404030500000000000000000000000000000000000000000000000004040404040600000000000000000000000000000000000000000000030303030306060600000000000000000000000000000000000000000000000000000007070700000000000000000000000000000000000000000001010101010107070800000000000000000000000000000000000000000002020202020206070900000000000000000000000000000000000000000003030303030303070a0000000000000000000000000000000000000000000303030303040a070a00000000000000000000000000000000000000000004040404040509070b00000000000000000000000000000000000000000004040404040506070c00000000000000000000000000000000000000000003030303030607070d0000000000000000000000000000000000000000000000000006070c070d00000000000000000000000000000000000000000001010101050809070e00000000000000000000000000000000000000000000020202020809060f0000000000000000000000000000000000000000000303030307090c070f00000000000000000000000000000000000000000003030304040909071000000000000000000000000000000000000000000004040405090a0e07100000000000000000000000000000000000000000000505060a0b0e0f070f000000000000000000000000000000000000000000050606090b0b0c0710000000000000000000000000000000000000000000040606060a0a0d07110000000000000000000000000000000000000000000105070707070d071200000000000000000000000000000000000000000002060707080c0f07120000000000000000000000000000000000000000030303060608090f08130000000000000000000000000000000000000003030303030307090d09140000000000000000000000000000000000040404040404040407090f0b140000000000000000000000000000000004040404040404040404040a0c150000000000000000000000000000030303030303030303030303090d0e15000000000000000000000000000000000000000000000000060a0c120e1400000000000000000000000000000101010101010101010105070b110e150000000000000000000000000000000000020202020202020206060c0b160000000000000000000000000000000003030303030303030303090f0c160000000000000000000000000000000000000303030303040404080c0a17000000000000000000000000000000000000040404040404050509090a1700000000000000000000000000000000040404040505050506060e120c1600000000000000000000000000000000000303030505060606070b0f0b1700000000000000000000000000000000000000040406060707080b0c0c1700000000000000000000000000000101010101050507070808090f120e1600000000000000000000000000000202020206060808090c0f0f13130e140000000000000000000000000000030303030303060609090c0c10100e1500000000000000000000000000000000000303030303070909090d0d0b160000000000000000000000000000000004040404040404080a0a0a0a0c16000000000000000000000000000000000000040404050505090a0a0b0a1700000000000000000000000000000000000003030505060609090b0c0a170000000000000000000000000000000000000404060606060a0a0c0d0c1600000000000000000000000000000000000101010505070707070b0d0b1700000000000000000000000000000000020202020206060707070b0d0c1700000000000000000000000000000303030303030306060608080b0d0e1600000000000000000000000000030303030303030307070808080c0e0f140000000000000000000000000000040404040404040404070707090d0e150000000000000000000000000004040404040404040404040406080c0f150000000000000000000000000303030303030303030303030307070b10140000000000000000000000000000000000000000000004040408080c131200000000010101010101010101010101010101010105050509090c0c180f00000000000002020202020202020202020202020202020206060909161000000000000303030303030303030303030303030303030303030606171000000003030303030303030303030303030303030303030303030303190f040404040404040404040404040404040404040404040404040404041c0d00000000000000000004040404040404040404040404040404040404130a000000000303030303030303030303030303030303030303030303031806000000000000000000000000000000000000000000000000000000001308)
  | 3,4 => (8,98,128,0x1301170000000000000000000000000d1302180000000000000000000000070d12031900000000000000000007080c0f1605190000000000000000060608090f16061a0000000000000003030307090d14071b0000000000000004040404070910071c0000000000000004040404040b16071c0000000000000003030303030a11071d0000000000000000000000000710061e0000000000000001010101070d13071e0000000000000002020202060c10071f0000000000000003030303090d0f071f000000000000000304080a0e161c071e000000000000000405050909151b071f000000000000000005060606101606200000000000000000060606070d13062100000000000000060707080c121807210000000000000000070708090f1506220000000000000000060608090e120623000000000000000303090a0b0e0f0723000000000000000404080a0a0b0c072400000000000000050509090c0d1507240000000000000006060c0d12191e07230000000000000000070b0d0f161b0624000000000000000007080b0f12170625000000000000000000080d0f14150525000000000000000000000a0e111204260000000000000000000a0b111218052600000000000000000a0e12151b1e062500000000000000000b0b1012181b062600000000000000090b0d12131818072600000000000000000d1015151d210625000000000000001212191d1e21220723000000000000001113161a1b1e1f07240000000000000000121317181b1c062500000000000000000f10141518190626000000000000000f101013151516072600000000000000000f1010141417062700000000000000000c10111111170628000000000000000c0f11111216190728000000000000000c0c10101213170729000000000000000d0d0d111113190729000000000000000d0e0e1215191c0728000000000000000c0e0e0e14161c072900000000000000000d0d0d13161a062a000000000000000a0a0a1014161c072a000000000000000a0a0b0e101117072b00000000000000090b0b0e101418072b0000000000060a0a0b0d1114161c092a00000000000707070a0c0c0f1117092b00000006060707070b0b0c0c0c120b2b03030306060608080b0b0b0f15190e2a03030307070808080c0e14181a200e280404040404070707090d1315191f0e29000000040404040406080e12141a0b2a000000000003030303090d0f151d092a000000000000000000060a0c1218092b00000000000000010507090d0d13072b0000000000000006060a0a0e141a072a0000000000000000030707070d13062b00000000000000040404040a1014072b000000000000000505090d0d1111072a000000000006060a0a0e0e121a1e09280000000000060607070a0b0b13170929000000000007070707080810141809290000000707080808090d101114150b280606080809090a0d0e1112151b1e0e2609090a0a0b0e0f1215181b1b1f1f0e230000000a0a0b0b0c121518181c1c0b2400000000000b0b0c0f121215161909250000000000090b0c0f0f12121616092500000000000609090c0c0f0f1313092600000000000000060a0c0c0c101007260000000000000007070b0d0d0d0d0725000000000000000008080c0d0d0e0626000000000000000809090c0c0e0f0726000000000000000909090d0d0f1007250000000000080a0a0a0a0e0e1011092300000000000509090a0a0b0b0f1109240000000000050609090b0b0b0f110924000000040606060a0a0a0b0b0f110b23010505050707070a0a0a0c0c0f110e2102060606070707070b0b0c0c0c100e1f00000003030606060608080b0b0b0b21000000000003030303030707070809230000000000000404040404040404082500000000000000000004040404040527000000000000000000000003030303290000000000000000000000000000022b)
  | 3,5 => (59,145,72,0x27320244000000001f262d0345000000191c232a04460014161a20252c06460d1214151b212807470f1214181c1f2607471115181a2027320746001013151b222d0647000f1010101722064800000f0f151c2305480000000c121920044900000b0f151c250549000c0e151e262c064800090d141b2127064906080f181e2428074900131b1d23272906481c2224282e363c0746001d212329353b064700181c1e26303606480000001b232b3104490000001e262e3804490000001b212933044a00000000162228034b00000013192329044b00000010141e24044c00000000171d27034c0000001a202c32044b000000171d252b044c000000001c2228034d000000191d2329044d00000015161c22044e00000013191f23044e0010161b1c1f20064d00101318191c1d064e0e101516191a1e074e0000151617272f054d0000202830373c054b00000000293035034c00000000002d32024d00000000272e33034d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033393c034b00000000003336024c000000002d3336034c0000282d2e3333054b00002f30343c4005493131383c3d40410746002e35393a3d3e0647002b323437383b06480000003033343804490000003031343504490000002a2d2e32044a00000000292b2f034b00000026282b2c044b00000023252829044c00000000222526034c00000020222223044b0000001d212124044c000000001e1e24034d0000001e1f2326044d0000001d1f2024044e0000001e1e2026044e001b1b1b212629064d001a1b1b202327064e171a1a1d202125074e001b1d1e212329064d1c1e1f23262a2d074b001c1e1f25272d064c00191d1e24272b064d00001b1f24272d054d000000191f2127044e0000181c202529054e00171b2024272d064d0014161c202228064e1111171a1c1d23074e1517181c1f2327074d1516191b1e2225074d0012131617191d064f000000121313160451000000000f1112035300000000000e0e0255)
  | 3,6 => (203,204,24,0x2f019a)
  | 4,1 => (0,33,328,0x80000000000000000000000000000000000000000000000000000000000000001010101010101010109010000000000000000000000000000000000000000000000000000000000020202020202020202020a020000000000000000000000000000000000000000000000000000000000030303030303030303030a03000000000000000000000000000000000000000000000000000000000000040404040404040404090400000000000000000000000000000000000000000000000000000000000004040404040404040409050000000000000000000000000000000000000000000000000000000000050505050505050505050a050000000000000000000000000000000000000000000000000000000000060606060606060606060a060000000000000000000000000000000000000000000000000000000006060606060606060606070b070000000000000000000000000000000000000000000000000000000707070707070707070707070c080000000000000000000000000000000000000000000000000007070707070707070707070708080e080000000000000000000000000000000000000000000000000606060606060606060606060608090f090000000000000000000000000000000000000000000000000007070707070707070707070707090e0a00000000000000000000000000000000000000000000000007070707070707070707070708080a0f0a0000000000000000000000000000000000000000000000000000060606060606060606060809090d0b000000000000000000000000000000000000000000000000040404040404040404040407090a0a0f0b00000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a110a0000000000000000000000000000000000000000000000000101010101010101010106090b0b0b0f0b0000000000000000000000000000000000000000000000000002020202020202020202070a0b0b0e0c0000000000000000000000000000000000000000000000000303030303030303030303080a0a0c0f0c00000000000000000000000000000000000000000000000000000404040404040404040408080b0d0d00000000000000000000000000000000000000000000000000000404040404040404040404090c0d0d0000000000000000000000000000000000000000000000000505050505050505050505050a0c0c0f0c000000000000000000000000000000000000000000000000000606060606060606060606060a0a0e0d00000000000000000000000000000000000000000000000006060606060606060606060606060b0f0d000000000000000000000000000000000000000000000707070707070707070707070707070b0b110c0000000000000000000000000000000000000707070707070707070707070707070707070a0a0a150a000000000000000000000000000000000606060606060606060606060606060606060606060606170b0000000000000000000000000007070707070707070707070707070707070707070707070707071a0b0000000000000000000000000707070707070707070707070707070707070707070707070707071b0a0000000000000000000000000606060606060606060606060606060606060606060606060606061b0800000000000000040404040404040404040404040404040404040404040404040404040404040420050000000000000000000000000000000000000000000000000000000000000000000000000000002700)
  | 4,2 => (0,60,304,0x4010500000000000000000000000000000000000000000000000000000000000000000000050502060000000000000000000000000000000000000000000000000000000000000000060606060406000000000000000000000000000000000000000000000000000000000000000606060607050700000000000000000000000000000000000000000000000000000000000007070707070806080000000000000000000000000000000000000000000000000000000000070707070707080709000000000000000000000000000000000000000000000000000000000606060606060609080a00000000000000000000000000000000000000000000000000000707070707070707090a0a0a00000000000000000000000000000000000000000000000000000707070707070707080b0a0b00000000000000000000000000000000000000000000000000000006060606060606090b090c00000000000000000000000000000000000000000000000000000004040404040404090a090d000000000000000000000000000000000000000000000000000000000000000000080b0d0a0d000000000000000000000000000000000000000000000000000000000101010101060b0c080e000000000000000000000000000000000000000000000000000000000002020202020a0d070f000000000000000000000000000000000000000000000000000000000303030303080d0e080f000000000000000000000000000000000000000000000000000000000004040404040c0e07100000000000000000000000000000000000000000000000000000000004040405050a0e0e081000000000000000000000000000000000000000000000000000000505050506060e0f0f0f0a0f00000000000000000000000000000000000000000000000000000606060606070c0f10100a100000000000000000000000000000000000000000000000000000000606070707080e101009110000000000000000000000000000000000000000000000000000000707070808080c0f0f09120000000000000000000000000000000000000000000000000000070708080808080d0d120a1200000000000000000000000000000000000000000000000000000000080909090909091108130000000000000000000000000000000000000000000000000000000000090a0a0a0a0a0f071400000000000000000000000000000000000000000000000000000000080a0a0a0a0b0b1308140000000000000000000000000000000000000000000000000000000000090b0b0b0b0c110715000000000000000000000000000000000000000000000000000000000a0a0b0b0c0c0d13081500000000000000000000000000000000000000000000000000080a0a0a0a0c0c0d1114140b140000000000000000000000000000000000000000000000000106090b0b0b0b0d0d0d12120c150000000000000000000000000000000000000000000000020202070a0b0b0c0c0d0d0e0e0d160000000000000000000000000000000000000000000303030303080a0a0c0c0c0c0e0f140f1600000000000000000000000000000000000000000000000404040408080b0d0d0d0d0f100d1700000000000000000000000000000000000000000000000404040404090c0d0d0d0e10140d170000000000000000000000000000000000000000000505050505050a0c0c0c0e0e1013150f16000000000000000000000000000000000000000000000006060606060a0a0d0d0d0f0f110d1700000000000000000000000000000000000000000000000606060606060b0d0d0e0e10130d17000000000000000000000000000000000000000000070707070707070b0b0c0e0f0f14140f160000000000000000000000000000000000000007070707070707070a0a0a0f101014141411140000000000000000000000000000000000000000000606060606060606060b0e101010100f15000000000000000000000000000000000000000000000707070707070707070c0f1111110e16000000000000000000000000000000000000000000070707070707070708080d101111120f1600000000000000000000000000000000000000000000000006060606060808090e1010120c1700000000000000000000000000000000000000000000000404040404070709090e0e11120d170000000000000000000000000000000000000000000000000000050508080a0a0f1111130f1600000000000000000000000000000000000000000000000001010101060609090b0f0f120c17000000000000000000000000000000000000000000000000000202020207070a0a0b0e110b17000000000000000000000000000000000000000000000000030303030308080a0a0a0f120c16000000000000000000000000000000000000000000040404040404040808080b0b1012120f140000000000000000000000000000000000000000000000040404040404040409090c10100d1500000000000000000000000000000000000000000000000505050505050505050a0a0c0e0d1500000000000000000000000000000000000000000006060606060606060606060a0a0a0f0f1400000000000000000000000000000000000000060606060606060606060606060b0b0f0f11120000000000000000000000000000000707070707070707070707070707070b0b0b0e0e0e150f0000000000000000000000000000000707070707070707070707070707070707070a0a0a151000000000000000000000000000060606060606060606060606060606060606060606060617100000000000000000000007070707070707070707070707070707070707070707070707071a0f0000000000000000000707070707070707070707070707070707070707070707070707071b0d0000000000000000000606060606060606060606060606060606060606060606060606061b0a00000000040404040404040404040404040404040404040404040404040404040404040420060000000000000000000000000000000000000000000000000000000000000000000000002403)
  | 4,3 => (3,89,136,0x15011e00000000000000000000000014151b031e000000000000000000000012131519041f00000000000000000009111314151d061f0000000000000a0a0f1313151b1d1e091e00000000000a0a0b0b131314171b1c0a1f0000000000000b0b0c11121415171809200000000000000b0c0c0d1313151619092100000000000a0c0c0d11131417191f0a21000000000000000d0d0d121217181b082200000000000000000d0d0e0e16181b0723000000000000000c0c0e0f1416191f082300000000000000000d0d0f1015181b0724000000000000000d0d0e1014171a1d082400000000000c0c0e0e1013151920220a2300000000000000000d0f0f11181c1e0724000000000000000000000e10171b1d0525000000000000000000000f13191c1f0525000000000000000000000a1015171b0526000000000000000000000011131b2104260000000000000000000012171c21220525000000000000000000001013181d1e0526000000000000000000001314181e2205260000000000000000121414191e222207250000000000101315151a1a1e2323230a2300000000000011141516161e1f1f1f09240000000000000d121616171c1f202009250000000000000d0d151717181e2020092600000000000c0c131616181c1f1f220a26000000000000000f141418181d1d2208270000000000000000101017171919210728000000000000000f0f151518181f22082800000000000000000d111116161b2107290000000000000009111212121a1f20082900000000000a0f111213181a1e20250a280000000000000000101314181a1c240729000000000000000000001314181b20052a000000000000000000001214171a22052a00000000000000000000101313131b052b00000000000000000000001111191e042b000000000000000000000d151a1d25052a000000000000000000000e1316161e052b000000000000000000000f14141c21052b00000000000000000f1010181d1f25072a000000000010101116191d1f2326260a2800000000000011111216171d1f242409290000000000001111121213191d1e20092a0000000000101012121317191a1e200a2a000000000010101012121317171a1c0a2b0000000c0c111111111313131718180c2b0808080d1011111212131314141e230f2a000000090e10101212121214151a1f0c2b000000000e0e111313131315161a1b0b2b0000000a0f0f121313141416171f230c2a0b0b0b0f1212141415171b1d1f22240f2800000b0b10101313141517191b1e200d290000000000001113131515171a1a1c0929000000000000111414141616181e210928000000001013131515171a1d1d22220b260c11111314141618181d1e1e2222220f23000000111111141414191a1a1e1e1e0c2400000000000d1010101516161a1a1a0a2500000000000c0c0c0c1114161616160a2500000000000d0d0d0d0d12151717170a260000000000000d0d0e0e1316171718092600000000000c0e0e0f0f14161818190a2500000000000a0d0d0f0f10141717190a2600000000000b0b0d0e0f10151517190a2600000007070b0b0e0e1010151518190c2507070707070c0c0f0f11111618181a0f23000000060608080d0d1010121616190c2400000000000007090c0e0f11121518092400000000000008080d0d1010111417092300000000060909090e0e10101015180b21020707070a0a0a0e0e0e11111618180f1e000000030808080a0a0a0f0f1216160c1f000000000404080808080b0d1012140b1f00000004040404040909090e0e10120c1e05050505050505050a0a0a0e0e0e130f1c00000606060606060606060a0a0a0a0d1d0000000006060606060606060606060b1f0000000000070707070707070707070a210000000000000007070707070707070823000000000000000006060606060606072500000000000000000007070707070706270000000000000000000000000007070229)
  | 4,4 => (47,130,96,0x4301480000000000393b4143440546000000003233393d414206470000002c2e2f353b3c3e0748000026282b2c3337383c08491c242627282f3435383c0a4900002526282c30313538084a0000002326282c2f3134074b00001f2427282b2d2f30084b00000020252628292b2c074c000020212727292a2d37084c20212527282b2d333c420a4b00000000262b2c2f383e064c000000000000002d3339034d00000000000000003336024d00000000000000000032014e0000000000000000323a024e00000000000000000042014d0000000000000000000000000000000000000000000000000000000000000000003f014d00000000000000004446024b00000000000000000042014c0000000000000000003c014d0000000000000000003a014d00000000000000000036014e0000000000000000353b024e00000000000000000040014d00000000000000000000000000000000000000000000000000000000000000000043014d00000000000000004344024b00000000000000000040014c00000000000000003b3c024c00000000000000384044034b0000000034363b4044440649323237373c3c404545450a460000333338383c41414108470000002f3434383d3d3d07480000002b2f303439393907490000002b2c2c3435353507490000002c2c2d32353636074a000000292d2d2e323636074b0000002a2c2e2e333538074b000000262a2e2e2f3338074c000025262c2d2e2f3738084c21242a2a2a2d3537383b0a4b00000000262b3035363b064c00000000000000303239034d0000000000000000363b024d00000000000000000037014e00000000000000003139024e0000000000000000003b014d00000000000000000000000000000000000000000000000000000000000000000038014d00000000000000003a3f024b0000000000000000003e014c0000000000000000003a014d0000000000000000003c014d00000000000000000035014e00000000000000002f34024e00000000000000000039014d00000000000000000000000000000000000000000000000000000000000000000033014d0000000000000000353d024b00000000000000000036014c0000000000000000272f024c000000000000002a3237034b0000000026283035373d06492126292e3135373b3e3e0a460000272a2e2f35373c3c084700000026282b31333638074800002224282b2f2f343808480000002024252b2b3032074900001c202123292c2e300849181c1c1d2327282a30320a4800001818191f2324262a084a0000001818191d1f2024074c00000000161818191c1d064e000000000016161618180550000000000000000000170152)
  | 4,5 => (176,177,24,0x4e019a)
  | 5,1 => (0,62,264,0x3010300000000000000000000000000000000000000000000000000000000000404020400000000000000000000000000000000000000000000000000000000050505030500000000000000000000000000000000000000000000000000000005050505040600000000000000000000000000000000000000000000000000060606060606060600000000000000000000000000000000000000000000000007070707070707070700000000000000000000000000000000000000000000000808080808080808080800000000000000000000000000000000000000000000080808080808080809090900000000000000000000000000000000000000000000090909090909090909090a000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a090a000000000000000000000000000000000000000000000a0a0a0a0a0a0a0b0b090b00000000000000000000000000000000000000000000000b0b0b0b0b0b0b0c080c00000000000000000000000000000000000000000000000b0b0b0b0b0b0c0c080d000000000000000000000000000000000000000000000a0a0a0a0a0a0c0d0d090d00000000000000000000000000000000000000000000000b0b0b0b0b0b0d0e080e00000000000000000000000000000000000000000000000c0c0c0c0c0c0c0e080f000000000000000000000000000000000000000000000c0c0c0c0c0d0d0d0f090f000000000000000000000000000000000000000000000d0d0d0d0d0d0e0e0e0910000000000000000000000000000000000000000000000d0d0d0d0e0e0f0f0f0910000000000000000000000000000000000000000000000c0c0e0f0f0f0f0f0f090f000000000000000000000000000000000000000000000d0d0d0f1010101010091000000000000000000000000000000000000000000000000d0e0e1011111111081100000000000000000000000000000000000000000000000c0e0f0f111111110812000000000000000000000000000000000000000000000a0d0f101012121212091200000000000000000000000000000000000000000000000b0e101111121213081300000000000000000000000000000000000000000000000c0c0f11111111130814000000000000000000000000000000000000000000000c0d0d1012121212140914000000000000000000000000000000000000000000000b0d0e0e11121213130915000000000000000000000000000000000000000000000c0e0f0f1111131414091500000000000000000000000000000000000000060a0d0f0f0f0f12141414140c140000000000000000000000000000000000000001070b0e10101010131515150c15000000000000000000000000000000000000000202080c0f101011111415150c16000000000000000000000000000000000003030303090d0f0f1112121414160e16000000000000000000000000000000000000000404040a0d0d1012121212150c17000000000000000000000000000000000000000505050a0a0e1113131313160c17000000000000000000000000000000000005050505050b0f121313141416160e1600000000000000000000000000000000000606060606060c101212141414140e1700000000000000000000000000000000000000000007070d101013151515150a17000000000000000000000000000000000000000008080d0d111415151515150b160000000000000000000000000000000000080808080e1214141414141414140e14000000000000000000000000000000000000000909090f12121515151515150c1500000000000000000000000000000000000000000a0a0a0f0f1315151515150b16000000000000000000000000000000000000000a0a0a0a0a101313141414160c1600000000000000000000000000000000000000000b0b0b0b0b1010121212150b17000000000000000000000000000000000000000b0b0b0b0b0b0b0f0f0f13160c1700000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a101416160e1600000000000000000000000000000000000000000b0b0b0b0b0b0b0b1114140b170000000000000000000000000000000000000000000c0c0c0c0c0c0c1111150a1700000000000000000000000000000000000000000c0c0c0c0c0c0c0c1215150b1600000000000000000000000000000000000d0d0d0d0d0d0d0d0d12121414140e14000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d1111110c15000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c120c15000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d12120f140000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d111111101200000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f140f00000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a14100000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b131000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b140f00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a170d000000000008080808080808080808080808080808080808080808080808081a0a050505050505050505050505050505050505050505050505050505050505051f06000000000000000000000000000000000000000000000000000000000000000e08)
  | 5,2 => (8,94,128,0x1a011a000000000000000000000000181a021b0000000000000000000000181819031c0000000000000000001417171a1c051c0000000000000000141515151a1b061d000000000000000812151616191c071e000000000008090f141616171c1d091e000000000009090a121515181b1d091f00000000000a0a0f131318191d1d091f00000000000a1010171a1d1e1e1e091e00000000000b0b0b151a1b1e1f1f091f0000000000000c0c12191b1d1f1f082000000000000000000d171b1b1e1e0621000000000000000e141b1c1c1c21072100000000000000000f191c1d1d200622000000000000000010161b1d1d1e0623000000000000001011191c1c1f220723000000000000000011161a1a1f20062400000000000000000017171e202205240000000000000012121c202023230723000000000000000013191e2021210624000000000000000014141e1f212206250000000000000014151b202022230725000000000000000015161e20212306260000000000000015161b1f1f2123072600000000001516161c1c202222240925000000000014141617172121212309260000000000151517181e2122222209260000000000001819212222232323082500000000001e202223232323232309230000000000191d1f2224242424240924000000000000181a202323242424082500000000000000001d2121232323062600000000000000181e1e212121260726000000000000000019191e1e1e25062700000000000000001919191919230628000000000000001a1a1a1a1a2027072800000000000000001b1b1b1b1b2506290000000000000000001b1b1c22270529000000000000001c1c1c1d252828072800000000000000001c1d1d222626062900000000000000001b1d1d1d2323062a000000000000001c1c1e1e1e1e28072a00000000000000001d1d1e1e1f25062b000000000000001d1d1d1d1f2028072b00000000001c1e1e1e1e20252729092a0000000000191c1d1e1e1e202426092b00000000001a1a1d1d1d1f1f2127092b00000000001b1e1e1e1e20242828092a00001a1a1d1e1e1f1f25252828280c280000151a1b1b1d1d1f20202525250c2900000016191b1b1b1b1e202020200b2a000013171a1c1c1c1c1f212121270c2a00000014181b1c1c1d1d202121220b2b00000f14191b1b1d1d1e202022270c2b0f0f1515191c1c1e1e1e212226280e2a000000000000000000001f212123042b000000000000000000001f1f2226042b00000000000000001e1e1e212427062a0000000000001c1c1f1f2225272708280000000000001b1d1d1d2020222208290000000000151b1d1d1e1e20202309290000000000001c1c1e1e1e1e2424082800000000001a1c1f1f1f1f2424240926000017171d1f1f1f1f1f232323230c2300001212181c1e1e1e1e1e1e1e1e0c240000000013191c1c1f1f1f1f1f1f0a25000000001419191d1f1f1f1f1f200a25000000001414141a1d1d1e1e1e200a26000000000000001a1a1c1c1c1f200726000000000000000019191d1f1f210625000000000000000000001a1d1d200426000000000000000000001a1a1c1f04260000000000000000151519191d200625000000000000141414141a1e2020082300000000000012121212151b1e1e082400000000000f0f0f0f1313191b1c09240000000000000a1010141419191d082300000000000b11111414141a1d1d092100000c0c11111115151a1a1c1c1c0c1e00000c0c0c0c0c121215151919190c1f0000000d0d0d0d0d1212121414160b1f000000000d0d0d0d0d0d0d1111110a2000000000000c0c0c0c0c0c0c0c0c09220000000000000000000d0d0d0d0d05240000000000000000000000000d0d0226)
  | 5,3 => (54,136,88,0x3c420248000000000000393b3f0349000000003434393a44054900313234373a3f44450848282e303035363c41420949292f313436373c3d450949003235373b3d41454508483238383d42424646460946003333393d3d4343430847003030373a3d3e3e3e0848000000003a3b3e3f3f054900000000003d3f3f4604490000000000003e3e41034a0000000000003c3c41034b000000000000004046024b000000000000000041014c000000000000004044024c0000000000003f4449034b0000000000003d3f44034c0000000000003b3e43034d000000000000000046014d00000000000000000000000000000000000000000000000000000000000049014d00000000000000000000000000000000000000000000000000000000000049014d000000000000474a4a034b000000000000424545034c000000000000404343034d000000000000004144024d00000000000000003f014e000000000000004046024e000000000000414647034d0000000000003f4142034e00000000003e404247044e000000003e40424547054d003a3a3e4042464648084b0035353b3b3f414143084c333436363a40404246094c0000353b3f3f414545074b00003c40404046464607494040414141464646460946003e404141414141410847003b3d4042424242420848000000004141424242054900000000004141414404490000000000003f3f44034a0000000000003c3c43034b000000000000004144024b000000000000000043014c000000000000004142024c000000000000404247034b0000000000003d3f46034c000000000000383a42034d000000000000000044014d00000000000000000000000000000000000000000000000000000000000047014d00000000000000000000000000000000000000000000000000000000000047014d000000000000454848034b000000000000424646034c0000000000003b4143034d000000000000003c42024d00000000000000003f014e000000000000003a3c024e000000000000373b45034d00000000000032323c034e00000000002f2f393f044e000000002a343a3d45054d002b3134353d424446084b002b2c31323a3c3e43084c2a2a2c2d35383a3e40094c002d323335393b3d43084b303234363a3c40444409492d313133393b3b41410949002a2c2c2e3438383c084b000000002b2d313333054d0000000000002a2c30034f000000000000002a2a0251)
  | 5,4 => (189,190,24,0x66019a)
  | 6,1 => (6,90,136,0x1d011d000000000000000000000000001b1d021e00000000000000000000001c1c1c1e041e000000000000000000001c1c1d1d1d051f00000000000000001d1d1d1d1e1e1e071f00000000001c1c1d1d1e1e1e1e1e1e0a1e00000000001c1c1c1c1e1f1f1f1f1f0a1f00000000001b1d1d1d1d1f202020200a200000000000191c1d1d1e1e202020200a2100000000001a1c1c1e1f1f212121210a2100000000001a1a1a1d1f20202121220a2200000000001b1b1b1b1e20202020220a23000000000000001c1c1f212121212308230000000000000000001d202121222206240000000000000000001e20202223230624000000000000001e1e1e212323232308230000000000000000001f1f222424240624000000000000000000002020232424052500000000000000000021212123232506250000000000000000000021212121240526000000000000000000222222222225062600000000000000232323232323252508250000000000000000002323232323230626000000000000000000242424242424062600000000000000242424242424242408250000000000232323232323232323230a230000000000242424242424242424240a240000000000252525252525252525250a250000000000252525252525252525250a260000000000262626262626262626260a260000000000252626262626262626270a270000000000232525252525252525270a2800000000000000262626262626262808280000000000000000002626262627270629000000000000000000252525272828062900000000000000232323262828282808280000000000000000002424272929290629000000000000000000002525282929052a00000000000000000025262628282a062a000000000000000000002626262629052b00000000000000000025272727272a062b000000000000002326272728282a2a082a000000000000000000262628282828062b000000000000000000242729292929062b000000000000002125282929292929082a0000000000222628282828282828280a280000000000232326262929292929290a290000000021232323232729292929290b2a00001f1f222424242427272828282a0d2a0000000020232424242424262626290b2b00000000212323232323232323272a0b2b00001e212124242424242424282a2a0d2a000000001e222424242424252528280b2b000000001f222223232325252525290b2b00001b1f1f212121242626262629290d2a1b1b1e1e1e222526262626262828280f2800000000000023252525252525252509290000000000000000262626262626260729000000000000000026262626262626072800000000000025252525252525252509260000232323232323232323232323230d230000000020242424242424242424240b240000000000212424242424242424240a25000000001d212123232323232323250b2500000000001d1d20202021212121240a260000000017171c1c1c1e1e1e1e22250b26000016161616161a1a1a1a1f2325250d2500000000001414141414141b2023230a2600000000000015151515151c2020240926000000000000000016161c1c21242407250000000000001616161d21212323230923000000000000171717171d1d202020092400000000000000001717171c1c1c2107240000000000000000161616161d21210723000000000000171717171d1d202020092100001717171717171c1c1c1e1e1e1e0d1e00000000161616161616161a1a1a1a0b1f00000000141414141414141414141b0b1f000015151515151515151515151b1b0d1e00001515151515151515151515151a0d1e0000001414141414141414141414140c200000000012121212121212121212120b2200000000000000000f0f0f0f0f0f0f07240000000000000000000000101010100426)
  | 6,2 => (50,131,96,0x454502490000000000454546464605480041434546464646464609463e4040424547474747470a473f3f3f414346464747470a483c3f40404044444646460a493f4040414141444444490a493c3e40414141414141480a4a383b3d404242424242460a4b0000004141424242434a074b00000000000041414448044c0000000000000044454a034c00000000000045484b4b044b00000000000045454949044c00000000000000000046014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b014d000000000000484b4b4b044b00000000000048484848044c00000000000000000049014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a014d00000000000048484a4a044b00000000000046464848044c00000000000000464646034c00000000000047474747044b000000474747474747470749464646464646464646460a46444747474747474747470a47414545474747474747470a480042424545454646464609493e3e42424244444444490a4938383e3e3e41414141480a4a38383838383d3d3d3d460a4b0000003737373737434a074b00000000000038383f48044c0000000000000039454a034c00000000000041484b4b044b0000000000003b454949044c00000000000000000046014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b014d000000000000484b4b4b044b00000000000044484848044c00000000000000000044014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a014d00000000000046484a4a044b00000000000040444646044c00000000000000404046034c0000000000003e424747044b0000003c3c434347474707493d3d3d434343464646460a463c3d3d3d3d3d424242420a47363a3c3c3c3c3c3c3c3c0a48373a3a3d3d3d3d3d3d440a483737373b3d3d3d3d3d3e0a49383838383b3b3c3c3c3e0a4a003637383838383a3a3a094c00000000003737373737054e000000000000000038380250)
  | 6,3 => (180,181,24,0x7b019a)
  | 7,1 => (57,140,72,0x464602470000444646464605460042424547474706474343434346474707484344444446464807480044444444444706494545454545454807490046464646484806480000004646464604490000004747474704490047474747474706484646464646464607460047474747474706470048484848484806480000484848484805490049494949494906490049494949494a064a0000000048484a034b0000000000494b024b0000000000004a014c00000000004b4b024c00000000004b4b024b0000000000004c014c0000000000004c014d0000000000004d014d0000000000004c014e00000000004a4d024e00000000004d4d024d0000000000004b014e00000000004c4c024e000000004c4c4c034d004b4b4b4b4b4b064b004c4c4c4c4c4c064c00004c4c4c4c4c054d004a4a4b4b4b4d064d0047474949494c064e46464646464a4d074e000047474b4d4d054d00000000004b4b024e0000000000004c014e00000000004c4c024d000049494b4b4b054b00000000004848024c00000000000049014c00000000004949024b0000484848484805494646464646464607460047474747474706470048484848484806480000484848484805490049494949494906490049494949494a064a0000000048484a034b0000000000494b024b0000000000004a014c00000000004b4b024c00000000004b4b024b0000000000004c014c0000000000004c014d0000000000004d014d0000000000004c014e00000000004a4d024e00000000004d4d024d0000000000004b014e00000000004c4c024e000000004c4c4c034d004b4b4b4b4b4b064b004c4c4c4c4c4c064c00004c4c4c4c4c054d004a4a4b4b4b4d064d0047474949494c064e46464646464a4d074e004747474b4d4d064d00000048484b4b044e0000004848484c044e00494949494c4c064d494949494b4b4b074b00484848484848064c49494949494949074c49494949494949074c00474748484848064e000044444646460550000000000043430252)
  | 7,2 => (196,197,24,0x89019a)
  | 8,1 => (178,179,24,0x8f019a)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 5 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 5 rfl
    (every_append 5 (every_zero (RO 1 0)) v_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 9 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 9 rfl
    (every_append 9 (every_zero (RO 1 1)) v_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 17 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 17 rfl
    (every_append 17 (every_zero (RO 1 2)) v_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 33 rfl
    (every_append 33 (every_zero (RO 1 3)) v_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 63 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 63 rfl
    (every_append 63 (every_zero (RO 1 4)) v_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 79 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 79 rfl
    (every_append 79 (every_zero (RO 1 5)) v_1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 104 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 104 rfl
    (every_append 104 (every_zero (RO 1 6)) v_1_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 132 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 132 rfl
    (every_append 132 (every_zero (RO 1 7)) v_1_7_0.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_1_0
  · exact v_1_1
  · exact v_1_2
  · exact v_1_3
  · exact v_1_4
  · exact v_1_5
  · exact v_1_6
  · exact v_1_7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 9 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 9 rfl
    (every_append 9 (every_zero (RO 2 0)) v_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 17 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 17 rfl
    (every_append 17 (every_zero (RO 2 1)) v_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 33 rfl
    (every_append 33 (every_zero (RO 2 2)) v_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 58 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 58 rfl
    (every_append 58 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 86 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 86 rfl
    (every_append 86 (every_zero (RO 2 4)) v_2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 126 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 126 rfl
    (every_append 126 (every_zero (RO 2 5)) v_2_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 170 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 170 rfl
    (every_append 170 (every_zero (RO 2 6)) v_2_6_0.out rfl)

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5
  · exact v_2_6
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 17 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 17 rfl
    (every_append 17 (every_zero (RO 3 0)) v_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 33 rfl
    (every_append 33 (every_zero (RO 3 1)) v_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 62 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 62 rfl
    (every_append 62 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 98 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 98 rfl
    (every_append 98 (every_zero (RO 3 3)) v_3_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 145 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 145 rfl
    (every_append 145 (every_zero (RO 3 4)) v_3_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 204 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 204 rfl
    (every_append 204 (every_zero (RO 3 5)) v_3_5_0.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4
  · exact v_3_5
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 33 rfl
    (every_append 33 (every_zero (RO 4 0)) v_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 60 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 60 rfl
    (every_append 60 (every_zero (RO 4 1)) v_4_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 89 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 89 rfl
    (every_append 89 (every_zero (RO 4 2)) v_4_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 130 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 130 rfl
    (every_append 130 (every_zero (RO 4 3)) v_4_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 177 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 177 rfl
    (every_append 177 (every_zero (RO 4 4)) v_4_4_0.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3
  · exact v_4_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 62 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 62 rfl
    (every_append 62 (every_zero (RO 5 0)) v_5_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 94 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 94 rfl
    (every_append 94 (every_zero (RO 5 1)) v_5_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 136 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 136 rfl
    (every_append 136 (every_zero (RO 5 2)) v_5_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 190 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 190 rfl
    (every_append 190 (every_zero (RO 5 3)) v_5_3_0.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2
  · exact v_5_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 90 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 90 rfl
    (every_append 90 (every_zero (RO 6 0)) v_6_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 131 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 131 rfl
    (every_append 131 (every_zero (RO 6 1)) v_6_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 181 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 181 rfl
    (every_append 181 (every_zero (RO 6 2)) v_6_2_0.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1
  · exact v_6_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 140 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 140 rfl
    (every_append 140 (every_zero (RO 7 0)) v_7_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 197 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 197 rfl
    (every_append 197 (every_zero (RO 7 1)) v_7_1_0.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_7_0
  · exact v_7_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_8_0_0 : Holds (everyFrom (RO 8 0) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_8_0 : verifyStage (stages 8 (0+1)) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 (0+1)) (F 8 0) 179 rfl
    (every_append 179 (every_zero (RO 8 0)) v_8_0_0.out rfl)

theorem verified_8 : verifiedLayers stages 8 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_8_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
  · exact verified_8

end St154

namespace N154

def cut : ℕ → ℕ
  | 1 => 131 | 2 => 169 | 3 => 203 | 4 => 176 | 5 => 189 | 6 => 180 | 7 => 196 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 3 | 2 => 27 | 3 => 47 | 4 => 78 | 5 => 102 | 6 => 123 | 7 => 137 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St154.stages r (9-r) (cut r) 154 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 3)

theorem comp1 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 3 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 3) (Nat.pow 2 27)

theorem comp2 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47)

theorem comp3 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78)

theorem comp4 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 102)

theorem comp5 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 102 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem r_151_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  · exact R5 c r_151_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    · exact R5 c r_151_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      · exact R5 c r_151_137_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        · exact R5 c r_151_137_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c r_151_137_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem r_151_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  · exact R5 c r_151_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    · exact R5 c r_151_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_138_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          · exact R5 c r_151_138_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c r_151_138_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem r_151_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  · exact R5 c r_151_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    · exact R5 c r_151_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_139_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          · exact R5 c r_151_139_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c r_151_139_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem r_151_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  · exact R5 c r_151_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      · exact R5 c r_151_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        · exact R5 c r_151_140_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          · exact R5 c r_151_140_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 138 with g | g
            · exact R5 c r_151_140_c5.out (by omega) (by omega) hf hst
            ·
              exact R5 c r_151_140_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c6 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_151_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    · exact R5 c r_151_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      · exact R5 c r_151_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        · exact R5 c r_151_141_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          · exact R5 c r_151_141_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 140 with g | g
            · exact R5 c r_151_141_c5.out (by omega) (by omega) hf hst
            ·
              exact R5 c r_151_141_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c9 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem r_151_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  · exact R5 c r_151_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    · exact R5 c r_151_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        · exact R5 c r_151_142_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          · exact R5 c r_151_142_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 136 with g | g
            · exact R5 c r_151_142_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 137 with g | g
              · exact R5 c r_151_142_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 140 with g | g
                · exact R5 c r_151_142_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 141 with g | g
                  · exact R5 c r_151_142_c8.out (by omega) (by omega) hf hst
                  ·
                    exact R5 c r_151_142_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_151_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    · exact R5 c r_151_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      · exact R5 c r_151_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        · exact R5 c r_151_143_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          · exact R5 c r_151_143_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 138 with g | g
            · exact R5 c r_151_143_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 139 with g | g
              · exact R5 c r_151_143_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 142 with g | g
                · exact R5 c r_151_143_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_151_143_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c10 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_151_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    · exact R5 c r_151_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      · exact R5 c r_151_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_144_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          · exact R5 c r_151_144_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 137 with g | g
            · exact R5 c r_151_144_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 138 with g | g
              · exact R5 c r_151_144_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 139 with g | g
                · exact R5 c r_151_144_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 140 with g | g
                  · exact R5 c r_151_144_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 142 with g | g
                    · exact R5 c r_151_144_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 143 with g | g
                      · exact R5 c r_151_144_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_151_144_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c6 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c7 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c8 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_151_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    · exact R5 c r_151_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      · exact R5 c r_151_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        · exact R5 c r_151_145_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          · exact R5 c r_151_145_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 140 with g | g
            · exact R5 c r_151_145_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 143 with g | g
              · exact R5 c r_151_145_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 144 with g | g
                · exact R5 c r_151_145_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_151_145_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c9 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_151_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    · exact R5 c r_151_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      · exact R5 c r_151_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        · exact R5 c r_151_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          · exact R5 c r_151_146_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 139 with g | g
            · exact R5 c r_151_146_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 140 with g | g
              · exact R5 c r_151_146_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 141 with g | g
                · exact R5 c r_151_146_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 142 with g | g
                  · exact R5 c r_151_146_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 144 with g | g
                    · exact R5 c r_151_146_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 145 with g | g
                      · exact R5 c r_151_146_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_151_146_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c6 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c11 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem r_151_147 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_147_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    · exact R5 c r_151_147_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      · exact R5 c r_151_147_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        · exact R5 c r_151_147_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          · exact R5 c r_151_147_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 140 with g | g
            · exact R5 c r_151_147_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 141 with g | g
              · exact R5 c r_151_147_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 142 with g | g
                · exact R5 c r_151_147_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 143 with g | g
                  · exact R5 c r_151_147_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 144 with g | g
                    · exact R5 c r_151_147_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 146 with g | g
                      · exact R5 c r_151_147_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_151_147_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c10 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c11 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c12 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c13 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c14 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c15 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c16 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c17 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c18 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c19 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c20 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem r_151_148 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_148_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    · exact R5 c r_151_148_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_151_148_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_151_148_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          · exact R5 c r_151_148_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_151_148_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 133 with g | g
              · exact R5 c r_151_148_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 134 with g | g
                · exact R5 c r_151_148_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 135 with g | g
                  · exact R5 c r_151_148_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 136 with g | g
                    · exact R5 c r_151_148_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 137 with g | g
                      · exact R5 c r_151_148_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 138 with g | g
                        · exact R5 c r_151_148_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 139 with g | g
                          · exact R5 c r_151_148_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 140 with g | g
                            · exact R5 c r_151_148_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 141 with g | g
                              · exact R5 c r_151_148_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 142 with g | g
                                · exact R5 c r_151_148_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 143 with g | g
                                  · exact R5 c r_151_148_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 144 with g | g
                                    · exact R5 c r_151_148_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 145 with g | g
                                      · exact R5 c r_151_148_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 147 with g | g
                                        · exact R5 c r_151_148_c19.out (by omega) (by omega) hf hst
                                        ·
                                          exact R5 c r_151_148_c20.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c6 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c12 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c13 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem r_151_149 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_149_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    · exact R5 c r_151_149_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      · exact R5 c r_151_149_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        · exact R5 c r_151_149_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          · exact R5 c r_151_149_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 140 with g | g
            · exact R5 c r_151_149_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 141 with g | g
              · exact R5 c r_151_149_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 142 with g | g
                · exact R5 c r_151_149_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 143 with g | g
                  · exact R5 c r_151_149_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 144 with g | g
                    · exact R5 c r_151_149_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 145 with g | g
                      · exact R5 c r_151_149_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 147 with g | g
                        · exact R5 c r_151_149_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 148 with g | g
                          · exact R5 c r_151_149_c12.out (by omega) (by omega) hf hst
                          ·
                            exact R5 c r_151_149_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c6 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c12 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c13 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c14 : Holds (levelK K5 (Nat.pow 2 149) (Nat.pow 2 150) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

theorem r_151_150 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  · exact R5 c r_151_150_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    · exact R5 c r_151_150_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      · exact R5 c r_151_150_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        · exact R5 c r_151_150_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          · exact R5 c r_151_150_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 140 with g | g
            · exact R5 c r_151_150_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 141 with g | g
              · exact R5 c r_151_150_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 142 with g | g
                · exact R5 c r_151_150_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 143 with g | g
                  · exact R5 c r_151_150_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 144 with g | g
                    · exact R5 c r_151_150_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 145 with g | g
                      · exact R5 c r_151_150_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 146 with g | g
                        · exact R5 c r_151_150_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 147 with g | g
                          · exact R5 c r_151_150_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 149 with g | g
                            · exact R5 c r_151_150_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_151_150_c14.out (by omega) (by omega) hf hst

theorem slice_151 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 151)
    (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 154 (insert 151 C), ∃ T ⊆ insert 154 (insert 151 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨a,c,haC,_,h7a,hf,hst⟩ := slice_core (by decide) cut_le St154.verified cert 128 143 sb_ok
    151 C (by decide) hC hsub (by decide) h7 hno
  have hlt : a < 151 := (Finset.mem_Ico.mp (hsub haC)).2
  have h7a : 137 ≤ a := h7a
  rcases Nat.lt_or_ge a 138 with g | g
  · obtain rfl : a = 137 := by omega
    exact r_151_137 c hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    · obtain rfl : a = 138 := by omega
      exact r_151_138 c hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      · obtain rfl : a = 139 := by omega
        exact r_151_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        · obtain rfl : a = 140 := by omega
          exact r_151_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          · obtain rfl : a = 141 := by omega
            exact r_151_141 c hst
          ·
            rcases Nat.lt_or_ge a 143 with g | g
            · obtain rfl : a = 142 := by omega
              exact r_151_142 c hst
            ·
              rcases Nat.lt_or_ge a 144 with g | g
              · obtain rfl : a = 143 := by omega
                exact r_151_143 c hst
              ·
                rcases Nat.lt_or_ge a 145 with g | g
                · obtain rfl : a = 144 := by omega
                  exact r_151_144 c hst
                ·
                  rcases Nat.lt_or_ge a 146 with g | g
                  · obtain rfl : a = 145 := by omega
                    exact r_151_145 c hst
                  ·
                    rcases Nat.lt_or_ge a 147 with g | g
                    · obtain rfl : a = 146 := by omega
                      exact r_151_146 c hst
                    ·
                      rcases Nat.lt_or_ge a 148 with g | g
                      · obtain rfl : a = 147 := by omega
                        exact r_151_147 c hst
                      ·
                        rcases Nat.lt_or_ge a 149 with g | g
                        · obtain rfl : a = 148 := by omega
                          exact r_151_148 c hst
                        ·
                          rcases Nat.lt_or_ge a 150 with g | g
                          · obtain rfl : a = 149 := by omega
                            exact r_151_149 c hst
                          ·
                            obtain rfl : a = 150 := by omega
                            exact r_151_150 c hst

end N154

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  obtain rfl : a = 154 := by omega
  obtain rfl : b = 151 := by omega
  exact OMA.SumDistinct9.N154.slice_151 C hC hsub hx
