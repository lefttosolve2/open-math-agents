import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-! Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H1: largest element 155, second largest in [151,151].
The search engine below is reused from the merged proof of step
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1 (N = 149); all credit for the engine goes to its authors. The
certificate tables and the search slices for N = 155 were recomputed for this step.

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


namespace St155

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (0,5,536,0x2d00000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010131010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000350200000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101013a0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100)
  | 1,2 => (0,9,536,0x2200000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010125010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280200000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101012a0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e03000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010131040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000350400000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101013a0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100)
  | 1,3 => (0,17,536,0x1d0000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101011e0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0200000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101011d0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0400000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101031f04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221050000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101220600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002406000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101010126070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002290700000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101032c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e07000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010131070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000350600000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101013a0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100)
  | 1,4 => (0,33,536,0x1700000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010118010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190200000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101011a0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0400000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041e0500000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101031c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b0700000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101011b0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0800000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101011b0900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0a00000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101031b0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b0b00000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061e0a00000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010103051d0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002041d0c00000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101031e0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f0d0000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101210d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240c0000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101230d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002250d0000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010103280c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202042c0a00000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101032c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e0b0000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101310a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000350800000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101013a0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100)
  | 1,5 => (0,65,536,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010104030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010605000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010105090600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101030b0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c0900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101100b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101120d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004140d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010103150e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002160f0000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101180f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101051b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004060a1e0f00000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010305091b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040819110000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010105181200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061912000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101030517130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204161400000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101031714000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000216150000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101171500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001914000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010117150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000161600000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101031716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000216170000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101171700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061916000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101030518170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204191700000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010303031b16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020204080a1e1400000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010307091c1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061b1600000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010305071c1600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204061b1700000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010103051c1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202041e1600000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101031d1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e1700000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101012016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024140000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101221500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022315000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010325140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020204281200000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101030303052c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202042b1000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101032c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022e0f0000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101310d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000350a00000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101013a0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100)
  | 1,6 => (0,80,304,0x30122000000000000000000000000000000000000000000000000000000000000000000000002022300000000000000000000000000000000000000000000000000000000000000000101010104230000000000000000000000000000000000000000000000000000000000000000000000000524000000000000000000000000000000000000000000000000000000000001010101010105072400000000000000000000000000000000000000000000000000000000000000000004060a0a230000000000000000000000000000000000000000000000000001010101010101010305090b240000000000000000000000000000000000000000000000000000000000000000000202060c250000000000000000000000000000000000000000000001010101010101010101010105070e250000000000000000000000000000000000000000000000000000000000000000000004060f26000000000000000000000000000000000000000101010101010101010101010101030305112600000000000000000000000000000000000000000000000000000000000000020204040414250000000000000000000000000000000101010101010101010101010101010101010303031526000000000000000000000000000000000000000000000000000000000000000002020204172600000000000000000000010101010101010101010101010101010101010101010103090d1a2500000000000000000000000000000000000000000000000000000000000000080a0e10141e230000000000000000000001010101010101010101010101010101010101010105090d0f131a240000000000000000000000000000000000000000000000000000000000000004060a0c101725000000000000000000000000000000010101010101010101010101010101010305090b0f15260000000000000000000000000000000000000000000000000000000000000204080a0c101526000000000000000000000000000000010101010101010101010101010101010105070b0f152700000000000000000000000000000000000000000000000000000000000000000406080c122800000000000000000000000000000000000000010101010101010101010101030507090d112800000000000000000000000000000000000000000000000000000000000000020204060a1029000000000000000000000000000000000000000101010101010101010101010103030307112900000000000000000000000000000000000000000000000000000000000002020204080a11280000000000000000000000000000000000000000010101010101010101010101010307091029000000000000000000000000000000000000000000000000000000000000000000000406102a000000000000000000000000000000000000000001010101010101010101010101030507102a000000000000000000000000000000000000000000000000000000000000000000020406102b000000000000000000000000000000000000000101010101010101010101010101010305112b000000000000000000000000000000000000000000000000000000000000000002020204102a0000000000000000000000000000000000000000000001010101010101010101010101030e2b0000000000000000000000000000000000000000000000000000000000000000000000020e2b000000000000000000000000000000000000000001010101010101010101010101010101102a00000000000000000000000000000000000000000000000000000000000000000000000011280000000000000000000000000000000000000000010101010101010101010101010101011029000000000000000000000000000000000000000000000000000000000000000000000000102a000000000000000000000000000000000000000001010101010101010101010101010103102a000000000000000000000000000000000000000000000000000000000000000000000002102b000000000000000000000000000000000000000101010101010101010101010101010101112b000000000000000000000000000000000000000000000000000000000000000000000406112a000000000000000000000000000000000000000001010101010101010101010101010305102b000000000000000000000000000000000000000000000000000000000000000000020204112b000000000000000000000000000000000000010101010101010101010101010101030303122a00000000000000000000000000000000000000000000000000000000000002020204080a15280000000000000000000000000000000101010101010101010101010101010101010105071529000000000000000000000000000000000000000000000000000000000000000000040608152900000000000000000000000000010101010101010101010101010101010101030305050717280000000000000000000000000000000000000000000000000000000002020404040606061a26000000000000010101010101010101010101010101010101010103030305050507090d0f1e23000000000000000000000000000000000000000000000000000002020204040406080c0e1b2400000000000000000000000101010101010101010101010101010101010103030305090b1925000000000000000000000000000000000000000000000000000000000002020204060a0c1925000000000000000000000001010101010101010101010101010101010101010101030709192600000000000000000000000000000000000000000000000000000000000000000000040618260000000000000000000000010101010101010101010101010101010101010101030507091925000000000000000000000000000000000000000000000000000000000000000002040608192600000000000000000000000101010101010101010101010101010101010101010103050719260000000000000000000000000000000000000000000000000000000000000002020204061b250000000000000101010101010101010101010101010101010101010101010101030303051e230000000000000000000000000000000000000000000000000000000000000000020202041c240000000000000000010101010101010101010101010101010101010101010101010101031c240000000000000000000000000000000000000000000000000000000000000000000000021e230000000001010101010101010101010101010101010101010101010101010101010101012021000000000000000000000000000000000000000000000000000000000000000000000000241e000000000000000000000000000000000000000101010101010101010101010101010101111f000000000000000000000000000000000000000000000000000000000000000000000002111f000000000000000000000000000000000001010101010101010101010101010101010103131e000000000000000000000000000000000000000000000000000000000000000002020204151c00000000000000000000000101010101010101010101010101010101010101010303030519190000000000000000000000000000000000000000000000000000000202020202040404061e150000000000000000000001010101010101010101010101010101010101010101030303051a16000000000000000000000000000000000000000000000000000000000000000002020204181600000000000000000000000001010101010101010101010101010101010101010101010318150000000000000000000000000000000000000000000000000000000000000000000000021a13000000000000000000000001010101010101010101010101010101010101010101010101191500000000000000000000000000000000000000000000000000000000000000000000000015170000000000000000000000000000000000000101010101010101010101010101010101011219000000000000000000000000000000000000000000000000000000000000000000000000101b)
  | 1,7 => (27,104,256,0x70b024e000000000000000000000000000000000000000000000000000606080c0e054d00000000000000000000000000000000000000000000000003050505090b064e000000000000000000000000000000000000000000000202040404060a0c084e00000000000000000000000000000000000000010101030303050709090b0b4d0000000000000000000000000000000000000002020204060608080a0a0a0f4b000000000000000000000000000001010101010101010105050707090909104c00000000000000000000000000000000000000000000040406060808080a124c000000000000000000010101010101010101010103030505050707090b0d154b000000000000000000000000000000000002020404040606060a0c10161a194901010101010101010101010101010103030305050507090d0f17191d1f231e4600000000000000000000000000000002020204040406080c0e14181c1e2219470000000000000000000101010101010101010103030305090b1315191b1f15480000000000000000000000000000000000000002020204060a1014161a1e12490000000000000000000000000001010101010101010103070d1113171b1f1149000000000000000000000000000000000000000000000000080a0e10141c104a00000000000000000000000000000101010101010101010105090d0f1317104b000000000000000000000000000000000000000000000004060a0c1012160d4b00000000000000000000000000000000000000000101010305090b0f11150a4c000000000000000000000000000000000000000000000204080a0c101216094c0000000000000000000000000000000000000000010105070b0d111315190a4b000000000000000000000000000000000000000000000406080a0e1014180a4c00000000000000000000000000000000000000000000000507090d0f1115074d00000000000000000000000000000000000000000000000006080c0e1216064d000000000000000000000000000000000000000000000000000307090d11054e0000000000000000000000000000000000000000000000000204080a0c10064e0000000000000000000000000000000000000000000000000507090d0f13064d0000000000000000000000000000000000000000000000000006080a0c10054e00000000000000000000000000000000000000000000000003050507090d064e00000000000000000000000000000000000000000000000404040606060a074d000000000000000000000000000000000000000003030305050507090d0f0a4b000000000000000000000000000000000000000002020204040406080c0e0a4c00000000000000000000000000000000000000000000000003030305090b064d000000000000000000000000000000000000000000000000000004060a0c044d000000000000000000000000000000000000000000000000000000000709024e000000000000000000000000000000000000000000000000000000000406024e000000000000000000000000000000000000000000000000000003050709044d000000000000000000000000000000000000000000000000000000000008014e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006014d000000000000000000000000000000000000000000000000000003030305044b000000000000000000000000000000000000000000000000000000000204024c000000000000000000000000000000000000000000000000000000000103024c000000000000000000000000000000000000000000000000000000000002044b00000000000000000000000000000000000000000000000001010101010106490000000000000000000000000000000000000000000000000000000000000a460000000000000000000000000000000000000000010101010101010101010a470000000000000000000000000000000000000000000000000000000000000748000000000000000000000000000000000000000000000000010101010103064800000000000000000000000000000000000000000000000000000000000205490000000000000000000000000000000000000000000000000101010101010649000000000000000000000000000000000000000000000000000000000406064800000000000000000000000000000000000000000000000000010101030505490000000000000000000000000000000000000000000000000000000202040649000000000000000000000000000000000000000000000001010101030303074800000000000000000000000000000000000000000000000002020204080a0a460000000000000000000000000000000000000000010101010101010105070a4700000000000000000000000000000000000000000000000000000004060809470000000000000000000000000000000000000000010101010103030505070a460000000000000000000000000000000000000000000002020404040606060d44000000000000000000000000000001010101010103030305050507090d0f1041000000000000000000000000000000000000000002020202040404060a0c10420000000000000000000000000001010101010101010101030303030307091142000000000000000000000000000000000000000000020202020204080a0c124100000000000000000001010101010101010101010101010305070709090b153f0000000000000000000000000000000000000000040406060808080a0a0a193c010101010101010101010101010101030305050707070909090b0d0f13151e3800000000000000000000000000000000020204040406060608080a0c0e12193a00000000000000000001010101010101010101030303050505070707090b153c000000000000000000000000000000000000000002020204040406060608123e00000000000000000000000000000101010101010101010101030303050510400000000000000000000000000000000000000000000000000000020202020f420000000000000000000000000000000000000001010101010101010101010b4400000000000000000000000000000000000000000000000000000000000008460000000000000000000000000000000000000000000000000101010101010648000000000000000000000000000000000000000000000000000000000000054a000000000000000000000000000000000000000000000000000000000101024c)
  | 1,8 => (130,131,24,0x2019b)
  | 2,1 => (0,9,368,0x14000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101140100000000000000000000000000000000000000000000000002020202020202020202020202020202020202021402000000000000000000000000000000000000000000000000020202020202020202020202020202020202020214030000000000000000000000000000000000000000000000000000000000000000000000000000000000000003170300000000000000000000000000000000000001010101010101010101010101010101010101010101010101011a0400000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f040000000000000000020202020202020202020202020202020202020202020202020202020202020202020202240300000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,2 => (0,17,368,0x110000000000000000000000000000000000000000000000000000000101010101010101010101010101010101011201000000000000000000000000000000000000000000000000000202020202020202020202020202020202020213020000000000000000000000000000000000000000000000000202020202020202020202020202020202020202140300000000000000000000000000000000000000000000000000000000000000000000000000000000000000001304000000000000000000000000000000000000000000000000010101010101010101010101010101010101010414040000000000000000000000000000000000000000000000000002020202020202020202020202020202020202130500000000000000000000000000000000000000000000000000020202020202020202020202020202020202031306000000000000000000000000000000000000000000000000000000000000000000000000000000000000030414060000000000000000000000000000000000000000000000000001010101010101010101010101010101010104130700000000000000000000000000000000000000000000000002020202020202020202020202020202020202041407000000000000000000000000000000000000000000000202020202020202020202020202020202020202020516060000000000000000000000000000000000000000000000000000000000000000000000000000000000000003170700000000000000000000000000000000000001010101010101010101010101010101010101010101010101011a0700000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f060000000000000000020202020202020202020202020202020202020202020202020202020202020202020202240400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,3 => (0,33,368,0x700000000000000000000000000000000000000000000000000000000000000000000000000010101010101010108010000000000000000000000000000000000000000000000000000000000000000000000020202020202020202090200000000000000000000000000000000000000000000000000000000000000000000000202020202020202020903000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040000000000000000000000000000000000000000000000000000000000000000000000000101010101010101080500000000000000000000000000000000000000000000000000000000000000000002020202020202020202050b0500000000000000000000000000000000000000000000000000000000000000000202020202020202020202030c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000040d0700000000000000000000000000000000000000000000000000000000000001010101010101010101010101040e0800000000000000000000000000000000000000000000000000000000020202020202020202020202020202061008000000000000000000000000000000000000000000000000000000020202020202020202020202020202030611090000000000000000000000000000000000000000000000000000000000000000000000000000000000000304120a0000000000000000000000000000000000000000000000000101010101010101010101010101010101010406140a0000000000000000000000000000000000000000000000000000020202020202020202020202020202020204120b0000000000000000000000000000000000000000000000000000020202020202020202020202020202020202120b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000609140a0000000000000000000000000000000000000000000000000000010101010101010101010101010101010407120b0000000000000000000000000000000000000000000000000000000202020202020202020202020202020205110c0000000000000000000000000000000000000000000000000000020202020202020202020202020202030303120c0000000000000000000000000000000000000000000000000000000000000000000000000000000000030304110d0000000000000000000000000000000000000000000000000000010101010101010101010101010101010405120d0000000000000000000000000000000000000000000000000202020202020202020202020202020202020506140c0000000000000000000000000000000000000000000000000000020202020202020202020202020202020306120d0000000000000000000000000000000000000000000000000000000000000000000000000000000000030306120d0000000000000000000000000000000000000000000000000101010101010101010101010101010101040406140c0000000000000000000000000000000000000000000002020202020202020202020202020202020204040407160a0000000000000000000000000000000000000000000002020202020202020202020202020202020202020205160b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003170b00000000000000000000000000000000000001010101010101010101010101010101010101010101010101011a0a00000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f080000000000000000020202020202020202020202020202020202020202020202020202020202020202020202240500000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,4 => (0,59,368,0x20106000000000000000000000000000000000000000000000000000000000000000000000000000000000002020603060000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040700000000000000000000000000000000000000000000000000000000000000000000000000000001010101050508000000000000000000000000000000000000000000000000000000000000000000000000000002020202020506090000000000000000000000000000000000000000000000000000000000000000000000000002020202020203070a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000408090a0000000000000000000000000000000000000000000000000000000000000000000000010101010101010408090b0000000000000000000000000000000000000000000000000000000000000000000000020202020202020206090c0000000000000000000000000000000000000000000000000000000000000000000000000202020202020306080d0000000000000000000000000000000000000000000000000000000000000000000000000000000000030408090d0000000000000000000000000000000000000000000000000000000000000000000000000101010101010406080e0000000000000000000000000000000000000000000000000000000000000000000000000202020202020204080f0000000000000000000000000000000000000000000000000000000000000000000000020202020202020202090f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000710000000000000000000000000000000000000000000000000000000000000000000000000000101010101010707100000000000000000000000000000000000000000000000000000000000000000000000020202020202050b0e090f000000000000000000000000000000000000000000000000000000000000000000000002020202020203090c0910000000000000000000000000000000000000000000000000000000000000000000000000000000000004070a091100000000000000000000000000000000000000000000000000000000000000000000000001010101010405080812000000000000000000000000000000000000000000000000000000000000000000000002020202020205050609120000000000000000000000000000000000000000000000000000000000000000000000000202020203030307081300000000000000000000000000000000000000000000000000000000000000000000000000000000030304070814000000000000000000000000000000000000000000000000000000000000000000000001010101010104050909140000000000000000000000000000000000000000000000000000000000000000000000000002020202020206071500000000000000000000000000000000000000000000000000000000000000000000000000020202020206090715000000000000000000000000000000000000000000000000000000000000000000000000000000000407080c0a14000000000000000000000000000000000000000000000000000000000000000000010101010101010405080c0b1500000000000000000000000000000000000000000000000000000000000000000202020202020202020505090c16000000000000000000000000000000000000000000000000000000000000020202020202020202030303070c0e16000000000000000000000000000000000000000000000000000000000000000000000000000000030304070a0f17000000000000000000000000000000000000000000000000000000010101010101010101010101010404070811170000000000000000000000000000000000000000000000000202020202020202020202020202020205060a0c1416000000000000000000000000000000000000000000000000000000020202020202020202020202020305080a111700000000000000000000000000000000000000000000000000000000000000000000000000000003030606081017000000000000000000000000000000000000000000000000000000010101010101010101010101040406060611160000000000000000000000000000000000000000000000000202020202020202020202020202040404070d1014140000000000000000000000000000000000000000000000000000000202020202020202020202020202050b0e111500000000000000000000000000000000000000000000000000000000000000000000000000000000000006091016000000000000000000000000000000000000000000000000000000000001010101010101010101010104070a0f1600000000000000000000000000000000000000000000000000000000000202020202020202020202020205080f1700000000000000000000000000000000000000000000000000000000000002020202020202020202030303060e1700000000000000000000000000000000000000000000000000000000000000000000000000000303030404040f1600000000000000000000000000000000000000000000000000000000000101010101010101010101010404050f1700000000000000000000000000000000000000000000000000000000000202020202020202020202020205060f170000000000000000000000000000000000000000000000000000000202020202020202020202020303030607111600000000000000000000000000000000000000000000000000000000000000000000000003030304040407081414000000000000000000000000000000000000000000000000000000010101010101010101010101040404050811150000000000000000000000000000000000000000000000000000000002020202020202020202020202040508101500000000000000000000000000000000000000000000000000000002020202020202020202020202020505081114000000000000000000000000000000000000000000000000000000000000000000000000000003030306060814120000000000000000000000000000000000000000000001010101010101010101010101010104040406060609160f00000000000000000000000000000000000000000000000202020202020202020202020202020202040404071510000000000000000000000000000000000000000000000202020202020202020202020202020202020202020516100000000000000000000000000000000000000000000000000000000000000000000000000000000000000003170f00000000000000000000000000000000000001010101010101010101010101010101010101010101010101011a0d00000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f0a0000000000000000020202020202020202020202020202020202020202020202020202020202020202020202240600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,5 => (0,88,176,0xe011e000000000000000000000000000000000000090c021f0000000000000000000000000000000003070a0b041f00000000000000000000000000000407080b1014071e0000000000000000000000000101040507081014081f0000000000000000000000020202020505060d1109200000000000000000000000000202030303070b0f082100000000000000000000000000030304070b0f1409210000000000000000000000000101010404080c1208220000000000000000000000000202020202060a0f08230000000000000000000000020202020206090a0e0923000000000000000000000000000000000407080c07240000000000000000000000000001010405070b10072400000000000000000000000202020505090e1014092300000000000000000000000000030303070c0e1207240000000000000000000000000000030406090a0e06250000000000000000000000000001040407080c0e07250000000000000000000000000000020205060a0c0626000000000000000000000000000202030508080a07260000000000000000000000000003030606080808092500000000000000000000000000000104040606060626000000000000000000000000000000020404040705260000000000000000000000000000020202050e1406250000000000000000000000000000000c12151b1e0923000000000000000000000000010101070d13191c0824000000000000000000000000020202050b0e1417082500000000000000000000000002020203090c12150826000000000000000000000000000004070a0d1316082600000000000000000000000001010405080b111408270000000000000000000000000202020505060c0f082800000000000000000000000202030303060a0d1009280000000000000000000000000003030304080b0e0729000000000000000000000000000101040508090c0729000000000000000000000002020205060609090a0928000000000000000000000000000203060707070b0729000000000000000000000000000004040707080b062a000000000000000000000000000405050508090d072a000000000000000000000000000005050606060a062b0000000000000000000000000003030606060a0d072b00000000000000000000000303040404080b0c10092a000000000000000000000000000004050508090d062b000000000000000000000000000000050606060a052b0000000000000000000000000000060606090d10062a000000000000000000000004040407080c0f10140928000000000000000000000000040405080c0d1014082900000000000000000000000002020405090c0d11082a00000000000000000000000202020206090a0e14092a0000000000000000000000000000000407080c11082b00000000000000000000000101010405070a0a0e092b00000000000000000002020202050508080b0f140b2a0000000000000000020202020303030606060a0f0c2b0000000000000000000000030303040404080d100d2b000000000101010101010101040405070a0a0d0e102a0202020202020202020202050508080a0c0e1214142800000000020202020202030303060606090a0e10102900000000000000000003030304040407080b0e100e2900000000000001010101040404050609090c0c0e0e280000000002020202020204040707070a0a0c0c0c1026020202020202020205050508080a0a0a0d1016191423000000000000000003030306060808080b0e141710240000000000000001010101040404060606090f120d2500000000000000000202020202040404070a10130c250000000000000000000202020202020202050b0e0b2600000000000000000000000000000000000006090c260000000000000000000101010101010104070a0d0b25000000000000000000000002020202020205080b09260000000000000000000000020202020303030609092600000000000000000000000000030303040404070b2500000000000000000101010101010404040505050c2300000000000000000002020202020202020505060b2400000000000000000202020202030303030306070c2400000000000000000000000303030304040407080d2300000000010101010101010104040405050508091021020202020202020202020202050505060606090a141e000000000202020202020202030303060606070a101f000000000000000000000003030303040406070a0e1f000000000000010101010101010404040406070a0e1e000000000202020202020202020204040407070a101c020202020202020202020202020205050508080a14190000000000000000000000000000000303030306101b00000000000000010101010101010101010101010d1d00000000000000000002020202020202020202020b1f00000000000000000000020202020202020202020a21000000000000000000000000000000000000000007230000000000000000000000000000000101010101052500000000000000000000000000000000020202020427000000000000000000000000000000000000020202290000000000000000000000000000000000000000012b)
  | 2,6 => (43,128,88,0x2801470000000000000021250248000000000000191e2203490000000012161c202805490000000f1014191e25064a00000a0d0e11121a1e074b06090b0d0f10141b1f094b00000a0b0d0e11181c074c0000080b0b0c13171e074c0609090a1115192328094b0000070b0f13171e23074c0000000a0e12161b21064d0000080c1014181c22074d0000000a0e0e12161c064e0000090c0c0f13171c074e070a0a0c101417181c094d000000000c1014161a054e00000000000013161a034e000000000000161d22034d00000000191d222428054b0000000015191e2024054c000000000000001e22024d000000000000000022014d000000000000000000000000000000000000001a014e00000000000000001c014d0000000000000000000000000000000000000018014e000000000000001416024d000000001212141414054b000000001010121212054c000000000000101013034c000000000000111417034b0000000012151b242a05490d101619252b2e343709460000141720262c32350747000000121e24272d30064800000010191f25282e0649000000141a2023292f06490000000c12151b1e2a064a000000070d13191c22064b000000000e14171d20054b000000000012151b1e044c000000000d13161c1f054c0000001114171a2023064b0000000c0f15181e21064c0000000a0d1013191c064d0000000b0e11141a1d064d00000008090c0f1518064e0000060609090a1013074e060607070a0d111417094d00000000070a0e1114054e0000000000000d1013034e0000000000000d0e11034d000000000b0b0e0e0f054b000000000b0c0c0c10054c000000000000000d10024d000000000000000012014d0000000000000000000000000000000000000012014e000000000000000015014d000000000000000000000000000000000000000f014e000000000000001215024d000000000d11141519054b000000000a0e111216054c0000000000000e0f13034c0000000000000c0c10034b000000000c0f12161905490a0d0e111216191a1e094600000e0f1216171a1e07470000000e0f1316171b064800000b0c101314181e07480000000a0e1112161a06490000090b0c1013141807490608090c101114181e0948000006060a0d0e12180749000004070b0c0f13180749020206090a0e11111509480000000407080c0c0f074a000000010405070a0a064c000000000202050508054e000000000000030303035000000000000000030302520000000000000000010154)
  | 2,7 => (170,171,24,0x19019b)
  | 3,1 => (0,17,352,0x1000000000000000000000000000000000000000000000000000000101010101010101010101010101010101110100000000000000000000000000000000000000000000000002020202020202020202020202020202020212020000000000000000000000000000000000000000000000000003030303030303030303030303030303031103000000000000000000000000000000000000000000000000000303030303030303030303030303030303110400000000000000000000000000000000000000000000000004040404040404040404040404040404040412040000000000000000000000000000000000000000000000000004040404040404040404040404040404051105000000000000000000000000000000000000000000000000000303030303030303030303030303030305110600000000000000000000000000000000000000000000000000000000000000000000000000000000040612060000000000000000000000000000000000000000000000000101010101010101010101010101010101051207000000000000000000000000000000000000000000020202020202020202020202020202020202020206150700000000000000000000000000000000000003030303030303030303030303030303030303030303060618060000000000000000000000000000000003030303030303030303030303030303030303030303030303031a070000000000000000000000000004040404040404040404040404040404040404040404040404040404041d07000000000000000000040404040404040404040404040404040404040404040404040404040404040404210600000000000000030303030303030303030303030303030303030303030303030303030303030303030323040000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 3,2 => (0,33,352,0x8000000000000000000000000000000000000000000000000000000000000000000000101010101010101010901000000000000000000000000000000000000000000000000000000000000000000020202020202020202090200000000000000000000000000000000000000000000000000000000000000000003030303030303030309030000000000000000000000000000000000000000000000000000000000000000030303030303030303030a040000000000000000000000000000000000000000000000000000000000000004040404040404040404040b050000000000000000000000000000000000000000000000000000000000040404040404040404040404050d050000000000000000000000000000000000000000000000000000000003030303030303030303030303060e060000000000000000000000000000000000000000000000000000000000000000000000000000000000060f070000000000000000000000000000000000000000000000000000010101010101010101010101010101051008000000000000000000000000000000000000000000000000020202020202020202020202020202020208120800000000000000000000000000000000000000000000000000000303030303030303030303030303030710090000000000000000000000000000000000000000000000000000000303030303030303030303030304040f0a000000000000000000000000000000000000000000000000000004040404040404040404040404040509100a0000000000000000000000000000000000000000000000000000000404040404040404040404040505060f0b000000000000000000000000000000000000000000000000000003030303030303030303030305060609100b000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a120a000000000000000000000000000000000000000000000000000001010101010101010101010507070707100b0000000000000000000000000000000000000000000000000000000202020202020202020202060707080f0c000000000000000000000000000000000000000000000000000003030303030303030303030306060809100c0000000000000000000000000000000000000000000000000000000303030303030303030303030307090f0d000000000000000000000000000000000000000000000000000004040404040404040404040404040709100d00000000000000000000000000000000000000000000000004040404040404040404040404040404080a120c000000000000000000000000000000000000000000000000000303030303030303030303030303030509110d000000000000000000000000000000000000000000000000000000000000000000000000000000040408120d000000000000000000000000000000000000000000000101010101010101010101010101010101050509140c000000000000000000000000000000000000020202020202020202020202020202020202020206060909180a000000000000000000000000000000000000030303030303030303030303030303030303030303030606180b0000000000000000000000000000000003030303030303030303030303030303030303030303030303031a0b0000000000000000000000000004040404040404040404040404040404040404040404040404040404041d0a000000000000000000040404040404040404040404040404040404040404040404040404040404040404210800000000000000030303030303030303030303030303030303030303030303030303030303030303030323050000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 3,3 => (0,64,296,0x101010000000000000000000000000000000000000000000000000000000000000000000202020200000000000000000000000000000000000000000000000000000000000000000303030303000000000000000000000000000000000000000000000000000000000000000303030304040000000000000000000000000000000000000000000000000000000000000404040404050500000000000000000000000000000000000000000000000000000000000404040404040606000000000000000000000000000000000000000000000000000000030303030303030608060000000000000000000000000000000000000000000000000000000000000000000007090700000000000000000000000000000000000000000000000000000101010101010101070908000000000000000000000000000000000000000000000000000002020202020202020609090000000000000000000000000000000000000000000000000000030303030303030303090a000000000000000000000000000000000000000000000000000003030303030303040a090a0000000000000000000000000000000000000000000000000000040404040404040509090b0000000000000000000000000000000000000000000000000000040404040404040506090c0000000000000000000000000000000000000000000000000000030303030303030607090d000000000000000000000000000000000000000000000000000000000000000006070c090d0000000000000000000000000000000000000000000000000000000101010101050809080e0000000000000000000000000000000000000000000000000000000202020202020809080f000000000000000000000000000000000000000000000000000000030303030307090c080f000000000000000000000000000000000000000000000000000000030303030404090908100000000000000000000000000000000000000000000000000000040404040405090a0e0910000000000000000000000000000000000000000000000000000004040505060a0b0e0f090f00000000000000000000000000000000000000000000000000000303050606090b0b0c091000000000000000000000000000000000000000000000000000000000040606060a0a0d0911000000000000000000000000000000000000000000000000000001010105070707070d09120000000000000000000000000000000000000000000000000000020202060707080c0f0912000000000000000000000000000000000000000000000000000003030303060608090f0913000000000000000000000000000000000000000000000000000303030303030307090d0a14000000000000000000000000000000000000000000000004040404040404040407090f0c14000000000000000000000000000000000000000000000404040404040404040404040a0d15000000000000000000000000000000000000000003030303030303030303030303090d0f1500000000000000000000000000000000000000000000000000000000000000060a0c1212140000000000000000000000000000000000000001010101010101010101010105070b111015000000000000000000000000000000000000000002020202020202020202020206060c0f16000000000000000000000000000000000000000303030303030303030303030303090f1016000000000000000000000000000000000000000000000303030303030303040404080c0d1700000000000000000000000000000000000000000000000404040404040404050509090c170000000000000000000000000000000000000000000004040404040505050506060e120d160000000000000000000000000000000000000000000003030303030505060606070b0f0d170000000000000000000000000000000000000000000000000000040406060707080b0c0d170000000000000000000000000000000000000000010101010101050507070808090f120f160000000000000000000000000000000000020202020202020206060808090c0f0f13131214000000000000000000000000000000000000000003030303030303060609090c0c10100f150000000000000000000000000000000000000000030303030303030303070909090d0d0f16000000000000000000000000000000000000000404040404040404040404080a0a0a0a101600000000000000000000000000000000000000000000040404040404050505090a0a0b0d170000000000000000000000000000000000000000000000030303030505060609090b0c0c17000000000000000000000000000000000000000000000000000404060606060a0a0c0d0d160000000000000000000000000000000000000000000001010101010505070707070b0d0d170000000000000000000000000000000000000000000002020202020206060707070b0d0d170000000000000000000000000000000000000000030303030303030306060608080b0d0f160000000000000000000000000000000000030303030303030303030307070808080c0e1214000000000000000000000000000000000000000404040404040404040404070707090d1015000000000000000000000000000000000000000404040404040404040404040406080c1015000000000000000000000000000000000003030303030303030303030303030307070b1214000000000000000000000000000000000000000000000000000000000004040408080c14120000000000000000000000010101010101010101010101010101010105050509090c0c180f000000000000000000000002020202020202020202020202020202020202020606090918100000000000000000000000030303030303030303030303030303030303030303030606181000000000000000000003030303030303030303030303030303030303030303030303031a0f00000000000004040404040404040404040404040404040404040404040404040404041d0d0000040404040404040404040404040404040404040404040404040404040404040404210a0303030303030303030303030303030303030303030303030303030303030303030303230600000000000000000000000000000000000000000000000000000000000000000000002307)
  | 3,4 => (7,99,160,0x120116000000000000000000000000000000000c1302170000000000000000000000000000000a0d130318000000000000000000000000000007070d1204190000000000000000000000000707080c0f160619000000000000000000000003060608090f16071a000000000000000000000303030307090d14081b000000000000000000040404040404070910091c000000000000000000040404040404040b16091c000000000000000000000303030303030a11081d000000000000000000000000000000000710081e000000000000000000000101010101070d13081e000000000000000000000202020202060c10081f000000000000000000030303030303090d0f091f00000000000000000003030304080a0e161c091e00000000000000000000040405050909151b081f0000000000000000000004040506060610160820000000000000000000000003060606070d1307210000000000000000000000060707080c12180821000000000000000000000105070708090f150822000000000000000000000002060608090e12072300000000000000000000030303090a0b0e0f082300000000000000000000040404080a0a0b0c08240000000000000000000404050509090c0d150924000000000000000000050506060c0d12191e0923000000000000000000000006070b0d0f161b072400000000000000000000000007080b0f1217062500000000000000000000000708080d0f1415072500000000000000000000000000080a0e11120526000000000000000000000000000a0b11121805260000000000000000000000090a0e12151b1e07250000000000000000000000000b0b1012181b06260000000000000000000000090b0d12131818072600000000000000000006060c0d1015151d2109250000000000000000000d0d1212191d1e21220923000000000000000000000d1113161a1b1e1f0824000000000000000000000d0e121317181b1c082500000000000000000000000f0f10141518190726000000000000000000000d0f1010131515160826000000000000000000000a0e0f1010141417082700000000000000000000000b0c10111111170728000000000000000000000c0c0f11111216190828000000000000000000000a0c0c1010121317082900000000000000000007090d0d0d1111131909290000000000000000000c0d0d0e0e1215191c0928000000000000000000000c0c0e0e0e14161c08290000000000000000000009090d0d0d13161a082a000000000000000000000a0a0a0a1014161c082a00000000000000000000090a0a0b0e101117082b0000000000000000000609090b0b0e101418092b000000000000000006060a0a0b0d1114161c0a2a0000000000000000070707070a0c0c0f11170a2b0000000000000006060707070b0b0c0c0c120b2b0000000003030306060608080b0b0b0f15190e2a0303030303030307070808080c0e14181a201228000000040404040404070707090d1315191f0f2900000004040404040404040406080e12141a0f2a00000303030303030303030303090d0f151d102a00000000000000000000000000060a0c1218092b0000000000000000010101010507090d0d130a2b000000000000000000020206060a0a0e141a092a000000000000000000000003030707070d13072b0000000000000000000000040404040a1014072b00000000000000000004050505090d0d1111092a00000000000000000506060a0a0e0e121a1e0a28000000000000000000060607070a0b0b131709290000000000000000060707070708081014180a29000000000000000707080808090d101114150b28000000000606080809090a0d0e1112151b1e0e260303070709090a0a0b0e0f1215181b1b1f1f1223000000000408080a0a0b0b0c121518181c1c0e240000000000000008090b0b0c0f12121516190b25000000000000000009090b0c0f0f121216160a250000000000000000000609090c0c0f0f131309260000000000000000060606060a0c0c0c10100a26000000000000000000070707070b0d0d0d0d092500000000000000000000000808080c0d0d0e072600000000000000000000000809090c0c0e0f072600000000000000000007090909090d0d0f100925000000000000000008080a0a0a0a0e0e10110a230000000000000000000509090a0a0b0b0f110924000000000000000005050609090b0b0b0f110a2400000000000000040606060a0a0a0b0b0f110b2300000000010505050707070a0a0a0c0c0f110e2102020202060606070707070b0b0c0c0c1012121e00000000030303030606060608080b0b0b0d0e200000000000000003030303030307070708080b22000000000000000000040404040404040407092400000000000000000000040404040404040408260000000000000000000000000003030303030528000000000000000000000000000000000000032a000000000000000000000000000000000101022c)
  | 3,5 => (58,145,88,0x273202440000000000001f262d03450000000000191c232a044600000014161a20252c064600000d1214151b212807470a0a0f1214181c1f2609470e0f1115181a20273209460000101013151b222d07470000000f1010101722064800000c0f0f0f151c230748000000000c0c1219200549000000000b0f151c2505490000080c0e151e262c0748000000090d141b21270649000006080f181e2428074903030a131b1d232729094810161c2224282e363c09460000171d212329353b0747000000181c1e263036064800000015191b232b31064900000000181e262e38054900000000001b212933044a000000000016162228044b000000000013192329044b000000000010141e24044c000000000d0d171d27054c00000000141a202c32054b0000000000171d252b044c0000000000161c2228044d0000000000191d2329044d000000000015161c22044e000000001213191f23054e00000010161b1c1f20064d000000101318191c1d064e00000e101516191a1e074e0b0f1213151617272f094d00121314202830373c084b000000001d24293035054c000000000000262d32034d000000000000272e33034d00000000000020272c034e00000000000000002b014e00000000000000002a014d0000000000000000000000000000000000000027014e000000000000000033014d00000000000033393c034b0000000000002d3336034c0000000000002d3336034c00000000282d2e3333054b0024282b2f30343c4008492a2c3131383c3d4041094600002b2e35393a3d3e07470000002b323437383b0648000000282f303334380649000000002c30313435054900000000002a2d2e32044a000000000027292b2f044b000000000026282b2c044b000000000023252829044c000000001d21222526054c000000001d20222223054b00000000001d212124044c00000000001e1e1e24044d00000000001e1f2326044d00000000001d1f2024044e000000001a1e1e2026054e0000001b1b1b212629064d0000001a1b1b202327064e0000171a1a1d202125074e1717171b1d1e212329094d181c1c1e1f23262a2d094b0000191c1e1f25272d074c000000191d1e24272b064d000018191b1f24272d074d0000000019191f2127054e00000000181c202529054e000015171b2024272d074d00000014161c202228064e00001111171a1c1d23074e10101517181c1f2327094d121516191b1e222527094c000012131617191d20074e000000111213131618065000000000000f11121304520000000000000e0e0f0354000000000000000b0b0256)
  | 3,6 => (202,203,24,0x2c019b)
  | 4,1 => (0,33,328,0x80000000000000000000000000000000000000000000000000000000000000001010101010101010109010000000000000000000000000000000000000000000000000000000000020202020202020202020a020000000000000000000000000000000000000000000000000000000000030303030303030303030a030000000000000000000000000000000000000000000000000000000000040404040404040404040a0400000000000000000000000000000000000000000000000000000000000004040404040404040409050000000000000000000000000000000000000000000000000000000000050505050505050505050a050000000000000000000000000000000000000000000000000000000000060606060606060606060a060000000000000000000000000000000000000000000000000000000006060606060606060606070b070000000000000000000000000000000000000000000000000000000707070707070707070707070c080000000000000000000000000000000000000000000000000007070707070707070707070708080e080000000000000000000000000000000000000000000000000606060606060606060606060608090f090000000000000000000000000000000000000000000000000707070707070707070707070707090f0a00000000000000000000000000000000000000000000000007070707070707070707070708080a0f0a0000000000000000000000000000000000000000000000000606060606060606060606060809090f0b000000000000000000000000000000000000000000000000040404040404040404040407090a0a0f0b00000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a120a0000000000000000000000000000000000000000000001010101010101010101010106090b0b0b110b0000000000000000000000000000000000000000000000000202020202020202020202070a0b0b0f0c0000000000000000000000000000000000000000000000000303030303030303030303080a0a0c0f0c00000000000000000000000000000000000000000000000004040404040404040404040408080b0f0d00000000000000000000000000000000000000000000000000040404040404040404040404090c0e0d0000000000000000000000000000000000000000000000000505050505050505050505050a0c0c0f0c000000000000000000000000000000000000000000000000060606060606060606060606060a0a0f0d00000000000000000000000000000000000000000000000606060606060606060606060606060b100d000000000000000000000000000000000000000007070707070707070707070707070707070b0b130c0000000000000000000000000000000000070707070707070707070707070707070707070a0a0a160a000000000000000000000000000000000606060606060606060606060606060606060606060606170b0000000000000000000000000007070707070707070707070707070707070707070707070707071a0b0000000000000000000707070707070707070707070707070707070707070707070707070707071e0a000000000000000606060606060606060606060606060606060606060606060606060606060606200800000000000000040404040404040404040404040404040404040404040404040404040404040420050000000000000000000000000000000000000000000000000000000000000000000000000000002700)
  | 4,2 => (0,60,312,0x4010500000000000000000000000000000000000000000000000000000000000000000000000505020600000000000000000000000000000000000000000000000000000000000000000006060606040600000000000000000000000000000000000000000000000000000000000000000606060607050700000000000000000000000000000000000000000000000000000000000000070707070708060800000000000000000000000000000000000000000000000000000000000007070707070708070900000000000000000000000000000000000000000000000000000000000606060606060609080a0000000000000000000000000000000000000000000000000000000707070707070707090a0a0a0000000000000000000000000000000000000000000000000000000707070707070707080b0a0b0000000000000000000000000000000000000000000000000000000606060606060606090b0a0c0000000000000000000000000000000000000000000000000000000004040404040404090a090d00000000000000000000000000000000000000000000000000000000000000000000080b0d0a0d00000000000000000000000000000000000000000000000000000001010101010101060b0c0a0e00000000000000000000000000000000000000000000000000000000000202020202020a0d080f00000000000000000000000000000000000000000000000000000000000303030303080d0e080f00000000000000000000000000000000000000000000000000000000000404040404040c0e0810000000000000000000000000000000000000000000000000000000000004040405050a0e0e08100000000000000000000000000000000000000000000000000000000505050506060e0f0f0f0a0f0000000000000000000000000000000000000000000000000000000606060606070c0f10100a10000000000000000000000000000000000000000000000000000000060606070707080e10100a11000000000000000000000000000000000000000000000000000000000707070808080c0f0f0912000000000000000000000000000000000000000000000000000000070708080808080d0d120a12000000000000000000000000000000000000000000000000000000060608090909090909110a13000000000000000000000000000000000000000000000000000000000007090a0a0a0a0a0f08140000000000000000000000000000000000000000000000000000000000080a0a0a0a0b0b130814000000000000000000000000000000000000000000000000000000000009090b0b0b0b0c11081500000000000000000000000000000000000000000000000000000000000a0a0b0b0c0c0d1308150000000000000000000000000000000000000000000000000000080a0a0a0a0c0c0d1114140b14000000000000000000000000000000000000000000000000000106090b0b0b0b0d0d0d12120c15000000000000000000000000000000000000000000000000020202070a0b0b0c0c0d0d0e0e0d16000000000000000000000000000000000000000000000303030303080a0a0c0c0c0c0e0f140f160000000000000000000000000000000000000000000004040404040408080b0d0d0d0d0f100f170000000000000000000000000000000000000000000000040404040404090c0d0d0d0e10140e17000000000000000000000000000000000000000000000505050505050a0c0c0c0e0e1013150f1600000000000000000000000000000000000000000000060606060606060a0a0d0d0d0f0f110f170000000000000000000000000000000000000000000000060606060606060b0d0d0e0e10130e1700000000000000000000000000000000000000000000070707070707070b0b0c0e0f0f14140f16000000000000000000000000000000000000000707070707070707070a0a0a0f10101414141214000000000000000000000000000000000000000006060606060606060606060b0e10101010111500000000000000000000000000000000000000000000070707070707070707070c0f1111110f1600000000000000000000000000000000000000000000070707070707070708080d101111120f160000000000000000000000000000000000000000000006060606060606060808090e1010120f170000000000000000000000000000000000000000000000000404040404070709090e0e11120d17000000000000000000000000000000000000000000000000000000050508080a0a0f1111130f160000000000000000000000000000000000000000000001010101010101060609090b0f0f120f1700000000000000000000000000000000000000000000000002020202020207070a0a0b0e110d1700000000000000000000000000000000000000000000000003030303030308080a0a0a0f120d1600000000000000000000000000000000000000000000040404040404040808080b0b1012120f14000000000000000000000000000000000000000000000404040404040404040409090c10100f150000000000000000000000000000000000000000000000050505050505050505050a0a0c0e0e150000000000000000000000000000000000000000000006060606060606060606060a0a0a0f0f140000000000000000000000000000000000000606060606060606060606060606060b0b0f0f1312000000000000000000000000000000070707070707070707070707070707070b0b0b0e0e0e160f000000000000000000000000000000070707070707070707070707070707070707070a0a0a1610000000000000000000000000000006060606060606060606060606060606060606060606061710000000000000000000000007070707070707070707070707070707070707070707070707071a0f000000000000000707070707070707070707070707070707070707070707070707070707071e0d00000000000606060606060606060606060606060606060606060606060606060606060606200a000000000004040404040404040404040404040404040404040404040404040404040404042006000000000000000000000000000000000000000000000000000000000000000000000000002502)
  | 4,3 => (2,89,144,0x15011e0000000000000000000000000014151b031e00000000000000000000000012131519041f0000000000000000000009111314151d061f000000000000000a0a0f1313151b1d1e091e0000000000000a0a0b0b131314171b1c0a1f0000000000000b0b0b0c1112141517180a20000000000000000b0c0c0d131315161909210000000000000a0c0c0d11131417191f0a210000000000000b0b0d0d0d121217181b0a2200000000000000000c0d0d0e0e16181b082300000000000000000c0c0e0f1416191f082300000000000000000d0d0d0f1015181b082400000000000000000d0d0e1014171a1d08240000000000000c0c0e0e1013151920220a230000000000000a0d0d0d0f0f11181c1e0a240000000000000000000d0e0e10171b1d0725000000000000000000000e0f13191c1f062500000000000000000000000a1015171b052600000000000000000000060e11131b210626000000000000000000001112171c2122062500000000000000000000001013181d1e0526000000000000000000000e1314181e220626000000000000000000121414191e22220725000000000000101315151a1a1e2323230a230000000000000c11141516161e1f1f1f0a24000000000000000d121616171c1f20200925000000000000000d0d151717181e202009260000000000000c0c131616181c1f1f220a260000000000000a0a0f141418181d1d220a2700000000000000000e10101717191921082800000000000000000f0f151518181f22082800000000000000000d0d111116161b210829000000000000000009111212121a1f2008290000000000000a0f111213181a1e20250a280000000000000a0b0f101314181a1c240a290000000000000000000c121314181b20072a00000000000000000000121214171a22062a0000000000000000000000101313131b052b000000000000000000000c111111191e062b000000000000000000000d0d151a1d25062a00000000000000000000000e1316161e052b000000000000000000000f0f14141c21062b0000000000000000000f1010181d1f25072a00000000000010101116191d1f2326260a280000000000001011111216171d1f24240a29000000000000001111121213191d1e20092a000000000000101012121317191a1e200a2a00000000000010101012121317171a1c0a2b000000000c0c111111111313131718180c2b000808080d1011111212131314141e230f2a00080909090e10101212121214151a1f0f2b0000000a0a0e0e111313131315161a1b0d2b0000000a0a0f0f121313141416171f230d2a000b0b0b0f1212141415171b1d1f22240f28000a0b0b0b10101313141517191b1e200f2900000a0a0c0c111113131515171a1a1c0e2900000000000d11111414141616181e210b28000000000d1013131515171a1d1d22220c26000c11111314141618181d1e1e2222220f23000d0d0d111111141414191a1a1e1e1e0f24000000000d0d0d1010101516161a1a1a0c2500000000000c0c0c0c0c1114161616160b250000000000000d0d0d0d0d12151717170a2600000000000d0d0d0d0e0e13161717180b2600000000000c0c0e0e0f0f14161818190b250000000000000a0d0d0f0f10141717190a260000000000060b0b0d0e0f10151517190b260000000007070b0b0e0e1010151518190c250007070707070c0c0f0f11111618181a0f2300060606060608080d0d1010121616190f240000000404070707090c0e0f111215180d240000000000050808080d0d10101114170b230000000006060909090e0e10101015180c2100020707070a0a0a0e0e0e11111618180f1e00030303030808080a0a0a0f0f1216160f1f00000004040404080808080b0d1012140d1f0000000404040404040909090e0e10120d1e0005050505050505050a0a0a0e0e0e130f1c06060606060606060606060a0a0a0a0f101c000000060606060606060606060606060d1e000000000007070707070707070707070b20000000000000070707070707070707070a2200000000000000000606060606060606082400000000000000000007070707070707072600000000000000000000070707070707062800000000000000000000000000000606022a)
  | 4,4 => (46,130,96,0x4301480000000000393b4143440546000000003233393d414206470000002c2e2f353b3c3e0748000026282b2c3337383c08491c242627282f3435383c0a491c212526282c303135380a4a0000222326282c2f3134084b00001f2427282b2d2f30084b00001f20252628292b2c084c000020212727292a2d37084c20212527282b2d333c420a4b1f212126262b2c2f383e0a4c0000000022292a2d3339064d0000000000002d2f3336044d00000000000000002f32024e0000000000000000323a024e00000000000030363c42044d0000000000000000003c014e0000000000000000000000000000000000000000003f014d000000000000393d4446044b00000000000000004042024c0000000000000000003c014d0000000000000000383a024d00000000000000000036014e0000000000000000353b024e00000000000032373d40044d0000000000000000003c014e00000000000000000000000000000000000000000043014d000000000000393e4344044b00000000000000003f40024c00000000000000003b3c024c00000000000036384044044b0000000034363b4044440649323237373c3c404545450a462e2e333338383c4141410a4700002f2f3434383d3d3d08480000002b2f3034393939074900002a2b2c2c3435353508490000002c2c2d32353636074a000000292d2d2e323636074b0000252a2c2e2e333538084b000000262a2e2e2f3338074c000025262c2d2e2f3738084c21242a2a2a2d3537383b0a4b1d222626262b3035363b0a4c0000000025272c303239064d0000000000002f31363b044d00000000000000003137024e00000000000000003139024e0000000000002a31383b044d00000000000000000038014e00000000000000000000000000000000000000000038014d00000000000034383a3f044b0000000000000000363e024c0000000000000000003a014d0000000000000000343c024d00000000000000000035014e00000000000000002f34024e0000000000002b2e3139044d00000000000000000032014e00000000000000000000000000000000000000000033014d0000000000002c32353d044b00000000000000002e36024c0000000000000000272f024c000000000000252a3237044b0000000026283035373d06492126292e3135373b3e3e0a461d20272a2e2f35373c3c0a4700002126282b31333638084800002224282b2f2f3438084800001e2024252b2b3032084900001c202123292c2e300849181c1c1d2327282a30320a48171818191f2324262a2e0a4900001818191d1f202425084b000000161818191c1d20074d00000000161616181819064f000000000012121217170551000000000000000000130153)
  | 4,5 => (175,176,24,0x4a019b)
  | 5,1 => (0,63,272,0x201020000000000000000000000000000000000000000000000000000000000000303020300000000000000000000000000000000000000000000000000000000000404040304000000000000000000000000000000000000000000000000000000000505050504050000000000000000000000000000000000000000000000000000000505050505050600000000000000000000000000000000000000000000000000060606060606060706000000000000000000000000000000000000000000000000070707070707070708070000000000000000000000000000000000000000000000080808080808080808090800000000000000000000000000000000000000000000080808080808080808090a0900000000000000000000000000000000000000000000090909090909090909090a0a000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0b0b0a0b00000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0c090c00000000000000000000000000000000000000000000000b0b0b0b0b0b0b0c0c090d000000000000000000000000000000000000000000000a0a0a0a0a0a0a0c0d0d0a0d00000000000000000000000000000000000000000000000b0b0b0b0b0b0b0d0e090e00000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0e090f000000000000000000000000000000000000000000000c0c0c0c0c0c0d0d0d0f0a0f000000000000000000000000000000000000000000000d0d0d0d0d0d0d0e0e0e0a10000000000000000000000000000000000000000000000d0d0d0d0d0e0e0f0f0f0a10000000000000000000000000000000000000000000000c0c0c0e0f0f0f0f0f0f0a0f000000000000000000000000000000000000000000000d0d0d0d0f10101010100a1000000000000000000000000000000000000000000000000d0d0e0e1011111111091100000000000000000000000000000000000000000000000c0c0e0f0f111111110912000000000000000000000000000000000000000000000a0a0d0f1010121212120a1200000000000000000000000000000000000000000000000b0b0e101111121213091300000000000000000000000000000000000000000000000b0c0c0f11111111130914000000000000000000000000000000000000000000000a0c0d0d1012121212140a1400000000000000000000000000000000000000000000080b0d0e0e11121213130a1500000000000000000000000000000000000000000000090c0e0f0f11111314140a150000000000000000000000000000000000000000060a0d0f0f0f0f12141414140d14000000000000000000000000000000000000000101070b0e10101010131515150d1500000000000000000000000000000000000000020202080c0f101011111415150d1600000000000000000000000000000000000303030303090d0f0f1112121414160f1600000000000000000000000000000000000404040404040a0d0d1012121212150f1700000000000000000000000000000000000005050505050a0a0e1113131313160e1700000000000000000000000000000000000505050505050b0f121313141416160f160000000000000000000000000000000000060606060606060c101212141414140f170000000000000000000000000000000007070707070707070d10101315151515101700000000000000000000000000000000000000080808080d0d111415151515150d16000000000000000000000000000000000008080808080e1214141414141414140f1400000000000000000000000000000000000909090909090f12121515151515150f15000000000000000000000000000000000000000a0a0a0a0a0f0f1315151515150d16000000000000000000000000000000000000000a0a0a0a0a0a101313141414160d16000000000000000000000000000000000000000b0b0b0b0b0b0b1010121212150d17000000000000000000000000000000000000000b0b0b0b0b0b0b0b0f0f0f13160d1700000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a101416160f1600000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b1114140f17000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c1111150d17000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c1215150d1600000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d12121414140f1400000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d1111110f150000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c120e15000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d12121014000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111131200000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f150f00000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1510000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1610000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b160f00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a180d00000000080808080808080808080808080808080808080808080808080808081c0a0505050505050505050505050505050505050505050505050505050505050505200600000000000000000000000000000000000000000000000000000000000000002007)
  | 5,2 => (7,95,136,0x19011900000000000000000000000000171a021a00000000000000000000000018181a031b000000000000000000000016181819041c000000000000000000141417171a1c061c00000000000000000d141515151a1b071d00000000000000080812151616191c081e00000000000808090f141616171c1d0a1e00000000000909090a121515181b1d0a1f00000000000a0a0a0f131318191d1d0a1f00000000000a0a1010171a1d1e1e1e0a1e00000000000b0b0b0b151a1b1e1f1f0a1f0000000000000c0c0c12191b1d1f1f092000000000000000000d0d171b1b1e1e0721000000000000000e0e141b1c1c1c21082100000000000000000f0f191c1d1d20072200000000000000000f10161b1d1d1e072300000000000000101011191c1c1f22082300000000000000001011161a1a1f2007240000000000000000001117171e20220624000000000000001212121c20202323082300000000000000001313191e202121072400000000000000001314141e1f21220725000000000000001414151b20202223082500000000000000001515161e2021230726000000000000001515161b1f1f212308260000000000141516161c1c202222240a250000000000141414161717212121230a26000000000015151517181e212222220a2600000000000016181921222223232309250000000000191e20222323232323230a23000000000017191d1f2224242424240a2400000000000018181a20232324242409250000000000000000191d212123232307260000000000000018181e1e21212126082600000000000000001919191e1e1e250727000000000000000019191919191923072800000000000000191a1a1a1a1a2027082800000000000000001a1b1b1b1b1b2507290000000000000000001b1b1b1c22270629000000000000001c1c1c1c1d252828082800000000000000001c1c1d1d222626072900000000000000001b1b1d1d1d2323072a000000000000001b1c1c1e1e1e1e28082a00000000000000001c1d1d1e1e1f25072b000000000000001b1d1d1d1d1f2028082b0000000000191c1e1e1e1e202527290a2a000000000019191c1d1e1e1e2024260a2b0000000000181a1a1d1d1d1f1f21270a2b0000000000191b1e1e1e1e202428280a2a0000141a1a1d1e1e1f1f25252828280d28000011151a1b1b1d1d1f20202525250d290000001216191b1b1b1b1e202020200c2a00000d13171a1c1c1c1c1f212121270d2a0000000e14181b1c1c1d1d202121220c2b00000e0f14191b1b1d1d1e202022270d2b0d0f0f1515191c1c1e1e1e212226280f2a0b0e0e1010161a1a1c1d1f1f2121230f2b000000000000000000001e1f1f2226052b00000000000000001c1e1e1e212427072a0000000000001c1c1c1f1f222527270928000000000000171b1d1d1d202022220929000000000012151b1d1d1e1e2020230a29000000000000161c1c1e1e1e1e242409280000000000171a1c1f1f1f1f2424240a2600001717171d1f1f1f1f1f232323230d230000121212181c1e1e1e1e1e1e1e1e0d24000000001313191c1c1f1f1f1f1f1f0b2500000000141419191d1f1f1f1f1f200b2500000000141414141a1d1d1e1e1e200b2600000000131515151a1a1c1c1c1f200b2600000000000015151919191d1f1f21092500000000000000000014141a1d1d20062600000000000000000000151a1a1c1f0526000000000000000015151519191d20072500000000000013141414141a1e202009230000000000001012121212151b1e1e092400000000000b0f0f0f0f1313191b1c0a240000000000000a0a1010141419191d092300000000000b0b11111414141a1d1d0a2100000c0c0c11111115151a1a1c1c1c0d1e00000c0c0c0c0c0c121215151919190d1f0000000d0d0d0d0d0d1212121414160c1f0000000d0d0d0d0d0d0d0d111111110c1f000000000c0c0c0c0c0c0c0c0c0c0c0b210000000000000d0d0d0d0d0d0d0d0d0923000000000000000000000d0d0d0d0d0525000000000000000000000000000c0c0227)
  | 5,3 => (53,137,96,0x3d0148000000000000003a3c42034800000000000035393b3f044900000000333434393a4406490029313234373a3f4445094824282e303035363c41420a4926292f313436373c3d450a49002f3235373b3d4145450948323238383d42424646460a46002f3333393d3d4343430947002a3030373a3d3e3e3e094800000000353a3b3e3f3f064900000000003b3d3f3f4605490000000000003b3e3e41044a0000000000003c3c3c41044b000000000000003d4046034b00000000000000003e41024c000000000000003d4044034c0000000000003e3f4449044b0000000000003d3d3f44044c0000000000003b3b3e43044d00000000000000003f46024d00000000000000000000000000000000000000000000000000000000000000004649024d00000000000000000000000000000000000000000000000000000000000000004749024d00000000000044474a4a044b00000000000042424545044c00000000000040404343044d00000000000000414144034d00000000000000003f3f024e000000000000003a4046034e0000000000003e414647044d000000000000393f4142044e0000000000343e404247054e000000003a3e40424547064d00353a3a3e4042464648094b003435353b3b3f414143094c33333436363a404042460a4c000035353b3f3f414545084b00003b3c40404046464608493c4040414141464646460a46003c3e40414141414141094700373b3d4042424242420948000000003e4141424242064900000000003f4141414405490000000000003f3f3f44044a0000000000003c3c3c43044b00000000000000374144034b00000000000000003e43024c00000000000000394142034c0000000000003e404247044b000000000000393d3f46044c00000000000037383a42044d00000000000000003d44024d00000000000000000000000000000000000000000000000000000000000000004047024d00000000000000000000000000000000000000000000000000000000000000004247024d0000000000003d454848044b0000000000003b424646044c000000000000383b4143044d000000000000003c3c42034d0000000000000000393f024e00000000000000343a3c034e00000000000037373b45044d0000000000003232323c044e00000000002f2f2f393f054e000000002a2a343a3d45064d002a2b3134353d424446094b00292b2c31323a3c3e43094c2a2a2a2c2d35383a3e400a4c002b2d323335393b3d43094b2d303234363a3c4044440a492b2d313133393b3b41410a49002a2a2c2c2e3438383c094b000000002b2b2d313333064d0000000000002a2a2c30044f00000000000000292a2a0351000000000000000000270153)
  | 5,4 => (189,190,24,0x64019b)
  | 6,1 => (5,91,144,0x1c011c00000000000000000000000000001c1d021d000000000000000000000000001b1b1d031e00000000000000000000001c1c1c1c1e051e000000000000000000001c1c1c1d1d1d061f00000000000000001b1d1d1d1d1e1e1e081f00000000001b1c1c1d1d1e1e1e1e1e1e0b1e00000000001a1c1c1c1c1e1f1f1f1f1f0b1f0000000000181b1d1d1d1d1f202020200b20000000000000191c1d1d1e1e202020200a2100000000001a1a1c1c1e1f1f212121210b210000000000001a1a1a1d1f20202121220a220000000000001b1b1b1b1e20202020220a2300000000001c1c1c1c1c1f21212121230b2300000000000000001d1d1d202121222208240000000000000000001e1e2020222323072400000000000000001e1e1e2123232323082300000000000000001f1f1f1f222424240824000000000000000000002020202324240625000000000000000000002121212323250625000000000000000000002121212121240626000000000000000000002222222222250626000000000000000023232323232325250825000000000000000023232323232323230826000000000000000000242424242424240726000000000000000024242424242424240825000000000023232323232323232323230b23000000000024242424242424242424240b24000000000024252525252525252525250b25000000000000252525252525252525250a26000000000024262626262626262626260b26000000000000252626262626262626270a27000000000000232525252525252525270a28000000000023232326262626262626280b2800000000000000002426262626262727082900000000000000000024252525272828072900000000000000002323232628282828082800000000000000002424242427292929082900000000000000000000242525282929062a0000000000000000000025262628282a062a00000000000000000000242626262629062b0000000000000000000025272727272a062b00000000000000002326272728282a2a082a00000000000000002024262628282828082b00000000000000000024242729292929072b00000000000000002125282929292929082a000000000022222628282828282828280b28000000000022232326262929292929290b29000000000021232323232729292929290b2a0000001f1f222424242427272828282a0d2a0000001c1c20232424242424262626290d2b000000001d212323232323232323272a0c2b0000001e212124242424242424282a2a0d2a0000001a1e1e222424242424252528280d2b000000001a1f222223232325252525290c2b0000001b1f1f212121242626262629290d2a151b1b1e1e1e2225262626262628282810280015151a1a1a1f2325252525252525250f29000000000000202323262626262626260a29000000000000002426262626262626260928000000000000242525252525252525250a26000000232323232323232323232323230d23000000202020242424242424242424240d2400000000001c212424242424242424240b2500000000001d212123232323232323250b250000000000171d1d20202021212121240b26000000000017171c1c1c1e1e1e1e22250b2600000016161616161a1a1a1a1f2325250d250000001414141414141414141b2023230d260000000000151515151515151c2020240b2600000000001616161616161c1c2124240b25000000000000161616161d21212323230a2300000000000000171717171d1d20202009240000000000001717171717171c1c1c210a24000000000000001616161616161d2121092300000000000017171717171d1d2020200a210000001717171717171c1c1c1e1e1e1e0d1e0000001616161616161616161a1a1a1a0d1f0000000014141414141414141414141b0c1f00000015151515151515151515151b1b0d1e00151515151515151515151515151a1a0f1d000000141414141414141414141414140d1f000000001212121212121212121212120c2100000000000f0f0f0f0f0f0f0f0f0f0f0b23000000000000000000101010101010100725000000000000000000000000101010100427)
  | 6,2 => (49,131,104,0x454502490000000000004545464646054800004143454646464646460946003e4040424547474747470a47363f3f3f414346464747470b48003c3f40404044444646460a49383f4040414141444444490b49003c3e40414141414141480a4a00383b3d404242424242460a4b3237393e4141424242434a0b4b000000003f3f4141414448074c0000000000003f3f44454a054c0000000000004345484b4b054b0000000000000045454949044c0000000000000045464646044d000000000000000000474b024d00000000000000000000000000000000000000000000000000000000000000000000004a4c024d00000000000000000000000000000000000000000000000000000000000000000000004b4b024d00000000000000484b4b4b044b0000000000000048484848044c0000000000000047494949044d000000000000000000494a024d0000000000000000000000000000000000000000000000000000000000000000000000494b024d0000000000000000000000000000000000000000000000000000000000000000000000474a024d0000000000000048484a4a044b0000000000000046464848044c0000000000004646464646054c0000000000004747474747054b0000000047474747474747074945464646464646464646460b4600444747474747474747470a4700414545474747474747470a48003d4242454545464646460a49003e3e42424244444444490a490038383e3e3e41414141480a4a0038383838383d3d3d3d460a4b373737373737373737434a0b4b0000000038383838383f48074c000000000000393939454a054c0000000000003a41484b4b054b000000000000003b454949044c000000000000003b414646044d000000000000000000424b024d00000000000000000000000000000000000000000000000000000000000000000000004a4c024d00000000000000000000000000000000000000000000000000000000000000000000004b4b024d00000000000000484b4b4b044b0000000000000044484848044c000000000000003e444444044d0000000000000000003e4a024d0000000000000000000000000000000000000000000000000000000000000000000000494b024d0000000000000000000000000000000000000000000000000000000000000000000000474a024d0000000000000046484a4a044b0000000000000040444646044c0000000000003e3e404046054c0000000000003e3e424747054b000000003c3c434347474707493d3d3d3d434343464646460b46003c3d3d3d3d3d424242420a4700363a3c3c3c3c3c3c3c3c0a4837373a3a3d3d3d3d3d3d440b48003737373b3d3d3d3d3d3e0a49383838383b3b3c3c3c3e440b49003637383838383a3a3a3d0a4b0000343437373737373737094d0000000000003535383838054f00000000000000000036360251)
  | 6,3 => (179,180,24,0x78019b)
  | 7,1 => (53,137,96,0x470148000000000000004646480348000000000000444444470449000000004545454545480649004546464646464648480948444446464646464646460a49454547474747474747470a49004747474747474747470948464646464646464646460a460047474747474747474709470048484848484848484809480000000048484848484806490000000000494949494905490000000000004949494a044a0000000000004848484a044b0000000000000049494b034b00000000000000004a4a024c000000000000004a4b4b034c0000000000004b4b4b4b044b0000000000004a4c4c4c044c000000000000484b4c4c044d00000000000000004b4d024d00000000000000000000000000000000000000000000000000000000000000004d4d024d00000000000000000000000000000000000000000000000000000000000000004c4c024d0000000000004b4b4b4b044b0000000000004c4c4c4c044c0000000000004c4c4c4c044d000000000000004b4b4d034d0000000000000000494c024e00000000000000464a4d034e000000000000474b4d4d044d00000000000048484b4b044e0000000000484848484c054e00000000494949494c4c064d004949494949494b4b4b094b00484848484848484848094c494949494949494949490a4c00004949494949494949084b000048484848484848480849464646464646464646460a460047474747474747474709470048484848484848484809480000000048484848484806490000000000494949494905490000000000004949494a044a0000000000004848484a044b0000000000000049494b034b00000000000000004a4a024c000000000000004a4b4b034c0000000000004b4b4b4b044b0000000000004a4c4c4c044c000000000000484b4c4c044d00000000000000004b4d024d00000000000000000000000000000000000000000000000000000000000000004d4d024d00000000000000000000000000000000000000000000000000000000000000004c4c024d0000000000004b4b4b4b044b0000000000004c4c4c4c044c0000000000004c4c4c4c044d000000000000004b4b4d034d0000000000000000494c024e00000000000000464a4d034e000000000000474b4d4d044d00000000000048484b4b044e0000000000484848484c054e00000000494949494c4c064d004849494949494b4b4b094b00464848484848484848094c434646494949494949490a4c00474949494949494949094b474848484848484848480a49464646464646464646460a4900434343474747474747094b000000003f4447474747064d00000000000040444446044f0000000000000040404003510000000000000000003f0153)
  | 7,2 => (189,190,24,0x86019b)
  | 8,1 => (178,179,24,0x8f019b)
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
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 65 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 65 rfl
    (every_append 65 (every_zero (RO 1 4)) v_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 80 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 80 rfl
    (every_append 80 (every_zero (RO 1 5)) v_1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 104 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 104 rfl
    (every_append 104 (every_zero (RO 1 6)) v_1_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 131 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 131 rfl
    (every_append 131 (every_zero (RO 1 7)) v_1_7_0.out rfl)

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
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 59 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 59 rfl
    (every_append 59 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 88 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 88 rfl
    (every_append 88 (every_zero (RO 2 4)) v_2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 128 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 128 rfl
    (every_append 128 (every_zero (RO 2 5)) v_2_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 171 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 171 rfl
    (every_append 171 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 64 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 64 rfl
    (every_append 64 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 99 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 99 rfl
    (every_append 99 (every_zero (RO 3 3)) v_3_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 145 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 145 rfl
    (every_append 145 (every_zero (RO 3 4)) v_3_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 203 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 203 rfl
    (every_append 203 (every_zero (RO 3 5)) v_3_5_0.out rfl)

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
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 176 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 176 rfl
    (every_append 176 (every_zero (RO 4 4)) v_4_4_0.out rfl)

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
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 63 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 63 rfl
    (every_append 63 (every_zero (RO 5 0)) v_5_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 95 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 95 rfl
    (every_append 95 (every_zero (RO 5 1)) v_5_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 137 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 137 rfl
    (every_append 137 (every_zero (RO 5 2)) v_5_2_0.out rfl)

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
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 91 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 91 rfl
    (every_append 91 (every_zero (RO 6 0)) v_6_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 131 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 131 rfl
    (every_append 131 (every_zero (RO 6 1)) v_6_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 180 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 180 rfl
    (every_append 180 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 137 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 137 rfl
    (every_append 137 (every_zero (RO 7 0)) v_7_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 190 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 190 rfl
    (every_append 190 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

end St155

namespace N155

def cut : ℕ → ℕ
  | 1 => 130 | 2 => 170 | 3 => 202 | 4 => 175 | 5 => 189 | 6 => 179 | 7 => 189 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 2 | 2 => 25 | 3 => 44 | 4 => 74 | 5 => 100 | 6 => 120 | 7 => 134 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St155.stages r (9-r) (cut r) 155 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 2)

theorem comp1 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 2 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 2) (Nat.pow 2 25)

theorem comp2 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44)

theorem comp3 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74)

theorem comp4 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100)

theorem comp5 {A : Finset ℕ} (c : Ctx A 155 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 2 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 100 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 155 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_134_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_134_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_134_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_134_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem r_151_134 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    · exact R5 c r_151_134_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_134_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c r_151_134_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_135_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_135_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_135_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_135_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem r_151_135 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      · exact R5 c r_151_135_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c r_151_135_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_136_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_136_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_136_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_136_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_136_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem r_151_136 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  · exact R5 c r_151_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    · exact R5 c r_151_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      · exact R5 c r_151_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_136_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c r_151_136_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_137_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem r_151_137 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    · exact R5 c r_151_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      · exact R5 c r_151_137_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_137_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          · exact R5 c r_151_137_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c r_151_137_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_138_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem r_151_138 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    · exact R5 c r_151_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      · exact R5 c r_151_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        · exact R5 c r_151_138_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          · exact R5 c r_151_138_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 137 with g | g
            · exact R5 c r_151_138_c5.out (by omega) (by omega) hf hst
            ·
              exact R5 c r_151_138_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_139_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem r_151_139 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    · exact R5 c r_151_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      · exact R5 c r_151_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        · exact R5 c r_151_139_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          · exact R5 c r_151_139_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 138 with g | g
            · exact R5 c r_151_139_c5.out (by omega) (by omega) hf hst
            ·
              exact R5 c r_151_139_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_140_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem r_151_140 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    · exact R5 c r_151_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      · exact R5 c r_151_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        · exact R5 c r_151_140_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          · exact R5 c r_151_140_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 137 with g | g
            · exact R5 c r_151_140_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 138 with g | g
              · exact R5 c r_151_140_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 139 with g | g
                · exact R5 c r_151_140_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_151_140_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_141_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_151_141 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  · exact R5 c r_151_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      · exact R5 c r_151_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        · exact R5 c r_151_141_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          · exact R5 c r_151_141_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 138 with g | g
            · exact R5 c r_151_141_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 140 with g | g
              · exact R5 c r_151_141_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_151_141_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_142_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem r_151_142 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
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
                rcases Nat.lt_or_ge a 139 with g | g
                · exact R5 c r_151_142_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 140 with g | g
                  · exact R5 c r_151_142_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 141 with g | g
                    · exact R5 c r_151_142_c9.out (by omega) (by omega) hf hst
                    ·
                      exact R5 c r_151_142_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_143_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_151_143 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  · exact R5 c r_151_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    · exact R5 c r_151_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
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
              rcases Nat.lt_or_ge a 141 with g | g
              · exact R5 c r_151_143_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 142 with g | g
                · exact R5 c r_151_143_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_151_143_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_144_c12 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_151_144 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        · exact R5 c r_151_144_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          · exact R5 c r_151_144_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 136 with g | g
            · exact R5 c r_151_144_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 137 with g | g
              · exact R5 c r_151_144_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 138 with g | g
                · exact R5 c r_151_144_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 139 with g | g
                  · exact R5 c r_151_144_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 141 with g | g
                    · exact R5 c r_151_144_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 142 with g | g
                      · exact R5 c r_151_144_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 143 with g | g
                        · exact R5 c r_151_144_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_151_144_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c10 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_145_c12 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_151_145 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_145_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          · exact R5 c r_151_145_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 136 with g | g
            · exact R5 c r_151_145_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 138 with g | g
              · exact R5 c r_151_145_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 139 with g | g
                · exact R5 c r_151_145_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 140 with g | g
                  · exact R5 c r_151_145_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 142 with g | g
                    · exact R5 c r_151_145_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 143 with g | g
                      · exact R5 c r_151_145_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 144 with g | g
                        · exact R5 c r_151_145_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_151_145_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c12 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_146_c13 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_151_146 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          · exact R5 c r_151_146_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 137 with g | g
            · exact R5 c r_151_146_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 138 with g | g
              · exact R5 c r_151_146_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 139 with g | g
                · exact R5 c r_151_146_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 140 with g | g
                  · exact R5 c r_151_146_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 141 with g | g
                    · exact R5 c r_151_146_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 142 with g | g
                      · exact R5 c r_151_146_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 144 with g | g
                        · exact R5 c r_151_146_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 145 with g | g
                          · exact R5 c r_151_146_c12.out (by omega) (by omega) hf hst
                          ·
                            exact R5 c r_151_146_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c1 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c10 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c11 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c12 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c13 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c14 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c15 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c16 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c17 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c18 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_147_c19 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem r_151_147 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with g | g
  · exact R5 c r_151_147_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_151_147_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      · exact R5 c r_151_147_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        · exact R5 c r_151_147_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_151_147_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_151_147_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 133 with g | g
              · exact R5 c r_151_147_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 134 with g | g
                · exact R5 c r_151_147_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 135 with g | g
                  · exact R5 c r_151_147_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 136 with g | g
                    · exact R5 c r_151_147_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 137 with g | g
                      · exact R5 c r_151_147_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 138 with g | g
                        · exact R5 c r_151_147_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 139 with g | g
                          · exact R5 c r_151_147_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 140 with g | g
                            · exact R5 c r_151_147_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 141 with g | g
                              · exact R5 c r_151_147_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 142 with g | g
                                · exact R5 c r_151_147_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 143 with g | g
                                  · exact R5 c r_151_147_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 145 with g | g
                                    · exact R5 c r_151_147_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 146 with g | g
                                      · exact R5 c r_151_147_c18.out (by omega) (by omega) hf hst
                                      ·
                                        exact R5 c r_151_147_c19.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c9 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c10 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c12 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c13 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_148_c14 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem r_151_148 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_148_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_148_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_148_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_148_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          · exact R5 c r_151_148_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 137 with g | g
            · exact R5 c r_151_148_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 139 with g | g
              · exact R5 c r_151_148_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 140 with g | g
                · exact R5 c r_151_148_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 141 with g | g
                  · exact R5 c r_151_148_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 142 with g | g
                    · exact R5 c r_151_148_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 143 with g | g
                      · exact R5 c r_151_148_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 145 with g | g
                        · exact R5 c r_151_148_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 146 with g | g
                          · exact R5 c r_151_148_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 147 with g | g
                            · exact R5 c r_151_148_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_151_148_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c6 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c9 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c10 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c11 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_149_c12 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem r_151_149 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  · exact R5 c r_151_149_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    · exact R5 c r_151_149_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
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
              rcases Nat.lt_or_ge a 142 with g | g
              · exact R5 c r_151_149_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 143 with g | g
                · exact R5 c r_151_149_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 144 with g | g
                  · exact R5 c r_151_149_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 146 with g | g
                    · exact R5 c r_151_149_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 147 with g | g
                      · exact R5 c r_151_149_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 148 with g | g
                        · exact R5 c r_151_149_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_151_149_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c0 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c9 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c10 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c12 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c13 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c14 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c15 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_151_150_c16 : Holds (levelK K5 (Nat.pow 2 149) (Nat.pow 2 150) (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

theorem r_151_150 {A : Finset ℕ} (c : Ctx A 155 cb) : ¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 151)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 120 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  · exact R5 c r_151_150_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    · exact R5 c r_151_150_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      · exact R5 c r_151_150_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        · exact R5 c r_151_150_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          · exact R5 c r_151_150_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 138 with g | g
            · exact R5 c r_151_150_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 139 with g | g
              · exact R5 c r_151_150_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 140 with g | g
                · exact R5 c r_151_150_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 141 with g | g
                  · exact R5 c r_151_150_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 142 with g | g
                    · exact R5 c r_151_150_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 143 with g | g
                      · exact R5 c r_151_150_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 144 with g | g
                        · exact R5 c r_151_150_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 145 with g | g
                          · exact R5 c r_151_150_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 146 with g | g
                            · exact R5 c r_151_150_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 148 with g | g
                              · exact R5 c r_151_150_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 149 with g | g
                                · exact R5 c r_151_150_c15.out (by omega) (by omega) hf hst
                                ·
                                  exact R5 c r_151_150_c16.out (by omega) (by omega) hf hst

theorem slice_151 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 151)
    (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 155 (insert 151 C), ∃ T ⊆ insert 155 (insert 151 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨a,c,haC,_,h7a,hf,hst⟩ := slice_core (by decide) cut_le St155.verified cert 128 143 sb_ok
    151 C (by decide) hC hsub (by decide) h7 hno
  have hlt : a < 151 := (Finset.mem_Ico.mp (hsub haC)).2
  have h7a : 134 ≤ a := h7a
  rcases Nat.lt_or_ge a 135 with g | g
  · obtain rfl : a = 134 := by omega
    exact r_151_134 c hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    · obtain rfl : a = 135 := by omega
      exact r_151_135 c hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      · obtain rfl : a = 136 := by omega
        exact r_151_136 c hst
      ·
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

end N155

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  obtain rfl : a = 155 := by omega
  obtain rfl : b = 151 := by omega
  exact OMA.SumDistinct9.N155.slice_151 C hC hsub hx
