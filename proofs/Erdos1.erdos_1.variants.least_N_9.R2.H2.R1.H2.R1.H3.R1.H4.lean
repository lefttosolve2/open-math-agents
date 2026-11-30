import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1

/-! If a positive nine-element set has largest element 159 and second-largest
element 156, 157 or 158, it has two distinct subsets of equal sum.

The rank and envelope lemmas originate in the merged Erdos1 least_N_9.R1.H2.R1
reduction. The free-mask search primitives are taken from the merged max-159
proof by alanglinais7, blob 57726ff7fb6f21b663d37353775ff85bf633faa2.
The fixed-pair bounds below use four translates of the subset sums of the
seven-element tail. Each fourth-entry interval is checked by the kernel.
-/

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

end OMA.SumDistinct9

namespace OMA.SumDistinct9.N159

open Finset

abbrev HasCollision (A : Finset ℕ) : Prop :=
  ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

abbrev PairCase (b : ℕ) : Prop :=
  ∀ C : Finset ℕ, C.card = 7 → C ⊆ Ico 1 b → HasCollision (insert 159 (insert b C))

abbrev PairMask (b : ℕ) : ℕ := fcommon (fcommon F0 (2^159)) (2^b)

abbrev PairRejection (b : ℕ) (bd : ℕ → ℕ) : Prop :=
  ∀ A : Finset ℕ, Ctx A 159 bd → ¬ St A 7 b (PairMask b)

abbrev PairContext (b : ℕ) (bd : ℕ → ℕ) : Prop :=
  ∀ C : Finset ℕ, C.card = 7 → C ⊆ Ico 1 b →
    let A := insert 159 (insert b C)
    Erdos1.IsSumDistinctSet A 159 → A.card = 9 → Ctx A 159 bd

theorem pairCase_of_rejection {b : ℕ} (hb0 : 1 ≤ b) (hb159 : b < 159)
    {bd : ℕ → ℕ} (ctx : PairContext b bd) (reject : PairRejection b bd) : PairCase b := by
  intro C hC hsub
  let A := insert 159 (insert b C)
  have hlo (x : ℕ) (hx : x ∈ C) := (mem_Ico.mp (hsub hx)).1
  have hhi (x : ℕ) (hx : x ∈ C) := (mem_Ico.mp (hsub hx)).2
  have hbC : b ∉ C := fun h => (lt_irrefl b) (hhi b h)
  have htC : 159 ∉ insert b C := by
    intro h
    rcases mem_insert.mp h with h | h
    · omega
    · have := hhi 159 h
      omega
  have hcA : A.card = 9 := by
    change (insert 159 (insert b C)).card = 9
    rw [card_insert_of_notMem htC, card_insert_of_notMem hbC, hC]
  have hCA : C ⊆ A := (subset_insert _ _).trans (subset_insert _ _)
  have hPA : insert b ({159} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),
      singleton_subset_iff.mpr (mem_insert_self _ _)⟩
  change HasCollision A
  by_contra hn
  have hd : Erdos1.IsSumDistinctSet A 159 := by
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · decide
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_Icc.mpr ⟨hb0, hb159.le⟩
      · exact mem_Icc.mpr ⟨hlo x hx, (hhi x hx).le.trans hb159.le⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ eq
      apply Subtype.ext
      by_contra hne
      exact hn ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, eq⟩
  apply reject A (ctx C hC hsub hd hcA)
  refine ⟨C, insert b {159}, hC, hCA, hPA, ?_, ?_, hhi⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hp
    · exact hbC hx
    · have he := mem_singleton.mp hp
      have := hhi x hx
      omega
  · exact free_insert (free_insert free_empty (notMem_empty _))
      (fun h => hb159.ne (mem_singleton.mp h))

theorem registered_of_pair_cases (h156 : PairCase 156) (h157 : PairCase 157)
    (h158 : PairCase 158) :
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H4 := by
  intro A hA h159 hlarge hc _ _ _
  obtain ⟨y, hy, hy156⟩ := hlarge
  let U := A.erase 159
  have hne : U.Nonempty := ⟨y, hy⟩
  let b := U.max' hne
  have hbu : b ∈ U := max'_mem _ _
  have hb156 : 156 ≤ b := hy156.trans (le_max' U y hy)
  have hb159 : b < 159 := lt_of_le_of_ne
    (mem_Icc.mp (hA (mem_of_mem_erase hbu))).2 (mem_erase.mp hbu).1
  let C := U.erase b
  have hcard : C.card = 7 := by
    change (U.erase b).card = 7
    rw [card_erase_of_mem hbu]
    change (A.erase 159).card - 1 = 7
    rw [card_erase_of_mem h159, hc]
  have hsub : C ⊆ Ico 1 b := by
    intro x hx
    obtain ⟨hne', hU⟩ := mem_erase.mp hx
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hA (mem_of_mem_erase hU))).1,
      lt_of_le_of_ne (le_max' U x hU) hne'⟩
  have hcase : PairCase b := by
    rcases (show b = 156 ∨ b = 157 ∨ b = 158 by omega) with h | h | h
    · exact h ▸ h156
    · exact h ▸ h157
    · exact h ▸ h158
  have h := hcase C hcard hsub
  simpa only [C, insert_erase hbu, U, insert_erase h159] using h

theorem registered_of_rejections (bd : ℕ → ℕ → ℕ)
    (ctx : ∀ b, 156 ≤ b → b < 159 → PairContext b (bd b))
    (r156 : PairRejection 156 (bd 156)) (r157 : PairRejection 157 (bd 157))
    (r158 : PairRejection 158 (bd 158)) :
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H4 :=
  registered_of_pair_cases
    (pairCase_of_rejection (by decide) (by decide) (ctx 156 (by decide) (by decide)) r156)
    (pairCase_of_rejection (by decide) (by decide) (ctx 157 (by decide) (by decide)) r157)
    (pairCase_of_rejection (by decide) (by decide) (ctx 158 (by decide) (by decide)) r158)

end OMA.SumDistinct9.N159

namespace OMA.SumDistinct9

open Finset

abbrev WindowLower (C : Finset ℕ) (w : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ (t : ℤ) (d : ℕ), rank C (t + 159) ≤ rank C t + d →
    f (rank C t) d + rank C t ≤ rank C (t+w)

def UpperCount (i j k l q : ℕ) : ℕ :=
  min (128-i) (159-((q-j)+(i-k)+(j-l)))

def RankTuple (gap cut i j k l q : ℕ) : Prop :=
  i ≤ 128 ∧ j ≤ i ∧ k ≤ j ∧ l ≤ k ∧ i+j+k+l = cut ∧
  i ≤ q ∧ q ≤ 128 ∧ q-i+(j-k) ≤ gap ∧
  expand 7 k ≤ i ∧ expand 7 l ≤ j ∧ expand 7 j ≤ q ∧
  expand 7 i ≤ i+UpperCount i j k l q ∧ q ≤ i+UpperCount i j k l q ∧
    q-j+(i-k)+(j-l) ≤ 159
deriving Decidable

abbrev TupleFloor (gap cut wanted : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j k l q, RankTuple gap cut i j k l q →
    wanted ≤ f i (UpperCount i j k l q) + f j (q-j) + f k (i-k) + f l (j-l)

theorem fixedPairFloor {b cut wanted w : ℕ} {C : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hb : b < 159) (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert b C)) 159) (hcut : cut ≤ 512)
    (hf : WindowLower C w f) (hfloor : TupleFloor (159-b) cut wanted f) : wanted ≤ w := by
  let A := insert 159 (insert b C)
  have hbC : b ∉ C := fun h => (lt_irrefl b) (mem_Ico.mp (hsub h)).2
  have htC : 159 ∉ insert b C := by
    intro h
    rcases mem_insert.mp h with he | hx
    · omega
    · have := (mem_Ico.mp (hsub hx)).2
      omega
  have hcA : A.card = 9 := by
    change (insert 159 (insert b C)).card = 9
    rw [card_insert_of_notMem htC, card_insert_of_notMem hbC, hc]
  have hrA (s : ℤ) : rank A s = rank C s + rank C (s-b) + rank C (s-159) + rank C (s-159-b) := by
    change rank (insert 159 (insert b C)) s = _
    rw [rank_insert htC, rank_insert hbC, rank_insert hbC]
    norm_num only [Nat.cast_ofNat]
    omega
  have grow (s : ℤ) : expand 7 (rank C s) ≤ rank C (s+159) := by
    have h := growth C 159 (fun x hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (by omega : C.card ≤ 8) s
    simpa only [hc, Nat.cast_ofNat] using h
  have bounded (s : ℤ) : rank C s ≤ 128 := by
    have h := rank_le C s
    rw [hc] at h
    exact h
  obtain ⟨t, ht⟩ := exists_rank hA (m := cut) (by change cut ≤ 2 ^ A.card; rw [hcA]; exact hcut)
  change rank A t = cut at ht
  let i := rank C t
  let j := rank C (t-b)
  let k := rank C (t-159)
  let l := rank C (t-159-b)
  let q := rank C (t+159-b)
  let p := rank C (t+159)
  have ji : j ≤ i := rank_mono C (by omega)
  have kj : k ≤ j := rank_mono C (by omega)
  have lk : l ≤ k := rank_mono C (by omega)
  have iq : i ≤ q := rank_mono C (by omega)
  have qp : q ≤ p := rank_mono C (by omega)
  have gI : expand 7 i ≤ p := grow _
  have gJ : expand 7 j ≤ q := by simpa only [j,q,sub_add_eq_add_sub] using grow (t-b)
  have gK : expand 7 k ≤ i := by simpa [k,i] using grow (t-159)
  have gL : expand 7 l ≤ j := by
    have h := grow (t-159-b)
    rwa [show t-159-b+159 = t-b by ring] at h
  have hsum : i+j+k+l = cut := (hrA t).symm.trans ht
  have hwN := window hA t 159
  change rank A (t+159) ≤ rank A t+159 at hwN
  rw [hrA, show t+159-159 = t by ring, ht] at hwN
  change p + q + i + j ≤ cut + 159 at hwN
  have hgapCast : ((159-b : ℕ) : ℤ) = 159-(b:ℤ) := by omega
  have hg := window hA t (159-b)
  change rank A (t+((159-b:ℕ):ℤ)) ≤ rank A t+(159-b) at hg
  rw [hrA, ht, hgapCast, show t+(159-(b:ℤ)) = t+159-b by ring,
    show t+159-b-159 = t-b by ring] at hg
  have hmonoJ : j ≤ rank C (t+159-b-b) := rank_mono C (by omega)
  have hmonoL : l ≤ rank C (t-b-b) := rank_mono C (by omega)
  change q+rank C (t+159-b-b)+j+rank C (t-b-b) ≤ cut+(159-b) at hg
  have hd : q-i+(j-k) ≤ 159-b := by omega
  have htop : p ≤ i+UpperCount i j k l q := by
    have hp : p ≤ 128 := bounded _
    dsimp [UpperCount]
    omega
  have tuples : RankTuple (159-b) cut i j k l q :=
    ⟨bounded _,ji,kj,lk,hsum,iq,bounded _,hd,gK,gL,gJ,gI.trans htop,qp.trans htop,by omega⟩
  have hcert := hfloor i j k l q tuples
  have fI := hf t (UpperCount i j k l q) htop
  have fJ := hf (t-b) (q-j) (by rw [sub_add_eq_add_sub]; change q ≤ j+(q-j); omega)
  have fK := hf (t-159) (i-k) (by rw [sub_add_cancel]; change i ≤ k+(i-k); omega)
  have fL := hf (t-159-b) (j-l) (by
    rw [show t-159-b+159 = t-b by ring]
    change j ≤ l+(j-l)
    omega)
  have hw := window hA t w
  change rank A (t+w) ≤ rank A t+w at hw
  rw [hrA, ht, show t+w-159-b = t-159-b+w by ring,
    show t+w-b = t-b+w by ring, show t+w-159 = t-159+w by ring] at hw
  change f i _ + i ≤ _ at fI
  change f j _ + j ≤ _ at fJ
  change f k _ + k ≤ _ at fK
  change f l _ + l ≤ _ at fL
  omega

end OMA.SumDistinct9

namespace OMA.SumDistinct9

def between (lo hi : ℕ) (p : ℕ → Bool) : Bool := every (fun n => p (lo+n)) (hi-lo)

theorem between_spec {lo hi a : ℕ} {p : ℕ → Bool} (h : between lo hi p = true)
    (hl : lo ≤ a) (hu : a < hi) : p a = true := by
  have h' := every_spec (p := fun n => p (lo+n)) (show every _ (hi-lo) = true from h)
    (i := a-lo) (by omega)
  have e : lo+(a-lo) = a := by omega
  simpa only [e] using h'

def checkTuple (gap cut wanted : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  between ((cut+3)/4) (min 128 cut+1) fun i =>
    between ((cut-i+2)/3) (min i ((cut-i+gap)/2)+1) fun j =>
      every (fun e => every (fun u =>
    let k := j-e
    let l := cut-(i+j+k)
    let q := i+u
    if RankTuple gap cut i j k l q then
      decide (wanted ≤ f i (UpperCount i j k l q) + f j (q-j) + f k (i-k) + f l (j-l))
    else true) (gap+1)) (gap+1)

theorem checkTuple_sound {gap cut wanted : ℕ} {f : ℕ → ℕ → ℕ} (h : checkTuple gap cut wanted f = true) :
    TupleFloor gap cut wanted f := by
  intro i j k l q admissible
  have domain := admissible
  obtain ⟨hi, hj, hk, hl, hm, hq, _, hdiff, _⟩ := domain
  have u : q-i < gap+1 := by omega
  have e : j-k < gap+1 := by omega
  have h1 := between_spec (p := _) (show between ((cut+3)/4) (min 128 cut+1) _ = true from h)
    (a := i) (by omega) (by omega)
  have h2 := between_spec (p := _) (show between ((cut-i+2)/3) (min i ((cut-i+gap)/2)+1) _ = true from h1)
    (a := j) (by omega) (by omega)
  have h3 := every_spec (p := _) (show every _ (gap+1) = true from h2) e
  have h4 := every_spec (p := _) (show every _ (gap+1) = true from h3) u
  have eqk : j-(j-k) = k := by omega
  have eqL : cut-(i+j+k) = l := by omega
  have eqQ : i+(q-i) = q := by omega
  simpa only [eqk, eqL, eqQ, admissible, if_true, decide_eq_true_eq] using h4

theorem TupleFloor.down {g g' cut w : ℕ} {f : ℕ → ℕ → ℕ} (h : TupleFloor g cut w f) (hg : g' ≤ g) :
    TupleFloor g' cut w f := by
  intro i j k l q H
  obtain ⟨hi, hj, hk, hl, hm, hq, hq', hgap, hks⟩ := H
  exact h i j k l q ⟨hi, hj, hk, hl, hm, hq, hq', hgap.trans hg, hks⟩

end OMA.SumDistinct9

namespace OMA.SumDistinct9

open Finset

def levelSeven (m _ : ℕ) : ℕ := expand 7 m - m

theorem levelSeven_sound {C : Finset ℕ} {w : ℕ} (hc : C.card = 7) (hw : ∀ x ∈ C, x ≤ w) :
    WindowLower C w levelSeven := by
  intro s _ _
  have g := growth C w hw (by omega) s
  rw [hc] at g
  have mono := rank_mono C (show s ≤ s+w by omega)
  dsimp [levelSeven]
  omega

def levelSix (m d : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let z := expand 6 i - i
    let t := expand 6 j - j
    if z + max (i-j) t ≤ d then z+t else 512) (m-64) (m/2+1-(m-64))

theorem levelSix_sound {C B : Finset ℕ} {w : ℕ}
    (hc : C.card = 7) (hb : B.card = 6) (hB : B ⊆ C)
    (h159 : ∀ x ∈ C, x ≤ 159) (hw : ∀ x ∈ B, x ≤ w) : WindowLower C w levelSix := by
  have hd : (C \ B).card = 1 := by rw [card_sdiff_of_subset hB, hc, hb]
  obtain ⟨a, ha⟩ := card_eq_one.mp hd
  have haz : a ∈ C \ B := by rw [ha]; exact mem_singleton_self _
  have haC := (mem_sdiff.mp haz).1
  have hab := (mem_sdiff.mp haz).2
  have hBC : C = insert a B := by
    have h := sdiff_union_of_subset hB
    rw [ha, singleton_union] at h
    exact h.symm
  intro s d hd
  have hin (t : ℤ) : rank C t = rank B t + rank B (t-a) := by rw [hBC, rank_insert hab]
  let i := rank B s
  let j := rank B (s-a)
  have ji : j ≤ i := rank_mono B (by omega)
  have imax : i ≤ 64 := by have h := rank_le B s; rw [hb] at h; exact h
  have ga (t : ℤ) : expand 6 (rank B t) ≤ rank B (t+159) := by
    have h := growth B 159 (fun x hx => h159 x (hB hx)) (by omega) t
    simpa only [hb, Nat.cast_ofNat] using h
  have oma (t : ℤ) : expand 6 (rank B t) ≤ rank B (t+w) := by
    have h := growth B w hw (by omega) t
    simpa only [hb] using h
  have shortI : i ≤ rank B (s+w) := rank_mono B (by omega)
  have shortJ : j ≤ rank B (s-a+w) := rank_mono B (by omega)
  have longI : i ≤ rank B (s+159) := rank_mono B (by omega)
  have longJ : j ≤ rank B (s-a+159) := rank_mono B (by omega)
  have cross : i ≤ rank B (s-a+159) := rank_mono B (by have := h159 a haC; omega)
  have gI : expand 6 i ≤ rank B (s+159) := ga _
  have gJ : expand 6 j ≤ rank B (s-a+159) := ga _
  rw [hin, hin s, show s+159-a = s-a+159 by ring] at hd
  change rank B (s+159) + rank B (s-a+159) ≤ i+j+d at hd
  have admissible : expand 6 i-i + max (i-j) (expand 6 j-j) ≤ d := by omega
  have hvalue : levelSix (i+j) d ≤ expand 6 i-i+(expand 6 j-j) := by
    unfold levelSix
    have h := minFrom_le (fun j' =>
      let i' := i+j-j'
      let z := expand 6 i'-i'
      let t := expand 6 j'-j'
      if z+max (i'-j') t ≤ d then z+t else 512)
      (i+j-64) ((i+j)/2+1-(i+j-64)) j (by omega) (by omega)
    simpa only [Nat.add_sub_cancel,admissible,if_true] using h
  have fI : expand 6 i ≤ rank B (s+w) := oma _
  have fJ : expand 6 j ≤ rank B (s-a+w) := oma _
  rw [hin s, hin (s+w), show s+w-a = s-a+w by ring]
  change levelSix (i+j) d + (i+j) ≤ _
  omega

end OMA.SumDistinct9

namespace OMA.SumDistinct9

open Finset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def sevenCutFact : Holds (checkTuple 3 191 131 levelSeven = true) := ⟨by decide +kernel⟩

theorem sevenCut : checkTuple 3 191 131 levelSeven = true := sevenCutFact.out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def sixCutFact : Holds (checkTuple 3 180 118 levelSix = true) := ⟨by decide +kernel⟩

theorem sixCut : checkTuple 3 180 118 levelSix = true := sixCutFact.out

theorem tailSix {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 159)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert b C)) 159) (hB : B ⊆ C)
    (h6 : B.card = 6) (h : B.Nonempty) : 118 ≤ B.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 180 ≤ 512)
    (levelSix_sound hc h6 hB (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (fun x hx => le_max' B x hx)) ((checkTuple_sound sixCut).down (by omega))

theorem tailSeven {b : ℕ} {C : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 159)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert b C)) 159) (h : C.Nonempty) :
    131 ≤ C.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 191 ≤ 512)
    (levelSeven_sound hc (fun x hx => le_max' C x hx)) ((checkTuple_sound sevenCut).down (by omega))

end OMA.SumDistinct9

namespace OMA.SumDistinct9

open Finset

theorem certifiedTailWindow {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {r : ℕ} {C B : Finset ℕ} {w : ℕ}
    (hv : verifiedLayers st r = true) (hc : C.card = 7) (hr : B.card = r) (hB : B ⊆ C)
    (hCmax : ∀ x ∈ C, x ≤ 159) (hmax : ∀ x ∈ B, x ≤ w) (hw : w ≤ 159) :
    WindowLower C w (certified st r (7-r)) := by
  intro s d hd
  let P := C \ B
  have hU : P ∪ B = C := sdiff_union_of_subset hB
  have hp : P.card = 7-r := by
    change (C \ B).card = _
    rw [card_sdiff_of_subset hB,hc,hr]
  have hb := card_le_card hB
  have e := envelope_sound P B disjoint_sdiff_self_left r w 159 hr (by omega) hmax hw
    (fun x hx => hCmax x (mem_sdiff.mp hx).1) (by rw [hU, hc]; decide) s d (by rwa [hU])
  rw [hU,hp] at e
  exact (Nat.add_le_add_right (certified_le st r (7-r) _ _ (by omega) hv) _).trans e

end OMA.SumDistinct9

/- Verified sparse tables for one fixed-pair rank. -/

namespace OMA.SumDistinct9

open Finset

def data2 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 5 => (7,87,72,0xc011f00000000070a0b031f000407070a0d0d061e00010104050706062100000000000002012600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010012a00000000000310022b000000020a0a0e042b010508080b0b0b072a00030306060603062c00000003040404042e00000000000102023000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005011c00000005050804041a00000000030303031c00000000000001011f)
  | 4 => (1,58,96,0x102020600000000000000000004010700000000000000010105030800000000000000010205030900000000000000000203020a00000000000000000407020a00000000000001010405040b00000000000000020205030c00000000000000010205030d00000000000000020406030d00000000000000000204020e00000000000000000202020f00000000000000000202020f0000000000000000000000000000000000000001010403100000000000000204060c040f0000000000000103070a04100000000000000004070803110000000000010104050705120000000000020203050605120000000000000002030503130000000000000001020403140000000000000002020703140000000000000000020502150000000000000002030903150000000000000407080a04140000000001010405070b06150000000000020205050905160000000002030303070806160000000000030203040805170000010101000103040808170002000000000306060809160000000000000003040603170000000000000003060603170000000000000404060604160000000003040407070b06140000000000020203050705150000000000000000030602160000000000000003040a0316000000000000000003050217000000000000000303060317000000000000030404040416000000000000000102030317000000000000000000030117000000000000000003040216000000000000040406080414000000000000000305080315000000000000000304070315000000000000020505080414000000000303030606080612010101030303030606080a0f00010001010101030304091000000000000001010202041000000000000000000002010f00000000000000010101030d00000000000000000202020a000000000000000202020306)
  | 3 => (1,32,136,0x10102010000000000000000000000000001020202000000000000000000000000000002010300000000000000000000000000000000000000000000000000000000000001010205000000000000000000000000010205030500000000000000000000000000020302060000000000000000000000000000040107000000000000000000000001010104040800000000000000000001020202020606080000000000000000000202020203050609000000000000000000000000000304020a000000000000000000010101010305060a000000000000000000000002020203040b000000000000000000000102020202050b000000000000000000000000000407020a000000000000000000000101010407050b000000000000000000000000020205030c000000000000000000000002030303040c000000000000000000000000030303030d000000000000000000010101010204060d000000000000000002020202020506070c000000000000000000000000020306030d000000000000000000000000030306030d000000000000000001010101040406070c000000000000020202020203040407090a000000000000020200000001020203090b000000000000000000000000000003010b0000010101000000000000000101010d0a0200000000000000000001010102020f080000000000000000000002020202020505)
  | 2 => (1,16,136,0x10101010401000000000000000000000101020202050200000000000000000000000202020204030000000000000000000000000000000000000000000000000000000001010104040400000000000000000000010202020205050000000000000000000002020202030506000000000000000000000000000304020600000000000000000000010101010405070000000000000000010202020202040707000000000000020202020202020205090600000000000000000000000000000301070000010101010101010101010101010d070202020202020202020202020202020f060000000100000002020202020202020c04)
  | 1 => (1,8,136,0x101010104010000000000000000000102020202020602000000000000000002020202020202070300000000000000000000000000000301030000010101010101010101010101010d040202020202020202020202020202020f040000000101010102020202020202020c03)
  | _ => (0,0,0,0)


abbrev tables2 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data2
abbrev floor2 := certified tables2 2 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows2Fact : Holds (verifiedLayers tables2 2 = true) := ⟨by decide +kernel⟩

theorem validRows2 : verifiedLayers tables2 2 = true := validRows2Fact.out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut2Fact : Holds (checkTuple 3 165 16 floor2 = true) := ⟨by decide +kernel⟩

theorem validCut2 : checkTuple 3 165 16 floor2 = true := validCut2Fact.out

theorem tailBound2 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 159)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert b C)) 159) (hB : B ⊆ C)
    (hr : B.card = 2) (h : B.Nonempty) : 16 ≤ B.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 165 ≤ 512)
    (certifiedTailWindow validRows2 hc hr hB
      (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (fun x hx => le_max' B x hx) ((mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le.trans hb.le))
    ((checkTuple_sound validCut2).down (by omega))

end OMA.SumDistinct9

/- Verified sparse tables for one fixed-pair rank. -/

namespace OMA.SumDistinct9

open Finset

def data3 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 4 => (10,102,88,0xf0116000000000000090f120316000004070a0e0f12150715000305060a0b0e0f100816000000030506060003061a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0127000000000000000a0c022800000000000a0c0d19042800000000000c0d131704290000000d0d11111314062900030d0e0e1215191c0828030c090e0e0e140f0e09290106090d0d0d130e0a092a00040a0a0a0a0e0a07082b00000000050506060b052f0000000000000000010133000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f01240000000000000b0f10032300000000000a0a0c0c0423000000000007070707042500000000000006060603270000000000000303030328000000000000000004012b000000000000000004012c)
  | 3 => (1,64,152,0x101010000000000000000000000000000000102020200000000000000000000000000000203030303000000000000000000000000000002030303040000000000000000000000000000010304030500000000000000000000000000000003040206000000000000000000000000000002030603060000000000000000000000000000000006010700000000000000000000000000000001050208000000000000000000000000000000020402090000000000000000000000000000010203030a0000000000000000000000000000020406030a0000000000000000000000000001030506040b0000000000000000000000000000030506030c0000000000000000000000000000030506030d000000000000000000000000000003050a030d0000000000000000000000000000030509030e0000000000000000000000000000020407030f000000000000000000000000010305070b050f000000000000000000000000020304060905100000000000000000000000010305070a0e0610000000000000000000020405060a0b0e0f080f00000000000000000003050606090b0b0c081000000000000000000000020306060a0a0d0711000000000000000000000105070707070d07120000000000000000000102050707080c0f0812000000000000000000020303050607090d0813000000000000000000020303030307070a0814000000000000000103040001030405080c0a14000000000000000204000002020404040a0a15000000000000030000000000030303090c0b150000000000000000000000000006070a0d04140000000000000000000000000101070a0c051500000000000000000000000000000506080316000000000000000000000000000003090a031600000000000000000000000000000405050317000000000000000000000000000000070902170000000000000000000000000003060c0c04160000000000000000000000000000070a0a03170000000000000000000000000002050a0c04170000000000000000000000000508090c0d05160000000000000000000004090b0b0d0e120714000000000000000000000205090c0c0e1007150000000000000000000000000509090d0d0516000000000000000000000004080a0a0a0a06160000000000000000000000000508090a0b0517000000000000000000000002060609090c0617000000000000000000010306060a0a0c0d08160000000000000000000000040607070b0c06170000000000000000000105050707070b0c08170000000000000000020206060608080b0c09160000000000010303030305060608080c0d0c1400000000000404040404040404040707090c1500000004040404040404040404040404040e1503030301010101030303030303030404051114000000000000000000000004040405050806120000000101010101010104040506070a0b0e0f00000001010101010101020202050506070e1000000000000001010102020203030306060b1000000000000000020202030303030303030a0f00000000000000030303040404040404040a0d00000000000004040404040404040404040b0a00000001010101010101030303030101010e08)
  | 2 => (1,32,232,0x10102010000000000000000000000000000000000000000000000000202020302000000000000000000000000000000000000000000000003030303040300000000000000000000000000000000000000000000030203030305040000000000000000000000000000000000000000000103040404040605000000000000000000000000000000000000000204040404040405080500000000000000000000000000000000000003030303030303030609060000000000000000000000000000000000000000000000000000060107000000000000000000000000000000000000000000000101010105050800000000000000000000000000000000000000000101010102020807080000000000000000000000000000000000000000000001010203050509000000000000000000000000000000000000000000000002020404040a000000000000000000000000000000000000000000010103040508060a000000000000000000000000000000000000000000000203040506050b000000000000000000000000000000000000000000000305060609050b000000000000000000000000000000000000000000030406060a0a060a000000000000000000000000000000000000000000010507070707060b000000000000000000000000000000000000000000020205070708060c000000000000000000000000000000000000000102030306060809080c000000000000000000000000000000000000000202030303030708080d0000000000000000000000000000000000010404040404040407080a0d0000000000000000000000000000040404040404040404040408090d0c0000000000000000000000000303030303030303030303030305080f0d000000000000000000000000000000000000000000000000040406030d0000000000000000000000000000000101010101010101010405070c0c000000000000000000000001010102020101010102020205060709100a000000000000000000000001020100000101010202020303030606100b000000000000000000000202000000000002020203030303030303110b000000000000000103010000000001010103030304040404040404140a00000000020200000000000000020202040404040404040404040417080300000000000000000000030303030303030303030303030303031b05)
  | 1 => (1,16,232,0x1010101040100000000000000000000000000000000000000000001010202020206020000000000000000000000000000000000000000000102030303030603000000000000000000000000000000000000000000020303030303060400000000000000000000000000000000000001010404040404040409040000000000000000000000000000000000040404040404040404050a050000000000000000000000000000030303030303030303030303050d0600000000000000000000000000000000000000000000000000040602060000000000000000000000000000000000010101010101010101050a070000000000000000000000000000010101020202020202020202050d0700000000000000000000000102020202020202020202030303060610060000000000000000000002020202020202020202030303030303031107000000000000000103030303030303030303030304040404040404140700000000020202020202020202020202040404040404040404040417060303030303030303030303030303030303030303030303030303031b04)
  | _ => (0,0,0,0)


abbrev tables3 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data3
abbrev floor3 := certified tables3 3 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows3Fact : Holds (verifiedLayers tables3 3 = true) := ⟨by decide +kernel⟩

theorem validRows3 : verifiedLayers tables3 3 = true := validRows3Fact.out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut3Fact : Holds (checkTuple 3 216 35 floor3 = true) := ⟨by decide +kernel⟩

theorem validCut3 : checkTuple 3 216 35 floor3 = true := validCut3Fact.out

theorem tailBound3 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 159)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert b C)) 159) (hB : B ⊆ C)
    (hr : B.card = 3) (h : B.Nonempty) : 35 ≤ B.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 216 ≤ 512)
    (certifiedTailWindow validRows3 hc hr hB
      (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (fun x hx => le_max' B x hx) ((mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le.trans hb.le))
    ((checkTuple_sound validCut3).down (by omega))


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut3GapOneFact : Holds (checkTuple 1 216 36 floor3 = true) := ⟨by decide +kernel⟩

theorem validCut3GapOne : checkTuple 1 216 36 floor3 = true := validCut3GapOneFact.out

theorem tailBound3GapOne {C B : Finset ℕ} (hc : C.card = 7) (hsub : C ⊆ Ico 1 158)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert 158 C)) 159) (hB : B ⊆ C)
    (hr : B.card = 3) (h : B.Nonempty) : 36 ≤ B.max' h :=
  fixedPairFloor (by decide : 158 < 159) hc hsub hA (by decide : 216 ≤ 512)
    (certifiedTailWindow validRows3 hc hr hB
      (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans (by decide : 158 ≤ 159))
      (fun x hx => le_max' B x hx)
      ((mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le.trans (by decide : 158 ≤ 159)))
    (checkTuple_sound validCut3GapOne)

end OMA.SumDistinct9

/- Verified sparse tables for one fixed-pair rank. -/

namespace OMA.SumDistinct9

open Finset

def data4 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 3 => (4,85,80,0x1e011e0000000000171b1c031f0000000010151718042000000913131416190621000c0d101214111907220000010b0d0d0d0e062600000000000b0705032a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061315032a000000000615151f042b0000001315161a1b052b0a12141416171f22082a1112141415171b14082b0b0f10131314150c082d00070c0c0c101313072f0000000005050604043200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013130219000000000b0f0f0f041800000001070b0b0805190000000000070703031b0000000000060601031d0000000000000007011f)
  | 2 => (1,59,160,0x401060000000000000000000000000000000606060306000000000000000000000000000004040607040700000000000000000000000000070507070805080000000000000000000000000505050607080609000000000000000000000000010105060609060a00000000000000000000000000040607090a050a00000000000000000000000000050507080b050b00000000000000000000000000020406090b050c00000000000000000000000000000004090a030d000000000000000000000000000000080b0b030d000000000000000000000000000001060b0b040e000000000000000000000000000002020a0b040f000000000000000000000000000103080b0b050f000000000000000000000000000204040b0b05100000000000000000000000000103050a0b0b061000000000000000000001020406060b0b0d0f090f00000000000000000002020203070b0c0c1009100000000000000000000000030307080b0c0e07110000000000000000000000000306080b0d0d06120000000000000000000000030408080b0c0e071200000000000000000000000004080909090f0613000000000000000000000000050507090a0e061400000000000000000000000106080a0b0b1107140000000000000000000000000707090b0c100615000000000000000000000003080a0b0c0d1307150000000000000000000109090b0c0d101314091400000000000000000000050a0b0d0d0d1112081500000000000000000000030b0b0b0d0d0e0e081600000000000000000102070b0b0b0c0e0f140a160000000000000000000205070a0b0d0d0f10091700000000000000000304080a0c0d0d0e10140a17000000000001020505080b0c0c0e0e1012150d16000000000000020505060a0a0b0d0d0f0f110c170000000000030405060606060a0c0e0e10110d170000000304060704020207070b0d0f0f11140f16040507070000000002080a0a0c0f0f1113141214050505000000000000010406080b0d0f1010121500070000000000000000010107080b0d0f11111600000000000000000000000208080b0e111207160000000000000000000000000009050c0f1105170000000000000000000000000000070c11110417000000000000000000000000000a0c0f111305160000000000000000000000000000070c0f11041700000000000000000000000000020a0b0c0f051700000000000000000000030204040a0a0e0f0816000000000000000000030304080b0b0e0f1209140000000000000000000000030406080c0d1007150000000000000000000000000205050a0c0d06150000000000000000000000020305050a0a0f071400000000000000000002040606060b0b0f0f09120000000000000103050707070b0b0b0e0e0e0c0f0000000000000102050707070707070a0a0a0c100000000000000206060606060606060606060c100000000003070707070707070707070707070e0f000102050103030303030303050707070707110d0000000000000101010606060101010606060c0a0000000000000000000004040404040404040806)
  | 1 => (1,32,184,0x1010101040100000000000000000000000000000000010101020205020000000000000000000000000000000002020203030503000000000000000000000000000000000003030404040400000000000000000000000000000000010303040405050000000000000000000000000000000104040505050605000000000000000000000000000000020505060606060600000000000000000000000000000003060606060706070000000000000000000000000000000407070707070608000000000000000000000000000405070707070808080800000000000000000000000005050606060606080909090000000000000000000000050707070707070707090a0a00000000000000000000070704040605060708080a0b0a0000000000000000000101060605040305060809090c0b00000000000000000101010101010104040709090a0d0b000000000000000000000000000000050808090a0a060a000000000101010101010101010101010608080a0b110b000000000000000000000001010102020207070a0b0a0c000000000000000000000000010103030307080a0c090c00000000000000000001010101020204040407080b0c0d00000000000000000000010101030304040404080b0b0d000000000000000000020202020405050505090c0c0c0c000000000000000000020303030304050606060a0a0c0d00000000000000000000000303030506060606060b0a0d000000000000000000000404050606070707070b0b0b0c0000000000000000050506070707070707070a0a0a0d0a0000000000000000010606060606060606060606060d0b0000000000000003070707070707070707070707070e0b000000000102050605060606060606060707070707110a00000000020404030201010606060606060606060611080302030104040000000002010204040404040404041505)
  | _ => (0,0,0,0)


abbrev tables4 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data4
abbrev floor4 := certified tables4 4 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows4Fact : Holds (verifiedLayers tables4 4 = true) := ⟨by decide +kernel⟩

theorem validRows4 : verifiedLayers tables4 4 = true := validRows4Fact.out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut4Fact : Holds (checkTuple 3 155 62 floor4 = true) := ⟨by decide +kernel⟩

theorem validCut4 : checkTuple 3 155 62 floor4 = true := validCut4Fact.out

theorem tailBound4 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 159)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert b C)) 159) (hB : B ⊆ C)
    (hr : B.card = 4) (h : B.Nonempty) : 62 ≤ B.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 155 ≤ 512)
    (certifiedTailWindow validRows4 hc hr hB
      (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (fun x hx => le_max' B x hx) ((mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le.trans hb.le))
    ((checkTuple_sound validCut4).down (by omega))


end OMA.SumDistinct9

/- Verified sparse tables for one fixed-pair rank. -/

namespace OMA.SumDistinct9

open Finset

def data5 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 2 => (5,96,80,0xf1802190000000a0a1818190519000005161717171a061a020a13141314181a081b000005050b0b0e0d061f0000000000060609032200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018012a0000000000001822022b000000001d1f2028042b00001e1e20252729062a001d1e1e1e202426072b1a1d1d1d1f1f2120082b0f161b1e1e1e1e20082d000c141a1a1b171e072f000000000015160b0332000000000000000b0135000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1c1c1c041e0000001115191917051f00000000101212140421000000000d0d0d0c042200000000000c0c0c03240000000000000d0d02260000000000060d0603270000000000000c0502290000000000000a05022a0000000000000003012c)
  | 1 => (1,64,208,0x10101000000000000000000000000000000000000000000000202020200000000000000000000000000000000000000000000030302030000000000000000000000000000000000000000000000040104000000000000000000000000000000000000000000000405020500000000000000000000000000000000000000000001040503060000000000000000000000000000000000000001050606060506000000000000000000000000000000000000000304060607050700000000000000000000000000000000000000040505070805080000000000000000000000000000000000000102050608090609000000000000000000000000000000000000000205060809050a000000000000000000000000000000000000020607090a0a060a00000000000000000000000000000000000003070808080b060b000000000000000000000000000000000000040505070b0c060c00000000000000000000000000000000000000000405080c040d000000000000000000000000000000000000000005070b0d040d000000000000000000000000000000000000000004060a0e040e000000000000000000000000000000000000000000050a0e030f000000000000000000000000000000000000000005090d0f040f0000000000000000000000000000000000000000060a0c0e04100000000000000000000000000000000000000000070b0e0f0410000000000000000000000000000000000000070b0e0f0f0f060f000000000000000000000000000000000000080c0d0d0f100610000000000000000000000000000000000000090a0d0e10110611000000000000000000000000000000000001010a0d0e101107120000000000000000000000000000000000020a0e0f11121207120000000000000000000000000000000000020b0f1112121307130000000000000000000000000000000000030c1011111113071400000000000000000000000000000000040d101212121214081400000000000000000000000000000000080e0e11121212130815000000000000000000000000000003090a0e0f0e111213140a150000000000000000000000000606070f0b0d0f12121314140c140000000000000000000000000105070b06080e0e121314150c15000000000000000000000000020208060105090d0f1214150c16000000000000000000000003030300000006080e0f1214160d1600000000000000000000000404000000000404090e1212150d17000000000000000000000000000000000000040c0e11131606170000000000000000000000000000000000080a0c1214161607160000000000000000000000000000000000090a121213141407170000000000000000000000000000000006090909121415150817000000000000000000000000000002070a0a0a13131415150a16000000000000000000000000060807070a0d0e13131414140c14000000000000000000000000010202050507090b101315150c15000000000000000000000000000000000105070a0b111415081600000000000000000000000000000000000608080c111416071600000000000000000000000000000000000404070912121407170000000000000000000000000000000000000408090c101606170000000000000000000000000000000000080a0a0c13161607160000000000000000000000000000000000090a0a0b0c12140717000000000000000000000000000000000609090a0c0d11150817000000000000000000000000000002070a0a0b0c0c1215150a160000000000000000000000000606090b0c0d0d12121414140c140000000000000000000000000102060a0c0d0d0d0d1111110c1500000000000000000000000000020a0c0c0c0c0c0c0c0c100b150000000000000000000000000b0d0d0d0d0d0d0d0d0d0d0f0c140000000000000000060d0d0d0d0d0d0d0d0d0d0d0d0d0d1110120000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f150f00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1610030305050505050505050608090a0a0a0b0b0b0b0b0b0b0b18100000000000020202020607070709090b0b0b09090a0b0b0b130f00000000000000000001070707070703030303030a0a0a0a0f0d000000000000000101030303030303030303030408080808110a0000000505050505050505050505050505050505050505051506)
  | _ => (0,0,0,0)


abbrev tables5 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data5
abbrev floor5 := certified tables5 5 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows5Fact : Holds (verifiedLayers tables5 5 = true) := ⟨by decide +kernel⟩

theorem validRows5 : verifiedLayers tables5 5 = true := validRows5Fact.out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut5Fact : Holds (checkTuple 3 196 90 floor5 = true) := ⟨by decide +kernel⟩

theorem validCut5 : checkTuple 3 196 90 floor5 = true := validCut5Fact.out

theorem tailBound5 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 159)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 159 (insert b C)) 159) (hB : B ⊆ C)
    (hr : B.card = 5) (h : B.Nonempty) : 90 ≤ B.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 196 ≤ 512)
    (certifiedTailWindow validRows5 hc hr hB
      (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (fun x hx => le_max' B x hx) ((mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le.trans hb.le))
    ((checkTuple_sound validCut5).down (by omega))

end OMA.SumDistinct9

namespace OMA.SumDistinct9.N159

open Finset

def finalFloors (b : ℕ) : ℕ → ℕ
  | 1 => 1
  | 2 => 16
  | 3 => if b = 158 then 36 else 35
  | 4 => 62
  | 5 => 90
  | 6 => 118
  | 7 => 131
  | _ => 0

theorem fixedPairContext {b : ℕ} (hl : 156 ≤ b) (hu : b < 159) :
    PairContext b (finalFloors b) := by
  intro C hc hsub
  dsimp only
  intro hA h9
  refine ⟨hA, h9, by decide, ?_⟩
  intro B hB hne h8
  by_cases hBC : B ⊆ C
  · have cardLe := card_le_card hBC
    have hr : 1 ≤ B.card := card_pos.mpr hne
    rcases (show B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨
        B.card = 5 ∨ B.card = 6 ∨ B.card = 7 by omega) with h | h | h | h | h | h | h
    · rw [h]
      exact (mem_Ico.mp (hsub (hBC (max'_mem B hne)))).1
    · rw [h]
      exact tailBound2 hl hu hc hsub hA hBC h hne
    · rw [h]
      by_cases e : b = 158
      · subst b
        exact tailBound3GapOne hc hsub hA hBC h hne
      · simpa only [finalFloors,e,if_false] using tailBound3 hl hu hc hsub hA hBC h hne
    · rw [h]
      exact tailBound4 hl hu hc hsub hA hBC h hne
    · rw [h]
      exact tailBound5 hl hu hc hsub hA hBC h hne
    · rw [h]
      exact tailSix hl hu hc hsub hA hBC h hne
    · have eq := eq_of_subset_of_card_le hBC (by omega)
      subst B
      rw [hc]
      exact tailSeven hl hu hc hsub hA hne
  · obtain ⟨x,hx,hxC⟩ := Finset.not_subset.mp hBC
    have huB : b ≤ B.max' hne := by
      have hi := le_max' B x hx
      rcases mem_insert.mp (hB hx) with e | h
      · omega
      rcases mem_insert.mp h with e | hy
      · omega
      · exact (hxC hy).elim
    have small (r : ℕ) (h : r ≤ 8) : finalFloors b r ≤ b := by
      interval_cases r <;> simp only [finalFloors] <;> (try split_ifs) <;> omega
    exact (small B.card h8).trans huB

theorem registered_of_fixed_rejections (r156 : PairRejection 156 (finalFloors 156))
    (r157 : PairRejection 157 (finalFloors 157)) (r158 : PairRejection 158 (finalFloors 158)) :
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H4 :=
  registered_of_rejections finalFloors (fun _ hl hu => fixedPairContext hl hu) r156 r157 r158

end OMA.SumDistinct9.N159

namespace OMA.SumDistinct9


def packRows (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(w*n) * f n + packRows w f n

theorem packRows_lt (w n : Nat) (f : Nat → Nat) (hf : ∀ i < n, f i < 2^w) :
    packRows w f n < 2^(w*n) := by
  induction n with
  | zero => simp [packRows]
  | succ n ih =>
    have hp := ih fun i hi => hf i (by omega)
    have hn := hf n (by omega)
    have hw : 0 < 2^(w*n) := Nat.two_pow_pos _
    rw [packRows, Nat.mul_succ, Nat.pow_add]
    nlinarith only [hp, Nat.mul_le_mul_left (2^(w*n)) (Nat.succ_le_of_lt hn)]

theorem packRows_bit (w n : Nat) (f : Nat → Nat) (hf : ∀ i < n, f i < 2^w)
    {i j : Nat} (hi : i < n) (hj : j < w) :
    (packRows w f n).testBit (w*i+j) = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := packRows_lt w n f fun i hi => hf i (by omega)
    rw [packRows, Nat.testBit_two_pow_mul_add _ hp]
    by_cases h : i<n
    · have hidx : w*i+j < w*n := calc
        w*i+j < w*(i+1) := by rw [Nat.mul_succ]; omega
        _ ≤ w*n := Nat.mul_le_mul_left _ h
      simp only [hidx, if_true]
      exact ih (fun i hi => hf i (by omega)) h
    · have eq : i=n := by omega
      subst n
      simp

def laneUnit (w n : Nat) : Nat := packRows w (fun _ => 1) n

theorem mul_laneUnit (a w n : Nat) : a * laneUnit w n = packRows w (fun _ => a) n := by
  induction n with
  | zero => simp [laneUnit, packRows]
  | succ n ih =>
    change a*(2^(w*n)*1+laneUnit w n) = 2^(w*n)*a+packRows w (fun _ => a) n
    rw [Nat.mul_add, ih, Nat.mul_one, Nat.mul_comm a]

theorem lane_bit (a w n i j : Nat) (ha : a < 2^w) (hi : i<n) (hj : j<w) :
    (a * laneUnit w n).testBit (w*i+j) = a.testBit j := by
  rw [mul_laneUnit, packRows_bit w n _ (fun _ _ => ha) hi hj]

def windowBits (F start size : Nat) : Nat := (F >>> start) &&& (2^size-1)

theorem window_lt (F start size : Nat) : windowBits F start size < 2^size := by
  simp [windowBits, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_lt _ (Nat.two_pow_pos _)]

theorem window_bit (F start size j : Nat) (hj : j<size) :
    (windowBits F start size).testBit j = F.testBit (start+j) := by
  simp [windowBits, Nat.testBit_shiftRight, hj]

theorem rankWindow_bit {s l y : Nat} (hl : l≤y) (hy : y<s) :
    ((2:Nat)^s - 2^l).testBit y = true := by
  have eq : 2^s - 2^l = (2:Nat)^l * (2^(s-l)-1) := by
    rw [Nat.mul_sub, mul_one, ←pow_add]
    congr 2
    omega
  rw [eq, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  simp [hl, show y-l < s-l by omega]

theorem pack_add_rows (w n : Nat) (a b : Nat → Nat) :
    packRows w a n + packRows w b n = packRows w (fun i => a i+b i) n := by
  induction n with
  | zero => simp [packRows]
  | succ n ih => simp only [packRows, Nat.mul_add]; omega

theorem and_pack_rows (a w n : Nat) (g : Nat → Nat) (hw : 0<w) (hg : ∀ i<n, g i < 2^w) :
    a &&& packRows w g n = packRows w (fun i => (a >>> (w*i)) &&& g i) n := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hr (i : Nat) (hi : i<n) : (a >>> (w*i)) &&& g i < 2^w :=
    lt_of_le_of_lt Nat.and_le_right (hg i hi)
  by_cases hk : k<w*n
  · let i := k/w
    let j := k%w
    have hi : i<n := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hk)
    have hj : j<w := Nat.mod_lt _ hw
    have e : w*i+j=k := Nat.div_add_mod k w
    rw [← e, Nat.testBit_and, packRows_bit w n g hg hi hj, packRows_bit w n _ hr hi hj,
      Nat.testBit_and, Nat.testBit_shiftRight]
  · have powk : (2:Nat)^(w*n) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 := lt_of_le_of_lt (Nat.and_le_right (n := a)) ((packRows_lt w n g hg).trans_le powk)
    have h2 := (packRows_lt w n _ hr).trans_le powk
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem sub_one_retains (f y z : Nat) (hzy : z<y) (hz : f.testBit z=true) (hy : f.testBit y=true) :
    (f-1).testBit y=true := by
  let t := 2^y
  have ht : 0<t := Nat.two_pow_pos _
  have hr := Nat.mod_lt f ht
  have hpos : 0 < f%t := by
    by_contra! he
    have hzbit : (f%t).testBit z=true := by simp [t, hzy, hz]
    rw [Nat.eq_zero_of_le_zero he] at hzbit
    simp at hzbit
  have eq := Nat.mod_add_div f t
  have e : f-1 = 2^y*(f/t)+(f%t-1) := by dsimp [t] at *; omega
  have low : f%t-1 < 2^y := (Nat.sub_le _ _).trans_lt hr
  rw [e,Nat.testBit_two_pow_mul_add _ low]
  simpa [t, Nat.testBit_eq_decide_div_mod_eq] using hy

theorem packRows_congr (w n : Nat) (a b : Nat → Nat) (h : ∀ i<n, a i = b i) :
    packRows w a n = packRows w b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packRows, packRows, h n (by omega), ih (fun i hi => h i (by omega))]

end OMA.SumDistinct9

namespace OMA.SumDistinct9
open Finset

/-- Each positive remaining value z and the gap y-z retain a free bit.
The least positive free offset therefore gives a lower bound for both summands of y. -/
noncomputable def adaptivePair (l p F : Nat) (k : Bool) : Bool :=
  let pos := Nat.shiftRight F 1450
  let pool := Nat.land pos (Nat.sub p 2)
  let neg := Nat.land (Nat.shiftRight F 1290) (Nat.sub (Nat.pow 2 160) 1)
  let first := Nat.gcd pool (Nat.pow 2 160)
  let ys := Nat.land (Nat.land pool (Nat.sub p l)) (Nat.sub p (Nat.mul first first))
  pickK (fun r tailK =>
    let zs := Nat.land (Nat.land pool (Nat.sub r 2))
      (Nat.land (Nat.div pos r) (Nat.shiftRight (Nat.mul neg r) 160))
    Nat.rec (motive := fun _ => Bool) tailK (fun _ _ => true) zs) 160 ys k

theorem adaptivePair_mono (l : Nat) : Mono (adaptivePair l) := by
  intro p F
  unfold adaptivePair
  apply pickK_true
  intro q
  generalize Nat.land _ _ = n
  cases n <;> rfl

private theorem gcd_floor_of_bit {v i : Nat} (h : v.testBit i = true) :
    ∃ t, Nat.gcd v (2^160) = 2^t ∧ t ≤ i := by
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right v (2^160))
  refine ⟨t,ht,?_⟩
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left v (2^160)
  rw [ht] at hu
  by_contra! e
  rw [hu, Nat.testBit_two_pow_mul] at h
  simp [show ¬t ≤ i by omega] at h

theorem sweepPair_bits {A : Finset Nat} {bd : Nat → Nat} (c : Ctx A 159 bd)
    {hi F : Nat} (st : St A 2 hi F) :
    ∃ y z, bd 2 ≤ y ∧ y < hi ∧ y ≤ 159 ∧ 1 ≤ z ∧ z < y ∧
      F.testBit (1450+y) = true ∧ F.testBit (1450+z) = true ∧
      F.testBit (1450+(y-z)) = true ∧ F.testBit (1450+z+y) = true ∧
      F.testBit (1450+z-y) = true := by
  obtain ⟨B,P,cardB,subB,subP,dis,free,upper⟩ := st
  have neB : B.Nonempty := card_pos.mp (by omega)
  let y := B.max' neB
  have yB : y ∈ B := max'_mem _ _
  have yP : y ∉ P := disjoint_left.mp dis yB
  have rB : (B.erase y).card = 1 := by rw [card_erase_of_mem yB, cardB]
  have neR : (B.erase y).Nonempty := card_pos.mp (by omega)
  let z := (B.erase y).max' neR
  have zr : z ∈ B.erase y := max'_mem _ _
  have zB := (mem_erase.mp zr).2
  have zP : z ∉ P := disjoint_left.mp dis zB
  have zy : z < y := lt_of_le_of_ne (le_max' B z zB) (mem_erase.mp zr).1
  have rz := c.2.2.2 B subB neB (by omega)
  rw [cardB] at rz
  have fy : (fcommon F (2^z)).testBit (1450+y) = true :=
    free_allowed c (insert_subset_iff.mpr ⟨subB zB,subP⟩) (free_insert free zP)
      (by simp [ne_of_gt zy,yP]) (subB yB)
  have fz : (fcommon F (2^y)).testBit (1450+z) = true :=
    free_allowed c (insert_subset_iff.mpr ⟨subB yB,subP⟩) (free_insert free yP)
      (by simp [ne_of_lt zy,zP]) (subB zB)
  rw [fcommon_bit] at fy fz
  simp only [Bool.and_eq_true] at fy fz
  exact ⟨y,z,rz,upper y yB,(mem_Icc.mp (c.1.1 (subB yB))).2,
    (mem_Icc.mp (c.1.1 (subB zB))).1,zy,fy.1.1,fz.1.1,
    (show 1450+(y-z)=1450+y-z by omega) ▸ fy.1.2.2,
    (show 1450+z+y=y+(1450+z) by omega) ▸ fz.2,fz.1.2.2⟩

theorem adaptivePair_complete {A : Finset Nat} {bd : Nat → Nat} (c : Ctx A 159 bd) :
    Complete A 2 (adaptivePair (2^(bd 2))) := by
  intro hi F state k
  obtain ⟨y,z,ylo,yhi,y159,zpos,zy,byy,bzz,bdif,bsum,bneg⟩ := sweepPair_bits c state
  let pool := (F >>> 1450) &&& (2^hi - 2)
  have pb (j : Nat) (lo : 1 ≤ j) (up : j < hi) (b : F.testBit (1450+j) = true) :
      pool.testBit j = true := fopts_bit (lo := 1) lo up b
  have pz := pb z zpos (by omega) bzz
  have py := pb y (by omega) yhi byy
  have pd := pb (y-z) (by omega) (by omega) bdif
  obtain ⟨m,hm,mz⟩ := gcd_floor_of_bit pz
  obtain ⟨m',hm',md⟩ := gcd_floor_of_bit pd
  have mm : m=m' := (Nat.pow_right_injective (by decide : 2 ≤ 2)) (hm.symm.trans hm')
  have cut : (pool.gcd (2^160)) * (pool.gcd (2^160)) = 2^(m+m) := by rw [hm, pow_add]
  have eligible : ((pool &&& (2^hi-2^(bd 2))) &&& (2^hi - pool.gcd (2^160)*pool.gcd (2^160))).testBit y = true := by
    rw [cut, Nat.testBit_and, Nat.testBit_and]
    simp [py,rankWindow_bit (s := hi) ylo yhi,
      rankWindow_bit (s := hi) (show m+m ≤ y by omega) yhi]
  let neg := (F >>> 1290) &&& (2^160-1)
  have nb : neg.testBit (160+z-y) = true := by
    rw [show neg = (F >>> 1290) &&& (2^160-1) by rfl, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,show 1290+(160+z-y)=1450+z-y by omega]
    simp [bneg, show 160+z-y < 160 by omega]
  unfold adaptivePair
  apply pickK_complete (i := y) ?_ ?_ _ _ _ eligible
  · intro r
    generalize Nat.land _ _ = n
    cases n <;> rfl
  · intro k'
    let zs := (pool &&& (2^y - 2)) &&&
      (((F >>> 1450) / 2^y) &&& ((neg * 2^y) >>> 160))
    have zb : zs.testBit z = true := by
      simp only [zs,Nat.testBit_and,Nat.testBit_div_two_pow,Nat.testBit_shiftRight,
        Nat.testBit_mul_two_pow]
      have win : (2^y-2:Nat).testBit z = true := rankWindow_bit (s := y) zpos zy
      simpa [pz,win,nb,show y ≤ 160+z by omega,Nat.add_assoc] using bsum
    change Nat.rec (motive := fun _ => Bool) k' (fun _ _ => true) zs = true
    cases e : zs with
    | zero => rw [e] at zb; simp at zb
    | succ n => rfl

end OMA.SumDistinct9

namespace OMA.SumDistinct9
open Finset

def sweepTriangle (s n : Nat) : Nat :=
  packRows (s+n+1) (fun i => 2^(s-n+i)-1) n

/-- Row i represents the choice x = s-n+i. The three windows test the offsets y, y+x and y-x. -/
def sweepRows (s n F : Nat) : Nat :=
  let a := s-n
  let w := s+n+1
  let u := laneUnit w n
  let pos := Nat.land (Nat.shiftRight F 1450) (Nat.sub (Nat.pow 2 s) 2)
  let plus := windowBits F (1450+a) (s+n)
  let dif := windowBits F (1450-s) (s+n)
  let xy := Nat.land (Nat.mul plus (laneUnit (s+n) n))
    (Nat.shiftRight (Nat.mul dif (laneUnit (s+n+2) n)) n)
  Nat.land (Nat.land (Nat.mul pos u) (sweepTriangle s n)) xy

def sweepFlags (s n l F : Nat) : Nat :=
  let unit := laneUnit (s+n+1) n
  let ones := Nat.sub (Nat.shiftLeft unit s) unit
  let row := sweepRows s n F
  let two := Nat.land (Nat.land row (Nat.add row ones)) (Nat.mul (Nat.sub (Nat.pow 2 s) l) unit)
  Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight (Nat.add two ones) s) unit)
    (Nat.sub (Nat.pow 2 (s+n)) 1)) (s-n)

private theorem sweepTriangle_bounds (s n : Nat) (hn : n ≤ s) (i : Nat) (hi : i<n) :
    2^(s-n+i)-1 < (2:Nat)^s := by
  have h : 2^(s-n+i) ≤ (2:Nat)^s := Nat.pow_le_pow_right (by decide) (by omega)
  have e := Nat.two_pow_pos (s-n+i)
  omega

private theorem sweepRows_small {s n F : Nat} (hn : n ≤ s) :
    ∃ f : Nat → Nat, sweepRows s n F = packRows (s+n+1) f n ∧ ∀ i<n, f i<2^s := by
  let w := s+n+1
  have hw : (2:Nat)^s ≤ 2^w := Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega)
  let base := (F >>> 1450 &&& 2^s-2) * laneUnit w n
  let xy := (windowBits F (1450+(s-n)) (s+n) * laneUnit (s+n) n) &&&
    ((windowBits F (1450-s) (s+n) * laneUnit (s+n+2) n) >>> n)
  let X := base &&& xy
  let f := fun i => 2^(s-n+i)-1
  have fs i (hi : i<n) : f i < 2^s := sweepTriangle_bounds s n hn i hi
  refine ⟨fun i => (X >>> (w*i)) &&& f i, ?_, fun i hi => lt_of_le_of_lt Nat.and_le_right (fs i hi)⟩
  have h : sweepRows s n F = X &&& packRows w f n := by
    change (base &&& packRows w f n) &&& xy = (base &&& xy) &&& packRows w f n
    ac_rfl
  rw [h]
  exact and_pack_rows X w n f (by dsimp [w]; omega) fun i hi => (fs i hi).trans_le hw

private theorem sweepRows_bit {s n x y F : Nat} (hn : n ≤ s) (hs : s ≤ 160)
    (hx : x<s) (bot : s-n ≤ x) (hy : y<x) (positive : 1 ≤ y)
    (hf : (fcommon F (2^x)).testBit (1450+y)=true) :
    (sweepRows s n F).testBit ((s+n+1)*(x-(s-n))+y) = true := by
  let a := s-n
  let t := x-a
  let w := s+n+1
  have ta : t+a=x := by dsimp [t,a];omega
  have ts : t<n := by dsimp [t,a];omega
  have yw : y<w := by dsimp [w];omega
  have ys : y<s := by omega
  rw [fcommon_bit] at hf
  simp only [Bool.and_eq_true] at hf
  let q := (F >>> 1450) &&& (2^s-2)
  have qw : q < 2^w := by
    apply lt_of_le_of_lt Nat.and_le_right
    exact ((Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) (by dsimp [w]; omega)))
  have pq : (q * laneUnit w n).testBit (w*t+y) = true := by
    rw [lane_bit _ _ _ _ _ qw ts yw]
    change ((F >>> 1450) &&& (2^s-2)).testBit y = true
    have rank : ((2:Nat)^s-2).testBit y = true := rankWindow_bit positive ys
    simp [Nat.testBit_and,Nat.testBit_shiftRight,hf.1.1,rank]
  have tri : (sweepTriangle s n).testBit (w*t+y) = true := by
    unfold sweepTriangle
    have hpow : (2:Nat)^s ≤ 2^w := Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega)
    rw [packRows_bit w n _ (fun i hi => (sweepTriangle_bounds s n hn i hi).trans_le hpow) ts yw,
      Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by dsimp [a] at ta; omega)
  have plus : (windowBits F (1450+a) (s+n) * laneUnit (s+n) n).testBit (w*t+y) = true := by
    rw [show w*t+y = (s+n)*t+(t+y) by dsimp [w];ring,
      lane_bit _ _ _ _ _ (window_lt ..) ts (by omega), window_bit _ _ _ _ (by omega),
      show 1450+a+(t+y) = x+(1450+y) by omega]
    exact hf.2
  have minus : ((windowBits F (1450-s) (s+n) * laneUnit (s+n+2) n) >>> n).testBit (w*t+y) = true := by
    have bounds : windowBits F (1450-s) (s+n) < 2^(s+n+2) :=
      (window_lt ..).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_shiftRight,show n+(w*t+y) = (s+n+2)*t+(n+y-t) by
      have e : (s+n+2)*t = w*t+t := by dsimp [w];ring
      omega, lane_bit _ _ _ _ _ bounds ts (by omega),
      window_bit _ _ _ _ (by omega), show 1450-s+(n+y-t) = 1450+y-x by dsimp [a] at ta; omega]
    exact hf.1.2.2
  change (((q * laneUnit w n) &&& sweepTriangle s n) &&&
    ((windowBits F (1450+a) (s+n) * laneUnit (s+n) n) &&&
      ((windowBits F (1450-s) (s+n) * laneUnit (s+n+2) n) >>> n))).testBit (w*t+y) = true
  simp only [Nat.testBit_and,pq,tri,plus,minus,Bool.true_and]

private theorem sweepFold (X w n i : Nat) (hn : 0<w) (hi : i<n) (hw : n+1 ≤ w) :
    ((X &&& laneUnit (w+1) n) % (2^w-1)).testBit i = X.testBit ((w+1)*i) := by
  let f := fun i => if X.testBit ((w+1)*i) then 1 else 0
  have small (j : Nat) : f j < 2^1 := by dsimp [f];split <;> decide
  have win := and_pack_rows X (w+1) n (fun _ => 1) (by omega)
    (fun _ _ => Nat.one_lt_two_pow (by omega))
  change X &&& laneUnit (w+1) n = _ at win
  have eqf : X &&& laneUnit (w+1) n = packRows (w+1) f n := by
    rw [win]
    apply packRows_congr
    intro j _
    change (X >>> ((w+1)*j)) &&& 1 = if X.testBit ((w+1)*j) then 1 else 0
    rw [Nat.and_one_is_mod]
    have hbit := Nat.testBit_shiftRight (i := (w+1)*j) X (j := 0)
    simp only [Nat.testBit_zero,Nat.add_zero] at hbit
    have modlim := Nat.mod_lt (X >>> ((w+1)*j)) (by decide : 0 < 2)
    split <;> rename_i hb
    · rw [hb] at hbit
      exact of_decide_eq_true hbit
    · have v := of_decide_eq_false (hbit.trans (Bool.eq_false_iff.mpr hb))
      omega
  have same : ∀ k, packRows (w+1) f k ≡ packRows 1 f k [MOD (2^w-1)] := by
    have h0 : (2:Nat)^w ≡ 1 [MOD (2^w-1)] := Nat.modEq_sub Nat.one_le_two_pow
    have h1 : (2:Nat)^(w+1) ≡ (2:Nat)^1 [MOD (2^w-1)] := by simpa [pow_succ] using h0.mul_right 2
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h2 : (2:Nat)^((w+1)*k) ≡ (2:Nat)^(1*k) [MOD (2^w-1)] := by simpa only [pow_mul] using h1.pow k
      simpa only [packRows] using (h2.mul_right (f k)).add ih
  have hm := same n
  have powlim : (2:Nat)^(n+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  rw [pow_succ] at powlim
  have fit : packRows 1 f n < 2^w-1 := by
    have bound := packRows_lt 1 n f (fun j _ => small j)
    simp only [one_mul] at bound
    omega
  change packRows (w+1) f n % (2^w-1) = packRows 1 f n % (2^w-1) at hm
  rw [Nat.mod_eq_of_lt fit] at hm
  rw [eqf,hm]
  have bit := packRows_bit 1 n f (fun j _ => small j) hi (by decide : 0<1)
  simp only [one_mul,Nat.add_zero] at bit
  rw [bit]
  cases h : X.testBit ((w+1)*i) <;> simp [f,h]

theorem sweepFlags_bit {s n l x y z F : Nat} (hn : n ≤ s) (hs : s ≤ 160) (hx : x<s)
    (hb : s-n ≤ x) (hy : y<x) (hz : z<y) (hp : 1 ≤ z) (hl : l ≤ y)
    (byy : (fcommon F (2^x)).testBit (1450+y) = true)
    (bzz : (fcommon F (2^x)).testBit (1450+z) = true) : (sweepFlags s n (2^l) F).testBit x = true := by
  let t := x-(s-n)
  let w := s+n+1
  let a := sweepRows s n F
  let unit := laneUnit w n
  let ones := (2^s-1)*unit
  have eqOne : unit <<< s-unit = ones := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm unit, show ones = (2^s-1)*unit by rfl, Nat.sub_mul, Nat.one_mul]
  have ht : t<n := by dsimp [t];omega
  have yw : y<w := by dsimp [w]; omega
  have zw : z<w := by dsimp [w]; omega
  have wide : (2:Nat)^s*2 ≤ 2^w := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [w];omega)
  have mid : (2:Nat)^s ≤ 2^w := Nat.pow_le_pow_right (by decide) (by dsimp [w];omega)
  have ys : y<s := by omega
  have zy := sweepRows_bit hn hs hx hb (by omega : z<x) hp bzz
  have yy := sweepRows_bit hn hs hx hb hy (by omega : 1≤y) byy
  change a.testBit (w*t+z) = true at zy
  change a.testBit (w*t+y) = true at yy
  obtain ⟨f,af,fs⟩ := sweepRows_small (F := F) hn
  change a = packRows w f n at af
  have fw : ∀ i<n, f i<2^w := fun i hi => (fs i hi).trans_le mid
  have iz := zy
  have iy := yy
  rw [af,packRows_bit w n f fw ht zw] at iz
  rw [af,packRows_bit w n f fw ht yw] at iy
  have anySmall (g i : Nat) (hg : g<2^s) : g+(2^s-1)<2^w := by omega
  have carry : (a+ones).testBit (w*t+y) = true := by
    change (a+(2^s-1)*laneUnit w n).testBit (w*t+y) = true
    rw [af,mul_laneUnit,pack_add_rows,packRows_bit w n _ (fun i hi => anySmall _ i (fs i hi)) ht yw]
    have pz := Nat.ge_two_pow_of_testBit iz
    have tz := Nat.two_pow_pos z
    have eh : f t+(2^s-1) = 2^s+(f t-1) := by have := Nat.two_pow_pos s; omega
    rw [eh,Nat.testBit_two_pow_add_gt ys]
    exact sub_one_retains _ y z hz iz iy
  let keep := (2^s-2^l)*unit
  let two := (a &&& (a+ones)) &&& keep
  have klt : 2^s-2^l < (2:Nat)^s := Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have kb : keep.testBit (w*t+y) = true := by
    change ((2^s-2^l)*laneUnit w n).testBit (w*t+y) = true
    rw [lane_bit _ _ _ _ _ (klt.trans_le mid) ht yw]
    exact rankWindow_bit hl ys
  have ty : two.testBit (w*t+y) = true := by simp [two,Nat.testBit_and,yy,carry,kb]
  let b := a &&& (a+ones)
  let g := fun i => (b >>> (w*i)) &&& (2^s-2^l)
  have tg : two = packRows w g n := by
    change b &&& ((2^s-2^l)*laneUnit w n) = _
    rw [mul_laneUnit]
    exact and_pack_rows b w n _ (by dsimp [w];omega) (fun _ _ => klt.trans_le mid)
  have gs (i : Nat) : g i < 2^s := lt_of_le_of_lt Nat.and_le_right klt
  rw [tg,packRows_bit w n g (fun i _ => (gs i).trans_le mid) ht yw] at ty
  have bit : ((two+ones) >>> s).testBit (w*t) = true := by
    change ((two+(2^s-1)*laneUnit w n) >>> s).testBit (w*t) = true
    rw [Nat.testBit_shiftRight,Nat.add_comm s,tg,mul_laneUnit,pack_add_rows,
      packRows_bit w n _ (fun i _ => anySmall _ i (gs i)) ht (by dsimp [w];omega)]
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    · have := Nat.ge_two_pow_of_testBit ty
      have := Nat.two_pow_pos y
      have := Nat.two_pow_pos s
      omega
    · have := gs t
      rw [Nat.pow_succ]
      omega
  let oldTwo := (a &&& (a+(unit <<< s-unit))) &&& keep
  change (((((oldTwo+(unit <<< s-unit)) >>> s) &&& unit) % (2^(s+n)-1)) <<< (s-n)).testBit x = true
  have e2 : oldTwo = two := by simp only [oldTwo,two,eqOne]
  rw [e2,eqOne]
  change (((((two+ones) >>> s) &&& laneUnit ((s+n)+1) n) % (2^(s+n)-1)) <<< (s-n)).testBit x = true
  rw [Nat.testBit_shiftLeft]
  simp only [hb,decide_true,Bool.true_and]
  rw [sweepFold _ (s+n) n t (by omega) ht (by omega)]
  exact bit

end OMA.SumDistinct9

namespace OMA.SumDistinct9

private def sweepTable (s n a plusStart difStart u south north tri ones keep low modulus F : Nat) : Nat :=
  let pos := Nat.land (Nat.shiftRight F 1450) low
  let plus := Nat.land (Nat.shiftRight F plusStart) modulus
  let dif := Nat.land (Nat.shiftRight F difStart) modulus
  let xy := Nat.land (Nat.mul plus south) (Nat.shiftRight (Nat.mul dif north) n)
  let row := Nat.land (Nat.land (Nat.mul pos u) tri) xy
  let two := Nat.land (Nat.land row (Nat.add row ones)) keep
  Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight (Nat.add two ones) s) u) modulus) a

private structure SweepMasks where
  unit : Nat
  south : Nat
  north : Nat
  tri : Nat
  ones : Nat
  keep : Nat
  low : Nat
  modulus : Nat

private def sweepMasks (s n l : Nat) : SweepMasks :=
  let u := laneUnit (s+n+1) n
  ⟨u, laneUnit (s+n) n, laneUnit (s+n+2) n, sweepTriangle s n,
   Nat.sub (Nat.shiftLeft u s) u, Nat.mul (Nat.sub (Nat.pow 2 s) l) u,
   Nat.sub (Nat.pow 2 s) 2, Nat.sub (Nat.pow 2 (s+n)) 1⟩

private def sweepWithMasks (s n : Nat) (m : SweepMasks) (F : Nat) : Nat :=
  sweepTable s n (s-n) (1450+(s-n)) (1450-s) m.unit m.south m.north m.tri
    m.ones m.keep m.low m.modulus F

private theorem sweepTable_eq (s n l F : Nat) :
    sweepWithMasks s n (sweepMasks s n l) F = sweepFlags s n l F := rfl

private def sweep64Masks := sweepMasks 64 32 (2^16)

def sweep64 (F : Nat) := sweepWithMasks 64 32 sweep64Masks F

private theorem sweep64_eq (F : Nat) : sweep64 F = sweepFlags 64 32 (2^16) F := by
  unfold sweep64 sweep64Masks
  exact sweepTable_eq 64 32 (2^16) F

private def sweep96Masks := sweepMasks 96 64 (2^16)

def sweep96 (F : Nat) := sweepWithMasks 96 64 sweep96Masks F

private theorem sweep96_eq (F : Nat) : sweep96 F = sweepFlags 96 64 (2^16) F := by
  unfold sweep96 sweep96Masks
  exact sweepTable_eq 96 64 (2^16) F

private def sweep128Masks := sweepMasks 128 96 (2^16)

def sweep128 (F : Nat) := sweepWithMasks 128 96 sweep128Masks F

private theorem sweep128_eq (F : Nat) : sweep128 F = sweepFlags 128 96 (2^16) F := by
  unfold sweep128 sweep128Masks
  exact sweepTable_eq 128 96 (2^16) F

private def sweep160Masks := sweepMasks 160 128 (2^16)

def sweep160 (F : Nat) := sweepWithMasks 160 128 sweep160Masks F

private theorem sweep160_eq (F : Nat) : sweep160 F = sweepFlags 160 128 (2^16) F := by
  unfold sweep160 sweep160Masks
  exact sweepTable_eq 160 128 (2^16) F

noncomputable def rectify3 (l2 l3 p F flags : Nat) (k : Bool) : Bool :=
  pickK (fun q tailK => adaptivePair l2 q (fcommon F q) tailK) 160
    (Nat.land (Nat.lor (Nat.sub (Nat.pow 2 32) 1) flags) (fopts l3 p F)) k

noncomputable def rect3 (l1 l2 l3 p F : Nat) (k : Bool) : Bool :=
  if Nat.ble (Nat.pow 2 16) l2 then
    if Nat.ble p (Nat.pow 2 64) then rectify3 l2 l3 p F (sweep64 F) k else
    if Nat.ble p (Nat.pow 2 96) then rectify3 l2 l3 p F (sweep96 F) k else
    if Nat.ble p (Nat.pow 2 128) then rectify3 l2 l3 p F (sweep128 F) k else
    if Nat.ble p (Nat.pow 2 160) then rectify3 l2 l3 p F (sweep160 F) k else
      k3 l1 l2 l3 p F k
  else k3 l1 l2 l3 p F k

namespace N159

private theorem rectify3_mono (l2 l3 p F flags : Nat) : rectify3 l2 l3 p F flags true = true :=
  pickK_true (fun q => adaptivePair_mono l2 q (fcommon F q)) _ _

theorem rect3_mono (l1 l2 l3 : Nat) : Mono (rect3 l1 l2 l3) := by
  intro p F
  unfold rect3
  split_ifs
  · exact rectify3_mono l2 l3 p F (sweep64 F)
  · exact rectify3_mono l2 l3 p F (sweep96 F)
  · exact rectify3_mono l2 l3 p F (sweep128 F)
  · exact rectify3_mono l2 l3 p F (sweep160 F)
  · exact k3_mono l1 l2 l3 p F
  · exact k3_mono l1 l2 l3 p F

private theorem rectify3_complete {A : Finset Nat} {bd : Nat → Nat} (c : Ctx A 159 bd)
    {hi F s : Nat} (st : St A 3 hi F) (hs : s ≤ 160) (hhi : hi ≤ s) (h32 : 32 ≤ s)
    (rank : 16 ≤ bd 2) (k : Bool) :
    rectify3 (2^(bd 2)) (2^(bd 3)) (2^hi) F (sweepFlags s (s-32) (2^16) F) k = true := by
  obtain ⟨x,hx,hhi',xf,st2⟩ := st_step c (by decide : 3 ≤ 8) st
  obtain ⟨y,z,yl,yx,_,pz,zy,byy,bzz,_,_,_⟩ := sweepPair_bits c st2
  have xbit : ((2^32-1) ||| sweepFlags s (s-32) (2^16) F).testBit x = true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases low : x<32
    · left
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true low
    · right
      exact sweepFlags_bit (s := s) (n := s-32) (l := 16) (x := x) (y := y) (z := z)
        (by omega) hs (by omega) (by omega) yx zy pz (by omega) byy bzz
  unfold rectify3
  apply pickK_complete (i := x) (fun q => adaptivePair_mono _ q _) (fun k' => adaptivePair_complete c x _ st2 k')
  change (((2^32-1) ||| sweepFlags s (s-32) (2^16) F) &&& fopts (2^(bd 3)) (2^hi) F).testBit x = true
  rw [Nat.testBit_and,xbit, fopts_bit hx hhi' xf]
  rfl

theorem rect3_complete {A : Finset Nat} {bd : Nat → Nat} (c : Ctx A 159 bd) :
    Complete A 3 (rect3 (2^(bd 1)) (2^(bd 2)) (2^(bd 3))) := by
  intro hi F st k
  unfold rect3
  split_ifs with rank h64 h96 h128 h160
  · rw [sweep64_eq]
    exact rectify3_complete c st (s := 64) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp h64)) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp rank)) k
  · rw [sweep96_eq]
    exact rectify3_complete c st (s := 96) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp h96)) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp rank)) k
  · rw [sweep128_eq]
    exact rectify3_complete c st (s := 128) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp h128)) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp rank)) k
  · rw [sweep160_eq]
    exact rectify3_complete c st (s := 160) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp h160)) (by decide)
      ((pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat))).mp ((Nat.ble_eq ..).mp rank)) k
  · exact k3_complete c hi F st k
  · exact k3_complete c hi F st k

end N159
end OMA.SumDistinct9

namespace OMA.SumDistinct9

noncomputable def rect4 (l1 l2 l3 l4 : Nat) := levelK (rect3 l1 l2 l3) l4
noncomputable def rect5 (l1 l2 l3 l4 l5 : Nat) := levelK (rect4 l1 l2 l3 l4) l5

end OMA.SumDistinct9

namespace OMA.SumDistinct9.N159
open Finset

/-- Reject every possible next entry in a half-open interval of a prefix search. -/
def Region (bd : ℕ → ℕ) (remaining free lo hi : ℕ) : Prop :=
  ∀ (A : Finset ℕ), Ctx A 159 bd → ∀ a, lo ≤ a → a < hi →
    free.testBit (1450+a) = true → ¬ St A remaining a (fcommon free (2^a))

theorem Region.join {bd : ℕ → ℕ} {j f lo mid hi : ℕ}
    (left : Region bd j f lo mid) (right : Region bd j f mid hi) : Region bd j f lo hi := by
  intro A ctx a lower upper bit
  by_cases test : a < mid
  · exact left A ctx a lower test bit
  · exact right A ctx a (by omega) upper bit

theorem Region.checked {bd : ℕ → ℕ} {j F lo hi : ℕ}
    (test : ℕ → ℕ → Bool → Bool) (sound : ∀ {A}, Ctx A 159 bd → Complete A j test)
    (mq : Mono test) (checked : levelK test (2^lo) (2^hi) F false = false) :
    Region bd j F lo hi := by
  intro A ctx a lower upper bit state
  have witness := range_true (sound ctx) mq lower upper bit state false
  exact Bool.noConfusion (witness.symm.trans checked)

theorem Region.child {bd : ℕ → ℕ} {j F a : ℕ} (limit : j+1 ≤ 8)
    (next : Region bd j (fcommon F (2^a)) (bd (j+1)) a) : Region bd (j+1) F a (a+1) := by
  intro A ctx x lower upper _ state
  have hx : x = a := by omega
  subst x
  obtain ⟨y, low, high, bit, rest⟩ := st_step ctx limit state
  exact next A ctx y low high bit rest

theorem Region.start {bd : ℕ → ℕ} {b : ℕ}
    (safe : Region bd 6 (PairMask b) (bd 7) b) : PairRejection b bd := by
  intro A ctx state
  obtain ⟨a, lo, hi, bit, rest⟩ := st_step ctx (by decide : 7 ≤ 8) state
  exact safe A ctx a lo hi bit rest

end OMA.SumDistinct9.N159

namespace OMA.SumDistinct9.N159

abbrev maskThree (b a : Nat) := fcommon (PairMask b) (Nat.pow 2 a)

noncomputable def searchFive (b : Nat) :=
  rect5 (Nat.pow 2 (finalFloors b 1)) (Nat.pow 2 (finalFloors b 2))
    (Nat.pow 2 (finalFloors b 3)) (Nat.pow 2 (finalFloors b 4)) (Nat.pow 2 (finalFloors b 5))

theorem finalFiveMono (b : Nat) : Mono (searchFive b) :=
  level_mono (level_mono (rect3_mono (Nat.pow 2 (finalFloors b 1))
    (Nat.pow 2 (finalFloors b 2)) (Nat.pow 2 (finalFloors b 3))) (Nat.pow 2 (finalFloors b 4)))
    (Nat.pow 2 (finalFloors b 5))

set_option maxRecDepth 6000 in
theorem finalFiveComplete {b : Nat} {A : Finset Nat} (ctx : Ctx A 159 (finalFloors b)) :
    Complete A 5 (searchFive b) := by
  let l := fun r => Nat.pow 2 (finalFloors b r)
  have hm := rect3_mono (l 1) (l 2) (l 3)
  have hc : Complete A 4 (rect4 (l 1) (l 2) (l 3) (l 4)) :=
    level_complete (j := 3) ctx (by decide) (rect3_complete ctx) hm
  exact level_complete (j := 4) ctx (by decide) hc (level_mono hm (l 4))

noncomputable def scanFourth (b a lo hi : Nat) :=
  levelK (searchFive b) (Nat.pow 2 lo) (Nat.pow 2 hi) (maskThree b a) false

abbrev fourthInterval (b a lo hi : Nat) := Region (finalFloors b) 5 (maskThree b a) lo hi

set_option maxRecDepth 6000 in
theorem checkedFourth (b a lo hi : Nat) (h : Holds (scanFourth b a lo hi = false)) :
    fourthInterval b a lo hi := Region.checked _ finalFiveComplete (finalFiveMono b) h.out

abbrev thirdInterval (b lo hi : Nat) := Region (finalFloors b) 6 (PairMask b) lo hi

theorem coverThird (b a : Nat) (h : fourthInterval b a (finalFloors b 6) a) :
    thirdInterval b a (a+1) := Region.child (by decide) h

end OMA.SumDistinct9.N159

namespace OMA.SumDistinct9.N159

noncomputable def searchFour (b : Nat) :=
  rect4 (Nat.pow 2 (finalFloors b 1)) (Nat.pow 2 (finalFloors b 2))
    (Nat.pow 2 (finalFloors b 3)) (Nat.pow 2 (finalFloors b 4))

noncomputable def scanFifth (b a d lo hi : Nat) :=
  levelK (searchFour b) (Nat.pow 2 lo) (Nat.pow 2 hi) (fcommon (maskThree b a) (Nat.pow 2 d)) false

abbrev fifthInterval (b a d lo hi : Nat) :=
  Region (finalFloors b) 4 (fcommon (maskThree b a) (Nat.pow 2 d)) lo hi

set_option maxRecDepth 6000 in
theorem checkedFifth (b a d lo hi : Nat) (h : Holds (scanFifth b a d lo hi = false)) :
    fifthInterval b a d lo hi := by
  let l := fun r => Nat.pow 2 (finalFloors b r)
  have hm := rect3_mono (l 1) (l 2) (l 3)
  refine Region.checked (searchFour b) ?_ (level_mono hm (l 4)) h.out
  intro A ctx
  exact level_complete (j := 3) ctx (by decide) (rect3_complete ctx) hm

theorem coverFourth (b a d : Nat) (h : fifthInterval b a d (finalFloors b 5) d) :
    fourthInterval b a d (d+1) := Region.child (by decide) h

end OMA.SumDistinct9.N159

namespace OMA.SumDistinct9.N159

set_option maxRecDepth 100000 in
private def p156_131_0 : Holds (scanFourth 156 131 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_131_1 : Holds (scanFourth 156 131 127 131 = false) := ⟨by decide +kernel⟩
theorem fixed156_131 : thirdInterval 156 131 132 :=
  coverThird 156 131 (Region.join (checkedFourth 156 131 118 127 p156_131_0) (checkedFourth 156 131 127 131 p156_131_1))

set_option maxRecDepth 100000 in
private def p156_132_0 : Holds (scanFourth 156 132 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_132_1 : Holds (scanFourth 156 132 127 132 = false) := ⟨by decide +kernel⟩
theorem fixed156_132 : thirdInterval 156 132 133 :=
  coverThird 156 132 (Region.join (checkedFourth 156 132 118 127 p156_132_0) (checkedFourth 156 132 127 132 p156_132_1))

set_option maxRecDepth 100000 in
private def p156_133_0 : Holds (scanFourth 156 133 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_133_1 : Holds (scanFourth 156 133 127 133 = false) := ⟨by decide +kernel⟩
theorem fixed156_133 : thirdInterval 156 133 134 :=
  coverThird 156 133 (Region.join (checkedFourth 156 133 118 127 p156_133_0) (checkedFourth 156 133 127 133 p156_133_1))

set_option maxRecDepth 100000 in
private def p156_134_0 : Holds (scanFourth 156 134 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_134_1 : Holds (scanFourth 156 134 126 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_134_2 : Holds (scanFourth 156 134 133 134 = false) := ⟨by decide +kernel⟩
theorem fixed156_134 : thirdInterval 156 134 135 :=
  coverThird 156 134 (Region.join (checkedFourth 156 134 118 126 p156_134_0) (Region.join (checkedFourth 156 134 126 133 p156_134_1) (checkedFourth 156 134 133 134 p156_134_2)))

set_option maxRecDepth 100000 in
private def p156_135_0 : Holds (scanFourth 156 135 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_135_1 : Holds (scanFourth 156 135 127 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_135_2 : Holds (scanFourth 156 135 134 135 = false) := ⟨by decide +kernel⟩
theorem fixed156_135 : thirdInterval 156 135 136 :=
  coverThird 156 135 (Region.join (checkedFourth 156 135 118 127 p156_135_0) (Region.join (checkedFourth 156 135 127 134 p156_135_1) (checkedFourth 156 135 134 135 p156_135_2)))

set_option maxRecDepth 100000 in
private def p156_136_0 : Holds (scanFourth 156 136 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_136_1 : Holds (scanFourth 156 136 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_136_2 : Holds (scanFourth 156 136 132 136 = false) := ⟨by decide +kernel⟩
theorem fixed156_136 : thirdInterval 156 136 137 :=
  coverThird 156 136 (Region.join (checkedFourth 156 136 118 126 p156_136_0) (Region.join (checkedFourth 156 136 126 132 p156_136_1) (checkedFourth 156 136 132 136 p156_136_2)))

set_option maxRecDepth 100000 in
private def p156_137_0 : Holds (scanFourth 156 137 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_137_1 : Holds (scanFourth 156 137 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_137_2 : Holds (scanFourth 156 137 132 137 = false) := ⟨by decide +kernel⟩
theorem fixed156_137 : thirdInterval 156 137 138 :=
  coverThird 156 137 (Region.join (checkedFourth 156 137 118 126 p156_137_0) (Region.join (checkedFourth 156 137 126 132 p156_137_1) (checkedFourth 156 137 132 137 p156_137_2)))

set_option maxRecDepth 100000 in
private def p156_138_0 : Holds (scanFourth 156 138 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_138_1 : Holds (scanFourth 156 138 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_138_2 : Holds (scanFourth 156 138 132 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_138_3 : Holds (scanFourth 156 138 137 138 = false) := ⟨by decide +kernel⟩
theorem fixed156_138 : thirdInterval 156 138 139 :=
  coverThird 156 138 (Region.join (Region.join (checkedFourth 156 138 118 126 p156_138_0) (checkedFourth 156 138 126 132 p156_138_1)) (Region.join (checkedFourth 156 138 132 137 p156_138_2) (checkedFourth 156 138 137 138 p156_138_3)))

set_option maxRecDepth 100000 in
private def p156_139_0 : Holds (scanFourth 156 139 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_139_1 : Holds (scanFourth 156 139 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_139_2 : Holds (scanFourth 156 139 132 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_139_3 : Holds (scanFourth 156 139 137 139 = false) := ⟨by decide +kernel⟩
theorem fixed156_139 : thirdInterval 156 139 140 :=
  coverThird 156 139 (Region.join (Region.join (checkedFourth 156 139 118 126 p156_139_0) (checkedFourth 156 139 126 132 p156_139_1)) (Region.join (checkedFourth 156 139 132 137 p156_139_2) (checkedFourth 156 139 137 139 p156_139_3)))

set_option maxRecDepth 100000 in
private def p156_140_0 : Holds (scanFourth 156 140 118 125 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_140_1 : Holds (scanFourth 156 140 125 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_140_2 : Holds (scanFourth 156 140 131 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_140_3 : Holds (scanFourth 156 140 135 140 = false) := ⟨by decide +kernel⟩
theorem fixed156_140 : thirdInterval 156 140 141 :=
  coverThird 156 140 (Region.join (Region.join (checkedFourth 156 140 118 125 p156_140_0) (checkedFourth 156 140 125 131 p156_140_1)) (Region.join (checkedFourth 156 140 131 135 p156_140_2) (checkedFourth 156 140 135 140 p156_140_3)))

set_option maxRecDepth 100000 in
private def p156_141_0 : Holds (scanFourth 156 141 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_141_1 : Holds (scanFourth 156 141 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_141_2 : Holds (scanFourth 156 141 132 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_141_3 : Holds (scanFourth 156 141 137 141 = false) := ⟨by decide +kernel⟩
theorem fixed156_141 : thirdInterval 156 141 142 :=
  coverThird 156 141 (Region.join (Region.join (checkedFourth 156 141 118 126 p156_141_0) (checkedFourth 156 141 126 132 p156_141_1)) (Region.join (checkedFourth 156 141 132 137 p156_141_2) (checkedFourth 156 141 137 141 p156_141_3)))

set_option maxRecDepth 100000 in
private def p156_142_0 : Holds (scanFourth 156 142 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_142_1 : Holds (scanFourth 156 142 126 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_142_2 : Holds (scanFourth 156 142 131 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_142_3 : Holds (scanFourth 156 142 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_142_4 : Holds (scanFourth 156 142 140 142 = false) := ⟨by decide +kernel⟩
theorem fixed156_142 : thirdInterval 156 142 143 :=
  coverThird 156 142 (Region.join (Region.join (checkedFourth 156 142 118 126 p156_142_0) (checkedFourth 156 142 126 131 p156_142_1)) (Region.join (checkedFourth 156 142 131 136 p156_142_2) (Region.join (checkedFourth 156 142 136 140 p156_142_3) (checkedFourth 156 142 140 142 p156_142_4))))

set_option maxRecDepth 100000 in
private def p156_143_0 : Holds (scanFourth 156 143 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_143_1 : Holds (scanFourth 156 143 127 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_143_2 : Holds (scanFourth 156 143 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_143_3 : Holds (scanFourth 156 143 136 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_143_4 : Holds (scanFourth 156 143 141 143 = false) := ⟨by decide +kernel⟩
theorem fixed156_143 : thirdInterval 156 143 144 :=
  coverThird 156 143 (Region.join (Region.join (checkedFourth 156 143 118 127 p156_143_0) (checkedFourth 156 143 127 132 p156_143_1)) (Region.join (checkedFourth 156 143 132 136 p156_143_2) (Region.join (checkedFourth 156 143 136 141 p156_143_3) (checkedFourth 156 143 141 143 p156_143_4))))

set_option maxRecDepth 100000 in
private def p156_144_0 : Holds (scanFourth 156 144 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_144_1 : Holds (scanFourth 156 144 127 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_144_2 : Holds (scanFourth 156 144 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_144_3 : Holds (scanFourth 156 144 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_144_4 : Holds (scanFourth 156 144 140 144 = false) := ⟨by decide +kernel⟩
theorem fixed156_144 : thirdInterval 156 144 145 :=
  coverThird 156 144 (Region.join (Region.join (checkedFourth 156 144 118 127 p156_144_0) (checkedFourth 156 144 127 132 p156_144_1)) (Region.join (checkedFourth 156 144 132 136 p156_144_2) (Region.join (checkedFourth 156 144 136 140 p156_144_3) (checkedFourth 156 144 140 144 p156_144_4))))

set_option maxRecDepth 100000 in
private def p156_145_0 : Holds (scanFourth 156 145 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_145_1 : Holds (scanFourth 156 145 127 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_145_2 : Holds (scanFourth 156 145 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_145_3 : Holds (scanFourth 156 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_145_4 : Holds (scanFourth 156 145 139 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_145_5 : Holds (scanFourth 156 145 143 145 = false) := ⟨by decide +kernel⟩
theorem fixed156_145 : thirdInterval 156 145 146 :=
  coverThird 156 145 (Region.join (Region.join (checkedFourth 156 145 118 127 p156_145_0) (Region.join (checkedFourth 156 145 127 132 p156_145_1) (checkedFourth 156 145 132 136 p156_145_2))) (Region.join (checkedFourth 156 145 136 139 p156_145_3) (Region.join (checkedFourth 156 145 139 143 p156_145_4) (checkedFourth 156 145 143 145 p156_145_5))))

set_option maxRecDepth 100000 in
private def p156_146_0 : Holds (scanFourth 156 146 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_146_1 : Holds (scanFourth 156 146 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_146_2 : Holds (scanFourth 156 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_146_3 : Holds (scanFourth 156 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_146_4 : Holds (scanFourth 156 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_146_5 : Holds (scanFourth 156 146 142 146 = false) := ⟨by decide +kernel⟩
theorem fixed156_146 : thirdInterval 156 146 147 :=
  coverThird 156 146 (Region.join (Region.join (checkedFourth 156 146 118 127 p156_146_0) (Region.join (checkedFourth 156 146 127 133 p156_146_1) (checkedFourth 156 146 133 136 p156_146_2))) (Region.join (checkedFourth 156 146 136 139 p156_146_3) (Region.join (checkedFourth 156 146 139 142 p156_146_4) (checkedFourth 156 146 142 146 p156_146_5))))

set_option maxRecDepth 100000 in
private def p156_147_0 : Holds (scanFourth 156 147 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_147_1 : Holds (scanFourth 156 147 128 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_147_2 : Holds (scanFourth 156 147 134 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_147_3 : Holds (scanFourth 156 147 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_147_4 : Holds (scanFourth 156 147 141 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_147_5 : Holds (scanFourth 156 147 145 147 = false) := ⟨by decide +kernel⟩
theorem fixed156_147 : thirdInterval 156 147 148 :=
  coverThird 156 147 (Region.join (Region.join (checkedFourth 156 147 118 128 p156_147_0) (Region.join (checkedFourth 156 147 128 134 p156_147_1) (checkedFourth 156 147 134 138 p156_147_2))) (Region.join (checkedFourth 156 147 138 141 p156_147_3) (Region.join (checkedFourth 156 147 141 145 p156_147_4) (checkedFourth 156 147 145 147 p156_147_5))))

set_option maxRecDepth 100000 in
private def p156_148_0 : Holds (scanFourth 156 148 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_148_1 : Holds (scanFourth 156 148 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_148_2 : Holds (scanFourth 156 148 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_148_3 : Holds (scanFourth 156 148 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_148_4 : Holds (scanFourth 156 148 139 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_148_5 : Holds (scanFourth 156 148 141 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_148_6 : Holds (scanFourth 156 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_148_7 : Holds (scanFourth 156 148 146 148 = false) := ⟨by decide +kernel⟩
theorem fixed156_148 : thirdInterval 156 148 149 :=
  coverThird 156 148 (Region.join (Region.join (Region.join (checkedFourth 156 148 118 126 p156_148_0) (checkedFourth 156 148 126 132 p156_148_1)) (Region.join (checkedFourth 156 148 132 136 p156_148_2) (checkedFourth 156 148 136 139 p156_148_3))) (Region.join (Region.join (checkedFourth 156 148 139 141 p156_148_4) (checkedFourth 156 148 141 143 p156_148_5)) (Region.join (checkedFourth 156 148 143 146 p156_148_6) (checkedFourth 156 148 146 148 p156_148_7))))

set_option maxRecDepth 100000 in
private def p156_149_0 : Holds (scanFourth 156 149 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_149_1 : Holds (scanFourth 156 149 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_149_2 : Holds (scanFourth 156 149 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_149_3 : Holds (scanFourth 156 149 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_149_4 : Holds (scanFourth 156 149 140 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_149_5 : Holds (scanFourth 156 149 142 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_149_6 : Holds (scanFourth 156 149 144 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_149_7 : Holds (scanFourth 156 149 147 149 = false) := ⟨by decide +kernel⟩
theorem fixed156_149 : thirdInterval 156 149 150 :=
  coverThird 156 149 (Region.join (Region.join (Region.join (checkedFourth 156 149 118 127 p156_149_0) (checkedFourth 156 149 127 133 p156_149_1)) (Region.join (checkedFourth 156 149 133 137 p156_149_2) (checkedFourth 156 149 137 140 p156_149_3))) (Region.join (Region.join (checkedFourth 156 149 140 142 p156_149_4) (checkedFourth 156 149 142 144 p156_149_5)) (Region.join (checkedFourth 156 149 144 147 p156_149_6) (checkedFourth 156 149 147 149 p156_149_7))))

set_option maxRecDepth 100000 in
private def p156_150_0 : Holds (scanFourth 156 150 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_150_1 : Holds (scanFourth 156 150 128 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_150_2 : Holds (scanFourth 156 150 134 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_150_3 : Holds (scanFourth 156 150 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_150_4 : Holds (scanFourth 156 150 142 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_150_5 : Holds (scanFourth 156 150 144 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_150_6 : Holds (scanFourth 156 150 146 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_150_7 : Holds (scanFourth 156 150 149 150 = false) := ⟨by decide +kernel⟩
theorem fixed156_150 : thirdInterval 156 150 151 :=
  coverThird 156 150 (Region.join (Region.join (Region.join (checkedFourth 156 150 118 128 p156_150_0) (checkedFourth 156 150 128 134 p156_150_1)) (Region.join (checkedFourth 156 150 134 139 p156_150_2) (checkedFourth 156 150 139 142 p156_150_3))) (Region.join (Region.join (checkedFourth 156 150 142 144 p156_150_4) (checkedFourth 156 150 144 146 p156_150_5)) (Region.join (checkedFourth 156 150 146 149 p156_150_6) (checkedFourth 156 150 149 150 p156_150_7))))

set_option maxRecDepth 100000 in
private def p156_151_0 : Holds (scanFourth 156 151 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_1 : Holds (scanFourth 156 151 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_2 : Holds (scanFourth 156 151 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_3 : Holds (scanFourth 156 151 137 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_4 : Holds (scanFourth 156 151 141 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_5 : Holds (scanFourth 156 151 143 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_6 : Holds (scanFourth 156 151 145 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_7 : Holds (scanFourth 156 151 146 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_8 : Holds (scanFourth 156 151 147 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_151_9 : Holds (scanFourth 156 151 150 151 = false) := ⟨by decide +kernel⟩
theorem fixed156_151 : thirdInterval 156 151 152 :=
  coverThird 156 151 (Region.join (Region.join (Region.join (checkedFourth 156 151 118 127 p156_151_0) (checkedFourth 156 151 127 133 p156_151_1)) (Region.join (checkedFourth 156 151 133 137 p156_151_2) (Region.join (checkedFourth 156 151 137 141 p156_151_3) (checkedFourth 156 151 141 143 p156_151_4)))) (Region.join (Region.join (checkedFourth 156 151 143 145 p156_151_5) (checkedFourth 156 151 145 146 p156_151_6)) (Region.join (checkedFourth 156 151 146 147 p156_151_7) (Region.join (checkedFourth 156 151 147 150 p156_151_8) (checkedFourth 156 151 150 151 p156_151_9)))))

set_option maxRecDepth 100000 in
private def p156_152_0 : Holds (scanFourth 156 152 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_1 : Holds (scanFourth 156 152 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_2 : Holds (scanFourth 156 152 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_3 : Holds (scanFourth 156 152 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_4 : Holds (scanFourth 156 152 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_5 : Holds (scanFourth 156 152 143 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_6 : Holds (scanFourth 156 152 145 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_7 : Holds (scanFourth 156 152 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_8 : Holds (scanFourth 156 152 148 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_152_9 : Holds (scanFourth 156 152 150 152 = false) := ⟨by decide +kernel⟩
theorem fixed156_152 : thirdInterval 156 152 153 :=
  coverThird 156 152 (Region.join (Region.join (Region.join (checkedFourth 156 152 118 126 p156_152_0) (checkedFourth 156 152 126 132 p156_152_1)) (Region.join (checkedFourth 156 152 132 136 p156_152_2) (Region.join (checkedFourth 156 152 136 140 p156_152_3) (checkedFourth 156 152 140 143 p156_152_4)))) (Region.join (Region.join (checkedFourth 156 152 143 145 p156_152_5) (checkedFourth 156 152 145 146 p156_152_6)) (Region.join (checkedFourth 156 152 146 148 p156_152_7) (Region.join (checkedFourth 156 152 148 150 p156_152_8) (checkedFourth 156 152 150 152 p156_152_9)))))

set_option maxRecDepth 100000 in
private def p156_153_0 : Holds (scanFourth 156 153 118 123 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_1 : Holds (scanFourth 156 153 123 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_2 : Holds (scanFourth 156 153 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_3 : Holds (scanFourth 156 153 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_4 : Holds (scanFourth 156 153 133 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_5 : Holds (scanFourth 156 153 135 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_6 : Holds (scanFourth 156 153 137 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_7 : Holds (scanFourth 156 153 139 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_8 : Holds (scanFourth 156 153 140 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_9 : Holds (scanFourth 156 153 142 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_10 : Holds (scanFourth 156 153 143 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_11 : Holds (scanFourth 156 153 144 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_12 : Holds (scanFourth 156 153 145 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_13 : Holds (scanFourth 156 153 146 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_14_90 : Holds (scanFifth 156 153 147 90 108 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_14_108 : Holds (scanFifth 156 153 147 108 124 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_14_124 : Holds (scanFifth 156 153 147 124 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_14_135 : Holds (scanFifth 156 153 147 135 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_14_143 : Holds (scanFifth 156 153 147 143 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_15 : Holds (scanFourth 156 153 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_16 : Holds (scanFourth 156 153 149 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_17 : Holds (scanFourth 156 153 151 152 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_153_18 : Holds (scanFourth 156 153 152 153 = false) := ⟨by decide +kernel⟩
theorem fixed156_153 : thirdInterval 156 153 154 :=
  coverThird 156 153 (Region.join (Region.join (Region.join (Region.join (checkedFourth 156 153 118 123 p156_153_0) (checkedFourth 156 153 123 127 p156_153_1)) (Region.join (checkedFourth 156 153 127 130 p156_153_2) (checkedFourth 156 153 130 133 p156_153_3))) (Region.join (Region.join (checkedFourth 156 153 133 135 p156_153_4) (checkedFourth 156 153 135 137 p156_153_5)) (Region.join (checkedFourth 156 153 137 139 p156_153_6) (Region.join (checkedFourth 156 153 139 140 p156_153_7) (checkedFourth 156 153 140 142 p156_153_8))))) (Region.join (Region.join (Region.join (checkedFourth 156 153 142 143 p156_153_9) (checkedFourth 156 153 143 144 p156_153_10)) (Region.join (checkedFourth 156 153 144 145 p156_153_11) (Region.join (checkedFourth 156 153 145 146 p156_153_12) (checkedFourth 156 153 146 147 p156_153_13)))) (Region.join (Region.join (coverFourth 156 153 147 (Region.join (Region.join (checkedFifth 156 153 147 90 108 p156_153_14_90) (checkedFifth 156 153 147 108 124 p156_153_14_108)) (Region.join (checkedFifth 156 153 147 124 135 p156_153_14_124) (Region.join (checkedFifth 156 153 147 135 143 p156_153_14_135) (checkedFifth 156 153 147 143 147 p156_153_14_143))))) (checkedFourth 156 153 148 149 p156_153_15)) (Region.join (checkedFourth 156 153 149 151 p156_153_16) (Region.join (checkedFourth 156 153 151 152 p156_153_17) (checkedFourth 156 153 152 153 p156_153_18))))))

set_option maxRecDepth 100000 in
private def p156_154_0 : Holds (scanFourth 156 154 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_1 : Holds (scanFourth 156 154 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_2 : Holds (scanFourth 156 154 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_3 : Holds (scanFourth 156 154 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_4 : Holds (scanFourth 156 154 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_5 : Holds (scanFourth 156 154 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_6 : Holds (scanFourth 156 154 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_7 : Holds (scanFourth 156 154 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_8 : Holds (scanFourth 156 154 149 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_9 : Holds (scanFourth 156 154 150 152 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_10 : Holds (scanFourth 156 154 152 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_154_11 : Holds (scanFourth 156 154 153 154 = false) := ⟨by decide +kernel⟩
theorem fixed156_154 : thirdInterval 156 154 155 :=
  coverThird 156 154 (Region.join (Region.join (Region.join (checkedFourth 156 154 118 126 p156_154_0) (Region.join (checkedFourth 156 154 126 132 p156_154_1) (checkedFourth 156 154 132 136 p156_154_2))) (Region.join (checkedFourth 156 154 136 140 p156_154_3) (Region.join (checkedFourth 156 154 140 143 p156_154_4) (checkedFourth 156 154 143 146 p156_154_5)))) (Region.join (Region.join (checkedFourth 156 154 146 148 p156_154_6) (Region.join (checkedFourth 156 154 148 149 p156_154_7) (checkedFourth 156 154 149 150 p156_154_8))) (Region.join (checkedFourth 156 154 150 152 p156_154_9) (Region.join (checkedFourth 156 154 152 153 p156_154_10) (checkedFourth 156 154 153 154 p156_154_11)))))

set_option maxRecDepth 100000 in
private def p156_155_0 : Holds (scanFourth 156 155 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_1 : Holds (scanFourth 156 155 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_2 : Holds (scanFourth 156 155 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_3 : Holds (scanFourth 156 155 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_4 : Holds (scanFourth 156 155 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_5 : Holds (scanFourth 156 155 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_6 : Holds (scanFourth 156 155 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_7 : Holds (scanFourth 156 155 148 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_8 : Holds (scanFourth 156 155 150 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_9 : Holds (scanFourth 156 155 151 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_10 : Holds (scanFourth 156 155 153 154 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p156_155_11 : Holds (scanFourth 156 155 154 155 = false) := ⟨by decide +kernel⟩
theorem fixed156_155 : thirdInterval 156 155 156 :=
  coverThird 156 155 (Region.join (Region.join (Region.join (checkedFourth 156 155 118 127 p156_155_0) (Region.join (checkedFourth 156 155 127 133 p156_155_1) (checkedFourth 156 155 133 137 p156_155_2))) (Region.join (checkedFourth 156 155 137 140 p156_155_3) (Region.join (checkedFourth 156 155 140 143 p156_155_4) (checkedFourth 156 155 143 146 p156_155_5)))) (Region.join (Region.join (checkedFourth 156 155 146 148 p156_155_6) (Region.join (checkedFourth 156 155 148 150 p156_155_7) (checkedFourth 156 155 150 151 p156_155_8))) (Region.join (checkedFourth 156 155 151 153 p156_155_9) (Region.join (checkedFourth 156 155 153 154 p156_155_10) (checkedFourth 156 155 154 155 p156_155_11)))))

theorem reject156 : PairRejection 156 (finalFloors 156) :=
  Region.start (Region.join (Region.join (Region.join (Region.join fixed156_131 (Region.join fixed156_132 fixed156_133)) (Region.join fixed156_134 (Region.join fixed156_135 fixed156_136))) (Region.join (Region.join fixed156_137 (Region.join fixed156_138 fixed156_139)) (Region.join fixed156_140 (Region.join fixed156_141 fixed156_142)))) (Region.join (Region.join (Region.join fixed156_143 (Region.join fixed156_144 fixed156_145)) (Region.join fixed156_146 (Region.join fixed156_147 fixed156_148))) (Region.join (Region.join fixed156_149 (Region.join fixed156_150 fixed156_151)) (Region.join (Region.join fixed156_152 fixed156_153) (Region.join fixed156_154 fixed156_155)))))

set_option maxRecDepth 100000 in
private def p157_131_0 : Holds (scanFourth 157 131 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_131_1 : Holds (scanFourth 157 131 128 131 = false) := ⟨by decide +kernel⟩
theorem fixed157_131 : thirdInterval 157 131 132 :=
  coverThird 157 131 (Region.join (checkedFourth 157 131 118 128 p157_131_0) (checkedFourth 157 131 128 131 p157_131_1))

set_option maxRecDepth 100000 in
private def p157_132_0 : Holds (scanFourth 157 132 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_132_1 : Holds (scanFourth 157 132 127 132 = false) := ⟨by decide +kernel⟩
theorem fixed157_132 : thirdInterval 157 132 133 :=
  coverThird 157 132 (Region.join (checkedFourth 157 132 118 127 p157_132_0) (checkedFourth 157 132 127 132 p157_132_1))

set_option maxRecDepth 100000 in
private def p157_133_0 : Holds (scanFourth 157 133 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_133_1 : Holds (scanFourth 157 133 128 133 = false) := ⟨by decide +kernel⟩
theorem fixed157_133 : thirdInterval 157 133 134 :=
  coverThird 157 133 (Region.join (checkedFourth 157 133 118 128 p157_133_0) (checkedFourth 157 133 128 133 p157_133_1))

set_option maxRecDepth 100000 in
private def p157_134_0 : Holds (scanFourth 157 134 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_134_1 : Holds (scanFourth 157 134 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_134_2 : Holds (scanFourth 157 134 133 134 = false) := ⟨by decide +kernel⟩
theorem fixed157_134 : thirdInterval 157 134 135 :=
  coverThird 157 134 (Region.join (checkedFourth 157 134 118 127 p157_134_0) (Region.join (checkedFourth 157 134 127 133 p157_134_1) (checkedFourth 157 134 133 134 p157_134_2)))

set_option maxRecDepth 100000 in
private def p157_135_0 : Holds (scanFourth 157 135 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_135_1 : Holds (scanFourth 157 135 127 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_135_2 : Holds (scanFourth 157 135 134 135 = false) := ⟨by decide +kernel⟩
theorem fixed157_135 : thirdInterval 157 135 136 :=
  coverThird 157 135 (Region.join (checkedFourth 157 135 118 127 p157_135_0) (Region.join (checkedFourth 157 135 127 134 p157_135_1) (checkedFourth 157 135 134 135 p157_135_2)))

set_option maxRecDepth 100000 in
private def p157_136_0 : Holds (scanFourth 157 136 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_136_1 : Holds (scanFourth 157 136 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_136_2 : Holds (scanFourth 157 136 133 136 = false) := ⟨by decide +kernel⟩
theorem fixed157_136 : thirdInterval 157 136 137 :=
  coverThird 157 136 (Region.join (checkedFourth 157 136 118 127 p157_136_0) (Region.join (checkedFourth 157 136 127 133 p157_136_1) (checkedFourth 157 136 133 136 p157_136_2)))

set_option maxRecDepth 100000 in
private def p157_137_0 : Holds (scanFourth 157 137 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_137_1 : Holds (scanFourth 157 137 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_137_2 : Holds (scanFourth 157 137 133 137 = false) := ⟨by decide +kernel⟩
theorem fixed157_137 : thirdInterval 157 137 138 :=
  coverThird 157 137 (Region.join (checkedFourth 157 137 118 127 p157_137_0) (Region.join (checkedFourth 157 137 127 133 p157_137_1) (checkedFourth 157 137 133 137 p157_137_2)))

set_option maxRecDepth 100000 in
private def p157_138_0 : Holds (scanFourth 157 138 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_138_1 : Holds (scanFourth 157 138 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_138_2 : Holds (scanFourth 157 138 132 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_138_3 : Holds (scanFourth 157 138 137 138 = false) := ⟨by decide +kernel⟩
theorem fixed157_138 : thirdInterval 157 138 139 :=
  coverThird 157 138 (Region.join (Region.join (checkedFourth 157 138 118 126 p157_138_0) (checkedFourth 157 138 126 132 p157_138_1)) (Region.join (checkedFourth 157 138 132 137 p157_138_2) (checkedFourth 157 138 137 138 p157_138_3)))

set_option maxRecDepth 100000 in
private def p157_139_0 : Holds (scanFourth 157 139 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_139_1 : Holds (scanFourth 157 139 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_139_2 : Holds (scanFourth 157 139 132 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_139_3 : Holds (scanFourth 157 139 138 139 = false) := ⟨by decide +kernel⟩
theorem fixed157_139 : thirdInterval 157 139 140 :=
  coverThird 157 139 (Region.join (Region.join (checkedFourth 157 139 118 126 p157_139_0) (checkedFourth 157 139 126 132 p157_139_1)) (Region.join (checkedFourth 157 139 132 138 p157_139_2) (checkedFourth 157 139 138 139 p157_139_3)))

set_option maxRecDepth 100000 in
private def p157_140_0 : Holds (scanFourth 157 140 118 125 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_140_1 : Holds (scanFourth 157 140 125 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_140_2 : Holds (scanFourth 157 140 131 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_140_3 : Holds (scanFourth 157 140 136 140 = false) := ⟨by decide +kernel⟩
theorem fixed157_140 : thirdInterval 157 140 141 :=
  coverThird 157 140 (Region.join (Region.join (checkedFourth 157 140 118 125 p157_140_0) (checkedFourth 157 140 125 131 p157_140_1)) (Region.join (checkedFourth 157 140 131 136 p157_140_2) (checkedFourth 157 140 136 140 p157_140_3)))

set_option maxRecDepth 100000 in
private def p157_141_0 : Holds (scanFourth 157 141 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_141_1 : Holds (scanFourth 157 141 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_141_2 : Holds (scanFourth 157 141 132 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_141_3 : Holds (scanFourth 157 141 137 141 = false) := ⟨by decide +kernel⟩
theorem fixed157_141 : thirdInterval 157 141 142 :=
  coverThird 157 141 (Region.join (Region.join (checkedFourth 157 141 118 126 p157_141_0) (checkedFourth 157 141 126 132 p157_141_1)) (Region.join (checkedFourth 157 141 132 137 p157_141_2) (checkedFourth 157 141 137 141 p157_141_3)))

set_option maxRecDepth 100000 in
private def p157_142_0 : Holds (scanFourth 157 142 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_142_1 : Holds (scanFourth 157 142 126 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_142_2 : Holds (scanFourth 157 142 131 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_142_3 : Holds (scanFourth 157 142 136 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_142_4 : Holds (scanFourth 157 142 141 142 = false) := ⟨by decide +kernel⟩
theorem fixed157_142 : thirdInterval 157 142 143 :=
  coverThird 157 142 (Region.join (Region.join (checkedFourth 157 142 118 126 p157_142_0) (checkedFourth 157 142 126 131 p157_142_1)) (Region.join (checkedFourth 157 142 131 136 p157_142_2) (Region.join (checkedFourth 157 142 136 141 p157_142_3) (checkedFourth 157 142 141 142 p157_142_4))))

set_option maxRecDepth 100000 in
private def p157_143_0 : Holds (scanFourth 157 143 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_143_1 : Holds (scanFourth 157 143 127 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_143_2 : Holds (scanFourth 157 143 132 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_143_3 : Holds (scanFourth 157 143 137 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_143_4 : Holds (scanFourth 157 143 142 143 = false) := ⟨by decide +kernel⟩
theorem fixed157_143 : thirdInterval 157 143 144 :=
  coverThird 157 143 (Region.join (Region.join (checkedFourth 157 143 118 127 p157_143_0) (checkedFourth 157 143 127 132 p157_143_1)) (Region.join (checkedFourth 157 143 132 137 p157_143_2) (Region.join (checkedFourth 157 143 137 142 p157_143_3) (checkedFourth 157 143 142 143 p157_143_4))))

set_option maxRecDepth 100000 in
private def p157_144_0 : Holds (scanFourth 157 144 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_144_1 : Holds (scanFourth 157 144 127 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_144_2 : Holds (scanFourth 157 144 131 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_144_3 : Holds (scanFourth 157 144 135 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_144_4 : Holds (scanFourth 157 144 139 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_144_5 : Holds (scanFourth 157 144 143 144 = false) := ⟨by decide +kernel⟩
theorem fixed157_144 : thirdInterval 157 144 145 :=
  coverThird 157 144 (Region.join (Region.join (checkedFourth 157 144 118 127 p157_144_0) (Region.join (checkedFourth 157 144 127 131 p157_144_1) (checkedFourth 157 144 131 135 p157_144_2))) (Region.join (checkedFourth 157 144 135 139 p157_144_3) (Region.join (checkedFourth 157 144 139 143 p157_144_4) (checkedFourth 157 144 143 144 p157_144_5))))

set_option maxRecDepth 100000 in
private def p157_145_0 : Holds (scanFourth 157 145 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_145_1 : Holds (scanFourth 157 145 128 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_145_2 : Holds (scanFourth 157 145 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_145_3 : Holds (scanFourth 157 145 137 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_145_4 : Holds (scanFourth 157 145 141 145 = false) := ⟨by decide +kernel⟩
theorem fixed157_145 : thirdInterval 157 145 146 :=
  coverThird 157 145 (Region.join (Region.join (checkedFourth 157 145 118 128 p157_145_0) (checkedFourth 157 145 128 133 p157_145_1)) (Region.join (checkedFourth 157 145 133 137 p157_145_2) (Region.join (checkedFourth 157 145 137 141 p157_145_3) (checkedFourth 157 145 141 145 p157_145_4))))

set_option maxRecDepth 100000 in
private def p157_146_0 : Holds (scanFourth 157 146 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_146_1 : Holds (scanFourth 157 146 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_146_2 : Holds (scanFourth 157 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_146_3 : Holds (scanFourth 157 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_146_4 : Holds (scanFourth 157 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_146_5 : Holds (scanFourth 157 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_146_6 : Holds (scanFourth 157 146 145 146 = false) := ⟨by decide +kernel⟩
theorem fixed157_146 : thirdInterval 157 146 147 :=
  coverThird 157 146 (Region.join (Region.join (checkedFourth 157 146 118 127 p157_146_0) (Region.join (checkedFourth 157 146 127 133 p157_146_1) (checkedFourth 157 146 133 136 p157_146_2))) (Region.join (Region.join (checkedFourth 157 146 136 139 p157_146_3) (checkedFourth 157 146 139 142 p157_146_4)) (Region.join (checkedFourth 157 146 142 145 p157_146_5) (checkedFourth 157 146 145 146 p157_146_6))))

set_option maxRecDepth 100000 in
private def p157_147_0 : Holds (scanFourth 157 147 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_147_1 : Holds (scanFourth 157 147 128 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_147_2 : Holds (scanFourth 157 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_147_3 : Holds (scanFourth 157 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_147_4 : Holds (scanFourth 157 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_147_5 : Holds (scanFourth 157 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_147_6 : Holds (scanFourth 157 147 146 147 = false) := ⟨by decide +kernel⟩
theorem fixed157_147 : thirdInterval 157 147 148 :=
  coverThird 157 147 (Region.join (Region.join (checkedFourth 157 147 118 128 p157_147_0) (Region.join (checkedFourth 157 147 128 134 p157_147_1) (checkedFourth 157 147 134 137 p157_147_2))) (Region.join (Region.join (checkedFourth 157 147 137 140 p157_147_3) (checkedFourth 157 147 140 143 p157_147_4)) (Region.join (checkedFourth 157 147 143 146 p157_147_5) (checkedFourth 157 147 146 147 p157_147_6))))

set_option maxRecDepth 100000 in
private def p157_148_0 : Holds (scanFourth 157 148 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_148_1 : Holds (scanFourth 157 148 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_148_2 : Holds (scanFourth 157 148 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_148_3 : Holds (scanFourth 157 148 137 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_148_4 : Holds (scanFourth 157 148 139 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_148_5 : Holds (scanFourth 157 148 141 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_148_6 : Holds (scanFourth 157 148 144 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_148_7 : Holds (scanFourth 157 148 147 148 = false) := ⟨by decide +kernel⟩
theorem fixed157_148 : thirdInterval 157 148 149 :=
  coverThird 157 148 (Region.join (Region.join (Region.join (checkedFourth 157 148 118 127 p157_148_0) (checkedFourth 157 148 127 133 p157_148_1)) (Region.join (checkedFourth 157 148 133 137 p157_148_2) (checkedFourth 157 148 137 139 p157_148_3))) (Region.join (Region.join (checkedFourth 157 148 139 141 p157_148_4) (checkedFourth 157 148 141 144 p157_148_5)) (Region.join (checkedFourth 157 148 144 147 p157_148_6) (checkedFourth 157 148 147 148 p157_148_7))))

set_option maxRecDepth 100000 in
private def p157_149_0 : Holds (scanFourth 157 149 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_149_1 : Holds (scanFourth 157 149 127 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_149_2 : Holds (scanFourth 157 149 134 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_149_3 : Holds (scanFourth 157 149 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_149_4 : Holds (scanFourth 157 149 141 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_149_5 : Holds (scanFourth 157 149 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_149_6 : Holds (scanFourth 157 149 146 149 = false) := ⟨by decide +kernel⟩
theorem fixed157_149 : thirdInterval 157 149 150 :=
  coverThird 157 149 (Region.join (Region.join (checkedFourth 157 149 118 127 p157_149_0) (Region.join (checkedFourth 157 149 127 134 p157_149_1) (checkedFourth 157 149 134 138 p157_149_2))) (Region.join (Region.join (checkedFourth 157 149 138 141 p157_149_3) (checkedFourth 157 149 141 143 p157_149_4)) (Region.join (checkedFourth 157 149 143 146 p157_149_5) (checkedFourth 157 149 146 149 p157_149_6))))

set_option maxRecDepth 100000 in
private def p157_150_0 : Holds (scanFourth 157 150 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_150_1 : Holds (scanFourth 157 150 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_150_2 : Holds (scanFourth 157 150 133 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_150_3 : Holds (scanFourth 157 150 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_150_4 : Holds (scanFourth 157 150 141 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_150_5 : Holds (scanFourth 157 150 143 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_150_6 : Holds (scanFourth 157 150 145 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_150_7 : Holds (scanFourth 157 150 147 150 = false) := ⟨by decide +kernel⟩
theorem fixed157_150 : thirdInterval 157 150 151 :=
  coverThird 157 150 (Region.join (Region.join (Region.join (checkedFourth 157 150 118 127 p157_150_0) (checkedFourth 157 150 127 133 p157_150_1)) (Region.join (checkedFourth 157 150 133 138 p157_150_2) (checkedFourth 157 150 138 141 p157_150_3))) (Region.join (Region.join (checkedFourth 157 150 141 143 p157_150_4) (checkedFourth 157 150 143 145 p157_150_5)) (Region.join (checkedFourth 157 150 145 147 p157_150_6) (checkedFourth 157 150 147 150 p157_150_7))))

set_option maxRecDepth 100000 in
private def p157_151_0 : Holds (scanFourth 157 151 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_151_1 : Holds (scanFourth 157 151 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_151_2 : Holds (scanFourth 157 151 133 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_151_3 : Holds (scanFourth 157 151 138 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_151_4 : Holds (scanFourth 157 151 142 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_151_5 : Holds (scanFourth 157 151 144 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_151_6 : Holds (scanFourth 157 151 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_151_7 : Holds (scanFourth 157 151 148 151 = false) := ⟨by decide +kernel⟩
theorem fixed157_151 : thirdInterval 157 151 152 :=
  coverThird 157 151 (Region.join (Region.join (Region.join (checkedFourth 157 151 118 127 p157_151_0) (checkedFourth 157 151 127 133 p157_151_1)) (Region.join (checkedFourth 157 151 133 138 p157_151_2) (checkedFourth 157 151 138 142 p157_151_3))) (Region.join (Region.join (checkedFourth 157 151 142 144 p157_151_4) (checkedFourth 157 151 144 146 p157_151_5)) (Region.join (checkedFourth 157 151 146 148 p157_151_6) (checkedFourth 157 151 148 151 p157_151_7))))

set_option maxRecDepth 100000 in
private def p157_152_0 : Holds (scanFourth 157 152 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_1 : Holds (scanFourth 157 152 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_2 : Holds (scanFourth 157 152 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_3 : Holds (scanFourth 157 152 137 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_4 : Holds (scanFourth 157 152 141 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_5 : Holds (scanFourth 157 152 144 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_6 : Holds (scanFourth 157 152 146 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_7 : Holds (scanFourth 157 152 147 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_8 : Holds (scanFourth 157 152 148 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_152_9 : Holds (scanFourth 157 152 151 152 = false) := ⟨by decide +kernel⟩
theorem fixed157_152 : thirdInterval 157 152 153 :=
  coverThird 157 152 (Region.join (Region.join (Region.join (checkedFourth 157 152 118 127 p157_152_0) (checkedFourth 157 152 127 133 p157_152_1)) (Region.join (checkedFourth 157 152 133 137 p157_152_2) (Region.join (checkedFourth 157 152 137 141 p157_152_3) (checkedFourth 157 152 141 144 p157_152_4)))) (Region.join (Region.join (checkedFourth 157 152 144 146 p157_152_5) (checkedFourth 157 152 146 147 p157_152_6)) (Region.join (checkedFourth 157 152 147 148 p157_152_7) (Region.join (checkedFourth 157 152 148 151 p157_152_8) (checkedFourth 157 152 151 152 p157_152_9)))))

set_option maxRecDepth 100000 in
private def p157_153_0 : Holds (scanFourth 157 153 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_1 : Holds (scanFourth 157 153 128 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_2 : Holds (scanFourth 157 153 134 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_3 : Holds (scanFourth 157 153 139 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_4 : Holds (scanFourth 157 153 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_5 : Holds (scanFourth 157 153 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_6 : Holds (scanFourth 157 153 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_7 : Holds (scanFourth 157 153 149 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_153_8 : Holds (scanFourth 157 153 150 153 = false) := ⟨by decide +kernel⟩
theorem fixed157_153 : thirdInterval 157 153 154 :=
  coverThird 157 153 (Region.join (Region.join (Region.join (checkedFourth 157 153 118 128 p157_153_0) (checkedFourth 157 153 128 134 p157_153_1)) (Region.join (checkedFourth 157 153 134 139 p157_153_2) (checkedFourth 157 153 139 143 p157_153_3))) (Region.join (Region.join (checkedFourth 157 153 143 146 p157_153_4) (checkedFourth 157 153 146 148 p157_153_5)) (Region.join (checkedFourth 157 153 148 149 p157_153_6) (Region.join (checkedFourth 157 153 149 150 p157_153_7) (checkedFourth 157 153 150 153 p157_153_8)))))

set_option maxRecDepth 100000 in
private def p157_154_0 : Holds (scanFourth 157 154 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_1 : Holds (scanFourth 157 154 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_2 : Holds (scanFourth 157 154 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_3 : Holds (scanFourth 157 154 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_4 : Holds (scanFourth 157 154 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_5 : Holds (scanFourth 157 154 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_6 : Holds (scanFourth 157 154 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_7 : Holds (scanFourth 157 154 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_8 : Holds (scanFourth 157 154 149 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_9 : Holds (scanFourth 157 154 150 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_10 : Holds (scanFourth 157 154 151 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_154_11 : Holds (scanFourth 157 154 153 154 = false) := ⟨by decide +kernel⟩
theorem fixed157_154 : thirdInterval 157 154 155 :=
  coverThird 157 154 (Region.join (Region.join (Region.join (checkedFourth 157 154 118 127 p157_154_0) (Region.join (checkedFourth 157 154 127 133 p157_154_1) (checkedFourth 157 154 133 137 p157_154_2))) (Region.join (checkedFourth 157 154 137 140 p157_154_3) (Region.join (checkedFourth 157 154 140 143 p157_154_4) (checkedFourth 157 154 143 146 p157_154_5)))) (Region.join (Region.join (checkedFourth 157 154 146 148 p157_154_6) (Region.join (checkedFourth 157 154 148 149 p157_154_7) (checkedFourth 157 154 149 150 p157_154_8))) (Region.join (checkedFourth 157 154 150 151 p157_154_9) (Region.join (checkedFourth 157 154 151 153 p157_154_10) (checkedFourth 157 154 153 154 p157_154_11)))))

set_option maxRecDepth 100000 in
private def p157_155_0 : Holds (scanFourth 157 155 118 123 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_1 : Holds (scanFourth 157 155 123 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_2 : Holds (scanFourth 157 155 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_3 : Holds (scanFourth 157 155 130 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_4 : Holds (scanFourth 157 155 132 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_5 : Holds (scanFourth 157 155 134 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_6 : Holds (scanFourth 157 155 136 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_7 : Holds (scanFourth 157 155 138 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_8 : Holds (scanFourth 157 155 140 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_9 : Holds (scanFourth 157 155 142 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_10 : Holds (scanFourth 157 155 143 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_11 : Holds (scanFourth 157 155 144 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_12 : Holds (scanFourth 157 155 145 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_13 : Holds (scanFourth 157 155 146 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_14 : Holds (scanFourth 157 155 147 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_15 : Holds (scanFourth 157 155 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_16 : Holds (scanFourth 157 155 149 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_17 : Holds (scanFourth 157 155 150 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_18_90 : Holds (scanFifth 157 155 151 90 108 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_18_108 : Holds (scanFifth 157 155 151 108 124 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_18_124 : Holds (scanFifth 157 155 151 124 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_18_135 : Holds (scanFifth 157 155 151 135 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_18_143 : Holds (scanFifth 157 155 151 143 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_18_149 : Holds (scanFifth 157 155 151 149 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_19 : Holds (scanFourth 157 155 152 154 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_20_90 : Holds (scanFifth 157 155 154 90 108 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_20_108 : Holds (scanFifth 157 155 154 108 124 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_20_124 : Holds (scanFifth 157 155 154 124 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_20_135 : Holds (scanFifth 157 155 154 135 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_20_143 : Holds (scanFifth 157 155 154 143 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_20_149 : Holds (scanFifth 157 155 154 149 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_155_20_153 : Holds (scanFifth 157 155 154 153 154 = false) := ⟨by decide +kernel⟩
theorem fixed157_155 : thirdInterval 157 155 156 :=
  coverThird 157 155 (Region.join (Region.join (Region.join (Region.join (checkedFourth 157 155 118 123 p157_155_0) (checkedFourth 157 155 123 127 p157_155_1)) (Region.join (checkedFourth 157 155 127 130 p157_155_2) (Region.join (checkedFourth 157 155 130 132 p157_155_3) (checkedFourth 157 155 132 134 p157_155_4)))) (Region.join (Region.join (checkedFourth 157 155 134 136 p157_155_5) (checkedFourth 157 155 136 138 p157_155_6)) (Region.join (checkedFourth 157 155 138 140 p157_155_7) (Region.join (checkedFourth 157 155 140 142 p157_155_8) (checkedFourth 157 155 142 143 p157_155_9))))) (Region.join (Region.join (Region.join (checkedFourth 157 155 143 144 p157_155_10) (checkedFourth 157 155 144 145 p157_155_11)) (Region.join (checkedFourth 157 155 145 146 p157_155_12) (Region.join (checkedFourth 157 155 146 147 p157_155_13) (checkedFourth 157 155 147 148 p157_155_14)))) (Region.join (Region.join (checkedFourth 157 155 148 149 p157_155_15) (Region.join (checkedFourth 157 155 149 150 p157_155_16) (checkedFourth 157 155 150 151 p157_155_17))) (Region.join (coverFourth 157 155 151 (Region.join (Region.join (checkedFifth 157 155 151 90 108 p157_155_18_90) (Region.join (checkedFifth 157 155 151 108 124 p157_155_18_108) (checkedFifth 157 155 151 124 135 p157_155_18_124))) (Region.join (checkedFifth 157 155 151 135 143 p157_155_18_135) (Region.join (checkedFifth 157 155 151 143 149 p157_155_18_143) (checkedFifth 157 155 151 149 151 p157_155_18_149))))) (Region.join (checkedFourth 157 155 152 154 p157_155_19) (coverFourth 157 155 154 (Region.join (Region.join (checkedFifth 157 155 154 90 108 p157_155_20_90) (Region.join (checkedFifth 157 155 154 108 124 p157_155_20_108) (checkedFifth 157 155 154 124 135 p157_155_20_124))) (Region.join (Region.join (checkedFifth 157 155 154 135 143 p157_155_20_135) (checkedFifth 157 155 154 143 149 p157_155_20_143)) (Region.join (checkedFifth 157 155 154 149 153 p157_155_20_149) (checkedFifth 157 155 154 153 154 p157_155_20_153))))))))))

set_option maxRecDepth 100000 in
private def p157_156_0 : Holds (scanFourth 157 156 118 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_1 : Holds (scanFourth 157 156 128 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_2 : Holds (scanFourth 157 156 134 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_3 : Holds (scanFourth 157 156 139 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_4 : Holds (scanFourth 157 156 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_5 : Holds (scanFourth 157 156 146 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_6 : Holds (scanFourth 157 156 149 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_7 : Holds (scanFourth 157 156 151 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_8 : Holds (scanFourth 157 156 153 155 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_9_90 : Holds (scanFifth 157 156 155 90 108 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_9_108 : Holds (scanFifth 157 156 155 108 124 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_9_124 : Holds (scanFifth 157 156 155 124 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_9_135 : Holds (scanFifth 157 156 155 135 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_9_143 : Holds (scanFifth 157 156 155 143 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_9_149 : Holds (scanFifth 157 156 155 149 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p157_156_9_153 : Holds (scanFifth 157 156 155 153 155 = false) := ⟨by decide +kernel⟩
theorem fixed157_156 : thirdInterval 157 156 157 :=
  coverThird 157 156 (Region.join (Region.join (Region.join (checkedFourth 157 156 118 128 p157_156_0) (checkedFourth 157 156 128 134 p157_156_1)) (Region.join (checkedFourth 157 156 134 139 p157_156_2) (Region.join (checkedFourth 157 156 139 143 p157_156_3) (checkedFourth 157 156 143 146 p157_156_4)))) (Region.join (Region.join (checkedFourth 157 156 146 149 p157_156_5) (checkedFourth 157 156 149 151 p157_156_6)) (Region.join (checkedFourth 157 156 151 153 p157_156_7) (Region.join (checkedFourth 157 156 153 155 p157_156_8) (coverFourth 157 156 155 (Region.join (Region.join (checkedFifth 157 156 155 90 108 p157_156_9_90) (Region.join (checkedFifth 157 156 155 108 124 p157_156_9_108) (checkedFifth 157 156 155 124 135 p157_156_9_124))) (Region.join (Region.join (checkedFifth 157 156 155 135 143 p157_156_9_135) (checkedFifth 157 156 155 143 149 p157_156_9_143)) (Region.join (checkedFifth 157 156 155 149 153 p157_156_9_149) (checkedFifth 157 156 155 153 155 p157_156_9_153)))))))))

theorem reject157 : PairRejection 157 (finalFloors 157) :=
  Region.start (Region.join (Region.join (Region.join (Region.join fixed157_131 (Region.join fixed157_132 fixed157_133)) (Region.join fixed157_134 (Region.join fixed157_135 fixed157_136))) (Region.join (Region.join fixed157_137 (Region.join fixed157_138 fixed157_139)) (Region.join (Region.join fixed157_140 fixed157_141) (Region.join fixed157_142 fixed157_143)))) (Region.join (Region.join (Region.join fixed157_144 (Region.join fixed157_145 fixed157_146)) (Region.join fixed157_147 (Region.join fixed157_148 fixed157_149))) (Region.join (Region.join fixed157_150 (Region.join fixed157_151 fixed157_152)) (Region.join (Region.join fixed157_153 fixed157_154) (Region.join fixed157_155 fixed157_156)))))

set_option maxRecDepth 100000 in
private def p158_131_0 : Holds (scanFourth 158 131 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_131_1 : Holds (scanFourth 158 131 127 131 = false) := ⟨by decide +kernel⟩
theorem fixed158_131 : thirdInterval 158 131 132 :=
  coverThird 158 131 (Region.join (checkedFourth 158 131 118 127 p158_131_0) (checkedFourth 158 131 127 131 p158_131_1))

set_option maxRecDepth 100000 in
private def p158_132_0 : Holds (scanFourth 158 132 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_132_1 : Holds (scanFourth 158 132 127 132 = false) := ⟨by decide +kernel⟩
theorem fixed158_132 : thirdInterval 158 132 133 :=
  coverThird 158 132 (Region.join (checkedFourth 158 132 118 127 p158_132_0) (checkedFourth 158 132 127 132 p158_132_1))

set_option maxRecDepth 100000 in
private def p158_133_0 : Holds (scanFourth 158 133 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_133_1 : Holds (scanFourth 158 133 127 133 = false) := ⟨by decide +kernel⟩
theorem fixed158_133 : thirdInterval 158 133 134 :=
  coverThird 158 133 (Region.join (checkedFourth 158 133 118 127 p158_133_0) (checkedFourth 158 133 127 133 p158_133_1))

set_option maxRecDepth 100000 in
private def p158_134_0 : Holds (scanFourth 158 134 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_134_1 : Holds (scanFourth 158 134 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_134_2 : Holds (scanFourth 158 134 132 134 = false) := ⟨by decide +kernel⟩
theorem fixed158_134 : thirdInterval 158 134 135 :=
  coverThird 158 134 (Region.join (checkedFourth 158 134 118 126 p158_134_0) (Region.join (checkedFourth 158 134 126 132 p158_134_1) (checkedFourth 158 134 132 134 p158_134_2)))

set_option maxRecDepth 100000 in
private def p158_135_0 : Holds (scanFourth 158 135 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_135_1 : Holds (scanFourth 158 135 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_135_2 : Holds (scanFourth 158 135 133 135 = false) := ⟨by decide +kernel⟩
theorem fixed158_135 : thirdInterval 158 135 136 :=
  coverThird 158 135 (Region.join (checkedFourth 158 135 118 127 p158_135_0) (Region.join (checkedFourth 158 135 127 133 p158_135_1) (checkedFourth 158 135 133 135 p158_135_2)))

set_option maxRecDepth 100000 in
private def p158_136_0 : Holds (scanFourth 158 136 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_136_1 : Holds (scanFourth 158 136 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_136_2 : Holds (scanFourth 158 136 133 136 = false) := ⟨by decide +kernel⟩
theorem fixed158_136 : thirdInterval 158 136 137 :=
  coverThird 158 136 (Region.join (checkedFourth 158 136 118 127 p158_136_0) (Region.join (checkedFourth 158 136 127 133 p158_136_1) (checkedFourth 158 136 133 136 p158_136_2)))

set_option maxRecDepth 100000 in
private def p158_137_0 : Holds (scanFourth 158 137 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_137_1 : Holds (scanFourth 158 137 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_137_2 : Holds (scanFourth 158 137 132 137 = false) := ⟨by decide +kernel⟩
theorem fixed158_137 : thirdInterval 158 137 138 :=
  coverThird 158 137 (Region.join (checkedFourth 158 137 118 126 p158_137_0) (Region.join (checkedFourth 158 137 126 132 p158_137_1) (checkedFourth 158 137 132 137 p158_137_2)))

set_option maxRecDepth 100000 in
private def p158_138_0 : Holds (scanFourth 158 138 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_138_1 : Holds (scanFourth 158 138 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_138_2 : Holds (scanFourth 158 138 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_138_3 : Holds (scanFourth 158 138 136 138 = false) := ⟨by decide +kernel⟩
theorem fixed158_138 : thirdInterval 158 138 139 :=
  coverThird 158 138 (Region.join (Region.join (checkedFourth 158 138 118 126 p158_138_0) (checkedFourth 158 138 126 132 p158_138_1)) (Region.join (checkedFourth 158 138 132 136 p158_138_2) (checkedFourth 158 138 136 138 p158_138_3)))

set_option maxRecDepth 100000 in
private def p158_139_0 : Holds (scanFourth 158 139 118 125 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_139_1 : Holds (scanFourth 158 139 125 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_139_2 : Holds (scanFourth 158 139 131 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_139_3 : Holds (scanFourth 158 139 136 139 = false) := ⟨by decide +kernel⟩
theorem fixed158_139 : thirdInterval 158 139 140 :=
  coverThird 158 139 (Region.join (Region.join (checkedFourth 158 139 118 125 p158_139_0) (checkedFourth 158 139 125 131 p158_139_1)) (Region.join (checkedFourth 158 139 131 136 p158_139_2) (checkedFourth 158 139 136 139 p158_139_3)))

set_option maxRecDepth 100000 in
private def p158_140_0 : Holds (scanFourth 158 140 118 125 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_140_1 : Holds (scanFourth 158 140 125 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_140_2 : Holds (scanFourth 158 140 131 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_140_3 : Holds (scanFourth 158 140 136 140 = false) := ⟨by decide +kernel⟩
theorem fixed158_140 : thirdInterval 158 140 141 :=
  coverThird 158 140 (Region.join (Region.join (checkedFourth 158 140 118 125 p158_140_0) (checkedFourth 158 140 125 131 p158_140_1)) (Region.join (checkedFourth 158 140 131 136 p158_140_2) (checkedFourth 158 140 136 140 p158_140_3)))

set_option maxRecDepth 100000 in
private def p158_141_0 : Holds (scanFourth 158 141 118 125 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_141_1 : Holds (scanFourth 158 141 125 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_141_2 : Holds (scanFourth 158 141 131 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_141_3 : Holds (scanFourth 158 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_141_4 : Holds (scanFourth 158 141 139 141 = false) := ⟨by decide +kernel⟩
theorem fixed158_141 : thirdInterval 158 141 142 :=
  coverThird 158 141 (Region.join (Region.join (checkedFourth 158 141 118 125 p158_141_0) (checkedFourth 158 141 125 131 p158_141_1)) (Region.join (checkedFourth 158 141 131 136 p158_141_2) (Region.join (checkedFourth 158 141 136 139 p158_141_3) (checkedFourth 158 141 139 141 p158_141_4))))

set_option maxRecDepth 100000 in
private def p158_142_0 : Holds (scanFourth 158 142 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_142_1 : Holds (scanFourth 158 142 126 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_142_2 : Holds (scanFourth 158 142 131 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_142_3 : Holds (scanFourth 158 142 135 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_142_4 : Holds (scanFourth 158 142 139 142 = false) := ⟨by decide +kernel⟩
theorem fixed158_142 : thirdInterval 158 142 143 :=
  coverThird 158 142 (Region.join (Region.join (checkedFourth 158 142 118 126 p158_142_0) (checkedFourth 158 142 126 131 p158_142_1)) (Region.join (checkedFourth 158 142 131 135 p158_142_2) (Region.join (checkedFourth 158 142 135 139 p158_142_3) (checkedFourth 158 142 139 142 p158_142_4))))

set_option maxRecDepth 100000 in
private def p158_143_0 : Holds (scanFourth 158 143 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_143_1 : Holds (scanFourth 158 143 127 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_143_2 : Holds (scanFourth 158 143 131 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_143_3 : Holds (scanFourth 158 143 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_143_4 : Holds (scanFourth 158 143 140 143 = false) := ⟨by decide +kernel⟩
theorem fixed158_143 : thirdInterval 158 143 144 :=
  coverThird 158 143 (Region.join (Region.join (checkedFourth 158 143 118 127 p158_143_0) (checkedFourth 158 143 127 131 p158_143_1)) (Region.join (checkedFourth 158 143 131 136 p158_143_2) (Region.join (checkedFourth 158 143 136 140 p158_143_3) (checkedFourth 158 143 140 143 p158_143_4))))

set_option maxRecDepth 100000 in
private def p158_144_0 : Holds (scanFourth 158 144 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_144_1 : Holds (scanFourth 158 144 127 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_144_2 : Holds (scanFourth 158 144 131 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_144_3 : Holds (scanFourth 158 144 135 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_144_4 : Holds (scanFourth 158 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_144_5 : Holds (scanFourth 158 144 142 144 = false) := ⟨by decide +kernel⟩
theorem fixed158_144 : thirdInterval 158 144 145 :=
  coverThird 158 144 (Region.join (Region.join (checkedFourth 158 144 118 127 p158_144_0) (Region.join (checkedFourth 158 144 127 131 p158_144_1) (checkedFourth 158 144 131 135 p158_144_2))) (Region.join (checkedFourth 158 144 135 139 p158_144_3) (Region.join (checkedFourth 158 144 139 142 p158_144_4) (checkedFourth 158 144 142 144 p158_144_5))))

set_option maxRecDepth 100000 in
private def p158_145_0 : Holds (scanFourth 158 145 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_145_1 : Holds (scanFourth 158 145 127 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_145_2 : Holds (scanFourth 158 145 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_145_3 : Holds (scanFourth 158 145 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_145_4 : Holds (scanFourth 158 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_145_5 : Holds (scanFourth 158 145 143 145 = false) := ⟨by decide +kernel⟩
theorem fixed158_145 : thirdInterval 158 145 146 :=
  coverThird 158 145 (Region.join (Region.join (checkedFourth 158 145 118 127 p158_145_0) (Region.join (checkedFourth 158 145 127 132 p158_145_1) (checkedFourth 158 145 132 136 p158_145_2))) (Region.join (checkedFourth 158 145 136 140 p158_145_3) (Region.join (checkedFourth 158 145 140 143 p158_145_4) (checkedFourth 158 145 143 145 p158_145_5))))

set_option maxRecDepth 100000 in
private def p158_146_0 : Holds (scanFourth 158 146 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_146_1 : Holds (scanFourth 158 146 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_146_2 : Holds (scanFourth 158 146 133 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_146_3 : Holds (scanFourth 158 146 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_146_4 : Holds (scanFourth 158 146 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_146_5 : Holds (scanFourth 158 146 141 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_146_6 : Holds (scanFourth 158 146 144 146 = false) := ⟨by decide +kernel⟩
theorem fixed158_146 : thirdInterval 158 146 147 :=
  coverThird 158 146 (Region.join (Region.join (checkedFourth 158 146 118 127 p158_146_0) (Region.join (checkedFourth 158 146 127 133 p158_146_1) (checkedFourth 158 146 133 135 p158_146_2))) (Region.join (Region.join (checkedFourth 158 146 135 138 p158_146_3) (checkedFourth 158 146 138 141 p158_146_4)) (Region.join (checkedFourth 158 146 141 144 p158_146_5) (checkedFourth 158 146 144 146 p158_146_6))))

set_option maxRecDepth 100000 in
private def p158_147_0 : Holds (scanFourth 158 147 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_147_1 : Holds (scanFourth 158 147 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_147_2 : Holds (scanFourth 158 147 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_147_3 : Holds (scanFourth 158 147 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_147_4 : Holds (scanFourth 158 147 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_147_5 : Holds (scanFourth 158 147 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_147_6 : Holds (scanFourth 158 147 145 147 = false) := ⟨by decide +kernel⟩
theorem fixed158_147 : thirdInterval 158 147 148 :=
  coverThird 158 147 (Region.join (Region.join (checkedFourth 158 147 118 127 p158_147_0) (Region.join (checkedFourth 158 147 127 133 p158_147_1) (checkedFourth 158 147 133 136 p158_147_2))) (Region.join (Region.join (checkedFourth 158 147 136 139 p158_147_3) (checkedFourth 158 147 139 142 p158_147_4)) (Region.join (checkedFourth 158 147 142 145 p158_147_5) (checkedFourth 158 147 145 147 p158_147_6))))

set_option maxRecDepth 100000 in
private def p158_148_0 : Holds (scanFourth 158 148 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_148_1 : Holds (scanFourth 158 148 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_148_2 : Holds (scanFourth 158 148 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_148_3 : Holds (scanFourth 158 148 137 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_148_4 : Holds (scanFourth 158 148 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_148_5 : Holds (scanFourth 158 148 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_148_6 : Holds (scanFourth 158 148 145 148 = false) := ⟨by decide +kernel⟩
theorem fixed158_148 : thirdInterval 158 148 149 :=
  coverThird 158 148 (Region.join (Region.join (checkedFourth 158 148 118 127 p158_148_0) (Region.join (checkedFourth 158 148 127 133 p158_148_1) (checkedFourth 158 148 133 137 p158_148_2))) (Region.join (Region.join (checkedFourth 158 148 137 139 p158_148_3) (checkedFourth 158 148 139 142 p158_148_4)) (Region.join (checkedFourth 158 148 142 145 p158_148_5) (checkedFourth 158 148 145 148 p158_148_6))))

set_option maxRecDepth 100000 in
private def p158_149_0 : Holds (scanFourth 158 149 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_149_1 : Holds (scanFourth 158 149 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_149_2 : Holds (scanFourth 158 149 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_149_3 : Holds (scanFourth 158 149 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_149_4 : Holds (scanFourth 158 149 140 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_149_5 : Holds (scanFourth 158 149 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_149_6 : Holds (scanFourth 158 149 145 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_149_7 : Holds (scanFourth 158 149 147 149 = false) := ⟨by decide +kernel⟩
theorem fixed158_149 : thirdInterval 158 149 150 :=
  coverThird 158 149 (Region.join (Region.join (Region.join (checkedFourth 158 149 118 127 p158_149_0) (checkedFourth 158 149 127 133 p158_149_1)) (Region.join (checkedFourth 158 149 133 137 p158_149_2) (checkedFourth 158 149 137 140 p158_149_3))) (Region.join (Region.join (checkedFourth 158 149 140 142 p158_149_4) (checkedFourth 158 149 142 145 p158_149_5)) (Region.join (checkedFourth 158 149 145 147 p158_149_6) (checkedFourth 158 149 147 149 p158_149_7))))

set_option maxRecDepth 100000 in
private def p158_150_0 : Holds (scanFourth 158 150 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_1 : Holds (scanFourth 158 150 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_2 : Holds (scanFourth 158 150 132 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_3 : Holds (scanFourth 158 150 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_4 : Holds (scanFourth 158 150 140 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_5 : Holds (scanFourth 158 150 142 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_6 : Holds (scanFourth 158 150 144 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_7 : Holds (scanFourth 158 150 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_150_8 : Holds (scanFourth 158 150 148 150 = false) := ⟨by decide +kernel⟩
theorem fixed158_150 : thirdInterval 158 150 151 :=
  coverThird 158 150 (Region.join (Region.join (Region.join (checkedFourth 158 150 118 126 p158_150_0) (checkedFourth 158 150 126 132 p158_150_1)) (Region.join (checkedFourth 158 150 132 137 p158_150_2) (checkedFourth 158 150 137 140 p158_150_3))) (Region.join (Region.join (checkedFourth 158 150 140 142 p158_150_4) (checkedFourth 158 150 142 144 p158_150_5)) (Region.join (checkedFourth 158 150 144 146 p158_150_6) (Region.join (checkedFourth 158 150 146 148 p158_150_7) (checkedFourth 158 150 148 150 p158_150_8)))))

set_option maxRecDepth 100000 in
private def p158_151_0 : Holds (scanFourth 158 151 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_1 : Holds (scanFourth 158 151 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_2 : Holds (scanFourth 158 151 133 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_3 : Holds (scanFourth 158 151 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_4 : Holds (scanFourth 158 151 141 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_5 : Holds (scanFourth 158 151 143 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_6 : Holds (scanFourth 158 151 144 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_7 : Holds (scanFourth 158 151 145 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_8 : Holds (scanFourth 158 151 147 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_151_9 : Holds (scanFourth 158 151 149 151 = false) := ⟨by decide +kernel⟩
theorem fixed158_151 : thirdInterval 158 151 152 :=
  coverThird 158 151 (Region.join (Region.join (Region.join (checkedFourth 158 151 118 127 p158_151_0) (checkedFourth 158 151 127 133 p158_151_1)) (Region.join (checkedFourth 158 151 133 138 p158_151_2) (Region.join (checkedFourth 158 151 138 141 p158_151_3) (checkedFourth 158 151 141 143 p158_151_4)))) (Region.join (Region.join (checkedFourth 158 151 143 144 p158_151_5) (checkedFourth 158 151 144 145 p158_151_6)) (Region.join (checkedFourth 158 151 145 147 p158_151_7) (Region.join (checkedFourth 158 151 147 149 p158_151_8) (checkedFourth 158 151 149 151 p158_151_9)))))

set_option maxRecDepth 100000 in
private def p158_152_0 : Holds (scanFourth 158 152 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_1 : Holds (scanFourth 158 152 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_2 : Holds (scanFourth 158 152 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_3 : Holds (scanFourth 158 152 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_4 : Holds (scanFourth 158 152 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_5 : Holds (scanFourth 158 152 143 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_6 : Holds (scanFourth 158 152 145 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_7 : Holds (scanFourth 158 152 146 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_8 : Holds (scanFourth 158 152 147 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_152_9 : Holds (scanFourth 158 152 149 152 = false) := ⟨by decide +kernel⟩
theorem fixed158_152 : thirdInterval 158 152 153 :=
  coverThird 158 152 (Region.join (Region.join (Region.join (checkedFourth 158 152 118 126 p158_152_0) (checkedFourth 158 152 126 132 p158_152_1)) (Region.join (checkedFourth 158 152 132 136 p158_152_2) (Region.join (checkedFourth 158 152 136 140 p158_152_3) (checkedFourth 158 152 140 143 p158_152_4)))) (Region.join (Region.join (checkedFourth 158 152 143 145 p158_152_5) (checkedFourth 158 152 145 146 p158_152_6)) (Region.join (checkedFourth 158 152 146 147 p158_152_7) (Region.join (checkedFourth 158 152 147 149 p158_152_8) (checkedFourth 158 152 149 152 p158_152_9)))))

set_option maxRecDepth 100000 in
private def p158_153_0 : Holds (scanFourth 158 153 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_1 : Holds (scanFourth 158 153 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_2 : Holds (scanFourth 158 153 133 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_3 : Holds (scanFourth 158 153 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_4 : Holds (scanFourth 158 153 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_5 : Holds (scanFourth 158 153 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_6 : Holds (scanFourth 158 153 146 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_7 : Holds (scanFourth 158 153 147 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_8 : Holds (scanFourth 158 153 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_9 : Holds (scanFourth 158 153 149 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_153_10 : Holds (scanFourth 158 153 151 153 = false) := ⟨by decide +kernel⟩
theorem fixed158_153 : thirdInterval 158 153 154 :=
  coverThird 158 153 (Region.join (Region.join (Region.join (checkedFourth 158 153 118 127 p158_153_0) (checkedFourth 158 153 127 133 p158_153_1)) (Region.join (checkedFourth 158 153 133 137 p158_153_2) (Region.join (checkedFourth 158 153 137 140 p158_153_3) (checkedFourth 158 153 140 143 p158_153_4)))) (Region.join (Region.join (checkedFourth 158 153 143 146 p158_153_5) (Region.join (checkedFourth 158 153 146 147 p158_153_6) (checkedFourth 158 153 147 148 p158_153_7))) (Region.join (checkedFourth 158 153 148 149 p158_153_8) (Region.join (checkedFourth 158 153 149 151 p158_153_9) (checkedFourth 158 153 151 153 p158_153_10)))))

set_option maxRecDepth 100000 in
private def p158_154_0 : Holds (scanFourth 158 154 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_1 : Holds (scanFourth 158 154 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_2 : Holds (scanFourth 158 154 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_3 : Holds (scanFourth 158 154 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_4 : Holds (scanFourth 158 154 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_5 : Holds (scanFourth 158 154 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_6 : Holds (scanFourth 158 154 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_7 : Holds (scanFourth 158 154 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_8 : Holds (scanFourth 158 154 149 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_9 : Holds (scanFourth 158 154 150 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_10 : Holds (scanFourth 158 154 151 152 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_154_11 : Holds (scanFourth 158 154 152 154 = false) := ⟨by decide +kernel⟩
theorem fixed158_154 : thirdInterval 158 154 155 :=
  coverThird 158 154 (Region.join (Region.join (Region.join (checkedFourth 158 154 118 126 p158_154_0) (Region.join (checkedFourth 158 154 126 132 p158_154_1) (checkedFourth 158 154 132 136 p158_154_2))) (Region.join (checkedFourth 158 154 136 140 p158_154_3) (Region.join (checkedFourth 158 154 140 143 p158_154_4) (checkedFourth 158 154 143 146 p158_154_5)))) (Region.join (Region.join (checkedFourth 158 154 146 148 p158_154_6) (Region.join (checkedFourth 158 154 148 149 p158_154_7) (checkedFourth 158 154 149 150 p158_154_8))) (Region.join (checkedFourth 158 154 150 151 p158_154_9) (Region.join (checkedFourth 158 154 151 152 p158_154_10) (checkedFourth 158 154 152 154 p158_154_11)))))

set_option maxRecDepth 100000 in
private def p158_155_0 : Holds (scanFourth 158 155 118 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_1 : Holds (scanFourth 158 155 126 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_2 : Holds (scanFourth 158 155 132 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_3 : Holds (scanFourth 158 155 136 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_4 : Holds (scanFourth 158 155 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_5 : Holds (scanFourth 158 155 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_6 : Holds (scanFourth 158 155 146 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_7 : Holds (scanFourth 158 155 148 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_8 : Holds (scanFourth 158 155 150 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_9 : Holds (scanFourth 158 155 151 152 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_10 : Holds (scanFourth 158 155 152 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_155_11 : Holds (scanFourth 158 155 153 155 = false) := ⟨by decide +kernel⟩
theorem fixed158_155 : thirdInterval 158 155 156 :=
  coverThird 158 155 (Region.join (Region.join (Region.join (checkedFourth 158 155 118 126 p158_155_0) (Region.join (checkedFourth 158 155 126 132 p158_155_1) (checkedFourth 158 155 132 136 p158_155_2))) (Region.join (checkedFourth 158 155 136 140 p158_155_3) (Region.join (checkedFourth 158 155 140 143 p158_155_4) (checkedFourth 158 155 143 146 p158_155_5)))) (Region.join (Region.join (checkedFourth 158 155 146 148 p158_155_6) (Region.join (checkedFourth 158 155 148 150 p158_155_7) (checkedFourth 158 155 150 151 p158_155_8))) (Region.join (checkedFourth 158 155 151 152 p158_155_9) (Region.join (checkedFourth 158 155 152 153 p158_155_10) (checkedFourth 158 155 153 155 p158_155_11)))))

set_option maxRecDepth 100000 in
private def p158_156_0 : Holds (scanFourth 158 156 118 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_1 : Holds (scanFourth 158 156 127 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_2 : Holds (scanFourth 158 156 133 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_3 : Holds (scanFourth 158 156 138 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_4 : Holds (scanFourth 158 156 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_5 : Holds (scanFourth 158 156 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_6 : Holds (scanFourth 158 156 148 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_7 : Holds (scanFourth 158 156 150 152 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_8 : Holds (scanFourth 158 156 152 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_9 : Holds (scanFourth 158 156 153 154 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_10_90 : Holds (scanFifth 158 156 154 90 108 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_10_108 : Holds (scanFifth 158 156 154 108 124 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_10_124 : Holds (scanFifth 158 156 154 124 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_10_135 : Holds (scanFifth 158 156 154 135 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_10_143 : Holds (scanFifth 158 156 154 143 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_10_149 : Holds (scanFifth 158 156 154 149 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_10_153 : Holds (scanFifth 158 156 154 153 154 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_156_11 : Holds (scanFourth 158 156 155 156 = false) := ⟨by decide +kernel⟩
theorem fixed158_156 : thirdInterval 158 156 157 :=
  coverThird 158 156 (Region.join (Region.join (Region.join (checkedFourth 158 156 118 127 p158_156_0) (Region.join (checkedFourth 158 156 127 133 p158_156_1) (checkedFourth 158 156 133 138 p158_156_2))) (Region.join (checkedFourth 158 156 138 142 p158_156_3) (Region.join (checkedFourth 158 156 142 145 p158_156_4) (checkedFourth 158 156 145 148 p158_156_5)))) (Region.join (Region.join (checkedFourth 158 156 148 150 p158_156_6) (Region.join (checkedFourth 158 156 150 152 p158_156_7) (checkedFourth 158 156 152 153 p158_156_8))) (Region.join (checkedFourth 158 156 153 154 p158_156_9) (Region.join (coverFourth 158 156 154 (Region.join (Region.join (checkedFifth 158 156 154 90 108 p158_156_10_90) (Region.join (checkedFifth 158 156 154 108 124 p158_156_10_108) (checkedFifth 158 156 154 124 135 p158_156_10_124))) (Region.join (Region.join (checkedFifth 158 156 154 135 143 p158_156_10_135) (checkedFifth 158 156 154 143 149 p158_156_10_143)) (Region.join (checkedFifth 158 156 154 149 153 p158_156_10_149) (checkedFifth 158 156 154 153 154 p158_156_10_153))))) (checkedFourth 158 156 155 156 p158_156_11)))))

set_option maxRecDepth 100000 in
private def p158_157_0 : Holds (scanFourth 158 157 118 122 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_1 : Holds (scanFourth 158 157 122 126 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_2 : Holds (scanFourth 158 157 126 129 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_3 : Holds (scanFourth 158 157 129 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_4 : Holds (scanFourth 158 157 131 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_5 : Holds (scanFourth 158 157 133 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_6 : Holds (scanFourth 158 157 135 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_7 : Holds (scanFourth 158 157 137 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_8 : Holds (scanFourth 158 157 138 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_9 : Holds (scanFourth 158 157 139 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_10 : Holds (scanFourth 158 157 140 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_11 : Holds (scanFourth 158 157 141 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_12 : Holds (scanFourth 158 157 142 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_13 : Holds (scanFourth 158 157 143 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_14 : Holds (scanFourth 158 157 144 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_15 : Holds (scanFourth 158 157 145 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_16 : Holds (scanFourth 158 157 146 147 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_17 : Holds (scanFourth 158 157 147 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_18 : Holds (scanFourth 158 157 148 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_19 : Holds (scanFourth 158 157 149 150 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_20 : Holds (scanFourth 158 157 150 151 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_21 : Holds (scanFourth 158 157 151 152 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_22 : Holds (scanFourth 158 157 152 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_23 : Holds (scanFourth 158 157 153 154 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_24_90 : Holds (scanFifth 158 157 154 90 108 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_24_108 : Holds (scanFifth 158 157 154 108 124 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_24_124 : Holds (scanFifth 158 157 154 124 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_24_135 : Holds (scanFifth 158 157 154 135 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_24_143 : Holds (scanFifth 158 157 154 143 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_24_149 : Holds (scanFifth 158 157 154 149 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_24_153 : Holds (scanFifth 158 157 154 153 154 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_25_90 : Holds (scanFifth 158 157 155 90 108 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_25_108 : Holds (scanFifth 158 157 155 108 124 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_25_124 : Holds (scanFifth 158 157 155 124 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_25_135 : Holds (scanFifth 158 157 155 135 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_25_143 : Holds (scanFifth 158 157 155 143 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_25_149 : Holds (scanFifth 158 157 155 149 153 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_25_153 : Holds (scanFifth 158 157 155 153 155 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
private def p158_157_26 : Holds (scanFourth 158 157 156 157 = false) := ⟨by decide +kernel⟩
theorem fixed158_157 : thirdInterval 158 157 158 :=
  coverThird 158 157 (Region.join (Region.join (Region.join (Region.join (checkedFourth 158 157 118 122 p158_157_0) (Region.join (checkedFourth 158 157 122 126 p158_157_1) (checkedFourth 158 157 126 129 p158_157_2))) (Region.join (checkedFourth 158 157 129 131 p158_157_3) (Region.join (checkedFourth 158 157 131 133 p158_157_4) (checkedFourth 158 157 133 135 p158_157_5)))) (Region.join (Region.join (checkedFourth 158 157 135 137 p158_157_6) (Region.join (checkedFourth 158 157 137 138 p158_157_7) (checkedFourth 158 157 138 139 p158_157_8))) (Region.join (Region.join (checkedFourth 158 157 139 140 p158_157_9) (checkedFourth 158 157 140 141 p158_157_10)) (Region.join (checkedFourth 158 157 141 142 p158_157_11) (checkedFourth 158 157 142 143 p158_157_12))))) (Region.join (Region.join (Region.join (checkedFourth 158 157 143 144 p158_157_13) (Region.join (checkedFourth 158 157 144 145 p158_157_14) (checkedFourth 158 157 145 146 p158_157_15))) (Region.join (Region.join (checkedFourth 158 157 146 147 p158_157_16) (checkedFourth 158 157 147 148 p158_157_17)) (Region.join (checkedFourth 158 157 148 149 p158_157_18) (checkedFourth 158 157 149 150 p158_157_19)))) (Region.join (Region.join (checkedFourth 158 157 150 151 p158_157_20) (Region.join (checkedFourth 158 157 151 152 p158_157_21) (checkedFourth 158 157 152 153 p158_157_22))) (Region.join (Region.join (checkedFourth 158 157 153 154 p158_157_23) (coverFourth 158 157 154 (Region.join (Region.join (checkedFifth 158 157 154 90 108 p158_157_24_90) (Region.join (checkedFifth 158 157 154 108 124 p158_157_24_108) (checkedFifth 158 157 154 124 135 p158_157_24_124))) (Region.join (Region.join (checkedFifth 158 157 154 135 143 p158_157_24_135) (checkedFifth 158 157 154 143 149 p158_157_24_143)) (Region.join (checkedFifth 158 157 154 149 153 p158_157_24_149) (checkedFifth 158 157 154 153 154 p158_157_24_153)))))) (Region.join (coverFourth 158 157 155 (Region.join (Region.join (checkedFifth 158 157 155 90 108 p158_157_25_90) (Region.join (checkedFifth 158 157 155 108 124 p158_157_25_108) (checkedFifth 158 157 155 124 135 p158_157_25_124))) (Region.join (Region.join (checkedFifth 158 157 155 135 143 p158_157_25_135) (checkedFifth 158 157 155 143 149 p158_157_25_143)) (Region.join (checkedFifth 158 157 155 149 153 p158_157_25_149) (checkedFifth 158 157 155 153 155 p158_157_25_153))))) (checkedFourth 158 157 156 157 p158_157_26))))))

theorem reject158 : PairRejection 158 (finalFloors 158) :=
  Region.start (Region.join (Region.join (Region.join (Region.join fixed158_131 (Region.join fixed158_132 fixed158_133)) (Region.join fixed158_134 (Region.join fixed158_135 fixed158_136))) (Region.join (Region.join fixed158_137 (Region.join fixed158_138 fixed158_139)) (Region.join (Region.join fixed158_140 fixed158_141) (Region.join fixed158_142 fixed158_143)))) (Region.join (Region.join (Region.join fixed158_144 (Region.join fixed158_145 fixed158_146)) (Region.join (Region.join fixed158_147 fixed158_148) (Region.join fixed158_149 fixed158_150))) (Region.join (Region.join fixed158_151 (Region.join fixed158_152 fixed158_153)) (Region.join (Region.join fixed158_154 fixed158_155) (Region.join fixed158_156 fixed158_157)))))

end OMA.SumDistinct9.N159

open OMA.SumDistinct9.N159 in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H4 :=
  registered_of_fixed_rejections reject156 reject157 reject158
