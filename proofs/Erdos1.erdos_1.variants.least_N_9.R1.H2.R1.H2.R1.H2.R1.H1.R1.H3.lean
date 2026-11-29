import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3: largest element 157, second largest in [147,147].
The search engine below is reused from the merged proof of step
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1 (N = 149); all credit for the engine goes to its authors. The
certificate tables and the search slices for N = 157 were recomputed for this step.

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


namespace St157

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (0,2,1216,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010195020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009600)
  | 1,2 => (0,2,1216,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010195030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009600)
  | 1,3 => (0,2,1216,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010195040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009600)
  | 1,4 => (0,2,1216,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010195050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009600)
  | 1,5 => (0,2,1216,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010195060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009600)
  | 1,6 => (0,2,1216,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010195070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009600)
  | 1,7 => (0,2,1208,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101950800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009501)
  | 1,8 => (1,2,24,0x1019d)
  | 2,1 => (0,9,336,0x1700000000000000000000000000000000000101010101010101010101010101010101010101010101011801000000000000000000000000000000000002020202020202020202020202020202020202020202021702000000000000000000000000000000000002020202020202020202020202020202020202020202021703000000000000000000000000000000000000000000000000000000000000000000000000000000031803000000000000000000000000000000000101010101010101010101010101010101010101010101011804000000000000000000000000020202020202020202020202020202020202020202020202020202021c04000000000000020202020202020202020202020202020202020202020202020202020202020202022203000000000000000000000000000000000000000000000000000000000000000000000000000000002800)
  | 2,2 => (0,17,336,0x1200000000000000000000000000000000000000000000010101010101010101010101010101010101011301000000000000000000000000000000000000000002020202020202020202020202020202020202021402000000000000000000000000000000000000000202020202020202020202020202020202020202021503000000000000000000000000000000000000000000000000000000000000000000000000000000001604000000000000000000000000000000000101010101010101010101010101010101010101010101041804000000000000000000000000000000000000020202020202020202020202020202020202020202021605000000000000000000000000000000000000000202020202020202020202020202020202020202031506000000000000000000000000000000000000000000000000000000000000000000000000000003041606000000000000000000000000000000000000000101010101010101010101010101010101010101041507000000000000000000000000000000000000020202020202020202020202020202020202020202041607000000000000000000000000000000000202020202020202020202020202020202020202020202051806000000000000000000000000000000000000000000000000000000000000000000000000000000031707000000000000000000000000000000000101010101010101010101010101010101010101010101011807000000000000000000000000020202020202020202020202020202020202020202020202020202021c06000000000000020202020202020202020202020202020202020202020202020202020202020202022204000000000000000000000000000000000000000000000000000000000000000000000000000000002800)
  | 2,3 => (0,33,336,0x900000000000000000000000000000000000000000000000000000000000000010101010101010101010a01000000000000000000000000000000000000000000000000000000000002020202020202020202020b02000000000000000000000000000000000000000000000000000000000002020202020202020202020b03000000000000000000000000000000000000000000000000000000000000000000000000000000000b04000000000000000000000000000000000000000000000000000000000001010101010101010101010b05000000000000000000000000000000000000000000000000000000000002020202020202020202050b05000000000000000000000000000000000000000000000000000000000002020202020202020202030b06000000000000000000000000000000000000000000000000000000000000000000000000000000040c07000000000000000000000000000000000000000000000000000000010101010101010101010101040d08000000000000000000000000000000000000000000000000000202020202020202020202020202060f0800000000000000000000000000000000000000000000000002020202020202020202020202020306100900000000000000000000000000000000000000000000000000000000000000000000000000000304110a00000000000000000000000000000000000000000001010101010101010101010101010101010406130a00000000000000000000000000000000000000000202020202020202020202020202020202020204140b00000000000000000000000000000000000002020202020202020202020202020202020202020202160b00000000000000000000000000000000000000000000000000000000000000000000000000000609180a00000000000000000000000000000000000001010101010101010101010101010101010101010407160b00000000000000000000000000000000000000000002020202020202020202020202020202020205130c00000000000000000000000000000000000000000202020202020202020202020202020202030303140c00000000000000000000000000000000000000000000000000000000000000000000000000030304130d00000000000000000000000000000000000000000000010101010101010101010101010101010405120d00000000000000000000000000000000000000000202020202020202020202020202020202020506140c00000000000000000000000000000000000000000002020202020202020202020202020202020306130d00000000000000000000000000000000000000000000000000000000000000000000000000030306140d00000000000000000000000000000000000001010101010101010101010101010101010101040406160c00000000000000000000000000000000020202020202020202020202020202020202020204040407180a00000000000000000000000000000000000002020202020202020202020202020202020202020205160b00000000000000000000000000000000000000000000000000000000000000000000000000000003170b00000000000000000000000000000000010101010101010101010101010101010101010101010101180a000000000000000000000000020202020202020202020202020202020202020202020202020202021c08000000000000020202020202020202020202020202020202020202020202020202020202020202022205000000000000000000000000000000000000000000000000000000000000000000000000000000002800)
  | 2,4 => (0,60,336,0x1010500000000000000000000000000000000000000000000000000000000000000000000000000000202020600000000000000000000000000000000000000000000000000000000000000000000000002020206040600000000000000000000000000000000000000000000000000000000000000000000000000000004050700000000000000000000000000000000000000000000000000000000000000000000010101010105060800000000000000000000000000000000000000000000000000000000000000000002020202020205070900000000000000000000000000000000000000000000000000000000000000000202020202020203080a000000000000000000000000000000000000000000000000000000000000000000000000000004080a0a000000000000000000000000000000000000000000000000000000000001010101010101010104080b0b000000000000000000000000000000000000000000000000000000000002020202020202020202060b0c000000000000000000000000000000000000000000000000000000000002020202020202020203060b0d000000000000000000000000000000000000000000000000000000000000000000000000000304080b0d000000000000000000000000000000000000000000000000000000000001010101010101010104060b0e000000000000000000000000000000000000000000000000000000000002020202020202020202040b0f000000000000000000000000000000000000000000000000000000000002020202020202020202020b0f000000000000000000000000000000000000000000000000000000000000000000000000000000000a10000000000000000000000000000000000000000000000000000000000001010101010101010101070b1000000000000000000000000000000000000000000000000000000000000202020202020202050b0e0b0f0000000000000000000000000000000000000000000000000000000000020202020202020203090c0b100000000000000000000000000000000000000000000000000000000000000000000000000004070a0b11000000000000000000000000000000000000000000000000000000000000010101010101010405080a12000000000000000000000000000000000000000000000000000000000002020202020202020505060b12000000000000000000000000000000000000000000000000000000000002020202020202030303070b13000000000000000000000000000000000000000000000000000000000000000000000000030304070b14000000000000000000000000000000000000000000000000000000000001010101010101010405090b14000000000000000000000000000000000000000000000000000000000000020202020202020202060a15000000000000000000000000000000000000000000000000000000000002020202020202020206090b150000000000000000000000000000000000000000000000000000000000000000000000000407080c0b140000000000000000000000000000000000000000000000000000000000010101010101010405080c0b15000000000000000000000000000000000000000000000000000000000002020202020202020505090b160000000000000000000000000000000000000000000000000000000000020202020202030303070c0b160000000000000000000000000000000000000000000000000000000000000000000000030304070a0c17000000000000000000000000000000000000000000000000000001010101010101010101040407080e1700000000000000000000000000000000000000000000000202020202020202020202020205060a0c11160000000000000000000000000000000000000000000002020202020202020202020202020305080a121700000000000000000000000000000000000000000000000000000000000000000000000303060608141700000000000000000000000000000000000001010101010101010101010101010101010404060606161600000000000000000000000000000000020202020202020202020202020202020202040404070d10181400000000000000000000000000000000000002020202020202020202020202020202020202050b0e16150000000000000000000000000000000000000000000000000000000000000000000000000000060913160000000000000000000000000000000000000000000101010101010101010101010101010104070a1316000000000000000000000000000000000000000000000202020202020202020202020202020205081217000000000000000000000000000000000000000000000000020202020202020202020202030303061017000000000000000000000000000000000000000000000000000000000000000000000303030404041116000000000000000000000000000000000000000000000001010101010101010101010101010404051117000000000000000000000000000000000000000000000000000202020202020202020202020205060f17000000000000000000000000000000000000000000000000000202020202020202020203030306070f1600000000000000000000000000000000000000000000000000000000000000000303030404040708121400000000000000000000000000000000000000000000000101010101010101010101010404040508111500000000000000000000000000000000000000000000020202020202020202020202020202040508121500000000000000000000000000000000000000000202020202020202020202020202020202050508141400000000000000000000000000000000000000000000000000000000000000000000030303060608161200000000000000000000000000000000010101010101010101010101010101010104040406060609180f00000000000000000000000000000000000002020202020202020202020202020202020204040407161000000000000000000000000000000000000002020202020202020202020202020202020202020205161000000000000000000000000000000000000000000000000000000000000000000000000000000003170f00000000000000000000000000000000010101010101010101010101010101010101010101010101180d000000000000000000000000020202020202020202020202020202020202020202020202020202021c0a000000000000020202020202020202020202020202020202020202020202020202020202020202022206000000000000000000000000000000000000000000000000000000000000000000000000000000002800)
  | 2,5 => (0,86,208,0xb011f0000000000000000000000000000000000000000080b1014041e000000000000000000000000000000000000000507081014051f000000000000000000000000000000000000020505060d110620000000000000000000000000000000000002030303070b0f07210000000000000000000000000000000000030304070b0f140921000000000000000000000000000001010101010404080c120a22000000000000000000000000000202020202020202060a0f0b23000000000000000000000000000202020202020206090a0e0b2300000000000000000000000000000000000000000407080c0a24000000000000000000000000000101010101010405070b100b240000000000000000000000000002020202020505090e10140b230000000000000000000000000000020202030303070c0e120a24000000000000000000000000000000000003030406090a0e0a25000000000000000000000000000001010101040407080c0e0a25000000000000000000000000000002020202020205060a0c0a2600000000000000000000000000020202020202030508080a0b260000000000000000000000000000000000030306060808080b2500000000000000000000000000000001010101040406060609260000000000000000000000000000000202020202040404070926000000000000000000000000000202020202020202050e140b25000000000000000000000000000000000000000c12151b1e0b2300000000000000000000000000000101010101070d13191c0a2400000000000000000000000000000202020202050b0e14170a250000000000000000000000000000000202020203090c1215092600000000000000000000000000000000000004070a0d13160a260000000000000000000000000000010101010405080b11140a27000000000000000000000000000000000202020505060c0f08280000000000000000000000000000000002030303060a0d100828000000000000000000000000000000000003030304080b0e082900000000000000000000000000000000010101040508090c082900000000000000000000000000000202020205060609090a0a2800000000000000000000000000000202020203060707070b0a2900000000000000000000000000000000000004040707080b092a00000000000000000000000000000101010405050508090d0a2a00000000000000000000000000000202020205050606060a0a2b000000000000000000000000000202020303030606060a0d0b2b0000000000000000000000000000030303040404080b0c100b2a00000000000000000000000000000001010404050508090d092b00000000000000000000000000000002020205050606060a092b000000000000000000000000000202030303060606090d100b2a00000000000000000000000000030304040407080c0f10140b2800000000000000000000000000000104040405080c0d10140a290000000000000000000000000000020202020405090c0d110a2a0000000000000000000000000000020202020206090a0e140a2a000000000000000000000000000000000000000407080c110a2b0000000000000000000000000001010101010405070a0a0e0b2b0000000000000000000000000002020202050508080b0f140b2a000000000000000000000000000002020303030606060a0f0a2b000000000000000000000000000000030303040404080d100b2b00000000000000000000000001010101040405070a0a0d0e0c2a000000000000000000020202020202050508080a0c0e12140f280000000000000000000202020202030303060606090a0e100f290000000000000000000000000003030304040407080b0e1011290000000001010101010101010101040404050609090c0c0e1428000002020202020202020202020204040707070a0a0c0c0c162602020202020202020202020205050508080a0a0a0d101619182300000000000000000000000003030306060808080b0e14171624000000000001010101010101010101040404060606090f1213250000000000000000000202020202020202040404070a10130f25000000000000000000020202020202020202020202050b0e0f260000000000000000000000000000000000000000000006090e26000000000000000000000000010101010101010104070a0d0c2500000000000000000000000000000002020202020205080b092600000000000000000000000000000002020202030303060909260000000000000000000000000000000000030303040404070b250000000000000000000000000101010101010404040505050c23000000000000000000000000000000020202020202050506092400000000000000000000000000000002020303030303060709240000000000000000000000000000000303030304040407080b230000000000000000000000000101010104040405050508090c2100000000000000000002020202020202050505060606090a0f1e00000000000000000002020202020202030303060606070a0f1f00000000000000000000000000000003030303040406070a0f1f00000000000000010101010101010101010404040406070a111e00000000020202020202020202020202020204040407070a141c00000202020202020202020202020202020205050508080a161900000000000000000000000000000303030306060608080816160000000000000101010101010101010101010104040406061218000000000000000002020202020202020202020202020202101a0000000000000000000202020202020202020202020202020f1c0000000000000000000000000000000000000000000000000c1e0000000000000000000000000000000001010101010101010820000000000000000000000000000000000000020202020202062200000000000000000000000000000000000000020202020205240000000000000000000000000000000000000000000000000226)
  | 2,6 => (38,120,104,0x1e014c0000000000000015192328044b0000000000000f13171e23054c00000000000a0e12161b21064d00000008080c1014181c22084d00000606060a0e0e12161c094e03060606090c0c0f13171c0b4e0404070a0a0c101417181c0b4d0000050808080c1014161a094e00000606060a0e1013161a094e060606090a0e1112161d220b4d07080c0f1014191d2224280b4b00000a0d0e1215191e2024094c0000000b0c1013171b1e22084d0000090a0e0e1217191d22094d000000000c0c0f13171a1e074e000000000a0a0e1215161a074e000008080c101114161a1c094d000000060a0e0e11121618084e000004080c0c0e10121618094e05070a0a0c0e0f111414160b4d000a0c0c0f0f12121414140a4b000000000d0d1010121212074c00000000000e0e10101013064c000000000c0c0e0e111417074b000a0a0c0c0c12151b242a0a490a0a0d101619252b2e34370b4600000b0e141720262c32350947000000090f121e24272d300848000000070a10191f25282e0849000000000b141a2023292f074900000000000c12151b1e2a064a0000000000070d13191c22064b00000000000b0e14171d20064b0000000000090c12151b1e064c00000000070a0d13161c1f074c00000000001114171a2023064b0000000000000015181e21044c000000000000000013191c034d0000000000000011141a1d044d0000000000000000001518024e0000000000000000001013024e000000000000000d111417044d00000000000000000e1114034e00000000000000090d1013044e000000000006090a0d0e11064d00000000070a0b0b0e0e0f074b0000000000080b0c0c0c10064c000000000009090c0c0d10064d00000000000a0a0a0d0e12064d0000000000070a0b0b0b0f064e0000000007080b0b0b0f12074e000000080909090d101115084d000000060609090a0d0e12084e0000060607070a0b0b0b0f094e0404070708080b0b0e12150b4d00080809090b0d111415190a4b0000000009090a0e111216074c00000000000a0b0b0e0f13064c00000000080b0b0c0c0c10074b000809090c0c0c0f1216190a49090a0a0d0e111216191a1e0b4600000a0b0e0f1216171a1e09470000000a0b0e0f1316171b0848000008080b0c101314181e094800000000090a0e1112161a074900000000090b0c10131418074900000608090c101114181e09480000000606060a0d0e121808490000040404070b0c0f131809490202020206090a0e1111150b48000407080c0c0f1215191e0b46000005070a0a0d0d10141909470000050808080b0b0b0f140947030606060909090c1015180b460404060707070b0f1212150b4500000404050505090d0d1009470000000202050506080b0b08490000000000030303060609064b0000000000000303040404054d0000000000000001010404044f00000000000000000000020151)
  | 2,7 => (157,158,24,0x13019d)
  | 3,1 => (0,17,392,0x140000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101011501000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020216020000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303160300000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303031504000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404040416040000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040405160500000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303051506000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040616060000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010105180700000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202061a0700000000000000000000000000000000000303030303030303030303030303030303030303030303030303030306061e0600000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303032107000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404040425070000000000000000000004040404040404040404040404040404040404040404040404040404040404040404040404250600000000000303030303030303030303030303030303030303030303030303030303030303030303030303030303032a0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f00)
  | 3,2 => (0,33,392,0xa0000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010b0100000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020c0200000000000000000000000000000000000000000000000000000000000000000000030303030303030303030303030d0300000000000000000000000000000000000000000000000000000000000000000003030303030303030303030303030e0400000000000000000000000000000000000000000000000000000000000000000404040404040404040404040404040f050000000000000000000000000000000000000000000000000000000000000404040404040404040404040404040405110500000000000000000000000000000000000000000000000000000000000303030303030303030303030303030303061206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000613070000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010105140800000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202081608000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303030716090000000000000000000000000000000000000000000000000000000303030303030303030303030303030303030404140a0000000000000000000000000000000000000000000000000000000404040404040404040404040404040404040509140a0000000000000000000000000000000000000000000000000000000404040404040404040404040404040404050506140b0000000000000000000000000000000000000000000000000000000303030303030303030303030303030305060609140b0000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a160a0000000000000000000000000000000000000000000000000001010101010101010101010101010101010507070707160b0000000000000000000000000000000000000000000000000000000202020202020202020202020202020206070708140c0000000000000000000000000000000000000000000000000000000303030303030303030303030303030306060809140c0000000000000000000000000000000000000000000000000000000303030303030303030303030303030303030709140d0000000000000000000000000000000000000000000000000000000404040404040404040404040404040404040709140d000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404080a160c0000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030509160d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040408170d00000000000000000000000000000000000000000001010101010101010101010101010101010101010101010505091a0c00000000000000000000000000000000000002020202020202020202020202020202020202020202020202060609091d0a00000000000000000000000000000000000303030303030303030303030303030303030303030303030303030306061e0b0000000000000000000000000000030303030303030303030303030303030303030303030303030303030303030303210b0000000000000000000004040404040404040404040404040404040404040404040404040404040404040404040404250a0000000000000000000004040404040404040404040404040404040404040404040404040404040404040404040404250800000000000303030303030303030303030303030303030303030303030303030303030303030303030303030303032a0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f00)
  | 3,3 => (0,65,368,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010301000000000000000000000000000000000000000000000000000000000000000000000000000000000202020204020000000000000000000000000000000000000000000000000000000000000000000000000000000303030303050300000000000000000000000000000000000000000000000000000000000000000000000000000303030303030604000000000000000000000000000000000000000000000000000000000000000000000000000404040404040407050000000000000000000000000000000000000000000000000000000000000000000000000404040404040404080600000000000000000000000000000000000000000000000000000000000000000000030303030303030303060a0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000070b0700000000000000000000000000000000000000000000000000000000000000000001010101010101010101070b0800000000000000000000000000000000000000000000000000000000000000000002020202020202020202060b0900000000000000000000000000000000000000000000000000000000000000000000030303030303030303030a0a000000000000000000000000000000000000000000000000000000000000000000030303030303030303040a0b0a00000000000000000000000000000000000000000000000000000000000000000004040404040404040405090b0b00000000000000000000000000000000000000000000000000000000000000000004040404040404040405060b0c00000000000000000000000000000000000000000000000000000000000000000000030303030303030306070a0d000000000000000000000000000000000000000000000000000000000000000000000000000000000006070c0b0d00000000000000000000000000000000000000000000000000000000000000000000010101010101010508090a0e00000000000000000000000000000000000000000000000000000000000000000000020202020202020208090a0f000000000000000000000000000000000000000000000000000000000000000000030303030303030307090c0b0f000000000000000000000000000000000000000000000000000000000000000000000003030303030404090909100000000000000000000000000000000000000000000000000000000000000000000000040404040405090a0e0910000000000000000000000000000000000000000000000000000000000000000000040404040505060a0b0e0f0b0f00000000000000000000000000000000000000000000000000000000000000000003030303050606090b0b0c0b1000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0b11000000000000000000000000000000000000000000000000000000000000000000000101010105070707070d0a120000000000000000000000000000000000000000000000000000000000000000020202020202060707080c0f0c12000000000000000000000000000000000000000000000000000000000000000303030303030303060608090f0d13000000000000000000000000000000000000000000000000000000000000030303030303030303030307090d0e14000000000000000000000000000000000000000000000000000000000404040404040404040404040407090f1014000000000000000000000000000000000000000000000000000000040404040404040404040404040404040a1115000000000000000000000000000000000000000000000000000303030303030303030303030303030303090d131500000000000000000000000000000000000000000000000000000000000000000000000000000000060a0c1216140000000000000000000000000000000000000000000001010101010101010101010101010101010105070b111615000000000000000000000000000000000000000000000000000202020202020202020202020202020206060c1316000000000000000000000000000000000000000000000000000003030303030303030303030303030303090f1216000000000000000000000000000000000000000000000000000000030303030303030303030303040404080c1117000000000000000000000000000000000000000000000000000004040404040404040404040404040505090912170000000000000000000000000000000000000000000000000000040404040404040404040505050506060e1212160000000000000000000000000000000000000000000000000000000303030303030303030505060606070b0f11170000000000000000000000000000000000000000000000000000000000000000000000040406060707080b0c12170000000000000000000000000000000000000000000000000001010101010101010101050507070808090f1213160000000000000000000000000000000000000000000002020202020202020202020206060808090c0f0f13131614000000000000000000000000000000000000000000000303030303030303030303030303060609090c0c101016150000000000000000000000000000000000000000000000000003030303030303030303030303070909090d0d1316000000000000000000000000000000000000000000000000000004040404040404040404040404080a0a0a0a121600000000000000000000000000000000000000000000000000000004040404040404040404050505090a0a0b11170000000000000000000000000000000000000000000000000000030303030303030303030505060609090b0c1217000000000000000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d12160000000000000000000000000000000000000000000000000000000101010101010101010505070707070b0d11170000000000000000000000000000000000000000000000000000020202020202020202020206060707070b0d12170000000000000000000000000000000000000000000000000003030303030303030303030306060608080b0d13160000000000000000000000000000000000000000000003030303030303030303030303030307070808080c0e1614000000000000000000000000000000000000000000000404040404040404040404040404040404070707090d1615000000000000000000000000000000000000000000000004040404040404040404040404040404040406080c1515000000000000000000000000000000000000000000000303030303030303030303030303030303030307070b1614000000000000000000000000000000000000000000000000000000000000000000000000000004040408080c1a120000000000000000000000000000000101010101010101010101010101010101010101010105050509090c0c1d0f00000000000000000000000000000002020202020202020202020202020202020202020202020202060609091d1000000000000000000000000000000303030303030303030303030303030303030303030303030303030306061e100000000000000000000000030303030303030303030303030303030303030303030303030303030303030303210f0000000000000004040404040404040404040404040404040404040404040404040404040404040404040404250d0000000000000004040404040404040404040404040404040404040404040404040404040404040404040404250a00000303030303030303030303030303030303030303030303030303030303030303030303030303030303032a0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c03)
  | 3,4 => (3,100,192,0xf121503150000000000000000000000000000000000000b0e0f1204160000000000000000000000000000000000090b0b0c1305170000000000000000000000000000000006060a0a0d13061800000000000000000000000000000005070707070d120719000000000000000000000000000202060707080c0f16091900000000000000000000000003030303060608090f160a1a00000000000000000000000303030303030307090d140b1b000000000000000000000000040404040404040709100a1c00000000000000000000000404040404040404040b160b1c00000000000000000000000003030303030303030a110a1d000000000000000000000000000000000000000007100a1e00000000000000000000000101010101010101070d130b1e00000000000000000000000000020202020202060c10091f00000000000000000000000000030303030303090d0f091f0000000000000000000000030303030304080a0e161c0b1e0000000000000000000000000404040405050909151b0a1f000000000000000000000000040404040506060610160a2000000000000000000000000003030303060606070d130a21000000000000000000000000000000060707080c12180a2100000000000000000000000001010105070708090f150a2200000000000000000000000002020202060608090e120a230000000000000000000000030303030303090a0b0e0f0b230000000000000000000000000003040404080a0a0b0c0924000000000000000000000000000404050509090c0d15092400000000000000000000000505050506060c0d12191e0b2300000000000000000000000000060606070b0d0f161b09240000000000000000000000000000060707080b0f121708250000000000000000000000000005070708080d0f141509250000000000000000000000000000060608080a0e1112082600000000000000000000000000030306060a0b1112180926000000000000000000000003030303090a0e12151b1e0b25000000000000000000000000000004080b0b1012181b0826000000000000000000000000000000090b0d1213181807260000000000000000000000000000060c0d1015151d2108250000000000000000000000070b0d0d1212191d1e21220b23000000000000000000000000080c0d1113161a1b1e1f0a2400000000000000000000000009090d0e121317181b1c0a25000000000000000000000000090a0a0f0f10141518190a260000000000000000000000000a0a0d0f1010131515160a2600000000000000000000000009090a0e0f10101414170a2700000000000000000000000006060b0b0c10111111170a28000000000000000000000006070b0c0c0f11111216190b2800000000000000000000000000080a0c0c101012131709290000000000000000000000000007090d0d0d111113190929000000000000000000000007080c0d0d0e0e1215191c0b2800000000000000000000000008080c0c0e0e0e14161c0a29000000000000000000000000070709090d0d0d13161a0a2a00000000000000000000000404080a0a0a0a1014161c0b2a0000000000000000000000000505090a0a0b0e1011170a2b000000000000000000000005060609090b0b0e1014180b2b00000000000000000004060606060a0a0b0d1114161c0d2a000000000000000001010505070707070a0c0c0f11170e2b000000000000000202020206060707070b0b0c0c0c120f2b000000000303030303030306060608080b0b0b0f1519122a030303030303030303030307070808080c0e14181a20162804040404040404040404040404070707090d1315191f16290000000004040404040404040404040406080e12141a122a0000000000030303030303030303030303090d0f151d112a0000000000000000000000000000000000060a0c1218102b000000000000000001010101010101010507090d0d130e2b00000000000002020202020202020206060a0a0e141a102a00000000000000000003030303030303030707070d130d2b000000000000000000000303030404040404040a10140c2b0000000000000000000404040404050505090d0d11110d2a0000000000000404050505050506060a0a0e0e121a1e102800000000000000000505050606060607070a0b0b13170e29000000000000000004040606060707070708081014180e2900000000000001010505050707080808090d10111415102800000000020202020606080809090a0d0e1112151b1e1226030303030303070709090a0a0b0e0f1215181b1b1f1f162303030303030304040408080a0a0b0b0c121518181c1c1624000000000404040404050508090b0b0c0f1212151619122500000000000005050505050609090b0c0f0f121216161025000000000000000006060606060609090c0c0f0f13130e26000000000000000006060606060606060a0c0c0c10100e2600000000000005050707070707070707070b0d0d0d0d10250000000000000000000606070707070808080c0d0d0e0d260000000000000000000006060606080809090c0c0e0f0c260000000000000000000303030707090909090d0d0f100d2500000000000004040404040408080a0a0a0a0e0e10111023000000000000000004040404050509090a0a0b0b0f110e2400000000000000000303030505050609090b0b0b0f110e240000000000000000000404040606060a0a0a0b0b0f1110230000000001010101010505050707070a0a0a0c0c0f1112210202020202020202060606070707070b0b0c0c0c1012161e03030303030303030303030606060608080b0b0b0d11161f0000000003030303030303030303030307070708080a1221000000000000000404040404040404040404040407070f23000000000000000000040404040404040404040404040d25000000000000000000000303030303030303030303030c2700000000000000000000000000000000000000000000092900000000000000000000000000000001010101010101072b00000000000000000000000000000000020202020202062d00000000000000000000000000000000000003030303042f000000000000000000000000000000000000000303030331000000000000000000000000000000000000000004040233)
  | 3,5 => (57,149,104,0x2b3202410000000000000000252b320342000000000000001f2529300443000000000000171d22252c0544000000001215191d2027320744000000111112181a1f262d084500000d0e0e1115191c232a09460c0c0e0e0e14161a20252c0b4600000d0d0d1214151b2128094700000a0a0f1214181c1f2609470a0b0e0f1115181a2027320b4600000b0e101013151b222d09470000000b0d0f1010101722084800000a0c0c0f0f0f151c2309480000000b0b0c0c0c1219200849000008080b0b0b0f151c25094907070808080c0e151e262c0b480000000707090d141b212708490000000006080f181e24280749000000030a131b1d2327290848000710161c2224282e363c0b4600000d13171d212329353b09470000001012181c1e26303608480000000d0f15191b232b3108490000000c1216181e262e380849000000090f13151b212933084a000000060c101216162228084b000000000d0f1313192329074b00000000000c1010141e24064c00000000090d0d0d171d27074c0000000a0a0a141a202c32084b0000000a0a0b11171d252b084c0000000b0b0c10161c2228084d0000000b0c0d13191d2329084d0000000a0c0d1215161c22084e0000070b0e0f1213191f23094e08080e0e0f10161b1c1f200b4d000000000f101318191c1d074e0000000000001516191a1e054e000000000000151617272f054d000000001314202830373c074b0000000014151d24293035074c0000000000000021262d32044d0000000000000000272e33034d000000000000000000272c024e000000000000000023262b034e000000000000000024292a034d0000000000000000002627024e0000000000000000232427034e0000000000000020242d33044d000000001d1e272d33393c074b000000001d1e242a2d3336074c000000000000262a2d3336054c000000000000282d2e3333054b00000000282b2f30343c40074925282a2c3131383c3d40410b46000026292b2e35393a3d3e094700000026272b323437383b08480000002324282f3033343808490000002125292c3031343508490000001c1e25292a2d2e32084a000000191d222527292b2f084b000000001e222326282b2c074b00000000001f2023252829064c000000001c1c1d21222526074c0000001a1c1d1d20222223084b000000171b1c1d1d212124084c0000001818191d1e1e1e24084d00000019191c1e1e1f2326084d0000001719191d1d1f2024084e00001416191a1a1e1e2026094e101515161a1b1b1b2126290b4d00000016191a1b1b202327084e00000000171a1a1d202125074e00000017171b1d1e212329084d1616181c1c1e1f23262a2d0b4b00001818191c1e1f25272d094c0000001719191d1e24272b084d0000141818191b1f24272d094d00000015151819191f2127084e000014141518181c202529094e1111131515171b2024272d0b4d000010141414161c202228094e000011111111171a1c1d23094e101010101517181c1f23270b4d00000d0d0d121516191b1e094f0000000d0d0e11121316170851000000000c0c0e0e1112130753000000000000090d0d0d0f055500000000000000090a0a0a0457000000000000000008090a03590000000000000000000506025b)
  | 3,6 => (205,206,24,0x25019d)
  | 4,1 => (0,33,352,0xb000000000000000000000000000000000000000000000000000000000000000101010101010101010101010c010000000000000000000000000000000000000000000000000000000000020202020202020202020202020d020000000000000000000000000000000000000000000000000000000000030303030303030303030303030d030000000000000000000000000000000000000000000000000000000000000404040404040404040404040c040000000000000000000000000000000000000000000000000000000000000404040404040404040404040c050000000000000000000000000000000000000000000000000000000000050505050505050505050505050d050000000000000000000000000000000000000000000000000000000000060606060606060606060606060d060000000000000000000000000000000000000000000000000000000006060606060606060606060606070e070000000000000000000000000000000000000000000000000000000707070707070707070707070707070f0800000000000000000000000000000000000000000000000000070707070707070707070707070707080811080000000000000000000000000000000000000000000000000606060606060606060606060606060608091209000000000000000000000000000000000000000000000000000707070707070707070707070707070709110a00000000000000000000000000000000000000000000000007070707070707070707070707070708080a120a000000000000000000000000000000000000000000000000060606060606060606060606060606080909120b000000000000000000000000000000000000000000000000040404040404040404040404040407090a0a120b00000000000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a150a0000000000000000000000000000000000000000000101010101010101010101010101010106090b0b0b150b0000000000000000000000000000000000000000000002020202020202020202020202020202070a0b0b140c0000000000000000000000000000000000000000000303030303030303030303030303030303080a0a0c150c00000000000000000000000000000000000000000000000004040404040404040404040404040408080b120d00000000000000000000000000000000000000000000000404040404040404040404040404040404090c130d0000000000000000000000000000000000000000000000000505050505050505050505050505050a0c0c120c000000000000000000000000000000000000000000000000060606060606060606060606060606060a0a120d00000000000000000000000000000000000000000000000006060606060606060606060606060606060b120d000000000000000000000000000000000000000000000707070707070707070707070707070707070b0b140c0000000000000000000000000000000000000707070707070707070707070707070707070707070a0a0a180a0000000000000000000000000000000006060606060606060606060606060606060606060606060606061a0b0000000000000000000000000007070707070707070707070707070707070707070707070707070707071d0b0000000000000000000000000707070707070707070707070707070707070707070707070707070707071e0a000000000000000000060606060606060606060606060606060606060606060606060606060606060606210800000000000000040404040404040404040404040404040404040404040404040404040404040404040423050000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 4,2 => (0,63,336,0x20102000000000000000000000000000000000000000000000000000000000000000000000000000003030203000000000000000000000000000000000000000000000000000000000000000000000000000404040304000000000000000000000000000000000000000000000000000000000000000000000000040404040405000000000000000000000000000000000000000000000000000000000000000000000005050505050506000000000000000000000000000000000000000000000000000000000000000000060606060606060706000000000000000000000000000000000000000000000000000000000000000006060606060606070807000000000000000000000000000000000000000000000000000000000000000707070707070707080908000000000000000000000000000000000000000000000000000000000000070707070707070707080a09000000000000000000000000000000000000000000000000000000000006060606060606060606090b0a0000000000000000000000000000000000000000000000000000000707070707070707070707090a0d0a0000000000000000000000000000000000000000000000000000000707070707070707070707080b0d0b0000000000000000000000000000000000000000000000000000000006060606060606060606090b0c0c0000000000000000000000000000000000000000000000000000000004040404040404040404090a0c0d00000000000000000000000000000000000000000000000000000000000000000000000000080b0d0d0d00000000000000000000000000000000000000000000000000000000000101010101010101060b0c0b0e00000000000000000000000000000000000000000000000000000000000002020202020202020a0d0a0f00000000000000000000000000000000000000000000000000000000000303030303030303080d0e0b0f00000000000000000000000000000000000000000000000000000000000004040404040404040c0e0a10000000000000000000000000000000000000000000000000000000000004040404040405050a0e0e0b100000000000000000000000000000000000000000000000000000000505050505050506060e0f0f0f0d0f0000000000000000000000000000000000000000000000000000000606060606060606070c0f10100d10000000000000000000000000000000000000000000000000000000000606060606070707080e10100c11000000000000000000000000000000000000000000000000000000000707070707070808080c0f0f0c12000000000000000000000000000000000000000000000000000000070707070708080808080d0d120d12000000000000000000000000000000000000000000000000000000000006060608090909090909110b13000000000000000000000000000000000000000000000000000000000000070707090a0a0a0a0a0f0a140000000000000000000000000000000000000000000000000000000000070708080a0a0a0a0b0b130b14000000000000000000000000000000000000000000000000000000000000060809090b0b0b0b0c110a1500000000000000000000000000000000000000000000000000000000000407090a0a0b0b0c0c0d130b150000000000000000000000000000000000000000000000000000000005080a0a0a0a0c0c0d1114140e14000000000000000000000000000000000000000000000000000101010106090b0b0b0b0d0d0d12120f15000000000000000000000000000000000000000000000000020202020202070a0b0b0c0c0d0d0e0e1016000000000000000000000000000000000000000000000303030303030303080a0a0c0c0c0c0e0f1412160000000000000000000000000000000000000000000000000404040404040408080b0d0d0d0d0f1010170000000000000000000000000000000000000000000000000404040404040404090c0d0d0d0e10141017000000000000000000000000000000000000000000000505050505050505050a0c0c0c0e0e101315121600000000000000000000000000000000000000000000000006060606060606060a0a0d0d0d0f0f1110170000000000000000000000000000000000000000000006060606060606060606060b0d0d0e0e1013121700000000000000000000000000000000000000000000070707070707070707070b0b0c0e0f0f14141216000000000000000000000000000000000000000707070707070707070707070a0a0a0f10101414141514000000000000000000000000000000000000000606060606060606060606060606060b0e10101010151500000000000000000000000000000000000000000707070707070707070707070707070c0f111111141600000000000000000000000000000000000000070707070707070707070707070708080d1011111215160000000000000000000000000000000000000000000006060606060606060606060808090e10101212170000000000000000000000000000000000000000000404040404040404040404070709090e0e11121317000000000000000000000000000000000000000000000000000000000000050508080a0a0f11111312160000000000000000000000000000000000000000000000000001010101010101060609090b0f0f120f1700000000000000000000000000000000000000000000000000000202020202020207070a0a0b0e110e1700000000000000000000000000000000000000000000000000030303030303030308080a0a0a0f120f1600000000000000000000000000000000000000000000040404040404040404040808080b0b1012121214000000000000000000000000000000000000000000000000040404040404040404040409090c101010150000000000000000000000000000000000000000000000000505050505050505050505050a0a0c0e10150000000000000000000000000000000000000000000006060606060606060606060606060a0a0a0f12140000000000000000000000000000000000000000060606060606060606060606060606060b0b0f0f1412000000000000000000000000000000000707070707070707070707070707070707070b0b0b0e0e0e180f000000000000000000000000000000000707070707070707070707070707070707070707070a0a0a1810000000000000000000000000000006060606060606060606060606060606060606060606060606061a10000000000000000000000007070707070707070707070707070707070707070707070707070707071d0f000000000000000000000707070707070707070707070707070707070707070707070707070707071e0d00000000000000060606060606060606060606060606060606060606060606060606060606060606210a000000000004040404040404040404040404040404040404040404040404040404040404040404042306000000000000000000000000000000000000000000000000000000000000000000000000000000002802)
  | 4,3 => (2,91,160,0x131b021c000000000000000000000000000000121319031d000000000000000000000000000010111315041e0000000000000000000000000f0f1214151b061e0000000000000000000000080d0d12131519071f00000000000000000009090909111314151d091f0000000000000a0a0a0a0a0f1313151b1d1e0c1e0000000000080a0a0a0a0b0b131314171b1c0d1f000000000000090b0b0b0b0c1112141517180c200000000000000a0a0b0b0c0c0d13131516190c2100000000000a0a0a0a0c0c0d11131417191f0d21000000000000000b0b0b0d0d0d121217181b0b2200000000000000000b0c0c0d0d0e0e16181b0a23000000000000000a0c0c0c0c0e0f1416191f0b2300000000000000000b0d0d0d0d0f1015181b0a2400000000000000090c0d0d0d0e1014171a1d0b240000000000050a0c0c0c0e0e1013151920220d2300000000000000000a0d0d0d0f0f11181c1e0a24000000000000000000000d0d0e0e10171b1d0825000000000000000000000b0c0e0f13191c1f082500000000000000000000070a0a0a1015171b0826000000000000000000000006060e11131b21072600000000000000000000070c1112171c212208250000000000000000000007080d1013181d1e08260000000000000000000009090e1314181e2208260000000000000000090a0a121414191e22220a250000000000080a0a101315151a1a1e2323230d2300000000000009090c11141516161e1f1f1f0c2400000000000007070c0d121616171c1f20200c2500000000000003030b0d0d151717181e20200c2600000000000404090c0c131616181c1f1f220d2600000000000000050a0a0f141418181d1d220b27000000000000000006060e101017171919210a280000000000000007070c0f0f151518181f220b28000000000000000008080d0d111116161b210a290000000000000008080909111212121a1f200b2900000000000909090a0f111213181a1e20250d2800000000000000000a0b0f101314181a1c240a29000000000000000000000b0c121314181b20082a000000000000000000000c10121214171a22082a000000000000000000000c0c10101313131b082b00000000000000000000000c0c111111191e072b000000000000000000000d0d0d0d151a1d25082a000000000000000000000e0e0e0e1316161e082b000000000000000000000e0e0f0f14141c21082b00000000000000000f0f0f0f1010181d1f250a2a00000000000e0f1010101116191d1f2326260d280000000000000e101011111216171d1f24240c290000000000000f0f0f1111121213191d1e200c2a00000000000d0f10101012121317191a1e200d2a00000000000b0b1010101012121317171a1c0d2b0000000707070c0c111111111313131718180f2b0707080808080d1011111212131314141e23122a000000080909090e10101212121214151a1f0f2b00000000090a0a0e0e111313131315161a1b0e2b0000000a0a0a0a0f0f121313141416171f230f2a09090b0b0b0b0f1212141415171b1d1f2224122800000a0a0b0b0b10101313141517191b1e20102900000a0a0a0a0c0c111113131515171a1a1c10290b0b0b0b0b0b0d0d11111414141616181e211228000000000c0d0d1013131515171a1d1d22220e260c0c0c0c11111314141618181d1e1e22222212230000000d0d0d111111141414191a1a1e1e1e0f2400000000000d0d0d0d1010101516161a1a1a0d2500000000000c0c0c0c0c0c0c1114161616160d2500000000000d0d0d0d0d0d0d0d12151717170d260000000000000d0d0d0d0d0e0e13161717180c2600000000000c0c0c0c0e0e0f0f14161818190d2500000000000a0a0a0a0d0d0f0f10141717190d2600000000000606060b0b0d0e0f10151517190d2600000007070707070b0b0e0e1010151518190f2507070707070707070c0c0f0f11111618181a1223000000060606060608080d0d1010121616190f2400000000040404070707090c0e0f111215180e2400000000000005050808080d0d10101114170c2300000000010606060909090e0e10101015180e21020202020707070a0a0a0e0e0e1111161818121e000000030303030808080a0a0a0f0f1216160f1f000000000404040404080808080b0d1012140e1f00000004040404040404040909090e0e10120f1e05050505050505050505050a0a0a0e0e0e13121c000606060606060606060606060a0a0a0a0f111c0000000606060606060606060606060606060f1e0000000007070707070707070707070707070e200000000000000707070707070707070707070c220000000000000006060606060606060606060b240000000000000000070707070707070707070a260000000000000000000000000707070707070628000000000000000000000000000000060606032a)
  | 4,4 => (46,131,120,0x3c014900000000000000000034383b43044800000000002c3234393b41434408460000000026282e3233393d414209470000002223282c2e2f353b3c3e0a4800001c202026282b2c3337383c0b491a1c1c1c242627282f3435383c0d4900001b1c212526282c303135380b4a0000001b1d222326282c2f31340a4b00001c1c1e1f2427282b2d2f300b4b0000001d1d1f20252628292b2c0a4c00001d1e1e20212727292a2d370b4c1c1e1e20212527282b2d333c420d4b00000000212126262b2c2f383e094c0000000000000022292a2d3339064d00000000000000002a2d2f3336054d000000000000000000292e2f32044e0000000000000000252d2f323a054e00000000000000000030363c42044d0000000000000000000000363c024e0000000000000000000000373a024e00000000000000000033363c3f044d000000000000000037393d4446054b00000000000000000035394042044c0000000000000000002f333a3c044d0000000000000000002d34383a044d00000000000000000029303436044e0000000000000000282e33353b054e00000000000000000032373d40044d0000000000000000000000383c024e00000000000000000000003438024e0000000000000000002f333d43044d000000000000000034393e4344054b000000000000000000353a3f40044c00000000000000002e31363b3c054c000000000000002d3236384044064b00000000292c3234363b404444094927282c323237373c3c404545450d460000282e2e333338383c4141410b470000002a2a2f2f3434383d3d3d0a4800000026292b2b2f30343939390a4900000022272a2b2c2c343535350a490000002223282c2c2d323536360a4a000000212323292d2d2e3236360a4b0000002222252a2c2e2e3335380a4b000000202025262a2e2e2f33380a4c00001b1c2425262c2d2e2f37380b4c1a1c2121242a2a2a2d3537383b0d4b00000000222626262b3035363b094c0000000000000025272c303239064d0000000000000000282f31363b054d0000000000000000002d2e3137044e0000000000000000272b2e3139054e0000000000000000002a31383b044d00000000000000000000003338024e00000000000000000000003339024e0000000000000000002a323738044d00000000000000003234383a3f054b0000000000000000003234363e044c0000000000000000002e32353a044d0000000000000000002e30343c044d000000000000000000292b2d35044e000000000000000025282a2f34054e0000000000000000002b2e3139044d00000000000000000000002a32024e0000000000000000000000232b024e00000000000000000021262e33044d0000000000000000252c32353d054b000000000000000000262b2e36044c00000000000000001f2427272f054c000000000000002025252a3237064b000000001e1e2126283035373d09491a1a1f2126292e3135373b3e3e0d4600001b1d20272a2e2f35373c3c0b4700000019192126282b313336380a48000015151d2224282b2f2f34380b48000000161b1e2024252b2b30320a49000016171b1c202123292c2e300b49161717181c1c1d2327282a30320d4800001517171818191f2324262a0b4a0000001516161818191d1f20240a4c00000000151515161818191c1d094e0000000000111111161616181808500000000000000000001212121704520000000000000000000000000e0154)
  | 4,5 => (176,177,24,0x43019d)
  | 5,1 => (0,65,312,0x400000000000000000000000000000000000000000000000000000000000000000001010101010501000000000000000000000000000000000000000000000000000000000000000202020202020602000000000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000000000004040404040404040804000000000000000000000000000000000000000000000000000000000505050505050505050905000000000000000000000000000000000000000000000000000000050505050505050505050a06000000000000000000000000000000000000000000000000000606060606060606060606060c06000000000000000000000000000000000000000000000000070707070707070707070707070d07000000000000000000000000000000000000000000000008080808080808080808080808080e08000000000000000000000000000000000000000000000808080808080808080808080808090f0900000000000000000000000000000000000000000009090909090909090909090909090909100a000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a120a0000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b100b000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0c0f0c000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0c0c0f0d000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0c0d0d0f0d000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0d0e0f0e000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0e0f0f000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0f100000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0e0e0f0f0f1010000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0e0f0f0f0f0f0f120f0000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0f10101010101010000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0e0e10111111110f11000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0e0f0f111111110f12000000000000000000000000000000000000000000000a0a0a0a0a0a0a0d0f1010121212120f12000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0e1011111212130f13000000000000000000000000000000000000000000000b0b0b0b0b0b0b0c0c0f11111111130f14000000000000000000000000000000000000000000000a0a0a0a0a0a0c0d0d1012121212140f14000000000000000000000000000000000000000000000808080808080b0d0e0e11121213130f15000000000000000000000000000000000000000000050505050505090c0e0f0f1111131414101500000000000000000000000000000000000000000000000000060a0d0f0f0f0f121414141412140000000000000000000000000000000000000000010101010101070b0e10101010131515151115000000000000000000000000000000000000000002020202020202080c0f101011111415151116000000000000000000000000000000000000000303030303030303090d0f0f1112121414161216000000000000000000000000000000000000000404040404040404040a0d0d1012121212151217000000000000000000000000000000000005050505050505050505050a0a0e1113131313161417000000000000000000000000000005050505050505050505050505050b0f12131314141616171600000000000000000000000000000006060606060606060606060606060c10121214141414161700000000000000000000000000000000070707070707070707070707070d101013151515151517000000000000000000000000000008080808080808080808080808080d0d1114151515151517160000000000000000000000080808080808080808080808080808080e1214141414141414141a14000000000000000000000009090909090909090909090909090909090f12121515151515151a1500000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f1315151515151a16000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a101313141414161816000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b10101212121512170000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f13161317000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a101416161216000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1114141217000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c111115121700000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c121515141600000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d121214141417140000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111161500000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12141500000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1212141400000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111171200000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f1a0f000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a18100000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b191000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1a0f00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1d0d00000000080808080808080808080808080808080808080808080808080808080808080808210a050505050505050505050505050505050505050505050505050505050505050505050505052506000000000000000000000000000000000000000000000000000000000000000000000000002505)
  | 5,2 => (5,96,200,0x18011900000000000000000000000000000000000000001818190319000000000000000000000000000000000000001717171a041a000000000000000000000000000000000000141718181a051b0000000000000000000000000000000000121416181819061c0000000000000000000000000000000610141417171a1c081c000000000000000000000000000007070d141515151a1b091d000000000000000000000000000707080812151616191c0a1e000000000000000000000008080808090f141616171c1d0c1e000000000000000000000808090909090a121515181b1d0d1f0000000000000000090909090a0a0a0a0f131318191d1d0f1f00000000000a0a0a0a0a0a0a0a0a0a1010171a1d1e1e1e121e00000000000000000a0b0b0b0b0b0b0b0b151a1b1e1f1f0f1f000000000000000000000c0c0c0c0c0c0c12191b1d1f1f0d2000000000000000000000000d0d0d0d0d0d0d171b1b1e1e0c21000000000000000000000d0d0d0d0d0e0e141b1c1c1c210d210000000000000000000000000e0e0e0e0f0f191c1d1d200b22000000000000000000000000000f0f0f0f10161b1d1d1e0a230000000000000000000000000f0f10101011191c1c1f220b23000000000000000000000000001010101011161a1a1f200a2400000000000000000000000010111111111117171e20220b24000000000000000000000f111212121212121c202023230d23000000000000000000000000121212121313191e2021210b24000000000000000000000000001313131314141e1f21220a250000000000000000000000001213131414151b202022230b25000000000000000000000000001212141515161e2021230a260000000000000000000000001313131515161b1f1f21230b2600000000000000000000141414141516161c1c202222240d2500000000000000000000001414141414161717212121230c260000000000000000000015151515151517181e212222220d2600000000000000001515151515161618192122222323230f2500000000001414141414161617191e202223232323232312230000000000000000151515151717191d1f2224242424240f24000000000000000000001616161618181a2023232424240d2500000000000000000000001616171717191d21212323230c2600000000000000000000171717171818181e1e212121260d26000000000000000000000000171718181919191e1e1e250b2700000000000000000000000000161618191919191919230a28000000000000000000000000171717191a1a1a1a1a20270b28000000000000000000000000001718181a1b1b1b1b1b250a29000000000000000000000000161819191b1b1b1b1c22270b29000000000000000000001417191a1a1c1c1c1c1d2528280d28000000000000000000000000181a1a1b1c1c1d1d2226260b2900000000000000000000000000181a1b1b1b1d1d1d23230a2a0000000000000000000000001616191b1c1c1e1e1e1e280b2a0000000000000000000000000017171a1c1d1d1e1e1f250a2b0000000000000000000000001718181b1d1d1d1d1f20280b2b00000000000000000000161818191c1e1e1e1e202527290d2a0000000000000000000000171719191c1d1e1e1e2024260c2b00000000000000000000151717181a1a1d1d1d1f1f21270d2b00000000000000001215151819191b1e1e1e1e202428280f2a00000000000d12121414141a1a1d1e1e1f1f25252828281228000000000000000d111111151a1b1b1d1d1f2020252525102900000000000000000c0c0c1216191b1b1b1b1e202020200f2a000000000000000d0d0d0d13171a1c1c1c1c1f21212127102a00000000000000000d0d0e0e14181b1c1c1d1d202121220f2b000000000000000c0c0e0e0f14191b1b1d1d1e20202227102b00000000000a0a0d0d0f0f1515191c1c1e1e1e21222628122a0000000000000b0b0b0e0e1010161a1a1c1d1f1f212123112b00000000000b0c0c0c0c0f0f11151a1a1b1e1e1f1f2226122b0000000a0c0c0d0d0d0d10101616191b1c1e1e1e212427142a080b0b0d0d0e0e0e0e11111616161c1c1c1f1f2225272717280009090c0c0e0e0f0f0f0f111111171b1d1d1d2020222216290000000000000000000000000012151b1d1d1e1e2020230a290000000000000000000000001016161c1c1e1e1e1e24240b2800000000000000000011111117171a1c1f1f1f1f2424240e26000000000011121212121717171d1f1f1f1f1f23232323122300000000000000001212121212181c1e1e1e1e1e1e1e1e0f240000000000000000000013131313191c1c1f1f1f1f1f1f0d25000000000000000000001313141419191d1f1f1f1f1f200d25000000000000000000001212141414141a1d1d1e1e1e200d26000000000000000000000013131515151a1a1c1c1c1f200c26000000000000000000001114141515151919191d1f1f210d25000000000000000000000e12121414141414141a1d1d200d26000000000000000000000000001212151515151a1a1c1f0a260000000000000000000000000000131515151519191d200925000000000000000000000000001313141414141a1e20200a2300000000000000000000000000001012121212151b1e1e0924000000000000000000000000000b0f0f0f0f1313191b1c0a240000000000000000000000000a0a0a0a1010141419191d0b230000000000000000000b0b0b0b0b0b11111414141a1d1d0e2100000000000c0c0c0c0c0c0c0c11111115151a1a1c1c1c121e00000000000000000c0c0c0c0c0c0c0c121215151919190f1f0000000000000000000d0d0d0d0d0d0d0d1212121414160e1f00000000000000000d0d0d0d0d0d0d0d0d0d11111111170f1e00000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c120f1f00000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0c21000000000000000000000000000d0d0d0d0d0d0d0d0d0d0a2300000000000000000000000000000c0c0c0c0c0c0c0c0c09250000000000000000000000000000000000000a0a0a0a0a05270000000000000000000000000000000000000000000b0b0229)
  | 5,3 => (51,136,160,0x3c420248000000000000000000000000000000393b3f0349000000000000000000000000003434393a44054900000000000000000000313234373a3f44450848000000000000000000282e303035363c41420949000000000000002326292f313436373c3d450b4900000000232324282a2f3235373b3d4145450e481b22242426292a2f323238383d424246464612460000000025272a2a2f2f3333393d3d4343430e47000000000000002a2a2a3030373a3d3e3e3e0b480000000000000000002b2b2b353a3b3e3f3f09490000000000000000002c2c32393b3d3f3f4609490000000000000000002c2c2d373b3b3e3e41094a000000000000000000000000343a3c3c3c41064b000000000000000000000000003a3b3d4046054b0000000000000000000000000000393c3e41044c0000000000000000000000000037393d4044054c000000000000000000000000003b3e3f4449054b00000000000000000000000000003d3d3f44044c00000000000000000000000000003b3b3e43044d00000000000000000000000000003a3a3f46044d000000000000000000000000000038383d41044e0000000000000000000000000033393c3f42054e00000000000000000000000000003c3d4649044d000000000000000000000000000000004144024e000000000000000000000000000000004245024e00000000000000000000000000003e404749044d000000000000000000000000004244474a4a054b000000000000000000000000000042424545044c000000000000000000000000000040404343044d00000000000000000000000000003e414144044d00000000000000000000000000003c3e3f3f044e00000000000000000000000000373a3a4046054e00000000000000000000000000353e414647054d0000000000000000000000000000393f4142044e00000000000000000000000000343e404247054e0000000000000000000000003a3e40424547064d000000000000000000353a3a3e4042464648094b0000000000000000003435353b3b3f414143094c000000000000000000333436363a40404246094c0000000000000032323435353b3f3f4145450b4b000000003333333335363b3c4040404646460e4930303333343436373c40404141414646464612460000000032343435373c3e404141414141410e47000000000000003535373b3d4042424242420b480000000000000000003636383e4141424242094900000000000000000035373b3f3f4141414409490000000000000000003636363c3c3f3f3f44094a00000000000000000000000037373c3c3c43064b000000000000000000000000003737374144054b000000000000000000000000000038383e43044c000000000000000000000000003638394142054c00000000000000000000000000393e404247054b0000000000000000000000000000393d3f46044c000000000000000000000000000037383a42044d000000000000000000000000000036393d44044d00000000000000000000000000003335373e044e000000000000000000000000002e32323640054e00000000000000000000000000002d374047044d000000000000000000000000000000003a41024e000000000000000000000000000000003943024e0000000000000000000000000000363c4247044d000000000000000000000000003c3d454848054b00000000000000000000000000003b424646044c0000000000000000000000000000383b4143044d0000000000000000000000000000383c3c42044d00000000000000000000000000003339393f044e000000000000000000000000003134343a3c054e000000000000000000000000003137373b45054d00000000000000000000000000003232323c044e000000000000000000000000002f2f2f393f054e0000000000000000000000002a2a343a3d45064d0000000000000000002a2b3134353d424446094b000000000000000000292b2c31323a3c3e43094c0000000000000000002a2a2c2d35383a3e40094c000000000000002a2a2b2d323335393b3d430b4b0000000029292b2b2d303234363a3c4044440e4926292a2a2b2b2d313133393b3b4141444444124600000000272a2a2a2c2c2e3438383c3c41410e480000000000000028292b2b2d31333339393a0b4a000000000000000000272a2a2a2c30303434094c000000000000000000002226292a2a2b2b30084e00000000000000000000000000232727292905500000000000000000000000000000002225270352000000000000000000000000000000001f230254)
  | 5,4 => (186,187,24,0x5c019d)
  | 6,1 => (5,97,152,0x18011800000000000000000000000000000018180219000000000000000000000000001919191904190000000000000000000000001a1a1a1a1a051a0000000000000000000000181a1a1a1a1b061b000000000000000000001919191b1b1b1b071c000000000000000019191a1a1a1b1b1c1c091c0000000000000017191a1a1a1a1a1a1c1d0a1d0000000000001718181a1b1b1b1b1b1b1d0b1e0000000000001819191b1c1c1c1c1c1c1e0b1e00000000000000191a1a1c1c1c1c1d1d1d0a1f000000000000181a1b1b1d1d1d1d1e1e1e0b1f0000000000001b1c1c1d1d1e1e1e1e1e1e0b1e000000000000001c1c1c1c1e1f1f1f1f1f0a1f000000000000001b1d1d1d1d1f202020200a2000000000000000001c1d1d1e1e202020200921000000000000001a1c1c1e1f1f212121210a21000000000000001a1a1a1d1f20202121220a220000000000000000001b1b1e202020202208230000000000000000001c1c1f212121212308230000000000000000001d1d1d202121222208240000000000000000001e1e1e20202223230824000000000000001e1e1e1e1e21232323230a23000000000000001f1f1f1f1f1f222424240a240000000000000000202020202020232424092500000000000000202020202121212323250a25000000000000001f2121212121212121240a2600000000000020202121222222222222250b2600000000000020202223232323232325250b25000000000000000021232323232323232309260000000000000000222424242424242424092600000000000023232424242424242424240b2500000000000023232323232323232323230b2300000000000000242424242424242424240a2400000000000000252525252525252525250a250000000000000000252525252525252525092600000000000000262626262626262626260a2600000000000000252626262626262626270a270000000000000000002525252525252527082800000000000000000026262626262626280828000000000000000000242626262626272708290000000000000000002424252525272828082900000000000000232323232326282828280a2800000000000000242424242424272929290a290000000000000000242424242525282929092a000000000000002223232325262628282a0a2a000000000000001f2121212426262626290a2b0000000000001e1e1e1e2225272727272a0b2b0000000000001f1f1f2326272728282a2a0b2a000000000000001f2020242626282828280a2b0000000000001e202121242427292929290b2b00000000001f21212121252829292929290c2a00001d20222222222628282828282828280f2800001a1e212222232326262929292929290f290000161b1f2121232323232729292929290f2a0000171c1f1f222424242427272828282a0f2a000011181c1c20232424242424262626290f2b00121218181d212323232323232323272a102b121212191e212124242424242424282a2a112a131313131a1e1e22242424242425252828112b0000000000000000222323232525252529092b0000000000001f212121242626262629290b2a00000000001e1e222526262626262828280c28000000000000000023252525252525252509290000000000000000232326262626262626092900000000000020202426262626262626260b2800000000002124242525252525252525250c2600002121232323232323232323232323230f2300001d1d202020242424242424242424240f24000000171c1c1c212424242424242424240e250000161616161d212123232323232323250f25000017171717171d1d20202021212121240f2600000017171717171c1c1c1e1e1e1e22250e260000000000161616161a1a1a1a1f2325250c25000000000000000014141414141b2023230926000000000000000015151515151c20202409260000000000001616161616161c1c2124240b2500000000001616161616161d21212323230c230000000000000000171717171d1d2020200924000000000000000017171717171c1c1c21092400000000000016161616161616161d21210b230000000000171717171717171d1d2020200c21000017171717171717171c1c1c1e1e1e1e0f1e000016161616161616161616161a1a1a1a0f1f000014141414141414141414141414141b0f1f001515151515151515151515151515151b101f00001515151515151515151515151515150f2100000000001414141414141414141414140c230000000000000000001212121212121212082500000000000000000000000f0f0f0f0f0f0627000000000000000000000000101010101005290000000000000000000000000000001010022b)
  | 6,2 => (53,140,104,0x450147000000000000004343464604460000000000003c43434444054700000000003a3d41424445064800000038383d3e43434546084800003035353c3e4143444609492a2a31313a3e3e424244460b492b2b373e3e3f3f434545470b480000333c3d3f404444444609490000393e3e4041444545450949353c3e3f414445454646460b483d3f4143454646464646460b46000040404245474747474709470000003f41434646474747084800000040404044444646460849000000004141414444444907490000000000414141414148064a0000000000424242424246064b000000000041424242434a064b00000000003f4141414448064c000000003c3f3f3f44454a074c00000000003c4345484b4b064b0000000000000045454949044c0000000000000000464646034d000000000000004646474b044d0000000000000000004748024e000000000000000000484b024e0000000000000046484a4c044d0000000000000000474749034e000000000000004646484a044e0000000000464647474b4b064d00000000454648484b4b4b074b0000000000434648484848064c0000000000444447494949064d000000000045454849494a064d000000000045454648484a064e000000004343464646494a074e0000003f4343434749494b084d000000393f3f3f4647474a084e0000393939394446464649094e383a3a3a4144444447474a0b4d003b454545454548484a4a0a4b0000000045464646464848074c0000000000464646464646064c0000000047474747474747074b00454647474747474747470a4945464646464646464646460b460000474747474747474747094700000045474747474747470848000000424545454646464608490000000042424444444449074900000000003e4141414148064a0000000000383d3d3d3d46064b000000000037373737434a064b0000000000383838383f48064c000000003939393939454a074c0000000000393a41484b4b064b000000000000003b454949044c0000000000000000414646034d000000000000003b42424b044d0000000000000000003c48024e000000000000000000444b024e000000000000003e484a4c044d0000000000000000444749034e000000000000003e43454a044e00000000003d3d3f474b4b064d000000003e4348484b4b4b074b00000000003d4444484848064c00000000003d3e3e444444064d00000000003c3e3e3e3e4a064d00000000003a3d3f3f3f46064e000000003b3b3e3f3f404a074e0000003b3c3e3e4046494b084d0000003a3c3c3c3f404547084e0000383a3b3d3d3f3f4149094e3838393c3c3d3d4045474a0b4d3a3a3c3c3c3f4346484a4a0b4b00003a3a3a3d3d40444646094c0000393b3b3b3e3e404046094c363a3b3b3c3c3e3e4247470b4b383a3a3c3c3c3c434347470b4a00003538383b3d3d3d3d43094c00000035353535393c3d3d084e000000000034363636363a065000000000000032353636370552000000000000002f333535045400000000000000000000330156)
  | 6,3 => (192,193,24,0x71019d)
  | 7,1 => (49,134,136,0x4801490000000000000000000000464648480448000000000000000000004646464646054900000000000000004747474747474707490000000000464747474747474747470a480046464646464646464646464646460e464245474747474747474747474747470f470043464747484848484848484848480e480044444646484848484848484848480e494444444447494949494949494949490f4900000000454849494949494949494a0b4a00000000000000484848484848484a084b00000000000000004949494949494b074b000000000000000000494949494a4a064c0000000000000000474848484a4b4b074c00000000000000000046494b4b4b4b064b00000000000000000000004a4c4c4c044c0000000000000000000000004b4c4c034d0000000000000000000000494b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e00000000000000000000004b4b4d4d044d0000000000000000000000004b4b4b034e00000000000000000000004c4c4c4c044e0000000000000000004b4c4c4c4c4c064d0000000000000000004b4b4b4b4b4b064b00000000000000000000004c4c4c4c044c0000000000000000000000004c4c4c034d00000000000000000000004b4b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e0000000000000000000000474b4d4d044d000000000000000000000000484b4b034e00000000000000000000004848484c044e000000000000000000494949494c4c064d0000000000000000494949494b4b4b074b000000000000000000484848484848064c000000000000000049494949494949074c000000000000004949494949494949084b0000000048484848484848484848480b494646464646464646464646464646460f460047474747474747474747474747470e470048484848484848484848484848480e480048484848484848484848484848480e494949494949494949494949494949490f4900000000494949494949494949494a0b4a00000000000000484848484848484a084b00000000000000004949494949494b074b000000000000000000494949494a4a064c0000000000000000484848484a4b4b074c00000000000000000046494b4b4b4b064b00000000000000000000004a4c4c4c044c0000000000000000000000004b4c4c034d0000000000000000000000494b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e00000000000000000000004b4b4d4d044d0000000000000000000000004b4b4b034e00000000000000000000004c4c4c4c044e0000000000000000004b4c4c4c4c4c064d0000000000000000004b4b4b4b4b4b064b00000000000000000000004c4c4c4c044c0000000000000000000000004c4c4c034d00000000000000000000004b4b4b4d044d00000000000000000000000000494c024e000000000000000000000000004a4d024e0000000000000000000000474b4d4d044d000000000000000000000000484b4b034e00000000000000000000004848484c044e000000000000000000494949494c4c064d0000000000000000494949494b4b4b074b000000000000000000484848484848064c000000000000000049494949494949074c000000000000004949494949494949084b0000000047474848484848484848480b494444464646464646464646464646460f460040434343474747474747474747470e47003f3f3f3f444747474747474747470e484040404040444446464646464646480f480040404040404040434343444444440e4a00000000003f3f3f3f3f3f3f4141410a4c00000000000000003d3d3d3d3d3d3d074e000000000000000000003e3e3e3e3e055000000000000000000000003e3e3e3e045200000000000000000000000000003d0154)
  | 7,2 => (182,183,24,0x84019d)
  | 8,1 => (178,179,24,0x8f019d)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 2 rfl
    (every_append 2 (every_zero (RO 1 0)) v_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 2 rfl
    (every_append 2 (every_zero (RO 1 1)) v_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 2 rfl
    (every_append 2 (every_zero (RO 1 2)) v_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 2 rfl
    (every_append 2 (every_zero (RO 1 3)) v_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 2 rfl
    (every_append 2 (every_zero (RO 1 4)) v_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 2 rfl
    (every_append 2 (every_zero (RO 1 5)) v_1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 2 rfl
    (every_append 2 (every_zero (RO 1 6)) v_1_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 2 rfl
    (every_append 2 (every_zero (RO 1 7)) v_1_7_0.out rfl)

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
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 60 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 60 rfl
    (every_append 60 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 86 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 86 rfl
    (every_append 86 (every_zero (RO 2 4)) v_2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 120 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 120 rfl
    (every_append 120 (every_zero (RO 2 5)) v_2_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 158 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 158 rfl
    (every_append 158 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 65 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 65 rfl
    (every_append 65 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 100 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 100 rfl
    (every_append 100 (every_zero (RO 3 3)) v_3_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 149 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 149 rfl
    (every_append 149 (every_zero (RO 3 4)) v_3_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 206 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 206 rfl
    (every_append 206 (every_zero (RO 3 5)) v_3_5_0.out rfl)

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
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 63 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 63 rfl
    (every_append 63 (every_zero (RO 4 1)) v_4_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 91 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 91 rfl
    (every_append 91 (every_zero (RO 4 2)) v_4_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 131 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_zero (RO 4 3)) v_4_3_0.out rfl)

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
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 65 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 65 rfl
    (every_append 65 (every_zero (RO 5 0)) v_5_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 96 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 96 rfl
    (every_append 96 (every_zero (RO 5 1)) v_5_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 136 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 136 rfl
    (every_append 136 (every_zero (RO 5 2)) v_5_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 187 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 187 rfl
    (every_append 187 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 97 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 97 rfl
    (every_append 97 (every_zero (RO 6 0)) v_6_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 140 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 140 rfl
    (every_append 140 (every_zero (RO 6 1)) v_6_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 193 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 193 rfl
    (every_append 193 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 134 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 134 rfl
    (every_append 134 (every_zero (RO 7 0)) v_7_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 183 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 183 rfl
    (every_append 183 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

end St157

namespace N157

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 157 | 3 => 205 | 4 => 176 | 5 => 186 | 6 => 192 | 7 => 182 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 19 | 3 => 37 | 4 => 67 | 5 => 92 | 6 => 113 | 7 => 132 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St157.stages r (9-r) (cut r) 157 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 19)

theorem comp2 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37)

theorem comp3 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67)

theorem comp4 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67) (Nat.pow 2 92)

theorem comp5 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl, show cb 5 = 92 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c1 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem r_147_132 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 118 with g | g
  · exact R5 c r_147_132_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_132_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_132_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_132_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_132_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c r_147_132_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c2 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem r_147_133 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_133_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    · exact R5 c r_147_133_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      · exact R5 c r_147_133_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        · exact R5 c r_147_133_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          · exact R5 c r_147_133_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c r_147_133_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c1 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c2 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c3 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c4 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c5 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c6 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem r_147_134 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 118 with g | g
  · exact R5 c r_147_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 121 with g | g
    · exact R5 c r_147_134_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      · exact R5 c r_147_134_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        · exact R5 c r_147_134_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 129 with g | g
          · exact R5 c r_147_134_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 131 with g | g
            · exact R5 c r_147_134_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 133 with g | g
              · exact R5 c r_147_134_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_134_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem r_147_135 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_135_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        · exact R5 c r_147_135_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          · exact R5 c r_147_135_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 133 with g | g
            · exact R5 c r_147_135_c5.out (by omega) (by omega) hf hst
            ·
              exact R5 c r_147_135_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c1 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c2 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c3 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem r_147_136 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 118 with g | g
  · exact R5 c r_147_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 122 with g | g
    · exact R5 c r_147_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      · exact R5 c r_147_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_136_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_136_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_147_136_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 134 with g | g
              · exact R5 c r_147_136_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 135 with g | g
                · exact R5 c r_147_136_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_147_136_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c6 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c7 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c15 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c16 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem r_147_137 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 117 with g | g
  · exact R5 c r_147_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 119 with g | g
    · exact R5 c r_147_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_137_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_137_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_137_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 125 with g | g
            · exact R5 c r_147_137_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 126 with g | g
              · exact R5 c r_147_137_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_137_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 129 with g | g
                  · exact R5 c r_147_137_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 130 with g | g
                    · exact R5 c r_147_137_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 131 with g | g
                      · exact R5 c r_147_137_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 132 with g | g
                        · exact R5 c r_147_137_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 133 with g | g
                          · exact R5 c r_147_137_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 134 with g | g
                            · exact R5 c r_147_137_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 135 with g | g
                              · exact R5 c r_147_137_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 136 with g | g
                                · exact R5 c r_147_137_c15.out (by omega) (by omega) hf hst
                                ·
                                  exact R5 c r_147_137_c16.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c2 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c3 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c10 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c11 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem r_147_138 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 122 with g | g
    · exact R5 c r_147_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      · exact R5 c r_147_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        · exact R5 c r_147_138_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_138_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_147_138_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 133 with g | g
              · exact R5 c r_147_138_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 134 with g | g
                · exact R5 c r_147_138_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 135 with g | g
                  · exact R5 c r_147_138_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 136 with g | g
                    · exact R5 c r_147_138_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 137 with g | g
                      · exact R5 c r_147_138_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_147_138_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c2 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c3 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem r_147_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 122 with g | g
    · exact R5 c r_147_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      · exact R5 c r_147_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_139_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          · exact R5 c r_147_139_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_147_139_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 134 with g | g
              · exact R5 c r_147_139_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 135 with g | g
                · exact R5 c r_147_139_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 136 with g | g
                  · exact R5 c r_147_139_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 137 with g | g
                    · exact R5 c r_147_139_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 138 with g | g
                      · exact R5 c r_147_139_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_147_139_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c3 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem r_147_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      · exact R5 c r_147_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_140_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          · exact R5 c r_147_140_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 133 with g | g
            · exact R5 c r_147_140_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 134 with g | g
              · exact R5 c r_147_140_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 135 with g | g
                · exact R5 c r_147_140_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 136 with g | g
                  · exact R5 c r_147_140_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 137 with g | g
                    · exact R5 c r_147_140_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 138 with g | g
                      · exact R5 c r_147_140_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 139 with g | g
                        · exact R5 c r_147_140_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_140_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_147_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_141_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_141_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 133 with g | g
            · exact R5 c r_147_141_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 135 with g | g
              · exact R5 c r_147_141_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 136 with g | g
                · exact R5 c r_147_141_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 137 with g | g
                  · exact R5 c r_147_141_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 138 with g | g
                    · exact R5 c r_147_141_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 139 with g | g
                      · exact R5 c r_147_141_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 140 with g | g
                        · exact R5 c r_147_141_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_141_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem r_147_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_142_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_142_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 133 with g | g
            · exact R5 c r_147_142_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 135 with g | g
              · exact R5 c r_147_142_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 137 with g | g
                · exact R5 c r_147_142_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 138 with g | g
                  · exact R5 c r_147_142_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 139 with g | g
                    · exact R5 c r_147_142_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 140 with g | g
                      · exact R5 c r_147_142_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 141 with g | g
                        · exact R5 c r_147_142_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_142_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c14 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        · exact R5 c r_147_143_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_143_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_147_143_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 134 with g | g
              · exact R5 c r_147_143_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 136 with g | g
                · exact R5 c r_147_143_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 137 with g | g
                  · exact R5 c r_147_143_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 138 with g | g
                    · exact R5 c r_147_143_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 139 with g | g
                      · exact R5 c r_147_143_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 140 with g | g
                        · exact R5 c r_147_143_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 141 with g | g
                          · exact R5 c r_147_143_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 142 with g | g
                            · exact R5 c r_147_143_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_147_143_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c14 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c15 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        · exact R5 c r_147_144_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          · exact R5 c r_147_144_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_147_144_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 135 with g | g
              · exact R5 c r_147_144_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 136 with g | g
                · exact R5 c r_147_144_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 137 with g | g
                  · exact R5 c r_147_144_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 138 with g | g
                    · exact R5 c r_147_144_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 139 with g | g
                      · exact R5 c r_147_144_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 140 with g | g
                        · exact R5 c r_147_144_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 141 with g | g
                          · exact R5 c r_147_144_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 142 with g | g
                            · exact R5 c r_147_144_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 143 with g | g
                              · exact R5 c r_147_144_c14.out (by omega) (by omega) hf hst
                              ·
                                exact R5 c r_147_144_c15.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c14 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c15 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c16 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c17 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_145_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_145_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_147_145_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 133 with g | g
              · exact R5 c r_147_145_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 134 with g | g
                · exact R5 c r_147_145_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 136 with g | g
                  · exact R5 c r_147_145_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 137 with g | g
                    · exact R5 c r_147_145_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 138 with g | g
                      · exact R5 c r_147_145_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 139 with g | g
                        · exact R5 c r_147_145_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 140 with g | g
                          · exact R5 c r_147_145_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 141 with g | g
                            · exact R5 c r_147_145_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 142 with g | g
                              · exact R5 c r_147_145_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 143 with g | g
                                · exact R5 c r_147_145_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 144 with g | g
                                  · exact R5 c r_147_145_c16.out (by omega) (by omega) hf hst
                                  ·
                                    exact R5 c r_147_145_c17.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c2 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c14 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c15 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c16 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c17 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    · exact R5 c r_147_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      · exact R5 c r_147_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        · exact R5 c r_147_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          · exact R5 c r_147_146_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 132 with g | g
            · exact R5 c r_147_146_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 134 with g | g
              · exact R5 c r_147_146_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 135 with g | g
                · exact R5 c r_147_146_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 136 with g | g
                  · exact R5 c r_147_146_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 138 with g | g
                    · exact R5 c r_147_146_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 139 with g | g
                      · exact R5 c r_147_146_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 140 with g | g
                        · exact R5 c r_147_146_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 141 with g | g
                          · exact R5 c r_147_146_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 142 with g | g
                            · exact R5 c r_147_146_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 143 with g | g
                              · exact R5 c r_147_146_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 144 with g | g
                                · exact R5 c r_147_146_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 145 with g | g
                                  · exact R5 c r_147_146_c16.out (by omega) (by omega) hf hst
                                  ·
                                    exact R5 c r_147_146_c17.out (by omega) (by omega) hf hst

theorem slice_147 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 147)
    (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 157 (insert 147 C), ∃ T ⊆ insert 157 (insert 147 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨a,c,haC,_,h7a,hf,hst⟩ := slice_core (by decide) cut_le St157.verified cert 128 143 sb_ok
    147 C (by decide) hC hsub (by decide) h7 hno
  have hlt : a < 147 := (Finset.mem_Ico.mp (hsub haC)).2
  have h7a : 132 ≤ a := h7a
  rcases Nat.lt_or_ge a 133 with g | g
  · obtain rfl : a = 132 := by omega
    exact r_147_132 c hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    · obtain rfl : a = 133 := by omega
      exact r_147_133 c hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      · obtain rfl : a = 134 := by omega
        exact r_147_134 c hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        · obtain rfl : a = 135 := by omega
          exact r_147_135 c hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          · obtain rfl : a = 136 := by omega
            exact r_147_136 c hst
          ·
            rcases Nat.lt_or_ge a 138 with g | g
            · obtain rfl : a = 137 := by omega
              exact r_147_137 c hst
            ·
              rcases Nat.lt_or_ge a 139 with g | g
              · obtain rfl : a = 138 := by omega
                exact r_147_138 c hst
              ·
                rcases Nat.lt_or_ge a 140 with g | g
                · obtain rfl : a = 139 := by omega
                  exact r_147_139 c hst
                ·
                  rcases Nat.lt_or_ge a 141 with g | g
                  · obtain rfl : a = 140 := by omega
                    exact r_147_140 c hst
                  ·
                    rcases Nat.lt_or_ge a 142 with g | g
                    · obtain rfl : a = 141 := by omega
                      exact r_147_141 c hst
                    ·
                      rcases Nat.lt_or_ge a 143 with g | g
                      · obtain rfl : a = 142 := by omega
                        exact r_147_142 c hst
                      ·
                        rcases Nat.lt_or_ge a 144 with g | g
                        · obtain rfl : a = 143 := by omega
                          exact r_147_143 c hst
                        ·
                          rcases Nat.lt_or_ge a 145 with g | g
                          · obtain rfl : a = 144 := by omega
                            exact r_147_144 c hst
                          ·
                            rcases Nat.lt_or_ge a 146 with g | g
                            · obtain rfl : a = 145 := by omega
                              exact r_147_145 c hst
                            ·
                              obtain rfl : a = 146 := by omega
                              exact r_147_146 c hst

end N157

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  obtain rfl : a = 157 := by omega
  obtain rfl : b = 147 := by omega
  exact OMA.SumDistinct9.N157.slice_147 C hC hsub hx
