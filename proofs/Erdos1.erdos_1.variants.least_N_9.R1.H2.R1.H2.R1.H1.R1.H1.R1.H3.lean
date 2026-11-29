import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3: largest element 156, second largest in [147,147].
The search engine below is reused from the merged proof of step
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1 (N = 149); all credit for the engine goes to its authors. The
certificate tables and the search slices for N = 156 were recomputed for this step.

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


namespace St156

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (0,2,1208,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101940200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009500)
  | 1,2 => (0,2,1208,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101940300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009500)
  | 1,3 => (0,2,1208,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101940400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009500)
  | 1,4 => (0,2,1208,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101940500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009500)
  | 1,5 => (0,2,1208,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101940600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009500)
  | 1,6 => (0,2,1208,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101940700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009500)
  | 1,7 => (0,2,1200,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009401)
  | 1,8 => (1,2,24,0x1019c)
  | 2,1 => (0,9,368,0x14000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101140100000000000000000000000000000000000000000000000202020202020202020202020202020202020202021502000000000000000000000000000000000000000000020202020202020202020202020202020202020202020217030000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190300000000000000000000000000000000000101010101010101010101010101010101010101010101010101011b0400000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f040000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250300000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,2 => (0,17,368,0x110000000000000000000000000000000000000000000000000000000101010101010101010101010101010101011201000000000000000000000000000000000000000000000000000202020202020202020202020202020202020213020000000000000000000000000000000000000000000000000202020202020202020202020202020202020202140300000000000000000000000000000000000000000000000000000000000000000000000000000000000000001404000000000000000000000000000000000000000000000000010101010101010101010101010101010101010414040000000000000000000000000000000000000000000000000202020202020202020202020202020202020202140500000000000000000000000000000000000000000000000000020202020202020202020202020202020202031306000000000000000000000000000000000000000000000000000000000000000000000000000000000000030414060000000000000000000000000000000000000000000000000101010101010101010101010101010101010104140700000000000000000000000000000000000000000000020202020202020202020202020202020202020202041607000000000000000000000000000000000000000202020202020202020202020202020202020202020202020519060000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190700000000000000000000000000000000000101010101010101010101010101010101010101010101010101011b0700000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f060000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,3 => (0,33,368,0x700000000000000000000000000000000000000000000000000000000000000000000000000010101010101010108010000000000000000000000000000000000000000000000000000000000000000000000020202020202020202090200000000000000000000000000000000000000000000000000000000000000000000000202020202020202020903000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040000000000000000000000000000000000000000000000000000000000000000000000010101010101010101090500000000000000000000000000000000000000000000000000000000000000000002020202020202020202050b0500000000000000000000000000000000000000000000000000000000000000000202020202020202020202030c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000040d0700000000000000000000000000000000000000000000000000000000000001010101010101010101010101040e0800000000000000000000000000000000000000000000000000000000020202020202020202020202020202061008000000000000000000000000000000000000000000000000000000020202020202020202020202020202030611090000000000000000000000000000000000000000000000000000000000000000000000000000000000000304120a0000000000000000000000000000000000000000000000000101010101010101010101010101010101010406140a0000000000000000000000000000000000000000000000000202020202020202020202020202020202020204140b0000000000000000000000000000000000000000000000000002020202020202020202020202020202020202130b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000609140a0000000000000000000000000000000000000000000000000101010101010101010101010101010101010407140b0000000000000000000000000000000000000000000000000000020202020202020202020202020202020205120c0000000000000000000000000000000000000000000000000000020202020202020202020202020202030303120c0000000000000000000000000000000000000000000000000000000000000000000000000000000000030304120d0000000000000000000000000000000000000000000000000000010101010101010101010101010101010405120d0000000000000000000000000000000000000000000000000202020202020202020202020202020202020506140c0000000000000000000000000000000000000000000000000202020202020202020202020202020202020306140d0000000000000000000000000000000000000000000000000000000000000000000000000000000000030306130d0000000000000000000000000000000000000000000000010101010101010101010101010101010101040406150c0000000000000000000000000000000000000002020202020202020202020202020202020202020204040407190a0000000000000000000000000000000000000000000002020202020202020202020202020202020202020205160b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190b00000000000000000000000000000000000101010101010101010101010101010101010101010101010101011b0a00000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f080000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250500000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,4 => (0,59,368,0x20106000000000000000000000000000000000000000000000000000000000000000000000000000000000002020603060000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040700000000000000000000000000000000000000000000000000000000000000000000000000000001010101050508000000000000000000000000000000000000000000000000000000000000000000000000000002020202020506090000000000000000000000000000000000000000000000000000000000000000000000000002020202020203070a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000408090a0000000000000000000000000000000000000000000000000000000000000000000000010101010101010408090b0000000000000000000000000000000000000000000000000000000000000000000000020202020202020206090c0000000000000000000000000000000000000000000000000000000000000000000000020202020202020306090d0000000000000000000000000000000000000000000000000000000000000000000000000000000000030408090d0000000000000000000000000000000000000000000000000000000000000000000000010101010101010406090e0000000000000000000000000000000000000000000000000000000000000000000000000202020202020204080f0000000000000000000000000000000000000000000000000000000000000000000000020202020202020202090f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000910000000000000000000000000000000000000000000000000000000000000000000000000010101010101010708100000000000000000000000000000000000000000000000000000000000000000000000020202020202050b0e090f000000000000000000000000000000000000000000000000000000000000000000000002020202020203090c0910000000000000000000000000000000000000000000000000000000000000000000000000000000000004070a091100000000000000000000000000000000000000000000000000000000000000000000000101010101010405080912000000000000000000000000000000000000000000000000000000000000000000000002020202020205050609120000000000000000000000000000000000000000000000000000000000000000000000020202020203030307091300000000000000000000000000000000000000000000000000000000000000000000000000000000030304070814000000000000000000000000000000000000000000000000000000000000000000000001010101010104050909140000000000000000000000000000000000000000000000000000000000000000000000020202020202020206091500000000000000000000000000000000000000000000000000000000000000000000000002020202020206090815000000000000000000000000000000000000000000000000000000000000000000000000000000000407080c0a14000000000000000000000000000000000000000000000000000000000000000000010101010101010405080c0b1500000000000000000000000000000000000000000000000000000000000000000202020202020202020505090c16000000000000000000000000000000000000000000000000000000000000020202020202020202030303070c0e16000000000000000000000000000000000000000000000000000000000000000000000000000000030304070a0f17000000000000000000000000000000000000000000000000000000010101010101010101010101010404070811170000000000000000000000000000000000000000000000000202020202020202020202020202020205060a0c1416000000000000000000000000000000000000000000000000020202020202020202020202020202020305080a141700000000000000000000000000000000000000000000000000000000000000000000000000000003030606081217000000000000000000000000000000000000000000000000000001010101010101010101010101040406060612160000000000000000000000000000000000000000000000000202020202020202020202020202040404070d1014140000000000000000000000000000000000000000000000000202020202020202020202020202020202050b0e141500000000000000000000000000000000000000000000000000000000000000000000000000000000000006091116000000000000000000000000000000000000000000000000000000010101010101010101010101010104070a111600000000000000000000000000000000000000000000000000000000000202020202020202020202020205080f17000000000000000000000000000000000000000000000000000000000202020202020202020202020303030610170000000000000000000000000000000000000000000000000000000000000000000000000000030303040404101600000000000000000000000000000000000000000000000000000000000101010101010101010101010404050f17000000000000000000000000000000000000000000000000000000000202020202020202020202020202050610170000000000000000000000000000000000000000000000000000000202020202020202020202020303030607111600000000000000000000000000000000000000000000000000000000000000000000000003030304040407081414000000000000000000000000000000000000000000000000010101010101010101010101010101040404050814150000000000000000000000000000000000000000000000000000020202020202020202020202020202040508121500000000000000000000000000000000000000000000000000000202020202020202020202020202020505081214000000000000000000000000000000000000000000000000000000000000000000000000000003030306060814120000000000000000000000000000000000000001010101010101010101010101010101010104040406060609190f00000000000000000000000000000000000000000000020202020202020202020202020202020202040404071610000000000000000000000000000000000000000000000202020202020202020202020202020202020202020516100000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190f00000000000000000000000000000000000101010101010101010101010101010101010101010101010101011b0d00000000000000000000000000020202020202020202020202020202020202020202020202020202020202021f0a0000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 2,5 => (0,88,176,0xe011e000000000000000000000000000000000000090c021f0000000000000000000000000000000003070a0b041f00000000000000000000000000000407080b1014071e0000000000000000000000000101040507081014081f0000000000000000000000020202020505060d1109200000000000000000000000020202030303070b0f092100000000000000000000000000030304070b0f1409210000000000000000000000010101010404080c1209220000000000000000000000000202020202060a0f08230000000000000000000000020202020206090a0e0923000000000000000000000000000000000407080c09240000000000000000000000000101010405070b10082400000000000000000000000202020505090e1014092300000000000000000000000202030303070c0e1209240000000000000000000000000003030406090a0e07250000000000000000000000000001040407080c0e07250000000000000000000000000002020205060a0c0726000000000000000000000000000202030508080a07260000000000000000000000000003030606080808092500000000000000000000000101010104040606060926000000000000000000000000000202020404040707260000000000000000000000000002020202050e1407250000000000000000000000000000000c12151b1e0923000000000000000000000001010101070d13191c0924000000000000000000000000020202050b0e1417082500000000000000000000000002020203090c12150826000000000000000000000000000004070a0d1316092600000000000000000000000001010405080b111408270000000000000000000000000202020505060c0f082800000000000000000000000202030303060a0d1009280000000000000000000000000003030304080b0e0929000000000000000000000000010101040508090c0829000000000000000000000002020205060609090a0928000000000000000000000002020203060707070b0929000000000000000000000000000004040707080b072a000000000000000000000000000405050508090d072a000000000000000000000000000205050606060a072b0000000000000000000000000003030606060a0d072b00000000000000000000000303040404080b0c10092a000000000000000000000001010404050508090d092b000000000000000000000000000205050606060a072b0000000000000000000000000003060606090d10072a000000000000000000000004040407080c0f10140928000000000000000000000004040405080c0d1014092900000000000000000000000002020405090c0d11082a00000000000000000000000202020206090a0e14092a0000000000000000000000000000000407080c11092b00000000000000000000000101010405070a0a0e092b00000000000000000202020202050508080b0f140c2a0000000000000000020202020303030606060a0f0c2b0000000000000000000000030303040404080d100e2b000000000101010101010101040405070a0a0d0e102a0202020202020202020202050508080a0c0e1214142802020202020202020202030303060606090a0e10142900000000000000000003030304040407080b0e10112900000000010101010101040404050609090c0c0e10280000000202020202020204040707070a0a0c0c0c1126020202020202020205050508080a0a0a0d1016191423000000000000000003030306060808080b0e141714240000000001010101010101040404060606090f12102500000000000002020202020202040404070a10130e250000000000000000020202020202020202050b0e0c2600000000000000000000000000000000000006090c260000000000000101010101010101010104070a0d0e25000000000000000000020202020202020205080b0b2600000000000000000000020202020203030306090a2600000000000000000000000000030303040404070b2500000000000001010101010101010404040505050e2300000000000000000202020202020202020505060c2400000000000000000202020202030303030306070c2400000000000000000000000303030304040407080e2300000000010101010101010104040405050508091021020202020202020202020202050505060606090a141e020202020202020202020202030303060606070a141f000000000000000000000003030303040406070a111f000000000101010101010101010404040406070a101e000000020202020202020202020204040407070a111c020202020202020202020202020205050508080a14190000000000000000000000000000030303030606141a0000000001010101010101010101010101010104101c00000000000000020202020202020202020202020d1e00000000000000000002020202020202020202020b2000000000000000000000000000000000000000000a220000000000000000000000000001010101010101072400000000000000000000000000000002020202020526000000000000000000000000000000000202020204280000000000000000000000000000000000000000022a)
  | 2,6 => (42,128,88,0x2801470000000000000021250248000000000000191e2203490000000012161c202805490000000f1014191e25064a00000a0d0e11121a1e074b06090b0d0f10141b1f094b04070a0b0d0e11181c094c0008080b0b0c13171e084c0609090a1115192328094b0707070b0f13171e23094c0000080a0e12161b21074d0000080c1014181c22074d0000060a0e0e12161c074e0000090c0c0f13171c074e070a0a0c101417181c094d050808080c1014161a094e0000000a0e1013161a064e000000001112161d22054d00000014191d222428064b0000000015191e2024054c0000000013171b1e22054d000000000000191d22034d00000000000000001e014e00000000000000001a014e000000000000161a1c034d000000000000000018014e000000000000000018014e000000000000141416034d000000001212141414054b000000001010121212054c0000000e0e10101013064c000000000e0e111417054b0000000c12151b242a06490d101619252b2e343709460b0e141720262c3235094700000f121e24272d30074800000010191f25282e064900000b141a2023292f07490000000c12151b1e2a064a000000070d13191c22064b0000050b0e14171d20074b000000000c12151b1e054c000000000d13161c1f054c00000b1114171a2023074b0000000c0f15181e21064c0000000a0d1013191c064d0000080b0e11141a1d074d00000008090c0f1518064e0000060609090a1013074e060607070a0d111417094d04040707070a0e1114094e0000000508090d1013064e00000000090a0d0e11054d0000000a0b0b0e0e0f064b000000000b0c0c0c10054c00000000090c0c0d10054d0000000000000d0e12034d00000000000000000f014e000000000000000012014e000000000000101115034d000000000000000012014e00000000000000000f014e0000000000000e1215034d000000000d11141519054b000000000a0e111216054c0000000a0b0b0e0f13064c000000000b0c0c0c10054b0000000c0c0f12161906490a0d0e111216191a1e09460a0b0e0f1216171a1e094700000b0e0f1316171b074800000b0c101314181e07480000090a0e1112161a07490000090b0c1013141807490608090c101114181e0948040606060a0d0e12180949000404070b0c0f13180849020206090a0e111115094800000407080c0c0f1209490000010405070a0a0d074b000000020205050808064d000000000203030306054f000000000000030303035100000000000000010102530000000000000000020155)
  | 2,7 => (169,170,24,0x17019c)
  | 3,1 => (0,17,384,0x1300000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101011401000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202021502000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303031503000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303031404000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404041504000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404051505000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303051406000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061506000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101051707000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202061907000000000000000000000000000000000003030303030303030303030303030303030303030303030303030306061d06000000000000000000000000000003030303030303030303030303030303030303030303030303030303030303032007000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404042407000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404042406000000000003030303030303030303030303030303030303030303030303030303030303030303030303030303032904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00)
  | 3,2 => (0,33,384,0x900000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010a01000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020b02000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030c03000000000000000000000000000000000000000000000000000000000000000000030303030303030303030303030d04000000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040e0500000000000000000000000000000000000000000000000000000000000004040404040404040404040404040405100500000000000000000000000000000000000000000000000000000000000303030303030303030303030303030306110600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006120700000000000000000000000000000000000000000000000000000001010101010101010101010101010101010105130800000000000000000000000000000000000000000000000000020202020202020202020202020202020202020208150800000000000000000000000000000000000000000000000000030303030303030303030303030303030303030307150900000000000000000000000000000000000000000000000000000003030303030303030303030303030303030404130a00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040509130a00000000000000000000000000000000000000000000000000000004040404040404040404040404040404050506130b00000000000000000000000000000000000000000000000000000003030303030303030303030303030305060609130b00000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a150a00000000000000000000000000000000000000000000000000010101010101010101010101010101010507070707150b00000000000000000000000000000000000000000000000000000002020202020202020202020202020206070708130c00000000000000000000000000000000000000000000000000000003030303030303030303030303030306060809130c00000000000000000000000000000000000000000000000000000003030303030303030303030303030303030709130d00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040709130d0000000000000000000000000000000000000000000000000004040404040404040404040404040404040404080a150c00000000000000000000000000000000000000000000000000030303030303030303030303030303030303030509150d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000040408160d00000000000000000000000000000000000000000001010101010101010101010101010101010101010101050509190c000000000000000000000000000000000000020202020202020202020202020202020202020202020202060609091c0a000000000000000000000000000000000003030303030303030303030303030303030303030303030303030306061d0b00000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303200b00000000000000000000040404040404040404040404040404040404040404040404040404040404040404040404240a000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404042408000000000003030303030303030303030303030303030303030303030303030303030303030303030303030303032905000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00)
  | 3,3 => (0,65,360,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000001010201000000000000000000000000000000000000000000000000000000000000000000000000000000000202020302000000000000000000000000000000000000000000000000000000000000000000000000000000030303030403000000000000000000000000000000000000000000000000000000000000000000000000000003030303030504000000000000000000000000000000000000000000000000000000000000000000000000000404040404040605000000000000000000000000000000000000000000000000000000000000000000000000040404040404040706000000000000000000000000000000000000000000000000000000000000000000000303030303030303060906000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a07000000000000000000000000000000000000000000000000000000000000000000010101010101010101070a08000000000000000000000000000000000000000000000000000000000000000000020202020202020202060a0900000000000000000000000000000000000000000000000000000000000000000000030303030303030303090a0000000000000000000000000000000000000000000000000000000000000000000303030303030303040a0a0a000000000000000000000000000000000000000000000000000000000000000000040404040404040405090a0b000000000000000000000000000000000000000000000000000000000000000000040404040404040405060a0c00000000000000000000000000000000000000000000000000000000000000000000030303030303030607090d0000000000000000000000000000000000000000000000000000000000000000000000000000000006070c0a0d00000000000000000000000000000000000000000000000000000000000000000000010101010101050809090e00000000000000000000000000000000000000000000000000000000000000000000020202020202020809090f0000000000000000000000000000000000000000000000000000000000000000000303030303030307090c0a0f00000000000000000000000000000000000000000000000000000000000000000000000303030304040909081000000000000000000000000000000000000000000000000000000000000000000000000404040405090a0e08100000000000000000000000000000000000000000000000000000000000000000000404040505060a0b0e0f0a0f000000000000000000000000000000000000000000000000000000000000000000030303050606090b0b0c0a10000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0a110000000000000000000000000000000000000000000000000000000000000000000001010105070707070d091200000000000000000000000000000000000000000000000000000000000000000202020202060707080c0f0b120000000000000000000000000000000000000000000000000000000000000003030303030303060608090f0c130000000000000000000000000000000000000000000000000000000000000303030303030303030307090d0d140000000000000000000000000000000000000000000000000000000004040404040404040404040407090f0f140000000000000000000000000000000000000000000000000000000404040404040404040404040404040a10150000000000000000000000000000000000000000000000000003030303030303030303030303030303090d1215000000000000000000000000000000000000000000000000000000000000000000000000000000060a0c12151400000000000000000000000000000000000000000000010101010101010101010101010101010105070b1115150000000000000000000000000000000000000000000000000002020202020202020202020202020206060c12160000000000000000000000000000000000000000000000000000030303030303030303030303030303090f11160000000000000000000000000000000000000000000000000000000303030303030303030303040404080c101700000000000000000000000000000000000000000000000000000404040404040404040404040405050909111700000000000000000000000000000000000000000000000000000404040404040404040505050506060e12111600000000000000000000000000000000000000000000000000000003030303030303030505060606070b0f101700000000000000000000000000000000000000000000000000000000000000000000040406060707080b0c111700000000000000000000000000000000000000000000000000010101010101010101050507070808090f12121600000000000000000000000000000000000000000000020202020202020202020206060808090c0f0f131315140000000000000000000000000000000000000000000003030303030303030303030303060609090c0c1010151500000000000000000000000000000000000000000000000000030303030303030303030303070909090d0d12160000000000000000000000000000000000000000000000000000040404040404040404040404080a0a0a0a1116000000000000000000000000000000000000000000000000000000040404040404040404050505090a0a0b101700000000000000000000000000000000000000000000000000000303030303030303030505060609090b0c11170000000000000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d111600000000000000000000000000000000000000000000000000000001010101010101010505070707070b0d101700000000000000000000000000000000000000000000000000000202020202020202020206060707070b0d111700000000000000000000000000000000000000000000000000030303030303030303030306060608080b0d121600000000000000000000000000000000000000000000030303030303030303030303030307070808080c0e15140000000000000000000000000000000000000000000004040404040404040404040404040404070707090d15150000000000000000000000000000000000000000000000040404040404040404040404040404040406080c14150000000000000000000000000000000000000000000003030303030303030303030303030303030307070b15140000000000000000000000000000000000000000000000000000000000000000000000000004040408080c191200000000000000000000000000000001010101010101010101010101010101010101010105050509090c0c1c0f000000000000000000000000000000020202020202020202020202020202020202020202020202060609091c10000000000000000000000000000003030303030303030303030303030303030303030303030303030306061d1000000000000000000000000303030303030303030303030303030303030303030303030303030303030303200f00000000000000040404040404040404040404040404040404040404040404040404040404040404040404240d00000000000000040404040404040404040404040404040404040404040404040404040404040404040404240a000003030303030303030303030303030303030303030303030303030303030303030303030303030303032906000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b03)
  | 3,4 => (3,100,184,0x121502150000000000000000000000000000000000000e0f12031600000000000000000000000000000000000b0b0c13041700000000000000000000000000000000060a0a0d130518000000000000000000000000000000070707070d1206190000000000000000000000000002060707080c0f160819000000000000000000000000030303060608090f16091a000000000000000000000003030303030307090d140a1b000000000000000000000000040404040404070910091c000000000000000000000004040404040404040b160a1c000000000000000000000000030303030303030a11091d000000000000000000000000000000000000000710091e000000000000000000000001010101010101070d130a1e000000000000000000000000000202020202060c10081f000000000000000000000000000303030303090d0f081f00000000000000000000000303030304080a0e161c0a1e00000000000000000000000004040405050909151b091f0000000000000000000000000404040506060610160920000000000000000000000000030303060606070d1309210000000000000000000000000000060707080c12180921000000000000000000000000010105070708090f150922000000000000000000000000020202060608090e12092300000000000000000000000303030303090a0b0e0f0a2300000000000000000000000000040404080a0a0b0c08240000000000000000000000000004050509090c0d150824000000000000000000000005050506060c0d12191e0a23000000000000000000000000000606070b0d0f161b082400000000000000000000000000000707080b0f1217072500000000000000000000000000070708080d0f1415082500000000000000000000000000000608080a0e11120726000000000000000000000000000306060a0b11121808260000000000000000000000030303090a0e12151b1e0a250000000000000000000000000000080b0b1012181b07260000000000000000000000000000000b0d12131818062600000000000000000000000000000c0d1015151d21072500000000000000000000000b0d0d1212191d1e21220a230000000000000000000000000c0d1113161a1b1e1f0924000000000000000000000000090d0e121317181b1c09250000000000000000000000000a0a0f0f101415181909260000000000000000000000000a0d0f1010131515160926000000000000000000000000090a0e0f10101414170927000000000000000000000000060b0b0c101111111709280000000000000000000000070b0c0c0f11111216190a28000000000000000000000000000a0c0c1010121317082900000000000000000000000000090d0d0d1111131908290000000000000000000000080c0d0d0e0e1215191c0a28000000000000000000000000080c0c0e0e0e14161c09290000000000000000000000000709090d0d0d13161a092a000000000000000000000004080a0a0a0a1014161c0a2a00000000000000000000000005090a0a0b0e101117092b0000000000000000000000060609090b0b0e1014180a2b000000000000000000060606060a0a0b0d1114161c0c2a0000000000000000010505070707070a0c0c0f11170d2b0000000000000002020206060707070b0b0c0c0c120e2b0000000003030303030306060608080b0b0b0f1519112a0303030303030303030307070808080c0e14181a201528040404040404040404040404070707090d1315191f152900000000040404040404040404040406080e12141a112a00000000000003030303030303030303090d0f151d0f2a00000000000000000000000000000000060a0c12180d2b0000000000000000010101010101010507090d0d130d2b000000000000020202020202020206060a0a0e141a0f2a000000000000000000030303030303030707070d130c2b0000000000000000000003030404040404040a10140b2b00000000000000000004040404050505090d0d11110c2a00000000000004050505050506060a0a0e0e121a1e0f28000000000000000005050606060607070a0b0b13170d290000000000000000040606060707070708081014180d29000000000000010505050707080808090d101114150f28000000000202020606080809090a0d0e1112151b1e11260303030303070709090a0a0b0e0f1215181b1b1f1f1523030303030304040408080a0a0b0b0c121518181c1c15240000000004040404050508090b0b0c0f12121516191125000000000000050505050609090b0c0f0f121216160f250000000000000000060606060609090c0c0f0f13130d260000000000000000060606060606060a0c0c0c10100d26000000000000050707070707070707070b0d0d0d0d0f2500000000000000000006070707070808080c0d0d0e0c2600000000000000000000060606080809090c0c0e0f0b2600000000000000000003030707090909090d0d0f100c25000000000000040404040408080a0a0a0a0e0e10110f230000000000000000040404050509090a0a0b0b0f110d24000000000000000003030505050609090b0b0b0f110d2400000000000000000404040606060a0a0a0b0b0f110f2300000000010101010505050707070a0a0a0c0c0f11112102020202020202060606070707070b0b0c0c0c1012151e030303030303030303030606060608080b0b0b0d11151f00000000030303030303030303030307070708080a11210000000000000004040404040404040404040407070e230000000000000000000404040404040404040404040c250000000000000000000003030303030303030303030b270000000000000000000000000000000000000000000829000000000000000000000000000000010101010101062b000000000000000000000000000000000202020202052d000000000000000000000000000000000000030303032f00000000000000000000000000000000000000030302310000000000000000000000000000000000000000040133)
  | 3,5 => (57,149,96,0x32014100000000000000002b3202420000000000000025293003430000000000001d22252c04440000000015191d20273206440000001112181a1f262d074500000e0e1115191c232a08460c0e0e0e14161a20252c0a4600000d0d1214151b2128084700000a0f1214181c1f2608470b0e0f1115181a2027320a4600000e101013151b222d08470000000d0f1010101722074800000c0c0f0f0f151c2308480000000b0c0c0c12192007490000080b0b0b0f151c250849070808080c0e151e262c0a4800000007090d141b2127074900000000080f181e242806490000000a131b1d23272907480710161c2224282e363c0a46000013171d212329353b084700000012181c1e26303607480000000f15191b232b3107490000001216181e262e3807490000000f13151b212933074a0000000c101216162228074b000000000f1313192329064b00000000001010141e24054c000000000d0d0d171d27064c0000000a0a141a202c32074b0000000a0b11171d252b074c0000000b0c10161c2228074d0000000c0d13191d2329074d0000000c0d1215161c22074e00000b0e0f1213191f23084e080e0e0f10161b1c1f200a4d00000000101318191c1d064e00000000000016191a1e044e0000000000001617272f044d0000000014202830373c064b00000000151d24293035064c00000000000000262d32034d00000000000000002e33024d0000000000000000002c014e0000000000000000262b024e0000000000000000292a024d00000000000000000027014e00000000000000002427024e00000000000000242d33034d000000001e272d33393c064b000000001e242a2d3336064c0000000000002a2d3336044c0000000000002d2e3333044b000000002b2f30343c400649282a2c3131383c3d40410a460000292b2e35393a3d3e0847000000272b323437383b074800000024282f30333438074900000025292c3031343507490000001e25292a2d2e32074a0000001d222527292b2f074b00000000222326282b2c064b00000000002023252829054c000000001c1d21222526064c0000001c1d1d20222223074b0000001b1c1d1d212124074c00000018191d1e1e1e24074d000000191c1e1e1f2326074d00000019191d1d1f2024074e000016191a1a1e1e2026084e1515161a1b1b1b2126290a4d000000191a1b1b202327074e000000001a1a1d202125064e000000171b1d1e212329074d16181c1c1e1f23262a2d0a4b000018191c1e1f25272d084c00000019191d1e24272b074d00001818191b1f24272d084d000000151819191f2127074e0000141518181c202529084e11131515171b2024272d0a4d0000141414161c202228084e0000111111171a1c1d23084e1010101517181c1f23270a4d00000d0d121516191b1e084f0000000d0e11121316170751000000000c0e0e11121306530000000000000d0d0d0f0455000000000000000a0a0a03570000000000000000090a025900000000000000000006015b)
  | 3,6 => (205,206,24,0x28019c)
  | 4,1 => (0,33,336,0x900000000000000000000000000000000000000000000000000000000000000010101010101010101010a01000000000000000000000000000000000000000000000000000000000002020202020202020202020b02000000000000000000000000000000000000000000000000000000000003030303030303030303030b03000000000000000000000000000000000000000000000000000000000004040404040404040404040b04000000000000000000000000000000000000000000000000000000000004040404040404040404040b05000000000000000000000000000000000000000000000000000000000005050505050505050505050b05000000000000000000000000000000000000000000000000000000000006060606060606060606060b06000000000000000000000000000000000000000000000000000000000606060606060606060606070c07000000000000000000000000000000000000000000000000000000070707070707070707070707070d08000000000000000000000000000000000000000000000000000707070707070707070707070708080f08000000000000000000000000000000000000000000000000000606060606060606060606060608090f09000000000000000000000000000000000000000000000000000707070707070707070707070707090f0a0000000000000000000000000000000000000000000000000707070707070707070707070708080a100a00000000000000000000000000000000000000000000000006060606060606060606060606080909100b00000000000000000000000000000000000000000000000004040404040404040404040407090a0a100b0000000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a130a000000000000000000000000000000000000000000010101010101010101010101010106090b0b0b130b000000000000000000000000000000000000000000000202020202020202020202020202070a0b0b120c000000000000000000000000000000000000000000000303030303030303030303030303080a0a0c120c0000000000000000000000000000000000000000000004040404040404040404040404040408080b120d0000000000000000000000000000000000000000000000000404040404040404040404040404090c100d000000000000000000000000000000000000000000000000050505050505050505050505050a0c0c100c00000000000000000000000000000000000000000000000006060606060606060606060606060a0a100d0000000000000000000000000000000000000000000000000606060606060606060606060606060b100d00000000000000000000000000000000000000000707070707070707070707070707070707070b0b140c000000000000000000000000000000000707070707070707070707070707070707070707070a0a0a180a000000000000000000000000000006060606060606060606060606060606060606060606060606061a0b000000000000000000000000000007070707070707070707070707070707070707070707070707071a0b000000000000000000000000070707070707070707070707070707070707070707070707070707071c0a000000000000000000000006060606060606060606060606060606060606060606060606060606061d08000000000000040404040404040404040404040404040404040404040404040404040404040404042205000000000000000000000000000000000000000000000000000000000000000000000000000000002800)
  | 4,2 => (0,61,312,0x4010400000000000000000000000000000000000000000000000000000000000000000000000404020500000000000000000000000000000000000000000000000000000000000000000000050505030600000000000000000000000000000000000000000000000000000000000000000606060606050600000000000000000000000000000000000000000000000000000000000000060606060607060700000000000000000000000000000000000000000000000000000000000007070707070708070800000000000000000000000000000000000000000000000000000000000707070707070708080900000000000000000000000000000000000000000000000000000000060606060606060609090a0000000000000000000000000000000000000000000000000000070707070707070707090a0b0a0000000000000000000000000000000000000000000000000000070707070707070707080b0b0b0000000000000000000000000000000000000000000000000000060606060606060606090b0b0c0000000000000000000000000000000000000000000000000000040404040404040404090a0b0d00000000000000000000000000000000000000000000000000000000000000000000080b0d0b0d00000000000000000000000000000000000000000000000000000001010101010101060b0c0a0e00000000000000000000000000000000000000000000000000000002020202020202020a0d0a0f00000000000000000000000000000000000000000000000000000003030303030303080d0e0a0f00000000000000000000000000000000000000000000000000000004040404040404040c0e0a10000000000000000000000000000000000000000000000000000004040404040405050a0e0e0b100000000000000000000000000000000000000000000000000000050505050506060e0f0f0f0b0f0000000000000000000000000000000000000000000000000000060606060606070c0f10100b10000000000000000000000000000000000000000000000000000006060606070707080e10100b11000000000000000000000000000000000000000000000000000007070707070808080c0f0f0b12000000000000000000000000000000000000000000000000000007070708080808080d0d120b12000000000000000000000000000000000000000000000000000000060608090909090909110a13000000000000000000000000000000000000000000000000000000070707090a0a0a0a0a0f0a140000000000000000000000000000000000000000000000000000000708080a0a0a0a0b0b130a14000000000000000000000000000000000000000000000000000000060809090b0b0b0b0c110a1500000000000000000000000000000000000000000000000000000407090a0a0b0b0c0c0d130b150000000000000000000000000000000000000000000000000005080a0a0a0a0c0c0d1114140d14000000000000000000000000000000000000000000000001010106090b0b0b0b0d0d0d12120e15000000000000000000000000000000000000000000000202020202070a0b0b0c0c0d0d0e0e0f16000000000000000000000000000000000000000000000303030303080a0a0c0c0c0c0e0f140f160000000000000000000000000000000000000000000000040404040408080b0d0d0d0d0f100e170000000000000000000000000000000000000000000004040404040404090c0d0d0d0e10140f17000000000000000000000000000000000000000000050505050505050a0c0c0c0e0e101315101600000000000000000000000000000000000000000006060606060606060a0a0d0d0d0f0f1110170000000000000000000000000000000000000000000606060606060606060b0d0d0e0e1013101700000000000000000000000000000000000000000007070707070707070b0b0c0e0f0f14141016000000000000000000000000000000000000070707070707070707070a0a0a0f10101414141314000000000000000000000000000000000000060606060606060606060606060b0e10101010131500000000000000000000000000000000000000000707070707070707070707070c0f111111111600000000000000000000000000000000000000070707070707070707070708080d1011111212160000000000000000000000000000000000000006060606060606060606060808090e10101212170000000000000000000000000000000000000000000004040404040404070709090e0e11120f17000000000000000000000000000000000000000000000000000000050508080a0a0f1111130f160000000000000000000000000000000000000000000000000101010101060609090b0f0f120d1700000000000000000000000000000000000000000000000002020202020207070a0a0b0e110d1700000000000000000000000000000000000000000000030303030303030308080a0a0a0f120f1600000000000000000000000000000000000000000004040404040404040808080b0b1012121014000000000000000000000000000000000000000000000404040404040404040409090c10100f150000000000000000000000000000000000000000000505050505050505050505050a0a0c0e10150000000000000000000000000000000000000000000606060606060606060606060a0a0a0f10140000000000000000000000000000000000000606060606060606060606060606060b0b0f0f1312000000000000000000000000000707070707070707070707070707070707070b0b0b0e0e0e180f000000000000000000000000000707070707070707070707070707070707070707070a0a0a1810000000000000000000000006060606060606060606060606060606060606060606060606061a10000000000000000000000007070707070707070707070707070707070707070707070707071a0f000000000000000000070707070707070707070707070707070707070707070707070707071c0d000000000000000006060606060606060606060606060606060606060606060606060606061d0a000000040404040404040404040404040404040404040404040404040404040404040404042206000000000000000000000000000000000000000000000000000000000000000000000000002503)
  | 4,3 => (3,91,144,0x1b011c00000000000000000000000000001319021d00000000000000000000000000111315031e00000000000000000000000f1214151b051e000000000000000000000d0d12131519061f0000000000000000090909111314151d081f00000000000a0a0a0a0f1313151b1d1e0b1e00000000000a0a0a0b0b131314171b1c0b1f00000000000b0b0b0b0c1112141517180b2000000000000a0b0b0c0c0d13131516190b2100000000000a0a0c0c0d11131417191f0b210000000000000b0b0d0d0d121217181b0a220000000000000b0c0c0d0d0e0e16181b0a230000000000000c0c0c0c0e0f1416191f0a230000000000000b0d0d0d0d0f1015181b0a240000000000090c0d0d0d0e1014171a1d0b240000000000000c0c0e0e1013151920220a2300000000000000000d0d0f0f11181c1e08240000000000000000000d0e0e10171b1d072500000000000000000b0c0e0f13191c1f0825000000000000000000000a0a1015171b062600000000000000000000060e11131b2106260000000000000000070c1112171c21220825000000000000000000080d1013181d1e0726000000000000000009090e1314181e220826000000000000090a0a121414191e22220a2500000000000a101315151a1a1e2323230b230000000000090c11141516161e1f1f1f0b240000000000070c0d121616171c1f20200b250000000000030b0d0d151717181e20200b260000000000090c0c131616181c1f1f220b260000000000000a0a0f141418181d1d220a2700000000000006060e101017171919210a28000000000000070c0f0f151518181f220a2800000000000008080d0d111116161b210a29000000000008080909111212121a1f200b290000000000000a0f111213181a1e20250a2800000000000000000f101314181a1c2408290000000000000000000c121314181b20072a00000000000000000c10121214171a22082a0000000000000000000010101313131b062b000000000000000000000c111111191e062b00000000000000000d0d0d0d151a1d25082a0000000000000000000e0e0e1316161e072b00000000000000000e0e0f0f14141c21082b0000000000000f0f0f0f1010181d1f250a2a00000000001010101116191d1f2326260b280000000000101011111216171d1f24240b2900000000000f0f1111121213191d1e200b2a000000000f10101012121317191a1e200c2a0000000b0b1010101012121317171a1c0d2b000707070c0c111111111313131718180f2b000808080d1011111212131314141e230f2a00000009090e10101212121214151a1f0d2b0000000a0a0e0e111313131315161a1b0d2b000a0a0a0a0f0f121313141416171f230f2a0b0b0b0b0f1212141415171b1d1f22241028000a0b0b0b10101313141517191b1e200f290a0a0a0a0c0c111113131515171a1a1c102900000000000d11111414141616181e210b2800000c0d0d1013131515171a1d1d22220e26000c11111314141618181d1e1e2222220f230000000d111111141414191a1a1e1e1e0d24000000000d0d0d1010101516161a1a1a0c250000000c0c0c0c0c0c0c1114161616160d2500000000000d0d0d0d0d0d12151717170b2600000000000d0d0d0d0e0e13161717180b260000000c0c0c0c0e0e0f0f14161818190d25000000000a0a0a0d0d0f0f10141717190c260000000606060b0b0d0e0f10151517190d260007070707070b0b0e0e1010151518190f250007070707070c0c0f0f11111618181a0f2300000006060608080d0d1010121616190d240000000000000707090c0e0f111215180a240000000000050808080d0d10101114170b230000010606060909090e0e10101015180e2100020707070a0a0a0e0e0e11111618180f1e00000003030808080a0a0a0f0f1216160d1f00000004040404080808080b0d1012140d1f0004040404040404040909090e0e10120f1e0505050505050505050a0a0a0e0e0e13101c0006060606060606060606060a0a0a0a0f1d000006060606060606060606060606060e1f000000000707070707070707070707070c21000000000007070707070707070707070b23000000000000060606060606060606060a25000000000000000000000707070707070627000000000000000000000000000707070329)
  | 4,4 => (47,131,104,0x3c01490000000000000034383b4304480000002c3234393b4143440846000026282e3233393d41420947002223282c2e2f353b3c3e0a481c202026282b2c3337383c0b491c1c242627282f3435383c0b49001c212526282c303135380a4a001b1d222326282c2f31340a4b001c1e1f2427282b2d2f300a4b001d1d1f20252628292b2c0a4c1d1e1e20212727292a2d370b4c0000212527282b2d333c42094b0000000000262b2c2f383e064c000000000000002a2d3339044d000000000000002d2f3336044d00000000000000292e2f32044e000000000000000000323a024e0000000000000000003c42024d000000000000000000003c014e000000000000000000373a024e0000000000000000003c3f024d00000000000000393d4446044b0000000000000035394042044c0000000000000000333a3c034d000000000000002d34383a044d0000000000000029303436044e000000000000000000353b024e0000000000000000003d40024d000000000000000000003c014e0000000000000000003438024e0000000000000000003d43024d00000000000000393e4344044b00000000000000353a3f40044c0000000000000031363b3c044c00000000002d3236384044064b0000292c3234363b40444409492c323237373c3c404545450b46002e2e333338383c4141410a47002a2a2f2f3434383d3d3d0a480000292b2b2f303439393909490022272a2b2c2c343535350a49002223282c2c2d323536360a4a00002323292d2d2e323636094b002222252a2c2e2e3335380a4b00202025262a2e2e2f33380a4c1b1c2425262c2d2e2f37380b4c0000242a2a2a2d3537383b094b0000000000262b3035363b064c000000000000002c303239044d000000000000002f31363b044d000000000000002d2e3137044e0000000000000000003139024e000000000000000000383b024d0000000000000000000038014e0000000000000000003339024e0000000000000000003738024d0000000000000034383a3f044b000000000000003234363e044c000000000000000032353a034d000000000000002e30343c044d00000000000000292b2d35044e0000000000000000002f34024e0000000000000000003139024d0000000000000000000032014e000000000000000000232b024e0000000000000000002e33024d000000000000002c32353d044b00000000000000262b2e36044c000000000000002427272f044c00000000002025252a3237064b00001e1e2126283035373d09491f2126292e3135373b3e3e0b46001d20272a2e2f35373c3c0a470019192126282b313336380a4800151d2224282b2f2f34380a4800161b1e2024252b2b30320a4916171b1c202123292c2e300b491717181c1c1d2327282a300b49001517171818191f2324260a4b00001516161818191d1f20094d000000151515161818191c084f0000000000000016161618045100000000000000000000120153)
  | 4,5 => (177,178,24,0x46019c)
  | 5,1 => (0,64,296,0x101010000000000000000000000000000000000000000000000000000000000000000000202020200000000000000000000000000000000000000000000000000000000000000000303030303000000000000000000000000000000000000000000000000000000000000000404040404040000000000000000000000000000000000000000000000000000000000000505050505050500000000000000000000000000000000000000000000000000000000000505050505050606000000000000000000000000000000000000000000000000000000060606060606060608060000000000000000000000000000000000000000000000000000070707070707070707090700000000000000000000000000000000000000000000000000080808080808080808080a0800000000000000000000000000000000000000000000000008080808080808080808090b0900000000000000000000000000000000000000000000000009090909090909090909090b0a0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b0a0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0b0b0b0b000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0c0a0c000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0c0c0a0d0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0c0d0d0b0d000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0d0e0a0e000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0e0a0f0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0d0d0d0f0b0f0000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0e0e0e0b100000000000000000000000000000000000000000000000000d0d0d0d0d0d0e0e0f0f0f0b100000000000000000000000000000000000000000000000000c0c0c0c0e0f0f0f0f0f0f0b0f0000000000000000000000000000000000000000000000000d0d0d0d0d0f10101010100b10000000000000000000000000000000000000000000000000000d0d0d0e0e10111111110a11000000000000000000000000000000000000000000000000000c0c0c0e0f0f111111110a120000000000000000000000000000000000000000000000000a0a0a0d0f1010121212120b12000000000000000000000000000000000000000000000000000b0b0b0e1011111212130a13000000000000000000000000000000000000000000000000000b0b0c0c0f11111111130a140000000000000000000000000000000000000000000000000a0a0c0d0d1012121212140b1400000000000000000000000000000000000000000000000008080b0d0e0e11121213130b1500000000000000000000000000000000000000000000000005090c0e0f0f11111314140b150000000000000000000000000000000000000000000000060a0d0f0f0f0f12141414140e14000000000000000000000000000000000000000000010101070b0e10101010131515150e1500000000000000000000000000000000000000000002020202080c0f101011111415150e1600000000000000000000000000000000000000030303030303090d0f0f111212141416101600000000000000000000000000000000000000040404040404040a0d0d101212121215101700000000000000000000000000000000000000050505050505050a0a0e111313131316101700000000000000000000000000000000000000050505050505050b0f1213131414161610160000000000000000000000000000000000000006060606060606060c1012121414141410170000000000000000000000000000000000000707070707070707070d10101315151515111700000000000000000000000000000000080808080808080808080d0d111415151515151316000000000000000000000000000000000000000808080808080e121414141414141414101400000000000000000000000000000000000000090909090909090f12121515151515151015000000000000000000000000000000000000000a0a0a0a0a0a0a0a0f0f13151515151510160000000000000000000000000000000000000000000a0a0a0a0a0a0a101313141414160e160000000000000000000000000000000000000000000b0b0b0b0b0b0b0b1010121212150e170000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0f0f0f13160e17000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a101416161016000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b1114141017000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c111115101700000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c1215150f16000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d12121414141014000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d1111111015000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1210150000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d121211140000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111412000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f190f000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a16100000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b171000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b180f000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a190d00000000000008080808080808080808080808080808080808080808080808080808081d0a0000050505050505050505050505050505050505050505050505050505050505050505210600000000000000000000000000000000000000000000000000000000000000000000002305)
  | 5,2 => (5,95,144,0x181902190000000000000000000000000017171a031a0000000000000000000000001718181a041b00000000000000000000001416181819051c00000000000000000010141417171a1c071c0000000000000000070d141515151a1b081d0000000000000007080812151616191c091e0000000000080808090f141616171c1d0b1e0000000000090909090a121515181b1d0b1f00000000000a0a0a0a0f131318191d1d0b1f00000000000a0a0a1010171a1d1e1e1e0b1e00000000000b0b0b0b0b151a1b1e1f1f0b1f0000000000000c0c0c0c12191b1d1f1f0a2000000000000000000d0d0d171b1b1e1e0821000000000000000d0e0e141b1c1c1c21092100000000000000000e0f0f191c1d1d20082200000000000000000f0f10161b1d1d1e08230000000000000010101011191c1c1f2209230000000000000000101011161a1a1f200824000000000000000000111117171e2022072400000000000000121212121c2020232309230000000000000000121313191e20212108240000000000000000131314141e1f2122082500000000000000131414151b2020222309250000000000000000141515161e202123082600000000000000131515161b1f1f21230926000000000014141516161c1c202222240b25000000000014141414161717212121230b2600000000001515151517181e212222220b26000000000000161618192122222323230a25000000000017191e20222323232323230b2300000000001717191d1f2224242424240b240000000000001618181a2023232424240a25000000000000000017191d21212323230826000000000000001818181e1e2121212609260000000000000000181919191e1e1e2508270000000000000000181919191919192308280000000000000017191a1a1a1a1a202709280000000000000000181a1b1b1b1b1b2508290000000000000000001b1b1b1b1c22270729000000000000001a1c1c1c1c1d252828092800000000000000001b1c1c1d1d222626082900000000000000001b1b1b1d1d1d2323082a00000000000000191b1c1c1e1e1e1e28092a00000000000000001a1c1d1d1e1e1f25082b00000000000000181b1d1d1d1d1f2028092b000000000018191c1e1e1e1e202527290b2a00000000001719191c1d1e1e1e2024260b2b000000000017181a1a1d1d1d1f1f21270b2b000000000019191b1e1e1e1e202428280b2a000014141a1a1d1e1e1f1f25252828280e2800001111151a1b1b1d1d1f20202525250e290000000c1216191b1b1b1b1e202020200d2a00000d0d13171a1c1c1c1c1f212121270e2a0000000e0e14181b1c1c1d1d202121220d2b00000e0e0f14191b1b1d1d1e202022270e2b0d0d0f0f1515191c1c1e1e1e21222628102a0b0b0e0e1010161a1a1c1d1f1f212123102b0c0c0c0f0f11151a1a1b1e1e1f1f2226102b00000000000000001b1c1e1e1e212427082a000000000000161c1c1c1f1f222527270a2800000000000011171b1d1d1d202022220a2900000000000f12151b1d1d1e1e2020230b2900000000000016161c1c1e1e1e1e24240a28000000000017171a1c1f1f1f1f2424240b260000121717171d1f1f1f1f1f232323230e23000012121212181c1e1e1e1e1e1e1e1e0e2400000000131313191c1c1f1f1f1f1f1f0c250000000013141419191d1f1f1f1f1f200c250000000012141414141a1d1d1e1e1e200c260000000013131515151a1a1c1c1c1f200c260000111114141515151919191d1f1f210e250000000000001414141414141a1d1d200a260000000000000000151515151a1a1c1f082600000000000000001515151519191d2008250000000000001313141414141a1e20200a23000000000000101012121212151b1e1e0a2400000000000b0b0f0f0f0f1313191b1c0b240000000000000a0a0a1010141419191d0a2300000000000b0b0b11111414141a1d1d0b2100000c0c0c0c11111115151a1a1c1c1c0e1e00000c0c0c0c0c0c0c121215151919190e1f0000000d0d0d0d0d0d0d1212121414160d1f00000d0d0d0d0d0d0d0d0d11111111170e1e0000000c0c0c0c0c0c0c0c0c0c0c0c0c0d2000000000000d0d0d0d0d0d0d0d0d0d0d0b220000000000000d0d0d0d0d0d0d0d0d0d0a24000000000000000000000c0c0c0c0c0c0626000000000000000000000000000a0a0a03280000000000000000000000000000000b012a)
  | 5,3 => (52,138,104,0x4201470000000000000000003b3d024800000000000000363a3c4204480000000000003335393b3f0549000000002e333434393a440749002629313234373a3f44450a482224282e303035363c41420b492326292f313436373c3d450b49002a2f3235373b3d4145450a482f323238383d42424646460b46002f2f3333393d3d4343430a47002a2a3030373a3d3e3e3e0a48000000002b353a3b3e3f3f07490000000000393b3d3f3f4606490000000000003b3b3e3e41054a0000000000003a3c3c3c41054b000000000000003b3d4046044b00000000000000003c3e41034c00000000000000393d4044044c0000000000003b3e3f4449054b000000000000353d3d3f44054c000000000000303b3b3e43054d00000000000000003a3f46034d0000000000000000000041014e0000000000000000000042014e00000000000000003d4649034d0000000000000000000044014e0000000000000000000045014e0000000000000000404749034d0000000000004244474a4a054b0000000000003e42424545054c0000000000003b40404343054d000000000000003e414144044d00000000000000003e3f3f034e000000000000003a3a4046044e000000000000353e414647054d00000000000033393f4142054e000000000034343e404247064e00000000353a3e40424547074d0034353a3a3e40424646480a4b00323435353b3b3f4141430a4c2f33333436363a404042460b4c00003435353b3f3f414545094b0000363b3c4040404646460949373c4040414141464646460b4600373c3e404141414141410a470035373b3d4042424242420a4800000000383e4141424242074900000000003f3f4141414406490000000000003c3f3f3f44054a000000000000373c3c3c43054b0000000000000037374144044b0000000000000000383e43034c0000000000000038394142044c000000000000393e404247054b00000000000037393d3f46054c0000000000003437383a42054d0000000000000000393d44034d000000000000000000003e014e0000000000000000000040014e0000000000000000374047034d0000000000000000000041014e0000000000000000000043014e00000000000000003c4247034d0000000000003c3d454848054b0000000000003a3b424646054c00000000000036383b4143054d00000000000000383c3c42044d000000000000000039393f034e0000000000000034343a3c044e0000000000003137373b45054d0000000000002e3232323c054e0000000000292f2f2f393f064e000000002a2a2a343a3d45074d002a2a2b3134353d4244460a4b0029292b2c31323a3c3e430a4c2a2a2a2a2c2d35383a3e400b4c002a2b2d323335393b3d430a4b2b2d303234363a3c4044440b492b2b2d313133393b3b41410b49002a2a2a2c2c2e3438383c0a4b00000000292b2b2d313333074d0000000000002a2a2a2c30054f0000000000000026292a2a045100000000000000000023270253000000000000000000001e0155)
  | 5,4 => (189,190,24,0x60019c)
  | 6,1 => (4,91,144,0x1c011c00000000000000000000000000001c1d021d000000000000000000000000001b1b1d031e00000000000000000000001c1c1c1c1e051e000000000000000000001c1c1c1d1d1d061f00000000000000001b1d1d1d1d1e1e1e081f00000000001b1c1c1d1d1e1e1e1e1e1e0b1e00000000001a1c1c1c1c1e1f1f1f1f1f0b1f0000000000181b1d1d1d1d1f202020200b20000000000019191c1d1d1e1e202020200b2100000000001a1a1c1c1e1f1f212121210b2100000000001a1a1a1a1d1f20202121220b220000000000001b1b1b1b1e20202020220a2300000000001c1c1c1c1c1f21212121230b2300000000001c1c1c1d1d1d20212122220b24000000000000001d1e1e1e20202223230924000000000000001e1e1e1e2123232323092300000000000000001f1f1f1f222424240824000000000000000020202020202324240825000000000000000000202121212323250725000000000000000000002121212121240626000000000000000000222222222222250726000000000000000023232323232325250825000000000000000023232323232323230826000000000000002224242424242424240926000000000000002424242424242424240925000000000023232323232323232323230b23000000000024242424242424242424240b24000000000024252525252525252525250b25000000000023252525252525252525250b26000000000024262626262626262626260b26000000000022252626262626262626270b27000000000000232525252525252525270a28000000000023232326262626262626280b28000000000024242424262626262627270b2900000000000000242424252525272828092900000000000000232323232628282828092800000000000000002424242427292929082900000000000000002424242525282929082a0000000000000000002325262628282a072a00000000000000000000242626262629062b0000000000000000002225272727272a072b00000000000000002326272728282a2a082a00000000000000002024262628282828082b00000000000000212124242729292929092b00000000000000212125282929292929092a000000000022222628282828282828280b28000000000022232326262929292929290b29000000000021232323232729292929290b2a0000001f1f222424242427272828282a0d2a0000181c1c20232424242424262626290e2b000018181d212323232323232323272a0e2b0000191e212124242424242424282a2a0e2a0000001a1e1e222424242424252528280d2b0000141a1a1f222223232325252525290e2b0000141b1f1f212121242626262629290e2a151b1b1e1e1e2225262626262628282810281515151a1a1a1f232525252525252525102914141414141b202323262626262626261029000000001c20202426262626262626260c28000000002124242525252525252525250c26000021232323232323232323232323230e23000000202020242424242424242424240d240000001c1c1c212424242424242424240d2500000000161d212123232323232323250c250000000000171d1d20202021212121240b26000000001717171c1c1c1e1e1e1e22250c2600000016161616161a1a1a1a1f2325250d250000001414141414141414141b2023230d260000151515151515151515151c2020240e2600000016161616161616161c1c2124240d25000016161616161616161d21212323230e2300000000000017171717171d1d2020200a240000000000001717171717171c1c1c210a24000000001616161616161616161d21210c2300000000171717171717171d1d2020200c210000171717171717171c1c1c1e1e1e1e0e1e0000001616161616161616161a1a1a1a0d1f0000141414141414141414141414141b0e1f00001515151515151515151515151b1b0e1e151515151515151515151515151a1a1a101c001414141414141414141414141414140f1e000000121212121212121212121212120d20000000000f0f0f0f0f0f0f0f0f0f0f0f0c22000000000010101010101010101010100b240000000000000000001010101010101007260000000000000000000000000f0f0f0f0428)
  | 6,2 => (48,131,104,0x454502490000000000004545464646054800004143454646464646460946003e4040424547474747470a47363f3f3f414346464747470b48303c3f40404044444646460b49383f4040414141444444490b49323c3e40414141414141480b4a00383b3d404242424242460a4b3237393e4141424242434a0b4b3131333b3f3f41414144480b4c0000003c3c3f3f3f44454a084c000000003c3c4345484b4b074b0000000000004145454949054c0000000000000045464646044d000000000000434646474b054d0000000000000000004748024e000000000000000000004b014e0000000000000000004a4c024d0000000000000000004749024e000000000000000000004a014e0000000000000000004b4b024d00000000000048484b4b4b054b0000000000000048484848044c0000000000000047494949044d000000000000454849494a054d000000000000000000484a024e000000000000000000004a014e000000000000000000494b024d000000000000000000474a024e0000000000000000000049014e000000000000000000474a024d0000000000004548484a4a054b0000000000000046464848044c0000000000004646464646054c0000000047474747474747074b0000004747474747474747084945464646464646464646460b4641444747474747474747470b4700414545474747474747470a48003d4242454545464646460a49373e3e42424244444444490b490038383e3e3e41414141480a4a0038383838383d3d3d3d460a4b373737373737373737434a0b4b3838383838383838383f480b4c000000393939393939454a084c0000000039393a41484b4b074b0000000000003a3b454949054c000000000000003b414646044d0000000000003b3b42424b054d0000000000000000003c48024e000000000000000000004b014e0000000000000000004a4c024d0000000000000000004749024e000000000000000000004a014e0000000000000000004b4b024d00000000000048484b4b4b054b0000000000000044484848044c000000000000003e444444044d0000000000003e3e3e3e4a054d0000000000000000003f46024e000000000000000000004a014e000000000000000000494b024d0000000000000000004547024e0000000000000000000049014e000000000000000000474a024d0000000000004346484a4a054b0000000000000040444646044c0000000000003e3e404046054c000000003c3c3e3e424747074b0000003c3c3c434347474708493d3d3d3d434343464646460b46393c3d3d3d3d3d424242420b4700363a3c3c3c3c3c3c3c3c0a4837373a3a3d3d3d3d3d3d440b48373737373b3d3d3d3d3d3e0b49383838383b3b3c3c3c3e440b493637383838383a3a3a3d3e0b4a003434373737373737373b0a4c0000313135353538383838094e0000000000003232363638055000000000000000000033330252)
  | 6,3 => (178,179,24,0x74019c)
  | 7,1 => (53,139,112,0x46460246000000000000000000474747034700000000000000004346474704480000000000004444444646480648000000000044444444444447074900000044444545454545454809494343434546464646464648480c480000004446464646464646460949000000004747474747474747084900000047474747474747474709484646464646464646464646460c46000000474747474747474747094700000000004848484848484807480000000000004848484848480649000000000049494949494949074900000000000000494949494a054a00000000000000004848484a044b00000000000000494949494b054b000000000000000049494a4a044c0000000000000048484a4b4b054c00000000004646494b4b4b4b074b00000000000000004a4c4c4c044c000000000000000000004c4c024d000000000000000000004b4d024d00000000000000000000494c024e00000000000000000000004d014e000000000000000000004d4d024d000000000000000000004b4b024e000000000000000000004c4c024e00000000000000004c4c4c4c044d00000000004b4b4b4b4b4b4b074b000000000000004c4c4c4c4c054c00000000000000004c4c4c4c044d000000000000004a4b4b4b4d054d00000000000000004949494c044e000000000000004646464a4d054e0000000000474747474b4d4d074d000000000000484848484b4b064e00000000004848484848484c074e000000494949494949494c4c094d4949494949494949494b4b4b0c4b000000004848484848484848084c000000000000494949494949064c000000000000494949494949064b00000000484848484848484808494646464646464646464646460c46000000474747474747474747094700000000004848484848484807480000000000004848484848480649000000000049494949494949074900000000000000494949494a054a00000000000000004848484a044b00000000000000494949494b054b000000000000000049494a4a044c0000000000000048484a4b4b054c00000000004646494b4b4b4b074b00000000000000004a4c4c4c044c000000000000000000004c4c024d000000000000000000004b4d024d00000000000000000000494c024e00000000000000000000004d014e000000000000000000004d4d024d000000000000000000004b4b024e000000000000000000004c4c024e00000000000000004c4c4c4c044d00000000004b4b4b4b4b4b4b074b000000000000004c4c4c4c4c054c00000000000000004c4c4c4c044d000000000000004a4b4b4b4d054d00000000000000004949494c044e000000000000004646464a4d054e0000000000474747474b4d4d074d000000000000474748484b4b064e00000000004646484848484c074e000000444447494949494c4c094d4141454849494949494b4b4b0c4b000000464848484848484848094c000000004649494949494949084c000000474949494949494949094b4447474848484848484848480c49000000444646464646464646094b000000000043434347474747074d0000000000003f3f3f444747064f00000000000000004040404404510000000000000000004040400353000000000000000000003f3f0255)
  | 7,2 => (191,192,24,0x85019c)
  | 8,1 => (178,179,24,0x8f019c)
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
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 61 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 61 rfl
    (every_append 61 (every_zero (RO 4 1)) v_4_1_0.out rfl)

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
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 178 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 178 rfl
    (every_append 178 (every_zero (RO 4 4)) v_4_4_0.out rfl)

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
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 64 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 64 rfl
    (every_append 64 (every_zero (RO 5 0)) v_5_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 95 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 95 rfl
    (every_append 95 (every_zero (RO 5 1)) v_5_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 138 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 138 rfl
    (every_append 138 (every_zero (RO 5 2)) v_5_2_0.out rfl)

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
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 179 rfl
    (every_append 179 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 139 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 139 rfl
    (every_append 139 (every_zero (RO 7 0)) v_7_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 192 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 192 rfl
    (every_append 192 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

end St156

namespace N156

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 169 | 3 => 205 | 4 => 177 | 5 => 189 | 6 => 178 | 7 => 191 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 23 | 3 => 40 | 4 => 70 | 5 => 96 | 6 => 116 | 7 => 133 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St156.stages r (9-r) (cut r) 156 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 156 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 23)

theorem comp2 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 156 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40)

theorem comp3 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 156 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40) (Nat.pow 2 70)

theorem comp4 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl, show cb 4 = 70 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 156 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40) (Nat.pow 2 70) (Nat.pow 2 96)

theorem comp5 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl, show cb 4 = 70 from rfl, show cb 5 = 96 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 156 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c1 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem r_147_133 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  · exact R5 c r_147_133_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    · exact R5 c r_147_133_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      · exact R5 c r_147_133_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        · exact R5 c r_147_133_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c r_147_133_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c1 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c2 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem r_147_134 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  · exact R5 c r_147_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    · exact R5 c r_147_134_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_134_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_147_134_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_134_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c r_147_134_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem r_147_135 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  · exact R5 c r_147_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      · exact R5 c r_147_135_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        · exact R5 c r_147_135_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          · exact R5 c r_147_135_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c r_147_135_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c1 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem r_147_136 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  · exact R5 c r_147_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_147_136_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_136_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 134 with g | g
            · exact R5 c r_147_136_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 135 with g | g
              · exact R5 c r_147_136_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_136_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c1 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem r_147_137 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  · exact R5 c r_147_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      · exact R5 c r_147_137_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_147_137_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_137_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 134 with g | g
            · exact R5 c r_147_137_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 136 with g | g
              · exact R5 c r_147_137_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_137_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c1 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c2 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c3 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c4 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c5 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c10 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem r_147_138 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  · exact R5 c r_147_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 121 with g | g
    · exact R5 c r_147_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      · exact R5 c r_147_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        · exact R5 c r_147_138_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with g | g
          · exact R5 c r_147_138_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_138_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_138_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_138_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_138_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 133 with g | g
                    · exact R5 c r_147_138_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 134 with g | g
                      · exact R5 c r_147_138_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 135 with g | g
                        · exact R5 c r_147_138_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_138_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_138_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_147_138_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c1 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c2 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem r_147_139 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  · exact R5 c r_147_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    · exact R5 c r_147_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      · exact R5 c r_147_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        · exact R5 c r_147_139_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_139_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 134 with g | g
            · exact R5 c r_147_139_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 136 with g | g
              · exact R5 c r_147_139_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 137 with g | g
                · exact R5 c r_147_139_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 138 with g | g
                  · exact R5 c r_147_139_c8.out (by omega) (by omega) hf hst
                  ·
                    exact R5 c r_147_139_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem r_147_140 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  · exact R5 c r_147_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_147_140_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          · exact R5 c r_147_140_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 134 with g | g
            · exact R5 c r_147_140_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 136 with g | g
              · exact R5 c r_147_140_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 137 with g | g
                · exact R5 c r_147_140_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 138 with g | g
                  · exact R5 c r_147_140_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 139 with g | g
                    · exact R5 c r_147_140_c9.out (by omega) (by omega) hf hst
                    ·
                      exact R5 c r_147_140_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_147_141 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  · exact R5 c r_147_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    · exact R5 c r_147_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        · exact R5 c r_147_141_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          · exact R5 c r_147_141_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 135 with g | g
            · exact R5 c r_147_141_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 136 with g | g
              · exact R5 c r_147_141_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 137 with g | g
                · exact R5 c r_147_141_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 138 with g | g
                  · exact R5 c r_147_141_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 139 with g | g
                    · exact R5 c r_147_141_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 140 with g | g
                      · exact R5 c r_147_141_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_147_141_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c1 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem r_147_142 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  · exact R5 c r_147_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_147_142_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_142_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 135 with g | g
            · exact R5 c r_147_142_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 137 with g | g
              · exact R5 c r_147_142_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 138 with g | g
                · exact R5 c r_147_142_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 139 with g | g
                  · exact R5 c r_147_142_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 140 with g | g
                    · exact R5 c r_147_142_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 141 with g | g
                      · exact R5 c r_147_142_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_147_142_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c12 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  · exact R5 c r_147_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_147_143_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_143_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 135 with g | g
            · exact R5 c r_147_143_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 137 with g | g
              · exact R5 c r_147_143_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 138 with g | g
                · exact R5 c r_147_143_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 139 with g | g
                  · exact R5 c r_147_143_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 140 with g | g
                    · exact R5 c r_147_143_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 141 with g | g
                      · exact R5 c r_147_143_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 142 with g | g
                        · exact R5 c r_147_143_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_143_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c13 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c14 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  · exact R5 c r_147_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    · exact R5 c r_147_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      · exact R5 c r_147_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        · exact R5 c r_147_144_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_144_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 133 with g | g
            · exact R5 c r_147_144_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 136 with g | g
              · exact R5 c r_147_144_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 137 with g | g
                · exact R5 c r_147_144_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 138 with g | g
                  · exact R5 c r_147_144_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 139 with g | g
                    · exact R5 c r_147_144_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 140 with g | g
                      · exact R5 c r_147_144_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 141 with g | g
                        · exact R5 c r_147_144_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 142 with g | g
                          · exact R5 c r_147_144_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 143 with g | g
                            · exact R5 c r_147_144_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_147_144_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c1 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c12 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c13 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c14 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  · exact R5 c r_147_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        · exact R5 c r_147_145_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          · exact R5 c r_147_145_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 134 with g | g
            · exact R5 c r_147_145_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 135 with g | g
              · exact R5 c r_147_145_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 138 with g | g
                · exact R5 c r_147_145_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 139 with g | g
                  · exact R5 c r_147_145_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 140 with g | g
                    · exact R5 c r_147_145_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 141 with g | g
                      · exact R5 c r_147_145_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 142 with g | g
                        · exact R5 c r_147_145_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 143 with g | g
                          · exact R5 c r_147_145_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 144 with g | g
                            · exact R5 c r_147_145_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_147_145_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c0 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c1 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c12 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c13 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c14 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c15 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 156 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 116 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  · exact R5 c r_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    · exact R5 c r_147_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      · exact R5 c r_147_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        · exact R5 c r_147_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          · exact R5 c r_147_146_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 134 with g | g
            · exact R5 c r_147_146_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 136 with g | g
              · exact R5 c r_147_146_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 137 with g | g
                · exact R5 c r_147_146_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 139 with g | g
                  · exact R5 c r_147_146_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 140 with g | g
                    · exact R5 c r_147_146_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 141 with g | g
                      · exact R5 c r_147_146_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 142 with g | g
                        · exact R5 c r_147_146_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 143 with g | g
                          · exact R5 c r_147_146_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 144 with g | g
                            · exact R5 c r_147_146_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 145 with g | g
                              · exact R5 c r_147_146_c14.out (by omega) (by omega) hf hst
                              ·
                                exact R5 c r_147_146_c15.out (by omega) (by omega) hf hst

theorem slice_147 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 147)
    (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 156 (insert 147 C), ∃ T ⊆ insert 156 (insert 147 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨a,c,haC,_,h7a,hf,hst⟩ := slice_core (by decide) cut_le St156.verified cert 128 143 sb_ok
    147 C (by decide) hC hsub (by decide) h7 hno
  have hlt : a < 147 := (Finset.mem_Ico.mp (hsub haC)).2
  have h7a : 133 ≤ a := h7a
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

end N156

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  obtain rfl : a = 156 := by omega
  obtain rfl : b = 147 := by omega
  exact OMA.SumDistinct9.N156.slice_147 C hC hsub hx
