import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @poyih

/-! The rank and envelope certificates for maximum 159 and the free-mask
search are adapted from @Neno73's sibling proof in PR #157863. That proof
credits PR #75236 and the merged Erdős 1 rank reduction. The checks here
use second-largest elements 146 and 147. -/

namespace CodexErdosOneRaw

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

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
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
end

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


namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 2,1 => (1,8,121,0x40404040414040000000000000000000404040408040000000000000202020202020207030000000000000000000000000180818000404040404040404040404043012020202020404040404040404041c08000000020202020202020202020a03)
  | 2,2 => (1,16,121,0x404040c040000000000000000000004040406040000000000000000000002020203030000000000000000000000000000000000000000000000404040404101810000000000000000002020404040a0a000000000000000000010202030406000000000000000000000001820103000000000000000000404040410141c000000000000000004040404080a0e000000000202020202020202050906000000000000000000000000018083800040404040404040404040404301e020202020402040404040404041c0c000000020202020202020202020a04)
  | 2,3 => (1,32,121,0x404080400000000000000000000000404040400000000000000000000000202020300000000000000000000000000000000000000000000000000000040408140000000000000000000004040a060a0000000000000000000002020303060000000000000000000000000200838000000000000000000000404100c200000000000000000000404040c0810000000000000000001020203050509000000000000000000000001820105000000000000000000404041018142800000000000000000004040408081600000000000000000002020202040b00000000000000000000000304810500000000000000404000404101c1c2c0000000000000000000204040a081800000000000000000202030303050c000000000000000000000181820186800000000000000000404041014143400000000000202040404040a0c101800000000000000010202020306060d0000000000000000000001818301868000000000000040404041010181c300000000000040404040808080e101400000000020202020202020205090b000000000000000000000000018085800040400000404000004040404302a000000000000040404040404041c10000000020202020202020202020a05)
  | 2,4 => (1,57,97,0x18083800000000000000000410082000000000000000040408061200000000000000020203030a00000000000000000204010500000000000000004101c0c2c0000000000000004040c061800000000000000000304020d000000000000000182040186800000000000004041018103800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000000040a161c081e0000000000000003090c03100000000000000001828501888000000000000000414180c48000000000000040a0a0c082400000000000003030307041300000000000000808203820a00000000000000410142410500000000000000404040c082a00000000000000020609031500000000000002038406020a000000000000408141c281454000000000000040a0a12082c0000000000030303070b051600000000000081820304828b800000004040410101c201c5c0000040404040a0c1418102c0000010202020305080a081700000000000181830304028b8000004040410101818182058000404040808080e1a1e122800000002020202050a0d071500000000000000000304810b000000000000004101c28105800000000000004040a10082e00000000000002030306041700000000000181820202028b0000000000000001010140c5c00000000000204040a0c0a2e00000000020303030607061600000181818202020384040a000000000041010101420185400000000000404080a100a2a0000000002020205050806140000000001818183030403094040404101010181818242c3c0000040404040808080e10200002020202020202020509100000000000000000000180878000000000000040404041034000000000404040404040c14020002020202020202020a06)
  | 2,5 => (6,86,114,0x4047c00000000000000000106080a041e00000000000000004181c2034147c000000000000010505060a0d062000000000000000c0c0c1c2c3018840000000000010104060a0b0d07210000000000000041010202c301888000000000000020202060a0c06230000000000000000414202838148c00000000000000000407080c042400000000000000008141c28381490000000000000050508090f0f06230000000000000000c1c28383c149000000000000000020508090e05250000000000000041018202438189400000000000000020406090905260000000000000080c141820281898000000000003030606080808072500000000000040410101818181c980000000000000202030404070626000000000000000080814283c1494000000000000000a0f0f0f0f05230000000000000041c343c3c3c189000000000000002050b0e0f0f06250000000000000000c24303c3c149800000000000002050a0d0f0f06260000000000000000818283c3c149c000000000000000103060c0f0528000000000000000000c202c3c10a000000000000000000103080b042900000000000000000001024280ca400000000000000010409090a0528000000000000000000c1c1c2c10a400000000000000000104080b042a000000000000000001420243410a800000000000000010606060a052b000000000000004081018283418ac0000000000000204080a0a0d062a000000000000000001420242810ac00000000000000000306060a042b000000000000004101824343c18a800000000020407080c0f0f0f08280000000000010142028343c3c1ca40000000000000005080b0d0f052a000000000000000142428383c14a8000000000000000105080c0f052b000000000000000041c24283814ac0000000000000208080b0d0f062a000000000000004181818283418ac000000000000040404080c0c062b0000000000808141c2828343820a8000002050508080a0b0e0f0f0a28000000c0c0c1818182428343c28a40001010204040407080b0e0e0b29000001010101418242430303828a0000003040707070a0a0c0c0c0a2681414142020282828343c3c3c348c00000006060708080b0e0f0f09240000000101010181818243c3c24940000000002040404070a0f0f08250000000000000000008141428109800000000000000000000060902260000000000000000010182834109400000000000000000004080b032600000000000000000080c1824109800000000000000000204040704250000000000000001010141414148c000000000000000000020506032400000000000000000000c181c0c9000000000000000030404070805230000000000000101414142024188400000202050505060606090a0a1e0000000000000081414181c28187c00000000000000000206070a041f000000000000000000c181c28107800000000000002040407070a061c00000000004081414142020202064000000030303030606060705091700000000000040404101010141c64000000000000000000020202031b)
  | 2,6 => (39,120,98,0xf014c00000000000003c3c3c3c112c00000000000f0f0f0f0f054c00000000028383c3c3c3c1934000008080c0f0f0f0f0f084d0001818182838383c3c3c2539020404090c0c0f0f0f0f0b4e808182828303c3c3c3c3c2d3400040808080c0f0f0f0f094e0000c181828383c3c3c3c25380404040a0e0f0f0f0f0f0a4d808303c3c3c3c3c3c3c3c2d2c00030d0e0f0f0f0f0f0f094c0000004303c3c3c3c3c3c21340000000e0e0f0f0f0f0f074d000000004083c3c3c3c3c1d3800000000000e0f0f0f0f054e0000000003c3c3c3c3c3c193400000000000e0f0f0f0f054e00000000000383c3c3c3c1538000000000e0f0f0f0f0f064d00000043c3c3c3c3c3c3c212c0000010d0d0f0f0f0f0f084c00000000c38383c3c3c3c1d3000030c0c0c0e0e0f0f0f094b000043030303c3c3c3c3c25250a0d0f0f0f0f0f0f0f0f0b460082c383c3c3c3c3c3c3c291c0001040f0f0f0f0f0f0f09480000010103c3c3c3c3c3c2124000001020f0f0f0f0f0f0849000000000083c3c3c3c3c192800000000000d0f0f0f0f054b0000000002c383c3c3c3c192c0000000001020f0f0f0f064c00000000008343c3c3c3c1930000003030f0f0f0f0f0f084b000000404303c3c3c3c3c21300000000000010f0f0f0f054d00000000000003c3c3c3c113400000000000000000f0f024e000000000000000003c3c0938000000000000000f0f0f034d000000000000000003c3c09380000000000000000000f014e00000000000000000383c0934000000000000030e0e0f044b00000000000000030303c0d3000000000000000020d0f034d00000000000000034383c0d340000000000000001040f034e000000000000000083c3c0d380000000000000d0f0f0f044d00000000000000034383c0d38000000000000000b0b0f034e00000000000002c383c3c113400000001040d0f0f0f0f074b0000000000814383c3c3c1930000000000303030e0f0f064c000000004040c0c0c303c1d2c00000001010c0f0f0f0f07490000808383c3c3c3c3c3c25180000000e0f0f0f0f0f0f0747000000000043c3c3c3c3c192000000000010f0f0f0f0f064800000000000043c3c3c3c15240000000000000f0f0f0f0449000000000043c3c3c3c3c19200000000000000d0e0f0f04490000000000004043c3c3c15240000000000030e0f0f0f0548000000408303c3c3c3c3c211800000000030d0d0f0f0f0647000000004142c2c2c3c3c1d1c0000010509090c0f0f0f084600c1c1c1c2c3c3c3c3c3c291000030505090d0d0f0f0f094500000000c0c182c2c34381d1c0000000001010509090906490000000000000000c1c1c0d2c00000000000000000105024d)
  | 2,7 => (155,156,20,0xf019f)
  | 3,1 => (1,16,114,0x1010201000000000000000000408080810080000000000000000020203030403000000000000000040c0c0c0c141000000000000104040404040407040000000000810101010101014201400000003030303030303030509060000000000000000000001018081800000000010101010101010508070000000000404040808080818201c000000010103030303030606090600000000000080c0c0c0c0c0c1c1c00000001010304040404040409070000010101010101010101010281b0303030303030303030303030d04)
  | 3,2 => (1,32,114,0x101010000000000000000000000808080800000000000000000002030303030000000000000000000080c0c0c100000000000000000000304040305000000000000000040c101014141400000000000000000003030603060000000000000000000000018041c000000000000000000010105030800000000000000000040808201020000000000000000001030307040900000000000000000000c10100c28000000000000000103040509050a0000000000000000008141418102c000000000000000305060609050b00000000000000c18181828281828000000000001010507070707070b00000000004080808181c1c202030000000000202030306060809080c000000000040c0c0c0c0c1c242034000000010404040404040709090d00008101010101010101020282c300003010303030303030305090b0d00000000000000000001010200c340000010001010101010505090a0c00000040408080808181824242828000000010003020303030606090b00000000000000c0c0c0c0c0c182c000000000003040404040404070a000001010101010101010101028230303030303030303030303030d05)
  | 3,3 => (1,62,113,0x30103000000000000000000000000808200000000000000000000004100814000000000000000000000408040c00000000000000000001030603060000000000000000000000038083800000000000000000000041c082000000000000000000000040c0412000000000000000000000103020a00000000000000000000020501050000000000000000000000c24082c00000000000000000000000c0218000000000000000000000007010d000000000000000000000386010680000000000000000000818240c38000000000000000000040c12061e00000000000000000006090c030f00000000000000000182048482080000000000000000014202830104000000000000a0a0c14161c1e0e1e0000000003050606090b0b0c0810000000000000028303050506830880000000000000c181c1c1c3418480000000000000a0e0e10181e0c2400000000000003060608090f0613000000000000010181838486830a00000000000001010101c243c18500000000000020606080808140e2a00000000000000020303090d0515000000000000000003050609020a00000000000000004141c2c4414540000000000000002040c0c180a2c00000000000001020303090f0616000000000000000000020406018b8000000000000000014142424105c00000000000000000c0c1c24082c000000000000000000070b0f0317000000000000000003840586020b8000000000004101420243c481c5800000000060c12181e1e2626102800000000000609090c0c10100715000000000001830484848686838b000000000041010202828282820580000000000040a0a121414160e2e000000000505060609090b0c0817000001820303030305050606850b0000004041414181c1c1c2c34285c00000404040c0c0c0e0e161a142e000102030306060608080b0d0b16810181818183838404040607068a0000010101010101c1c1c243428540000080808080808080c1018142a00030003030303030307070b0b1400000000000002020204040603090000004040414141424243030283c00000000000404040c0c12120e2000000000000000020303060605100000000000000001018181818287800000000000c1010101010101c340000080408080808080808081414000000030203030303030302090a)
  | 3,4 => (11,101,129,0x6022c00000000000000000000030a0e1204150000000000000000000185058788828b000000000000000000c18202c3048185c0000000000000000060810141a260c300000000000000000000407070d110519000000000000000081020406078a038c80000000000000000001820243c541468000000000000000000020a121a200a36000000000000000000000407090f041c000000000000000000008202058a828e000000000000000000000040c284410740000000000000000000000000e20043c0000000000000000000001070d13041e0000000000000000000000830508020f8000000000000000000040c24343c147c0000000000000000040e121c2c360c3c000000000000000000030709151b051f000000000000000000000183080b021000000000000000000000000102c4c0c84000000000000000000000014223006420000000000000000000000030e1503220000000000000000000000000388011180000000000000000000000001c3c088c000000000000000000000000000e0248000000000000000000000000071502240000000000000000000005070c8e02118000000000000000000000c28546c10900000000000000000000000081a2a064a00000000000000000000020c121504250000000000000000000000018609019300000000000000000000000183c540c98000000000000000000121e2a323c0a4a000000000000000000090f12161905260000000000000003048609098b0c0393000000000000818242c3c485468742494000004040c101624242e363a404218460000000002050b0d1215171b1e1f0a24000000000001028709098a8c0d8e04928000000000000083c3c405054606420980000000000001a1e2020262a2a2c104c00000000000000030f10101414170727000000000000000006080888888b8314000000000000000003c444448586418a0000000000000000018202024262e0c5200000000000000070d0d11111319072900000000028385868707090a8c8e0514000000000001c282834383850587024a40000000000000c10141a1a242c34105400000000000007080a0a1014161c082a000000000000020283858708088b841580000000000000c1c2c2c3840506020ac00000000080c1414161a22282c38145400000000040607070a0c0c0f11170a2b0000000181820303858586060609059580000000010141820282c2c3c546028a80000000808101010181c2830344016500000000000040405070d1215191f09290000000000000001820407090a0d0395000000000000000040824343c54741ca80000000000000000000a101824300a5600000000000000000305060d0d13062b0000000000000002020304070a0d0395000000000000000000c100c1c344c18ac00000000000000000000001420280656000000000000000000040d0d1111052a0000000000000002020305860d0f0394000000000000000000010142c4c5c14a4000000000000000000040a2028300a520000000000000000020610111415062800000000000001068708890a8d8c841300000000410243c484860646c7c7c2c8c00000000000814182424303038381248000000000002060a0c121215161909250000000000020206078789090b0b04928000000000000000c30303c3c4c441c98000000000000000c0e18181820200e4c0000000000000406070b0d0d0d0d082500000000000000008404058686870393000000000000000101c243030383c1c98000000000000121212121a1a1e20104a0000000007080a0a0a0a0e0e10110a23000000000002848485050585878884920000000001414182424282c2c3c442890000000000c0c0c14141416161e221446000400050607070a0a0a0c0c0f110d218102830383838385858606060502078f000000c080014181420202828281030800000000000000002040a0a0c0c080e4400000000000000000000040404040424)
  | 3,5 => (58,150,113,0x1080a100000000000000000848484841104000000000000003a424242420a84000000000000171b1f21212106430000000000090a8b8e90909083a200000003848485464748084842510000014161c1e2430343e4242148a000306080b0c0f15191c21210b460001028485060a0b0d10109085a30000010141c284850546c8484291c000000020a161a2830383e42128e000001060a0c15181a2021210a4600000000828484860a8d909084a38000000000820202430305c84212000000000040c1012122a384210900000000000030408080a19200749000000000101828404848e1084248000000080c1414242c7884842520000000000006080c143642420e920000000000010407071e21210749000000000083030d8e90909084240000018181870848484848484291800000206060e3a4242424242148e000000010204041c1e212121094800000000010181828d909090842480000000c0c0c1020788484842524000000000008080a364242420e94000000000001040405072121074b00000000000000020282909082a580000000000000000040878841130000000000000000000063a420698000000000000000004202121044b0000000000000000018e9090822600000000000000000000084840934000000000000000000004242049a000000000000000000000021014e00000000000000000000001080a7000000000000000000000008005340000000000000000000000000000000000000000000000000000000000000000000000000000109081268000000000000000084848484112c0000000000000000424242420898000000000000000000212121034d00000000000000000010909081a680000000000000000000084840938000000000000000000004242049c000000000000000000212121034d000000000000000000001090812700000000000000000000084840938000000000000000000424242069a000000000000002121212121054b00000000000000109090909082a6000000000000000848484848415300000000000424242424242420e96000000212121212121212121094990909090909090909090909086a30000084848484848484848484291c0000004242424242424242421290000000002121212121212121084900000000109090909090909084248000000001078848484848484212800000000023a424242424242109600000000041e212121212121084b0000000000018f901090909083a600000000000707074848484841d300000000034383a3a4042424210960000000000061c1d1d212121074c0000000000018c8e8f0f0f1083a680000000000187078787c84841d340000000000060a3a3a3e40420e9c000000000000041a1e1e2021064e0000000000028d8d8d90909083a68000000000010186c6c8084841d3800000000000634343a4042420e9c0000000006171b1d1e212121084d00018b0c0e0e0f0f9090909085a5800001460606470787c8484842930000002102e32323a3c424242149a0000050c1818191b1f2121210a4d000000050a8a8c0c8c8f909084a70000000183054606070808484253800020e12182a2e3640424242169a00000205090d14161c2021210a4e000000030606878b8d0e0e9084a7000041c2c34545c60707c84842d340000000a1018242a2c32363c129e000000000207090f12131617085100000000000082040607878983a9800000000000000001028303c1154000000000000000000040c1406ae0000000000000000000000040159)
  | 3,6 => (205,206,22,0x21019f)
  | 4,1 => (1,32,203,0x4040400000000000000000000000000000000000000000001010101000000000000000000000000000000000000000000003030203000000000000000000000000000000000000000000606080608000000000000000000000000000000000000000000410100c1400000000000000000000000000000000000000020282828202800000000000000000000000000000000000103050506060606000000000000000000000000000000000000408080c0c0e0c0e000000000000000000000000000000000081014141c1c1c1c2000000000000000000000000000008182828303038384040504000000000000000000000000000000203040606060608090909000000000000000000000000000000000060a0c0e0e0e120e1400000000000000000000000000000000c0c181c1c20202820280000000000000000000000000000000000028303040484830580000000000000000000000000000000101040407090a0a080b000000000000000000000000000000000000a10141414140c14000000000000000000000000000000004040418242c2c2c202c00000000000000000000000000000000808101038505858406000000000000000000000000000000000030303080a0a0c070c000000000000000000000000000000000080808081010160e1a0000000000000000000000000000004041010101010243024340000000000000000000000000080028182828282850606058600000000000000000000000000000010505060606060a0a090d00000000000000000000000000002060c0c0c0c0c0c0c16141a000000000000000000000000410101018181c1c1c1c2c2c303000000000000000000101820283838383838383838505050785000000000000000000204060606060606060606060606060f0b000000000000002060a0c0e0e0e0e0e0e0e0e0e0e0e0e0e2216000000008141414141c1c1c1c1c1c1c1c1c1c1c1c1c1c1c502800000001830303020282028303030303030303030303030a04404040304040003000404040404040404040404040404041805)
  | 4,2 => (1,60,170,0x30105000000000000000000000000000000000000814081800000000000000000000000000000000000406020600000000000000000000000000000000004141c0c1c000000000000000000000000000000000406080308000000000000000000000000000000010181c20102400000000000000000000000000000003060609040a0000000000000000000000000000c10181c242818280000000000000000000000000000050507080b050b00000000000000000000000000000041418242c14300000000000000000000000000000000304090a040d000000000000000000000000000000000202c340c3400000000000000000000000000000001060a0c040e0000000000000000000000000000000000820340c3c00000000000000000000000000000003080d0e040f0000000000000000000000000000000101028381040000000000000000000000000000005050a0c0e05100000000000000000000000004041818383c3c3c203c0000000000000000000000000006070c0f101006100000000000000000000000000001c1c203840401844000000000000000000000000000306080c0f0f061200000000000000000000000000008202034344818480000000000000000000000000000040609091105130000000000000000000000000000000081c283c105000000000000000000000000000000307090b130514000000000000000000000000000000c1828304414540000000000000000000000000001080b0c0d13061500000000000000000000000182830303444505020500000000000000000000006090b0b0d0d0d1212091500000000000000000041c242c2c3030343438382c5800000000000000000308090a0c0c0c0c0e0f140b1600000000000000000001018182c303034343c40285c0000000000000000000204080a0d0d0d0e10140a17000000000000000141414283030303838404c54305800000000000001020406060a090d0d0d0f0f110d1700000000000000000001004142034343838404c285c00000000000001000000020b0b0c0e0f0f14140d16000000000000000001c182028283c40405050502c50000000000000000000000203060b0e10101010091500000000000000000000000001c1c303c4444441c5800000000000000000000030608080d101111120916000000000000000000000001020202438404048205c0000000000000000000000040409090e0e1112081700000000000000000000000182028283c44444c20580000000000000000000000020405090b0f0f1208170000000000000000000000000001028282c3844185c0000000000000000000000000408090a0a0f120716000000000000000000000100c20142c2c4048482450000000000000000000000000040407090c1010071500000000000000000000000141414142828303820540000000000000000000503060606060a0a0a0f0a140000000000000040c181010181818182c2c3c3c3448000000010404040606070707070b0b0b0e0e0e100f000000000080c10141c1c1c1c1c1c1c1c2828283c40000000000204060505060606060606060606060f1000000040c14141c1c1c1c0000141c1c1c1c1c1c443e05000000070200000000000707070707070707140d0080000000000000010181818181818181818184c28000000000004040400000404000404040404040e07)
  | 4,3 => (7,92,123,0xf011c0000000000000000000001e2636063800000000000000000002c3c4c6010740000000000000000020507898a828f000000000000000060d1113151b061e00000000000000a121a1e262a320e3e00000000004182424444c505470247c0000000103050709098a8d8e8f050f00000000004090b101314171b1c091f000000000000a182224282a2e301040000000000000014344c4c5458641c840000000000008207898a0b8c8f841080000000000000005111217181b0622000000000000000041a1c2c30360c4600000000000000004384858647c188c000000000000000005880a0c0d8292000000000000000010b11141a1d06240000000000000021c262a3240440e46000000000000000003c446070781490000000000000000001858a8d8e8292800000000000000000411171c1f0525000000000000000000406242e360a4c00000000000000000001c446c8410980000000000000000090b8e10910292800000000000000000313181d1e0526000000000000000022028303a420c4c0000000000000405050647480881c9400000008080a8a8d0d0f119191851180000010c0c111116161e1f1f1f0b24000000002021a1a2c2e383e4040144a00000000000141c5c5c607880802098000000000083038b0c0e0f8f9104930000000000002040f18181d1d220827000000000000000161c283032420c5000000000000000428404c607c881ca000000000000000010607898d908314800000000000000040b0f151f2006290000000000000081820343c404a0e50000000000000000202c4068709018a4000000000000000003860c0d90029500000000000000000090f161a22052a000000000000000000a161c26360a5600000000000000000042838487814ac000000000000000285080d0e92831500000000000000005080e12161e062b0000000000000020e161e2838420e56000000000001c30384060747c9420a80000040505888b0c8e8f9193130594000000408090e1216171d1f24240b290000004080a181e2226323a3c4016540000008102c343c4c5c646878802ca80000000303858789098b8b8d0e05158000205090f11111313131718180c2b60e1a1e22222424262628283c461c5441414383c40484848485054687c38ac0282850588878888898a8b0d0d8695d040a0d0b0d0f13141416171f230e2a00c12182228282a2e363a3e44481a500000420344c4c50545c646c788030a4000000080509898a8a8b8d0d0e051480000000a0a0a0e0f1616181e210a28000000a101c1e2a2e343a3a4444164d4141c4450586060747878888888388c000182858588080a8c8d0f0f0f0612000000000050c0c1114161a1a1a092500000000000001820282c2c2c2c0e4a00000000000000034404c585c5c1898000000000000070707898b8b8c03930000000000a0d0f0f1416181819092500000000000121e1e20282e2e32104c000000000002c2c3c4054545c6420980000000000058088080a0a8c0c841280000000000050f0f111618181a08230000000000000000002221e2c320a48000000000000000000034485460109000000000000000000588088a0b82918000000000000000004100f151805210000000000006101622222c3030103c000000000000010202c3c4458581c7c0000000000000104058688090a038f80000000000040509090e0e1012081e0000000020a0a1414141c1c181814380000008181814182820202828142c6c00000000000081820203028102840e8000000000000000000000003040221)
  | 4,4 => (45,131,124,0x383c0249000000000000000002e34383b3d0548000000000272c3234393b3d3d3d094600000002426282e3233393d3d3d0a4700000202223282c2e2f353b3c3d0b480001819202026282b2c3337383c0c49f1317191a242627282f3435383c0e49b0d1315161a2526282c303135380e4a0000d0f11141a2326282c2f31340c4b0000b0d1212182427282b2d2f300c4b00005090e0e1215252628292b2c0c4c00005070a0c12152727292a2d370c4c10106080e0f1327282b2d333c3d0e4b0000206080c0f14262b2c2f383d0c4c00000000006080d15292a2d3339094d00000000000060b132a2d2f3336084d0000000000000000e28292e2f32064e000000000000000070f2d2f323a064e0000000000000080b2d30363c3d074d000000000000000000a2e32363c054e00000000000000000002f32373a044e000000000000000000b33363c3d054d00000000000040c3237393d3d3d084b000000000000000093335393d3d064c00000000000000000082f333a3c054d00000000000000001090d34383a064d0000000000000000003080b3436054e00000000000000000070933353b054e000000000000003050932373d3d074d00000000000000000050633383c054e0000000000000000000040a3438044e00000000000000000050a333d3d054d0000000000002050c34393d3d3d084b000000000000000040c353a3d3d064c000000000000000060c31363b3c064c0000000000002070c3236383d3d084b0000000040b0d3234363b3d3d3d0a49207080d323237373c3c3d3d3d3d0e4620506082e2e333338383c3d3d3d0e4700005060e0f2f2f3434383d3d3d0c4800000050a0e0f0f2f30343939390b4900005080a0f0f112c2c343535350c490000007070b0f10102d323536360b4a000000707080b102d2d2e3236360b4b0000808080911112c2e2e3335380c4b00000040404090d0e2e2e2f33380b4c0000000000509090e0e2e2f3738094c000000105050a0a0f0f3537383b0b4b0000000010106060b0b3035363b0a4c00000000000000207090b303239074d00000000000000005070b31363b064d0000000000000000102070c3137064e000000000000000000003083139044e00000000000000000040931383b054d0000000000000000000000a3338034e000000000000000000005093339044e0000000000000000001050a3738054d000000000000000060b34383a3d064b00000000000000002080a34363d064c00000000000000000070932353a054d00000000000000003050930343c064d0000000000000000001030a0e35054e000000000000000000004080a34044e0000000000000000004060b3139054d000000000000000000001070a32044e000000000000000000003060b0e044e0000000000000000001070b0f33054d000000000000001070d1032353d074b000000000000000030b0e102e36064c0000000000000000b0e0f14152f064c00000000000070a0e10132a3237084b0000000040a101314283035373d0a490050e111217292e3135373b3d3d0d460010a101215162a2e2f35373c3c0d47000061013141616282b313336380c48000111214151718282b2f2f34380c480000d0e1012151619252b2b30320c49000090c0e1115171a23292c2e300c495080c0d111517182327282a30320e4810508090e151617192324262a2e0e490000105060a111215171d1d24250c4b00000000102080e0f11151a1b1d0a4d0000000000000040a0b0f151719074f0000000000000000204090b1116065100000000000000000000205090f04530000000000000000000000001050255)
  | 4,5 => (175,176,22,0x3d019f)
  | 5,1 => (1,59,209,0x6020c0000000000000000000000000000000000000000000406060306000000000000000000000000000000000000000000010383818380000000000000000000000000000000000000000000010200820000000000000000000000000000000000000000000040a120612000000000000000000000000000000000000000001040609040a00000000000000000000000000000000000000010285050502850000000000000000000000000000000000000000c18202c2c142c00000000000000000000000000000000000000040c0e16180a18000000000000000000000000000000000000000204080c0c050d000000000000000000000000000000000000000305060686828680000000000000000000000000000000000000010202c34381438000000000000000000000000000000000000000a0e14181c0a1e00000000000000000000000000000000000005070b0d0d0f060f000000000000000000000000000000000000020485070707030800000000000000000000000000000000010142838383c3c3c204000000000000000000000000000000a14181c1e1e1e1e1e1e141e00000000000000000000000000000005090b0e10101010100910000000000000000000000000000000000203060787880808840880000000000000000000000000000000000042434343c3c441c4800000000000000000000000000000000000814141a1e24240e2400000000000000000000000000000000000005090b0c10130613000000000000000000000000000000000000000284860709828a000000000000000000000000000000000000004182840485018500000000000000000000000000000000000000004122226260a2a0000000000000000000000000000000000000b0e1010141406150000000000000000000000000000000587070788888a0a0a048a00000000000000000000000000004283434383c40484c54542c54000000000000000000000000000210181a1c20222228282a162c0000000000000000000000000303060c0f0f1012121414160c1600000000000000000000000182020204868687888909090a868b800000000000000000410101414141428283840444c4c4c58405c00000000000006060a0a0a0a0a0a0a161e22262628282c2c242c000000000000010103060606060606060c10121214141414121700000000000000028283030303838383868708098a8a8a8a888b80000000000001414141c1c20202020343444505454545454485800000000000c0c101010101010101c24282828282828282826280000000000010106060909090909090f0f121515151515151315000000000000000083030283048485050787888a8a8a8a8a888b000000000000000180400001018282828283c4c4c505050584458000000000000000200000000000a0e16161620202424242a222e0000000000000000000000000004060b0b0b0b0f0f0f13160b170000000000000000000000000182830505050505080a0b0b060b000000000000000000000000000000014202c2c2c2c445050245c0000000000000000000000000000020c0c0e18181822222a142e00000000000000000000000000010307070c0c0c0c1215150b160000000000000000000000020202030506868689090a0a0a068a00000000000000000000000000000002034343434344444442454000000000000000000000000000010101612181818181824142a000000000000000000000000000009050d0d0d0d0d0d12120a140000000000000000000000000404068686868686868888888609000000000000000000020203030303030303030303c3c3c3c3c3c000000000000000000000a141414141414141414141414141c200000000000000000000608090b0b0b0b0b0b0b0b0b0b0b0b0f1000000000000000810303850585858585858585858585858589078000000000404141c20282828282828282828282828282828503400000404020c1010101010101010101010101010101010102c150100020505050505050505050505050505050505050505051906)
  | 5,2 => (4,88,193,0x80e810f0000000000000000000000000000000000000003c5c640c7c0000000000000000000000000000000000202a2e2e3a0a3e00000000000000000000000000000e101015191e1e1e081e00000000000000000000000000048585878b8d0e0f8f848f8000000000000000000000000041c20304858686c747c28800000000000000000000000000a0a0e1a1a2c30363c3c14420000000000000000000000000406090c12171c1c1c210a2100000000000000000000000000020305868c0d0d8e90049100000000000000000000000000010141c3c50606c7478248c000000000000000000000000000a141a202a32383e441246000000000000000000000000000606080e11181a1f20092400000000000000000000000000808285088a8b8f10110512000000000000000000000000000184048487080808c8c248c0000000000000000000000000000081a1c323c40424210480000000000000000000000000000000509141a1f2122072500000000000000000000000000000003050a8d10111183928000000000000000000000000000000001838687c848c1898000000000000000000000000000000001834383e42460c4c000000000000000000000000000007071a1c20222224082500000000000000000000000000000202048b8e909091841300000000000000000000000000000040c6074788888882098000000000000000000000000000030323c4444464646104a000000000000000000000000191e20222323232323230a23000000000000000000000000010c8e8f91121212121205120000000000000000000000000000c6068808c8c909090249400000000000000000000000000080c2a3a4242464646124c00000000000000000000000000050d181e1e212121260926000000000000000000000000000304040c8c8f0f0f12849380000000000000000000000000004141428646464648c24a0000000000000000000000000000608142a343434404e12500000000000000000000000000002040b1115161a1b25092900000000000000000000000001028506080a0b0e111385148000000000000000000000c0c142c2c4444707494a0a030a000000000000000000000000004061218182436444c4c14520000000000000000000000000000020a0a0d181b2123082a0000000000000000000000000000010585898b8e0f14041500000000000000000000000000000080c2c3854586c9420ac0000000000000000000000000000000618202c3238500e5600000000000000000000000000000b0b131719252729082a00000000000000000000000000000484870a0b90121304158000000000000000000000000000000103c4c607c849c1cac000000000000000000000000000a0a1c2a3c404850501254000000000000000000000303060b1d1f1f25252828280c280000000000000000000000000203068e0e1010129292851480000000000000000000000000018203040747480808024a8000000000000000000000000080e141e2e383c42424e14540000000000000000000000000008090d131a1d202122092b000000000000000000000000830486088c8e9010111385958000000000000000000001428283c64787878848898a030a8000000000000000000000610182634383a3e3e424246185600000000000000000001090e15161a1b1e1e1f1f22260d2b00000000000000010608080a8a8c8d8e0f0f0f10921387950000000002c38383844445858587070707c7c88949c9c48a0000000161c1c1e1e1e1e2222222e363a3a3a4040444426520000060d0d0f0f0f0f0f0f0f12151b1d1d1e1e20202314298082020204880808080808080b0b0e0d0e0f0f0f12120b94000083c0c404040444444445c5c646c707c7c7c90909054981e1e142222242424242e2e2e3a3a3e3e3e3e464646462c46000000100412121212121212181c1e1e1e1e1e1e1e1e1324000000000008080989898989898b0c0d0f8f8f8f8f8f889280000000000000000004c4c505058586c7c7c7c7c7c8034940000000000000000000000282828283038383c3c3c40164c00000000000000000000010e15151519191c1c1c1f200c2600000000000000000000000a0a8a8a8c8c8c8e8f8f9085928000000000000000000000000005050505050687474802498000000000000000000000000001c2a2a2a2a3434383e124c000000000000000000000000010e1515151518191d200a2500000000000000000000000000000a098a0a0d0f10100411800000000000000000000000000004838404854687878209000000000000000000000000000001e1c1c2626323638104800000000000000000000000000000a0e0e141419191d082300000000000000000000000001058787898a0a0d0e8e8510800000000000000000030303038444454546868707070347800000000000000000000000000181820242a2a323232123e000000000000000000000000000d0d0d111112141416091f0000000000000000000000000686818686888888888b850f00000000000000000000000000c283030303048485c5c2870000000000000000000001a1a1a1a1a1a2424242a2a2a18320000000000000000000d0d070d0d0d0d1111111114140d1700000000000000000000000186030486060506050407858c800000000000000000000000000101028281c28202028246c000000000000000000000000000000000008160e0e160a3a0000000000000000000000000000000000000000050b021f)
  | 5,3 => (39,125,117,0x7e8c049200000000000000000003e3e41034a000000000000000001e1e1e20822580000000000000e0e8ecf50118192c000000000005c687072787c820e980000000282d2f3337393d4044094c013131417171a1a1d9f1fa2248625fc84849498b0bcbcd4f4f4fd1035300343840424a5a5a6076767c86189b5171b1c20252e2e363a3a3f460d4d000000b0d929317189c1c1ea0852700000000808498bccce4f0fd0825380000036425c5c6c74787a8c92149a00000161c2c2c31373a3b41440a4e0000000119191991b1d9fa12284a7000000788080c4e0e8f9011d242937236363e406e727284888e94941a96018181a1b1b34343e424245450c4c00989898c0c0e0e1da02021a18626c040404c4c64646cf0f9050510353400000002020283034787c7e7e129c000000000001117193a3a4046074e000000000000a0b0d1f20a32383a680000000000000445860fd05081938000000000001c20247c80848e0e9c00000000000000f3e40424547064d000000000000a9f202123232403a58000000000000060ecfd05050c1930000000000001e32748080848c0e9800000000000183b3f3f414545074b00000000a9d9e20202023232304a4c86060f101010505051919191835180222632787c80828282828282188e00e0e12193b3d4042424242420c4800606078b8c1c1f20a0a121210624800000344860ecfcfd050505102924000000000223678787e7e7e88109400000000000131a373c3c3c43074b000000000068a1b9b9b9ba0a204258000000000000050e0e0e0f90c193000000000000002c3a707282840c9800000000010171b393e404247084b00000000000090d0e1c9e9fa303a600000000000038545c6ce0e9081d340000000001a24282c36727a88109a000000000000012131b1c373e064e0000000000000088b0e0e0e2003270000000000404c74747475011c213400000000000223030303a74820e9c0000000001015151518183943084e00000080989898a8a8c9e21238526804848484c4c5870f0f5152120312c02424242424282e3276848c8c189801313131313131416183b41430c4d70707070989898a0a0c1e1e2106a6800000003838385050506064fc2538000000000001e1e262a2a32780e9c000000000000e1214141a3b45074d00000000000000889898a8c9e0327000000000000303838485058fc1d3800000000000001a1e24282c8a0c9a000000000000d121416424446074b000000000000009098a9e1f21832600000000000034384c58e8f9001d30000000000001c283434767a860e960000000151516183a3c4044440949809898b0c1c9d9da0a0a2222206a3004444505064e0e0f0f1050504311c01e1e24242c404072727478781890a0a0d10121b1b1d343539393b0d480000005868a0b0d0e119a1a1b0524800000003c4854647888c4c4c4252400000202632343a465050707c1490000000b0e17181a1e262633390a490000000090a8c0d909297199a04a48000004c5c70708c98b8bce4f82921c2a34343c4c4c5e6870727a7e1a8c0111619192427272f3334383a0c4780a8b8b8f929294171799999a86a3802c4054586480809898b0b8b83124000000020282e363a424a4e581296000000000001316181b1c2026074d0000000000000070a0b8c8d0e03278000000000000000004c60606011440000000000000000000262c2c06a60000000000000000000000e150255)
  | 5,4 => (163,164,23,0x54019f)
  | 6,1 => (5,94,204,0x1a011a0000000000000000000000000000000000000000000121b021b00000000000000000000000000000000000000000131a1b031c00000000000000000000000000000000000000d191b1c1c051c00000000000000000000000000000000000050e1a1a1c1d061d000000000000000000000000000000000030b151b1b1b1d071e00000000000000000000000000000040a1216191c1c1c1e091e000000000000000000000000000010a101518191c1d1d1d0a1f000000000000000000000000007101617191c1d1d1e1e1e0b1f00000000000000000000511151517191b1d1e1e1e1e1e1e0e1e0000000000000000000060912121618181a1d1f1f1f1f1f0e1f000000000000000000005070707171717191b1e1e1f1f200e2000000000000000000000506060606171818181c1c1e20200e21000000000000000000006060606171818191919202121210e210000000000000000000070707071416181919191d2121220e22000000000000000000001010106060615181a1a1b1e20220e2300000000000000000000000000006061619191a1d2121230a230000000000000000000000000000007070717191e2122220924000000000000000000000000000050507071720202223230a2400000000000000000000000000005081d1d1e21232323230a2300000000000000000000000000000060912121e2224242409240000000000000000000000000000005070709171d2324240925000000000000000000000000000050606071117212323250a2500000000000000000000000000000060606091718212124092600000000000000000000000000007070707141f1f2222250a26000000000000000000000000101070713172323232325250c2500000000000000000000000000001080b142323232323230a26000000000000000000000000001070922242424242424240b26000000000000000000000000709222324242424242424240c2500000000000000000020a202222232323232323232323230f2300000000000000000030b1c1e1e212424242424242424240f2400000000000000000040a0c0c0c1e2222242424252525250f2500000000000000000000a0b0b0b0b1f1f222222252525250e2600000000000000000040b0b0b0b1c1d1d1e1e21222326260f2600000000000000000000c0c0c0c191b1d1e1e1e1e2426270e2700000000000000000000606060b0b0b1a1d1f1f1f2425270e280000000000000000002020205050b0b1b1e1e1f232526280f28000000000000000000000000101050c0c0c1c1e1e2627270c290000000000000000000000000010a0a0c0c1c1c252728280b290000000000000000000000004040a0d161a2325282828280c28000000000000000000000000000040b0e172424272929290a29000000000000000000000000000040a0c0c2425252829290a2a0000000000000000000000000000a0b0b2325252628282a0a2a000000000000000000000000000040b0b0b2325262626290a2b0000000000000000000000000000c0c0c0c24252727272a0a2b0000000000000000000000006060c0c1825252528282a2a0c2a000000000000000000000000202060d10191e21282828280c2b0000000000000000000000000060c0e191f2224292929290b2b000000000000000000000000c0e1a2021232627292929290c2a00000000000000000070f1b1f1f212325272828282828280f280000000000000000008131c2020222224262729292929290f2900000000000000000111b1c2021212323232728292929290f2a00000000000001010171b1e1e212324242427272828282a112a00000000000000a0a10181b1c2023242424242426262629112b0000000000000000a1118181d212323232323232323272a102b0000000000000101212191e212124242424242424282a2a112a00000000000000a0c0c121a1e1e22242424242425252828112b0000000000000000b1113181a1f22222323232525252529102b0000000000000111314141b1f1f21212124262626262929112a00000000c151315151b1b1e1e1e22252626262626282828142800000000d1315140f15151a1a0a1f2325252525252525251429000000014140e1407000406141b202323262626262626261429000090e1500000000000003051e202426262626262626261628a000000000000000000031c21242425252525252525252518260000000000000040621212323232323232323232323232311230000000000000010303061c1e2024242424242424242424112400000000000000000000307071c212424242424242424240e25000000000000000000104040407212123232323232323250f25000000000000000000002020204041d20202021212121240e26000000000000000000101010202051a1c1c1e1e1e1e22250f2600000000000000101010101030608081a0e0e171f23252511250000000000000020202020202030514090b0b141b20232311260000000000000000002020203150407091515151c2020240f2600000000000000000030303040716161616081c1c2124240f2500000000000000204041616161605161616062121232323112300000000000000103170303030317171704171d07202020112400000000000000000000001171701011717041716181c210d24000000000000000000000000001010116050616161d21210b2300000000000000000000000020202171717051d1d2020200c210000000000000000101170101011717051c1c1c1e1e1e1e101e0000000000000000000010101161602161416161a1a1a1a0e1f0000000000000000000020202021402031414141414141b0e1f00000000000000000000002020215150615151515151b1b0d1e000000000000000000015150315151515151515151a1a1a0e1c000000000000000000000021404041414141414141414140d1d00000000000000000000000010303120909121212120c120c1f000000000000000000000000000000f0406060f0f0f040f0921000000000000000000000000000000000020410101004100723000000000000000000000000000000000000210101003100625)
  | 6,2 => (47,133,134,0x115151c0d200000000000000000000004444444604490000000000000000010105111515141924000000000003e3f4144454546464609480000e4f4f4fd050d15191919191918351802e313a3a3e4040424547474747470e479cb4bcbcbcfcfcfd050d19191d1d1c3d2002d2e2e2e2e3f40404044444646460e499cb8b8b8b8fd0101050505111111243d2402f2f2f2f3c3e40414141414141480e4a00a4a4a4a4b8b8f501090909090918392e52525252828283e4141424242434a0f4b00000000909090a0a0fd05050511202d30000000000002424293f3f3f44454a094c00000000000094acacb50d15212d2c252c00000000000002525274145454949084c0000000000000084848c951519191821340000000000000000021244646474b064d000000000000000000000089151d2011380000000000000000000002446484b044e000000000000000000808919212930193400000000000000000000021474749044e000000000000000000000119192128113800000000000000000214647474b4b064d0000000000000115151921212d2d2c212c00000000000002323234648484848084c000000000000008080808c8d25252421340000000000000000020204849494a064d00000000000000000000008521212811380000000000000000000002224494a044e0000000000000000007c848d25252c19340000000000000000000002047474a044e00000000000000000000008d19192411380000000000000000020444447474a064d000000000000009495151521212928212c00000000000002222464646464848084c00000000000080808d191919191918253000000000000214547474747474747094b000000008d15191d1d1d1d1d1d1d1c2d26128434545464646464646464646460f460094fd0505111d1d1d1d1d1d1d1d1c391c0232a2a2a414545474747474747470e4800889c9c9c9d0909151515191919183924025252525262626292944444444490e4900909090909090909898a90505052039280242424242424242424272a2a2c460e4b949494949494949494949898a10d283d2c000000024242424242424242526480b4c000000000000909090909090909928253000000000000252525252525484b4b094b000000000000008c8c949494952524213000000000000002121232326264646084d0000000000000000008490909c9d2c193400000000000000000000022252548044e00000000000000000000008490912c113800000000000000000202222484a4c064d000000000000000000000084891d2411380000000000000000000002123234a044e0000000000000000008488888d2d2c1934000000000000022222248484b4b4b084b000000000000008c8c8c8c95212120213000000000000002020202323252626084d000000000000000000808090909528193400000000000000000000021232525044e0000000000000000000000889091281138000000000000000001f212325494b064d0000000000000000000000808c951c113800000000000000000000023242649044e000000000000000000809094951d28193400000000000002525252646484a4a084b0000000000000088889898a911191821300000000000020202326283e404046094c00000000000084989cb0b0b1091d1c252c000000023272a2a2a2c43434747470b4984a0a4a4a4a8a8b50d0d0d191919183d1802529292929292b2e3d3d424242420e47008ca8a8a8a8a8a8acb4bcf0f0f0f0392222727272a2a2a2b2b2c3d3d3d3d440f48009494949c9cacacacb0f4f4f4f4f83926424242525282a2c2c2c3c3c3c3e440f4900909090909098a4acacb4c4c4e8f4392c00025252525252526282a2c2e2e320d4d00000000000094949498989ca8b0b4253c00000000000000000262626272a2b06510000000000000000000000949c9c9c114c000000000000000000000002426260355)
  | 6,3 => (179,180,23,0x6b019f)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 57 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 57 rfl
    (every_append 57 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 47 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 47 39 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 86 rfl
    (every_append 86 (every_append 47 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 63 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 63 44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_2 : Holds (everyFrom (RO 2 5) 107 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_3 : Holds (everyFrom (RO 2 5) 114 6 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 120 rfl
    (every_append 120 (every_append 114 (every_append 107 (every_append 63 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl) v_2_5_2.out rfl) v_2_5_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 156 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 156 rfl
    (every_append 156 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_1 : Holds (everyFrom (RO 3 2) 40 22 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 62 rfl
    (every_append 62 (every_append 40 (every_zero (RO 3 2)) v_3_2_0.out rfl) v_3_2_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 37 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 37 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_2 : Holds (everyFrom (RO 3 3) 52 40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_3 : Holds (everyFrom (RO 3 3) 92 9 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_append 92 (every_append 52 (every_append 37 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl) v_3_3_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 64 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 64 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 71 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_3 : Holds (everyFrom (RO 3 4) 91 41 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_4 : Holds (everyFrom (RO 3 4) 132 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_5 : Holds (everyFrom (RO 3 4) 140 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_6 : Holds (everyFrom (RO 3 4) 146 4 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 150 rfl
    (every_append 150 (every_append 146 (every_append 140 (every_append 132 (every_append 91 (every_append 71 (every_append 64 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl) v_3_4_4.out rfl) v_3_4_5.out rfl) v_3_4_6.out rfl)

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
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 25 27 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_2 : Holds (everyFrom (RO 4 1) 52 8 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 60 rfl
    (every_append 60 (every_append 52 (every_append 25 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl) v_4_1_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 33 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 38 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_3 : Holds (everyFrom (RO 4 2) 50 30 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_4 : Holds (everyFrom (RO 4 2) 80 12 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_append 80 (every_append 50 (every_append 38 (every_append 33 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl) v_4_2_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 50 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 50 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 54 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (RO 4 3) 72 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_4 : Holds (everyFrom (RO 4 3) 90 25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_5 : Holds (everyFrom (RO 4 3) 115 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_6 : Holds (everyFrom (RO 4 3) 120 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_7 : Holds (everyFrom (RO 4 3) 123 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_8 : Holds (everyFrom (RO 4 3) 129 2 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_append 129 (every_append 123 (every_append 120 (every_append 115 (every_append 90 (every_append 72 (every_append 54 (every_append 50 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl) v_4_3_4.out rfl) v_4_3_5.out rfl) v_4_3_6.out rfl) v_4_3_7.out rfl) v_4_3_8.out rfl)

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
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 17 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 23 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_3 : Holds (everyFrom (RO 5 0) 26 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_4 : Holds (everyFrom (RO 5 0) 32 27 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 59 rfl
    (every_append 59 (every_append 32 (every_append 26 (every_append 23 (every_append 17 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl) v_5_0_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 24 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 30 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 32 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_4 : Holds (everyFrom (RO 5 1) 34 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_5 : Holds (everyFrom (RO 5 1) 39 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_6 : Holds (everyFrom (RO 5 1) 52 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_7 : Holds (everyFrom (RO 5 1) 67 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_8 : Holds (everyFrom (RO 5 1) 80 8 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 88 rfl
    (every_append 88 (every_append 80 (every_append 67 (every_append 52 (every_append 39 (every_append 34 (every_append 32 (every_append 30 (every_append 24 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl) v_5_1_5.out rfl) v_5_1_6.out rfl) v_5_1_7.out rfl) v_5_1_8.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 44 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_2 : Holds (everyFrom (RO 5 2) 48 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_3 : Holds (everyFrom (RO 5 2) 56 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_4 : Holds (everyFrom (RO 5 2) 70 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_5 : Holds (everyFrom (RO 5 2) 80 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_6 : Holds (everyFrom (RO 5 2) 104 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_7 : Holds (everyFrom (RO 5 2) 110 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_8 : Holds (everyFrom (RO 5 2) 115 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_9 : Holds (everyFrom (RO 5 2) 118 7 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 125 rfl
    (every_append 125 (every_append 118 (every_append 115 (every_append 110 (every_append 104 (every_append 80 (every_append 70 (every_append 56 (every_append 48 (every_append 44 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl) v_5_2_3.out rfl) v_5_2_4.out rfl) v_5_2_5.out rfl) v_5_2_6.out rfl) v_5_2_7.out rfl) v_5_2_8.out rfl) v_5_2_9.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 164 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 164 rfl
    (every_append 164 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 16 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 22 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 27 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_4 : Holds (everyFrom (RO 6 0) 32 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_5 : Holds (everyFrom (RO 6 0) 34 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_6 : Holds (everyFrom (RO 6 0) 37 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_7 : Holds (everyFrom (RO 6 0) 40 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_8 : Holds (everyFrom (RO 6 0) 43 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_9 : Holds (everyFrom (RO 6 0) 49 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_10 : Holds (everyFrom (RO 6 0) 57 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_11 : Holds (everyFrom (RO 6 0) 61 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_12 : Holds (everyFrom (RO 6 0) 68 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_13 : Holds (everyFrom (RO 6 0) 77 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_14 : Holds (everyFrom (RO 6 0) 81 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_15 : Holds (everyFrom (RO 6 0) 85 9 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 94 rfl
    (every_append 94 (every_append 85 (every_append 81 (every_append 77 (every_append 68 (every_append 61 (every_append 57 (every_append 49 (every_append 43 (every_append 40 (every_append 37 (every_append 34 (every_append 32 (every_append 27 (every_append 22 (every_append 16 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl) v_6_0_5.out rfl) v_6_0_6.out rfl) v_6_0_7.out rfl) v_6_0_8.out rfl) v_6_0_9.out rfl) v_6_0_10.out rfl) v_6_0_11.out rfl) v_6_0_12.out rfl) v_6_0_13.out rfl) v_6_0_14.out rfl) v_6_0_15.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 51 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 51 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_2 : Holds (everyFrom (RO 6 1) 53 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_3 : Holds (everyFrom (RO 6 1) 57 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_4 : Holds (everyFrom (RO 6 1) 77 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_5 : Holds (everyFrom (RO 6 1) 88 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_6 : Holds (everyFrom (RO 6 1) 103 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_7 : Holds (everyFrom (RO 6 1) 120 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_8 : Holds (everyFrom (RO 6 1) 123 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_9 : Holds (everyFrom (RO 6 1) 126 7 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 133 rfl
    (every_append 133 (every_append 126 (every_append 123 (every_append 120 (every_append 103 (every_append 88 (every_append 77 (every_append 57 (every_append 53 (every_append 51 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl) v_6_1_3.out rfl) v_6_1_4.out rfl) v_6_1_5.out rfl) v_6_1_6.out rfl) v_6_1_7.out rfl) v_6_1_8.out rfl) v_6_1_9.out rfl)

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
theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · decide +kernel
  · decide +kernel

end St0

namespace N159

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 155 | 3 => 205 | 4 => 175 | 5 => 163 | 6 => 179 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 15 | 3 => 33 | 4 => 61 | 5 => 84 | 6 => 107 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 159 := by
  interval_cases r <;> decide +kernel


end N159

/-! The four ranks of the seven-element remainder impose a lower bound on its maximum. -/

private def cutoffRank (b : ℕ) : ℕ := if b = 146 then 184 else 183

def thirdLower (b : ℕ) : ℕ := if b = 146 then 140 else 136

private def tupleOK (b m bound u v d : ℕ) : Bool :=
  let x := Nat.sub v d
  let y := Nat.sub m (Nat.add (Nat.add u v) x)
  let E := expand 7
  let premises :=
    Nat.ble d v && Nat.beq (u+v+x+y) m && Nat.ble y x &&
      Nat.ble (E v) u && Nat.ble (E y) x &&
      Nat.ble (E u+2*u+v) (m+159) &&
      Nat.ble (E u+u+max (u-(159-b)) (E x)+x) (m+b)
  !premises || Nat.ble (m+bound) (E u+E v+E x+E y)

private def vLower (m u : ℕ) : ℕ := (m-u+2)/3
private def vUpper (b m u : ℕ) : ℕ := min u ((m-u+(159-b))/2)
private def dLower (m u v : ℕ) : ℕ := u+2*v-m
private def dUpper (b m u v : ℕ) : ℕ := min (159-b) (min v ((u+3*v-m)/2))

private def tupleCheck (b : ℕ) : Bool :=
  let m := cutoffRank b
  every (fun u => everyFrom (fun v =>
    everyFrom (tupleOK b m (thirdLower b) u v)
      (dLower m u v) (dUpper b m u v+1-dLower m u v))
    (vLower m u) (vUpper b m u+1-vLower m u)) 129

private theorem everyFrom_spec {p : ℕ → Bool} {lo len i : ℕ}
    (h : everyFrom p lo len = true) (hlo : lo ≤ i) (hhi : i < lo+len) : p i = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    have ht : p (lo+len) = true ∧ everyFrom p lo len = true := by
      simpa only [everyFrom, Bool.and_eq_true] using h
    by_cases he : i=lo+len
    · simpa only [he] using ht.1
    · exact ih ht.2 (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem tuple146 : tupleCheck 146 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem tuple147 : tupleCheck 147 = true := by decide +kernel

theorem rank_bound {A R : Finset ℕ} {b c : ℕ}
    (hd : Erdos1.IsSumDistinctSet A 159) (hAr : A = insert 159 (insert b R))
    (hcA : A.card = 9) (hcR : R.card = 7) (hB : b = 146 ∨ b = 147)
    (hbR : b ∉ R) (haR : 159 ∉ insert b R) (hcb : c ≤ b) (hR : ∀ z ∈ R, z ≤ c) :
    thirdLower b ≤ c := by
  have hb : b ≤ 159 := by omega
  have hRsub : R ⊆ A := by rw [hAr]; exact (subset_insert _ _).trans (subset_insert _ _)
  have hdR : Erdos1.IsSumDistinctSet R 159 := by
    refine ⟨fun z hz => hd.1 (hRsub hz), ?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ hsum
    apply Subtype.ext
    exact congrArg Subtype.val (@hd.2
      ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hRsub)⟩
      ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hRsub)⟩ hsum)
  let m := cutoffRank b
  have hm : m ≤ 2 ^ A.card := by
    rw [hcA]
    rcases hB with rfl | rfl <;> decide
  obtain ⟨t, ht⟩ := exists_rank hd hm
  let u := rank R t
  let v := rank R (t-b)
  let x := rank R (t-159)
  let y := rank R (t-159-b)
  let E := expand 7
  have splitRank (s : ℤ) :
      rank A s = rank R s + rank R (s-b) + rank R (s-159) + rank R (s-159-b) := by
    rw [hAr, rank_insert haR s, rank_insert hbR s, rank_insert hbR (s-159)]
    omega
  have hsum : u+v+x+y = m := (splitRank t).symm.trans ht
  have hu : u ≤ 128 := by simpa [u, hcR] using rank_le R t
  have hv : v ≤ u := rank_mono R (by omega)
  have hx : x ≤ v := rank_mono R (by omega)
  have hy : y ≤ x := rank_mono R (by omega)
  have hdif : v ≤ x + (159-b) := by
    have h := window hdR (t-159) (159-b)
    rw [show t-159+((159-b : ℕ) : ℤ) = t-b by omega] at h
    exact h
  have grow (s : ℤ) (w : ℕ) (hcw : c ≤ w) : E (rank R s) ≤ rank R (s+w) := by
    simpa [E, hcR] using growth R w (fun z hz => (hR z hz).trans hcw)
      (by omega : R.card ≤ 8) s
  have hvGrow : E v ≤ u := by
    simpa [u, v] using grow (t-b) b hcb
  have hyGrow : E y ≤ x := by
    simpa [x, y] using grow (t-159-b) b hcb
  have h159 : E u+2*u+v ≤ m+159 := by
    have g0 := grow t 159 (hcb.trans hb)
    have g1 := rank_mono R (show t ≤ t+159-b by omega)
    have g2 := window hd t 159
    rw [splitRank (t+159), ht] at g2
    change rank R (t+159) + rank R (t+159-b) + rank R (t+159-159) +
      rank R (t+159-159-b) ≤ m+159 at g2
    simp only [add_sub_cancel_right] at g2
    change E u ≤ rank R (t+159) at g0
    change u ≤ rank R (t+159-b) at g1
    change rank R (t+159) + rank R (t+159-b) + u + v ≤ m+159 at g2
    omega
  have hbb : E u+u+max (u-(159-b)) (E x)+x ≤ m+b := by
    have g0 := grow t b hcb
    have g1 := grow (t-159) b hcb
    have g2 := window hdR (t+b-159) (159-b)
    have g3 := window hd t b
    rw [splitRank (t+b), ht] at g3
    change rank R (t+b) + rank R (t+b-b) + rank R (t+b-159) +
      rank R (t+b-159-b) ≤ m+b at g3
    rw [show t+b-b = t by ring, show t+b-159-b = t-159 by ring] at g3
    rw [show t-159+(b:ℤ) = t+b-159 by ring] at g1
    rw [show t+b-159+((159-b : ℕ) : ℤ) = t by omega] at g2
    have hgap : u-(159-b) ≤ rank R (t+b-159) := by change u ≤ _ + _ at g2; omega
    have g4 := max_le hgap g1
    change E u ≤ rank R (t+b) at g0
    change rank R (t+b) + u + rank R (t+b-159) + x ≤ m+b at g3
    change max (u-(159-b)) (E x) ≤ rank R (t+b-159) at g4
    omega
  have tuple : tupleCheck b = true := by
    rcases hB with rfl | rfl
    · exact tuple146
    · exact tuple147
  have hvlo : vLower m u ≤ v := by unfold vLower; omega
  have hvhi : v ≤ vUpper b m u := by
    unfold vUpper
    exact le_min hv (by omega)
  have hdlo : dLower m u v ≤ v-x := by unfold dLower; omega
  have hdhi : v-x ≤ dUpper b m u v := by
    unfold dUpper
    exact le_min (by omega) (le_min (by omega) (by omega))
  have h0 := every_spec tuple (i := u) (by omega)
  have h1 := everyFrom_spec h0 hvlo (by omega : v < vLower m u+(vUpper b m u+1-vLower m u))
  have h2 := everyFrom_spec h1 hdlo (by omega :
    v-x < dLower m u v+(dUpper b m u v+1-dLower m u v))
  change tupleOK b m (thirdLower b) u v (v-x) = true at h2
  have heX : v-(v-x) = x := by omega
  have heY : m-(u+v+x) = y := by omega
  have hsumB : Nat.beq (u+v+x+y) m = true := by rw [hsum]; exact Nat.beq_refl _
  simp only [tupleOK, heX, heY, hsumB, Nat.ble_eq_true_of_le (Nat.sub_le v x),
    Nat.ble_eq_true_of_le hy, Nat.ble_eq_true_of_le hvGrow, Nat.ble_eq_true_of_le hyGrow,
    Nat.ble_eq_true_of_le h159, Nat.ble_eq_true_of_le hbb, Bool.true_and, Bool.and_true,
    Bool.not_true, Bool.false_or] at h2
  have htable := Nat.le_of_ble_eq_true h2
  have g0 := grow t c le_rfl
  have g1 := grow (t-b) c le_rfl
  have g2 := grow (t-159) c le_rfl
  have g3 := grow (t-159-b) c le_rfl
  have hg := window hd t c
  rw [splitRank (t+c), ht] at hg
  rw [show t-(b:ℤ)+c = t+c-b by ring] at g1
  rw [show t-159+(c:ℤ) = t+c-159 by ring] at g2
  rw [show t-159-b+(c:ℤ) = t+c-159-b by ring] at g3
  change m+thirdLower b ≤ E u+E v+E x+E y at htable
  change E u ≤ rank R (t+c) at g0
  change E v ≤ rank R (t+c-b) at g1
  change E x ≤ rank R (t+c-159) at g2
  change E y ≤ rank R (t+c-159-b) at g3
  omega


private def afterSecond (b : ℕ) : ℕ := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 b)

private noncomputable def remaining5 :=
  k5 (Nat.pow 2 0) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84)

private noncomputable def remaining6 := levelK remaining5 (Nat.pow 2 107)

private noncomputable def check (b lo hi : ℕ) : Bool :=
  levelK remaining6 (Nat.pow 2 lo) (Nat.pow 2 hi) (afterSecond b) false

private noncomputable def checkFrom (b x lo hi : ℕ) : Bool :=
  levelK remaining5 (Nat.pow 2 (max lo 107)) (Nat.pow 2 hi)
    (fcommon (afterSecond b) (Nat.pow 2 x)) false
private structure Verified (p : Prop) where
  proof : p

private def Candidate (b x y : ℕ) : Prop :=
  (∀ lo hi, lo ≤ x → x < hi → check b lo hi = true) ∧
  (∀ lo hi, lo ≤ y → y < hi → checkFrom b x lo hi = true)

private def RootClosed (b lo hi : ℕ) : Prop :=
  ∀ x y, lo ≤ x → x < hi → y < x → Candidate b x y → False

private def ChildClosed (b x lo hi : ℕ) : Prop :=
  ∀ y, lo ≤ y → y < hi → Candidate b x y → False

private theorem root_closed {b lo hi : ℕ} (h : check b lo hi = false) : RootClosed b lo hi := by
  intro x y hL hH _ hw
  exact Bool.false_ne_true (h.symm.trans (hw.1 lo hi hL hH))

private theorem child_closed {b x lo hi : ℕ} (h : checkFrom b x lo hi = false) :
    ChildClosed b x lo hi := by
  intro y hL hH hw
  exact Bool.false_ne_true (h.symm.trans (hw.2 lo hi hL hH))

private theorem join_roots {b lo mid hi : ℕ} (h : RootClosed b lo mid)
    (h' : RootClosed b mid hi) : RootClosed b lo hi := by
  intro x y hL hH hy hx
  by_cases hM : x < mid
  · exact h x y hL hM hy hx
  · exact h' x y (by omega) hH hy hx

private theorem join_children {b x lo mid hi : ℕ} (h : ChildClosed b x lo mid)
    (h' : ChildClosed b x mid hi) : ChildClosed b x lo hi := by
  intro y hL hH hw
  by_cases hM : y < mid
  · exact h y hL hM hw
  · exact h' y (by omega) hH hw

private theorem root_from_children {b x : ℕ} (h : ChildClosed b x 0 x) : RootClosed b x (x+1) := by
  intro u y hL hH hy hU
  have he : u = x := by omega
  subst u
  exact h y (Nat.zero_le _) hy hU
private theorem has_witness {A : Finset ℕ} (hle : A ⊆ Icc 1 159) (h159 : 159 ∈ A)
    (hex : ∃ y ∈ A.erase 159, 146 ≤ y) (hmax : ∀ y ∈ A.erase 159, y ≤ 147)
    (hc : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, (b = 146 ∨ b = 147) ∧ ∃ a, thirdLower b ≤ a ∧ a < b ∧ ∃ d < a, Candidate b a d := by
  have hd : Erdos1.IsSumDistinctSet A 159 := by
    refine ⟨hle, ?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ hst
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,hst⟩
  let U := A.erase 159
  obtain ⟨y,hy,hy146⟩ := hex
  have hne : U.Nonempty := ⟨y,hy⟩
  let b := U.max' hne
  have hb : b ∈ U := max'_mem U hne
  have hbLo : 146 ≤ b := hy146.trans (le_max' U y hy)
  have hbHi : b ≤ 147 := hmax b hb
  have hB : b = 146 ∨ b = 147 := by omega
  let C := U.erase b
  have hU : U.card = 8 := by rw [show U = A.erase 159 from rfl, card_erase_of_mem h159, hc]
  have hC : C.card = 7 := by rw [show C = U.erase b from rfl, card_erase_of_mem hb, hU]
  have hsh : insert 159 (insert b C) = A := by
    rw [show C = U.erase b from rfl, insert_erase hb, show U = A.erase 159 from rfl,
      insert_erase h159]
  have hsub : C ⊆ Ico 1 b := by
    intro z hz
    have hzU := mem_of_mem_erase hz
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hle (mem_of_mem_erase hzU))).1,
      lt_of_le_of_ne (le_max' U z hzU) (mem_erase.mp hz).1⟩
  have hCne : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := hCne
  have hno' : ¬ ∃ S ⊆ insert 159 (insert b C), ∃ T ⊆ insert 159 (insert b C),
      S ≠ T ∧ S.sum id = T.sum id := by
    rw [hsh]
    exact hno
  have hs := slice_core (N := 159) (sb := N159.cb) (by decide) N159.cut_le St0.verified
    N159.cert 0 0 (fun _ _ _ => Or.inl le_rfl) b C (by omega) hC hsub
    (Nat.zero_le _) ⟨w,hw,Nat.zero_le _⟩ hno'
  rw [hsh] at hs
  obtain ⟨a,c,ha,hCa,_,hf,hs6⟩ := hs
  have hab := (mem_Ico.mp (hsub ha)).2
  have hal : thirdLower b ≤ a :=
    rank_bound hd hsh.symm hc hC hB (notMem_erase _ _)
      (fun hn => by
        rw [show insert b C = U from insert_erase hb] at hn
        exact notMem_erase _ _ hn)
      hab.le hCa
  obtain ⟨d,hdLo,hda,hdf,hs5⟩ := st_step c (j := 5) (by decide) hs6
  refine ⟨b,hB,a,hal,hab,d,hda,?_,?_⟩
  · intro lo hi hL hH
    have h := range_true (k6_complete c) (k6_mono _ _ _ _ _ _) hL hH hf hs6 false
    exact h
  · intro lo hi hL hH
    have h := range_true (k5_complete c) (k5_mono _ _ _ _ _)
      (max_le hL (show 107 ≤ d from hdLo)) hH hdf hs5 false
    exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_0 : Verified (checkFrom 146 140 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_112 : Verified (checkFrom 146 140 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_116 : Verified (checkFrom 146 140 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_119 : Verified (checkFrom 146 140 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_121 : Verified (checkFrom 146 140 121 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_122 : Verified (checkFrom 146 140 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_124 : Verified (checkFrom 146 140 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_126 : Verified (checkFrom 146 140 126 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_129 : Verified (checkFrom 146 140 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_130 : Verified (checkFrom 146 140 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_131 : Verified (checkFrom 146 140 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_132 : Verified (checkFrom 146 140 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_133 : Verified (checkFrom 146 140 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_134 : Verified (checkFrom 146 140 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_135 : Verified (checkFrom 146 140 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_136 : Verified (checkFrom 146 140 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_137 : Verified (checkFrom 146 140 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_138 : Verified (checkFrom 146 140 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_140_139 : Verified (checkFrom 146 140 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_0 : Verified (checkFrom 146 141 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_112 : Verified (checkFrom 146 141 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_116 : Verified (checkFrom 146 141 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_119 : Verified (checkFrom 146 141 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_122 : Verified (checkFrom 146 141 122 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_123 : Verified (checkFrom 146 141 123 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_124 : Verified (checkFrom 146 141 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_126 : Verified (checkFrom 146 141 126 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_129 : Verified (checkFrom 146 141 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_130 : Verified (checkFrom 146 141 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_131 : Verified (checkFrom 146 141 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_132 : Verified (checkFrom 146 141 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_133 : Verified (checkFrom 146 141 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_134 : Verified (checkFrom 146 141 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_135 : Verified (checkFrom 146 141 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_136 : Verified (checkFrom 146 141 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_137 : Verified (checkFrom 146 141 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_138 : Verified (checkFrom 146 141 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_139 : Verified (checkFrom 146 141 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_141_140 : Verified (checkFrom 146 141 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_0 : Verified (checkFrom 146 142 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_112 : Verified (checkFrom 146 142 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_116 : Verified (checkFrom 146 142 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_119 : Verified (checkFrom 146 142 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_122 : Verified (checkFrom 146 142 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_124 : Verified (checkFrom 146 142 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_125 : Verified (checkFrom 146 142 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_126 : Verified (checkFrom 146 142 126 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_128 : Verified (checkFrom 146 142 128 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_130 : Verified (checkFrom 146 142 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_131 : Verified (checkFrom 146 142 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_132 : Verified (checkFrom 146 142 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_133 : Verified (checkFrom 146 142 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_134 : Verified (checkFrom 146 142 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_135 : Verified (checkFrom 146 142 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_136 : Verified (checkFrom 146 142 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_137 : Verified (checkFrom 146 142 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_138 : Verified (checkFrom 146 142 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_139 : Verified (checkFrom 146 142 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_140 : Verified (checkFrom 146 142 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_142_141 : Verified (checkFrom 146 142 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_0 : Verified (checkFrom 146 143 0 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_113 : Verified (checkFrom 146 143 113 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_117 : Verified (checkFrom 146 143 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_120 : Verified (checkFrom 146 143 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_122 : Verified (checkFrom 146 143 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_124 : Verified (checkFrom 146 143 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_126 : Verified (checkFrom 146 143 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_127 : Verified (checkFrom 146 143 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_128 : Verified (checkFrom 146 143 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_129 : Verified (checkFrom 146 143 129 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_131 : Verified (checkFrom 146 143 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_132 : Verified (checkFrom 146 143 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_133 : Verified (checkFrom 146 143 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_134 : Verified (checkFrom 146 143 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_135 : Verified (checkFrom 146 143 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_136 : Verified (checkFrom 146 143 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_137 : Verified (checkFrom 146 143 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_138 : Verified (checkFrom 146 143 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_139 : Verified (checkFrom 146 143 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_140 : Verified (checkFrom 146 143 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_141 : Verified (checkFrom 146 143 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_143_142 : Verified (checkFrom 146 143 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_0 : Verified (checkFrom 146 144 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_112 : Verified (checkFrom 146 144 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_116 : Verified (checkFrom 146 144 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_119 : Verified (checkFrom 146 144 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_122 : Verified (checkFrom 146 144 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_124 : Verified (checkFrom 146 144 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_126 : Verified (checkFrom 146 144 126 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_128 : Verified (checkFrom 146 144 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_129 : Verified (checkFrom 146 144 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_130 : Verified (checkFrom 146 144 130 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_132 : Verified (checkFrom 146 144 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_133 : Verified (checkFrom 146 144 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_134 : Verified (checkFrom 146 144 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_135 : Verified (checkFrom 146 144 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_136 : Verified (checkFrom 146 144 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_137 : Verified (checkFrom 146 144 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_138 : Verified (checkFrom 146 144 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_139 : Verified (checkFrom 146 144 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_140 : Verified (checkFrom 146 144 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_141 : Verified (checkFrom 146 144 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_142 : Verified (checkFrom 146 144 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_144_143 : Verified (checkFrom 146 144 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_0 : Verified (checkFrom 146 145 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_112 : Verified (checkFrom 146 145 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_116 : Verified (checkFrom 146 145 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_119 : Verified (checkFrom 146 145 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_122 : Verified (checkFrom 146 145 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_124 : Verified (checkFrom 146 145 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_126 : Verified (checkFrom 146 145 126 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_128 : Verified (checkFrom 146 145 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_129 : Verified (checkFrom 146 145 129 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_131 : Verified (checkFrom 146 145 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_132 : Verified (checkFrom 146 145 132 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_134 : Verified (checkFrom 146 145 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_135 : Verified (checkFrom 146 145 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_136 : Verified (checkFrom 146 145 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_137 : Verified (checkFrom 146 145 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_138 : Verified (checkFrom 146 145 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_139 : Verified (checkFrom 146 145 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_140 : Verified (checkFrom 146 145 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_141 : Verified (checkFrom 146 145 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_142 : Verified (checkFrom 146 145 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_143 : Verified (checkFrom 146 145 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_146_145_144 : Verified (checkFrom 146 145 144 145 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_0 : Verified (checkFrom 147 136 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_112 : Verified (checkFrom 147 136 112 115 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_115 : Verified (checkFrom 147 136 115 118 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_118 : Verified (checkFrom 147 136 118 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_121 : Verified (checkFrom 147 136 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_123 : Verified (checkFrom 147 136 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_125 : Verified (checkFrom 147 136 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_126 : Verified (checkFrom 147 136 126 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_128 : Verified (checkFrom 147 136 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_129 : Verified (checkFrom 147 136 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_130 : Verified (checkFrom 147 136 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_131 : Verified (checkFrom 147 136 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_132 : Verified (checkFrom 147 136 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_133 : Verified (checkFrom 147 136 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_134 : Verified (checkFrom 147 136 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_136_135 : Verified (checkFrom 147 136 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_0 : Verified (checkFrom 147 137 0 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_113 : Verified (checkFrom 147 137 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_116 : Verified (checkFrom 147 137 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_119 : Verified (checkFrom 147 137 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_122 : Verified (checkFrom 147 137 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_124 : Verified (checkFrom 147 137 124 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_127 : Verified (checkFrom 147 137 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_128 : Verified (checkFrom 147 137 128 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_130 : Verified (checkFrom 147 137 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_131 : Verified (checkFrom 147 137 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_132 : Verified (checkFrom 147 137 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_133 : Verified (checkFrom 147 137 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_134 : Verified (checkFrom 147 137 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_135 : Verified (checkFrom 147 137 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_137_136 : Verified (checkFrom 147 137 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_0 : Verified (checkFrom 147 138 0 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_113 : Verified (checkFrom 147 138 113 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_117 : Verified (checkFrom 147 138 117 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_119 : Verified (checkFrom 147 138 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_122 : Verified (checkFrom 147 138 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_124 : Verified (checkFrom 147 138 124 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_127 : Verified (checkFrom 147 138 127 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_129 : Verified (checkFrom 147 138 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_130 : Verified (checkFrom 147 138 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_131 : Verified (checkFrom 147 138 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_132 : Verified (checkFrom 147 138 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_133 : Verified (checkFrom 147 138 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_134 : Verified (checkFrom 147 138 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_135 : Verified (checkFrom 147 138 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_136 : Verified (checkFrom 147 138 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_138_137 : Verified (checkFrom 147 138 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_0 : Verified (checkFrom 147 139 0 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_113 : Verified (checkFrom 147 139 113 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_117 : Verified (checkFrom 147 139 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_120 : Verified (checkFrom 147 139 120 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_123 : Verified (checkFrom 147 139 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_125 : Verified (checkFrom 147 139 125 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_128 : Verified (checkFrom 147 139 128 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_130 : Verified (checkFrom 147 139 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_131 : Verified (checkFrom 147 139 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_132 : Verified (checkFrom 147 139 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_133 : Verified (checkFrom 147 139 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_134 : Verified (checkFrom 147 139 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_135 : Verified (checkFrom 147 139 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_136 : Verified (checkFrom 147 139 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_137 : Verified (checkFrom 147 139 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_139_138 : Verified (checkFrom 147 139 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_0 : Verified (checkFrom 147 140 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_112 : Verified (checkFrom 147 140 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_116 : Verified (checkFrom 147 140 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_119 : Verified (checkFrom 147 140 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_121 : Verified (checkFrom 147 140 121 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_122 : Verified (checkFrom 147 140 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_124 : Verified (checkFrom 147 140 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_126 : Verified (checkFrom 147 140 126 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_129 : Verified (checkFrom 147 140 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_130 : Verified (checkFrom 147 140 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_131 : Verified (checkFrom 147 140 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_132 : Verified (checkFrom 147 140 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_133 : Verified (checkFrom 147 140 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_134 : Verified (checkFrom 147 140 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_135 : Verified (checkFrom 147 140 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_136 : Verified (checkFrom 147 140 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_137 : Verified (checkFrom 147 140 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_138 : Verified (checkFrom 147 140 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_140_139 : Verified (checkFrom 147 140 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_0 : Verified (checkFrom 147 141 0 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_114 : Verified (checkFrom 147 141 114 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_119 : Verified (checkFrom 147 141 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_122 : Verified (checkFrom 147 141 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_124 : Verified (checkFrom 147 141 124 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_127 : Verified (checkFrom 147 141 127 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_130 : Verified (checkFrom 147 141 130 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_132 : Verified (checkFrom 147 141 132 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_134 : Verified (checkFrom 147 141 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_135 : Verified (checkFrom 147 141 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_136 : Verified (checkFrom 147 141 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_137 : Verified (checkFrom 147 141 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_138 : Verified (checkFrom 147 141 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_139 : Verified (checkFrom 147 141 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_141_140 : Verified (checkFrom 147 141 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_0 : Verified (checkFrom 147 142 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_112 : Verified (checkFrom 147 142 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_116 : Verified (checkFrom 147 142 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_119 : Verified (checkFrom 147 142 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_122 : Verified (checkFrom 147 142 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_124 : Verified (checkFrom 147 142 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_125 : Verified (checkFrom 147 142 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_126 : Verified (checkFrom 147 142 126 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_128 : Verified (checkFrom 147 142 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_129 : Verified (checkFrom 147 142 129 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_131 : Verified (checkFrom 147 142 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_132 : Verified (checkFrom 147 142 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_133 : Verified (checkFrom 147 142 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_134 : Verified (checkFrom 147 142 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_135 : Verified (checkFrom 147 142 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_136 : Verified (checkFrom 147 142 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_137 : Verified (checkFrom 147 142 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_138 : Verified (checkFrom 147 142 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_139 : Verified (checkFrom 147 142 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_140 : Verified (checkFrom 147 142 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_142_141 : Verified (checkFrom 147 142 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_0 : Verified (checkFrom 147 143 0 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_113 : Verified (checkFrom 147 143 113 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_117 : Verified (checkFrom 147 143 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_120 : Verified (checkFrom 147 143 120 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_123 : Verified (checkFrom 147 143 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_125 : Verified (checkFrom 147 143 125 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_127 : Verified (checkFrom 147 143 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_128 : Verified (checkFrom 147 143 128 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_130 : Verified (checkFrom 147 143 130 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_132 : Verified (checkFrom 147 143 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_133 : Verified (checkFrom 147 143 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_134 : Verified (checkFrom 147 143 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_135 : Verified (checkFrom 147 143 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_136 : Verified (checkFrom 147 143 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_137 : Verified (checkFrom 147 143 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_138 : Verified (checkFrom 147 143 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_139 : Verified (checkFrom 147 143 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_140 : Verified (checkFrom 147 143 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_141 : Verified (checkFrom 147 143 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_143_142 : Verified (checkFrom 147 143 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_0 : Verified (checkFrom 147 144 0 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_113 : Verified (checkFrom 147 144 113 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_117 : Verified (checkFrom 147 144 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_120 : Verified (checkFrom 147 144 120 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_123 : Verified (checkFrom 147 144 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_125 : Verified (checkFrom 147 144 125 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_127 : Verified (checkFrom 147 144 127 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_129 : Verified (checkFrom 147 144 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_130 : Verified (checkFrom 147 144 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_131 : Verified (checkFrom 147 144 131 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_133 : Verified (checkFrom 147 144 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_134 : Verified (checkFrom 147 144 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_135 : Verified (checkFrom 147 144 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_136 : Verified (checkFrom 147 144 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_137 : Verified (checkFrom 147 144 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_138 : Verified (checkFrom 147 144 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_139 : Verified (checkFrom 147 144 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_140 : Verified (checkFrom 147 144 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_141 : Verified (checkFrom 147 144 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_142 : Verified (checkFrom 147 144 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_144_143 : Verified (checkFrom 147 144 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_0 : Verified (checkFrom 147 145 0 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_113 : Verified (checkFrom 147 145 113 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_117 : Verified (checkFrom 147 145 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_120 : Verified (checkFrom 147 145 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_122 : Verified (checkFrom 147 145 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_124 : Verified (checkFrom 147 145 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_126 : Verified (checkFrom 147 145 126 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_128 : Verified (checkFrom 147 145 128 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_130 : Verified (checkFrom 147 145 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_131 : Verified (checkFrom 147 145 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_132 : Verified (checkFrom 147 145 132 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_134 : Verified (checkFrom 147 145 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_135 : Verified (checkFrom 147 145 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_136 : Verified (checkFrom 147 145 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_137 : Verified (checkFrom 147 145 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_138 : Verified (checkFrom 147 145 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_139 : Verified (checkFrom 147 145 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_140 : Verified (checkFrom 147 145 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_141 : Verified (checkFrom 147 145 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_142 : Verified (checkFrom 147 145 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_143 : Verified (checkFrom 147 145 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_145_144 : Verified (checkFrom 147 145 144 145 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_0 : Verified (checkFrom 147 146 0 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_112 : Verified (checkFrom 147 146 112 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_116 : Verified (checkFrom 147 146 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_119 : Verified (checkFrom 147 146 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_121 : Verified (checkFrom 147 146 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_123 : Verified (checkFrom 147 146 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_125 : Verified (checkFrom 147 146 125 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_127 : Verified (checkFrom 147 146 127 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_129 : Verified (checkFrom 147 146 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_130 : Verified (checkFrom 147 146 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_131 : Verified (checkFrom 147 146 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_132 : Verified (checkFrom 147 146 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_133 : Verified (checkFrom 147 146 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_134 : Verified (checkFrom 147 146 134 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_136 : Verified (checkFrom 147 146 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_137 : Verified (checkFrom 147 146 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_138 : Verified (checkFrom 147 146 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_139 : Verified (checkFrom 147 146 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_140 : Verified (checkFrom 147 146 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_141 : Verified (checkFrom 147 146 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_142 : Verified (checkFrom 147 146 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_143 : Verified (checkFrom 147 146 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_144 : Verified (checkFrom 147 146 144 145 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def child_147_146_145 : Verified (checkFrom 147 146 145 146 = false) := ⟨by decide +kernel⟩

private theorem close_146_140 : ChildClosed 146 140 0 140 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_146_140_0.proof)
            (child_closed child_146_140_112.proof))
          (join_children
            (child_closed child_146_140_116.proof)
            (child_closed child_146_140_119.proof)))
        (join_children
          (join_children
            (child_closed child_146_140_121.proof)
            (child_closed child_146_140_122.proof))
          (join_children
            (child_closed child_146_140_124.proof)
            (join_children
              (child_closed child_146_140_126.proof)
              (child_closed child_146_140_129.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_146_140_130.proof)
            (child_closed child_146_140_131.proof))
          (join_children
            (child_closed child_146_140_132.proof)
            (join_children
              (child_closed child_146_140_133.proof)
              (child_closed child_146_140_134.proof))))
        (join_children
          (join_children
            (child_closed child_146_140_135.proof)
            (child_closed child_146_140_136.proof))
          (join_children
            (child_closed child_146_140_137.proof)
            (join_children
              (child_closed child_146_140_138.proof)
              (child_closed child_146_140_139.proof))))))

private theorem close_146_141 : ChildClosed 146 141 0 141 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_146_141_0.proof)
            (child_closed child_146_141_112.proof))
          (join_children
            (child_closed child_146_141_116.proof)
            (join_children
              (child_closed child_146_141_119.proof)
              (child_closed child_146_141_122.proof))))
        (join_children
          (join_children
            (child_closed child_146_141_123.proof)
            (child_closed child_146_141_124.proof))
          (join_children
            (child_closed child_146_141_126.proof)
            (join_children
              (child_closed child_146_141_129.proof)
              (child_closed child_146_141_130.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_146_141_131.proof)
            (child_closed child_146_141_132.proof))
          (join_children
            (child_closed child_146_141_133.proof)
            (join_children
              (child_closed child_146_141_134.proof)
              (child_closed child_146_141_135.proof))))
        (join_children
          (join_children
            (child_closed child_146_141_136.proof)
            (child_closed child_146_141_137.proof))
          (join_children
            (child_closed child_146_141_138.proof)
            (join_children
              (child_closed child_146_141_139.proof)
              (child_closed child_146_141_140.proof))))))

private theorem close_146_142 : ChildClosed 146 142 0 142 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_146_142_0.proof)
            (child_closed child_146_142_112.proof))
          (join_children
            (child_closed child_146_142_116.proof)
            (join_children
              (child_closed child_146_142_119.proof)
              (child_closed child_146_142_122.proof))))
        (join_children
          (join_children
            (child_closed child_146_142_124.proof)
            (child_closed child_146_142_125.proof))
          (join_children
            (child_closed child_146_142_126.proof)
            (join_children
              (child_closed child_146_142_128.proof)
              (child_closed child_146_142_130.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_146_142_131.proof)
            (child_closed child_146_142_132.proof))
          (join_children
            (child_closed child_146_142_133.proof)
            (join_children
              (child_closed child_146_142_134.proof)
              (child_closed child_146_142_135.proof))))
        (join_children
          (join_children
            (child_closed child_146_142_136.proof)
            (join_children
              (child_closed child_146_142_137.proof)
              (child_closed child_146_142_138.proof)))
          (join_children
            (child_closed child_146_142_139.proof)
            (join_children
              (child_closed child_146_142_140.proof)
              (child_closed child_146_142_141.proof))))))

private theorem close_146_143 : ChildClosed 146 143 0 143 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_146_143_0.proof)
            (child_closed child_146_143_113.proof))
          (join_children
            (child_closed child_146_143_117.proof)
            (join_children
              (child_closed child_146_143_120.proof)
              (child_closed child_146_143_122.proof))))
        (join_children
          (join_children
            (child_closed child_146_143_124.proof)
            (join_children
              (child_closed child_146_143_126.proof)
              (child_closed child_146_143_127.proof)))
          (join_children
            (child_closed child_146_143_128.proof)
            (join_children
              (child_closed child_146_143_129.proof)
              (child_closed child_146_143_131.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_146_143_132.proof)
            (child_closed child_146_143_133.proof))
          (join_children
            (child_closed child_146_143_134.proof)
            (join_children
              (child_closed child_146_143_135.proof)
              (child_closed child_146_143_136.proof))))
        (join_children
          (join_children
            (child_closed child_146_143_137.proof)
            (join_children
              (child_closed child_146_143_138.proof)
              (child_closed child_146_143_139.proof)))
          (join_children
            (child_closed child_146_143_140.proof)
            (join_children
              (child_closed child_146_143_141.proof)
              (child_closed child_146_143_142.proof))))))

private theorem close_146_144 : ChildClosed 146 144 0 144 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_146_144_0.proof)
            (child_closed child_146_144_112.proof))
          (join_children
            (child_closed child_146_144_116.proof)
            (join_children
              (child_closed child_146_144_119.proof)
              (child_closed child_146_144_122.proof))))
        (join_children
          (join_children
            (child_closed child_146_144_124.proof)
            (join_children
              (child_closed child_146_144_126.proof)
              (child_closed child_146_144_128.proof)))
          (join_children
            (child_closed child_146_144_129.proof)
            (join_children
              (child_closed child_146_144_130.proof)
              (child_closed child_146_144_132.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_146_144_133.proof)
            (child_closed child_146_144_134.proof))
          (join_children
            (child_closed child_146_144_135.proof)
            (join_children
              (child_closed child_146_144_136.proof)
              (child_closed child_146_144_137.proof))))
        (join_children
          (join_children
            (child_closed child_146_144_138.proof)
            (join_children
              (child_closed child_146_144_139.proof)
              (child_closed child_146_144_140.proof)))
          (join_children
            (child_closed child_146_144_141.proof)
            (join_children
              (child_closed child_146_144_142.proof)
              (child_closed child_146_144_143.proof))))))

private theorem close_146_145 : ChildClosed 146 145 0 145 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_146_145_0.proof)
            (child_closed child_146_145_112.proof))
          (join_children
            (child_closed child_146_145_116.proof)
            (join_children
              (child_closed child_146_145_119.proof)
              (child_closed child_146_145_122.proof))))
        (join_children
          (join_children
            (child_closed child_146_145_124.proof)
            (join_children
              (child_closed child_146_145_126.proof)
              (child_closed child_146_145_128.proof)))
          (join_children
            (child_closed child_146_145_129.proof)
            (join_children
              (child_closed child_146_145_131.proof)
              (child_closed child_146_145_132.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_146_145_134.proof)
            (child_closed child_146_145_135.proof))
          (join_children
            (child_closed child_146_145_136.proof)
            (join_children
              (child_closed child_146_145_137.proof)
              (child_closed child_146_145_138.proof))))
        (join_children
          (join_children
            (child_closed child_146_145_139.proof)
            (join_children
              (child_closed child_146_145_140.proof)
              (child_closed child_146_145_141.proof)))
          (join_children
            (child_closed child_146_145_142.proof)
            (join_children
              (child_closed child_146_145_143.proof)
              (child_closed child_146_145_144.proof))))))

private theorem close_146 : RootClosed 146 140 146 :=
    (join_roots
      (join_roots
        (root_from_children close_146_140)
        (join_roots
          (root_from_children close_146_141)
          (root_from_children close_146_142)))
      (join_roots
        (root_from_children close_146_143)
        (join_roots
          (root_from_children close_146_144)
          (root_from_children close_146_145))))

private theorem close_147_136 : ChildClosed 147 136 0 136 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_136_0.proof)
            (child_closed child_147_136_112.proof))
          (join_children
            (child_closed child_147_136_115.proof)
            (child_closed child_147_136_118.proof)))
        (join_children
          (join_children
            (child_closed child_147_136_121.proof)
            (child_closed child_147_136_123.proof))
          (join_children
            (child_closed child_147_136_125.proof)
            (child_closed child_147_136_126.proof))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_136_128.proof)
            (child_closed child_147_136_129.proof))
          (join_children
            (child_closed child_147_136_130.proof)
            (child_closed child_147_136_131.proof)))
        (join_children
          (join_children
            (child_closed child_147_136_132.proof)
            (child_closed child_147_136_133.proof))
          (join_children
            (child_closed child_147_136_134.proof)
            (child_closed child_147_136_135.proof)))))

private theorem close_147_137 : ChildClosed 147 137 0 137 :=
    (join_children
      (join_children
        (join_children
          (child_closed child_147_137_0.proof)
          (join_children
            (child_closed child_147_137_113.proof)
            (child_closed child_147_137_116.proof)))
        (join_children
          (join_children
            (child_closed child_147_137_119.proof)
            (child_closed child_147_137_122.proof))
          (join_children
            (child_closed child_147_137_124.proof)
            (child_closed child_147_137_127.proof))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_137_128.proof)
            (child_closed child_147_137_130.proof))
          (join_children
            (child_closed child_147_137_131.proof)
            (child_closed child_147_137_132.proof)))
        (join_children
          (join_children
            (child_closed child_147_137_133.proof)
            (child_closed child_147_137_134.proof))
          (join_children
            (child_closed child_147_137_135.proof)
            (child_closed child_147_137_136.proof)))))

private theorem close_147_138 : ChildClosed 147 138 0 138 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_138_0.proof)
            (child_closed child_147_138_113.proof))
          (join_children
            (child_closed child_147_138_117.proof)
            (child_closed child_147_138_119.proof)))
        (join_children
          (join_children
            (child_closed child_147_138_122.proof)
            (child_closed child_147_138_124.proof))
          (join_children
            (child_closed child_147_138_127.proof)
            (child_closed child_147_138_129.proof))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_138_130.proof)
            (child_closed child_147_138_131.proof))
          (join_children
            (child_closed child_147_138_132.proof)
            (child_closed child_147_138_133.proof)))
        (join_children
          (join_children
            (child_closed child_147_138_134.proof)
            (child_closed child_147_138_135.proof))
          (join_children
            (child_closed child_147_138_136.proof)
            (child_closed child_147_138_137.proof)))))

private theorem close_147_139 : ChildClosed 147 139 0 139 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_139_0.proof)
            (child_closed child_147_139_113.proof))
          (join_children
            (child_closed child_147_139_117.proof)
            (child_closed child_147_139_120.proof)))
        (join_children
          (join_children
            (child_closed child_147_139_123.proof)
            (child_closed child_147_139_125.proof))
          (join_children
            (child_closed child_147_139_128.proof)
            (child_closed child_147_139_130.proof))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_139_131.proof)
            (child_closed child_147_139_132.proof))
          (join_children
            (child_closed child_147_139_133.proof)
            (child_closed child_147_139_134.proof)))
        (join_children
          (join_children
            (child_closed child_147_139_135.proof)
            (child_closed child_147_139_136.proof))
          (join_children
            (child_closed child_147_139_137.proof)
            (child_closed child_147_139_138.proof)))))

private theorem close_147_140 : ChildClosed 147 140 0 140 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_140_0.proof)
            (child_closed child_147_140_112.proof))
          (join_children
            (child_closed child_147_140_116.proof)
            (child_closed child_147_140_119.proof)))
        (join_children
          (join_children
            (child_closed child_147_140_121.proof)
            (child_closed child_147_140_122.proof))
          (join_children
            (child_closed child_147_140_124.proof)
            (join_children
              (child_closed child_147_140_126.proof)
              (child_closed child_147_140_129.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_140_130.proof)
            (child_closed child_147_140_131.proof))
          (join_children
            (child_closed child_147_140_132.proof)
            (join_children
              (child_closed child_147_140_133.proof)
              (child_closed child_147_140_134.proof))))
        (join_children
          (join_children
            (child_closed child_147_140_135.proof)
            (child_closed child_147_140_136.proof))
          (join_children
            (child_closed child_147_140_137.proof)
            (join_children
              (child_closed child_147_140_138.proof)
              (child_closed child_147_140_139.proof))))))

private theorem close_147_141 : ChildClosed 147 141 0 141 :=
    (join_children
      (join_children
        (join_children
          (child_closed child_147_141_0.proof)
          (join_children
            (child_closed child_147_141_114.proof)
            (child_closed child_147_141_119.proof)))
        (join_children
          (join_children
            (child_closed child_147_141_122.proof)
            (child_closed child_147_141_124.proof))
          (join_children
            (child_closed child_147_141_127.proof)
            (child_closed child_147_141_130.proof))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_141_132.proof)
            (child_closed child_147_141_134.proof))
          (join_children
            (child_closed child_147_141_135.proof)
            (child_closed child_147_141_136.proof)))
        (join_children
          (join_children
            (child_closed child_147_141_137.proof)
            (child_closed child_147_141_138.proof))
          (join_children
            (child_closed child_147_141_139.proof)
            (child_closed child_147_141_140.proof)))))

private theorem close_147_142 : ChildClosed 147 142 0 142 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_142_0.proof)
            (child_closed child_147_142_112.proof))
          (join_children
            (child_closed child_147_142_116.proof)
            (join_children
              (child_closed child_147_142_119.proof)
              (child_closed child_147_142_122.proof))))
        (join_children
          (join_children
            (child_closed child_147_142_124.proof)
            (child_closed child_147_142_125.proof))
          (join_children
            (child_closed child_147_142_126.proof)
            (join_children
              (child_closed child_147_142_128.proof)
              (child_closed child_147_142_129.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_142_131.proof)
            (child_closed child_147_142_132.proof))
          (join_children
            (child_closed child_147_142_133.proof)
            (join_children
              (child_closed child_147_142_134.proof)
              (child_closed child_147_142_135.proof))))
        (join_children
          (join_children
            (child_closed child_147_142_136.proof)
            (join_children
              (child_closed child_147_142_137.proof)
              (child_closed child_147_142_138.proof)))
          (join_children
            (child_closed child_147_142_139.proof)
            (join_children
              (child_closed child_147_142_140.proof)
              (child_closed child_147_142_141.proof))))))

private theorem close_147_143 : ChildClosed 147 143 0 143 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_143_0.proof)
            (child_closed child_147_143_113.proof))
          (join_children
            (child_closed child_147_143_117.proof)
            (join_children
              (child_closed child_147_143_120.proof)
              (child_closed child_147_143_123.proof))))
        (join_children
          (join_children
            (child_closed child_147_143_125.proof)
            (child_closed child_147_143_127.proof))
          (join_children
            (child_closed child_147_143_128.proof)
            (join_children
              (child_closed child_147_143_130.proof)
              (child_closed child_147_143_132.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_143_133.proof)
            (child_closed child_147_143_134.proof))
          (join_children
            (child_closed child_147_143_135.proof)
            (join_children
              (child_closed child_147_143_136.proof)
              (child_closed child_147_143_137.proof))))
        (join_children
          (join_children
            (child_closed child_147_143_138.proof)
            (child_closed child_147_143_139.proof))
          (join_children
            (child_closed child_147_143_140.proof)
            (join_children
              (child_closed child_147_143_141.proof)
              (child_closed child_147_143_142.proof))))))

private theorem close_147_144 : ChildClosed 147 144 0 144 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_144_0.proof)
            (child_closed child_147_144_113.proof))
          (join_children
            (child_closed child_147_144_117.proof)
            (join_children
              (child_closed child_147_144_120.proof)
              (child_closed child_147_144_123.proof))))
        (join_children
          (join_children
            (child_closed child_147_144_125.proof)
            (child_closed child_147_144_127.proof))
          (join_children
            (child_closed child_147_144_129.proof)
            (join_children
              (child_closed child_147_144_130.proof)
              (child_closed child_147_144_131.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_144_133.proof)
            (child_closed child_147_144_134.proof))
          (join_children
            (child_closed child_147_144_135.proof)
            (join_children
              (child_closed child_147_144_136.proof)
              (child_closed child_147_144_137.proof))))
        (join_children
          (join_children
            (child_closed child_147_144_138.proof)
            (join_children
              (child_closed child_147_144_139.proof)
              (child_closed child_147_144_140.proof)))
          (join_children
            (child_closed child_147_144_141.proof)
            (join_children
              (child_closed child_147_144_142.proof)
              (child_closed child_147_144_143.proof))))))

private theorem close_147_145 : ChildClosed 147 145 0 145 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_145_0.proof)
            (child_closed child_147_145_113.proof))
          (join_children
            (child_closed child_147_145_117.proof)
            (join_children
              (child_closed child_147_145_120.proof)
              (child_closed child_147_145_122.proof))))
        (join_children
          (join_children
            (child_closed child_147_145_124.proof)
            (join_children
              (child_closed child_147_145_126.proof)
              (child_closed child_147_145_128.proof)))
          (join_children
            (child_closed child_147_145_130.proof)
            (join_children
              (child_closed child_147_145_131.proof)
              (child_closed child_147_145_132.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_145_134.proof)
            (child_closed child_147_145_135.proof))
          (join_children
            (child_closed child_147_145_136.proof)
            (join_children
              (child_closed child_147_145_137.proof)
              (child_closed child_147_145_138.proof))))
        (join_children
          (join_children
            (child_closed child_147_145_139.proof)
            (join_children
              (child_closed child_147_145_140.proof)
              (child_closed child_147_145_141.proof)))
          (join_children
            (child_closed child_147_145_142.proof)
            (join_children
              (child_closed child_147_145_143.proof)
              (child_closed child_147_145_144.proof))))))

private theorem close_147_146 : ChildClosed 147 146 0 146 :=
    (join_children
      (join_children
        (join_children
          (join_children
            (child_closed child_147_146_0.proof)
            (join_children
              (child_closed child_147_146_112.proof)
              (child_closed child_147_146_116.proof)))
          (join_children
            (child_closed child_147_146_119.proof)
            (join_children
              (child_closed child_147_146_121.proof)
              (child_closed child_147_146_123.proof))))
        (join_children
          (join_children
            (child_closed child_147_146_125.proof)
            (join_children
              (child_closed child_147_146_127.proof)
              (child_closed child_147_146_129.proof)))
          (join_children
            (child_closed child_147_146_130.proof)
            (join_children
              (child_closed child_147_146_131.proof)
              (child_closed child_147_146_132.proof)))))
      (join_children
        (join_children
          (join_children
            (child_closed child_147_146_133.proof)
            (join_children
              (child_closed child_147_146_134.proof)
              (child_closed child_147_146_136.proof)))
          (join_children
            (child_closed child_147_146_137.proof)
            (join_children
              (child_closed child_147_146_138.proof)
              (child_closed child_147_146_139.proof))))
        (join_children
          (join_children
            (child_closed child_147_146_140.proof)
            (join_children
              (child_closed child_147_146_141.proof)
              (child_closed child_147_146_142.proof)))
          (join_children
            (child_closed child_147_146_143.proof)
            (join_children
              (child_closed child_147_146_144.proof)
              (child_closed child_147_146_145.proof))))))

private theorem close_147 : RootClosed 147 136 147 :=
    (join_roots
      (join_roots
        (join_roots
          (root_from_children close_147_136)
          (root_from_children close_147_137))
        (join_roots
          (root_from_children close_147_138)
          (join_roots
            (root_from_children close_147_139)
            (root_from_children close_147_140))))
      (join_roots
        (join_roots
          (root_from_children close_147_141)
          (join_roots
            (root_from_children close_147_142)
            (root_from_children close_147_143)))
        (join_roots
          (root_from_children close_147_144)
          (join_roots
            (root_from_children close_147_145)
            (root_from_children close_147_146)))))


end CodexErdosOneRaw

open CodexErdosOneRaw in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro A hA h159 hex hmax hcard _ _ _
  by_contra h
  obtain ⟨b,hb,x,hl,hx,y,hy,hw⟩ := has_witness hA h159 hex hmax hcard h
  rcases hb with rfl | rfl
  · exact close_146 x y hl hx hy hw
  · exact close_147 x y hl hx hy hw
