import OMAReductions.R_oeis_a236419_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

namespace OMA.A236419Sol

/-! ## Section 1: partition-count bridge (reusable)

`bnd n m` : partitions of `n` with all parts `≤ m`;
`bndD n m` : partitions of `n` into distinct parts, all `≤ m`.
Recurrences:
`#bnd n (m+1) = #bnd n m + #bnd (n-(m+1)) (m+1)` (if `m+1 ≤ n`),
`#bndD n (m+1) = #bndD n m + #bndD (n-(m+1)) m` (if `m+1 ≤ n`). -/

open Finset

def bnd (n m : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => ∀ i ∈ p.parts, i ≤ m)

def bndD (n m : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => p.parts.Nodup ∧ ∀ i ∈ p.parts, i ≤ m)

theorem parts_ne_zero {n : ℕ} (hn : n ≠ 0) (p : Nat.Partition n) : p.parts ≠ 0 := by
  intro h0; apply hn; rw [← p.parts_sum, h0]; simp

theorem card_bnd_zero (n : ℕ) : (bnd n 0).card = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have : bnd 0 0 = Finset.univ := by
      ext p; simp [bnd, Nat.Partition.partition_zero_parts]
    rw [this, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, bnd, Finset.filter_eq_empty_iff]
    intro p _ hp
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero (parts_ne_zero h p)
    have := p.parts_pos hi; have := hp i hi; omega

theorem card_bndD_zero (n : ℕ) : (bndD n 0).card = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have : bndD 0 0 = Finset.univ := by
      ext p; simp [bndD, Nat.Partition.partition_zero_parts]
    rw [this, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, bndD, Finset.filter_eq_empty_iff]
    intro p _ hp
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero (parts_ne_zero h p)
    have := p.parts_pos hi; have := hp.2 i hi; omega

theorem card_bnd_succ (n m : ℕ) : (bnd n (m+1)).card =
    (bnd n m).card + (if m + 1 ≤ n then (bnd (n - (m+1)) (m+1)).card else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := bnd n (m+1)) (fun p : Nat.Partition n => m+1 ∈ p.parts)]
  have h1 : (bnd n (m+1)).filter (fun p => ¬ m+1 ∈ p.parts) = bnd n m := by
    ext p
    simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      have := h1 i hi
      have : i ≠ m + 1 := fun e => h2 (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => (h i hi).trans (by omega), fun hm => by have := h _ hm; omega⟩
  rw [h1, add_comm]
  congr 1
  split_ifs with hle
  · apply Finset.card_bij (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hle
      ⟨p, (Finset.mem_filter.1 hp).2⟩)
    · intro p hp
      have hp' := Finset.mem_filter.1 hp
      simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
      intro i hi
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
      exact hp'.1 i (Multiset.mem_of_mem_erase hi)
    · intro a ha b hb hab
      have := (Nat.Partition.partitionWithPartEquiv (by omega) hle).injective hab
      exact congrArg Subtype.val this
    · intro b hb
      refine ⟨((Nat.Partition.partitionWithPartEquiv (by omega) hle).symm b).1, ?_, ?_⟩
      · have hb' := Finset.mem_filter.1 hb
        simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨?_, Multiset.mem_cons_self _ _⟩
        intro i hi
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hb' i h
      · simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := Nat.Partition.le_of_mem_parts hp
    omega

theorem card_bndD_succ (n m : ℕ) : (bndD n (m+1)).card =
    (bndD n m).card + (if m + 1 ≤ n then (bndD (n - (m+1)) m).card else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := bndD n (m+1)) (fun p : Nat.Partition n => m+1 ∈ p.parts)]
  have h1 : (bndD n (m+1)).filter (fun p => ¬ m+1 ∈ p.parts) = bndD n m := by
    ext p
    simp only [bndD, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, fun i hi => ?_⟩
      have := h1 i hi
      have : i ≠ m + 1 := fun e => h2 (e ▸ hi)
      omega
    · intro h
      exact ⟨⟨h.1, fun i hi => (h.2 i hi).trans (by omega)⟩, fun hm => by have := h.2 _ hm; omega⟩
  rw [h1, add_comm]
  congr 1
  split_ifs with hle
  · apply Finset.card_bij (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hle
      ⟨p, (Finset.mem_filter.1 hp).2⟩)
    · intro p hp
      have hp' := Finset.mem_filter.1 hp
      simp only [bndD, Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
      refine ⟨hp'.1.1.erase _, fun i hi => ?_⟩
      rw [hp'.1.1.mem_erase_iff] at hi
      have := hp'.1.2 i hi.2
      omega
    · intro a ha b hb hab
      have := (Nat.Partition.partitionWithPartEquiv (by omega) hle).injective hab
      exact congrArg Subtype.val this
    · intro b hb
      refine ⟨((Nat.Partition.partitionWithPartEquiv (by omega) hle).symm b).1, ?_, ?_⟩
      · have hb' := Finset.mem_filter.1 hb
        simp only [bndD, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨⟨?_, ?_⟩, Multiset.mem_cons_self _ _⟩
        · rw [Multiset.nodup_cons]
          exact ⟨fun hm => by have := hb'.2 _ hm; omega, hb'.1⟩
        · intro i hi
          rcases Multiset.mem_cons.1 hi with h | h
          · omega
          · have := hb'.2 i h; omega
      · simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := Nat.Partition.le_of_mem_parts hp
    omega

theorem pt_eq_bnd {n M : ℕ} (h : n ≤ M) :
    OMA.S_oeis_a236419.pt n = (bnd n M).card := by
  have : bnd n M = Finset.univ := by
    ext p
    simp only [bnd, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi
    exact (Nat.Partition.le_of_mem_parts hi).trans h
  rw [this, Finset.card_univ]
  rfl

theorem q_eq_bndD {n M : ℕ} (h : n ≤ M) :
    OMA.S_oeis_a236419.q n = (bndD n M).card := by
  have : bndD n M = Nat.Partition.distincts n := by
    ext p
    simp only [bndD, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      and_iff_left_iff_imp]
    intro _ i hi
    exact (Nat.Partition.le_of_mem_parts hi).trans h
  rw [this]
  rfl

/-! ### Kernel-computable tables -/

def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addL as bs

theorem getD_addL : ∀ (l1 l2 : List ℕ) (n : ℕ),
    (addL l1 l2).getD n 0 = l1.getD n 0 + l2.getD n 0
  | [], l, n => by simp [addL]
  | a :: as, [], n => by simp [addL]
  | a :: as, b :: bs, 0 => by simp [addL]
  | a :: as, b :: bs, n+1 => by
      simp only [addL, List.getD_cons_succ]; exact getD_addL as bs n

def shiftL : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k+1, l => 0 :: shiftL k l

theorem getD_shiftL : ∀ (k : ℕ) (l : List ℕ) (n : ℕ),
    (shiftL k l).getD n 0 = if k ≤ n then l.getD (n - k) 0 else 0
  | 0, l, n => by simp [shiftL]
  | k+1, l, 0 => by simp [shiftL]
  | k+1, l, n+1 => by
      simp only [shiftL, List.getD_cons_succ, getD_shiftL k l n]
      by_cases h : k ≤ n
      · rw [if_pos h, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h, if_neg (by omega)]

theorem getD_take (l : List ℕ) (t n : ℕ) :
    (l.take t).getD n 0 = if n < t then l.getD n 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

def iterP (B : ℕ) (prev : List ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => prev
  | j+1 => (addL prev (shiftL k (iterP B prev k j))).take (B + 1)

def rowP (B : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 => iterP B (rowP B k) (k+1) (B / (k+1))

def stepD (B k : ℕ) (l : List ℕ) : List ℕ := (addL l (shiftL k l)).take (B + 1)

def rowD (B : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 => stepD B (k+1) (rowD B k)

theorem getD_one (n : ℕ) : [1].getD n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp

theorem rowP_spec (B : ℕ) : ∀ m n, n ≤ B → (rowP B m).getD n 0 = (bnd n m).card
  | 0, n, _ => by rw [card_bnd_zero, rowP, getD_one]
  | k+1, n, hn => by
      have hprev := rowP_spec B k
      have key : ∀ j n, n ≤ B → n < (j+1) * (k+1) →
          (iterP B (rowP B k) (k+1) j).getD n 0 = (bnd n (k+1)).card := by
        intro j
        induction j with
        | zero =>
          intro n hn hlt
          rw [iterP, hprev n hn, card_bnd_succ, if_neg (by omega)]; rfl
        | succ j ih =>
          intro n hn hlt
          rw [iterP, getD_take, if_pos (by omega), getD_addL, getD_shiftL, hprev n hn,
            card_bnd_succ]
          split_ifs with h
          · rw [ih (n - (k+1)) (by omega) (by rw [Nat.succ_mul] at hlt; omega)]
          · rfl
      rw [rowP]
      apply key _ n hn
      have := Nat.lt_mul_div_succ B (show 0 < k + 1 by omega)
      rw [mul_comm]; omega

theorem rowD_spec (B : ℕ) : ∀ m n, n ≤ B → (rowD B m).getD n 0 = (bndD n m).card
  | 0, n, _ => by rw [card_bndD_zero, rowD, getD_one]
  | k+1, n, hn => by
      rw [rowD, stepD, getD_take, if_pos (by omega), getD_addL, getD_shiftL,
        rowD_spec B k n hn, card_bndD_succ]
      split_ifs with h
      · rw [rowD_spec B k (n - (k+1)) (by omega)]
      · rfl

theorem pt_eq_rowP {n B : ℕ} (h : n ≤ B) : OMA.S_oeis_a236419.pt n = (rowP B B).getD n 0 := by
  rw [rowP_spec B B n h, pt_eq_bnd h]

theorem q_eq_rowD {n B : ℕ} (h : n ≤ B) : OMA.S_oeis_a236419.q n = (rowD B B).getD n 0 := by
  rw [rowD_spec B B n h, q_eq_bndD h]

/-! ## Section 2: modular exponentiation and Lucas certificate -/

def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f+1, b, e => if e = 0 then 1 % m else
      if e % 2 = 1 then b * powModAux m f (b * b % m) (e / 2) % m
      else powModAux m f (b * b % m) (e / 2)

theorem powModAux_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → powModAux m f b e = b ^ e % m
  | 0, b, e, h => by
      have : e = 0 := by simp at h; omega
      subst this; simp [powModAux]
  | f+1, b, e, h => by
      have ih := powModAux_eq m f (b * b % m) (e / 2) (by rw [pow_succ] at h; omega)
      rw [← Nat.pow_mod] at ih
      have hpow : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        conv_lhs => rw [← Nat.div_add_mod e 2]
        rw [pow_add, pow_mul, sq]
      unfold powModAux
      split_ifs with h0 h1
      · subst h0; simp
      · rw [ih, Nat.mul_mod_mod, hpow, h1, pow_one, mul_comm]
      · have : e % 2 = 0 := by omega
        rw [ih, hpow, this, pow_zero, mul_one]

theorem zmod_pow_of_powMod {p a e f r : ℕ} (hf : e < 2 ^ f) (h : powModAux p f a e = r) :
    ((a : ℕ) : ZMod p) ^ e = ((r : ℕ) : ZMod p) := by
  rw [powModAux_eq p f a e hf] at h
  rw [← h, ZMod.natCast_mod, Nat.cast_pow]

theorem zmod_ne_one {p r : ℕ} (h : r % p ≠ 1 % p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h'
  exact h h'

theorem prime_big : Nat.Prime 80662281083 := by
  apply lucas_primality 80662281083 ((2 : ℕ) : ZMod 80662281083)
  · rw [zmod_pow_of_powMod (f := 40) (r := 1) (by norm_num) (by decide +kernel), Nat.cast_one]
  · intro q hq hdvd
    have hp1 : 80662281083 - 1 = 2 * (3079 * 13098779) := by norm_num
    rw [hp1] at hdvd
    have h3079 : Nat.Prime 3079 := by norm_num
    have h13 : Nat.Prime 13098779 := by norm_num
    rcases (Nat.Prime.dvd_mul hq).1 hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h]
      rw [zmod_pow_of_powMod (f := 40) (r := 80662281082) (by norm_num) (by decide +kernel)]
      exact zmod_ne_one (by norm_num)
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq h3079).1 h]
      rw [zmod_pow_of_powMod (f := 40) (r := 18438872421) (by norm_num) (by decide +kernel)]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hq h13).1 h]
      rw [zmod_pow_of_powMod (f := 40) (r := 55739272985) (by norm_num) (by decide +kernel)]
      exact zmod_ne_one (by norm_num)

/-! ## Section 3: the specific values -/

theorem rowP_vals : (rowP 157 157).getD 37 0 = 21637 ∧ (rowP 157 157).getD 43 0 = 63261 ∧
    (rowP 157 157).getD 53 0 = 329931 ∧ (rowP 157 157).getD 157 0 = 80630964769 := by
  decide +kernel

theorem rowD_vals : (rowD 157 157).getD 37 0 = 760 ∧ (rowD 157 157).getD 43 0 = 1610 ∧
    (rowD 157 157).getD 53 0 = 5120 ∧ (rowD 157 157).getD 157 0 = 31316314 := by
  decide +kernel

theorem good_s (s : ℕ) (h : s = 37 ∨ s = 43 ∨ s = 53 ∨ s = 157) :
    s.Prime ∧ (OMA.S_oeis_a236419.pt s + OMA.S_oeis_a236419.q s).Prime := by
  obtain ⟨p1, p2, p3, p4⟩ := rowP_vals
  obtain ⟨d1, d2, d3, d4⟩ := rowD_vals
  rcases h with rfl | rfl | rfl | rfl
  · rw [pt_eq_rowP (B := 157) (by norm_num), q_eq_rowD (B := 157) (by norm_num), p1, d1]
    norm_num
  · rw [pt_eq_rowP (B := 157) (by norm_num), q_eq_rowD (B := 157) (by norm_num), p2, d2]
    norm_num
  · rw [pt_eq_rowP (B := 157) (by norm_num), q_eq_rowD (B := 157) (by norm_num), p3, d3]
    norm_num
  · rw [pt_eq_rowP (B := 157) (by norm_num), q_eq_rowD (B := 157) (by norm_num), p4, d4]
    exact ⟨by norm_num, prime_big⟩

/-! ## Section 4: witness table for 127 < n ≤ 600 -/

def ksL : List ℕ := [19,51,33,96,80,29,29,51,27,102,62,31,45,29,64,52,25,31,35,38,64,65,39,56,19,62,64,120,39,31,68,29,17,70,45,44,80,70,96,56,11,29,23,38,17,29,39,32,62,34,25,22,11,35,74,35,76,29,33,32,7,34,9,22,17,45,13,14,92,29,5,18,17,8,56,10,52,12,21,32,19,29,120,26,1,2,58,32,7,34,9,16,25,36,70,14,7,35,5,18,33,8,15,10,13,12,52,18,84,19,44,24,21,33,17,54,50,26,56,28,11,25,64,35,44,31,72,36,38,32,50,22,15,16,72,25,17,17,84,39,44,24,52,33,54,39,50,30,15,16,34,45,32,20,34,31,40,19,7,35,9,55,56,30,48,14,21,18,5,18,13,8,72,10,11,12,7,13,9,28,56,13,50,14,3,4,62,6,58,13,26,27,28,33,26,19,28,11,40,11,13,4,26,25,28,17,42,12,21,25,22,33,32,26,32,19,34,33,42,14,40,11,40,27,58,38,66,17,44,42,48,15,16,19,5,39,20,8,44,10,24,7,60,9,66,4,30,6,14,13,54,22,18,39,32,13,34,21,50,45,3,17,26,5,28,5,8,23,8,19,10,11,12,21,66,22,32,27,26,15,16,22,50,25,20,17,48,3,4,18,6,14,48,5,16,1,2,7,10,9,12,274,24,13,14,4,44,6,18,14,22,21,50,7,30,9,48,13,16,5,14,33,8,13,10,5,12,21,8,13,10,21,12,29,28,5,26,21,28,17,36,13,26,6,28,23,36,19,38,21,13,17,36,5,26,27,8,11,10,11,12,21,40,3,36,28,26,27,22,29,42,3,4,6,40,9,36,15,16,24,14,13,20,17,18,30,24,380,21,13,36,11,30,26,60,19,28,5,32,9,8,4,10,15,12,29,60,17,20,15,16,7,24,9,20,273,121,25,24,456,143,17,18,15,30,13,60,39,20,35,54,13,5,21,58,7,32,5,26,9,8,29,10,11,12,27,28,3,18,3,4,21,6,5,36,13,8,13,10,5,12,19,8,21,10,11,12,10,26,27,28,29,42]

def W (n : ℕ) : ℕ := ksL.getD (n - 128) 0

def chk (n : ℕ) : Bool :=
  decide (0 < W n) && decide (W n < n) && (Nat.totient (n - W n) % 6 == 0) &&
    (Nat.totient (W n) + Nat.totient (n - W n) / 6 + 1 == 37 ||
     Nat.totient (W n) + Nat.totient (n - W n) / 6 + 1 == 43 ||
     Nat.totient (W n) + Nat.totient (n - W n) / 6 + 1 == 53 ||
     Nat.totient (W n) + Nat.totient (n - W n) / 6 + 1 == 157)

set_option maxRecDepth 100000 in
theorem chk_all : ∀ n, n < 601 → 127 < n → chk n = true := by decide +kernel

end OMA.A236419Sol

theorem OMA.solution : OMA.R_oeis_a236419_R1.H1 := by
  intro n h1 h2
  have hc := OMA.A236419Sol.chk_all n (by omega) h1
  simp only [OMA.A236419Sol.chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨hk0, hkn⟩, h6⟩, hs⟩ := hc
  refine ⟨OMA.A236419Sol.W n, Nat.totient (OMA.A236419Sol.W n) +
    Nat.totient (n - OMA.A236419Sol.W n) / 6 + 1, hk0, hkn, by omega, ?_⟩
  exact OMA.A236419Sol.good_s _ (by omega)
