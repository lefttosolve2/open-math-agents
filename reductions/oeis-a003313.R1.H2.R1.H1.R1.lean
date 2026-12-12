import OMAReductions.R_oeis_a003313_R1_H2_R1

/-!
For chains of at most seven steps, a finite search certifies the bound.
A prefix with maximum `M` cannot reach past `M * 2^k` in the next `k`
steps. The search makes no monotonicity assumption on the chain.
The general bound on the right hand side is at most 10 for this range,
leaving the two cases of chain lengths 8 and 9.
-/

namespace OMA.R_oeis_a003313_R1_H2_R1_H1_R1

open OMA.S_oeis_a003313

private def lowerBound (n : ℕ) : ℕ :=
  Nat.log 2 n + Nat.clog 2 (binaryWeight n)

/-- Chains with exactly eight additions. -/
def H1 : Prop :=
  ∀ n : ℕ, 31 < n → n ≤ 256 → 2 < binaryWeight n →
    ∀ c : ℕ → ℕ, IsAdditionChain n 8 c → Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ 8

/-- Chains with exactly nine additions. -/
def H2 : Prop :=
  ∀ n : ℕ, 31 < n → n ≤ 256 → 2 < binaryWeight n →
    ∀ c : ℕ → ℕ, IsAdditionChain n 9 c → Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ 9

-- The prefix-list enumeration adapts the merged R1.H1 proof by @KOTATOYADA.
section ShortChainCertificate

private def sums (l : List ℕ) : List ℕ :=
  (l.flatMap fun x => l.map fun y => x + y).eraseDups

private theorem mem_sums {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) :
    x + y ∈ sums l :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)

private def states : ℕ → List (List ℕ)
  | 0 => [[1]]
  | k + 1 => (states k).flatMap fun l => (sums l).map fun x => x :: l

private theorem chain_prefix {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    (k : ℕ) (hk : k ≤ r) :
    ∃ l ∈ states k, l.headD 0 = c k ∧ ∀ j ≤ k, c j ∈ l := by
  induction k with
  | zero =>
    refine ⟨[1], by decide, ?_, ?_⟩
    · simpa using h.1.symm
    · intro j hj
      have : j = 0 := by omega
      subst j
      simp [h.1]
  | succ k ih =>
    obtain ⟨l, hl, _, hall⟩ := ih (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ := h.2.2 (k + 1) (by omega) hk
    have hs : c (k + 1) ∈ sums l := hab ▸ mem_sums (hall a (by omega)) (hall b (by omega))
    refine ⟨c (k + 1) :: l, ?_, rfl, ?_⟩
    · exact List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨_, hs, rfl⟩⟩
    · intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact List.mem_cons_of_mem _ (hall j (by omega))
      · have : j = k + 1 := by omega
        subst j
        exact List.mem_cons_self

private def prefixMax (l : List ℕ) : ℕ := l.foldr max 0

private theorem le_prefixMax {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ prefixMax l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

private theorem prefix_bound {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    {d fuel M : ℕ} (hr : d + fuel ≤ r) (hprefix : ∀ i ≤ d, c i ≤ M) :
    ∀ i ≤ d + fuel, c i ≤ M * 2 ^ fuel := by
  induction fuel with
  | zero =>
    simpa using hprefix
  | succ fuel ih =>
    have hprevious := ih (by omega)
    have hdouble : M * 2 ^ fuel + M * 2 ^ fuel = M * 2 ^ (fuel + 1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    intro i hi
    rw [← hdouble]
    by_cases hsmall : i ≤ d + fuel
    · exact Nat.le_trans (hprevious i hsmall) (Nat.le_add_right _ _)
    · obtain ⟨j, hj, k, hk, hsum⟩ := h.2.2 i (by omega) (by omega)
      rw [hsum]
      exact Nat.add_le_add (hprevious j (by omega)) (hprevious k (by omega))

private def verify (lo mask : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => !mask.testBit (l.headD 0)
  | f + 1, M, l =>
      if M * 2 ^ (f + 1) < lo then true
      else (sums l).all (fun x => verify lo mask f (max M x) (x :: l))

private theorem verify_sound {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    {lo mask : ℕ} (hlo : lo ≤ n) (fuel d M : ℕ) (l : List ℕ)
    (hdf : d + fuel = r) (hhead : l.headD 0 = c d)
    (hall : ∀ i ≤ d, c i ∈ l) (hmax : ∀ i ≤ d, c i ≤ M)
    (hv : verify lo mask fuel M l = true) : mask.testBit n = false := by
  induction fuel generalizing d M l with
  | zero =>
    have hlast : l.headD 0 = n := hhead.trans ((congrArg c (show d = r by omega)).trans h.2.1)
    have hv' : (!mask.testBit (l.headD 0)) = true := hv
    rw [hlast] at hv'
    simpa using hv'
  | succ fuel ih =>
    have hnot : ¬ M * 2 ^ (fuel + 1) < lo := by
      intro hcap
      have hb := prefix_bound h (fuel := fuel + 1) (by omega) hmax r (by omega)
      rw [h.2.1] at hb
      exact Nat.not_lt_of_ge hlo (Nat.lt_of_le_of_lt hb hcap)
    have hchildren : (sums l).all (fun x => verify lo mask fuel (max M x) (x :: l)) = true := by
      simpa only [verify, if_neg hnot] using hv
    obtain ⟨a, ha, b, hb, he⟩ := h.2.2 (d + 1) (by omega) (by omega)
    have hx : c (d + 1) ∈ sums l := he ▸ mem_sums (hall a (by omega)) (hall b (by omega))
    have hmem (i : ℕ) (hi : i ≤ d + 1) : c i ∈ c (d + 1) :: l := by
      by_cases hi' : i = d + 1
      · subst i
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hall i (by omega))
    have hbound (i : ℕ) (hi : i ≤ d + 1) : c i ≤ max M (c (d + 1)) := by
      by_cases hi' : i = d + 1
      · subst i
        exact le_max_right _ _
      · exact (hmax i (by omega)).trans (le_max_left _ _)
    exact ih (d + 1) (max M (c (d + 1))) (c (d + 1) :: l) (by omega) rfl hmem hbound
      (List.all_eq_true.mp hchildren _ hx)

-- Each bit marks an endpoint that would violate the bound for that length.
private def mask6 : ℕ := 18446461396141998080
private def mask7 : ℕ := 340282366841709086874955845921681702912

private def tableEntry (r lo mask n : ℕ) : Bool :=
  if 31 < n ∧ 2 < binaryWeight n ∧ r < lowerBound n then
    decide (lo ≤ n) && mask.testBit n
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table6 : (List.range 65).all (tableEntry 6 35 mask6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table7 : (List.range 129).all (tableEntry 7 47 mask7) = true := by
  decide +kernel

private theorem table_hit {r lo mask n size : ℕ}
    (ht : (List.range size).all (tableEntry r lo mask) = true)
    (hs : n < size) (hn : 31 < n) (hw : 2 < binaryWeight n) (hd : r < lowerBound n) :
    lo ≤ n ∧ mask.testBit n = true := by
  have h := List.all_eq_true.mp ht n (List.mem_range.mpr hs)
  have hcondition : 31 < n ∧ 2 < binaryWeight n ∧ r < lowerBound n := ⟨hn, hw, hd⟩
  simpa only [tableEntry, if_pos hcondition, Bool.and_eq_true_iff, decide_eq_true_eq] using h

-- Partition the prefixes which can still reach a forbidden endpoint in three steps.
private def sevenChunks : Fin 10 → List (List ℕ) :=
  ![
    [[5, 8, 4, 2, 1], [8, 6, 4, 2, 1], [4, 8, 4, 2, 1], [6, 5, 4, 2, 1], [6, 3, 4, 2, 1], [6, 3, 2, 2, 1]],
    [[9, 8, 4, 2, 1], [7, 5, 4, 2, 1], [6, 4, 4, 2, 1]],
    [[10, 6, 4, 2, 1], [8, 5, 3, 2, 1], [5, 6, 3, 2, 1], [6, 4, 3, 2, 1]],
    [[10, 8, 4, 2, 1], [7, 4, 3, 2, 1], [6, 2, 4, 2, 1]],
    [[9, 6, 3, 2, 1], [3, 8, 4, 2, 1], [8, 2, 4, 2, 1], [3, 6, 4, 2, 1], [6, 6, 3, 2, 1]],
    [[9, 5, 4, 2, 1], [7, 6, 4, 2, 1], [8, 8, 4, 2, 1], [7, 5, 3, 2, 1], [3, 6, 3, 2, 1]],
    [[10, 5, 4, 2, 1], [8, 4, 4, 2, 1], [7, 3, 4, 2, 1], [6, 6, 4, 2, 1], [2, 6, 3, 2, 1]],
    [[8, 6, 3, 2, 1], [7, 6, 3, 2, 1], [8, 4, 3, 2, 1], [6, 5, 3, 2, 1], [4, 6, 4, 2, 1], [6, 3, 3, 2, 1]],
    [[8, 5, 4, 2, 1], [6, 8, 4, 2, 1], [2, 8, 4, 2, 1], [5, 6, 4, 2, 1], [4, 6, 3, 2, 1], [6, 4, 2, 2, 1]],
    [[10, 5, 3, 2, 1], [8, 3, 4, 2, 1], [8, 4, 2, 2, 1], [2, 6, 4, 2, 1], [6, 2, 3, 2, 1]]
  ]

private def sevenHeavy : Fin 4 → List ℕ :=
  ![[12, 6, 4, 2, 1], [12, 6, 3, 2, 1], [12, 8, 4, 2, 1], [16, 8, 4, 2, 1]]

private def sevenLightPrefixes : List (List ℕ) :=
  (List.finRange 10).flatMap sevenChunks

private def sevenHeavyPrefixes : List (List ℕ) :=
  (List.finRange 4).map sevenHeavy

private def sevenPrefixes : List (List ℕ) :=
  sevenLightPrefixes ++ sevenHeavyPrefixes

private def fiveChunks : Fin 12 → List (List ℕ) :=
  ![
    [[12, 12, 6, 4, 2, 1], [6, 12, 6, 4, 2, 1], [4, 12, 6, 4, 2, 1], [2, 12, 6, 4, 2, 1], [12, 12, 6, 3, 2, 1], [6, 12, 6, 3, 2, 1], [3, 12, 6, 3, 2, 1], [2, 12, 6, 3, 2, 1], [12, 12, 8, 4, 2, 1], [8, 12, 8, 4, 2, 1], [4, 12, 8, 4, 2, 1], [2, 12, 8, 4, 2, 1], [8, 12, 6, 4, 2, 1], [3, 12, 6, 4, 2, 1], [7, 12, 6, 3, 2, 1]],
    [[4, 12, 6, 3, 2, 1], [6, 12, 8, 4, 2, 1], [5, 12, 8, 4, 2, 1], [10, 12, 6, 4, 2, 1], [7, 12, 6, 4, 2, 1], [5, 12, 6, 4, 2, 1], [9, 12, 6, 3, 2, 1], [5, 12, 6, 3, 2, 1], [10, 12, 8, 4, 2, 1], [3, 12, 8, 4, 2, 1], [8, 12, 6, 3, 2, 1], [9, 12, 8, 4, 2, 1]],
    [[16, 16, 8, 4, 2, 1], [8, 16, 8, 4, 2, 1], [4, 16, 8, 4, 2, 1], [2, 16, 8, 4, 2, 1], [6, 16, 8, 4, 2, 1], [5, 16, 8, 4, 2, 1], [3, 16, 8, 4, 2, 1], [14, 12, 6, 4, 2, 1]],
    [[13, 12, 6, 3, 2, 1], [16, 12, 8, 4, 2, 1], [12, 16, 8, 4, 2, 1], [10, 16, 8, 4, 2, 1], [9, 16, 8, 4, 2, 1]],
    [[18, 12, 6, 4, 2, 1], [13, 12, 6, 4, 2, 1], [18, 12, 6, 3, 2, 1], [15, 12, 6, 3, 2, 1], [14, 12, 8, 4, 2, 1]],
    [[13, 12, 8, 4, 2, 1], [16, 12, 6, 4, 2, 1], [14, 12, 6, 3, 2, 1], [20, 12, 8, 4, 2, 1]],
    [[20, 16, 8, 4, 2, 1], [18, 16, 8, 4, 2, 1], [17, 16, 8, 4, 2, 1]],
    [[24, 12, 6, 4, 2, 1]],
    [[24, 12, 8, 4, 2, 1]],
    [[24, 12, 6, 3, 2, 1]],
    [[24, 16, 8, 4, 2, 1]],
    [[32, 16, 8, 4, 2, 1]]
  ]

private def fivePrefixes : List (List ℕ) :=
  (List.finRange 12).flatMap fiveChunks

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem six_checked :
    (states 4).all (fun l => verify 35 mask6 2 (prefixMax l) l) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seven_cover :
    (states 4).all (fun l => decide (prefixMax l * 2 ^ 3 < 47) || sevenPrefixes.contains l) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seven_checked (i : Fin 10) :
    (sevenChunks i).all (fun l => verify 47 mask7 3 (prefixMax l) l) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem five_cover (i : Fin 4) :
    (sums (sevenHeavy i)).all (fun x =>
      decide (prefixMax (x :: sevenHeavy i) * 2 ^ 2 < 47) ||
        fivePrefixes.contains (x :: sevenHeavy i)) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem five_checked (i : Fin 12) :
    (fiveChunks i).all (fun l => verify 47 mask7 2 (prefixMax l) l) = true := by
  fin_cases i <;> decide +kernel

private theorem seven_heavy_checked (i : Fin 4) :
    verify 47 mask7 3 (prefixMax (sevenHeavy i)) (sevenHeavy i) = true := by
  by_cases h : prefixMax (sevenHeavy i) * 2 ^ 3 < 47
  · rw [verify, if_pos h]
  · rw [verify, if_neg h]
    apply List.all_eq_true.mpr
    intro x hx
    have hc := List.all_eq_true.mp (five_cover i) x hx
    have hm : max (prefixMax (sevenHeavy i)) x = prefixMax (x :: sevenHeavy i) := by
      change max (prefixMax (sevenHeavy i)) x = max x (prefixMax (sevenHeavy i))
      exact max_comm _ _
    rw [hm]
    rcases Bool.or_eq_true_iff.mp hc with hcompact | hlisted
    · have hcap : prefixMax (x :: sevenHeavy i) * 2 ^ 2 < 47 := of_decide_eq_true hcompact
      simp only [verify, if_pos hcap]
    · have hl : x :: sevenHeavy i ∈ fivePrefixes := List.contains_iff_mem.mp hlisted
      dsimp only [fivePrefixes] at hl
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hl
      exact List.all_eq_true.mp (five_checked j) _ hj

private theorem settle (r lo mask size n : ℕ) (c : ℕ → ℕ)
    (hc : IsAdditionChain n r c) (hd : 4 ≤ r) (hs : n < size)
    (hn : 31 < n) (hw : 2 < binaryWeight n)
    (ht : (List.range size).all (tableEntry r lo mask) = true)
    (hv : ∀ l ∈ states 4, verify lo mask (r - 4) (prefixMax l) l = true) :
    lowerBound n ≤ r := by
  by_contra hb
  obtain ⟨hlo, hmask⟩ := table_hit ht hs hn hw (by omega)
  obtain ⟨l, hl, hhead, hall⟩ := chain_prefix hc 4 hd
  have hc' := verify_sound hc hlo (r - 4) 4 (prefixMax l) l (by omega) hhead hall
    (fun j hj => le_prefixMax (hall j hj)) (hv l hl)
  simp [hmask] at hc'

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem global_bound :
    (List.range 257).all (fun n => decide (lowerBound n ≤ 10)) = true := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a003313_R1_H2_R1.H1 := by
  intro h8 h9 n hn hupper hw r c hc
  change lowerBound n ≤ r
  have hsize : n ≤ 2 ^ r := hc.2.1 ▸ OMA.R_oeis_a003313_R1.chain_le_pow hc r le_rfl
  have hcases : r ≤ 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ 10 ≤ r := by omega
  rcases hcases with hsmall | rfl | rfl | rfl | rfl | hlarge
  · have h32 : 2 ^ r ≤ 2 ^ (5 : ℕ) := by gcongr <;> omega
    have hn32 : n = 32 := by omega
    subst n
    have hweight := OMA.R_oeis_a003313_R1.weight_pow 5
    change binaryWeight 32 = 1 at hweight
    omega
  · exact settle 6 35 mask6 65 n c hc (by decide) (by omega) hn hw table6
      (fun l hl => List.all_eq_true.mp six_checked l hl)
  · apply settle 7 47 mask7 129 n c hc (by decide) (by omega) hn hw table7
    intro l hl
    have hcover := List.all_eq_true.mp seven_cover l hl
    rcases Bool.or_eq_true_iff.mp hcover with hcompact | hlisted
    · have hcap : prefixMax l * 2 ^ 3 < 47 := of_decide_eq_true hcompact
      simpa only [verify, if_pos hcap]
    · have hm : l ∈ sevenPrefixes := List.contains_iff_mem.mp hlisted
      dsimp only [sevenPrefixes] at hm
      rcases List.mem_append.mp hm with hm | hm
      · dsimp only [sevenLightPrefixes] at hm
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
        exact List.all_eq_true.mp (seven_checked i) l hi
      · dsimp only [sevenHeavyPrefixes] at hm
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
        exact seven_heavy_checked i
  · exact h8 n hn hupper hw c hc
  · exact h9 n hn hupper hw c hc
  · have hb := of_decide_eq_true (List.all_eq_true.mp global_bound n (List.mem_range.mpr (by omega)))
    exact hb.trans hlarge

end ShortChainCertificate

end OMA.R_oeis_a003313_R1_H2_R1_H1_R1

