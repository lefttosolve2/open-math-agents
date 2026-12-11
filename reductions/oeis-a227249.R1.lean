import OMAStatements.S_oeis_a227249

/-!
The sum through the kth composite equals the cumulative sum up to that
composite. The finite certificate scans the integers through 32768 and
merges the cumulative sums with the list of all relevant odd powers.
An even exponent produces a square. The remaining hypotheses separate
cubes from odd exponents at least five beyond the checked cutoff.
-/

namespace OMA.R_oeis_a227249_R1

open OMA.S_oeis_a227249

private abbrev Comp (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

private theorem comp_infinite : (Set.ofPred Comp).Infinite := by
  have h := Set.infinite_range_of_injective (f := fun n : ℕ => 2 * (n + 2)) (by
    intro a b h
    change 2 * (a + 2) = 2 * (b + 2) at h
    omega)
  apply h.mono
  rintro _ ⟨n, rfl⟩
  change Comp (2 * (n + 2))
  exact ⟨by omega, Nat.not_prime_mul (by decide) (by omega)⟩

private def cumulative (n : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter Comp, j

private theorem prefix_eq (k : ℕ) :
    S k = ∑ j ∈ (Finset.range (composite k)).filter Comp, j := by
  induction k with
  | zero =>
    have he : (Finset.range (composite 0)).filter Comp = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj hp
      have hlt := Finset.mem_range.mp hj
      change j < Nat.nth Comp 0 at hlt
      rw [Nat.nth_zero] at hlt
      exact hlt.not_ge (Nat.sInf_le hp)
    simp [S, he]
  | succ k ih =>
    have hi := Nat.filter_range_nth_eq_insert_of_infinite comp_infinite k
    change (Finset.range (composite (k + 1))).filter Comp =
      insert (composite k) ((Finset.range (composite k)).filter Comp) at hi
    unfold S
    rw [Finset.sum_range_succ, hi, Finset.sum_insert (by simp)]
    rw [← ih]
    exact Nat.add_comm _ _

private theorem total_eq (k : ℕ) : cumulative (composite k) = S (k + 1) := by
  have hp : Comp (composite k) := Nat.nth_mem_of_infinite comp_infinite k
  rw [cumulative, Finset.range_add_one, Finset.filter_insert, if_pos hp,
    Finset.sum_insert (by simp), ← prefix_eq, Nat.add_comm]
  exact (Finset.sum_range_succ _ _).symm

private def blocker : ℕ := 36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000

private theorem blocker_eq : blocker = Nat.factorial 181 := by decide +kernel

private theorem composite_iff_gcd {n : ℕ} (hl : 181 < n) (hu : n ≤ 32768) :
    n.gcd blocker ≠ 1 ↔ Comp n := by
  constructor
  · intro hg
    refine ⟨by omega, fun hp => hg ?_⟩
    rw [blocker_eq]
    exact hp.coprime_factorial_of_lt hl
  · intro hc hg
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hc.2
    have hm : n.minFac ≤ 181 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left (show 182 ≤ n.minFac by omega) 2
      omega
    have hd : n.minFac ∣ blocker := by
      rw [blocker_eq]
      exact Nat.dvd_factorial (Nat.minFac_pos _) hm
    have hgcd := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    rw [hg] at hgcd
    have hmin := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have he := Nat.dvd_one.mp hgcd
    omega

private def advance (n sum : ℕ) : ℕ :=
  if 181 < n ∧ n ≤ 32768 then
    if n.gcd blocker ≠ 1 then sum + n else sum
  else if Comp n then sum + n else sum

private theorem advance_eq (n sum : ℕ) : advance n sum = if Comp n then sum + n else sum := by
  unfold advance
  split
  · rename_i h
    by_cases hc : Comp n
    · simp only [if_pos hc, if_pos ((composite_iff_gcd h.1 h.2).mpr hc)]
    · have hg := mt (composite_iff_gcd h.1 h.2).mp hc
      simp only [if_neg hc, if_neg hg]
  · rfl

private theorem cumulative_succ (n : ℕ) : cumulative (n + 1) = advance (n + 1) (cumulative n) := by
  rw [advance_eq]
  simp only [cumulative, Finset.sum_filter]
  rw [Finset.sum_range_succ]
  by_cases h : Comp (n + 1)
  · simp only [if_pos h]
  · simp only [if_neg h, Nat.add_zero]

private theorem cumulative_mono : Monotone cumulative := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cumulative_succ]
  rw [advance_eq]
  split <;> omega

private def powers : List ℕ := (List.range 29).flatMap fun e =>
  if 3 ≤ e ∧ e % 2 = 1 then
    (List.range (2 ^ (29 / e + 1) - 2)).map fun b => (b + 2) ^ e
  else []

private theorem power_mem {a e n : ℕ} (ha : 2 ≤ a) (he : 3 ≤ e) (ho : Odd e)
    (h : a ^ e = n) (hn : n < 2 ^ 29) : n ∈ powers := by
  have he29 : e < 29 := by
    by_contra! hh
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (Nat.pow_le_pow_left ha e)
    omega
  have hb : a < 2 ^ (29 / e + 1) := by
    by_contra! hb
    have hmul : 29 ≤ (29 / e + 1) * e := by
      have hrem := Nat.mod_lt 29 (by omega : 0 < e)
      have hdiv := Nat.mod_add_div 29 e
      rw [Nat.add_mul, Nat.one_mul, mul_comm (29 / e) e]
      omega
    have hh := Nat.pow_le_pow_left hb e
    rw [← pow_mul] at hh
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) hmul).trans hh
    omega
  unfold powers
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_range.mpr he29, ?_⟩
  rw [if_pos ⟨he, Nat.odd_iff.mp ho⟩]
  refine List.mem_map.mpr ⟨a - 2, List.mem_range.mpr (by omega), ?_⟩
  rwa [show a - 2 + 2 = a by omega]

private def bag (lo hi : ℕ) : List ℕ :=
  (powers.filter fun p => decide (lo ≤ p ∧ p ≤ hi)).insertionSort (· ≤ ·)

private theorem bag_sorted (lo hi : ℕ) : (bag lo hi).Pairwise (· ≤ ·) := by
  exact List.pairwise_insertionSort (· ≤ ·) _

private theorem bag_mem {lo hi p : ℕ} (hp : p ∈ powers) (hl : lo ≤ p) (hh : p ≤ hi) :
    p ∈ bag lo hi := by
  unfold bag
  exact (List.perm_insertionSort (· ≤ ·) _).mem_iff.mpr
    (List.mem_filter.mpr ⟨hp, decide_eq_true ⟨hl, hh⟩⟩)

private def trim (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x < s then trim s xs else x :: xs

private theorem trim_mono {s : ℕ} {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) :
    (trim s xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    simp only [trim]
    split
    · exact ih h.tail
    · exact h

private theorem mem_trim {s p : ℕ} {xs : List ℕ} (hp : p ∈ xs) (hs : s ≤ p) : p ∈ trim s xs := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    simp only [trim]
    split
    · rename_i hx
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · exact ih hp'
    · exact hp

private theorem head_trim {s : ℕ} {xs : List ℕ} (hs : s ∈ xs) (ho : xs.Pairwise (· ≤ ·)) :
    (trim s xs).head? = some s := by
  induction xs with
  | nil => cases hs
  | cons x xs ih =>
    simp only [trim]
    split
    · rename_i hx
      rcases List.mem_cons.mp hs with rfl | hm
      · omega
      · exact ih hm ho.tail
    · rename_i hx
      rcases List.mem_cons.mp hs with rfl | hm
      · rfl
      · have hle := (List.pairwise_cons.mp ho).1 s hm
        have he : x = s := by omega
        simp [he]

private abbrev Exception (p : ℕ) : Prop := p = 3 ^ 3 ∨ p = 6 ^ 9

private def accept (s : ℕ) (xs : List ℕ) : Bool :=
  (xs.head? != some s) || decide (Exception s)

private def walk (n s : ℕ) : ℕ → List ℕ → Option ℕ
  | 0, _ => some s
  | k + 1, xs =>
    let t := advance (n + 1) s
    let ys := trim t xs
    if accept t ys then walk (n + 1) t k ys else none

private theorem walk_sound {n s k t : ℕ} {xs : List ℕ} (hs : cumulative n = s)
    (hord : xs.Pairwise (· ≤ ·)) (hw : walk n s k xs = some t) :
    cumulative (n + k) = t ∧ ∀ d, n < d → d ≤ n + k → cumulative d ∈ xs → Exception (cumulative d) := by
  induction k generalizing n s xs with
  | zero =>
    simp only [walk, Option.some.injEq] at hw
    exact ⟨by simpa using hs.trans hw, fun d hl hu _ => by omega⟩
  | succ k ih =>
    let value := advance (n + 1) s
    let rest := trim value xs
    have hv : cumulative (n + 1) = value := by rw [cumulative_succ, hs]
    change (if accept value rest then walk (n + 1) value k rest else none) = some t at hw
    split at hw
    · rename_i ha
      obtain ⟨he, htail⟩ := ih hv (trim_mono hord) hw
      refine ⟨by rwa [show n + (k + 1) = n + 1 + k by omega], ?_⟩
      intro d hlo hhi hmem
      by_cases hz : d = n + 1
      · subst d
        rw [hv] at hmem ⊢
        have hh := head_trim hmem hord
        simpa [accept, rest, hh, Exception] using ha
      · have hd : n + 1 ≤ d := by omega
        have hle : value ≤ cumulative d := hv ▸ cumulative_mono hd
        exact htail d (by omega) (by omega) (mem_trim hmem hle)
    · contradiction

private theorem checked_block {n s k t : ℕ} (hs : cumulative n = s)
    (hw : walk n s k (bag s t) = some t) :
    cumulative (n + k) = t ∧ ∀ d, n < d → d ≤ n + k → cumulative d ∈ powers →
      Exception (cumulative d) := by
  obtain ⟨he, hsafe⟩ := walk_sound hs (bag_sorted s t) hw
  refine ⟨he, fun d hl hu hp => hsafe d hl hu ?_⟩
  exact bag_mem hp (hs ▸ cumulative_mono (by omega : n ≤ d)) (he ▸ cumulative_mono hu)

private theorem total0 : cumulative 0 = 0 := by simp [cumulative]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block0 : cumulative 256 = 26814 ∧
    ∀ d, 0 < d → d ≤ 256 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 0) (k := 256) (total0) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block1 : cumulative 512 = 108779 ∧
    ∀ d, 256 < d → d ≤ 512 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 256) (k := 256) (block0.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block2 : cumulative 768 = 248343 ∧
    ∀ d, 512 < d → d ≤ 768 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 512) (k := 256) (block1.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block3 : cumulative 1024 = 444610 ∧
    ∀ d, 768 < d → d ≤ 1024 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 768) (k := 256) (block2.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block4 : cumulative 1280 = 699491 ∧
    ∀ d, 1024 < d → d ≤ 1280 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 1024) (k := 256) (block3.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block5 : cumulative 1536 = 1010810 ∧
    ∀ d, 1280 < d → d ≤ 1536 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 1280) (k := 256) (block4.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block6 : cumulative 1792 = 1377120 ∧
    ∀ d, 1536 < d → d ≤ 1792 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 1536) (k := 256) (block5.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block7 : cumulative 2048 = 1808999 ∧
    ∀ d, 1792 < d → d ≤ 2048 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 1792) (k := 256) (block6.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block8 : cumulative 2304 = 2294380 ∧
    ∀ d, 2048 < d → d ≤ 2304 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 2048) (k := 256) (block7.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block9 : cumulative 2560 = 2836973 ∧
    ∀ d, 2304 < d → d ≤ 2560 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 2304) (k := 256) (block8.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block10 : cumulative 2816 = 3433483 ∧
    ∀ d, 2560 < d → d ≤ 2816 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 2560) (k := 256) (block9.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block11 : cumulative 3072 = 4098995 ∧
    ∀ d, 2816 < d → d ≤ 3072 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 2816) (k := 256) (block10.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block12 : cumulative 3328 = 4825296 ∧
    ∀ d, 3072 < d → d ≤ 3328 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 3072) (k := 256) (block11.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block13 : cumulative 3584 = 5592462 ∧
    ∀ d, 3328 < d → d ≤ 3584 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 3328) (k := 256) (block12.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block14 : cumulative 3840 = 6431556 ∧
    ∀ d, 3584 < d → d ≤ 3840 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 3584) (k := 256) (block13.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block15 : cumulative 4096 = 7320564 ∧
    ∀ d, 3840 < d → d ≤ 4096 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 3840) (k := 256) (block14.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block16 : cumulative 4352 = 8275322 ∧
    ∀ d, 4096 < d → d ≤ 4352 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 4096) (k := 256) (block15.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block17 : cumulative 4608 = 9292303 ∧
    ∀ d, 4352 < d → d ≤ 4608 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 4352) (k := 256) (block16.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block18 : cumulative 4864 = 10372451 ∧
    ∀ d, 4608 < d → d ≤ 4864 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 4608) (k := 256) (block17.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block19 : cumulative 5120 = 11480623 ∧
    ∀ d, 4864 < d → d ≤ 5120 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 4864) (k := 256) (block18.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block20 : cumulative 5376 = 12703542 ∧
    ∀ d, 5120 < d → d ≤ 5376 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 5120) (k := 256) (block19.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block21 : cumulative 5632 = 13942701 ∧
    ∀ d, 5376 < d → d ≤ 5632 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 5376) (k := 256) (block20.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block22 : cumulative 5888 = 15209991 ∧
    ∀ d, 5632 < d → d ≤ 5888 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 5632) (k := 256) (block21.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block23 : cumulative 6144 = 16593337 ∧
    ∀ d, 5888 < d → d ≤ 6144 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 5888) (k := 256) (block22.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block24 : cumulative 6400 = 17991724 ∧
    ∀ d, 6144 < d → d ≤ 6400 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 6144) (k := 256) (block23.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block25 : cumulative 6656 = 19512681 ∧
    ∀ d, 6400 < d → d ≤ 6656 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 6400) (k := 256) (block24.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block26 : cumulative 6912 = 21032475 ∧
    ∀ d, 6656 < d → d ≤ 6912 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 6656) (k := 256) (block25.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block27 : cumulative 7168 = 22644978 ∧
    ∀ d, 6912 < d → d ≤ 7168 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 6912) (k := 256) (block26.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block28 : cumulative 7424 = 24330795 ∧
    ∀ d, 7168 < d → d ≤ 7424 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 7168) (k := 256) (block27.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block29 : cumulative 7680 = 26022615 ∧
    ∀ d, 7424 < d → d ≤ 7680 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 7424) (k := 256) (block28.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block30 : cumulative 7936 = 27795242 ∧
    ∀ d, 7680 < d → d ≤ 7936 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 7680) (k := 256) (block29.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block31 : cumulative 8192 = 29649886 ∧
    ∀ d, 7936 < d → d ≤ 8192 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 7936) (k := 256) (block30.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block32 : cumulative 8448 = 31538581 ∧
    ∀ d, 8192 < d → d ≤ 8448 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 8192) (k := 256) (block31.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block33 : cumulative 8704 = 33502096 ∧
    ∀ d, 8448 < d → d ≤ 8704 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 8448) (k := 256) (block32.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block34 : cumulative 8960 = 35507391 ∧
    ∀ d, 8704 < d → d ≤ 8960 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 8704) (k := 256) (block33.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block35 : cumulative 9216 = 37570504 ∧
    ∀ d, 8960 < d → d ≤ 9216 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 8960) (k := 256) (block34.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block36 : cumulative 9472 = 39672731 ∧
    ∀ d, 9216 < d → d ≤ 9472 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 9216) (k := 256) (block35.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block37 : cumulative 9728 = 41880879 ∧
    ∀ d, 9472 < d → d ≤ 9728 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 9472) (k := 256) (block36.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block38 : cumulative 9984 = 44108723 ∧
    ∀ d, 9728 < d → d ≤ 9984 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 9728) (k := 256) (block37.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block39 : cumulative 10240 = 46444618 ∧
    ∀ d, 9984 < d → d ≤ 10240 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 9984) (k := 256) (block38.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block40 : cumulative 10496 = 48798669 ∧
    ∀ d, 10240 < d → d ≤ 10496 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 10240) (k := 256) (block39.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block41 : cumulative 10752 = 51231578 ∧
    ∀ d, 10496 < d → d ≤ 10752 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 10496) (k := 256) (block40.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block42 : cumulative 11008 = 53733946 ∧
    ∀ d, 10752 < d → d ≤ 11008 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 10752) (k := 256) (block41.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block43 : cumulative 11264 = 56295166 ∧
    ∀ d, 11008 < d → d ≤ 11264 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 11008) (k := 256) (block42.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block44 : cumulative 11520 = 58903901 ∧
    ∀ d, 11264 < d → d ≤ 11520 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 11264) (k := 256) (block43.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block45 : cumulative 11776 = 61653049 ∧
    ∀ d, 11520 < d → d ≤ 11776 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 11520) (k := 256) (block44.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block46 : cumulative 12032 = 64332074 ∧
    ∀ d, 11776 < d → d ≤ 12032 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 11776) (k := 256) (block45.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block47 : cumulative 12288 = 67092517 ∧
    ∀ d, 12032 < d → d ≤ 12288 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 12032) (k := 256) (block46.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block48 : cumulative 12544 = 69910702 ∧
    ∀ d, 12288 < d → d ≤ 12544 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 12288) (k := 256) (block47.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block49 : cumulative 12800 = 72800196 ∧
    ∀ d, 12544 < d → d ≤ 12800 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 12544) (k := 256) (block48.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block50 : cumulative 13056 = 75734721 ∧
    ∀ d, 12800 < d → d ≤ 13056 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 12800) (k := 256) (block49.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block51 : cumulative 13312 = 78780322 ∧
    ∀ d, 13056 < d → d ≤ 13312 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 13056) (k := 256) (block50.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block52 : cumulative 13568 = 81885213 ∧
    ∀ d, 13312 < d → d ≤ 13568 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 13312) (k := 256) (block51.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block53 : cumulative 13824 = 85008015 ∧
    ∀ d, 13568 < d → d ≤ 13824 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 13568) (k := 256) (block52.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block54 : cumulative 14080 = 88217387 ∧
    ∀ d, 13824 < d → d ≤ 14080 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 13824) (k := 256) (block53.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block55 : cumulative 14336 = 91542235 ∧
    ∀ d, 14080 < d → d ≤ 14336 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 14080) (k := 256) (block54.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block56 : cumulative 14592 = 94840053 ∧
    ∀ d, 14336 < d → d ≤ 14592 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 14336) (k := 256) (block55.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block57 : cumulative 14848 = 98166745 ∧
    ∀ d, 14592 < d → d ≤ 14848 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 14592) (k := 256) (block56.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block58 : cumulative 15104 = 101626390 ∧
    ∀ d, 14848 < d → d ≤ 15104 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 14848) (k := 256) (block57.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block59 : cumulative 15360 = 105068774 ∧
    ∀ d, 15104 < d → d ≤ 15360 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 15104) (k := 256) (block58.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block60 : cumulative 15616 = 108631350 ∧
    ∀ d, 15360 < d → d ≤ 15616 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 15360) (k := 256) (block59.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block61 : cumulative 15872 = 112221550 ∧
    ∀ d, 15616 < d → d ≤ 15872 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 15616) (k := 256) (block60.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block62 : cumulative 16128 = 115853703 ∧
    ∀ d, 15872 < d → d ≤ 16128 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 15872) (k := 256) (block61.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block63 : cumulative 16384 = 119641278 ∧
    ∀ d, 16128 < d → d ≤ 16384 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 16128) (k := 256) (block62.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block64 : cumulative 16640 = 123472138 ∧
    ∀ d, 16384 < d → d ≤ 16640 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 16384) (k := 256) (block63.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block65 : cumulative 16896 = 127362612 ∧
    ∀ d, 16640 < d → d ≤ 16896 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 16640) (k := 256) (block64.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block66 : cumulative 17152 = 131261503 ∧
    ∀ d, 16896 < d → d ≤ 17152 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 16896) (k := 256) (block65.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block67 : cumulative 17408 = 135218514 ∧
    ∀ d, 17152 < d → d ≤ 17408 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 17152) (k := 256) (block66.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block68 : cumulative 17664 = 139234533 ∧
    ∀ d, 17408 < d → d ≤ 17664 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 17408) (k := 256) (block67.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block69 : cumulative 17920 = 143362355 ∧
    ∀ d, 17664 < d → d ≤ 17920 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 17664) (k := 256) (block68.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block70 : cumulative 18176 = 147459570 ∧
    ∀ d, 17920 < d → d ≤ 18176 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 17920) (k := 256) (block69.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block71 : cumulative 18432 = 151633222 ∧
    ∀ d, 18176 < d → d ≤ 18432 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 18176) (k := 256) (block70.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block72 : cumulative 18688 = 155958327 ∧
    ∀ d, 18432 < d → d ≤ 18688 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 18432) (k := 256) (block71.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block73 : cumulative 18944 = 160380468 ∧
    ∀ d, 18688 < d → d ≤ 18944 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 18688) (k := 256) (block72.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block74 : cumulative 19200 = 164843554 ∧
    ∀ d, 18944 < d → d ≤ 19200 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 18944) (k := 256) (block73.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block75 : cumulative 19456 = 169230981 ∧
    ∀ d, 19200 < d → d ≤ 19456 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 19200) (k := 256) (block74.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block76 : cumulative 19712 = 173735895 ∧
    ∀ d, 19456 < d → d ≤ 19712 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 19456) (k := 256) (block75.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block77 : cumulative 19968 = 178299237 ∧
    ∀ d, 19712 < d → d ≤ 19968 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 19712) (k := 256) (block76.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block78 : cumulative 20224 = 182861360 ∧
    ∀ d, 19968 < d → d ≤ 20224 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 19968) (k := 256) (block77.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block79 : cumulative 20480 = 187542394 ∧
    ∀ d, 20224 < d → d ≤ 20480 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 20224) (k := 256) (block78.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block80 : cumulative 20736 = 192364790 ∧
    ∀ d, 20480 < d → d ≤ 20736 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 20480) (k := 256) (block79.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block81 : cumulative 20992 = 197163736 ∧
    ∀ d, 20736 < d → d ≤ 20992 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 20736) (k := 256) (block80.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block82 : cumulative 21248 = 201979288 ∧
    ∀ d, 20992 < d → d ≤ 21248 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 20992) (k := 256) (block81.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block83 : cumulative 21504 = 206916875 ∧
    ∀ d, 21248 < d → d ≤ 21504 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 21248) (k := 256) (block82.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block84 : cumulative 21760 = 211849225 ∧
    ∀ d, 21504 < d → d ≤ 21760 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 21504) (k := 256) (block83.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block85 : cumulative 22016 = 216905554 ∧
    ∀ d, 21760 < d → d ≤ 22016 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 21760) (k := 256) (block84.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block86 : cumulative 22272 = 221977115 ∧
    ∀ d, 22016 < d → d ≤ 22272 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 22016) (k := 256) (block85.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block87 : cumulative 22528 = 227174405 ∧
    ∀ d, 22272 < d → d ≤ 22528 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 22272) (k := 256) (block86.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block88 : cumulative 22784 = 232317302 ∧
    ∀ d, 22528 < d → d ≤ 22784 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 22528) (k := 256) (block87.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block89 : cumulative 23040 = 237609713 ∧
    ∀ d, 22784 < d → d ≤ 23040 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 22784) (k := 256) (block88.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block90 : cumulative 23296 = 242938739 ∧
    ∀ d, 23040 < d → d ≤ 23296 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 23040) (k := 256) (block89.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block91 : cumulative 23552 = 248443598 ∧
    ∀ d, 23296 < d → d ≤ 23552 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 23296) (k := 256) (block90.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block92 : cumulative 23808 = 253819411 ∧
    ∀ d, 23552 < d → d ≤ 23808 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 23552) (k := 256) (block91.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block93 : cumulative 24064 = 259253098 ∧
    ∀ d, 23808 < d → d ≤ 24064 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 23808) (k := 256) (block92.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block94 : cumulative 24320 = 264842269 ∧
    ∀ d, 24064 < d → d ≤ 24320 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 24064) (k := 256) (block93.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block95 : cumulative 24576 = 270514327 ∧
    ∀ d, 24320 < d → d ≤ 24576 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 24320) (k := 256) (block94.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block96 : cumulative 24832 = 276344419 ∧
    ∀ d, 24576 < d → d ≤ 24832 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 24576) (k := 256) (block95.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block97 : cumulative 25088 = 282135367 ∧
    ∀ d, 24832 < d → d ≤ 25088 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 24832) (k := 256) (block96.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block98 : cumulative 25344 = 287935131 ∧
    ∀ d, 25088 < d → d ≤ 25344 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 25088) (k := 256) (block97.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block99 : cumulative 25600 = 293870322 ∧
    ∀ d, 25344 < d → d ≤ 25600 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 25344) (k := 256) (block98.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block100 : cumulative 25856 = 299762417 ∧
    ∀ d, 25600 < d → d ≤ 25856 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 25600) (k := 256) (block99.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block101 : cumulative 26112 = 305764878 ∧
    ∀ d, 25856 < d → d ≤ 26112 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 25856) (k := 256) (block100.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block102 : cumulative 26368 = 311800292 ∧
    ∀ d, 26112 < d → d ≤ 26368 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 26112) (k := 256) (block101.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block103 : cumulative 26624 = 318000926 ∧
    ∀ d, 26368 < d → d ≤ 26624 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 26368) (k := 256) (block102.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block104 : cumulative 26880 = 324047266 ∧
    ∀ d, 26624 < d → d ≤ 26880 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 26624) (k := 256) (block103.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block105 : cumulative 27136 = 330232279 ∧
    ∀ d, 26880 < d → d ≤ 27136 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 26880) (k := 256) (block104.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block106 : cumulative 27392 = 336721273 ∧
    ∀ d, 27136 < d → d ≤ 27392 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 27136) (k := 256) (block105.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block107 : cumulative 27648 = 343133794 ∧
    ∀ d, 27392 < d → d ≤ 27648 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 27392) (k := 256) (block106.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block108 : cumulative 27904 = 349439103 ∧
    ∀ d, 27648 < d → d ≤ 27904 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 27648) (k := 256) (block107.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block109 : cumulative 28160 = 355914782 ∧
    ∀ d, 27904 < d → d ≤ 28160 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 27904) (k := 256) (block108.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block110 : cumulative 28416 = 362534188 ∧
    ∀ d, 28160 < d → d ≤ 28416 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 28160) (k := 256) (block109.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block111 : cumulative 28672 = 368927576 ∧
    ∀ d, 28416 < d → d ≤ 28672 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 28416) (k := 256) (block110.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block112 : cumulative 28928 = 375580387 ∧
    ∀ d, 28672 < d → d ≤ 28928 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 28672) (k := 256) (block111.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block113 : cumulative 29184 = 382350260 ∧
    ∀ d, 28928 < d → d ≤ 29184 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 28928) (k := 256) (block112.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block114 : cumulative 29440 = 389062671 ∧
    ∀ d, 29184 < d → d ≤ 29440 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 29184) (k := 256) (block113.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block115 : cumulative 29696 = 395981583 ∧
    ∀ d, 29440 < d → d ≤ 29696 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 29440) (k := 256) (block114.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block116 : cumulative 29952 = 402990194 ∧
    ∀ d, 29696 < d → d ≤ 29952 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 29696) (k := 256) (block115.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block117 : cumulative 30208 = 409938413 ∧
    ∀ d, 29952 < d → d ≤ 30208 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 29952) (k := 256) (block116.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block118 : cumulative 30464 = 417067730 ∧
    ∀ d, 30208 < d → d ≤ 30464 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 30208) (k := 256) (block117.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block119 : cumulative 30720 = 424103982 ∧
    ∀ d, 30464 < d → d ≤ 30720 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 30464) (k := 256) (block118.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block120 : cumulative 30976 = 431260742 ∧
    ∀ d, 30720 < d → d ≤ 30976 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 30720) (k := 256) (block119.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block121 : cumulative 31232 = 438383407 ∧
    ∀ d, 30976 < d → d ≤ 31232 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 30976) (k := 256) (block120.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block122 : cumulative 31488 = 445690960 ∧
    ∀ d, 31232 < d → d ≤ 31488 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 31232) (k := 256) (block121.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block123 : cumulative 31744 = 452962728 ∧
    ∀ d, 31488 < d → d ≤ 31744 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 31488) (k := 256) (block122.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block124 : cumulative 32000 = 460548414 ∧
    ∀ d, 31744 < d → d ≤ 32000 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 31744) (k := 256) (block123.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block125 : cumulative 32256 = 467906043 ∧
    ∀ d, 32000 < d → d ≤ 32256 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 32000) (k := 256) (block124.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block126 : cumulative 32512 = 475224959 ∧
    ∀ d, 32256 < d → d ≤ 32512 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 32256) (k := 256) (block125.1) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem block127 : cumulative 32768 = 482830532 ∧
    ∀ d, 32512 < d → d ≤ 32768 → cumulative d ∈ powers → Exception (cumulative d) :=
  checked_block (n := 32512) (k := 256) (block126.1) (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem finite_range {n : ℕ} (hl : 0 < n) (hh : n ≤ 32768) (h : cumulative n ∈ powers) :
    Exception (cumulative n) := by
  let j := (n - 1) / 256
  have hindex : j < 128 := by dsimp [j]; omega
  have hlo : 256 * j < n := by dsimp [j]; omega
  have hhi : n ≤ 256 * j + 256 := by dsimp [j]; omega
  clear_value j
  interval_cases j
  · exact block0.2 n hlo hhi h
  · exact block1.2 n hlo hhi h
  · exact block2.2 n hlo hhi h
  · exact block3.2 n hlo hhi h
  · exact block4.2 n hlo hhi h
  · exact block5.2 n hlo hhi h
  · exact block6.2 n hlo hhi h
  · exact block7.2 n hlo hhi h
  · exact block8.2 n hlo hhi h
  · exact block9.2 n hlo hhi h
  · exact block10.2 n hlo hhi h
  · exact block11.2 n hlo hhi h
  · exact block12.2 n hlo hhi h
  · exact block13.2 n hlo hhi h
  · exact block14.2 n hlo hhi h
  · exact block15.2 n hlo hhi h
  · exact block16.2 n hlo hhi h
  · exact block17.2 n hlo hhi h
  · exact block18.2 n hlo hhi h
  · exact block19.2 n hlo hhi h
  · exact block20.2 n hlo hhi h
  · exact block21.2 n hlo hhi h
  · exact block22.2 n hlo hhi h
  · exact block23.2 n hlo hhi h
  · exact block24.2 n hlo hhi h
  · exact block25.2 n hlo hhi h
  · exact block26.2 n hlo hhi h
  · exact block27.2 n hlo hhi h
  · exact block28.2 n hlo hhi h
  · exact block29.2 n hlo hhi h
  · exact block30.2 n hlo hhi h
  · exact block31.2 n hlo hhi h
  · exact block32.2 n hlo hhi h
  · exact block33.2 n hlo hhi h
  · exact block34.2 n hlo hhi h
  · exact block35.2 n hlo hhi h
  · exact block36.2 n hlo hhi h
  · exact block37.2 n hlo hhi h
  · exact block38.2 n hlo hhi h
  · exact block39.2 n hlo hhi h
  · exact block40.2 n hlo hhi h
  · exact block41.2 n hlo hhi h
  · exact block42.2 n hlo hhi h
  · exact block43.2 n hlo hhi h
  · exact block44.2 n hlo hhi h
  · exact block45.2 n hlo hhi h
  · exact block46.2 n hlo hhi h
  · exact block47.2 n hlo hhi h
  · exact block48.2 n hlo hhi h
  · exact block49.2 n hlo hhi h
  · exact block50.2 n hlo hhi h
  · exact block51.2 n hlo hhi h
  · exact block52.2 n hlo hhi h
  · exact block53.2 n hlo hhi h
  · exact block54.2 n hlo hhi h
  · exact block55.2 n hlo hhi h
  · exact block56.2 n hlo hhi h
  · exact block57.2 n hlo hhi h
  · exact block58.2 n hlo hhi h
  · exact block59.2 n hlo hhi h
  · exact block60.2 n hlo hhi h
  · exact block61.2 n hlo hhi h
  · exact block62.2 n hlo hhi h
  · exact block63.2 n hlo hhi h
  · exact block64.2 n hlo hhi h
  · exact block65.2 n hlo hhi h
  · exact block66.2 n hlo hhi h
  · exact block67.2 n hlo hhi h
  · exact block68.2 n hlo hhi h
  · exact block69.2 n hlo hhi h
  · exact block70.2 n hlo hhi h
  · exact block71.2 n hlo hhi h
  · exact block72.2 n hlo hhi h
  · exact block73.2 n hlo hhi h
  · exact block74.2 n hlo hhi h
  · exact block75.2 n hlo hhi h
  · exact block76.2 n hlo hhi h
  · exact block77.2 n hlo hhi h
  · exact block78.2 n hlo hhi h
  · exact block79.2 n hlo hhi h
  · exact block80.2 n hlo hhi h
  · exact block81.2 n hlo hhi h
  · exact block82.2 n hlo hhi h
  · exact block83.2 n hlo hhi h
  · exact block84.2 n hlo hhi h
  · exact block85.2 n hlo hhi h
  · exact block86.2 n hlo hhi h
  · exact block87.2 n hlo hhi h
  · exact block88.2 n hlo hhi h
  · exact block89.2 n hlo hhi h
  · exact block90.2 n hlo hhi h
  · exact block91.2 n hlo hhi h
  · exact block92.2 n hlo hhi h
  · exact block93.2 n hlo hhi h
  · exact block94.2 n hlo hhi h
  · exact block95.2 n hlo hhi h
  · exact block96.2 n hlo hhi h
  · exact block97.2 n hlo hhi h
  · exact block98.2 n hlo hhi h
  · exact block99.2 n hlo hhi h
  · exact block100.2 n hlo hhi h
  · exact block101.2 n hlo hhi h
  · exact block102.2 n hlo hhi h
  · exact block103.2 n hlo hhi h
  · exact block104.2 n hlo hhi h
  · exact block105.2 n hlo hhi h
  · exact block106.2 n hlo hhi h
  · exact block107.2 n hlo hhi h
  · exact block108.2 n hlo hhi h
  · exact block109.2 n hlo hhi h
  · exact block110.2 n hlo hhi h
  · exact block111.2 n hlo hhi h
  · exact block112.2 n hlo hhi h
  · exact block113.2 n hlo hhi h
  · exact block114.2 n hlo hhi h
  · exact block115.2 n hlo hhi h
  · exact block116.2 n hlo hhi h
  · exact block117.2 n hlo hhi h
  · exact block118.2 n hlo hhi h
  · exact block119.2 n hlo hhi h
  · exact block120.2 n hlo hhi h
  · exact block121.2 n hlo hhi h
  · exact block122.2 n hlo hhi h
  · exact block123.2 n hlo hhi h
  · exact block124.2 n hlo hhi h
  · exact block125.2 n hlo hhi h
  · exact block126.2 n hlo hhi h
  · exact block127.2 n hlo hhi h

/-- Beyond the checked composite cutoff, exclude new nonsquare cubes. -/
def H1 : Prop := ∀ k a : ℕ, 1 ≤ k → 32768 < composite (k - 1) → 2 ≤ a →
  a ^ 3 = S k → ¬ IsSquare (S k) → Exception (S k)

/-- Beyond the cutoff, exclude new powers with an odd exponent of at least five. -/
def H2 : Prop := ∀ k a e : ℕ, 1 ≤ k → 32768 < composite (k - 1) → 2 ≤ a →
  5 ≤ e → Odd e → a ^ e = S k → ¬ IsSquare (S k) → Exception (S k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227249.main := by
  intro h₁ h₂ k hk ⟨a, e, he, hp⟩ hsq
  have ho : Odd e := by
    rcases Nat.even_or_odd e with ⟨r, hr⟩ | ho
    · exfalso
      apply hsq
      refine ⟨a ^ r, ?_⟩
      rw [← hp, hr, pow_add]
    · exact ho
  have hbase : 2 ≤ a := by
    by_contra! ha
    interval_cases a
    · exact hsq ⟨0, by simpa [zero_pow (show e ≠ 0 by omega)] using hp.symm⟩
    · exact hsq ⟨1, by simpa using hp.symm⟩
  have he3 : 3 ≤ e := by have := Nat.odd_iff.mp ho; omega
  have hsum : cumulative (composite (k - 1)) = S k := by
    rw [total_eq, show k - 1 + 1 = k by omega]
  by_cases hb : composite (k - 1) ≤ 32768
  · have hlo : 0 < composite (k - 1) := by
      have hc : Comp (composite (k - 1)) := Nat.nth_mem_of_infinite comp_infinite (k - 1)
      exact Nat.zero_lt_of_lt hc.1
    have hu := cumulative_mono hb
    rw [hsum, block127.1] at hu
    exact hsum ▸ finite_range hlo hb (hsum.symm ▸ power_mem hbase he3 ho hp (by omega))
  by_cases h3 : e = 3
  · subst e
    exact h₁ k a hk (by omega) hbase hp hsq
  · have he5 : 5 ≤ e := by have := Nat.odd_iff.mp ho; omega
    exact h₂ k a e hk (by omega) hbase he5 ho hp hsq

end OMA.R_oeis_a227249_R1
