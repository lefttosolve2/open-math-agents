import OMAReductions.R_oeis_a349998_R1


namespace SquareRecords

def hasSmallFactor (n : ℕ) : Bool :=
  n % 2 = 0 || n % 3 = 0 || n % 5 = 0 || n % 7 = 0 ||
    n % 11 = 0 || n % 13 = 0

/-- As `scanFactors`, but candidates having an evident factor at most 13 consume
no certificate bits.  Every other candidate consumes one ten-bit digit. -/
def compactScanFactors (first product : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => some 0
  | w+1, code =>
    let n := first+w
    if hasSmallFactor n then compactScanFactors first product w code
    else do
      let count ← compactScanFactors first product w (code/1024)
      let d := code%1024
      if d=0 then
        if product%n=0 then some (count+1) else none
      else if 2≤d ∧ d<n ∧ n%d=0 then some count else none

def smallFactorial : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*smallFactorial n

def CompactRowOK (j value : ℕ) : Prop :=
  ∃ product code : ℕ,
    Nat.gcd product (smallFactorial j) = 1 ∧
    compactScanFactors (j^2) product (2*j+1) code = some value



theorem prime_iff_coprime {n b : ℕ} (h : 2 ≤ n) (hlo : b < n)
    (hhi : n < (b+1)^2) : n.Prime ↔ n.Coprime b.factorial := by
  refine ⟨fun hp => hp.coprime_factorial_of_lt hlo, ?_⟩
  intro hc
  have hmf := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
  by_contra hp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hsq := Nat.pow_le_pow_left (by omega : b+1 ≤ n.minFac) 2
  omega

theorem not_prime_of_hasSmallFactor {n : ℕ} (hn : 13 < n)
    (h : hasSmallFactor n = true) : ¬ n.Prime := by
  intro hp
  by_cases h2 : n % 2 = 0
  · have heq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h2)
    omega
  by_cases h3 : n % 3 = 0
  · have heq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3)
    omega
  by_cases h5 : n % 5 = 0
  · have heq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h5)
    omega
  by_cases h7 : n % 7 = 0
  · have heq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h7)
    omega
  by_cases h11 : n % 11 = 0
  · have heq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h11)
    omega
  by_cases h13 : n % 13 = 0
  · have heq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h13)
    omega
  simp [hasSmallFactor, h2, h3, h5, h7, h11, h13] at h

theorem compactScanFactors_sound (a P : ℕ) (w code count : ℕ) (ha : 14 ≤ a)
    (hit : ∀ n, a ≤ n → n < a+w → n ∣ P → n.Prime)
    (pass : compactScanFactors a P w code = some count) :
    ((Finset.Ico a (a+w)).filter Nat.Prime).card = count := by
  induction w generalizing code count with
  | zero => simpa [compactScanFactors] using pass
  | succ w ih =>
    let n := a+w
    have hset := Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right a w)
    by_cases small : hasSmallFactor n = true
    · have prev : compactScanFactors a P w code = some count := by
        simpa [compactScanFactors, n, small] using pass
      have lower := ih code count (fun m hm hlt => hit m hm (by omega)) prev
      have bad : ¬ n.Prime := not_prime_of_hasSmallFactor (by dsimp [n]; omega) small
      rw [Nat.add_succ, hset, Finset.filter_insert, if_neg bad, lower]
    · have fixcount := ih (code/1024)
      cases prev : compactScanFactors a P w (code/1024) with
      | none => simp [compactScanFactors, n, small, prev] at pass
      | some c =>
        have lower := fixcount c (fun m hm hlt => hit m hm (by omega)) prev
        rw [Nat.add_succ, hset]
        by_cases zero : code%1024=0
        · by_cases divides : P%n=0
          · have hp := hit n (by dsimp [n]; omega) (by dsimp [n]; omega)
                (Nat.dvd_of_mod_eq_zero divides)
            simp [compactScanFactors, n, small, prev, zero, divides] at pass
            have fresh : n ∉ (Finset.Ico a n).filter Nat.Prime := by simp [n]
            rw [Finset.filter_insert, if_pos hp, Finset.card_insert_of_notMem fresh, lower]
            exact pass
          · simp [compactScanFactors, n, small, prev, zero, divides] at pass
        · by_cases proper : 2≤code%1024 ∧ code%1024<n ∧ n%(code%1024)=0
          · have bad : ¬ n.Prime := by
              intro hp
              have eq := hp.eq_one_or_self_of_dvd _
                (Nat.dvd_of_mod_eq_zero proper.2.2)
              omega
            simp [compactScanFactors, n, small, prev, zero, proper] at pass
            rw [Finset.filter_insert, if_neg bad, lower]
            exact pass
          · simp [compactScanFactors, n, small, prev, zero, proper] at pass

open OMA.S_oeis_a349998

theorem smallFactorial_eq (j : ℕ) : smallFactorial j = j.factorial := by
  induction j with
  | zero => rfl
  | succ j ih => simp [smallFactorial, Nat.factorial_succ, ih]

theorem CompactRowOK.correct {j value : ℕ} (hj : 5 ≤ j)
    (ok : CompactRowOK j value) : cnt j = value := by
  obtain ⟨P, code, gcd, pass⟩ := ok
  have cop : P.Coprime j.factorial := by
    rw [Nat.coprime_iff_gcd_eq_one]
    simpa only [smallFactorial_eq] using gcd
  have hw : j^2 + (2*j+1) = (j+1)^2 := by ring
  have sound := compactScanFactors_sound (j^2) P (2*j+1) code value
    (by nlinarith) (by
      intro n lo hi divides
      rw [hw] at hi
      exact (prime_iff_coprime (by nlinarith) (by nlinarith) hi).mpr
        (cop.coprime_dvd_left divides)) pass
  rw [hw] at sound
  convert sound using 1
  unfold cnt
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  have top : ¬((j+1)^2).Prime := Nat.Prime.not_prime_pow (by decide)
  constructor
  · rintro ⟨⟨h1,h2⟩, hp⟩
    exact ⟨⟨h1,lt_of_le_of_ne h2 (by rintro rfl; exact top hp)⟩,hp⟩
  · rintro ⟨⟨h1,h2⟩, hp⟩
    exact ⟨⟨h1,h2.le⟩,hp⟩



def RowList (first : Nat) : List Nat → Prop
  | [] => True
  | n::ns => CompactRowOK first n ∧ RowList (first+1) ns

theorem RowList.lookup {first : Nat} {xs : List Nat} (h : RowList first xs)
    (i : Nat) (hi : i < xs.length) : CompactRowOK (first+i) (xs.getD i 0) := by
  induction xs generalizing first i with
  | nil => simp at hi
  | cons v vs ih =>
    change CompactRowOK first v ∧ RowList (first+1) vs at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have tail :=  ih h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail



namespace CompactData
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row5 : CompactRowOK 5 2 := ⟨
  0x383, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row6 : CompactRowOK 6 4 := ⟨
  0x2ec801, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row7 : CompactRowOK 7 3 := ⟨
  0x2e91b, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row8 : CompactRowOK 8 4 := ⟨
  0x1a29a93, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row9 : CompactRowOK 9 3 := ⟨
  0xaeefb, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row10 : CompactRowOK 10 5 := ⟨
  0x33132bfbd, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row11 : CompactRowOK 11 4 := ⟨
  0x12e243d7, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row12 : CompactRowOK 12 5 := ⟨
  0x1663383643, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row13 : CompactRowOK 13 5 := ⟨
  0x301b66295d, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row14 : CompactRowOK 14 4 := ⟨
  0x6df2a607, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row15 : CompactRowOK 15 6 := ⟨
  0x9f4280a48943, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row16 : CompactRowOK 16 7 := ⟨
  0x1819aff769b948b, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row17 : CompactRowOK 17 5 := ⟨
  0x28643a5041d, 0x11000000000000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row18 : CompactRowOK 18 6 := ⟨
  0x614fa0b7207b3, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row19 : CompactRowOK 19 6 := ⟨
  0xae6f504bda567, 0x4c00000000000004400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row20 : CompactRowOK 20 7 := ⟨
  0x20e4ce7eee0a5edf, 0x4c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row21 : CompactRowOK 21 7 := ⟨
  0x3c3b299a83e166e5, 0x0, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row22 : CompactRowOK 22 7 := ⟨
  0x7385117dabf89767, 0x11000000000000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row23 : CompactRowOK 23 6 := ⟨
  0x6b1dd94152d113, 0x5c00000130000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row24 : CompactRowOK 24 9 := ⟨
  0x87fe19aa6edbb211d8195, 0x4c00000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row25 : CompactRowOK 25 8 := ⟨
  0x6d2375fddb704585fa9, 0x440000000000000000005c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row26 : CompactRowOK 26 7 := ⟨
  0x47ff4473885d242dd, 0x11000130001700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row27 : CompactRowOK 27 8 := ⟨
  0x15eb0bb791bddaf83d8f, 0x440000000000000000000013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row28 : CompactRowOK 28 9 := ⟨
  0x844d6b079bc09962ff2477, 0x110000004c000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row29 : CompactRowOK 29 8 := ⟨
  0x4571a1d3b80a35f078c1, 0x74170000000000000000000004c1d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row30 : CompactRowOK 30 8 := ⟨
  0x76de8318a84862ec25d5, 0x440000000000000001700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row31 : CompactRowOK 31 10 := ⟨
  0xbf56c9b77c59bb06cfe7aea53, 0x7c00000000001700000044130000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row32 : CompactRowOK 32 9 := ⟨
  0x52a8a5ecaa7e28accf79c7b, 0x440000000000000001d05c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row33 : CompactRowOK 33 10 := ⟨
  0x25f568b47f13f229e8f984634d, 0x13000000441f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row34 : CompactRowOK 34 9 := ⟨
  0xff5105f8a6c31a284fc6b05, 0x13000000000007400000110000005c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row35 : CompactRowOK 35 10 := ⟨
  0x81868b16245469f354d3b52477, 0x11074000001f04c000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row36 : CompactRowOK 36 9 := ⟨
  0x27f1756cd1e058a92cbad577, 0x1f0441305c0007400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row37 : CompactRowOK 37 9 := ⟨
  0x48438ee589a99f1fd4320f51, 0x250000004c0005c00044000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row38 : CompactRowOK 38 12 := ⟨
  0x51009c83bebeb2380d4c68a09c85d221, 0x1f0000000000000000000004c0004425, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row39 : CompactRowOK 39 11 := ⟨
  0x198960c998002149cb3eede2f33c99, 0x1d05c000000000000000130000009400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row40 : CompactRowOK 40 12 := ⟨
  0x10d328ba209d9911aa2cbd0c21ff64cc3, 0x170001f044000000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row41 : CompactRowOK 41 11 := ⟨
  0x4d6e84c62b4cfdb8ddb9caa4afcf45, 0xa4130000000000074110000000025000000440000029, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row42 : CompactRowOK 42 9 := ⟨
  0x2921fe50c8b4efa800b37f59d, 0x74000000000000000170440007c0004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row43 : CompactRowOK 43 12 := ⟨
  0x62bbf606e4feefd6457e7037f99b4cceb, 0x2b0440000000000000000007c0000017000130442900000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row44 : CompactRowOK 44 11 := ⟨
  0x16f43613789cf367cc7b01ba3be17d5, 0x1d0000004c25000000000000000000000002b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row45 : CompactRowOK 45 13 := ⟨
  0x9542ab842dec1e5ac6e5a972741dbdd62b97, 0x4c0005c00074000001307c00000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row46 : CompactRowOK 46 10 := ⟨
  0x6c1b8464f1ad782bdc865dd0ce17, 0x7400000000000004c00044000a4000941f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row47 : CompactRowOK 47 13 := ⟨
  0x1ca5f098cb6ad10174a6f6250809d61cacd3f, 0xbc000001105c00000000002507c00000000ac000001d00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row48 : CompactRowOK 48 15 := ⟨
  0x10a07820b19372b8c0fcd878fddaf4fb28002a8b7e3, 0x170440000000000000001105c00000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row49 : CompactRowOK 49 10 := ⟨
  0x1789145f7e934cd193958b6874ce3, 0x740004c000a400000000001f00017000000002504c2f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row50 : CompactRowOK 50 11 := ⟨
  0x165978824ac5a102d5822cae7e0bc64b, 0x2900017000000442b00000000000001107c000740000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row51 : CompactRowOK 51 15 := ⟨
  0x6519a6f42680a2469bd82d168f7f99bebc77013e1e7, 0x13000000002b0940004c00000000001100000000000000000025, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row52 : CompactRowOK 52 16 := ⟨
  0x72c58e478caa1ecdfbd3074c00eaf94674c154d9a4686b, 0x290000007c000442f000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row53 : CompactRowOK 53 12 := ⟨
  0x380ff752c66114bd0c6a1ca48d97bab5ef1, 0xd41d000130000004400000000002f04c000ac000000000029, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row54 : CompactRowOK 54 13 := ⟨
  0x3f82f8c4e95c1631a7de101760e4e3c667dfa5, 0x17094000740004400000000000004c1d0a4000001f0001700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row55 : CompactRowOK 55 11 := ⟨
  0xb07e2ef9bf0b2d891b55031e13842ddd, 0x110002b0000009411000000001307400000000d41f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row56 : CompactRowOK 56 12 := ⟨
  0xcb7c4e1000e0fabd783789f7475ef269867, 0x2b0bc17074000000004c000000007c170000000000000350a411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row57 : CompactRowOK 57 17 := ⟨
  0x6bd241ba33ac941034a14fb59dac4392bb52fd0741dcba1d03, 0x1d0441309400000000001f00000000000bc000001100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row58 : CompactRowOK 58 13 := ⟨
  0x19203cdf77b7fc18ec203c2f781e650d4844933, 0x7c11000000ac130a400000170bc0004c00000000000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row59 : CompactRowOK 59 16 := ⟨
  0x190efe643316109c8700c9f475f789693ec669fc872ad47f, 0x3b0000007c0000000000000000000035000000ac0000000044250003b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row60 : CompactRowOK 60 16 := ⟨
  0x2a5833b772cb5ee85878bba378415b4b68a59cfc2720f761, 0x170000000013000000002900013000000001d00000000000bc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row61 : CompactRowOK 61 13 := ⟨
  0x5a3874e8c5a23b62fafb61e3a7c5eca5a8af341, 0xf400000250001305c000d4000000004c110000007400094000002b00017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row62 : CompactRowOK 62 17 := ⟨
  0x70baba220da7604d82708641d2bc7102854a21e51f2d0a6e01f, 0x44000d400000000442f0000000000000000001f000000ec2504400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row63 : CompactRowOK 63 15 := ⟨
  0xcebec780b410a3d3c686f82a5b8b12e02fb9318537abb, 0x742905c000000000013000000000007425000000001f044000003d00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row64 : CompactRowOK 64 14 := ⟨
  0x13d4210a274e586bc7f6b3519c9fbc00b2e1f926e17, 0x44000001700000000000a4000000005c2b000250bc350ec000000000029, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row65 : CompactRowOK 65 16 := ⟨
  0x205044f2e4876729fdf9d5379e4ace81381a427d77a6f5daf, 0x4c000001f000000001100000000000003b07c13074000f4000002b00013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row66 : CompactRowOK 66 15 := ⟨
  0x32be9906183b6a0917da4b5d2820ba80b215546e4dd2c3, 0x440007429000170003500000000130ac17000000003d000000a41100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row67 : CompactRowOK 67 15 := ⟨
  0x4e15dab85baa214ae6f90e37e9bd7e42fd1a9ad79013e5, 0x10c0000000000000001704c000001d0bc000001105c13000000002b0001107c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row68 : CompactRowOK 68 17 := ⟨
  0x9ed983787faa380b7c710bae0d205cf6106dd1080693dbb85669, 0x290000000000000000ec000000007c2b00025000110d4000001d000000bc0010c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row69 : CompactRowOK 69 13 := ⟨
  0x861e110483c9acd5a5fab677a472586b84d1d1a3, 0x4c11000000000000000044000003d0002f0742505c2b0001f0000004c0010c3b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row70 : CompactRowOK 70 21 := ⟨
  0x3a1c43b0a6cf38ea92e162aa054cf2cc1ff0dbf8780a1f941d050aeb64f41d70d, 0x440000000000000000000000000110000004c00000000001d000000bc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row71 : CompactRowOK 71 15 := ⟨
  0x1beb497df511d61a641422b73f681c9c50a936bc72773b5, 0x470001f0003d09400000000000000013000000bc170d42500013000000001f00047, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row72 : CompactRowOK 72 15 := ⟨
  0x2a2ada3f5138d2c8093f914b0bd72d4a27dafd3f5d3db13, 0x74000a4000441700000000000743b0001305c000000004443000000002f04400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row73 : CompactRowOK 73 17 := ⟨
  0x703140d2febdd49fab951e4fb9252a1b80e886bb1b3c0a8a64cbf, 0x1240004c000003505c1f0a413000000440000000000000003d0000000000000350ac00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row74 : CompactRowOK 74 17 := ⟨
  0xa748dc26eff6a321c12063a629bea521c4133e2d5b51b0d08d58d, 0x1105c000000009400000000001d05c1f000430001300000000250001d11c1f0a400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row75 : CompactRowOK 75 18 := ⟨
  0x170672efd7603e2645b46349c412a0d5f5c9ea37cd0184ec86052f17f, 0x442b000000000000000000000d400000000a4000001d0003b04400000000004907417, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row76 : CompactRowOK 76 22 := ⟨
  0x9e0a3550200a33544bc27c76f70b49f5117fe58c4b1246830ba9264712ecd5e21e04f, 0xd4000000000000094000000004c00000000000000000000000002b11c000440004c170f41f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row77 : CompactRowOK 77 14 := ⟨
  0xdc4fa75e365126a51f72fef34a9f9712e839445f295d, 0x440004c000ec430bc2b0001f00035044000001300025000000001700049000000ec00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row78 : CompactRowOK 78 18 := ⟨
  0x60d73b4d63f29d5cd30d063b60ce5d47e9a91ea0e71cc60e56460b54d, 0x441f0a4000740000000044000002f0f40007c00094170a40000000000000000005c11, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row79 : CompactRowOK 79 23 := ⟨
  0x548bbf50d84799b7040d77724801c3c07c2b1dac4d47254842dc0f52a1b1752c50125a637, 0x13c0000000000000003d00013000000003b0004700000000110000000000000170000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row80 : CompactRowOK 80 13 := ⟨
  0x18c2f743617a0444d3bdb1df74c567acbf7cf07277, 0x2504c2b000000ec290bc110000005c1d00000000000ac4910c17044000f4000bc1f000000004f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row81 : CompactRowOK 81 20 := ⟨
  0x3de2755d6a94f83830f3c9ecb988ebe81e3002c604e8ce84cafbd6f0d0b130a5, 0x1d04c00000110002504c00074110f400000000ec000002900000094000001300000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row82 : CompactRowOK 82 19 := ⟨
  0x3d97ebe6dd7134f64295659585525555dfe4f6f9514a5e3e213268ba6f38b, 0xd400000170442b074000004300000000000001104c0000000000000a40004c000000000047, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row83 : CompactRowOK 83 20 := ⟨
  0xa3a6356afe97c3188d3215ff0b7ec69f0b5429c6786aaab864b0a0a7dfc63b3b, 0x530f40010c000001f0001d0d40000011000000000004c000001d000000002f0ac000000013c1f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row84 : CompactRowOK 84 17 := ⟨
  0x3261f0c1a618c38816fd6555927ddbe33c3d4390fe7f35be4a9a2ef, 0x17094000004904c290bc1f0000000011000000940005c110004311c000ac000001704c00000000001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row85 : CompactRowOK 85 16 := ⟨
  0x28bf690282f3cab229d606c6cb0aef5aec380089a0042acfc3d1, 0x3504c1d0002505c0010c000004700011000000a4000001109435000490bc5304c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row86 : CompactRowOK 86 21 := ⟨
  0x4f7871db041bb0fdcde9867f849e2e6c8f5d83085de2da02ed6270f1715d0f245713, 0x7c0000029044000ac00074000001107c00000000003b00000000490000004400000130000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row87 : CompactRowOK 87 22 := ⟨
  0xe5933241904ad20fb26ea693fb45dc8954482d4c5d1a424641b4a25b62adeea55e5bfcd, 0x430000000000000470000005c130001d04400000000bc4f00000000000002b00000000000003b11c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row88 : CompactRowOK 88 18 := ⟨
  0x1d04d4adc56e61a822fbfc6f35701ace3857e57814d42230fd0747a91eb, 0xf417000000001104c1f0ac000001d094490000000029044000bc0007400044000000000035000000a400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row89 : CompactRowOK 89 18 := ⟨
  0x2b1eb93e8332515d71ac27d61666d2355a89d7323f6b1dd51a7d0a281f7, 0x1640000000044000004904c0007c4f05c3d000130d4000000011c170740014c00000000a4000ec0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row90 : CompactRowOK 90 20 := ⟨
  0x100b48f5875dc24bf5502313b8fb855617be5da414c1739d99235ff48060280503, 0x170002f13c110001d07c29000000000004c000ec1d0002b0000004c000000000049094170000000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row91 : CompactRowOK 91 20 := ⟨
  0x18a12f768c4cecd1b5c4260259f42302a5fc8226b33c18a03b940cfa10baa1c701, 0x2b04c00000350001f04c110003d000000001114c000002507c2f04c0000000000170000013c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row92 : CompactRowOK 92 19 := ⟨
  0x12dbf9f12294a8a1f12250c41edfae1a108e6d1f34320345d127806742f81db, 0x2b0943d0441d0002f10c000000004c000000014c110ac00000170001f000000004f09400000001643500000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row93 : CompactRowOK 93 23 := ⟨
  0x23784e8a98e11f90dbf402c63e1a65c72a5ff7553906adcd97d37241c3c4957d37d842279e09, 0xa411000000000004c00000000001f0001700000000000000004c0007c43000000ec130000005c0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row94 : CompactRowOK 94 21 := ⟨
  0xc3380009e1dbd616b0e5d3b804c6994b3ad1d84d40ef37f69023f4f1e54600aaa3a83, 0x94000d411000000001314c00044000743b0940013c000000005c0004400000000bc5904400000000000011c1d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row95 : CompactRowOK 95 21 := ⟨
  0x1338b80d380af0eb0dec3dbead806f412f190807ddd14c6574f4ecf58ea3b7f62e94e9, 0x53000000002f0ac1d07c3d000130000000017000000a4000000016435000430000007411000000003d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row96 : CompactRowOK 96 21 := ⟨
  0x1d9351212ae1a5a1ee40002a14b7d82363397166ef99f06c2f9f0c77e2deff08b1b645, 0x5c000000004c000bc3b124000000009400044470a40010c000001300000000000bc110000014c290000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row97 : CompactRowOK 97 22 := ⟨
  0x64f67bbc298b695f6cc5bb2a7f7c09129edf65cbaf04ef0f84587d4ff651aaed667d89f9d, 0x61000000000000000000000000004400000130d400000250001f0005900000000000a413124110f4000ac3507400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row98 : CompactRowOK 98 23 := ⟨
  0x18606f8653c8f0c568dd6ce32f1cc4534fa6c46e4893b47ba9bda1eec233fe32ffb97dd93530b, 0x3b000000000005c1f00000000130440000017000001641f044000004709400000000002b00000074000000018429, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row99 : CompactRowOK 99 21 := ⟨
  0x67146cac9e110dabb288e81bc29323da44f391c62520a0a5107df00126a693eddd13ed, 0x44000001f000000002b0003b0000011c000a400000130000005c2f00000000130003d0002505c000001110c61, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row100 : CompactRowOK 100 23 := ⟨
  0x3ebf71fcf013c167ccd2fb1cb3f5135dc81909b478bf3c08f505cd43a184c142ab1884bbe04b1, 0x12400000110ac2513c0000013164000740000000044000001700000000430743500000000490000000000000000443d05c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row101 : CompactRowOK 101 22 := ⟨
  0x26a522d532fbb8e12fd73fbb4235d685bcf741babae8b487707f4215e2295ab2bbfd3df435, 0x1943b000110003507400000250000007c00000000ac1300029000000001100017000000000013c000ac001840004c2500065, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row102 : CompactRowOK 102 20 := ⟨
  0x919dabf94691090ab96ac598b2bc1e2a16ac2051cedffc3052fb426a40c6d08776f, 0x7411000000003507c000000000013094000bc00044000001700043044000002914c350f4000ec001844704c000000005c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row103 : CompactRowOK 103 21 := ⟨
  0x224b33b490576ed3c97f116206c724122882b20822f0518a4f7506e0e55ed05ad08c6c7, 0x6700000000000741700000000000bc3b00000044130000011c00044000000005c0007c2f000000a4000ac0019413, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row104 : CompactRowOK 104 21 := ⟨
  0x3373a0dcb0985592b08e7613aaf9fad22f297a9a7e6ae2c7178d9ce930c8f99e13f0ab3, 0x1d07c4f000000940004c0000000000531240000000044000003d10c110000007c000bc00184130000013c0007400044001941719c49, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row105 : CompactRowOK 105 21 := ⟨
  0x4c3491ce168e8bea527a8d965e35cdae4d50130327c3f13c91bbf0fe86373bff14c9479, 0xa43d0002b0000000000000000001107429000000001f000470001300000000000003510c13000170440019c2f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row106 : CompactRowOK 106 24 := ⟨
  0x97ff470421b95d32bdc1656ebfab1d3f6c638ec30849c10837c8efd9173455ffcbb38187ffd439459, 0x4400000000000004c3b000000740005c001642b000000002f00011000000a4250005307c130003b000000006504c000001100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row107 : CompactRowOK 107 19 := ⟨
  0x15508bcaf62fc85a8b07e459ada1d5973e6e9c3d2bfc9ccab0ea027c6139eb681, 0x1ac490000005c00000000000009411074000a40004c530000007c2b05c470002500043000000a411000000ec1d0006704c3d0ac001646b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row108 : CompactRowOK 108 23 := ⟨
  0x830e074742bc7d9ebd5958ddc8ce170ebe8559db8a5eeee46b09dcfad4c705ba859ee6f3d2909d, 0x170000004c250003b0001107c1313c3d00000000000bc00000000d400000000000004447074000001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row109 : CompactRowOK 109 24 := ⟨
  0x23b5edc45dab4b0229a308c78b3dc242b849ae5235f694fa49032468394d03b161fbe7e614d48fd735, 0x1b40000049000000ac110000013c000000004400000000000005c0004c43000000a43d05c3500000000000441f000000bc2b1ac00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row110 : CompactRowOK 110 24 := ⟨
  0x376e1859257c15ceabb6a18f48d5674edb0a16b4a6d59bf6622eba43e31229ba38c412ea50608fb465, 0x44430d43d00000074000000005c2b04c49164000001d00013044000000009400000000000000047000130001f1b461, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row111 : CompactRowOK 111 27 := ⟨
  0x9a353f24df63f6e7f927b49a0fd321683d483e94f8b68caaa197fa3703df73946461698f1680d9d632088d2c7e27, 0x350442f14c5900000000000004f04c00000000441f0000005c3b000000442500000000000001d00000000130005300000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row112 : CompactRowOK 112 25 := ⟨
  0x198fc9647c6f09be9c8238c5b32b499baa66f2c661360881d5ecf2bee90882dc340b307a2de5e9e1c4030b, 0x1d04c110000005c000a4000ac000000000049044000002f00000000350001307c000000018447000000742f000000a40000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row113 : CompactRowOK 113 24 := ⟨
  0xcf2d9aec32bc6f0b5a77c1d572e446eb7d2516bfef0b2d22bed528d0a348df0a2f660921a3ac2d8681, 0x1c43500013000430000005c0000065000290940007447000130443d13c000000000000094000000010c1100017000000000004c000001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row114 : CompactRowOK 114 25 := ⟨
  0x3dd556fa2ba1c49e6b9fb35575e6ff531dbd01f04886129e0cf6b2dcb9af4ab8a8e10d3a8c3e530a315f43, 0xa400000000002f07453000000000007c25000490446705c0000000000000001305c11000000ec0000000000000004f10c2b0bc4900000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row115 : CompactRowOK 115 22 := ⟨
  0x2c7cb89e2c752d1ffffdc5f2a84735fbc440727635f6236ebf69fd590af02a4e0bcfc350c5e9, 0x65000110001d000590001709461000000bc350000004c00000430000004c1f0001d0ac110003b00000000000001f0745900000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row116 : CompactRowOK 116 23 := ⟨
  0xd7a9167fe7c09fa6e80c3362adff2ff6909f5a98a2d1dae3b7bc6fbf6a58ced714937dbfe8a59f5, 0xac00000130006100067000170ec00000530001d04c110004700029000250446b000000f41f000000d4000ac0005c0004c4f0000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row117 : CompactRowOK 117 29 := ⟨
  0x71a857faf53b37eb8dfb6712234da2af12911bb4109e30581f2269e5f36306df8e66e1302e8a7cb717dca4c8e6e61ddcd459, 0x11c00000000000007c3b00011000000002f05c000440000025000130a41700000194001b43d0005300000000000441d000000000007c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row118 : CompactRowOK 118 21 := ⟨
  0x287f6ab3a5cc91fb636018846ab97b595ac6d3e29055a2f99aaf7f4e462312f000cc3ae49, 0x13000000d44904417000000f45911c1100000000001ac25000001941300000044000000000049044170ec0019c130744710c4f0000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row119 : CompactRowOK 119 19 := ⟨
  0x4b972b09dd1c1e5d32f9201b657dfc435591cdc8853adb35ce89b6d7e349acc23d, 0x7c250000005c000003d0ec000a42b05c1d0000000035044131b40007c000444f0002919c0000000000001c41f14c350004904c0000025, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row120 : CompactRowOK 120 29 := ⟨
  0x1eaada5ec9b3ec66f038bd0d7fb1df7ec51b79aeec5a0b8a2fff872e6e6557a485671f8452d936a7fe2a17ae0800ef29f1043, 0xbc00000000006104c000441d0a41f000000ac110005905c0012400000000000000000000110f41d00000044130bc000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row121 : CompactRowOK 121 28 := ⟨
  0xdf3f54ff726ab3df736a30ea46293ca20368f1d31ddae9c486f483a830ccd878b838c662c94b21def16f4bb2b2aaa3285, 0x61000001ac000443500013094000f42f000000a4000000000017000000001d000000000005c0004c710ec0000000000250001f00053164000006b00017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row122 : CompactRowOK 122 23 := ⟨
  0x8760232027f232dcaef75b3e2c45fee7b195a94f008946a2621f86ac38bf76ece08eed2863ab5d6b, 0x350002f0442b000001b40010c00000130000004447000350ac110000005c53000291940000000000110004f0001f0000007400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row123 : CompactRowOK 123 30 := ⟨
  0x1e091865eaca2fabc94b7df8f8278cf1d9b7f7d1628fbbc994b7350161a277018459e68a3bdc9aa2f5684f5dc8dc758a62b02edc9, 0x250000004c001b4170003b074000ac11000000001710c0007c00184000004f1940000000000000440000029000000f400044000000005c4319c000000004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row124 : CompactRowOK 124 25 := ⟨
  0xfd9f121d42725a0c8e743e0c1be7c0b40700d1ea31bcb4a29d50d56fc2306761796ff1f5280e15db0949ce1, 0x590004904c00044000ac00000000000007c0005c7104400000250003b04c000d4290000019c2f0004f00017094000001f04c000004300011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row125 : CompactRowOK 125 27 := ⟨
  0x1563200e0d5327cc60c9b8fb257f9305a629ec0e7b70d57f0d1e0c5a0ed8c9d41446f3204581d7e6b6181a93a48aa27, 0x130000000000000000003d00000074291c41704c4f00000000000000004c000000007c2b00000044000000018400000470bc53194000743b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row126 : CompactRowOK 126 29 := ⟨
  0x201c2995f7ca3aeda9d09dd71538201410233457f81f2853cf943bfe3bea9e8a809f46b0fc08adbdba38b1b07b9a932001820f, 0x170000000000000111640004c6b0942900000000130ec00044000004314c25044000ac3d0000000000000000000000011000590004705c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row127 : CompactRowOK 127 23 := ⟨
  0x3616870f51417657c216cd440a221ff2325f1be53b098f5e4e3f9eeae9e9aa509073d11ba67a179a3, 0x7f0000010c1f0746b04c6700000000001841104c1f00000000001b4250000011c000d4000a44904c2b000170bc0004c1d000110003b000530000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row128 : CompactRowOK 128 24 := ⟨
  0x13578dd2d92e194064c95d71f2a8e5d0d29b31f05ddb6d6d9855bb212169a2b33d5238afedb1eb875d135, 0x2504c170bc3d0000000000000110a400000001b4650ac0000035000000741114c000003d05c470000007400000490003b0d42f0000004425000000007f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row129 : CompactRowOK 129 24 := ⟨
  0x1b9c393abb8471b1fcceb5f592f26b815bf7886e2c334c83482d51fafe2df7fcd59ca4c475097d9f53bdb, 0x1313c00000000ec0000011124170ac000741300000000000a41f04c61000671ac350001110c00000001c4000441305c650002f000000003d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row130 : CompactRowOK 130 28 := ⟨
  0x2e68c08d53d24b2c1c6069572f3ba5dc572d044b79841b64ec07e09eaac399947ace43191d54163914d3d33ea79f12139a5, 0x2500000000000001107c0004c47000000000005c59124000001d000000000000011000251c42b0001305c000000011c6d00011000250003d04400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row131 : CompactRowOK 131 28 := ⟨
  0x49af74623cab13f15de30c56fbb377b6a3e379f331c683f8de021c761503d7add345c8cbc33a691e91dde0d79e8dc487ffb, 0x83000590a400000000746700000000430440004c000ac2f000290f41f05c250ec000000004c00000110000000000044001841d00000000000007f0001700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row132 : CompactRowOK 132 28 := ⟨
  0x6e69ec791343d8aced87cdf80ea77ddb3f1e78b6dff21da4ec8d61dad15a687b4a61b56468ed3bfed0e4006f6bcbe065a03, 0x74001ac001240007c130000019400000000000005c0014c000442f164000d4001841100000000000ac49000000740013c43000000441f04c7f00000044000a40000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row133 : CompactRowOK 133 25 := ⟨
  0x211bb0cfcdd7f0320eb3e99a9d105dff0eba356b376b4078021fdb06c6e791f9b3940542fe8bbcbca1f0ed9d5, 0x1f0005900025000001c400000290006d0741700000000130002f19c47000110000000035000111ac3d04c0007c00074000000004c000000013c0020c1d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row134 : CompactRowOK 134 31 := ⟨
  0x55d29f3cca19fbbac1ba7eccf415cb68ac9da19aa9c707aef738064df417a03d883064e5ba8d4aafef6a1dab5d5e5195d71966e734c0d5, 0x130a42f0002b0944304400000000000000011000650004f000170ac130ec0000000000000000010c2909400044000001f0006d20c0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row135 : CompactRowOK 135 30 := ⟨
  0x1e55d1a8b7886e608c62878a2ed318de5de20110af24cd49fcba99f140f27261eaeba77a10464b0ff2cc16dd371628709dd5dfd9e2f, 0x1111c000000004c001942f00000074000000000049000170003b00000000130440007c350000013c29000710000019c000001300000000250ec1100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row136 : CompactRowOK 136 23 := ⟨
  0x4cee7f2dc3f689a8002bf6d769934a51ffe439b6db568ea240f98bc7f4b71bc196439522fd96111db7, 0x35000531ac00000001842b000000440010c1307c11000000740005c250002b07c0019c1d044170bc000004704c00000000ec35000001843d0002900000044001241d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row137 : CompactRowOK 137 22 := ⟨
  0x177221a663493ab850e88b09ae9db043516da025c6abb8bb8604ae21c2d289bd875dd3a3d9e7b33, 0x224001640004c000000007c4304c25000530bc111b400000710ac4f05c000a400000000007f05c1d04c00000430f400000290440007c530000005c350000013c89, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row138 : CompactRowOK 138 27 := ⟨
  0x11d364c59df6ae804cb5bb36b182273e665bf3fcd41b68514776d6154474e2ab0d00f844d7a31713e703e6ae7978c8e3b, 0x2b0001105c0000000000000443d11c610740007c13000000a46b00000074131fc000001f0444900000000000bc000004704c0000000000250006505c001842b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row139 : CompactRowOK 139 33 := ⟨
  0x4a1c8ada99340f23df0c49bbbdeb5c1ad9576a38b3e34d7637b6b7119430f0046bcd752c3f80cdfd59be264052205691a18f82ea8a8ec719028189, 0x22c000f45305c2504c111ac00000000000004c00000000000000000000000d40000000000000000019411000001b41d20c3b00000000710000007c11000170000004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row140 : CompactRowOK 140 25 := ⟨
  0x1acd074e13843b088b1078c55d89d97190d386323013356a9b8c70c2a5fe6b722e665c9fa2ef6318b21b539beb, 0x44000001704c43074490a42b0004719c000002f000000440005c000006d000130000005c00000350440020c490bc000001d000000ac4f14c000005905c000000007c67, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row141 : CompactRowOK 141 33 := ⟨
  0xbd4d0af56ef327751c8cfdff3b16c66cf74804a9f50ce7990c5e00e1612db9760a9129e13970c6201ec2813199456a7b99524355d28c13d5ef4ec1, 0xec00000650442b000000001307c001fc0011c000002904c00000000000014c000940000000074000001f000000442b0d40011c650000000000000000a4000000004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row142 : CompactRowOK 142 29 := ⟨
  0x802c9798db97ad49da999a7b16e5812112fcb40d1a1bfb2ba5cd4e8bb94f4ca3bb5b9d368fa7d9d01777dcc2adce049fd5bb8587, 0x5c00000110003d04c0016411000491c4000002507c000bc0005c000440019c000d44f05c130000007400000000bc00000000005904c000000005c00000890441f0006b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row143 : CompactRowOK 143 24 := ⟨
  0xf2d4a095960cf1d57b93d8e655887564bb70b0c0b5602f7ab76c986e6dac082f04718cfa2f20e7ac1715dd, 0x1c4291843b000000001f19c00000490440000013000000003d0740020c430ec000ac00094000d4110a4000bc000006b04c490001700089044001fc0022c000001104c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row144 : CompactRowOK 144 32 := ⟨
  0x947e7159a8b6c72234f0f5a141ded825e90d181b21523d6cf5d2798fa68a2d469862efa330e5c4e5980db26580d55aab594c7733c1ea85a9beb, 0x16400000000000004c000004f0001111c000006d0bc3b0945310c130001d0001707c2900000000110000000000044000002b0001704c00000430000007c8b000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row145 : CompactRowOK 145 26 := ⟨
  0x30c8ca8062fb16db685e46ddadca890c16bc485c63b06732baaa53b8c01ef7ef7e8d8a1125992510c20f7ae4e6dd25, 0x44001b435094000000004c6b07400044000bc000ac000941700000000000003d0001f0003b00000000111fc00000130001110c0013c3507400164000003d1ac1319400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row146 : CompactRowOK 146 34 := ⟨
  0x264755f582fc9ffb036b532a084865c53a4ef360fd68d4dc891cd1e94699f9f87f97dd8e1e1aeeeda47136975a577fa517a8ad035097220c7edb0070ded, 0x14c1300000094830a417000000004900000000110004f0001f074000a45904c2b0006d0bc0000000000000008900000000000f41d05c0000000000001c4000000000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row147 : CompactRowOK 147 30 := ⟨
  0x13655c8df73e263cecd88d4f1fa89ca0932e7f012955fa5ebff147c9cebef6ae7f0f5eee0293933136e091a8bcfe04a181005b42a684f, 0x2b1841105c000003b0002f00035000171b400044000940007c6700000044000002f00000074170001311c0000071044000008b14c00000000000004c0020c0013c2b0003d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row148 : CompactRowOK 148 33 := ⟨
  0x11fb65a2a94e87494bcb467cfcc74bfc500f0156ac8248c8f5466468cc6b5eea791960dd841ba902edcc1a030a89340b8fbcfbd5a2cfab6307d3a687, 0x4c000441700000094000442f074001fc0007c00000000ec00184130000000000044000000007400000470000004c17000000440000000000110000000025000430a4000004f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row149 : CompactRowOK 149 26 := ⟨
  0xc9af31464a6751547d1b7dc7816a89403bbdd03b16810a1837d38e5fcc0e74d309736eb1d915e1c08fd8664941ac67, 0x254351841111c0009417000130007100000000000001f0001d000000d45322417164000004f0ec00000000f4000002b00049074110a40004c00000000442500017000001c42b14c95, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row150 : CompactRowOK 150 32 := ⟨
  0x7c9eda564ee9f4b6ee4a4d506b6b6a1ad29b5b73ef75d4911b2d1bec697f107dd49343d9cbd9db9892961c3086b1863c2ed585aa2c68047bc74f, 0x11c000bc650001f000000001304400000001ac4304c3b184170000000000000000008b0448304c00000250000000049000000001f0007f0000005c000f4000000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row151 : CompactRowOK 151 33 := ⟨
  0x43efe8c8775e43a2b0d092c5679c8d7cbee6d201b26a020d4551ee7d8d0a2e7702991f06741bbc17855139f3dd45c27e787933bc45708d673ff6eaf5, 0x25c000000004c1d094110a435124000000000059000890bc000940007c001941704400000350ec00000670007f14c001b40000000000000001f0000004c0000000000110002f0002900000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row152 : CompactRowOK 152 27 := ⟨
  0xc803c936248fd4d769c5f197bd3908aa1c1bd05e35d7059af916bd2549d3f9cd757d0007700c5c0d7a506e0e7887dea04d, 0x1d0003d04c65000111240013c0004c00044001840000000000170008b00013044430002b0d4000440007c000000005c000005300029000000442504c000f4000006119c4304c9500059, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row153 : CompactRowOK 153 30 := ⟨
  0xd68dfa7845678e76d96d27fe27bab578e5b88dfa714830e892d4d111804c3a88e275b0a85dd6ce3a483b77e602712b8e9af08659ff765, 0xa4000ec0005c0020c2f0001d07c000443505c530004704c000742b00065000000000000000000110006707c000000000000000000002f10c290ec000000000000000132249720c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row154 : CompactRowOK 154 35 := ⟨
  0x200f29c6b1fa2caf6c120b01a8f8968eb94abdc94eec914d7d6988b4c5134a37deef4079d5e78a37ce6fceef7f0eddb68e90a78a9a5a650bbf4761823b23c4d7, 0x94000f413000000000005c000000004400094350001d00000000000001f1c4110006b07400000000000005c0000000000130bc47000251642b0440007c000000007411000670000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row155 : CompactRowOK 155 30 := ⟨
  0x1bd69021747f7b2d7943d70c836a975a9e73c02bec207c258a5c8aef0d2e4a7b67fb999ba1dc793fb6c078242f5b2190006b45ad5ef8bf, 0x740022c0010c000a400000000000000000000001640005c3b0000019413000251240005c0000013044000002b0f43500000000000004f1fc1104c002546b044131b429000530001d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row156 : CompactRowOK 156 27 := ⟨
  0x31c340bcf2b99e0c7e5c86792ab9b8632c11eddc35181d04e8fad2d33c4e849ec1e47eb4b554cac5ca8cb064d661ab1c8bd, 0x19461000110000004c000941d0001f05c0000000000350000005c250f4110ac00000000bc130006b0007f000890001300035000000ac2913c000bc1710c00044490009719c00000470a413, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row157 : CompactRowOK 157 28 := ⟨
  0x1af547648a494c8b62d092d43622654fce3ef235a6d99440c9bae63b1c1fbc541a536a4228d95abaa0865ed301d686a0ef3b461, 0x27459000110000005c00000000441f000130ec4f0001d1b4000d41300000044470000022400044000ac0019c130ec00000000740005c0022c950a4000940007400000001846b0003d0006d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row158 : CompactRowOK 158 31 := ⟨
  0x22815c27a1aded313a45116cbde33775c8ce12e670c8b440fca47b6e4310b67032887a28f8501727a62a88265d520e639ca91761061d93c3c1, 0x4305c11164001fc83074000000013c250001311c0007c0005c0004c00000000002905c1f0000022c000000004400164001c41104c970000005c000ac0000000000251fc11, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row159 : CompactRowOK 159 30 := ⟨
  0x82e4a1473f34fbcb4c6bf53896c89c3ec533d5af873b6db0cf09486362f55d6bf7d800e400420e00338ef01aac3e479a71b73f1819f177, 0x830a400000000001100013124000000019400000170002904435000431b400000000bc3b074000001f00000000000004914c1111c2b05c6107c11000000003b0743d000251ac00000000009d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row160 : CompactRowOK 160 33 := ⟨
  0xb84c3141e174e0db68af61b40b7726161bae8b970922b8dd38fbcc4d69f1cebfa789514a6cbbffca3de000d7030b3613e33d48a055a9f64582984e825, 0x1d0000004c0007c000007100043000000003d044170001f0002f0001107400000000ac00000490009504c6b044000000020c3514c0005c000ac000006704c000a4001c400044130ec0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row161 : CompactRowOK 161 32 := ⟨
  0x2beb9dfb7fdf6813f42a005e9f8458938bd5753ab186848f1086a9585386d66536ffec765ce632ff1559b65db7b5bec58b8b5b064bb75d78e1e68f, 0x940000000194170001314c00000000001f04c0000035044000006d0004710c830745900013184000ac0000000000970443b0004f00000224000002f000000440012400274000442500013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row162 : CompactRowOK 162 32 := ⟨
  0x408564999da4a70748f30af864239e0f26d2c7f2e99ea973c7429c869e60154f1d3f33ea6950d09fed9d635981dbe1594b4d7c519d38a2460b4d81, 0x6d0a4610f4000001d00053000001c4110000004c000ac290001700000000110003d0001d000000008907c35000000bc6705c0011c000ec0000011000170a42b0008b000001941f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row163 : CompactRowOK 163 36 := ⟨
  0x2b975578bd9872979d92ed809c6035fa9aedc92ccc3d3a2c61dee09ef5192b1c9aea8f4b62963dc56430d76fadcc545ecb912114a39e123f5a78bc184cd87c15adb4f, 0x28c0004c00000430942b13c0007c00044000001d04c3500095000000000000000044000000000000000000bc1707c0004c290003d000491fc00044000008b0002f000110006b0000010c610000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row164 : CompactRowOK 164 29 := ⟨
  0x7dcd82a7be04b1b6cfd85febb2d345806e6490bd02de305f57edb39f88fae372932503a7f155d28bc468ef21e9ba8cc6c6bcfa45eb3, 0x2500047044000001707400000000003b2543500000224001c400000290f49700013000110000000000000670002900000000130bc250002b0001104c9d05c650740007c0011c000ec00044a3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row165 : CompactRowOK 165 30 := ⟨
  0x4c09eb2a81816c76d8e68709724a8ca7d6ef4b571a24ff133d492c80954f4b60f99dc186f8c08d31b8d663f868157585ac9acfb44f518f5, 0x4c491c400000001840022400000000001d0001707c3b044590009700013094170446d000001941f22c3d000430000013c110000000017000610001d14c00000000941307c6b0001100000000000003b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row166 : CompactRowOK 166 33 := ⟨
  0x85f5d13af0c05bbcaf95dcb69fa86633c2523b2eff225d4704aaab9c6562590891a26d2567bb8f709a89100e53ac609eded46582d79b47a3906ba596fb, 0x442b04c4f000000bc2904c000d40011c170001d20c000ac000448b1240016413000000000019c3504c000000000000000290440000000000250000000000000000ac0000011000001641d0bc3d0004f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row167 : CompactRowOK 167 33 := ⟨
  0xc16231bf9fb08c0cfc4db1ab4c98b79b988949320cda743a76415825da7d069036557d92fbd09b847ba4e08c48f455d9aba890c3ff5e8de63d791610b5, 0xa7000170006700000044000000004c0012400000531940005c00000290946d000000001105c1d00000000430ac00000000009d0000007c3d0001704c6b0002f0941d0001104c000004728c0010c0016400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row168 : CompactRowOK 168 31 := ⟨
  0x624146402a7e6805022f4a6226b052a3b8268094839bfa6a13bd34ad2c9b40bad0bc94af0891b815a84a4dbfec75b1d7ac3a6e0e0b9bc604a45, 0x1f0f42f04c3b05c11000000000004c000000005c001fc290742b044000004f1c41304465000001240000000274610ac0000000000170949500047000130f41f0000007400000130bc67000000440000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row169 : CompactRowOK 169 38 := ⟨
  0x6beb534576b4e9d06ca97005830c3f8e085c0a1d996686cf99a540275a60c5b0956a0f9d07d5c27968c47f68325d5e7ec043508616b134f41432654fc3eb94c70bf2a6cab4683, 0x1100065000000940000000000000000000000000001b4000d41700000000130000005c000ec1d0a4110000025400000111ac000001f14c000bc00000131fc0025c00044000000010c00044a7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row170 : CompactRowOK 170 33 := ⟨
  0x27a1f2f94af8cc2141e80a1eeef43ff95aa75caee61808dfa193234c8a73ecf8c95b51d741600e46a24405c95db5ccf44f2078efd6186a4e285f74ea419, 0x22400074000000004c2b19c0005c0014c3b000490d44f1ac2f000430000000000000471c41f04400000290007f044130bc000ac25000000000025c0019c000001f000a3000110000004c00000830f40000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row171 : CompactRowOK 171 33 := ⟨
  0x39d8f01bf6cdf451dc13be1849d55a57187123c8af1c31bd6999fd88ab19fa6b7950bf2af9d260da4556f571db4b7f4d7a220e4eab5659a06421f39a313, 0x441d0004904c000440014c00000131b40022c00000002541f0002b05c1d00000000000000010c170000004c000ec00000590444f0002900025000a304c170d400000001b41f074110000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row172 : CompactRowOK 172 30 := ⟨
  0x392b87cbb9fad3eb8ffd80712e1f356cdd994d486558a309b319fc0fcf8a1e601ca61eaa5a51ce76de2a594e40b43fe8a62c0e721118932b, 0x1fc65044000740004c000006b000172542f000000003b10c0005c110f42b00071000830009711c0000000044131840007c53044000a40005c000003504c0012400000000000011ca7074110000005c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row173 : CompactRowOK 173 33 := ⟨
  0x7f6243a447475a253f3b3e24c5967092250c3bd5da985f2801a76ad3cea03d7faf25f30d2d70d729aea0567b0c1ebbbff33f99ddaf93b75a6418544e277, 0xad0944f0003d0740004c170441f0009d0005920c1309400000000ec0025c29000171ac000441310c000000007c00000000002f07400000000ac350006100067000001b400000110002f000a704c000004f0003500000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row174 : CompactRowOK 174 28 := ⟨
  0x20a68f171d532fbbd54dd83a89f816f166b391e4636429c7bb61a7375968d0a2c6cdb1d2c88b79e3ca63d28c1e4c4ebf1efbd94af, 0x6b07c000a49d000110000000017000130007f184000941105c00000710002f04413074000003d0002514c290000007c1d0ac00000000000005c83000130008900000000130003512400094471fc1110c71, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row175 : CompactRowOK 175 36 := ⟨
  0x1b4ab5836f55ffc8156341dc7855c9b935d15d40324d8166ab910f5f02243e30daaa9b84ae9e14989f3e7153c24266415989927b2aec0acf7c490bfe58485e16defa6bf, 0x6d00000000130001700000094000f4000bc00000000001f0004f1243b11c61000130001d000000442904c000000007400000001b4000003b0000000000164430440007c0004c2b0449d000000000014cad0002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row176 : CompactRowOK 176 39 := ⟨
  0x485a87fad82f80403452b3718d54df1cc47b6758bf1542c25ede72ec73b134c4d3b3c04347d2d0810cc8df25fbf38ce99c351c449be6b5a0d75a367c338bbdbadfd658a0b0192867ab, 0x1122c1d194000004304c000a4000943d000590002f00000000000448904c35074000001128c00000000000011c0000000000000a41704c00000000009d00000000000ac000000007c431c417000832b40000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row177 : CompactRowOK 177 30 := ⟨
  0x13dab983149db4c61ba6a386517a8cb3f943efce98cf03ba9de1a964938906541ce083ebc007b91b64a3846cf87022a872006db0a2ea3c28d, 0x4400000171ac0013c8900000000000001107c65164350449505c4714ca3124000000004c1700011000000002b07429000000000022c2500083000170001f04c0000049194670002f0441d0000007c000000004c4f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row178 : CompactRowOK 178 29 := ⟨
  0x385941fcc6fd9f8699d4cda7d6a1a537446d18448b0432103acad697f2a7f113d1de329cf673b890431cba2cc1c0bfd2776fe001bbdbd, 0x2907400094130000000000044000d4001c417000000ac3d09453000000441d0002f22c11000000d40025c001fc470000029c130f4000443b224251b4130442b1640007c00000710001d000000006507c0000067, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row179 : CompactRowOK 179 40 := ⟨
  0x82681b0647124d164d2132031c26dab25e755740f8da17c85dcc5f10ec7ad6f4aa0486a78387a6d608bfa016c4d04cbf860a47476380f3a3a30224f3a0fe9f91e0eb744180cfc661e318c7, 0xb312400000000000000000000430002f184a304400000130000004400074130d40005c00000000001f000a70000019c13000000002905c3b04c530ac00000000004f0440000000124000000000000000000008b074b3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row180 : CompactRowOK 180 36 := ⟨
  0xcc65863c60c0a2288ae06975f1e0036dd45530a73ccf01c49dca58d80dfce398622f7424a39ed9a7603e9ea21f2861df78ad37f11b9c6c495b876882adafe56bde100bd, 0x170000004400000a30000011c250440004c2f00035000000000004c1f04400000000ac000001d000000001f000250000000000044430007f0006700011164250a4001840004c3500000000000ac1711c130748900011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row181 : CompactRowOK 181 39 := ⟨
  0x278574b7880d9aa8d7d1ae18c283b4cde780d03633c126806b18b9c1b6be5368314c35954175ffd3d307007c8d90e1eb4b3e89ecd0bb75618613ff2170f7e151c8633d99025944c2c21, 0xb5000490000000000000000d42505c1100000000001ac110ec170004720c0007c4329c000000004c00000000bc5307c0005c0000000000000003d00089000000440004cad000000ac00000130000005c4f0007100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row182 : CompactRowOK 182 34 := ⟨
  0x709913f4d9c2dd7e0fe44b42d7e8bb91ee15b1caf92e31cddfd83a71ca26a27aa0532a7d56d609130ee6e876792891d92c132ec05df5ce61b0f1cded949be6c3, 0x2741107c0000047000110a4000000004c59000000003b22c00254a70ac000a44f074111ac1714c000000004c000002f000000440000000000001243d05c00074ad0007f000000001704c001944307435000001b40000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row183 : CompactRowOK 183 40 := ⟨
  0x2f318c9f6ef0e8d5140cc02e52fe3707565f956be24e73348478149c0e0a21220112547b3f044121bf8f3c7da76d8d021b8205402c68310867e0d06869acfdce1fdbefd86b3d376ba1a59a7, 0x6b0001322c0005c00000000440005c25000000ec0000000000000001300000000000000000011000491842920c970003b07c4300025000000745900029000000001300000000110002f000490000007c950000005c2b00061, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row184 : CompactRowOK 184 31 := ⟨
  0x67efab23da61dc5c9d01f515a52dc56dd9e353d6c1e5d9c3028096c9c9909e218156fdd10e3471a4a4ac36954aab6beb8dd92e927c1b6dbf5d581, 0x4c1107c000006d0a4001ac0000000000530441307400000350f4110a4130002507c4700000000650003b13c110000005c352b4591246710c171b4950000000000000000007f0bc00000112cc1f05c4f0000000013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row185 : CompactRowOK 185 39 := ⟨
  0xd67eb2d43d7bad3b6925407064b09c300de62be501517c5717bb66c5c573f5ea053b79c7755ecfbf798796a2cff6eb5cb3f0b9d8bf042781da43bcd7d564a82b48dd8a2554da5277839, 0x1841707400000000002b00097000110d40000000000000000005c3d00011000000002507c00224a30a40004c7f0001d2b4000002f20c0004400000170740000011000000000000013000002cc001b4112d44725c0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row186 : CompactRowOK 186 36 := ⟨
  0x887c36501ded3fb606c86f934463af520681eeb1015614e178c0926efed964c339d5e4fcde7c92612c791bad28f42926e12c3f4a9104a11f32bb3fedffa3ae95785cc823, 0x7400000350005907c000ec130000004400094000004f00071000000f467254000002f0000004c1700000000530002b04c110001f094001841d0f40000000000470002b0000022c170001110c000002f0d4b5000530000000049, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row187 : CompactRowOK 187 34 := ⟨
  0x2c4547c25d9443cbf6d32c54767baa6865aff11909b346b1901ba236b9f6513c2423bd12d16a7460d7f57be4617202c48fa2f1a5316a198ab8db5b68185227bb3, 0x290003b13c1f0449d04c00000170d42510c650000000000044000000004c00000000000004c290007100000000000441d1fc970f4000448905c290000029c8319400000252cc00000000001d0bc2b0440000000000590003b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row188 : CompactRowOK 188 30 := ⟨
  0x2c5979f54e0a2283f4fada298454a9c85959e5b1314d332247c8c7e24d654a37d76628fb13be1c96d5757b8598b9501367f8f8047757e400ef, 0x170001300071044000a42b00000000111ac000004700017000000ec000744f04c1105c0020c000001100000000000000004c4907c2b000000bc13000000006100095000b305c9d0742b194b504c350000007c111fc590741311c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row189 : CompactRowOK 189 39 := ⟨
  0x472cbc8bd8b8fa55ae5625005f4e8dc7cabb08df4601612929243d37ad14f3ddf46e703f11d91cd806fea27ea0579b91cb517ca2361e328620d86a4eb0bffe043b63534f8663ffd3839f, 0x22c000006707c00000000bc0014c25000000003d0003b1c400000001240005c000001d000350441300000254000440009413000531fc670009d0a40000000000110000000000000002d4890001707c6b000000002b1b40025c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row190 : CompactRowOK 190 34 := ⟨
  0x816a39a6de2f79f7d4462339db77b66c9b7226fc928358224d3f5088d679733772f000cccfcf5133d38ce960b1c14c41c4c3d2a80c046904e3342c311d3768a1b, 0x13c00000130a40005c0011c2f094000001d0ec3d18400000110d42900000074110001300043000650000004c0020c000001f0000005c000442f0000004ca3000670a4250000000097044590ec1713c490440014c00000130000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row191 : CompactRowOK 191 40 := ⟨
  0x5a705e34e0b7ea391b3f57eaa39a96a7d72eca2cdacb1109ac1b6aea31c5e0cd78dc021ec21ad526d5c6698b99513b9a466fc3354bcdec31ea784697f4d03d43064094eebb3953e543a8df19, 0x2fc00000112b41d0ec00000000f4000008b000000004f2740000017000110001f04c3500000000430003d094000002b000130000004400000490001305c6d04400000001840014c00000000000007c0020c0005c000002b22400074bf, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row192 : CompactRowOK 192 37 := ⟨
  0x2e967bed1acadb111c87e5e33a0b66b91f321917f5681f2f93d24dd45f87cd25406d9de057dcd15ea080425ee66668047524bec7f02cd5d725694aa8e6d9bb55cc81054f5fc9d, 0x2513c000000004c00000000002b0440000017000670001f0bc47000a300017000000003d04c1d00011000000006504c830001d000170ac11000002246b11c0018435124000000004c29000000001d1fc000003b07c1729c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row193 : CompactRowOK 193 41 := ⟨
  0x782963d0c21485a90b3f5af396cf141f349a331d737b4a7a6a80c60c8e9af0c18f1dcaf7a268df7b52790d4429a7ece98786f3a1f8caaaa01eb2b8cf305cd036c7a04c61fb318fd7478e5e1dcacb, 0x3040004c530000005c590000000043000a3094000006b0a40000000000000748b0f400254710001105c0007400000110bc0016425000130000000000000000449d00000000000441700000000000d4000000004c1f0001d000112fc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row194 : CompactRowOK 194 32 := ⟨
  0x63c6fe2a43df1c34cee1e3cc45dd56212bdd4779f23fe5ab65a8bc83295d5454a3ac49194c991dea4555f7843eb9f07c8ad5400ec39b219d0977b2fa93, 0xf400000170000022c650a400000000942b0004307c1d1840004c110f4b31ac25000000741700067000000ec6d0009d13c000001100013000000ac00000970740029c1f044530ec1322400000000002b28c1300000000002fc003042f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row195 : CompactRowOK 195 34 := ⟨
  0x2f1480213c4aef58813e51b47f13de7e4bc602f2ae0254881dcd517705fd9df23c4c2b19712756ae5b4269860e8d1831b523f3f0dc441370dc6aec18531aac30bb, 0x11124001b40000013044001c4000a41f0d4170002f000430442b094000001f0003b00049000002d400000130002500000000a705c1d10c0014c110006500000254000001d0000004c000000005c1f00059044000008305c0004cc111c6b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row196 : CompactRowOK 196 37 := ⟨
  0xdcca4d6a3775042063e2090683cb6952d06168e9ea82584516357f4a9388a33d6ab4a2e5f74a0257b983ec86391724854217e72891a9c2e77b1c680fd68695cce9bd7a80569eb, 0x2919c530002500000000000001113c6d0743d2240022c6104c3b0d4590440004c0000000000112b4290bc00000000001704c0000011000000744305c00000000bc6500000000000001f00000000130440000053000890440013c0000097, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row197 : CompactRowOK 197 38 := ⟨
  0xbd18674fb43391a6712f7e336a4cf42354b1edd4fc53af91d2ceae87657a8e2b7fc65f94a9e80afb36bb5cc1df9f4f23c2575144e03086f1920dc657419d2022528d559663867540d, 0xc5094000a40011c000d400000000bc000443b0940004c61000a7000000000005c11000a30002f000000447f0003b0ac130000007c1719c00000000448b1642905c00000000f40000000000131b40000000000000d42b0009500013000c5, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row198 : CompactRowOK 198 37 := ⟨
  0x1c3ede99f54e08709cc91b8f8dfd4525313c0b34ffda28b74700b31b43bb2d5b6f9aedbdf9dcf5a965b2b9507d0a8e6ca021e14068277ad79d38c9d46cf39a8366fee5447349b9, 0x710003d000000000000000044251acad28c11194000001704c000000010c2522c000001305c0000000000350000007c9d0000013c590bc710000019c00000130f41d044491fc00000000002b0001d04c0011c0009400000130001707c11, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row199 : CompactRowOK 199 39 := ⟨
  0xf5cc1b25b2c091153ebb5beed794dcd90f8fe9d5066319620e53c4c0fcc03c48167ca745d70c2422c8c512b339116bdd1fe0ecabf234754db7640bd22530b2c58b112cea597b0d589cb53, 0x31c002b400000170001d0a41f04c00044000006100013074000ec0025c00000430004f0007f14c000440007c0000011000350a41d000000003d000000000005c000000004c0000071044001aca72cc00124000ec2b0001f16411000470000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row200 : CompactRowOK 200 33 := ⟨
  0x1a29ebcf26101504cda18e2b514e56d14c52d718de496239a386acb768db802d35c9124ab687e5420bf8bb0eebd6f6fbbe1c05a1f5f1570762574882835aa4f, 0x1b4000001f00000000170742900067044950002f00065000130003500000000432241300000000000440005c000003d07c4f000830941300000000a70007f10c110002f000000ac3b2fc29044ad05c3d07c350009d00000000b50942f2540007c47, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row201 : CompactRowOK 201 35 := ⟨
  0xe136dee84368bbbc0e84ae685557b89d70dafae92e9b1645c29b8a9bc9023453ae86634a54d30d7d46a74a028ce5fdac8c6e9a457cdf1622db733bd23a301b7db2f05f, 0x445300000000000941305c000ac00044000001300000194000441f0000000047000171ac000bc7107400000250000004c0004497000292cc00000611b44910c5904c1105c0000000000130acc122c0020c0014c35000000ec000440004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row202 : CompactRowOK 202 42 := ⟨
  0xc092cc1cec4691aa36999d7750947e656d87c4f1e93f401768e858ceebd2584fa37432002dae5c9e6badc7a7c15a33fffbf991d76924373d5628292c14df3b6071f9431c36f44b6d7c8a9bded08ba9b8f, 0x9400000000006100000000000740005c290000007c670000004ca304497000000000007c0011c350002b1ac112cc0020c17000000440016425000000003d0001310c00000b50444905c00000110001f0000005c0013c0000000000000440000059, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row203 : CompactRowOK 203 39 := ⟨
  0x4834dcce53f4fc2e0f54cc18e321ada0632ddb26a7947bfa651693eea53a510a61d4eab00897a637afe72a33b055cabefd2ed192a8b08d539d6921841186db69350ab94432afb59bbb0945, 0xbc00000000000000000074002540004c9d0f40019c651b44f07c2500043000ad000000ec290001d00000000130bc000005305c11074002d4000007110c13000000442f000000000020c2912400000000941d164c50002b000000440000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row204 : CompactRowOK 204 44 := ⟨
  0xb560ca4a2457555d4151c6ed8968cdc4af2ad326cc31222124bb8c29b76ffa9b0eaabedb6a7907a138bde4a3e9d2283f901d4f28bc6881b4fcdbdc38339affd79da0836f60147ef2aa403124e7e36ccf7cfe3b3b1, 0x1ac00044000000005c000f40011c00124000bcad2cc3500000074001b4530ac0000000094000a41700011184000001325c3b044000000004c29000950000028c0000000000a70001704c1100000000000001d000130000031c001842b0000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row205 : CompactRowOK 205 40 := ⟨
  0x650d83693cf318107a241d5d5d70e90ae5ded6eb82d295610c40eafd154685dff5503f7f3f539a4d81c79be3ebcd92dd8a91db8351d941026b649dd18c6713ddf76fcf53c4376a31731d252d79, 0x1fc11000132240005c000001d000000004704417124670001d000111c43d00095000b5000000001f0000004c00000000009d0003514c1d0002b0a44300000000000001d044650000000011000290000007c0004c000006d000000003b25c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row206 : CompactRowOK 206 44 := ⟨
  0x1a34447c1a27eac2032c877dc8896bc90685e84d915792fd409faeda537a95bcee3d06870c5f8528ddf9d104b7e79e4a622e210bcee896304ae5caa989f713a728b613ed5749568adda1f2a1f8e6758da303055171, 0x1f0000000000000000006b05c000000004c000446505c4700013274110001f0000000061094002fc29224000ac130442f1640000000074250004722c000000000000000000000025c0013c000003d00013000b3000000007f05c1f0bc001c40000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row207 : CompactRowOK 207 35 := ⟨
  0x6d4c7e731993c99b65160f9599e01e6f3e702b17d88ff2df8529526cc8d416d1b6237b47ff9c3251dbd3109ad475126c6a04fb7101bce7f7052e71b31cb68e03784bef3, 0x49000110000028c2b0d48904c3b000001aca70000000017000430740000000184000d40004c0007429000000442505c0030400000110000004c1710c2900047000130001d044002cc0019c00044170001d04c000bc000004f05c0022c11000530ec3d2d400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row208 : CompactRowOK 208 36 := ⟨
  0x680b6a743e454b6444560aa18fd612b00a5214a17e0c464bbc64496fa6c46aa5c1c028f14c7d5bdfbb818f5480088fce734fb547687313e01c5ed974d08390894506dd4f8fb, 0x1b471000490001d04c00000000940004413164432fc8319c1107c2b000000000014c002b4002240005c0004c000441d00000274170002922c350004704c65000001842b04c00000000a4000003b00000000352d4000001104c00000950002f0001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row209 : CompactRowOK 209 38 := ⟨
  0x41d937d4b3168967f365b44b2c0bf3283087a1fd6325761cb36603b874472967217ee7ef68398196c6eef015b5442eebfb4c139c3445b21d72e293a58bc549c4252f7d6505c51e40251, 0x94591b4000000005c49194bf04443000001ac0000000000000000011cc10ac1d0a4350ec1128c000f4170001312411000000ac1704c00094a7314000d40011c001c40000000000000001d0001713c00000000002f000110000022c7f0001100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row210 : CompactRowOK 210 38 := ⟨
  0x5c138f70a71ec12691ccd849c821449e0a40da07cebbf0075b22fc73ae71c1e91c9f5303917a621eee3c28692e88bbb73d89174919c4b93b64ae1964afeaa5c9e06f7049373bacbbfb7, 0x7c9d000000000004c2520c430001d000a300011000c100000000000bc1f25c000440000000000000000010c0007c3b124171fc131842b1943d000110000031c000000019c1d164170002b07c9d094130000005cad0d44f04c0004400000002fc000bc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row211 : CompactRowOK 211 42 := ⟨
  0x1cdb14209a0ef74673cf7f65a497b35385b5f78cd42822c9a2d458a89caebc47591332ed55e164036436b8739061459491f657e133bc2e5394f4241eb67d08e53dd03630b800bca1dadd40d3c075df53d41, 0xd300000000000001100029074001b4000441319c1f000000000000000000000443b04c2b0000005c00000000f461314000a4001941d124000445900000000130002f0004700029000171fc6b000000001f1c40005c0009400000110ec53000610001d29c002cc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row212 : CompactRowOK 212 38 := ⟨
  0xc0eff40e5ca0c5c4afb23f7c84e038cab2bf0a6894f2cacadd470e43fb1d978e4d9a6c9748a194e0dcbbf07058425df1c3dbbf8e60caf54b72fd9b965f78f95c095b6ade563c9d0ed2f, 0x4f00000000c10002907c000001100013000250744907c6b04c00000000f40010c170ac4f314000000000000000a30001307c1131c00000490002b000110d41d19c2907c0004c00094a700000044130000000061164001c4000003d00000000002246510c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row213 : CompactRowOK 213 36 := ⟨
  0x2370a35c9bb79848b4e7444519f81624d4f330d2d98cda8abc07b3b10dddc21061ed76f8040f7302e2547f1899abc132864199fe0e1f79be4b98a73d86db0e1de35a0d05401f, 0xec11000170001314c00044000d4002d4000001d0bc8304c2909400000002b4000444705c000d40000025000000740031c1313c000007f0001f0ec110002b19c000bc002fc47000001b400000110000005c000ac1120c1300035254000004300000094000441d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row214 : CompactRowOK 214 38 := ⟨
  0x1867beb89c32c87debfa4d2a27bbcde59fe932504294d342cbe5debe16067c0524d40435b69f9111188f0d1b4dbf693ee0ed3683259b373e60166edc63bc5d8403a3c7a763fb8b71d803, 0xa4a304c3d0000000000000170001300000000110006d000c50741f0442f04c1711c0000000000130ac0007c1700000274b322c11000002fc130a4000000012417000110000007c000006b044c128c0007400000001941f224000f400000000002f0947100011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row215 : CompactRowOK 215 40 := ⟨
  0x118de1113bb795c4b2297c929a0f7945d7aacc8040dc2d5483bc1bdba19b41b41151d1dc3115056abf8ea5556295359583431a4958e078628161d382ba84c8386841a4006d789ed103ea84c9ec43, 0x530008319c1729c00000000001f0a4430001300000074001ac00254000009711cc71644f04c0005c11000000f4110743b00000000000006107c000003505c0004c0000000304b5000132b45900000194000002f09400000110001d1fc0005c002540000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row216 : CompactRowOK 216 36 := ⟨
  0x5edf1ea1e729c2d1c79dbc7079f9a93bc95be280cc6d524628d263fe104722da677423abb70a9f3a0f4f1ae2085b049f31f690a987c07d7d928ad4e3044f7a7339faa6d63817, 0x1d0001700000000000d411000130000014c110ac000000004c650000007447124350440000000000000001f22c4f0002f0000004c002b40005c000443d0ac0029c47000490740025c431ac6d04c000002b074350003b07c8304400000d30000004c672cc1731400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row217 : CompactRowOK 217 42 := ⟨
  0x130b5778b3679069145be40948ef7237a5ef17ace3a63b4adfddbcd66d62288be9144ef2907890776150c42bc8aa583f3e39f49bfca626d59d65364b3b9643d2d232e1c6292fc1c52cbf9ff6a0f1ad97e149, 0x1304400000000000004400000000f4001942b074000a46d0001107c170005312495000610940029c97000290000004c00000000000013c2504c001c400000170007f00000000531ac00044000002f0ac000001105c0007c25074c513c6700000000430000004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row218 : CompactRowOK 218 43 := ⟨
  0x144e8f861c88fbc4eead4d60cbcf8b7c7921abf2e7d8287bfad8702512aefa8c04ebca53f37f286bbcf01813c9de77e66755cf79e837346dbe211dac20a99e4b2bb3b76609e61733324a65dd80caa7e32ece200f, 0x224000441331c000007100017000002d4000bc1100061000130001d0440000000124000a42b19c2500000000000003b000000001128c2505c00000470000000000224000441f000000ec6d0001725c00000530bcd304c0005c00000ad04400000bf0000013cc7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row219 : CompactRowOK 219 36 := ⟨
  0x1038077459a0ee7acaeed54a72d8c7c9d2b070081ca9d2c47bc00caa412d7dfa6d35b27a7d282ff759d9019914d27521bb3d86681dd13c497e6e0f974146ada9d32fc05a8af8b, 0x2f094170f4290001f000000ac6b05c00074470d40020c0004c0019c4900000000110007f0941f164b30001100043000000000027413094000741122c0004c00124000440005c000d46d0ac000000004cd307c110000007400094890006500000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row220 : CompactRowOK 220 44 := ⟨
  0x2106a48ea367cda4c0a9c227779a633b778865531f2e376f5784e7abb96dcc6f348d1ca0009d3cdff0729b7edf257a1924037acf3cd458dc4780c5bda34673cee69d1519e8996c675c18c0de42376dece8cfbc0afdc5, 0x1d18400000000a44f04c000ecc10002f0001104c00000000000011c002cc8b00000000000002b0bc170ec000440007c130000005c002b43d000000447f000000002900000000592d41707c710d44314c000001113c1d000000000004400000001843b0002500000000002742f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row221 : CompactRowOK 221 43 := ⟨
  0x42197b3d566ac36d8b1e81ea9b3e0b3a41f6f3b93cb60f8957d39d54e83e2ebeb263b1e4f91353e6f63648155d367b47e9cd26d90210d51821f8092e5ebf22bac53ae09b9a85a87259c154708c32b3a4ac6b4cb9, 0x20c0000025000130006b13c000ec291c4a71b4110001f000ad05c0004400000130000005c000000000013000b50004722c0007c11000bf074250000010c00000001240027417000d3000000008919400000000000007453000130d42905c110000004c1d00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row222 : CompactRowOK 222 41 := ⟨
  0xa9b8f79332f1ea326837ef4601b4bd79b22f6e44368ddefd50b3211e759d0846eab5e18c4a39354ed8796243af43b823cd9980438a8d7a2759b0c4416255839900e2943e5ae6b3bfeb0679af8b00bbfd, 0x170002f0009507c6b0000019c000f411000000006104c000002f1fc000000012400000c50001104c000003d000000442b0003b07c4305c00000000006b000000001d04c590acb304465000c1000710001d0001f0000020c110d4000000000011000170005304c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row223 : CompactRowOK 223 46 := ⟨
  0x3f5d71f6511f47450e9ad38e6e5f051fe96dc18e5947865325428865a31479293d1c0b09e330e9e64b128e906c34337ffabe927418141911a4ddd4bf06fda3aab7eaf6d8bdb2acf46a7ead5efd499c0daafe859be5849c278bfb, 0xdf0a40000000000112744710c000000004413000000006d07c00000130004f000490bc000d40007c530002922c1d04c000000000000000c70002f0441d1ac1725c00000110001f0ac0000013000a30000000071000000f400000001640005c0000000000b50a4000000019c83, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row224 : CompactRowOK 224 39 := ⟨
  0x2579062aee1e5236d32c02d16d73af576fd8d6623bf44c37746e37a3b9787c3789d29c6d46ad25fcf0f01e4a73f48bb781bdb7947f3a989b3fa35df3caed38388718a7c30957572f788a97285, 0x1307c350443d0001725400000002fc2f1b41f0740000011000890000004cb3000430003b0000011c000ac25000000440014c0000029194000007f000d30741f000490f4000006d0a41104c1d0000004435000130006100000000000ec3d19c25000000000004c0037c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row225 : CompactRowOK 225 38 := ⟨
  0x44fdd9f61234c7e1cb8b00a7c6ab67b8c6919b70f628774636c4e5af86f9eaa017b3acd59bb94843a85a4e4589727492b2dc715eb803536e30371cc95d9d38971cd0c849de768cad27e6f, 0xc513c5900000094b3074170003b000ad28c000442910c00184710001f04c003041700000000110ac0013c2519417164000001d0000034c002d4130000014c1125c00000171b4000ec001fc0007c00000830000004c1110c00000000748b044a30002b0000011c130000037c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row226 : CompactRowOK 226 45 := ⟨
  0x11995f8cd77df17f75c430aace9ae1e3aa78c10507643fc3400869ebba73b435c6b62cfd4122817cb4d62595e7eeba55fd57f1d589770e88457868455682f444221b6c53a7f05d3285c1871295346c7ea0cba2ef62f540fd3, 0x5c2f04c252240013c11074000000031c0000013000490f41100000000000a453000112d400000000d46b0000029c2f04c000002b0740005c130440000000000001640007c2f14cbf0001119c0019400000000000004c000000005c000d4000000000017000130000000043, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row227 : CompactRowOK 227 44 := ⟨
  0x20762d6ac7834e762947fc7354d72359ec11c170c109c660e435f69adaecc2f9e852182a96e12b4e46a72c39bc3bf66e905c172b2d9de7915554f91cbe928c12676f768b9b72900c2a156cfdf0cf439d0dd67295e2de9, 0x38c1d000130001f0bc000000013c17000000000011c2904400000710ac000001328c0007c00000000449507400000000441f0ec00124bf09400000170d40010c00000673140007400000110002f22c13000000000007413000000440005c0030489000a70007f000df27400000000ece3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row228 : CompactRowOK 228 38 := ⟨
  0xb92319932b87c33fbae1c03ea025aab36e64a2277193debe1e14a8333f53211a2402c59fcca9e59e77d549cf7471fcb28696112fdc868f323b7965cd7f477eeaac95a4eb5d632207293ef, 0x9520c00000000f41111c170000013c0000013000710ec350006b07c000bc000941105c000002b000000000005c0004c000446d13c000741300059000000000029c3d05c000000030413044001c4000ac3b31c110a4000000014c000000025c3d0441704c6700029, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row229 : CompactRowOK 229 41 := ⟨
  0x86a1138c211d7d1d22463225c92bdfad95225d5833a1dd11d34780d16baf1d58e486ea8242feccf76142e83ddc304c416887574964e25bdede0be0a796f6ccbab881f97f59e6f8662edbb10505c7f1faf, 0x394b30000005c472246107c490002f000000440007435000831ac00000000000000013000000ac9505c2907c0019400000000f4110940007c0022c130001700097000000000010c0005c000444700013000711642f00025000000006505c000d42b0a411000000742500000000e3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row230 : CompactRowOK 230 45 := ⟨
  0x52a43adb66ee228225c2cbbdb108abc1fd79a58c41e3cca869e98e6961f68a4092c76fcafd914f5c158f934dcb16e374e67f3fd0d0457f862996ba42291403acef9184baaf2378092b81ebb767a9b1265edc871084bd12185, 0xbf274000a42b000a70000034c000000007c0004cc50000000025044132d41d00000044610bc00124001b400000000740005cad00000000130000005c110004f000000a4000ac00000531fc13044000008b0002504c00000000008937c0025c0016447000000442907c0039400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row231 : CompactRowOK 231 41 := ⟨
  0x113eb23e536593ce302358bc1e3b49dc13ed5b003be25047975b2f7b9fabe0485eeddebb1f12df8352cafa99686d220b4d7e9155d30557e7136dcb0601f9766ec41cdea0901ccdf3e24e47934fd412d097, 0x1114c13000003146b10c000000007c000a4170000004c003047f0d40013c592543d000001243b1b40031c11094000001307411000830a40000000000000001d00000000000000005c672fc00094350000014c2b0000007c000443d37c470ec00094110000000013000172b4000006b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row232 : CompactRowOK 232 39 := ⟨
  0x235f6c6f77e602c6e4f07e06938d5072499d266b64eda17aaf0b8fb84439531ff7323ca390f718d90d17fd7fe1b73560d4fa2fccdd16e9c42924ac9467cfc8a0869d422d559bd45dce1ae10625, 0x130001105c00000000f46704400000000000004c1f00000000c7000111240028c4f0001d07c1709400000000d400000131646111c00000bf0008b05c110a4000002f0003d0d4001c4000ac00074ad0001f0a40000013044000bc0014c4325c170003b34cc112411000e3074000001104c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row233 : CompactRowOK 233 48 := ⟨
  0x97bd0a0c6566d978fc6495370ee908a57f319c2321250af6610fb7ca9b2e9d6236f7d87d50b431a535d0533c8ef89c69058a7d7e820a7eb10f91857c92eb4ba806cf5c485326b095d87577e2cf7beff286265e1641d12126c1b330f6192ad, 0xe900000074000000010c1f0001104c0000000000891b4000002900000000000941d00000000111ac0004c9d05c1d000000000004c000001f05c00000000445900000314000000013c4700061000c100000000650d40007c2f00017000002541114c1338c0000000000e51fc130d400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row234 : CompactRowOK 234 41 := ⟨
  0x3195f348d7bdc384841e22e2fd17f28306509dada8193320f97dcfe3520970df13971adbd8daed426c6cb2f47e29c0c242c491da915113e68cee88233187ffebff5b665062cdc17679f9f6ee63ba64fd0b, 0x1105c00000000740027425000170ec491b4000001d2b40004c53000250000011c83044000ac590000028c8900017000b300011000000007f0ac0010c00094001c42f05c130000000000044350000007c59094000000031c00074430008304c000ac0005c8b39461044000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row235 : CompactRowOK 235 41 := ⟨
  0x46d3f756f1d834c5abf90dc29a2c1a056500e92482530b564b5708c4b67d84229ef8c290cecc11932541d80ca63c4414477038396c4951927a9b45b4251afe8b229fdc29d0f035f3aa0409e5abd98d1db7, 0x2500065000001241104c1f29c3b00011074130003d000000000000000314170440013c001841f0001110c0025c9d04c2b0000005c0007c250001d1b471000d304c000bc000ac3b0001300043000492d43d25400000170d4000440004c0000000000170001300000000b3000003a400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row236 : CompactRowOK 236 46 := ⟨
  0x2c7641e2e717b459c5b177aab6ba3e78728d4a170a00b37f27416588f5760c83d4d2eb01905111c8a6aba73e6056d6ace9f43fe294d5d16fce5370afecb48bb3d96eb86f379c4a9d12fd503ac0ad8d4abd4f350b27f44a47b4e1cb, 0x35044000000019c170008b1acc51fc000ac110002f000000a40000000000000001f000130000014c000ec470441d0000000000094c700000000000ac001acbf0006137c1100000074000004f2cc2b224000002905c000743d0bc0004400000000001300011000250004907c17000e916400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row237 : CompactRowOK 237 45 := ⟨
  0x4d30ffd9d06f354f5f49a31fbd86e014a36b79e4c4771d4fc2dfb7c7b5198f817b9ab2661e55a25a1be755ead11b3bdfb9ea01389720312d52ce00f820066eac4bf71e8fa2c14afee8341949f4d1abef7182c2f165d7872191, 0x1314c000ac00000430443b0d400000001947f00000000a705cb50a4130000031c1125c170003519c1d0940027400000001c4110000004c0004449000000002f04c0020c00254000000000011000000001f0001d00000000003041728c0007447000110000005c000a41100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row238 : CompactRowOK 238 49 := ⟨
  0x3f85056830ae8f2a91fad1729a1c5616923211918a030d29654c0dc99cf2f23e205ee5d7f8ac1429db91599be28db63fd97a500a634c454b859659345d87e9873cab31d19c72cf3bc789757dc1939d6e4e0e7b3314d46fec9b0005c66380b30549, 0x94b50d4000003d000130000014c1f000000002b20c110000005cb30001334c1f00000000001b44f0ac000000000000044710008b0006504c1d0001728c000000004400000000000004461000000000005ce304c00000000006d0bc1704c7f00000000590ec000ac9500000000250001100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row239 : CompactRowOK 239 43 := ⟨
  0xd1f2aa2bda8a519ef1f9d606ac9685fddefae02c3d91043a17acb6747210b0e3d3f0e6b47c134ffc64fed52f052269858ebb0041589950d57ee1fc8f61a9fe5baa6e8b367f598e0974ad01e1a7a582584ae7b3d32f, 0xef00013044000000010c3d00000000d3000000bc0004c1d0000016497000130001f000ad00000000000ec170001137c2507c00000110000014c2904c0019c002d4000001d0003d2240010c0013c1311c111240009400194e50bc000000020c111c46105c00000a310c00000170004716400000ef, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row240 : CompactRowOK 240 47 := ⟨
  0xb8efa0484fb757de266213e57b50814e6ec781c0b47d89755be5aa135b1b68c31917abb7595bf62e181593c342e368ee40056b354728596730ca4c65fb76698ce24d585ab75649914e5942a4b42824480ac8bb29170656bde27fb59853, 0x350449d074000003b044000001700065224000940007c0004c00000003140000000044000bc3d0a40004c00000000001d00000044430d40025c00000110002f0001f0006b0000013c1d000110003504c00000a72541d000000941719c000ec1f04c0004400000831fc00000000001f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row241 : CompactRowOK 241 44 := ⟨
  0x1806cd53ae48b3ac10d1207df1eaddd3f187586b6ac91914c37b11d18c95110781a72b3150e71d28b87f267ff74dd20524b26a904fd067f209f2a6ad61acb73848c9adc1946ce96c5d0571bc4d5d37daf7a66666fff8bed, 0x3c41d0006100000164250003d0bc350000000013000001245307c00000000000005c00000000008b0001f0440004c6529c47184ad31c000001d00011000e30a41305c11000000000013c00000170000000025000470000034c00000350443b000003a417074130a40028c8b0ac6b000001fc0007c9d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row242 : CompactRowOK 242 42 := ⟨
  0x2b63d7351779f00174b0a1bbc84129a6c3630966ee7d5c630afb7c4ca938cbcde5f771ca110e37b28867436e400173f51c1c737c8d391901aa18b219b7372a0a3b70c62d4f8975d50151e61c44dd26a402987b3, 0x940004c000a400000670740007c17000112fcdf16400000170000004c0013c000bc0011c0000097000290004300011000350ac1d000001fc1719c830ec59000110741314ce511c25044711840000000000000000007c000440029c13000001b4110003d000000a40000000000430002b04489, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row243 : CompactRowOK 243 50 := ⟨
  0x1b2083923da3feeed59f4b9481c2849d1f76764f049c96c4767890603be7100bd2198a9e24cea4ebb0070fe1f20a3381862f8187173e8b691c6fccb74d4c246541d0264819be0dd52f39d2c8c6b565f6337f07ab769fa78a4df1599b776793d839d48c5, 0x490000004c0000025000710000007c000001d000002540010c000bc1105c000003512400000000003d00025000002ccc104c0000000194d304c1f1fc172242913c00000110000000017000000ac00000002fc0004c000004319c0000000000251840000000044130a40027400000350ec25, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row244 : CompactRowOK 244 41 := ⟨
  0x5d38030ec1950ac2fba8398b2f82a688a06065efe41d6c95c5310c6d827d5b68597e2c98749bdff74e14b8a7c70caeead00c07e2064d4988df2d9d8c03f7ab385374a96350aa949dc8a93da237f0acfdad9, 0x7400044000000011c29000170f46b04c00000001b4000001704c00000000000014c2504400000e30001d34c000001f00000254000ec0005c002fc110000013c000a4a307413000351841f0008304c003a400194590948b2d40007c0012497000a7000110f4000940037cef0440007417000000bcc1, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row245 : CompactRowOK 245 42 := ⟨
  0x77f502a2ef9924decc521e7651e4122c3510d440f1b52f2fc8375e4443fe3b5d642d77d128d718a257c038327aa1b4efe38bf08c8775204c02bb85034b98a412bdfe779a01e4b74df5cb97d6c961e56e8d03481, 0x2b4000006104c11000490000000013000000002f13c3b0009d00000224000ac00044000001322c170442500013000003941d0ec6b00059000000001704c00000110bc29000b305c00000530001d00011124002b40020c00074c10001f05c0037c13000000f40019c113141f3c4000006504400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row246 : CompactRowOK 246 46 := ⟨
  0x7e759403ad32e8891d27d1b40d31ba2a8bd48a0f1adbdb8666045f6e47e8be74bdeb6688c400c97fbde259f49b5360f81b0b7efb2d3750f35649af956e6bb4d2cbaac753a5917b81b4e29cb374ea9b939c21a24676e7c26a9cb3aed, 0x1240007400000bf25c1305c470941d0bc2b00000000000000004c0000000000830000004c110bc0000089194000446d00029000000001313c000000010c000005907c0028c290003d0003b1fc5311c13000000741105c6b0000000000044000000000000254000ec000bc000a413044472d4000d400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row247 : CompactRowOK 247 39 := ⟨
  0x1295d6371da34d49fa6fe4b30821fab2309395782b0b6855c8a86d348bdff966d48118e143709a2a033053f3715347beef96e60195ae6e056471921aac9824924173c9fe71f498eaa276f130ba51, 0x448b0000010c000a400000e313cad274670440031c6b0003505c0004c001c4000bc000001707c0020cc10442b04c6100029074000002f124170000031447074e9000a7000000ec65094110000014c000001f04c000ac001b400000110740000000044ef04c2f05c000ac2900000000000001100059, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row248 : CompactRowOK 248 46 := ⟨
  0x106bb8f600239f496dd2bc6ebe1b45fde1b6e4fa8c3fa46c5fb95e338e22fdda74b7c9f16a1bb9c99e1a5716320e931e48fcfc237b16f8a4e562407ef3510012c3581d3d93760ec154b8699db1a5330f7ac817be84f787f8c6d84731, 0x224e30002504c000003d000000001710c8b0001107ce5000000002b000000003500000000c5000530002500000044670001700000044001ac1d000250009704cdf28c0007c3d0741704c710000034c110000005c7f000000ac0004cc70ec6707c001941300011000f105c000a4000001f07400000000002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row249 : CompactRowOK 249 43 := ⟨
  0x1bc8b3461d9a76c00d4b377a8233bd5bc276136b34fe752fd06b3ab242b655bc2c901ff55ccf4aef458cdc52fdd4af885f612f35ffa8bb191ec84b754cf310cb3ffc4a256f90afa420c57b76ddb5735d65f93291b023, 0xec000006d0440000000000e50d40005c000bc1d07c002b4b30001700000000000001d04c3d0004f184000002500011000000002b0006d10c1704c47124000f4c729c00000000006500000274530441f0000005c7f0bc61000590ac170001122c00000a32541d0442931413000002cc000002b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row250 : CompactRowOK 250 45 := ⟨
  0x246802a682a71239fde02432b78770d9746549ce79167ba5d5ca0da0d2602d1d6e6ec53c081724bb74571460c10f72242d4031ade21670a1973ab702e67128290fdb5919521cbfe6e081dad570b8fed01c14c4e0dabdd0bde993, 0x111946707c0005c00000471240004c00000350003b0008904400000000002507c00000df074e904c0000047000490ec13000950002b0001120c001840005c290004309400000b51ac170000014c1307c11000ef000250000038c3d1b40007c000d41100000000001c4132744f0000011c000000000049, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row251 : CompactRowOK 251 45 := ⟨
  0x3513cb0326dc9e75c4c80463ddde0f2611470d2d61d06321a3072ca8b78d098e2a0c4c1cb0ebfaef5c0943dbee1511290039ed4f1790b60b1954187bccf8c04c5bf3bb4c4d6a75eecaef24df24bd9a749d956f9d43454336e7d5, 0x3ec3d074130000005c430440004c000ec00000c700059000df000110000004c673a400224532d40005cb3074000001f000bf044170d4250000004c2b0442925c000001329c00074000000005c000006100000044000007f0003d3c4000000004ca3000000008939400000431ac170440000000000ad00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row252 : CompactRowOK 252 49 := ⟨
  0x414edda886fc1537baf9fcbeef377ef9914a862887546d01edbe86dc10df7c6be33a8663a4959ee7db35800b18323a5e56a82ea3b69ec927c2bc681ac7603edbfb5d879a3140fc9359842aea877eb7e594c565655005909271e42bf16e4268bb22e9, 0x2904c0022c0004400000670001125c000000004c0000000000001c4000441707c000003500000000290942b00000000000000000065044000002519c000ac0005c0038c0020c000000004c0014c1d0000010c0000013000171fcc1074b50000013c000a461000110ac0007ca70bc11000891b43d1640007400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row253 : CompactRowOK 253 40 := ⟨
  0x745eabbbd8ae64de8ceeda5da765125ff7bf2ee76f209ad560440b43cc41a6f09966bea0621f6a3bbde2d90372fced877e05a01f03124e8c59bb958f4628a3ec7a7ebfbdf22019da563d79e9eb6a77c9, 0x1242b0000004413074000004f0448b000130006b0003d184250003b07c1700000000530001d0000005c2b04c9d0009500000000e3044290bcb300011000000d4ef1c4000006b1240020c0005c00094e522cbf0ec000001f04c4700000074290941704c0000011000000ac4905c110003b000000d4fb07c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row254 : CompactRowOK 254 41 := ⟨
  0x9e2babfe339876693306bea2077e56de957c7f956946987fd0b771bbd66d061f05d5fafd6908d0111621971ee6647b20f3ae9c0645da1159ad0470fb454e11a79194f4896d76173107b97a08df4a9e27900f, 0x951c4ad0bce904c110000007c00000110000005c0000013000000006d0947f04413000000000011c0007c171640028c000f43b04c29194001241f000ef34c000001110c0039400000353c4170f4130000013c250001d00000000000a42f22c0000000074001946b0001129c000acb504467000000004f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row255 : CompactRowOK 255 47 := ⟨
  0xd1677bf3d86a0a33a658331969a69519d0700f8e4a2cb7eefd284425d0e3a84d2059939863901ac4b9d6a86180a7822fa0b850d676fbe6e378d05912f8e6260042960925cd0540ac343a226ac4bdf7db3d9bd92459b7a5735ac6258498bf, 0xc10740010c110001f0003b25c25000000000004c00000000d4000001704400000000000004c71000c50f40004c25164000d44705c0000000074610006d00011000f114c000004f37c1319400000a320c000009705c000440025400000000ec0007c000001d10c113a4290002b13c000441f1b40000013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row256 : CompactRowOK 256 53 := ⟨
  0x134cd5c2c12957fb53d5a04d178190ecde70adaf352c3eec599b26f219bed478a18a2c3052e3af6825f632d6f84e213c58dc22080951f8364f160cb97ee2529adaf3433e5e7209331bde9b7743adfe5d9c83993371c5470edae8a4547096085c5fdbc6e5737a9df108a01, 0xd4002b417000000006b000110000034c89074000002900000000610440004c002cc000000005c000000000000074250bc1300059044002740004c1d05c00000000ac000000000043000c704c000a4830003b0441307400000003a417000650004700029094110000004c0007c953ec6b19c000000034c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row257 : CompactRowOK 257 41 := ⟨
  0x1a0b7911da910d195940182317f51f24b07cd91c58b507d3a2bc48edee0aafbc4be0afad89dc5fbf165b795f59a482103669708bcd5c7cf2a5928e1f033838dfc1e8c611ab1c4dbfeb967b28fb679c2b7da11, 0x4041f00000000000749d0000000011094590a40004c1d14c001b47f0000000011000250d4ef124170002f19c6b0001f1843b2b417000bf13c97000a70003d0441d04c71000000002b0000007c0000029000c510c17000000447f2d40007c1d000000a4000001304400074001240038c0011c00000000f40004c65, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row258 : CompactRowOK 258 48 := ⟨
  0x28f29f4c69c4665a604b15c492e7494695d7cd8076cad6dc8602993238e6fa66713ef27dc8efd842328fc060ccdec0513840e26aef2ee95a59b740040687e384270c879720f59b8d783b924c8d3f29d288d482898f2d558c5be24b1fd70106969, 0x8b00011000000ac3b074000440005c2519c00000bf28c3d20c00044000002904c00224000d4000001f000003c465000b305c2b0001100043000471b40004c111640000000000000bc0034c0025c9505c3d000000440000000000170001d29cc10000007c000947104c1d00061044000ac00000130000031c2f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row259 : CompactRowOK 259 51 := ⟨
  0x4084f9074a1d0036b739bf661314ff48312275139303d768d4c83b3667531a480dcf6d317e3465e1c994963b560952c5228ead7ce48afc9355de5edfab71be96548e4c4a7ed004edd7cea8a8250f97b8ae136f1a9e61cceaf560e49814218b27d696675bfa2b1, 0x4905ce5044000a40004c000000014c00000ef0bc0000017000000440000000000170004704c001b467000890000004c3d000ad0440014c1704400000000bcc107c17000590ac4f0001300000000002fc0000000044000940004c6d0000000000000002d46b3ec00000000440007c2b000000000004c0040417, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row260 : CompactRowOK 260 48 := ⟨
  0x5569c2f936a8cefa3184fe765a36f6fa5bf55f69c2619c1b7bf0015b5aaf0fbdd8f9cc0104437e9c34aa15a5633424e3e972231323e6657603015e47dbe7a94bf7587c7b99b54d28a66fa21c53a771e3d5ca6feec81019838ae0901bbc03680ed, 0x4300011000130002f3bc110f400074472741f000351c48b0004f000f1000590000009400000000000000035000970000004c11124000001d2cc0004c0013c0010c670001d0002b0003b1c41700000000290000000000000650009d00000184350bc17044fb0003b04c00044000001d0ac0004c67000950000000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row261 : CompactRowOK 261 40 := ⟨
  0x585c7ace13a32ab66b9a63a520e5f6623ea84b00c50a30919216ff4c9ba038daa6f0779529c18e12a250adfa530a31d443d9ceb7c4808b03626084e2efb127463e6f4b77fb416b285fc87797cd8646fad, 0xc10f40014c0005c110000013c1d0a4130bcf100000000000440007c0022c83000133a4430000005c2f07ca329c53000350440005c250a40007411314890006504c000004910c2507c350a4001640000000044df0000007c00000000003d000830001100013000002cc11000bf0bc001ac71000b507c130003b28c0000053, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row262 : CompactRowOK 262 46 := ⟨
  0xa01fc4fab800c6a651f4bd25866c8fe490ca9dbc6602788c0d78b87d2eb36f75dd4e9100f5e93b9763968257d9b4b0a072526699207b1d3144972955c8c5a4f8680e3d2b5dcddcada5a3e348a989033b1cfc5099a35cc74dc445ecbab, 0x4c47000000acad0000025449000171fc0000013000000d400000c507400000610006d000591ac53000000001104c170ac1f094000443d00000000000000000089000292740007447000130d400044171949504c00000970000005c0000011074c70d40000011000430943b0ac130740000000125010bc000000005c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row263 : CompactRowOK 263 41 := ⟨
  0xa864e69cc028d5cf12af8f38ed47db51370f5d9d863109d847204eb5ddb4a004c2681d282af28ac91c569c8e5c0301a63f2c0486cd2e09d2046db4e9050ec8e10be6b4fa6c813fc1ec59f23e06ea74a5040fd, 0x1070ac00000000004304c000946b000000440005c00000001c4350744f3041709400000672d413000000441f37c2b22c47000ad000000001d0000007c290000005c00094c7000000007f00011000000000000013094fb05c1f000c50449d0004907429044950004f0bc9710c2b000b314d01044000a40004c000ec1138c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row264 : CompactRowOK 264 50 := ⟨
  0x1a9013c6a20aa62b6c6dbe4c1e986ae5caa8ac1372cd5b0d60a2002261c8a6d79ad99bad770bd5190b39e73ba269a518d76615b66536cdaf142440fc62dbfbd53376096856a3d488e8fc92b790dab3c81a21f50f4996b45407435d547a5b79032bbf889197, 0x2f0ac001c467224000006104c4f000000000007c131944737c1d0000000000000d3000170000004c6d1ac000442f094000d40025c8b074000000005c710002b07ca704c2f0440000000000000d4003bc3b00059000000002913c001b41d2fc00000000000005c13000000741f000110002f0000000011000000003d05c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row265 : CompactRowOK 265 47 := ⟨
  0x1e9406530a53044425923d2919c0ac5aba548236ce8ae6a4bee233c13cee180427c70a4b7e65f0136c3a50a5fcd4d6873c4238bcaa6ecbdfa9370f521e1e59678e8bd4053f78cd175c833b4d4d934e3a53944cc06113883c6f12de9d336ea3, 0x4cc7000a30441d0001f10c00000e529c0000013000000d43d0941f19c0011c11000000003b0ac00044172d44300000000000bc000001f04c0000000274000006b25c611b4003ec0005c13000250a400000a300000124e3044003c4000000005c000a41f00013000000441d000df04c110001f000c51ac001fd0722c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row266 : CompactRowOK 266 50 := ⟨
  0x37baf040ef2ff4ba74d681958d4516c337cdd7435eca11ce13cfc256d29ff608e9b645ae15b5f547d239ebc03789af438c171523c99de822e3f7e9d12b639885b372fbcf73e7491f1ce799df036073c18074c8f064ebcaecca812d7f4457dc7ee935e73747, 0x2b40004425000470740014c6504c17000c100000000000ec0020c00000490001f0001105c000000004c590003d000000001d00000000000000004c110002f074003ec0004c1738c29000b3000110001f10c00184d3044130000014c000000000000000671b4114040007c00044e510c13000002fc000ac000000041c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row267 : CompactRowOK 267 51 := ⟨
  0x56e650af971358b75b4777bf2fe569789ed383e2e00deb53ccfc7bc2edfa5d76dc68b8fb84745010ce44cfa6ffe13a2874c9c3594baa0781dd797a2ce09a2ddbdb7c942121c814dffd32ba0d78d76e17f508adecba09c5aae389920feca9491df397d0d951490f, 0x14c251c41d000490000000000000000000000017254890a4000000000000044000003d000c70002500013000000000004c7f000170ac25000e90001d0000028c000ec0004c1f0bc11000001941310c2914c0011c1f0008913c83000003942b1841100000000000001d0001105c00274490002b000b305c00044130ec0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row268 : CompactRowOK 268 53 := ⟨
  0x9b63de075a4b1008fce387e3ddb2a48b07a6f80319a2d0a2b43ebbd9a2ce8db4979d97c9f853b584b7d2b59d3b25680d08e66c66ca0837be3480a76d78f915300cd935bdea3960ac76281149f461851ffa7fb9fc0a93fa3d6da578e701e43cc9968b5f049a3b37a8137901, 0x6d0740004c00000b5000000a4000000007411000000001711c11000000002f38c0013c0029c00000c1000001646b05c00044000f4000006d0001318400000000001100000000250a4110d40004c170ec00000000005904c2505c1119ca300101000000000007400000131fc00000000a40031411000a70001f25c000004911c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row269 : CompactRowOK 269 45 := ⟨
  0x66b011391cb29a4895d2b3a340753cc5361f21fba994165ac7469555893060d781b57ca1941008ad486d3c8c2caf8d1219ee04b9a90e37db1762506c0913ab026d478620324bfaf16f04b14bc71a2d0bfe753e412f3e3aa15c4705, 0x10d0009d000002fc110f41322c0005c001c4111ac35000e90000005c002b447000000001f0ec7f0bc1d0001100000094002541f000b5074e504c4f04400000650003b04c11000000007100000000000009d22c0005c0004c00001010000005c1f000000d43d124530002b0bc110000004c432b417185070a4000000007c0005c000010d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row270 : CompactRowOK 270 46 := ⟨
  0x9c8e80e97d8e90a9a2d345daa35560e0a3a61ad56d0db62db110768d44ffd489c53b0691b038ed9a2c8482122fe142b996c0f0bbaaab0556c23c32444af4c04fd54b7137faacb1abe166c9a876dfff7e2a83c1819814d3943e4c575da9, 0x44003a400000000000020c2b0000004c3b0bc00094000000019cc700000000110ac000001f164001ac0004c430a41d1c40014c0000000304bf2541704c0028c000d44704cb334c110944300000164110003d0a42f0007f14c0005c00000a7274110000011c290006d00000000ef0000013c1704c1d000001946100017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row271 : CompactRowOK 271 48 := ⟨
  0x1188e02e84ef74249fc081d8be78192f69859203f2a7b12f40285c0c42db20f90e9315ba5c59d95ac08acc4bda0b6581bbf4f6aafc8b0ae67c2f51f5fa281c74c406b72fcd6e56c31ab3f29a6889cc14988c286a17dbe8cd15214d3cfe7a97d312d, 0x43c000440000000314000ac4307c13000250000005c973ec0000011000000740000000164000000014c110740034c000bc001241305c000000007c3b00000000000001104c250740020c000444700059000711b41707cdf18400000110bc2900000000e90001f00000094130004341c003041d0446b00000124000002504400074a7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row272 : CompactRowOK 272 51 := ⟨
  0x24aa36928d6836b67246928aa115b1687a62a663726f617a8681d16ed9d27abc1ef8963f7adb3382ea4464a5a114d5b4a7d167bf12aac4fa50d5c2b0d2155384070502ef372848a62eb91388f2520e5cb381f8ad745011a031650aead80721aca3254aa75833305, 0xf105c3d0002b0000013c002d4650000019c1f04400000170ac00000000948904c0025c000d40007400000000440007c0000000000000bc0031c0004c3d0a40005c110003b00000000bf10c1300000000ef13c1125400000170001f00000000490bc25000000001341c000446d0000004c710004734c0028c17000004342b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row273 : CompactRowOK 273 48 := ⟨
  0x2372c111d537d03b31c46446bc4cb834996669aeedc7c53cce526e3fa17d75990668a4af31d27982b6bd3a0c08753c85119e70ed10cd93615b9146f0b30196c26b8443e2630ffc329b7d5de865888075d857de978c39911eb9250793c83733033f5, 0x4904c831fc00000ad0000004400184000f4000001d11c000946504413000c5164350440004c710000000000000000001f0a400044000000005c25000110740020c133bc4f05c000000010c00074000002b0000019c0000000000ad05c130001f0000022400254f1044170003d184a707c13094b31ac000000000000000650bd0f0a425, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row274 : CompactRowOK 274 51 := ⟨
  0x4d7590204d50019850e77b5f79ef6f62fe65c73a4c41e6ed7ec8433bf24ef62cdfa9ea2e77d529c6fc75a96f267d318c6775c0568b024d4d2472495688c47770188c6ef6d023025c4a9b23d21669b7464a3f995bbbf63b072bbc0bb6325251aef498df737fbfdb5, 0xc1000000f4130001f0ac0038c1d28c0037c110000000000044000748b274000000004c0000017000430bc00044490000014c4f00011404001fc6d0000011c000ec0025c002cc0005c130002b0000000000000490d4c7000f1000253143d0ec1128c47000130446700000000000bc000000007c000001300000000834341104c0014c000002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row275 : CompactRowOK 275 49 := ⟨
  0x5307491f95d0b07770fc7eada31dcc770c4faa99aea21768455188fdbf0dd0c6c2bec52b347f0dec81878b9db32df4156e7d307b074b29a5cb22981bb81ac3f1f4694b28e9601a369f596b529701f6962b140b6b3a944030f29f8223faafa62bdfc662d, 0x350ac0010c000001d0441f000000003b0440000000000290003505c0034cef00011000000001300000394290bc002fc002d495124650001f1ac00044170001d11c001641f05c00000002b43525c250001100000000000000000011074130008b000710ec1305c1d1fc00000000bc000006728c004340004c0043c00000000ec13, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row276 : CompactRowOK 276 45 := ⟨
  0x403c2a023e88c47902f380d629eef45e76102f88e760af75c870b541c1fef212b5b9510dc7f538a24021ed44fc31b8f0058dd1e5eb1f2a95ed55142016cc0f90d1699b98660ed2588bc020f7e100e431bf6375456c66b3e27c35a79, 0x441d0bc3d05cb500011000c707c000001300000000000d45914c00000170a4002241129c7f0940005c610001d04c00000000440013cf104c001b42b0000005c0016465274000bc0007c000000038c710000004c000ec6700000000290940005c49000132fc000000005c1130413000c52b4000001f0002b000000d50f0004f0a40004449, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row277 : CompactRowOK 277 50 := ⟨
  0xc82c9d29ec3a0cfe0c44ac4428744c8da02806bec5faf901a9a165da7fc490314d8a8835dbd9200c0d3e781e9c9c4b77cb8b23ac51c1ae6842fb6abceeeab648dec7c099c87389cde4cbfe4bb818ab06c9fea17034434783238747c2e105cfac5e995d285e1, 0x11500017000000ec1d000000001f044290f4001640004400000000ac0007c97194000003b00017044830d400000000ac131ac2f000000a4000001305ca7000250003500000044000a4000001d3ed0700025000132747f0000014c1d0ec433a489000002cc0004c00000e511c7113c00044000002507c1d000000000010c1700000000000006d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row278 : CompactRowOK 278 56 := ⟨
  0x312dd7dfed58d65835c8735e36875390c265f7e92d55f6333d4e99869c5818cc212da0dc20fca9f27e7a8f68a98efdfd146c8d60eef0991c20566024634da811778c7351fbdc83abaed93d8b048223230a8bfbfd729ba46e7e01171a544204cea92ebac564625c44ae7811c53c9343401009, 0x25044171840029c000d411000000006700000000df000133041131c000008b000d30ac000a44907447000000000000013044b3000000000007c170440000000000000000005c000001f124470000000095074110000004c4f00025194ad000830000000000000170000004c00044000000004c53000001ac000001d044000ecdf45400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row279 : CompactRowOK 279 44 := ⟨
  0x8db964b567449b8ac80510b8352f20295b32e0ed3ba8f326aef0a4e834f32e5a403bd023dd0b79b804c75362ab7fa1a3e553ea9742a1e88b7b49e5c897240d78b42ed4129c8634efc969f03a37a64bd3961749ec5227a764f25, 0x110007f000000ac2f04c470003d0001110c1d254000003b0a417000890d40019c000740029c17000002d4000f4001240004400164003ec6528c001c41d00053094132fc0005c000001107c000bc0000000000250a400000003141104c89000000001122c000f417074000004f0ec000000011c000441d0009d0002f1fc170006d2d4670ad15, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row280 : CompactRowOK 280 49 := ⟨
  0x1e4c1e821e45bad405cab647ad62da342eb380f4ec4f56b314233f678cf6fb31305cbc90f2188fb984441ad78e72ec81ae424fb9205cc1b047a316c266b08d8612c70f017afa8e41f0ac6d1d5e1cf62e5dd22035743d1e0cc55b18520d5b2e1ee41e43f9, 0x164130006b0a4000002f04c4307c0020c61000000d40005c1d00000000e90441300000000113ec00000002cc00164000d4530007f074000f4130001f0000018497074130000034c0007c0037c0020c2b000470f41113ce3094000000000000000000d50d05c000441f00025074000001100000000004040004c170d400000113040016417, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row281 : CompactRowOK 281 46 := ⟨
  0x18539facd55081cf1190ccff7d5b92dffaa52e5fc571d7c7743a468dd1b4443c35c8d46e8da6bcd69a48b825f26ee271c995accdc5e50e6e582817135c9527bfe417793bafee493cdd0ccb62e4e980c020f64561880a42032bd712b63b7f, 0x4649d25c0000013000c531c2907c130001100000224ad000110946b07c0022c1314c003bc000f4430d4000001d000000000004429000000001d000671c42538c00000110006d04c290001f0440000000094b3000470000005c0000000124000f4130008b000a3000000010f0002b000000001304435000b5394130003d1941d0006b0ac1720d19, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row282 : CompactRowOK 282 53 := ⟨
  0x848510d0feb3416dc7c79e86f9b0aac7b4fc22041032c90fc3343418127ccd29f1c6c89978622376279826cc72275d4be2e663ab311c897fae51af4d8668360342f5aa6d6d9c1eb4dac700c94fd89fba4d36cd2e60f08fd3a3ae1ba1b22df620b6a043b25f6b0503de78d0e1, 0x10c000001100013000003ec2f0440000013000170000019c00000000006112417000250740004400000000000013c1d0f44705c112b4000bc1f000f100017124c7000000000004c000006107400000000bc000000005c110006d0000000029274e5404430000007c110940034c00000000a4a70000004c1d0002b13cbf28c000001137c170000012435, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row283 : CompactRowOK 283 49 := ⟨
  0x555f111b2ae81b502fa9d6d083740687ab375f9caa347ea554c188aff66f04153844d25e369ade966d091c03992fb54663504220789b5abc5afc2a2c9ab076c253a0d8bf0c90e9997ed6f92d5e24e7d3b84034180178ecffab031171a9e3b1cc663c0151, 0x11b2b4000007104ce31fc00000000004704c00000002d4110008b00000184000000004c000740004453000000002b0001105c3b20c000001f0bc000000004c6b04400000b307c0004c11094002fc610748900101000000ac3d044430000005c000006513c13000490001d0002b3bc6d0000005cc504c3d14c00000950001300025000000003b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row284 : CompactRowOK 284 59 := ⟨
  0x3e2d4aa53a19a39fafcee0ee1c5a697267b797c5d73907fa40578977820ac363663b10eb33b1c274824327cfdfe7df05795d2cd2bb8e37b39de4880d9caceb9988d6b7fefe6d005090f05e7a16d71087efd284333f3c94b8d6c9f1486a1e45f8ed0608af3d9ce475f27aac4eb38af7383e87300dccafe16e5, 0x13c00000000000000013044000ac000d459001070000005c000442500000000002b42b00013000d30008300000394003a4003041107c1d0bc170a400044000000004c00000000743d0004904c000bc6d0006b0003b000000000000000000000006700011000590008314c000001d0001707c000a43504c004540005c000001300000000113c400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row285 : CompactRowOK 285 49 := ⟨
  0xac674216bb249ccde9d3e087684652102f431380ea43cb217f772427954d5a83fac074a08850c1276028971cf7cf9a6912b110d3c7218b57961a952b6a4416a2a52ec53fc4760838023755b02d7cecc6486c838c3857081e2d537da280a0d5bde6972b5f, 0xac1d000002247107cc105cb510c000001d000000001107ce929c0028c000000000000000130446131c170007f000110006b07c0005c4f0bc00074000a5010ec1104ce325400094000000010c49000000000000000074170445322c4f000110001f0000004c00000251fc00000170000025c00000001942911c00094000ac0007400000000d41116507, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row286 : CompactRowOK 286 54 := ⟨
  0x2e76082d25f6f2fdec4a93850777041d9061c21a16d981bd2714c7cfec6836c74ce3a375d9036b50bd642fe3a73b2f7c77f5c63e596ed8eb86928237504a7082513c4b4b38cfe05c41d77392bf83bbe0cef3c2698d33cd949bd99808fff835e586033fe5aaddfaf9dffe9293a7c9b, 0x274002cc17000110bc13000df0000005c6d11c0004c290940004400000650001100000000430001300029000000004928ca70ac000000000000000000000007c890000034c4f05c670d4130bc9d0a41100017000001c400074001fc000940000000000e504c000000000000000e914c2b00000074001ac13044000003541cbf045192240010c000000005c1f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row287 : CompactRowOK 287 50 := ⟨
  0x1aa7d5e1a582aa12109c9feabdaf4a15f2f8e302177b99dc8ab088aae0cbb3fe5e047f3d6454c58cff077b687e6e170a5d5c4acb8b78a936e8eb96fe92bd549091e84816a4f6ba11fbf8cd753951c07660030779e199b09a8a703f9f75c098f3dd64e03895b9f, 0x2f0001104c171240022c1f04c1d0a40000000000430000000000044001b4132cc000003b314170001f000000000011d0d0009700011000000003504c00044170000020c130bc1d16429000bf1acb500000000000446114c00000000941700013000000001f0440000071000250001d0a4ad13cb310c000000004c000440046c651fcef31400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row288 : CompactRowOK 288 49 := ⟨
  0x1e076c3c9213b1630f8a2ac83ba271475a49bfd93de5a95fbbbd86b8b2cea425e9f4ddbede25d030098402e2fa1a73fb6a8dbcf34fbfdef1071e4a6884e19c3c80c77b82df043c68974586f930a0c85c9c12d9615acd1b1e3aba8d450033e6e32145e2e53, 0x1b417000a30740007c2525400000000443d0004f0ac000d41700000000003ec130000005c000a4110002b194610ec0011c1d0448907c0037cc10a41743c13000000000000000000000440022c35000000002507c0038c001846705ca700000044130001f41cc70003d0005900000000ef0000004c00000b5000000440004c000001f074001c42505c2f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row289 : CompactRowOK 289 46 := ⟨
  0x13f2ac0039fad2bafc0ac047479b4ad94574f755ef5ab73e43cbc207772cc1d17241aa857df691eac05121b89b5f8a8417804f42658c1abd96bd335fa2900cc62836dcc6aa3d8d2c21cafd9238dcd5221dea69c19d1d1e5d7c6982f0e77bd, 0x446519c0022c1307400000003040004c002cc000a40000000044f1000003a4170010d0001f10c350007f00061000000746507c0014c590f40034c130000031c170002f2d42b0004f1b411000002fc470001100000094950002b0d4000001f00017044000007f0943b1c40020c4f224000002f04ca70001d000490441307ce50000000000000530bc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row290 : CompactRowOK 290 53 := ⟨
  0xa04ad8a82f24d99c6b1513f330677691b674e68f02a5a9f661d780ebef3b43101b68a58a3caae889ab44462db43acf06d4d9603d4bcf15e8e0c53833135ddd5afcf014b5af5c3a3cd7083b781c66ab55087a69e345f649456f3f93c46348e83e3f86ab54ae1fb65796e1b34c3, 0x941f25cf104c00000000000004c17000111242900000074000ed0d0006b000000000020c000f4002b46d0001111d0f1641f000000ec0000000094130000010c1d3bc8b0001300000094000001d0000005c00044000004f000000001105c0004c000000037c00000b5224000443b0000019c1305c530a4fb0001d07c1334cbf09400000350bc000000007ce300011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row291 : CompactRowOK 291 52 := ⟨
  0xb475e71c702c8e9bb3bdd1f2633006386cf18dab0d8eacd80d73bd92822b12d73aec8094a2f55fc27678e91ad89a3645c14fc56f6af4aaf3814d16022ccc5d0f8fc2aff401d670bc644c6d2f0b31f869b8b8e91c72754594ee87e54d87d9f9c2484f773f41bd53e092d9f, 0x4c000000011c1700000304000006514c0020c0007467044950000004c89000001650f000290ac250d40000071000000441d05c490ecc504c00000a32741d2b400044000001f0000004425000a7000970000005c004540004400404613c49500000000000ac000002f00017000130001107c000d41319c11000000008b0001f00000074000000028c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row292 : CompactRowOK 292 51 := ⟨
  0xc678a31b158b1930e45b6eb43582513d98c24cf2996381ab91bdfa1edaa3a97bdcacddae7cd82e0a3b95660ccb97041c14c185dbe47ae163ea758cc99fdbd13bd11c6040f9d371bfb7147a406d44e1b5f4f439d16c2647fa2c2a8c618da5f7dc0e34a875883a546ad, 0x47434351ac1104c003140005c000a4000003d07c110000004c000ec0019c1105c2937c0039400000250002b00000000610007f124000d411304253a4000000007c0005c7120c0010c290005300017000000003b0000000013074000002918400044000002f000430442b00000000170ec0014cb304c00074bf22cc707c001b4003bc350000004c000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row293 : CompactRowOK 293 51 := ⟨
  0x11be8202928dfaac074e5e5ee20cd198afde7dca81f4d39807d693df6b2f88ccb5a28725e2de09e24aaf287f4fba9677aaceb9961a0ef8bd385ffdac7de5dfb131a92b203eb92ec4baafcad29a77e2d0502919966fdf5f22748465a46e34bbaa5b8f2a524283e78871, 0x1250001704c110ac4f274000440043c000d49707400000130f4170ac4307c951fc001c41700011000000000038c6122c2f0a459000110003b0001f04c1d00000000470ac0000000454650740031c00044000004f000000004925c170d45300000000000011900013000000000034c1100025000ad20c0013c000000010c00000110000004c0011c0019c5900013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row294 : CompactRowOK 294 47 := ⟨
  0x7fa8129b735ac057842651078a4285528e5ad94eb8b0dfa3134bf9bb2ab16ea225eb5d7e3bcec492835956dba8041ae4d8d020ff17c88b965aaf2492b405587321a27ae587a07564aba7204254b6500bb64f63e0dbe1ece6bbd702a3638cfb6cd, 0x890001f000000ac00044c5000430001704c003c41f000000002505c29194001ac000000020c004042504c1d000000a417124c104c4f0001105c00000b54541f00011000000ac7f000df000650d400000131ac000ece50743d0bc000441f11c000940000000000001b51b0441f1c4430ace905c11000000000038c001640004c00074000940004ca7000002b411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row295 : CompactRowOK 295 54 := ⟨
  0x52ac0ffbadfa34f846655044c8d6f5a9d58e6bd243289a222c6bae7d64f6648e75ebd3493f69d149dcaf786ca89defb35acecdd36675aefef92d130a6ea018c064ce8afbdb9b557e41080f7209ecc0236aeaee3f0713c9b37c997c8ebf87b742f69cd9c745df64ad557e98497b2bcf, 0x74000003d0010714c0004c1f00049044fb000000000025c0013c000002b194430f4b3000000001107425000000001314c170ac000000011cc5000002fc290000010c000001d00017000a704c71000c70a4170ec0007d1904447000000f41300000044000009d04c950bc1700000164000ec1100000000000440000000074000000010c00000003ec1113c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row296 : CompactRowOK 296 49 := ⟨
  0x1a708c90496f386b2eb40419be34c7ba0fd648b60abad2dab4429e3fa882547098b2ea6136486e7dfa9ffa6a9f6e2b4a4c37abef67dac3cc9bc75deb9ed7c943780864e91824287c2a84451c27ae379665d969adda4e6ea4ff2025daafc901483687159025, 0x2900000000000000005c1d000490ac0000000000003948b3bc00000250ec000002f0007f04c000f4290000004c00454002243507c47000111ac3b000670a4000000005c002cc110000005c000bc0007c2546400000000006100000000000451b0001704c2f000112fcad1ac530001d0003b2240009413044000001f0d4132d4c705c83000250006d28c1d164c1, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row297 : CompactRowOK 297 45 := ⟨
  0xb6e854a89bbdd1aebb4765fae76ae01b789cd221f40465bb51940ddec4f678a213f3fafd6aeebd4b79b8eb463200f0f0f7b61fadf2753fbc70d3065373295282fd68686c33fa2fc69832147b9cd552c510c0bee38cfd83a0714b4e137, 0x1104c2f000530000013c11000000f4670a42b0000038ce90bc00000130000005c110d4951841310c0007c9d094001b4d30001d000002fc3b3c4c50d4000000019c1704c6b0000010c3d00011000df07425000490441307c171951b0000004c293ec000001741c3d25c8900000000000000011c0020c1f1ac2b13c0004453000590000004425074000bc130000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row298 : CompactRowOK 298 57 := ⟨
  0x25fea5bc1565fb4deaf915b124db7ac7f255181868444ceead1348c717fcc706278c643746165e761349b9148f7a45930de06a848280c6afda74516cdd6d36e118b46a014627ca1968acb0f8abc56aa4403221a729e6b39ba7ae1a3d0e6342ace043e3769ccdddc916fbcf9ca80bd48401ef7c9d107, 0x34c490001700011000002d40007c0019c0004c0010c000447100013074000442b000c119417000000f400000000007f0450d0000004c000740000119394000002922c00000000000004c00184ef0ec0028c17404650004f2fc00094000000000011000e907c9500017044000004904c1d0000007c002cc00274290bcc704cc10000022c000004700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row299 : CompactRowOK 299 56 := ⟨
  0x28efb7fccd96b2e7c198a9b60de78910f6fbd21ecf76f0d5d1df479e4b50d83cbe802db5a324de0fcc51d30fe6729ea9b6d565b247f34a536a1e9377caf98f7e87f98e9f971c4627e00af36589ce2ba9b4ea52cb6e47debad5ca8b8c3769eefee4ec6f7f06ae38fce9c9d9f7e3da2ca4bdbd467, 0x7400000df094000440005c0000089044830002b1b40007c000940000000000000449725400000000ac1d19400000000000004c000bc000449d094000000000000000004041343c6d46c4905c350f4130ac11000000006b04400000001641f00013000000ac000000004c3b05c4900011000f1000000002f0000004c8b000354941700000000110001d0001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row300 : CompactRowOK 300 56 := ⟨
  0x3a91b4810693c3ddc206cea037192b9ff5c12498f5914ba3709e39ca142715516f59097020b8f51e276a1a47de8e7b2c9f43af5e66645406917a4b9627e0fde3a32f872959ceb3da3b2c68ab26cc736108521bb9079565eb98867bfbbc362442929a5c81a0518e802a036dd122a72452c4460df, 0xc5000b31fc350440000071000000000005c003ec6138c00000c12b4171b40004459074000940007c0000013000000000014c0005c0007c000442b00013000002241100049000252d4290ec670f4a7000001b4170000000013000000000005c1307c000009525c1d0443d000002b4000a4110001d0008300000000000940005c53224290d4ef0009d04400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row301 : CompactRowOK 301 52 := ⟨
  0x179281a79e67254181b1ea22f20c82147841b6554d43a4f90c6040d9173c9fc12ac0de01773eb2ef970cc43597f3f346e9186f61717289dcf61e494a81dea365629a513c4cf385250bf8e10af4afbe514d1ff2933497ecc0868d344c907b0fcc6fb7b61279c7fb19b005121, 0x1307c00000003a4000010d0001111c000001d05c59000000f40014d010002907c67000970bc1122c2b05c0028c000740011cc5000000f400000000bc2b0005904c001841100000000e50001713c0034cc70006704c110001d0002500013000110000038c1d0003b2d45305c2904c3d0000013c47000000441f2cc004940000000000000000000011124130004300000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row302 : CompactRowOK 302 49 := ⟨
  0xc0aaaf94266663684a225174a816c19b26706832a59466ca288e277e18a814390a3d7937450dafacb3b08580dccbc18e4ec3483d58742b7366915194761e66c9fbe265390013172260884217e548ec887d477496e3b87190f63cbf91e341a874836b4dae99, 0xdf3143504c000001700000001071ac610940000000000110007f0d41d43c00254f129c6734c000000005c000003b00000044001c4000003d04c6d000000000005c112fc00000250001711c13000ef0001f0ac5304c00000000440010c0022c2f194110003b0002b000710949711c1f07400045150002f1ac00494000a4250740031c1700000164a3000000450704c2900000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row303 : CompactRowOK 303 58 := ⟨
  0x16b8b66cb70637c36601c0ed5ca8a3807394a70082568d47dc40cdafab006c89bd06655cd79ddbfcff57a4174697234bd6b5d111a245e0de2069519278a563ceb31b3bfc65af969d80c6d02578c9e042ba1df5cb6eaf7881e09130c5108e85be26a2361af5e6a3988b5e4287dd853b38ab6e4d44900d6ac9, 0x39483000000743507c610000013c8b0ac1d124001ac11000951640000000000000a400000130ec43000c50000019413044170001f000530002b05c00000470441307c00000fb000112d4c70002b0009d05c250f4000000000089000130000000095000000001d00101000350a411000173c400000130447f0006b00000000130000011c00000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row304 : CompactRowOK 304 57 := ⟨
  0x172ba50e9047f7757d1d157d3d26ce148c668a796b0f279dc226b26e7045b55bcae3dc1729c54e46e99cbf4f8ae450f8c517bf15c9b088b8111c047bb7d4d3268fa002209a49670720ea188f4ebab01ea2fdc2e78e9caa522791cde758aae6f75f2691dba7a2546bb38e47e52675b6cf2830f77ecd93, 0x741100017184c10ec00000001641300017000113a4000004f11c4304425074130000025c000002b000350001d094170000034c11000000000004c00000000003b000000005305c000002f000a32240005c000007104c0007c00000470001100065000000450738c00000000000020d2507413000000f4350002b0001331c000a4000000007cef1b40000071000114642f2fca7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row305 : CompactRowOK 305 56 := ⟨
  0x178fa05be0f8601daa53cc8b5e854d14ebe8ed879c8111b314432a95b8f52f7af3bf1e04ea4e78342488285857a163009fb40fa2535d3772200bf7b33e841ae6bbb2534a72671a86d622532abfe43c118a37cf98f9a51c6fa23dcff4fa2de78b674d45d1de05182317ec6e2ede2d1390d9cad005, 0x2907c13000000001d28c00000001fc00274000440005c00000000440004c3b25c0005c0000029000530441f124350000000000000002cc0004c25000000001d13c0005c00000000001f434114545912400000000bc3d0ec170001d1b40019c003a4df0a4111c4130009734c0000000000000000004429000001648b0440000000000890001f2b400000b3044fb0006d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row306 : CompactRowOK 306 48 := ⟨
  0x1ecf8c2796171f51e2ba0b179b72e0b30c1baa0d4bfe71f8fe9f17e16e1e0bfbd948de29c6389603dbb29dbfc9b9047fa98f66b4ecf305fbb9cc8887e32575235c909248b11b1260a341228f7eee3129f9eaa995ccdbc3dc203f71027e015f05d6d97cf, 0x1d09447124e50bd1b1c417000130ac000005307c000441310c003c41d000000a44f2fc0011c6104c000001704400194671ac001fc110bc250010d37c000000000000000130001d00000094000bc1100000000003040005c0000029254a70440043c9d000a3000001b4130002505c490008b00000000000f4170bc1f00000044000a43504c6120c00000470003b000111244f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row307 : CompactRowOK 307 58 := ⟨
  0x6615b28cf0b090cd319e17f6a0a7e6f8acb974bb26d0989de299c20c9cbd8830805892b882f18362cca2b68b865325576820f162b396e3655515ed80a72cc5dd8447ef37c1407eba81149ac6d56c7007abbcbfcc4c75b3dbc82fa16641e8317a1918025a61928b67dca59fdb71bd9aec4f65bfa1afe75607, 0x133000001ac1f00017074002d4000002540400000000441d000000009d1fcc504c00094000004304d070000016400000000001d0ec00044001ac0004c3d0d41d0002f07c00000110000000017000000440043c000000016425000002b4650441f0000019cb52242904449000170011900035000000ac3d34c110002904cc11840000000000000bc710003b0d40000000000000001d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row308 : CompactRowOK 308 58 := ⟨
  0x969345c4bf83b55b0d65c09930b51800df5b46e271aa8c68a271fb5dac61c900e5f40b435f0f341cd2cadc44a73a9404e3e43b9537dd81cdc8809c19122eca2ea0520a9412f5c0b040246db11a93729e81cd36db8c18d7884a573fda5a777571f429fbb1ef0e987720cb02e03d383e2d014996ac10a1523b, 0x4c000444f3bc0007c2b000001ac170ec0022c13000004340005c49044130ac00000000000029c00074650441305c000001f00000000000f4000000038c493ec0016400044000ac3b04c000000005c1f00013000000000020c0005c00000000bc0000097000e9274bf0000031c130000010c61044a70bc0046c7f000110001300049000000940004c000001f0d400000004cc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row309 : CompactRowOK 309 55 := ⟨
  0x4580615a4ade774e9cf68c5e382cb8da09ad50d9df2b919af81472d02f842a95980faffea24233fcba70482a28e4e33d13bf8d58f8e2d3aad56d71a043a7783623bc5321743e4ab2ead8f25c31e67550004f56752a97deb869f2d08d00f021cd8b4c5ce5d498bc1a9146e6ba14af8f82f603, 0x441d0ac00254170ec00000530000004c0038c0007c000f4111b4000004305c00000000003b194000a4170450f074f128c6714c000000000000074000001310c0005c1f0440004c000000000000254000004f0f42f3bc00404110940000000000110a41d000000000005cc5094003940000013000290d4000003b0440004c430000020c6d2240022c000001105cbf074004cc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row310 : CompactRowOK 310 49 := ⟨
  0x9bca63057d5ac6716a9d929cd83f48de4afdf129ca7a51551585c63c68842e06b96b37b541c96150758efdb4281697992f70ab24cbd46970c7e001c4dc8672a77d8c2a83c33b8529eabf79aa75a789286f99a1e2baf53e7f0e9b4ca2a12508e0c588b946223, 0x44df45413184fb0007f13c000001700011000000ac1d04c000441700000000290009d1b41d19400000000ac001240000017304130f4000000000017000a72b41d0440007c710a4002541139443000d3000490002b0000000013000000002f0000019c0041c0014c2504c1d0000037c3d434000ec000001d0001113c3505c470a4f10007f04ca300000001151b41f0000018411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row311 : CompactRowOK 311 52 := ⟨
  0x2a9f4d0bb5f8a61e62740ecef96299206f38ac7393ab2641fbe1a8c0ca947effdfada82e115a30c858faa95366f18b50038e6932d115b722e3c5791507205fbd9f0edb0d53370167af5f0a078500359185f97239537d1f3cd43be668b95c43020fff31937e78de71a1774f8f, 0x4dcc500000000590001f000000001d00011000970ac000008300000000252cc710000005c002744904c1100000000c70441319c0007c1d10c000002f00025001250001700000000000001305c000d46b0944707c1d1c400304000444f25c5900013000110001722413000000000000000274000445309429000432fc000002f07c4f0001305cd31640043c11254000001f05d330008304d37, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row312 : CompactRowOK 312 55 := ⟨
  0xc84fdbb7db283fd473c21c662e098018652d6b42c106d25e1e096e00b3e414303c4e38c1256a8ff1c0d3af17db0c77aa087dd2fbc98b3f3243ec4f2cc88ed2af2a030551903c1ddd3007569ff95aa8f01800e8c8970641fc193378c0bee6dcb5297e38618549dbcb87ba794f41dcffacab35, 0x43000000000000000044002b5010743d094000008b0001300029000000746b0ac4700000464001c4000446705c00000000002b000000000005c11000000001f0a4e90445928cfb000000f47f1940004c17000d325c2931c0004c4f000110acef10c1d0ec00001150000004c2f0001d05c0004ce300000000000000000061000000d4df0bc132cc002d400000250002905c0028c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row313 : CompactRowOK 313 50 := ⟨
  0x25ef576d6618d4197df9c06a34d30a6c29a88679aeb1968b608768c9da0a0e341e4fa5aad9975b0a1ff29aeefff5c7fdfcc8ef240f43f6d2c640e51def908eec864547a094591fc773c4b872dd4a9de09c6345f51f9af582ea8f9e306e568cb6361c7f1a3364c275, 0x139000000742b05c000000014c3d29c110000011c1f00119194000ac2f3a507000110a43b00000044000f4671647f04c1f0002f2551b0001100000000173041f04413000001840005c1d38c00000c50941100000000001ac1d0ac000ec2904c0000083094000003d04c0000000001012b40004400000000ec0004c00254002240005c1d000530940034c0022c43000003c4004dc13, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row314 : CompactRowOK 314 59 := ⟨
  0x8392b42327b885d0b8023617dc299c98c175304207145d1e67b3f8d60bdd68f216e233865ed5e40c12caa23ea11ca4b1d86149e9143cfc0e82b06a3547876a6c1049a05fb54463271e211b885053171a61226feca7995d92751566047f17b5bb7b7ffd81fd8e914abc6c771f11faf904fe5d90648acba3bddaa17, 0x2b25c1f04400000130d400000170bc000004f1941d000e516400000000450d000000012504c110f51b0ac00000ad37c1f0001d000000442505c00184000a46d000000003d00000000000000007c0000013000a30003500011000130740007c00000b50000014c0029c61000250001105c9d00000000c50a47100017000000000000000000e50443520c000a4000011904c2f4e400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row315 : CompactRowOK 315 55 := ⟨
  0x241a6f29cea5de4e38d1a37ff0e6bec18f7c7463afdec9572e76c975ede59fbf808714f0f55b35717368cad7338429314a5f10483805c485cd37b8ff99639b014005313b0ecf2488ca432b5ae131886bfcef42d3110ea6404d0af9289e638109144a6db1ab1ff75afaeb33d9d4b9957fe026f, 0x43000000f4000000004435094001942b0001f1b4c70bc1300047044290000012443000000ac0005c13000000006b0005909413000110011543c4f0440007c35000250001d04c972fc1700000000001c41d0000004400000000d48919c00000170004304425000fb38c000010700053000832cc00000000000007c130001105c0010c0004c111c4001240005c0025c002b400000000001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row316 : CompactRowOK 316 51 := ⟨
  0x954f73f14ee9f2d56da7f20f8d4035897d0809d01fcffbea00b8acf47d63a5a1ece75507655168019368d9e906f47a1751d41d4c1423e7343e113098a78b3ca5f44350a0bdfa539574726818b904ddf556c896d06ab51adb78148d3bc2a57915cea27ee4c917e46e0571, 0x3d00025000000003b05cbf46c000002928c000002522c111647f04c000010104400000130006119c000741710ca711c00000000bc0004c29194c707c00000350ecdf000ef044000002f094001b41100013000001840005c0007c491c4000ec110746b0000031495000110000004c250002b0a4004341300017044000000029c1d00025000000001f00000224e9074430bc00044000005900011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row317 : CompactRowOK 317 54 := ⟨
  0x2eccd0553e8be665ad8e8bdd0e219ff805a8c0da28a4557573ec1c60386415d0eefcb97bcb92eb479d8a57f1a5d76b9c362236fe2bd1c3285feed4aae23f1daec500774bf1e4ce41457ea9ee0122aace36012496ab9ea5200daf1197833b5a706a51f3dfb68b730f21b37947467ac1b39, 0x4f4000000000000000e50001d000003040038c1328c2b05c110001d09400000ef0002f19c9d04c003ec110ac00000531ac11000650000005c2f41c0020c000003504c11000b307c610000000000124b50a4000003b07c000001104c954644f3a4a305c0004c000ac0000000304000749d0001107c253c400000170000014c000001f11c1713c250008b000d30d43d0010f0002b044000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row318 : CompactRowOK 318 60 := ⟨
  0x388b231f0122f6463a264bc352afeda9cfb96a3c6c6cd15c7713016b0700c2529354446446395a566a1f871391ddbf32e22b8068d378b0d47e755b8a2e5e5ec679fc07c4b7f5854ca4479565bf93eb9f5bbe7151fd25b9049191576387dee862222a4d188a79d4e38008edb6bde17875603b1822625f3e0f0421a27041, 0x1704c000a40000000000170002f00011000000007f000430748919c131b4830000000000000c70001111c0004c6b000000002b13c00000a704400000350a40007c17000250000004c3d3940011cf10001d04400000000000014c0000000000000ecad0a4000bc00274000741346c00000110013325c00094000003b4540004d250440005c3d0000004c1109400000170000011c0000061, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row319 : CompactRowOK 319 60 := ⟨
  0x52090af0633a3b07f7edf0d4a6860889db038541b8bd7a1a97f5424be84bd39c13dd56fc287a65c58e22664c7bd20c1bb273402d728f087567884caa76be228f945c9771f4aabc4bf4f5f84b606da8ca3934ca22e6f4a00c4e0148a8648ea64d4b1389039cb8ab2a345b3820bf40f4b9150842efa5ac4c50ddf66bd955, 0x950001100089000000f4110741313c00000002cc2500017000000008b000132d46537c00000e3000001850d0ac000006b0000013c1d0000014c000440000101000430001300000000670000007c170000000011000490a46d000170000004c4714c000440000000000b30ac0025c00000130003b000004940007c17074e90000000107194000001f0001d0d4130000029c170942b04400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row320 : CompactRowOK 320 50 := ⟨
  0x1514729e304404b953ddaa57c6e232619c5d9fd45c262cfd8dccdd4430918f2546a8b1b71211a8095baea85a4fa64ae5deb95ebcc04e3f76cec9e1adea79048a5c48100a4cf5f2071bd62e5ec537a7b2d6793f52b3d06e7347d872f7fb1342784e4b4dc6ae18a0aa5, 0xbc1700000164350001d0004f04c2b00071044000000005c1f27400044000002900000000001b44304c002b40009400000590a411074c50000005c003ec0014c0000000074670001f43c3b22c2b0441311c7f094d3000000004f05c000001137c003941f000110001328c490001d000000008907c2b0440000061194130000013d371c400254130001d000b51fc00044003bc1f11d0d314a7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row321 : CompactRowOK 321 52 := ⟨
  0x48df8927668c84bc3ae6e99e382a6068c98e3a152ff8a86b6c2ecc86a5015322f879fe42bbf0b7296702b415f29a9785883556019b1065286ff359ae76d8c2dcf21a7fc978e3bc7ecf6694600d87625ad39b753044b5e1d3022265be43eb6147faab1c853176f4f7d11b95bbf, 0x40417000000ec00000000008300017184650011925c11000130742b11c000000004c2507c1d000e91b4000001105cdf13c1f0943d22cb3000000d41300011001152fc0005c11000b50002929c1310c00000000003500013000000ed2507c00001332746b000003bc2507459000110f40004c2f044000001d000000000000047000d34e400000ad07c250f4000000005c530002b31c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row322 : CompactRowOK 322 57 := ⟨
  0x3ff2023cff8a549fbd33d5b3c0df29d83d761b2c09162a362f9e9f1fa2e4534704562cea4c1057af6215be55b2d49137aab48072011747b36da309a60bc442337dc10051574a8f31e9ecc08201e81bdcdbeb06ce68814da4529d1fece0af51a9718749f41dd5c73638d7506ab14fa6ac95ca1492db739b, 0x610000022425044130002f38c1107c13000292743b10c0043c1700000000110bc00000001c41d0451b000f11b449000171ac00074000001119c2b0941704c0000000000ad0000000000000000002f0a400044170000010c000440004cc7074000002904c00000000001f194df000000004900013000000ac1f0744f000171641100000000000f489044291fc0000000094000004900000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row323 : CompactRowOK 323 58 := ⟨
  0x9106c1185badaf5cffb32d8fca23ab167e06982f006478ddb87a500e44824a6e8eb866e8923cf1e226ffae60c19494d550c51c164f4e2b842dbb5f61892a0fbd96597c3916ebfa25ae59dccdfde8945f72f9f3e5b257b46711c74f8250c96529e8e1169c538820ed5cf79e919f54d553a3d1a8a247dadd55e1, 0x111946725c003c44f0001d000000bc8b0000020d0730400044b511c132544300000000bf000a30005307c29000131fc000006b00000000130001f04435000170a4000001d124e90001704c00434e3000e5000110000000000000000000005c00000110001307c00000110001d000000ac000013728d19094000004f0a43b0000005c1300011000350001d04c17000003bd3d0006504400000670002b09400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row324 : CompactRowOK 324 55 := ⟨
  0x322f99dcf49a1aad0dc8c32f326375badae396fa99f59100bb65a102f11481cbc25a3b4693e14635ccdc7fbc304f5211c0c5e796ac746607913facc4b847680d735662dae72f15f3265ea37e56b9efcee32f46c5bd2c248b7b06f195fde96b2ad5f5138d17155df243cecf54942e31aaafab45, 0x1c43d4540010c002b413000001fc00000170444907c1d000b304c0038c3d000594041f0002f0004719c003ec000446b494250ec000002b22c000002f0001304400000430000005c001fcd311c1d07c3504c00000000000004489000000000029c0004400000001b40005d0f0bc130ec0018400044a341c00075390940007c000000000000000000003b0011b000e53044704c1105c000000007c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row325 : CompactRowOK 325 50 := ⟨
  0x65061044d7425917c47ca297a03ed432d7fcaaac3305a1161df89f1cc06365a49806a2a61a82abc83540951c4401900c27313226e426d8db4779dd24ecdd9ce8f25dd99ddbefe8245f902a079cb530398a1b67eedcab667add3226d57f937030282d39f70b692f107, 0xd449254590740000013274003ec000001100013000250f447000170002b0a400044000000004c8b10c2f3c41f04c0007417184001b43525c2500017000ef1c40004c110008900000124000003519400044000000020c0014c0011ce300000184e5000001ac132b443044490942b00115044000001d00000000d32cc6504c530d400164000000019c110f40000000000130a41720c002d43b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row326 : CompactRowOK 326 64 := ⟨
  0x1e0d5395dd237593f859497276502f53943a70c13514be4ebe6dac52547a2fc10408a6a5d7e4e5dedb4854c78f126754f92620db764100ce97ea6898b3693665544669ce202a967e806c748688367be657adafca38b319f9580c7a1bb978b962c8566d6901fc659856ea91aff3783ebd5e01f81e90febab9d5d5f413413b631ef2573d1935a9, 0x5c9d00000000000a400000001c42b04c000001f00000044002fc0000067184000001f00047000a3000000001d044e9000531b519000490ac1d0953300000000000bc7f05c3d04c11314350002504413000000001d0002f0001700000000001ac0000017000000440004c00000ad00000000003c4000000005d0d0001d044df094004f42f04c3b0000000000000000445922c35000000441f00017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row327 : CompactRowOK 327 47 := ⟨
  0x299050f78fb377c313de8f24e5a9ea6b414c994e544b2919c69a0d22e27370e0bc1c79ca97d11b62b90052f70ac2e0cbb105d984c7118aacec1aa879b6aa9c085bd5db761fac92c32ddbeb870b8a137d218b46785f3cfe41be8367d31959990d96157, 0xf40039400000000002905c0014c61000431c467000130001d29c000009700000000112b4000000005c2b0440000095000134cc6d14c6507c0004c0009400000170bc00074b30009d000170011b10c000000011c1107c130a43d000ef04400074b5000000001f0006504c0029c49044d304c253a4a3044350008b000000a4000001f05c130bc11304000004f04d252fc3507c2920c3b0740041c612cc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row328 : CompactRowOK 328 60 := ⟨
  0x91029af69f10a4a58c87521fddcd4da5496777fde555f47963d04d0b1eb579aa339443c474d4f35ccdd3c4d89f003ba1a4c0812150569def86deb23c86d3644410ddf62bedd9bce98e9b16162ec2fdc4f58daeaa75e20b4ead8896cb4f40a9efff5275bbd55e92fec28d1c3da6e2304fe68ebbe27bd93a4086fb726274f, 0x43c110000000017001190ac250000014cc705c430001d404001c4000002504c00000000440028c0004d15314000bc00000000441710c83224000440000000074000010d000e900017000000741f4dc0000025000000a4590bc6b1940004c0014c4f00011000000006d0003b0000019ca70003510c170001d0001304400000490000011c11000530940004c17000fb0000000101000f10000007c0000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row329 : CompactRowOK 329 55 := ⟨
  0x10ba922d49fd7e1149699b824af81ed25f6f7123814b32e33166e6a23f35b3a419c923d00b7f772cea8d729c59f4e1a46b2ee32fb6acd07243496b9938a849e1f8cd811262410448206f052b7f6ab64c2b6a5e0d23e8f60fcbe011c3a399e0f72e23a7c5093bbffa25fe218543b97ada1fdd403, 0x67074490000004c0000000094000445904c951fc83044000006100133074000011b1ac3d0002b000b50001d00011000000004f07c4314c9d05c000000004c000bc29000004dc0004c490000025c0005c0007c8337c434e4110bc1305c0000000000b33050f1b4002fcfb124470000005c0038c1300025044000003d05c002d40000000000353a411000000ac7f07c59044c705c00000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row330 : CompactRowOK 330 62 := ⟨
  0x338831dc492aaa99dbc6cc845b5deb0706abb988a1ae02ac3b851ac55138e8cb8e06cac3bd82778b24b4b38716e5f7565d551466961e18b97ad49221bc05b5a3bbefb9e61c657a9d748e02dd1ac1c6fd8c0a874c04f2454e5cf65b6e66dffa96ce704c82d8b16204b236747ee26bc1b3e48b7f13f8ff454ffe0cc1cdd97a07897281, 0x1100000184290000000000000000003b12400000130f4430002907c6b0000029cbf0001d000130ac7f0004f0000004c000743d0000000000044002b4000002b05c292240000000254ef000134e41d1ac00044250007105c0019d250001d00119000000440007c350ac0000000000590000022c0007c2505c0012411000000000005c110000014c0019cdf00029184000001f044000000011c59, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row331 : CompactRowOK 331 51 := ⟨
  0x40694fd83b30e2ba802cfc3e94ebf3075c3460cd4ba80c2acf739a096be8405a0af12dc05fa11249112e48aa2a3faf09138c8ce3e47b0cf462717b758a211621a3aabf1f64aa70e5db3afe725048c2d4b33bf30901fde704096e09eb6b33b66149bc21e1fcda319e80d0bb, 0x14b00013000000001d0007f0ac0000000094110005304c2f0d400000110004304ce50aca307c00000712ccc5000000a41307c974dc65000000ec13000c1000000000000000000250003d2d41100013000000000020c000002534c2f000110002b07c004541111c6d0001d4f42905c00434000bc1300011000a7274000000007c0046c5905c672541d000003c45305c3b00029074113bc003ec6541cc12fd3304c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row332 : CompactRowOK 332 57 := ⟨
  0x801177f794409882d2ac2f8235c0fd09a1cdd653e440f6ede73ab68f348d01b863a0c4c06f1da9b30a5cccd64db8a9006b8aafb9373e2f6c8de45b4f7206932348efc2d15bc9ab5b5aa679fe26f3295433ba73949571848d027458e45a37154e27d272cad6f64e917b2e759819066c01f6a95d1ae829c25, 0x170a4000004707c0000000074000d4490bc001ac000001f04c00044a334c0004c17044a70ec650d4710a46d0001700000000b304c110003d00000045390002f000000ec1d13c001ac00000e30000000000000000000004c0000035000004f41f00000000113bc29000970444705c1f2540004c3541c00000250ec0000101000000bc8b05c652cc00074000000004c8905d0f31c000443b0001d00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row333 : CompactRowOK 333 57 := ⟨
  0xb2f0fd1a0824d95fb62ce69db9f5c0d7cdfc58249b3397d6fac0f020d00f7f59f094f884abc0406ab97715284b33ba4c895d6d240529edaae504728234c0ed41d2ff1e32e2c4cafdc9f15fe297d12c2dd92033de2fa1170fe7e2c5a7cb3626a455cde32beee98de87b00ad17d53bec6743b1ca6b5247fc7, 0xad0ac00000c500000000000000004c00000b50442500000074290001107c1310c000002500125000000446d07d151c4003c4002240005c000000004c00000290745904c6b12400000fb0443d00000000000a4ad0d40011c1f00000000df404131b4110004f27400000a30000005c0004cc1044001fc1f05c11194250002b10c000002f000000ece30001104c2905c00000000002b00013000e50000011d4b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row334 : CompactRowOK 334 59 := ⟨
  0x2e53492812f8ee7ae79d7242ee9e701aab67a64aaf80659d26548fbc793cf958f0fc3eb1024fc6b15b5e59096dcc6af735741e8c06d4b9c3e3dd974b04fef94d8761b67ec38f9b4310e494153a03c4527135d80c0873058c39b685922fe2f0973ed9f7c331bef0bf163f90317617f5c81c7be9fb613d529b55009ca5, 0x4641d07c11000003c497000003a4003bc1700000000614dc0000000044b5074430f40004c250442f000000001d04c8300017124000000000000000170441f000430000000061000250000000000044351fc29000954f42f04400000132b417000000006704c29000001c4350002f07c650001d0001731cb504c590000000011000c50000011c002fc0007c000007f000130ec0037c17000110ac970001d0000049400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row335 : CompactRowOK 335 51 := ⟨
  0xda66e5d346aa78d1026aa3366f92a6bdf9b6200380d42a08059f320cd525fd8b8d06548e5e99c665f95c3fa022320fbbbcbbe2ddf4eb5a0f0ef5843d0c0cbf7f7fe36e43279d165e0f67c6787ae1867ff3c657994760c1ffa8365b753b7e17e3d5ad8719b23a2b2cea8479, 0x1ac00000000008304c000bc00000000001307c1100000000000011b000004e42519c6d0a4a711c000004f044130001d3941722c6b0002f224003141704c000003b0941120c2b04c003c41d0001f0000000067000000446d0000004c000a41728c490007f000710003d4cd19000003ec2b0a50d0448b13c0007c890bc00000170001d0002b254000006109465404110003504c000003b0a4002744f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row336 : CompactRowOK 336 66 := ⟨
  0x106c0891eae5122c19f02b942c8b50e69a45e7cebdaee04dc1adf9c4792ded4bf0aed987002c316c12780e65088dfe88e24635f87c82755dc523a7b1785c43103179fca7baca7a2f86ac0826340ece2105da761ac19fb1aec44fbca6ee3aae8fedd573bd4ca695da69fda93109eeee4e51416ae8470ace20aac624f614381ecae1738c467a7c37ff2542c9, 0x110001700000000000001f000352cc0009453000ad0006704c00044000000000000044000000020ca7000490000000000044130000007c000740005c0000000000000000000000000000444f000000ac13000c7000114346d094352fce3000003051504c890742f000000440041c0000000124000000011c9525c1305c000746507c43000110a40005c53000e90d42546c000000037c000f46b000000450f05c0004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row337 : CompactRowOK 337 55 := ⟨
  0xebd022137ed5c87a925122d2ca8b83ed1c2aeccf88fa8ef93c28d37f7ad0bf8829ae8b87a76c840fa5069e6ec605625a143659fbed4c9a713be3c1f4a0f82a8c0b5f93bbdc3db003246480568737d96a3e2c913d3bf8600d1fb7ec299d5a58384e73d4667aa9803362124278e5c6235941069a5, 0x15122435184000742f19c1100000094c704c0007459000c511c1313c0005c2910c1100000000001ac110001300000074000000004c0007d3d124000002b1644300000045010a41f05d070bc3d0000000000044000943b0001d0001100053000004940007c00074002b4170007104465000000003b044a700025000000000043c470d40022c3d04d372740034c0000000074e31640000000000132d4000001119c0011c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row338 : CompactRowOK 338 56 := ⟨
  0x238d57b27ef0351145baed96ec0f91d94573632b7ea378967ac71b92d6d9f195dcee823670ccd4404b59dd4b4dd84840061328b96d0e14c7456c78e9988680e1d544e3f13d99de57ce8894484179701022d6cdfdab51391ca7c602fd53c0a7f4f7d921a518db6bd381e5e905985049f1fd6fd4e93a85, 0x2b0f40028c0039400000170940025c0013c000002b1b400074292b400000171ac4922ce9000bf0001f0442904cc100011074001c400000ef000000f4430ad3311c110d42f00013000611b4110000025413000000001f000000f45313c1d0000000000000000a400124000001704cfb000590bc1f044b30000000000044000000013cbf000000001d04cc70000005c290002b52c000453900083000131640025c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row339 : CompactRowOK 339 54 := ⟨
  0xfde7f1ff381ab3df3aaa7396281abb0080d9da0db892debe22ecb71a63fa3436d021b87d9d4d15e90a7a89afac9913404b5d68c19c02ba27ad20c8fa972f64d603e08ead52da350f1205bd4290d99d68d6e6434b7ca41407857b1c284fa96865613dbcf90420e59d1b18cdf6964b425728f, 0x2946413044002244722c000440005c1f0ec00000130bc0000000094110746700000000170009d11cb30001f0ec2b0001300000000611c400000000a495000e51fc0005c00074000f48b00011000170004f124130440007c000004300000000000001d0000007c000002b1c41305d0129c000948334c00000593c4430450700013000000941105c35000130004752c0005c1f0ace3000001240028c000bc2900000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row340 : CompactRowOK 340 66 := ⟨
  0x4f1eb3d82e837aecfd76fbd76ffc9054c72eca9630487b4f840f599e9204aef2fd540431bbaeb9f3fa5bb61a3743ba36c2d9adff698fa6bcc33da0ec4bdb0515c74d6afbf0af3a0f7038a99086bfb471411639d0c39f4ec09e12a763c23733805a29ed45d55cc04c52ede7f035024f2e575d60eaa2db259cc5f82570d0f05d1cc78ad9e5f12c90e40a07b7, 0x304000ac00000c51b4110000005c6720c00074130007f094fb1841f000130000046c00000000000000000000590002b000002cc000000007c00000000006d00000000000440005c000001f04c00000bf434170bc110f4001640000000044c14dc002d49d0001d04c000002b045150941307400044000000010c0014c9700000094130a4000440005c0037c00000830001d13cfb05c470bc0000065000133a40000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row341 : CompactRowOK 341 54 := ⟨
  0x1e1d3d72b542fb94398af7eb1ed3af03dc056f88dd94fbe8d2756983a7cbb68cf0589949465da3743212e7c440b584af2fac7381785a685a6a69e8bcbae2ae34f52862a0ee71a33640f1057c2b490a83feabdfc66dc03b4024fa7169133ea3094290c46c6a5c806cbf3569de5f193649cad5, 0x19c00044131ac29494590f4004f4000013305c000001d000b5000ef0442b0ec000bc002b4000000005c65000004340004c0018471001070946d04c000000000000074e50a4110ac001241707c000441d4548b37c0010c9d07c000ac0004400000000f4001fc13000971c4001ac00001390d43b05c1107c1d000000010f0001131c00314000001f52c002241700013124002cc29074000002b0000000000544531ac0007400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row342 : CompactRowOK 342 57 := ⟨
  0xe94f77f527abc82c15ceb79f18f6d85e6bd31f16982c4efce81e1a4932837e3f8cbb917b6047628feb39e65367aa78f152b768517489c1eb922bd6decadcaaefec82e91ccd29fc369b640ff8a5254dc5979fb20f982ca809e8aafedffc02a64020eb2555cea43f2c838a9b4dc7a188e6795394ca9be20e39, 0x35000130000013c17044000002500000000430001329c000bc112fc13000b500011000ad000000a41f3044f00000094110000028ce90000004cfb0003b000000002500095000170001104c350a40012411000170000043c2b3bc00000f1000001ac00164131c48900011074000002b0000040443124171944f07411494000000000000044d3000000002904c00164000013307c3b04417544000001313c2f00047, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row343 : CompactRowOK 343 61 := ⟨
  0xd30f54961e90ee71e2d076acda88a45ada0f873e6ef8447c9c4132fe50f8cc4740e410e6c82573f05a3aff58023b7a66777b4a36adbc795c1d0d23e416f069f5454b2c6b812c88a14ce410beaef10054855842675aa7d232f3f03ce3ec11c50d5384357d9a5a7f204ef95c332d248018ee20fec6a063c8083e9a74eef9e74e28f, 0x1d000610000000089094000001f00035000000001746413124000000007400000130003d000000003b0441700000000bf0004304c2b4dc00000000001f0009d0003d000250003b13c002cc17000000007f00000314c704c6b044000002900061000000002511c0041d0d00011164530742904c000441f000ad000000003b124002d4130442b00000000bf2253d05c0000000000e319400000170740046411304b33c449, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row344 : CompactRowOK 344 55 := ⟨
  0x89db97d5e93e9c74fd802998743a2b5a929120b75708511f73008aeb07fa2b117115ada1344d60f4b73fa32a1ea5d4e4ab573904b3730864f0ff75d64adb6d4a917a777096b82b5650b4aa99de0a2d5064198be21671ffd3c197a0a86f75685fd727c61e948a869effa1c85eead07b67f788d0a5, 0x110001311c000a4000002b05c003140029c000004f000130001114c1f00000000004046d0bc0011ca30442507c17074001c4110000019c3522c0046c13000003a40014c11000004e4610001f0743b0006b0d400000000000004c1d00011000e309400000002540019c7112429000d300000044830001f52c0025c170001127400074000d4130f40000000000000006d0000005c530442f5440043c000ad0104c7f0ec3d04429, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row345 : CompactRowOK 345 60 := ⟨
  0xeee1c95b08b8932630b1e3904f916a03da56f72b95b183b479539dad3f86fadc69af40e4ff1e36e9e8af9a3b390fc8e2313180ccec4ccde7ce01a90690243a003bdb5fdaffdc6a75827ebaa4ad4323c1598d084bfdc46f3a61a1cb55567442e50277fbca8595d3631a60d55f2ed0e6be56cd7cfab70fb51d94d7a50ef4275, 0x2500000000110004300017304000000000000000134dc1722c000006d46c130440043400094000000031c171841d04400000000ac0007cef04c000a4b519400000000003539400000110bc8305c290000013c1307d150001722c610ac00001330005307c0004c1110cc10949d28c0004c490007f0006b0bc1105c002b40000000000001b4c50003b0a4c70000009400044002d40000000044000001307400000000003b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row346 : CompactRowOK 346 61 := ⟨
  0x26929007467a58236d3be4de7a1fc651b3d1069c6c53f2375ef877f8efa9c1012a2b4e2d674eb58aa9aab7dd81bb851d370cb245a20184154ba375bb3708c7c9d65c07af48b9c91145e799267d33bfd45976b95d9a5d14ee614e7066271b654db616a399a62cdc8f1daacf90a52100e502061599d4f0e15331d405eae45e6957d5, 0x4c0010c110001d0001f00017394000000019c000bc17000000000049400094000001d10c004e400194001c42f04c000002b0001f454130008b000110000000061000290002b0010104c1d044000000043cd304c0029c0000017074000005300071000130453d224350006b000000442f0001f41c0000047000ef05c001b4fb0000004c353c47f0ac0000025000000ec1f05c4f00000044970003d05c2500011000830000000013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row347 : CompactRowOK 347 64 := ⟨
  0x15d7ae2d5965277935225588e3e90919358cb4a603b674b077c0f974b87a90603bfe416fbcdc16294fe13b154d94445bc8d270ddbaf0bb7543d4abd1c5d6b438abea2565b93a4650bcdeeefedb156a1f9327e58f5b3ed3bdc4d22d78cbb0e17b28cee7044831fd131e759db68a1223b88f5574e9040d726ed8f94e8b95cc65117d505ed9b5f1fb1, 0x15b00000000530742b05ca32cc350001134c471942900025000132fc2b000950001d0001f00000000110940014c00074670000011c0037c000440010c00000110000022413000000f40005c9d000000001131400000170010d0acc71c46b0000004c0000000254000001104c00000001b4000d400000000000007c00000000004f074492241300137544000001700000000000947f0001304400000000a40004c1114d5b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row348 : CompactRowOK 348 61 := ⟨
  0x4e33d7780ea544e803f6509628a9984b41cae36adfb468d3db71e50f375852395a764518a32bfb1ac93d593224810c58d440d2c0f6d966fa79836e01f246b500df4e787925511ee18e4d5bca55cb1d45cfbbca0018773064c1173bfa3ec829b1ea20296a4ebb59fcfc02bce9643819d01d4f9ef654ddc7a773ff2cb405364de9cf, 0xa34641f0003b1641d00017000610001100000000b30001104c3d0d42f0acf10002907d0707400000002b417000001941d00000000000004311c00000000009d00000000133a4111240029d3d05c000741f000000000005c0052c1d0a40007c0000000224000d40004c0031400000110003d0000000011454000001f04c0000000000673bc13000590451943c001240020c110003b000000a41305c3534c6d4e40041c2f304000001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row349 : CompactRowOK 349 62 := ⟨
  0xd07dfd40a7e2bd8f1d5df0bbc7d1ccc21ea8c311bf84f0c5714d2af6cdbce5eb1582762f4f0b3b9838346852e37af3d42a787fadcfb4aa0fbd853e1fcceaffcf7714501e2af6618886f7181cde1649948008efd02746160036d3dbcbd4283fc516e961cd2d3651a6bc0c8ebd02264387b3b2f262fa7896711d47ca7e192a91aa9ad3c5, 0x574292d43d0ac1d05c4909400000e907c000bc114cc000004f22c1100000000000f4c5000000000005d1b37cc70ac00000130440000000000000000007c00000250003b0440014c0005c130001d18400094430000005c97000000443d04c471640000000000000001f3ec2b000b319c0000000000110740004c00000002544704c000741f0940013c350440000000000001b4a728c1105cbf000000008b25c1d000000d40056c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row350 : CompactRowOK 350 56 := ⟨
  0x6c1e19c722088b708380690f598026b79742ee9d4c87a1fe4171ebd26b795bdafda358bc040f9f803152e159167fccd032da97e0418d75a8ed122258e55b8f988049907a5fac21aef069ce4ed5b4a89ad9ff69774f9d81d60793d7c473cfd9d63206ba72575ade38fa4087955af3a22705b1ca51ec505, 0x1941100013000b546c1f0000005c13000250442b00000000000442f2541d000002b417000f10f44313c0007400454290001107c8b0000020c00001250003b31c0004413094e31fcbf0010700071000000002b000000001319c00000110ec5904c65000530010d00025000000a4000001f05c130742f000000002b044000f42911c1d000001b4170000014c004053300017000000443b04c001ac4f07400094c70bc0057411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row351 : CompactRowOK 351 63 := ⟨
  0x31539116a73b3841710fa3c07af2f7d119e54ad0a68a22cd74ed456fcf1f82778ca8bd8898c4df84230e400dc2483ff3faf737e09ea5ceba27e2785f496c9103d7f25d97e42b23cf484294e172bc253c766c00dcbbdd37d76092d557885875e2ea64948bd550351b9e3a818a683c1c3bad949ba0fe83be235cab2d00fd10a423abd7d0f9e7f, 0x25400000fb0943b05c00000830ac7107c0022c11000004f47f000130740005d25464131ac000000028c000000029c0014c000001100013000290014b4dc250001300000000001c41d000951940005c00000002741d2fc00000531240000047000b5000000f4350001f0000004c00544b30940019c00044c100000000000001110c2f000170f4290000013c2b0001100000000000943b43c0034c1d000611242b000e504c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row352 : CompactRowOK 352 60 := ⟨
  0xa633690b8aae6f55734bcf2ce784b79048773c51a6a140e32323d3123f7eb0cb60dad23703f4efba54e601155415d03af2486ffdccc41e480231ea648082f8d22292cde95f0e9d08d1bb71989598eb796e6629d25748de40e707c0beb77a67ecaa71f9ec4ec1a1f8a3b0f8e2aafd7372ce1fc085b1256e9ce666c54a45865d, 0x11074530000000029044001c43525c0000000000000010d04c001241f11c1728c1104c83184000d47f29c0007c003044f0000004c65000000ac000440038c0005c00000000001d37c0007c110011b00000044894e497000130940000000000c50001119400000000000009417000004543d074ad0d41307c2f14c00000001ac00184110004704c00001190000005c13164000a4ef000000010d0ec11000000ad5b0001307c1700035, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row353 : CompactRowOK 353 61 := ⟨
  0x1beca864b4481c4e77c3b8ca704c46f6288adc495512c2ad37206f5b9b952442867cb5e6bda288c1382ac19e1bc59f489fd8cc6ae4c3175060666d026ee3c78d5cfa2cdde74366ff124a46e541d99c5aa4b8201f1c497aa2b23e438fb1f288979263d9f0718d89ef6ea0569f2c78330cfc535f45f1a93e5dc8d719f95778b769f11, 0x5841d0440005c710001f0443b000000002910c0004c0000137000002fc250004f00049000110000000000000000002522413000000ac1f1fc830001300017304970bc470001d0000005c000d50f0446519c00074130442f00000000003bc000a4950001f0006104c170004f000b504c2b10c000000000000000d3274000440005c004042f0442925c0005c000000000000184000f411000fb000e504c00044005746b0000007400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row354 : CompactRowOK 354 61 := ⟨
  0x2791e3b177f4ee68b08c5579ccfb6fcc448935b01e331f2b26b645878d96ce13ef9f33f20cd921b31e7631bfe84e05a486b495ffeee42df6843f1d29754fd470ab53744873a0ec30741d6e615434c64f9c506f89ae2d21686415126b180c33352d541345fbb9ad86956c877b2ce987f132dbca88a755d1d45c186dde3e4369070c9, 0x7105c000001128c670004346c0004c0000025000590005329c000002b0001152c001b4250010f2cc1d10c000a4000013907c0004c2f000df000173c53331c1107c000001d05c3b00000434001240000011000000d4001b411000000940054400000000ec00000000a40010c1307cad074001240000000184000bc000741704c3d4f47f0ac002fc0007c43000002242500000000000001d044000006705d070d41104ca3000000001700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row355 : CompactRowOK 355 59 := ⟨
  0xee01cc161ec2f83709400d3ed1463a309d5b60904da5b418346c81bfb6d17f490706f81e82c875be17cafecc1a1023646202a49edf249afcf2cbde1e6a07e58fda98e38348029dcefb5534a380f69175d3ff535d53d41fd8b37dbe1d4111c1715eb7f6dabf78c515ae48bd6f3dab926fd40bc82a3dec88c3581d631523, 0x30400000003c4003a4250008b0003b044000bc13000170740000000194000444f11d190001340435184000f4001c4000000000029000bf3ec0007c00314254942f04435000000003b00013000000001d000111ac2b0bcd3184000a41314ca7000170003b38c0007c00000110004f0000000000000490001305c1d000000010f04c4305c2f000674544700000000351fc8b000001642900017044c504c83000970001f044000000058400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row356 : CompactRowOK 356 54 := ⟨
  0xc23beb531b26ab4ee5b49ad18508d683d63b4bc299fc770b6e945b6ea71549b7046a553bbc7d0065b232119749f92d771c56c2f1690d7bee2e7589be77c7d6e2aaba41bd3addcc2f6f9be1b959871144406d3c8c41db018ca78337d9b4aea890d3cc22236470c8a612a71c78bc4b41bb50f31, 0x1b41152c610001319c17044ad34c1d07c0000035000000bc0000125044472d41f37c7104cb30000005c3d000250004f0000004c2b05c00074590446b274470943b00000000000f51b07c530000029c13124950001113d3d05c0004c00000350ac001940004459304004dc8300017000000742f0001300000000002240004400000000003d044130009d000df0740056c13000430001105c000002b19c2f0004f0f41307c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row357 : CompactRowOK 357 62 := ⟨
  0xd40a5cd2b93e7bb3bac471499806bf25e0a89012d47dacc4bbbd638d1bfea88aecab8a83c02b53f478ed1d715efd99b94194654c45dd17a4b3db18e6f2a81b7bf995d2f943cb1e0826c0074ae7e2193774daffbcbf27b824ebd211ee4be61fed7767c9873163c68ce444a9ae64c114213c1bd98a5148416d0d59aa7c854805c8188ca79, 0xe9000c50a41300011000170003b0002f074001245900000394c7074c11c4000000000000000000941105c001b4000006b000130002b0000000000255150000000000544000000022c000acfb00043000350442f38c0005c0000011000002b4000001d00047000000a4130444f05c250000004c0007c6105c0031c291240000083254110001f04d39000110003d04c000002513c53164d341d5d05c000d4000000007c11094611fc0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row358 : CompactRowOK 358 66 := ⟨
  0x116eda57ccfe59303425467d9b80ad772e10c5765c6345daffaaf240133051a87913076a1c0a1cf630798c368fb34be79debedb6b0208d3ff4942a18c87d22c730768e9053930d3161d866cc8590d991ec4bea65b48c8db73be5b4ad90ec8a30880d2e9e0662a176eeeb5ca83829ed55d810440d21b6af6b5e87d6b3b81d6ef78989e1c12030f9ceefea1b041, 0x10c0005c000440000029074000001100000405150002f074130002528c000001107c00000002d41100000000000942f05c8907c0004c000000012400001190d4a7000000740004c0000000000000001305c111ac000000013c112b4bf000000ec0014c1311c9500017000000a400494004ccc519c7f000000000037c00000000a4b3044001846d05c1107c00000c752c000003d20c590742504c97044000002f0000000013434000001f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row359 : CompactRowOK 359 67 := ⟨
  0x32305ffc484c243b03027ae5e9d0022beb8b49fa2120b8beab94c97d09d311b0beaf98c718bdc630c06a15be834198eb5024ff597d5e31b2a3d97221eafd30a6582cde9778443c7a83261610bb5dead991a1b166b1018817cb79dccdcfef844f844d97272f41848550a0db760fb2c280dc224aa639b9dd5a5687a4c864d899d62989c60e028ab6f3a537ab13e04cd, 0x59c3d2745300011224003941f000000002b0001d0000019400000000000005c000440004c000ac1100017000135441d0000029c000a400000000008b41c1d164110d4e3094001940005c000002f0009d00000001330441d04c004040000000000003bc1f2fc001641113c1746c0034c00454000d4430006d0bc530000025c7f000110755b11c000000000000094000ac1f000000000010c000440000000001195840004417000650000000013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row360 : CompactRowOK 360 56 := ⟨
  0xa0056f3c7b235087894fb0f297728be73c9080954f8ff3d3b6972b19534f1ab2621efce2334e05b47f9cf3a760d1edd3a92780607c4914a7d5e9a10bf0b1a01d0f5ea835f7b62b591661b7c1091136ca739bae36875c7ab736aa9368307fbef4238ef39886e9214a144b05c7f742513d0f498f9b240fd1, 0x740007ce30000004c000013d0447f0001f19c290d4170009704c00124000008905c0004c0004400000e91ac0007d250010f0ac8331413274000a4590001f0443d05c00304000002528c00000ad0a411000c70740000000000170ec130ac3d11c0007417000000446d0002f0000014c71000000000004c004641700000094b32d40027417124005741d000d319400000000ecc51ac0007c110008b00000000000440004c71074e5000004dc97, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row361 : CompactRowOK 361 61 := ⟨
  0x1a5506b02450fbb511e7ebf1b9e62236a56f65ec608603310c3f79df789fc40273b2a36715748e91ef5c404892e5c4a7c4385cc4a9e952bffcfb027974d4523d08d8984b431a9a668d8aaeba8539bdfba96c89e85dfaeddce3f9e4a868d9241a71b86353f83a5db3d36ed12074a5b717e0ff0c3170dd34c005ee78e4aa7283f8004b, 0x130d42f000000003d0000000011000f105c6514c1300000000290001700011000492fc0046c00000000002504c000002f0000007c0004c002243b09411000430002b1243d20cd300000000000000000000000c10a49504400000000001d05c430943d07c003bc110d4e50ac003ec130000007c8b0000040400000290000005c1104c001ac000741104cdf13c6d07c59001371fc1709411000ad04c00000e3000000746543400000250011b0ec00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row362 : CompactRowOK 362 59 := ⟨
  0x959b3c065301c67336c75729cdad54e06e38ff6dbbf337682fcb833c571edceb6b895c98343ca0250a780df01b0c8209af51c832a1449e4b016ab44d7b7973149c755b493bef4ffcb14692ec7e66ef5df9c28ac016f1be629e9aceaa6391f3b1e890064274a2c7d514186160bd839b5aedd251b1cc75f14e3bd2046034b, 0x1d14c00000350001704c2f5441f0002b0000004c170004731c004e40007c1d0002f3a4111fc002cc00001190001341c2500000000953ec2b0d411000000001300000000290f41305c00044000004f0002514c1105c6552c001c41329c0000000000000bc1f124000000005c000006b0015b0006707cc7001250001125429000b50001119425000000ac0005c8b000000bcad07d61000250001313c1100000000001ac9d000670bc000016700011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row363 : CompactRowOK 363 59 := ⟨
  0xcd0bc29b6bcd94aae0976459655c25e45dbc5b3f2813685df20ebe3eebec11c284f8d61977e5a3e208eeeade09bdadb28bf246e725de03a2df39f790f40aea3c82702bb5e3aa408e91eb289078d969cc8e9eea381c758de0cdee23813a77051e0b7f65c5bfdc1bc6434533122a1780cb36b25b6ecc64071fc9e1a13a4bd, 0x1390000000000044593043d3c4000001f0004f0001d28c110ac0000029000110001307400000000000005c7f0000043cbf0ec5904c00194610002f07c130741700000094000a4000450d05c1f0ec00044000002511ce5000670000046c950000020c4328c001241d1b41305c00000df00000000130001d574112cc000010700011001331c4000003b164001ac000000004c000a42b07c000001100097000000741307c8b00089044130002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row364 : CompactRowOK 364 67 := ⟨
  0x13ab06afb5586fdbaf5010aaced879c3a1d898d8a110d049a0bf3edb4c7c3f4a2800828771b3beb988d427bee49e62062071cfe126cb7c53aee50779a058e6eb52ec558a9ff6bf6a2372c99166fbf417b7b55d1a4e7decf1b460fbaff74f3c9ac9b3f3106558f538e0479d210594bb2733eb47789502f79251a499442c01b0d1b1e4441ad86ebef2d39cf59f237043, 0x94000005900000000000000014c2911c130ac253a4c5000431840000011000000000005c001b435000002d413001150000000083000000440052c1700000000000000019c1f05c1104c250a43b0013d0ac1300047000000000005c5914c000440056c1d000170f4004cc2504c000000007c000000019c47000112cc170001322497000ad000e90001343c000004900011000a700000000003bc1110c1d34c2f000000940004c610000005c0007c001947f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row365 : CompactRowOK 365 57 := ⟨
  0x5d6ea744ef03e8726645a45dc61deba93f3195aea5b561cc7a5e70f3626088b7e0090379ca6097a1e0fb543c71dee34b95a6c2e0867cd35b8fc338903257e28d6b764a2b09fd9034684a013ce0f0d5ee8ae6915b7cb181f62a49f0d458786680ba902fcf4638faccf506ee5a9f039c298ed4b405f7d741ce7ed, 0x440004ce30000011c000000000029044001b41d00000000970002f0000004cc13142900053000000004716400194170741100000000714f4251fc0007483000000441307c0010c290000014c0005c0037c1f0001319c00044170d4290bc000006b000001255d000000942b0000005c1300000000002b4000441313c830ecb5000005855110c00044000001328c250001100089001070ec000005305cbf4052559c110009d31c4325c110001d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row366 : CompactRowOK 366 63 := ⟨
  0x250da1e1b7dc0c0cd99dd900dd6b13054d30dd6d810317555dab3f820a0f777e82d570f3f5bd83eb3a8db741ffc82b8597b6775c4c3a705bfd0d2eac5879545a8d04cda541580792c40fcd19792faf11ca23b1fd667244558b882183c50d3d27143ac26e9f7f2d133e89ca0ccfa1dc27d247e6b93e9a8e165f6326833832cf9d58112d7a05223, 0x611b40000000000000bc0019c1d0441737c65000004dc00094000004f0000004c00000000ec290ac470007107c3528c0004c00000001b40010c2b000670000013c00434f1000110001f0000004c2f000000001704c110000000000094000740000000000530f417000004048b00011394b3000e90001f0ac2f0001d164b5000130000007c00044170741314c9d314ef0d42505c3b000000000000119000e319c110f41f0001d04c114dc002240000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row367 : CompactRowOK 367 60 := ⟨
  0x61360758d65c9846860fa70e0e24cce859c65d5bd0d2576fb370ce3b25c09f51c1dada10e5678d2baa2d27d28ad01a1f08bd40832277cbb92cb7396229b8613051e3fbbe1e68c732140d4e2e176886cf25712f20936e0ef5546ef0c555339bc57b96ddd1e1105239a60c9c312a4b79f718295cde9048bbfb9ebbc28cd168446f, 0x5bc00000171acc7000430007f0bc00044134cc000d400094a305c001c41f074491b40000013000000449d00000074130002b4553900000000000443b05c00000130448b11c2b56c170003d0007f0004f094000000014c000001d0008307c134940000035000a7000a30001154443254000441d0000000000584350000005c000750f000d307c000a41704400000000003b304130010d0bc0020c000442900000000df0001152c250000011c000ac0004cbf, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row368 : CompactRowOK 368 64 := ⟨
  0x97266728ad56074ba198da021aa8227743d89f4876c6cb8d4bb6bc19ff1515c24fdaf6fb66888d8f8e17ca2061591c8ac08ea8a1f59e1373e608d89ab84fe22bc0a2ec702de56b94cebff2409a52bb4ac8e8d9be88efed9e32bb696bafcf391e03229f1d8914b97cb4d0b5ff19795b70448c6a4b820e6069d9cc5ba701f526e8099c044835424b993, 0x29c110001300000000000003d27417000b30001d0d43b4e40005c5946c0007c00000290000000000000000000005c0004400001250000034c1104cf10bc1d0000018471000000000025400074005747f22417000003ece50008b10c47094000a40004400124670001314c11000000002504c00000c7074002d40010c1713ce300000044ef07d334542b000130000007400094110016719c000002905c00000830004f07cc5000001b4ad0442f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row369 : CompactRowOK 369 74 := ⟨
  0x516688e4b240b8eb1c2b71edfa0bce2f621d5356b828e1ceac53484e1a8ddaa155c800ea177559d775289ed847293d49a4c81087ff32a822f634ec342b0fa76bb13c5c68d1cbb11dc095af0f05e703c171fa696833a72e8f0730eb7afeac74ae0d070dd7686b4b0a7eb523fd3a3ae4f32bcef02857fc23ecac09a458b0f3209f56a92c380609eec6a3b26982e963d6712455dc8f950b5e11b6584afcbe01, 0x2b05c110000000013000b3000170ec000a40004c590002b07400000111240007c0043c0005c00000000003b0000004c1f000000741100000000000000038c0004c2f000000f411000ef00000000290000034c0000137000000000004c00044250a4000f4492241700000000430013d22c6b000000001104c6107c670d400000df000000bc001240000000000a3000e9000130ac25074000002904c3d494c1001190006b0000004400000005bc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row370 : CompactRowOK 370 62 := ⟨
  0x4696319fdf5d332df521b06b284ec2398e112f054f676a176493f38ea0a7cb121cb408341a90108a9e99af2698fd02931361c2e18484adbc3fd7eb6fc03967baef2137eeb402287766cd0b3a4c2a3ebb97b6ab24c2841a2651fcfa36cb185288dcbd6b84842f66c5a78126092450b6584dd4fe4f36202916b8ab82f010e25c4ce00fa4f4f, 0x1113c1d05d0d25413094000000025c000740000000000000001104cb5125070002b04c1f05c291c400074000002f11ca707c00000f10001d0000005c0004c49394110000000000000000ac000a46d09413000470001d4f4000006b05cfb07c000443d584000d4592fc000001300000000000442500000000004e411000830d40029c000000019417000110000059c13000c7044001c4530004f41c4325c170002f00011000df00000094173c413000e500000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row371 : CompactRowOK 371 60 := ⟨
  0x163d6078b0b8708c1a552c197b1d2a5ece6474c6b0f84a8f1e06c467c0cd60df8d5dd9e9a3a06c5b6e83529c18ce23d667906d4b69ce02e904a2191d3a4392b328952c0228b0eced67b2541b12fde387b8da3998dc6070243e6bd9d57b8f66f0444dcdb1e4ea766c531ea1e22bdc5aeae7881b9fe8edd4dbb339bc8089401dce1, 0x3b2cc000001d07c2520c9d04c0005c00000110a4000ac002d40005c8b56c004dc00074d338c000a40004d1b00000545330001f16400000002b411124253bc000006b0000043c000001d000134641f0002b044000003b0001d13c1114c6137c0007c7f000001940000000044c50000029c000ec250bc6b00000000170001f3a400000000007100029164434541122400000000001704c250d4000f4000a4130009d000000442b000250001f14cb30000004c47, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row372 : CompactRowOK 372 61 := ⟨
  0x3fad76860447437bf64b7372f0c2b950d3d190a706656d83daa0f53c6a089ce83dc954a46e9d3004a074a41ecb28bb7cfdd6c4cb497d3bddf2f1db786a6447d6e9c4a6aac54bcfa86df39cd5bd71087b5b483fd11acaa3debf9fa6e053c73ffcbe9dc4f6181edb99fb24c20f69895688d26ded6bf12d7e531fce2af857fb4aba3a827, 0xf461254000440029c00000000003b13c13000000442b0000011c5304c1107c005747f00000000000000022c00000111840010c0027400000130003d4e40005c650000052c350441d0ec17000000440016413000c125c491ac890bc00000001fc000740004c110002b05cbf0000004c7107400000000001107c3500000000130a51b0004f0001f0002f05c83074613942b000290010128c1134cf10ec00000170016f04c710000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row373 : CompactRowOK 373 63 := ⟨
  0x1962ad8af0278713ea380f936dba4315f482d88199c2f4d071819a5b7113908d6dc3d51168f93db754a369a441bf02cdc568ae04b648eee7e070bf7bf9bd5a5851280c156404c2f826a972bc61ac22daad64d8e111577f1b2e68b571e4a26e41251168bac76dc00fba73674e8e15d78816d44142a72c23b21c2870f6862bebcfaee93eb47a999d, 0x1750003d56ce30941f4f40007400000b51b4000006b1241105c1d09400044832742f000000a41f04c0000000000000007f04d15000000014b05c000000009400000000006d0446b000430000004c2500000164d3194000000031c000f40004429000170bc000d41110ce90001d184000000022400254000440004c2f4dc4959c0000013314170002928c1d000000001f00011000000001d00011000171c4000ac003ec0005c5909443000001b46b044000003d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row374 : CompactRowOK 374 65 := ⟨
  0xa33a0ce42e1db34fd001a931226369f68e601586aa94a944e05e6cd8f69a44b5a61a403dae76d173f35db6bad38ea0a08392214b2db963cf52ccc353fa281f05da5b8b8fe77acbae763a727c50d92499f7033002507f3502ea34ec41c508f958a879619316e3ffc7d6957c27da1a90a9f45bf63e119e3d14b04ce0ed58d834106dd098dbf039e9f9a955af, 0x890ac000ec0004c0007c002d4000442900000574ad044430000004c0000000000bf0001328c1f044e920c170ac00000e3000001fc4704c1f05c1d000a70f4000442b584004340000000000670000004c002541f46400000110003b0008b0001100097000353bc004ccad304000001700000095250001318400044e50004f074000000000000000134f400074000001704c11000000ec251b41711ce314c000005900139000000016f07411404000003b05c0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row375 : CompactRowOK 375 67 := ⟨
  0x424bf321a55e75f289848d73420d1dba8acc43e185933d45213fb9de1ea867ab7b3c340df5ba0ddf68edf9538b0c2ddbae69b77374a83fa2f35b4924ac7a482caf628c88f8f4806aac12550c181c3ec0fad37365a4fb1b97882b7d216ef8bb0db708bf32239178111c1799962ee73c06b90a7d652b08ebc4ad0d1af1e803960fa1b1aa01d76b6f84960b3f59f466de7, 0x43000110ac00000a30a4000000043400094df0006d0000005c00044610a400000130000005c0019c8b04c000d400000000007f0f45313c00000002cc1116400000000001d04c3500000184110ec2f07c490743d0001100000454130941714c1f000000bc1105c000000011c00044c70009500049000001ac710d41d2fc110000013c000003b43c005440046c0000013000002240007400000000001105ce519400000003ec0007c4f04d191ac00001750006d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row376 : CompactRowOK 376 67 := ⟨
  0x5f94631c6026f8101878177a0ed88df9dfc3b6643d501b65f23326aade3486d164f7e1d5d2804d4fda3957c112f7454d1f48d6a14cc2590cbca3423ce1f7c61819804e905ad985e0a73aed6fe3798a5ed59a8475f021be60451a29abb9504ad5e083a7bccda844f37b617ad0eea552eda938ba3f7b14ddd88e415cc85148653a155dbeb7b8a574f87b3eb739f7c24d3, 0x941107c0000029000673a41d10c0000025044003c4c105c0025c0000047000000bc8918533000000ec005843504c4307c00044250001305c00000000000022cc500000000000000004c000001700000000133bc0043c2905ce500011000000001d11c00044001b400094000001d14c000002b1fc00001510d4170bc110a4002fc0022d5b11c00000000ac1300000000170a46b00095044d30001d0006d000ad000000000004c000441f0bc97000000001700137, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row377 : CompactRowOK 377 59 := ⟨
  0x459f1d8d6579e096800811ba89b012ec389c6f4600943b4459e1ef986c19e84a90cfaebbcded7a1d031ac18e7983b4d7972b6725e959bfbff6bd1f0b85d2bb509b34f8a8b3244a69a80a54a61eb72785e2445a55459ff3e283f1f9fec24e1b1acf3691d24fd63e7f9083e1439a756a53f44a5fe1df1d1d0923a4e612d959d, 0x5904d330a40000000000110001d000000d42b00047000000a400000670ec131c4000444913d0704c0005c650f40007c004f4252251b0001d04c002b4000001720c9d000110d40012400000b529c000ac6d0001104c251640007c110d567000170000000000000250000005c11000000003b00000044001fcc107c1310c1d0014b2cc170003d1852507c00000000ac290d4000bd5d000005bc0010c4704400000000f400044fb04ce90000014cd305d7504c0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row378 : CompactRowOK 378 59 := ⟨
  0x5ff6c835541b036be88558bd037e62f6b23f028565ed66b0ff245a637156ad72e052d301dd0a60ef827d951540ae966863928a5a7907ce5fbbad53dfcb049c74f37c0ad7f6a960d48000fba06ff1bb8139bd5a61c1c7c95ae7bf42ee36343d8da54208f462eb3cb0269ecbbf820aec24e0b94703589ea325b47950cbc3a65, 0x2b00000000f120c2f09413000df000a30ec00000000000005c0025c1d14c111649d465390d4130001d0004f2b4c705c11000000000029c110a4000002b40425000ef0f41d0004320c1f044001641311cc50ace3000000001f000000001704c00000000442f22c133ed4b044000001d000174cd371fc0037c13304000f4002b40004cbf00043094a70a40000035000000002b044000000000000000110001700059000000001d10c8b00025044a30000004c1f000ef, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row379 : CompactRowOK 379 58 := ⟨
  0x3aca581c0b30628b358963e4241b97b5749390f78771bce96f09cfb2754aed19967cb04196f45b59434e7575013758fd4b680ee34aed54273adb244cc5a0484abf52f2aa550196817d1892bd70918bf137d1e5ad772e0b8618ed84bb609f0a5cc84f7d6bfe1616e613905393684ba9eea467f86614211cc859afa937d, 0x17b00000184130000005c35000000448300089000650000007c2b074e91b43d0003b0d4000000007c0000000000000445304c6141d250bc000000004c2525c0005c470aca307c11000290016704c00000002246d4dc000440013c3b12400000110751b05c4700000000132545919c1d0003534c1f29c65000110bc00000000000007c1704c2900011074003a41305c610000010c002d4001640037c9d001390007100000454001942500013000f107c170ed6100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row380 : CompactRowOK 380 63 := ⟨
  0x105fb8c53b9e372706df8a2baa4698fcb7f0ebb27504e2217d08cc6786534bbbd1ffafbbe2106804e52199697206a9bc6aa073941d8f84a7116cbf51726d4a86a844e44656a73b85d8d1ef99d91d24255cd841491bad200973089b37c230f9c8cefeb0c8b5c407968066470943a27863175b077d704e3cbd9fff33c7ce040761f788edab557864f, 0x314000000022c001842b0001100013000490000007c83000e514c17000110ac7104c000001f094000000028c002fc00000170a4000441d0003d0d46d04c4f044000000031c950a501000250002f0001100065000350000004c0011c00000430001d04c592cc00184fb000003c4000a41107d3d4541700000000000bc130013905c25000003042b044000001d000710003d14c250000000011000000ac0007c49000003bc3b074005d4290001f0006704400000132b42505d7b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row381 : CompactRowOK 381 64 := ⟨
  0x32eef40ceb67bbc6b9488c257ca8588c3b7ba5fd856b4dba0f2db7f203dbc04821e4fd57ffd2001e413f2a1c8fd814c1bcc47aff72b92caa8031330148d6c88efa6d7a8023a359f9bf4ae84caf38072cecc6f58f9d2a085cd7f32ef12f918cd636fe4991ac6467ea96a2c7cf2513042feb69cc78951fb22741fec70d588bf150533952529afee0238cb, 0x44b3000290bc0005c0000013000114dc3d544000001d0003520c000001707c000014b0741304417194002fc890003d044250000056c001840007c000a41700000094000000004400000001241d14c0038c000000043400000000003b04c1704495000c50002904c000001d37c6b22400000001c4000741f00000000590d56f0000004c000002b0f41105c000000011c000004904c1f000d30008b0ac00000000a41d0449d000c7044001c417094000003b0d44f0a551, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row382 : CompactRowOK 382 67 := ⟨
  0x311b76c0d495111075a39af0305660aebd8d37cc9df8cefb3e0570ce4a5d872386668aee0fbf21832ba3dd6c6da329359f577d1e8b78d0e6ae7d3895502c5a595d797ec8c9472be59c4530f5c03a22e30ab5ef02beba92277b6fc9258a67c773a559a7a04d658cdf3da83d903b185fcb21c505faed4a82120eb267b2a02d2ed1b3243498b7e75a00f034537a08565837, 0x1240000013000e3000000003d044000004314c0000097000000002500013000000002b0015b22c00000c1000170bc130753d0003b19411001390007f0441d0000000125000490001f5750100013000170946b000133c4000000005c000000020c290f40007c1104c00000c50000004400464000a41f000002d47f000170008929c9511c000742541c2b3bc0000000000170740000065044710006119c17000110bc1f0000043c0025c1352c000003504400000000002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row383 : CompactRowOK 383 65 := ⟨
  0xe1170a5ef767f105f24f56d877dfe01e3e9375d8925f243e7f534088543e7656ce6cd1e89d48856f5e26516c265524fe56239e4e29b0a01986f84c1b9dd3c65c930190bb90c66fab34612149d949b64deec2529a9792f56162e0095030f75bc7707f58d4bc3f5eafded7c4c0ea34f8a1255055dc98134b6dd7145a3895e1c6ef3a743dd8361fad0c07769a1, 0x17f04400074170001f04c00404001942b044004f400094e52d4001240004c000a41d59c0000000000130001138cc12fc000001111c291ac000015d0000005c0037cb34642f000670000000011074001c44f3a400000130013331c110f40004c0000000044002748329c1700000434250001f0016f0003519c13000000000005c000001d1c44939400000130441f000000000004c000a4b3000003ec000001d0006505c110012504c000000037c00000135ec3d0bd1b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row384 : CompactRowOK 384 61 := ⟨
  0xc0a8732120c30b97c7edf451a4c3e38b895244f3e6600906d53b30f9157ba9b9578cc00c331df4bc09da2113f8475644f12420c91adba349a50d31545c0e6a7319c5858dd00dc5388575af7bcae0356cd927a2450b7a7fea1c76128d3062caa0dac366071d69f7a60f5b9e6daf9054d0df6744ea349c892378644cc9ca0b7da4575bbf, 0x29cef07c5922c000005313c00044000749707c2b00000000000a4ad000110002519c4300011000000ac002fc0004c95000000003b05c001c47f0000004400184f1274000004722c001ac000000004400000000f44f0003505c0004ca3000c70000010c1d04c000442911c83584d305c000d41d000ef544c50004f1240014c130002f1651b00011000b30953d05c000001341c00001750440005c1d094490440029c290000000000000e50004704400000000006704c11, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row385 : CompactRowOK 385 64 := ⟨
  0xc29555a26c2e5bb89443f455889962e0a82f5e08d0978abc56f8ebc0f813f5a654686b117ef8c1e24c42a506351f9225783ead9e0d953734dcd9ad8f694148b2a2d9894f07271ef3172e2e4283c8294bc1d49a0404cfd464c77a71b2f95f647f78445b9b5c74e4ac7a9feccf886f944c1b1a07b69bdd2556ce74bad47abd61edc2b9d240f4cf82f9c9d, 0x38d0f0d400000252b44307c1d0004f40429000000ac4714c17000130006d0005900017000002cc1f0000004c0030411000970004f074350001f000000940014ca3000610000004c110000016429000950d41d194000001f22c112d4ad0016152c0000013000170ac3d0bc000000027400000f1044250007f000000003b05c0004c0007c250000005c130001110c000ac0007cfb1242f00000000000a4000d4170003d0442b0008900000000000442f00000000b54dc135fc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row386 : CompactRowOK 386 73 := ⟨
  0x6c18aaf7167d1091782373eac1271453ae60b51b590bf836544b097ef43ca81eb54cb1b76ecb914af924e910f816ce40ae0d1a670c188e4092d8d2af6bffe8251af0e6052bdfbd446ee73e2573e406d897da9ff8a6f3d8056ddaa451f33774c62fc3c8ffabe93ed00f8a1b075411c24ca2143dfb67e2a0a4f95b1b4ef491b113291367d88469513898065cc2a27b1b18527fac4544251d742ea1b315f5, 0x251b4000000011c0019c710000000017000000ac00074000000000029000c504d250440007400000000ac003c4003040007c13044000944f00011000000001d0f4001c40054417000ad0001104c0007c3b00017000003a429000000001f000000d400000000001707400044c719c002241305c5300000000000bd330000000000394000440056c00001750006504ce334c000a49d000000009741c111b46704c610acb50006b04c17000000001100000224000440007c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row387 : CompactRowOK 387 66 := ⟨
  0x7ae9d9c3cad7db3bffd03fa42197baa74cf525e9b1c6faa83a0d0c60f46ff27484e578e61d04f22eada9818771ba3a6b9f9bd10293f4b8d079cc8a8ceae5292f65f9892127096e98c7205eb6e046f70debbd6e4d785c79dadca080efb8f4497803b6c5b3978154ea319462083c121b586a6e8971025ce7793d1e3ecd795b30aafa23aeadb9d7fa6929b0a19d7121, 0x4c650bc0028c3b000253a400434000001d45400000490004311c25000000000031400045390007100011074000002f05c7f0003d0000010c2911c3b0001338cb5000000001f000df00000000005bc000942b04c170440007435000170010713cb31941d00000000000000000000044130000056c6107c170446710c00224000001d14cbf0000004495000133ec3500000000001943b000000015d59c0000011000170ac135ec110001d0f40004c000ec29000001b4000742f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row388 : CompactRowOK 388 65 := ⟨
  0x4b547faefc139859f35b9dfb0b5e9b2cbc6d82b3e159650a13cb71b1b44131a3e25466924ae6de0ab54446da344642760c387f0c99c92f37e376cdee06d02b2fa3b09aa844e7f6ef56bd886ef079c70feff429672e2c06c773bedb3fde383ebf944c537024ecb846230fcab0d5ef5938bcc6500d14f4a2118fda91faeacfeff6a0bae56d11f5e23d2dab1545, 0x97000000440005c00000000a4490000004c0007c11184c70004f0001105c590d41f000250001d05c0004d33044001fce90a46b000000008300065000133bc1710c2f00000044003ec3d4043b0001f00000000000000039400094002550f05c000000037c2b044000000007c1d000000000004c5912483000000001d04c1105c0022c3d0d4895740013c1759c000440000047000000001104c1f0002f00059000251842b00000000000001352c17000000001311c0014d51, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row389 : CompactRowOK 389 74 := ⟨
  0x30b79e49ae179385839a50da99a96e06c42325e81708a03e86f6c707cc8745cc2e37740f614e5b5280256660adb60f70fa19882281ac93f068e6b6600c4c350fc9ba55258ab63750d96ab5fe66bee6b7a4526e52628f7874548d01b4c7bde3925540168f503903bc4cb0c55d95913cd8f7c835fa2c7fd63a02178645b97608866bf6743f9bc60e7fda704d92fb626fcfa14d2505034e2ce38c5313ebfc2be75, 0x61429000000001100017094e504c000002f00000194170d40028c00000c70950d000114dca700000000c5000001fc670011500000000000001f000000a4000741100013000000001f00035000130008b0002b0940000000000110001d000d3000ad11c00000290ad07074110bc0000017000000440007c000009d04c950013d000002d41104c000740010cc100000000001242b22c89000000bc170000014d7b04c1f04461000470011910c00000000017f04c49000293c4000000000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row390 : CompactRowOK 390 66 := ⟨
  0x15866a21a7bf872820ce9a873cfed511bfd3d478ea04d8daa156b1b4d16edeb0b1a27386402c9ef4233195cc44d179ce2ac516499983266b9f8f24aba08720d50dcd72fb9bc522a1b2c2db2bf11b490d5e84b85e75d23a78ecb560257a592a628ea6b745915df187da8bbb036ec468e089fbc3f236cb52f74afe5f3cb9343d5ef3ff034720a22b08d0554f499feab, 0x59094000009529d61000e911c3b044130ac1f000000000004c000001d2fc000a417000001ac2b0001d3140010c000001137c0004c1756c4920cfb25c00044000006100000404002b400000000013904c000009d000000442922c1f1b4490001104c000ac7f000000006713d750a4000001d43c3552c00000111940000013000000001749400000000f4b31ac2b0953713c000000028c1305c67000ad000e309400000000bc29000110000010c0000000001610000007c470ec00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row391 : CompactRowOK 391 64 := ⟨
  0x57b2e2551ae0e6792bb666f4cca57a935f7e33f783bd60736d06ae6bbe34ad26d314d3df889ae25941753807e1832798aa2a8fe47267a4189104fa590b179f4332b4ef4de320664bfc5ac3d4d6019437815a6cf2a2d318eeadf010150d983f92c6158a184bbffd86f66ec5539b572e284776225ddbbacd170a63d550a932a1269a017be8e756aa237159, 0x110bc000006b0001d0941f05c00000000ac000009704c000443b00000000130d41105c8931c2b07c290010d00000000000bc000751b0000004413000000941d0001719c611642f044004ccef05d5d094111244307d250014b0000000000000000442914c130008b000111ac0005c0016400000670000028c9d34c832cc00000000004700000000ad000130ac0029c1707c000441d000000000000000000130d4e91842b0000004c6d5fc00434000001d05c95000430000004c25, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row392 : CompactRowOK 392 64 := ⟨
  0x7a1c9b90d57f622f07d87704135e5e782ce9812370f37993e1979bc1c86ab1769b2fe231dbdaf3c6edc0a38ffa3795f65b747626461a957ac326cc1672639ce1e597abe4b5345b845438dcefed39e1eb4fd31ab3b614bd8cf9d18e692f0576c838bb745435f123ab69814d17f57b9e5f2d5d9be1679fc42111b6a91a968905f16551f097c3532bdf1119, 0x7cef38d390001304400464170015b044000bc0000000000b3000135bc670f41d1c411094003046531c1100017224353ec9700000094000001710c000009504c000ec0040400000000744f1ac1f0ac0000000045513a41d0001707c001fc00000000ac0000000000df0004904c00394170004f0448b000000001f05c970d4000010f0a4110000004c001641100000124130000000029454000001704400000252740004c00000a3074000013d41c000f4b519c3b00011001330018500029, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row393 : CompactRowOK 393 65 := ⟨
  0x18e17f797f31a3e91208815c4b636dcf9fdd2e0f4432658b5f4452bcb73e0d3cf995b3d2a3dbdcbc81887f833add59db9c7aed40e6a0f1434d29fa7295ad9f9f42a6e7957a541b6bb31e2b8f541f5558292ea9a64b084558bc2d8a2e86e18afefb0ea1132cd611e6970771a4834e9e4db26c5b44e87f565ee1b645db4b371734ccd09f391bede8e4034df67c9, 0x4040014c712ccf1000130002b0016f044bf0002905c1d000110947f0000052c000000007c3504d5d00000000653bc3b0001d34c0000089000000940010c4720c110000059c0043c00044000ac000941f0000004c0046c00254170006b04c4300000044173ec00000000f400000bf04c6109400000000a4001641714cf15841f0000009417000005ec0004c00394c538c000bc1307400000000001f0ac6d2d4000f435000a70bc710001100000000130753700000000004340004400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row394 : CompactRowOK 394 67 := ⟨
  0xc12db57cba16ab66f5e4e678ee54b5a35a24dff75f9ad008b1d24e0e0fcff992c0bdb687a6c0ea10a79393bb5cc35d0c7925f0f03d3bd72624bfa4ac9626265ac99b6b2363e49deb545b5a1e7d35e800d00d712d8e7ae3d4001d2d62bf9fdb03f892084f539f9d55e05c8f77a91062ce3533dc63c949c84b66659f0aa1fb3f5c8d3fc3d0315cfd859560c60ad2bea6b1b, 0x1d04c001ac1122c0005c1f0005318400000001fc000440028c1f0ed510acfb00000000000000004c17000490002f0442500167000530006b000b51643d20c0005c000a4000742b000001b41700049044000000027413000000003d0000004c6705d3d07c0000000044000a49700000000000bc1f0000000000044000001d1b435000000002b14c000015b0940004c000001119400000000004f04461000000001f05c000a4f134c130451514d0705c130f4976142f404490000016400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row395 : CompactRowOK 395 60 := ⟨
  0x9ed826cd68ab0f104858e2b5ef002343a5658adf3b75fb3b4139221c21b4a9782f9e324ae59087dcf7e0bce68e98c611bd4b921f505b630161951c7c84cb281f13be8019f29f0108133647d5795d33ff8be3fe8ce247303f969cb95b4c4fd661d5ddd1a85d8d4ae5e67582e7cdede32889394478aa64ae9c85449d501bf623be5e9, 0x25544000441307471000003bc00184111fc0022c250006b000000002b304000000004c3b0442f4e4171b4132d41f0001d0000005c0009400000004cc0007c1120d75124950004304c0037c001fc4f000110000043c005841104c2b074e511c00000134dc0012465044610bc0005c2529c000000004c3500119000c127400094590442f0740007c11000002540031c13000000000007d7f0ac000a400000000000011d5d0000010c000d40004c000a4000443b04cd300053044000001d3a4bf, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row396 : CompactRowOK 396 70 := ⟨
  0x1498648754880284cf0cce7dc0aeb07becde8437ad49ad1597f9b5f354b746ea3dd52d31f73380d957d8e64a4c249dfd4ffdd76842aea6cfe74b4cf6d8125e5859c47ab32b4fd7951339c0ca83281220547e632c1c0c1cf8170355dc040e8e82d4f28fd87f044eb20f0f0f7eaf7da625e989d40aebb009449223c3eec2d3512b4d800297d41a357b698dabf50a4a49c729157895657d8eb, 0x1f0002f000431b46538c1119c3b04c0025c00000292b4000941722c000001f0000013c1d000b309413000c50000005d750003518400000000001105c00074111fc00000130ec2f11c000001f000a70742905c001240000013000bf000000000000000184000004300000000000000000011000000bc3d0000020c2b05c000003509400044f15441f0006b0440000000001390744f04c00194350440005c000001d3bc1f000430000004d07404000000004c00000250ed672b411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row397 : CompactRowOK 397 62 := ⟨
  0x6929f8dceb2d40c4719423e156e3c1ccb54840c4e5e3a1856d707660e88e11c4e4099328bf128fa299494597d641829499d3012554bc7d945bdf91a47651c443af6ef805d6040245f0a9f156346c066bfe3f019e09a1b63e0ca5e9066cb6bb84cb3b17e8be7564b05c204b931fea639c48afd7dd41541aead9dbe4aee5d00c1304ca3a52f339, 0x6351528c0046c000001300025000000740004c8911c6707cb3044170006d0a400000e90004904c4f00000044530740000011000610000000000074170ac000bc00044000a4000010d0001310c4f000000ac3b000bf2242f0a4ef0441700000000000001d04c25000170003d2cd0707c00000111c49504c2537c2b000110001f0000029c591b4004543d5bd3d0000046400044000000013ce50001300065000a314c110003b4dc0005c1d07c11000bf00000000000001d0006d3ec292540025c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row398 : CompactRowOK 398 63 := ⟨
  0x15c62ad94371dd76992bc539e134fd6a7da187e7c1f88f4f129379edc112c21db59a9212c42b31c8363ee02c3bb04e2cee6562859b282ce96a777d004ca968adf4fe068a60712c435836b382b960ed28f8f81090b291c17d9723d60c5251eddc7f0951969a6f76a96ef4d0770beaca45ce0031304ee73abfbd4e6d87d7fd9feaebec35749c894d339, 0x27400044000bc1300017000c134c6b09413000115841f00125000000bc3b0001752c00000004040056c0000011000c7000000007f0a4000003b0001d0006505c6b1641f0940025c130ac17044002d40000000000002cc0014c13184000457b0001f3c4470441d304000004305c000004f0003b0741320c005bc0000067044000d4170a40011c2b000ad0940005c1107413000000006d59c9d16435000490010f0010105c006146b000000a4e33a42b0f4a70000004c00000000000063400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row399 : CompactRowOK 399 68 := ⟨
  0x9ff473b9a86a677d243586f8ec81999bb4f59490149fa6515c2a30704f1c6fba100b1d408664e171929fe961a1aafe644be75d5655b31eb8670c42a2db5358871ab92a5d1a4ae11b4074d140058e61dafe2cdca70bbe8c9351c892e169bea175cbed7cf9b7e2a9eed97ee1e252064878054a54b833ca24184b10a7012f13e829c66902ae349c7aa4d10b8251884fee4d5a54d7, 0x7116400000000443b28c4710c132542f000003c411001390006b46c890004f0000004c250001f3142f000130000004417000830001f000110a53d000b500000000650ac00574000010d0004307400000670001f5ec000000004c35074003041100013000000003d41c110ac43000000000005c000001d0003b000d30000007c111ac00314000000005c00000000000011cb505d150000004c1100000000000743d195191fc000002b04413000000a5330ec1119c1356c000009d22cc1, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row400 : CompactRowOK 400 69 := ⟨
  0x227054eb33fd688132fd8da2b1e732a929fe36be248e54497da950fbdfa5745c85a7c5113dda115627008e8f372e1a3f3430c33f8ec448beb99cc880a82d111f97bdc5f5d61bb1055a1102fdbe576eb47176af10b08ccbe32acc0b8a6c637110f0a24704a20e576a8275b0c5b5b14eb63aeb72540bad3ca46f6c225ec5e5fcbac1c9497228405b191e8f2ef05914174a8d9c81598f5, 0xac350000004400000130001d05c430ec0000000000000002505c1d000110bc4f00013044000000007c000a4130000025c830003528c0005c00094bf0002b22d2514c1d1644f2741f000000001110c1737c6d00029000110000004c001ac00074000002f04c3b00089044530011900011094175fc000001f04c00000970ace5000252d41f0013334c6700000000290001305c3d000000001d000000000056c000001f0a400000250010f000002b400184430001700000000135d42b0000005c71, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row401 : CompactRowOK 401 66 := ⟨
  0x3426ce071aa169331380809fafb822c62edf7a75ec2b16d3f2d7efc16de691390ee6f50f49d809220f7c059b5d0e914d059251588183b7f8e37f954828f4e6779f67daed26c39b959811e6ae94381c217a5fcca352ac4a4ab598272361cefd1e55e7aaff586bf9e82da5290ff60cccef932d19871e65f61765247c1d89158c21ca74ff211ad14f1942de3c53702163, 0x191000000004900011000293bc1f0001104c0000000574fb000000941d05c00044e304c470d400000110001331c0020ce90003b0001746c000001100000000170004f000290004704c1f1256f0003b43400000110001d000000a4350445959d4b0001709507000000017f1c42f20c000001d044001941700000185610001d00000000110bd3d0000011c0031cfb19c000001f25d511b42505c1304400000000f4001c41f29c1d000005d41300000000a310c0012400000000015d0011b0d400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row402 : CompactRowOK 402 59 := ⟨
  0x2076651cef69c61532a91fe2f8cd237bbd49473d5a3e9ba64bce1935b809ac749f09d41f2cea4db9deb0aa859fc69d1f1f72ebf71b90845de3402f614e408863ccfbbcfd745dfc9db1b24e91c3221ce70f652944f8666e8a053fe29c856c963cc2fe0cf4b90dda05cda48d703f671bf75804ede4b29eec048ebbe68db1d96e23, 0x741700013000001b41122c000a50d04c6b000111846505c000ec2b0000031400000130000014c000000000011224253bc000ac670a4000001d05c112740000000000111841704c00000003047114c430004700095000000002b0001700000000130001d4dc1f20d5b000000442b0a43d0006d04c002b42f0000037cc5125190740029c1f045011fc9d13c3b3c43d04c000001f0003504c590000034c000010700000000000446d19417074130950f10c0007cb3000e50458d11c00000fb04417, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row403 : CompactRowOK 403 74 := ⟨
  0x2365898ea6e89dd989f7f30505abcc6143ff4aa5ad6ac1e7398421e5a25d58deb8e9f90a072629fd40588aa9d5ec43e7a4ccbbe1193789b12abd6cb2e57dd36ff0b36465208a07a9a16640232b6126a086d97f878f4ce9d0a303632e329a8d35fd9d7b24b2a59969780e361bf5810974cbdd048ff8d7bb3f274add2c8d74310f44365b6056be9db719c85a54010c1df474677f6894722c2a410698aa201020f43, 0xec131fc000f40000025044000bc000ac00194a30014b00000000170d40000095000110016f04c170011500071000890000019c000a4004dc1d0bc00000000940004c00044000001d000005846d000000002f0948b0001f000002b50711c1105c000000000000000950001743c0004c000740000065000c52fc3d0007f0002f1646b0000013c11574006140004c00044000000004c2f19c2900000074b34e41111c1f0acd300000274000002505c00000133c4a700000000110d40000125000e3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row404 : CompactRowOK 404 67 := ⟨
  0x15e2a1f7a8041a0dbe2410c90af1e0773b7f2f04ce0ad4b5aff10de039e7ef1df78ba9b27b28019f8ba0e5b43faf23eb659621e0c48b211e312e6c1c194f7ef15fc68800900513e5ff8e1493584ff874a9800c3ffaaab6cb3b3975a68d476f9d7443b62737892eac20c12b6560076ee4fc45fd97022c8a8c24f6c56241301c01f505acae88cc223be302b217a5b6b252afd, 0x440005cef000000ec000ac1710d0d46c3d12400000c5000003a40004d7b0001d0000005cc704c6d00035000000000004400584891244f254df07c000000000000044171c400194110ac1d000430a4000001300025074110002f04c0020c00000000000007c250003d000002fc11001391fc1f0d4650440000049001750005307585000c700017000130006b000112b4130003b00000000000002507400044003ec3d0001305c000441d11c4304c7f1c4170000000000000000019100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row405 : CompactRowOK 405 66 := ⟨
  0xbfd9a5453a9c700423f445ac882a9e6968d51fcfc0672fcc2716187c6622f5cf4b8fc00eb32df84ef6cd072923c12037cc40e0ef1a1e1dea28ad0103aa88e2ca417ff17bc5f30bb4575b1987dde490b492d3536a508c970ecbe360d94b3d2e18251c0206906b138f8a7b3404c7dda3520c0cf1a8d816f093f4579735f4986f2db88467a19d3138578d086ce630bf99, 0x130f411000290001d001672fc000bc4707c000017b07400001510a49704c000008b29cb500013000710000007c001840000011000170000014d150003d00029000130002b000250004919400254000001300000164000ac1f13c1d044000000000011000000002f074a3000170006743cb3000110001700029224250443b13c2b000c707c0000013000f11841100000000003043d07ce5000170003b000000949d1b400000130447f0010125c0010c25000000d4295bc0037c61074000ac00000bf, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row406 : CompactRowOK 406 62 := ⟨
  0x6aeb0d0d71a79ed0a915069f1290276dc4cd7ef2846b7167154e5ca4703614e8570df7b5c454adb2e7490f4be57b4296f6c456daa507a38d94db7a7403cc4d45dc38b846724de7b20b78cb48fcff7f726546821501cc2eafa947190ffaad9dcd20198a6b499b07495a787f0f8e0a33d0a47c68704a2ba3ef3dd71405bd9dac9b688f8d22c6c4f, 0x115842904c712b44f000172d40043467094000445320c1704d19044004940031c130740022c000009d07c2f0443b38c4f0000025c000000005d7f00000000130746b0002928c3d094003bd3d0001704d4b000003a41f000000447f000005d495001010443b074133140010c000bc170d4000000007c1d0006500000094110003d0ec0000000000c13ec3514c2b0441300017000000001100151000001fc490f4a759c1300067000000000004c00000000440005c000002b000000001d04c590444911c97, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row407 : CompactRowOK 407 63 := ⟨
  0x16a619d092de505ac45e908abf4af447fd5ae0afe87426cf9d003d36d49028c41963ae0e2ae5d39baeebdb191412b6a8511257ad9031a775515e6f5a8bc69a78a648c2f264b36f3bd471fa38dca413200d16226461f1eb30de640f4cd06ac7b87a5ff48da48e60bb2a6da0b018ac003655d24bd5f6f8345d08dc8545ae5fd271185b974e78628580a1, 0x13000000742b37c43000000000000000000670d4111ac0014c1f05c2f184003053d07425000000004f22c000017f05c000f42f0940007c000001305c003ec5345449000110001f0010710c000750d0007f04c6d0a4000000000017044000bcd30004704413001330a42528c000ad1b43c1719c1100000000590006b22400000130004756d6700071000250005307c000d41700011404002cc000000004c000ec2f0a4b563400000000002b074115ece300000000000001328c2f000950441700013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row408 : CompactRowOK 408 74 := ⟨
  0xdde346133b5c76b92d0c339f0a46ca99a52aac0aa15c91b7cdcd4b8664f3468b15b3b273166ae76a6a3014e06378613a71bb15993325750e0cfff13f9f53711882d879222095c0505a5bac2b708e3915c3260af36a8467adfbf69cc0283776d098308451858166693e361bd2d97c3f04a71d14c9d7690fede90c4f9a34cc91d04e7760d44929372495678c298a03c0bf0c915536a36ea4cfab7ebd665f9fbabdb, 0x3d00115394000754b29c1f43449164f10001d0449730400000002741105c3d000000000000000000004644700011000000000005c13000590002f0ad2507400224000001119c2504c4f000000440004c0007c6b05c000000000000000000000004c6d0ac112742f000530004713c001848b0004931c6700000000250002907c17000000000004c0000000000590440000000000110000000000000251858d04c3b000000455d000000bc1f000000f42543c000002b164290740004c00044000002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row409 : CompactRowOK 409 63 := ⟨
  0x29fced47d51679f28609061548059a3279dbb717c6bc60e7dbd3d09b3ab495ce629500bd4e2ff6f9ad53ff535307742f6e22f5f783d5de0717ec77073cc73c266c7b5deb39f2f54e81f728c23bfc480c1f41ba596904cd0b581f22dd9aef9733e184086ebb19f907e8c19cca2660c0de46cdfc5bfab66a5ea1b98e43f92467a483a718b1d8a5b56ff1, 0x664832b5250000000095000130000011c251c4650741f04c000ec4900011000530001700000000000000025c11000df5d400000112fc171fc003a41d000ef00083224130a4111c46707400000130440007c0000000000350001759d850006b000490003d05c43074005bcb3000290ec2b0010f38c001fc0004400000130001f044000a51b404172742f0d4e50000000000000005ec0004c000001f4cc3d074130003519417000112b40007c2b0440004d91000001c4003140028c2905c0000083044000006b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row410 : CompactRowOK 410 60 := ⟨
  0x36039872faae0029bda5c3d57944a98a55b8bfda57ecd406c8542090f90bc92862d99ad8cd9adf710d7bcc2201c0c344bb8268f372297c83d24d371b00a2c0b21afdd5009988d8db1396fe9446e6f547020c0edc9ff5fdae6721957b0e9c15dd557b2710cf545448e1f18abb3ef202ead0fd1fe27cf1d95b50ce92e50dd862d9f7237, 0x1841700059000135fd15000b50015134c130ac6d13c00000170ec00254000742514c004dc001c400000bf000000440007c2f0941146400000470004f0001307c65224a305c0004c2f07453000110ac00614b3000000001d0001352c000000029c2b044000007f0000007c29124000ec650750704c110d4000008b19c170000000000224bf05ce325c1f000000942b0440012471000000001f000130002500047000000f41105c3b0001d37d9113c113146d0001320c000002f18519000000000010c350001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row411 : CompactRowOK 411 67 := ⟨
  0xd8c8906c526135558165ed5400b8a31b93cd3984fd85deadb70d01cdbb48adb266b607e2234287fa6aafa2f3233a1e5c3e1b30fc04578f33338f4799ba1d6fd8dc03be34749398805ba589615dd3da7fc991a66578fb7d3a726aa38553046d344ff7f299b98c7805f8812358f064b2578b7845cb579e01778ad65edb2b2e17e08d553ac6982f754999e798958fbfcb05af7, 0xfb044003c4000ac6b04c000941d56c000440000000000ad05c110ac0011d250000000017001610000041c0020c350001113c000bc130008b29c000016f16447000110a400000c507ce514c0000000000c104c6d0002907c4f044000000000000075390000005ca300101000001ac713a43d000002fc130001105c1d3bc2900061224000001700000001512cd1b0002f000130442b000000949710c17000002d41f0001311c1d000000001100013000000017f07400000000a4df0001105c2b164130010d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row412 : CompactRowOK 412 75 := ⟨
  0x969f7b569780879b30a18c8f9d9aca775014474442fa449e639d13af413736f966a610d717e4a2ce6bb936b0d84c793797eb026c0cdd8255319a502ca5ad55dbda8dfbcbf1fd208c09102631c6341d6f852330182a0ae5931a1871cf4a70a951b4287eb3b834169517bec2b01808ca64858b60eb65fa411f551d79d2103e15f6c4a5eef73b099ba859835e8c092b1f47857bdfaf9fcdab8675305bf4b768db4171a70d, 0x31c0000035000000a40007c004542f00000000000001107c1d0003b0950104c000001711c83000000016f3ec6d00000000000015d0741f0ac000001322c2f000c504400000c105c61000002b40004c350011b13c2500000000434dc110003d0001d3941141c005eca7000000001d000000440000025000000003d16400000290002f0001300049094b50440011c3b0000000000000000015b10c000000014c1704c00304830a4000001305c115d40038c970001d00035000a70002907c00000c7074000001104d19, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row413 : CompactRowOK 413 65 := ⟨
  0x3c30ecc538486555e45fcff618401dc43d6f9d13417b3fc530da2376c20c2b86211e14c287a02dc845d8ed79a67f0b497d51440f788139593bd53ac6c1a396610524cbf8e6d8d570706dc3d38b9f8d9e86041ed5e59ea2c482736587813842c67e3658e5a84312c4e602b44041fffd954d3500b4269ac359770aa5060965132e9e8a75741271b30e0d56b081ba1, 0x2b2cc1707c000003d1840004400000000bc9d0440019c170008334c00000000d41f13c001c449000000000061400000433a4130006d000000008b0001d000000003d044f10006b000001241d0001f454430003b0002f31c000001704400094130f4a31953343c000a41d04c00000110000000000044000001f000170018d22c8934c0004c350441f00000000000440011c1d3040004d3920c2f14c001b413000000a4000003b27467000001aca30004304c001241f000110d55d04d9905c110016f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row414 : CompactRowOK 414 74 := ⟨
  0x76eddf331911c978f18bb759d380925f37986af312e528953647af0498843889b6cf8a59f24770c270dfa3fd67f67aa288d1597282cfc5cb66eb5c4ea01e077d2e3a41699e60999929a71fba93b39da8ab493effc6a036acf84b809b1f3f1b2ed7e696af98a31f2674e5197acc6c17548c7fc1b3434447dfa9f1d0cf63868965204f4356e904124156766e079a32200ff08381f00fe899e6b7bc5f23b45874bed7, 0x19400000b505c25000fb000ad0001f4540000000000df0013d2542905c000ac00544000001104c0005c0009400044000746527447000490003b0000009411000000a400000000440019c000740000053000c741c2904400000000741346c250009500000000130000005ce33bc0016400000000001d0440004d8d19d6100000000130008b0006b5d43d59d7f05c2f39411494000002507c000000011c590ac000444905c000002504400000710ec6d04c000ac4f000000006b0000029c003a599000170000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row415 : CompactRowOK 415 71 := ⟨
  0x947d15b15e5ccd0b37e25cc9511a5b5476fbb80fb74236cffb27dc69ee57d566a2db2ac0346c3428b48e6569efe4497f318847eb424d438275d24486786f20b510dbb8fa81b6b1d337119f5bc86c984a6ed57503e42b6b8f6c4de0d916bbbb68771bcb982be894bb2aeab8dfea19ef4d6e4d0d6e3b7b320d68297e30fa6cf46c3ddb5f945de372c63f1a7b8327d71bc5c9c569d1a242cd2bab4ed, 0x2741d0a40005d190001107c13000000002b0d400094000018500017000130000004461000df04c1f044000d400000000010d000000014b07c2504c172b489000b50440029c00000250bc001b4000ac000440004c000006b0000000065000350bc000741f000000a40005c0000000000130ed75044000000014c3504c0038c000001f314110008310c000001d0f42b0bc00645331fc000000000000044000005305c290942b04c1d0001728c6104d01434000002900000000001c41107c000004705c0020c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row416 : CompactRowOK 416 65 := ⟨
  0x9cb83fd7e925eae5059929279cc22cd1de82dd1c450a5b0fe1497840187553813c291e863827171da88f3966606234355ae875e8c8a06c63638486dd703a8347922d74e21f71f968cee7efdc91c9b37116a673cbd8a91e094ac60fd506c3749ab474e761f21120a5e5c17788ba997f3eabc528d4e9aeffb17e384c3812c9ce43c4e8f75f224290b888767a606d5, 0xf40004c1100049000b30001d0454b3a425000000a40056c2b05c9d00011000000001f5ec0000011000534dcd31acbf00000000a3000f104495000000000011d0707d6107461000173940000035464530a53d0ec13044250f400000fb05c6b074590a4000bd1b00013000000001d29c11124130006100000000c5000250001704443000131fc8b0001d05c00644590000034c000000007400000110000043c0004c0010c4700000494ef0bc00000000001125c002cc4900065000830010700017000250001307c29, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row417 : CompactRowOK 417 71 := ⟨
  0x12479065f446cfbb601c3d7697e836b46f5878e681e331cc94633325a9e9932b6841efd183c46f58442dd417743df1fdd39d732b077c2667b0aa88c22be10c7ccfeccb3c287f58a7e4703aacc0990ab0209968fa0b3fea255a28e1213d2d8bba81d1e80db3a5614c3b09e6843775cf368f063146a956c687cb7465abf5a3a9ba12d1580e9fbf1f5fca3a2da9f86b04308893f874565e0bcd020437, 0x11000170003d000000011907c2f314490a4000000004d01000bf00025000001941113d0d0000004c00000001b4000006b0000025c2b2740007c1105c0000000574000001305d750ac000441d04c530003b0440028d0f00000000e505c3d0018d04c00000110001f0742f00000001390004f1c4001fc2919c00124130440005c000001104c000ac000ec000009500000000d31b42f0f4c7000250001156c1704cad38c000000011c170001146c000002907c0000011000000018504c00094004cc4918429000115ec00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row418 : CompactRowOK 418 59 := ⟨
  0xcb1bb33e17b2df98654fcff8de10b7ab83838c5549c077ee76a238c16e798e1aecf8217c958f261782d37ded45f707dba42e2fa4648f950b823022f15ca022f593ca3880236b645b2a86ae20a33838c29cd2f84f9ce1d497684bbcdb037b5bdc8608f55c99b285102049f5229035c7e72e47583f53a1ea6b39165352c6891e843, 0x17000c504400094000000000013454670bc0010c1f0ec0013c0059c1d0d40004c0005c1f000b30bc000740000011000d30000000011224350001704c253a4000006722c0004c002d57f19471000c107c0000000074000013705c000a411094490002b0001111c6b1b42f0ed1b07ca73bc2904cf1000532240004c1f074ad000000d40005c3b001330000004cc7044000010f10c000001d07c9d14c6d1fc000002b0000005c1107c000002f0001113c0038d7b000710000037d2529c00000bf4041d04c0057411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row419 : CompactRowOK 419 77 := ⟨
  0x359419f35e27919073731e9c95a64e955b7aa72822b48c08d9cc965c7e8bb4910de7a7f4e62a59d9cfa1b9b243bdec0a4d732cfb1906a8512acd7e5cdf7c8b9869de4474567cf43f6a0e55157e6348c969e082a4ec7909b4455f59e2500dae7386518bfb8849a359bcf8ae304873d5dd4666c3189b3ab21b832800356cabc7700adcbb90f13fcf513936639b2ef3c27199b5527b6be43c154f7844749265fa41e2a9deeb2d6f0a83, 0x68c005441311c35164000a44325c3d0001100000094004341100061000000001700000074c7000000442f07c2b2d40000000224000002505d6f07c130006d3040004400194000a400000476340004c00000350002b0001305c1100000074003ecb300000254000000004c2b1242500000000676440000000000000440009400001253943d07435000001656104c00000001c41107c290000000017000004e4000001d0000005d510ac0004d67045992b41d0000027400000000000004c000000007c0004ce900017001a3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row420 : CompactRowOK 420 74 := ⟨
  0x3d84de2f0641631eaff3f0ace0cd6605bc792b310e7a44b87dbeb6a280725919eb7dc8c132260e65270a510fdc45c623268022c6472c9f2a7640ec5368f59067948322f8786c662567ed8209e490a20cbf5ec144ff90ef265a2726b7fc62acba7b94901eee399a3ea1676cac00e34c82bc78c482ab378279955c624d423309e0dd4a7879309153c70433144b92dc532918992a6619c0ba0893a6c137e7635eeea8b, 0x4300000000000d4490446504c00000001b41707c00000000000031c00000000d400000005fc134f400074290008900000000003bd5b000ad07400044003c41707c000446d00053000000f41313c1f00000044000bc2b00000044000000005c000000025c6104cb516400044000bc95224531244f000170000004c0000000074000ec130013743c2500000044005ed0700000000e5000d305c1f0002f1943b04c7105c3d001990001d0000009400000134cc2f0441d000170003528ca70944f000000000007c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row421 : CompactRowOK 421 61 := ⟨
  0xdaae9c801e8d0f1288c3da86780946d9ef680ae88615b2d3df25d9eb604129d671c7bfbb0b14971dcc535c7925b8cb12bc4727b5c93af715e4537068773c5da6ee82bf879655c41229994901c9b635f053db3db8db52a92250c5fa326b82c7f55412c7746792e2f210e8d3fefb1bce47461d118fe515f0af7bff2245b8ecf2c33621321ad1, 0x6941327400044670010d074000446b001193a4000017f000251b40010c113045316400000b30d4130a40007c0000000000bf0f41d0ac0019c0004c00000170001122c1d0001329c71000000ac0045561094293bd3740400044001842f0001704c25575910003b1947f00000224000445304c470ac1737c590000025400000170458522c000000007411434000a40013ca30000007d25074530440000000000291240016400000b50003d1ac00000003ec0007c110ac0005c00044430003507c000001704d070a40000025, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row422 : CompactRowOK 422 77 := ⟨
  0x9fde9df610897c604c91d7110b9c96b766620a94ef7aeee113dd376f1ef74712b320b4a87517bfbe00ae32f4fe7cdd38b3e89eb7b1e76875d97269654cbbda9ad5096e10b57138d9676706257e7941f7930ed0776c5172adab34b4c78819c16c9464bb150959d90fc9866e418a7ec8c1fd0fcced1e07b9735061264cccc6101e7be59f449a716f467816ef92b142213c0df132ae6d8144ae7c8683c53f44e7e1cd419b0947b03999, 0x1393c400045150003b000350001d0004328c130001105c000004904c0007c0009400224000018d000001642f05c1100083000250002904417000970008b000000ec002b46b074130000000017000431c4131b4000000005c2f2cc004f4000440000067000890001129c00000130f41d000000000046c2b1ad0f000000000000000000490a400000e304c355d41d31400044000000014cad045390756f04c2f0942b000000d41307c0000000000a300000000110002b04c000017f000001c429000110001d0000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row423 : CompactRowOK 423 76 := ⟨
  0x53dfc3095a89bf21dbd4ee2cd8d96666b18cba350a254b51355fac8befefe3dd21c74e56f29a0ccf0cc88b81dd4de791dbf58210de5baaf033b78d7313a4a1e31cae2c66ce4c07264921624bb3f340a64042daeccc9c60ea5291084245eb2b0bf60fb032719106bd89a014531ba4278d299ee658dbbd3dbb028901f692762ad60ae1ec89d468a1b91416948711b9a91f48d93aa4cf3c8919762d214449f39ff17baac90c2ce9, 0x7f2540010c1305cbf00059000470441305c1d000110000000000000893c54b20c0007c0013c0000000094000450f59c0005c1f184000008b000e90ec1307411000000011504c0025c170004f0000007c3d000000a4c1044130000019c006142504c000ac0010c53000b50000000011000000ec17000000013722c00000c500065000003bc00044491640007c000001107400664170004f000000002f00000001250ac3500107000110001700000001610bc000000011c1d000000d4bf00011000ad0001310c1d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row424 : CompactRowOK 424 75 := ⟨
  0x2b25ee77a8e11dffb962d2612a1d150443e7771e6438a3ea234ea6fffa522391aa83934e8538e267e7cd87d17248491d194dd86d722525b1b2c8bd44a46b1180d1b10feb607f28ee3a4318caa0bcb9fa7d826a17effcf6f082590784c7f3ed98086bf14c5b5bb5b5ba424543282b99925a302f59680c0112606db8f4bb9381c61b7769d61112ab188ae04ff8d017b1b05da7c2d6ce7b74f2ac1defd6b9c83ab2462b7755, 0x2528c1704c0000000000000001f000110002520c290ac130743b000000000004400000170006700000000000000034c1300000000000441f000430a42b0019100017000000001f1944900013614e905c1d4642b0f40004c970442f4040010c000016f13c1f4cc0004400394250000000000044130000011c290008b000000740000000044130000005c0004429000004f43d00000164df074000001110c0004c2507cb51c4003ec001940031c00000001841712400000000004719c000003559c5968c3b4e4b31b40005c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row425 : CompactRowOK 425 56 := ⟨
  0x44e54f997032c2d241617e6d01db599cf9510c6d7efdfbfcb401df8b7ee821c80b2dbf873287dcee960de39b9e157408be14585b00cd511713980e1f81701e10475e85afdcd5fdeda87cc2ff5c2b2ab9c112d1d2b6c97b839a5245a1209e47ddfcb9e1910169fea703bd7197a0113e554dbd0f18bb9b2def0450f, 0x1f0742b000110001313c004646500089274131fc11000950f4000001728c29000004955b000000002f0004904cd310c8b3040037c53044002fd150003509413000831c4e33bc1104c170003b0002522447074f10bc000013d07c00274000450d000c552c00000110ac17000000bc610f48b11c0004c1f0004f1ac000741105c670019909400000000000005c001fc3d04c0034c000a46d044000000031c000000005c1f2cc2b254110a4970012510c1107c0004c000011b000250ac0068d8d001a5074000004f04c59, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row426 : CompactRowOK 426 73 := ⟨
  0xb7a8b26e8bfb83f63a2e85d4634eb714c89a3439102dfbc4029ee0a6d4e3a24d277f561cae3cbf5b9508ef2fd5d7b26f40fc2d7c0745f5110377067c9f3ac00e18acea646ca0d3b3c61c4ee91c1364bd6a8e17fc0a2b8fd26f126ecb8c54386cabd44c8051491735f999cc6257b71ab0fcc23a3eb8e24c4c9409d910a569fa83eb2d3f33bb104229e8c0ff2b2d1850cbe87a90cfea8526b10f2134b5bc2e0b1, 0xad56c7f18400000130000029c005ec1111c000002f07c6b04c291c40000000304000741709443001750ed850000022c111841f000131b4000000005c0041c0004400000000004300011000001ac8907519000712b55d0002f0ac11074170000007cef000000ec65000000006d000000ac1f00035000130011b0007f0001709400000bf000000740000133044000006128c290440034c00000000010d0000000017000130000010c000001704ca70001d001010bc95000000001f0ec110006104c7100011694000001f5441707429, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row427 : CompactRowOK 427 72 := ⟨
  0x5b47c8eb6b13a000523a02612ebeb8b2749447c4c6f6c5ccf4e67daac68658ef5ef519c5aba653d05017559c1b5423344309ee00c0b09ba48d7cff38f77d987637bebe49b88a2aa753772c3f2cb465bc0a2446e3c3db401f83b12cf32a12373387682c46e7ac4b782e5433249cfd83ae8d46af007c13034528ad04706f67c03064d6027c1e70f4881de0f21bb23b0efd7ff639d16a9b69e0092c2aa8d7d, 0x110ac1343c00000112cc2f13c0004c00000f1000250ac0005c1100000000fb0002900000394000955d29c004540005d370001113c290000027400044000000007c002d4000001300000000250740007c00000000005912413075670a4001fcb304cc1000000bc000d4110001f0000005c130004314c000006b0001105c2b31c00094000013d19400000000003d1c413000000001110c000a41307c0005cc56341d0006700000000a30003d0001d37c000011546c1304447000955bc2b5d417000970007104c53, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row428 : CompactRowOK 428 73 := ⟨
  0x168a40cc144837e8eb7dc04fa4aa831241d81aca5ed37a6df11cca571c784ec92890247da28d68ff052c1932931662a99f86d55d01cfef2c161421b70b65ec3a2b9d79be8753521ee3f62161ddadd9f044a853bfe90fbbd8393ad8c8a8b188f8176eec1f4790819d8bc7e9b9ec34802b09aeea7cf102397d7a7126ff2abf0a060b078663e1701709f9076cdf19aad8d8b3d710fbcffd6777cf77b22bf254b7bb, 0x250001d29c0004c350ac29184170001d6440000083044000000000000044000000004c8b0002f000b50001d3a40000000000003c4250449507c3b0d400000005fc0043c0000011001190000000000000170000037c350741f2b41305c000000000011000001640007c8b0bc00664e310c670ac000f453000000000000000044294353907c2b04c350000025c7f07425044ef05c000a4006342f0000005c9d1c4250d41300000000114ccad04c005840000011305a30001d0000011c0000013000fb04425000000003b28c0012400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row429 : CompactRowOK 429 68 := ⟨
  0x2de9c10c671f995c92b6c855b54f1607ea09c79a2778e4bb8b554e7a76838f0cf66fdf18dd5c73faee26ee130d7bc48a9845b9c09500405d474341219f809fd4f74ca400bc0dc9724e628f8b3582de021c57d84e2339ea773f35476c995b14e5f62c76a5a521a7f2e8a663dda095b8eca137a2da5c5b80e8d7c2be9cb4c25f8d97db77a2499004ef5dace0a884823f5cdefc21db23, 0xa40019c17000000001338c2f11c1f00000194110003b1646b000000f42b00043000000bc0029c1700029044000740004c1700067000001fc000001113c0025413000000015114c0004c6b41d4b0002f05c610443d0001d000df4dc2b044b50000010c8b0001d000000003504533000000940005c7f1b41f2cc00000000017b000833156f044000016105c00000000441d0000004c2f00097000002fc13000000000007c00044253bc000bc171242b0004f4042946cb504c1d6940000000000110001f0019137cc70012504c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row430 : CompactRowOK 430 78 := ⟨
  0x1fa48eca65f8d50ceb59dc769fb3a7794343b827ae5b35f76418b28209c019f88cce68f7b4343e88c73ec254ae37410a6f2c28c5abe310f86a45be6a2c6687ee4874b4816a871a6a14c7d4e617226c70cf11d70ec43f28d21d118ee6adb4ad424120aaf4f878c55e0563d916fb6ab3732d9f6fe3a6a690297973ac062e5557a484a9b98aaf2d77fd1ace07d49e35eb53c1839c808a42d0a83d23081b405bf8ea09b281e22711e85195f401, 0xb30440004c652b44f00000094000006d184710740000000044000d4000a41f04cd30000000000000000ec0043c000941104c000000004400000000001700119000001b4290aca7164170001300047000110f4e5000290741f0007f000000002f000003c4251241105c0000000000c516443634000941f13c9d0006b000290d41104cbf0001f000003ec000f4670bc1d00000000000000000000184000001325c170001f0013904da30001107449000000441f644530000000013000003a400000e50004f001191640000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row431 : CompactRowOK 431 73 := ⟨
  0x3dc25364dd55741ed71bf58cfb12fbe165a1c14936b8a4e35fb9de3ddd1b590d7f5c01062cbb4a8fce23ab64164e58c2aec94fb1af8252589d94432d5c8541d5cdf9915841edce16d12dbeeaa19e68a456e7c601a936e4b376079e94990cf2ae3b7ac833e62cc2f57c7500fb0a71f6768d3f295adc572b14f71d5f32499f82b981196174dab794803464848902e5ea67dea4a169aa397adb709295a2d45b7743, 0x6bc0005c250002f0001d11c0000000044000005304c0009417000004349734c000000005c0016400044000001300000044002cc000f40005c0000000000130440000017000430ac00094494f4355ec470009500000000005d41105c1300000000000445304c000004f0740007c49000000ac000000004c00044001b4001ad373c4000000034c0005d850441f0013352c9d38c1100000074000003504c83001150a4000942f0008931d07000000002b3ed1b075a50a4255fc1319ca70446500017314000ac0000000000bf2d43b001af, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row432 : CompactRowOK 432 78 := ⟨
  0x414ee687a135a8840042e774e046d61352ef6163ccebe2e3b8f086f5ceae38bdddbe69582d56b49008ae5699f0fdca3a65e54311142e15dba2103dfe5076a71a528735e0280e93d4364409a9edfe1d326a5736b870ab8545d9792dd67b99c4071d0d431b8c381084bbc460757f4c3c08fbbfc44462e6cb0db68135ee657715782d9f4d8517976232c098829832656e2c66999b3f311f647df002b34931d21e0392897a6dbec411e24a8cef, 0x3041100000000490001d044000001700000000130f4000740005c000ac13000000000004497000005bc591fce304c1714d01000110ec0010c0000000044000940007d37664000a46b0d48304c470000007c3b2d41110c290002b00017074000d567000000451b000000001d0003d0001337c0000000000000000007c17044d30001300000000250000020c130000000000000710a43531d0f644000008904c11274001844f04c2507c00000000ac11000000000005c000440010cc100000000170000007c1100000000000bd39, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row433 : CompactRowOK 433 63 := ⟨
  0xd78abd2af9d73e7f52ee150a6c51c3363fc825b3669e5da9e72bb97791efd27944f298c30cfde0b575a6014ca1fb44ff190c67efb075f85923facecee9e0cd0c115033b9c817fa571798fe87767f265d859442f014cffd68339648f98b1a11bd3729765c044e6733e91bf7146fb97c1b0ba277ede8efed472cef47ef9f87f1d02cd972db20359930806d, 0x6c4111840004c0005d15000a70740004c25000351ac001b4950001d0aca35d400000000001f0001700043000350ec000440005d510001d0008356ce304cc5000bf59c0019cb304c4f00000044431b5250f40007c170002504c000440000059000000a40000071000000001711ca30740019400044004f4000d425044e500000000000ec2b0bcad5fc592d43d07c131fcef13c890013905c132cda30002f000000005300011000e300133000350446b0942904c1d0004f0001f1243b000000001d0000000000000530bc0052c7f04c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row434 : CompactRowOK 434 70 := ⟨
  0x72c853981d756d88c40457333532af7875732587014f1b00290c337e1c0f81435f2e28b9fdda47206ade65a26d0923fee1b82c302ee748099014b3f6ad61a46c8289f71bef6208e7090a1775e6f6c92cb37736193e39a1457edb378b1093a430ef288e70a9325533128cd5835362ea389057221a8c79fb4131a273a83916a006744ba35f813d3dbcd7bbc9bd57eaf672d96b2969a15484bbc8f, 0x714041f0001749400000110740004c3d000000001f31c003941d0002904400000e93ec83000350000004ca76649d304001950d0001119c7125c000002f000170d4000a44704c0014c2500000000130000000000044000a40013c252b40007c1700137000470000004c175742b0441f00000000001fc00000000004304c110002f1b41700013044000000000000000253a4650ec000bc110014b00000000116941305c000004f184000002b11c172b5071fc13075195ec0007c00124000002b0006522c250011504489001af04c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row435 : CompactRowOK 435 78 := ⟨
  0xbd82ea60e1d1621f1de954a474897bfd014594c64f0cd99eac5f7d0624bce580a711dc79fa6e8831e29997cc93ff8f121ae53bb7ed39977c0eb6d6323d0525eceba4ee84b8c6288eb76b7c1d343b97fdf6ce8180027f418f770b416cec6d7d27afbf12755b06a3fbd5dc6cfaf9a7fcc2f33819da87f275885fea42f361fcbea6938f532555703d3a402919a3302f831375075dab51c6da8c8e9d4e42b5151e61a1dea869c4d1e18aefa241, 0x110000018400000000d42f000bf074490000005c1f14c3b0001d00000000170019904c0007ce500000000250013300000000006141707429000000000016413000000441f0000013c00000110002520c0028d25194000ac17000000447f0000000047000c70f400164003c40004c1d0000000011000c105d51000110001f000001b417194ad0d4000003b56c43000530001339400001750001d2d4000013d000350001105c002cd0100011000000a4000010f0001d000004e4003ec1122c13000004cc1d0ec170001f0004710c836c400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row436 : CompactRowOK 436 68 := ⟨
  0x1a2444c7b14921796a00ec2cf309c5db5d752dcb4e62776741092c660470ea2840a38f15f9677486835bb8c9d254e828e11aad3f6c12f8fb8cad2d0341dec7b8014bc7d128e60ec7efa1258c162382a5057971d522f92f6eea0acb65d8d893a400e6d8a956eef24a036bd14a1689be745184ec5d99bf78189b9d5b61e09c62ce94fd000fc835b076a82d005c9f1d2d305d87c77f749, 0xac97044290001f000131ac000740063413000170ac590a4000442537cb546467000110003d00000254b305c00094000002f000530001d0000020c11000130a4000007f0f4000002f000000446d2fc3507c252742b044e31251b13c0010cef11cc5074000ec134f400000000005907495000000000000017000290001104c005ec004dc0014c00094000002f07c2905c0004c0000000434590741704c35000000000011c6b0000019400000002b400000170000022c1d0441f000a305c00000005741d0000011c006bc2913d010442b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row437 : CompactRowOK 437 74 := ⟨
  0x56c3f2964df197a92a74619ae2037127f5fba515e61798c78503164f2720ee7cdcd1f13ebfcb4178cd848c9fda3b71540880a3f2409e093068169e4b0bb90d19b5b873aa8297902ed593081ed62bc0abdde6e4843b21326fe8a0092f045b4c5176153b6d55efa79921663ce6f31a7485cb75d6ef382f01870aed2b4065c7fa26614cbfbdc855cc6c6d6e202d5a8dac35eadab694564a70d7f5c12cb1012c4145157e3, 0x135840052c1f00185664fb10c0000011000001240007c000449d0006d04c000002937d7f0000020c11000000001704c0025435000250a40004d0711d6f1ac2b000000001f000003041104c00314173a4000007104c2549449000002cc000f41f0441d34c6105c2b4540013c431ac2f044000000000000000000002b68c350000004c0000000000000001107c0037c00000170440046c290001d164000940011c1114c2b00089000000006710c00000000d4000bc0004c6d04400001513a47104c25000110000005c000003b14db100000000000a413, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row438 : CompactRowOK 438 71 := ⟨
  0x4cb55fe9f28a1597618e91b3313ac303cf8f116255af1298e7249a37cdfcec307d270a381268e6ba706a620e0eb34b78d966606a4d7a8e8c95ced64abd6573d66712f74569c1637369a28e7c5fe36ad78dc50d6ebaa600888e29a21cd2a9f3a5a9f35dbd7f56da473b12d14017f3b94226ec6472118c16914a366d0472d8aa83773cba71239f750e4d2e0eb5aa6e476a532253d40a7757d706fc909b, 0xad00139044134dc7f000000ac0007d190ec005bc1d0001322c6100000044710940019400274000d400000b50000000095074f1644110bc000000007c1300017000e50010f000110003b0a41f000000000011c4905ca734c13000000000004400000000bc3b0442507c1319c0000000000590a41300000000172542f0000000011001a52d4004f4c15440031c3537c11000003141d11c170000028d3713c130000007c0029c000001100000000000741100065000000004700000000135fc2f0940005c0004c2b3a40020c6b19cbf, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row439 : CompactRowOK 439 75 := ⟨
  0x1ee25e550232e92186594663c535f67e1287dabb1d3d963ff10be3c31a1eba94fe08eb68340d2e266473d18be2619d1dbf4d8fb148682c9539d1b27579751332a5ee74c9750377266dda3da3d481b1be3972f03dd452cf5fe645b53c933b8e490296e13cc896ef68aa7ef20518698009c07e95561845263f7eebdf3f949cac4113cdf88c1ef86b66e96e451464e58504f52df79add01d5e9a926dbd4779fbb494c7ed446c7, 0x6dc1f0940018400000000d4110002b41c000001300017000000742925c0013c0007c0000013000000000010c175ec0019c000001d0f4170009d00011000000003b0001100101000003ec130ac002240011c000001100035495610001307c11074714e49700000000003a5a30001d05c000003d0002b000131942f05cc7124ad00000254002741156c0046c000443d13c61000670018d074ef000130000000000000000a4250450d1fc0010c0004c00000000000007c1128cbf2d40005c0004400075af19c000940004c000a4000001104c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row440 : CompactRowOK 440 68 := ⟨
  0x585e3c6ba12894b00737ca4cf8f6cb7430eaa5f32c6b577ca9c7b45180ac9ef8a4aaf0f95e6f8ef39ae6b8a1da9fb155fae7316bd8ba871c0abe2946caf9aa7fb7f8cf16d041c4eddb0786656774aa400e5415b0eccaa36129c01466f93f8b03f3e86cd2ca04897cdff347687ad365f336fa48abee9eb036453d622ee40e9d70da3fd4fe286fec4bb784dfb40aace8c402133570a11, 0x2538c1714c29000c507c0004d25000110746d000614cc000001725c004e40000047000250006b04400000000ac1d0000004cef00000254000001700000000000a40011c6134c170d45904c0000000000001241f0bc0007411001a30001320c00044fb0001d0f4290002b0bc00001a5000000004300049614000001114c0005c950001f001194540005c11000002741d59ca70ac130002f13c000000020cad05c251854b14c000ad3d0001d5d41f1b41300107000000755d1241f0f4006c41731c110007f0015128c8b000716dc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row441 : CompactRowOK 441 76 := ⟨
  0xb84e30e4c134dc2401241064d56e83bb02344c88d213b3308b41e56f293ef0bc21504de9afe1171a071e05f76825d46e39f27a94e5d9de23fa0aa2a14d7653786c017be14f6536fe2ff33ae71bc1153d34b917113e768d6e46021d2abb27e2e302520c1e3d6c0aa9228871d44927f02d7d23fc73ebf609633cc17d1943bb2262407d65c9a75c6e5b4eada4e0e50ff6c8b40455bcd8be140710e505b192474f1965727b2587e9a1, 0xac1110c1300000000110bce3001010743519c002cc0007c00044170004704c292fc1125c3b0003d0002500035000000000004c7100000000000001330417254000ec000001f1b42920c5304c0000000000170440043c1d000000000005c350004f07c0010c00000136958d0001125d7f22413000f1000001240038c6d044bf05c00000650a40000000000831ac61000130017500025000110ec29000000005300013000000004704c2f0000007400044c500065000000740004c1f00000001912cc13000112b4000940007ce500000044000015b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row442 : CompactRowOK 442 71 := ⟨
  0x117130909c1d27452dff6a33dbd1a260e936b2427520dbc8ee1221e870b675604b916f3c7e851a353086b0cd49f3ebdb13347e2147df02ace867b75d06a99e28d76def59341c9e7fabc93f4526faf8e083459061ba2517d8482846f1aae9d48ef8244ae9a6893d0361bf54e7c6ea3bec770c8ce6abdd79695521d2d014b531536f23d76131d35d02951996f2e3f61ec6711d4dd6671cfa324f306b3f1, 0x4f0742f0f4000940000107000490001710c00044f1000470ec000bc003a41300000224c10002b05c0004c000001146ca7434df4040020d3d000000acc70443514c1f2cc610440005d8568c0013c000001f05c0004c1100000000000003d00013000a32241d000000001719c000003b0441f1c42525c8b04449000000000007c0038c00664001ac00000000d413074111fc000000000017094000000007cd30002b000000003b044590740000000274130a4430000005c2b07411000490d40000000000000000007c00094133bd3d0f53707400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row443 : CompactRowOK 443 68 := ⟨
  0xe2fdba3526fa98022242a582519a1b96013a503c354d6b8c86cfe45362f87c8ce43add5a2eec2d965466dfa6737f3519fc6177456748be1e0a75ab359bd3d7a89f6b6bfcd194b7029e07a0a1e50952dc14d3cb7e09c2319aaee3d39cb639ff5680c3e24c1455904c0521e4fdb765fb823eb305d748c21a3f51bfe149b0d1492f0626369dbb98a129a1e0bda91fc1de590f4d73298d1, 0x6ece50a4000000052c1300049000001b42f22413000110002905cb30448359c000ac004541704cc50ec67164000940007c9700047000df0003d57417000000942904c000003b2540000000000110d40000049074000bda5000615841704c1f04400074000000030411000003bc00000e50007f00071000112d40025c290000004d330bc53000171840025400000290446500000000110002f644130000037c43000bf0001d07c1709459001af0f411464000001d0000004d0f000490006704465304000002b0001100000000356dc000001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row444 : CompactRowOK 444 77 := ⟨
  0x600fae60cfaca4f0e6a1bb6d357dfc468fc2841d819d7898cf0c15fe71e5bb9d74af4ed4b3bd9a114fdd1480f8aebe5790e79041ff213aa90a1515737d0e4fc25a70e8664906a4dd6637c6f348b7b5019574c9a3a9393046db242165cd77954a5cd056566075190132a8ed34fac9abdad3e3184a4141c845049d3b30cadddaee7b43795bfd6f7f20e1db0683ee5bcacb9c0e2077f2dc71bb7997a3b5a170dea3c99c1300c97f26064cb, 0x89000110000011c25434174941f04c00000c70d40029c7f0003b0001100000000000001d14c00000002fc0005c250a4000000025c0005c000001f00000044001b5331c42b0000004cb30015b0bc005ec132d43b000110a4174e40041c000d4fb000130001107c00000000a41304400000001240014ce51ad0100000000ef04c9d1642b0000000011000d30000028c9505c4f0001f0000004400000170006114c8b37c0000013544002d4000942b0d4433c411075b100000000490002f000000ac0020c0000000000000001d0947f0458505c0000047, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row445 : CompactRowOK 445 74 := ⟨
  0x4e65b44ebdb6b36285e63609475ee34c3907f31ca4b90f8024a079d22f457b3ba7f1d90e77a32b166c006b15f8634fd7dbc4cd5bcd6d58c113b84f7d978b6603e6bd549eeb517475863063cd72d89e3c07beed1fba39960d8fd4f4cdf94de9350031df09f39de37f629840c2998d118bf10ca57ba246c09b618340d4c58d840da415fb2b138545ed00a93de69a11e0d9890712e3446c54d453c93dcbbe948e7c7aedcf, 0x74000004905c1f094110a40000071000000458d0001310c003bd5b00013074470d411000000ec000002f0457b0000004ca722400000000014b044000001714c2f0ec0007c3d0000005c003c4000008b494a30001346c1d0000031c00000170001f0f400000bf0000005c00000291240004c00044b310c000016f34c002d417074000455d11c000000004c0007c530013322c000010f00000404000f413001af05c000ac6d0440004c250016105ce90002f1c40031489434130f400000000000000000000000742f0004705c110ec67000006ec13, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row446 : CompactRowOK 446 72 := ⟨
  0xbdbdc2d5d29767978fe9f490389d5ce291d6e618eccb35a37b8ca6c1bfd92a0169faff3d431f34171a816c5c75dc09293eab8ab78e25512249b54217fcbf2273bcdd8c03f8213c730a5ced693614673c7ab652b63ee4ab57fc898bc695441d4dc6d775def29bc540496761fd52013c17af02ecba8b9df9eb51122de529afcffb2786d0c440f5baeea0e34204d24872d4f4bb5fcc4b0877d94cd6feaca5cad, 0x1110c0052c000000004c000000000017000c10003b1fc470440007400000000001f10c8904ce3001071642519c00000532b46b04c610000013d1525c006648b0440007400000490a411464a707c0005c1307400000591955d000110a4f1000250002f0d400000a34dc0007c4930400000170ac1100000000000bc110003500000000ad25c2b04c00000000000020c7f04c000f4255fc1f6bc003140005c6d00011000000741f6c40016411000b50ac350001700000000e90018d0001104c290001d000110000004c00000350946b0001d000f100000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row447 : CompactRowOK 447 69 := ⟨
  0x913e971fb0455a08a166d91b367deabe3c1f5fb5ca66bc929d763386d7fa207fbee57acb0565fe6cf4309e018a9c3f349f2c9d379c918c3d214f9dc4ebb01b8fa7c23359670a73f6268161ea396199a57d2992f5120eda75beedef7928fcfa0fd6890456fcb5660a4ef245679ddd51bbebc5248eae7652242f770942e30f3ea9f495a0fb7b501c57197df0b89113dd7940db90790c2e7011, 0xd30000054417000134340000065224000bc1d0ac0007c0000000044172cc4f0ec29001670013707ce30ac00000000008b0013d00000000fb04c250003b0741700013125910446114c004941d0001141ce911c00000000bc00000001ac0004c1156c00000000442b000170bd0f0001309435000000757f0440028c001640000017000bf0000025c000001305c000006b0441d0ac25000e300029000004cc1d6c40027417094130ac003bcc10a47f05c1f0448329c000000013c000001d0000014c1104db74e40046ca30001307c001246500061001a3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row448 : CompactRowOK 448 70 := ⟨
  0x26540c98b86c2dbd4b1dd2c51e6e685e66a840a366f2e0c7a30f34255e674b480e3da0ad2b8d0659157bac684391dadce3bdecf60a3408f1d751fc667fa360fba3acc5e66b06553c0b66c18b5746d1442be67302a1710069b42b57200e764594474396ca7a2ea0f55c64cd29f80d41555955a6e27e513d7cab67d89d5c6b42239e0d322501ec6172d8535a2efb8a577b215f77917a100c787b38b, 0x11000b50002f2fcc519d6f000130a400000c7000712740005d990442f3946b001610000000025000130004f000000001f52c110000010c2b0941719c1112400000000001d04c000003b2cc290d4000007f05c001ac1110c0004ce934c0000053000000448b3140011c00044000002505c130002b2b400000004dc1f0003d0d40000139044296bc0007c001942f0002505c6d0000004c1d38d0f0003d0ec4f57515000250000007c0004c472741100000000130741f00071000000000005c000001d2244f04c2b000000d56104413000000bcc700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row449 : CompactRowOK 449 77 := ⟨
  0x214c76f84f77a5165eae7eb5679c0f1348e267267337a2648405e29ee98e712d02021d0180273b13f37e1eb6c207064e70cd7095b1eaa62547860b46d3e1a5687007f4cca5a13b0fdab8b7ec57f99d619006c8e72336ee8501e573319a6422d40f202d8decfcd2f3290b0235314116a7b763f04284316e95ff173f1e63a81e2ab3cf4444a4a6b8532909ee5a878583baf230d130472aa6363c43c64058943fd223cafe8b30f03f07f031, 0x7040009400000a304413001a500000044000a40022c65001910002b0f40010c11000e5000590000005c00000005d4000001d00000000000001100047185510741700000000650000004c17000001c400164000002f0008b000110002504c490000013c1743400001190740018425000000018d044002cc3d0000059c001ac000008304c1f1c41d0a4b50000005cf1000e56c4130002b0000041c110a50137c5310c000440000059194004cc0004c1d07c00000110000004c9d6dc000000007c000002911c250bc61001bb044c10f52505c000001304400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row450 : CompactRowOK 450 74 := ⟨
  0x19d2a719919de18a23c38feb456c188e11f0f9dabd060579941d9f46071b1b935955272fdd2999acb5ae7be488b632a7514fe91ee07811afe63b79fe7a6a79b4e35aa53b8b1f48b92eaf70ad7c5811fddfc390eaaddfa9569f57642ccc7587e72adb9359207f726e99933957ee6798104abe8880d0f452f17e7c12d343a97a28863f42728aac2063459fe7dbc9ab535d72ec1024cd0680a2d311031625eef3a85dad51f, 0x1d4e4350001f0015110c3b00017000a7000ad0440004c5305c000d4000006100000094bf000290018504c000749d044000f41300049094000001d00000000000441f000c7254110008b0007f0002b05c00304471b400044250000005c002241352c000748300133000000001f044000000000029044000ac59000000001d2fc004540004c003ec3d07d370742b14cc519417000e504c470001f0d4df04489000c70003d4f4110000000067000000002929c13000176dc1d2d41f0000005d070440000000000001fc000002b000000002f074000000005c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row451 : CompactRowOK 451 65 := ⟨
  0x55402a8e86e8ec8e2fcec2129695ed7b16a0b7fc613f15d4f24271398b6b7ecad539afae1f4810c09fc4ecd6413fe5bfccf646b3c063a8577c4dc397731391307cd7741a8b8537bc7a0a2f3d4e570386184bfdd68753f9478ba54f4cb7d5c95ab7a63d28749a6c9b7bea3ddf63428de904f9b3524234c3509f9900b089cdd2a0592d00769c2c89fb9f356325f2f9011, 0x6b000000000020d850001f0000004c1146c430ecc51b41104c710ad0f05c00094590001d0bcfb0000005c0028c0012461094000009d4341f000290000000000000115849556c1307c11000652242904c4f124430940000000000110740005c00000110013d19c2f0001704c003bc000001107c350a40007400000000f4130bc6d05c000003b0000000025000890000007c00000005d4d304c001ada3000000745904c7f6645300035001910442b07400000000006d000000f4002fc490443b09435045bb52c83000a7074002741759c2510d190442b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row452 : CompactRowOK 452 75 := ⟨
  0x991eb82e33c25d52c89647afb93b08666de41ccdda56ae9909fed04df6a5164d902f86bf4a9c79b396b64bba817cef8980538aa1a6c16cd1f86dbec8d8494a33947f6135aa2a14671ed7ce387b36834c362db94423f7c17ecffd65873ced5297a04249c20d198812d8eefa593a72342e6023328735005a179e830c54652160f6b8a09a4f5bda937c2d4ecee919a8d59a93b843a4b43ebc1be913f363ac8d03d3e115744275f, 0x4c002b43b00000000e91fcb500000000000000004d39000170bc475bc000005900000000000a48b124000001104c250000000000044172242b0ec005440007c9d254000006d0000000049000110ac001c42504c1d19c000ec003144f1ac11454004342900065044000d40000053184173042f00000000000006d07c003bd010441313c7f000005740004cd30014b0f41105c00000001940037c1d001370a461000470000059c13074116dc000f5a5000005ec000d42f000130000010c170013d001bb00029000000010f00000304c7000130001f7049d00011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row453 : CompactRowOK 453 76 := ⟨
  0x29f70e9da3d9308c6f8477752898b38f1544f43bd95f57eaba32760e8679a9951f256de40815090f98961ff549dda2cb9c4e74df0f68542de4ab4d8fdcaf1f560a9d3813f5d5ec8376ad08d22d3988fbae3a57747e2cf12e7fe69b0c4b11d1efe1984e57da7638ee8c970263d227ab71e4cd33b553ef205c4b8bd4621956fba70cbb0a1d53c85ee303d6ad3e08da61d17561d3d1645e75553e1cb60a18abac5c6c8a040f915064d1, 0xa3000170001129c0014c003a48319c1d000ef0001f000170001300011074ad0008905c290ec0049400000130440000000000000002900017000000d400000430005900097000130002f00011000000001331d373c4a700053000000947f000000f40004c1704400000000002b1644719c350740004400665a33a51b07c3d094000009556c170004904c834541d00011000250002b0001122c291fc1d05c00000e319c6d04c000442b000650a40000000000000ed1904c00074000007100000044002cc000000000025044003ec000000004c2b13c47, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row454 : CompactRowOK 454 74 := ⟨
  0x5daa0582b91574ad466c3aa8c9db04973fa4db090f0ef601406438024b67dfb242eb1f857d103b3b5b0c3709858801edab052b68576c3c6118bdca6237ac81a5781b1ba0de04e09bac71b6a543638fb523473a1e421e2b114a2eea1f0da8484816e164242595af6f5fd81c46ce62e09d7a6477380fc880f6ae3185e8fab221baf1a1b222205af5af9613cf5f8cdefd6c6683aefc0c38a3a0ba6783b543d7798e1b6db3b, 0xd41f0001322cd305c000441d0000000029000000940004c000010f0000007c00000ef001390000000017000430000019cc104c1105c00000000ac13044000bc002ccad000000000025c0007c110ec2b001af0000005c13000000001f094000746100000044f111c0000043044fb29d5104c0000029001331ad6f000001fc00000003142f04c113a41f0a41d22c00185a50943d0441d13c170002f31c1104c00000e30000012400000000006b6341120c3d4341f09411001bb000134e4001c400000000001300000000005742b10c8b05d07704004f489000003c417, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row455 : CompactRowOK 455 78 := ⟨
  0x332243888d7f5ae26fedaf95df67e04bd9ff5df2a4766d1a7a83d7ca3ce37c4acb4df3ee850ca9aec08a3494d9223a9b53f1894a87fd485ae2df0fc232d152a01cbe9a893f7c346dc6193414eee173d3b772ec10324de81f4c29b65319178b09115fa01da82fd044c0bc8a531c16f1a12344458fed9e5c807ff5b0ed5f3ffafe6756db1d9286d3732beb380b795214f0dca925a7fba5dbfe782a95f444999a8f1be8390e03377362b9a3ab3a7, 0x113141f13c000d4000009d0742912447000000002b19c0059c3b04c1737c0007c00000000017f1b5610ac2f000000001105c0000013044350006100017000005ec9700000000000446507c00000830001d05c9d001b1000d30a41f0001746c000440004c000000000000000130ec00000000000022c25124000000004400000fb0a411000000d41f074bf0000063459000004640005c00000610001139435000000001f0ad250005319d75000002b42f0441f0000004c0011c000f4250013304c0056c111b400184000bdc11fc1d404130d40054400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row456 : CompactRowOK 456 80 := ⟨
  0x2d5551d17cebe5eef0d0bfa9c0357c85649ccc232b1648f1c95f6de9aadb20c8ae7d73411f06a1ae21a82a40733d9c752b1497d2a3ebfed86493149fcfa099147932643a755206fa07f8dab81a56f1a04bee785b49a2520f5fcb46f63380089c478e6f39bd341529c8727c056acdfd27bf8c7c272c86946998f816e73d3474896580ebb8a87cf90a79cee3f196be07539bc7bfdd35a7cacde04b285a07c450346705d95bc7219ace2f886ae0f76c004c2f, 0x4340005c000001d000000001f3c417000000004f0011504c00000250001100013000fb05c3b0440000000124170001d00000000a30a42b164b3664130003d044000ec0000000000350740004c00044000000007c0004c1110c00000292d4000009d0d45905c8b19400000bf000000010f0002507501000000ec950000000000044a304c0000000000000006d0000025c171ad5b000490a411000a700000074135440038ce50000005c13094890001f0004700017000b500000044710940007c2f0000031c131ac002fc1704467464000003b000115bc13000610001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row457 : CompactRowOK 457 77 := ⟨
  0x200b58dd7bb7123858fe9d5fa63f5e4e1a90535f1de0a64cbb19105a4979c8093c6ea3ae88019a11acb5020afec14797f4090da0f0447197605eea8d94d79fdb682ca59ec282ae846b829b2f8baa79557caad38d4976cc01857e6dd8e8b0aa682bbcfa0f83f1b4ae0f44525d82f58b58ee9785eb0cd5d1c1af91fc0f1b5050f8665bb090db9a9c0f6d0a412896c4423a86c580b6636c59fd35443e46965dbbe83d2a578153a2b7df5239b, 0x7244952c1300059000004f40005c110ed91000000002b094df00000194430d41119c00000000742f314000ac0000017574130a400001a30940005cd310c4f0441d000a346c29000c70002504c0007400000350bc000008300011000000005914c0000000000000ec1f0bc004dc250000004c00584000001d000000001700000094290440004c003143d0440004c000002b0001d000000bd0f044005fc170d413000bf0013d0000004d6f00000000000001f044003bcb341c61000000a4000740007c0011c004cdc100115000000ac000019120c002255d0942f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row458 : CompactRowOK 458 82 := ⟨
  0x3a8fc1a38e06fddd3d7ec044672ed26086004d665710877dbb3ce3dea65972ecfba7aeead4e9506a379bc5fa9d4f5f3f9819a9194e76e7d3496ddd72b59b064c480d3159eb67723f7cbce0ffc7d844d261730717b955d8d9d47581cdae671f2d582a96ebf5ea5daa3d99d5d6f4975d691fb08d7ed0717e031ff3acaef88f0c18c7db5c8ff1a14cb4cb20f50055bb20bbb5ca255cae634a924821eb51c0c4681c464e04510015cc709da76d4f1ee6dc2fef6d1b83eed, 0x5907c13000c10000000000000250440037cad000000003b07429000136bc1113c0005c00000110009511c0000013000000ec00001750001719c0022c00000290740005c4f000536941300000044a30000004c00000110000007c170001d124000004319400000000001f0ac0000011000000d4a70000046c25001b7000171c400044130ac000000007411000130000034c4713c650f4000000000011000a30007f0458539400000171b40000000094002d48307c00000002b537000ef3041d0ac1307cfb314000002f05c0056c00094000453904c00494002fdc9, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row459 : CompactRowOK 459 76 := ⟨
  0x136699290a5d4f56729c65700ccf21fe44281d350fe35b1ee4df68a9c32e67e50b3ad0feecb64b8f08f83870961d627a099d3af23286af7b7d5a2090891770bd453726aeaf2f2a3b5abeb7917c0721f6bcb400f0bc724811319dd9d19471ba63f451918fc035ede018c9a814873d08198cd74562d31e85532a74a428afe2d2983e72fef88dc702397e7f1ea85537b8c35e7790b06a5ad8821c7a797a4c205a30086ab42da3072026f, 0x3b1b42f05c00000000016714c00125a300013000830a465454470000000011000000ac0005c1100000094006c43d38c1707c0000000000110000009447000c1044000007105c2f195010004f164110a51904cef00000000000000014c000ac1d000005ec131ac170f40031c1300000044170bc0037c00000001fc1d0000000013000000003d0009704413000290ec000000005c8309400000113a400000003c411184000001d2243b2cc0028c351c4000440005c0058413000670004913c3d04c00000000010107c2b0941131c001640014c00000172b40072400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row460 : CompactRowOK 460 70 := ⟨
  0x5f8b951eca02fa4ebb2796127f5e5b48d0233baf20e1d1c9f81de68561fddd3627c725cc1a4af00ed2e3b45431351763bcbd293bfb7510f014cafe4098bcfc786d31b97cc506004157bbb058d4e0c730c1392a3ca3530dd17fc003ba36cad8b8f42ba74423ef7a7b7c55edc5c4f9ef40f0344b9e554ce1d04915ade9cfdae4980951cc923336fe61a5c433fffd5a7ade3a1e82040f2ef37bb04c7f, 0x3d074006bc1107c0000071000000001105c000000022c1f4347f000c10000014c00000251ad6f69411000000740004c0005c00000bf07c2f04c115742905c000000000000000004e41d04c59124430000000000000b513c1d1fc00044000ecef000650a413254000ac00044350001328c1f0740005c5920c001c42f0002b000170013300011584350000052c0010dbb000000008905c0014d750000004c1f3a42513c11000130ac000002f074f110c710a43b044830004904c000d40028c2f00137094000004f0006d0001100000000b304c00044670941700029000df, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row461 : CompactRowOK 461 72 := ⟨
  0x56dd6e6afeef72e6e1f5ff7c0b657514510e2e77b2ce2bc1c9dc7225dc39739e87ff79f9f2b3b8f3166f76a64cdea67a856719d7d6f02b5a6b06c15dd4935a827b23b0bf6bc581c1eb80a7f4b90007563b558f6f87e7b0fd6554d7d637721f0497bae20c6cd9083c6f2ef422cf7cd8e9c82d4967f6f7e65faa306c3539183ff989cf31ca315b8a688552ee237c4b1302f3434fc6f59e5d70d5e75670ca34717, 0x1cd46d0105c2b044000001f000000bc0004c00075b11acad1649500013001510001d1b40000000000110d4e30015b0951931ce504c4f0a41f25c8941c0061411000003c48b0ec130001d52c000000004400000003040059c2b000d30000005c002540011c1f1243d05c112b400164005d4000001f0d525454000000028c0004c1740411000470a40066400000670d400074430000020c000002b0443b0001d0000004400000650004f0000005c001ac0029c0068d0f00000001070440004c000017f0013d2fc000000005c1f5ec2500000000110ec00195c904c350f5cd, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row462 : CompactRowOK 462 73 := ⟨
  0x17f16a69d854c6b3e1f0aeb9caef4305764f1fc575e7c7d133ebc4a3a1a5d88aec112654dbafc68280b5185e1332ea13e15ee15b22d51a053d5d8727dded86c0e434ddb0a14d5f3e5a58fe6908a46d7bf57811112f04f0cbaaa03837111ba1d712f3fb47938916c4bfa9bc88d6b7ddd6dcb072d3a0d4747759b9ad5ec0e25d9f4f116d7d7c522b6bcffb7c76ffeac70c49b94153a7f2e8b2d47b127dea94bdefae21, 0x1c40005c00044000a40007c1105c5925400074430000004cb30000007c290442b2240029c0005ce30000004c0000000074000002b124112746b07c610742f000000000005cd3094000ecb53c4134e447001b710c000bc1107400094000002b4640013c0007c11000130006b001990440005c0007d5d000000000004c250000004400074ad000000001100000000c10000014c170000004c610000056cfb04c1f454e900000314000001752c0013c3d0001104c0005c00000110001d0ed1b0001f0000029c255842f001a50001307c290006b13c1704c6711c000002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row463 : CompactRowOK 463 74 := ⟨
  0x6a2accacf640066ae18bebe31b7453e68f6ed2ecab12d6d35d37f1bd13e4bc0e774b7c83998229923e7497882a9955d37154da300321108535170c1fc14ea8aa324efacb8171c584c15a777dd76d4a731b8d5b1372164a60143e3d38a05d6e06b81de81d5c6b263456dd7d7453431bdc180d61a26806273b733c0418180f1560bffab85f02d1c0741cb94675fa15973ce5a6c43da9ed16251d2cdc2a49c3f82534bbaf27, 0x73c00000110010d074002541107c17000000ac8300013000000002922c00000bf0000000000044000f400124670a40000013394590ec000d443000004f49d00047094000bc0000061000000008904c000442b0d42900011000000001704c00001250018d000000015b13c000007100011000172d400000250740004c9700017000114dc130001d314110943b000000ac67000e32cc00000a30444334c7f0d41305c6559c0014c6d001af704000940007413044fb164170002b000000f400000671ac0000000000114cc1d04c535d4891941f0000004c0029c3d0000073429, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row464 : CompactRowOK 464 73 := ⟨
  0x2cdffb47db00bfcaf9616b18f9b1627d6b88484d8cbf12dcbe89bb35246c04edadfc4c3c3f426cc245af515003bb6f1311672d0396d771225125fca6787f490d2eef064082968caf36c3efd6381a8ae4fe5c17acf163db67318021393c49da1ab441412c54e13885ee373fafa5de0970bab2d91b43453170071a73d89806e57c6c6519926c43e9550c3eb4b52db21dd5cbe3b0e65649f6d2ecf49775ccc4d5a8f47d, 0x8b000c528c00574110000007c0046c250002b000000002f0440007d6f34c610440000000000000ac97000e51c400000000f47f0000005c43045b70749d00049000c10004f29c25254fb0010111d7f2fcdf1657b0000004c1700000000000a4131b41105c0007c1d001bb13c0059c000007f0bc9704c1f0000010c6b04c000006500011000001240022c350f43b000000ac0011c0041c002d40005c110000007c000010f0ac170f413544110015d0002504c110bc006c4002b41d4640007c00000c5000000440005c000754b0000004c71000000d4250a46725400001cf, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row465 : CompactRowOK 465 69 := ⟨
  0x84297c5f3d51a2811a299a45998ef845fb3543cae8460aff292847c178a6312a87c24583f49f4274e9c3bb8331215e8b989901851bebbcfcd80d6ca2a531e20b39ad4949001073404244d07afde67510f87d00becdc5203ffdf5873a730fc9d74df9b7c57213b2d95d300e5922543f2992dcf5f4db04b0ee9dda3f5d8758e1f6145adb5162fc06c1af4d773f78b71fd3f58d35082617c02459, 0x4c650ac1d044000001704d3907c00124a3074c7000002240038c2f10c0004c170f4000000025d610000005d7b09400044000a46541c003a41307c47000250009505c004f42900125044df13c5300000044000000004c6d0eca7000353ec00044170000000000074006142b000175448b0003b0940007c00124c100000000000ac113bc0000000001af00013274350001d0001300025000e504489000491ac590000007c0005c00000356443b0001d05c13000110003d18400000000a40007c0004c111fc1700083000110940007c170f46b31c0000000074b304425, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row466 : CompactRowOK 466 78 := ⟨
  0x835c27bb73df7c8208014614a6c7e10e728686ced3fee4c41296cf8749fb4ded914b14311e201591295246bf09d4345e2de9976e7f3c9db512d260b875c14daaecda1cf319f42410849da3bccee29b870765d5ce5bdad78e225995e68e89c272919268be0ed773b1bcff2d7a7d93c983a3ade31c518502373f1f4449836958e098acce04980f40399f92f6841041e19f92d3aaa2acb76b81965d95a7941ca726e2e56f763fd047a4744de46bbb, 0x634000004f0a41d1842f0ac000000014d19000000006d000351640029c000441f25cc507413000000000011c00000000000000000000112d4002540007c0000013000290006700011194000001d13c0004c0041cc76ec000002504c2b34c530440000061000000001107c2529c170010d46d6f19c0005c004cc000a46d00000000004941d0ac00000ef0000005c000a41111c130ec0000059044006c5612b48b10c000003d07cb300083000df04c170d46d304000000059d7f000000bc1310c1107cd309400000000441d454004dc17001070bd51094000741104c000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row467 : CompactRowOK 467 79 := ⟨
  0x271bafd8a0e00f666e5fee334751a2a1abd04cfcfd03295315cc27836b3a76ab532461afb5ac414afbdacb5d7e6517274c0058b14e2d2221c43a06e4711c65bd41cb85fa61de3adac77605769dc340c57aace7dce5e460148547b9e843950a2c24041365b965d206232a6632dd38ec65e069d5edb158c36bb2e52ff32987c7737e3d3ccac762c629fc44df9755815302bc40b254e07bfba51f782511e7b95063459e5665ba72c5d0b465e21b4c5aea9, 0x1d304400000000ed4b000000001f0010d0441d0006b04c25000171c41f000430bc00000e50a4001941129c000001305c1168cc70ace91b41307c1d184430003b0008b00083000000440009400000001c4170003d04c000000000011314000ac2925c110bd610000000000000530000004c3d1fc1d000f10004f0bc0011c00000000001320c0000029001c1044000017b0757f05c0000000000350002b04c0005d1b0001f044002254b00011000001fc3b00035000000005900013074000bc0005c4704dc9044b30740012425000005d55b000000001700000000006141300000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row468 : CompactRowOK 468 84 := ⟨
  0x5ab3a5f6adb2c6ebc8960d262e6244a845972a3cb50c443a2aa7ad5a32298714ee33c94c6b714518025eb2bdc82def4f51f0ffe815686f87ddc30dc40adf2b92ef418bc0eb25c0a907ca26bcedc820c77b7e5d9b0844b7a4a6864fe6127fad02449d7ec122fe2724b303644fccba78a15acfe6503053b77294b4879e0a1bb89125c74a50b16a8b37dca41b9ca6697bbfdd47a03fe6b0b40bd4d070517e3942ff5fd152a75a3ce2a4465f51ec87d153217f91b5be6717a63f896d1, 0x5c000013d0d400001b70bc001241f00000000970001100013001a307c00094430bc000f495044001b41337c1d001010002934d0f000e90ac17074000001119c00094000000011c896942b6440000035000006bc4f0002905c97000004e4110ec130000007c000000004c2922c110006731c0038c1f00011000000003b000f12d41d1640005c00044000ac000001d000110002f3bc9d000001ac1700000000000441314c0005c00000000742500000000000001343c00000001240004c00044005bc002fc000006d0ac000001f04c000ec61074000bc0004400000000001700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row469 : CompactRowOK 469 74 := ⟨
  0x2d8cc47a5ea5fa45610fea4e5e6faf68db918f4d4ca0f88a211c4eceec26c3b913c6a3bb4ab3e9ea7bab413b0e15b8282bf7aa133156ac666ad2fce85ef1af8a03dfa95323a1a7df43657576f560608bd9717d1b46ff23bb3edc8056c3369d99e8127319d5afcec2ac95f643a2a5391a09262d9564dc8a332c92e158df7742638057d0d918bf10cf1f161017543e3bde518045d5968464cf42baa06fdfed21d9d7a935de9, 0x2cc1104c1f00000000000f48b04d25314005440059c1f1941d1fc611643519c2b000fb0441d000000001322400000006940007c110a400574bf04c710003b4042504c1729cb50002b000000440025c1d0d40013c0004cb300000000000001f124000f5b100000000e300035224110005904dc11c4000002f184250744f4dc170000019c0014c000440005c000016f000000003b074a7044000a4250f417044e941c0000095000490000031c53000000440004c674cc471ac0007c004051500017000000001300000045b77341704c0043425000000a4000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row470 : CompactRowOK 470 77 := ⟨
  0x95a607e475a032a29866d3b2db362479e34c954c0effbf83f0be16872c2772f9c2afb67e26f45ac589194537c16b0280c2a058b0f574754193bf7899a388c55b5f6fe993a495a0717d37bf5945efb9bf0d90151a8b11c882be303d985a4bdbd16c7958649b4964b7e689c584f5318b0996039822ef643f1c3489c53ce13e0a59f5a3e139c72d63e8137322176c23452d625d8f0e07e5aaf0313db11e1b1784663d0c78bc77f18a4129ab05, 0xad0000007c001b41104c4f254002257f37c1f0f41d0440004c5310c2f000116ec000ac000000000000000170007f0a411634fb04d19094110006d10c000001d5d417000000000027400000c50001700000184002b59913c0004c25000000002b0440005cd3614110a4b504c1f0d46b434000000004c00000b313ce5000470000005c00000f104c000f40059c0005c2504c11074000000004495000430ac000004709413000a700000044fb0741700000000000001f0a4530bc490000000000000000440005c0019cd3001cf38c8305d0100125224000001d0000004461, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row471 : CompactRowOK 471 71 := ⟨
  0x2278ba3512d6df471b11dcef019f16f84658e6563edc87b8c13c95b7d6e90ee154221f744a699b8c04f22e1da5b5e1b206b869893e5e852785b60305acebe9739aa7b47a55443e24633b39fc539b1dd8431963a1cd7507ab9486e81f697b63bbdf9f5295e1bb1e59dc45d80716cf405da64a3dcb67be9a67ebe04a7b5be2940be1a9e2101822148b04d4631638fd2acdad1cf9d1aed8c8c5afbc3b6f531b, 0x28c000f49504c111fc000bc000ec000d53905c1f0a41300000000002b4430bc8b0000012400000000d400000ef04400000e900000044002255104c29000000018525c002fc00044c10000000000074290ac5300000000174f5670f41d07c110006d0ec250bc0004cc70000007c830000004c00000df000000002b394000003b10c110000007400094c50006156c13000b50bc950010d5ec1107d0f0000019400074003040022c00001c920c171241119c000a40007c0005c0004c7f3ec43000000d40004c6b0a400044530ac4f000170011b11c0004d61074115454b1656f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row472 : CompactRowOK 472 82 := ⟨
  0x1fb5b56003e4c76ed254676a20b8b47ae629321887427c5fefbbec799ecd939a39538b3c5b78a9cfa441d6e35311dfb19e72ea651f8f155b9a28568d0ec0aac6a3621bbd87bb63a52db4d00001f8c5fe841410ea66127af055357dc6089920aa45f46ccbfc3eb6e6d903719d6d5218b0c7c0639aba7683fa18c1d73949a48d7f211176db522f26f721cb89785ec81308880da9ed42b5dcfa7d7f0ff90b6ca1aa54ebbc7743691dd80b30f2b7019083c47c2bcede13e41, 0x1f000612d4a3001bb0000005c13044000002b0006b0001322465000290001d00000000710003b001250000007c002b50d000000005305d0f0001d10c000001100000094130a400000000bc1356c170ac00000e3094000442905c430d4534cc110f4000001d000000001300000000000001107400000000002f0006b0000000000000ad25591000000948b0001d1fc11000292741f0017500000001b712413000000acc700000044350018d194531ac0005c1f00000000112cc000bc170002507c354dc001c4970000004c8b2fc000442f0000004dd3000115740005d99, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row473 : CompactRowOK 473 75 := ⟨
  0x21ed835f452a1370a5dab711bab80f65119891d3a64b02c23ba5405fa1f37dc1ad292aeda203c6c93086181102458195c184cf94c25898a7aeb79b6267283a8ca59414e58012e74b472cb9fd01bbcc305cc66123b70fe20e415439854dfb808ef16170a94b7ff32e75ce5eb9bbce9265bf2869852fea5f2e35e5ab4f65ea4ebc09baf0900d7a40c0481e88203fdfe5ea472290e4336751f3b1985754c147d3f0da437783940895, 0xe50940000000000130446d0003b07c1d28c1313c170a40000000000000000005cd304c833c4492d4290001107c000003d25c003bd190940007400184430ac1305c000440014c3b0000027400001c10f400000000754b05d1507c000440043c4f000000d41d04c00000610017500011094000008b0001300017000000d44300000000890440034c3d0000000029000650001341c1f0009d000001643b2b41172400574110000007467000130018530400000000941d0000005dcd56c00044001c41f25daf0a4130000011c000006b13c130000000011000000a4174541f43c1d000c7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row474 : CompactRowOK 474 81 := ⟨
  0x12bdbb7b926ec8df436d0a2bb175b33adef8fd5c717a101d892f0641b417cbd15012627af77f0ed5213054281bf18d4c7c4f1491f3f8cb32462480141cd91ded14aff795efd6845639e1f2478c0e0ab503b21eeeb49daceff67a55345753d3ae7eb946df10edad201c72055ebb907f199b35ae0646b88bd7e5f8c95d40e246e03313601775323104b43f53ebc74d19ae5dae2e996a09cf0c2a18bb19ef4f3aacff581b6916c1ea31de64e82910f888258ecb59dbb, 0x5300017044000940004c0004400000005ed3d0002b124000d41704c000bc290017f04c000749707c2511c001b4000d40000011000ef0000000025044000ac1300000074e305c005bc002742f0004737c1d14c2b001330008b4e44312400000ad000000bc0007c1105ca3394000001100095000000f400000000005310c2b05c71000000000013c1100000164000bc130000009400044003a52522c170000000000000132cc250000005c004050704c110d5af2b400000110ec9720c000001704c0073dbb00049000000003d1b400000000442946c2f0ecd3000bf0000004db1000110000000029, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row475 : CompactRowOK 475 74 := ⟨
  0x127c2dce344832d7287a04c34c7d1f5b4e9d2c0f329fa3cb0a679f924326a632aaedf3a5f010baf69ca9c6e5a5d9b9c080f76aa442ade0729360962391f31b741a530651c1acf0b0e8eb49ff431fe74d24668c9f83bb62fc09413595ce689724f81ef88a62dc60778d4749ee6a97a63a4b11125dca37aa37cdb41c1f5f2051b3dfb9b0f46b743f91b33e4ebc53afbbbd5b7f317998507516b3e0968ce2c4f4322f5951f999, 0xbc1d05c71000531fc000010d0004f07483000350002504c000003d644000001f000000a4170ad5d000113c40000035001c111c1310c000006b074710018d37c1141c002740019400000110001f00059000000004307400304000004f05c00094130440005cb552c130006b4dc00000ad0440000000194000ec1122c1305c0009400000000001f0bc000ac1d000003a43d0440004d6111c29000171840004c0038c11164ef0007125dcd000290d4000000007c000bc1d0017540411000005bc7f000006c4000d42505c00001250bc530001f075670001319400000000444700017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row476 : CompactRowOK 476 76 := ⟨
  0x13030686ceba4714e48f1bfca57e2086762f30603d38a8122897711894945e1f154360f1d43b83ca149bf3eecf5f816b6d439bcd696956cb93c9ee0dace3863bbb24a5616bddf4a91bb9bfcc2292cdaa2c756c30da6e1a8c0b57817d7c9006dab3ed15fd7a67572430754da805ef4dc1db84ac10c3fa2a1d02894b0eb02793f322e1ecd76d709758944f8c4dbc45756f7085cc89cd89c9b905d7c3fcbe736c36ba0697e8c9a66534f2d, 0x7d5b000290001305c00044000000000013000110000014da3634000740007c172fc130442b000c500017044000a4003c4000000054400000000006d04c000943d1641d0013304c6100000000670002525501000e50007f07c4941c3b5843d05c000ac35224005ec83000171641d1b4000bc43044610002b0000007413000005fc00044c500000000005bc0027400000431fc000ec0004c00000df044710000007c1700011000a709400000170d46707c3b465cf0443d1940043c000000007400000170001311d15001d30004f044130000000000000111b4000000014c1f0002f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row477 : CompactRowOK 477 77 := ⟨
  0x5aac6d87dfdaaa3387a5c8cf67efecfc9c885c5c851c700f9a677f10c235e7d105ab9c1bec0ebf4b48bcd894879212ba391ff7c2cbb8490f002130089103c951ba89718c012db5de9669a770d19959210241f15d82d8b047243acf961c5dcd834558f01844ea131dc5ca6014282b4e3b0cb693941a819e67fc26c0a8c1c2627556e0248f36e252cfb49cb8a3eaa52b0fd17abfe88b1f89f006099cb9190d0ac1b146d03dea9f6403fee4889, 0x8b4e4000000016400094000002b000000001d0000004ce9000003ec610000004c1137c49000001b4000f40005c00074350001104da53bc2b5ec11000130006b274256641f000891242911c0005cbf04c00000b507d190015d0743b1c53d3046700000095014dd15000110000005c290006b0002b094a3724610000020c4f0003d0a41105c004cc000009527400000130001d5441125c53644002b4110000000013000003c417000130001f0001110c350002b29c0000000000e5074130a4000000061400000170ac1f224005842511c0005c00000000741f00000000000442f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row478 : CompactRowOK 478 84 := ⟨
  0xc16d65c8463b6568b6285867ec6a706a465f1b181563a045872e18008f680d124d6559e66eb0f59b12dc0ac2a265faa6f5d05d588291728f4cc624a7df2c987b79050bf4ebf740ad6f7c2fac40fa21268f512e754486706ac40453193b32e635b930df5353717ff460e9c5b400b6fcccdf77893064df95deb6929371cea8e53c055e658d66b2735bb9a83d2f69dd2a41a9a4d4abfb857d6b0e9d21bac204e64a2bb7ef2516d3071030515d14ccca8475c7b337fc53c2051e5a4779, 0x1d0a41114c0000000000002b400704130001f000002cc0004c000001d00000000251840005c005d4891acfb0444356c0005c4704c00001b752c7f000000003b07c00000670440004c6d000000001104c2905c0000000000830004f00011000000002b00000000170000004c2f2cd1b0000000065644110ec000001f124000441d000003a4e331c7105c9d0958d454001acc1000113141300000074000002b00000194000001f001a300011000000bc000a40005c000000011c000007104400094a774c6b074000ac000d44f00013000d30955b00017044132fc00000000017f0f4004e400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row479 : CompactRowOK 479 91 := ⟨
  0x1b9b65976227a343b29264f062d17ed6bc600ef02ab35b7513f78396ce311cf6eea38d66f6cbd76a912ba10ad9ae850dbb0aa2bcd01a008841f8a09bf35522a6b86112f4bc2d7e5d8618f6acbef9ea62e05213773495b78aba361768824dd12ac066a6b3c5af67f1bcdca6842e804cacf0fb5ea3d599181645ca1ffdb7b36c7e3648c44699cf44775767f16734ab5c6d1afd515f542bc21a1712ab8a3b9e0a92fcae3406d65bccd5d35848c0d21c6c7752b44b795de6240a47ea163fd16ccad5a0ba6c270f2f4147b2e1e5, 0x77cc70ed0d00000074110000004c000951b04400000590d40000000000ad1941300000001b70001700000001150000020c1d2cc5328cf107c0004400000000740000011000130001f000000000000000000000bc3d05c000944f000004dc0000013000000d5c90bc1d04400000950f4df04c2b07c000000038c00000350a497000001855d0447f0004300017094137340007d7b0740000013000000002b1b4000000059c00044005d40004c000bc175441d0942b5fc0034c0005c000000004400000c10001366400001a50002904400000001b48b00011000000000037c001ac650000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row480 : CompactRowOK 480 72 := ⟨
  0x70af0ea245b2e6e62460642633fdc9b30d27309b7ec9f6e3b91bfce3c0a59a4917149642b0817fd9f2ea08c77649d778708b4d879f2486600b647e020748032def93c37960b34d38084c999b5f953924778020a937ff2f698941e897f8a8f58e926aa7d632fd74e7f7d13c121b3bded90888db72e625431a9407fb7a11d08201b69d7de1c118814278080e958426a2fb9e49f27fb5868898ab0222855b34935cb, 0x447119c1307c83000170bc4f000004f40000025000530d400001610ec3d0750d044000a4004cc00000001841d494001641307c0019c1734ca70441300107000003ed85000c5574004641104c000bc002cc000ec1d05c000000000059000956ec000440011c0004c0059c11000170000004c005d40005c493a4110943507400000000009d0a461000470000007c1319400000110000019c0073c0007411000133940043537000432cc130ec00000ef000b5094111848b43c1f0001325c490bc000a4130ec001ac1f13c3500047045190000000029000000013905ce300000000490000004400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row481 : CompactRowOK 481 73 := ⟨
  0x210eacb2a58796b23d69832e02be09b80e6eaead1d0198786b411d3a3ff72667b284eaa506892be06cb0ce4a07c75d75e84664476e33b04a979a0b6cb5ca4372825f8435dca6de4071245132d2013dbe06760e8c856711fbce181a215549cb34f4686498636af8e4ce2e938bbd2710266ce85089a348267d85e9adf93cbc59bdc8e4bc0faed49205b540a9bfd47ab50c0b441eb2bb9a6be3a616942cc9ac4ccf111543, 0x3d644000ac470749504c170000004400000c7000170ec00000d30000014c002d4000947f044290000005c0000011000000016f05c001940007c00000000f44304c000ac0014c1100013000bf6ec2937c0041c0022c00044251841d04c2f044e30d4290001f3041d000000ec1700000000000002f19c130001100000734430002b0001f000000ec2922400000a309400000133943d1c48b19400000130002910c2552c110bc000006d3bc00000000740005c1f000000006104c0005d0d14c000ac1f2cc0013c000005900049000b541c170444743c250001d59c171b41f10c953a400000130742f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row482 : CompactRowOK 482 73 := ⟨
  0x2cf8f87f007f95a830db95718a8b8a7659ecdbdd0a942156848c296aad9ac2d049219b0647419236091436ccc56adf64c469104bac4a2d9bc8b3bedbbeea2288eb8cb085d3ebb4f3e8558303e971042eb10f4c911db8377b1985966c82fa6dfdbd08a4b910e7b5145fd10b55f8f97deb9a7dbe746f13e31048e073394af1219d47ad2142fa1af7ab714541f2219bb16a787122d1324f3b2b3b5452056d0567406539bb, 0x17b0001146c004f4000001704400464004cd1500000000430a400000bf000000001f0957f14c002241d0002b0a400274001fc130440005d3900000044130000028c0072425001610003b00053124c50001d000110001704c2f000610000007d990d4d300011000000ac8904c000441720d0f0001300000000172740004400001510003b000b373c000000046c59000a30ac6d0004946411074000002f0009704c296142b0001f31dd3634353c41105c25000000f4000441f40413000001c41d09400000351ac00001af000fb000170003d1941f0003b000b3000170a400044130005977c0041c4f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row483 : CompactRowOK 483 74 := ⟨
  0xdb35f2c7603c64e7731e29a85eb3e144f7e80f51ba522ab2b8c1807f80aafecca18cccf3033507271e36824d73349cb28acc64b48fafefc92ab426ef1a2f9176bd9d97fd46fb63da0234101ef4170bb054e4f16dd64df8d6463b80d01d8610b3b1733620761041264129b8cae0f84bc093d32917139fa31287d10f7e36605729446134c398183bc0ed7ddf73b364165a48c3f455fa163c7b21a79a9e056fae34c179b419c7, 0x4400000b5000000016104c00000e5000001b40004c1768c1107c001942900000000000ac2f2741105c00074950001319cef094004955b0ac1d6642f000000013704c8328c251b4002fc0013c00000004cca70001f05c29000002d4350000000000044670740004c250bc290000005c000441f274006142b1c411094e50f44904c003157b000001841143c000001710c970440000000000df70400000252cc1f0ac00044530000034c1d000f107c13000e346c000ac3b04c0005c4f25400000830001130467001010008904c0000029000170002500000000000000004400000470740004db1, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row484 : CompactRowOK 484 83 := ⟨
  0x1b6b53933ee1ed3cf2fb8ce608cbca6bdf0adeab7389e685dc928127109b918ea2c3bfdfde456281456b2d69219c9b12af09c9e6afb344dd6eca337db450a9dad2bd0fa78f71c84cb6b528d4bc8e88d21f3f11e01538ee263b7d8a8b1bf0719bb8650773ab58cb71c43766c57b20b99265fff2b300deda02c41e88d0870d81064cb22f410109a4174f772c895cb093ee6d53794693282077ec45ec28108f136c89f9d42a891a90a9038c39eabcc2d8f5d6f60c39479462e127b, 0x490013d0001100000000170ac35000000001f000590000005c1d20c0011cdf044000bc1f0a49d074110d5670004305c6100000000000940038da5000970001307400000000000013ca31fc00074110000004c005ed1b0001105c0004c29734000003d0bc001b54b000250741f13c0004400000000acbf000002d41707c005fc000004700000000000442b70400124000001704c000015d3041f0440074c000f40056c1d000ef19c000bc000000004c00000000440000000000c7314610f40004c00000254e40007c13000113a400000002fc1105c4914c2f1c40004c00000003eddf000130002907447, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row485 : CompactRowOK 485 68 := ⟨
  0x2f9ed18b4ce115d6f2e3f4c3d4e0684d8282b665bae9d5af703f868d1f23f7822aada6c04519ac9f0f099d34b064e254b9e55a4aa70359263e85030d32f0dca6deb8f79036e1fb4f0b85e4b7aeaf1b5d9c43e729b3890f7fb1ed6bcc9a5fa58f77cead9fce02634037946cdcfcfda8a0232df1850c7b77cb15ab3378012c631b6bd20cdceb3c5cb503385ecdd4195dfd60558173596d57cf, 0x440010c000016f0ac1f05c95000250001129c000001f22c110009d0003b09575000351c4296441d0001125d8d0bd3704c000000005cad3c42914cb5000000001f0ac000bc000013d000001b40000067074000945905c000ac000440004c001941110c3d11c130000073c000001734c3507c000a4491ac0005c13000006bd190ac1322400000000001d094000001f05c71044b504c0038ca3254000008b0000068c000d411434000008311c110001700053074005bc2f6640004c170d41100000094e930489000710ec00000000bd33000e52cc00000116140005c000446b0008b0003b19d0104cfb, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row486 : CompactRowOK 486 78 := ⟨
  0x16c80281dea91923132eca6655fd09b719d0ca113f89530129fc123d00b9c5520f7b01d75ba68e434ae442ea6e280a61160ca9b730e5d9d76a063e105ef05ee5150e284a1539df57126260ae4cbb11550083b2bc85fa26bea8a2bc0dd8697b867ceef36d0297866785514dea0e29b46cf0e2da9587fec07db10d4a536febe4fa3d4e7c6e40f8d50aee36098f476a8099b09385fede8cb17822035906b40a05e7f4fe387c8b81463934fba7d5cc8d3, 0xc70003504c0005d511941f0001d2fd5d05d15000000001310d7f0441d00000000001fc1111c2f05c000000018425000000ec13044000746510c29000b30000016400000ad0f4470000028c000440004c350ac00394002d4130016719cc537c0007497044000ac53000171640004400075370001309417000000004300000000000f4000443b00000184000006b0ac0007c000442f094a3074ef6c429044000000000000000003c40004c0013c170bc1f0a539000d30741105c00000134340056c59000006941149400194df00025000000017f13c00000130a47f10c1f0ec53000000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row487 : CompactRowOK 487 71 := ⟨
  0xfa1a3bff994f4df158a0195bd1d2562610db61659b200b2d75bdeed13420f12236047abb0d4dfe697f0085afb3a805517869444b08d312d8448fa3958206a305df6a244dfbb5bc16b99cd8112cc79736b5560020b0ff95a7afd9e0537b07bce969295ad4256a8593c17ec6ebbfc8810e0cffe85b0706a3ca0f64ba2e5022382d909b62e427e00428fdf1ce401f7177c5e7dad3a20865bb3f3a65728ca90ad, 0x79c0000071074c105c00000972743d0003b20c4304c00044000000000167001330002b0004904c000440011c61000110000005d150bc000acc7000893a42946c1104d6f1945300049044130001f0d5b70006d05d0d2b4b3074110008b07c130016100025000c10ec35000171fc004940011ca71ac4305c2b43c0000000000fb001d300013164000001f00017124000002f04400001910958d28c0004c670742b0a411000000001f13c7f0000005ce904c00124000d4003951509411254000bc00000000001152c000001d000130001700067000001941d4f40000029001c9000000001f38c130d400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row488 : CompactRowOK 488 82 := ⟨
  0x1d2eee95ff58ee259283e775c8c6e1de1c32ecf901e39b87c361b29b1cbc169de4ef1571a6cac6c55dd9469bd5dbeb10c40d74572d815a65ad1aa1e9719afa58b76a4a8fa472570554ec5b8ac1ba9873337234c141fe36f01059e94a99bfab3c0bf1523704f08961d9d1e2173ba468145af4839ab5a3b27671fe3e8bcf73fa67e035c0bcd2ed54e250aeeeaf7d2d814d3113350b7d3415f57f29fe6201889be9021614c79f194c9aaa68fac8465c6b6552a805e2ca24ac7, 0x4400000000940007400045390000005c0034c000000004c25000590000004cef0440007c0029c0010c000f4000a40005c1d00000574000007f37c1104c00075a30001f000970000010d85000000000005c470440013c132240018400001071c400254bf0443d000e304c006350d07c250bc13000471fc0029c00000290441f00000094000441d0000005c00000002d4c10010f4041d00071000491640007c000bc1320c4f000f100000000000443507400000000ec000a4ad000005443d000000002b14cc504c00045610001731c110edc9001df0000025c13075150003d00013000000bd752d49d79c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row489 : CompactRowOK 489 81 := ⟨
  0xb5537177897b2b93997bd0c65f42a21003140e34670a7bcf2f28bf39bb771168cab7b396b87e3cc532c538940ed8f7325c1df9af3aa82a43aa44592ffd344178bb835b9fe4decea90090abf0a55c580550bcda1d0a9740929a0ef3481767c908f4f04c431887a392f37d5ce8c8a38431ec4499b0d69287aada1de2b6b7af003fd068aa1054936a959dc63a085de7ee85ca30458b65eb721f9add86bd61ba15919ee11e9f3be2df250bfb9a71b8f7faea4449594f83, 0x2b05c00164005ec134dc00000170003504c003ec110ac8b0741f000000000068c0010c0005c000740043c001843d29c590000022447000250006b0ec1104c00000000a4350441f000130000000000254170002b1941111c0022c250d400044000000007c00001a5000290006b00011001070001f04c0014c00074000ac0004d6f0bdbb0f400164110011900000000110d400000950bcc50001328d5b000000f42507400000290441700175000000000020c1700000184110a4001fc1f0744f10c000000004c0005c004f41f0002b044001ac00001850002f0000000000000436bc001959900011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row490 : CompactRowOK 490 79 := ⟨
  0x12c1682d75bad95e0f071128caf9da3f53d9be4b68026c5cde4324b6793c1abc780190b9058e2674f0a0157e4720aa605bdfb8ab2195cca546dce619a93719a0181cbe4724ec5af9752c0aa23d39f7f67fc67bdc85851fbe68201398934c88f1fe96723ccb8d92f34be733fcbc06689f116d2ff4f4ffba49f295357f452a30a3fd2d424412bb7e1c73e44ecb460d4c0de1bac6244df8c723851c67c7bcfc2b792fd222463caa57d6662cf1aa5167f58527, 0x4c000006d001b70a40005c0007c890940000013734b504400644000005904ce53a44f0940000000184003c4170000004c670a43b0bca70001d044950001f000000009d0010f00025694114dc130ac170001100000074530941f2fc00000650001d0000005c0004c3d07c110a400494171b4001c4000002f000110001d11c000a40052c0005c000ec1d04c00394653a539000110000000043000000001311c000f4000bc13614001c501001191240005c11000e30006b0000013c000008b0000004c1100067164c577c110005300000000171258d2243500191044000740000029000003040005c0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row491 : CompactRowOK 491 85 := ⟨
  0xfdd074a0947bbe310a8ea723a5fa6e5ad325f553f4b2a54bda9577dc6f1327bb9858f2abc609dc4d54c98285d57c15ec41a6a31ee332df7ba880a0bd5116bc8104408000bbb8c7138a14b91fa88ab0a019b0358b9d1bcbbf351201283654cd7723cf0871a3acf0ecd8d7ded9eb5692c888aa94340416bbe616e69898bea6eb9bd378afa49ee785ad7ec022b563130a913d445d9854ce328a732c5527d9e380cab4e8dc8d6bb89d50c4df61d33b0f992dfd00ca36c221fbca2cb52a76468f, 0x7ac1300035585cd0002919c000ed25000973bd5d000006c4000ac1d05c0007c6d73c002553d04c1100000000000001f094591940038c0007400000005d4000000004413000000ed1931c000011b28c490007f00013000530005907c000001305c710ec00094000000004417254290001d00013000000002507c0000000001674cc290442f0000029c000000010d7f000000006541c13000250440028c350006725c17045a300029000000ac0005c000000013c00075010ec001256f04400000000000004c47000000bc00000001c417001390008304400000000003d1640022c130001f0a4ad044130d40000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row492 : CompactRowOK 492 75 := ⟨
  0x301f7b8c2bceee9f4ce0b8afb11ff1a64e1acc649a3d00ef0809b302e227a13854e9c53bcdd66ef1dcdd163a09586c81bf65e40a8624ece9633d40105be8c6061956f43b0ba2722ac217551817a15829fdcf16263ff03de001ef47156799b6ab6e13c01e2ad7cd1e883e4b10156c5958e471b2cff935633282a9133f006460375ea1543d079a0b9c84631ad04c943e5f7b690f219dacebcdb838c103f636a49aed437bb5663702f7, 0x10c003a46d000003bc5331413000000441f001cf19c71000170000031c7f0bc00000170ac000441d09400274000001104c000004913c6554400494a76ec4707c0010c170740004400000a304c250000037c0000095000170000000025000110ac000000004d193140007c000001d46c006643b0002b1ac11124175bc000a400094130000052c0000000000a76bc97000e30000004c0007c1d28c003ec170000010c110001f19c00044001ac0018400000000002b0948b04c290bc1734c0000000164004943505dc1001a5000004541d5ec530447f04c9739400044c10002b00029001e7124130002f05d67, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row493 : CompactRowOK 493 79 := ⟨
  0x30cbe5e60913a223144531dbb1aef754b3db894970af8d67b34f8685b77a3ddd93f2cc2e0e68fc2ca76d1b9286d1f923718a2779fce928af388529e0fb61b583ed4cf38ee07660ab4157a65c84924b9accfa4ca43e7ceac6a6fdf858beb2193ca747e3ec863b74ab3cac1f6af734c6dbb700950afaa19200734479a5e42d976151ecfc5911d0ba6dce9b2c1c0c66e08a636cf5dd6118d10926fa7ea775b4c1fc0552901c7d93950573c4925a0994319489, 0x110945907c000002b0440046c0007400000000940004c000440000049000f105c1327400000001ac1d000000004f56c2b0440000043074d31c4df001d30001707c350f42b0002528d8d0001331d010440000000644130bc00394000000007c890440000000000000443b094291940000000000003bc170004f044975d41d000000000004c2f0ec002cc000740004c350000029c8b0000010cc55ec0000000000133ec1737c4704cad0ac004f5b10000020c110000077c9d05c130006d0003b0002b0000005c0007c2f000112fc00254005840014c13164000d4170440007413434000440005c003bc0013c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row494 : CompactRowOK 494 85 := ⟨
  0x2c2e91240ffd391e8393b95125b17011ffb99d5b8c23fde5f3702780b27ed0df90f0b09ee844acdbf0b49991e2cf53b7a225bc5cfcaae3710866da37c7145f818286e75da9a0dd62e06a463316b4058fddfcdca6cc511699a9d06800778e2d2e1271df401dc8fbe3053a3b9a5e6854591e52419dfde48219657b5c189d19af56d928f313caedefd13f8957d73c6e6197507b107862c2bd317a6797f56d98ff615fa96f1c8d6da451535769d75c56fcf26a63898306557b960788ebd0222b1, 0x454490006d0f41f1ac2910c000001305c1100065000003c4000001d0000009413044000f41f1c4000ec1319c000011b74c000001f0002f0001d224112fc0000000000000a5071240028c00000000002b07c000000004c00000003a4170003d0001d000000940025c00044000a46d0001d22c00044176dc001840004c000000031c8304400001150000052c110002b37c00000005745904c000013304400000b305c001ac00000650a400000004dc00274970000005c3d0ace507c00044890bc67000000001d000000000011ce90001300000094350450105c1f000006340079c1d04cc705c1166400545eb16400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row495 : CompactRowOK 495 80 := ⟨
  0x15c009a9000a697471082a19a1d052ca7316e8532c00586e5ac10131a7fa3caa1dda9859b4af3c8a272085533636d89fbd10b697558dacd3a9792d1690d7e10bb527f75f375138ab8711e51b81b264492d4d067bfc79de9193d868f54400d33792ae43e1c1a775c31c915f5ccd6dcf031fc2c6037167ae7e9ef024fc765c25707dd30e0abb764707df2744e5cfbeafb2de3c6f39127591acb35da32090a597a67a84df865a9933d5ddc4295247ec03023c18a0f, 0x3b000000013d094bf0a50d00013000002245320c0005c1f044000001d0ac0010c3d000000000004567124005ec293ec131fdaf19c17000000003b000000f4000440007c13000000440005c131ac491b4830743b00017000d3000000000004c1114c0011c67614130a4000000007c7f0017f18400000000000004c1d0a41f000000942b3c40000000045c113c1700000000110003d000a70742f000970000004d1504400074000004707c0063400000000d4b30006b0000043c170457566591001250ac11000000bc000d44704c0020c1d05c00000000001f14d4b044000bda310c0037c00000000001100025, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row496 : CompactRowOK 496 85 := ⟨
  0x590d1d319973603f99251c949f7f5724aa4c22e24fbab6f7135365699d888ea266686e243509f3f77df7c9ec34043481dc6e8179497ed28915a049afef0ad72a16860e28a4127c37df0eb1e6dc3723bafd23fbf4b08fa21c58c2fd5981bec4a10f99b1639d572c7e9b43c905ccec03ec9f98e0b5c0b10fafc08b1a1a334ecfe2604a4a21a2053027b8675be540ee55bce834e9e3f5c2ab76d36a2e3dc79777eacb4af623aa91c2626a629a71cf7909c5159e9920c1c47ecc5f2d485fc1cb3, 0x9d56c130441f000c53c467000351242b10c006bc130440000000000650bc1120c0011c2531c00000ad000002fc000000004c001c44900000000595fc00000610a40028c4705c1100000001392d4000440005c430000004db1094000d44f000ef0741f14d07464000ec29094c10000019c1f04c000d400000110000007400194115d40013c13000002fc1714c0004c000000004417000000009d0001f18413094000002b0740000000044003ec89000e36ec1d05c0000000000130002f00000000000d411000003041f05c2b2b41d43cef00095000250000000000000000000004c000ac11001eb07c000f56f05c0022c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row497 : CompactRowOK 497 77 := ⟨
  0xc7053d89fe2d5c9327ac8ca288f168b729b17175800665b4532209ff95564cfc36d1cf3c7d396cfdd7b94c8e189b71ccf129f370f7cd0d251be123291c8f26d7cdfc292f2f812a4f9a34cb9733886a5c81b87ca47c9702a63a7d441d8aedfb47dc26b9ca11a8656ead457017a7e11b453eec5f0be0294b973a863ebce4ba4ee36bbc1cb53123e647848537871125745b5793fa8e40b62e018a5407156423139fbf5a15f9afc5210ff15026591, 0x13544000d41704c111ac000000034c0019c001b41d0f4256941104c35000650ec596dc13000970a4002cc000ad0d3a4ad00000045c9001b1000610002f0946b0001d10c0037c0005c6d29c11000000001f04c0004400000000004904c0005d91000b500000574610016120c000443d41d7b094000a4001fc00000111240005c00464250441d0001300000000000000030413074000000038ca70d4113a4000000010c130000007cbf000170001d1b4000a4000007f0001f254250017f0000004c4f0002f22c11000000ec474dc00001e700000274ad0001d0a413094000000005c4304c110ac350000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row498 : CompactRowOK 498 88 := ⟨
  0x250b0fcde4ea5e3fbb08b1ab8b1826502e87ef26067b49824d15875431f8173c9fe980e196725afe576e839521d4ca152e41e05aae64630aad0917b128111b29825d00ffc201edbd741c0d5f90fa902a69e9054f81c0191c1e2f42fdbd8155f428b7d13298ce10fd0bad5bb5bd333e2949fe1adf279f5664dd449d0cb155e5f12b6bb7538cae5c00990e4a19fed6f7e20cebbb5354ba9b60f7820753973f803926784f50a69e1f1d6130bc5a0a4fbea4f2d8eb95b893499967a73635d214c4b2594a96d1b73, 0x17094003146100000044000000059c00000110001f0008938c2f00000464000001707413000000a4000000046c13000000bd911640009417000a3044006640004c1f0000000000000ef0001d29c6707c00000654cc0005c950440022c59000000ac2911c00000000ec3d5bc0068cf100000000112fc2b10c002d50107c9d0000004c0031c1105c000014b00000000250001d000350006d0000004c00044a70ac8b254006bc11000001241f00000000fb0a4000001104c2f304000000005c000ec000f400000170001d0000004400000bf000130000000000000530ece505c591c4ad19cf104c2f00133000000a411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row499 : CompactRowOK 499 80 := ⟨
  0x4eb30db372b1bce15c44c1717bc530b538af993fa1cb4678c6bdff924527892af4b689f420310623fa13cd2ba8360f2a23d774668974f9ca2e685843c7a06810626b19f584d699cc57d1b7baba7f39cf4d7b7f40059be13d60c7c4d1b4f8f5bc09f0a663a79faa7fdf8ad23a84308f176a1ba6c41a68f345c6b625b7fd1194bb8e036a14019d24f8b2a70ad2adcb625a2423c9a9ec86b6d10d453cc2774c8ddaea7742a9c06acec0391dd598a476df90ce370a5, 0x7cc2b000e307483001510950f0010704ce900053000df000110000005c2500000000001242930465044430000034c000441f00000000000a42f46417000000d42511c6d0005904c3d0001d0011b000a7000176140007411000001c400734116ec130000000000000000ac0004d39000594f41756c00000000ec000002f04c00000004043d28ddf000670441f00000000000442f05c3b1acbf07c000a5a50001d0003d000110ac0011c430441d000000a4000008905d7b00065000256dc1300017000830001f000e56c40000000000130004f0001146d0d00053045eb001251b417000000acb500000001c904c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row500 : CompactRowOK 500 71 := ⟨
  0x28f38083812ed6ab9bc7ebc4d1cff6c6aaa51d702c35937515a33c683c7eb1075309c6467bf3c90271bb220b7428e413bb8b49a2caed13eb81f8403410c35cc4f85620ad5646775085bf5982be57f0e0cfa1c0e1146bffc4851470880752e28fd01d346db223b582ac9c9e4aac8bb12a262313b65573dd20eabe5c3f7dd7b7c80375d829cf3b03b36f7635785cc675db60d2174b54a91cf2098d216e725dfe3, 0xd4000740004c00000000f400000000001d1c40005c11001c104d7f00043044006141f0a400000251840005c650bc1d0444f000970d43b04425074fb04c00000001ad6100011394000ac0005c35304ad29c3b22c0013c1d000131b42538c1f544f10000011cb30001137c0000017000d30bc2904dcf1ac0005c000018d07c4377d7b0441d31c0004c470ad4b1fc1f14c000741120c49000110a43541c000bd6f04db7000000000007c11000003bd990000027400000000001f074170f40004c00000000440000013094000000011c890d400000000741f000590941105c530003b5741304400000290000000071001a3001f3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row501 : CompactRowOK 501 89 := ⟨
  0x197883931b6329f954c9ce66415a7a26ae164b6da5fc8b72ec73a4f18eb75c6ab9a4f822ff026e09e283dc13ddbaedde1633b5d6b4c4a0d3e72e839105497cbb2bb2d4502f55de6e6f299289532cfead76d5abc5d01a7ba2005c0156c213774409190b1f3fb82275609a46738538e1531fae4a4d61ae3975f97ae79b22b5546eefd93a93ce02c99f0171ecc93cdfb4c49b08232a160d4889629400c7558ecafd6c39b2320733434090618cc2aaa0db269c84d3502b2ad18917b5b45ec675c780d3d64bef5c9c645f, 0x19d1b2b5750001104c0000000000000ac0000101304004941125c0004c6b07c17000000001300000000173bc0000000000e50000007400001150442b000000002511c3b000000004f0bc11000611fc25000130009d000ad0a40004c000ec1d11c1100067000000001f0002900000000c1000000bc000aca30000018400000000001105c6b00000314130bc2b05d3700000044000001f074000440059c000006d6152505c000002525cd322c13000e30f41d0450f000df13c49000000d4130001f68c1105c00000470002b000000a43d05c000014b000001b400000132fc000000004413314000001d000430ec00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row502 : CompactRowOK 502 78 := ⟨
  0xdd5788955252abf8eeed6e688e7fecda2f920f90cc13e45ec94d8e219afe292508041b49a245be4c4c906316316ce111bcd41e6c6def37be197b3cadf3f8c677a47a6ca90a1f86ce9b0754180d9948f7f56292326cf28464444800cd376dc4bca5d021fa99849e8cab03c3b2b1bc8f7f8e96591312dc83767bbef80cec01afc096b933203f6c8ae49d5847f26a2e982e3d666392512370411e4aeb6f7b7f2286307b893003495adf08dbb7b4be3105, 0x170000025c2b0000019d334341107dbb14c130004f0740005c3b0f435044590000004c000000073400001a5000290006b000b34dc000d4110001f304002555b074000ac0000000274bf000000001129c004547f664001242b04c17000430017f000532b40000000044290000009400000110f40028c131641d000175d44304c000004707c0005c11000e5000250a4000009d0001d4040004dd34f4494cc00044250742911c000ec170000004c00000000441f3141300000044001c5c105c2b124653c400094000000005c11074954940004c000002b000000002f000000001f0001104c006ec83000110000007daf00071, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row503 : CompactRowOK 503 81 := ⟨
  0x45462f5fc436df218cad0e4567a933bdcbbe6e97d104789d327af6835ece7973004673e316e1b88d883176f01cd87611e50b81bc3522c375e4a5369bb0674eb21bbf0f1826cf10dc40ac0f0afc46487314ee1b7e876681a6a9f94a6cfa36cf7c34bb013aa7e4acc3a33f005423acca960da06a54b257b7479f5f943761542ae185204ac81b73206aadb6bbcdd7ecc3df131e7122edbd60f7a025083e7f7c2e4f0b01b508ada12ddc61cbb0e689d0b3474bdf00af8813, 0x7dc00694596444f224000ec130005305c6104400544490a4000007f0950d000a304495000000017f6641f0442f10c1d05c134e4b520c001249d00000044fb73ce900067044133c41f6dc000ac0004c3d094000000000000074000001722c2b04cd3000000000000013000112fc710002f00017074000d4000004f0ec170000011c0007c0038c000ac000f4ef5bc00000000007f05c0000000000110001d05c00000111ac3d000250d400575e700059000000bc000000004c00000110016100035000000ac29075391840004c11000001fc004cc00000000001f43c253140005c00000e50440004c007cc000440000013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row504 : CompactRowOK 504 78 := ⟨
  0x19e67fe0948857fff5cac16f41532997410bd298c48558f97a8b21cb325fe64f0010b45e3acdf2bbf9f7816bf3886072b8564c416ec7694430f0a2c780c5775a9f112854a3e42c52630c5928f1d14010cc20c0a1b9d6a8d56bd8c82a9f302a4213442a5b220767f37a3870835e170232b151cf61d150de43a2b09cb6cd4d954578088320f18c672e45427af3d5d36fe867f3fc405945d74d776b96c848c63584c388bb4e4cb18fa4924d41cd1bf04b5, 0x185000000d40000000000ef14c1d0002905c0004c1119c3b28c0031c2f10c0013c0009429000116c4170009d000113a400000000941f1841300047000fb04459000000006d0001741c293140068c6b29c3556c171c4000007f0000011c430002f0001d0ac000003513c0004c116341f2b4000009d4cc8b000c759c1d0014b04dc900053454c104c17074000bc1f044650000016417254000a400000e9094114042b0bc0079c1d044002cc67000000010d000005d46b000000001f0003d10c0004c25000000004907c000ad1900000000000942900017000e304c000001d0006d3048900000000001ac110000004c170010f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row505 : CompactRowOK 505 88 := ⟨
  0x1b0a191603514e1b2a165f39b298db81ba53a132a5de13443053c1a626b5131c1be5901949574e4924067b3b339e6b2f8b73ebbd56b20a42d302791f1f978414fdf792d096a0fcfd2ed154c12daabcf124ef1ca22407084e94eaad87d5cd873bc5492d5fd11166ddacf3298c6ff26cf9b488fc88c98e3b79d20ddc593cbd0d9151e75db54fda1659e3433d2902d03a02063f99d7bc385ad5b0c038d757a8b2cb77093fe4a3d73738e7378c5b69b706148944c54bb80adde1a237cafa5f3fba5bf2d43c237e77, 0x2d41309400000000a57b000000003513c0011c005441304400000670000005c0007c2f1b400000000440000000000000441f00000000000bc000958d074110ec35000c720c11001370941307c000000041c2b04c000a4111fc61074350000028c492cc9d001d30001700000001c1000ef0000031400000000443b07c2f6940005c5309413000836bc00000173a5bb000001ac650000025c0000000000a70001305cf1094000001f04c2f000170001d00000000fb2241f2cce504c110001d7ad5d0bc6d04400000000000052c00000290ec0014c1100013000000002534c0004d3700017000000002b001190ec4305c00001f700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row506 : CompactRowOK 506 70 := ⟨
  0x380c33eb7a7acd7b07a97f416cbc9446698ae30c224d56c4eefd77e08fcd85adac5d1073123887da5a312c1c15ae7126306719439292d62f850f537a0380361cf9093554bcc336cc7df3f723469edd79c2a43bc07d0e05003c179adde702808e0f103d514db4a4b881de98865b17d8ea8078b0010375a4cf0bf65487250f0a9c987245e6d8d216e3c786f3785d0dda8aa389f5dc2b3512cb78134c66611, 0x110d4001ac0004ca30000011c1d0bcc1000000a400000430001f1fc000007104c003c40000000000ad001011642b0449704c6d0f4fb0740038cc50004900011000890740007c11001854340004c007041714c00000710ac11000172555b194000753d5441f0000004c0000000000b331c110001311c290001125cad000000bc000017b0003b224000001d5850f000000440005c000acdf0751b000c51ac0005c13044000009522c4904c00185b1001cd0a4d37ac000004710c000444f0006568c710458d0f400000000941f0000031c6d0001704c0016507001250001d4e4170004f3a4002742b0001f0742909591, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row507 : CompactRowOK 507 80 := ⟨
  0x3e165fc51e1c22469c0dbe18eb4a76e51b1d56357a8c8039bd81226ad4b0f0b230f09a112d4972c77b60d2babe67607f150dcaae146a8947e0d784b0f5ad868dfb5d4c99b8e343176b046f66649d26473a6da333855a17c5e8864be3c8706badbc97bf608200872a44a6f295b76c7f38ac5509b0f112b4f20cb283d0ada765b294dbd26780032893189c62a62da0ac64c3b606a9354f25587fd7bd5dab2723b242950444d6527b09f46efac58b40d9935539e961, 0x13000110ec0005c0007d3d0000000029094df001850bc0007489000e5000000ac004dc1307c1700000044470f400000ad044005bc1f00000001c90000013c0004c000451500017000000a43d0440028c0004c00000000ec2f2247f044000ac00000650004f1240031425000000000004c2f0002b05c110001d094002d4114ccb3000ad4e4290004905c003c4350001f1940004c11000a71fc00001b70bc00000000001d184000457510c715fc2904413094000000011c6746d3756c1f164000459104c000000000000001cf0001d05c001255d00061094110001f000130f46b000000000004c3b10c00000a30001114cd325c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row508 : CompactRowOK 508 86 := ⟨
  0x4e0dc1dea0ebde896378e4627e7592f5c81009d672a537fa515bc160230f5b97d29257675866efb5a2ebb79c1802a446a64c92d45385caac9b90c6fde30c62f16b43d5bfeac324ddff3d9e6dbb96d41f1cd80189bf148ce2fafa04a8fa6b5f5863b012c1d2ec09866b28738e6157d1aed2a9c31b4769a68968faebd7e173253b2d98a113788f9037c215406a16b83b0447a3994f75750388b5aea0eaa7b9aab32f63554b5c337df8acd054ce341a9ed483f07a26c2187a6d731e9aeeb88189ccbab, 0x694116643d000c7000000000059c00001250002510c00000356bc000441d04c0007c002541711c1300119000001942943c00044002d4ad0002b1840000000000000a4131240005c1d1642500011000e90000013c00000710006d000000441320c000ac3500000124170001f001a300107000e50bc0004400000130001707400000000006b000000002f04cb511c00094000008b29c11000000f40000125000000000058429044130001d05c003ec00224130000010c3d0002f0a4004e57b0440014c1d00025044c71641704c00000490741f0007f00011000000000004c000a40005c002cc0004daf0002514c1d07c3b70429, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row509 : CompactRowOK 509 80 := ⟨
  0x75036932b607292683234642b9721eca0731504a43d15ee0dde94010a9c1f422c0cfc8e7e66c9ac78f04de6bb20c5029e88101718293c29b171e4634266fbd6c0372541e837bc9d18b9249bf3db9cdf611c2a7585837b6fc9f14ea8b60238b56819021db449e82f11bb6f9948a638a359764ce02d5364803265d5b30505556c70b4c848aa77e3e340aea1de59e408009c9f8bad88a6363e0452e1507074f6ff20caf05c01a9bb05c63731d2cfd68efafdba55e45, 0x7f4611b41100071094350000077c130015100000000000000005c1100000000000d400634290ac8307c6b04400000173ec1d5fcc757400404d3000ad04c25000df29da36c4b5000000002f000112540005c000ec000f41f644000000005c114e4250bc290000022c001b4000003573400454131c4110001d0002b05c00044590000000000000000004919c00184130001f000000941104c00000b30001734c6d001a510c2f00000000473bc3d00049044000a40000000000c50ac350009707c170452504c000443d0740000013000002fc2f000177cc110000007c2500000000000ac0010dc96ec0004c1f0a48b46c00044b3000c7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row510 : CompactRowOK 510 80 := ⟨
  0xa16f95c09ab4855d488bef350a8ef0365f8b7bfe81e63cf922b69a5385cd070dbe5a327bc248a05b3324393130d254bb2887a7a819102e25249145d1ab4db867028ed941acb9341c6a55f5f805fae409339627dda92c374bb6bf11a9b5a68f7ecddd6d7bef2595ca7d21660f0f9904085e72678d881747ddb5f722ad650bd199e8a87890eb26e504b048383e8ed287ceaed3f503de76468000c6a484b0569e09c4527fe6eadc274121a3ef0860ce6c336d71ad5b, 0x7417001d3434130ec000949d05c1d04c0025c3500000000005bc0000000044006c4c504c614f4e9000000ac1105c83254a3000116dc00074004048b29c130001f14c17000110006d00000000000441f22400094002d400000130a4650000052d511641305c000f42b000000000010c1700000000000941156da50004f0440041c6111c000003d455cf000000744919c130d400000290007f04c003bc001ac000004f11cfb000110a41f00000044611b43b000130000000161000000ad3d0001122c71000134dc11001c90003b000a30001d7cc000001f59c0034c00000000740000029464000004700017000830009d2fc000442507c17, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row511 : CompactRowOK 511 75 := ⟨
  0x37ab3cf4f4a81a1a7e77bf5923b371d987b9d947a7b66c96ae274207dbb50b74446bd515bc880b598baee3f43755c0c5fadb114016290d39ad6885798d260b27beccdce31b016d9e8c0d6042602522e5ca3f3a977e551ac834d33f291d528d4a5a6ca95bab0b6d425bfd966b0df6026828bcc0e20b6f9d741f6346deb361e146e2ca71c2df64e40e33f050de6e5eb26a4fb2fb40ec064b2fb1bce5a21c67e60422dc4091ca07011e8d, 0x37c110ac712cc000002f22c6b04c954341d05c61000ef000000004f05c890f413000e30002907c000442b0740000000044350000007c2f0740004c000acad00011124c504c0000000000350002f000005d42505c6d074130001119c00000170a41d094001240016400000005fc00000836bc006343d0000000000044133a43505c0025ca719400000002740013ce307c000bc110000004c4300000001850006105c110002b1ac13074000459107c834cc00404005ec6505cb50ac00094670bca30a411000f10000000035000130947f001df0ec110009d10c1707c000010f11df7000002249557400000000f4000440000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row512 : CompactRowOK 512 79 := ⟨
  0x4a4ef752f7e988cfb308cd8b38fe0934ca78920d7c4352edb5ba9d2c63490916537c201cc939f680e5866575b810e3a016bce4628b43336855add55a3ccd54316e5712f404d86e510bb8a0d2c59ac3c53eaba9c6ee68f66dfb62ae61dc64c4f79d76d644fca2bd77fa5d537ee96f249f7cc5c34412c42b99d4a4144e09dee7cc5c7e3353ea4a3c43a244c11df5db386b446ed4e6f7c7e4c08879a74e145075775a8eb82058db76cb73b03d2c42a16af50961, 0x13d6641704cef0001d0004f41c0004c00000bf074000440028c000a5611241f0002f7340045400000130002b0000029c1d0003b0000020d01000350018d07411000430941305c000440007cc711c0005c000000013c0004c5304400000670000022c43184000940007d390ec00000b504c00000000001f044c156c000a400001bb0001d0d4000ec17000000000004c671fc470bc00000134f46d0002543459001b10444307c000ac53000c7000970000004d1b000a374cf10001107400001b70ec61044130019913cb5000130005309411000173a41d001f7000000000004d33000001ac1d0000043c1159c4f18400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row513 : CompactRowOK 513 89 := ⟨
  0x6bb3acab08d14b4e916034765f519bd5136c99ce632cfa4f6279c85ec9d8387b4acd48b534f5a209239bd9ba39c78e2a81ac682fd2b535a063158f4b7971cdfac4d13239e5f91bd30bd8f3d6075cdd29faa84b369134685693cb070505c4acb61ea295792e3143cede40955eb6a87d42ae0ccc3bed8d4931d3b2dd35fdc38411ace79b4d08c68a4c1f6c34cb82376b9ff8babfc1f9f0cc10bfc087b069b4b527f4475ccc9b3afdd8a2b11c23892d97c689b7e8f33ff73d425151657b986f9b848f4921be62faaa68d, 0x1641100017000000ac00000007341d000430d4000a400000000441700000464fb000b31243b04c0005c476143504cdf0006710c110000000000074003c4000000020c0073c111b5e7094ad0000000029194000000007c00000d304400704000d4003941d04c0000017000003bc000bc710ac1d00000000130a400045c929c2504c594cc1f0ac000000005c6112400000bf0941307c1125cfb0014b00000000c105db700000000000016f0001128c0007c000002900013000000f400000000446b05d150001d0442938c0000053000003944911c000015b000c72d4000004f0006d05c0004c00000000002b07c130741100000000430f55d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row514 : CompactRowOK 514 79 := ⟨
  0x8b287971c436936559a882bddc095f2c9cb504168d1cf7c090d4b71fc773e684b132e1b4f33faee14c694f061070efe603134a0d95a3248a3c5f12f19252afcd2be49fd4ae3c430250b9d4997fed9a353b625ca0fa837b3c2ad73decb068290052a214a4d3f044d380b32bd1d7aec894b8a9c569c0c38fa7b75139161a9dad0bfaf65ed4a7e0bbaa93db4f53450b1aa8f476c78a2d21d998e8983f0e3cd439da3a1ec7be111176be9aff6e04e34a47abf0e9, 0x116bc000940028c8304c8b16417644000002f0007f00017000710d4650000007c0004c000000029c11001cf3c43b68c00044000a44f16519434170000010d7504c0004449000290ac3b04c1114c00000711fc890003d000170440000025000001ac1311c0066435000000001f5fc0005c110f41d04c0037c970441f1846504c00000000002b0000043c0025400000000001704400224000001f000130ec53074ad00011000250000000061044130002b000174cc3500000001010740005cc100000000000ac1f0002f0006b11c7f3bd911248b000110ec00000b35840005c000bc000001d000000d4000011b045fd000a30007104551, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row515 : CompactRowOK 515 85 := ⟨
  0xcb6f9ab47f7dfc2ac0478196fc27ad1b9589bbdb5dbd0538f0dfb24d59ee850af8032052155440b9c78042f7d6a65df0673b7bf9f7b795f4d3363e7baea5302a3066d9212ec3bf45b2e7c62e962127372bfa72d34208228f41b5c33a8571fd684e72600862f573f8ec5fa0341d26602e572f17f663080e66594601c13363e97d928bed2b00107e7a829b8c7391592fe37d71ffafb6f433775d7f70ce021344feee2d7330e9159d7b7373e308d6e2a15a0c2972883f1dc72ec6b2113d202f563, 0x290000000000094130001f00000001370f41359c7f00011094000000005dbb13d0704c1d000110a4000002f04c00000006c42b0001f2cc0011c000d50100013000490000013c1120c00000000941d00000000000d55d0442f0009700000000177ac6d19cd3694712541d05d7b6142f0442500000000000a5d3000000012504c0007c3d0000010c8327400000e3000f1044000001d0005300000000610bc00000110748b0ec25001af044651241305c000013d0bc13001cd044000001f0740000000044df05c00000000006d0000005c0000000464000d40000029000250f400000132cc0005c000741f7f4130a43500011001bb074b5, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row516 : CompactRowOK 516 83 := ⟨
  0x111ed9a6203777c97647b3c80123e3104e127804d724bd2e19bef7c3ac92062275c80787a10fae4162586e686b1f5904077327c1e16e210d93bca2347c6d8b121e8330685a40b29ce3737337cf0691ae476b06879e46cb1a8e8860076cad86436e8d8c059baf95518b05b9ac95d199d2fb3031ba1b355818bc44fc88a66292e5a5426897c131b8b763949e3c689653aba01b99062dd02c2e124726b7fb4d0aea4a99e54818da01fea1482dda14875c8a4389e6ea92839919f55b52f, 0x704002543b00000000000011b13cfb05c13394000447114c000000005c000a40079d0f000110000041c1d274130bc000002913c2b6dc0000000000170ec1f044004dcb33042f0440004c2b2541f1fd0d0001707400000110ec130001700000185d30940000000000000000029c00000110006d0ac1759c132743d00000074136bc00001df0956f3ec0028c000015b0ec000001719c1f0941d00000000001640049400000ad07c0004400000ef04c00000004e40000053224000450111c00184000441d0d42b6646704c590002f0944920c1d04400000000013773db1000356340005c00000002fc0058400000002cc1f0440010cf10000005c89, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row517 : CompactRowOK 517 96 := ⟨
  0x7a165bf54eebf5d181a6887065eb4c501e53aa45a0fd12722d85c2aceb8a0d68ae7b35ed412afa5bb13bb5a1acc1ac5b5a3292390f0ba4c38c5f80b1c9e7246f8f61f8d52f59fd220a2520cea8d460fb4c9f90b3305d99efebb3866cd797f031ac74bd582f4aef84633ce2d9925beb61b7b0fd0ca8e02a181a80eb3f0d0d5956ad0843f40e98c50bee33dabacc940ebadaf119be8f126a7b7550793aa95676c01fa3775b1c39aa1b9c88b9faede105e52bd3cedf37b0d6b3254e126be3bfc29de6bb68de634e374ccc2de6a9e2d23d93e0cba8996c82a63c9, 0x7c0005c2b0005319413000110a4a70002f000000000007400000110000007c00000470441700025000000000007c2b0000000000044130000000017044000bc130001d0000011c000a4000001f00000000000001300000000000002904c170d400000000004f0440000000000110954b00000464000001f0006b37c000002b0f429001150001f000130004f0000000000000131c400074110002f0000005cad164490742541d1b00053000176c46d04c110000007cb500043000e30007f04c17314000d449000250440005ce50001f3a5750010d00043000000f41356c004e41105c00724000003b044000000011c9d3ecb3, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row518 : CompactRowOK 518 83 := ⟨
  0x20f8074d6a51c022c04acc7ad4df301d903fc3a059673e639bf35645ad374e8467605a302ed5dd22cb801ceb00bd6376f1d3af9dde39cc3dc63bc3848f601004490c77fb652701ca1564d3f5dcd3e7131045c0094dfd448e919e7145aeeb5eac75771cdf1a01f4e6e8892e10876aa99f2537ff9d244767aab7401b61172191fa6f68bcad7a436c6d9ba32bf6759f2f12bda65f77a14c42dfe6bc9a69a4c31335c499d1b329367fdd06f4933cc605579742c51e715d8c23990bb21d7, 0x25c130d4002547f194250aca70455d0ed373bc610008b0bc492d4290014b044130740010c115fc00000000001d0000041c00000000001107c6543c17001eb68d510a47104c000002b07561000003a4110940005cad0a41322c590002f29d7b04c0019c000001f0001100000634000000000011001850000000000000130a40000017074004e44300011001bb1b4130000000000000830f5c119515000000002f07c11000000016f04c000001d000001642b1c4000000005c350a4000edb707c002fc17000002d41d13c110001300000000003c4000740000000000970013304c00000170452510c71000130d4c511c2b0001d00029000000001f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row519 : CompactRowOK 519 82 := ⟨
  0xadbd2df5faaef96b7d78411ef11295689ded770cb2dd0fa98e989b884fbbc6e33c69e358b923138ba02dd26866d72aa99c727a75e979984756bbee45d77877f7e2b9fabf1cb8dbc714d82c93871e09f2244a6f86d976e7275f3bff26673ec76ce996c74ce77659751b65e37d546f53f9ba8b0b27bf1c9b45ba2c0d2a8de37ccb286e9cffad9b3ec071461aa5e0850cf8557b79affb911746546f29a6626285bb982b0c2948a41948e62309325143551d22f796c13765825a27, 0x4c6129c00000000000010c29001a30000000000124d338c3b74c000940007c17074112d40000000664170000019c6d0002b044000004740400045670d4000004f04c2f000000ac290001f045df0f4000951b000ad000000001d000131ac00000171955d000000003d0444305c290bcef14c97255c1001a534d9100049000000001d0442b07c2f0001300000000717cc6704400000251b453000c111c1d000000001f05c13000000001d0441728c0007d010453900000000970000004c000002b1241143c00274130bc000940000017000b5000000d41d20c000000007c59000890000004c110000014c000ac00664350941d000a7194001fc3b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row520 : CompactRowOK 520 84 := ⟨
  0xfc6a93f42e3c325a990c02fd77d9e26d7d17b33e7d5a34914bf550377ca0b3605d3f35b3c4a115741032d61d7a20b8f696bc31992f197f6cb7474c90c012fb2743856721c6e0c0b479294caa319415c7dca16ba608d7b70b7552e9c32798a9555d96202188a6e810fb809418d626ebc071a1ad5ff852b8382b2a459509792c1486c5303fed6fae0d68fca29850c150901e4cc66d2931110011388f1c05ee06a7ebd7b87b7a681e80eeb32f0b6d600974e34b6fbf927816d4cb0f0a511d5, 0x13d000710440004c250000039400000004ccb33140014cdf04c002741100061000130000000029000000940000000001cd04c00045150007f3c4590000007c000d40000011001a529c0034c001841305c00000490000004c1d05c0004400000e31ac000440031c0007c2b001b70ec17094130a41d0003d22c0005c00044000002b074000000007c003a4650d4117240005c0000000044830002f0000028c004cc712b5a300011000130748900000044176350707c00001750000022c6713c005bc000ec00074000940079c000f4000000010c0011c1304435184b5094170001307c0000059000000ac29194df0007f000434341700047, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row521 : CompactRowOK 521 89 := ⟨
  0x6a73809451ea300201fc3ed769a49e2f9c87a62a65095f69c40a240b58ac9aaee54a1c8da045902bc778f5dc0294894964502bbee91494cf26134cc915100c1e0d0d4630d7e8ed2c90e4de689181d26d3a2ad086c16516b96fe7439ecd7e7f6fdcd21bca91da8a9b99d01ef9d76ab77bb9c771fb4436f22c0c68d0f2b44a113d47f503cc78bc920458e9bc3d9917210923fc0163bb4358f2831899f3bd9c39e2c561d41e3d3b27458cb056ad0e9b7df8fe09a04ee79c5cc5e0d3dce99559b3abfa14781555db000087, 0x209001610ac00001910004900053000000443d0002f04c110957f000006ec1704c000003b1941f000000bc002542b0f40000011000004f46b41c130006105c0029c2b28c00464006dd4b00013075670000073cad000bf0bc000001110ce50001700011000000000004c3d000170ac61000001fc2500000074c10001125daf07c00000d30002507465000000001105c13000c7000a3000c5000492741f3c40004c6b05c29045f700013000470ac1f05c7f0002f0000000000494000001322411000000f400000000000007c1d0011505c004f533000110000007400000000001100000000006940034c000014b00000164251c4000004f0d40004e09, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row522 : CompactRowOK 522 76 := ⟨
  0x15dbd360391610b2def45098bd697a0427907d49f630fabe65c375d7301427d50e35ecd4b12e3e235513fa36ccfb40c3979aa24be2ce5bf281b2a728b5c8efe85a431bc2eb7447aef9c41c01830ebe242b248162ea6b3a4fdcd026025fabab35c6f739731fb3fa508a14e348d037a5d39f07e76a8b984648799aef70f79acb994e787935df40b06171f2e9ade56b8205add0b477bb4763e44bdd46bb1882b7d752d69b37cd31e5860d1b0c37, 0x2b4357b000490741f04400000007040077cbf044000002500013194000a4832cc0038d510ec670bc0009400044134056f0001d6140004c170000037c110006b4dc2b00000000290003509417000000009504c6d3ece905d1907400584830000010c1f04c00000000002f000bf05c497cc6b000590440007400000000000004c1f0a425000112240000000000000440005c0056c2913c000d4001c4000004704400074002b4110ac0000101000e559c1d0bdb131c0004c110010705c000001300000000435440000025001bb2743d0a40004c00001cd29c1f04c8305c655d44f11c7f0002b43c6107c0025c3d04c00045eb2d41d001df000000ac00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row523 : CompactRowOK 523 75 := ⟨
  0x6fd020d4ed7a4da81871808931a511cebee2e5190db3a7829f2de21f1b200f8bd5b5f1ed60c649851b6f8ec9a70c84bf5e66b2883727984167ab0aae9a395eb605b9903a46119bd097c118c22e53ea45afef65c59c0a2b1006181d8d466844c371dd7aca58b17843cac3d495ccfc3ff4244fddfd032a33018c177bf4577f4c250944a445ec1c630d31acee82d98060db34311506e3603b31df9fd333aa43dfb752275c17f315d93777b, 0x82c2504400074470013d13c3b0bc890a46b001a30000004c0005c00000110008346cd319c1d05c110003b2fc00000000741352c007241107c170002b000001c40004c6514c000003d0a4fb0d411000ad2242f19c006441113c0000017000000003b0000007c1704c000000014c114dc000a40007c6500059000130acb313c000d4df0003d00011000430010d00000001d307c0000013044000000079c0004c1100000094006ec0005c430000022c290000011c002740019c3b0ac0004c1f05d8d0a4003ec0000000044170741f1641152c000ec890001d0942f0007f0000000017000530d40004c114e51534cdf0010f00013465250744973c11, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row524 : CompactRowOK 524 91 := ⟨
  0x1430e297067826d6474dce3781c1e4f2d9140c6a259302bfc795165ed08fb6f47e123486370aadc8c1090f703036891d218d01718148f5bb249f87c41f66d8e2cad94908bb1a193c1b95a02fe80c108fa798f40d6903831d80dd832ab389f24b0c59ee2fca2576161c30295b9d712f7f1c06b52436a86e7dd0407cb77568c3d0a189fe5855259e9a6294910ce5cdf9e10f71fa826648872a3832d75128fac157cdf3329af3165baaf2e8834d74d18da7505f697aad5ba3423e034983184f2b0bb250b219fa01308ac20e57c40cdd, 0x94000000005c1104c004dc650bc0010cc105d0d72400574000440007c000003500000074130002b404000a40007c130ec00000001b51b18400000c70a40000000000002fc00000000001107c000742f04400694171643d000d30001300000000830005304c490002f0ec000d425000e50000000017000130a42b22c00000ef04c1119c3b07400000497dc0000000000003a411000610009500011274007041d094006640011c0025c2f0441704c3d0000007c000001305c003ece3001fd0017f1c41100000000c1074110000010c3500000000000002f14c290000007c2b00089044000017b0f4000004704c173bc000000000000000c505d6f04400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row525 : CompactRowOK 525 88 := ⟨
  0x61e20b7b7aaea2e12d97b69ffc7b0887d5220add0838f4f2b52c73d5509ab4f4777d70f7dc2aff7a262ae42d42c909c97654bb040aab6df628e57327b0bcdea4bdf67dcdc932688822c29129f2beadc83ffba17f4733386d5ae2d065bb951df1bf5ce6abfb34a1da1dcb97bcb8b5da917febd139a2d937abd598f6cd4354196a80a1d72e3e7d067b0664a0ba9bf037f04b605a09679d2914202ee775431aca1105d492b83440f551537d370e8297d993e8ae830ed2adae78805418a5c7dad5bf6a24d630d1b055, 0x6504c005d4000003d2d4000001f09411000170ec004940000067000130bd39074001840034c0013c113058514c000740019471000170bcdf4dc131246d00107044000f425000000000004400000001aca3000000a40009400074000000004c000000000000000290ed670d400000000442b0740011da304c11001cd43c0005c9d075150001f000000008b2cc130002946400044000000005c0038daf000ad00017044530bc1300000224000000019c000ac00000bf4e5df00017000110bd0713c1f04deb000000001d0000004c5325c0046c00000431c4000002b04483184000015b304e9000130000000000044a307c000001d0001110c2504c1700000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row526 : CompactRowOK 526 79 := ⟨
  0x149c5598a8b1cd5ebf03c6975435617830be2692f5300353009767d92e9985bad2c3dc6f91b10b8c17e165a78bca78b6e3c5b829d531ccb8fb972d124fc4d3601187e61dcb6257cc06784d45e991ed1d7b2761103890a23c4c247d699a91f6fd1b6e7e4c0276005a49d8ee8f18d78afe39849d2316b4fcbc4d9bc19939885789567d8ea110627f10a8fb924a1ca8658ebd371608d6738b81616c4ab6cd98e15dee937843a4b92965b631066cbc4e4f13925ded, 0x5450f04c590001105ca70007f07c000446d19c000003b000000a42507c8304400000000000000065000173ec1d0002b0004966400000430000007c0074ca305c00001a3000670bcad0001d05c13000006dc250008b0d5c107411001cd000000019109400001e72d41105c616bd752fc130002f0000007c00124001b429000000440004c001ac250d40004400000132cc0000029254000002b000430740073d0d0d55105c000f44f000673c42b11dc90000004400001a50bc291ac11094534943b07c000f40000167000612fc00000006c4110d400314000008b164000000004c4938d3905c0000000194000440005c47000002240052ca704cc1, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row527 : CompactRowOK 527 83 := ⟨
  0x23727cd113c9dec405970d88675ac3031813d506b448ed6c2f5c8f92a0cb74cc52cde57ecb1cfa8022ba7717bd6e7250a6e23a435d77a7afc50d87119345a4597d08e72ff6cc0dcd5174a0b91b111a1cd86ee0c6617f38bb202e9ca4bf64a71d9b87136138f94f411b942a120de7680c06d5684a3f828b8b9179ded016d9df172ae2532ce1fec3808df8d31fd49e1e97c06d77efe449d1ac8e1e51e0882089c137a2892db40e0e2bbbad46e1a12db8fc810cf2ebe2a04f3dfddb7b4f, 0x441d000000000009411164e5000000001314d7b5840005d6f000111b44f0001f0008b1c4f143400000000000005c13001c1044297cc133bc00044e9224b3000670013d2b4000a41d04c0007c00000651b400001e70740005c2f07c47000000002504413000000015d0ac110009546c0007425000000003d000170000011c43001cf00011001a507c136343534c0005c000ac00094002b4fb0001d0bc0029c0031c130008b6c5fd074290017f4cc0005d190440004c00000000000005c2910c1337c470ec00000000000028c2f094000f40005c00000000000013c000440010c3b07cbf0002b0000039551000131b40029cd305c0000011000001c41d25411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row528 : CompactRowOK 528 80 := ⟨
  0x9f59b6c1fb01880fd2af0cb6547a50ec800cfb85ef5ed462b9f8d946d99752432035afb3a586f17c3e004ab2195b54cded5bc2438131b44bb2881f1fa516630ba8a756e9b77ef4f91237e409c33002f8ccb9bd35e61a23fd605d26efc3fd111a1d89ce78c4a5b822742131d8546ed00009fb30196d2c8225a75bb0c2a9da6a2bec0761f8192b3b148390333aa587cb07c02539f03edcb9cf6795ec33648e1865c425586bca8132580eb96196535ba3b7fcdb188131, 0x4f14c00000000000019c000d400000116bc0009400000000749720c0000000000170a44904c000741111c5307c13000e30449d000000ec250000007d07000ad04cb307400254490441311c4f0002b00000000000bc0000017044831ac0000000164170ac000001f0012519c250743b04461000c14f4132d56f05c1d00025000130000007c8966400404110ad517ac0043c1f0000000017000e319c001c4000ac111943505c000010d4541104c000001f22dbb00013000000003d41c000004f0001d00011000170000004c000001d0000004c112553300025001850441700000001d304c4f0a41700025000000007f0d42f14c111240007400734e9, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row529 : CompactRowOK 529 86 := ⟨
  0x145c7fea037fff36cc1b61bb1ee781c130dd5aff550fbfc16ec1531d0b787b4939780e82b2f86a96adeb8560c7e8f36cf9cb2101c0f5eb28a574106ea45f6e268258edecd01fb83fb96957291ad2e83ff59d0858751252ef608ff09e69d193fbf32eba795c815a53b4f676a5ca5b592fedf1eb892f65fe7ee1e0548eccc906a6e69dbf781060b44af1d8339aaeec0ca8c11ff7f04797f12861aa43fad490489f75c2c7b107e20243d6727f01c0c9a9126d8adee43f6fe6a2125c5fe133107660d815dd, 0x170000010c003bc110001704c3507c710a53d000002740043c830004714c002541100029000d300013000001ac00000613043d19c00394000bc135ecad000000001104c005d42500000725b10a519075f70440000013000250001113c000000011c00000000bc1f000113c47f0000004c3b000003141f00000094007ac8b3ecb500011404c705c2b000000f413304ad05c6b0011b07c130008319429000b3000000001107ca30d417000000bc000009d0002504c00000000011500000000110001d000130ac3b74c170000007400000000000056c29000835fc350ac0037c00000000ec3d0442538c1305c000001107c490000028c17000250009d04c0000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row530 : CompactRowOK 530 94 := ⟨
  0x31b52d64275027816ada0603a9152246c3e9edea62635266c58d2be73c79750f2ff2c1e7bf2efd11441d925b7f1162e6a6dc888a71a2b55bc63aeeda3d6ef97a49f81895e803c46f4faa6c71b66e1083c82630652ad99db2d3de9603f9786981956dd13cbfa7d53b6b6723279b0c12a4a5eaa8b54cc480298fd2d8a71d82ca29352d2e9161bd6e796361e708d95eca35cb3727a12d45e7cebf62da3e4cd390a9eb5587bdcff1095a7974fb9328207cd8175111d1227fdabade286070a6225766791bb3c3afb33cc6b3e2733d859baba6549d4326d7, 0x101000000ac00000007cc00000002fc0000000074130440079c4f1849700011001cf1fc000d4000001f00067094b56442f1b40031449044000a41341c000004f001df4f4000001f000b30741305c000440000000000132241f12400000530006700011094000000007400584000000004c35000290742f6dc1156c0000000000e56bc1314c25254432b58d0bc1704459000c50ac000001100017000000000043c1f00000304615ec1300000000000a411000000000011c0000017000650ac110a413000001ac000440022c1f0000005c000ac0004c00000000001707c0000000044000740082459000fb0f4001940039413074970000000101000000ac00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row531 : CompactRowOK 531 83 := ⟨
  0x7c16bd251f54b2d9900ba6f6e93b6079889039c1ecfbe0afcf860569cb2a33c592e05e3f10dd9dd1bf3353c15e7232c63937f8a0771b349472348611bc20933dc8664488573569e34e6291c70b9161bf560ed4cc27f777206e04d60d3765b110fffb1b2e150d0a47727bf78081486d683c11644a090bc22ce4fffcfb3d93b7454a284f03ea553f97d0e51abe71e8236b8070a5e3621c522b44e8029905132037298ab47ea2252735e8749834c7f38c5d5f38b7225c07c8923b42feb9, 0x1c90002568c000004900000044130008b1648304417000001fc004dc1d00000000000004f0d40004d3310c0046c0000013184b54341707c3b074290acf10016f00000000110001d3bd156dc0004c00000c5000000001119c2f5754b000115d42905c0007c000000004c00000001b4110001d0ec3500029000170ac1328c00000001941704c2f25c1159c430743b0ac000000000013001cd00029001993a4891b4b3094170d40000043000000000000013000000010d0741129c13545b12741100000000530ec25001850002b4549700011000710000004c3d0a4002fc007240013c65000000000005c1307c2982c6100013000000f42b000000000009449, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row532 : CompactRowOK 532 76 := ⟨
  0x1870db42cb9b36ff5025e8e7452347479a70e4e0fb76c58bcf88a524e3d53abaa92416a6285c678ad9467891fd245e1cd3ee3b7eeb5af194123cb4473ab6ca2c9af5e75e1b6f8b7f0f48229021ef75e36662b7ae2fcc6016beaa37f1648fa287aa172a25df2e17649df92e52973f20e3243c7f1c0a0695c5c63c4571ae5bdca015972b1959182652ed266ce21f9d5c5ddf94c6891d84bdee72343de3d8d1a2a5ffc122245e05ba49632079eb3, 0x115fd5d04c0013c170441d0001320c000000019459000000001f000000ec6700000044c7000000a5f7000ad0000011c3d1ac110741f254bf0ec00044e50005300017074007ac4970537495a505c430a4b30bc00044fb0d40029c000001d22c9705c1f0440022425001d3404433140000013000007f40038d19094130000019ce905c00000000003d0a4000d400000b500000000590741368d4b0001f0016f3bc000d43d0001325ca70bc00044250ac0000000044a30000000000001cf074000001313c115d4000001f00013044174e449094c1000617cc000740004400001bb0ecc70001707c13164002fc2f000176bdb7001df000000001311c3d00011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row533 : CompactRowOK 533 96 := ⟨
  0xa78b1b37856abc72400ae9a554c009a2901e228bc4df1e5ae9810af1e288db6249daa837a686c418cac43d7ea285e46d5badc6b0255be6c4941407441219e4a015077ffeb893055504788a0ce86a8594e23ee6db6870870dbc408fd8014e91af476a5ff24fa2d33935b356cbb5485a491ef3521cdfc3a2c05caabd9d835163864425bba55bd6f7874cbf4f1297cfb00d9e2815133613a272442a81348b9cba25de73a749a272977fd1276e3d2e68b1265d2d911924d6e71424d4953abe46b6d2bf43260a251a858b7642a9e8ecc38ec8d06487e1341a2015a8f, 0x7f0ac130001d000000009510c00000000001d0001f04c11000250003b0bc47000000000007c00044000000043c43074001ac17644000ec9d52c002d47f0001107c0031c001b400044bf000130002500000734170f40004400000000002f11d25000001ac1d0000005c0007c00000110957f00017000000001107c2b3c4005ec0004c00464000002905c1300000074110000005c6500000000000000000000000a337c2f000000941f000000000043c2900000001bb0007f094710015b6bc00000110a40011c007cc531ac4313c003a40004413076090001719c0009501694000ec002541d0003d314590001100061000890001100000000ef04d85001390bc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row534 : CompactRowOK 534 77 := ⟨
  0xbafa6fa95f56bec3019aa1050d4d51cfe539d11136c43d5bb20843ec0b096719fd4f2dd3a46e6a405226c25c1a2570c3aa6bb82640b88994d279eb28f6085d9576e327c9255bc1e7b5a8469eb49f920debb676fe2abcbc8513009f5509c14803e035c1c9155fa9c7608e35c87ee2ad64bd2a78e57c8361e06baaeac6ae9a249c466e032e8982fa3e95b57553399c586b49f2fbdd4e64736b43cae78a8beeaae58c6913888a1989a5581eb857298dd, 0x74002fcc707c0000035001330444937c0005c0025c130006d05c11000000000007c000002904c1d001b111c437341322c89000110ac2929c17434110f40013c2f000136348300000000000001f10c47000171243500000094000001f46c0000000074005855b0451504c0016400000110bc00000000002952c00001cf0001d05c6d000000002f00000074a313c00094000000000000044e31acb54dc29044000003530400000c507c1d2cde70007f41c1104c250ac1d05c47224130004943400000170940000000044000007104c00000e519c1f0000005c29000003c4000ae0b12411000df59c1100065454350f44304c00001a30bc1722400075f7275b113cc1, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row535 : CompactRowOK 535 85 := ⟨
  0x20589004aa12f7b19c5933cc2cd8dfd70e2fbe84822c0bb9cb54f1552f6a056108f2ecf4bfb454340823d30390269fd3c6738043d8cf9c039c13f05afe38b9195b783f6cc8372618a3ee68eefeafb8d127ffee6cdad07daeee675c32798c24431038edb122d76c5799c817ee0ada1be17f71101573e7ed455a841f1c963e7e229c109f6dfa20307383bdc289829a72e8f9f2dd67900f5c094dcb66758a35b29586efff2e0b6d19fa5acc453b5334d5d6d12097b9319dee120dd916b1516790b9cd, 0x44c5000000752514dd30bd6100043000292fc5905c110002b464253a4c70000005c4900013000000441f000250002b0006b184000000004c0007c00000000000004417000002d55d1940000000074007f43504cb30000073c1107400000006ec2900025000ad6dc590011b0ac0004c0000199000a30001d04c000442f0000022c000000005c000ec0004400124e9184005d41104c4f000250002905c3d0d5195ec7104ddf0005341c2b044431241f56c00000003046d000000941105c1f04cef0a40025c000010104c6b09400000000d400044000a41d000001940007c00000d3000000002b05c357dc005740000000044000005319c000000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row536 : CompactRowOK 536 71 := ⟨
  0xbfc400dfbbfb139441fa0f5a2461332567a34af29379b661720b21c3676b884dfe6585a61d21335517b7d254ca9cb4b1a302ad195376509cc92102be451d852a5488ad2e3d1ad00761c9ef6ce96bb4d044ae6f1eda3d456adb7bd92362c1c5166704de39aec49df2efca52bd4d088c9607bfe8a189fcdd9a836d1c40573a0e1d839b11131bd94fdf899a7988332a14e0de9cc9ba64bd8e6b2f1bc302d1677b881d, 0x4c1d0bc110004f00000000000447110c2930459000000ec0007ca7184c514c17000df0001141d512758519c1711c13000000006b3c53d04d0f0a400694000010d224170001f22c1d00013000470ac005fc134e4b30453356c00000000bc002b40007c2b04c951ac000d4a70ec0005c1114c1d07c290000013c00455c1000000441312435000000000000013001df0001737c1f10c7f001f314c11000000746531c97094000f4131841d000b325525000111c4470000004c0043c0007c0019c130f4290001712411001d30acc11ac2f0d47f04c00000610002500000001eb3a4000ac000002f000171c4110a40004c1d0000039400001915d41f0941d00000001c9, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row537 : CompactRowOK 537 93 := ⟨
  0x84ce57d42ebe85a37f19ce28704d85485e4b8e8b32a7b32592562f49ba35d4edd55b1ae044db3e5cdf1999b716a00e40ed3e70b78d64e2abd5f3f0b716d44c1a4064bc18fdfda7a0a3c3a8c6276e2e108726c85f6af8c4f3123429592358912aa0a6fb44cc67c97ef367c43b4cd993071fe15169c98a559012bd9fcf381d6006f33d6d36c7a3541eec227923db3a4aa1bde7aa396550e24f454f71faee72ddb9e9bbae93339d427388f08542dbded0f0735a847fb6a0393d51845bd5bf6b0e866c85b7ca47d903785cfe831c7ea0c50a0090bf, 0x443546c00000ad05c13000005ec00000d3044170ec000003d044350002b0000019d0707c1d1b4000000000013194000ec0000017000830a4bf4058d5741d07c11000000000004c7f04400000000001f704670f4170bcb3000002b4c70002900000044134f5e71ac350015105c000016f000000000004c2525c000453307cfb000000ad370ec000007146c000446504c000001100000000000941f000006140000000074002d44f0000074c170bc00000000008304c0000000000c70001100000000470440000013224000742537c00000000008b05c000edbb00000001b73040004c00574350a4590000004c11000170002f00011000fb05ca70000004c2b000f1, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row538 : CompactRowOK 538 85 := ⟨
  0x535d62a273ed4146cf9e9f31f695059c0a1a8f8e0e05e1af4f9247047dccd8667d98d1a90bf111d695fa6442c29d8fd517788fbe23096ea7d2c054e612cb0a0322fbbbe4396cc9d3af8a8cc3310374f2451d7c4fced0df9583729c4e0e40fda9bfca66506f8de1123704547d2a4ce1d82d26939819e69388e58c443e13037fac5930ee7df99cf7539182ac05d57ff6a07a8fb6f8460a61fc1f99e8c731962e05ab47ae730b82ec4525cb7056f53d50147d6c814f719881c9eb250a170b65f73b05, 0x7c250001100000000895440004417074001642b68c8b00017000110bc1f0000004c0012400000471b5fd0ec1f000001aca30002f000251fc2b04c1143cd346400000000001d0002514c0000013000172d4c5000112cc3d5841f05c291b4000000000000000110005938c000001120cef10c135fc0007c0000035000110009d6640004c0013c00000000001d000000000016417001af0446b0010722c170001300025000df0bc0000013404b30004f0f5b7000008240007411000000edf7000170a4000001d04c6d4643552c6b0ac3d044000a40038cc70000019c004940022c1100035000002542514c0000167000000007f04c4705c000004f000130001f7040004561, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row539 : CompactRowOK 539 89 := ⟨
  0xac20fa1824072502e288ce4e49775a3041781fe55da6e5f7eabed77d6b06935bebf5643b747f606f35e09ddbe37a5f224b58d4a3e82060c4c08df3689d1cbcf210e187aa41a3629df3f73dba1668f40e4d8c933f7ad92bc9882f9ebb206cf540451ae8d33ea95b0c9d59b19e6f59b0c6f9f016b5834cd59fd2c30bfe13353f2dca88a3eac74a26be5fd79d50febbfd4c5b92c3e5fa517fb7c99742d08c16ef1cf8339181609d232acb36c287de1799c54e8d6bf5dc09d1941e835e74677d0bcaad89cfab2529f23d263b, 0x1d0002504cdf45443044000003511c00000000000028dfd05c000000000000000130441f254000000010c2b4cc0005ca707ddf000004e46507417000000ac29044000015104c00000003bcb50000005c11734bf0006104da5044000ec6b04c8307400000000a42b000110000063400000e905c1111c00000000ec1f04c1d000250001118400000000005907d150755b1b40059c177ac000000000049000001fc000a4112d4b338c13000000bc0028c3b00013000000941f82d3d04400000170002f00000000000004334c114ddb114c001c41700000000255ec0037d7f0a4130000007c2b0000004c00095910002f0003500000000970ac6513c13, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row540 : CompactRowOK 540 82 := ⟨
  0x1c546b5c246747730d8fa4d502bc0af854f49800c166dba5b913a05a01b540d1a3cacf33ec7dd11ad07b72ad673217fe3d043694c36220eb8314ea785ee2cb229d67999d550db748b932be43b3a91f2451cf5cf3a5e14612641fce683b3f1ff68109411b3cd9d51f98e73f4a661784f02550e8b68a03bc60bfff7418268c7452ca1bb88712431d13f2a330c38c88d978dcf66f3ddfc3872a8c46d57de50e6287bea6b93dbd614fd6e350a894f4ec8cf19dab099b43b2f3ca08883, 0x1128d4b05c00304130ec000001d0d40041c252240007c0000000045e71fc0000011000a7000c522c3d0751b001af0006d19c1f00013074000001105c0000013000350004725c000000014cfb0bc43001616ec1d224b546429000000001f0001d1ac3d0442b0000005c000441307c0013c61000490000004c000002b0ec114943d0018500000315cf0001305c9d000000942f0a4670446b12400000000440005c0052c1300029074ef000170000010cf10951b000110001f000000f44f0002f00017434112fc1f00013394001b4110003b0000000000000005bc35124000442b0000004c1f00011094004cc00000171940038c1f0d413000005841d4dc130000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row541 : CompactRowOK 541 78 := ⟨
  0x184446b9228b4602d1623690e579973f3e80bfb0c911f6fd72504ee22b14420aa65c95e7b4fe86d0758a0fd9437fd7f46bd12db315d96c49f2aac5cfd092fac198aabe1f688fa672716bb81446e8c5f5df98518277a0cf37781c300a3976f1432f9ca09bc519741bda5caadc6e806d282d1053e84eee3ea7cd4eeba278d64ece7ed91bfc4e888d544edc0a5e19437e92ad5e61256b7494a18ca437171fcc4c8b5cf3d70efd99f6b0a1b80a79506eed2ae41, 0x21d79c00074000000000011000c70f45329c00044000bc8904c0009471000000015d05c006ec6700000184130003d0001d0006d2b4e514c007cc0004435001c93144905c115ec000000007443000170947113c47000b32d4830ece3044000940000017000001b40004c9d00000045b10d400000470ec00000000a5c10006500000074001841114c7f000000000005d391ac1f3c42504c83000898242f000c5000133a40007c000458d1242b074002d43b05c0004c8b000110004700000000110001f434001fc0007429094491b411000175d42b28c1d04cad2243d52c000002f16400001df000000442b000670001f09400000177f40022c0068c00000ef14c112740029c13, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row542 : CompactRowOK 542 86 := ⟨
  0x523c5ad086921ea4fd56e0a289e9e6adf26f1432e8aa2c35b86d285d0e72478b617064e4ee30288eb8774e8d77360f6bff18efb691e9bc0004dff5c587e6e47263ddd10bbf9f4313b5e27721c6cb1e780efad007fa4dfecd17bf6d630bbfef09ad0fdd07738c4d2a72891469a2d5ba5679a2603c08af9c8ef48b2db47790d177a55cfa44a0f5fa822cf396e3d4953fd2916f2dade6cde7d3b44454760405d630a1ef959b9987e7aa9a9d48dd540ea3c336bcffb4883ace91d178b56c649e3d863ba8165, 0x107000171640013c00394650ac00000830f41f7241d0000011c13044004540014c133ecad0a59130400044000f417124950440004c00000000a400434000001d46c0000000274006642f0441d07c13001eb094c50000037c131ac000002b00000000000946d05c43000ef0001f000000ec0000000044290740019c000000025c00000000005905c00000000002f04daf05c1d000110000014c0007c2538c290004f0001382d150440000185000b50453d000004dc350017f0013900013044001ad0f37c3b1844325c1707465000250002f0000005c0004429001d319c9d0f40004cbf31c1d000350bd673c400000004640007c000000004400000001c40004c000d41f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row543 : CompactRowOK 543 82 := ⟨
  0x45bab92b150c765443000a57260cc766c389c7caea46299b1ec99f921ee9a184461fa08766042c7b59d3231f155f3fc36ff86d7fe4e2d7e3b4d7f2c9331258eddf16a91cc132c504be4ffd567e40e87b9673bb44b308a01e6d213bb6a7a978fa61e9310628735bad8f5757392ed5fc1110c815ae65ec0ca14ccc0821549d87a2960fcdbd77b0f09799ab8c355bbaa79873edab42f72237eda2cda7e73f5a81fc72336137aa27ec16037bab2f94d06f19f77ad60c33d10df8b1775, 0xac59000470009520c17000000744f000290000005c130ec0000000224116346100000000002740004c2f05c1f000000000004c6d05c1100000001eb434110ac0031da5000000744707c000d4170443b3940034ca30000007c0009453000130001d001f70000004c0011c0005c2f314110000038d190001741c000002b0d44f0005914c43044000001d00000000006dc2b59c0004c17304290bc6d73413044000001f0ec0077d5100000000171241104c000740079c1105c1319525394ef0ec292b50f0002572411000130000007c6d1c449000296c42516400184000000038c11000354041304400074000000000013000bf0000000000001c1000007cc0031cdf8748b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row544 : CompactRowOK 544 91 := ⟨
  0x47a9a6c96346a0fc6906d49ed14571229a0f8aaa61a08e1a1066877c8ae9de1870dd69b2589931432510d5f83717e3486427821fed3d91bcd43e0a0cc084fa6639ff3dc8b67fbf546f51ed62596518d52405c2907438630c2ef99369c49b169c25c6ab8d3f65f20536efac17b4c22fafeaaf23eed1b066f6d6c4ef7a06b7914f4c3418c37bd497d4b49f7bb397e6375b673834e1fdc9512acc1ac0ebf69762da3c0786d86c960ab6eff5533f84ded89ecf131775c9f13cc39ba3d91afe77d2e50062184d2f06a55695eb9b1ac53793, 0x1f000130ac000a41156c0007400000006141704c000002f2257f2546b0001307c0004400095150001d044000002b07c2f00049584171c4003c40043c4322c000002b0003b000000001300000000590007f044b5000c7404350442564443000000ec000006d000134dc2914c2b0953904dcd3ec00000178241f1641d0000000000045df00000000000f41104c6705c0000000000472740000000000112cc130bcbf000250441d0002b000003c4170000038c000450d0bc000a400000000002b0000029c1300000001cf70400001250000000000044650002505d1b4cc1d07d675442f5bc000006100107000110001305c950a40000083000000002f05c2b044e500000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row545 : CompactRowOK 545 80 := ⟨
  0x63a855f60211476ce10dcd3b01b3c5579ad6f2ca26e7f862bc2c66a4dbbf64ac9c6604049dd7757fc3a27b6fb65d561ce16a0fbaa928a1af359eb78f1170d0aa39c82782ccf0324c18a7db9ae6d0d7a48c610ec6d2474249e4147b3d52ffbe15d6af878bd7c92a443cabf61130bb2755bcec98db20f65cf0e1fc47150ec73b4d054355136e40306dd6a0c0acd8d45fff17ad7ebafc1fe2caa76562870e7ffbad86e6ed8cd9f6ed51e17c89efee664b2db0e79815c3f1, 0x4f41122c1d0007f0000068c00000170001331c110004f0a43d000171aca300000074000ac130bc0007db7044130745305c0020c000000007c000d57543c0004cd30ec7f0440012413075990440019c000a40056c1f14c000000005c3b0002b46c00094110006d0bc0000000002090f461000000740016471000e910c1125413075510020b0004f22c0000167000000000007d6f0001704400314132cc6d0000057429001cf00011000ad0741313c0029c83124bf00000000c1000006bc1105c000bc00254000741322c00164250000004c000001d05c97394003ed9110c00044250000004c000001f3a43b00035000110001d7ac0000017044001fd5b2b40004c004cc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row546 : CompactRowOK 546 81 := ⟨
  0x25c097ecd79d9355cbe6b2e1456e38d7ebb09b492c6a837c52ac60af23cd890cb9e030225249a98856a3d360b2f769a24531bdeabd63447c469599100901c336095d667e8e717ffb11a7aac178034a02df3060fa33be0c1f9c5620a9f390991aacd2b0007ef124d8102fa460b3ce8deb004a34d0bd800e65e136b2cb206eccfb5499dd1ebffb7c82dbbcc1e2b80dc509b3bc65a413600029fa0fd9dc30860704ec7b26a6c38e0f7f1f7784294f28446e33905b9bb07587a6f, 0x3c42f07dbb4658d0000000011000000940007c000000010c530003d0440005c0019400734475edf7001394f4c70000007d0d00000000000f4130440000017074e519cb300000001c91ac0029c1307495000a32741104c000ec006941f3bc0005c8979c1113c130ac250001f4947f000000002f000290001710c000020b1ac49000651840004400000000000004d190003b0ac0007400044172cc00000a71b4007f41d124000002b20c130000025c0004400094000003507c2f04413404007cd0f5441305c1f000e9000593042f0d41111c000940004c670000010c170000004c6100000000170941d0443d0015d000001c40007c590018500011494170002900011000006c417, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row547 : CompactRowOK 547 84 := ⟨
  0x1302a23a0c0f544ade082505477997db9cbff76997da15fc6fa03d3b012860b80f62119d84b40065b0fec3db14c2de59ecd1846034c39fe5d02fbd4e5da34ff0a1a3545075feb23a953b781fe1c7046ba648929c629d045162346a917d7fe2e5e895923d7d3c84fb44364c0b33abf97d98b70f7b61e6314de4eacfae1e0133b836d1a05f234c9119834912b328f16364ed750ae29b903ed9b9905d68d6f9691c05f0f2d2def724b8d90e7c88a3b5d872e41b620b8eafa3e0fc16aeb2ec02e75, 0x88c000944904c2b0002f044001948b04c6b000000d4252fce5074000002b000001fdd3044000000000053000002740011ce3000000a417094fb0003d04d5b000000000005c1107c000d400000000bc000ec47045cf0000004c2b0a41120c1d000350000019c612546d13c00074110a4000000004c11000001ac0005c0030400094000002b05c00074000ed5d66413000ad0bc350a5b704c0005c000001138c6514c00001f3000006ecb51ac35001330001d0001313c000000007c17000000ac001640004cc525c0007c3d2fc11194001b40004449094000001d05c3b00013000000a4000441700000000594f41114d4b000430000000071000d304c4746c2b0440074c2f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row548 : CompactRowOK 548 92 := ⟨
  0x4d537a573dd330c7ce118f13c9956adeb381f5fbc40a0f2e730959b46c06f68b5c35d7ee31361fba91afcf4a6ac4d7c31dd3ab9499c0e056cde41a1e70e263fadbdacf8e4d450bb91b39b6df0de3f675e14c8f525ac9cb5d9f741a945e76a9e700a634ea5bc9d7335ce0c3c738b34a87337392d1708fa3e3fb2c8c4baa166ac9b458f58d01760c2b5dbeccdb4a6ac9106df7ef7ccd9a7348ec7ce251d17296a0b98a39ce5d6f299581751c9f0009ea975d401ac39a2824d4debbacf1e0926def68e8126f1eaf5e09135979bd4616737554b, 0x25000e9274000001d07c43000130448b20d190004705c1104c000000013c0005c670d4001c50d79c000000000000000130758d2550f05c25000350002904400000000001f0442b8240000013000000a42f0000000011000c700185074530000007c004dc00000000000010ca7000000f41f000e9000000001346c3b09400000170002b000c1000000a4ef20c3d044710000004c97404000ec0000000001eb0740005cb53c4000440010dcd0002b0000028c2500000044d34556111c7f044000002b05c00644000f4007240000000574ad0d56704c00000e3000000000011da30004905c1307c117dc005bc290ec0004c000021d0740007c000001714c000ac2904413, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row549 : CompactRowOK 549 81 := ⟨
  0x5a8df4833d584c7b58c6f6905c5e7653e7739a47959f8d999b74bce5185d87adf3da764ca045b3754c6a72d1b2acc3085cbd5ea2a2196ea4c99a3d789ff489b08b3a06f1d2fb0a63631fe4952b00039093d42c320a4cbaafe3b0f9517e514ee988a4da72ea797b87f049ddf51823d57e073961421f549c93698411fa89f0a55ee63a92b7858813045080108ae10f89221b951684d1640cad3c162873822ce14e4f331daa3a7a91619c7e6454b3c2b2ea78548bfddc355c1bb, 0x1257f00000094003ede70000000067000000000005c1d0d4d30f4110001f52c9704c2b0746100000000bf000110006d31400164001ac000000007c130ec000000007411000490001f2d4350441300000001750020b4cc170bc0000059044890002b1c4007f4000009704c4f000530007f09413000000001f0001d05c0000011000000944704c430013700000000000003d13c3b2541f0456f0a4e5000175ec2f72525434b54f40063413000296bc00125d30d42b00000001c109400000e9454110001f000002b413045df6642f00000000000a400001f704400254250002b73c132fc8934c5310c3d05c1d1fc470000004400000c129c1d0001125c0004c1720c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row550 : CompactRowOK 550 97 := ⟨
  0x4eb334b824a09482d2ff7860a13e6180092c26860debff6eebcb330263b4caa7c500627b43b98e38ec9cdb147d160e8a94e012ab0dfd2b6708fa3c62101fe6c1f6c573f53ddb08261b8cbfa844f34698c4ee727646c5b389b377d6feab35cfe3293aab10c4066e7dcb9979a4dad2c6ce625a94ea8e2713177f24ea6b9cccc4e4fd19787a1ef46483732525bdffa4a75b11e07473c7315e4ef3f61409159a3c908e205aa0147b188eb2e5606ae037933668d1d7f1844193689eff3efcfa5fb94848f1b7dee495e74c9fdf850153b0ebcebbc4888037cea827e5e9396627, 0x715d400394005851b11c130a4610001d000006ec00000000001f0000000017094000bc431fc0004417001254e42b0003504c6d6950f0010719c110006120c0005c004540010c1f0001d0000004c4f044000000007c000ac00000290001322c007cc650000004c000440005c007ac110001d00000000000f40004c000d400000000000004c432cc000001109417000c700000000650bc3d0a4001ace9074000000000011274491c4890002f3041707c0004c595841141c4707400044ad0000000000000170001d0003500000000a36dc3d0000000000000470001f1fc003c400074000941704c2b12400044000009d04c000000037d6f4041f001b100000000006446b0001700000000e9, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row551 : CompactRowOK 551 90 := ⟨
  0x9d38816f6bcd9f3c196e935dd2df99d152b59209032a72cd77063409d4f850328e094cecb17a3b4654d59c3b87892e410db3a66ecec147070a7c5cbd30840a5b462b75881a6fbdf300b7dd410847d662490afc1d34bc44784b14076ca4a7e6c9f2d8b016f0c2c2ee4a3ae3f422c8ae1235f1544f194b189a4244f16adf7e6977fb0bca9d8f86a7fb4ecaf4b02da222cd8271ad39993bc8e71e0c76636a75ac52a356363189f73ceb5d1e29c1ffffbd8725f9cd270f6951478158d70c2418d56471749066c34c5edbe65ee15aa1, 0x4c49000000001734c710440000000074970443b000000000014d0d0001f000000002504400164172cc0007c110001373400254000001307400045370a4710011500025395990001f05c001fc4f001397ac0000011074000acc570411000170006d0000004c000ec0005c000bc000d4000000004400000470a400094652cc1d0001307c110000019c00000250454b0006b0f4000006d0004f0bd335bc13000000a4170d48900061000002b47105d5b28c1f0010f0001100013000000d44f000000ac1300000494000000029c11000003ec1d000000ac11000000000011c00074e90000005c25000000009719c3d874110002f001a3094130001f5840010c000440031c7f88c00044530d41f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row552 : CompactRowOK 552 96 := ⟨
  0x21cb3ed5191bac84c05f4632cccc7bdc52929610c89856b87351be8e15d345cc04749b11b74dfda1d65357b3a4b1c95ee7cc3cde61eaf02785ba03317a3c62b1a8d6aa03c91032f2832d1858f3d7553da92b7e11750ab0e52126a1624a57354dd8f1c40356973a72401ef60378435410f39ed490668740f8b730541afc3ecad7afccfbf0230482c39a10d75472db31897c216d1a5e9fe8b7d686a305a2b6ab2e4c6dee4e12b279163e592c281d7809bb3de874fc01474452461912bd739e080401d69bb85ea798fd788d5e94d7a768f103f8886401868fd9d37dfd, 0x7340005c0000013304000a400000250000010c00044000001305c1f000df000000ec53044001b41d000007f4000000000065124000003d0000074c170001128c00000710942905c1f00000000bf000000001d1ad010002f04c470ec00044000000073c00000170000031413644110ac4f0f46714c133bc000940000017000005fc1f0001104c000958d000a30446d04cd37dc6500000074000002f000000001f04c1d0000000000000000ac0007d190002f3ec0000000000000a40004417304001b515000590f4000ec0007c1d6bc0010c0000000044000008307c00000170d413544000f4113bc2b074171ad5b4dc00000130942900000000000000029c11000bf0ed3900067, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row553 : CompactRowOK 553 89 := ⟨
  0x4124391bf8f58b147c83d1874cf29e12a5ba78c7a73d8051e03f1afed067f47d026ea641e85fb5694267e1589dee9c22f5873fcb75423abdf9fc5eb4cf81d3e477ddb806b3161b83fc0e2a779cdb194b3c1abb0bed90bbb9f69616fd42b1b8db900d0b70eb97d720fe3853f5192387d84dfc29d3ef8ef5f1d5aecac7bee44d7223f06b43df432302db1ef85207f2f36b26aeb630b7d4bf58b8d8be54ed824a323e9879aa82bf6ef14d389ddc7a66bab2f26604da0bf696079d479a0684e275e8e975d5532f1449ef09ec8d, 0x44290020905c0004c00000000740041c00045f31c4957f4b3000170000007cc5000a30941343c170001110c9d0001f00067044000001d001cf001a504d5d25d33000000941704dbb0006b00000614000ec0034c00000df0d4000007f05c2b0001d22c1104d675d4000000000000074a30f44f0d4110009d07c110000004c710000014c000001f000970001156c3d0008304c00000002d400074130002b00089000000bc0007c350000000017000004f4000ac29000714640034c000004f4057b05c1d0943b044ef04c0000017001c120c4904c0004400000000a400044650008900017000250bc8b0001d04c170440018400000000442500053000000bc1300000634000000004c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row554 : CompactRowOK 554 81 := ⟨
  0x18a01b4a44da182e0a60922d4f685cba40bdfd43c191a7a450caa782545af067cbcd572d20588ed9fe1cd36dd1f52d8b01052630004fa212a3a0238d8d3d4709dab94efc121a757f56a096780a5c2a54b9c20d2aa35ee7605f0c7304b924a8f1489248edd52f1e0060e5112b2dc8c4f05d37ec87dd582602812f777ef2a5926d70f2cecf7f9706e4c692a25527dcf245352ea74d9ab58640745184d70424c7bbf0d401a95595befba16a9edb7a1c346d0c9ba4bb1f8ba3825b, 0x3507cbf00000000001fc590a4fb5d413094006c60b045510000000000045df0a42f31c43094000001d000000001f000c568c0046465000b5664000000014c000011518400044130a44713c001c41300000000001b400000000008979c0005c11074bf3a43b0000004525000005ec3d000951840000049000ad0001f074170003520c295740004c0005c2b52c3d09400044b50000000000044137240005c000001310c1d22c0007d1b0000000000044000756704c0016539000000002f000111fc25001b7045d33c40005c35074130a55b3a41f4f40004400874000ac490005334c0007c00000257cc970002f000a35bc000444704c004946588cdf0010720c490bddf10c0000011, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row555 : CompactRowOK 555 88 := ⟨
  0x1a345aaa4dcdc590f76c0d9676f2ecfdeff285ced73846cc9bdad357ff0797c26ff60c994be271efb8c40377cc1449810fedd1f500befe6aa9d3499f32b48eb6764b4b171b9cc86d414d733851fa8d42e4aaa7652b356be9accedeae55d43af2e606691801dfc5051109bb0d98e79ee274f78b1c788fa6cd90541de02115b085983a702b1de592a13b0426b1866e1741a4b365369ad4b92a4077f9cd1b5266e912d0b12e3bc6d3638fdbbc59935e7154365ee18b0592cf70d63072b8db82aad80a5f98b29510e5ad21, 0x16417000130006b044b311cef000bf0d400000000f40004c0005c0000000000115741f094170bc1d0a53716400000c10441f04cf1000c7464110002b0a49500000074000000000000000007dc130ac006447159c00224130ec43000b307c00044000a40029c172b42f001753ec0000000000000d40000000074110001f3bc00184590000004c0005da50003d1c42b04c000ec000001d13d010001114c0005dd30a4c5000001248b0001704c590bc3b46c0020c11000470ac6d000130000005c000d42f0443d00000000490441d7cc0019c001ae1d04c000000000000044e3002097f44f07cfb0ec00304000000000029000000002b31c1d0002504c11000000001719c000002f00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row556 : CompactRowOK 556 86 := ⟨
  0x199097a715170664eccfea4983c29594568ef33dd72b372370cbc04857b6751c3f50a50c2f409ed3b154233bb07e44df1094fa31289dc39a90f1fb880809cddd0f748c83225dea3128ccac5e16614a6252a739584d33974caac539fa37ae9833cea36118c91ef53bcd3ce45aeacb9868d7309103175365009bce208e6bcbb788265774a058b24ccf557fb7448474402c940ffbf427be248b74e94933388f15281fea192f5a29bf615669efd462d6b786c087ad90afd6410332c3229d76b694015f98a530b, 0x1841704cad0006507c000002904ce9000f1095750001d2fc6d000110000004c0000000000000ac130bc000000046cb514c1d11c11000000001704c11724000740045429094000004f04400000350001f00000314002b47f0002905c000006100000044170015d0000058400044490004f10cbf6650d00000001a304c1709400000000d4110743d544004f40004c1f0007100049275331940011c0000017044000ec0059deb0001314d7f00000000a304c001b5af044000addf13c2907400000000f5190941105d910006b3bc000d42925c7f000000001f6141d0000004d372542b000000001104c3505c00000000006782d4b3042f4342b00025001390001105cb304c1f000000000031c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row557 : CompactRowOK 557 86 := ⟨
  0x22fa9a77671b90ee48a37cd1db1ee192b8dcfd4b4f25c208301315c5d3925b84a2c71d9a0bb7cdb29534b6229edc97f59746c79a915859bbb6bd1d7efb1d18ea627033ca01a4867224dcbbbcf803d0280a8ccde06f0cdb44060907a249d75da1706b9d2f5a200018e327a33aaa328afba89677af1184f3e1c826d8cde0dc008323b51368aa3db1382a18dd32710adbbfc2426463fb8b77f2e204a332a0963c4ad696c9d7bbdc0210efd1c3c8fcc78a1fc23cc1fb247a0390ec8abb42965456ea14f63ccc1, 0x22d735c10440007c00000110f4e30002504c0014c177dc000000025411000d313c250003b044290ac3500000000130011b0000012417000473ec000a4000000004c170bcc16ec0013c000001d00000044002241f0008341d7f0746b000130d471000f10a40004c4318400000592740000000000000000005cbf1b4251fc000440029c0005c0004443000000000007ca30ac8904c00001250440000013000291241d04400000ef22c000d4672541d000650013358400000130001f000170003d000490d4c545443044710bc000ec00045a5000f10001d07c290017b0f41700000000000ac000001f0448b0a40004e23665b7074951ac61000250440000000000c168c11001b100000000177dc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row558 : CompactRowOK 558 86 := ⟨
  0x300f7d6848c690be72d21bccac1d6e38d2ea89b798d09fd93260d532fc859dadd50b1411b05f671869787b2e39987b8bd3077922e788c35e67bbe1354bea4d8962fe4262ed60557ec7fb144d15c4125c8fc92693ceb6f61d68af4a1c3fb0d8404dd30e29a524b1a4070b6b3b2ffaf10ea685665385c59ba0efa8589141214c1cb651ec2f1555ce6d236f5743e9148ab7892489b9c7d0bcad6a6efd8f3d7f3800f120f1818a9ad6ecd5efdd1b52b6d470c28bfd251a645839e37c3045da5b892ce17e03349, 0x19c001948300089000591b4ef00013074000ac004943b52c000a44305c1113cb5094970f4000000004c0000000000002b43b04c35045cf000004f4430ac11464b30940004c00394e300000000000d5610000005c2900101000000004707c1322c4929c00044000001313ca30000031c1d1b4c52d400000250ac000a41f0f40005c835ed0f04c490442f09400074002740037c0019413044007f443000000001700000185390000007e090000073400000131ac00075c905c1f46e1d0005379c8341c470000000000000000ac130000004400000000f40005c000003b0007f04400000170d40088c11000000001d000ef04c0009400000000440025c43000616341107c0029c2943cc100059, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row559 : CompactRowOK 559 90 := ⟨
  0x83c231b8db30fdbd3dd6ae45e54478cf20002d27488c6ffbc22066cd0df1727ee5d1684b8971476ad385fd06b1a9ee5fd39e4a9c60b4e71b8c7d6301703d0b9c382f68a1fe718bd2e74da71868d910dc0660c1679550fe74f2eda0dcdeb4703f288b60ba3e0298ac4333cd476913ba93d69d5affede5fc26a7ca5e256d7a239df2bf46c0118e5df0710b3731277621e390dfdae8215a33ff140e56130c2ea90a3bf0d45cf2e7ddae887b04da4415ccbaef708ee7a3fa03a0c1f829c62a1d2f5c732725aae1f6667cc85cc0df717, 0xd304c890bc00044000ec000943505c000000004cf100000000170001300000000c7000110744914cbf1c400000000bc000001d000b304c0005d1500000044950002540400001df29c13001a519c1107c534cc000010d304000d40005c3b0741f0008b0009d04cd30440000000000005d41120c000002f000000740005c00164110000011ce55bc2504c2f07d510000010c4905c0058609044000000004de700000000000ac1d04c6b07c290000018525000670ec170000004c110000082c2505c00000002b4001fc8900000001af0002f000110a413000000004f0001d00017094115ec1f4cdcf52ca7044000008338c433ec250001700013274113c4000000005c0000000000008b400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row560 : CompactRowOK 560 95 := ⟨
  0x6fa9d776627e96f76c5643e0d9d142fdd729aa5d9b0e253f8f17feb88f4a6ea160735daf44944a4e930ffa3beebeac392ab39c14e0f45f3ad4bbf67a7120f4535962f0d5face2dfc8bf4885b3bd6aaefd847cd972b18fa47c1c2be1bcb0ff2c4d4f7997b7dca80d7a91eefd834b4357cba0bb49e3352494c9628a56cd535ecf6dd802f59b12aac73e7ff55cd9f6470568f00459f7d51653b3501380bfd00e03214faf84d52d6e86b446b143104cd12f3b2d1c26d75649321289c650c4ffb5cb886b9818aad97f9821d2163e67f6ea21418fc58879ea412ea2f, 0x35000290000007c2f044000005300011000b5000490741700000000000940000000074d341c000442b000002cca74dc711b41f04c000449d46c000001307411464000000011c00164000bc350001700000044000003d00000000000000000000194c1000f10ac4719c137f43b000001fc00165bb04c1d0a4000000007c000d400224114f40000000044d30a4005ec2b04cdf0000031c0025c0000000000000000020c1d0add310c0007d0104e0b0003d00017000000001f0442f05c1d04c00000000ece500029164005fc110002b0009d1ac2f0000004c005bd990009709495000000441f074001fc000002900000000c505c13000000003b0001104c1768c1f1b411224006140000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row561 : CompactRowOK 561 84 := ⟨
  0x52f826ade9d7b646b20e9236e8b4004da01217eec2f8970a62a8b3403f983463abbe9ed87d149b809a10a4377e8586b5388842e445a2e0036233a844774697c207dba93bc5fbd6340b04a905c52b43c7d8e53616268596ec21e91b04049ea71fdcc78f69906dce6f757fac1904ef13b0380b133928b7fdb07978c858141f27a2a8ed0f3ef031c357917d7838034e1c72b62d1b2aabe1a2443ceb8738c1b6771d6b09230959301f5589e60c7099145f3f6172f6286b3df9d8fbf32bbe82d45ca9, 0x15b7ac1d001c128c25000350001300000045b105c2b0000014c000949559c13000112cdcd7cc0004c1105c00074000a40007c0005c2f000000441d16425000f10010d04c00000c7194d305c000bd370001f00011001fd28c0079c0010c000008b2d40013c970745914c710442905d0f000000f413000110017f1940004c2b07cef000005bc0000025000670441711c000742b0bc291840005c00000002b4710008b31411000000003d0740025d4b0000004c0029c000ed850001f0002504435000000000004c610000000119000110a41764400000000741f0000088c17001b70001314c2977c000440016400000000003b7acef27447000000001305d511b400075c90bc1f000004e4290d40007483, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row562 : CompactRowOK 562 95 := ⟨
  0xdd9f1ead08efe272220215a23f2551bd5bd8488e431f9a2c88c959bb50c818a45a1a1f97cb869cdb21427f8ac668503a3092f44fa7eaff6aba519bfc1b2bf30b9a1d301250c7d827f358b8f44a425a769149f4033247871de22e73fe27e7635e97cbb78043de7b2ee59c32416287b41c055ade32c2dd4886b889018b36870bca21694ac5c22b6603c1f2d42b139d96d4b4d6c70cf45660e32791a7fb4e927a5d6069f689410fc6fd09b1696f53e96e72262381c9f123ae88e97e0a6540243ced592baaa8388c83fc5784acfbf16bf476b69ac1a60337ff3c31, 0x4040005d0709449044000000000067000110f5af184003042522c00000001ac000441f04c000acfb0444704c00000000d53d000710000013c11000250ac0004c0046d5b1840000000665d30f5a50001707400000002d4000000073c1f13c0000209394000001759cd300000000430941100013224000002f074004041300011000291ac006341707c001b4000004311c2f000170000004cbf0440000000000714cc110f40007d5d05c4f04c0000059000c50001312489095df00083000000bc290001d00000274000000000000074130016f044171c57f12459000002b4000002b00013000000a400000110946510c00000000002b05c4700029000000013707c000462d000970000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row563 : CompactRowOK 563 89 := ⟨
  0x61c8d316f1eed6b16646ce450c183bf731348a2fd8cb57777dde417317adc4cfe2213d5b6dc18a6bf7cf2a6da7ba9f5a0d60a0e741a9e4add52609fbc7d334c3c8ca0e717976a2d85fa91f5d94b31da9eb129bb77b9e1ac17cfa86e73a61aff78ab3cd36cee0c978d0b9927e989f6c545c521c9dab8f7a5dbb6b6fca0afb40bdc21cc4260e8649fdf100fedf1a96d8194e90ba1ef0c5ab177d925e00a2a571853080453da8fb620ada50454049e948ecc39da8c331924cfa52f787e834117a6972a8f05c1a2a31424e094e9, 0x8ccc50003559c11000000f40013c000442b1ac0022c004e4000006d0000007c1110ce95440004d3319c5305cef000130001d001a30000009411000950001d0441346400000000000004c612d42b0a4530d4000000037c0043c1d0000004c00000170a5b17dc000440020c350001700000044000020b29c490ec00000000944f0017f044950753707c0004467000170021d38c1d000000000000000000130a4bf0ac0007c4f000007ac6b28d0d00013000000001f00000000000443d074c50bc00000000000005c0031d1b04c59000000ec0007c130002f074293c47f0008b1ac2b00101044000001305d5d0446d00000000000017b000000000079ca30001f0a4138b42f0444905c0004cb30941f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row564 : CompactRowOK 564 98 := ⟨
  0xc1b9dcb51df76dc8918a32b35952d3aa9c4abc7e9e13a13b477cdb52e3889eeceb2a145d79328bd53f951eb75bb8fa1e09f78fea55b074091c0cb42d4bb242a1773b3477a2c2723ccc0b4eb8f4a37a471b1dfc43665c10fd782ca20fef3273dc9a909b8cb3a8b4b3d666c3ebeb4964451f013932061998063743402fee03fb8152c6b27c5d9e36f03bb422b56df197fdc9f6d674ee578010c8b0fb37e53e9d2e3efb02d5807ccf4b042c2d7996f7b4638c80e55009fa3e06f1a111fef8b8558230eb52bd926b279f966930fa1c5bcff5d2d496507a82e64f380798ec31044031, 0x170a4110004f0005311c00094675d400000000ec0004c0000000074df044000009d00017044000001f0000000047000000004300000001c105c00000113c435000b505c1d2fc1f000002540004c11001670001d0001f000a70001749413124006bce96ec00044250ec717349d00000000000d41f000c70002504c2f074000440004c0037c000ac0000000001a50002f1640010c8b04400074000000005c9704c112fc000001d05c000000034c004540004c000f44368c0004400000590015b00000000000ac11315390001307dd3045330940004c0011c950ed0707c00000001b40009400000970001105c1d0f40000029000000000054411001b72cc00000170bc1300025000000f41704c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row565 : CompactRowOK 565 98 := ⟨
  0x1139a522c9f8d853aa3afd2ec37e24fe27c5e8d6a30f0e2c0736a48191d068ad26014019b0cf604d2a4c5152c0ed240b3567c461bd3fadeff3b5b26d9a7270713bc462467c43f03b92b1caee7928cec30c3ff577a73f03609533937f693194a16b99f51a1331780280722b25bb6b286d6fd5c1536f2f247aa470d6d72210ae5f170038a999bf59a0bf438b0d2acddc0ad1b9ab09c91fadacfe970afb0ce4c049733d604889e631d4cb358082df9e4a23ab77e2a8198c9194d7feb4ed7a8e135e61ebc88fca2b35c04ec721dedff3cfe8a6ec9f7b2f4d5c708c39c8f7d2b0f002b, 0x12400044830001d0bc250008b000534349505c000000007cc5000000a4000003b61609045150000007c0004c000940000000000110003d1940029c0004400000170011b00029000132b43500000044df0013900000001910003b0001d0ac8914c1300025045754941d00000000000000007c250ec17000000002f000130000005c831641d04cc714cc13c4000000000000074e30013d7cc171944f2cc2b000110000004ce900000001cf0002507c3500000001b10004705c610000004c0013c000010f00000044001950752c000002504400000000009d1c4170000061400000111fd6100017074c71841300000000672cdaf000004942907c11000000003500000044000ec0004c1f000008cc6d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row566 : CompactRowOK 566 88 := ⟨
  0x33c46ed9db036ada0a8d34b73ba985d325c5ed54cd66526c086d4b3b0af515ad4f0707c5aa7fbb9687a3570030960501dd65c14e9cf1395095139d1a87ba914e8d6b86f79e48595ad718e52476ff99776ace4aab3c6b254b64d8ad1495459b0d4d8262c8f4d6fbf5916a4c5af5b8b5d60f6cc2408ed267895d6aefe18c23acebc6835cfdd05496bbeb38c8cd08ee9fc2307b776460ebc674e413843689b44d43c95f62cdcff6728a62e65539d79e935e182b567307077fafd3c74e999efd2c0db2d9fa66ef7c464ad43, 0x7241d39400694000002b044005d417000470ec002241f0001710c0004c00074000d4290444f000c5000fb094000004904c83000000447104c0005e0b04400001eb0005307d370002b07400000000bc0005c000001311c1d0008910d5d0ac000a42500000044131843b00095044358741f000000000011c007cc0010c000bc131acdf000110010d0f400001e70000022c003042f0444931c294041d000110003b164fb0000004c00094000741f0a40000223000171ac0004d3d0d44311c3b000170bc13544000018d7f40000025000000000022c0005c0007c671c53704c6504417000000000004400000000017f000d3000610000005c008b40052c0007400494001fc1f0000082467000008cc970a411, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row567 : CompactRowOK 567 91 := ⟨
  0x20adbe2b2d11794f21956a34b7ca997a48c2b67fb22ee853ce81eb054d03ef2dd9a50f1ed93930c8b7aed2b0d871998ffe28a12279c9865876e2c9a25f86fcea44f264de500829a0ddd302ff4f38ada30a40ee6aa98f849d95b96349f7dc2deefdfdfd612f27fd95549494ec9f5db79c502a2e6baa5d6784a3d7e18a88770da218d08703c07dc7de7d994fa02208c5aa61e20b558f11fbf12f01e719236978c1f79cfc1323d195858aaa96d0b23ed747e0cb11bd6113eeb841569a56e718863ff718efdab41a86366a4034dc09b218e73, 0x3b094130002b0441d0bc43224000d400164000000058411000a30001300000044002d425001070f40010d0f0002b04c110741761400001b1000c10000007c000004f3a40025db714c11000130a4000000000000000001256f094351b599194005d40079c0016413044170ac61000002b4006342905c0025400000000003d0ac113ec0000133000006ec00000000d489000000441d000003041f14c830003d454251c4000006b31c130d4000ac1768c00074000004f0000000017000000742f194130441f1b4002740018411000000015b77c1f04cb309417074000000004c007dc00000590747f0ac000004329d853141f82400044000000005c0004429000000bc00000a331c000000004c2500000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row568 : CompactRowOK 568 83 := ⟨
  0x86321ce28db2b6ac9d4184530cb946f52dc550887729cc006fd28970701628e1d907e1ff68d737a78947d8426e8f68abce961c71728855e45093629f4924e4067f9fb153017f1197afa3ee25f252a6ad5032b884e087589980893353947b5621daffa05eb578606c9592d25fefc1d438391c13f00ce1d3e37d344126ac1a2a9ba6e6757cbfb97c9af27d78287f06131a83c4e5fcc62041916b2be5dea5447403c4757c0e61f74853fe7ad4e4dbd0e812478d312cc5d5f53d71405855a625, 0x13044004cce505c0037c9782dd34e400044352d400124430740004c0005c0000000000530ec290742b000a704435704471c42f001f3000130003d000490001700089184000002f00013000291fc001b40011c132b400000000001138d3d0006b0a4d3094110010d00000000000006119c3d044004dc000003b00011165cd04c1720d2513c000a40004c1141c2b0001f000000003b074250017b25c7107d0f05c2b0756f4e4000000013c35044002fc00000000000052c13000250001f7dd1904c00000b50446b000000003d0ac3b0bc650000004c11000fb00013404007acdf0000000097000000746d000130441709400000004f4110741f10daf2b42f16400000000007f0460b0ada541c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row569 : CompactRowOK 569 93 := ⟨
  0x5f2e80015f4c4bf593ba988b34b3f0d819fa431e1971be0e53ee7fb7cf613f8071e82607cc5026b3616b4ed4f14264ccd493e7f9b2c2861e7385175461dffab7d7acc7a50a15bb3c78d5bdf4484745dc3c738624a699e9b1a6e01b7a2898ceb72dfcc5d393a9016fcc159b77d8c265b62e6249a995b7df64839e2bd89d5c1e9ba26ea4c974fd5b587efa897f6d6d8100f97244a8b008b22d5b896027bbca9976ed9590c8f9ffdd677c633dc2b0cfd9a0e0ba5f332eded0954442611bf22b929e1eea1366d947393a308e7c96ce19286915f42290f3, 0x8e40031c2904c2f00000000002d40013c47044001b43d07c2505c11000a368c9d04c00000170000038c000a4000001d20c110bc7f000354641704c007241d37cad000fb07c170021d5bc00000130002b0000019400000bf0001d04400000250001f2cc1100029124130000000000574001641f000110002f11c2b1841714ddf22c00000000740005c00000110bc1307c0045623044e3000000016164435001b7000000a400000000001704c00000110748300000000bf0002b0000004c117ac170003b73c11000000001f0ac53000000bc490000000061000950003b0a411000130003d0001d6ecad0007f00025000290001313c000001f000005ec000002f0948905c9d000008cc1128c00000130440000239, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row570 : CompactRowOK 570 96 := ⟨
  0x3e575e8210b7d65cc334b8c2be538468976ea3dd03c457ffdb4c59745a16499cf430c3c5bf4410fb52f27cfd19119a92a1e046b80cd260e96e3ede8d467973a3f1d0c65779741331f5039897b4125d545c10f305b2eaf950f9502ca544d60e10f66e72718c9da6020a13aeb692aa0cb189c43a3bf48f3362919d43c7b307c93c17ce5c4cefc74c57d81f7549aa76246c6cb51040fc92f221919d84b08c362af95837dce658cbdc46cde31bb7ec5d3d7c3beb127ec37d319e428af75cecc0be0088eec07b972a8ebb2626ff8732cbeaf3938c939eb82ce263e921b961, 0x7c3b194490012500035000001ac1709400000000000000029000000000004c2b0003500011000ad0f4000000007c2f25c1314c8b0ac0056e1d04c17000110001d001b1000000013964400000130000005c000a4110940014cef05ce3000000003d000651c507000130000037c490454b0006b11c1122c000a40005da5001f7000000000007d0f000a700013044a30000005d6f07c00000003ec2b5ec0034c3507400044130005359c3b000000ac002245905c000440004c0010c000000000025001330011b0ec0000000074c7000110000000067124000ac0029c6128c177cc00094003941100151000000000007c110a400074176340000000000473a59905cb500029000000d411184130004f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row571 : CompactRowOK 571 84 := ⟨
  0x63e7a64cb3c7bd1bd9df154261fafc195c10f48dcaa4e143f0ae39d82ce057ccb6dc45e56ff2ede1df8543aa9ac4841f2306acb46ac6e2585871fba0778733de528de0a91d2959c6851db69c566d38b5f45b4097d7b6c5af395bd4e57b6d028446956dec4a8eacbdc1d31b09f122e71f4cdeeba49b4909e079dd9e88bb804fa772aa73644feb8f8b60e789c1f33ab5e18f43f359f588530e34255e20985a758fd8bca007d697ee51f93f8c7d4180f627c0147fe36d74979ff14a9f2aafdf3b33b, 0x8ec1d000130002b05c110000007c3b0000014c11000001940000000000000003d000136dc0013c8919c00044001c48b0a5371ac00001af7f453074114351b0940025cb30bc000ac3b4cc000004304c00614250444705c1f04c670f42b2fdc131400000000741f0008904c000a4a30000013c2f0455b05c3500000000fb000000001d0001104c000002f000000001104c000d41f38c00000000ac00000005fc00000ef274590458d0000004c253044305c1f000003948b044ad0751911c134f40034dcd04d3700000000000006d164170001d000110ac13000000000007e2d0941313c00184000000000000574000001127417095673ec000002f5ec0005c1d0442b1b4495d400001150a41f075df04c000bc3500061, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row572 : CompactRowOK 572 98 := ⟨
  0xbdcc796f9d4b33603ca4104ffa588307b1a4a27be585a643bdb574954aeca553a6442608d750d70930f8df246f3ac4957449075559f2bec8a070992d025f4943397bf173b86bdd5e5ecae838080d323ef83cbd0f595c58bd64cfa9ac8458765d383534a59167f80b0e82d6a255657fec9e98fe232904ae75c037567c5d12303a881ba5e5229f26f037d1c46c9e509b64e820c7fb06ea0d9e6bee43dd4928777e534f890d32acf3eaa76bffcdf608d11767870ef93c6fbc722cdfc05a125a3c56842bacaac0aedb9661ec3400c1e8644605982bdde634a15d1bf3496d02a4b5abf, 0x9400044000000005d51044e5000001644900053001257f40022400000000001d07c0000000000171c5d3435bb04c1f00011000000940000013000000bc174f40000000000250000005c00000003046b0007f0441300000000430001f0000005c0014cc504c0022c000a42f0446700223274000001d000d3000430ac00044290001704c00000b379c0007c17001b1074b528c0000000000000000022400000250ec000000004c0020cc105c110002f00025584000441f000130740027400000496bc133c4000754b37c001c400044003ec000000004c2513c470003b00000044000a400000ef044e51ac000013304d010746d0bc000ec115fc3d000950001107c6773c0000000000e904c000763963400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row573 : CompactRowOK 573 87 := ⟨
  0x5911a99e08da5ff9377a6f7d42d73d84287e65cb38645070d2d5fba07f358ee621f7f93cd0ed560c122d9846d9ff9bb304c34556d2805f159113f3198de53626b649be94384b0fa426e8e20062eed20c09e47b07a5f91adf278cdeff12232560e9091fd297025894d3493640e0cb170d9d6b4d85ca63d3237e34dbcbd9e5dfd76fa8e152dd052dc90bc3e1572941937e16d7b0dc1dcc483ae0dfb8be9b48d5908760ebaf136eb690c524479c56a9fa34d67fe531e0ddbdf01c5bfeb2ff5dcddb163e15ca4843da9, 0x1390006500029000000021d000c513d5d0001700011000000d42904c117dc1738c2b0001d41c5910c1f0000000013074000d46513c130ec2f001c9000000943d56d750000007c00000000ac00044890006704c0005c29404002fc710010f0446105e23824000d41128c0000000000c54543b0001f09400044007cc95000000bc132b41707c0000000000430ac00000610002934c6500139044170f4004357f07c001241300097165250942f464001fc001b400000002fc13000170018d7040046c110bc006ec65000110001d0d4000000000013644470001d044005440014c000003b0001700000000001fc00001fd04c000f4110001d5d53d11ce305c00164000001d0002b05c0007c113c4491ae3b00000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row574 : CompactRowOK 574 92 := ⟨
  0x5ed52cf651e792dfb048cbf1ee125922b24e87e9b84b7819d4f590dfa08e64981dad28109adc2ed9dc9e574adaf6d41d8f0c7c253bc446af0501b75ee90b0cf6b215e53a5bbf3c3e72f14ce63ec12406522e2830640ecc700719fd3da0d111e02b69718504f6bc8db3db51134110afa366f82ebb43e4e46bf944cb7ede0bce6007fee3d1908ee800bd8b5ae853d995febbf33b59f886e1c104c8c2dcec2dd97b4bd5923665fd5b249d68482838d728fe7260f2d3245db11b4703af49055e61c624909e462d9e1b295e96ef4f03e45e7b8c124f, 0x1104c0029c350006d0adb10001739400274000001f22c4304400000000a4000bc001c400000250001111c000001300000000006dde7074000d4000000040495124c768c1d0002b00000044000000043c1f04c3d38cc17cc17044000003b0006b124000bc13000672b5670941d0ac0000000000b5001370001713c000014b82c00001910000000013000ef0000005c4704429000590001d05c0000035000000941104c000a44907c110f4000000011c1d00000000000008305c1137c2f000130ac00000110962d22400000000000005c130001107c65094430000004c1d28c8b000000a400000000f4007ac2f45413000618cc1729c115740010c251ac675fc2b07c000f4000001d04c004dc1143400000b304c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row575 : CompactRowOK 575 93 := ⟨
  0x294d788c6f87cb70d8f8de08d5ceee26a348706fad1fcd7edd322b27d7d30fde88e0a525fdac93a0e11a8e1f901673476011ce4ec10a24527d2b0b7a80a1deb5a3e4828960962229eb48facc65275c8a69f0686ced9d63fa0b921c7876da7c67eba7bf50078e2b39c8b28a9be68a0b5f8829c15057e1b193890f267afc7bdfade01b28be41ecea70ea57f564102278937c306c3ea603bc53b39bdcf5e48b678450d33bcf7842c40866ce7e15c74f619efb50b5aa7c05ad432d66f1a1b0bf22b6557a09d84b09c4ccbeb1f8196490eeeee2469814c89, 0xd30000011c000001107c000000056c00000df0ac00000a30001f0007158417000110d443000000012504c25000000a42f00175000000001100199000f10001700000074132543b31c0005cad22c130ac110740077c59000bf044000bc000006d05c0007c2b184003ec47000530d40074c1141c002250d0000004c000a4000f40010c000941338c0004400000170ac0022c000000007551404000003d07c00000110002969400000001fc0019c1739400000130440046c000a4b504c1f0009d43daf0000005dcd1b5f734c11000130000004400000130000000000000e920c293ec000000037c0004c00000110d5910961d05c290003d0001d0bc1100000001991640010c1731c00274000ec1319c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row576 : CompactRowOK 576 86 := ⟨
  0x2b182f4457013f726606340068e2133c0a1ce588e83779fc4a1cdef2b15180751d6a6cbaee4e7c9d67c89951c231079f685931b65e31b08e604e3d6c2a3bf8096c0fb96e91129f13f19a46b3bf8426f9f483ee7daa96ad27836b93383844177e2701e5d5fa083adca6ae14a6f5294d619ea5cefdfa45a62521ded7d193e3785739bbf1ed12e373e1c07b12d6a7a75af27fa6a7a2ca997bd0606e2e67bdbc89fecbed23322e6000804567a6c7ca74a2abc38b169e48fd9a58a7737d1e0cd3d11bd4a44f35095, 0x11d01044007042961400044a70ac000001d0951905c0004c4f000000003d0000005c0009449000350001322400074000001f04c1100000000000743d046230001f37c17000130008b1240014c2b4e4001c4000004331c2900025304000016104c0000000044000000011c0000011165c90bc53000350ac00000e505c0004c00000006dc1704c111b42b07ca31fc35075fd5ec3d00000045eb0001f000176440004c004dc0000000000007dc003a411000002fd3d044c10742904c00000000005319c255741f05c830000079c0022c11000970746b13c1345435001bb0003b044000bd3907c0039411000130010d000590ac0010c000a4000bc110ecf129c170000004c2b1fd6f000170000073c0007c1100043, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row577 : CompactRowOK 577 93 := ⟨
  0x4e9d5b315ef86bd534986606cb14a1f64794ff668d255bd4e7f860a6d998f746fd83944491b041e39f2a1b22514cb7d8d6bb86b62efc91e3ce9bfc4bd5e3c73c39b2499baf71eeaa76ccf30aeeb7af26e5f138145cac03af601d387e715311834dc5693f273143354b54332ea2563ac442a8bd4a75c0dc1fd94fd5bc23546e644d084109dff9b35ff9620611496593ec586d3aaee85bf2f5c0d2fff650f8d5f21086b8d2d92104be0dda10bf3b3c47f0f9e771e8c3c0cceecb1a17874f8eab8162c9f2f1b212b582927c1842c21d4a41deabd29787b, 0x241000df00000124e9094176c400000000d4610741105c000000000025000290010f11c003ec536341300000000002cc2b04c0020c0013c11001af4f4d30ec1d000430006500035044000001d04c170440025c25000000000005c0013c9504c00404000000007c00044000a5850ac0012400194250ec1d0000000000000000008b07c130002500000000a700167000c50443b000004642b0bc0005c53000130740043dc125429000250002b8b4001b41f04417000002fc001c4000001d4cc00000000443d1ac0014c000443b00000000000021d05c0004c00044a70bc3500233044890001d0ec133a57b07c0011ce320c0000017001a31ac35002095440052c00000138e46534c000a40004c000001d000ad04400095b7, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row578 : CompactRowOK 578 93 := ⟨
  0x6d91172a51adbcc98c7dab813f5371e198f4cdd45669c5363239c250e4752473414228d79e7fa1ca1d20f7f6661138bed7d48f2f97d169275bb549d49430c7921defbde94f60d2c1f27fbbc5e4dd01004a3ccab245c43df5e361fe0ae17a80ad675f6c1484b9bc40723899598a0ffbc252eabb467adb390d336af06f2fa94b24970b3e76fd4b5c31a8c86a8074cd5b2bb795ed3eb7b28f044d00b63fb7bdc1b27c4693b872cec50df0f387a3270088d07888b3750541682ca787bf9e0c854adc783badeeec096c38292f6b2bf7bfe77a51f58a3e6fb, 0x4f0003d0001d394170bc0010c001c58504c0025c0000083000002cc002541f0f51b0001114c0013c9d05c0004c1f37c1d001610006d2d4c5000000016f0441300017404ef0000004c001fc00000ad2240000000000110001307c3d3043b0d40005c0029c00000000942910c0000000184490009d04c1d0441f0d4254e4290006500017000a3000005ec000002b05c110002f00000315b10000004c0016425000008b40007c000001100000000130d417094712fc130002904467001010021d044000000005c352cc130742b000434cc170440020c2f0001d7240000000824000a41f000000004f000000440019c2f00000044000ac00000000d40022c0004c4973400000000023b0941111c4f10c00000650010f46489, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row579 : CompactRowOK 579 86 := ⟨
  0x6a4fb850d410703c834cbec7280b983476af9d507f27b287917c3306f03f21c5e3a02410b9ff485bab636d84521e71a4ced9e2b0f1bff7dd5633254578eabd726dd29ad1b9a69a9bbd54615a37e2732ae47f345b2f40c2331875a09a40dc3f8bcf6a26d2422e4c5ace027fdc0292f05684d9420d792a38a7272330a828343c23e35040caff27dba7e9e7f5b94e679118439ef30756489f36ee5e4b6ee36c98600ba5d7da639df6f7bf05eb65360e0dceca8e714b4cb20789b02ccf3c06d138f99e0a0f56ebd, 0x20b00000164b3000003a43b0014b88c170001d184470a400001bb7ac1104c970000007c112541300000001fd0d459074000000019c000002504c7105c002741f00013001a50015b4cc000f411000001240005c1110c001b41d19425000170003b0006b0000019c000f4000002561413184001c40010c000001311c1f0440074ddf6641d0440000000001f30a40029c0007507000350442b0003b5fc0000101044610011b0f4130001f0000022cbf04413434b313d510011530449074000000011c6d04c0014c1f044000bc0000011000000002b2741d00000000001fd7b0d40038c170740004400000000006514c000a4000000007c0028c1105e0b09461000110740004c594f4b30003b0002500107045670ac00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row580 : CompactRowOK 580 97 := ⟨
  0x2341037a934781aa8ff854668f23af985667d9e593adb78abaebc3bb43d4a57582ad2c7dd5bbe51263c057bf03fbea1967c8bff44de0ab9e293a66b7616dd71d328464466fc7ddc28ceaf17e6aa8b540bd460fa645e55b8e35f410f45a0c52a28c04553d67681337f99550c24ec74782698c0860cbe6daec6048621143d5ec337a6ab5a346b9e81380c7ba6d169a52b1262a404d9dd14fdab57be114bb2a6d9b977dcdf967579e947bee7093e4f44fcdcaee362a262b4aa8b91e95e18725af61c3fad2cf0958167cc9f93aafef444cc4564962e6186253be87e6a9099c7993, 0x10d6100017194130019107dfd2744f000170bc1107400184000001379c00000000004304c0005c000a400000000000073d990001113c1f000e30002b000000f400000c50000007c171b4000d411000530a4133bc0000000000004cc3d0008b000000941100000000a72d413000e50000007c172240007400000c7000670440056c2f0ecdf000d34f4000a40000011000130740005c000d4000942f000000a41f0740004c00824000440045417001bb0d43d3a40005cf10acc12b41f00013704000000000000044138cc1d494a30016f000000014b000110003b04c000bc47000111240000000074000000007c170f4000444f002395fc0041c111fc350000004c294655d0000088c110ac00000ad0001d00000000e30a41f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row581 : CompactRowOK 581 95 := ⟨
  0x1dae1d834bc83968b1124e5cfcddd0ae895b8d890b2b9b6c998ce9365cc7665c4c4e49830b73a9bbc96284eede58b1b848b5de07824d159104cc430354a9c37858f8e72e43c4349710dadacb32b7ff9c2060921fbb339c08a6635f423f5e05ba33db377acb82f0aecfacef92dd50843604b69f1b9e8ee1ec86c1a08d663a6a78bede45022635c512e9c16f613a9ae8698b1b6c2fa1c6b6096bf5e59e7ea21113c599d9538a85cd22ee5a8b51f7f2fd036d271d5d77010c8a0c939e80f8feb858ea673d01aa03139070dcdf5cb70be07e5569cd636baebe0f24dd3, 0x13c13164006dc000004346c1f0000004400194000ec0005c000ac000007f0002531c170a40072411000430000004c350009525c2f00013044d3001677cd250001720c0000000000000001307447000000000073400094b51641d0440052c000a4000008904c1f000e3044002740004c001941d4dc530942f05c953a43525e2d31c1d0440005cb30000004400000000000007c005fc001fc00000290001d00000664110001300000000000ac0009400000005d400000c104c000000005c4f8cc0082c00000170000000043044000006b04c0004400164000010f0ec1f05c00124a77dc11000170ac003a41f14c1300000000000002588c138ec000d5330446105c1d634492d4000010d2540000097904000ac130003b, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row582 : CompactRowOK 582 82 := ⟨
  0x5c6dad799d0e0d0400bdba8677873bbc81d4687c6f91cf1f6ad494b256ef17d2c9b485c7fc5d5a5c9c19562817a03d0c406fb638252f92c132dc7ef0123e8739fb1b15ff776c1c64337b0e3a543da5a24e6ed9a65e64202d420e1a8ab3c655292c61c895138d8b4903ad541ce8c152821b1ad4a1420053dd969a3c3bcd76be370d9c97a87bf39ce461ab7463a777c9e4b192a6465c330ecc7850b85ab6d769f9536d53c4567dc1d9d87a389c080ba5ba9c1f0d40b50dbb7eb9115b465, 0x2f0008b0001d0001100115000000a4000ac890002505c1113c3b000a700000044001ad3d5746d1c40004c0038c2f000111241305c43094000442b68c3d075010000041c2f2d55b000293143505c1f001990000034c6b05c000000007c710000004400000e500000044130002505c000ec296bca30007f0f40007c0000025000650001d275eb0002f22d37000170001d000110003d6dc8904c110004973c0004c25184bf0001f20cc50001105c6513c000441f30400404d305dd304c001240028d070001172453000f10ac0004c0011c00395df00000094df0000005c11000000001f0000000083094130003d14d7f000172d4130ac00000000bc290001f074670017568c00000000000000011074130009511c1146c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row583 : CompactRowOK 583 91 := ⟨
  0x1431ffd44d7a75e4f55b476e2caaae6bd453cc5aa1de7c1dedecb0b6aba83eaa64d35352708a270e4a74f9b7a43152e268a9d35d4becb5e88a708aae5134fa304f2714239c6f27d8e2694ee3fd61e9bf38527993ab085c89bb9018c85f7241eda0ae07933af35f09ec0284e7317e1c7d1cade3b966b4e3150e3eff30e143f5e26f7f90e9926b54f6623f0e91378d6ca65237c8c3d2f20ee9cf6f86f7a56e36323496eda39dc03d6661499850faf9e84bf4a24c9a2e3c7af66f8751d6d52d88d8f2da39b8b6500285fd0d7f11471dc18bb53, 0x70497000170953704c29000e90443d0004904c6d59c7f0002b19c0005c2911c000015100000044000000016400000c73bcb500000000000000022c2f0741704c4307c000a4a3000111b41d000008245363539000711643b0a4000001338cb3000110004704c35000170000034c1f044251ac000000004400000490001f0bc1310c004543d000000013305c65000000741104ca3094a70ac00395f704c00074bf0006100000000006940007c000ac170bc0019c35000000001300000045bb195cd0000005c000740004c470947f0a400494956c40007c000000004400094007cc0010e3904c35001190002b04447000170002f00000000000000000000000005bc000ec11574003951504c290006b0001763400404000f4ef, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row584 : CompactRowOK 584 92 := ⟨
  0x8ea9a2ca0a84832ddbe4983593eff46c0402b784455b50b0bdcd6b18c5aac812a427b0d13db13a4ffcc7f0618cbc91d71afc306bb44086af31542e9b4ee6a537166276cf8dc45755ba8c1e1dd226cde139c436b3adc93b0b0c66aec6464c9749bdbd7ee4e8bd56bba08b183dc4b68fea051de45d19403ba7069a78597a0ecb81d46043325e86dfa664bcfcc10a6fbf83c81722c3317f7d17ead6c7de577dc1dfbe18f19574c2737ccd2fa7ca8b98564c11858e1bf8ab1cea6cdf8889fa227384c3f1acd75cab7e15d1ef9a73ed3e4851c215f73, 0x13044000001f56d0705c2b00049164001c461614294dc000940004d0f0003b0001114c0004c00000671fc1752c2f0000007c000002b00000044002fc00000ad00000001612cc000761d0455179c17094c537c1d001a51ae2d0000004c0000000045390a4000007f0001182c0005cef07400000131240005c110001d00071000d33ec000000010c130000007c950003b00011001c12fc000741707c1111c008cc000001310c000000020c130d48b0ac00044000004f07c000941700067000130001d0ace507c352d4000941152c001b41700000000000023946413000170440011c7f04e3b34c000000064400000000000005c110009d001390746159c0028c000f42b73e4141c4300000000110000000017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row585 : CompactRowOK 585 93 := ⟨
  0x3ff2ebad821e674e51135d14b3fb5f3c8cb8c250e87a3bfe72f9be681b08fdc75403a3c8387adfb0ba3e10bd31e87842dd9b7f9ca59796eca7739b2d7163bf374ae155c5b702ce0ee00c03e52b76835c4b8795d4ac7085583964402bcb129e2aa6a6a7785357b3928e2939a90bfbc8b1428d18ea51beacb0e436c344913ca0cc70bfd2ea7607754a8cdde20158035da0fba13cd0a844366f2b9e9b2f30cd81e378b69f3816dbb6d4683dc1ea000ee018694d84f4ab37efb43cee4c7d10ead787b774f0aedeecc260b55a896c013b8ed84159cc14fc3f, 0x441d0000000013254000ec1719c1f00000194000bdd318497000130000000000000132b400000001640005c1d0ac00000b3044136ec490000007c000002931c003bc6505c0004425001cd0001105c53000007f40010c1d07c25000000018d0ec9713c170a400454000000005c0041c0000061044536146b09400044593a41d000005841f1fc1313d75000000001d04c0020c1f00000000a70d4000000031c2919c0004c000448922c594cc0004c113c4000bcc10ec0010cc50740038c470f411000254dc0014c11000005743500000000670ac1d494113ec130002907c006640007413000008ec001c4170000007dc90009705c000bc000442500000000e546c61000d30000000000124000740000209044834e46b05c000000000000, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row586 : CompactRowOK 586 90 := ⟨
  0x9b00cee18513c45bcf363565651f7f3f299178d91e27174f27103e9f2168282a0ccdf315249c2419dd890f85df290c1bbfb96d56bcf76f0c08003110d1afd609d2b479edaf4d56ea0289d3bfa8a585dd3b14a19282c5db22892d6d0f9ada35280ed87c558a86abb13b7e69bc0a463c34304b866eec2976fa03dcf709c9fde08b07a597f4bb1090c5b5bdede77564067f488893052a9a57fc9acd0efd316e0bfc072cbc004bc30d546d79db3298bc0be45382721508000fa33e4516a26761e77c6418ee135de1c60ee6fa58cc74b3c3, 0x2554400044000bc000ec110a41704c2518400614000d4136bd0d0002f0000014c00001f70000013c1f000000000005c000ac2504400000710001700191001190022d0001307c2b0a4000bc110001341c8b2b57b04400000170007f0ec000005900000000000002504c1d0442905d5b5bc1f00000000f152c0004cef04400000000a40004c110001d0f4bf001a373c17000000d41d04c002550d00061045512d4000bcdf28c3d19400000c10ac110941d04c00314000000000000001eb13c00000001ac00000110000000000000130000000017000001fc1322c1d0000019c950d4000002500011002090acf177d1b04c0028c00000970441f0d4006443d0442b0000004c000ec1f094a704c710001d1fc2f05c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row587 : CompactRowOK 587 92 := ⟨
  0x16ea31c26aef67d9befa9c6b2ab54b285d5b6ce8bf7f814a17f73213836efc661ee762b43d7f3e3d97b1e91765e42c3c13a12d2f8ae524ecbc9f893a68d2893d02e42085ffc6c37559d9d3d10b31c28b68315bea37c008bd2f3385aaf2d8b672e6fee1c4b4efec2ec765d62021f7e36017c7205dace280f38530c4a8f8547329a89654086c471d709659db5af6b9734645a3006fdcfaa8aa2b8c5418e4ffd4358d18150ebd6190b93068065d04fdbff50693db536af687ed0b73c535d0c819eb2df858f3ce928781a58cfcfb1832d4e44720174f, 0x92c114f425001fd00017000003ec1f000490006b0bc0082c0013c000001f000530f46504c000742b0ec6700000001331b4111262d2b40000000094007cc00000130f5a3000430000031c0004561000c10013700000000830a40004425000000000005c130002b07c000001d000001845300185000111641f0001d3a43d044000ec136c40074e3343447000000001188c172d4130a4000740014c3d1b43b04c4900061000004e443044000017b000c1705e704417000001fc0025cc50a56f464f1074890023905c2f34c590001d1b4df0001704c000000013c25000002b400045b70bc6b12400000a705c003a4000001f0443b000000002904400000000d42507e4104c0069400000b3000110a4000ac00000250020b0001738c000000000013, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row588 : CompactRowOK 588 95 := ⟨
  0x11f2847435801a51425c1c657f6c697a7c31813475853254d8e294a5e230268ae3e5e193270266cee84f40d73e696c073eb74f54e39cb5703aaf1db4805223e339855bf6ad1e2b0bd7421e75f8620625b95a18dbc75edf6f43d56301a60b7f7b0202687223745ca7e07d61c4a737761f050e6f712d5f1cdb173ff3cff6eadcf0fa447cac12dc5b42b6d0fc7ac8e575956eef7cb340af46ff81a3a27e79e8367e8b71eaac2bb5909eb7c13ab3f35be2da72686fb469ba00bc0e4dc51f0fdf39c296fd9e1555eac86f27e66a6617566016f7318041a1eb3a12bf1247, 0x740000013000110ec000f400000002b4ef11d3d0001357400274000740000071044bf001190940007c350001d7240056c1104d1519c0007c00044b304c00395250d40000000074256450f0440005c000001146c000005904c1700000000000ec2900067000430ac00001cd000170001d04c970bcb50000011c3b044000ac1d07c00000df00029000000bc0004c0007c0000061000000000005c000001300000000000000010cc7000e90453d6941f2740068d752b4c50002f0ac0000000000001c4290447f0023b001330010f044003ec1d00000000000f4000001f05c1114c1300000000251b4650010d2240020c0004c179061d044ef000f104c1d0bc11124001fc970001f0ec000000004c4f001070a40005c11, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row589 : CompactRowOK 589 96 := ⟨
  0x844dbb87a1ce86d434e1d4a50134fe42ca1ae5fb220aeea687e845f77e86e07342373a45434fe09664ec481e419860164f5946c947662765f2e7d2dad374f298e1415dd26946469819a7474dd4882f404d1dc4aea74c7e7a8c156b62e3288ab883150c525eb4ef930a066582b67f669d9fe2a3ac386caa88f52353a75cf636db2e351b874895589f44179c2d1b70617d2ff0588c5c06392a6e285226a393b9ff20eac5e00aa3e2e4ebc0dbaeb76a1bac7131a547fd6c7af4a839388a7078a59a56155fcecb0afef1c96736563ba6a2632f571864afcab39433a4ddc2f1, 0x13000e900000094000002b0edd30443510d6100011094a30f400000170000000000000007041105c000741f04d3911c00000000002959c1d00000000000002f000000d40019d4b00017000000000010cef0f50d00011000000d429000170440004c0068ca31840013e3304d7f1b537094001240019d0704400274005441d04c170942f0ac0004c1105c00000000d4a70440038c005bc61000000adf700000000c14641f000950001d000297f40031cdf10c0004c3b0950f0440073c0004c59000000ac004f4000f400001c9000174941d0001146c001b4000ac130d4890006b29e1d3a40052c00000002b4130948b0ec7100000044130015d000000000000000000000ac00000170000007c110000005c831ac001640092c00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row590 : CompactRowOK 590 87 := ⟨
  0x37ddd855821e62185b752e38d5eda4537908b3ae4e5f7786bd1e9e306c34508422e0a023f9de86a2866704a7e42bc5174d96cffbcf30096eb09b4dc212693e3d1b121742b38bc771996f9739a22b2b1fc34ce9ce43e9549d435b5edb3e99f392264be4d8bb1eb539dc4cb0a05ee4e02e327274dca3ed087a3fc8c7652c72fffae486ca9c3b7f78c352e7bcedd760f084d05f456f4134b79bb6f43fdbb3791cfb5061a9cdb157253a9af1a666e984a02fd62749a9215c5588dd6d35079ea5930e2d3b15a76444b0ea5, 0x1fc1111deb5442504c11000170d4006958d000002fc1710c1d000110000007ddf0000000013000000d4000ec25000135ec0013c2f0740020ca30ac11194000003d46c1d1c400224000001f0000005c000000000011000000000005c130001d8cc6b094951840029c1f11c290000000000000250d400001670bc17164000440004c006ec0004497000006bc53274ef05c130006b044f10003d0011505c00000e50002b0001f0a4590d63925400044000000005cc700083044a70a4b3664000010d074005fc0000000000ad0940025c1f04dcd05ca30000041c43001a50942b0a400000130007104467074000001307c000003b000170007f1b400164651241109400000000001d0001300000224b3044000941d11d3713ce919c13, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row591 : CompactRowOK 591 96 := ⟨
  0xfb07f26dcd87f4db6656e193d73707c23a911f715990e9712c5cd1eb1bced8bd2b3ae300e8340257467e1a76f86d4b6a2ea478f17507723bb4a6b2ad23e769ead9b35f36049433bf4fb6d64876311f53d171205bc78c93db266e672d63705127b181dedd90c7688a3ab1a154d98715efd98f0f6f52165e6d7a6fa6b8d1a044f8bf04e0aa05bc790de614465e73a3b56ec82ce59b3cb5e7d8bfdeb9a01d67df3ed3a04f1136058f3fe23d358ffc03973b9fcc53ebe93513a89af66198f90241346a1e41b7562b15b110ccb8ba404a526dcbd959fc2abd75698c4c2c7d55, 0xac0005c0028c0043c000440007c000bc000a411000000000000000000000000013c1d0001305cdf1243b07c110000000089000005d4002d453000c1000116bc1349400194000441700000124000a4134e4d31fc2b0001107d3d0000005c11164f10ec0025400074002fc0004c355bc0063400194134046d000007cc0005c0000161000000000004c001650f000b5185b71242b07c83000000000000000000000003d04c000010d000171ac0014c298ee1d00000000c704425074c546c1105c00000000a4470000004c1d56c2500151045e7000650d4f114c00044000bc3d10c000001704c00904470000038c2905c1f09400074006c49504c890ac3d124df04c000001105c65000000441f0ec1d0001322c0000000000000000000061, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row592 : CompactRowOK 592 93 := ⟨
  0x2465ab05f820f138e6283bcff607f728fcd50a2df7f70b753b826e9a60b33188d52195a1b5ccdbdd9414705086883ef429a205ccf0fc2d52e5a24565dc6e83fde25f32e3dbc9588fc0b4e47ec65f77948ce9fc7608aac472e490d3551c449e3add309f927fca7ea3c8d639ddeb035bcf09f3d8c7e25280aaef089c98dad3d80428573336b3646865fee335b64933b8cfff07b3a30a4b52b9981a842d4a4c7840c9efbb8cf951e04f8bac71e95c7d76ee0ce1a605d75676afc7d8d89610d1791b6661be9973ed0baaa482afdf1e88efaf8c30b94ab817b, 0x124430bc1173c250010d0a5990004704ca705c00634110000004c2f07c0004400394430000088c008241d07c6d00011000ad0001704c830f400001d300025000000000059c0004c110000005c0000013000350001d7341f0a44f00061000110001310c000000034c11000670ac59074a30000007c4705c0046400000000017514c002b42500000000000001700000000118e400000291b4000441d77d370000007c133ec000001d6c42514c000ac1752c9507c11274000003b0001731400000000441d16400000000000013c714059900000000490ac000001305c0009400000001fc000bc00185c900013074008b40020c0043c29001390001156c0011c9d0006768c004f413000ef0443b43400000170be4b3c4e313c4900017, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row593 : CompactRowOK 593 98 := ⟨
  0x365308028b5cd5f04ba7259a65e05d8a674b5bba553fac6f9090f1659a6c9ca98397eb68a21485208c5113ba21f35648594ee0558e5e3e48f48b2f2dbd9c617ab2cfe6f672edd25605c31ae1763939dc77055aadfa9049a206dd34da730faaa77586a6d6cb6688c57d3b6b72a3f11d3a7721e2e11d101b84e12df27b1c311c86e307ecddb838b7ac2bd6241f0d6125a4cd6b20bd89dfbf060c093906628dc58fddbfacc82886d8ba73c1ca08cb4ba08010325764a15575c4a8399bdc2e079ffb000846672f2fa1ef83a3e6aa063f52663976743638616b5fe22fffc8d14257458453, 0x251000000001364411074000ac0004c117f62300000000d305c000003500000000110f4000008b0003b0a41300025304000014b0000005c1f0002f4941309400044000000004d6107c470006d0001d5fe0b0bc0020c530001304400074c500000000173a41f00000000115ec0013c00000df0001307c006355d0749d05cd314c2f0001100017000618e42b000110000004ca300083000000002504c97044008ec00074000001773c0009400000000001d000110d4000000000000000113141f000710bc00000290000010c000001f04c000f400044e329c000001d0a41743c4f00000194007dc000d41700013044000002b11c001241d1c47f07c0004c11002090941d04400000ad000000f4b5000bf20e4b184470441300000001850bc00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row594 : CompactRowOK 594 93 := ⟨
  0x444c1c8ed2c633ef6b87068a0223baf65f1bc72105e87222263a0a1e9db3fdb088d65ac2d8f20ab857eb7d5445a59eb0731e6080b19e89dfdc42b42c520696e9a175017f4dff69a903feae62d3a5342a2f7e73b6df1df754d0bac984f5e4282a535d6a59a2b9bae4e71acc36ef710d0b6c55f80efbd5c306a19f2fc13506bb4c8b4415d3320ab860c6c80546cffaddfb580f6b41603028fcd6c2075356b4be464f173755b77642868c7ca581e64049c27357cb8573ac16bc28f01899c2a584b345527a7d324a6d18589e6013fb4830155984d24b763c1, 0x1700101000a707c3b0001759c1d044000008b0d400000250000066429000170ac001ac1f14cdf0000005deb0d4110002900000164006ec13000470001143c00000b5000110000004c2b000b30000007c9704c000006b045a55d43b000250f4177240004e1d2559110c000bc17000002240000000394354cc007041f18539304250002f19400274000442b000000463b000000951b0000022c0025c530002b545d30000004d5d074290000020c170bd5b07467000130000031c000000004400000fb14c3505c000000010c00904290001d044134540007c000441300000464000a5f30001f000170000010c250014b1adaf0f42f000000001d000e30022300000000110002b00029044ef0013377c3504c1713c00000000ac00, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row595 : CompactRowOK 595 103 := ⟨
  0x773e9c297559705e054376e7f7b3510212cc9a4cb518b8242e9d058a07ec03151647c4c2e12ef41609ead95f952baec6343fca76d7a93e97416e67a1ae271652c5413981b3eaf39200213d96cae60cabfd1c542b6d980e17d45c0b08af3f7d4e1274539581fc321f0e0fa95e77cca8cb4d8cff8a9ff9b8e37f1f1c76c76b1e14d4e9a83f45316ed08fdbd1d4c486f2f61eabe31ac26a40e6a917a02bf86182c1c0e040e1df7f2c7afe4c7c62929871b89bd727f736e5c96bcd69405db841087eff156920c2f539f8a5b1cd76d2823b132661619ad8781ee04a90472acea3df84edf1f95c21be7620d8823c3ef2b, 0x1e70441d82c0011d914f4000001307c1d0001105c000000013c1100000254005442b43c291fc0004c170f4110bcb3000000000000017000294555b04c000008b000000000004400094001b400000006140000097000130ec000bc113bc000002b0007f0000004400000711ac5305c47734f10d4130a4000001f0000004c111b4000740022c3d194830003510c11000000ec53000000440000029000000ac2f6bc253940007c000001300000254110001300025314000bd0d31c1700000000110004907ce904c00000000016f10c130010107c6111c1d0941113c000008900000000000740025c000006d16400000000000005c0000095000110f40000017000000017b000131ac0020db70d41d2b40028c110a4170025100047, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row596 : CompactRowOK 596 85 := ⟨
  0xb0412042899cbec38a5722f5e063c5960657ee72e4942d55a8f4bbe1061ca2bc9abc877ae3c9ba97975a569972f6a1f9e5ac70cfb335b8824257915383dca10c5fbc5947806d0b29562340e3a7682e0d89a96022ac8883b737119d1a463c0a27efcb57a54838babd733dcb41281ecc9163f8af1ec996c8a7b9e2b924c6bab9176fba94c5cb24ae47303e21dd344ea7dcd9bbec0b7c61ae4576f4c6f626ee2b49f426efa7547d36cc23658897c28e7e12733169fb0dd4c649a5addbc22870cf49ce4325ef, 0x1947f1b42522467046330d4000bc1d0441f000430002b04c000001d000004341104c000002f05c0074d153bc834940022c000a4000f4bf000005d41307c0014db10000000000000000000029c13000001ac2b000000d4490001f05c0031c1d57400394470000004413000b3000256440004c4338c3b000000007f0ac17000290440059c0011c0005c110001d5fc0004c000942f0020900000000ef29c1704c0077c2525c000009d0a42f0000000000254110000007c7f14d3d04413904c705c49001b70740073c2513c1719c00184590001100035000130bc00000df000000001d07c00001610f43b20c000446b0740007c6504c9d000290000016411094610011b0001192c000015d000170ac25001cd5bdb10441d04c00944000bc1f, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row597 : CompactRowOK 597 86 := ⟨
  0x5072579b148267edfb9ce21a7b98c31d9391de34875a5f0c44a4c2fa96b09178d5b3153053ac6bbb57a3cd1188fd9f6555c13c4b3cfc0e29276b2a2a3194f5082639a48a495965bdd09b6b093571548966fbd9610214185acc9476fa8012c3a87f001bc7e6442c47a025bde5d1ebb74b769983ec00dd6e8f54527794581ca6712249664aa3bfc916e85913c650b69cb8e4bf41976ef6cc93abfc450185b2edd02f64c7c3dce42f5ea22c4527f02f0742ac297ef6cf919c237156971495a742fbd8a9c14e53c51, 0x291ac3d194176bc000000000013000c10006711c13000110002b8744f0003b1b400254000000005c004940007cbf0ac1338c00165f711d7b10c0014c29000610442f04c67000000441f3a41d000000d4b300017000c50ac3b0bc110f42504c007f411000003bc001944f0d42b2740029c0005c00124ad0743d3c40000000000137ac004340079c00000290000013ce50941137c130022d4cc43001150bc3504c000000007c6700000000b505c3b0000004c1f1664105c003ec0004623074000020b0001134c000a4000001d04c000003d00000044006bc6710c4f0001107c2f00000000002fc1d0ac000001105cf168c7100000224001941743c95094b3000290ed8504483000000003d04c110bc1d29c00544000000000000001610021d, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row598 : CompactRowOK 598 99 := ⟨
  0x60461f48ed7aa99a1198c2a6eaa48bbb5fee14a12f4d9e0a9d8a33c8fcc90d2a20462cabc8860a23e1c36e835eb2e951f9eb5892636ac2bdcf3d88af472589d753dc201def15b14309eb26242dc7d6fecd6227a18289ce463d794efc70d4420162d108775306a4f56c74b8e422ac0b62c821cd2713c1f1588bd5af13de125c6a1f92bc65f3c4fa0ad22df73237875d7b69fabba705d43fecab3e706614978d483916ae61f31ee293d9862ac0441e0b4157da0a03098ef29e6c86fa40b75e98f7bf47c68ec0979d9fd4c234999e137f147fef1615775a9336b4b3d9027933436f62e835cbf, 0x45400000000442b1941f00000000000000005c0000000164111ac0004c1700000000002fc1356c830004700000000000ac0005c002cc0004c00001c105c001647129c000f53d73c1111c00125672b41341c1d05c3b4dc000a40004c000010f000110f47f07c9718400044250001d34c000000007c176c4131c4000009d074251ac170442b8b400000003ec000bcb5000110002900000001510006510cef05c000000004c00000000003b00013000000d52504400124df05cf1000296ecc716417044000000038c350000056c1f0001d0008b0000034c25000bf04c1110c89000b30003b04d6f0000007d370000000000184000f4470a40005c1d044350ec13000003ec0000199000000001100000000130f400044000741f000137cc0009400, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row599 : CompactRowOK 599 90 := ⟨
  0x1ee10ad8d134fa22aab094a72aacca9cf92067c40f63a9164ea60c4326387ad5cd53fdcceae5b911c7832638a3e8ac5fef4fa98d49af5ec8eaaaeecc3782bbd85088e53ca8740ae2d548e3a92b0315547e3681a9bb652cbe43737b8bba8f013f1b2540f96475953970d69854fdcbacd5e70ac9d30b86a28c0c114a401286c6267ad7e484631479ba9423c447f8fe86ea9ce0990713715fdf4ac838a738a0358e3309361b796ed749fecb3684679852be300236d82e0e0a27f5f0a9a85ef5cebfa060217885fce3532515336f9e0b64ed, 0x95cdf0001d0441700119394003c400000005fc29000002fc00000000017b044970001d0941f001b105c000000007400184000001f000000be39000170449d0000020c8904da3124a3000006941374c003140014c000000004400000c10ac4707c290000013c2f00017254000ec6500000455bb0003500000000130001f000000441d38c130ac00000110ec4f0001f00035464001ac000001304400000711941305c3d00000001330002f07c003a50725c1104c004040029c0000067000001b4000942b43c001ac1d000002d413001c900011094fb0741f37c00584000f40077c0028c170000039400000111840005c7f52c131b4f15764b25c00044000a41d0ac000441779c00095eb0001368c3505c000a4119443b124b314c1d0000004e57, by decide +kernel, rfl⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem row600 : CompactRowOK 600 78 := ⟨
  0xeafa7a6bf74765bd3224c269a4ab12c6c0063fd6edeec601341e761b8dd91eb1f7d21512856533dc090d36e72f604ad13a7899cf731d1a38b067fb7bda8219bf573e6cab55624ee077d1fe8adf6541257c63c1c393c9e4ad8cee8dc5e2ada9e900a0fc8cbc2ccd5df2d8b25af4a8aaf3ae915b12b8e75db7f3c4f16f6280dc3997cec1e3197f58bcbe333ad7500161b1b2c11f0d1d21fc96990e154d88104e1591e200f42581cf2d97d991465c478c53b43e15b7, 0x9d002092b4000d40004425000000bc000458d0f400001250a44920c2507c712545322c2f0000000011000000000005c1d0ac13000000001107d51000134e40000011000000007f8ec0007c0013c00664c100017094ad165158b41131c0019c495fc00585b70008b0a4170002f04c000006d11c2b88c1309400074000015d4644356c59000000441d0d4171c4110000034c130001707c9d0bc000ac83000000ec6507413495751acc505c2528c890acb525c61000470456f000000001113da52fc0007c00000000004905c0000011000007f63329d39000001ace90a4434543d000000000004453000000000074c000002f0001307495000df2ccad04c7f044001641d0a40000107304001b54b3bc130ed990940005c1311c1f0017b3ec11, by decide +kernel, rfl⟩
end CompactData

def rawValues : List Nat := [
  2, 4, 3, 4, 3, 5, 4, 5, 5, 4, 6, 7, 5, 6, 6, 7, 7, 7, 6, 9, 8, 7, 8, 9,
  8, 8, 10, 9, 10, 9, 10, 9, 9, 12, 11, 12, 11, 9, 12, 11, 13, 10, 13, 15, 10, 11, 15, 16,
  12, 13, 11, 12, 17, 13, 16, 16, 13, 17, 15, 14, 16, 15, 15, 17, 13, 21, 15, 15, 17, 17, 18, 22,
  14, 18, 23, 13, 20, 19, 20, 17, 16, 21, 22, 18, 18, 20, 20, 19, 23, 21, 21, 21, 22, 23, 21, 23,
  22, 20, 21, 21, 21, 24, 19, 23, 24, 24, 27, 25, 24, 25, 22, 23, 29, 21, 19, 29, 28, 23, 30, 25,
  27, 29, 23, 24, 24, 28, 28, 28, 25, 31, 30, 23, 22, 27, 33, 25, 33, 29, 24, 32, 26, 34, 30, 33,
  26, 32, 33, 27, 30, 35, 30, 27, 28, 31, 30, 33, 32, 32, 36, 29, 30, 33, 33, 31, 38, 33, 33, 30,
  33, 28, 36, 39, 30, 29, 40, 36, 39, 34, 40, 31, 39, 36, 34, 30, 39, 34, 40, 37, 41, 32, 34, 37,
  38, 37, 39, 33, 35, 42, 39, 44, 40, 44, 35, 36, 38, 38, 42, 38, 36, 38, 40, 36, 42, 43, 36, 44,
  43, 41, 46, 39, 38, 45, 44, 38, 41, 45, 41, 39, 48, 41, 41, 46, 45, 49, 43, 47, 44, 42, 50, 41,
  42, 46, 39, 46, 43, 45, 45, 49, 40, 41, 47, 53, 41, 48, 51, 48, 40, 46, 41, 50, 47, 50, 51, 53,
  45, 46, 48, 51, 48, 51, 49, 45, 50, 56, 44, 49, 46, 53, 49, 59, 49, 54, 50, 49, 46, 53, 52, 51,
  51, 47, 54, 49, 45, 57, 56, 56, 52, 49, 58, 57, 56, 48, 58, 58, 55, 49, 52, 55, 50, 59, 55, 51,
  54, 60, 60, 50, 52, 57, 58, 55, 50, 64, 47, 60, 55, 62, 51, 57, 57, 59, 51, 66, 55, 56, 54, 66,
  54, 57, 61, 55, 60, 61, 64, 61, 62, 56, 63, 60, 61, 61, 59, 54, 62, 66, 67, 56, 61, 59, 59, 67,
  57, 63, 60, 64, 74, 62, 60, 61, 63, 65, 67, 67, 59, 59, 58, 63, 64, 67, 65, 61, 64, 73, 66, 65,
  74, 66, 64, 64, 65, 67, 60, 70, 62, 63, 68, 69, 66, 59, 74, 67, 66, 62, 63, 74, 63, 60, 67, 75,
  65, 74, 71, 65, 71, 59, 77, 74, 61, 77, 76, 75, 56, 73, 72, 73, 68, 78, 73, 78, 63, 70, 78, 68,
  74, 71, 75, 68, 76, 71, 68, 77, 74, 72, 69, 70, 77, 74, 65, 75, 76, 74, 78, 80, 77, 82, 76, 70,
  72, 73, 74, 73, 69, 78, 79, 84, 74, 77, 71, 82, 75, 81, 74, 76, 77, 84, 91, 72, 73, 73, 74, 83,
  68, 78, 71, 82, 81, 79, 85, 75, 79, 85, 80, 85, 77, 88, 80, 71, 89, 78, 81, 78, 88, 70, 80, 86,
  80, 80, 75, 79, 89, 79, 85, 83, 96, 83, 82, 84, 89, 76, 75, 91, 88, 79, 83, 80, 86, 94, 83, 76,
  96, 77, 85, 71, 93, 85, 89, 82, 78, 86, 82, 91, 80, 81, 84, 92, 81, 97, 90, 96, 89, 81, 88, 86,
  86, 86, 90, 95, 84, 95, 89, 98, 98, 88, 91, 83, 93, 96, 84, 98, 87, 92, 93, 86, 93, 93, 86, 97,
  95, 82, 91, 92, 93, 90, 92, 95, 96, 87, 96, 93, 98, 93, 103, 85, 86, 99, 90, 78
]

def certifiedValue (j : Nat) : Nat := rawValues.getD (j-5) 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem certifiedList : RowList 5 rawValues := by
  exact ⟨CompactData.row5, CompactData.row6, CompactData.row7, CompactData.row8, CompactData.row9, CompactData.row10, CompactData.row11, CompactData.row12,
   CompactData.row13, CompactData.row14, CompactData.row15, CompactData.row16, CompactData.row17, CompactData.row18, CompactData.row19, CompactData.row20,
   CompactData.row21, CompactData.row22, CompactData.row23, CompactData.row24, CompactData.row25, CompactData.row26, CompactData.row27, CompactData.row28,
   CompactData.row29, CompactData.row30, CompactData.row31, CompactData.row32, CompactData.row33, CompactData.row34, CompactData.row35, CompactData.row36,
   CompactData.row37, CompactData.row38, CompactData.row39, CompactData.row40, CompactData.row41, CompactData.row42, CompactData.row43, CompactData.row44,
   CompactData.row45, CompactData.row46, CompactData.row47, CompactData.row48, CompactData.row49, CompactData.row50, CompactData.row51, CompactData.row52,
   CompactData.row53, CompactData.row54, CompactData.row55, CompactData.row56, CompactData.row57, CompactData.row58, CompactData.row59, CompactData.row60,
   CompactData.row61, CompactData.row62, CompactData.row63, CompactData.row64, CompactData.row65, CompactData.row66, CompactData.row67, CompactData.row68,
   CompactData.row69, CompactData.row70, CompactData.row71, CompactData.row72, CompactData.row73, CompactData.row74, CompactData.row75, CompactData.row76,
   CompactData.row77, CompactData.row78, CompactData.row79, CompactData.row80, CompactData.row81, CompactData.row82, CompactData.row83, CompactData.row84,
   CompactData.row85, CompactData.row86, CompactData.row87, CompactData.row88, CompactData.row89, CompactData.row90, CompactData.row91, CompactData.row92,
   CompactData.row93, CompactData.row94, CompactData.row95, CompactData.row96, CompactData.row97, CompactData.row98, CompactData.row99, CompactData.row100,
   CompactData.row101, CompactData.row102, CompactData.row103, CompactData.row104, CompactData.row105, CompactData.row106, CompactData.row107, CompactData.row108,
   CompactData.row109, CompactData.row110, CompactData.row111, CompactData.row112, CompactData.row113, CompactData.row114, CompactData.row115, CompactData.row116,
   CompactData.row117, CompactData.row118, CompactData.row119, CompactData.row120, CompactData.row121, CompactData.row122, CompactData.row123, CompactData.row124,
   CompactData.row125, CompactData.row126, CompactData.row127, CompactData.row128, CompactData.row129, CompactData.row130, CompactData.row131, CompactData.row132,
   CompactData.row133, CompactData.row134, CompactData.row135, CompactData.row136, CompactData.row137, CompactData.row138, CompactData.row139, CompactData.row140,
   CompactData.row141, CompactData.row142, CompactData.row143, CompactData.row144, CompactData.row145, CompactData.row146, CompactData.row147, CompactData.row148,
   CompactData.row149, CompactData.row150, CompactData.row151, CompactData.row152, CompactData.row153, CompactData.row154, CompactData.row155, CompactData.row156,
   CompactData.row157, CompactData.row158, CompactData.row159, CompactData.row160, CompactData.row161, CompactData.row162, CompactData.row163, CompactData.row164,
   CompactData.row165, CompactData.row166, CompactData.row167, CompactData.row168, CompactData.row169, CompactData.row170, CompactData.row171, CompactData.row172,
   CompactData.row173, CompactData.row174, CompactData.row175, CompactData.row176, CompactData.row177, CompactData.row178, CompactData.row179, CompactData.row180,
   CompactData.row181, CompactData.row182, CompactData.row183, CompactData.row184, CompactData.row185, CompactData.row186, CompactData.row187, CompactData.row188,
   CompactData.row189, CompactData.row190, CompactData.row191, CompactData.row192, CompactData.row193, CompactData.row194, CompactData.row195, CompactData.row196,
   CompactData.row197, CompactData.row198, CompactData.row199, CompactData.row200, CompactData.row201, CompactData.row202, CompactData.row203, CompactData.row204,
   CompactData.row205, CompactData.row206, CompactData.row207, CompactData.row208, CompactData.row209, CompactData.row210, CompactData.row211, CompactData.row212,
   CompactData.row213, CompactData.row214, CompactData.row215, CompactData.row216, CompactData.row217, CompactData.row218, CompactData.row219, CompactData.row220,
   CompactData.row221, CompactData.row222, CompactData.row223, CompactData.row224, CompactData.row225, CompactData.row226, CompactData.row227, CompactData.row228,
   CompactData.row229, CompactData.row230, CompactData.row231, CompactData.row232, CompactData.row233, CompactData.row234, CompactData.row235, CompactData.row236,
   CompactData.row237, CompactData.row238, CompactData.row239, CompactData.row240, CompactData.row241, CompactData.row242, CompactData.row243, CompactData.row244,
   CompactData.row245, CompactData.row246, CompactData.row247, CompactData.row248, CompactData.row249, CompactData.row250, CompactData.row251, CompactData.row252,
   CompactData.row253, CompactData.row254, CompactData.row255, CompactData.row256, CompactData.row257, CompactData.row258, CompactData.row259, CompactData.row260,
   CompactData.row261, CompactData.row262, CompactData.row263, CompactData.row264, CompactData.row265, CompactData.row266, CompactData.row267, CompactData.row268,
   CompactData.row269, CompactData.row270, CompactData.row271, CompactData.row272, CompactData.row273, CompactData.row274, CompactData.row275, CompactData.row276,
   CompactData.row277, CompactData.row278, CompactData.row279, CompactData.row280, CompactData.row281, CompactData.row282, CompactData.row283, CompactData.row284,
   CompactData.row285, CompactData.row286, CompactData.row287, CompactData.row288, CompactData.row289, CompactData.row290, CompactData.row291, CompactData.row292,
   CompactData.row293, CompactData.row294, CompactData.row295, CompactData.row296, CompactData.row297, CompactData.row298, CompactData.row299, CompactData.row300,
   CompactData.row301, CompactData.row302, CompactData.row303, CompactData.row304, CompactData.row305, CompactData.row306, CompactData.row307, CompactData.row308,
   CompactData.row309, CompactData.row310, CompactData.row311, CompactData.row312, CompactData.row313, CompactData.row314, CompactData.row315, CompactData.row316,
   CompactData.row317, CompactData.row318, CompactData.row319, CompactData.row320, CompactData.row321, CompactData.row322, CompactData.row323, CompactData.row324,
   CompactData.row325, CompactData.row326, CompactData.row327, CompactData.row328, CompactData.row329, CompactData.row330, CompactData.row331, CompactData.row332,
   CompactData.row333, CompactData.row334, CompactData.row335, CompactData.row336, CompactData.row337, CompactData.row338, CompactData.row339, CompactData.row340,
   CompactData.row341, CompactData.row342, CompactData.row343, CompactData.row344, CompactData.row345, CompactData.row346, CompactData.row347, CompactData.row348,
   CompactData.row349, CompactData.row350, CompactData.row351, CompactData.row352, CompactData.row353, CompactData.row354, CompactData.row355, CompactData.row356,
   CompactData.row357, CompactData.row358, CompactData.row359, CompactData.row360, CompactData.row361, CompactData.row362, CompactData.row363, CompactData.row364,
   CompactData.row365, CompactData.row366, CompactData.row367, CompactData.row368, CompactData.row369, CompactData.row370, CompactData.row371, CompactData.row372,
   CompactData.row373, CompactData.row374, CompactData.row375, CompactData.row376, CompactData.row377, CompactData.row378, CompactData.row379, CompactData.row380,
   CompactData.row381, CompactData.row382, CompactData.row383, CompactData.row384, CompactData.row385, CompactData.row386, CompactData.row387, CompactData.row388,
   CompactData.row389, CompactData.row390, CompactData.row391, CompactData.row392, CompactData.row393, CompactData.row394, CompactData.row395, CompactData.row396,
   CompactData.row397, CompactData.row398, CompactData.row399, CompactData.row400, CompactData.row401, CompactData.row402, CompactData.row403, CompactData.row404,
   CompactData.row405, CompactData.row406, CompactData.row407, CompactData.row408, CompactData.row409, CompactData.row410, CompactData.row411, CompactData.row412,
   CompactData.row413, CompactData.row414, CompactData.row415, CompactData.row416, CompactData.row417, CompactData.row418, CompactData.row419, CompactData.row420,
   CompactData.row421, CompactData.row422, CompactData.row423, CompactData.row424, CompactData.row425, CompactData.row426, CompactData.row427, CompactData.row428,
   CompactData.row429, CompactData.row430, CompactData.row431, CompactData.row432, CompactData.row433, CompactData.row434, CompactData.row435, CompactData.row436,
   CompactData.row437, CompactData.row438, CompactData.row439, CompactData.row440, CompactData.row441, CompactData.row442, CompactData.row443, CompactData.row444,
   CompactData.row445, CompactData.row446, CompactData.row447, CompactData.row448, CompactData.row449, CompactData.row450, CompactData.row451, CompactData.row452,
   CompactData.row453, CompactData.row454, CompactData.row455, CompactData.row456, CompactData.row457, CompactData.row458, CompactData.row459, CompactData.row460,
   CompactData.row461, CompactData.row462, CompactData.row463, CompactData.row464, CompactData.row465, CompactData.row466, CompactData.row467, CompactData.row468,
   CompactData.row469, CompactData.row470, CompactData.row471, CompactData.row472, CompactData.row473, CompactData.row474, CompactData.row475, CompactData.row476,
   CompactData.row477, CompactData.row478, CompactData.row479, CompactData.row480, CompactData.row481, CompactData.row482, CompactData.row483, CompactData.row484,
   CompactData.row485, CompactData.row486, CompactData.row487, CompactData.row488, CompactData.row489, CompactData.row490, CompactData.row491, CompactData.row492,
   CompactData.row493, CompactData.row494, CompactData.row495, CompactData.row496, CompactData.row497, CompactData.row498, CompactData.row499, CompactData.row500,
   CompactData.row501, CompactData.row502, CompactData.row503, CompactData.row504, CompactData.row505, CompactData.row506, CompactData.row507, CompactData.row508,
   CompactData.row509, CompactData.row510, CompactData.row511, CompactData.row512, CompactData.row513, CompactData.row514, CompactData.row515, CompactData.row516,
   CompactData.row517, CompactData.row518, CompactData.row519, CompactData.row520, CompactData.row521, CompactData.row522, CompactData.row523, CompactData.row524,
   CompactData.row525, CompactData.row526, CompactData.row527, CompactData.row528, CompactData.row529, CompactData.row530, CompactData.row531, CompactData.row532,
   CompactData.row533, CompactData.row534, CompactData.row535, CompactData.row536, CompactData.row537, CompactData.row538, CompactData.row539, CompactData.row540,
   CompactData.row541, CompactData.row542, CompactData.row543, CompactData.row544, CompactData.row545, CompactData.row546, CompactData.row547, CompactData.row548,
   CompactData.row549, CompactData.row550, CompactData.row551, CompactData.row552, CompactData.row553, CompactData.row554, CompactData.row555, CompactData.row556,
   CompactData.row557, CompactData.row558, CompactData.row559, CompactData.row560, CompactData.row561, CompactData.row562, CompactData.row563, CompactData.row564,
   CompactData.row565, CompactData.row566, CompactData.row567, CompactData.row568, CompactData.row569, CompactData.row570, CompactData.row571, CompactData.row572,
   CompactData.row573, CompactData.row574, CompactData.row575, CompactData.row576, CompactData.row577, CompactData.row578, CompactData.row579, CompactData.row580,
   CompactData.row581, CompactData.row582, CompactData.row583, CompactData.row584, CompactData.row585, CompactData.row586, CompactData.row587, CompactData.row588,
   CompactData.row589, CompactData.row590, CompactData.row591, CompactData.row592, CompactData.row593, CompactData.row594, CompactData.row595, CompactData.row596,
   CompactData.row597, CompactData.row598, CompactData.row599, CompactData.row600, True.intro⟩

set_option maxRecDepth 10000 in
theorem certifiedRow {j : Nat} (lo : 5 ≤ j) (hi : j ≤ 600) :
    CompactRowOK j (certifiedValue j) := by
  have len : rawValues.length = 596 := by decide
  have h := RowList.lookup certifiedList (j-5) (by omega)
  have off : 5+(j-5) = j := by omega
  simpa only [certifiedValue, off] using h



def prefixValues : List Nat := rawValues

def isStrictRecord (k : Nat) : Bool :=
  (prefixValues.drop (k-5+1)).all fun v => decide (certifiedValue k < v)

def calculatedRecordIndices : List Nat :=
  (List.range' 5 596).filter isStrictRecord


set_option maxRecDepth 10000 in
theorem rawValues_length : rawValues.length = 596 := by decide

theorem remainingValues {k v : Nat} (lo : 5 ≤ k) (hi : k ≤ 600) :
    v ∈ prefixValues.drop (k-5+1) ↔
      ∃ j : Nat, k < j ∧ j ≤ 600 ∧ certifiedValue j = v := by
  have len : prefixValues.length = 596 := by simpa [prefixValues] using rawValues_length
  constructor
  · intro h
    obtain ⟨i,ilen,eq⟩ := List.mem_iff_getElem.mp h
    have ilt : i < 596-(k-5+1) := by simpa only [List.length_drop,len] using ilen
    refine ⟨k+1+i, by omega, by omega, ?_⟩
    have atIdx : (k+1+i)-5 = k-5+1+i := by omega
    unfold certifiedValue
    rw [atIdx, List.getD_eq_getElem _ _ (by rw [rawValues_length]; omega)]
    simpa only [prefixValues, List.getElem_drop, List.getElem_take] using eq
  · rintro ⟨j,hk,hj,eq⟩
    let i := j-(k+1)
    have ilt : i < 596-(k-5+1) := by dsimp [i]; omega
    have bound : i < (prefixValues.drop (k-5+1)).length := by
      simpa only [List.length_drop,len] using ilt
    refine List.mem_iff_getElem.mpr ⟨i,bound,?_⟩
    have atIdx : j-5 = k-5+1+i := by dsimp [i]; omega
    change rawValues.getD (j-5) 0 = v at eq
    rw [atIdx,List.getD_eq_getElem _ _ (by rw [rawValues_length]; omega)] at eq
    simpa only [prefixValues,List.getElem_drop,List.getElem_take] using eq

theorem suffix_iff {k : Nat} (lo : 5 ≤ k) (hi : k ≤ 600) :
    k ∈ calculatedRecordIndices ↔ ∀ j, k < j → j ≤ 600 → certifiedValue k < certifiedValue j := by
  simp only [calculatedRecordIndices,List.mem_filter,List.mem_range'_1,isStrictRecord,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_,h⟩ j hk hj
    exact h _ ((remainingValues lo hi).mpr ⟨j,hk,hj,rfl⟩)
  · intro h
    refine ⟨⟨lo,by omega⟩,?_⟩
    intro v hv
    obtain ⟨j,hk,hj,rfl⟩ := (remainingValues lo hi).mp hv
    exact h j hk hj



/-- Traverse the count list directly. The head is a strict record exactly
when it is smaller than every count to its right. -/
def scanRecords (s : Nat) : List Nat → List Nat
  | [] => []
  | a::xs =>
    if xs.all (fun b => decide (a<b)) then s :: scanRecords (s+1) xs
    else scanRecords (s+1) xs

private theorem starts_at {k s : Nat} {xs : List Nat} (h : k ∈ scanRecords s xs) : s ≤ k := by
  induction xs generalizing s with
  | nil => simp [scanRecords] at h
  | cons a xs ih =>
    simp only [scanRecords] at h
    split at h
    · rcases List.mem_cons.mp h with e | h
      · omega
      · have := ih h; omega
    · have := ih h; omega

private theorem at_index (xs : List Nat) (s i : Nat) (hi : i < xs.length) :
    (s+i ∈ scanRecords s xs) ↔
    (xs.drop (i+1)).all (fun b => decide (xs.getD i 0 < b)) = true := by
  induction xs generalizing s i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      have hn : s ∉ scanRecords (s+1) xs := fun h => by have := starts_at h; omega
      by_cases h : xs.all (fun b => decide (a<b)) = true <;> simp [scanRecords,h,hn]
    | succ i =>
      have ih' := ih (s+1) i (by simpa using hi)
      have eq : s+(i+1)=s+1+i := by omega
      have neq : s+1+i≠s := by omega
      by_cases h : xs.all (fun b => decide (a<b)) = true <;>
        simpa [scanRecords,h,eq,neq] using ih'

def listedOrder : List Nat :=
    [5,9,14,17,23,26,30,42,49,55,56,80,85,89,119,137,143,149,156,174,178,
     188,194,200,207,219,228,247,261,263,279,297,327,335,356,425,433,451,
     485,506,536,600]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem scan_exact : scanRecords 5 prefixValues = listedOrder := by decide +kernel

set_option maxRecDepth 3000 in
theorem listed_iff_calculated {k : Nat} (lo : 5 ≤ k) (hi : k ≤ 600) :
    k ∈ listedOrder ↔ k ∈ calculatedRecordIndices := by
  have plen : prefixValues.length = 596 := by decide
  have h := at_index prefixValues 5 (k-5) (by omega)
  have num : 5+(k-5)=k := by omega
  have val : prefixValues.getD (k-5) 0 = certifiedValue k := by rfl
  rw [num,scan_exact,val] at h
  simp only [calculatedRecordIndices,List.mem_filter,List.mem_range'_1,isStrictRecord]
  exact h.trans (and_iff_right (show 5 ≤ k ∧ k < 5+596 by omega)).symm




open OMA.S_oeis_a349998

theorem count_eq_certifiedValue {j : ℕ} (lo : 5 ≤ j) (hi : j ≤ 600) :
    cnt j = certifiedValue j :=
  (certifiedRow lo hi).correct (by omega)

end SquareRecords

open OMA.S_oeis_a349998
open SquareRecords

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_oeis_a349998_R1.H1 := by
  intro k hk
  have bounds : 5 ≤ k ∧ k ≤ 600 := by
    have hb : ∀ i ∈ ({5, 9, 14, 17, 23, 26, 30, 42, 49, 55, 56, 80, 85, 89, 119,
      137, 143, 149, 156, 174, 178, 188, 194, 200, 207, 219, 228, 247,
      261, 263, 279, 297, 327, 335, 356, 425, 433, 451, 485, 506, 536,
      600} : Finset ℕ), 5 ≤ i ∧ i ≤ 600 := by decide
    exact hb k hk
  have listed : k ∈ SquareRecords.listedOrder := by
    simpa [SquareRecords.listedOrder] using hk
  have calculated : k ∈ SquareRecords.calculatedRecordIndices :=
    (SquareRecords.listed_iff_calculated bounds.1 bounds.2).mp listed
  have suffix := (SquareRecords.suffix_iff bounds.1 bounds.2).mp calculated
  refine ⟨?_, ?_⟩
  · by_cases last : k = 600
    · subst k
      rw [SquareRecords.count_eq_certifiedValue (by omega) (by omega)]
      decide
    · have less : k < 600 := by omega
      have cmp := suffix 600 less (by omega)
      rw [← SquareRecords.count_eq_certifiedValue bounds.1 bounds.2,
        ← SquareRecords.count_eq_certifiedValue (by omega) (by omega)] at cmp
      have c600 : cnt 600 = 78 := by
        rw [SquareRecords.count_eq_certifiedValue (by omega) (by omega)]
        decide
      omega
  · intro j hkj hj
    rw [SquareRecords.count_eq_certifiedValue bounds.1 bounds.2,
      SquareRecords.count_eq_certifiedValue (by omega) hj]
    exact suffix j hkj hj

