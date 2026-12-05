import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Open Frontier Layer-3 Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R1.H3.R1.v3.H1.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Layer-3 Child Reduction (`H3.R1.v3.H1.R1.H1.R1`, Compact Verified Prime-Power
Bridge Closing `[2^150, 2^220)`):
Unconditional pure-kernel elimination of the entire upper `[2 ^ 150, 2 ^ 220)` corridor inside
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1` (`131072 <= k`, `n + k <= m < 324 * k`,
`2 ^ 68 <= m < 2 ^ 220`), reducing it to the single strictly smaller residual branch:
1. `H1`: bounded-`m` residual (`2 ^ 68 <= m < 2 ^ 150`) with `131072 <= k`, `n + k <= m < 324 * k`.

Proof architecture (all helpers private, pure-kernel `decide` verification):
1. Pure-`Nat` 7-primorial GCD primality certifier up to `1499 ^ 2 = 2247001`
   (`fastIsPrime2247k_sound`), verified in 19 `checkRange` chunks of `<= 80` elements with
   balanced block dispatch.
2. Single-pass deficit-encoded prime-ladder engine (`D = 3569`, `6078` primes across
   `[440871, 2238239] > [440871, 2237951)` in `122` chunks of `<= 50` primes, assembled via
   two-level block dispatch across `13` blocks).
3. Prime-power lift (`r in {8, 9, 10, 11}`) lifting `[440871, 2237951)` to
   `[440871 ^ 8, 2237951 ^ 11) >= [2 ^ 150, 2 ^ 220)` with overlapping power intervals
   (`440871 ^ 9 <= 2237951 ^ 8`) and exact ratio bound `324 * 3570 ^ 11 <= 325 * 3569 ^ 11`,
   yielding a prime power `p ^ r in (m, m + k]` whenever `1 <= k`, `n + k <= m < 324 * k`,
   and `2 ^ 150 <= m < 2 ^ 220`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- =============================================================================
-- SECTION 1: PURE-NAT PRIMORIAL-GCD PRIMALITY CERTIFIER UP TO 1499^2 = 2247001
-- =============================================================================

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | h :: t => (h == x) || memNat x t

private theorem memNat_sound {x : ℕ} : ∀ {L : List ℕ}, memNat x L = true → x ∈ L := by
  intro L
  induction L with
  | nil =>
      intro h
      simp [memNat] at h
  | cons a t ih =>
      intro h
      simp only [memNat, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | ht
      · exact List.Mem.head t
      · exact List.Mem.tail a (ih ht)

private def allNotDvd (q : ℕ) : List ℕ → Bool
  | [] => true
  | d :: t => (q % d != 0) && allNotDvd q t

private theorem allNotDvd_sound {q : ℕ} :
    ∀ {L : List ℕ}, allNotDvd q L = true → ∀ d ∈ L, ¬ (d ∣ q) := by
  intro L
  induction L with
  | nil =>
      intro _ d hd
      cases hd
  | cons a t ih =>
      intro h d hd
      simp only [allNotDvd, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      cases hd with
      | head =>
          intro hdvd
          exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      | tail _ hmem =>
          exact ih h.2 d hmem

private theorem allNotDvd_of_prime {q : ℕ} (hq : q.Prime) :
    ∀ (L : List ℕ), (∀ d ∈ L, 1 < d ∧ d < q) → allNotDvd q L = true := by
  intro L
  induction L with
  | nil =>
      intro _
      rfl
  | cons d t ih =>
      intro hL
      have hd := hL d (List.Mem.head t)
      have hndvd : ¬ (d ∣ q) := by
        intro hdvd
        rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
      have hmod : q % d ≠ 0 := by
        intro h0
        exact hndvd (Nat.dvd_of_mod_eq_zero h0)
      simp only [allNotDvd, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hmod, ih (fun x hx => hL x (List.Mem.tail d hx))⟩

private def checkRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => f (lo + len) && checkRange f lo len

private theorem checkRange_sound (f : ℕ → Bool) (lo : ℕ) :
    ∀ (len : ℕ), checkRange f lo len = true → ∀ n, lo ≤ n → n < lo + len → f n = true := by
  intro len
  induction len with
  | zero =>
      intro _ n hlo hhi
      omega
  | succ k ih =>
      intro h n hlo hhi
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hEq : n = lo + k
      · subst hEq
        exact h.1
      · exact ih h.2 n hlo (by omega)

private theorem minFac_mul_self_le {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ p.Prime) :
    p.minFac * p.minFac ≤ p := by
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hmul : p / q * q = p := Nat.div_mul_cancel hq_dvd
  have hdiv2 : 2 ≤ p / q := by
    match h : p / q with
    | 0 =>
      rw [h, zero_mul] at hmul
      omega
    | 1 =>
      rw [h, one_mul] at hmul
      exact absurd (hmul ▸ hq_prime) hnp
    | _ + 2 => omega
  have hdiv_dvd : p / q ∣ p := ⟨q, hmul.symm⟩
  have hq_le : q ≤ p / q := Nat.minFac_le_of_dvd hdiv2 hdiv_dvd
  have hsq : q * q ≤ p / q * q := Nat.mul_le_mul_right q hq_le
  simpa [hmul] using hsq

private def primesLt11 : List ℕ :=
  [2, 3, 5, 7]

private theorem primesLt11_prime : ∀ p ∈ primesLt11, p.Prime := by
  decide

private def primesLt11CheckFn (n : ℕ) : Bool :=
  if 2 ≤ n then
    if memNat n [2, 3] || allNotDvd n [2, 3] then
      memNat n primesLt11
    else
      true
  else
    true

private theorem primesLt11_cover_ok : checkRange primesLt11CheckFn 0 11 = true := by
  decide

private theorem prime_lt_11_mem {q : ℕ} (hq : q.Prime) (hlt : q < 11) :
    q ∈ primesLt11 := by
  have hok := checkRange_sound primesLt11CheckFn 0 11 primesLt11_cover_ok q (Nat.zero_le q) hlt
  have h2 : 2 ≤ q := hq.two_le
  have hpass : (memNat q [2, 3] || allNotDvd q [2, 3]) = true := by
    rw [Bool.or_eq_true]
    by_cases hle3 : q ≤ 3
    · left
      have hq23 : q = 2 ∨ q = 3 := by omega
      rcases hq23 with rfl | rfl <;> decide
    · right
      apply allNotDvd_of_prime hq
      intro d hd
      simp at hd
      rcases hd with rfl | rfl <;> omega
  unfold primesLt11CheckFn at hok
  rw [if_pos h2, if_pos hpass] at hok
  exact memNat_sound hok

private def primesLt41 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private theorem primesLt41_prime : ∀ p ∈ primesLt41, p.Prime := by
  decide

private def primesLt41CheckFn (n : ℕ) : Bool :=
  if 2 ≤ n then
    if memNat n primesLt11 || allNotDvd n primesLt11 then
      memNat n primesLt41
    else
      true
  else
    true

private theorem primesLt41_cover_ok : checkRange primesLt41CheckFn 0 41 = true := by
  decide

private theorem prime_lt_41_mem {q : ℕ} (hq : q.Prime) (hlt : q < 41) :
    q ∈ primesLt41 := by
  have hok := checkRange_sound primesLt41CheckFn 0 41 primesLt41_cover_ok q (Nat.zero_le q) hlt
  have h2 : 2 ≤ q := hq.two_le
  have hpass : (memNat q primesLt11 || allNotDvd q primesLt11) = true := by
    rw [Bool.or_eq_true]
    by_cases hlt11 : q < 11
    · left
      have hmem := prime_lt_11_mem hq hlt11
      simp [primesLt11] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide
    · right
      apply allNotDvd_of_prime hq
      intro d hd
      have hdp := primesLt11_prime d hd
      have hdlt : d < 11 := by
        simp [primesLt11] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      exact ⟨hdp.one_lt, by omega⟩
  unfold primesLt41CheckFn at hok
  rw [if_pos h2, if_pos hpass] at hok
  exact memNat_sound hok

private def primeBlock0 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139
]

private def primeBlock1 : List ℕ := [
  149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337
]

private def primeBlock2 : List ℕ := [
  347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
  487, 491, 499, 503, 509, 521, 523, 541, 547, 557
]

private def primeBlock3 : List ℕ := [
  563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
  631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769
]

private def primeBlock4 : List ℕ := [
  773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857,
  859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013
]

private def primeBlock5 : List ℕ := [
  1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
  1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181,
  1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249
]

private def primeBlock6 : List ℕ := [
  1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
  1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
  1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493
]

private def primorial0 : ℕ := 10014646650599190067509233131649940057366334653200433090
private def primorial1 : ℕ := 215654597806607248434205068443990730809350983084977920551547081007227674368549231
private def primorial2 : ℕ := 664732744979393919954718976517119441088513951722072701332525120025368361890897024037953409
private def primorial3 : ℕ := 672927731803967353734206996442202116524351242005741468606301476074073105995933628847058513088643
private def primorial4 : ℕ := 20726823438958649768947124312677366035101326741155598935442383602699960066357446183633583446644277139
private def primorial5 : ℕ := 57748306219052236380112031426064630846193322236344707059805896442881060984694941262150236615778840917291
private def primorial6 : ℕ := 57698916170287105861513381100780991992191394527236479142674213568040280521280079731705983920249287393002411

private theorem primorial0_eq : primorial0 = primeBlock0.prod := by
  decide
private theorem primorial1_eq : primorial1 = primeBlock1.prod := by
  decide
private theorem primorial2_eq : primorial2 = primeBlock2.prod := by
  decide
private theorem primorial3_eq : primorial3 = primeBlock3.prod := by
  decide
private theorem primorial4_eq : primorial4 = primeBlock4.prod := by
  decide
private theorem primorial5_eq : primorial5 = primeBlock5.prod := by
  decide
private theorem primorial6_eq : primorial6 = primeBlock6.prod := by
  decide

private def primeBlocks1499 : List (List ℕ) := [primeBlock0, primeBlock1, primeBlock2, primeBlock3, primeBlock4, primeBlock5, primeBlock6]

private def primorials1499 : List ℕ := [primorial0, primorial1, primorial2, primorial3, primorial4, primorial5, primorial6]

private theorem primorials1499_eq_map : primorials1499 = primeBlocks1499.map List.prod := by
  simp only [primorials1499, primeBlocks1499, List.map, primorial0_eq, primorial1_eq, primorial2_eq, primorial3_eq, primorial4_eq, primorial5_eq, primorial6_eq]

private def anyMemBlocks (q : ℕ) : List (List ℕ) → Bool
  | [] => false
  | b :: rest => memNat q b || anyMemBlocks q rest

private theorem anyMemBlocks_dvd_map_prod {q : ℕ} :
    ∀ {B : List (List ℕ)}, anyMemBlocks q B = true → ∃ P ∈ B.map List.prod, q ∣ P := by
  intro B
  induction B with
  | nil =>
      intro h
      simp [anyMemBlocks] at h
  | cons b rest ih =>
      intro h
      simp only [anyMemBlocks, Bool.or_eq_true] at h
      rcases h with hb | hrest
      · exact ⟨b.prod, List.Mem.head _, List.dvd_prod (memNat_sound hb)⟩
      · obtain ⟨P, hPmem, hPdvd⟩ := ih hrest
        exact ⟨P, List.Mem.tail _ hPmem, hPdvd⟩

private def allCoprime (p : ℕ) : List ℕ → Bool
  | [] => true
  | P :: rest => (Nat.gcd p P == 1) && allCoprime p rest

private theorem allCoprime_sound {p : ℕ} :
    ∀ {L : List ℕ}, allCoprime p L = true → ∀ P ∈ L, Nat.gcd p P = 1 := by
  intro L
  induction L with
  | nil =>
      intro _ P hP
      cases hP
  | cons a t ih =>
      intro h P hP
      simp only [allCoprime, Bool.and_eq_true, beq_iff_eq] at h
      cases hP with
      | head => exact h.1
      | tail _ hmem => exact ih h.2 P hmem

private def primeLt1499CheckFn (q : ℕ) : Bool :=
  if 2 ≤ q then
    if memNat q primesLt41 || allNotDvd q primesLt41 then
      anyMemBlocks q primeBlocks1499
    else
      true
  else
    true

private theorem primesLt1499_cover_c0 : checkRange primeLt1499CheckFn 0 80 = true := by
  decide
private theorem primesLt1499_cover_c1 : checkRange primeLt1499CheckFn 80 80 = true := by
  decide
private theorem primesLt1499_cover_c2 : checkRange primeLt1499CheckFn 160 80 = true := by
  decide
private theorem primesLt1499_cover_c3 : checkRange primeLt1499CheckFn 240 80 = true := by
  decide
private theorem primesLt1499_cover_c4 : checkRange primeLt1499CheckFn 320 80 = true := by
  decide
private theorem primesLt1499_cover_c5 : checkRange primeLt1499CheckFn 400 80 = true := by
  decide
private theorem primesLt1499_cover_c6 : checkRange primeLt1499CheckFn 480 80 = true := by
  decide
private theorem primesLt1499_cover_c7 : checkRange primeLt1499CheckFn 560 80 = true := by
  decide
private theorem primesLt1499_cover_c8 : checkRange primeLt1499CheckFn 640 80 = true := by
  decide
private theorem primesLt1499_cover_c9 : checkRange primeLt1499CheckFn 720 80 = true := by
  decide
private theorem primesLt1499_cover_c10 : checkRange primeLt1499CheckFn 800 80 = true := by
  decide
private theorem primesLt1499_cover_c11 : checkRange primeLt1499CheckFn 880 80 = true := by
  decide
private theorem primesLt1499_cover_c12 : checkRange primeLt1499CheckFn 960 80 = true := by
  decide
private theorem primesLt1499_cover_c13 : checkRange primeLt1499CheckFn 1040 80 = true := by
  decide
private theorem primesLt1499_cover_c14 : checkRange primeLt1499CheckFn 1120 80 = true := by
  decide
private theorem primesLt1499_cover_c15 : checkRange primeLt1499CheckFn 1200 80 = true := by
  decide
private theorem primesLt1499_cover_c16 : checkRange primeLt1499CheckFn 1280 80 = true := by
  decide
private theorem primesLt1499_cover_c17 : checkRange primeLt1499CheckFn 1360 80 = true := by
  decide
private theorem primesLt1499_cover_c18 : checkRange primeLt1499CheckFn 1440 59 = true := by
  decide

private theorem primeLt1499_block_0 {q : ℕ} (hlo : 0 ≤ q) (hhi : q < 560) :
    primeLt1499CheckFn q = true := by
  rcases lt_or_ge q 80 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 0 80 primesLt1499_cover_c0 q (by omega) (by omega)
  rcases lt_or_ge q 160 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 80 80 primesLt1499_cover_c1 q (by omega) (by omega)
  rcases lt_or_ge q 240 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 160 80 primesLt1499_cover_c2 q (by omega) (by omega)
  rcases lt_or_ge q 320 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 240 80 primesLt1499_cover_c3 q (by omega) (by omega)
  rcases lt_or_ge q 400 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 320 80 primesLt1499_cover_c4 q (by omega) (by omega)
  rcases lt_or_ge q 480 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 400 80 primesLt1499_cover_c5 q (by omega) (by omega)
  exact checkRange_sound primeLt1499CheckFn 480 80 primesLt1499_cover_c6 q (by omega) (by omega)

private theorem primeLt1499_block_1 {q : ℕ} (hlo : 560 ≤ q) (hhi : q < 1040) :
    primeLt1499CheckFn q = true := by
  rcases lt_or_ge q 640 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 560 80 primesLt1499_cover_c7 q (by omega) (by omega)
  rcases lt_or_ge q 720 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 640 80 primesLt1499_cover_c8 q (by omega) (by omega)
  rcases lt_or_ge q 800 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 720 80 primesLt1499_cover_c9 q (by omega) (by omega)
  rcases lt_or_ge q 880 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 800 80 primesLt1499_cover_c10 q (by omega) (by omega)
  rcases lt_or_ge q 960 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 880 80 primesLt1499_cover_c11 q (by omega) (by omega)
  exact checkRange_sound primeLt1499CheckFn 960 80 primesLt1499_cover_c12 q (by omega) (by omega)

private theorem primeLt1499_block_2 {q : ℕ} (hlo : 1040 ≤ q) (hhi : q < 1499) :
    primeLt1499CheckFn q = true := by
  rcases lt_or_ge q 1120 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 1040 80 primesLt1499_cover_c13 q (by omega) (by omega)
  rcases lt_or_ge q 1200 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 1120 80 primesLt1499_cover_c14 q (by omega) (by omega)
  rcases lt_or_ge q 1280 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 1200 80 primesLt1499_cover_c15 q (by omega) (by omega)
  rcases lt_or_ge q 1360 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 1280 80 primesLt1499_cover_c16 q (by omega) (by omega)
  rcases lt_or_ge q 1440 with hlt | hlo
  · exact checkRange_sound primeLt1499CheckFn 1360 80 primesLt1499_cover_c17 q (by omega) (by omega)
  exact checkRange_sound primeLt1499CheckFn 1440 59 primesLt1499_cover_c18 q (by omega) (by omega)

private theorem primeLt1499CheckFn_all {q : ℕ} (hq : q < 1499) :
    primeLt1499CheckFn q = true := by
  have hlo : 0 ≤ q := Nat.zero_le q
  rcases lt_or_ge q 560 with hlt | hlo
  · exact primeLt1499_block_0 hlo hlt
  rcases lt_or_ge q 1040 with hlt | hlo
  · exact primeLt1499_block_1 hlo hlt
  exact primeLt1499_block_2 hlo hq

private theorem prime_lt_1499_dvd_primorials {q : ℕ} (hq : q.Prime) (hlt : q < 1499) :
    ∃ P ∈ primorials1499, q ∣ P := by
  have hok := primeLt1499CheckFn_all hlt
  have h2 : 2 ≤ q := hq.two_le
  have hpass : (memNat q primesLt41 || allNotDvd q primesLt41) = true := by
    rw [Bool.or_eq_true]
    by_cases hlt41 : q < 41
    · left
      have hmem := prime_lt_41_mem hq hlt41
      simp [primesLt41] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · right
      apply allNotDvd_of_prime hq
      intro d hd
      have hdp := primesLt41_prime d hd
      have hdlt : d < 41 := by
        simp [primesLt41] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact ⟨hdp.one_lt, by omega⟩
  unfold primeLt1499CheckFn at hok
  rw [if_pos h2, if_pos hpass] at hok
  rw [primorials1499_eq_map]
  exact anyMemBlocks_dvd_map_prod hok

private def fastIsPrime2247k (p : ℕ) : Bool :=
  if p < 1499 then
    2 ≤ p && (memNat p primesLt41 || allNotDvd p primesLt41)
  else if p < 2247001 then
    allCoprime p primorials1499
  else
    false

private theorem fastIsPrime2247k_sound {p : ℕ} (hp : fastIsPrime2247k p = true) : p.Prime := by
  unfold fastIsPrime2247k at hp
  split_ifs at hp with hlt1 hlt2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hp
    rcases hp with ⟨hp2, hmem | hall⟩
    · exact primesLt41_prime p (memNat_sound hmem)
    · by_contra hnp
      have hsq := minFac_mul_self_le hp2 hnp
      have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hq_lt41 : p.minFac < 41 := by nlinarith
      have hq_mem : p.minFac ∈ primesLt41 := prime_lt_41_mem hq_prime hq_lt41
      exact allNotDvd_sound hall p.minFac hq_mem hq_dvd
  · have hp2 : 2 ≤ p := by omega
    by_contra hnp
    have hsq := minFac_mul_self_le hp2 hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_lt : p.minFac < 1499 := by nlinarith
    obtain ⟨P, hPmem, hPdvd⟩ := prime_lt_1499_dvd_primorials hq_prime hq_lt
    have hgcd : Nat.gcd p P = 1 := allCoprime_sound hp P hPmem
    exact hq_prime.not_dvd_one (hgcd ▸ Nat.dvd_gcd hq_dvd hPdvd)

-- =============================================================================
-- SECTION 2: DEFICIT-ENCODED PRIME-LADDER ENGINE
-- =============================================================================

private def largestOddLe (n : ℕ) : ℕ :=
  if n % 2 == 1 then n else n - 1

private theorem largestOddLe_le (n : ℕ) : largestOddLe n ≤ n := by
  unfold largestOddLe
  split_ifs <;> omega

private def decodeDeficitStep (D a b : ℕ) : ℕ :=
  largestOddLe (a + a / D) - 2 * b

private theorem decodeDeficitStep_le (D a b : ℕ) :
    decodeDeficitStep D a b ≤ a + a / D := by
  unfold decodeDeficitStep
  have h := largestOddLe_le (a + a / D)
  omega

private theorem mul_decodeDeficitStep_le {D a b : ℕ} :
    D * decodeDeficitStep D a b ≤ (D + 1) * a := by
  have hle : decodeDeficitStep D a b ≤ a + a / D := decodeDeficitStep_le D a b
  have hdiv : D * (a / D) ≤ a := Nat.mul_div_le a D
  calc
    D * decodeDeficitStep D a b ≤ D * (a + a / D) := Nat.mul_le_mul_left D hle
    _ = D * a + D * (a / D) := Nat.mul_add D a (a / D)
    _ ≤ D * a + a := Nat.add_le_add_left hdiv (D * a)
    _ = (D + 1) * a := by rw [Nat.add_mul, Nat.one_mul]

private def decodeLadderEnd (D : ℕ) : ℕ → List ℕ → ℕ
  | a, [] => a
  | a, b :: rest => decodeLadderEnd D (decodeDeficitStep D a b) rest

private def checkPrimeLadder (D : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: rest =>
      let p := decodeDeficitStep D a b
      decide (a < p) && fastIsPrime2247k p && checkPrimeLadder D p rest

private theorem primeLadder_chain_sound (D : ℕ) :
    ∀ (steps : List ℕ) (a m : ℕ),
      checkPrimeLadder D a steps = true →
      a ≤ m → m < decodeLadderEnd D a steps →
      ∃ p : ℕ, p.Prime ∧ m < p ∧ D * p ≤ (D + 1) * m := by
  intro steps
  induction steps with
  | nil =>
      intro a m _ hlo hhi
      simp only [decodeLadderEnd] at hhi
      omega
  | cons b rest ih =>
      intro a m hchk hlo hhi
      change (decide (a < decodeDeficitStep D a b) &&
        fastIsPrime2247k (decodeDeficitStep D a b) &&
        checkPrimeLadder D (decodeDeficitStep D a b) rest) = true at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [decodeLadderEnd] at hhi
      rcases hchk with ⟨⟨hlt_ap, hprime_p⟩, hrest⟩
      set p := decodeDeficitStep D a b
      by_cases hmp : m < p
      · refine ⟨p, fastIsPrime2247k_sound hprime_p, hmp, ?_⟩
        have hmul : D * p ≤ (D + 1) * a := mul_decodeDeficitStep_le
        have hmono : (D + 1) * a ≤ (D + 1) * m := Nat.mul_le_mul_left (D + 1) hlo
        exact le_trans hmul hmono
      · exact ih p m hrest (by omega) hhi

-- =============================================================================
-- SECTION 3: VERIFIED D = 3569 DEFICIT LADDER CHUNKS (122 CHUNKS, 6078 PRIMES)
-- =============================================================================

private def d3569_c0 : List ℕ := [2, 1, 1, 1, 5, 7, 12, 1, 1, 1, 1, 13, 1, 8, 6, 0, 2, 14, 1, 2, 2, 8, 6, 8, 1, 2, 11, 15, 2, 1, 5, 0, 1, 3, 2, 5, 11, 14, 1, 6, 8, 4, 5, 2, 3, 2, 11, 1, 0, 2]
private theorem d3569_c0_ok : checkPrimeLadder 3569 440871 d3569_c0 = true := by decide +kernel
private theorem d3569_c0_end : decodeLadderEnd 3569 440871 d3569_c0 = 446597 := by decide +kernel
private def d3569_c1 : List ℕ := [2, 1, 6, 4, 6, 20, 17, 5, 10, 6, 7, 5, 0, 7, 8, 0, 23, 7, 9, 11, 5, 2, 5, 7, 2, 6, 7, 0, 5, 2, 13, 9, 2, 1, 3, 6, 8, 3, 1, 0, 8, 1, 8, 7, 0, 3, 2, 3, 3, 4]
private theorem d3569_c1_ok : checkPrimeLadder 3569 446597 d3569_c1 = true := by decide +kernel
private theorem d3569_c1_end : decodeLadderEnd 3569 446597 d3569_c1 = 452279 := by decide +kernel
private def d3569_c2 : List ℕ := [2, 3, 7, 0, 6, 5, 4, 3, 3, 6, 8, 7, 5, 1, 5, 3, 4, 8, 0, 1, 0, 0, 2, 7, 6, 5, 0, 1, 6, 6, 2, 9, 10, 0, 5, 3, 1, 5, 7, 3, 7, 2, 1, 13, 13, 1, 4, 1, 1, 0]
private theorem d3569_c2_ok : checkPrimeLadder 3569 452279 d3569_c2 = true := by decide +kernel
private theorem d3569_c2_end : decodeLadderEnd 3569 452279 d3569_c2 = 458197 := by decide +kernel
private def d3569_c3 : List ℕ := [1, 1, 2, 0, 5, 0, 14, 3, 2, 0, 13, 1, 7, 4, 25, 1, 2, 1, 1, 1, 3, 5, 3, 10, 2, 1, 0, 2, 0, 7, 5, 4, 10, 3, 11, 3, 10, 1, 5, 13, 24, 2, 1, 6, 2, 1, 7, 0, 4, 0]
private theorem d3569_c3_ok : checkPrimeLadder 3569 458197 d3569_c3 = true := by decide +kernel
private theorem d3569_c3_end : decodeLadderEnd 3569 458197 d3569_c3 = 464141 := by decide +kernel
private def d3569_c4 : List ℕ := [4, 5, 15, 5, 17, 5, 4, 0, 7, 0, 7, 6, 1, 0, 4, 0, 4, 5, 5, 0, 5, 1, 6, 14, 2, 8, 10, 2, 0, 4, 0, 4, 5, 5, 0, 1, 3, 7, 0, 8, 7, 0, 4, 12, 2, 11, 5, 1, 5, 5]
private theorem d3569_c4_ok : checkPrimeLadder 3569 464141 d3569_c4 = true := by decide +kernel
private theorem d3569_c4_end : decodeLadderEnd 3569 464141 d3569_c4 = 470179 := by decide +kernel
private def d3569_c5 : List ℕ := [3, 2, 4, 6, 4, 9, 13, 0, 5, 0, 1, 2, 0, 3, 6, 0, 1, 0, 5, 3, 1, 5, 13, 0, 2, 0, 1, 11, 1, 5, 0, 3, 6, 4, 2, 1, 8, 1, 6, 0, 0, 2, 6, 0, 3, 3, 3, 4, 8, 1]
private theorem d3569_c5_ok : checkPrimeLadder 3569 470179 d3569_c5 = true := by decide +kernel
private theorem d3569_c5_end : decodeLadderEnd 3569 470179 d3569_c5 = 476429 := by decide +kernel
private def d3569_c6 : List ℕ := [21, 2, 10, 0, 2, 1, 2, 0, 1, 0, 3, 8, 3, 0, 15, 2, 3, 7, 8, 1, 3, 5, 0, 1, 5, 19, 1, 1, 7, 0, 2, 1, 0, 13, 4, 1, 1, 2, 4, 4, 9, 1, 1, 4, 1, 1, 7, 8, 3, 7]
private theorem d3569_c6_ok : checkPrimeLadder 3569 476429 d3569_c6 = true := by decide +kernel
private theorem d3569_c6_end : decodeLadderEnd 3569 476429 d3569_c6 = 482689 := by decide +kernel
private def d3569_c7 : List ℕ := [2, 3, 5, 13, 12, 7, 1, 2, 9, 7, 2, 0, 1, 10, 4, 17, 0, 22, 1, 1, 1, 4, 3, 4, 3, 2, 1, 0, 1, 0, 1, 3, 5, 2, 4, 8, 3, 2, 5, 1, 2, 0, 1, 8, 0, 11, 4, 9, 1, 5]
private theorem d3569_c7_ok : checkPrimeLadder 3569 482689 d3569_c7 = true := by decide +kernel
private theorem d3569_c7_end : decodeLadderEnd 3569 482689 d3569_c7 = 489019 := by decide +kernel
private def d3569_c8 : List ℕ := [11, 3, 5, 16, 8, 3, 4, 2, 9, 4, 9, 2, 2, 13, 0, 5, 1, 0, 16, 5, 0, 1, 5, 3, 26, 11, 22, 12, 2, 14, 6, 13, 0, 5, 1, 2, 1, 0, 0, 2, 1, 0, 9, 2, 4, 0, 0, 11, 0, 6]
private theorem d3569_c8_ok : checkPrimeLadder 3569 489019 d3569_c8 = true := by decide +kernel
private theorem d3569_c8_end : decodeLadderEnd 3569 489019 d3569_c8 = 495307 := by decide +kernel
private def d3569_c9 : List ℕ := [4, 2, 1, 8, 0, 13, 3, 3, 0, 5, 0, 4, 2, 4, 0, 0, 2, 0, 7, 11, 3, 9, 9, 0, 0, 12, 13, 2, 4, 8, 0, 3, 3, 0, 8, 7, 0, 1, 2, 3, 19, 14, 0, 1, 1, 5, 0, 2, 0, 1]
private theorem d3569_c9_ok : checkPrimeLadder 3569 495307 d3569_c9 = true := by decide +kernel
private theorem d3569_c9_end : decodeLadderEnd 3569 495307 d3569_c9 = 501841 := by decide +kernel
private def d3569_c10 : List ℕ := [5, 9, 8, 9, 14, 0, 1, 4, 14, 18, 2, 1, 4, 0, 5, 7, 1, 0, 4, 13, 8, 0, 4, 1, 2, 0, 7, 5, 1, 10, 0, 14, 0, 4, 5, 7, 0, 2, 6, 2, 14, 2, 6, 1, 0, 8, 1, 9, 1, 6]
private theorem d3569_c10_ok : checkPrimeLadder 3569 501841 d3569_c10 = true := by decide +kernel
private theorem d3569_c10_end : decodeLadderEnd 3569 501841 d3569_c10 = 508373 := by decide +kernel
private def d3569_c11 : List ℕ := [1, 6, 7, 0, 1, 23, 2, 0, 1, 6, 2, 8, 2, 1, 0, 22, 2, 5, 2, 6, 4, 3, 7, 0, 5, 1, 5, 2, 18, 8, 4, 0, 2, 20, 1, 0, 2, 2, 8, 1, 17, 0, 2, 2, 1, 17, 13, 2, 1, 15]
private theorem d3569_c11_ok : checkPrimeLadder 3569 508373 d3569_c11 = true := by decide +kernel
private theorem d3569_c11_end : decodeLadderEnd 3569 508373 d3569_c11 = 514967 := by decide +kernel
private def d3569_c12 : List ℕ := [0, 9, 0, 3, 0, 2, 3, 4, 6, 2, 0, 7, 5, 9, 12, 9, 3, 0, 1, 29, 18, 7, 2, 1, 2, 6, 16, 15, 0, 6, 5, 9, 15, 9, 0, 4, 20, 7, 9, 2, 0, 25, 3, 6, 6, 8, 3, 7, 2, 0]
private theorem d3569_c12_ok : checkPrimeLadder 3569 514967 d3569_c12 = true := by decide +kernel
private theorem d3569_c12_end : decodeLadderEnd 3569 514967 d3569_c12 = 521539 := by decide +kernel
private def d3569_c13 : List ℕ := [7, 2, 15, 1, 4, 10, 2, 1, 3, 11, 1, 0, 8, 10, 1, 3, 8, 3, 5, 0, 1, 19, 17, 18, 8, 1, 0, 5, 3, 1, 1, 1, 17, 4, 9, 2, 3, 5, 16, 7, 1, 0, 1, 2, 1, 13, 1, 0, 11, 0]
private theorem d3569_c13_ok : checkPrimeLadder 3569 521539 d3569_c13 = true := by decide +kernel
private theorem d3569_c13_end : decodeLadderEnd 3569 521539 d3569_c13 = 528313 := by decide +kernel
private def d3569_c14 : List ℕ := [14, 11, 0, 11, 4, 0, 5, 7, 5, 3, 1, 3, 8, 2, 13, 0, 1, 2, 17, 8, 9, 11, 32, 5, 1, 8, 14, 3, 5, 7, 14, 0, 5, 10, 2, 5, 0, 16, 6, 2, 2, 7, 3, 4, 15, 4, 0, 4, 2, 15]
private theorem d3569_c14_ok : checkPrimeLadder 3569 528313 d3569_c14 = true := by decide +kernel
private theorem d3569_c14_end : decodeLadderEnd 3569 528313 d3569_c14 = 535061 := by decide +kernel
private def d3569_c15 : List ℕ := [1, 2, 1, 6, 2, 7, 0, 0, 6, 8, 4, 2, 0, 0, 4, 12, 0, 5, 0, 9, 9, 0, 9, 1, 5, 0, 0, 12, 13, 0, 11, 13, 0, 5, 10, 2, 3, 0, 3, 7, 0, 3, 2, 1, 2, 4, 6, 9, 5, 0]
private theorem d3569_c15_ok : checkPrimeLadder 3569 535061 d3569_c15 = true := by decide +kernel
private theorem d3569_c15_end : decodeLadderEnd 3569 535061 d3569_c15 = 542149 := by decide +kernel
private def d3569_c16 : List ℕ := [0, 1, 5, 8, 1, 3, 4, 1, 1, 2, 25, 3, 1, 11, 6, 1, 16, 1, 7, 5, 0, 8, 16, 3, 11, 12, 2, 10, 6, 1, 2, 0, 16, 7, 5, 21, 1, 1, 2, 1, 6, 1, 5, 1, 0, 13, 5, 7, 12, 10]
private theorem d3569_c16_ok : checkPrimeLadder 3569 542149 d3569_c16 = true := by decide +kernel
private theorem d3569_c16_end : decodeLadderEnd 3569 542149 d3569_c16 = 549169 := by decide +kernel
private def d3569_c17 : List ℕ := [1, 11, 6, 1, 5, 5, 0, 13, 3, 1, 0, 4, 0, 5, 7, 6, 23, 4, 18, 2, 14, 4, 17, 2, 0, 1, 0, 7, 14, 0, 2, 2, 7, 5, 0, 4, 2, 5, 3, 7, 0, 20, 7, 0, 11, 2, 13, 2, 8, 0]
private theorem d3569_c17_ok : checkPrimeLadder 3569 549169 d3569_c17 = true := by decide +kernel
private theorem d3569_c17_end : decodeLadderEnd 3569 549169 d3569_c17 = 556313 := by decide +kernel
private def d3569_c18 : List ℕ := [4, 0, 2, 13, 3, 0, 7, 3, 3, 3, 9, 0, 8, 18, 0, 6, 3, 1, 2, 6, 1, 2, 1, 0, 12, 5, 0, 1, 3, 0, 6, 0, 5, 4, 21, 5, 1, 0, 15, 3, 0, 2, 3, 9, 1, 0, 3, 2, 3, 22]
private theorem d3569_c18_ok : checkPrimeLadder 3569 556313 d3569_c18 = true := by decide +kernel
private theorem d3569_c18_end : decodeLadderEnd 3569 556313 d3569_c18 = 563663 := by decide +kernel
private def d3569_c19 : List ℕ := [3, 11, 1, 2, 3, 17, 6, 5, 1, 7, 1, 0, 1, 14, 9, 1, 1, 7, 14, 22, 1, 1, 3, 1, 11, 7, 9, 2, 10, 4, 0, 1, 14, 4, 7, 12, 1, 11, 1, 10, 1, 1, 10, 1, 9, 2, 6, 7, 1, 5]
private theorem d3569_c19_ok : checkPrimeLadder 3569 563663 d3569_c19 = true := by decide +kernel
private theorem d3569_c19_end : decodeLadderEnd 3569 563663 d3569_c19 = 571001 := by decide +kernel
private def d3569_c20 : List ℕ := [1, 7, 5, 5, 2, 8, 0, 8, 5, 10, 0, 2, 2, 5, 1, 0, 13, 6, 4, 0, 4, 17, 15, 1, 8, 21, 5, 8, 5, 11, 4, 0, 5, 7, 3, 11, 4, 2, 9, 1, 6, 4, 5, 0, 26, 5, 10, 0, 5, 5]
private theorem d3569_c20_ok : checkPrimeLadder 3569 571001 d3569_c20 = true := by decide +kernel
private theorem d3569_c20_end : decodeLadderEnd 3569 571001 d3569_c20 = 578419 := by decide +kernel
private def d3569_c21 : List ℕ := [0, 1, 11, 10, 3, 5, 10, 3, 6, 17, 18, 4, 3, 9, 5, 4, 8, 0, 0, 7, 0, 2, 1, 8, 9, 12, 6, 4, 2, 3, 6, 0, 1, 14, 4, 0, 5, 3, 13, 9, 0, 2, 3, 4, 11, 6, 7, 2, 0, 4]
private theorem d3569_c21_ok : checkPrimeLadder 3569 578419 d3569_c21 = true := by decide +kernel
private theorem d3569_c21_end : decodeLadderEnd 3569 578419 d3569_c21 = 585997 := by decide +kernel
private def d3569_c22 : List ℕ := [4, 4, 1, 1, 2, 3, 4, 1, 2, 7, 3, 2, 0, 13, 1, 2, 1, 4, 13, 1, 3, 4, 4, 5, 3, 4, 17, 4, 19, 3, 1, 5, 0, 1, 5, 3, 4, 10, 2, 1, 0, 2, 10, 3, 8, 10, 9, 7, 6, 1]
private theorem d3569_c22_ok : checkPrimeLadder 3569 585997 d3569_c22 = true := by decide +kernel
private theorem d3569_c22_end : decodeLadderEnd 3569 585997 d3569_c22 = 593767 := by decide +kernel
private def d3569_c23 : List ℕ := [0, 4, 8, 2, 0, 7, 15, 10, 5, 3, 2, 10, 26, 15, 8, 7, 2, 0, 1, 3, 5, 8, 1, 8, 2, 5, 3, 1, 15, 4, 6, 8, 2, 5, 11, 5, 23, 2, 8, 5, 7, 0, 9, 5, 0, 4, 2, 0, 0, 9]
private theorem d3569_c23_ok : checkPrimeLadder 3569 593767 d3569_c23 = true := by decide +kernel
private theorem d3569_c23_end : decodeLadderEnd 3569 593767 d3569_c23 = 601507 := by decide +kernel
private def d3569_c24 : List ℕ := [3, 3, 9, 3, 0, 0, 0, 7, 9, 8, 7, 12, 0, 3, 0, 2, 4, 6, 0, 2, 6, 6, 0, 6, 3, 18, 0, 0, 7, 0, 9, 5, 9, 4, 4, 1, 1, 2, 6, 1, 23, 6, 1, 1, 2, 0, 17, 3, 10, 11]
private theorem d3569_c24_ok : checkPrimeLadder 3569 601507 d3569_c24 = true := by decide +kernel
private theorem d3569_c24_end : decodeLadderEnd 3569 601507 d3569_c24 = 609461 := by decide +kernel
private def d3569_c25 : List ℕ := [6, 4, 11, 9, 4, 2, 0, 4, 10, 2, 7, 25, 3, 5, 0, 2, 7, 0, 4, 1, 1, 5, 3, 7, 2, 0, 20, 15, 2, 12, 2, 8, 7, 5, 2, 8, 8, 3, 1, 9, 1, 2, 8, 5, 9, 8, 5, 1, 5, 6]
private theorem d3569_c25_ok : checkPrimeLadder 3569 609461 d3569_c25 = true := by decide +kernel
private theorem d3569_c25_end : decodeLadderEnd 3569 609461 d3569_c25 = 617453 := by decide +kernel
private def d3569_c26 : List ℕ := [19, 0, 7, 3, 1, 2, 0, 23, 4, 11, 8, 15, 13, 14, 0, 22, 21, 11, 5, 2, 5, 8, 2, 24, 0, 9, 3, 8, 16, 3, 3, 14, 10, 0, 12, 2, 12, 1, 2, 4, 5, 0, 0, 7, 17, 3, 12, 0, 4, 2]
private theorem d3569_c26_ok : checkPrimeLadder 3569 617453 d3569_c26 = true := by decide +kernel
private theorem d3569_c26_end : decodeLadderEnd 3569 617453 d3569_c26 = 625369 := by decide +kernel
private def d3569_c27 : List ℕ := [0, 9, 1, 6, 0, 2, 6, 0, 0, 1, 3, 5, 3, 0, 3, 6, 3, 4, 7, 8, 10, 12, 1, 4, 5, 1, 7, 3, 11, 10, 0, 2, 3, 4, 14, 1, 0, 1, 10, 1, 4, 2, 0, 8, 6, 2, 4, 7, 0, 34]
private theorem d3569_c27_ok : checkPrimeLadder 3569 625369 d3569_c27 = true := by decide +kernel
private theorem d3569_c27_end : decodeLadderEnd 3569 625369 d3569_c27 = 633667 := by decide +kernel
private def d3569_c28 : List ℕ := [5, 3, 1, 5, 0, 4, 1, 8, 0, 5, 4, 0, 5, 7, 2, 18, 2, 7, 6, 19, 5, 0, 4, 3, 14, 40, 0, 13, 5, 14, 23, 2, 9, 10, 9, 1, 3, 20, 4, 6, 1, 8, 9, 5, 22, 2, 9, 7, 15, 2]
private theorem d3569_c28_ok : checkPrimeLadder 3569 633667 d3569_c28 = true := by decide +kernel
private theorem d3569_c28_end : decodeLadderEnd 3569 633667 d3569_c28 = 641813 := by decide +kernel
private def d3569_c29 : List ℕ := [5, 1, 27, 1, 7, 2, 1, 14, 3, 7, 0, 24, 0, 0, 12, 15, 5, 0, 0, 4, 0, 3, 0, 3, 5, 4, 0, 5, 4, 2, 4, 15, 0, 0, 3, 8, 0, 4, 0, 0, 3, 6, 0, 5, 0, 10, 0, 4, 5, 6]
private theorem d3569_c29_ok : checkPrimeLadder 3569 641813 d3569_c29 = true := by decide +kernel
private theorem d3569_c29_end : decodeLadderEnd 3569 641813 d3569_c29 = 650359 := by decide +kernel
private def d3569_c30 : List ℕ := [2, 9, 5, 6, 1, 2, 33, 1, 1, 10, 2, 9, 2, 0, 1, 10, 11, 31, 3, 4, 1, 4, 8, 1, 1, 4, 3, 2, 1, 6, 1, 13, 1, 8, 1, 16, 4, 0, 3, 2, 10, 3, 2, 5, 4, 0, 2, 2, 7, 2]
private theorem d3569_c30_ok : checkPrimeLadder 3569 650359 d3569_c30 = true := by decide +kernel
private theorem d3569_c30_end : decodeLadderEnd 3569 650359 d3569_c30 = 658963 := by decide +kernel
private def d3569_c31 : List ℕ := [5, 2, 0, 7, 3, 2, 7, 2, 0, 7, 0, 1, 8, 6, 1, 14, 0, 1, 0, 10, 2, 6, 10, 0, 2, 4, 9, 2, 6, 0, 6, 0, 0, 6, 3, 14, 9, 3, 1, 3, 3, 18, 5, 4, 2, 27, 13, 0, 0, 6]
private theorem d3569_c31_ok : checkPrimeLadder 3569 658963 d3569_c31 = true := by decide +kernel
private theorem d3569_c31_end : decodeLadderEnd 3569 658963 d3569_c31 = 667727 := by decide +kernel
private def d3569_c32 : List ℕ := [5, 0, 1, 21, 2, 12, 0, 0, 4, 8, 0, 0, 0, 1, 0, 6, 3, 9, 12, 6, 7, 11, 3, 4, 4, 8, 6, 10, 14, 16, 7, 3, 7, 16, 10, 4, 8, 3, 4, 4, 8, 4, 0, 1, 1, 2, 3, 13, 5, 7]
private theorem d3569_c32_ok : checkPrimeLadder 3569 667727 d3569_c32 = true := by decide +kernel
private theorem d3569_c32_end : decodeLadderEnd 3569 667727 d3569_c32 = 676523 := by decide +kernel
private def d3569_c33 : List ℕ := [4, 0, 1, 13, 2, 12, 4, 1, 4, 12, 4, 6, 8, 17, 4, 0, 7, 9, 1, 2, 5, 0, 5, 7, 3, 2, 1, 0, 8, 4, 12, 5, 1, 0, 4, 3, 17, 4, 9, 1, 2, 12, 2, 1, 0, 4, 0, 1, 0, 6]
private theorem d3569_c33_ok : checkPrimeLadder 3569 676523 d3569_c33 = true := by decide +kernel
private theorem d3569_c33_end : decodeLadderEnd 3569 676523 d3569_c33 = 685547 := by decide +kernel
private def d3569_c34 : List ℕ := [0, 12, 0, 11, 4, 3, 15, 0, 3, 6, 0, 3, 3, 2, 3, 6, 0, 0, 6, 0, 7, 0, 3, 0, 5, 7, 0, 2, 12, 1, 2, 4, 3, 0, 2, 9, 6, 10, 4, 3, 4, 7, 20, 1, 7, 7, 30, 2, 10, 15]
private theorem d3569_c34_ok : checkPrimeLadder 3569 685547 d3569_c34 = true := by decide +kernel
private theorem d3569_c34_end : decodeLadderEnd 3569 685547 d3569_c34 = 694651 := by decide +kernel
private def d3569_c35 : List ℕ := [7, 2, 4, 6, 1, 2, 13, 7, 0, 2, 3, 16, 7, 5, 1, 0, 5, 1, 1, 3, 5, 4, 0, 2, 4, 0, 19, 11, 9, 13, 0, 1, 3, 5, 8, 7, 3, 2, 7, 21, 1, 0, 2, 4, 0, 5, 4, 8, 0, 11]
private theorem d3569_c35_ok : checkPrimeLadder 3569 694651 d3569_c35 = true := by decide +kernel
private theorem d3569_c35_end : decodeLadderEnd 3569 694651 d3569_c35 = 703907 := by decide +kernel
private def d3569_c36 : List ℕ := [1, 5, 3, 5, 1, 0, 1, 3, 1, 0, 2, 1, 3, 1, 0, 2, 4, 8, 7, 9, 5, 0, 7, 5, 6, 3, 0, 9, 1, 11, 4, 3, 0, 2, 4, 29, 0, 6, 4, 3, 12, 2, 12, 0, 0, 6, 10, 3, 0, 6]
private theorem d3569_c36_ok : checkPrimeLadder 3569 703907 d3569_c36 = true := by decide +kernel
private theorem d3569_c36_end : decodeLadderEnd 3569 703907 d3569_c36 = 713357 := by decide +kernel
private def d3569_c37 : List ℕ := [11, 25, 3, 0, 8, 7, 12, 5, 9, 1, 8, 1, 9, 5, 0, 11, 10, 4, 12, 11, 9, 1, 17, 21, 14, 1, 0, 4, 5, 1, 0, 2, 7, 0, 22, 8, 1, 4, 1, 9, 1, 6, 1, 3, 20, 10, 0, 2, 1, 0]
private theorem d3569_c37_ok : checkPrimeLadder 3569 713357 d3569_c37 = true := by decide +kernel
private theorem d3569_c37_end : decodeLadderEnd 3569 713357 d3569_c37 = 722723 := by decide +kernel
private def d3569_c38 : List ℕ := [2, 2, 1, 14, 17, 2, 20, 2, 9, 2, 10, 9, 4, 2, 12, 1, 0, 1, 2, 3, 14, 5, 11, 4, 2, 0, 14, 1, 20, 15, 4, 6, 2, 1, 2, 0, 1, 2, 13, 11, 3, 7, 9, 0, 11, 0, 12, 3, 3, 0]
private theorem d3569_c38_ok : checkPrimeLadder 3569 722723 d3569_c38 = true := by decide +kernel
private theorem d3569_c38_end : decodeLadderEnd 3569 722723 d3569_c38 = 732283 := by decide +kernel
private def d3569_c39 : List ℕ := [10, 9, 8, 18, 12, 0, 3, 1, 3, 3, 2, 13, 0, 2, 1, 2, 4, 13, 2, 0, 1, 29, 0, 1, 4, 8, 3, 14, 3, 5, 13, 0, 16, 1, 1, 2, 10, 4, 7, 6, 1, 2, 16, 4, 0, 10, 13, 5, 27, 7]
private theorem d3569_c39_ok : checkPrimeLadder 3569 732283 d3569_c39 = true := by decide +kernel
private theorem d3569_c39_end : decodeLadderEnd 3569 732283 d3569_c39 = 741913 := by decide +kernel
private def d3569_c40 : List ℕ := [1, 8, 0, 2, 6, 5, 11, 29, 23, 7, 11, 5, 2, 0, 8, 11, 2, 5, 7, 12, 7, 3, 4, 0, 10, 0, 2, 4, 3, 4, 9, 14, 1, 3, 10, 2, 2, 3, 2, 3, 8, 0, 4, 5, 7, 8, 1, 2, 0, 7]
private theorem d3569_c40_ok : checkPrimeLadder 3569 741913 d3569_c40 = true := by decide +kernel
private theorem d3569_c40_end : decodeLadderEnd 3569 741913 d3569_c40 = 751763 := by decide +kernel
private def d3569_c41 : List ℕ := [2, 1, 2, 0, 0, 3, 10, 12, 2, 0, 3, 1, 0, 2, 4, 3, 2, 0, 16, 12, 0, 3, 2, 1, 0, 1, 2, 1, 0, 1, 2, 0, 7, 1, 1, 2, 1, 0, 10, 1, 1, 11, 3, 4, 1, 1, 4, 4, 7, 2]
private theorem d3569_c41_ok : checkPrimeLadder 3569 751763 d3569_c41 = true := by decide +kernel
private theorem d3569_c41_end : decodeLadderEnd 3569 751763 d3569_c41 = 762017 := by decide +kernel
private def d3569_c42 : List ℕ := [1, 15, 11, 1, 4, 1, 3, 7, 8, 8, 1, 0, 2, 7, 6, 8, 2, 4, 3, 2, 2, 2, 2, 14, 5, 1, 0, 1, 3, 1, 3, 1, 2, 3, 7, 0, 4, 2, 2, 0, 8, 2, 1, 2, 3, 0, 15, 1, 3, 2]
private theorem d3569_c42_ok : checkPrimeLadder 3569 762017 d3569_c42 = true := by decide +kernel
private theorem d3569_c42_end : decodeLadderEnd 3569 762017 d3569_c42 = 772339 := by decide +kernel
private def d3569_c43 : List ℕ := [9, 16, 8, 10, 8, 0, 13, 0, 3, 11, 4, 5, 7, 6, 6, 5, 1, 0, 0, 3, 9, 3, 6, 3, 2, 1, 8, 1, 1, 1, 4, 0, 5, 0, 1, 7, 11, 0, 4, 4, 4, 4, 11, 6, 5, 6, 1, 2, 7, 4]
private theorem d3569_c43_ok : checkPrimeLadder 3569 772339 d3569_c43 = true := by decide +kernel
private theorem d3569_c43_end : decodeLadderEnd 3569 772339 d3569_c43 = 782711 := by decide +kernel
private def d3569_c44 : List ℕ := [4, 1, 9, 1, 2, 16, 0, 1, 1, 11, 0, 4, 8, 0, 5, 2, 13, 0, 2, 13, 11, 5, 0, 1, 14, 0, 1, 14, 0, 4, 0, 11, 4, 0, 4, 3, 8, 2, 10, 0, 8, 11, 20, 5, 5, 11, 4, 0, 0, 3]
private theorem d3569_c44_ok : checkPrimeLadder 3569 782711 d3569_c44 = true := by decide +kernel
private theorem d3569_c44_end : decodeLadderEnd 3569 782711 d3569_c44 = 793189 := by decide +kernel
private def d3569_c45 : List ℕ := [6, 0, 0, 1, 18, 0, 0, 14, 3, 1, 3, 0, 0, 6, 3, 6, 11, 1, 27, 0, 2, 0, 1, 9, 6, 6, 3, 0, 2, 9, 4, 1, 2, 4, 1, 7, 0, 13, 4, 4, 4, 5, 0, 1, 1, 1, 2, 0, 2, 1]
private theorem d3569_c45_ok : checkPrimeLadder 3569 793189 d3569_c45 = true := by decide +kernel
private theorem d3569_c45_end : decodeLadderEnd 3569 793189 d3569_c45 = 803939 := by decide +kernel
private def d3569_c46 : List ℕ := [1, 1, 0, 1, 8, 6, 1, 4, 5, 7, 3, 2, 6, 5, 0, 1, 3, 1, 0, 7, 6, 1, 6, 5, 1, 12, 1, 0, 5, 1, 11, 0, 1, 11, 8, 5, 3, 1, 2, 14, 5, 0, 4, 8, 8, 8, 10, 0, 8, 4]
private theorem d3569_c46_ok : checkPrimeLadder 3569 803939 d3569_c46 = true := by decide +kernel
private theorem d3569_c46_end : decodeLadderEnd 3569 803939 d3569_c46 = 814799 := by decide +kernel
private def d3569_c47 : List ℕ := [18, 5, 3, 3, 6, 3, 1, 3, 2, 10, 8, 1, 0, 12, 24, 0, 2, 6, 10, 12, 5, 12, 6, 12, 4, 12, 9, 6, 9, 12, 14, 0, 1, 10, 5, 6, 2, 0, 1, 5, 0, 2, 4, 21, 2, 1, 10, 10, 1, 3]
private theorem d3569_c47_ok : checkPrimeLadder 3569 814799 d3569_c47 = true := by decide +kernel
private theorem d3569_c47_end : decodeLadderEnd 3569 814799 d3569_c47 = 825613 := by decide +kernel
private def d3569_c48 : List ℕ := [7, 4, 5, 1, 0, 1, 13, 1, 10, 4, 4, 18, 11, 2, 4, 5, 3, 10, 2, 2, 6, 10, 2, 5, 11, 6, 1, 5, 5, 9, 11, 10, 5, 18, 4, 2, 2, 11, 14, 8, 0, 1, 11, 0, 8, 1, 2, 1, 2, 12]
private theorem d3569_c48_ok : checkPrimeLadder 3569 825613 d3569_c48 = true := by decide +kernel
private theorem d3569_c48_end : decodeLadderEnd 3569 825613 d3569_c48 = 836623 := by decide +kernel
private def d3569_c49 : List ℕ := [9, 0, 0, 4, 15, 14, 3, 1, 2, 7, 0, 9, 9, 11, 1, 0, 39, 8, 19, 5, 1, 0, 0, 2, 4, 5, 4, 8, 6, 11, 3, 11, 13, 3, 4, 1, 31, 5, 1, 7, 6, 5, 4, 6, 4, 1, 4, 2, 0, 7]
private theorem d3569_c49_ok : checkPrimeLadder 3569 836623 d3569_c49 = true := by decide +kernel
private theorem d3569_c49_end : decodeLadderEnd 3569 836623 d3569_c49 = 847741 := by decide +kernel
private def d3569_c50 : List ℕ := [4, 1, 5, 7, 4, 6, 14, 4, 2, 1, 0, 2, 4, 3, 2, 1, 2, 2, 9, 8, 1, 2, 0, 14, 1, 6, 4, 0, 1, 8, 9, 4, 0, 14, 13, 15, 2, 1, 3, 18, 5, 1, 5, 21, 4, 2, 0, 3, 0, 25]
private theorem d3569_c50_ok : checkPrimeLadder 3569 847741 d3569_c50 = true := by decide +kernel
private theorem d3569_c50_end : decodeLadderEnd 3569 847741 d3569_c50 = 859121 := by decide +kernel
private def d3569_c51 : List ℕ := [0, 0, 0, 2, 0, 7, 2, 0, 10, 20, 10, 0, 0, 5, 1, 14, 6, 0, 3, 6, 4, 1, 8, 0, 8, 0, 11, 1, 1, 0, 7, 26, 1, 0, 5, 4, 4, 0, 4, 5, 6, 2, 0, 11, 1, 1, 1, 0, 5, 1]
private theorem d3569_c51_ok : checkPrimeLadder 3569 859121 d3569_c51 = true := by decide +kernel
private theorem d3569_c51_end : decodeLadderEnd 3569 859121 d3569_c51 = 870773 := by decide +kernel
private def d3569_c52 : List ℕ := [7, 7, 6, 10, 0, 1, 3, 4, 14, 8, 2, 2, 14, 11, 2, 3, 1, 3, 1, 3, 1, 0, 14, 10, 3, 1, 3, 1, 0, 2, 10, 0, 10, 5, 3, 4, 8, 1, 3, 17, 16, 5, 13, 6, 15, 5, 6, 1, 17, 3]
private theorem d3569_c52_ok : checkPrimeLadder 3569 870773 d3569_c52 = true := by decide +kernel
private theorem d3569_c52_end : decodeLadderEnd 3569 870773 d3569_c52 = 882439 := by decide +kernel
private def d3569_c53 : List ℕ := [13, 11, 4, 5, 12, 9, 12, 3, 7, 2, 1, 0, 4, 0, 1, 8, 7, 7, 1, 4, 0, 4, 11, 3, 17, 7, 3, 2, 1, 9, 10, 16, 17, 3, 5, 6, 4, 1, 5, 3, 2, 0, 2, 3, 16, 14, 5, 14, 2, 0]
private theorem d3569_c53_ok : checkPrimeLadder 3569 882439 d3569_c53 = true := by decide +kernel
private theorem d3569_c53_end : decodeLadderEnd 3569 882439 d3569_c53 = 894239 := by decide +kernel
private def d3569_c54 : List ℕ := [19, 6, 8, 1, 0, 1, 3, 10, 6, 7, 0, 7, 2, 3, 7, 5, 0, 4, 12, 14, 11, 5, 5, 0, 3, 4, 6, 8, 3, 3, 1, 0, 2, 9, 3, 4, 2, 0, 3, 1, 2, 0, 4, 8, 4, 14, 0, 4, 3, 5]
private theorem d3569_c54_ok : checkPrimeLadder 3569 894239 d3569_c54 = true := by decide +kernel
private theorem d3569_c54_end : decodeLadderEnd 3569 894239 d3569_c54 = 906331 := by decide +kernel
private def d3569_c55 : List ℕ := [13, 1, 0, 8, 3, 5, 3, 4, 1, 11, 1, 12, 13, 2, 4, 1, 6, 7, 4, 5, 1, 0, 1, 1, 1, 34, 16, 11, 10, 1, 16, 10, 5, 8, 0, 2, 7, 0, 13, 17, 14, 2, 12, 10, 8, 14, 2, 11, 0, 4]
private theorem d3569_c55_ok : checkPrimeLadder 3569 906331 d3569_c55 = true := by decide +kernel
private theorem d3569_c55_end : decodeLadderEnd 3569 906331 d3569_c55 = 918397 := by decide +kernel
private def d3569_c56 : List ℕ := [0, 5, 1, 0, 17, 2, 1, 0, 4, 3, 0, 0, 9, 2, 18, 7, 3, 8, 6, 9, 1, 0, 5, 3, 1, 2, 4, 3, 5, 15, 4, 0, 14, 1, 2, 16, 6, 3, 0, 1, 0, 4, 11, 7, 3, 2, 1, 12, 2, 3]
private theorem d3569_c56_ok : checkPrimeLadder 3569 918397 d3569_c56 = true := by decide +kernel
private theorem d3569_c56_end : decodeLadderEnd 3569 918397 d3569_c56 = 930847 := by decide +kernel
private def d3569_c57 : List ℕ := [5, 3, 7, 4, 4, 2, 4, 3, 25, 2, 13, 3, 4, 5, 0, 1, 2, 1, 6, 2, 2, 1, 11, 6, 2, 5, 1, 0, 17, 2, 16, 0, 10, 3, 8, 2, 8, 10, 6, 1, 5, 5, 2, 0, 1, 12, 2, 4, 12, 0]
private theorem d3569_c57_ok : checkPrimeLadder 3569 930847 d3569_c57 = true := by decide +kernel
private theorem d3569_c57_end : decodeLadderEnd 3569 930847 d3569_c57 = 943421 := by decide +kernel
private def d3569_c58 : List ℕ := [17, 1, 8, 4, 2, 6, 7, 6, 9, 0, 6, 2, 0, 6, 15, 9, 1, 6, 20, 1, 0, 2, 12, 0, 5, 1, 6, 5, 10, 0, 1, 26, 7, 3, 11, 3, 4, 7, 8, 0, 7, 7, 1, 1, 4, 1, 11, 1, 7, 0]
private theorem d3569_c58_ok : checkPrimeLadder 3569 943421 d3569_c58 = true := by decide +kernel
private theorem d3569_c58_end : decodeLadderEnd 3569 943421 d3569_c58 = 956119 := by decide +kernel
private def d3569_c59 : List ℕ := [1, 8, 10, 5, 2, 6, 5, 1, 6, 7, 2, 3, 4, 5, 18, 4, 0, 1, 5, 3, 1, 0, 4, 2, 0, 4, 8, 5, 2, 0, 15, 0, 0, 12, 4, 2, 13, 6, 3, 2, 9, 1, 0, 15, 6, 8, 0, 4, 6, 2]
private theorem d3569_c59_ok : checkPrimeLadder 3569 956119 d3569_c59 = true := by decide +kernel
private theorem d3569_c59_end : decodeLadderEnd 3569 956119 d3569_c59 = 969097 := by decide +kernel
private def d3569_c60 : List ℕ := [4, 15, 0, 3, 6, 2, 0, 1, 14, 0, 2, 12, 4, 22, 1, 5, 1, 3, 4, 4, 4, 2, 16, 9, 8, 1, 7, 15, 1, 1, 7, 1, 8, 19, 10, 3, 5, 7, 9, 11, 4, 17, 0, 16, 2, 5, 0, 4, 14, 0]
private theorem d3569_c60_ok : checkPrimeLadder 3569 969097 d3569_c60 = true := by decide +kernel
private theorem d3569_c60_end : decodeLadderEnd 3569 969097 d3569_c60 = 982097 := by decide +kernel
private def d3569_c61 : List ℕ := [4, 2, 2, 2, 0, 10, 12, 7, 2, 3, 5, 4, 4, 2, 12, 4, 8, 9, 3, 6, 4, 3, 3, 8, 1, 15, 2, 10, 0, 3, 0, 3, 12, 0, 8, 0, 4, 12, 0, 1, 2, 1, 4, 4, 6, 1, 13, 10, 5, 13]
private theorem d3569_c61_ok : checkPrimeLadder 3569 982097 d3569_c61 = true := by decide +kernel
private theorem d3569_c61_end : decodeLadderEnd 3569 982097 d3569_c61 = 995399 := by decide +kernel
private def d3569_c62 : List ℕ := [0, 7, 4, 1, 1, 2, 3, 2, 24, 4, 4, 1, 5, 3, 5, 17, 1, 5, 2, 5, 8, 0, 4, 17, 5, 6, 2, 1, 5, 6, 1, 0, 2, 8, 25, 2, 2, 5, 8, 0, 1, 0, 6, 12, 2, 1, 23, 1, 8, 0]
private theorem d3569_c62_ok : checkPrimeLadder 3569 995399 d3569_c62 = true := by decide +kernel
private theorem d3569_c62_end : decodeLadderEnd 3569 995399 d3569_c62 = 1008871 := by decide +kernel
private def d3569_c63 : List ℕ := [0, 1, 23, 0, 15, 6, 1, 3, 11, 6, 7, 3, 3, 2, 4, 5, 4, 9, 9, 2, 0, 11, 10, 6, 13, 2, 9, 2, 0, 5, 1, 9, 8, 1, 18, 10, 1, 5, 4, 3, 1, 2, 10, 0, 0, 5, 8, 20, 2, 10]
private theorem d3569_c63_ok : checkPrimeLadder 3569 1008871 d3569_c63 = true := by decide +kernel
private theorem d3569_c63_end : decodeLadderEnd 3569 1008871 d3569_c63 = 1022467 := by decide +kernel
private def d3569_c64 : List ℕ := [12, 17, 2, 4, 3, 2, 5, 1, 3, 10, 6, 1, 5, 8, 3, 10, 3, 2, 2, 1, 1, 0, 3, 9, 9, 9, 2, 3, 7, 9, 2, 6, 1, 14, 3, 3, 0, 1, 3, 5, 6, 4, 12, 8, 3, 9, 1, 4, 1, 4]
private theorem d3569_c64_ok : checkPrimeLadder 3569 1022467 d3569_c64 = true := by decide +kernel
private theorem d3569_c64_end : decodeLadderEnd 3569 1022467 d3569_c64 = 1036351 := by decide +kernel
private def d3569_c65 : List ℕ := [5, 0, 34, 11, 9, 5, 0, 2, 1, 3, 7, 5, 4, 6, 7, 5, 16, 1, 0, 1, 2, 8, 1, 2, 8, 8, 9, 2, 1, 2, 2, 5, 14, 3, 16, 6, 2, 1, 11, 0, 5, 25, 6, 1, 3, 5, 5, 2, 7, 5]
private theorem d3569_c65_ok : checkPrimeLadder 3569 1036351 d3569_c65 = true := by decide +kernel
private theorem d3569_c65_end : decodeLadderEnd 3569 1036351 d3569_c65 = 1050337 := by decide +kernel
private def d3569_c66 : List ℕ := [0, 6, 13, 2, 1, 8, 1, 9, 2, 1, 9, 2, 1, 3, 5, 3, 6, 7, 12, 8, 1, 3, 1, 3, 1, 10, 4, 4, 14, 1, 3, 5, 3, 1, 2, 9, 17, 4, 7, 6, 1, 8, 3, 8, 0, 1, 5, 13, 3, 13]
private theorem d3569_c66_ok : checkPrimeLadder 3569 1050337 d3569_c66 = true := by decide +kernel
private theorem d3569_c66_end : decodeLadderEnd 3569 1050337 d3569_c66 = 1064593 := by decide +kernel
private def d3569_c67 : List ℕ := [9, 17, 1, 11, 3, 1, 9, 4, 3, 8, 14, 5, 13, 5, 0, 7, 5, 0, 2, 1, 18, 2, 8, 0, 7, 2, 0, 1, 0, 8, 0, 1, 3, 12, 3, 3, 9, 11, 15, 0, 3, 15, 9, 10, 0, 3, 0, 6, 1, 4]
private theorem d3569_c67_ok : checkPrimeLadder 3569 1064593 d3569_c67 = true := by decide +kernel
private theorem d3569_c67_end : decodeLadderEnd 3569 1064593 d3569_c67 = 1079011 := by decide +kernel
private def d3569_c68 : List ℕ := [1, 2, 12, 8, 6, 1, 2, 1, 3, 10, 4, 1, 17, 10, 4, 10, 6, 2, 1, 10, 0, 2, 8, 17, 8, 11, 0, 4, 2, 5, 2, 24, 1, 6, 5, 2, 1, 2, 0, 5, 2, 7, 0, 4, 0, 2, 10, 8, 6, 1]
private theorem d3569_c68_ok : checkPrimeLadder 3569 1079011 d3569_c68 = true := by decide +kernel
private theorem d3569_c68_end : decodeLadderEnd 3569 1079011 d3569_c68 = 1093667 := by decide +kernel
private def d3569_c69 : List ℕ := [2, 6, 1, 15, 15, 11, 9, 4, 3, 6, 3, 0, 6, 3, 6, 2, 6, 3, 0, 7, 7, 2, 4, 1, 7, 1, 6, 7, 2, 4, 0, 2, 1, 0, 2, 0, 5, 3, 4, 2, 1, 4, 0, 0, 19, 0, 1, 8, 5, 6]
private theorem d3569_c69_ok : checkPrimeLadder 3569 1093667 d3569_c69 = true := by decide +kernel
private theorem d3569_c69_end : decodeLadderEnd 3569 1093667 d3569_c69 = 1108619 := by decide +kernel
private def d3569_c70 : List ℕ := [10, 0, 8, 1, 2, 2, 0, 2, 4, 0, 2, 2, 1, 17, 5, 3, 10, 0, 7, 6, 0, 6, 2, 7, 2, 0, 1, 2, 25, 5, 0, 1, 8, 0, 1, 2, 9, 7, 2, 0, 2, 4, 0, 19, 1, 1, 14, 10, 13, 3]
private theorem d3569_c70_ok : checkPrimeLadder 3569 1108619 d3569_c70 = true := by decide +kernel
private theorem d3569_c70_end : decodeLadderEnd 3569 1108619 d3569_c70 = 1123747 := by decide +kernel
private def d3569_c71 : List ℕ := [5, 6, 4, 2, 0, 8, 12, 13, 7, 1, 2, 1, 3, 11, 4, 8, 0, 2, 11, 4, 8, 0, 11, 4, 6, 8, 4, 9, 4, 0, 4, 0, 2, 11, 4, 9, 7, 0, 0, 3, 0, 6, 7, 3, 0, 14, 4, 2, 1, 8]
private theorem d3569_c71_ok : checkPrimeLadder 3569 1123747 d3569_c71 = true := by decide +kernel
private theorem d3569_c71_end : decodeLadderEnd 3569 1123747 d3569_c71 = 1139059 := by decide +kernel
private def d3569_c72 : List ℕ := [12, 1, 14, 10, 2, 9, 9, 6, 13, 2, 7, 1, 4, 20, 0, 23, 1, 1, 6, 7, 1, 4, 1, 2, 0, 2, 6, 1, 1, 5, 9, 20, 3, 2, 7, 0, 7, 0, 1, 5, 5, 3, 4, 6, 17, 1, 3, 4, 3, 8]
private theorem d3569_c72_ok : checkPrimeLadder 3569 1139059 d3569_c72 = true := by decide +kernel
private theorem d3569_c72_end : decodeLadderEnd 3569 1139059 d3569_c72 = 1154513 := by decide +kernel
private def d3569_c73 : List ℕ := [7, 8, 0, 19, 8, 9, 11, 2, 4, 6, 8, 3, 0, 1, 0, 11, 0, 4, 2, 1, 2, 6, 12, 9, 6, 7, 2, 1, 5, 11, 0, 5, 0, 1, 19, 4, 4, 10, 5, 1, 10, 9, 10, 19, 17, 0, 7, 2, 6, 7]
private theorem d3569_c73_ok : checkPrimeLadder 3569 1154513 d3569_c73 = true := by decide +kernel
private theorem d3569_c73_end : decodeLadderEnd 3569 1154513 d3569_c73 = 1170139 := by decide +kernel
private def d3569_c74 : List ℕ := [2, 0, 2, 6, 4, 3, 2, 4, 14, 20, 6, 2, 1, 6, 7, 3, 13, 0, 2, 19, 2, 6, 2, 2, 5, 3, 2, 1, 20, 9, 0, 3, 1, 0, 5, 0, 7, 2, 1, 5, 9, 1, 14, 0, 7, 11, 0, 10, 11, 1]
private theorem d3569_c74_ok : checkPrimeLadder 3569 1170139 d3569_c74 = true := by decide +kernel
private theorem d3569_c74_end : decodeLadderEnd 3569 1170139 d3569_c74 = 1186079 := by decide +kernel
private def d3569_c75 : List ℕ := [0, 1, 11, 0, 4, 1, 4, 2, 0, 7, 10, 8, 4, 6, 7, 7, 1, 5, 10, 14, 2, 4, 2, 0, 4, 2, 3, 1, 2, 3, 2, 1, 17, 0, 4, 0, 10, 2, 9, 7, 2, 1, 20, 1, 2, 3, 1, 15, 5, 1]
private theorem d3569_c75_ok : checkPrimeLadder 3569 1186079 d3569_c75 = true := by decide +kernel
private theorem d3569_c75_end : decodeLadderEnd 3569 1186079 d3569_c75 = 1202303 := by decide +kernel
private def d3569_c76 : List ℕ := [3, 3, 6, 2, 1, 0, 6, 6, 8, 15, 0, 3, 1, 16, 24, 4, 29, 9, 2, 10, 0, 19, 4, 4, 4, 34, 5, 1, 6, 17, 6, 14, 0, 2, 1, 2, 8, 2, 2, 5, 5, 5, 13, 3, 4, 0, 11, 8, 1, 3]
private theorem d3569_c76_ok : checkPrimeLadder 3569 1202303 d3569_c76 = true := by decide +kernel
private theorem d3569_c76_end : decodeLadderEnd 3569 1202303 d3569_c76 = 1218533 := by decide +kernel
private def d3569_c77 : List ℕ := [7, 11, 5, 0, 8, 2, 4, 7, 3, 11, 3, 1, 5, 6, 6, 28, 5, 6, 7, 0, 21, 11, 4, 9, 8, 1, 8, 1, 20, 7, 1, 7, 4, 7, 2, 0, 14, 15, 4, 7, 5, 4, 0, 4, 1, 26, 7, 9, 13, 1]
private theorem d3569_c77_ok : checkPrimeLadder 3569 1218533 d3569_c77 = true := by decide +kernel
private theorem d3569_c77_end : decodeLadderEnd 3569 1218533 d3569_c77 = 1234969 := by decide +kernel
private def d3569_c78 : List ℕ := [3, 1, 0, 4, 8, 0, 5, 17, 7, 3, 10, 2, 0, 11, 2, 13, 5, 6, 1, 8, 11, 0, 26, 0, 1, 6, 0, 3, 6, 5, 3, 3, 4, 6, 6, 9, 5, 6, 1, 2, 9, 3, 7, 13, 0, 2, 1, 15, 4, 8]
private theorem d3569_c78_ok : checkPrimeLadder 3569 1234969 d3569_c78 = true := by decide +kernel
private theorem d3569_c78_end : decodeLadderEnd 3569 1234969 d3569_c78 = 1251797 := by decide +kernel
private def d3569_c79 : List ℕ := [9, 5, 0, 1, 2, 6, 4, 1, 14, 1, 1, 1, 7, 3, 0, 5, 11, 1, 5, 6, 1, 8, 2, 5, 5, 0, 16, 6, 2, 1, 2, 0, 1, 0, 5, 21, 16, 2, 13, 2, 3, 9, 3, 7, 3, 2, 3, 9, 10, 0]
private theorem d3569_c79_ok : checkPrimeLadder 3569 1251797 d3569_c79 = true := by decide +kernel
private theorem d3569_c79_end : decodeLadderEnd 3569 1251797 d3569_c79 = 1268921 := by decide +kernel
private def d3569_c80 : List ℕ := [6, 8, 1, 3, 2, 13, 8, 3, 13, 5, 12, 1, 4, 2, 0, 4, 10, 4, 5, 0, 5, 7, 0, 7, 4, 1, 8, 0, 29, 8, 1, 3, 1, 8, 14, 8, 6, 1, 2, 3, 7, 0, 1, 12, 1, 2, 1, 3, 0, 0]
private theorem d3569_c80_ok : checkPrimeLadder 3569 1268921 d3569_c80 = true := by decide +kernel
private theorem d3569_c80_end : decodeLadderEnd 3569 1268921 d3569_c80 = 1286273 := by decide +kernel
private def d3569_c81 : List ℕ := [0, 5, 0, 3, 0, 12, 10, 5, 7, 0, 3, 0, 3, 0, 5, 9, 4, 7, 0, 2, 16, 0, 7, 1, 1, 2, 0, 2, 3, 4, 5, 9, 4, 5, 0, 7, 1, 2, 0, 2, 8, 11, 8, 4, 5, 26, 8, 3, 5, 7]
private theorem d3569_c81_ok : checkPrimeLadder 3569 1286273 d3569_c81 = true := by decide +kernel
private theorem d3569_c81_end : decodeLadderEnd 3569 1286273 d3569_c81 = 1303903 := by decide +kernel
private def d3569_c82 : List ℕ := [0, 2, 2, 22, 6, 8, 2, 0, 3, 9, 18, 0, 2, 1, 5, 7, 5, 0, 1, 11, 0, 0, 3, 0, 1, 9, 35, 4, 2, 10, 7, 4, 0, 10, 7, 7, 7, 1, 1, 14, 4, 0, 4, 8, 1, 13, 1, 2, 1, 5]
private theorem d3569_c82_ok : checkPrimeLadder 3569 1303903 d3569_c82 = true := by decide +kernel
private theorem d3569_c82_end : decodeLadderEnd 3569 1303903 d3569_c82 = 1321711 := by decide +kernel
private def d3569_c83 : List ℕ := [24, 7, 5, 5, 0, 25, 5, 8, 6, 7, 8, 5, 2, 2, 0, 2, 5, 15, 2, 4, 9, 0, 0, 0, 18, 12, 11, 0, 7, 0, 9, 3, 2, 0, 4, 6, 18, 0, 14, 3, 1, 1, 1, 10, 1, 2, 1, 6, 10, 1]
private theorem d3569_c83_ok : checkPrimeLadder 3569 1321711 d3569_c83 = true := by decide +kernel
private theorem d3569_c83_end : decodeLadderEnd 3569 1321711 d3569_c83 = 1339729 := by decide +kernel
private def d3569_c84 : List ℕ := [10, 5, 9, 2, 0, 1, 1, 0, 5, 10, 3, 4, 0, 5, 1, 18, 1, 0, 8, 8, 8, 4, 0, 8, 1, 8, 48, 4, 2, 4, 3, 0, 12, 3, 6, 2, 0, 3, 4, 0, 14, 0, 9, 4, 0, 2, 2, 63, 5, 12]
private theorem d3569_c84_ok : checkPrimeLadder 3569 1339729 d3569_c84 = true := by decide +kernel
private theorem d3569_c84_end : decodeLadderEnd 3569 1339729 d3569_c84 = 1357927 := by decide +kernel
private def d3569_c85 : List ℕ := [2, 18, 2, 1, 6, 4, 2, 4, 36, 2, 0, 16, 14, 1, 1, 2, 4, 5, 2, 2, 2, 9, 8, 5, 5, 1, 0, 2, 2, 4, 2, 0, 16, 2, 3, 10, 0, 2, 0, 12, 1, 3, 12, 2, 18, 10, 5, 1, 15, 3]
private theorem d3569_c85_ok : checkPrimeLadder 3569 1357927 d3569_c85 = true := by decide +kernel
private theorem d3569_c85_end : decodeLadderEnd 3569 1357927 d3569_c85 = 1376471 := by decide +kernel
private def d3569_c86 : List ℕ := [8, 0, 3, 1, 15, 2, 0, 1, 4, 2, 0, 13, 1, 4, 11, 3, 14, 19, 1, 9, 2, 1, 0, 11, 2, 6, 5, 7, 6, 11, 2, 11, 17, 2, 10, 8, 3, 1, 2, 9, 5, 8, 2, 3, 3, 3, 6, 0, 6, 3]
private theorem d3569_c86_ok : checkPrimeLadder 3569 1376471 d3569_c86 = true := by decide +kernel
private theorem d3569_c86_end : decodeLadderEnd 3569 1376471 d3569_c86 = 1395301 := by decide +kernel
private def d3569_c87 : List ℕ := [6, 0, 3, 1, 6, 0, 0, 11, 10, 3, 0, 11, 7, 0, 7, 7, 4, 8, 7, 1, 1, 13, 7, 12, 10, 11, 6, 7, 10, 2, 17, 3, 1, 8, 0, 4, 0, 2, 4, 5, 0, 5, 2, 4, 2, 14, 2, 0, 6, 2]
private theorem d3569_c87_ok : checkPrimeLadder 3569 1395301 d3569_c87 = true := by decide +kernel
private theorem d3569_c87_end : decodeLadderEnd 3569 1395301 d3569_c87 = 1414423 := by decide +kernel
private def d3569_c88 : List ℕ := [9, 3, 9, 4, 6, 12, 8, 0, 1, 6, 21, 8, 4, 11, 4, 14, 8, 3, 1, 13, 10, 2, 0, 1, 1, 2, 3, 4, 7, 4, 2, 6, 4, 1, 5, 23, 2, 5, 8, 1, 3, 1, 6, 4, 6, 14, 2, 10, 0, 7]
private theorem d3569_c88_ok : checkPrimeLadder 3569 1414423 d3569_c88 = true := by decide +kernel
private theorem d3569_c88_end : decodeLadderEnd 3569 1414423 d3569_c88 = 1433743 := by decide +kernel
private def d3569_c89 : List ℕ := [0, 1, 0, 2, 0, 6, 1, 0, 3, 6, 2, 1, 0, 6, 5, 12, 1, 2, 10, 12, 11, 5, 9, 4, 5, 1, 42, 8, 12, 7, 4, 5, 1, 0, 13, 1, 13, 7, 1, 14, 8, 4, 3, 2, 1, 11, 2, 8, 2, 12]
private theorem d3569_c89_ok : checkPrimeLadder 3569 1433743 d3569_c89 = true := by decide +kernel
private theorem d3569_c89_end : decodeLadderEnd 3569 1433743 d3569_c89 = 1453343 := by decide +kernel
private def d3569_c90 : List ℕ := [10, 8, 2, 0, 2, 7, 0, 2, 0, 6, 0, 18, 0, 9, 0, 0, 9, 9, 2, 4, 5, 9, 0, 9, 1, 33, 4, 28, 1, 14, 6, 4, 7, 1, 10, 4, 5, 0, 1, 8, 7, 10, 10, 15, 18, 1, 9, 8, 1, 3]
private theorem d3569_c90_ok : checkPrimeLadder 3569 1453343 d3569_c90 = true := by decide +kernel
private theorem d3569_c90_end : decodeLadderEnd 3569 1453343 d3569_c90 = 1473149 := by decide +kernel
private def d3569_c91 : List ℕ := [2, 4, 8, 0, 17, 16, 6, 5, 11, 2, 10, 9, 17, 0, 4, 15, 0, 2, 1, 2, 3, 7, 3, 0, 0, 2, 1, 2, 3, 5, 15, 8, 12, 7, 5, 6, 11, 0, 1, 1, 2, 0, 13, 1, 5, 7, 3, 0, 2, 11]
private theorem d3569_c91_ok : checkPrimeLadder 3569 1473149 d3569_c91 = true := by decide +kernel
private theorem d3569_c91_end : decodeLadderEnd 3569 1473149 d3569_c91 = 1493339 := by decide +kernel
private def d3569_c92 : List ℕ := [4, 3, 11, 1, 2, 11, 6, 5, 14, 23, 10, 11, 5, 5, 9, 5, 9, 4, 2, 0, 0, 0, 0, 9, 4, 2, 0, 1, 0, 3, 2, 7, 6, 8, 0, 5, 6, 1, 4, 1, 1, 14, 0, 7, 1, 2, 1, 1, 9, 3]
private theorem d3569_c92_ok : checkPrimeLadder 3569 1493339 d3569_c92 = true := by decide +kernel
private theorem d3569_c92_end : decodeLadderEnd 3569 1493339 d3569_c92 = 1513871 := by decide +kernel
private def d3569_c93 : List ℕ := [2, 1, 9, 1, 2, 8, 11, 3, 1, 14, 2, 12, 7, 2, 6, 5, 3, 3, 5, 3, 3, 1, 0, 3, 11, 19, 0, 0, 21, 3, 18, 2, 3, 3, 22, 14, 4, 0, 10, 4, 4, 2, 0, 1, 14, 1, 7, 16, 0, 4]
private theorem d3569_c93_ok : checkPrimeLadder 3569 1513871 d3569_c93 = true := by decide +kernel
private theorem d3569_c93_end : decodeLadderEnd 3569 1513871 d3569_c93 = 1534591 := by decide +kernel
private def d3569_c94 : List ℕ := [4, 0, 2, 5, 17, 7, 6, 5, 7, 3, 4, 5, 5, 8, 2, 3, 1, 12, 9, 5, 6, 1, 14, 0, 9, 1, 9, 11, 0, 0, 10, 2, 1, 0, 2, 7, 1, 2, 0, 2, 1, 0, 5, 0, 14, 6, 1, 2, 12, 4]
private theorem d3569_c94_ok : checkPrimeLadder 3569 1534591 d3569_c94 = true := by decide +kernel
private theorem d3569_c94_end : decodeLadderEnd 3569 1534591 d3569_c94 = 1555717 := by decide +kernel
private def d3569_c95 : List ℕ := [2, 5, 1, 0, 5, 1, 5, 2, 8, 3, 2, 1, 5, 6, 2, 1, 5, 3, 18, 23, 1, 0, 3, 0, 11, 7, 2, 3, 1, 2, 4, 0, 5, 3, 0, 10, 1, 2, 10, 6, 4, 8, 3, 2, 3, 2, 10, 3, 7, 2]
private theorem d3569_c95_ok : checkPrimeLadder 3569 1555717 d3569_c95 = true := by decide +kernel
private theorem d3569_c95_end : decodeLadderEnd 3569 1555717 d3569_c95 = 1577183 := by decide +kernel
private def d3569_c96 : List ℕ := [0, 2, 17, 0, 5, 1, 6, 1, 2, 0, 13, 0, 10, 3, 1, 2, 9, 5, 0, 26, 3, 1, 11, 1, 5, 1, 0, 0, 0, 6, 2, 27, 7, 3, 3, 4, 4, 2, 4, 7, 7, 3, 7, 1, 5, 1, 1, 4, 18, 11]
private theorem d3569_c96_ok : checkPrimeLadder 3569 1577183 d3569_c96 = true := by decide +kernel
private theorem d3569_c96_end : decodeLadderEnd 3569 1577183 d3569_c96 = 1598873 := by decide +kernel
private def d3569_c97 : List ℕ := [0, 29, 2, 32, 2, 3, 1, 0, 2, 8, 5, 10, 3, 10, 14, 15, 7, 4, 3, 5, 18, 6, 3, 6, 9, 6, 1, 18, 2, 4, 2, 3, 10, 0, 11, 1, 6, 2, 1, 13, 0, 26, 6, 1, 1, 2, 3, 2, 6, 22]
private theorem d3569_c97_ok : checkPrimeLadder 3569 1598873 d3569_c97 = true := by decide +kernel
private theorem d3569_c97_end : decodeLadderEnd 3569 1598873 d3569_c97 = 1620679 := by decide +kernel
private def d3569_c98 : List ℕ := [0, 2, 14, 7, 12, 7, 3, 4, 2, 29, 0, 8, 13, 2, 8, 14, 0, 1, 14, 4, 6, 0, 3, 11, 18, 0, 12, 10, 2, 1, 14, 0, 7, 19, 4, 4, 11, 9, 4, 7, 23, 0, 23, 0, 5, 3, 11, 1, 5, 2]
private theorem d3569_c98_ok : checkPrimeLadder 3569 1620679 d3569_c98 = true := by decide +kernel
private theorem d3569_c98_end : decodeLadderEnd 3569 1620679 d3569_c98 = 1642769 := by decide +kernel
private def d3569_c99 : List ℕ := [4, 6, 13, 8, 2, 0, 7, 6, 10, 2, 3, 43, 5, 2, 0, 12, 0, 9, 13, 0, 6, 3, 0, 0, 5, 4, 0, 12, 41, 0, 1, 1, 19, 10, 5, 4, 7, 0, 2, 1, 0, 4, 5, 0, 1, 5, 5, 16, 6, 1]
private theorem d3569_c99_ok : checkPrimeLadder 3569 1642769 d3569_c99 = true := by decide +kernel
private theorem d3569_c99_end : decodeLadderEnd 3569 1642769 d3569_c99 = 1665271 := by decide +kernel
private def d3569_c100 : List ℕ := [14, 12, 5, 10, 5, 3, 4, 2, 2, 0, 1, 3, 0, 3, 5, 22, 2, 12, 1, 2, 6, 4, 2, 9, 1, 11, 4, 13, 0, 8, 7, 12, 5, 0, 1, 4, 7, 11, 4, 3, 2, 0, 4, 0, 7, 0, 1, 3, 1, 0]
private theorem d3569_c100_ok : checkPrimeLadder 3569 1665271 d3569_c100 = true := by decide +kernel
private theorem d3569_c100_end : decodeLadderEnd 3569 1665271 d3569_c100 = 1688231 := by decide +kernel
private def d3569_c101 : List ℕ := [11, 20, 16, 3, 4, 11, 2, 2, 3, 10, 8, 6, 4, 2, 7, 0, 11, 3, 1, 14, 3, 6, 1, 3, 12, 10, 2, 4, 0, 1, 5, 18, 1, 1, 5, 3, 7, 1, 4, 8, 12, 13, 12, 1, 5, 8, 8, 5, 18, 4]
private theorem d3569_c101_ok : checkPrimeLadder 3569 1688231 d3569_c101 = true := by decide +kernel
private theorem d3569_c101_end : decodeLadderEnd 3569 1688231 d3569_c101 = 1711351 := by decide +kernel
private def d3569_c102 : List ℕ := [5, 5, 2, 6, 9, 5, 0, 1, 14, 0, 0, 1, 5, 0, 4, 9, 6, 5, 1, 1, 4, 7, 0, 13, 1, 1, 13, 4, 13, 7, 1, 1, 2, 4, 12, 3, 2, 5, 4, 3, 2, 1, 12, 2, 7, 3, 1, 2, 0, 4]
private theorem d3569_c102_ok : checkPrimeLadder 3569 1711351 d3569_c102 = true := by decide +kernel
private theorem d3569_c102_end : decodeLadderEnd 3569 1711351 d3569_c102 = 1735009 := by decide +kernel
private def d3569_c103 : List ℕ := [9, 1, 5, 1, 2, 1, 8, 0, 13, 11, 1, 3, 2, 0, 4, 4, 2, 0, 4, 1, 4, 2, 6, 4, 1, 1, 4, 8, 9, 6, 1, 3, 20, 4, 5, 0, 2, 5, 14, 4, 2, 8, 12, 13, 3, 4, 2, 3, 28, 3]
private theorem d3569_c103_ok : checkPrimeLadder 3569 1735009 d3569_c103 = true := by decide +kernel
private theorem d3569_c103_end : decodeLadderEnd 3569 1735009 d3569_c103 = 1758929 := by decide +kernel
private def d3569_c104 : List ℕ := [11, 12, 0, 1, 2, 1, 5, 4, 6, 4, 0, 2, 15, 2, 6, 5, 4, 1, 4, 1, 0, 8, 4, 7, 1, 2, 3, 14, 2, 1, 2, 6, 1, 6, 2, 4, 2, 3, 5, 21, 16, 0, 15, 0, 2, 15, 15, 1, 6, 12]
private theorem d3569_c104_ok : checkPrimeLadder 3569 1758929 d3569_c104 = true := by decide +kernel
private theorem d3569_c104_end : decodeLadderEnd 3569 1758929 d3569_c104 = 1783163 := by decide +kernel
private def d3569_c105 : List ℕ := [9, 2, 1, 12, 5, 1, 0, 4, 1, 10, 8, 7, 9, 10, 8, 7, 3, 1, 15, 1, 8, 0, 26, 16, 3, 1, 9, 2, 1, 0, 7, 5, 13, 0, 5, 7, 6, 2, 1, 6, 2, 7, 14, 6, 6, 3, 6, 1, 2, 4]
private theorem d3569_c105_ok : checkPrimeLadder 3569 1783163 d3569_c105 = true := by decide +kernel
private theorem d3569_c105_end : decodeLadderEnd 3569 1783163 d3569_c105 = 1807697 := by decide +kernel
private def d3569_c106 : List ℕ := [18, 2, 1, 3, 13, 5, 7, 0, 8, 10, 4, 1, 3, 13, 8, 6, 4, 12, 2, 7, 5, 5, 9, 17, 1, 2, 12, 3, 12, 4, 3, 0, 3, 9, 5, 9, 9, 6, 7, 9, 1, 0, 1, 1, 5, 3, 10, 20, 3, 14]
private theorem d3569_c106_ok : checkPrimeLadder 3569 1807697 d3569_c106 = true := by decide +kernel
private theorem d3569_c106_end : decodeLadderEnd 3569 1807697 d3569_c106 = 1832513 := by decide +kernel
private def d3569_c107 : List ℕ := [1, 3, 1, 14, 5, 7, 0, 1, 0, 4, 0, 5, 7, 2, 3, 10, 2, 3, 2, 4, 5, 7, 6, 5, 4, 23, 0, 6, 12, 6, 0, 4, 2, 4, 19, 4, 2, 1, 10, 4, 3, 4, 5, 6, 1, 14, 0, 3, 4, 2]
private theorem d3569_c107_ok : checkPrimeLadder 3569 1832513 d3569_c107 = true := by decide +kernel
private theorem d3569_c107_end : decodeLadderEnd 3569 1832513 d3569_c107 = 1857829 := by decide +kernel
private def d3569_c108 : List ℕ := [3, 1, 6, 4, 12, 2, 5, 1, 6, 4, 0, 6, 5, 9, 0, 0, 1, 2, 9, 16, 8, 9, 9, 1, 0, 3, 5, 1, 3, 2, 4, 21, 2, 6, 7, 4, 5, 1, 5, 11, 4, 2, 8, 9, 2, 5, 4, 2, 11, 6]
private theorem d3569_c108_ok : checkPrimeLadder 3569 1857829 d3569_c108 = true := by decide +kernel
private theorem d3569_c108_end : decodeLadderEnd 3569 1857829 d3569_c108 = 1883477 := by decide +kernel
private def d3569_c109 : List ℕ := [5, 1, 1, 2, 7, 20, 3, 0, 9, 3, 1, 8, 3, 4, 5, 12, 13, 2, 7, 3, 7, 5, 15, 10, 23, 0, 2, 0, 1, 7, 2, 0, 2, 7, 12, 1, 3, 13, 9, 7, 2, 2, 0, 7, 0, 4, 14, 12, 12, 4]
private theorem d3569_c109_ok : checkPrimeLadder 3569 1883477 d3569_c109 = true := by decide +kernel
private theorem d3569_c109_end : decodeLadderEnd 3569 1883477 d3569_c109 = 1909409 := by decide +kernel
private def d3569_c110 : List ℕ := [8, 16, 11, 4, 5, 6, 0, 1, 7, 1, 5, 4, 22, 15, 11, 0, 14, 6, 4, 23, 13, 10, 14, 8, 0, 1, 9, 1, 2, 2, 3, 10, 6, 2, 1, 7, 3, 2, 1, 8, 4, 6, 9, 3, 0, 5, 0, 4, 1, 0]
private theorem d3569_c110_ok : checkPrimeLadder 3569 1909409 d3569_c110 = true := by decide +kernel
private theorem d3569_c110_end : decodeLadderEnd 3569 1909409 d3569_c110 = 1935691 := by decide +kernel
private def d3569_c111 : List ℕ := [5, 4, 19, 13, 1, 4, 6, 5, 1, 4, 6, 5, 11, 4, 0, 7, 2, 2, 3, 22, 2, 0, 2, 10, 2, 1, 2, 1, 5, 3, 6, 3, 1, 0, 6, 2, 6, 1, 3, 1, 4, 2, 0, 8, 6, 8, 0, 4, 2, 4]
private theorem d3569_c111_ok : checkPrimeLadder 3569 1935691 d3569_c111 = true := by decide +kernel
private theorem d3569_c111_end : decodeLadderEnd 3569 1935691 d3569_c111 = 1962503 := by decide +kernel
private def d3569_c112 : List ℕ := [7, 10, 0, 4, 3, 1, 0, 2, 5, 7, 3, 8, 4, 5, 2, 0, 3, 1, 0, 0, 3, 11, 10, 6, 0, 0, 11, 3, 22, 1, 1, 25, 5, 3, 1, 2, 1, 9, 7, 1, 1, 3, 5, 2, 4, 2, 0, 1, 3, 17]
private theorem d3569_c112_ok : checkPrimeLadder 3569 1962503 d3569_c112 = true := by decide +kernel
private theorem d3569_c112_end : decodeLadderEnd 3569 1962503 d3569_c112 = 1989683 := by decide +kernel
private def d3569_c113 : List ℕ := [1, 3, 25, 0, 0, 6, 2, 3, 9, 7, 5, 6, 1, 0, 3, 2, 4, 0, 7, 1, 1, 1, 4, 8, 16, 0, 1, 5, 13, 7, 7, 3, 1, 3, 1, 6, 7, 8, 8, 9, 7, 8, 0, 2, 15, 4, 0, 0, 0, 9]
private theorem d3569_c113_ok : checkPrimeLadder 3569 1989683 d3569_c113 = true := by decide +kernel
private theorem d3569_c113_end : decodeLadderEnd 3569 1989683 d3569_c113 = 2017217 := by decide +kernel
private def d3569_c114 : List ℕ := [14, 4, 0, 9, 3, 2, 2, 3, 4, 5, 1, 6, 19, 4, 2, 3, 1, 1, 3, 14, 8, 4, 0, 2, 2, 1, 0, 1, 2, 8, 0, 5, 6, 4, 12, 3, 0, 0, 21, 0, 3, 2, 9, 9, 1, 1, 2, 1, 0, 7]
private theorem d3569_c114_ok : checkPrimeLadder 3569 2017217 d3569_c114 = true := by decide +kernel
private theorem d3569_c114_end : decodeLadderEnd 3569 2017217 d3569_c114 = 2045191 := by decide +kernel
private def d3569_c115 : List ℕ := [1, 5, 1, 13, 4, 3, 2, 4, 0, 1, 2, 12, 11, 2, 2, 1, 8, 12, 31, 4, 2, 0, 1, 3, 3, 0, 14, 3, 1, 18, 5, 10, 6, 2, 1, 3, 5, 3, 4, 4, 5, 3, 1, 2, 4, 5, 6, 17, 5, 4]
private theorem d3569_c115_ok : checkPrimeLadder 3569 2045191 d3569_c115 = true := by decide +kernel
private theorem d3569_c115_end : decodeLadderEnd 3569 2045191 d3569_c115 = 2073469 := by decide +kernel
private def d3569_c116 : List ℕ := [9, 1, 0, 1, 8, 5, 36, 2, 9, 3, 0, 1, 11, 4, 18, 6, 0, 5, 1, 11, 4, 2, 0, 5, 7, 0, 2, 4, 0, 1, 8, 1, 4, 9, 1, 8, 6, 2, 1, 0, 7, 9, 14, 5, 6, 0, 8, 0, 16, 2]
private theorem d3569_c116_ok : checkPrimeLadder 3569 2073469 d3569_c116 = true := by decide +kernel
private theorem d3569_c116_end : decodeLadderEnd 3569 2073469 d3569_c116 = 2102137 := by decide +kernel
private def d3569_c117 : List ℕ := [4, 2, 1, 17, 1, 2, 0, 4, 5, 6, 4, 1, 1, 10, 2, 0, 8, 3, 2, 10, 0, 5, 1, 8, 0, 5, 2, 2, 5, 5, 1, 9, 0, 0, 4, 3, 2, 1, 15, 2, 4, 9, 35, 1, 10, 19, 7, 4, 13, 2]
private theorem d3569_c117_ok : checkPrimeLadder 3569 2102137 d3569_c117 = true := by decide +kernel
private theorem d3569_c117_end : decodeLadderEnd 3569 2102137 d3569_c117 = 2131223 := by decide +kernel
private def d3569_c118 : List ℕ := [3, 1, 5, 0, 1, 8, 7, 6, 2, 1, 2, 12, 5, 7, 2, 9, 8, 4, 3, 16, 0, 0, 6, 0, 3, 2, 6, 0, 0, 15, 4, 1, 7, 4, 8, 7, 0, 7, 4, 2, 6, 4, 5, 6, 8, 4, 2, 20, 0, 8]
private theorem d3569_c118_ok : checkPrimeLadder 3569 2131223 d3569_c118 = true := by decide +kernel
private theorem d3569_c118_end : decodeLadderEnd 3569 2131223 d3569_c118 = 2160749 := by decide +kernel
private def d3569_c119 : List ℕ := [2, 2, 2, 8, 3, 15, 0, 2, 0, 6, 0, 0, 9, 9, 4, 3, 4, 3, 2, 0, 5, 10, 16, 4, 4, 10, 1, 9, 2, 2, 5, 11, 5, 2, 6, 11, 1, 3, 5, 4, 3, 1, 5, 0, 4, 5, 1, 5, 1, 3]
private theorem d3569_c119_ok : checkPrimeLadder 3569 2160749 d3569_c119 = true := by decide +kernel
private theorem d3569_c119_end : decodeLadderEnd 3569 2160749 d3569_c119 = 2190737 := by decide +kernel
private def d3569_c120 : List ℕ := [5, 0, 1, 2, 9, 7, 2, 6, 14, 0, 4, 14, 9, 2, 8, 0, 8, 5, 25, 11, 6, 5, 14, 5, 2, 5, 3, 0, 3, 0, 4, 3, 17, 1, 2, 7, 6, 1, 6, 1, 5, 0, 5, 9, 4, 1, 4, 1, 1, 5]
private theorem d3569_c120_ok : checkPrimeLadder 3569 2190737 d3569_c120 = true := by decide +kernel
private theorem d3569_c120_end : decodeLadderEnd 3569 2190737 d3569_c120 = 2221069 := by decide +kernel
private def d3569_c121 : List ℕ := [9, 1, 2, 6, 1, 0, 2, 1, 2, 5, 1, 14, 15, 4, 15, 2, 3, 4, 15, 11, 0, 1, 7, 7, 1, 7, 3, 8]
private theorem d3569_c121_ok : checkPrimeLadder 3569 2221069 d3569_c121 = true := by decide +kernel
private theorem d3569_c121_end : decodeLadderEnd 3569 2221069 d3569_c121 = 2238239 := by decide +kernel

-- =============================================================================
-- SECTION 4: BALANCED BLOCK DISPATCH FOR [440871, 2237951)
-- =============================================================================

private theorem bridge_block_0 {x : ℕ} (hlo : 440871 ≤ x) (hhi : x < 501841) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 446597 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c0 440871 x d3569_c0_ok hlo (by rw [d3569_c0_end]; exact hlt)
  rcases lt_or_ge x 452279 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c1 446597 x d3569_c1_ok hlo (by rw [d3569_c1_end]; exact hlt)
  rcases lt_or_ge x 458197 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c2 452279 x d3569_c2_ok hlo (by rw [d3569_c2_end]; exact hlt)
  rcases lt_or_ge x 464141 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c3 458197 x d3569_c3_ok hlo (by rw [d3569_c3_end]; exact hlt)
  rcases lt_or_ge x 470179 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c4 464141 x d3569_c4_ok hlo (by rw [d3569_c4_end]; exact hlt)
  rcases lt_or_ge x 476429 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c5 470179 x d3569_c5_ok hlo (by rw [d3569_c5_end]; exact hlt)
  rcases lt_or_ge x 482689 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c6 476429 x d3569_c6_ok hlo (by rw [d3569_c6_end]; exact hlt)
  rcases lt_or_ge x 489019 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c7 482689 x d3569_c7_ok hlo (by rw [d3569_c7_end]; exact hlt)
  rcases lt_or_ge x 495307 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c8 489019 x d3569_c8_ok hlo (by rw [d3569_c8_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c9 495307 x d3569_c9_ok hlo (by rw [d3569_c9_end]; exact hhi)

private theorem bridge_block_1 {x : ℕ} (hlo : 501841 ≤ x) (hhi : x < 571001) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 508373 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c10 501841 x d3569_c10_ok hlo (by rw [d3569_c10_end]; exact hlt)
  rcases lt_or_ge x 514967 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c11 508373 x d3569_c11_ok hlo (by rw [d3569_c11_end]; exact hlt)
  rcases lt_or_ge x 521539 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c12 514967 x d3569_c12_ok hlo (by rw [d3569_c12_end]; exact hlt)
  rcases lt_or_ge x 528313 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c13 521539 x d3569_c13_ok hlo (by rw [d3569_c13_end]; exact hlt)
  rcases lt_or_ge x 535061 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c14 528313 x d3569_c14_ok hlo (by rw [d3569_c14_end]; exact hlt)
  rcases lt_or_ge x 542149 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c15 535061 x d3569_c15_ok hlo (by rw [d3569_c15_end]; exact hlt)
  rcases lt_or_ge x 549169 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c16 542149 x d3569_c16_ok hlo (by rw [d3569_c16_end]; exact hlt)
  rcases lt_or_ge x 556313 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c17 549169 x d3569_c17_ok hlo (by rw [d3569_c17_end]; exact hlt)
  rcases lt_or_ge x 563663 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c18 556313 x d3569_c18_ok hlo (by rw [d3569_c18_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c19 563663 x d3569_c19_ok hlo (by rw [d3569_c19_end]; exact hhi)

private theorem bridge_block_2 {x : ℕ} (hlo : 571001 ≤ x) (hhi : x < 650359) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 578419 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c20 571001 x d3569_c20_ok hlo (by rw [d3569_c20_end]; exact hlt)
  rcases lt_or_ge x 585997 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c21 578419 x d3569_c21_ok hlo (by rw [d3569_c21_end]; exact hlt)
  rcases lt_or_ge x 593767 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c22 585997 x d3569_c22_ok hlo (by rw [d3569_c22_end]; exact hlt)
  rcases lt_or_ge x 601507 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c23 593767 x d3569_c23_ok hlo (by rw [d3569_c23_end]; exact hlt)
  rcases lt_or_ge x 609461 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c24 601507 x d3569_c24_ok hlo (by rw [d3569_c24_end]; exact hlt)
  rcases lt_or_ge x 617453 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c25 609461 x d3569_c25_ok hlo (by rw [d3569_c25_end]; exact hlt)
  rcases lt_or_ge x 625369 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c26 617453 x d3569_c26_ok hlo (by rw [d3569_c26_end]; exact hlt)
  rcases lt_or_ge x 633667 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c27 625369 x d3569_c27_ok hlo (by rw [d3569_c27_end]; exact hlt)
  rcases lt_or_ge x 641813 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c28 633667 x d3569_c28_ok hlo (by rw [d3569_c28_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c29 641813 x d3569_c29_ok hlo (by rw [d3569_c29_end]; exact hhi)

private theorem bridge_block_3 {x : ℕ} (hlo : 650359 ≤ x) (hhi : x < 741913) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 658963 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c30 650359 x d3569_c30_ok hlo (by rw [d3569_c30_end]; exact hlt)
  rcases lt_or_ge x 667727 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c31 658963 x d3569_c31_ok hlo (by rw [d3569_c31_end]; exact hlt)
  rcases lt_or_ge x 676523 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c32 667727 x d3569_c32_ok hlo (by rw [d3569_c32_end]; exact hlt)
  rcases lt_or_ge x 685547 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c33 676523 x d3569_c33_ok hlo (by rw [d3569_c33_end]; exact hlt)
  rcases lt_or_ge x 694651 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c34 685547 x d3569_c34_ok hlo (by rw [d3569_c34_end]; exact hlt)
  rcases lt_or_ge x 703907 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c35 694651 x d3569_c35_ok hlo (by rw [d3569_c35_end]; exact hlt)
  rcases lt_or_ge x 713357 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c36 703907 x d3569_c36_ok hlo (by rw [d3569_c36_end]; exact hlt)
  rcases lt_or_ge x 722723 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c37 713357 x d3569_c37_ok hlo (by rw [d3569_c37_end]; exact hlt)
  rcases lt_or_ge x 732283 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c38 722723 x d3569_c38_ok hlo (by rw [d3569_c38_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c39 732283 x d3569_c39_ok hlo (by rw [d3569_c39_end]; exact hhi)

private theorem bridge_block_4 {x : ℕ} (hlo : 741913 ≤ x) (hhi : x < 847741) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 751763 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c40 741913 x d3569_c40_ok hlo (by rw [d3569_c40_end]; exact hlt)
  rcases lt_or_ge x 762017 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c41 751763 x d3569_c41_ok hlo (by rw [d3569_c41_end]; exact hlt)
  rcases lt_or_ge x 772339 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c42 762017 x d3569_c42_ok hlo (by rw [d3569_c42_end]; exact hlt)
  rcases lt_or_ge x 782711 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c43 772339 x d3569_c43_ok hlo (by rw [d3569_c43_end]; exact hlt)
  rcases lt_or_ge x 793189 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c44 782711 x d3569_c44_ok hlo (by rw [d3569_c44_end]; exact hlt)
  rcases lt_or_ge x 803939 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c45 793189 x d3569_c45_ok hlo (by rw [d3569_c45_end]; exact hlt)
  rcases lt_or_ge x 814799 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c46 803939 x d3569_c46_ok hlo (by rw [d3569_c46_end]; exact hlt)
  rcases lt_or_ge x 825613 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c47 814799 x d3569_c47_ok hlo (by rw [d3569_c47_end]; exact hlt)
  rcases lt_or_ge x 836623 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c48 825613 x d3569_c48_ok hlo (by rw [d3569_c48_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c49 836623 x d3569_c49_ok hlo (by rw [d3569_c49_end]; exact hhi)

private theorem bridge_block_5 {x : ℕ} (hlo : 847741 ≤ x) (hhi : x < 969097) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 859121 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c50 847741 x d3569_c50_ok hlo (by rw [d3569_c50_end]; exact hlt)
  rcases lt_or_ge x 870773 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c51 859121 x d3569_c51_ok hlo (by rw [d3569_c51_end]; exact hlt)
  rcases lt_or_ge x 882439 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c52 870773 x d3569_c52_ok hlo (by rw [d3569_c52_end]; exact hlt)
  rcases lt_or_ge x 894239 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c53 882439 x d3569_c53_ok hlo (by rw [d3569_c53_end]; exact hlt)
  rcases lt_or_ge x 906331 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c54 894239 x d3569_c54_ok hlo (by rw [d3569_c54_end]; exact hlt)
  rcases lt_or_ge x 918397 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c55 906331 x d3569_c55_ok hlo (by rw [d3569_c55_end]; exact hlt)
  rcases lt_or_ge x 930847 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c56 918397 x d3569_c56_ok hlo (by rw [d3569_c56_end]; exact hlt)
  rcases lt_or_ge x 943421 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c57 930847 x d3569_c57_ok hlo (by rw [d3569_c57_end]; exact hlt)
  rcases lt_or_ge x 956119 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c58 943421 x d3569_c58_ok hlo (by rw [d3569_c58_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c59 956119 x d3569_c59_ok hlo (by rw [d3569_c59_end]; exact hhi)

private theorem bridge_block_6 {x : ℕ} (hlo : 969097 ≤ x) (hhi : x < 1108619) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 982097 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c60 969097 x d3569_c60_ok hlo (by rw [d3569_c60_end]; exact hlt)
  rcases lt_or_ge x 995399 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c61 982097 x d3569_c61_ok hlo (by rw [d3569_c61_end]; exact hlt)
  rcases lt_or_ge x 1008871 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c62 995399 x d3569_c62_ok hlo (by rw [d3569_c62_end]; exact hlt)
  rcases lt_or_ge x 1022467 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c63 1008871 x d3569_c63_ok hlo (by rw [d3569_c63_end]; exact hlt)
  rcases lt_or_ge x 1036351 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c64 1022467 x d3569_c64_ok hlo (by rw [d3569_c64_end]; exact hlt)
  rcases lt_or_ge x 1050337 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c65 1036351 x d3569_c65_ok hlo (by rw [d3569_c65_end]; exact hlt)
  rcases lt_or_ge x 1064593 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c66 1050337 x d3569_c66_ok hlo (by rw [d3569_c66_end]; exact hlt)
  rcases lt_or_ge x 1079011 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c67 1064593 x d3569_c67_ok hlo (by rw [d3569_c67_end]; exact hlt)
  rcases lt_or_ge x 1093667 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c68 1079011 x d3569_c68_ok hlo (by rw [d3569_c68_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c69 1093667 x d3569_c69_ok hlo (by rw [d3569_c69_end]; exact hhi)

private theorem bridge_block_7 {x : ℕ} (hlo : 1108619 ≤ x) (hhi : x < 1268921) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 1123747 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c70 1108619 x d3569_c70_ok hlo (by rw [d3569_c70_end]; exact hlt)
  rcases lt_or_ge x 1139059 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c71 1123747 x d3569_c71_ok hlo (by rw [d3569_c71_end]; exact hlt)
  rcases lt_or_ge x 1154513 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c72 1139059 x d3569_c72_ok hlo (by rw [d3569_c72_end]; exact hlt)
  rcases lt_or_ge x 1170139 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c73 1154513 x d3569_c73_ok hlo (by rw [d3569_c73_end]; exact hlt)
  rcases lt_or_ge x 1186079 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c74 1170139 x d3569_c74_ok hlo (by rw [d3569_c74_end]; exact hlt)
  rcases lt_or_ge x 1202303 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c75 1186079 x d3569_c75_ok hlo (by rw [d3569_c75_end]; exact hlt)
  rcases lt_or_ge x 1218533 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c76 1202303 x d3569_c76_ok hlo (by rw [d3569_c76_end]; exact hlt)
  rcases lt_or_ge x 1234969 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c77 1218533 x d3569_c77_ok hlo (by rw [d3569_c77_end]; exact hlt)
  rcases lt_or_ge x 1251797 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c78 1234969 x d3569_c78_ok hlo (by rw [d3569_c78_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c79 1251797 x d3569_c79_ok hlo (by rw [d3569_c79_end]; exact hhi)

private theorem bridge_block_8 {x : ℕ} (hlo : 1268921 ≤ x) (hhi : x < 1453343) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 1286273 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c80 1268921 x d3569_c80_ok hlo (by rw [d3569_c80_end]; exact hlt)
  rcases lt_or_ge x 1303903 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c81 1286273 x d3569_c81_ok hlo (by rw [d3569_c81_end]; exact hlt)
  rcases lt_or_ge x 1321711 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c82 1303903 x d3569_c82_ok hlo (by rw [d3569_c82_end]; exact hlt)
  rcases lt_or_ge x 1339729 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c83 1321711 x d3569_c83_ok hlo (by rw [d3569_c83_end]; exact hlt)
  rcases lt_or_ge x 1357927 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c84 1339729 x d3569_c84_ok hlo (by rw [d3569_c84_end]; exact hlt)
  rcases lt_or_ge x 1376471 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c85 1357927 x d3569_c85_ok hlo (by rw [d3569_c85_end]; exact hlt)
  rcases lt_or_ge x 1395301 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c86 1376471 x d3569_c86_ok hlo (by rw [d3569_c86_end]; exact hlt)
  rcases lt_or_ge x 1414423 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c87 1395301 x d3569_c87_ok hlo (by rw [d3569_c87_end]; exact hlt)
  rcases lt_or_ge x 1433743 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c88 1414423 x d3569_c88_ok hlo (by rw [d3569_c88_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c89 1433743 x d3569_c89_ok hlo (by rw [d3569_c89_end]; exact hhi)

private theorem bridge_block_9 {x : ℕ} (hlo : 1453343 ≤ x) (hhi : x < 1665271) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 1473149 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c90 1453343 x d3569_c90_ok hlo (by rw [d3569_c90_end]; exact hlt)
  rcases lt_or_ge x 1493339 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c91 1473149 x d3569_c91_ok hlo (by rw [d3569_c91_end]; exact hlt)
  rcases lt_or_ge x 1513871 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c92 1493339 x d3569_c92_ok hlo (by rw [d3569_c92_end]; exact hlt)
  rcases lt_or_ge x 1534591 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c93 1513871 x d3569_c93_ok hlo (by rw [d3569_c93_end]; exact hlt)
  rcases lt_or_ge x 1555717 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c94 1534591 x d3569_c94_ok hlo (by rw [d3569_c94_end]; exact hlt)
  rcases lt_or_ge x 1577183 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c95 1555717 x d3569_c95_ok hlo (by rw [d3569_c95_end]; exact hlt)
  rcases lt_or_ge x 1598873 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c96 1577183 x d3569_c96_ok hlo (by rw [d3569_c96_end]; exact hlt)
  rcases lt_or_ge x 1620679 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c97 1598873 x d3569_c97_ok hlo (by rw [d3569_c97_end]; exact hlt)
  rcases lt_or_ge x 1642769 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c98 1620679 x d3569_c98_ok hlo (by rw [d3569_c98_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c99 1642769 x d3569_c99_ok hlo (by rw [d3569_c99_end]; exact hhi)

private theorem bridge_block_10 {x : ℕ} (hlo : 1665271 ≤ x) (hhi : x < 1909409) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 1688231 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c100 1665271 x d3569_c100_ok hlo (by rw [d3569_c100_end]; exact hlt)
  rcases lt_or_ge x 1711351 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c101 1688231 x d3569_c101_ok hlo (by rw [d3569_c101_end]; exact hlt)
  rcases lt_or_ge x 1735009 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c102 1711351 x d3569_c102_ok hlo (by rw [d3569_c102_end]; exact hlt)
  rcases lt_or_ge x 1758929 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c103 1735009 x d3569_c103_ok hlo (by rw [d3569_c103_end]; exact hlt)
  rcases lt_or_ge x 1783163 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c104 1758929 x d3569_c104_ok hlo (by rw [d3569_c104_end]; exact hlt)
  rcases lt_or_ge x 1807697 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c105 1783163 x d3569_c105_ok hlo (by rw [d3569_c105_end]; exact hlt)
  rcases lt_or_ge x 1832513 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c106 1807697 x d3569_c106_ok hlo (by rw [d3569_c106_end]; exact hlt)
  rcases lt_or_ge x 1857829 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c107 1832513 x d3569_c107_ok hlo (by rw [d3569_c107_end]; exact hlt)
  rcases lt_or_ge x 1883477 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c108 1857829 x d3569_c108_ok hlo (by rw [d3569_c108_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c109 1883477 x d3569_c109_ok hlo (by rw [d3569_c109_end]; exact hhi)

private theorem bridge_block_11 {x : ℕ} (hlo : 1909409 ≤ x) (hhi : x < 2190737) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 1935691 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c110 1909409 x d3569_c110_ok hlo (by rw [d3569_c110_end]; exact hlt)
  rcases lt_or_ge x 1962503 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c111 1935691 x d3569_c111_ok hlo (by rw [d3569_c111_end]; exact hlt)
  rcases lt_or_ge x 1989683 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c112 1962503 x d3569_c112_ok hlo (by rw [d3569_c112_end]; exact hlt)
  rcases lt_or_ge x 2017217 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c113 1989683 x d3569_c113_ok hlo (by rw [d3569_c113_end]; exact hlt)
  rcases lt_or_ge x 2045191 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c114 2017217 x d3569_c114_ok hlo (by rw [d3569_c114_end]; exact hlt)
  rcases lt_or_ge x 2073469 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c115 2045191 x d3569_c115_ok hlo (by rw [d3569_c115_end]; exact hlt)
  rcases lt_or_ge x 2102137 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c116 2073469 x d3569_c116_ok hlo (by rw [d3569_c116_end]; exact hlt)
  rcases lt_or_ge x 2131223 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c117 2102137 x d3569_c117_ok hlo (by rw [d3569_c117_end]; exact hlt)
  rcases lt_or_ge x 2160749 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c118 2131223 x d3569_c118_ok hlo (by rw [d3569_c118_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c119 2160749 x d3569_c119_ok hlo (by rw [d3569_c119_end]; exact hhi)

private theorem bridge_block_12 {x : ℕ} (hlo : 2190737 ≤ x) (hhi : x < 2238239) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  rcases lt_or_ge x 2221069 with hlt | hlo
  · exact primeLadder_chain_sound 3569 d3569_c120 2190737 x d3569_c120_ok hlo (by rw [d3569_c120_end]; exact hlt)
  exact primeLadder_chain_sound 3569 d3569_c121 2221069 x d3569_c121_ok hlo (by rw [d3569_c121_end]; exact hhi)

private theorem exists_prime_in_3570_3569_440871_to_2237951 :
    ∀ x : ℕ, 440871 ≤ x → x < 2237951 →
      ∃ p : ℕ, p.Prime ∧ x < p ∧ 3569 * p ≤ 3570 * x := by
  intro x hlo hhi
  rcases lt_or_ge x 501841 with hlt | hlo
  · exact bridge_block_0 hlo hlt
  rcases lt_or_ge x 571001 with hlt | hlo
  · exact bridge_block_1 hlo hlt
  rcases lt_or_ge x 650359 with hlt | hlo
  · exact bridge_block_2 hlo hlt
  rcases lt_or_ge x 741913 with hlt | hlo
  · exact bridge_block_3 hlo hlt
  rcases lt_or_ge x 847741 with hlt | hlo
  · exact bridge_block_4 hlo hlt
  rcases lt_or_ge x 969097 with hlt | hlo
  · exact bridge_block_5 hlo hlt
  rcases lt_or_ge x 1108619 with hlt | hlo
  · exact bridge_block_6 hlo hlt
  rcases lt_or_ge x 1268921 with hlt | hlo
  · exact bridge_block_7 hlo hlt
  rcases lt_or_ge x 1453343 with hlt | hlo
  · exact bridge_block_8 hlo hlt
  rcases lt_or_ge x 1665271 with hlt | hlo
  · exact bridge_block_9 hlo hlt
  rcases lt_or_ge x 1909409 with hlt | hlo
  · exact bridge_block_10 hlo hlt
  rcases lt_or_ge x 2190737 with hlt | hlo
  · exact bridge_block_11 hlo hlt
  exact bridge_block_12 hlo (by omega)

-- =============================================================================
-- SECTION 5: GENERAL PRIME-POWER LIFT AND [2^150, 2^220) CORRIDOR CLOSURE
-- =============================================================================

private theorem ladder_pow_chain_general {D A B r x : ℕ}
    (hr : 1 ≤ r)
    (hcover : ∀ y : ℕ, A ≤ y → y < B → ∃ p : ℕ, p.Prime ∧ y < p ∧ D * p ≤ (D + 1) * y)
    (hlo : A ^ r ≤ x) (hhi : x < B ^ r) :
    ∃ p : ℕ, p.Prime ∧ x < p ^ r ∧ D ^ r * p ^ r ≤ (D + 1) ^ r * x := by
  have hex : ∃ s : ℕ, x < (s + 1) ^ r :=
    ⟨B, lt_of_lt_of_le hhi (Nat.pow_le_pow_left (Nat.le_succ B) r)⟩
  let s := Nat.find hex
  have hs_lt : x < (s + 1) ^ r := Nat.find_spec hex
  have hs_le : s ^ r ≤ x := by
    by_cases hs0 : s = 0
    · rw [hs0, zero_pow (by omega : r ≠ 0)]
      exact Nat.zero_le x
    · have hmin : ¬ (x < ((s - 1) + 1) ^ r) := Nat.find_min hex (m := s - 1) (by omega)
      have hsub : s - 1 + 1 = s := by omega
      rw [hsub] at hmin
      exact Nat.le_of_not_lt hmin
  have hs_lo : A ≤ s := by
    by_contra hlt
    have hleA : s + 1 ≤ A := by omega
    have hpow : (s + 1) ^ r ≤ A ^ r := Nat.pow_le_pow_left hleA r
    omega
  have hs_hi : s < B := by
    by_contra hge
    have hBs : B ≤ s := by omega
    have hpow : B ^ r ≤ s ^ r := Nat.pow_le_pow_left hBs r
    omega
  obtain ⟨p, hp, hgt, hrat⟩ := hcover s hs_lo hs_hi
  have hx_lt_pr : x < p ^ r :=
    lt_of_lt_of_le hs_lt (Nat.pow_le_pow_left (by omega : s + 1 ≤ p) r)
  have hpow_rat : D ^ r * p ^ r ≤ (D + 1) ^ r * x := by
    have h1 : (D * p) ^ r ≤ ((D + 1) * s) ^ r := Nat.pow_le_pow_left hrat r
    rw [mul_pow, mul_pow] at h1
    exact le_trans h1 (Nat.mul_le_mul_left ((D + 1) ^ r) hs_le)
  exact ⟨p, hp, hx_lt_pr, hpow_rat⟩

private theorem ratio_3570_3569_pow_le_325_324 {r : ℕ} (hr : r ≤ 11) :
    324 * 3570 ^ r ≤ 325 * 3569 ^ r := by
  have htop : 324 * 3570 ^ 11 ≤ 325 * 3569 ^ 11 := by norm_num
  have hpos : 0 < 3569 ^ (11 - r) := Nat.pow_pos (by decide)
  have hmono : 3569 ^ (11 - r) ≤ 3570 ^ (11 - r) := Nat.pow_le_pow_left (by decide) _
  have hstep1 : 324 * 3570 ^ r * 3569 ^ (11 - r) ≤ 324 * 3570 ^ 11 := by
    calc
      324 * 3570 ^ r * 3569 ^ (11 - r)
          ≤ 324 * 3570 ^ r * 3570 ^ (11 - r) := Nat.mul_le_mul_left _ hmono
      _ = 324 * (3570 ^ r * 3570 ^ (11 - r)) := by ring
      _ = 324 * 3570 ^ (r + (11 - r)) := by rw [← pow_add]
      _ = 324 * 3570 ^ 11 := by rw [Nat.add_sub_cancel' hr]
  have hstep2 : 325 * 3569 ^ 11 = 325 * 3569 ^ r * 3569 ^ (11 - r) := by
    calc
      325 * 3569 ^ 11 = 325 * 3569 ^ (r + (11 - r)) := by rw [Nat.add_sub_cancel' hr]
      _ = 325 * (3569 ^ r * 3569 ^ (11 - r)) := by rw [pow_add]
      _ = 325 * 3569 ^ r * 3569 ^ (11 - r) := by ring
  rw [hstep2] at htop
  exact Nat.le_of_mul_le_mul_right (le_trans hstep1 htop) hpos

private theorem bridge_pow_325_324 {r m : ℕ} (hr1 : 1 ≤ r) (hr11 : r ≤ 11)
    (hlo : 440871 ^ r ≤ m) (hhi : m < 2237951 ^ r) :
    ∃ p : ℕ, p.Prime ∧ m < p ^ r ∧ 324 * p ^ r ≤ 325 * m := by
  obtain ⟨p, hp, hgt, hrat⟩ :=
    ladder_pow_chain_general hr1 exists_prime_in_3570_3569_440871_to_2237951 hlo hhi
  have hratio := ratio_3570_3569_pow_le_325_324 hr11
  have hpos : 0 < 3569 ^ r := Nat.pow_pos (by decide)
  have hmul : 3569 ^ r * (324 * p ^ r) ≤ 3569 ^ r * (325 * m) := by
    calc
      3569 ^ r * (324 * p ^ r) = 324 * (3569 ^ r * p ^ r) := by ring
      _ ≤ 324 * (3570 ^ r * m) := Nat.mul_le_mul_left 324 hrat
      _ = (324 * 3570 ^ r) * m := by ring
      _ ≤ (325 * 3569 ^ r) * m := Nat.mul_le_mul_right m hratio
      _ = 3569 ^ r * (325 * m) := by ring
  exact ⟨p, hp, hgt, Nat.le_of_mul_le_mul_left hmul hpos⟩

private theorem overlap_440871_2237951 : 440871 ^ 9 ≤ 2237951 ^ 8 := by
  norm_num

private theorem overlap_step {r : ℕ} (hr : 8 ≤ r) : 440871 ^ (r + 1) ≤ 2237951 ^ r := by
  have hAB : 440871 ≤ 2237951 := by decide +kernel
  have htail : 440871 ^ (r - 8) ≤ 2237951 ^ (r - 8) := Nat.pow_le_pow_left hAB (r - 8)
  have h1 : 440871 ^ (r + 1) = 440871 ^ 9 * 440871 ^ (r - 8) := by
    rw [← pow_add]
    congr 1
    clear hAB htail
    omega
  have h2 : 2237951 ^ r = 2237951 ^ 8 * 2237951 ^ (r - 8) := by
    rw [← pow_add]
    congr 1
    clear hAB htail h1
    omega
  rw [h1, h2]
  exact Nat.mul_le_mul overlap_440871_2237951 htail

private theorem exists_prime_power_in_325_324_bridge_150_to_220 {m : ℕ}
    (hlo : 2 ^ 150 ≤ m) (hhi : m < 2 ^ 220) :
    ∃ p r : ℕ, p.Prime ∧ 8 ≤ r ∧ r ≤ 11 ∧ m < p ^ r ∧ 324 * p ^ r ≤ 325 * m := by
  have hbase : 440871 ^ 8 ≤ 2 ^ 150 := by norm_num
  have htop : 2 ^ 220 < 2237951 ^ 11 := by norm_num
  rcases lt_or_ge m (2237951 ^ 8) with h8 | hge8
  · obtain ⟨p, hp, hgt, hrat⟩ :=
      bridge_pow_325_324 (r := 8) (by decide) (by decide) (le_trans hbase hlo) h8
    exact ⟨p, 8, hp, by decide, by decide, hgt, hrat⟩
  rcases lt_or_ge m (2237951 ^ 9) with h9 | hge9
  · obtain ⟨p, hp, hgt, hrat⟩ :=
      bridge_pow_325_324 (r := 9) (by decide) (by decide) (le_trans (overlap_step (by decide)) hge8) h9
    exact ⟨p, 9, hp, by decide, by decide, hgt, hrat⟩
  rcases lt_or_ge m (2237951 ^ 10) with h10 | hge10
  · obtain ⟨p, hp, hgt, hrat⟩ :=
      bridge_pow_325_324 (r := 10) (by decide) (by decide) (le_trans (overlap_step (by decide)) hge9) h10
    exact ⟨p, 10, hp, by decide, by decide, hgt, hrat⟩
  obtain ⟨p, hp, hgt, hrat⟩ :=
    bridge_pow_325_324 (r := 11) (by decide) (by decide) (le_trans (overlap_step (by decide)) hge10) (lt_trans hhi htop)
  exact ⟨p, 11, hp, by decide, by decide, hgt, hrat⟩

private theorem mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private theorem lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private theorem factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private theorem lcmInterval_ne_of_prime_pow_in_Ioc {m n k p r : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hmem : p ^ r ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpr_dvd_m : p ^ r ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpr_dvd_m
  have hLn_pos : 0 < Finset.lcmInterval n k := lcmInterval_pos n k
  have hr_le : r ≤ (Finset.lcmInterval n k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLn_pos)).mp hpr_dvd_m
  rw [factorization_lcmInterval n k p] at hr_le
  have hne_n : (Finset.Ioc n (n + k)).Nonempty := ⟨n + 1, by simp [Finset.mem_Ioc]; omega⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc n (n + k)) hne_n
    (fun a => a.factorization p)
  have hy_pos : 0 < y := mem_Ioc_pos hy_mem
  have hpr_y : p ^ r ∣ y :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr (by rw [← hy_eq]; exact hr_le)
  have hmem_b := Finset.mem_Ioc.mp hmem
  have hy_b := Finset.mem_Ioc.mp hy_mem
  have hle : p ^ r ≤ y := Nat.le_of_dvd hy_pos hpr_y
  omega

private theorem erdos677_no_collision_bridge_150_to_220
    {k m n : ℕ} (hk : 1 ≤ k) (hnm : n + k ≤ m) (hm_hi : m < 324 * k)
    (hm_lo150 : 2 ^ 150 ≤ m) (hm_hi220 : m < 2 ^ 220) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  obtain ⟨p, r, hp, _, _, hgt, hrat⟩ :=
    exists_prime_power_in_325_324_bridge_150_to_220 hm_lo150 hm_hi220
  have hle : p ^ r ≤ m + k := by
    clear hm_lo150 hm_hi220
    omega
  exact lcmInterval_ne_of_prime_pow_in_Ioc hk hp (Finset.mem_Ioc.mpr ⟨hgt, hle⟩) hnm

-- =============================================================================
-- SECTION 6: PUBLIC OPEN FRONTIER REDUCTION HYPOTHESIS AND MAIN THEOREM
-- =============================================================================

/-- Lower residual (`2 ^ 68 ≤ m < 2 ^ 110`) inside
    `131072 ≤ k`, `n + k ≤ m < 324 * k`. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → 2 ^ 68 ≤ m → m < 2 ^ 110 → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Upper residual (`2 ^ 110 ≤ m < 2 ^ 150`) inside
    `131072 ≤ k`, `n + k ≤ m < 324 * k`. -/
def H2 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → 2 ^ 110 ≤ m → m < 2 ^ 150 → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1
  intro k m n hk131 hsep hm_ge68 hm_lt220 hm324
  by_cases hm150 : m < 2 ^ 150
  · by_cases hm110 : m < 2 ^ 110
    · exact h1 k m n hk131 hsep hm_ge68 hm110 hm324
    · exact h2 k m n hk131 hsep (Nat.le_of_not_lt hm110) hm150 hm324
  · have hm_ge150 : 2 ^ 150 ≤ m := Nat.le_of_not_lt hm150
    have hk1 : 1 ≤ k := by
      clear hm_ge68 hm_lt220 hm150 hm_ge150
      omega
    exact erdos677_no_collision_bridge_150_to_220 hk1 hsep hm324 hm_ge150 hm_lt220

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
