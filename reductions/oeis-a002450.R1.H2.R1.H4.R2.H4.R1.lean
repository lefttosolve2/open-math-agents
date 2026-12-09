import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2

/-!
Reduction oeis-a002450.R1.H2.R1.H4.R2.H4.R1 of step H4 of oeis-a002450.R1.H2.R1.H4.R2
(4 Collatz residue classes modulo 1024 = 2^10).

Lifts each class 12 bits to 16384 classes modulo 2^22 = 4194304, certifies 5254 classes
(32.07% eliminated) whose accelerated Collatz trajectory stays affine and drops strictly below its
starting value within at most 22 accelerated steps, and partitions the 11130 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([255] : List ℕ) →
  (0x90b2c4e282cc0eca90d84cca86dc4edacaea84caa0ea8a8a80ea84eaa6fac892caea80a282d84a9adafacccaa2ee8cd2c0e284ca86dc464a90facccaa4fac892d0f2cc6a82dc4cc00aea8cca82d84a9acaea84e002cc064a80e28ceaa6fac8829abac4c282d8489050d84ccaa6bac892caea84caa6fececa90fac4e2a2fac88280a288aa82dc464a90d84ccaa27ecedacaea84ea86dc444000ea84caa4fac892caea80a282dc4cd05afaccca86d8420a8aaa84caa2ee8eca90d84ccaa4fac8801abaccea82d84a9ad0d844ca82dc4cd2caea80aa82cc064a90bac4eaa6fac892c0c008aa82d848801afacccaa4f2c892caea84eaa6fececa80ea888a84d8488290b2c4e282cc0eca90d84cca86dc4edacaea84caa0ea8a8a80ea84eaa6fac892caea80a282d84a9adafacccaa2ee8cd2c0e284ca86dc464a90facccaa4fac892d0f2cc6a82dc4cc00aea8cca82d84a9acaea84e002cc064a80e28ceaa6fac8829abac4c282d8489050d84ccaa6bac892caea84caa6fececa90fac4e2a2fac88280a288aa82dc464a90d84ccaa27ecedacaea84ea86dc444000ea84caa4fac892caea80a282dc4cd05afaccca86d8420a8aaa84caa2ee8eca90d84ccaa4fac8801abaccea82d84a9ad0d844ca82dc4cd2caea80aa82cc064a90bac4eaa6fac892c0c008aa82d848801afacccaa4f2c892caea84eaa6fececa80ea888a84d84882 : ℕ).testBit (([255] : List ℕ).idxOf (n % 1024) * 4096 + n / 1024 % 4096) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([511] : List ℕ) →
  (0xf557cd161fd5e7dcfff7ffddc7dfef95d7d7cd1dc515cd5ddfe7ffddc7cfefd4dff7ffdfdfd5efd5f7e7ef89c7d5e7dceed3cd175fd5cd1ddfe76f8bdedfefd4ffc6dd555555efd4dff5ffddc7ceefd4e6d7cd09d55fefdddfc7dd574fcfefd4dfe6ef9e9fd5cd5ddfe5ffddc55fefddbfd7cd1fcf85cd55dfc7cd09d7dfefd4ee97cd161fd5eed5fff7ffddc7d5c55ceec6cd1dc51fef9ddfe5f7ddc7cfefd4ffe6ffdfdfd5efdcced5dd5dc7d5e7d5f7d7cd1e9fd5cd1ddfc69d5fdfdfefd4dff5ef9e8f95efd4ffe7ffddc7dfefd4e6d7cd1fcf9febdddfe7ef8897d5e7d4dfc6dd575fd5ef89dfe5ffddc795e7dd7fd7cd1dd55fef9cdfc7cd0bcfcfefd4f557cd161fd5e7dcfff7ffddc7dfef95d7d7cd1dc515cd5ddfe7ffddc7cfefd4dff7ffdfdfd5efd5f7e7ef89c7d5e7dceed3cd175fd5cd1ddfe76f8bdedfefd4ffc6dd555555efd4dff5ffddc7ceefd4e6d7cd09d55fefdddfc7dd574fcfefd4dfe6ef9e9fd5cd5ddfe5ffddc55fefddbfd7cd1fcf85cd55dfc7cd09d7dfefd4ee97cd161fd5eed5fff7ffddc7d5c55ceec6cd1dc51fef9ddfe5f7ddc7cfefd4ffe6ffdfdfd5efdcced5dd5dc7d5e7d5f7d7cd1e9fd5cd1ddfc69d5fdfdfefd4dff5ef9e8f95efd4ffe7ffddc7dfefd4e6d7cd1fcf9febdddfe7ef8897d5e7d4dfc6dd575fd5ef89dfe5ffddc795e7dd7fd7cd1dd55fef9cdfc7cd0bcfcfefd4 : ℕ).testBit (([511] : List ℕ).idxOf (n % 1024) * 4096 + n / 1024 % 4096) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([767] : List ℕ) →
  (0xedf17bdbfdfa9ff8dbaaaaaabdfa9bfebffbb8f9ddfa9cdaf9a13aabfdfbbbf8fbaae9f9fdfa9bfcddf3d3fab9abbbfcbffbb8abfdfbb7faf9a3f9f0b9aabbf8f9a13afbfdfa9dd2f9a2c3fabddabffefffbb8fab8ab9dd8d9a3b8a3fdf3bbfcbefbb8f9fdfa9ffcdffbfbfabdfb99dabbabb8fabcfabefaf9a3d3fab9a3bbf8d3abfbfbfdfa9bfebdf3d1f2bdfa9ffcfffbb8fbfdfa9cdaf9a3f9f3fd7bbbfcfdf112fabcfa9bf8dbaaebfabdf13bfcbffbb8f2bcfbaffaf9a3baabfdf39bf8f9a179f9fdfa9eaaf9a2c3fabcfb9ffefffbb8fbfdf2bafaf9a3b8a2b9abbbfcfffbb8f9fdfa9bfefffbfbfabdfabefcfdf138fabcfb9dda79a2ebfab9a3bbfcedf17bdbfdfa9ff8dbaaaaaabdfa9bfebffbb8f9ddfa9cdaf9a13aabfdfbbbf8fbaae9f9fdfa9bfcddf3d3fab9abbbfcbffbb8abfdfbb7faf9a3f9f0b9aabbf8f9a13afbfdfa9dd2f9a2c3fabddabffefffbb8fab8ab9dd8d9a3b8a3fdf3bbfcbefbb8f9fdfa9ffcdffbfbfabdfb99dabbabb8fabcfabefaf9a3d3fab9a3bbf8d3abfbfbfdfa9bfebdf3d1f2bdfa9ffcfffbb8fbfdfa9cdaf9a3f9f3fd7bbbfcfdf112fabcfa9bf8dbaaebfabdf13bfcbffbb8f2bcfbaffaf9a3baabfdf39bf8f9a179f9fdfa9eaaf9a2c3fabcfb9ffefffbb8fbfdf2bafaf9a3b8a2b9abbbfcfffbb8f9fdfa9bfefffbfbfabdfabefcfdf138fabcfb9dda79a2ebfab9a3bbfc : ℕ).testBit (([767] : List ℕ).idxOf (n % 1024) * 4096 + n / 1024 % 4096) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([1023] : List ℕ) →
  (0xfefaabdfdedfeffeeffffffffefabffefffffedbfedffdfffefbffdddefbeffefefabefefeffefd5fefbebfffed7effffffffedffefbffd7fefbfed9fefffffefffffededeffeffffffffffffeffffd6fefabedffedfeeefbefbfffffefbfffefefabfeffeffeffeefffffddfeffeffffffdfedeeeffeec7fefabfddfefffffefffffefefeffeffeeefbebfffefffffefffffeddfefffbfffefbfefafefffffefefabfdfde7feeebfefbebfffeefffffdffffedffedfeeeeeefbfed9fefbfffeffdffededeffeffeeffffffffeffeeeffffff6dffedfffd7fefbebfffefbfffeebfffff7feffeffffefbeafbfeffeffefffffedfdeffeec7fefbdefbfebffffefefaabdfdedfeffeeffffffffefabffefffffedbfedffdfffefbffdddefbeffefefabefefeffefd5fefbebfffed7effffffffedffefbffd7fefbfed9fefffffefffffededeffeffffffffffffeffffd6fefabedffedfeeefbefbfffffefbfffefefabfeffeffeffeefffffddfeffeffffffdfedeeeffeec7fefabfddfefffffefffffefefeffeffeeefbebfffefffffefffffeddfefffbfffefbfefafefffffefefabfdfde7feeebfefbebfffeefffffdffffedffedfeeeeeefbfed9fefbfffeffdffededeffeffeeffffffffeffeeeffffff6dffedfffd7fefbebfffefbfffeebfffff7feffeffffefbeafbfeffeffefffffedfdeffeec7fefbdefbfebffffe : ℕ).testBit (([1023] : List ℕ).idxOf (n % 1024) * 4096 + n / 1024 % 4096) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0x90b2c4e282cc0eca90d84cca86dc4edacaea84caa0ea8a8a80ea84eaa6fac892caea80a282d84a9adafacccaa2ee8cd2c0e284ca86dc464a90facccaa4fac892d0f2cc6a82dc4cc00aea8cca82d84a9acaea84e002cc064a80e28ceaa6fac8829abac4c282d8489050d84ccaa6bac892caea84caa6fececa90fac4e2a2fac88280a288aa82dc464a90d84ccaa27ecedacaea84ea86dc444000ea84caa4fac892caea80a282dc4cd05afaccca86d8420a8aaa84caa2ee8eca90d84ccaa4fac8801abaccea82d84a9ad0d844ca82dc4cd2caea80aa82cc064a90bac4eaa6fac892c0c008aa82d848801afacccaa4f2c892caea84eaa6fececa80ea888a84d8488290b2c4e282cc0eca90d84cca86dc4edacaea84caa0ea8a8a80ea84eaa6fac892caea80a282d84a9adafacccaa2ee8cd2c0e284ca86dc464a90facccaa4fac892d0f2cc6a82dc4cc00aea8cca82d84a9acaea84e002cc064a80e28ceaa6fac8829abac4c282d8489050d84ccaa6bac892caea84caa6fececa90fac4e2a2fac88280a288aa82dc464a90d84ccaa27ecedacaea84ea86dc444000ea84caa4fac892caea80a282dc4cd05afaccca86d8420a8aaa84caa2ee8eca90d84ccaa4fac8801abaccea82d84a9ad0d844ca82dc4cd2caea80aa82cc064a90bac4eaa6fac892c0c008aa82d848801afacccaa4f2c892caea84eaa6fececa80ea888a84d84882
private def M2 : ℕ := 0xf557cd161fd5e7dcfff7ffddc7dfef95d7d7cd1dc515cd5ddfe7ffddc7cfefd4dff7ffdfdfd5efd5f7e7ef89c7d5e7dceed3cd175fd5cd1ddfe76f8bdedfefd4ffc6dd555555efd4dff5ffddc7ceefd4e6d7cd09d55fefdddfc7dd574fcfefd4dfe6ef9e9fd5cd5ddfe5ffddc55fefddbfd7cd1fcf85cd55dfc7cd09d7dfefd4ee97cd161fd5eed5fff7ffddc7d5c55ceec6cd1dc51fef9ddfe5f7ddc7cfefd4ffe6ffdfdfd5efdcced5dd5dc7d5e7d5f7d7cd1e9fd5cd1ddfc69d5fdfdfefd4dff5ef9e8f95efd4ffe7ffddc7dfefd4e6d7cd1fcf9febdddfe7ef8897d5e7d4dfc6dd575fd5ef89dfe5ffddc795e7dd7fd7cd1dd55fef9cdfc7cd0bcfcfefd4f557cd161fd5e7dcfff7ffddc7dfef95d7d7cd1dc515cd5ddfe7ffddc7cfefd4dff7ffdfdfd5efd5f7e7ef89c7d5e7dceed3cd175fd5cd1ddfe76f8bdedfefd4ffc6dd555555efd4dff5ffddc7ceefd4e6d7cd09d55fefdddfc7dd574fcfefd4dfe6ef9e9fd5cd5ddfe5ffddc55fefddbfd7cd1fcf85cd55dfc7cd09d7dfefd4ee97cd161fd5eed5fff7ffddc7d5c55ceec6cd1dc51fef9ddfe5f7ddc7cfefd4ffe6ffdfdfd5efdcced5dd5dc7d5e7d5f7d7cd1e9fd5cd1ddfc69d5fdfdfefd4dff5ef9e8f95efd4ffe7ffddc7dfefd4e6d7cd1fcf9febdddfe7ef8897d5e7d4dfc6dd575fd5ef89dfe5ffddc795e7dd7fd7cd1dd55fef9cdfc7cd0bcfcfefd4
private def M3 : ℕ := 0xedf17bdbfdfa9ff8dbaaaaaabdfa9bfebffbb8f9ddfa9cdaf9a13aabfdfbbbf8fbaae9f9fdfa9bfcddf3d3fab9abbbfcbffbb8abfdfbb7faf9a3f9f0b9aabbf8f9a13afbfdfa9dd2f9a2c3fabddabffefffbb8fab8ab9dd8d9a3b8a3fdf3bbfcbefbb8f9fdfa9ffcdffbfbfabdfb99dabbabb8fabcfabefaf9a3d3fab9a3bbf8d3abfbfbfdfa9bfebdf3d1f2bdfa9ffcfffbb8fbfdfa9cdaf9a3f9f3fd7bbbfcfdf112fabcfa9bf8dbaaebfabdf13bfcbffbb8f2bcfbaffaf9a3baabfdf39bf8f9a179f9fdfa9eaaf9a2c3fabcfb9ffefffbb8fbfdf2bafaf9a3b8a2b9abbbfcfffbb8f9fdfa9bfefffbfbfabdfabefcfdf138fabcfb9dda79a2ebfab9a3bbfcedf17bdbfdfa9ff8dbaaaaaabdfa9bfebffbb8f9ddfa9cdaf9a13aabfdfbbbf8fbaae9f9fdfa9bfcddf3d3fab9abbbfcbffbb8abfdfbb7faf9a3f9f0b9aabbf8f9a13afbfdfa9dd2f9a2c3fabddabffefffbb8fab8ab9dd8d9a3b8a3fdf3bbfcbefbb8f9fdfa9ffcdffbfbfabdfb99dabbabb8fabcfabefaf9a3d3fab9a3bbf8d3abfbfbfdfa9bfebdf3d1f2bdfa9ffcfffbb8fbfdfa9cdaf9a3f9f3fd7bbbfcfdf112fabcfa9bf8dbaaebfabdf13bfcbffbb8f2bcfbaffaf9a3baabfdf39bf8f9a179f9fdfa9eaaf9a2c3fabcfb9ffefffbb8fbfdf2bafaf9a3b8a2b9abbbfcfffbb8f9fdfa9bfefffbfbfabdfabefcfdf138fabcfb9dda79a2ebfab9a3bbfc
private def M4 : ℕ := 0xfefaabdfdedfeffeeffffffffefabffefffffedbfedffdfffefbffdddefbeffefefabefefeffefd5fefbebfffed7effffffffedffefbffd7fefbfed9fefffffefffffededeffeffffffffffffeffffd6fefabedffedfeeefbefbfffffefbfffefefabfeffeffeffeefffffddfeffeffffffdfedeeeffeec7fefabfddfefffffefffffefefeffeffeeefbebfffefffffefffffeddfefffbfffefbfefafefffffefefabfdfde7feeebfefbebfffeefffffdffffedffedfeeeeeefbfed9fefbfffeffdffededeffeffeeffffffffeffeeeffffff6dffedfffd7fefbebfffefbfffeebfffff7feffeffffefbeafbfeffeffefffffedfdeffeec7fefbdefbfebffffefefaabdfdedfeffeeffffffffefabffefffffedbfedffdfffefbffdddefbeffefefabefefeffefd5fefbebfffed7effffffffedffefbffd7fefbfed9fefffffefffffededeffeffffffffffffeffffd6fefabedffedfeeefbefbfffffefbfffefefabfeffeffeffeefffffddfeffeffffffdfedeeeffeec7fefabfddfefffffefffffefefeffeffeeefbebfffefffffefffffeddfefffbfffefbfefafefffffefefabfdfde7feeebfefbebfffeefffffdffffedffedfeeeeeefbfed9fefbfffeffdffededeffeffeeffffffffeffeeeffffff6dffedfffd7fefbebfffefbfffeebfffff7feffeffffefbeafbfeffeffefffffedfdeffeec7fefbdefbfebffffe

private def G1 : List ℕ := [255]
private def G2 : List ℕ := [511]
private def G3 : List ℕ := [767]
private def G4 : List ℕ := [1023]

private lemma list_part : ([255, 511, 767, 1023] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

private def accelStep (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def dropsAux (b0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, j, v, w =>
    if j ≤ 22 ∧ v < b0 ∧ w ≤ 4194304 + v then true
    else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)

private def checkClass (mask b0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 4096 + t) ||
      dropsAux (b0 + 1024 * t) 22 1 (accelStep (b0 + 1024 * t))
        (accelStep (4194304 + (b0 + 1024 * t)))) &&
    checkClass mask b0 idx count (t + 1)

private def checkGroups (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, b0 :: bs => checkClass mask b0 idx 4096 0 && checkGroups mask (idx + 1) bs

private lemma dropsAux_sound (b0 : ℕ) : ∀ rem j v w : ℕ,
    v = accelStep^[j] b0 →
    w = accelStep^[j] (4194304 + b0) →
    dropsAux b0 rem j v w = true →
    ∃ j' : ℕ, j' ≤ 22 ∧ accelStep^[j'] b0 < b0 ∧
      accelStep^[j'] (4194304 + b0) ≤ 4194304 + accelStep^[j'] b0
  | 0, _, _, _, _, _, h => by cases h
  | rem + 1, j, v, w, hv, hw, h => by
    change (if j ≤ 22 ∧ v < b0 ∧ w ≤ 4194304 + v then true
      else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)) = true at h
    split_ifs at h with hcond
    · exact ⟨j, hcond.1, hv ▸ hcond.2.1, hv ▸ hw ▸ hcond.2.2⟩
    · have hv' : accelStep v = accelStep^[j + 1] b0 := by
        rw [hv, iterate_succ_apply']
      have hw' : accelStep w = accelStep^[j + 1] (4194304 + b0) := by
        rw [hw, iterate_succ_apply']
      exact dropsAux_sound b0 rem (j + 1) (accelStep v) (accelStep w) hv' hw' h

private lemma checkClass_sound (mask b0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask b0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 4096 + t') = true ∨
        dropsAux (b0 + 1024 * t') 22 1 (accelStep (b0 + 1024 * t'))
          (accelStep (4194304 + (b0 + 1024 * t'))) = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 4096 + t) ||
      dropsAux (b0 + 1024 * t) 22 1 (accelStep (b0 + 1024 * t))
        (accelStep (4194304 + (b0 + 1024 * t)))) &&
      checkClass mask b0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask b0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 4096,
      mask.testBit ((idx + gs.idxOf x) * 4096 + t) = true ∨
        dropsAux (x + 1024 * t) 22 1 (accelStep (x + 1024 * t))
          (accelStep (4194304 + (x + 1024 * t))) = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, b0 :: bs, hchk, x, hx, t, ht => by
    change (checkClass mask b0 idx 4096 0 && checkGroups mask (idx + 1) bs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : b0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask b0 idx 4096 0 hhead t (Nat.zero_le _) ht
    · have hx' : x ∈ bs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (bs.idxOf x + 1) = (idx + 1) + bs.idxOf x by omega]
      exact checkGroups_sound mask (idx + 1) bs htail x hx' t ht

private lemma groups_ok :
    checkGroups M1 0 G1 = true ∧ checkGroups M2 0 G2 = true ∧
    checkGroups M3 0 G3 = true ∧ checkGroups M4 0 G4 = true := by
  decide +kernel

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1)
    (hmem : n % 1024 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hh : ∀ n' : ℕ, 1 < n' → n' % 2 = 1 → n' % 1024 ∈ gs →
      mask.testBit (gs.idxOf (n' % 1024) * 4096 + n' / 1024 % 4096) = true →
      ∃ k : ℕ, collatz^[k] n' < n') :
    ∃ k : ℕ, collatz^[k] n < n := by
  have ht : n / 1024 % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 1024) hmem (n / 1024 % 4096) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n hn hodd hmem hbit
  · let b := n % 1024 + 1024 * (n / 1024 % 4096)
    let q := n / 4194304
    have hb_eq : b = n % 4194304 := by
      have h1 : n % 4194304 % 1024 = n % 1024 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 4194304 / 1024 = n / 1024 % 4096 := by
        rw [show (4194304 : ℕ) = 1024 * 4096 by norm_num]
        exact Nat.mod_mul_right_div_self n 1024 4096
      dsimp [b]
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 4194304) 1024
    have hnq : n = 4194304 * q + b := by
      dsimp [q]
      rw [hb_eq]
      exact (Nat.div_add_mod n 4194304).symm
    obtain ⟨j, hj, hlt, hslope⟩ := dropsAux_sound b 22 1 (accelStep b) (accelStep (4194304 + b))
      rfl rfl hdrop
    let d := 2 ^ (22 - j)
    have hd : 2 ^ j * d = 4194304 := by
      dsimp [d]
      rw [← pow_add, show j + (22 - j) = 22 by omega]
      norm_num
    obtain ⟨a, ha⟩ := OMA.R_oeis_a002450_R1_H2_R1.residue_affine accelStep (fun _ => rfl) j b
    have ha' := ha d
    rw [hd] at ha'
    have had : a * d ≤ 4194304 := by omega
    have hcalc : accelStep^[j] n = a * d * q + accelStep^[j] b := by
      calc accelStep^[j] n = accelStep^[j] (2 ^ j * (d * q) + b) := by
            rw [← Nat.mul_assoc, hd, ← hnq]
        _ = a * d * q + accelStep^[j] b := by rw [ha, Nat.mul_assoc]
    obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate accelStep (fun _ => rfl) n j
    exact ⟨k, by rw [hk, hcalc]; have := Nat.mul_le_mul_right q had; omega⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R2.H4 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1
