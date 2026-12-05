import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
The first red cell after the blue midpoint 108 is 120. Ahmed, Kullmann and Snevily
tabulate W(3,15) = 218 in Table 1 of arXiv:1102.5433. This verifies one extension case.
The packed propagation proof builds on Michael Siebert's work and the blue-midpoint
certificates of xor2k and matteson (PR 133158). minimumnz supplied the parent case
split (PR 77021). For this position-120 certificate, bdolan02 used Codex to rank branch cells,
encode a decision tree and compact surviving colorings before each of seven splits.
vailKAKO submitted the earlier position-120 certificate in PR 148486.
-/

namespace OMA.W315RedEndpoint120H2

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (448 * 2 ^ (n + 1)) = 2 ^ (448 * 2 ^ n) * 2 ^ (448 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 448 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 448 n = 448 * 2 ^ n := by
  change 448 <<< n = 448 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 448) : tiles n m < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (448 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 448 * (2 ^ n * 2) = 448 * 2 ^ n + 448 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 448) (hj : j < 2 ^ n) (hx : x < 448) :
    Bit (tiles n m) (448 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 448 * j + x < 448 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 448 * 2 ^ n ≤ 448 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (448 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 448 * j + x - 448 * 2 ^ n = 448 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (448 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 448 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 448 := by
  change (1 <<< N) - 1 < 2 ^ 448
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 448 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (448 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 448 * j + x - k = 448 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 448 * (j' + 1) + x - k = 448 * j' + (448 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (448 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 216)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 216 := by omega
  have hd6 : 6 * d ≤ 216 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def oldForce15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (Nat.shiftRight b8 d7)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma bit_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
private lemma bit_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
private lemma bit_shr (a k i : Nat) : (Nat.shiftRight a k).testBit i = a.testBit (i+k) := by
  change (a >>> k).testBit i = _; simpa [Nat.add_comm] using Nat.testBit_shiftRight a k i

private lemma mask_land {x M : Nat} (h : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) h
  simp only [bit_land] at hi ⊢
  cases hx : x.testBit i <;> cases hm : M.testBit i <;> simp_all
private lemma mask_lor {x y M : Nat} (hx : Nat.land x M = x) (hy : Nat.land y M = y) :
    Nat.land (Nat.lor x y) M = Nat.lor x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) hx
  have hj := congrArg (fun v : Nat => v.testBit i) hy
  simp only [bit_land, bit_lor] at hi hj ⊢
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> cases hm : M.testBit i <;> simp_all
private lemma mask_R (M k x : Nat) : Nat.land (shR1 M k x) M = shR1 M k x := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [shR1, Nat.testBit_land, bit_land]
  cases hx : (x >>> k).testBit i <;> cases hm : M.testBit i <;> rfl
private lemma mask_L (M k x : Nat) : Nat.land (shL1 M k x) M = shL1 M k x := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [shL1, Nat.testBit_land, bit_land]
  cases hx : (x <<< k).testBit i <;> cases hm : M.testBit i <;> rfl
private lemma trim {x M : Nat} (h : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun v : Nat => v.testBit i) h
  simp only [shR1, bit_land, Nat.testBit_land] at hi ⊢
  cases hx : x.testBit i <;> cases hm : M.testBit i <;> simp_all

set_option maxHeartbeats 0 in
private theorem force15_eq (M d b : Nat) : oldForce15 M d b = force15 M d b := by
  let d2 := 2*d
  let d4 := 4*d
  let d6 := 6*d
  let d7 := 7*d
  let d8 := 8*d
  let o_b2 := Nat.land b (shR1 M d b)
  let o_b3 := Nat.land o_b2 (shR1 M d2 b)
  let o_b4 := Nat.land o_b2 (shR1 M d2 o_b2)
  let o_b7 := Nat.land o_b4 (shR1 M d4 o_b3)
  let o_b8 := Nat.land o_b4 (shR1 M d4 o_b4)
  let o_st15 := shR1 M d8 (shR1 M d6 M)
  let o_st7 := Nat.land o_st15 (shR1 M d7 o_b8)
  let o_st8 := shL1 M d7 (Nat.land o_st15 o_b7)
  let o_st4 := Nat.lor (Nat.lor (Nat.land o_st8 (shR1 M d4 o_b4)) (shL1 M d4 (Nat.land o_st8 o_b4)))
                     (Nat.land o_st7 (shR1 M d4 o_b3))
  let o_st3 := shL1 M d4 (Nat.land o_st7 o_b4)
  let o_st2 := Nat.lor (Nat.land o_st4 (shR1 M d2 o_b2)) (shL1 M d2 (Nat.land o_st4 o_b2))
  let o_f2 := Nat.lor (Nat.land o_st2 (shR1 M d b)) (shL1 M d (Nat.land o_st2 b))
  let o_f3 := Nat.lor (Nat.lor (Nat.land (Nat.land o_st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land o_st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land o_st3 b) (shR1 M d b)))
  let f_b2 := Nat.land b (shR1 M d b)
  let f_b3 := Nat.land f_b2 (Nat.shiftRight b d2)
  let f_b4 := Nat.land f_b2 (Nat.shiftRight f_b2 d2)
  let f_b7 := Nat.land f_b4 (Nat.shiftRight f_b3 d4)
  let f_b8 := Nat.land f_b4 (Nat.shiftRight f_b4 d4)
  let f_st15 := shR1 M d8 (shR1 M d6 M)
  let f_st7 := Nat.land f_st15 (Nat.shiftRight f_b8 d7)
  let f_st8 := shL1 M d7 (Nat.land f_st15 f_b7)
  let f_st4 := Nat.lor (Nat.lor (Nat.land f_st8 (Nat.shiftRight f_b4 d4)) (shL1 M d4 (Nat.land f_st8 f_b4)))
                     (Nat.land f_st7 (Nat.shiftRight f_b3 d4))
  let f_st3 := shL1 M d4 (Nat.land f_st7 f_b4)
  let f_st2 := Nat.lor (Nat.land f_st4 (Nat.shiftRight f_b2 d2)) (shL1 M d2 (Nat.land f_st4 f_b2))
  let f_f2 := Nat.lor (Nat.land f_st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land f_st2 b))
  let f_f3 := Nat.lor (Nat.lor (Nat.land (Nat.land f_st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land f_st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land f_st3 b) (shR1 M d b)))
  have m_b2 : Nat.land f_b2 M = f_b2 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [f_b2, shR1, bit_land, Nat.testBit_land]
    cases hx : b.testBit i <;> cases hy : (b >>> d).testBit i <;> cases hm : M.testBit i <;> rfl
  have m_b4 := mask_land m_b2 (Nat.shiftRight f_b2 d2)
  have m_st15 := mask_R M d8 (shR1 M d6 M)
  have m_st7 := mask_land m_st15 (Nat.shiftRight f_b8 d7)
  have m_st8 := mask_L M d7 (Nat.land f_st15 f_b7)
  have m_st4 := mask_lor (mask_lor (mask_land m_st8 (Nat.shiftRight f_b4 d4))
    (mask_L M d4 (Nat.land f_st8 f_b4))) (mask_land m_st7 (Nat.shiftRight f_b3 d4))
  have m_st3 := mask_L M d4 (Nat.land f_st7 f_b4)
  have m_st2 := mask_lor (mask_land m_st4 (Nat.shiftRight f_b2 d2))
    (mask_L M d2 (Nat.land f_st4 f_b2))
  have e_b3 : o_b3 = f_b3 := trim m_b2 d2 b
  have e_b4 : o_b4 = f_b4 := trim m_b2 d2 f_b2
  have e_b7 : o_b7 = f_b7 := by
    change Nat.land o_b4 (shR1 M d4 o_b3) = _
    rw [e_b4, e_b3]; exact trim m_b4 d4 f_b3
  have e_b8 : o_b8 = f_b8 := by
    change Nat.land o_b4 (shR1 M d4 o_b4) = _
    rw [e_b4]; exact trim m_b4 d4 f_b4
  have e_st7 : o_st7 = f_st7 := by
    change Nat.land f_st15 (shR1 M d7 o_b8) = _
    rw [e_b8]; exact trim m_st15 d7 f_b8
  have e_st8 : o_st8 = f_st8 := by
    change shL1 M d7 (Nat.land f_st15 o_b7) = _
    rw [e_b7]
  have e_st4 : o_st4 = f_st4 := by
    change Nat.lor (Nat.lor (Nat.land o_st8 (shR1 M d4 o_b4)) (shL1 M d4 (Nat.land o_st8 o_b4)))
      (Nat.land o_st7 (shR1 M d4 o_b3)) = _
    rw [e_st8, e_b4, e_st7, e_b3, trim m_st8, trim m_st7]
  have e_st3 : o_st3 = f_st3 := by
    change shL1 M d4 (Nat.land o_st7 o_b4) = _
    rw [e_st7, e_b4]
  have e_st2 : o_st2 = f_st2 := by
    change Nat.lor (Nat.land o_st4 (shR1 M d2 f_b2)) (shL1 M d2 (Nat.land o_st4 f_b2)) = _
    rw [e_st4, trim m_st4]
  have e_f2 : o_f2 = f_f2 := by
    change Nat.lor (Nat.land o_st2 (shR1 M d b)) (shL1 M d (Nat.land o_st2 b)) = _
    rw [e_st2, trim m_st2]
  have e_f3 : o_f3 = f_f3 := by
    change Nat.lor (Nat.lor (Nat.land (Nat.land o_st3 (shR1 M d b)) (shR1 M d2 b))
      (shL1 M d (Nat.land (Nat.land o_st3 b) (shR1 M d2 b))))
      (shL1 M d2 (Nat.land (Nat.land o_st3 b) (shR1 M d b))) = _
    rw [e_st3, trim m_st3, trim (mask_land m_st3 (Nat.shiftRight b d))]
  change Nat.lor o_f2 o_f3 = Nat.lor f_f2 f_f3
  rw [e_f2, e_f3]

private lemma oldForce15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (oldForce15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  rw [← force15_eq]
  exact oldForce15_sound hN hj hn hd hd' hmb fb

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let t := step M s
    if t = s then s else advance M n t

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (448 * 2 ^ g) ∧ s.2 < 2 ^ (448 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => by
    simp only [advance]
    split
    · exact hs
    · exact advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private def spread448 (m : Nat) : Nat :=
  let v := diffuse 8 m
  Nat.lor v (Nat.shiftRight v 192)

private lemma spread448_bit (m i : Nat) :
    Bit (spread448 m) i ↔ ∃ y < 448, Bit m (i+y) := by
  rw [spread448, bit_or, bit_down, diffuse_bit, diffuse_bit]
  have hpow : (2:Nat)^8 = 256 := by decide
  rw [hpow]
  constructor
  · rintro (⟨y,hy,h⟩ | ⟨y,hy,h⟩)
    · exact ⟨y,by omega,h⟩
    · exact ⟨192+y,by omega,by simpa [Nat.add_assoc] using h⟩
  · rintro ⟨y,hy,h⟩
    by_cases hlo : y<256
    · exact Or.inl ⟨y,hlo,h⟩
    · exact Or.inr ⟨y-192,by omega,by simpa [Nat.add_assoc, Nat.add_sub_of_le (by omega : 192≤y)] using h⟩

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (448 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (448 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (448 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (448 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (448 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (448 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (448 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (448 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (448 * 2 ^ n)) * 2 ^ (448 * 2 ^ n) := by
  set S := 448 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 448) (hx : x < 2 ^ (448 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 448 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 448 * j := Nat.mul_le_mul_left 448 (by omega)
      have hle : S ≤ 448 * j + y := by omega
      have hle2 : S ≤ 448 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + y - S = 448 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + z - S = 448 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 448 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (448 * j + x) ↔ Bit h (448 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 448 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (448 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (448 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 448 * 2 ^ n - 448 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 448 * j + x < S := by omega
      have h0ltS : 448 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (448 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (448 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (448 * j) ↔ Bit h1 (448 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 448 * j := Nat.mul_le_mul_left 448 (by omega)
      have hleS : S ≤ 448 * j + x := by omega
      have h0leS : S ≤ 448 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (448 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (448 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (448 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 448 * j + x - S = 448 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (448 * j) ↔ Bit h2 (448 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (448 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 448 * j - S = 448 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def prefer (g M pool mask : Nat) : Nat :=
  let preferred := Nat.land pool (tiles g mask)
  let hasPreferred := Nat.land (diffuse 8 preferred) (tiles g 1)
  let fullPreferred := Nat.sub (Nat.shiftLeft hasPreferred 218) hasPreferred
  Nat.lor preferred (Nat.land pool (Nat.xor M fullPreferred))

private lemma prefer_sub {g M pool mask i : Nat} (h : Bit (prefer g M pool mask) i) :
    Bit pool i := by
  unfold prefer at h
  rcases bit_or.mp h with h | h
  · exact (bit_and.mp h).1
  · exact (bit_and.mp h).1


private def priorityPool (g M pool : Nat) : Nat :=
  let p0 := prefer g M pool 0x2aafffffffffffffffc000dffffffffffffeaaa8000000000
  let p1 := prefer g M p0 0xaffffd550008f8f755555fdc0005ffffdecea08015557fff7ffaaa
  let p2 := prefer g M p1 0x350abfd5508b3554defecfdb7fff7cce167b15a28b5557ba8800555
  p2

private lemma priorityPool_sub {g M pool i : Nat} (h : Bit (priorityPool g M pool) i) :
    Bit pool i := by
  unfold priorityPool at h
  exact prefer_sub (prefer_sub (prefer_sub h))

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := priorityPool g M (gatherAcc (fun d => two15At M u s.2 d) 15 0)
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M (priorityPool g M u)
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := priorityPool g M (gatherAcc (fun d => two15At M u s.2 d) 15 0)
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) (priorityPool_sub hk))
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (priorityPool_sub (firstPerLane_sub (bit_and.mp hmu).1))

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (448 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := priorityPool g M (gatherAcc (fun d => two15At M u s.2 d) 15 0)
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M (priorityPool g M u)
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) (priorityPool_sub h))
  have hp_lt : pool2 < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (448 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (448 * j)
  · have hf_y : Bit full2 (448 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (448 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (448 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (448 * j + y) = true from hmy, show full2.testBit (448 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (448 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (448 * j + z) = true from hmz, show full2.testBit (448 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (448 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (448 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 448)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmu_le : priorityPool g M u ≤ u := le_of_sub_bits (fun _ h => priorityPool_sub h)
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt hmu_le hu_lt) hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 448 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (448 * 2 ^ g)) (h2lt : s.2 < 2 ^ (448 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 448 * 2 ^ g
  have hoff : Nat.shiftLeft 448 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 448 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 448 * k := Nat.mul_le_mul_left 448 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 448 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 448 * k + x - off = 448 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def branchPositions : Nat := 0xc7b2c338b4c12b3ab6273c2f40bb42ae33893e2dbfb7b93931aabdac46b16bb54437353da8b33b48a2af414a604e5c4ca1a07e5aad50a9a69b7d91435652828d49878b64843f9555664bab4d459c855e8c47547a65a48a588f869d9788a77b939651a56a9994a3808e9e6159987c4f9a5b535d815783685f7f9f6263679290

private def readBranch (code : Nat) : Nat × Nat :=
  let tag := Nat.land (Nat.shiftRight code 1) 127
  if tag = 127 then
    (Nat.land (Nat.shiftRight code 8) 255, Nat.shiftRight code 16)
  else (Nat.land (Nat.shiftRight branchPositions (8 * tag)) 255, Nat.shiftRight code 8)

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := (readBranch code).1
      let bit := Nat.shiftLeft 1 p
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 448 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := (readBranch code).1
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h ((readBranch code).2) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (448 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (448 * off))) (448 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 448 * (k + off) - 448 * off = 448 * k by rw [Nat.mul_add]; omega]

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private lemma closed_to_H2 {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 120 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 ≤ x.val ∧ x.val < 120)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro r hr108 hr120 hmid h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h120 | h217
    · dsimp only at h120; subst h120; exact hr120
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    rcases Nat.eq_or_lt_of_le hlo with h108 | hgt
    · subst h108; exact hr108
    · exact hmid ⟨x, by omega⟩ hgt hhi

private def rootR : Nat := 0x2000000000000000000000001000000000000000000000000000000
private def rootB : Nat := 0xfff000000000000000000000000000

private lemma b {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 120 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → 108 ≤ x.val ∧ x.val < 120 := by
  dsimp only [Bit]
  decide +kernel


/-- Pack marked 448-bit lanes, joining the lower and upper half at their new boundary. -/
private def packBlock : Nat → Nat → Nat → Nat → Block
  | 0, marks, r, b =>
    if marks = 0 then ⟨0,0,0,0⟩ else ⟨1,r,b,0⟩
  | g + 1, marks, r, b =>
    if marks = 0 then ⟨0,0,0,0⟩ else
    let off := Nat.shiftLeft 448 g
    let m := low off
    let lo := packBlock g (Nat.land marks m) (Nat.land r m) (Nat.land b m)
    let hi := packBlock g (Nat.shiftRight marks off) (Nat.shiftRight r off) (Nat.shiftRight b off)
    let cut := 448 * lo.size
    ⟨lo.size + hi.size, joinBits cut lo.red hi.red, joinBits cut lo.blue hi.blue, 0⟩

private lemma packBlock_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (g : Nat) :
    ∀ {j marks r b}, j < 2^g → Bit marks (448*j) →
      Fact N c true j r → Fact N c false j b →
      ∃ k < (packBlock g marks r b).size,
        Fact N c true k (packBlock g marks r b).red ∧ Fact N c false k (packBlock g marks r b).blue := by
  induction g with
  | zero =>
    intro j marks r b hj hm hr hb
    have hne : marks ≠ 0 := fun h => by simpa [h,Bit] using hm
    have hj0 : j = 0 := by simpa using hj
    subst j
    simpa only [packBlock,hne,if_false] using
      (show ∃ k < 1, Fact N c true k r ∧ Fact N c false k b from ⟨0,by decide,hr,hb⟩)
  | succ g ih =>
    intro j marks r b hj hm hr hb
    have hne : marks ≠ 0 := fun h => by simpa [h,Bit] using hm
    let off := Nat.shiftLeft 448 g
    have hoff : off = 448 * 2^g := tiles_shift_eq g
    let m := low off
    let lo := packBlock g (Nat.land marks m) (Nat.land r m) (Nat.land b m)
    let hi := packBlock g (Nat.shiftRight marks off) (Nat.shiftRight r off) (Nat.shiftRight b off)
    simp only [packBlock, hne, if_false]
    by_cases hjlo : j < 2^g
    · have hmark : Bit (Nat.land marks m) (448*j) := (bit_and.mpr ⟨hm,bit_low.mpr (by omega)⟩)
      obtain ⟨k,hk,hkr,hkb⟩ := ih hjlo hmark (fact_and_left hr) (fact_and_left hb)
      change k < lo.size at hk
      refine ⟨k,lt_of_lt_of_le hk (Nat.le_add_right _ _),?_,?_⟩
      · intro x hx hh
        exact hkr x hx ((join_lo (by omega : 448*k+x < 448*lo.size)).mp hh)
      · intro x hx hh
        exact hkb x hx ((join_lo (by omega : 448*k+x < 448*lo.size)).mp hh)
    · have hhi : j - 2^g < 2^g := by rw [Nat.pow_succ] at hj; omega
      have eqj : j = (j-2^g) + 2^g := by omega
      have e : 448*(j-2^g) + off = 448*j := by rw [hoff,← Nat.mul_add,← eqj]
      have hmark : Bit (Nat.shiftRight marks off) (448*(j-2^g)) := bit_down.mpr (e.symm ▸ hm)
      have down {color v} (hf : Fact N c color j v) :
          Fact N c color (j-2^g) (Nat.shiftRight v off) := by
        intro x hx hh
        apply hf x hx
        change Bit v (448*j+x)
        have hv := bit_down.mp (show Bit (Nat.shiftRight v off) (448*(j-2^g)+x) from hh)
        rwa [show 448*(j-2^g)+x+off=448*j+x by omega] at hv
      obtain ⟨k,hk,hkr,hkb⟩ := ih hhi hmark (down hr) (down hb)
      change k < hi.size at hk
      refine ⟨lo.size+k,Nat.add_lt_add_left hk lo.size,?_,?_⟩
      · intro x hx hh
        have hle : 448*lo.size ≤ 448*(lo.size+k)+x := by rw [Nat.mul_add]; omega
        have hv := (join_hi hle).mp hh
        rw [show 448*(lo.size+k)+x-448*lo.size=448*k+x by rw [Nat.mul_add]; omega] at hv
        exact hkr x hx hv
      · intro x hx hh
        have hle : 448*lo.size ≤ 448*(lo.size+k)+x := by rw [Nat.mul_add]; omega
        have hv := (join_hi hle).mp hh
        rw [show 448*(lo.size+k)+x-448*lo.size=448*k+x by rw [Nat.mul_add]; omega] at hv
        exact hkb x hx hv

private def liveMarks (N g : Nat) (s : Nat × Nat) (active : Nat) : Nat :=
  let collisions := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.land active (Nat.xor active (spread448 collisions))

private lemma marked_of_ok {N g j s active c} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (hs : StateOk N g j c s) (ha : Bit active (448*j)) :
    Bit (liveMarks N g s active) (448*j) := by
  let collisions := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have clean : ¬ Bit (spread448 collisions) (448*j) := by
    intro h
    obtain ⟨x,hx,hc⟩ := (spread448_bit collisions (448*j)).mp h
    have hx448 : x < 448 := by simpa using hx
    obtain ⟨hcolors, hmask⟩ := bit_and.mp hc
    obtain ⟨hr, hb⟩ := bit_and.mp hcolors
    have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx448).mp hmask)
    have ht := hs.1 x hxN hr
    have hf := hs.2.1 x hxN hb
    rw [ht] at hf
    exact Bool.noConfusion hf
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  change (Nat.xor active (spread448 collisions)).testBit (448*j) = true
  have f : (spread448 collisions).testBit (448*j) = false := Bool.eq_false_iff.mpr clean
  rw [testBit_xor', show active.testBit (448*j) = true from ha, f]
  decide

/-- Repack surviving lanes before branching on one more cell in each lane. -/
private def finishRows (N : Nat) : List Nat → Nat → (Nat × Nat) → Nat → Bool
  | [], g, s, active => Nat.beq (liveMarks N g s active) 0
  | rounds :: rest, g, s, active =>
    let marks := liveMarks N g s active
    if marks = 0 then true else
    let rows := packBlock g marks s.1 s.2
    let k := Nat.clog 2 rows.size
    let M := tiles k (low N)
    let u := (Nat.land rows.red M, Nat.land rows.blue M)
    let a := Nat.land (tiles k 1) (low (448*rows.size))
    let v := advance (tiles (k+1) (low N)) rounds (splitLanes k M u)
    finishRows N rest (k+1) v (Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 448 k)))

private lemma finishRows_false {N c} (hN : N ≤ 218) (hn : ¬ Goal N c) (rs : List Nat) :
    ∀ {g j s active}, j < 2^g → StateOk N g j c s → Bit active (448*j) →
      finishRows N rs g s active = false := by
  induction rs with
  | nil =>
    intro g j s active hj hs ha
    have hm := marked_of_ok hN hj hs ha
    have hne : liveMarks N g s active ≠ 0 := by
      intro hz
      simpa [hz, Bit] using hm
    change Nat.beq (liveMarks N g s active) 0 = false
    exact Bool.eq_false_iff.mpr (fun h => hne (Nat.beq_eq.mp h))
  | cons rounds rest ih =>
    intro g j s active hj hs ha
    let marks := liveMarks N g s active
    have hm : Bit marks (448*j) := marked_of_ok hN hj hs ha
    have hne : marks ≠ 0 := by
      intro hz
      simpa [hz, Bit] using hm
    let rows := packBlock g marks s.1 s.2
    obtain ⟨i,hi,hr,hb⟩ := packBlock_cover hN g hj hm hs.1 hs.2.1
    let k := Nat.clog 2 rows.size
    let M := tiles k (low N)
    have hik : i < 2 ^ k := lt_of_lt_of_le hi (Nat.le_pow_clog (by decide : 1 < 2) rows.size)
    let u := (Nat.land rows.red M, Nat.land rows.blue M)
    have hMlt := tiles_bound k (low_lt_512 hN)
    have hs0 : StateOk N k i c u :=
      ⟨fact_and_left hr, fact_and_left hb, masked_and_M hN, masked_and_M hN,
       land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
    let a := Nat.land (tiles k 1) (low (448*rows.size))
    have hai : Bit a (448*i) := by
      apply bit_and.mpr
      refine ⟨(tile_bit k (Nat.one_lt_two_pow (by decide)) hik (by decide : 0 < 448)).mpr (by simp [Bit]), ?_⟩
      exact bit_low.mpr (Nat.mul_lt_mul_of_pos_left hi (by decide))
    obtain ⟨j1,hj1eq,hj1g,hs1⟩ :=
      splitLanes_sound hN hik hs0 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1 hs0.2.2.2.2.2
    have hs2 := advance_sound hN hj1g hn rounds _ hs1
    have ha1 : Bit (Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 448 k))) (448*j1) := by
      rw [tiles_shift_eq]
      exact active_step hj1eq hai
    change (if marks = 0 then true else _) = false
    rw [if_neg hne]
    exact ih hj1g hs2 ha1

private def rejectK (N g initialRounds : Nat) (rs : List Nat) (height code : Nat)
    (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let s0 := advance M initialRounds (Nat.land z.red M, Nat.land z.blue M)
    let active0 := Nat.land (tiles g 1) (low (448 * z.size))
    finishRows N rs g s0 active0
  else false

private lemma rejectK_sound {N : Nat} (hN : N ≤ 218) {g initialRounds height code : Nat}
    {rs : List Nat} {s : Nat × Nat} (hchk : rejectK N g initialRounds rs height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectK at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hchk
  rw [hle_b] at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j, hj, hfr, hfb⟩
  have hjz : j < z.size := hj
  have hjg : j < 2 ^ g := lt_of_lt_of_le hjz hz_le
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let initial : Nat × Nat := (Nat.land z.red M, Nat.land z.blue M)
  have hs_init : StateOk N g j c initial :=
    ⟨fact_and_left hfr, fact_and_left hfb, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
  let s0 := advance M initialRounds initial
  have hs0 : StateOk N g j c s0 := advance_sound hN hjg hn initialRounds initial hs_init
  let active0 := Nat.land (tiles g 1) (low (448 * z.size))
  have ha0 : Bit active0 (448 * j) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 448)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have hfalse := finishRows_false hN hn rs hjg hs0 ha0
  change finishRows N rs g s0 active0 = true at hchk
  rw [hfalse] at hchk
  exact Bool.noConfusion hchk

private lemma chkK (g initialRounds height code : Nat) (rs : List Nat) {s : Nat × Nat}
    (hk : rejectK 218 g initialRounds rs height code s = true) : ClosedState 218 s :=
  rejectK_sound (by decide) hk

private theorem c (g code : Nat) {s : Nat × Nat}
    (h : rejectK 218 g 6 [3,3,3,3,3,3,7] 42 code s = true) :
    ClosedState 218 s := chkK g 6 42 code [3,3,3,3,3,3,7] h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block1 : ClosedState 218 (0x2000000000000000000000003000200000000000000000000000000,0xfff000000000000000000000000000) := by
  have part1 : ClosedState 218 (0x2000000000000000000000003000220000000000000000000000000,0xfff000000000000000000000000000) := by
    refine (b 91 (b 138 (c 5 0x3503904923044a021a0080d824b890979a214d056a75f054ca02213f ?_) (c 7 0x3284d822e80626c14335104c292171745d250d096ba3312c4ba7568081a5a0685c56071a2e82a17130c21b212520426d67e308d4638b586311fa345c2860406991700932bf664a5e84c972a6b0da156b205824a4f214d1d4ba250542bab133040e620f44d82860b84cc143188192c1b8d34c221b3f1ad761b0373263b33cd6642354d89 ?_)) (b 85 (c 7 0x7113208e24118b9d5818b89844c5415088cd820cce682c13505aa1bb60b88360739854c50c31258511a9850da682b6025c484d32d90f720bb98681ac117422b638862865d150365e5d308441a42068231e511281a42067e3882d67578d82235598823f60b895e2ed60d1044135b3abc1ae60b835121b5b14f3638a180c54c135914b33f214d ?_) (b 79 (b 147 (c 5 0x15e99826a1aa886cc278a2cc22a0d8541bb34d ?_) (c 7 0x371214425c451350f41f5d128d2020f98d36531590cba2501c48698402455446a61006b52e94424852b1ae08a5c11699c6c144646a610f038c22a1b60c3832156b4706aea2e9172a449a90a1b2bc10781e84b2c069e0707a28340f618d1378a2b0786c710082e7100a787da51b2ce086dc1151b4be116b295122522704926b8d4d ?_)) (b 87 (b 76 (c 6 0x1343e05d346d01a38e47e023aa04066d7111811f2b6a06f42f3897413238340ca74d890dd426d6b01c46a751 ?_) (c 7 0x1ad5eb2b12c4a2589ce257a66a64da4600cc44b28af4465dfe0d336269d3c1f9b9dc3ffef104c479a1187ffde3b23b92dd517ca4586de21fff364379a22f94b2ee0bf64591662446510337c52bcd62691c1a6dc50349a4777bb0174f1b82687b22e92dd40704c623f590345db8e2891b47289974dcee8e0d0366e773f87 ?_)) (b 83 (c 7 0x7121a249b629c53400a8a385140a39345392ff87ffc96e69e9f10c2dbb985c51227a7c6e0f2dc684bfe19872a22880f0f3c5101ec8d9d515a18e24f4fe0a3ba81e4110dc41289c4a34389049477c13053c1e8e10dc40bbba7d8a4a9ace70a7c33b887c026e112d16c8e1b7f82fb24b750820f43099828e8d678703ffee7470256d0e4d3f ?_) (b 76 (c 7 0xd3641bd6bb588c911ffe6bace2b10341d82bb7d1760eeb650c18549be99432e650b04e311d24131bff0f33d82e62c9c4b7788ba6892cf60966edac0b9c4268d0f051854160b9ac59c1c45f029e08d1a4e1c06b0564ce29c65febe37930a11f165c43c0e0d515b ?_) (b 95 (c 7 0x385f552ef5388eea579685eef5904647234b5f56e67adc988b116fa6b42afa315eea6e56a2c49a924c26471f635d4d950abcb53c00d3844a73ed496c34133591a2e1449e96031f536cc27ec84576e2ce04cea0d4f87 ?_) (b 71 (c 6 0x8ca23717e8c5dadd7d9c3557ac8411f64d7c1c19112be7708ac8b2ce1167536ff5f930d2ec4ba1c1 ?_) (b 75 (c 6 0x32002715f4b0fd746d05cfc1fff5dba8981c59c1470830a1960b98e2170cf661717766e282c14d ?_) (c 7 0x1cd76398735f1bf888e3fff265baee9c11e16ec9a4f0681fff04b7506a7f5a38cf5f60dd83982b10995647750681a40804a74fc1850daa54160c9b9be8643886ffc755b834fbd2334f4994678adc030a037fe6dfee6b14fc1671cc5284c369c0b84434c1069cdf68d2611ce69e0b8443429ffc16787 ?_))))))))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000000000023000200004000000000000000000000,0xfff020000000000000000000000000) := by
    refine (b 144 (c 7 0xf23f1567e4d2b03d350d269e4513f9b0cc066580e6d1c4711c8b96095848a7228914593dc704bc951019366c66164d946162f02cac6605a6c680a89aee5dfea21cde8be4a288a27306309447a4d0b491566a49099e4772486a2fc70b0ac5a6d019f8c28e3c8fc8eba338f11c163bd84594fa84eea2fa479788a6d3bde8ee5173106ee36058e48e323b9745a5633ad ?_) (b 159 (c 6 0x1a0f1444a0a52c4a1e3b95af8a215998dad103930dac79f2c8ccf40680d3c560f36ab514c10681e6d45490b62621248fd342883cda72a7184328e2b29c569a3315 ?_) (b 149 (c 6 0x36b7560d826d61e1a35626e61f83c84538d9ccc22a0d4f492860ccc22a494704c2d1f8d85442434d ?_) (c 7 0x1b078ba2906896ea672115a3d7925a880e23a58514d7925234c20f4ad5d6104ffcc43d3311a668a468c535e4609e4f4443ca38c31a97060351a610711d2edc01aa4664dd3a34f4514d2b5141e5ccb71a3ca3a5de91a610892c251fe35e47e3c8dd1dac9b4790c399e87b5a3909576730aa1bc844930a8f2be8e1cde6347e0c4869b794d13 ?_))))
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000000000000023000200000800000000000000000000,0xfff020004000000000000000000000) := by
    refine (c 7 0xa62502684357132566057045a025422b5a72f203c7cc27f2f426c1712b4e6c15dbc98801ad128b453848dc84210568a3aa9e9b9856b71a23c2496a141a6425568962781ba8061f00fdbe81f3ed2dd4992560c98b4ad165dd422d154716c2d4713c8451168a9f8e2831c54a5a15048fc02a14d ?_)
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000000000023000200000020000000000000000000,0xfff020004800000000000000000000) := by
    refine (b 143 (c 6 0x6a7130c2af20541af2b1b32c48e49389e44928d9b58591664ce35987b59866b2d898d61315055a2f2161c5860b79212cc1a798d ?_) (b 155 (c 6 0x1ad0eb1388ca711d427ac56a28042c143882898ca41a4c14f21373124345f1b48f421306b056c2dc245a9e83024141a7921 ?_) (c 7 0x1ccf913ab03daa07d98cba60d352e4e639bf8d40a07cbe6a2671430b371094d5ac509a95ab34587114fe229ae096a2b19942c1351446a3301132b402299780625b50544a66f21e8ac35af80acc342c6080ae36a00f0566132b21c8765108961600d9b04d4371e42435033347034004d42c1a47c104b35050569660aea390cd30db349 ?_)))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000000000023000200100000000000000000000000,0xfff020004820000000000000000000) := by
    refine (b 142 (c 6 0xfd1a1f88e06c6fe91a471ffd832ff7dc68fc757c4711c140738ad8e27903c787e47b500ff6d10ea1c98718d4501c7e02b88a87e8d1c4148e92668a2f2714d ?_) (b 162 (c 7 0x3847ca2bec5228e277af4fac2090c847050c97c120f1f0197b3201c2cf23f03d4e870089a8c1899839f097debd1e47ea22f049d876289b5ac3a9a389dd7e03964c5a70fc17a23ffe28825324fb169cabfc4726ef851144040abea76b15 ?_) (b 146 (c 6 0x1236ff0396ec51dc9e8e51b148c51249366e9c0ebeb84c10696e4ca325a2b2828c1a583500919168c4bc559 ?_) (b 154 (c 7 0x1f412a70520fdd196dcef5b17d1446c5931341277149d8b735af8a83faeaf9b45f01125168c174ec2a22c98054ebe5bb84025e9dd194f8aa2014049a453c9943e96e4c2a07d1af946a33e03d849a2fb7c618f5139d7687090041251a314eb0ff51c58302ca707125266dfe17d78928d239d81647354b31c0738a48628d039349479239c40a4d4399 ?_) (b 126 (c 5 0x2998d86469c46a47c11489a714691cc686258448e073890602922897c838f25 ?_) (c 7 0x2eaf893461168f2c35055c48d3c82b0e8e122293c4535e11c2bec53b83ab71e4bbc29f4e038c6716101e5424b0809263fa9886be4510d24d60c013be21af92d4c4f63c781f366a189e5364a059e53443058fc4a4d4909e453ba3c1c4947fa9568f35711acd97d4f809c79a9c44b0b24c191e4523c4a929ba30a7fc5f11a6cd3fd2b8a016be9b9fa70151 ?_))))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000000000023000200000000000000000000000000,0xfff020104820000000000000000000) := by
    refine (b 80 (b 134 (c 6 0x7c8671013431294826da0a815242c010e2be4f0716c4c3b1a1721943129482ada3196bc8b61502a490509b5a34113693e1c437947 ?_) (b 146 (c 5 0x14e419e4e262838461f2290848790f27884dc3759 ?_) (b 142 (c 6 0xd288f23f468f84aaf0350c934ebe0a55ebe11a313e235f002c2223dc3c8e52d3aec193c013884a4d796d0b22f2e8f80ee26e0fd7c3e1fa34046e712b ?_) (b 106 (c 6 0x8f769a7f869fe55fe1a4cb68da9201ca4da4a068a7644f2cc38da7488d7cb35e0341cb6213f0fe4d099e54c0f1494494278d4f532d95d83 ?_) (b 102 (c 5 0x5441916bc4573114d44fc1809e89f5f2b28c5353878a4121517cf201191f ?_) (b 126 (c 3 0x10782250a9061549 ?_) (b 158 (c 5 0x1d5da4671047c936ff1d8042121d7821511d47f6400abc373c130e9fafa940911 ?_) (c 7 0x1fd39de198308f1987ae50f064f229eeb75f1d848198d42936ff8f1e8487112948039e04c1af8e7358857f643b00e298ad912974629988c243f069d44abf4e2f9745e2527d1a88290bd0e47539098a36ff177fade0c242f0bbfcfb5d108bb3e1a2384d1aea3aa1924750abfe3c019f2501c427e2e5ac42a91779cb607835f1f ?_)))))))) (b 87 (c 7 0x438fc0e2cb944c873944c0fb22c81c0723ff01c2effe5e7bd28c133b034264db7b10b77d2689871058985ef3ca26d889a1959026c273070f05f7a1d9dcdafa3c8e279433944216e782589acda264e79e4cbe87eb10347fba5e977feb95e215e9d8483cb984e0d388e728ecfa7e4d39d627d39935e473c1a901cb2c15b ?_) (b 84 (c 7 0x1060f55e248f979464abe1e1101a6a711f934071fa1d2426925bfb254af86b463e0fcf24207078cab524c3833532942651791147cecf4127b76438a2a6cf546061200787b91e51a0bb100a4787f7096c846e09e48e135213d5e8309bd2d8fa04a4d38922296518f424d881a7aa38737 ?_) (b 91 (c 6 0xb60d16cf8845f830345a834d2644b36d3a0c3693cf49347820ab353f808699a2631005340309ae68614cf4062531790f ?_) (b 88 (c 7 0x1a0e733b439f406b9484520702d88122cff024a32f0a57c0665fe048bea304997f8169603b10f046fa193284739e09d8791f849c38243b2069f40591d2c027903e0d48713c8486e1e07c1a6410c1a5de8791f909f42381dd401bc80434792d0f12c5a588bbfd6e086350fc21277c1a7 ?_) (b 93 (c 5 0x345af207824523c804345b46069fe6b3d2687a45231348bca210f83 ?_) (b 82 (c 7 0x60824f48a39ae410815f49b4ed90840b534a2b44d2d0f34a071849a22ba36929f649199348a13ee08af44305a5405b09446609f73d3044bb34912d179c092e823b26ca66f496a6049b40c2897a69fe7a1684d0e797d1e4d69b4e1e1ba2103aefb8fa6509548517d77ec81e070c3fc84d74e0981c4d115b5f ?_) (c 6 0x2bcea3ea9c3454e28434625de9b34e5f06eda06ec8f23c9080e233c9bd7b0424b07655f3e3f86b5e9cde4c48647290f3b ?_))))))))
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000000000800003000200000800000000000000000000,0x20fff020000000000000000000000000) := by
    refine (b 147 (c 5 0x578ec1710c246ec258885bc04c28ad8215888565100d1b8906052d ?_) (b 87 (c 4 0x164010c80a834ab08127750b8d6943822d ?_) (b 142 (c 5 0xb12851aa3671eea3a527a85c440d093dbc12d0a0d843588a0d426719 ?_) (c 7 0x33c82ee2125385c3c031104484469dc244c927f879ce40da9dcbc99110b221090c83c993c8881b38ef40c283ae1c50490a19e071462a580e0c441319e245cb22c8611d01c0929366ce284fc2c09dd4625e2a0c44890460c5c6288822c23e0dbfc5c22e225bc9650e840bbf82e796733c5ad28059c84cf3c885bca104a044b228ad038e3ba049462a585d32814371c1 ?_))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x2000000000000000000880003000200000000000000000000000000,0x20fff020000800000000000000000000) := by
    refine (b 149 (c 6 0x2844dac0960f3c136719ecc53ab0f609826207b0593fe862ceb58231448b262d3c185aa22a0883c25317250c43c121 ?_) (b 133 (c 6 0x106095b5070a236b59625a102ceb0dff8ef0c73430f03c71d4d0b58da0f549090a0f07c162da115 ?_) (b 205 (c 7 0xb54da386bab699a8f10fffd6ad42c410fff83da48918c2c8403eec0b21670948e078594ff80d44b59cee46b0e81e426a320985301209a80ee7ffb680482c10b6f0a22a3790a250c26cd5a51243c5ff ?_) (b 85 (c 6 0x29d8bfece2a05894ce4216a6ce31698a2da76b19c844419c4dac3a62ff90c2841c5ff035c5ffe70459dac6715a11366a312199e3479c2b9ffe16c5ffc1 ?_) (c 7 0x13094c61fc31435a6304b5a63174da39d6733554250d594367e25ab2c35a66a31ac3fd9617b571c0fad143e2d3350b094420788421cfc3431ac2ac100d429e08b0486243509f13564d98c2535690951286d1c5ff0ce33d79a5ac4207a24733591242ce358744253ff92c9ff26c1343c5ff084a10f26da6b3c5ff3519 ?_)))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x2000000000000000004800003000200000000000000000000000000,0x80020fff020000800000000000000000000) := by
    refine (b 79 (c 5 0xf85c1aff1f8ed64c6121f8287441192f412590f1649bc5169133e8311 ?_) (b 104 (c 6 0x4d8cc5a59498ec7416924fe3aa1074641933c2cf9620b0678a25a166c5a3a0e8da26671fadb78eea10cc3c3a2d83 ?_) (c 7 0x19c4e84150e9de14374f8780a192850ade44adc26ce234cc0960a993e9ba136ff0243a0fc2423feb96f3fb041507b3d38b8893e8a1c10ab7874670a82982092edb2ce0ac2bbd8823d0c088e1d771df141d9b1dd3c4dd096d3a58de51828970637ec88e5b91e0c156f3653c2423ddb658214ffb6615dc0540b76126e9f59 ?_)))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000010000800003000200000000000000000000000000,0x4080020fff020000800000000000000000000) := by
    refine (b 153 (c 7 0xde4107877240f3390a58d3c928c847c13011046f0d07449410245a1b921784b0231a599c842622649245b131634210888e84a12a487d981e5a91425b0ff66ff9ff8c284bc223a587f9143d24453f9c61d10b7a549382165087e26c155956c10f71 ?_) (b 144 (c 5 0x4fc092c4411bd304220d07f022b0fd08981e5da7e84491f88859424951 ?_) (b 81 (c 6 0x135d8b22ec2582423e0fff884b375b34437696349fcc22f3fe04c244a5e489261b309782af2111 ?_) (b 104 (c 7 0x710fc8426106542eb304b2a7f0b0943d1692e5484cdff8930b483a410785a04a45ff79fef730b6927f81e068e9b7f87a3583e4b7f9544912c628583021f03a86494b1685d7e482192475b41dc11dea71d2d06b987706b39824a86b78d550c087a4be1183023d10d125b4e3b9ffe0e87e1686fb825e2ca8260dd517de7f9dd1a124741e13a1ad ?_) (c 7 0x1b53e538a8341857ebc1a260922a415f18c840d5915a81151f9b41b7612105bc4b093fdce262a09b581a2584c542d65b582b5ea584c76ec0757c2e273f421657d4219d7ca728d0cf824a1128344c09a97652c3c17448b3b20587c93fc637fb8885cc7712d03b29fafc1 ?_)))))
    all_goals decide +kernel
  have part11 : ClosedState 218 (0x2000000000000000000800003000200000000000000000000000000,0x10004080020fff020000800000000000000000000) := by
    refine (b 167 (b 153 (c 7 0x7444110fac8fe190e84b1d319fc1f2589d8fe83a1f0742dc14b08e40eca59823eb22084c3a23920159c3223e4882936603c3f8699cdb62d21d1f83f824212c223a19d61feb66f410744c490fe085882c12ac3ec10f71 ?_) (b 107 (c 6 0x6315924c91c647c9532552c449f3b9bc7c378893eb216317fcfece2e41b64179f1bdae3e4227854112102296516f71 ?_) (c 7 0xa91dc611f63b484844d98c4541a0f42d88127e18a3ee3239241e855b0241ee6820b976162d856144c150682e715d3681e8957ce2172f09c2cf8b10f1f9040fdbd6c4c691f908618119897063f29d5e832d0b43474440f0c882de2083c44a92dd9c0a2cec47e4109adcf8e1052eef5123885f74b13f2dcde2605ce25e139f15082bd111da1 ?_))) (b 153 (b 149 (c 5 0x1b8848145082c10b32c56d25a1f1143f660a217ff820fab ?_) (b 159 (c 6 0x890f8c98930c7db401442cee3c4ff34928b24b07444b4b315296111d1db86c907ecd61fe4541490b4fe0e885bc45950fe421d49c1 ?_) (b 179 (c 6 0x4087c8e04c12210888a81c92b717fd9c1d6f6d224944707ccec96388f5ada00928c81d208be84124199c321e076544a22923f ?_) (b 79 (c 6 0x1f92c3f1f08295490c878960185032daaf0756c490f111a72aa907dfcdf8258822820fe098211010032a7f8d67 ?_) (b 199 (c 6 0x1420f18c4941d9105137608ed9a1ad03b420f2d105252c34c4c7f4209878f826050e82b24b58761433b69243c040b5ad1a2499d06540f0ed282f20b5c48326f1311 ?_) (c 7 0x5581ae7b7081009b44435cec16f284641f4abf80feb09f422d2ac4977bb28766c42d1dc5b7607ecd38d9ad6583b6a208f841f73bb4c923678c8386a6be5a881b5d932c0f5084ed47cc3698c1eb35907654d6463b0d4c5649011bc2d079d6cdc1317fccff2d603562ce82126c474315b542326f1311c9 ?_)))))) (b 104 (b 142 (c 6 0xde1a0f03ce2a330c183ec1079088ddf2352c923a0641b7f9ad06b6c1cfff30d5a99b91d0c36263ad44b422b0f0b ?_) (b 154 (c 6 0x965f6b2d9821304d839bff8a18f2a27f6609c51cc220cb2ce3b0ca0849fb308e28e1e608ba61a7264c2a62f124ce618d21 ?_) (b 148 (c 6 0x3125524160ee2881309968d29e1b68fcf40ec2b7c7a7d94f8a476d04d68c20d1fb23fca68d2b ?_) (b 82 (c 6 0x1f82c4905808c78103ab5812f9298efb6d1f9e8bd36809748905db47e7b5a18f0444d6d081d954496a630b494b ?_) (c 7 0x104ed474207b38ce1a11d46596b3055e766777034b6c16f0d3fcc225bb84b023a1f99c251a7f9d2a6bd2cc090942b8ff058beae684763a0945742184c425fb536f17aa64257acc0896ef8a036646d1f9e87e711c51c1f9e8954262492d4a1010b161fec7a731cc342570242805be3095803323d779f ?_))))) (c 6 0x19c2a3383614590e34a77a7c11261e4199d825fa55d0dbfc1f3883b1f4097af8e20105477825da7a1 ?_))))
    all_goals decide +kernel
  have part12 : ClosedState 218 (0x2000000000000000800000803000200000000000000000000000000,0x800020fff020000000000000000000000000) := by
    refine (b 149 (c 7 0x12370146e04a58797cda0485b11d9c24091bd197cda1e52368ad5b2911cb6cf0a0d43c12028d205092907296b0ff2c3fca61e116580dd4110f4fa135a00dd55b0b065695a75833680c338291c675b091a4723f4201c2c0d84aaca18f053f ?_) (b 165 (c 5 0xe615bb4c3c0f8059414655b004ea791e6b4da8e0d81cfc61075e50c61878042c0b0d ?_) (b 173 (c 6 0x258041bb107c520e5083c373680962071f0a4291d9ae852edcc216d2c020f804b7a3fece01a8a1f031989b4b010b ?_) (c 7 0x1e42297c246ba12de1624090581e2396e14790585bd165092912c86ad01c164a3f830d4ad792287c57421ade4ca7985b6b0b0c0d8034209088023e3ffe7d3e403a22181aca568bc66cef22083c0120b2838863f2b494b93eb45942dc28d21ece1e41eced1090bbf ?_))))
    all_goals decide +kernel
  have part13 : ClosedState 218 (0x2000000000000000800000003000200000000000000000000000000,0x800820fff020000000000000000000000000) := by
    refine (b 83 (b 106 (c 5 0xe4fe16be85b263c81f840f88df61e792145699535d ?_) (b 142 (c 5 0x52cc912a508c2845a508d1833c108ccb421183 ?_) (b 146 (c 6 0x1fd2d32074ee4a11c78e312238ce82333fc18b8f20cd8b0689177d907327da5c990a4b45 ?_) (b 154 (c 6 0x71295125e4524db26cc7a8c752b5d084250516ca41722d1a9c20a8d6a61a510422b7069628d8a83a199 ?_) (c 7 0x228935d431fc39339fd74e3822e983064a338e48911b15061fce2894f13f14718369e11748e01388013f9e60cce4ac114dd5f4290254a1183089e1094f93038e3c1b0a24613b93e3c4f9b17041732de091279004a6b5152c43177042930453c2cb055ff335aa74b0750544a5852055d092b ?_))))) (b 149 (b 103 (c 6 0x1b4922e3fc3eea3f5d17896520ce8724ba90c45031488f5f229aa58c6a92d99cbe84149e87c5a14a7cbce11d4d45aec8d50c0b294b08a9649030f ?_) (b 95 (c 7 0x969f608445f2791846187fb58463c671186ead8fe30424f1b916f46133b5ca8d94b608442c3aa28967516a7a7c6f4a046457d04654992298848962e92c244b4cd19a822660ceea1ffffd1881f30ff0c3fd9c85040889296fa21908494b8761831ac4b83058d60b6120cc48333b988a619529 ?_) (c 7 0x10e1621d0c1104a3b3867090448309852110b0629dcc8e9e23b58590919c6c848effa79092a3129c10e6ad1a8bcc242f22d82d5b4c888411aa58be844b16a670441eaaac450b142b6c1470907 ?_))) (b 146 (c 7 0x108b9140d356888e0d57420ac8bd2cfbf63d0b2120d44a2ca87e0fc5a4b93fb1e4f41e4259409069e59d16fc25a38fc3f0be4fec371e63cf48a0e83e8fc111c8a2ca847c3c5ce421038963a35c244b850e8cab7a15b0340a02d0b385d3d1c8fc0382089aa25ff338b82e4b470f490fa1f68ff85c3c3e87858310f791067d0f2ca1483449f53c8402ad8da1e111d7f ?_) (b 77 (b 140 (c 6 0x1ad0e1a20a3832c18dc2452b61e424d1026557e822f210fe523507dd414266c4bf65050443416a085c1ab679a11f48205c348f660293c5e41211a82fbf790f ?_) (c 7 0x4c8827a2096942d90585b2d0ba0865732de08751d42416247f4729c9e04a09120a4213cac7fb5208217f350f009212fd8bfe1e6af2966080d0b0887cb466609fca105890141e1ba143404059ac3cb121792f ?_)) (b 134 (b 71 (c 6 0x1685d123fa27048e158cb4e470a4ca7509050852fc1ae942852d41052be1f418295f0a47c209cafc6a7f24c1ae8855f044c326492d0c2b71cafca4b7d9450f ?_) (b 95 (c 7 0x17c0917da97ff610822165647914867d969a8731d9488e14aed69c6059fca494ad344a41112fff1968530bd48ec79734303a464527893796c8460e1d8417bc8d48e1485287ad21894432d610a45e0a5845f6a3a95bf9c83e8590ec13e90bf9ce87613340e8f6e2948a46308bc124a16b64eb1e0549 ?_) (c 6 0xba090b44335410b882951c984221484a38328490bc8f11abfadcca3f8e52a16092951a90ff90ae4828612504492b4714ebd4f0e8ca7604a8c827d8573c1 ?_))) (b 140 (b 71 (c 6 0x149d4222f104ea11178f85f19ef8618319a9822751f014ac029595a3e52120f88c2383429693e24b28d6645914c2e1e8537 ?_) (c 7 0x1f6ad0a41b8bfe250f09f677fc98299524d98943c7c3c87c4a1e095261e24e0c18f30a5a708353c87c1985ff4e2543eb6640f1e4cb8260834842923c66a60b81f7c615fbc9e842c10a4ea1e560ea79830f608ea4a88352c18321304caa928c770e3fb055242523e120a40e123650c2f2987dd46a791e44217290f37 ?_)) (c 7 0x416d4c8fe7a3c88c66412d011290f1d5827e014484c87c3d840b39791e405a1088615fe58f24a149e64c3d8208a840a0eafa21931287b04e40f492d0842490d7df6429b4055fa70a4dc9f17f4efb5f250487bf83e890cd847daf8f4225f8e42c991b8f9682e0885c84090b7f5b2f ?_)))))))
    all_goals decide +kernel
  have part14 : ClosedState 218 (0x2000000000000000020100003000200000000000000000000000000,0x800800020fff020000000000000000000000000) := by
    refine (b 151 (c 6 0x60a84e4c63a9886e090dc9509f51f41e0a4c87c5b42d210c242da1152654c0388424220545212115b014848d7ffa89f423582878f241675f02d750187932653a80c2422c149 ?_) (b 147 (c 5 0xd90424143c904242242c10625b5886c25822a178b51e3143 ?_) (c 7 0x331a87dbaff1a86b8f6ad2264c75f22dad99fa350d9c87866142d239fd1b308a9fa38546a74b28a141ec1848d634b3af8796d040b51e5e336918ed2c2cbff0e41e4fc103e2e3d0f67ca12db79ce9e0799d7d050c33b480fff2d878bece860a1d58e416087a5f2524878b3ad63b04543aa1ce54e0da79041b2f1ad0e14f19243c141e8bd660f05267046f414331 ?_)))
    all_goals decide +kernel
  have part15 : ClosedState 218 (0x2000000000000000020000003000200000000000000000000000000,0x800900020fff020000000000000000000000000) := by
    refine (b 95 (b 151 (c 6 0x284e416508dc541489af925443ca184c2209a542d840983e061261b502d82018b444cc1b14cbe26718892b82560d9a4260a00944ea116095a430331 ?_) (b 167 (c 6 0x874b038252f1994cc2f2248f45e114f83ffebb07ffee4c2b61b13c22028b6be4f4b67410ccb94f99d045335c1033df3d6d4053553044f4614931 ?_) (b 139 (c 7 0xced5365312c227a0bc24225f12d71fe7329012048992d4e7a1f17b6e38be298f4a45f6d0ddeab1151a42a53a1ad106231a694c296112d14c5aa096a12332fd8e6ad223da453be8d57ecc87149886a09288c6ac945114ae69e599988a5335c1 ?_) (b 163 (c 6 0xa151488a75019363a81944031dff30d3828a96e61c2ab21aca42abe2630888354f80d3c51e34d8065129c1 ?_) (b 175 (c 5 0xa228ca8d704350706b2936e383e9b751361bc73ab3856b52513 ?_) (b 159 (c 6 0x1362b19cd422d9948670a94205499f2f19e09259486650c7a6eb4334d92899be034d8a443bc6fc51e335c10c31e9b2d524662d11 ?_) (c 7 0x15a9b171eb8e9b1463d5a923aa6c920128af8252f0448f3508c9e211b4b0449602d25a84b67e3196561ab566cc7186b4a31e0a9146b6b660a82a308d4a7540a984cf93c72a115affe0526c97ff8ce41ba54571e159992cc74aad46635456913 ?_))))))) (b 83 (b 136 (c 4 0x2a215d44c608abc9827e2d ?_) (b 87 (c 5 0x87791acfc21456125bad21dd47e260e44cf2960effb3cfa67c1 ?_) (c 7 0x1ca387e421f9d6ac0a1698252a152d1c4b60908960ad20bf54a727b047e39b9d050c2b10982e7561fc5b8227a5897428e048bc960a3663c3704e28ac0901c28bd32a7c206672b34701c27aa1f829826209e6f4b01a08620e2f1845a7e0543170a61743104840a0b899c2174bb10147e111d42e9609613063f1304273238482d213991e949f820296c4b47a193 ?_))) (b 103 (c 7 0xa73dcca3a9a85487294b19c5975328a4bc6707ab35a0a9f821592f08e4124aca58185234a18d245350d48682218a44314ada38caa92da7c525e3e96c652d948db3e329cefa5b35130a4ea229a852ad3a8a64a260584cbd9c0eff9fab45e1490e477d4b12c542f6703a1 ?_) (b 87 (c 7 0x5812512790ff812288d65175477d00d3e146550dcc9f4d89e5175024da066382048a231c13f1669619866e631c111d4f0af217896a23c8a382621d5440f2a61a11bc090aca3826742be9365b3c93f4211eb47f0ac230abc02588c34285ad312b4ce67ffe08da47857313 ?_) (b 79 (c 6 0x1a9c6a1207e6b4aa20269dce0481a78730902cd4353eadaa41c41a5812a57e91f046719d7cb222608dab6b106b4acf0a82218c2411a888bd621ae0873d59a9f447416779 ?_) (b 99 (c 7 0x3f0241318b9851130c46a7eb75610ebb3ed08252c73a91068714a58bd6c291f87f06260a49e850a595cc295bc10b0b13d24b29aeb95b14972b15496e1d0c168415e9f68483094b5b0a44c6912c035149c147 ?_) (b 75 (c 6 0x5f42110524d92ab68422261a86a0a49e7ade7feb20dcf040889b04fc39c28441aaece6a3835625822162f68422ab130a21782b619c4428d0a144c4fc147 ?_) (c 7 0x10c08a18124721c3b383d6f3387967730a42286a7ade20a1d9fac4fa790652e61610ee69e399483dbb6f43104b285278a51f042f90306162fa390782569a2bf3f4387f5626502a6629e9145105be85681bdc10a7823f2fb544b43416f06635288591c2f418dcbe2fd0a080317848be7751c28fa35a113675b ?_))))))))
    all_goals decide +kernel
  have part16 : ClosedState 218 (0x2000000000000000000000003000200000800000000000000000000,0x820800020fff020000000000000000000000000) := by
    refine (b 95 (c 7 0x688f8cc5112c32672514cba663381a192a1e44d843222b38ce866a04b730bda4950dfc0a0fef2663f8f8866a1a818193525311c27d993a8ea99fb0a54c0088e54cd03a18a8f2171305c150bb086428a19c9fd2c79038fb2a0aa559c37190347 ?_) (b 146 (c 7 0x943e3353228534310aad040246e857510c944511616b42a2619d0f0624fe0080f127f3102e0f86641532d45f9d0c931170426e62119c55e40ba4d0d8201d66537d02423272a12e4c2e3a85c4d8213e4cfb92ca0b9f42a0acab382a93194710c431310c261d54c4f9322b29c906bb05d6c42de7f3f ?_) (b 131 (c 7 0x4512c56123707ccc5310c7d44020b8027235790ac6e810f2b2a732a89884117498aca1338024f834b1c245a1811bc486e0094df4511bc98962e8e0085c4710d9562c22d85dbc01039c9f8ad471e4c47e44992790ba38c895476715 ?_) (b 147 (c 5 0xc5ff6f094e4217f05cfe309fca6158b64c2a172f0562d3914c2ede7f5d43 ?_) (b 167 (c 7 0x666e9926c3e965d790283a848b479995d04af2893f9782579449fc07474b264fe3f94af2963c904991ba3ae8ea672f53e11fc1882904f2ba095e42879c42f241448f97850a9bc815f6088d205077f8a7fe851d2e4c44bc8140e0398453794b01c67795d150f26323bf98312104f24a63112124b1f5d17 ?_) (c 6 0x25974453512a25e43516d4c56252e854c4156ab44ca7f0a24a728e1a9fc028c267e12864cc1038aa3a58fa610ea120a3851c6a82315d95 ?_))))))
    all_goals decide +kernel
  have part17 : ClosedState 218 (0x2000000000000000000000003000200000020000000000000000000,0x820800020fff020000800000000000000000000) := by
    refine (b 140 (c 7 0x284c150d18047c0f45142b659878690f214100a86fe4394e0b818be03a113e144c3552e0c48436086a483543bff6a60a987b4cd430c3d044133437902a3ead89b040a054235f13689242d9aa1c82860bf4200c289b049205b3eb0011fff1360b284fc143904841a9070c43197947 ?_) (b 139 (c 7 0x1120b4b11da20b250a212c2b04a1870b2388e891513166474b1654e2594d7c1629a38989b1b899fc16c10cd1c943c06454250f2f0f51da8b981e15194b0544c0f39887bf4b41430bc0adf85c4c2d61e88e619178cc1951284e60f4143197ff83120cc8217c94703 ?_) (b 131 (b 145 (c 6 0x58b9e542e2f1dd0f4e0c88ab2150301a9e0f425642aa5c10069b218b8ea036caed2c5b35b2964030a14e5f30ff5da7ec42e2d896010565a1 ?_) (b 151 (c 6 0x384be1530c6a7d802bfd7662fb1c7d81a6f0c956394df6068057cd42cfd6500403cdff0b20601c917 ?_) (c 7 0xf87b04592fad9c208ca6b28a5f0468a07be83ebf67d612c1f5903b103c1a4aea80b620943d8366020680a0db10fff80243fd6501ea10d56a0fcaa587a15590b8181203d0b5a0d0319a286aad28564079a81e4abea217c3c416080d3e9b14c290a15a546a961a928da2593a1010b ?_))) (b 146 (c 7 0x126c5830fa5844d50d1210c110d490e6865c9cc2dfc11a19572a17834837f0b35084090b886ac1aa185c4e086090c5d240b21816210f351b277368166b83136603d2c33e0c3e968210854931e94c2b9213d2c1a5149c147 ?_) (c 7 0x208830e1aa24150bc10d41a1e1a808cabf9666a890b015b310ca8ea65a713cfa4153470b60529efe27c4b99e62b3f9ae085a821061d1d0c7f1a90e8e1e960b882961101a6a036947785491dc4b098902e864f8a42dfc2cd2a14528f82068027fc10d451474b0f25 ?_)))))
    all_goals decide +kernel
  have part18 : ClosedState 218 (0x2000000000000800000000003000200000000000000000000000000,0x820800020fff020000820000000000000000000) := by
    refine (b 131 (b 133 (c 6 0x7310aa21443f422f3f5b01f5f41a0684398e87eb70aa66900a3e4b106b6ca1456c2cf326059e4791f91e84478515 ?_) (b 173 (c 6 0x769698e41d3041a0e014eedc20b48e762de0e8c9a87600f24722a304b60f720559b92328e0547a060ce4cbe15510b ?_) (b 181 (c 6 0x2d44a1f0332615330ca6f03198036ff31bc073d0f8cf4c3996ee40328e88c8582a0b0381d4103815941f393f ?_) (c 7 0x2987ffc28d4fe8638616d7273d3188fd5f08c967a25b49ab4435c9053ff6202ee7f4258382da737fdbc28838795115b98511f07a5e2b8907c2f4c4741195420a2ce243e1fff08ff8deb369353918bfe2a4112c510b0bad8e6628242e892e92d6c445b4395aaf15a10960b0bad9ccc5ff158519 ?_)))) (b 107 (b 140 (c 6 0x1fcf23f02e0bb49cafc2b28e5ff8ffa772428f24999311fc7f49b483e23531e952926a1f9bc2e3541 ?_) (b 123 (c 4 0x5a259e9a92403471f8924b51 ?_) (b 63 (c 6 0x8924ff4a9124aa26d46206126947fbd05a24bc7f350a6066607c6a894b01a88a744a588c3117096fef29e0185c0325a482c6a0585e24ac893c8bc11d19a8cc795125 ?_) (c 7 0x6892482edcde1a52c19fe85bf82e37bc82e163f1fc2e920b924163f2bd30bc3b03d885c17695f9138bfe016a22b58a983b51198acf42f97fe3c83dbf0b02c2effa60591d132b7218dfc923f01e2495449fc7f4903254924a6228894fe0fe3937a5f0b486519473c2a22c6252c0b10bfa982551169fc2b2387d2cf47f0680e21514935 ?_)))) (c 7 0xf979a86a194905cc225984394a87d74d50401c3524fe61310825a2f198148bd04b45c30a09a9fc2c0f88da40625c38355cae97272490747184321b8a74a0b330e6c219250a6c2691847c0ab0a38f43d194b0c28e1f12ae8662f28862fe190379 ?_)))
    all_goals decide +kernel
  have part19 : ClosedState 218 (0x2000000000000000000000003000200000000800000000000000000,0x800820800020fff020000820000000000000000000) := by
    refine (b 140 (c 7 0xd302a490710a381a06984320ca4a3d984519848624c92cd47e1f8d5057a1f8d5f60c9f0842e6583a3284124b29c2e084a0f92c0e50e9887a105350e4de7e4280a9637890347217c1c2fba83656dcc21917c93a1654713 ?_) (b 131 (b 133 (c 6 0x428769312c8f0a520c416523f8316207294f8a81581204a65f1f00e520581e6c148947ebe9301df4d5445145a1 ?_) (b 69 (c 6 0xb1231135e73172252cb968fe9826f1d9642f9306e0628a98bc41a98514d2628a2516863c5cdf80a31c91426dfe5cd78ce18de3b2ca4c1dff54d0fb9625ca9cdbfc2294876bce63ba3 ?_) (c 7 0x4482c2e3b3047e0e238cd47fd34c294707035c3c136ab41a172a19e21ffc9eb056c41f49425355681942a22fa2858fa3144913722e322141c450f1d45e511507c960a82bd7920a83ac4ad17d44962fa285ca8be1524c2a45259442c890ad885c66dc3501b1235b124c7a5f919655a2ca281a92ab40d2c0effac95a96a2163442c7231176f ?_))) (c 7 0x177f228487d51c29990a6f4121544170883523848cdd4352d28dfc070fa8928fe05968fa070f82c2f61fe0f82c0b1f924ffaab3b1206f4bc37848cc8251084ee5e1688c4217252b0446a172e449b3890166a82164f4fa42a48551d2c11524fe1a0b96e6a61410b42e6112ad1c17f0b1fcc21aa0a583f92e098201453a2b36b0feb983874b470f ?_)))
    all_goals decide +kernel
  have part20 : ClosedState 218 (0x2000000000000000000000003000200000000020000000000000000,0x800820800020fff020000820800000000000000000) := by
    refine (b 131 (c 7 0x140d3b4280a3a598ea0d470746d22e38d61a08d685ca86e850048ada364540effec906f3420582af2b185ad20cda5f0581622851f40b424a58844b108c29fb080a369d41a8e0a852111ae3ab4930d0b00e0f471f81e167208b0db8c11ca383435053041d698d4e607bf1c858e6056165 ?_) (c 7 0x1660b0b81a4795b91746a1114ffb64152ccba8e4bfe9210484e6248689239476504b10ca842074947254921706858fedc016254b179a8c584039a9662f01966cfff4b05da2c2f2308c25e17721660b03cadc9840a6cd852d1c258065d9530a380b4135b70620bc561992b5ecc5d6e614116e61410b8589f5d08822fd10979836e1a0a366969500635b35d145e235c147490f ?_))
    all_goals decide +kernel
  have part21 : ClosedState 218 (0x2000000000000000000000003000200000000000000000000000000,0x800820800020fff020000820820000000000000000) := by
    refine (b 131 (b 173 (b 159 (c 7 0x6ab70d5bc30865ac3a52288564b3d2f8663545cfff07b7e2a04536d65bbe9362b861b40ca20c8576e2fa8e180651228af03fc34bf1aa6c0d0df827a188a8180635511a4c14d8a99f69964b0483ccb2580c44258080e8419cd8326f0315ad ?_) (c 7 0xf466608f8461f0f52c0c0d9b034442f96e1bb4993aa0223d47a600ea8f8681d6b399f56e190f029a9842f879820d14dc984d103d822a07b586b738d61f9a3261c91ce191ac1f739a0a6e4c20ffa61864c215b347 ?_)) (b 133 (c 7 0x55eea1ed298582a6229a385080d87f80b011991f2c01238ccac1e5efdaa73d1420233931e4544b45c76d0f2b3039a90e623ee4c295f29a38a1350524c293d0a57c83530b253dc0b02fdc2479028543c894a7fc2c29ff47a11e468af8d14b4097e0e854c092f0d25fa1368569c311486db90b02dcc5347317fc5616b414d090aa1470457e16153f ?_) (b 69 (c 7 0x1ac0a8fceb117fceeb0b01c0a398179c0be2ffe08eff80539df8647315e720f0a3980125df8e42c1a2205874738372399ce7302e88220281a8ae1a11fff014e60db10160da108c981a73c129ff ?_) (b 61 (c 6 0xa7fd1c1a8151a80f0ca7ff37fc2d1221ca7fc0575e880a1fbe85453fe0e1705414ff8acd8442ce406854e42e0ad8814ff877ff37fcd4c13044b3611390b6f ?_) (b 85 (c 7 0x1c82727e1bc482b34c487987039c8c4343e864e4c158a24c454349c9b453fe1dff004720e5cb37fc3f39324c6c4d4b900d1231791a835e78508b9878c380908a4c36e4173eb4f9c15c1bf30434e6ff9cebb4394ff877fc34d4609e9361101018039f4d9285315f982b97fe413f390b ?_) (c 7 0x3ac1a73b3c1a1e0503c0f7911c113f073b0161f0e5383d0a93088e9d6f173ac4317fc93ff3c89b1152c40bfe4701e08e6ffafc2c8e23834d4a7fc35c5ff0161ae7b96b1e407817fc2f44450bac6e61c588a94e17279ca2a1e110121e11930357215857319 ?_)))))) (b 95 (b 134 (c 6 0xeccd42e3f8d4c216439fcc2c15981922d99abc8e50a67249610298257a235a1c61017452433665297c6b20d470f4203b947 ?_) (b 146 (c 5 0x70d0ba48d4350b0c1088380e632ad1473c842070f8443217058050ca4a38d41979b3 ?_) (c 7 0x15885a42d2f8a2a6c1352cd248207b2afe61311fc614adf8447f9b1fcd42c5299944164782c7c1b9987d4de4691d42292410441d4158362fe35309882f8fd9bc810b582a29a4838c3c631953c82fbab08641acaa4d9a3ae8719081d661a79184f2624f8d4f2161a91c4f85bf9e7043c9a91c920ead2fb471a86a932ac15d25 ?_))) (b 140 (c 5 0x72fe892494a20877fc5e0eff81849089329884e4928e11cf2750915 ?_) (b 158 (c 7 0x2d0086f110093c842e3452a44e386a5a1616ae43d7f329251d2c4aa9d26111d0227a936f294ef0a0686a0d758591e84035be9d42124a109943f859942f721f82a0d31c5ff172458908546cc058883e42019503 ?_) (b 152 (c 7 0x4105ede059e4209ab294ffe48d2fe40df9244114883d63cb98f2311c9243441025448449ab1fc928fa20d47f7e1e4841a896f2ace4936600434ab06c49268e3111d6e927f0d4937f0b95 ?_) (b 146 (c 7 0x3d0aa4c9253fe3f8c49362449061235208881894ff99724fe08dfe17f8f23f2d4c42320d6f1e891107e62448feaf0bff17fc1fac5bc0a9f9c924109c924440d6c422de0a9ce17fd980b3502216fe08a3ca8de2113e823e93c8267061988e33831fc29950bb707435210a9cc33a389164ee2291c9215a15185 ?_) (c 7 0x1022d034923f98c7932d600a88f2df4d82e3524eaacc2c0ac49246a0f4d42e5451368bd790cc2e648981530652f289052a24a2482b34a9a8586f1ca2484299ca25cc2a1e87baa16f2289242a428937a9e1e9a4a64935474b ?_)))))))
    all_goals decide +kernel
  exact (b 101 part1 (b 125 (b 86 part2 (b 83 part3 (b 77 part4 (b 92 part5 part6)))) (b 143 (b 83 part7 (b 139 part8 (b 146 part9 (b 160 part10 part11)))) (b 155 (b 131 part12 part13) (b 149 (b 140 part14 part15) (b 83 part16 (b 77 part17 (b 167 part18 (b 71 part19 (b 65 part20 part21))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block2 : ClosedState 218 (0x2000000000000000000020001000200000000000000000000000000,0x2fff000000000000000000000000000) := by
  have part1 : ClosedState 218 (0x20000000000000000000a0801000200000000000000000000000000,0x2fff000000000000000000000000000) := by
    refine (b 133 (c 7 0x3586a311c87831f09e885cb0d63d7d1d626597c6535e98c4f9390b065c2825ac3616d21943c3494e3d8e1623f9506c7214751e4c14bd5637265a4ea437271d876b95ec3942de2a02cdb5a0482e648e8143 ?_) (b 153 (c 6 0x46372f9bcf52fed561fe3f6172c1ea65bcce19690d114be1911ec7c967379a42c66ff8ca3822992bf7e3165339a472190f ?_) (b 83 (c 6 0x3a3715647b9713842a70854bc3185c0ccd9c450ba1c451d6505c43bb0e5564985d0dccb50b6f0548e1b88b3f0e1d24c33fe176f19 ?_) (b 163 (c 6 0x204062a1d0d3e6cdff0d6b139b4e2ff8d272321c89e37bb06e0203304cc545f2793281c51bb9b7803331cdf8c5ffbb0583d94d1568190f18b5a2a996971 ?_) (c 7 0x371c4cb8a4ccd8d243c6ff0164ba64481765338e2dee797fe1281ee2320546f052855fb39bee443fe7a0a9be9867379e9963799e14ddcc4f3185c0c55b891c024f4d392863266698236f279dce425bf3884f6d0e606126640978690f4e6152b6ad1cad4305e48dee212ff82ade72336a0585e0b430661e8be640687abfec5ff0bc04da8bf242fbf67f3 ?_)))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000080020801000200000000000000000000000000,0x80002fff000000000000000000000000000) := by
    refine (b 159 (c 7 0x818fc92e56e672eff166f4b315c5f2cc285661af95cb011d359b085f9b17cd655dcb3175ff32f595313452a43b393c64232c81f040389f5f03982070aac977f84a4540de948bd2930c38be22e20ba6c2311136c20e2b63 ?_) (b 149 (c 5 0x18f7e31f242f6631ad448514c81ddc7711cf8da9928a7da91a2b63 ?_) (c 7 0x3b98d82cd054a1eb6691eab6631ab5821f8d455ebb3fd114aa936520566336ccca3a206cc4706064c214737fcc793d6ee22064635691b3724a11849e195310e32a96688d9966310c24f5311d48154d4c3464f5311d7a1453118cb2af946192786e286b47f02463b94c45642788f2c11b099ddd8232bfe546a23598258c1c770c98c23b51924319319588a373117 ?_)))
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000008000020801000200000000000000000000000000,0x80080002fff000000000000000000000000000) := by
    refine (b 163 (c 7 0x4a128e3a3fe22c20dc4e0a4ad640d14768ac3a064617dbc2561119166c1560844278c89559088a994f32709cb2de067d92852c69b0d184f35999bfef3b15308e4c11e47f9a482fb5f2b8be8a698d2defb0d35 ?_) (b 175 (c 6 0x2c87ff238436192b048185e51118108e3c0c8e88c194a86cd9046713874b520b796a719b45 ?_) (b 127 (c 6 0x651a808947a018d43d654518260e9971fed26a30ae3fc44c665818fe17b0aa432871e1837ae65a8c98425391a8090c818456f01951850c2f639b ?_) (c 7 0x1662eff1e894039211b18d257f92cda669352047a1e848880e012f9e7f21e8fd0257288944465c29a3fe3208825dcd427048fca2251bfb32cc6852850a0f0488ba669351038ebeff418885135089a472371e128e6875090e4e13ada1427088af0a99b1b30a2ee5ec28fb049e97b2c077a8058e541794cf5a66c2b409a4ae0fd455a00b1cac5ff6798d63c019b43 ?_))))
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000000020801000200000000000000000000000000,0x8080080002fff000000000000000000000000000) := by
    refine (b 175 (b 136 (c 6 0x74b60f0195b6f09c463a0d0317cb60f06cf80088c0c745b6f06b2823650649c6f5b078d807809c8fd1a719b ?_) (b 149 (c 5 0xc44098a55acbd0de246f551b0ea9e5f154d6dee6409bc530cda56a1bc64f6256c310f ?_) (b 145 (c 6 0x625a8c466128c57c31932344ad2461f8823712ab41b2b390fc465f950acee3a97979fe2093dc7fb07254c4a869cc394301 ?_) (c 7 0x196192507256ad010195a13a983ba195a3404c1233304ad6e49fd0c4a2b468868d1cc78691a34a983a020addd821c8c9192a390d9b0a4e619118288e9c85e86a70234a6cd1617fbf4cd1a251364e393f837932f918bf65b49980873661fed4025fb4a98b6231731 ?_)))) (b 167 (b 129 (c 2 0xc60329 ?_) (b 163 (c 5 0x66a601a248c0082301c9ff277ebf8c230b996d048108834552335 ?_) (b 145 (c 6 0x5602b32041c951024eb3610046ddc4a86cad61531cc3656b095a2b39018505f3926c8c02ca1a54c024e4ca3c063db319 ?_) (b 127 (c 7 0x9c04ac110440464afeb4c76606402be11650bcff015f59118eecdff548649cc513d7c120e6649aa4323580966220c80422ca1ac05645fa99926901270bc120e3191c7827194a9842717a98a622239b ?_) (c 7 0x24a62cd4e042b230050223195673602b1a15faab4045381118edf86b43877fc04498083a775f08d88661f98d4c36dd8dee6024e16d7c6b3996e4caeca288bd9619666035a00869bf339bb361 ?_))))) (b 71 (c 7 0x24ccac118432c118d0893091b86829e560a84544cc9878bb0bd8d1241850c34628b990684930a6634246187f5c430b88e62338835943d7c69c48352338b08a300c248c369c1c73ffda7120a83d841ab2349d406b48e66c0d610d83b4cbbaa48136d790e324671270c2811fa344615290a4460fbb0e8383f9483937153117 ?_) (b 87 (b 155 (c 5 0x8c390e3f9894936110d06f26cb1d19ccd0d43b4c563189 ?_) (c 7 0x4d9cc321a34d4d7e953f0221a69b09c8115fa5585c40191ab4619b0bd6a06ef3fd36c2a629803634dd980d1bf35a5a7fa3383ca81dcfff3926d5a2b033b7b4cafea1c72e31214ef3fc3dfe9360837866326169065fec7f42f998e6cc634d8ccc234c49380f177f88b7a526ac48e4fe1b984fe396f710c68a34cac2957331731 ?_)) (b 63 (c 7 0x4088122b29892a08da27255d7ff6aa342b97d944e62c200e115315e4a46c3a61394264cfd396646c3b0594b318a9c4e31afa98b31d11a4e6b831fc6ade22318ca1d339bc1bb4809a838629b3680c1237230d0dc465301863a6d589 ?_) (b 127 (c 7 0x8d28d4c6996f2a6a719c822d58d03d725560e6e481da73f46e4614af8c21d11b101bf56540411233503d82d33911e731a659978dfe2bfa90e7217cd54c35af9198b2832891ac034db4822032326de6a66203da4631a4e649372a2ef8c3ffe37afc47a6012cfc6d3950a6236f33b49a85312a3cd46195698c276984d5a4e41c614d9372a0bd2a199b5f9c90e3931b3 ?_) (c 7 0x12ffb8b342eb7328658d0ce659571e31c4a665e997e2331d7ee31a2f93c071fb3ffc0446721c96fa2fd95610e4fd951d0019a8e514661457d4c0ea08e48d94351a4fe52e23f93671612731 ?_)))))))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000000020401000a00000000000000000000000000,0x802fff000000000000000000000000000) := by
    refine (b 143 (c 7 0x470224b3b5784e171b09e8c740d23a240e9e7906cf209dfd2a3f954e474474d9fd2a5b9fce53c84138e9e512161c879391d1e53c57a64747903a785a48211712512160c91de67c79006116fcaa98d21907bbf2b36189e4038939224fe162597a220700d32070b4983132221381d4c961089c0e9203a249216796f ?_) (b 128 (c 5 0xe31531fd2c529fe3c7f6903859e4348594c0e0963 ?_) (b 148 (c 5 0x9c0e0a82a3bfe069bc47a63f91737fce3c731054fc311f8781ee2089c4a60747 ?_) (b 138 (c 5 0x4487e38a3aa87e71059e83d110466d2423ba823361b15 ?_) (b 158 (c 6 0x35bc22949dc2a05b784843b892e9c032a91c8c3f0593806757727ceb4a0b82ce2129e1f9b28e17284471488447840b2388e428a151b ?_) (c 7 0x8a520d2154ebd770ee7b2a2ddae8783215dc1a620a82a0bb90db7842da8790d318329d06850f31e87311d0f36a0a9e4e262de3214b7a47c283c2423a98d9b0ff14e140b6f9a5c5060f03161ff42094290a06c63891c53039b1561181b2e849b3cc296988490900be1d9617f9b2c2ff530798caa789b019bc52de8df0a0fb54a848177627127a13856e7752d38e27985314fa3 ?_))))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000000020001000a00000000000000000000000000,0xc02fff000000000000000000000000000) := by
    refine (b 139 (c 7 0x5a934b53d1681a150c62c920db286a4d6f134f30b00d1356323a248921d31117a2c902d92936a03ade7a659ba12926a075bd37540d24c7acd8b1265217e4a2d941526b37fdbc3b848d49916a6803d737a7a49d8ab351982f1a90855dca3178685a4b4f0453109199240c35398c6661b1dbf08c0964924d4660eaec9e324d47 ?_) (b 145 (c 7 0x1816de28a945a0481908ea6d1468c51a7364ea122691c1606ee5180601d19191411851d1ae425183d4501848591ca4238240c5a6d1b2451481a08a2194b1dd344114874f60c0f5b43326c2825a48e8d0aaa62adaa3eac2398f24d32a04944078f3907a92390f464032b0b0d ?_) (b 151 (c 7 0x16e2a018ad642eac9a848650921d646c15a312c6a510cedce1878309a1b2d228426505db8360da28ce1ddc2a8b28a2582cb46c3291d18e84b2d2907b060b268220b038a424231242e8c341d148224b6508eccb0ff0b388c836e4e683509288b406420928f31acf34b72490918633f9096a58aa490701c2b2880c8cb74386852032d0b0ee4229714f ?_) (b 148 (c 6 0x4f08cee3a11b792685290044f869ddb41256138247714969e83a7f511264d0e9bc094f0d28d4a09293b81832849582e710345 ?_) (b 85 (c 7 0x1a7caa5b96e644d0648c4a81a7d3c5100cc62b00c57f6ee621e804e11ecc84601553181642967f8324dc5039b064092b288020b3d02212a30c81c78681129ddc52024b38862ab149321a0a9349206160591968c56b5b9b2653ade82c99248daee4286f78462703156492309e161bc20c8249b068a0649b3605918490b18934b419451d ?_) (b 67 (c 6 0x4c8aa5603024329c68f84a447d58c4510b1d022098327932357716c424f41a5a487703ce12dadc6216523ba48484b3ba48760d149300cff46288666421006420b4f090d ?_) (b 127 (b 76 (c 5 0x70b6a172c85a728c9a76976641951934f60c193849b464f03 ?_) (b 175 (c 6 0xecd62729449988d40ca4175389cca128f6945b1d81c18268cc1a2876358ec22278314e283d24a886465059a8069a3a2284e3b034f ?_) (b 193 (c 6 0x410482b3115634caff6f80c2c28a65267711a9914d26b1e00e0c019087ffd76ee28e283277228e8210300c6a569e92009340ea64040e2d919a8024516c68b6178e8583a772bef ?_) (b 166 (c 7 0x28ca310aee124202616ed6e0848c5977ef0ad3251e50240651c53a49b0880c2466926dcca8203824826a42822122299507bc99bd02734ff3d0885c270bf0d18b227198311a0b510bc166a191d ?_) (c 7 0x65832aa097a9a2f0d57e0198a6c242b0f4d2168d016fe992a81607364c9367703311dc21350ea2f781acc9b60c8b1a80ddc1a935dc031ea660e6c7713433068a0ee5385587faf423078a019345126e289aee451d021852e83c0c270b95816013d4f49 ?_))))) (b 136 (c 7 0x38c2c090f0cd090f0fff832b6264d4567596c0328ff310b8f264073e00425062fc240c09990ac5a037700c6a41006126d1b2126def4fa78823500d35dd240486e3d3e524242a0c254d4575636192ac16494d1d ?_) (c 7 0x3732318e2015515544ac0a956ef0963efc25320631849f7dc7f8a756069f02f463182e663c5104cd949c203384a25181d58364fcd037333e3a158bf310312cda822c9a8069e00ceca5b72d91aaaa2920b804e2234164da30d4069e924782203ab4f8a29246008b7ab248591a0b4f918e89916c4326418b9882e42a0e4c41c981d5899ab3d292d ?_)))))))))
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000000008020001000200000000000000000000000000,0x802fff800000000000000000000000000) := by
    refine (b 139 (c 7 0x6c1b373480c7a89c3a3b11b181b09179b80c0b8d8bf61208ef3a1862391bc3a2e55bc4621b8b1a8863b1a5265f1ed287a0effa18eb0908bf1c8e8178f408f4dc8a0d819a43c4516adef31d0b06e0b6100e2c54a107902373b83d0a5fe5de9e631df8488547b2d84674624d0ac23307a79a219b4e2c30f881d946c07af8ead5933547 ?_) (b 145 (c 7 0xd2b343045aff524c055a16349551c1dc6d1c1c4b2ab47fc9566ff8c41c4e0890c2c2709d2c31038589bad53a540614541b2a9070a2a9947627196dc74b7138a90808b085672161881b655bca836de392141 ?_) (b 151 (c 6 0x1265f230bb4b08b291e2308946be42c20d93c5c8b046c242170f0ab5e8b12ac2ff4b11b08a92ad156b3ffc2c046b61b63599dc0f418944bbd11d781e1b210f43a630a52c230a0b6107 ?_) (b 136 (c 7 0x1e6608d949b27039c41d0d8464b0f5b07b361620c1c9f0d9392abf71058a80f350d8ef51af8963aae0a83db4cb0592cf485840eea97ed51944e621e01858ae2707a140f2910ac23a1b8da066242821d58534428e84e0798874842e71ab ?_) (b 148 (c 6 0x17118ab6f148465552b0b48823b8b804c2238f0af31055bc1529177f0414309c5585022363 ?_) (b 175 (c 5 0x6c410dc0621e6ff82bab1eee711a4fe20c780cc44f81 ?_) (b 130 (c 6 0x4f3115534435f8464b631c496635501c2307b4a63072138855a410c2d663a089e9a44b551c4224b158f61 ?_) (b 124 (c 6 0x5125e383887856fc63610452606efc22ee1bb18ec7807ea856fc0794f1cd84a5d2942f929bd685d0ea963cfea20821e8b0e9b8d34a45b195926410331 ?_) (c 7 0xee129dfed8e3454e6c4b4f0ae3d776387b362b7ec7a1ecdaf89e439be0d2d8c5f15c5e162180843c771054e37e0f42ce2c66e428a6498e95404962ab880f713541e834b5b01f4a550c401d51d21044ea2a97c044f4b430ae3d1d0f58c43370b214aa317fc2c74511e9d4dc563c4d044aa5b2104259a18886e023a2d9c69a47908d8758f2591e02711569 ?_)))))))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x2000000000000000080020001000200000000000000000000000000,0x8000802fff800000000000000000000000000) := by
    refine (b 139 (c 7 0x67493294a238b38812a10796643303fc7a450ee4c58c97ec731cf449459d47bbe2489581ff6a21d68ad59b7d7cc7930afc847b1b2e345684a4d0a4207d300e52a4c2a36120d85685a40db1b54d3cb0b610366b8500636070922ce2611110cc9bf34879984a1de944ac26707464929a24c6c5486c2484cb0f35 ?_) (b 99 (b 149 (c 6 0x14533be24b18092b993ff43675a14d8ca32a289ab7e08956ced435856e41e5506d97e40a9aee4330de3c6caad20a936b647a7c6c650f0b61 ?_) (b 129 (c 2 0xcc9a31 ?_) (b 127 (c 6 0x49a14aa0f214ee2a83d8408a48cd3e9b7a1963142ef88d44c226aab99522988d54a93287a789b1ae596662120c43161b30b ?_) (c 7 0x27d0299196a2538f1541ebe02e843609088535711827758c3702a3650ad949725b0a8e85b0894824333194c166e07a7ddc284a119a8f4162e95c22c613eec3a298515c1d8131af0a485a50480f094f35cca091553caf6bb9af908d62f6856c991ba053e331b77 ?_)))) (b 149 (c 5 0x1b0c8ad5ac6818ac3fdbfa2bf21d697f6bf221cc4d61b0b61 ?_) (b 159 (c 7 0x116421522c12d7ff2941185e70d516230b9656dac2ba2d439663184c61c9b0c5966a0d0b8c23624c2511ffa4ea40db9610d41aa21b110ca1b2f9649311610bab8e861f9719a40ef1ea9c6cdff4a86e951191fa316622d0f ?_) (b 129 (c 6 0x8d23454218481278ae4dbfce7464f26b58691a290f0324f0d8700612570651ab50f09534843100625bd08a4ca92dc28c83212d1a686649989353c744f2682d11e6aa45b651d1b ?_) (b 134 (c 6 0xab1b092ab45169a83c036ee19c9eb34822421a484d41b2ee14bbf916cd5949a06b9619650f61 ?_) (b 124 (c 7 0x42a16689304b74856662024d242668845634cd2a48493656b19663b31896ea90c99cd9554984484cb31e68aaa16587051a9735e8bd2ce9c64a24f551546f260cb0e6d16a0e2c6c5f0636665a9196bc5b423a17e628d0d9fd920c93da4842797eb4a20d9d4a3a6c9650f ?_) (c 7 0xe3668849942b2b58318f12a261c6914c68686a32b9835a149d18aa323a1a46a426523c4a621e28d1a43a37543519b18aa65310d1060f4742abec6349349365316106c99069dc3506c09891e1ebbb1a98188eb08a2074426577b53183b9bfe310db311 ?_))))))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x20000000000000000000a0001000200000000000000000000000000,0x88000802fff800000000000000000000000000) := by
    refine (b 181 (b 91 (c 6 0xd4358d234611973ffcc43c0709342de4583ccc692f189850c490d465b0c68790f5430a2e0c1a208bd94844780c116e6625e0f373312a3437869ad58662f15 ?_) (b 133 (c 5 0x298f43cd1348d2d3bb4324ca53b9e8011ecc95227635f21214011ecc976873715 ?_) (c 7 0x469c449250d25a0321406373d0bd8f139e9c8a60bd9c34a501a183d241ba183dc504479e894034117806e36a0c65eca6f09c5a63128b84627389250403468962cc4453195a69319695615079b841370358c0fa53d1175a630ef1672318b8199822d87fbb6ac1e19d0a1234d0844650f0d35 ?_))) (b 91 (b 95 (c 6 0x53344f43532cf66426d49b83d2d6590c62258b10421b463d844d18c5a48023d208946a0d8c41b208c62cab251849c971e0b89c968b991040c354565 ?_) (b 83 (c 5 0x194de12c6e4c8df854c08b1a640baf4184b429a6589a6f26c20e42c422e236ac254d8b ?_) (b 89 (c 6 0x214d02c423119912494d4f2acd25e17a155e3090d18348e42c0dff212851a86c22ac0bfe72f98b184662f65086c2a32acbdbdcc8910c16213941 ?_) (b 80 (c 5 0x134c25691e18929b97a4f198c60c235281c591e852f1465f25e585b0603a1 ?_) (b 86 (c 7 0x1bee42201928960adc84a4b386e4bc25e4ff84ffc4b177a136e483120445f61329bee60c4d0c2835f18517c215b96b04da108c189a2f45de8424d251cc1a2133455aea44104ac26f2fe7 ?_) (c 7 0x18a08c5a0c9eb19733203a70f44d9923c4b02208192c214092e0ef462c097c96169060ea421934bd15611859461268c25a2f6f0c4ad2f26c58ca1182b1e62b1b085ec40b604974e5f1025f9f578542f59c52ec1a4d83a9a1 ?_)))))) (b 81 (c 7 0x72896709a120f1a85e35674903d9412978724333036724326e683773490399489ff89c9a722793524c62c428b4896545e490a26a26b44d4b18cee7a2d13c420692820a609f4cf48411e9b2462491513d358c070a83cdc1b0386e2a0489b4a42d224934490134cd4b3249eccb0812a10ee1142ac4842ac2416f ?_) (b 191 (b 171 (c 6 0x1080f21191486ece6f04d6fc5ff3382211848326f3117ad524b5269123fff921a0bd2425c9170270b268384e13d291e27852161 ?_) (b 51 (c 7 0x171049c278b1a641e734c82ce70abc9c244d20888226a012431a31c25247124a18391619c245c6a09d84860e30827096f4173104111bc24361c1104884209ad28ee81850251609ce212424d456b ?_) (c 7 0x1630a308c4774d8b10a93650c6a5626b39e1c213599dcd0418ec2410b219e91a0bd1228c26f4d073ac43c91a904090d6943d026651f0a2d556128ad621838ceb932a2c496f870d344866898a342f18a486249350f ?_))) (b 171 (b 133 (c 6 0x388da18931b0b02c0e9a138241fff37d088fc52e8bcdc631b87ffd1f0a2a0d89c0913d291e0b8521 ?_) (c 7 0x4b17c7ffdbb5a8304821a3c7b8a120f370e267079b86f3e0617425420f452ec6f1b1bdcc290f1bce2672185093432683c64449123fff921a9331272ce357fc6745628489cb3268e43342de0789c358789c64b503cd59c356f490d015ff05b7a681b079989ac6721968f8352b1897242d128bd6a314917 ?_)) (c 7 0x2685c362f7145ee2b1849261b8b18bbe6d408b47a249cdfa43558363c1bc18f6c3fe9453168c3023d23c4a27195fec58f091247b166e134b412811e8a63d06c7d2c28ba711b62c8126d0a280d10466462503694249f06c2b0b428b03 ?_))))))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000000000820001000200000000000000000000000000,0x88080802fff800000000000000000000000000) := by
    refine (b 133 (b 144 (c 6 0x12c92331e83a19a18c5c6490933224a58f46f2a4e1147445691b85812d8c7ad32a4585b58eec725012490589664088ea58f40f3783 ?_) (b 159 (c 7 0x46b4ffc2a05bde4a92a49fec6223185adf459f08a63df4d8d8b70effcc9bc6e863a37c742107d517c0e9b01e2c039b9bc6cb3435b204de1655e7c530b6346f27d7d8c1ba59b0c63a1526c5792954316566c0ff02d2f6ccc8a81c631b1169 ?_) (c 7 0x8d0ccc61ce17fd293206da5a6c72a468be24dd2d84849632501ac618af883270be81894a909060ed2235a6cc4418928f4990acdec3fc9915a2892d3234110739631031219a6e5481110664fc6d2a60fff8857623456d2528ef2a836311063111d35a19de0e58c56de8d1b4b ?_))) (b 145 (c 6 0x45319a66c0616108741c222c4742a31abc840e6bc86cc2097c2361fe4d80da4c6a60069b6931a98d6dd154ce43be0e1a4b ?_) (b 163 (c 7 0x270857d0603cd64e095a4724202095a5f2a609664be62ff9a473be255a54c1c11b314e2c5f0b04a070a8a52b0e494742521811dc0e370a816349cb27fc74d12ace484b4129ffcda2390d17 ?_) (b 85 (c 6 0x3904a72ad0d52ac7be5a128426b1114404016593895033183cd89f7f01c2e0601e558ccc34138e84a0e144346682920032b560c3fd3e53950d45 ?_) (b 157 (c 6 0x9e4e288a3fa8222c68b7661d9559a0e045051a6a954253b0712c4b59ca83b80d6d042d14774596a04844b007033f932221a2d5108a2d5b864d65416888820e3b80928a1450b1d ?_) (c 7 0xc5a14d0515025b81c39170e417b71fc4e2b8dc5b2a0484543079a2c92a2f0d72d4e048b04eaa8b3f9080217a90a20217b79f9b003b8ff012f81d143349cb3364d8b44446d2b37fd9a2e12961fe699b255154eac31c5a7c17030c7061d113312acb12ab77c553f8c72a6613a55147f33823bad5abf30d ?_))))))
    all_goals decide +kernel
  have part11 : ClosedState 218 (0x2000000000000000800020001000200000000000000000000000000,0x88880802fff800000000000000000000000000) := by
    refine (b 145 (c 7 0x492d85a8f1c58c0084a286701118b3fd71372126c38b3d2811a522c28719b370b3cc47ac3fc8499b32189fc97993222d2c220a4899496718c3369550d03a160e8a85e0921022420b4107 ?_) (b 127 (b 104 (c 5 0x2d15da6945196cc9dea54cc285aaa095cd7a41265b3462f63 ?_) (b 159 (c 5 0x7990442138592921b17fea409214db08525b8a4859c43209c8355b8b ?_) (b 129 (c 4 0x26d045631998336365b99362931 ?_) (b 89 (c 6 0x10dfe406f0e490116cd90e00a0a1ec8e66b6a88a5f438cfe44541650b42d28a643137019f ?_) (b 84 (c 5 0x11f71fe2f0d4c41b914c4ee2d2303d8356a2862415501 ?_) (c 7 0x1bad9a14986212648795243b54291aa2f37242eb47fc8c0225b1063162094d9af90a4999c04466c88a026c91d08b61d551444a12808622d230f6518c1691ea811b990727348bb327c6a8b17c954b62288a2025083c8c4f30ccb2d38625d12914e133904f455144825a351284a8b09230da5f7315cbe454d9a80f393105ee6311a848ca67410121 ?_)))))) (b 95 (c 7 0x4312cd423390f4961688ff858168e84a62be21062bf0e119c67c71830f43a9f32198725a2db88b6f9074d536168a2282c460f42496836ca7d28be21279c554251388c3e50e1c52e23888abe2f88ce2b616578a235d505839b88a214e2be230b6dc45216108cbf452909c53b70028a4200514a4c5041d0a514293317 ?_) (b 99 (c 7 0xef83d55b16c2cd5058a823d713cec22af88d94ee422884ffc3be0dcb4a772297c850e2d8cf8c61119150ee318c6e231ccb48baa43bf290a14989c22e6152f4ee2f0f45bdeb62a90b0812c7b2c6af96121df8e88605c863a2b8b4a252b628a6438aba65840138a291e2aaf88c02712d211be2d3889d8454c4184eeb6308ac38e72d955842d7ea0908a2331d49 ?_) (c 6 0x34c84860e6d2160bfa60bf143ad885049493cee22a0ceebe42c221d6c45169098819d294d585b870dc3d452149 ?_)))))
    all_goals decide +kernel
  have part12 : ClosedState 218 (0x2000000000000008000020001000200000000000000000000000000,0x888880802fff800000000000000000000000000) := by
    refine (b 141 (c 7 0x13c5e0b79bff426a08cd4020a45bb737f186ac92d8922d43f9cdff02fc642d605bb2371927824088e8648f7d92536425ed235ffdac458dcde5e4fb12c45a6308cd56cc4375c7f9025e5886a635b310c5ac271d87 ?_) (b 95 (c 6 0x348c4a4710dc375b8f6104a6e24819185bea96d855616a483924968cb0a3a09c0c6a1aa6c04c514610850eb66907 ?_) (b 99 (b 71 (c 6 0x20cd693a10244f3615e14d6930a77c2715e0e6c42ca9f2ec42361b8128a6a4d8c403892246f9c98a28ca67494117c213d1a88c29458b ?_) (b 191 (c 6 0x271cee4de5c972e62165176738739d9457229094ff87a32cf4a401006cd96b0ff9b05a229bf90227a27df1bc426ad20742708b98858421314121c62e38b ?_) (c 7 0xcb18848bc673792504f921df3421e8045a16fc888ba3122862f38932cb4a5229eef8cb0114d2a7b360483fff4a3735610276537a884e10e22571af388ffee44f77af43d2eabd8b086118dc89d04088632b7211ff90d62ca6f2f1d ?_))) (b 127 (b 171 (c 7 0x3b97c438c66420818d51424222b826942fb5904ae3188c28121520832618709c2e5f5ba11846131158d433c3849b8b503008d411317fc33425a148dd4a3b5240cc564b8ff7d82da161158ae212f964d4f4e309d366e10cb44a3da53ed3681632f ?_) (c 7 0x20962436b0a8d70e5884331d2a65ac2a208de1f4ffc00c5b5a1698ebd32350d40762620d47a515198664c61644e7a8ad61bc0c451bcd86e6343142b25f354105e32613255a8231458d61d6cb92d8949f270bf725b128c24f27044324f288effe17f8c2511842b4f288cb5f35a13d14371fe0196ac8c219370ca71b867e3cdf4f8458c8f352f1d ?_)) (b 71 (c 6 0x6a3b1e63116b26ec23d5246201d0918465680c14ff9b37295de2434c48f431030a7122d01cda2c31350b430b2d0936128b4945 ?_) (c 7 0x37011ce426baf39dcc3721d13cfa7fe2f8dcae22b46e42f05a02c69601928c61128422072630914c603271d0350098cb0ff27c7909ce21870c68f1d5b8ddcd8437b583b0e0b44653fe1d1390823ffb71b88dccc44795ac3fc0614984de5899c84a7fc271bd263ffe3b13aa04e5a622c3fd15246fb8966931212c9c125d8094521d921c2b1690aed646309c22e67a376169 ?_))))))
    all_goals decide +kernel
  have part13 : ClosedState 218 (0x2000000000000000000020081000200000000000000000000000000,0x8888880802fff800000000000000000000000000) := by
    refine (b 129 (c 7 0x658c8263c4a5632c0f335a8c9dab0ff15895040908b983312b484a83a608c2b69fab48747741ab162672da0d9a487738d8c4a824f049c87729c785bbf1c97f1ec631cd90a011ea487a491058ed46b1ac1231a0c795a1932372b9962db48af1e450499804808cc8c27b0bfc4602332704e02338f2b05550df8e4b45b1ffcc923252a853c2b336320532092531 ?_) (b 99 (b 163 (c 6 0xf920d69a4552143c4e020a43703010248cf934a99296a691a4966c1cd885a2526c0d04a145a78bd8c634790203b165ff91e8669079995200ceec4249da18c2650f35 ?_) (b 153 (c 6 0xc61d009e7078fffdf8bf3724d8e5411ff83c45df1fff32cc6b107962cbdf119d82f8248b1ecbdfd5d312453fe378418f493b00c4117c78ea18de128bd9c6f1be14243563c4772b16169 ?_) (b 167 (c 6 0x494a8378518c6e9b2f0cd369f72118f4633318e3d3649a152504410859606299e849965094e141219a798c2d0cc930a8218e3d36892f73 ?_) (c 7 0x20f38c20129f19a5a6528ae0965c7914cc9520acda617b4928d241198a65ec61b87bde198f5cc77648e442de9cf4d4401b4d44669e01966d5850663db3cb090f429c982614ee1e80c4ac6829269a5437ca8e4aa186c5cfba02554ce42d202614c6774989 ?_)))) (b 179 (b 163 (c 5 0x9c762114d6c1544494334d8940425633918c3b33264465325d3 ?_) (b 167 (c 6 0x68f112027a208cc28c48cc7a5e587fac4826f8f47737fd96927c90433065a5f241b8ff658be6c1780829332d45f36222363 ?_) (c 7 0x888c3d630042263253559633044bc8b08b08613904726c4064e4954f01164447425198f41103004461163414901d112c3ff7d24d52508c024cac3fc0623364c806a6230cc069911638905f1ef5129424617874440108b2c5e118458c115fa6c664a720880c230cc069911630bc947a298bc03119b8969 ?_))) (b 104 (b 163 (c 6 0x88f652649e2ffa2c4a126a26a03102a64a20c4b1e2d4d80908a533128fe022ba0c2dad631bc0c9c3312961feaa2ab180c0f9965 ?_) (c 7 0x318ce0f35129082161b11169343348ca320658ef4b1004a2194373195163993978e8922d1fd4a660bc92d24ca180829a192464572f630a26904cc8a74a17b1c4972b722f3451ccb2ac4d208ff84ad21d102d2922d1a66c84d5ac2249c0195984033521690bc761c2515e94aa030aa661a94c46da036341 ?_)) (b 89 (c 7 0x47b2048640c1911cf89f00fdf01cf8573602d21d49124ab11cf8922d466d2a60614da66e2423299923a248ee63530663a3fb580fc9362b0198c248325a562cb08cc0463536918c635318db29f0180a0a18c6250a26e8304818b1279456a0601b18c64aa606e47fe0f08c233750efcf93ef920a193e371998e6c11ffeaac421430249e410f030131 ?_) (b 79 (c 7 0x1a83a867a1a984924a34c483a128786ea59306a06252484a354107f036987225ac248c9324d0c891295c9312c28a3350c8781e00c646bce12d247a6c062b9a8af3f0e428db2613d76d212d60137e6a378bece6139c1e928969410117ea234928acc65d05a635514dbe1235128c61aa9c99186d2f879970a28aa8555f250ab61fee30d4e4034f930131 ?_) (b 69 (c 7 0x384750e0eb583a3269d49425f04a6e5f0f08f4303eae2c5141e59564a3a07904588ed5c381d5f9a816c2b19420f9943116adac04b12f9244901a28722ca1925546b9307918228094246d610d6342938705f41d0a4c8d6c1480887a320af837014f0f31 ?_) (c 7 0x45aa45228c741d8703d04043569ff96fc611917c686219f2e3218080f21fcb8c8dad0e2a83c2aa180832b8ff534128c5e45b5a1c7717a0e6e486151918431a918e835458ef1800ec8d57c0791e77f86b8bfe825083c448c4a4868b10c826abe509424aa544d39560e9c90c23350478bfe8b1298ace8ff833208d694692544b37fc3589441d5692181ecdffe301c9b1 ?_))))))))
    all_goals decide +kernel
  have part14 : ClosedState 218 (0x2000000000000000000020001000200000000000000000000000000,0x8888880882fff800000000000000000000000000) := by
    refine (b 145 (c 7 0x6cce2706c7ffd6e2c4cfbab7c9ff1d80cb48d366e27714ce2be288ac8d6c3ba848c6901806763b889be2f088390e9869a10d2036f43b881884918d20204406d2e20f4063382ffcd8023d01b18061100c7d9908b12173d50ca3a0880d6208b386c0ee8ff86c9c254dca42202420126ea10128412be2773ab ?_) (b 157 (c 7 0x171fe8a17d175ffc3a08bea426108a2d00909c75ffcc411b7916c20f067078448c0c8412908069637c96426f0703c8cb74c018b65a6103c2246118012330879176200c3cae8b2d3116ccf664203c8c23079991e7a00c84b74ff43496c8c87610022db8b08875500e848dbc071d430940943c848c373b9681687918e6118743fd417cee02531dd2c840f1d9545ab ?_) (b 175 (c 6 0x1d379980c4a1592c25232d0cc230f40776de86052831d37809146605377421bbb8848cd458b983c35129620607aa9180f218e8371d010b86e230b909686a334531 ?_) (b 163 (c 7 0x5cde378bf0e230b77d843885c46b63bd0e121105e2ea4232280c8b2d969388a23b105a235b1842223b1fd210450321d31c4389944edee65b04e020b839c4b4499b9983a5b16dcc8d0c19404dc9e1aadd7c2f919842f80a290825230d437035319404741108c0c6501290f ?_) (c 6 0x5a2505ac2fd210780275485857e0c243ab666a1d5a40b5fb4ad2420f712ec9311f18c68f168042db79a8d534b7b8896191bcb6e30ec25d8465306acac2b60c63d2dbf071d43 ?_)))))
    all_goals decide +kernel
  exact (b 131 (b 139 part1 (b 151 part2 (b 159 part3 part4))) (b 107 (b 130 part5 part6) (b 147 part7 (b 151 part8 (b 139 part9 (b 143 part10 (b 155 part11 (b 159 part12 (b 127 part13 part14)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block3 : ClosedState 218 (0x2000000000000000000000001000200000000000000000000000000,0x20002fff000000000000000000000000000) := by
  have part1 : ClosedState 218 (0x2000000000000000000080009000200000000000000000000000000,0x20002fff000000000000000000000000000) := by
    refine (b 151 (c 7 0x15aa9d531d1e1fd87fae8924a0895ac619530e7932d0c818c7d30973c1ca9d68b44b29c88d8858b19c1c42b5aa4e6399d87ff817008022dc6ff19c5c8a18918b1a8ea2d64ffa84e42d5122d25345297c24a5088264d4208819264d3b97d2c4f2f82236ff39abdace7218571 ?_) (b 143 (c 7 0xe4320caf9bc390c8712509370ef4a3763064de1685a0d3bd2b180c909bc25166faa033ba69370354a3763c9ff112d2dd45925141910e2cde2b62c22923a348df1239458de8b1d1160f088e9bcce92064584a8b22e0d1267493b ?_) (b 149 (c 6 0x5312c120509d42114307b48be50828d2d10290b18ce0f0d8420f8b3717e1bb4dd83c08b699d060f21850b433d285f3e0a1023ffed21e24a7d0a374303 ?_) (b 167 (c 7 0x699db3a481fd2a16fc0b44a0a873752ea961fe25478e6c616d29d83d56b1811429e82285498f1d8b08b1e8e49c363a498f6143d3b248515f875263d2c250f8748f2f87d8d74319c8925e1c9252c670d9bb497e0defc0f1189da40f1d3901a3a2fc765e11674903 ?_) (b 146 (c 6 0x1b82c1d07414c62c3f00a3f1d8b1863a1e720e8ca673b096111d0ce4231bfd102d93428e8ee2d243989 ?_) (c 7 0x68941f5d0a26e8f1147e351e87d74694b09692762963c6e4a1c8c297a21e03f1e63b0ff0175a1f198021f1fc787e0b635d1b43f36c78a56d63531b4dc61a45563f24c795a31c760c6ec6249d92c58376e84baa3b8b2249d9c330f8d4372568864ff90aad8c1f3905cfc1716271b ?_))))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000000882001000200000000000000000000000000,0x2000afff000000000000000000000000000) := by
    refine (b 151 (c 6 0x4080909d3a35b4ea490090509d4ae41c425175a6d1b1500e1bffc3218258336a48543c4f8293e851dc180a3aa517c3a0925a1 ?_) (b 81 (c 7 0x294e71cae51648f1802b1e17fb8c4a0f932662686496d0c60a0f4cd021f13af044990dff8781e6be306785fee3098c64a860958d32930671a943d3192d09c6378744c2745aa60c6eae49c36930515 ?_) (b 171 (c 7 0x12d060584c13058279f8bfe1bc9c0fd682ccf73b18d82f048db5f18852f048470db409827b21b0942885096d168440480932856d1680b8e4e2a4f93eda409b45a16fb8233f3205a0e1456858e83b4b4209e95d4054183bbbc7d5a2609c14d7c65d7fbcd8616da1b42422085b49c0e84fcd86162a75294528293eecde1da143 ?_) (b 191 (c 5 0x251326425130da167104e479f17fdc602f990b128dc740e0582a492264ffa483a130bc3 ?_) (b 201 (c 6 0x293320e5258c2a0f4673208b1e1916468c43d3963dd04e9e5f07c9409eb644e3b56d06d8618a449543061061f050e81e397dad1513 ?_) (c 7 0x150bc1e4b617f8b528493fc442e64a1569860ae17fc583d0b1130bfc0a9656804958c02e7b0c3909cc72565858d9c6028911cd6a7e783212bee1d09223130c2c73b3e9db46318c96860c38e18e3222172463c3310627a7207c02488c5cce38e188e41dc3ad6d150e46385894051f6d06fa76d1b4024b060ded61cb0c6db42b5e1292c051fa14313 ?_))))))
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000000800082001000200000000000000000000000000,0x82000afff000000000000000000000000000) := by
    refine (b 157 (c 6 0x498bcba4b42844741d0f45a773212a14152f049b83bfe1b477fd2dfc56944741ca5bf8ad0f979b87996090887a258b2ccba110f47 ?_) (b 129 (c 3 0x15a1f0da3aba47 ?_) (b 87 (c 7 0xc62f6dad2b50c4389b7664dd8512c259eb18f90c726b44cec31978bfad03ae8ecdc16d08da2236c28e82958ae71c2f258d8261e0b4bc9dfc03ce2db8e02796727108c277f5a65b24e27f4347 ?_) (b 167 (c 6 0xfed65d3cc14053b47ca4d31c44b0f9c94932095687e845175531332623af81e23c9e49e7a6098bc1d4b39d1 ?_) (c 7 0xfb691c5125878a247a5996265dad0964e112d174e2ea0583c133191eb4cf75fd04e0e4381c443f938a41416a784eda16569d51c549c44412369390842168224b25ffe31b44a758712cfe1304c2ca43cf45983c7f291443f424a1fc7ca2ea1d6e3fc3ec704c63d338a3d6a998bfe750e41b4707f184710b6c3807931d725a63929052420f2dd1 ?_)))))
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000000082001000200000000000000000000000000,0x80082000afff000000000000000000000000000) := by
    refine (b 149 (b 151 (c 5 0x47e1b19d46ad4a9c47ad6cd7f42435f2b57e43150ba1e8b49025b190c255a36d253 ?_) (c 7 0xd5244a1c3131ab863fbf01b13d689b490218f5ad2c31306d434ac6025c3af9298e63d98c4a43e89faf42af928d653061ace67ada261e14bc293692fc09a50507a18960909636276931c05ffb4a18158c13b68116929a183e64990a58c9931a183e148409da5b41b81078620961e275f03d8e135a02579fecb69188ad69c707a99adc36d1303cad13370dc6d138515 ?_)) (b 167 (b 157 (c 5 0x95323a129d8fe3934de7f9652c319282a720b8b12c058ec78fe6e1b9d8968b470f ?_) (b 171 (c 7 0x126d6319828ade37ad294af75d7fa6e3ccb498da33090b0b43e110661ffe6f095d1c23b1f0c693a14723cfc85154b002330907c1f3f3fa593812049494e1104b68053b8bf85265f27c762b4236b2d75fe5695abfa1febcff013f877778f82c048fa64a41b148276d15ad3313 ?_) (b 129 (c 3 0x1321f002fe1e5d ?_) (b 199 (c 6 0x474b2ea2c261987f0c11c740b1623a59740cfb724fec30289af85d25b1833c9130ff54458a83c1fa5b3c751c0f7fd1 ?_) (b 185 (c 7 0x751c3f42114288f16323fef3fc9c8f3f91c3c8b258961b87c3f3ff0e7ffd788fea2f8081fa199532fc2731c031ebfd518c011f1304c0f0092bf8211f99186260f0fd0b168f26258ba3616c58bf2ede7f9388f2f25cd87e624f8056a57e98e57e3e54ae4776593373160f0e46c1b5d4715 ?_) (c 7 0x29374ca040f9ba05321e0483bb15ea168499238781fa11f93a585f7ff9b17fc72527086e9993830743fff431618dfe8f569281602470fd0991fe3924c5223ff062622c16021b9f85e662584d32371f17e268e2a30c7c02475d ?_)))))) (b 89 (c 7 0x1247f666982c6e2482c7f1e1e8fc16c7160fc63ad8b5306319b69225315ad1304d163d04cc469c5a482c941e8fc7476438544c251f9243d2c16f182722490588417eb44c540a9c8c416490f5d ?_) (b 140 (c 7 0x96a50ecdc29b5a38ad41a494c53a50f43e2524814166e07c6e925363196928f165385ea75f348530f0291ca463bb7dc9312d394e0c368140c9e8946a1f5a1fa108f3d1998c531fad12c8e1fc7151323c3e091b8255f130d68e0957c4c3c851d8119342898290a8987a58b6a4470a98e050a89e8916295b47c690a9b8d2962d1b ?_) (b 131 (b 87 (c 6 0xf596530b18cc48e11f03fcd25081e327a348127b964297c6ea75a0f7dc3661b1e9c332f6d ?_) (c 7 0x10bce0512c3c659e94d1c1e8595e8517878c4709e81ea742af8361487be87a4b0fc9c183111f457c05b27fcb34e832c614635f0c7031e1f5305363e1ac3fc2c190587814f6849429cf45f3488e7a1e9a42f0f2cd10c4167a2587e4c95b412d084a0919428166276e59420970c62cb3d287f57c0b6905f63a1284c7061485fa9a18553ad ?_)) (c 7 0x9905e3c8f14c855f2a5251d2cbd298fe47a4928fa99022fe99238ea94251f8a68f0a97a20fd22491d18c9276b30c40b991b891059eb1851478e8ed272c31528f3933731802c1c78dd24940b07eb492418fcdc3f1882e3c0163531aa1bb0ff1a272bf1a60b3dc71427b5b9618cdd5ac703efd4c29df928375307fa3962549478b ?_))))))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000200080001000200000000000000000000000000,0x2200afff000000000000000000000000000) := by
    refine (b 127 (b 155 (c 5 0xf13179826087df98bfe62ffafc045fb587b390a0917b049a1139 ?_) (b 143 (c 6 0x1244509a85728504c2d39c16f2846b54c28c9460100e26a51d80b769fa101c430a2444c7782ce3184ccb0fb48b96f248647444348ed9c921d0f ?_) (c 7 0x5311e23010f4d2720bbfd7f2c242c5ccdeadb929ce1070ee5c29b21f5bf2d61fe22044120208a145e726d93064ce69144d211146141237012503961afef4c31cafcf47ee494d7c03a9ef5a72c3117ebc3361fe18991fed24a1e1277aa26d0f8bc4a1c67265bb5b44cf49245c1 ?_))) (b 143 (c 6 0x38c1d2ffb833860670d8bfe258f40a5f0f4dd9dd45144822ff81911bc8167c5103226e2259e6c942f83d8bfe050cb38e4e3176d605676f08b2248e3b8b68673e8a23a6f77c1 ?_) (b 151 (c 5 0x32d87f8cb67bf2c3fceecb391947714b3e085375368a41fffc119 ?_) (b 159 (c 6 0xc740850d87f9751a5dfe20724de19ad29013025363942093d0a4bf7d0f3b5a4948d298a68dad23597861e97ccb69256d191ff8e8f659144b53c1 ?_) (c 7 0x1cb381211872049446d689481349f61e845cc3b8c1b676d117040fb6986290c9666d4bad12ca26d9331465a3008a23ba5d39b4942fb18677faf2cc720db6b8848284f81028cebe1907d655f338970eea1277a6e1d2fb686e2f4dd367a26dc45e4d9e94d7c376925608d62c86ee43af2496be278246fcace186cdffcfff1bff142a9c925f59ad94877f290f ?_)))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000000880001000200000000000000000000000000,0x20002200afff000000000000000000000000000) := by
    refine (b 157 (c 7 0x6083c74548489f820f3b153820f138c8b35a94ff85e0f609db38d660ee88a9b1d1db780210c15b4013680a6b29ffd500c5a0851406a27637db44501a88a23e9c828e8a24a2cc5ad1f934f27fc4a8e0b8b ?_) (b 149 (c 7 0x1e1ae0d5e4bff862597c7acecf08e0de1c1992693146f4e4767126be1e4a09c270db7896c70f82d68ee6f251f43bfe41a659cdebf42162e767052053209e046f5a360f6d0f41103d7c0c8157f0c6f18afa6f5ff717c9eb4a73b93c4b0f8ce1bffad051cd32deda2a1bcce579cdf5df044501e4a22b6898dbaa2a542862c3feb4e425f9478b ?_) (b 85 (c 7 0x458bfed2058172248e6ff8644c67488c41b8fab4068792589ce36271d04e3a692e566f9244c131c90c89812ab62ffb0c362427a440ed09422b5a3149f42864dba862e390e07044c28cd88b8a02a85a413608e869c84f48982759b28463c10d393b ?_) (b 145 (c 6 0x50a89e03633066c4c1a0e82a6b1acdc154f0286b39dc8e898d62709f04421a320dcbe1a4738a4f4882898694f26d5a4ca05a4e4340d3b67 ?_) (b 93 (c 7 0x12212b0f547d1301e0509e49360b91692a51c0d8effaa4740144dab862288baa999105462431d10c4a0b496451e2c2298e2c2789b370f0dc6f340a62be89853018898a634d944170a1b03704740298d3626d20e952fa3e8874a058b4739 ?_) (b 77 (c 7 0x1b8ee81418d83c48a6ddf04a50185f130541e8f9207aee5f13059c8b8d6508942aee35afc58396923a2c84752942607afa045c132fc5be8af3ba3a442450c4c218b4e51e2c143484ce4098cd1a728b7d0d ?_) (b 125 (b 91 (c 6 0x18e0d425a41a84946e8d9ac6be76d11a3d910ccc6721a27836116d234c61b8bfe76abc5e0994434832505ac69923b68c62523d0a18031305b1a3d5115 ?_) (c 7 0x31b94e5a722140c8ada1cecf6d1b034bed606895f40d01644fa2a2604f1ca101278d6733eb6ea83103e18e439bb0061a15210847233fe41821771b8dff81bcf9a7d3b1adc6244720a2a06e2ed6028a95253214347 ?_)) (c 6 0x33615822a368d81a1e2fbe98a3ba381ac19b1dc8a5f631d1303bdea8c9e7a3b97d8c4c9c0d0348e130f05003bebc5dc1b6d130b ?_))))))))
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000000010080001000200000000000000000000000000,0x20082200afff000000000000000000000000000) := by
    refine (b 149 (c 7 0x295324505ac121bf8062d479311c35bf91c3c0ebe0888a475f1508aee6381d7d82bb0dcc14f2b5b58e3053c04d69fceadac7cfff152b4153995a6e090db68096da70504637930dcda2a4508adaa3051b4ea0169ca75abe1e3a98d5a534713 ?_) (b 140 (c 7 0x4c0a0d3043c0a89b781591619a59c5f87814c967ff84a0a15912fc2c7e078be0913cdee4c7054314c168f1632c47059491e7e2380c562d1a3299d1604c6868990dc117e0a4c8686d0ce41386dbc856707f062491649837a5393c8f1616834e41b89e399923c5a1805188981a86c18919 ?_) (b 152 (c 6 0x8b04a509304520d07c28181e3e2d05aa52985c22144757c3d8e16a3c580740c3eda268b10b162fc72386e2f044b45f850c8792782fe0c824178507cbc22c189 ?_) (b 155 (c 5 0x534310d0b8209a3c1ca3c24f43e1a2d07c5a47118b08f1662ffb3afc72064599c72bf2f ?_) (b 146 (c 6 0x471dc583c171de2c8b85150990942a791676459a42e1e1a1975a37825665389191fe9efe26088bc3db407e1834161b70d4c6dc0ff02d17045285c2b161107968d234b3ffc1efe3943 ?_) (b 128 (c 5 0x1c938245d166e22c7d7c09d687c1f9bdea254c2d0684c2a69062fd8b5f07e3ead5343 ?_) (b 125 (c 7 0xbefe632381223c282e23afd3e47f8c106c28fe8f112b647b41bc28d86e930884770a94246e1b946b5337a0ec24cf5f1ba6723fd4c1168822be044127b5213c6e120a4274456848457fb4131dc6fa64c9dc6ee6528746e321b864ee0a698fcfec7315343 ?_) (c 6 0x29c3134f686ca70d9a522fe2b6f59e2ad7e4cb482c34cfc77f2ebfc3e30cf57c6e2ac66b6254c1382253cdff1962ff9ce26c253251a70d86e51537f43 ?_))))))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x20000000000000000000c0001000200000000000000000000000000,0x21082200afff000000000000000000000000000) := by
    refine (b 157 (c 7 0xfe853383c0f1111a4e43074761e00406860f6707704bc7f00cdc941887b1c03f50080ac1992cc370b69b98a5c7dd0e67d2f816644f65a28024ca7d0a9e061cd3cdefc0f3546e9cf9b4dcc373883c14fb93fe1090c1e2f97b064f1bf8846370574dcc8507be9d81170854bbfc1b9c9e814a143b04c44f7d1d8b ?_) (b 145 (c 3 0x33b043d03 ?_) (b 149 (c 7 0x9f015877f390bf8e034cd38fe6bfa93ea57303ffec7bf074ca798260cc8879214b987836f517dcc0e53187fa53ad0bee60730dea07290a6bf5b8e5680aa64a1cddc520f23e080e993f58639ad1513 ?_) (b 141 (c 7 0x533b488c4f41631d4c7e2c3d130161a0604e448e4a18e18e4862767a0b31c764b16324f44a5f0589a18731d8948626478d103ea46cc84a8d3b29c47189cf244711c43a631053c2e6767a00ddd162a07c364c8d45c1 ?_) (b 165 (c 7 0x327a470267a2f1f91f2c0370908f698391fe02866844cf41b83f75fe260f8fc177e47d1430cb5c7f97a43cfff09c1d8dfe267a3f0be265f9b917323ea610c5b7e3986c2a7621a147404bb812621e94e144c532f03d7d8b1160c687e3d054473abe97c4d2c059fbb55a46a295a451303 ?_) (b 81 (c 6 0xaf982b721b30da77e108f41e5d7facefc030dc9744c469e88bfbb24f345f0a933a25372734307aab18818a61b373f ?_) (c 7 0x1ba99147a21ee91a0a818944f3d1302c0280c69fa3d43c9ff0fc4a1f8a91a4f4500c4aa60345a3f5d7facd3cf425218ff1efc0944d7e1602a19e612e393dba64a64e626036ebfd677e63a200536062d05a031a251ec880882ffc0e4f018d1299263c880b867a3f1d ?_)))))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x2000000000000080000080001000200000000000000000000000000,0x21086200afff000000000000000000000000000) := by
    refine (b 125 (b 81 (c 7 0x3584ef187078937613846d61f9afc484873588576b94f24c921b8a4be250943ed61e5e09ff9ac265da78bdf437118a4876090c929e0ddea25491fd4cbdcc14a5e830f13ff1cc9c4f13a3182e6bb1b ?_) (b 141 (c 6 0x3f237f42e5a6302e5a991f0184e3045a9ec7078096b1394e0b5f8dfe0198e120482e4886c7993d ?_) (b 131 (c 6 0xf3d0186e0df08fe48121b5ac341f5e21cc81fc900cdd3d31d7887320a6784b0e1e87d0c0b318e435cc0b0786e292f8481b6d05cbf4e0f05ad ?_) (c 7 0x31da63f0142d24baff148521ee47fbcc3c05c700e1f444986cd124be47ed6da87dd07e360d8fff91a1f87ffc6ce4248a7fce42f66018645e050fff8780b3d318bf1e0281886499907e061f0250a7a5f1acb4839929ff4fbf11a250dff81e9207a1828490dff90d62a9050788436278bd0e4373271334e873685a3f0f6b1d ?_)))) (b 149 (c 6 0x1fc36c1306ec4f1b97cc15694879920a04f693d75025038e991367a9124d9bfe02e2ff881bcffc9ff5fb49fa0517807d285c9ad15 ?_) (b 131 (b 85 (c 6 0x5ca7825ac3ac105c6eec09e25ac5c978e99e0bc38db98c50d03ea6d1284f50c524c87c4a360a03240b1d38c6892f0340c249b14ec684bbc115 ?_) (b 69 (c 6 0x79e97c0f24f3c0f876d2ac1eea0d0127b821427a250e47c14c1bb0e487197317325767389 ?_) (b 145 (c 5 0x757f305a60ea18cb98e63b0d828069b1e8b9433ab05fc4dd380c363240ab4393d2715 ?_) (c 7 0x5e8ab040543bf00a86cbc93d1287c4d8dc543a234245e1e18db4ea360489d9e3ae18341430454050aae80a0dcb3d32c2cc6658f961fe0281b48c9c96a8f2f3fd36d24daf3fc541de9cf5361fcb136d263b0ff0c779fe930f6fd4c768fba8cb149ea071c530b9da7a587fe282e3d9b14e0850a7814e1093d31812638101245fe852fd4c0d0dfc6081a34637f91 ?_)))) (c 6 0x25828607c53820da197869a5251fe344309e3d17915fc2e279745e9225c100c4a37179fc7f2e9c878c1c330594c1306fcca72178d0d ?_))))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000000000080001000200000000000000000000000000,0x8021086200afff000000000000000000000000000) := by
    refine (b 128 (b 131 (c 7 0xff1e3fe39e6218e42e06ab4dc0c5f630b06915039b01a0606b1e3d5b1a00dfd024a018c6031b92a34999b8918a7249a9512170ceefc21214cc9c2932255a2a6e4681969ba937427208866257c7c3ab99265f0f18c063ed68c61f530509ec0ff29d6b1c756d1571 ?_) (b 107 (c 5 0xc014687e641236a94160312c5834992918c3b075cc327d4981 ?_) (b 149 (c 4 0x53248547d5f0a6fe24b18037f3905 ?_) (b 155 (c 6 0x1bbf4010fa654c0594efc542e8908f37318685ce4170e8058b0b81835d0824142f3200d961a173d566bf05f2ffdcda633a2c14dd2412bf57c995300c7537177f ?_) (b 95 (c 6 0x3922c2cbd1384e7f3605da57e3b1f00656c7c585391058be3705e893e39afa1bf9280b129b8169e0685df4e61906e5f0f8697e1d8b0549 ?_) (b 167 (c 6 0x14cd305c483e63390e50292039ac2a2e06774fe06bcc1f0582e887e1ffd02d4a0fc98454c1f12b983a0e82a4c5889995282bfe1cee94814997f1b ?_) (c 7 0x348ca7615ba66973028ea480ea482aac2a2e0fd89fe8f63b187f361f8f82997db58e37912504b8e0dd365f6d63da8257fcbff0b055a61ac42ddd513c4237bf0e8285fdd00c7476fa0543fff7e0aee86e7631b2d5a371d73498b ?_))))))) (b 93 (b 131 (c 7 0xdc3e4507c5c2a56212ac697acd67a448b82f2405db70d8e14ce434639e87a534705e6c171ca247d0e644305b0ccb056f41502a182c5d1207b7e2ae35a1294cc703e375365869c837028b8373d0dc7d4d262995a6d649e8aa182e7f0b2b58e432f4862e3a9c88f018b8f7251c7d0a9dc0ae2e61cf24c75fbf85c3f938284bad6398ffa0555b884a0d0f69 ?_) (c 7 0x2e3fcf48e4539058091b97f5a7a861ea986e5311d0c7c2d31cf4962cc107b4a250dc1447816b45a8e169c88a39273d4bfad0b8b0530dc143030721a4718c7212a3ab4171615a632389644ad0b61c5927543192774ad01b485a24dc7f868c64756c5a1ae827991da2553f52653e85730f4a75ae217e950a018e486251d4b ?_)) (b 103 (c 7 0xd434683ce2142a61fc9c131a471d47c4aee508ea1231cea7709c920476fec64780c0936d6b8898ef7154a584f491251c15129083e257700c3e256d043c9249b7f8fe39730381e607fe491eb5c4a10749c6e0f8df240e2483e374314ccb18e209db774389c94286fe2580f27fccb1dd0c6e8e2481a86151d2d8b ?_) (b 127 (c 6 0x2a41c898ba25c145e981c89a2ddc2e87c4a03f1212344a1fc1f318226254691a1f8b7317516137d ?_) (c 7 0x88dc695d1754a4a5d83c8e5681c8fa61182c07d379dc86b291bb9852373187e42771b2f43b6b52bec582523149f47d6f0fe523fc0b18dc371d82a45c91d44ad244b042a7a638063d4399770fe52bb1ac36ee3fbe902296f094ea6f0a5d83c03a65f4e62a477113 ?_)))))
    all_goals decide +kernel
  have part11 : ClosedState 218 (0x2000000000000000000a00001000200000000000000000000000000,0xa0002fff000000000000000000000000000) := by
    refine (b 151 (c 7 0x9434842e48984cb7ca462c692841e0a2ed630a44434093c8b05171b017e32148817095a485dc8b308aa2e32631d02e2161054dc931a19a175b0781e8b2a908680f1086897fd5c2b28ba842610b8a81408522d61a8b0b8150cc405128311b8b711332a250893e4f1fc1 ?_) (b 136 (c 7 0x3a8eac20e8c62c458e854510f910583a1854dd47530a2c3b362b932c20ec5cf86f4f815846c9c249d51645a7c7c1faabdd7c344fafb080fb593e4e1ac186924c2024210b883a29ba8311ac8bfe2c57144ac03b27b9567c349b6127e056431b7d36369627c84b275c1 ?_) (b 157 (c 6 0x15cd821aaced324e138c43a3f5f12a984ec11fc8862c11a8f9821f010747e0a03f3e750f0284a0b155a275085633fa7fe3a3f0df0b113a90cc4058d61 ?_) (b 133 (b 76 (c 7 0x1890ce6409b6bcd21e8be643315c1ada9918e7a3309cae04440c45c235e990ea3f0ff47fcd243175b245657c49ab9544a09ddc42229b1f1b41121cc8432b67ff83aef993bdb6bc2e8cd5cdad21649874130643d0a556d1b5064a53a64be81a101 ?_) (b 83 (c 7 0x1b9d4077c0ff1d1bab9587ceb020c7be31a1b69d44a1f0501471a547d0b8102d7922767e014439e0895cea2a1d9ff981639204ee22348ed5eb20b808af36bb8daaf4f0660c3a4e664d80beb0c6256d3a8c416a1cfe30ee75508dcacae15cad2d0c0bc961621af3f6f ?_) (c 7 0x1d03aae3f7718e0c2b12c88379e98d5c633f069887e2501ab6de833b8f8ae25068ae560ead83c6f4187a2bbcff6f8a9998e1c9a45c13902aa56319129ba87ee302a94261f82b9119888593231ddcadf64a075bc0a33630ea812b314300fef0b1a4fc05b692c56860f928342b759b ?_))) (b 148 (b 103 (c 6 0xbe7cea1ba2c5e0636a646e0b97a2c6c6d0bd163aaf93c991645896ac620d0f03f167509c3b590309 ?_) (b 91 (c 6 0x459782e8b850c817571f9d4c44d80c5c755f00d58ae431545d57020ac441704ff9398abe0ac444f9f010d05c72008350356459895e159177 ?_) (c 7 0x54368116402009382e13a99826b017708bcd317d8fa6e86433fe7d6b0ae2af8d6f11d4177752dbbcc6b09bea786859138686281294016d0d6b02e62ab05c3454371b07a621386e0875155f0360313043912789988310d8544cdc177da6c174f0d776f ?_))) (b 127 (b 154 (c 7 0x115d15d64592f85e840b89dac6413a99745fa10b20650cda2c226205c4ed6335e254226213b58fc115d00cbb3e188656484532ea849e019432a08988d5bc599fc105f310127862188febc76da3563 ?_) (c 7 0xd47e4088b3705d3ccb5c7f8457c4580a0425112fbb95881346e3fcad0c131577dfe4a3d459c8134f35ddc7759108440adac1e2669108757cd644b53242709f2bfd8bfe02062d605f6868b244a222e442e0a40803b8ffc9ff272b3b42f80dc7f82ff6c662408ac3900db4252b1115ea5c2ff718945c284ef220ae4562b21113074304d30792130458c0e5437b68dc6f0927019b ?_)) (c 7 0x19caa43221d4e27709050e83f109f46d820fc9caa3a3a82988869b07e9bbb6b3987ee31b15ce221f18a81e8880d5c9b150ad0cc4431a828563526ff455a9d899ec11f93936163a016bc3d1640c3635577d13 ?_)))))))
    all_goals decide +kernel
  have part12 : ClosedState 218 (0x2000000000000000800200001000200000000000000000000000000,0x8a0002fff000000000000000000000000000) := by
    refine (b 151 (c 5 0x63188879a0d90856e3164582b171b185164f28aa8e8ae347fcab9696388b8b43c45c1 ?_) (b 107 (c 4 0x310c4928a09e521d458b ?_) (b 95 (c 7 0x228584c0989d7d064f4b6111814f95381f5f4aab8da4b2bc76af71fe5c7f8b9085f7882e2b84c96bf71fe13ea8858614e201362049085f1490ab84c36d784c9d84c41089d7c3eaf8b93e2215895361608a587acb4f2f01b14a59089c5717a641b14d78526a110b2d ?_) (b 147 (c 6 0xb689184a425a9ebc764383ffe13c488ebc76268b13c4fc6ff171521c9e22cac9fae2b9b45b2782e36561b97d78422705642ab17691d8e80b2f2241b611305 ?_) (b 103 (c 7 0x526d38e3a284bc70080225391c4ac4aa5807ccb44512ce25a192dfcb2d1180d584631c56d6e2620da8aea18ac3fc63c995968947c1b425426212ff8c43eee1b9b6bc18e3b88961f891327c215b0d452263b812274b2e8165e211b61 ?_) (c 6 0xc5560a9482577074e6148a96ec46d270a4291b3bc522a35854871b25ff10e37aa16c20d874612dcc2d639c27fc75cc17159b56c2b3696e87148499a361898d3c570184e6e612f1589 ?_))))))
    all_goals decide +kernel
  have part13 : ClosedState 218 (0x2000000000000000008200001000200000000000000000000000000,0x8008a0002fff000000000000000000000000000) := by
    refine (b 125 (c 6 0x4e0b0f86852470e9b89e1b2308c4711e8cdc23238a6623a238be9e1bae1387c8727b3ffc2c47178be59333705431258e834b4475e0680d1d2710c3318d5fe91c279180d091f213b ?_) (b 107 (c 4 0x1d3c4451b21148225bc3b7302f113 ?_) (b 149 (c 5 0x5e1585f8dfe2a178a43c2bdf436520aebc14952313 ?_) (b 167 (c 7 0xa45c1542e36ee851324496131d04e2e130512c1d2a81e36ae164145f5c2f139542f188d9020b03aa60d83b9ffe16ae0a6363a09f1bfc552d84c6ff5c90237118d8172a32d2c230ad2f1bfd9ffec22045309ff270513af15d221396236961981d0293bf52c3312a6e444cec052abf44e1852c61669189912611769 ?_) (b 101 (c 6 0x239247213eb8172701f22ab25af1d84b1f238c22be312b481e07c4421030d951dc5d2b87c2e428705c54170fd521c0dd78ec54170f13 ?_) (b 95 (c 6 0x84ac96258440b9f0d9785e02bd42f69170309c161702c2e5e1498614762607c9c5f1187c84cfff097d64411109225ec21395 ?_) (b 173 (c 6 0xa9792c36ff204ea27cf89e8103af2e3fc3ed21a258d8f5054ec65d79dc7e4467ffd7858231d8763f23bad513 ?_) (c 7 0x2f80bcb298addc81850a7fc392715853fe36939b7f8a6299b7f978616b0d8175b20456616b36ff0ac2b48ef26ef584b97d054b7464f19ffebb0b2d8162a3612c542e0bad99ffe161200d9ffe16170549cac0900c695584ff9382d784e0c20a4e7217834111dd963e65cd8a82a4f22346441b27ab3b ?_))))))))
    all_goals decide +kernel
  have part14 : ClosedState 218 (0x2000000000000000080200001000200000000000000000000000000,0x8088a0002fff000000000000000000000000000) := by
    refine (b 149 (c 5 0x14370495c6d6a0db040a5611ea621af8782b7505b92915f9485bc64305318b ?_) (b 107 (c 5 0xba67110ba25095193c845d14466192517402860595ac8cdc9108033e870b63c0b338b ?_) (b 101 (c 5 0x5b43988696b0d88721310f061252b0ac6a318b0c6548b431d ?_) (b 167 (c 6 0x325715d84192bc88d22e08ffc1f220283a6bc615ca66606814a6561f6570d02b58535f1d35f901e1d91088a6465fb245cc62c02b580b0ece15c8457171b ?_) (c 7 0x14e10b24162d8285605f96b14250fcf3842b63a2d9aa0cad86874c40ca142b2d910d484165f82c494b2be892ad2458965a3a489842909ff8fa2901b4f0e420b8b310f0ea25188565a0046e52118de1c762c0c877fc16c90d43a42318b03a238b170f1b ?_)))))
    all_goals decide +kernel
  have part15 : ClosedState 218 (0x2000000000000008000200001000200000000000000000000000000,0x8888a0002fff000000000000000000000000000) := by
    refine (b 125 (c 6 0x10e2304a6be30946c6636be51414008e34884a871ca7042b3695e2a28c4e9e4280b594e59c119bfe26c1870d3042960814cc4615b245301872af5e350d31 ?_) (b 149 (c 5 0xe31894886e338c6c620a0bf8e8f1184a6e12cd8c7334a946aca4233113 ?_) (b 131 (b 124 (c 5 0x1a942024b3186a636d1dc220fd086822a143006ee6325 ?_) (b 106 (c 6 0xbe13b684e9f004a4593501ab8ab272c8a53e0fcd8b26a1a35425260d8d407960ca149d0c3ba14324e65b5564335f25 ?_) (b 97 (c 6 0x2adca0d4c2518107961febb0103cae638a8f8020f33111dd0a278680d048ca160481af590b8439516c1feea15f ?_) (c 7 0x54626095c3300a18e9f4930cc9f2f92a677e35571293e2b9aa6e1c6904415a12bf78de195b1a564138a9cc195b5f4361024ee24c75067d20c549326c55bc441116f842a49b7a0d3e4f8e93893274f0946d18e458a220e8a7fd62673ed6cd4fb48a1af8ee5f27b245f2b808be4f10cac5b81690be024f159a90a5faf590d ?_)))) (b 107 (c 7 0xd3c3318bb83367292288953024336a51174a662350046a0b40caf75fefd2b1646d1d27d3cbc1f0accc33250945f3e9bd113cc5ff48946e4330afd593a6008c8252b8088f7d8f7f959aa1853368e4912b111274e21011365e9f273d49e3900ac8720125950d ?_) (c 6 0x1688d023686178744e09cb442632e82e930a94cbc6c6995611bc426b0229bb10bcbab6621d0d2193661d5c4f00ae8d26b67430d ?_)))))
    all_goals decide +kernel
  have part16 : ClosedState 218 (0x2000000000000000000200001000a00000000000000000000000000,0x88888a0002fff000000000000000000000000000) := by
    refine (b 136 (c 4 0x762c012c89cba170d ?_) (b 97 (c 6 0x26c720f13c5c931e95c0450809421e4f1f0d07c4f17b482e0686efd120b86bf63d914305c3e013898968158888434111381 ?_) (b 163 (c 7 0x1504f6e4f16ce25c804e34e276f02a0f011d810ee28a553c0c2553c0e6cea31536a6222e826956f17442594f1f0f4221f910ba038309dbc4242a7c9f42d3964429e021a8b03b020d17 ?_) (c 7 0x54b6262d26c66509dcac0ae6d4c1991111dc83270ef460927d38092a0b4acaf95789cc6a224a8d404841bcee562200c24ae2d0159006d133158069e2e21c921233288136d28866129e4a84f691cdc8d432de3e1a07c2fb910dcc320fca86657288bd4c770895868110049d221a0889e244c110080226171d81 ?_))))
    all_goals decide +kernel
  have part17 : ClosedState 218 (0x2000000000000080000200001000200000000000000000000000000,0x88888a0002fff800000000000000000000000000) := by
    refine (b 125 (c 7 0x270f0a6ac8647b1c86462997c0fa3d4d962b450bc5603330f4c61598c7a8a33c70bc060f959686d2ebfd4cf4c60da7b42932d158a666860a03f243d270246a42368f43af244f213d5f0cd5f479ea6c664e7a95a98c62b1118c13d7b23fd75fe7a3915c89c603fbd5f921aebc9c27657f8d6272be1d7e445517e9c5603211f0d ?_) (b 95 (c 7 0x9b088565e7fb2bfd8bfe1a00aba142b06a2b0fdc954341f19abc890a4fd7a6c1d57639d49c4c089d574063d57411010195a6c58e489ccc0d0aa140f8cc56444c91138ac662f0982ca85d1748f01490bcaa7a044843d911395801216489d22ae1a8671 ?_) (b 149 (c 5 0x17902409cc6c29152d84e230526681c70513 ?_) (b 167 (c 7 0x6319985124e185124f79fe18bfe2a0501737f405317fd970261c915c9c04572c8442bdcaf82c8a8097d542b99a6c0363279123caa1afd8f45793af3fd4c8c4c5314f25220cdf6299e8980240c3ab802912b844ac3ed247a020895ae93823dd005222111c3846b6aa1a1ac2b5d2a8689b2ae4ff87a63231317 ?_) (b 173 (c 6 0x26c06425b0016d49979625b5d00562064e16c343730866633596c342fbac54e7aa15ca4eb57920eb62cd152dfe8295e7f847aa0d1591130ea18c34eb421b1305 ?_) (c 7 0x2e8ac2b114d833111a80885c6c54171181709330505d6ca40088c250a112a8469f00ccd362f94cac3a50a0223030f4573611c5ff0d60223c9ff270b515d50f46a578f88f2dda428a2112709c2379fea7920441585b921d54630f93c88682e0107b96173222aa6222d8222a3615804a491009a979fe0fa44024e06ae056660d910354c8f06ccc7c8f237513 ?_))))))
    all_goals decide +kernel
  have part18 : ClosedState 218 (0x2000000000000000000200001000200000000000000000000000000,0x888888a0002fff800000000000000000000000000) := by
    refine (b 131 (b 149 (c 6 0x16c8eac08c6c1197e056eac91150ccb8ff4ac0879488f5fa46d41eb69a8c6349585e349483e2b6dc71b4564a661785e4b298105 ?_) (b 167 (b 129 (c 3 0x9b1580a3223 ?_) (b 169 (c 7 0x570cebe577706c3b0a15c44be5e638960136bb8016106c286106af964bc94610181a015702a96231386abf024799b18662f00554be0d984566c9b198c63180938ee498ea330945f780a73c9ff0d4a57c5f3246af901590bec29b0a41557814b2b ?_) (b 89 (c 6 0x29928467a4083661532b0cc5602128563330a996e874b11e9b2b19808c8c2331ea6c012595d7806408cc256153136c2330185102018f4d9923bb515857013363 ?_) (c 7 0x24fbcb2230320501118465729b0af81a224084402c78573363f19037e19a56ac042b1aa58be298cddc692594ec584631a8efd647925c80e808688cd46305136c60e94c970ac2029846418c372b01258c8010d35113429305cd01ab105118563361c9fd ?_)))) (b 153 (c 7 0xa69515495e325755dcd58501a4af1be47fff345715a047d75b350e1d0d036ee6305077fd0a2f0be1a2975ea9a43e441ac340aeb912445616f3522ea07ab82223c7d31220bc607c340a02c8b4fe90208cd26aca8bf22d64a8e86867d35b18ca11905b1 ?_) (b 171 (c 7 0x1d4049855cea185b49ddc587f948526157068224e320154c63a9fe8236201939e92213a443430948272fbfc7035d4ac2b178cdfd0ac9c03910d0cc56eb36158660d19428563699bb8294da985200828526d5f912f25 ?_) (b 173 (c 7 0x4b2b00b8ec64d80d1502b1f18c756158ceaaab07c03c615f8c11e9e3b1ee8757700b8ec603004af5406ad9362b06f8c542306f8d57ba190e3095e7f85775fec0ff26f4e4431a98af2756246139 ?_) (b 191 (c 6 0xc92f02530945dc7c033083e5f698685302562647ed42b07eebfd6a019b0612b15558c28105014012b0d6391 ?_) (c 7 0xc71e18cbd6aa60177711c380ace15895f984611d4142b150bf18341d028c6231706d59c8c230834e40a8a71d023ab1d9bfe30e5bb8f825771872c0d2f9b0be5e0fe5814c4a59641a5f772b179fe1a1872f1c2b2563056361d4adda2a4584a2b31ee82bf4511585fa10518c54318aee86f1839179284b3638c4a5e3363ab91 ?_))))))) (b 125 (c 6 0x14cc62b38d5601390e63bbaff1c8a6563980a18220100456866a0af4c028d5d7c7220466adabaff066a65617c74050dac330e419431d87 ?_) (b 167 (c 7 0x6621c844e32aa2a8e8d21d03e440e9084a1d550d362216701074d6225e5896c3189444023a871a40119001691987270bc6ba3048650e1eae0292a158c984859a078be235b02d880233348324e0c8059dac67023cb17d78062c96e7c65a61c148088c225b1d5d ?_) (c 7 0x129aa212b2442b00b4b593e3a044bc5615b08cb428bef44e2a17ad82ae72d82ae72dca84625d5dd0d24e230ea564a12a6e54745b739362b270bc324a26c4ad2ab1d174afab0eaa0bc0197ad4942997844ac5b0a9f44f0c86b6212805ac844f2a27b750eaad21c8052b014224ad2124bc0b5606a42d2ab951d0f ?_))))
    all_goals decide +kernel
  have part19 : ClosedState 218 (0x2000000000000010000802001000200000000000000000000000000,0x2a0002fff000000000000000000000000000) := by
    refine (b 136 (c 6 0x2380910bc6b4e647d9255d4542bd69d4fd7c7129a5416920a8847129bab781e9613dbc6c36c28895f138068426bd9f ?_) (b 151 (c 6 0x151dc1d579f1b4cd025f01ad61b0980125908ea192a9204e144b1b079125fa110c1a49094f ?_) (b 156 (c 6 0x1f924a15284474088e8e20bbaff02fcdb45f18e7a120d8938e969e2b84431218f8da24e3a59d862af0381d152481c36960a8b834e45c7f9bc9250c1a583ebe77906966d0901 ?_) (c 7 0x4a12ba84aaf699f83f91699e94a2f82496b4ad890e35a3d69ca8864b0b4eab0ff0890e54c717d5c59e485a1659ca98fcf8bfe278223a860d9f8ae1ce4ffa543695a40e8869f4250c1822712043a0eae0cddc158107256ad214f53c243d2a8d3f634ab894659f856b4310ea1af82a0546eb4ad434b13 ?_))))
    all_goals decide +kernel
  have part20 : ClosedState 218 (0x2000000000000800000802001000200000000000000000000000000,0x100002a0002fff000000000000000000000000000) := by
    refine (b 151 (c 6 0x1762a0d398965f6b33c6c16404965f1dffb313c2a0f012d2c3057110aa12a83c55754fb584b04b3c146c5c348092c7417349160f2ab590257258e8758133d320a9f1b21 ?_) (b 131 (b 159 (c 6 0xccb9ef09d64275b7709d3c33204663633ec44f3e65c88e8911dd3ff0b21393c6e377632cbb5e50808e81d1b4fd68575095a056ff41cfbd5ada31c199f42156f ?_) (c 7 0x95093e6f6db1076cc3f4fa2c40ab67db2024096316a6be33bfc1f2b01590771f1df1e850a0f9a11ffed88da580d12c745725b7d883aebb31115a2b5b575fec763197a27e3e56a05e63f44a98ad5a8f912448d958fd2c36e38c662598c727f23f31cda65f9b45a404c7319c938ef2c8f8ac6619e1971febaff677fb4c2519e1d682fad3f91 ?_)) (b 171 (b 159 (c 6 0x25a0c1d1994a113be3a04c779b0cc656ae37884a5050dd8e3ada364143a40a7f1c1f630740fe3c0d2d08b72d93ed7325b8bc126e1d15 ?_) (c 7 0x91f1583e71a50e83e15e38b58c9903e2b19cc95453008acec429b7e4169598c3f97e66387d5a7b92caf449c19ff157cc372c7cf4402e3b18b80a19ff71e30dcaa67ffe19429f0880a211b99337feb433531cc48996b0cc14008f9e65d1cb1938c65521004816f108da01150254a63057195 ?_)) (c 7 0xaf712482c4a2d8ec7e3e0bcec3a0207854008ab58a60a8f86e77251b05a4a3a12874fd54058013bf959b582ab135988012515802660657a4a4b008ac44110bc0425008aeebfe7c74718ec1413928ac663a4f814846e64e312c4b65ff9cb0d9200249fe5d110b1d0aa3bc90b877f21d02b65e4f1be4cc6c5500474254a9d9f8b8ff2109c54361d3163 ?_))))
    all_goals decide +kernel
  have part21 : ClosedState 218 (0x2000000000000000000802001000200000800000000000000000000,0x8100002a0002fff000000000000000000000000000) := by
    refine (b 85 (c 7 0xb9922979fed2070e7e46309855ad1598c690b1234e2b40ab9ba1d8314e116d27a04b77c630082b29b885331b889c67fda46317bcff04e618cffb482fe78cb9154421118ef3fdb42d830468717fc6d2bf745725b48da371d2a89f10a9db55e8304e86f3fc3ee07f954831d111a43a4520456aaeb9e529144b0389853058998c44531581c81af753f ?_) (b 147 (c 6 0x63570aa0c81a115d074a02a7d0231e5a0c66da09bcc133882c033e0498cce2c713194c532b75354aa259dfc8c60985a55631d11 ?_) (b 87 (c 6 0x3bc991d8ee573af2828275ebb8760b762a4760a0ec143b36dd99a07142c9b8262f508284e02ac846ee7c137884e11bb8304c6efa41a058a4b27cabbe2a96902ea6d4f ?_) (b 197 (c 6 0x44cc119f678da3727f38d20b1b49f9e098dc6d4fe7bb10840e78b92ce7264442c74286f3fd17ce168336948a36f3fc138bcf0503a05cf75 ?_) (b 57 (c 6 0x29cb376294134e5940be84516cf9be04db402226605c4f9fff02751d05cb1df10a2c41efa2cb48ba10ac17e3754f14c0216a585e61ab8124a2596ef839132396e2ce37505 ?_) (b 177 (c 7 0x561fa71d83a3b25ff573aa845882c0e4bffe6166e552008da8e36b88dac63b928c65b79fe12ff9b46d41929f21d2ddf06ffdd41459539b4992108942831bff9f1642207044116d18cb79c37fe1f40b4e118333 ?_) (c 6 0x468c522f9004a64b04eb16d0755d07be205c5d5a41d5a24e716959828d21d08a2c2c575082d770020b6d168e8271d83331a4d6f91b88e0b1d810b53cbcff458b64e3b05e7 ?_)))))))
    all_goals decide +kernel
  have part22 : ClosedState 218 (0x2000000000000000000802001000200000000000000000000000000,0x8100002a0002fff000000800000000000000000000) := by
    refine (b 76 (b 104 (c 7 0x5b1390a07af82b8169550be1d2d0ac02da008540e920b58e3a0725004366452a0c4e3a0f804342d639dc3e42076303450856058e03998e81e155f05ce2078347066da2515cfb009c98cfb5c7fac3fc2cf4409f8941a53b6e581a772860c5b5f1f13 ?_) (b 92 (c 5 0x2449105f58760e278ec9c5b23b88ad6b0e8261da71381c0469238be459118c8a477175 ?_) (b 101 (c 6 0x6e2d1ac25216d1b6bc7103a544e2a1ea0412d68fc562e159a48b222483c6b15717504c0e368f86d5f018b ?_) (c 7 0x6cc8be2f8855d148e03884f710ca8bc47a78b00e8e457502a5e1683cbe5938ab85b151783dd425418b617165389c2854a9c97fd9eae67978546b16c7c160717dc45f0110c584722afbac9853aba0d9fc61b8756a1a2bc76ae9224974ae2a2f83aae0387915d42607a9c02358c85e372ca168d7aa5004eaaf4f8b27 ?_)))) (b 195 (c 7 0x409388a1e40aa88d07156bc0d2ab48b986490558969248a88e1ee22340b93fe18e17f8924a50966c324d698c133f1f11c99390117cee0abe885c4264e58bff6e02ea85c58b715294841506885cc09956bcfa3b1f41c492177214770602c4caa3b29caa0e1a47eaa27216f11 ?_) (b 132 (b 151 (c 6 0x2a05078b86917598887a34888aa2e420c77c92188ccf4056f94eb4569894e041c61b5855ad070aa2b156971 ?_) (c 7 0x15a717ce217851b457a722dcc531c8fcec9c5338878491d2d55a2b5f1ac7ede1c4addd540ea9ca6721c8c4ac95070b4be0aa0e7a2b094f368c7c3074443715a99db183313c1e44e204a98a6568a5694aae05dac425d98c8b620b81d6c24a55c96c0929ff9317c4a9fb3c2a0ad3ab8722b13d4e49fe6d092750831158e834c715b1888e25f2054cc76325634a52b5569 ?_)) (b 104 (b 85 (c 6 0x1a2be05dea7038920d5b1082b89058acc825138e8540eaa678fc1a068941c3f5b071c931298e4163f151332d5e5753a0c09d38ed6c388982caf1dc4a0c541f86908023b0763 ?_) (b 82 (c 6 0x76045d50af81666262f84a6d81234cc928e0e8e6af008ed7c3b0769d1a6631c74623f4963 ?_) (c 7 0xa8b6ee1cae6152cd78b95b04c2ae74e931ccec74a716ddeecaf708af4e12bbc6649770e909d7a8c54135b07afdb8498eaf9241f169986853ababcda3b1d1dc1c168e96c371433347fe042bc95263b1d078557c0b12bb82a2fab8945f0d137d15c997703a4eb7076244c86d2af8a544aff786d18acc0f325ea25a415478121 ?_))) (b 99 (c 6 0x16124f1ad062298e94714887c4c10af85f787641856dcb70d054ae3a6614ce4638058e540f0083f7a4a13cbf6e169250a4ccf2d939321d0105 ?_) (b 79 (c 5 0x20c9e2645a9e1def0028a991282d4a009242a8ebe05 ?_) (b 84 (c 6 0x5989d545b0a802d68a56863fde604998aa53188af22be058f8986b452458639130503b923947 ?_) (c 7 0x12ac43fb30d615992c47b5e09d6c8831ad03c2b6a18e18fc7c1e896655ead264561de0eb415358fc254c91098c47e3e4e079221d150ab86d62b65522319241391c32648e734e488e49c07c4d7cfc045b0987e050785457878ad6d7c1fdb8a15f3bc280858b635828be270f016263f1571 ?_))))))))
    all_goals decide +kernel
  have part23 : ClosedState 218 (0x2000000000000000000800001000280000000000000000000000000,0x2a2002fff000000000000000000000000000) := by
    refine (b 153 (c 7 0x5094fbe04570dc24351604cea239162e4c0d0b6260d67a122ceecb31848261ebe00c8f1603c64010fd789ac8ce6f012ce1a228062c1c3271c6f0dc89144dc45b01b54ab24a28d68e42388c671454481e75194b ?_) (b 146 (c 7 0xc5ff19c3425568ed65929148e02197024ea67216c2491a110c6cab04ccf37fcb90c677572d0eeaf0231d5815575ba38ee2f04999c8b8914f0253391170c40e17532382c63058f88a031605da40ba249c951f2582e37591305b1689b10e8c81d1f939640e0f81c17164b49 ?_) (b 76 (c 7 0x5781c6b4681c3f32630b4ba63331c41651a7804da8a388ad36a280a38ce8b22c43272c8f81c4524a2c4945a1808681a93078a75707887260b41aae0fa56910d164590c9c1d068cc3c6f1b990041ba717956338b6306c2ab70e836e24994f43168e2e07c0f162462c1f159b5c4934333064bd710031615b899a851c27b887d149904eae3d750322e91438913 ?_) (b 55 (c 6 0x4e0f172442e2601ed234869b82789198981a2725b1ba8273ab887c152643a136f388b8d8b61d1ddba02644544c75189258c591ac31170fcc98cb40089c3e26a50d8b ?_) (b 125 (b 151 (c 6 0x54ba13c99114ad60a8d8866e07454cc5c1b9e9336a63116b47c0aecc8631c90c4e5c4712c8845f3301 ?_) (c 7 0x3805140bb68044c9b4028a2d29ffd506672011728a378d115ac18cce9ff80145d5b72b55e07068da0f19cc86d1f389c6490b03a2ad85a0b81c830a99cc8028a3a5281d5e010b401ddd52948b6e3681c3306d3ad82e41b74da4e011d630cc33010b8621899b884a3aad4020a9599c8815e12da442ef91f13 ?_)) (c 7 0x99225a4c60c69239531a645d419528de35d2a64991fff695b80f375b0651c0f1c466298ae95a450a78ad8cb92d83d1dd45b11e941d2656dbcdd1898c8e89711b171720c9bc9c27678911c170f6254c2b2e51e4496ea08127530085ce42b50e25bc4507e259c6c40916f4c689114c69619c2b1215998564b47757113 ?_))))))
    all_goals decide +kernel
  have part24 : ClosedState 218 (0x2000000000000000000810001000200000000000000000000000000,0x2a2002fff080000000000000000000000000) := by
    refine (b 145 (c 6 0x3384b045f2706cce271df04aede6081cbe2f939087414f14960e26e4496be2f89c0e3a1dd82965f18c1dbc757113 ?_) (b 149 (c 5 0xd8c46a158729118cd83f91188d836c1356f03c2a24ac9aa470557c4777218b ?_) (b 85 (c 6 0x7e1fcd937223137d22823a8682c5b07ca7fc0090ca8162dfca0a482f8852467ab60ca98216609dc4c16af8a509609081257070d35 ?_) (b 157 (b 159 (c 4 0xc5b0ecd9a7fe1d352dcb67d8b ?_) (c 7 0x3ba7c754f838ae355f0f93eb200cead31f9083f1bff59074d654510d47cbf4a18260a981d440740713fc3f2a2aa14fc0c29b7d452b364880eaaea4e0f804012701cd6310540e6b18908d6fa657f8c4754437f27fc1c075fa58b0ea9f4583874e701908537d27d160e068b6c17d5901c7400ab8ea1204b054c0642a212c5bf3bdd7c0960bb908024b1d9541 ?_)) (b 153 (c 7 0x7af8d6b2076082fad8983c0f6e4f93e02459627d670caf8513917ab73ec1ba59c1c345f2387233a3a0b0404e680e57814f8a541c599d7c348430506b2020b0e4aa0e04c175e8302d0651a15f1d ?_) (b 165 (c 6 0x1b0145936030562c661fa0c888be71470c2a3fab1d15b220b6a2958d19c5b7c51070130103c5a6ceab21a3a9228201d452a27d4404348409c888b59108092c0d0747 ?_) (c 7 0x6b0113d46cd5f16d6eb2070d01c470ca8d7c5f36808e86b0a81347d320c896a3e4a8082c0ac88823e056540416b2fa0dc7577cd1d4317700476ac57c8a348e036348e02499747c16be3b832a35f9f21 ?_)))))))
    all_goals decide +kernel
  have part25 : ClosedState 218 (0x2000000000000000002800001000200000000000000000000000000,0x2b2002fff080000000000000000000000000) := by
    refine (b 91 (c 7 0x1921299569f91066cc58c8af849088d206a62ac8938f761aa89c1cc100c034f8689ea777132031528e860481c15503646ebaa99e0d6fc5ff2ac6273b0554c13927170cd0388caa840bb905c6c095361a81951c93a081a5f02aee9640938ee5f2452e540d648e4911aea82a62c16f041111a92e04273712c6f031a9d5dedc429b40d324b2f89702aa046cd624b1913 ?_) (b 79 (b 127 (c 6 0x13d7ca52fa64220e0897e34191bc32828d5b0eea5b704411996fb10bc9e08a08236210453fe355f8d1dc1d9c675b962b64f812116f691d9549c392499c636fc1 ?_) (c 7 0x124bca2179459c710ae06de1141806474f81075a5691c51c0763770c66e33b48ce8ebe36a942735a346741039b8c1431b5d407031bc81671b04b6a6d3055c0fc09b48e073eee3389c23ba9be8503770ce27038193e75a7811bb02369e01d1ace555f17 ?_)) (b 127 (b 99 (c 5 0x1ae2a6b04140cadb876924e08eee04c1dbb39f62d4db57fc9b16d8b14c54ca7853fe553b6f ?_) (c 7 0x1545c6b2705cb22a16cd65bbc48e2a220a9ac5ddc72a9d9c15110ec326759055824f0626d3e1a704d6a64e19c245d3ca12854bb29f304aa35baf243915d882b662204412b621b59545c57e0826e609b593b784e391ced632492a8d6391cc64aa35a8c4ecf762c42658f19c78a2d5b26476136b6f07219b904d9d9a6f155f ?_)) (b 131 (b 85 (c 7 0x20dd9dce6360186c0381cf00e1b813bf383908ffe6c36e206dc614ab2d81ce9279b46ddc030d9c6059c0440e5f021d46ab6348d81ddc628600f9c432ec627203dac0e08ea3a89ff8e237bb17c2b4c80ddc71813115 ?_) (c 7 0x19caa7128c4e714f1ac365b1c50a4e338ea9b7115370337dfe2d49d423ab659c0b98922074715771ac4e070a9b815054e46b039d59ddc6e198315d6a15819221f539b83f033e04f4302367044b75774fb7 ?_)) (c 7 0x19e671b06c1cbe0a8de0e378da78af6b588d6de19dad1b6e1c99c2f16b7839b8ce2780e8e2a19065ac6e8a8725519f746dbddc23a783615c12bea72cb39b8766b0c89c090386e4f8167b716cce1b10277a502e6e770960b481ba70382eeec62c8b20781036f41 ?_)))))
    all_goals decide +kernel
  have part26 : ClosedState 218 (0x2000000000000000080800001000200000000000000000000000000,0x22b2002fff080000000000000000000000000) := by
    refine (b 91 (c 6 0x38c3078101c7d488644411750d14d224b4113e950115432220716c116681d5505240097c340d07350660119a32be1a489bc5916190b4daaa26d5516571317 ?_) (b 79 (c 7 0x4dc681e11095541c07c10449553046444fa6d44df25013901d8260b39a8d62357ce2ea07cdd762c2584582724f97dc40cad81211670b7052516821b875810aaee372d15c36944fbb81e8b5f2517 ?_) (b 61 (c 6 0x1507888019f03d249f35072bc32b20c8b88239248828b09c88d62e1060460cf86882920eee0d49302be568d491132923507125643477414585c175f4f ?_) (b 127 (c 7 0xcb583d82021a92472a6064d47c33867fc671ac67feefcc20ad854d6fa30c046b6092a4822590c6026e0c9246a0cc5afe6e48c1950c82a01089c88d0aafc5982932230d26cc1ac32be772516cd74a2e154ce720ece42fbeb39a9067d3bb5c4f554907 ?_) (c 6 0x12a945c494b06d4417dd5042b808ea15592641c750aaf898570a70aea2607d28b9b8158881ddc1cab5c4a1608441e9408a498272a2064734a2e9530c251dd5d5a72351381 ?_)))))
    all_goals decide +kernel
  have part27 : ClosedState 218 (0x2000000000000000000800001000200000000000000000000000000,0x822b2002fff080000000000000000000000000) := by
    refine (b 157 (b 123 (c 6 0x4080700c0a2e5416069280681dbc3b2a01e045a4aaa145f43e2882d3c193e8860cc12a9027625adb786e2c8dc2c420370c1c740c129d4345a4b63 ?_) (b 125 (c 5 0x5501966c72a2b97c941d93c1d44347d2d00dbe0ac9407510d0072a25331d ?_) (c 7 0x3e0f9b8025d0f95ad31faaca8352115a7e4e245967ed31ac085507753042c9b83a1a7fa0c85dc04220758202119b13cee0ea20a633df070fd28180601b4c6b2a2b8ac3e3bb7cc16a9a90c06a61dc453f6aa25d991d4074639202288df7cc1350314208a9c0974663799304b0ff8d26474270083aa9289b2e8ad3f69d9ca932772563 ?_))) (b 163 (b 125 (c 6 0x1e831546cee17c7ca601f0c72aa0f8186bc91c898732201f0c72c61a678fc5a35806421a777d02f063f05c3f772d1d ?_) (c 7 0x1d63037c6d21303a132709d6c379bfe0493264b4c09825a09dad821a322944a1a52894b4088ad32b0ff250449e05541b6080b008ab793660b0c2a02618222b663a04c9915b1d98331118e6c040988c88551118e6c1c342b0f713fd61fe63139824d868c6ee4a0b098b9c8c1a5055bc0d95d820aaac09082a0ab79822d855361b6f811371 ?_)) (b 91 (b 148 (c 6 0x2f81969468b81729d298d327209883374ac585a1739ab22c8222c4d3204c5c1607033791 ?_) (b 130 (c 5 0xdbe04c2275391a80e6c019a4690d0b9c8aa6a1580c1b30c0d4d66038955a9b0113ab ?_) (c 7 0x77110b8225c9c864d4272a8562609eac0e2c550bc4c990990a574c946e3fddc9f3e00b34011fd58033e01b447e8d488b811130f58ce401359b10407ef0afb0ff8b1a9d57c176f264034ccf9bddcb8ff22d7c1aa2ce41c039a91612889320e73be095a47291170d0990eff95434e4038b00c513500ce77c960e4574a8317ab2d ?_))) (b 85 (b 127 (c 6 0x1f4d8069bd1251f89b00f44950c9b0945992d2b48019b134c85a2563391a4025318226a5304b641c900dd6b131fe8f9365300867a5288f908c6012993ea51f0735 ?_) (c 7 0x3a80c5d2a1d44dc41b9a85cb412838aa1bb4ad255811b00207551d828e6aa9684ec3017039ec1694100c03bb38833956edac0e0ef8dfed3431fb8c6cc134ce6150af06ece42edac0e6a38cd26a39137c6693f1b1a46b351171811391 ?_)) (b 127 (b 153 (c 7 0x4dd09b46e4f3b86783110043e4241837914d8094219528fac8131a43e55164c98cf10789b381e8b28459ccff29b398c7c13195f1f47d10db80316099a4c6722060cbe2ffb92281770dcee5f016707 ?_) (c 7 0x16ec930f8c5b9083cb74a250c627e307cc74a26da486772f928c81a696ee44917d0d24121e4dbb385d1f2991a0161aa8d34326e5453c31330c010fcaa340cc901d1a0612b25862722598029e0f8672aa509e1b1c584a1702f4a634c998ea25088fc564c998b42f56128aa692649444ea1304e2e443043277010889906330b8469417639b39 ?_)) (c 5 0x3960ade95a41907e3eaa2a97d324a2e0c9541b3bc583769412d ?_))))))
    all_goals decide +kernel
  have part28 : ClosedState 218 (0x2000000000000000022000001000200000000000000000000000000,0xaa0002fff000000000000000000000000000) := by
    refine (b 159 (c 6 0x5d5b569a423034d844f51890ead1b0c4432707ffc6c29b5690dcc3df0ae6e86c204eae0903410510414ad4622ed3821485ab634845041c0d84a4c25ef80c140ec147 ?_) (b 103 (b 151 (c 6 0x413aaf825420ac5c6cce56807a12905c6cc356818994a099154a1205c4c8aa5a14b0d236415d ?_) (b 155 (c 5 0xc759b48068212d5aea030dad25225b1c56adc313 ?_) (b 163 (c 5 0x2d812d2048864e6e450ae92820f4064e348d8122dd086ca4ad024a4061b1513 ?_) (c 7 0x1d413ab8240c03b302409bcff2b40ca10a9bc9163c9ba9224f1b80c9c50ba852073e2b44b79fe36ba92c36a78a502063618ef3fc2469c912757030d2c61f246544bb575b318452b318e56df7ff8e1806bcff18dd65427308012b30e190647542556b421b1a424a4750eace2b94b488f691d7f5ab87221d46cc5ff3a85786066f562643 ?_)))) (b 99 (c 5 0x1312a275650844122ab053ca28e17a186e5f41 ?_) (b 167 (c 0 0x0 ?_) (b 151 (c 6 0x87308c852610cf42854f1846295196b10eee4f1641711291b2ec15d663d02520750959dc989857c542e908221913044e3091b012115f4386e42ce822b9762913c1 ?_) (b 87 (c 7 0x2cd2abe1b98756ec2cab8ea9e83044eabf0e1c869fd6aca9849b019d4113af48067553316f2e55e5cfbb84cfff5b0c2da0140888b25708c464c67ffadc286215b921731b94390e81d51b2913 ?_) (c 7 0x23437737fcb22fa51361b573708c6e060bf4b0e19c366e4f98d1e36ff39d28673706e3631cfd29797411d28886e0643aa8213075314a903823aaec25a7b5b98de40948569539f192a1957a64dd6c3ac38293a9bdd8d20e4dd5d26455b1b13ab ?_)))))))
    all_goals decide +kernel
  have part29 : ClosedState 218 (0x2000000000000000802000001000200000000000000000000000000,0x20aa0002fff000000000000000000000000000) := by
    refine (b 157 (c 5 0x3982195399392ace1399c1434110bc064567411040606c79170439a88ea124f55 ?_) (b 107 (c 5 0x294108e82350d24cae16b185787108ae520645c5ff0d21b2a0c5dc3a024a3e6950d55 ?_) (b 101 (c 6 0x43b58c28e3093c6e2a3084c1c308a86e267e04c61478704c54133f1d0c219a794474750240c519f1753c5479dc9ccc30e288245104ab8c30903210d ?_) (b 173 (c 7 0x5b675586921d30451c34979141409001b7692702a5f21672b868c0ff348881faf9a42a4e5e0d91c692390a587eaec2055726109088124f308137371fe0881c0a8491856ad016302abe072e3fd2c2901850440e1f00aca025e034836e292daf3fc01118bc018593dd054433b42579fe21d680852054bc330c2a910ac05ad013113 ?_) (b 77 (c 7 0x1de148142bd5770d4270386e023aa582e189e1b8516c6e290ac14bc4c29428a5052f15cb50405598685717845043491d6682350d2104b050ab742ac041453aa0285faadd871302fd5055ba1d0408adc1722e4ff8222f5b41210d5e6413ac830e1061f7473210dc5ff ?_) (b 133 (c 7 0x11e632381b85091040a6390717fc292085747fdba31086690d028748443239042a051b570ad0e5c9d8631b8681d32150da2bdf052704e5905038d978691d08a6929ff0e8ec7710ad88a4e0a0723a58960ac896a2f430da631793b48a62fa5c29a6355a8beb8ffad3113 ?_) (c 6 0xa4111788e41a10c6032f270d34c73029882708af86f263aa295ebc009b83614012b82b910faf8ae1f532f13 ?_)))))))
    all_goals decide +kernel
  have part30 : ClosedState 218 (0x2000000000000000002000001000a00000000000000000000000000,0x820aa0002fff000000000000000000000000000) := by
    refine (b 136 (c 6 0x4e0a48e24a94da42820626c54b647130b626172382cac4711e6c354f0c85d2c25848970606d9c32521d5d ?_) (b 91 (c 6 0x156e7cc1116992a32a3a846a2e6379a8431edc9232a55191544e1d55493aac5ff1713c2f08ca8e687551021731178cedcde2a815b9056572562171913 ?_) (b 131 (c 7 0x5e3315b71661c6190e04bb032e686471dd022b6e1cd0c8f0e19902321a9e0c41595b7104663567204660c4a8c60407087e6951cdc86407350d032350de70c4320715032811125835690c9048d6dbc23862b79210c6737fc3120882cf8bfe0d4076735868c3015da18ce074703296075b9529 ?_) (b 127 (c 7 0x7b020c9692866495d0a6ae169d49429c1aec796e278a53e5b19085248152824ee210b49519c093e85a7832153e9ece4a8d432509b67d0ade08dbc2303b39d8187736cf8bb4a2e80c7a35198ba3d2b85083aab33b630233b93ee7ccb901ce4b969950ce2f4f1441242e61955254321272a190315882bace5547 ?_) (c 6 0x2984a5d691187525179758c09dceac16974a246292110a9f2dc09442c0c15e04a2064a867551c2dc78064a4ad0c5b0b7ea69290b0300c7785631dc23215517 ?_)))))
    all_goals decide +kernel
  have part31 : ClosedState 218 (0x2000000000000000002000001000200000800000000000000000000,0x820aa0002fff800000000000000000000000000) := by
    refine (b 147 (c 7 0xad1dc791c755c5e13b4a1926152284b1d0aabca85b2191c742aaa5c8564b394a95414c7db5022b0455d8c238952cda23aa8b6de1395bb94613959790211074554f155dd2c15c3bce86471545406144c4305984108eaa8b87258842ae5d950bd2a132741 ?_) (b 123 (c 6 0x914711c7c532294404571688c8aba089748a06256e4ce3342f72650c99d1c012151dcc61a3ad898d7669bc26b634a543a428727 ?_) (b 151 (c 6 0x12c5d0503ca80e2e0ab2404828b8ea12e44a654310e42aee076109e1d6304446173142b292a3205c0e520c85e1c1505671321cc20704c61871d55 ?_) (b 159 (c 4 0x15cba0a94cae372f072b62e8607 ?_) (b 131 (b 87 (c 6 0x3686627374180ccc724015dd885ee453fe525ce68555cbb93c526187086159c8972b726705 ?_) (b 71 (c 5 0x5379a4271bc323e378652c4b65570dc472608d940e8a314520a2317 ?_) (b 103 (c 6 0x5c02218f869ea8c717fc31436f06ad213a1b080e4b9501c2e05f0d0ec60b98926172f65114ae4b67 ?_) (c 7 0x25851b9541de10664cd1ff004df220ee69955c875a88c5c170adaa373085e14590385cbc4ae18d42e62338c631232142731339bd5dd803b380767d315c2e0bc28bc32860b98b785e25ff6799eec0d40446860652c4617e71d09702612bc8c57648c55722938624317778773 ?_)))) (c 0 0x0 ?_))))))
    all_goals decide +kernel
  have part32 : ClosedState 218 (0x2000000000000000002000001000200000020000000000000000000,0x820aa0002fff800000800000000000000000000) := by
    refine (b 123 (c 6 0x440c088190823a52281f0508846112103950a502232840fde1b94c02172f0020a470cdd22f732dcdeb75e004148e322d9bd76298513 ?_) (b 99 (c 5 0x1746f068ee4c8244ec60a261709304f48cc2286270a61f815386a02260b2f ?_) (b 151 (c 5 0x321dd5e850932423fe174f284aa32d60490e32175b17612191513142ee0d57d4ec61905 ?_) (b 103 (c 6 0x10c0321843579dc5e72c9531d4522b8ef42a66184a1f7521c88ae3bd09aaf8beb20b2d2ebbcff30fe4860c9dcd44e02159426a328d2ae27194b13 ?_) (c 7 0x35421432541a90a185d0951d9d88ae5d1745ed30e1750dac2f066ee2f97e6ffb7427191bc216e50eec589a90e86ab0bc9e19757315691c5ff00655ba21b24d221b4cd32b9bfe328c86b5946179394609509dc4e3bac8f8ee4642992cdff0ca8ddd2c43178bad81a37ca8854088eecb10db903576e6191513 ?_)))))
    all_goals decide +kernel
  have part33 : ClosedState 218 (0x2000000000000000002000801000200000000000000000000000000,0x820aa0002fff800000820000000000000000000) := by
    refine (b 86 (b 87 (c 6 0x1b86b37bb0693613cfb08229fa30f4569b0e96ebe009b9782e1d1d60c11069d57c64167f9d4c37259ac522079529 ?_) (b 63 (c 6 0x1dbc3a61064c20725ff4329cd6070d5227520db2a6be00a449c3406af81c96068180e0d653c59bb3ce0ba9c9607cf ?_) (c 7 0xb92a8e9ac138e9acdc58955944e5c9276e03b789c74a70de02be0708ffe6cea116b0d065fe20c04deecee1bc4e02910d1265f0125b08bb068bc126a0e039acb11e95cbe55bb1856e6fe71d4305cca076e56e550c9842f846e435ac0e8e0a5627a5f499021d464812f20af8820e519049d4c62ffd781cab23a28b8a34529c8e2857d0d84a3774b5b ?_))) (b 93 (b 89 (c 6 0x2a0d3b8b73106ba8751506cd81405cdc14821ba7d6c6918834540c34c382387308a95634e6ffb985fb75b30cc225e6ff828a12989536c20ada801052b3943 ?_) (c 7 0x779c812c40a19ff0ed3ad86f2c9d56ce66b2c41fd907c0caf751501706adb781ab2589ae8cb30b9eb9a75987fac4544466994348a1780c164ee419434e74702f3e4b49b98e83117439cc033ad88a88e156b550018a848b74250c9918150910c6b2602119360255b30d62d8a848b342551f0ea2a7891dac5b3585684a30ec99552c5f49902d61d08eee23151195 ?_)) (b 163 (c 7 0x4088c2e0b94823749ae1dcf4c231b9cc875b14d58c91ab2a54de033245080ca9482966af28422c2390220129952aa385b6105bcdffbcff95028ad5f2b83aaa00845bcd41a8464447a617430a617c90a7ebb96126cba2b019c8431dc8d22120088e84b93788c916111950443ba18085d5461518ea5e052715 ?_) (b 128 (b 89 (c 5 0x1bc050a9c8392c3ff4ee482220dc3e05c142b66ab3900a72d239c88182ac2348e437159b ?_) (b 104 (c 5 0x1ad63742edea30be3e30a19dad8b6b91d0c28669184e4779515 ?_) (c 7 0x94b9f721f646b03b98b22a0040ede038ca027602a1c5710cf5ad64748cc7cc69b1509254ba9b1581c591f0d42a95fa50c047717164c0ff4caf8e9094c97c7c9684591338bfe25a1bd17c0e14e6ff86530af966842e535b1027385f17ff6437814c23eb6250be3e010b8ea9b1509a714aa11f4f93c990d4ac610280b81fe991856c7d7c9f1480c5b353793 ?_))) (b 156 (c 7 0xde0b97f64290147c0e175b17c7a17ca7fd4c2e4a17c0f2aa15380c950f82a02308385ebc3aafa9c2eee12578c20f94ff80e0195a10a43e010babc9946090688e29ad80063e54a7deaf15610e4c26f7711024229b0e46d6f030acc239b7ee8150688a6cb93781bb938ab0735874614702456331555 ?_) (b 100 (c 7 0x193aade10f653e29610deb65397f642b1aa5ca82a00cea2b72007722a720187b4e25ff3dc06a729c97ff1bfc1ae49632baade24486d65b61090a729ad855845b3587458dc984662b2a2d8b6c2a36f11094052b5a882235a853fe6c1cb7ba942a79f104440adc872de064e0d4746f5a9849f2b198a88e151d50e12a36b55 ?_) (c 6 0x5caa8e401c2a02120ad1ca8d6439ac34498e9ad0cb91512c0eb6c21851cb68206a032a2705 ?_)))))))
    all_goals decide +kernel
  have part34 : ClosedState 218 (0x2000000000000000002000001000200000000000000000000000000,0x820aa0802fff800000820000000000000000000) := by
    refine (b 101 (b 151 (c 4 0x5995cbb0e1a10cc2ba0b8192c744307 ?_) (b 147 (c 6 0x89797457177561c112110cba4b070b61a3505f54610b92aae4bb3218e8171159a5453178ba8f174315 ?_) (c 7 0x7508b1a6c1d038e431d9fc902d2a61ba42d224a6c74698703a1936085a41780a44745130c3a190e199844433650066d4d5c28c38ea19a1a55a4198becc863a1474c8634b0e541c0c4f801b0ff319784617031d1bea2813085e3b0e560e884778701c81693197819811d81929c658b9c065b6908f2b24894741d8703a18c64912812d287d55d ?_))) (b 167 (c 5 0x2b97415259f94a99018b8308cce1511d185ac3287571840a195d0d ?_) (b 179 (c 7 0xea3b1e63092a51d4dc771e40b19a4342e28801630ea3aa58f22a08c40ba98586f410b9fab80e40a085c87288a6823105c2d5c1920d040e22064f8462202ba80a27b18644511a082c6206ba022ee1918958754534a98623f06ea6d2992f06e5e315d61 ?_) (c 6 0x11e98e81cc369aad1e450475606821562d82e7a09883a4f26c042f04574298288c8a0682316907cae5d2585d63113f ?_))))
    all_goals decide +kernel
  have part35 : ClosedState 218 (0x20000000000000000a0000001000200000000000000000000000000,0x2aa0002fff000000000000000000000000000) := by
    refine (b 103 (b 95 (c 5 0x122de89974d63aa2c96e6719cd86176122cd61b0af8c621669 ?_) (b 131 (c 6 0xa90615570a52a2da2c531aa70540c245727cea2ace0088aea2d70d5a0615d8e8b3e2b97c07c90b94d089f0100c8a7500de88a174b0044b07631b ?_) (c 7 0x28436013a81ba54b0b5668d0b46c56d9a36d416b8d67920b2b0ac29219680c7a85ae98c585a3717d5c4b45d0824372b917420184b3a08b6469041716459525b45528488a03abd5c1505c58ad34d2a58d896571dd6c1b2b975174a9fa161 ?_))) (b 123 (c 7 0x24a1f0694121252c5b421b4cc923661c0d9d615f4b3022491836a12b96bb861571f6141230c59b87706f1e1bc08dd28eeb21b8c851fe08c0a7c16ada2d246f0a421656c871916c260e4390dce735d8a187134596dac8108d02face088250a8b2059c857c21cc21b5542a59432606c376787090b62c03386041a4920653817dc12f4128b33a7d0a37214f ?_) (b 99 (c 6 0x5533188a7930897496048461477a1012668108974963627aa896110f6160806450de041b279922b85a8948ae088b6bb8529053298f4f97e840cc2ca2b5570dd6a93ad156113 ?_) (b 107 (c 5 0x25896ee169484519945dc814f1029f0e2913 ?_) (b 131 (b 133 (c 7 0xa631e395c57b52fbfc628d284ab675a0c6b45415f2d6b7eb3f90be93048aebf1b078255f4aad9488a0dabc382f94afeb4542c2f96e14950f1cebf4214979fe159499a3c6c5094816adbf17d5e7ccb1463cc6b5110ab5a579bc3 ?_) (c 7 0x4b338b6ae4091684429b9dcbeea1339e6e1bab84b5f7515055190b206513695cea2a6e23caca2330abb855031ba844b7508ceeda9e2292c372b28af84bad3695e061c2c8190a93358621e1b010bfea288c4046599a7c1f5faf450ae2533159444bad8129 ?_)) (c 7 0x25812439986e561b97cc62c4b4c94e8b370968b7d15b86430585ba1b32a49655f9872b4866221ab6357c5f210d706755689946c3aee853d844fb088a7516c58c2695d08a56514b29 ?_))))))
    all_goals decide +kernel
  have part36 : ClosedState 218 (0x2000000000000000020000001000280000000000000000000000000,0x82aa0002fff000000000000000000000000000) := by
    refine (b 131 (b 147 (c 7 0x300eb4950dbfd5e56351f15c631437e3e520a8bf1fbd318d8d25f356118c56318aca42bd083cd4e118ca513deab85639151b810150903259423509e7c932995c2a36c2255f47a152bc0c7853610031e53955a991fe5aa59a96a61299466b7a4a979fec2ab6345 ?_) (b 133 (c 7 0x568044a5319a440f0484b431e2b4a6cabb2d847fc2b7e1e836566329de7fe1a5417e69ffe20563c1d23865fcaea85750c58ca073740f865366568cc2dd08ae371e0483c1b1fffbf1be4429ad43fff7e29b23fe47541ed6b2d6b666a1ac6812a115b79febf1b0a401bf9f0db42093569 ?_) (b 136 (c 7 0x634f07942da36a0c6fb229af8bd318497cac31958291b4bbff24c68d0d8486329a12552f1c5125992561599a3c5314e345ea9ad75404b6942ead37e19ad43d28bad5e18668f0040e2557da4a495159b8b5d56488d016917c0e6b7eab17c15273157 ?_) (c 7 0x172b6282aefad0902bad3a9b8632b056b424a708bfca6c3276d330362dd386e4eaf022b81ac999d5d02be05347034205605b4e92c84a6d233246a1b333706e4a2b64c104ad1a3557569b9b4ce7c04509486c8f15e8c46c98240ac58d69d7ccd44a50a86bc20a82ad3222dc782fbdc5fe191479a8c763479435b2a0f82a521b2b814b ?_)))) (b 136 (c 7 0x1e8acbf16f1db4920d5842e24d285a45a4ada58961bb68b461495d16c6e368b70e0761571420f284dd6d8721c176e94ea8af7e05a4c5988622924804c91b42c36cf8fffdf872a102c6adab62dafe94bf15c2cb3639a85625e3b4b0c682d8d8d48f57613f ?_) (b 146 (c 5 0xb82eba4b10417752899845a4a0856ae10516ab5b4b2d03e314181 ?_) (b 96 (c 7 0x2b866235d01e5a810d63d2c095088147d090612b6498576947c6883933f1b0971e1ec2234b44619df85b6a9685aba2da58ce3e2c11a34490b4b0d4827e5d630622d858810f048093f1b1b9b7ffa831754f86c090f83eba16ab8755b4b24ff0241b218fd5c50cf9d41f1b5d1850240ada59b7fb494216a04c41b3f0717 ?_) (c 7 0x6f5b930d8866f8593b0815df8331f72afe3434df85b09781619a891a46c796c5809691a80fffb483cb68634df81e6a165f8e46a2d88c6617163f5d0038861bff6f27311fee8a909078ea4ed20520b3330ae83f039395e07932d5b17 ?_)))))
    all_goals decide +kernel
  have part37 : ClosedState 218 (0x2000000000000000020000001000200000000000000000000000000,0x82aa0002fff080000000000000000000000000) := by
    refine (b 157 (c 7 0x192b6556105ab60b56cc411ad986cc038d16cc2210c3fb1a5f80cc44b0dc85a43c2a8aacf0e2a85a5118d84854b5b12d9dbd0c7701961fe6e6308c6e2856c1e5b7e08c0c6f4308b485a08c28b2a8c9ff5b16c2caa8217a2caa47915842dafe2cc4bf2aa0879f8d561458b68b0b26c3117459f86e37a182d5b0b41071dc0c6067c9f8710a782e31956045a828bc1 ?_) (b 175 (c 7 0x2c0e8d1f9bc2a9f914c45b178ac5f5103656b5232ecc10b2881bbb013312b024099878010195ad421dd4aee636864371b5b16d45146380944ea252d82c462da299b790217dd4ae8a6f06c1e522331130f557804e6461f969491403ca4b4466083cfa8a13318b ?_) (b 163 (b 131 (c 7 0x1025f06b0ec20cd4c8a22805ac2fa29a825010440da4a43c0d83df4de285f4da6fc5ff15c8a15e0cdac236b7c38ee6fc10a12eff6b0c245114073c6c2b36ad861008ddd86619929aa8a1e52161186e032eff2048b9e3ade81b4d946b4226d6108a0230875592fa2b48c7186b73d7a162b58400a3406128545c92926cad8126c528a0442ceaa22c8440c9b616f15 ?_) (b 125 (c 6 0x3044616118a43c994308c8a14cbe45cfff1142c3c3f20a1df83701a0932452088c2c0f43c826e23cdc065a233fd5 ?_) (c 7 0xae13852b615079b811149681ebb4a4508fdd0d56d74225531c1e344516c0b692ae08b8de4093e352d036c0985bd0c1eab1e0ab1e5a0119e432d00979b9aa30b7c22350b1b954210f690aa6e4f06ed12b9690853432a8aa6ede0682087aa2e1a8dc06378de86aa8206e42614122878aa4509caa4517018a85517c13f ?_))) (b 97 (b 131 (b 95 (c 7 0x5a8025125b08fae10ac089f610bc56511ac0e382f4ac0896bd6171cd8b32fe352ac24a9a6047c688af0c6a0bd9a3456df80da468acd846baffe6380cc2166605b047e1fca834ff63b08172a33af38da4592f92cd51435115a4692288a3735d7ff0d30245d591 ?_) (b 87 (c 7 0x7d3613ff2ccc24d8ac23530048ad2b302386c9950adf73ffc1f4bbfc814b2a7247dcfcfff2a7547fff8c49846fc2f024db263788b08d28d1859bfebfd519ec216fd1b87069610ac8f5408c27dc6e8506cbd85bf0bbb15a5695289f3aa3391 ?_) (c 7 0x359f59ffe629f6e46c4aa295cd7d640ad8365b870450a479e9a42b43abdd86708f396c0ba58d81c7d6492c4b6b609c2071c37236c1e7096dab7e203392562fa8ad42d9a8ae04bd3306cb6c30e144121b810acae2995c96c25a91c78f554caad66c04e79c217bd33bbbf0b ?_))) (c 5 0x2219c581588c2b17bf0bc11842ec11843e34430580645150371640a440c8a1ec13f ?_)) (b 133 (b 95 (c 7 0xdc21ece9c8b1511efa1f0a66e2a5bb0ebf064a0d61db44c25368fa15870556c2c8609b9ce3150dd06e70dcaa2be23a8aa870e2190c688a459d53c6e23cdc9f4f154a95b5fe313d060d44cbddd37528273752a0d6c3727aa9161c130f42e6e6e96e0eec07d1ebeaa45213f ?_) (b 87 (c 6 0xfffb496d1a5d9bcfd45aecdf5a6d186da56b54114fb4a373ffc573685c38997e0440f1eb522d4c239bc30aa227569002b547df8aaeb2a0dc045b34dcfe92a45428dc2cfc8543 ?_) (c 7 0xb786236958c3185ad34a06d167e8d070434a551b9bc37aa8de1c3e9dc85761bc383adea84c198af1e63a522cdcfd2d85b0dddb9f17fc78aed36d6368de18456d1b4af070e262f86e1997c434e8143ab8be4fa10538dab974dc8a5a0e1b9169b139bc451b1323cc74aad6fc2261b43fd6b360e7e1605d6cd255154551bb496e1c2add9cc4b2e8baaa1758e1487375b6f43 ?_))) (c 5 0x6e8d222cdcb5040b446c8ff2eaa8dd8111b9a181f918ddf5aa95136f ?_))))))
    all_goals decide +kernel
  have part38 : ClosedState 218 (0x2000000000000000208000001000200000000000000000000000000,0x22aa0002fff000000000000000000000000000) := by
    refine (b 107 (c 5 0x2e8921f6d1a49296510021f770962f7714a0968de37908aa6f1345 ?_) (b 125 (c 7 0x6e0eaecd36aad8875f2785f65588e8781d47aa98d4a42c201c8c63018f988658c755a71e5107c025a3311a4869a78dc5a77118025d96c1e963aca12c02c2371190997668e03ca141a149ed6124be023aca19786d36b335623bfa00c04133907024632380d4c5f1f0b4a20301210d ?_) (b 101 (c 7 0x261db10764556244ca875b81d7c5f811b8740ef892a2ea1c8a09851c470bc1d4b615b11c62810c5146123dba1c414f166070c405f50e6e0889113011152c743c5187c30ff08a58bd7c2f12acd1a0e1d21 ?_) (b 95 (c 7 0x3761002613741228495f9a4dcbc16915040cba0b4863a5690d1c1eb1e5a858d4506d0a5fc6a3c4903414b15cbe0aca64b612ce545f23cda5f9117ecc0e14d852f2ebc572f9792a5d2990447298384530c995c415f0108a8e1d4b8513 ?_) (b 155 (c 6 0x2a4740ec2415b0111d2b882b61b61210b6be18d84821218cee8a2da10512a39130057c462fc72ca61110d ?_) (b 83 (c 6 0x752c142fd94cbff0383acb2a3947046a6691bd5d0c37bb8de08afb8165956305130ae6f11ce50c328eca822572141 ?_) (c 7 0xac62f5f0dc8b4a12e5596539aadd6f01491459563053629177052b65e1254afc65951148122db94e012c4b6be0761162025f6f630e57e58814b6c202bf522deee086beb65f420e8c677471843a8647902be6d1c8696618d940e1a436f11196c229c04220d2de02f31c8396c34860dee41ab72defcc2258456cbf1c972c20e8e1846ea64aae57c4b451d85 ?_)))))))
    all_goals decide +kernel
  have part39 : ClosedState 218 (0x2000000000000000a00000001000200000000000000000000000000,0x2aaa0002fff000000000000000000000000000) := by
    refine (b 103 (c 7 0xe2c828f04cba624595c4215d8e02c65f9addca129804c5148b208290122d14ea5daf3b999be011b4569622e84a1570e43d04b457b28af010f0485116cb57d5c1691456be3e8095e77598b0d2bc13510095f03aeb188acb31908a2337701e0b5f0388a694b2d61 ?_) (b 127 (b 159 (c 5 0x56cb61971fe0ce557f86262c866515f2f05a56410b404441d115940122b3e08566d8b ?_) (b 94 (c 6 0x52a0c4b22232d09857210e4628ffb0745722074e457be1591a884122a9b7ccc0bec3fd942f0bc03fc2185e01fe1e1db939458ca2897a2d3c870dd442f4596826993322d1445216701 ?_) (c 7 0xdb82528de4c330914226676083a4f0f118ce1b879823b4e048db067714f0a3b1602159265a2b9980c498e80888031105f71fe22cf8090806df298cc3a8cca2129350918ae158f44c279de446206370159 ?_))) (c 7 0x15646451d114069113c5e3a0e2e9825a1c84b0b07df817b3b252a5a33ab2903c52478025a2321314103c005cdd65b2310e628a3a0751596431b56c6a8c5143ca44c0e9cd0c19a1ad83a1b14858434385852428221c8714b9e985242718a45a160e088dbfa210dc16c28bd7f8c2c57c0e622f0a2835f21871749686228dc6513290f61 ?_)))
    all_goals decide +kernel
  have part40 : ClosedState 218 (0x2000000000000000200000001000a00000000000000000000000000,0x82aaa0002fff000000000000000000000000000) := by
    refine (b 136 (c 7 0x1b47d320241c475900ab83b90c188c119644306022954306090703d6707849b42c8690614ae16063b874144256441212e45246062c8041a8b572b1064611c8d05741580cde12149ee5577378ee6f5762806570f5460c1d074061564011660cde1d6513c524737838988310a084c10a084cdeee15c8e26521d4b ?_) (b 142 (c 7 0x8e730ad05dc02e94c64a23e594619033b93c344712c5e82529190a5907868ee0d4f211dc058184ac61ade18846ee09456fa128bda4013d0d1d064a542d1885fb128bcaefa27f08a31152c984a7a19e94853a92d8c75474129 ?_) (b 127 (c 7 0x443d2ba15640e1b55c2935486de7a3799c32d20e93cce33b7c99424f01706292784be808ee6d4288dd45704652bf8f439bcc5ff0950d24418791f3411b16854a00bb826a34c8fb2826034291c1c65a3a2c1f2b0b10ab6019d87425992151 ?_) (c 6 0x104923b93e9c0b219168f46189241347090e57e3123cc8188e048580916248928e96248f456529547db40b2dccae8624951 ?_))))
    all_goals decide +kernel
  have part41 : ClosedState 218 (0x2000000000000000200000081000200000000000000000000000000,0x82aaa0002fff800000000000000000000000000) := by
    refine (b 77 (c 7 0x1f7225332c2c0b29a285b1448b0e16b223012a2508240c72470704abe47d08be2f57864242fe5824321b97c9942a72c994fb3183c28080251004a34201926070185004070300684298385a510b0240912afa4c0614bc411788a1841690385f65038985e861e01f222604c8b22b724b588e098085885620983c8501078b ?_) (b 125 (c 7 0xa761fea233168530fc79142614d1723fc3c11844b5b41f6444d1e658e8c65a188f45a8a28914cce48f074b47a562fa545f5318cac5703e23310ee58acb4530599a381e130e81c0c0cb2cee2628426455f115b47413114130f498e9d843658ac4c508ec7c2956c60fa45560b030436b0789b8c432d1965a031d4701 ?_) (b 95 (c 7 0xc96a045f03a88d25e0c8188f289b88eae030101c690397cbc224a238cca2294b4a25e005a40e060188103012595144a632942930c431febea7fb29ef4fb228ccbe2c97e3c7231c901164451965dff92fb5f1f0ca195119432060e95f0602221d9f552650713 ?_) (b 104 (c 5 0x3e83e8e4887ce544190491cda062e432bf328ae5f3eb7b59267d8732c4a931d01 ?_) (b 86 (c 7 0x23d0d44c645488de37b2a9cb153a4cbe3a023091423dca554c1d0e4ecb16517c12de023b4e6a41c1b9ddac3a5b5905319f3ac5521d5f114613780bcc8e0e23ad8ca190091ce12b590b ?_) (c 7 0xe5f02b2180944f4be45c5ff00c0b2ca8ad811be808de515f2500c1d90f9b9205ede956b43d8808c919579625e3e5c986445f0a56458bb8c45ede163eabc1c240b15eb937af86404b21ba941c1957848b62a4f47262177fd781f2b8080d8e845f1b8063e332f93 ?_))))))
    all_goals decide +kernel
  have part42 : ClosedState 218 (0x2000000000000000280000001000200000000000000000000000000,0x82aaa0082fff800000000000000000000000000) := by
    refine (b 167 (b 125 (c 6 0x74210507cdc0eb69248c08d74960a015ac3c11046ba4b911d2d122be23330876d61118b42d1d01 ?_) (c 7 0x12ea061c99d2cba15c0f95c055f650f2a85f0f1187485741dff194421e96c250809770c9e95487570323fff9a03ffcb7267d92f848550af8961b80ab955942d87654aa074043e6e0e9948c5b03b52b96561fd15c57b9339ea779521c3aab22196be53613383aaa07ff8a43bfecd2d8740a33665080aae0a779fe4b95290713 ?_)) (b 179 (b 125 (c 6 0xdc450f2b4ad911d0af96630eaba033105174ad11ff83de20292ff98f18130d9ac159c6f9ac14051d49 ?_) (c 7 0x2bc38af862914d2574ad1480a92961b492ba572b0f063875f185dcc94a82829c3af8744b230f50a5f3719c320aea198198733af814ae0c51407435a3088761075552b8639f181d554997c644f0c97e0aceda63ae4b9061b93111ffc932efcc73a80a3eb3ae40b45c39516c3a05192913 ?_)) (b 125 (c 7 0xc866ee062360a1d09d87f956562d5751eb0ff08dca6b2b0b54233ce0c57cee2f8a65701018aebada2c3fcc445116c3fdeb2225d5ba829d6b1d14ad611ea62ab48bad0c380f913286b87ffc97fd9413910532c2c41216701400969dd04f51872ffccbff951d49 ?_) (b 101 (c 6 0x1c3ad87f8acae52aea08ba4f3b8923b2a4387443ba83b7e43dbb281d6d2b85f451bbac88aea10713 ?_) (b 131 (b 132 (c 5 0x5f1b82b25407428a461115c065d5308c112857ef3fc450bacebe13224b ?_) (b 102 (c 6 0x54867c6292c3fc2b65b0800b2a4417537e14ff97c670ce3438a55c0c9fa53872a15b02e54b1181ebe2f8fff88a932fab4afface2f8be8a330d3fcbe308dc1b299301c7 ?_) (c 7 0x14a0a15e0ace1158e1d7c28b3a1c06ee033c30ba91dd977e15ac3ff2403c298cb777950ac455304496075a4a89545910f9964797c8a7182ca80862a78e522f9841882863b1a290202be01bbab961fe29ac3fd7ca203ada1 ?_))) (c 2 0x2e4ca67 ?_))))))
    all_goals decide +kernel
  have part43 : ClosedState 218 (0x2000000000000000200000001000200000000000000000000000000,0x8aaaa0082fff800000000000000000000000000) := by
    refine (b 159 (b 125 (c 6 0x462841e190de189f0e43610be373ba28cd040316faa07ada284c1c71a186228516df54491b4570e2880c8c66615b05 ?_) (b 167 (c 6 0x5d174ae362f906a60cd7ff42950b48ee515700251198a3f6be57911300185176444c2f370bc6e5a0bcb4671e034100a674149 ?_) (b 131 (b 163 (c 6 0xe9bee552da00eb470c088c96842cc75b412b084a29ffbf0cd0e19721b5d96c5080914661e520cd5aa52957 ?_) (b 169 (c 5 0x18446331b7f419e3ab4334997c464bf637985a41b4ad2b0a77451dd966157 ?_) (c 7 0x1e0932c1e09ad3ecbe54a99282fad26c9684cb17cfa4a65d6c19265f2e84a6661a2b68a2ae03d97523e84412a1af2b8ae5f0e3840fe2bb0bc330ec5ff01c677386c64610cab6e3fc51067ebd55721daa4aee08c67768701cae095480e33671fff082a6ed69c3291430e12e18a608a841e7a93291dbf ?_))) (c 4 0xa338962f4941114ab1b95 ?_)))) (b 103 (b 163 (c 6 0x122228cc1c24ae80c4501968cc7ca106db48e2c8114d145687e8412218a40c0345230beeaa114ac87d2f8fa4645a10794e5f570113 ?_) (c 7 0x47a19ab571617c0200d0d2cb45d618b4ab03210f04a93459032a19b3808570111a28ae19878ba2f8ae02662bc088ebf2c22b3ffc2ba596db3020092d08ae018cc942451199028a36ee1469941c08a6845f2b914240388d17220628412c2ba0da02122b9b64c0666c633ffc522508c0303425095c6726258ae25010f1913 ?_)) (b 131 (b 95 (c 6 0xcafbce875f27b08b8ff4ac89c69501288961f28893c71280b08415f00604c26612c0371fe0098a294814b2bad84598892c0302451d ?_) (b 167 (c 7 0xe7fd2a850aa836ae025101c0853633b918a14195eed0e37a08b223027febbe76f15d070e36047fd0eae5d28adb083ffe0ce5ea90c8f8ca231bf2c39c242af95c03944970223e31ad86ec51174a2c2b65200acd6265106c265aa4ee47222e4e395531e948e8022db0819945ac363297dccb6de0097c76041b185cc615b2331 ?_) (c 6 0x963a0ef3f1822d08e88a6f1b8733840d0b09b44b3240f7e2e4ed84a4ce1d9886f315f85db161875bd3 ?_))) (c 7 0xb38b0c52a8b244d28b21d50460208d240c4bbb097540194ae68a338b075762b80406368b95ab124c21eebe8a488c604c24259b17fc8f2ae552401c31d00cab95290f08c3a894b4dc14ab85e8b010bcccbac62a91645c88383a962306f0ec087cbc96022b99c78074930b483a378dc4692310343 ?_))))
    all_goals decide +kernel
  have part44 : ClosedState 218 (0x2000000000000002008000001000200000000000000000000000000,0x222aa0002fff000000000000000000000000000) := by
    refine (b 107 (c 5 0xfa3e8ba424613c5e3a048bc845c22be83b2d12d14849b6f41 ?_) (b 101 (c 7 0x381844ea1748a759527176942e8692a750f9bc582a21038420763239169129ba97a22008025e13ab847d40707d2b082d0092253570452d8425c585903868184c78ee312d83e11314ae0242088975a011d184621e04ff94e18909d8a80d659088b6185168ba0331075107d66650b63a1a12d95228e069163a2c3fcbd8766910f41 ?_) (b 155 (c 7 0x1580461270d6c27649a142222a6c224281849088b01088a64b5b116024b22c4484740e10a1a0645308dc54111940c11258bd843c032288c453481e940927c78b8ba610526c964d9177e45370968bb8ff16c784b618bc5a1e850341 ?_) (b 179 (c 7 0x74df2a13d97c475050bd842b308bc5c95739942e108ac962f6132cca178b984143c37318c3aabf03c2a8e279f465c7b087d0d2385cdc51331d8b0452aff0318614032f00677868b41 ?_) (c 7 0x142fb70bd849607405212fc2c0d0417827db9bd7425020640888baea08b082f7d029840903e065e1141084757d1d415743e549b3b87c31231690406d2895010b857613ba98ec780d1d0a54b29b082466ee16a788d8c013a8420b61118c2ee4116a38c23e984348200c3e1a4136ff02ca61fad1d6bc07918823e760cc8e2e3a14c069e30a896e3b0907378b ?_)))))
    all_goals decide +kernel
  have part45 : ClosedState 218 (0x2000000000000002080000001000200000000000000000000000000,0x22aaa0002fff000000000000000000000000000) := by
    refine (b 107 (c 6 0x830e93c69d988cb30701c2d444da3d44660213c0c662b0460612194513cb50b4cc56fb1622843032315476077708ab20b51645778521086068b4f41 ?_) (b 101 (c 6 0x15c5633b31f4cb734ac6869ac4690fac66ffbb98c5aca01a2c97fa2551a9722820971e82104cc94572092d4474d546832078effd985d258ea1c5d8d21610ba123310d045d6107 ?_) (b 125 (c 7 0x1b8561a1998c2eff19914fa5a0a61184723b9264291058d004a62128cc295332553c5b07825cbff1700fcbff172e92e4414742b02b33d6e5b54c7f231e98c2066c60ad617660293c6e22805dcad6bff90cad4b2864477012d41 ?_) (c 6 0x824b2e85d111224b08e180a22ab96a08962e6f92cba2292cbab6c31a4690cce21574ae1088b96857d17464348d218161703ab822a901f451a434b610f ?_))))
    all_goals decide +kernel
  have part46 : ClosedState 218 (0x2000000000000002000000001000200000000000000000000000000,0x2aaaa0002fff000000000000000000000000000) := by
    refine (b 155 (b 129 (c 5 0x4960062c968a6106f0a2f8dc24993a80d3c5e455d1748a1b8348a5d0333 ?_) (b 133 (c 6 0x35597168a25132ae2f3320c820f15c820f1f1a472962a8890a110e55c960e5a01e44a61c9450c2a8781cd222455d ?_) (b 127 (b 140 (c 6 0x55012bc092160895587f99cdc955687d5e7f8f4ad5ab0ff314f010f818d23b724c52a8615981fe2adc7f8f83ea6ea3e8bc660911 ?_) (c 7 0x8c550ee43fe670138421671115449c280a7819b201b05f6642b4675501030f8f48b253707d86014ad2a0227998ad3484989fed1428b0ff60a798bd4046d1f0301206254ae068b0129df8c14595c066d142a82781443be1283368f8440c033d09e06453375 ?_)) (c 6 0x6ebe772d01908022316aee1d45c11cc2f9dd15041bb9c384f731d07096579ea28d6df6a8dab61d47d226e48cc80e3a5a0d76e8a4ccf87404579dd14062d3305 ?_)))) (b 107 (b 129 (c 5 0xb48c0343835dc0d211dd142e83694b770a7d145d45c2a7866198bc2c628b1d ?_) (c 7 0x1a654018bda43a161dc0e3c17c782d4c770250c224a428047650845bc9b210e8760115bb867df188020b854f3d4760708cf4550e8087e3c0084676064d92842232b9951143062be29b40f3384809071396614038586d104170a068b010f89e66a604a151657cb0021f0311a2cad1400c2400c787d456a3699c1822313e865bc0b008e816010ac250a514f5d ?_)) (b 123 (c 7 0x408091411a89148122808a24b2a009143267d114c96c21706e6f0e8180e808f5444656289288f69aac6206119585e4ba20881c04de914a202074ea0651259509496c2aa0880b0381816071e87e3d44252b83c2f6715c4a0f33c08095217b38b896c2861be6e062b12aac624303a8503294aca68a019986325298676612988b61631804a23343618b ?_) (b 159 (c 7 0x3a2ba89140e81c0c22ba2e8ba0e056106158bc56c332897474342f0b98416cc5f8b8785e00c02d2088e93843adab92c00c787800ab9386816ad878b8281d0c12ff88437d3ff1150a37d51a672b60e004720e18e9ff96cb32ccc6fc34b3178b ?_) (b 127 (b 167 (c 7 0x15ba83aa204f0e0751310b7078b808070081a3d455c029d804004dc64061e07cdd4a751a40c241f009223a07552d462ffe4808bf37587f87a0663272d42bd301f255405048b98ae80ea8818a2030fae8ba51331743a0222439926221c05a425288e83e110e4d2021e32442d2ce5e1980219b1fc86163398b ?_) (b 125 (c 7 0x1280a7303070c6664892fc802309d80a392fc30e7ffb9754e53bf987161fe00c7b09cc0a0e038f4052889ff2319c808be663b6606317efa16cc0c1d599987d02a551406ac2b68acc070300cc6661180c567a759cc0ff13581fad31b28ad03210061e0ff22f3fc0d61fe018cd4cd7ffdf0f46767a631acc47918ac02a2a3f2cf44a333931 ?_) (b 95 (c 6 0xaad2111748a7a299be5e2aae8440466046cd2a17b7c22023328928320f88d89fedf1282811eeb48023a07951f43295552fd62028e81f44d309f245d09c0ed32a550040ec9d13103 ?_) (b 101 (c 7 0x1b45e4501c314f063a276a20601c46062b8bd4ccc30c3a07514aaacd225514a2620617aac28b25f20657315301004010ae664f2a8f024ea4637c0c3e3d0f4747c8195cc544ac2540c22026119806394cb4c37315125003088087cead5690139b93fc4699503002be6f11315d ?_) (c 6 0x10e28ad9627607570ea12115d10faa69184a2b621d94ecbc2f1e822662c3fcbc22021784494019798422ba3a0387a97ad9882e928cc774c11ae8ae1133228428c40c22ba45016995 ?_))))) (c 4 0x8a11526a12d0b65a22ae8f8942d338b ?_))))))
    all_goals decide +kernel
  have part47 : ClosedState 218 (0x2000000000000000008000021000200000000000000000000000000,0x2222aa0002fff000000000000000000000000000) := by
    refine (b 151 (c 7 0x6e1f655f0b92c4f3091812612107261650b8477e034743f2a0483ec2422592ac2179ffe3cd1e963307c06092307c341185f5c03af3712c3e5bea17c6e0d0f8be46075dd2d945d259049e0887c874b11b0908c2d1199a233f5b33b053215982d8465b0a58b465b08342616909cd689f1b63cbf57884ee855f6112d04662d01 ?_) (b 127 (b 73 (c 6 0x1f075942300c7c841db3062ab7ed888567a2098275e2987eb42d0184f47cc5b688591e2104ebc233b05b1f5a7226e14060e6c3fc06aa186145b1e6301 ?_) (c 7 0x10a1dc4cc631d28630105c283eaa370dcc65fde42ae43b9b8ee638318d5e776d42b08bef4871b75c850e474aa02138846117f882b735e5c827615ca98531cb0ae4043e77461b43e261745b61febf370dc5ac6288a372069e65a14ee4d9b97eaa032bc01853b8863c24030be5771fe2aa3c06631f0acaaa529495558f3189e06a61456c51bf0b31 ?_)) (b 163 (c 6 0xd521b0e3cbf074950d9bc798c09032309e4223170a28f0f6fcdcc601918580eb0ff4788c951583761fe5a16aa98c063e1382c7516812471e6333 ?_) (b 142 (c 6 0x5110ddc6e23d2c025106c8c7d37ab0ee3e010ac6a8e80c783e4f631bb082e10d28dc4ad5b183e230329 ?_) (b 148 (c 6 0x5f9b9541541e263727d7e586f0a2f0861513771dcae37630eea6014798c6e31918e81b094788c753ba145e6e6329 ?_) (b 124 (c 6 0x373b884a51bb1837630a56d018dc6c9e562b44c761201a8948510dcae3c510dcd8e89e0d849448f1dab ?_) (c 7 0x3ebe4fbb83e9b4f13cf316c0ebe9f770b2be533853eee4fe387b375e798b39b5f0067e144c2f3b877b0ff5318f61fe03df859b83a1b8aa0e008e966952d855a643058df2ebc12af93c03af93d554a42058174250809d6163c5309c423e61afd8e4f0704e8621010534f070b63 ?_)))))))
    all_goals decide +kernel
  have part48 : ClosedState 218 (0x2000000000000200008000001000200000000000000000000000000,0x2222aa0022fff000000000000000000000000000) := by
    refine (b 107 (c 4 0x3787604810c48e2908e4655aff541 ?_) (b 155 (c 7 0x619f6cb3ba2874059782d8f17948692f2fd2c6cea05ff626694300fd78ed7c4cd2221dc44ea34a1abb083e2f2e85e522b8bc1e553a8a6fc04da584aa221a24414c2088686e42028a44500edcc242024ae8a374780a0655aff5014520dad41 ?_) (b 167 (c 6 0x10501474463ba385e5687d3663c995a1f0766d7c0889ddc5e63c2a984e2a2642897967710a382d271088e96d2c204d95fa270462637238d1bf3091ebfd40323d6a086f4155 ?_) (b 179 (c 7 0x2f17e0e038eafa3aca86a449517efa950b0a8e81d95ab1dc2288efd560611ba82898e74281429951f40aca1a4295c051b9792d843c2f4a92c4b17878d8114a86aa8612707954452587c458f2a80ebc0184cbc1b77ad41 ?_) (b 123 (c 6 0x8a6111497a2c5ff0f04f560f1303c6c1325aa816b11388f0a2f08e372a4780c3c476884c1eaa11c6c4702c8e3a32828986e8f019143c4755aff50464b0f0983e4b95ad ?_) (b 101 (c 5 0x128884a622e9d65408a54342a049dd1c1d1b13 ?_) (b 127 (c 5 0x850968465750245e22128ac04c2b0cd89b3a8995c651112a6ea52f0f ?_) (c 7 0x1f607258bc0f09c3e0b0552c6e544d80491059294d840284ca902560d9141b01c092a0dc6c16c20d9841f05ca848aebf2c30928ac03245bcc23e37d58031f0d8ac54914701ba94a89d84298db785bb8b709057364dcf8be22c2409361161158e8610b6f850140b03c44bcff67af46c0b9b612f13 ?_))))))))
    all_goals decide +kernel
  have part49 : ClosedState 218 (0x2000000000000000008000001000200000000000000000000000000,0x202222aa0022fff000000000000000000000000000) := by
    refine (b 133 (b 128 (b 156 (c 6 0x110be229b028982e2726c221a215520411132aad85b5f0882eaa860a82c13051b13d8e4b8d ?_) (b 171 (c 6 0x294bf14e6d222605c0e21a51bc6966051085d0c488981443a5108d90e5f0284409e5a34592dba8467c5b108d84f139b27 ?_) (c 7 0xa6c359a47d4204ac3e2275952950c530442c56408271401a32bc813b14eb4150115c28aa110f42db4cb14c3e22291566c589ceca7636d7804bf2b435f1301e8d2900a098aa3415552ddf8a67c01c7c8d0bbf3a8d8a6652a9de290ed6d7c55174337 ?_))) (b 155 (b 104 (c 5 0xdbfc5503cda260e9550a975e218744b15109d81c15ab8b4154b69 ?_) (c 7 0x48ac3d6300e0b09cb1640f0a2d9d4b304a166c6d05cad0d5c3b89a950a438844f1d650ee1285294b0c61285368164302ab8bd1595c14bf016a56c528ec150e2b8ea1a586e6d2895c5b22a147d3b4b1515c846c05c29525681e142fa290ab82fdc7fc28be91cb4b00e16910531e965a1e10d645f2103836264b55 ?_)) (b 134 (b 167 (c 7 0x5084414d084413de08bbb2c0effb1cb2222dec8b6cb5e19562b6488ac295e3babfdcb63bd28ec47098842b0a0b564a693348e8d95e2dbbb2caf0889e363a2c8ef8a278d9d82a1347c28ee21a5270beae53528ad85470f ?_) (c 7 0xe87131551c423bb2d52a12a80b1313ca8ac5405a3ca163131dd556c23af88e3a1e154acc6f3077050789c88a681056b44a2472d8e5423c755cd202a28253e915dd96851332ecc1e0eaadf85a23378566377111b02a8e63228a154b19dc1e94eecb615af076b6588ac2898ca5fd985347d10f29 ?_)) (b 131 (b 86 (c 6 0xdc414d90d7c0a6ca1e0758854a4b11b2066ce75d8550c0407cd976532fa1c89362da193803cf84a377e56b2ca7362c97d0c2c1572e6c6f8f06c5353838ed44073d11 ?_) (b 156 (c 6 0xa602c24a4038495c0b118f57c4784e5cd8ca230aada2a84938a6ae238145b2acf942ca295f430125f2b8f8d20b3d11 ?_) (c 7 0x408521121af8ca91058364eda058f5462902e7ca31b002daa327d7d0c0ed5c127aa3055b29f5f9b07ca62997c2c25368095bb942058b39609024ef42522b9b42a849b72c13959b5dc6c09408acae2b8addc0faf8af462bcb9b046272b2f8ae1195e1855138097c17968620436ff6ca8f2e3c05c092a533b8faf82505e5b68a60b02d02eecb3d11af ?_))) (b 167 (c 7 0x6e418c63c47aaeb827284da371e5394c2e1b37428a63683e578dfe0b784eb9ffeaa30c5c42cfff59a3d7805128b82ca6318fd68a6176908ebb0785434d8c9c14423e4da995a372c3fc7c8710874aa1b63913b ?_) (c 7 0x2e54951232b1e370f0622e07c881c771f5502e42470286e1e4a858d88e691aaaa61d98b806af9dd554a371f2cc2caccb014be4e0e8143c332f8772b27078888f428add47702de7f8d88a3491f86915508abe830f9b53 ?_)))))) (b 197 (c 6 0x5984c8a0a09c15827d026ad0b1b1d0688a4305e6650a28980b13218db781d4101b7fa61b55 ?_) (c 7 0x236f0676ecb0de145e231304c87dd6a87b04651dd962f130840a1b356e43d83a203c146210846811d1b215836f52208c42d83d956e3a210682fb304d9469b72182938b61885448a086c3c741b211a23a4f22806137700cdd1c0b504120634a944ad546ae86aa836c154adc250d837660344b7faaaa73acdaa1b6f01405016dea4410285e3bfede5513cdff ?_)))
    all_goals decide +kernel
  have part50 : ClosedState 218 (0x2000000000000000080002001000200000000000000000000000000,0x222aaa0002fff000000000000000000000000000) := by
    refine (b 140 (b 99 (c 5 0xa47d7c96571551a1b2108fdf8d12c6d8c1b1b93c3ffe5f15d96669f85 ?_) (b 79 (c 6 0x438495c5b410a8143a17f7451afa7c74f9618a45729a1b59530e1e428c6855b12a39310f8d0226d1d468ead5c30750c0f8707455548f438af3e051b ?_) (b 159 (c 6 0x190798c5844370780a13079b7ffa93e42c584a1e02690121a14a2c1eda159295ebc111a5b4ae251b ?_) (c 7 0x3b06b0d0d90cdbfc6436ff034ecc4630445f08fa9b7f83607aa4c4c6853b0dbfc853b4b6507a321426dfebe75f5186655498a14ecd366086c35f0748296368411307949e807f8c4d7d8c5f5701ebe577565af2a4531c904640d89988d6051ac3b1617f74d61e1b6522c1e1b1a50ca61441e1bc331b301 ?_)))) (b 134 (c 7 0x5bbb93cad1d053420f1dc0763108d828aea515c53423186442db0e32eb456ab9b66c65d6b0ca57c0503c6359b2e841b02d4d962b5a0b82e523b816848b2a83d7c94088a44c051b2a8be1eda3ee2c13108a86c1b930b83d0c0408d084a5f83438579303d7d0cad218a88f63c282632772951 ?_) (b 144 (c 7 0x5995a4b420484a092f9640f4202c3d761503c29484a04a3eb4a76d1b0a61aad9b23c8f990f9265503d7c958e49954255f6d1112615d129954a1428d6410d8164d9461af8326593b3430f4259902c3e4356807d1bec7c957c56a1966bff90750e128d9c996250b6d8b ?_) (b 148 (c 6 0x94aa09299960491c581b772fab8362f848b357c3318581e551701290ecc74beae7a9a40e17cb04d968b22f37fddc2b6311 ?_) (c 7 0x2b8b0ff1f058980e57e2c7c56a157cb20290aba654c05a9850b28ae85215f05c5823650593e0e27962ceb4214134936368dbf316460855c263e17ca45349a162c34ac8846c570f0b0b9584a431dc2b77864eebe0c8881c7cc739a6463c2839975a16166349b4fa3c5fb3110eebe2c878ee951b0b5751 ?_)))))
    all_goals decide +kernel
  have part51 : ClosedState 218 (0x2000000000000000080000001000200000000000000000000000000,0x222aaa2002fff000000000000000000000000000) := by
    refine (b 125 (b 103 (b 144 (c 5 0x41ad064c78e4f8863a9511504b42d230c6122d33 ?_) (b 142 (c 6 0x74ea1ac3a65fe570ae862195c983c7da440c2b9b7fe58ac6c5c452ea9cad29c3d26be4620932576b46932371b1f1f62bad03ae6ad634b ?_) (c 7 0x1cd5e56598c46aa9acc19b0ff06ddc2b25e58622590863671b7e7d8c5962b0ac6f44cb39ad0a1b0ffd50f4c4c628496539612a62639332cc612578e0c57c1f210eebe16ae1ea178e3a8dbfc0b993711805b691d7ae8777506eb24bad12818ad293a95c232c818be235d33 ?_))) (b 148 (c 6 0x291d079d41a4297d061951888772d0b48c0b59032b4573115a0f091700f092bab4c4ee06e5afa282d69904488e904e491b55f03444252ba6423c10b5d05a410caf9dc990901 ?_) (b 123 (c 6 0x3cd3e35b94b25a11164730f8042e9f0063cb5dc018b564dc169b8ab4500bb908ee374f004ee0ef0e294b00a28dc7404ea82b2bc9825426214c29dc14a18acb40fa2ae8ee2d015f ?_) (b 163 (c 7 0x3b10a1c357c530f0435f08c780f5f4507cdc46ba438261d5f0154357f24dbfc10c788c8b5e995d3043a0f0b968c9e69f08d745a360570e0df34f81a4c87af843869a60b0f5f07d6443235d07cbe172d4f072b2027cd1e460b03 ?_) (c 7 0xcb2d17d74170f8195a4c8dd74ad2d08cee0656148be0347868be463702cee6318d82235d1dc0cacab2f8beba3b81da848ba2d23c14a2976d42463246b41656818eaba05eb4b4ac6c231b834be2e80c750184da9a29f558870942ba834be059d4c6ba032b0dc2bb52d4f ?_))))) (b 129 (b 155 (c 5 0x3438a514074044c0ee19dc0d540fba804ae20819c98e2b4b ?_) (c 7 0x1b02ab998ac4501454054242285b915d0a11a9114e6dc3102ff8231bd7a16e41da90da8a72ca148e59cad587f94d9614ac3fca62501258ea250140937ad03191308a410325806561dd1425258e88a3787131d43a4b068b40d1880eaaa8323389619818c898074670d96064b55b30565a751040a2b030526e1b818982b2d4b43 ?_)) (b 155 (c 7 0x52ca440fbaaf81c96278db2ab5230ae02530fb2425071b4eb226e0f9746599722beae0955c448fc11d421290884922304c412ba9e008ae22661a182462e8941f7c1130c241307608f94c296085237220a50fe68f2fa581116aeb04454b2141 ?_) (b 167 (c 6 0x7d4446371dd4257050640fa889819510b6d466ba005455c3423168c1231441c2d1f0308c2d070cf42be055d21c3a813b83a5f2d4b41 ?_) (b 123 (c 6 0x69ce031d1cd97fe039956c91e7d11cd2212fa8af1971e48626361d69860e6181d9c4c77116547768a5554572ab44b46c0d15cb44b0966dfe5ba213c1 ?_) (c 7 0x1d4033adb86e2bbb81632cb60a882223b503e6e06c04a3024518e256d2b85803d12043b2b924c82abf226207b2cae5695c0111c89960e0600c8ca159750060e2bd52636533808d828ea50e09ce038743e544798891315ad87f802632e91f3675950472c4c9509a982649e8936ae25574642ba1d1eba010902c0f9533250d ?_))))))
    all_goals decide +kernel
  have part52 : ClosedState 218 (0x2000000000000000800000001000200000000000000000000000000,0x22aaaa0002fff000000000000000000000000000) := by
    refine (b 133 (b 142 (c 7 0x18df2cfff158e4822b828721e13a84aa15d55042b9ba95320a155745e1e3e0a83c0155caa820a9c82a1fbe0e55ca52f2e954150f1f07099369c8ac341d4c9543c445b0d8b25637c141b072f11445a11996442072b40eba0aa3c6e650d97879320707888587227f79ea4f2081c0a879c80f5f5298e9f5b1e218be0ec62291f5a34c741ba51056c76c60a1dc3a3611694b ?_) (b 148 (c 7 0x6d13458fb34afab82b368f44c6d04d2875bf1a41527050384cdc6d0a8da87325e158f40dc9ff0ac128a37f2411f503df8aed22b8ae0da7088971bfc3d0382a0a0d2f771d47a13035a6c70beae0bc148bd3373928c78860d0da518fd30baa8075709b1c170d4501c5e1369cb0da1b5706cac070bc28860d550460a070901c2e5e058167a2b1163 ?_) (b 138 (c 6 0x1940f2709ec3fd7e132cfbc4795a26be4f2b4166f0a1563c840e4ecc40b8506f0a23e162dd4ae2bbb9e9669f27c4c87af989dc94752b8af1e25cb ?_) (b 140 (b 86 (c 6 0xae75ef12df41489954248abe2bcf81a1d0257c63ef4fc19069e23c5c13530395a070b37 ?_) (c 7 0x324dbfc049185eb415069d8550d2b56cad0f03caa1c9d47a1277de02243132a8f82655090aa1ada22abd78aead06d142fa7d5ee3fc45148142409fb01cdd8c0987c57a55f0aebf3e36a789129c7bec6905ab47c566e5e15c5e2b92c763c290d8521bb8ff4512c2209630af71fe635521 ?_)) (c 5 0x255a6d1b6162c1f4585ca13bd69420b84e39483e8575 ?_))))) (b 129 (c 7 0x3040132472e34503c0b07f1aaccca41839ffe1e0b9100c5701ab28c9e2786e44ac5e3a0548615424848c132e95615334511404c45ba08cc0c5753c1081848cd543315904415532e2ff83e8f3191eb0ff319884a0245390d ?_) (b 165 (b 127 (b 104 (c 4 0x990f8240200928c6664c8c6662f2d ?_) (b 142 (c 6 0x8218c04ed910fc5819be8fa37a320af882b2ae16c0aae0293e2c834207d238bfe2514237010fab878662780932161fc10021f372f ?_) (c 7 0xacea7def8a644290a644098f2323c2c132be235d12c88167502cf63d442b57c0b598b06533af82ca575142a80a6ea21447a9515c587a2b2b94a28550f6f88a52620223d4437098372f60b4954caff455d128df694c808f821afd7402459f0b28a638b0be3baca2a94c6527533 ?_))) (c 7 0x1c60e16e09480652998a51ba89d4530081c29e32857a57bf45b71445e7508c45e32d5b050292dc102ae3453a88a912d051d07c8a230034c8f88d6c2899df874146091e998811311220a1d0304aa1050e8085d018ae3e53062ae0d99562da020a9100475e30060262911d4513 ?_)) (b 127 (c 7 0x16a631e803c31f066a2a61185e112d01b68160170cf431e1afccecc0487c0c662d24c120a16a4491bff9114a216560f4122f1154c09ad1ac2772169965333bff308aadc31942b91798577f725fb9e5ff8a22f7d0bf45b70cc8a039f285263a0a01416c94513c4f51031acfa05b24544cc3559501 ?_) (b 142 (c 7 0x1041ba0b06442f00808b19580704740088c8a3a48a0be80219ca5931d9090d0469caa4704a4208ad6c2769ff9320325ad996fb32caf8faa4c8035a2be318c5b45ab16cc70c374cc898e28914c6022b1d05 ?_) (c 7 0x1662b0315a5651010b615291040e421d13cda0a00f7e31290e80bc7368282141913d007bf2931c3d2f95d8f860489d432a3bb68fa59f7126be6d9f05014740514218547460a290c45732d854a43aa284a06010533 ?_))))))
    all_goals decide +kernel
  have part53 : ClosedState 218 (0x2000000000000000000000001000200000000000000000000000000,0x2aaaaa0002fff000000000000000000000000000) := by
    refine (b 159 (b 125 (b 127 (c 7 0x1fff214139e9bdb82b315b0540e08a850a5ba7d0b067727c1930c2af80806010c4f5b42f808024a189e9c860ac848dc57977fbec87435f02b5eee560550e06368f8ccbe00fd45faf19958565321b2cc9313d4f13 ?_) (b 148 (c 6 0x8c07488dc012308c225f312906eba5686ea68a2e2170c2b773182b298996ca456ca932a617c4cac540defd1e635710e265b2943133862f2561 ?_) (c 7 0x1ebe07f1056b25f8701cbf222f98948da488a1053d0fd69962bc7170aead50a2826073700f71fe8f16c14ae6d0dc50af8dc0a8b5a7a26499d3ff9f2f8145f5d250bf32229b6dc12cc88abe6d9f171ff3e8f2fc280b0831131b8268f25496cb15a2944f44a2dd3e15a2b08084a170323 ?_))) (b 133 (b 167 (b 131 (c 7 0x2ffb7e90ef315a54a114ab7ecfd7daf89c54c71c9a461a57eff64c3947b1c152fcda985e29c364e1b7fabd655c094289d7c6317c98521b3856c4f93138a97dfe4289e6d4ccc5f498ee1914c47fc94ceff3e6143266a21994c178cf845b9316d7da45312ad23e33155d ?_) (c 6 0x16cc857338f18c4a2992c04a2332945a635d1b1a411ff5b18ccca206c752c168eae938668f318dc1e0cce6a5348058c9d04429994a375d0d ?_)) (b 95 (c 7 0x53921be1807d7bf12c4a30e1d7e0a3a438a56c2e8a8fa5d198d83a2b8957c443300cd8023d094011ef798896cb2e8f4675e1996614a44c5d26c37ff86004bd7d1302894a44f9e80466071595 ?_) (b 83 (c 6 0x42528ab8c6bb2a2142202330224549808566619e1b681514a6c043f5a1594d5c3b94496ae008cd4c944c0deb404ae0bd4cba662d15c33532507175be0cf7c15bf9505 ?_) (b 131 (b 160 (c 5 0x482b0a32e54a61a65d68095c850894ccc850c9dc913325 ?_) (c 7 0x3e0220c05b4ae2b9b4cc012e8b6be332517463330220204ae8ccf3252d985feb53dc24a911931155c5d0da225933174664b0b95fe5090e152d8c811049e894025b31284b6ee3e81ca9152dc2df9482b0d01a0228aed0866952ec295c2dd0a14ae4a06974a20129c5fa125113dc4a1e8045f25a12ba14a67c5d12815012e8cc4465fba85aa0aafccbf3a929f9 ?_)) (c 5 0x1a9fdf01ac699110ae0f36028a89b089448aae2855dbe115db3 ?_))))) (b 129 (c 7 0x1d2d99915740194834031d0bcba4b22acc450a7d533ab7e0bad23219da6442f2d8d2337f8bfe1681a235d39c102d304e59474295b0f38cbf0548899c1088c12b0e6d574350c6f2b4a4ba0e997223043e25bf312ad2206466390aab48833bf31ad4513 ?_) (c 6 0x8190325806ac7401132060a95c0474016f31055862521922ba3780918ba315220225113ecae8607c1c511880cd868488eab81b7e9b45 ?_)))) (b 144 (c 7 0x4a1a1518c419287c3c0fb68a8882a36082ca1e0894d622a524f9bd5a0a94cd81a1523cc62b5307d96bbfd2091e68b18970d0c11039ac06c537e0dde7f93e2226142dfb34a9e94e3c13550f1084e0895a360dac4a44c545514d862609a083e3763435d1421e04a4d79fe271505a8f0f1e8090f1f03c942fcf9381127630d2f ?_) (b 131 (c 7 0x3b872de272c81c8fc98745950b281ea6be0e7923b530f9e806a864d7cda1f4508b1486b1c8ca6458a6b41d9c8d2222922c4129ad0835a863e088723e35846b65787af928431f635d ?_) (c 7 0x2b43c4e34886322f37529544ce57f8aa275f3796823454789f4552942539b88b4b16079395574a634a2cae562f3d05e4e14cf62d8c5d2882b373193966aa2a8b4a2990f25009450455455218f85b08aab1ae91e2aa3c7cd321b1c58558f3183e5a512541 ?_))))
    all_goals decide +kernel
  exact (b 139 (b 123 part1 (b 133 (b 143 part2 (b 155 part3 part4)) (b 153 part5 (b 143 part6 (b 148 part7 (b 138 part8 (b 163 part9 part10))))))) (b 141 (b 143 part11 (b 155 part12 (b 147 part13 (b 151 part14 (b 159 part15 (b 107 part16 (b 163 part17 part18))))))) (b 143 (b 133 (b 160 part19 (b 167 part20 (b 83 part21 part22))) (b 103 part23 (b 136 part24 (b 145 part25 (b 151 part26 part27))))) (b 145 (b 149 part28 (b 155 part29 (b 107 part30 (b 83 part31 (b 77 part32 (b 131 part33 part34)))))) (b 149 (b 151 part35 (b 103 part36 part37)) (b 153 (b 147 part38 (b 155 part39 (b 107 part40 (b 127 part41 (b 151 part42 part43))))) (b 157 (b 147 part44 (b 151 part45 part46)) (b 147 (b 125 part47 (b 165 part48 part49)) (b 151 (b 133 part50 part51) (b 155 part52 part53))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block4 : ClosedState 218 (0x2000000000000000000000003000800000000000000000000000000,0xfff200000000000000000000000000) := by
  have part1 : ClosedState 218 (0x2000000000000000008000003000820000000000000000000000000,0xfff200000000000000000000000000) := by
    refine (b 149 (c 7 0x1cc27fe1b6751b2bab03e13c09c88b1a6b0500c5289d3eac0a294d9884dba9748b566f35014052b1cd442b28a78e6071b294d605352116a410175ce4de312ad7f1a86093a72ca889426696f0ded735d397e49272cd59ae49214d ?_) (b 79 (c 6 0x9e1a8bc1c6b1469c892494aa13981369026d471f15e690500cda68a2425cc5dd31121236538069e6a35b5c81b94d1706ea2519a9369a0528d169e1b01 ?_) (b 154 (c 6 0x2db30068d970d9644e8214a6e0427094074e03c09c82a1b5086e4e5620b4c590500c5542026d1ac360ac824f7e5f80c878600ac98692354d25c5a50a9cb2020747 ?_) (b 144 (c 7 0x7c83a31a31944f1ad1906ac1d4fa9c36478b564d64689407460a27be5364ba6c6d162d04c13d35589c3905031528ca3156d0c4920ac6249fb27cb979fe363504e6d3497164074601a2e145a6d47 ?_) (c 7 0x1355814864b90c369a5bb945421935b42a9906e5c0c289b9bc3122818627a0e1296c59478ba4f563286c5b93996adf247fe1cc9c399050c622a5b0ed4a341695a9d02d61e9361b1a95a06248d2a4742a1b3156e9f6b4d17 ?_)))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000200000003000820000000000000000000000000,0x8000000fff200000000000000000000000000) := by
    refine (b 151 (c 6 0x1ad6675b47fcd62e8b5952c50d9ac4822c872c316a5b28f89659530f44b2eaad138649144b404a535908d6eb4f93c3ffe2892d6c5b2100407568907 ?_) (b 143 (c 6 0x267334dc6d64ba14b2168e912364f815ac5c590b52c3e011f2daa3528b851a137965ac846d158b56b450acda3e1adf37e9508de625ab9b71 ?_) (b 183 (c 6 0x398eed6505d89fee514829663289866c717310722e0f45c7c6f07430722e42038044b178d ?_) (b 155 (c 6 0x965d0384ba0b288ae20a09682ca2d8b82e023e838a547f98e7c62282b8d58ba170254e03452ac0b12420460625170b48ae20743 ?_) (c 7 0xc4a71348029d4a80203733a416ac2d6aad8ba411127da6c9586494b2e916ac170f80427d87f9752cab1cb8829883a293394a374bb2898dacb0dca3d2052129c9ea53698e2db2ffe248955c78c40309a28b841591132ea10d8b884da3e0d93c25ff43ad8ba5116b79d2420e1478e2e998a2d3ff1f391748b566f7143 ?_)))))
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000000000000003000820000000000000000000000000,0x208000000fff200000000000000000000000000) := by
    refine (b 75 (c 7 0x3106300fe814628207711c44c38828c43604e6dbe5dc30ca961f26d97fee919809abfecf2db8a08360e8e0286c0e1381f0e2411dc44e82218d1a55625d361b3189156622d9d06c431a2e34d249f379397ecf37b8825f5f293eb213d38a90e34ff5bb145a1bcd8ee362aee5522ce7b17fe7c9f8d1726d3217214d ?_) (b 69 (c 7 0x96ac1a8206aac4c11ff8b376821980454c47ca0ceed826430a8311701a433941d71048ffc25d06cc4119882a2860555673397c98dd81a9f10aac1dc4198380a2cbb862d323ff54a0a48023988424211b2ec6dd588a1743732da08420e165c416343ba5a74bb46b88049212e5c5d6d92c7751af1160abd0d808a93e5cbcc84fa1b0747 ?_) (b 129 (b 155 (c 6 0x10e8243f98c4dd398d868270eb9d589e41431461b895e8956c55c493e4e1d14661fec5158da689e52913465644a689e6d0721 ?_) (b 143 (c 7 0x34a24ace39d0022a1d3131ca54f639725c066704f56a9448a8a9d92143314b2579dc9e2a62b382fbb4b8e8abd95d90cd842730bcc373a16f40b7612afc697cce8c4e643a902a9773899f05a0ad5628d39bfe205a46243891b ?_) (c 7 0x4a030acab39348984a2f016d4b50286c97cbff7495a188125cb90d36158d988b5ab0cc0962a64ac074cdad9936c721ce64e290a52e5d5b0146cc441690ba7220da87a6286e235ecdf24334aac01319d ?_))) (b 149 (b 195 (c 6 0x868d0713c07ce50c55442d44f66e30d3c4373bdda342d6f434101a434119ffe2ad2013564081357da2a72621890c5a4e9257e6f414d ?_) (b 201 (c 6 0xb22709dbc8d052680d6f26c66722ec6a188218c48c7312050ce434a188662de2a099a45ad98c434394ca04a22ea054c92452ece621694307 ?_) (b 99 (c 6 0x4323da89625da9c86f1bc34b766133a4b68e8d1750d040691d1a4339330e4022093cf4c4629129e21470424f39449bd0d445f98aac1b470a28221398ea811b4369 ?_) (c 7 0x4700823ff1b1b657bebf3ad5b4421ebc489a316f16a53a8a39be033466cc43340902a286723e8d243fed76affb3c4721ccf2e9b1a48fff442729cfa872ed6c5b590da38b6bcff0c40ff41a26fa4662cad86c4e8672678c40318fe801b318868a22313964ba86027d797691d2a2869ade4b89cb6cf10ff83627398d41 ?_)))) (b 144 (c 7 0x37ac44f46138cf4e30db69d0324accb81770e25b649312549209e683bddaa7953e4e214d1b66da4989c872512ad3a5d10e18729245a74b51c5424a7504973117b2e363300d2ea15107 ?_) (b 154 (c 6 0x1b164366feb1bec453a8cda9a132722402f589c429a093fda55e1470c852e8e2a1cc37128d27c2e849090e21514707 ?_) (b 99 (c 7 0x267a25198a23918c0c4a620e40d2c9a487fe5421834e5cc3631b3ffd56433189043fe823107ad3133a12a543e9ca883d4f0e516373ea89880d39330350524448488666418d2a59e375b8f72ea0af45f3e5d89e3ffefa2c57a5d4f4fad85d4291ffa246e9f628d87501da8bcb5512147 ?_) (c 7 0xb2963689b1e92725fab253851fed9e519cde5b594beb04c46a5a69380ddb2485b7ea5a3d88db26cc7d66190a68d292134bad312175aed2af470ccc6891cd5e9257a39c89530c85344d312644d41225a5241ee1956892eb4a3813491751ce52c136d376a94d13525121a437120ad32d2414d530d2954d36cc472494b2715 ?_))))))))
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000000010003000802000000000000000000000000,0xfff220000000000000000000000000) := by
    refine (b 83 (c 4 0x5a0305b4aaf83628263516a937906c56b ?_) (b 138 (c 5 0x272cb7adcce359bd94330ac7c03161bc1ea60799684bd6b1ac872ae2039046f3f03 ?_) (b 148 (c 4 0x24d65ca6509024ac2c9a81c6f4103 ?_) (b 153 (c 6 0x3b4869605b2e2d4e31b06963d4f0e29619ce2963d834c8287a2b0cab279164f52c63acb8848834f2947197050ecb212ba6bff92a718d00ace1e048272e836f03 ?_) (b 63 (c 6 0x1fd1a71970032e3ba960d0416deb64631eb657b06c54f4b428ca3cb6d163f3b26c9b710fa647e329eac8489d5a8fd049e77096855a8f564763f0903 ?_) (b 158 (c 5 0x4e975042e82b29ca65bd266942ecba65ac1f38848437f1940a218d3b ?_) (c 7 0x5b4b0184b1f86f4f0302cb65c50a7943720383102038d4e8f6150418dfc260fa2d022d8d1f916063285dc65c4b177644f0350a960c14209082fca1e87c7e8d3b0855e1059d5fb2105b64267e554a1d6441234ec215965090418f628b27a1204884b60b82c3c83054b20c0a5a2352db67181bd ?_)))))))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000000000003000802000000000000000000000000,0x10000fff220000000000000000000000000) := by
    refine (b 129 (b 75 (c 5 0x50b9d1ae2d705e6a17b986d9c713386c836e208d45e6765 ?_) (b 155 (c 7 0x2d47e43718c5864e209e6e61b67042127312cf38a018f496b21083ae64e15a0497a20092c5d07818661b270244b8f34e88f9c8ba0303594019ab38e61b7f01f73671fce52f17fc33478661ff1cafcc360d8f8027f3171 ?_) (c 7 0x9c2c6a07d0c330d9065e1388c0de4250bb90138587aef544d8f44a1e139ca1bf8b913a1835ab12c2f791a9c9ff5c689c91ff8726a9f877fc7f27bb65043277f0e42edc12879e4d266ff84b219760c3cb32ad0f24d416ce28407460900ca30504da803a307ec50504cb9580a09310a60a093325c2b40a9a853c1ca18fc4b311b71 ?_))) (b 150 (b 98 (c 7 0x1947e6da348e3f1dd06b22390625dbdf1642c4418862b2213b3283f59737907eb2e21742676208ba7f20c18d26609bbac8f8f2213297a2509d88bdc0ff2ed189e1f594b0bcb2df0caee4f4b174e14b1f174968d03d65467379082b2167135 ?_) (b 88 (c 4 0xb2a3030834b17997fb657a85a5 ?_) (b 123 (c 6 0x1fc0706339643e07cb3c34640e2a58511f9fc9449aced8935937a0c0cdc513152ddcc54e974b1109d8234f889de8c2eec4ddc2775985 ?_) (c 7 0x2b4a8c43742d280eee118dbfd5e3ba30622b25deb64791fb6c77e185730442d0263f1fa52e4e6ee4ea942263060f844b977c52f20c0b3c9640b3f93d18baa2661ae0c112708e0f04405fc6b0b11cfd6475e491aca1ba9484ec14159b9dce61182cf2711bdae34ff212342325a1b2d1813935e8b283258888f4a0a518224b832f35 ?_)))) (b 59 (c 7 0x2bc994092e0cb9c55302d5c85b7ab26e4b1fdb65d365debd9325c1902030ac064b40a99024be1854107e4b4120dfcca0e51c822e88cd47e23a583f2611f09d8490209389d259578d925c1b1412592f0ec4e8100c968185415373127022d10c06630091d2d3c00c7f9925a998b26b220496a6936b365324b0905 ?_) (b 80 (b 123 (c 6 0x3f998fc8e238cc2c011f9fe041b93cc40b470341666238cd4c0c7f068c48e01999586f013f873b289e8d8a0495fd8092b531f19446010d5b6030b09497fb1f2d ?_) (b 75 (c 6 0xad742b06cd3b2a37f071693f33c08137f9b958679736ff19e8c157fae99cb3b2a21d82c0b1f90ff86c677d9a9699e00446a233a30fcbc2f3599 ?_) (c 7 0xf34633814bd87593940f508dbfd4abd59cf06c43a88b6f49e0e15647cf2a41eec075b0d59e42053f20412bd0fcfe3568d18bddb0fe0b0241fe03f48c529b44143568d1c3b299a790ff9a29bcac88e5b0700a6e11e5072b607230a61a5b653b ?_))) (b 171 (c 7 0x9f87e8e1388c81a51b9680d4c8f88e0f0b00bf83f16804abb9395b84101168fc16de2089c310b26405ff6c0690404462d0d40d7f1f5d009bb10b7a54ce264b82221cf1fc6ad6109f84a07c284612e611c16a2350771 ?_) (c 7 0x428bbfc85d92594a363b8dd4ad97312e5eacbf9943b3f0910ad97303446123a88c6c1b04a59a8062960d0a51164d41296814f03f3b09278213b730d958312050c818d12d028efe0c5fc5140b891c2c4b0999c6732b89a80671099f82803289b7f92e96d907c464b2b0dca24bc500c470a0191d1a7f8141 ?_))))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000000800003000800002000000000000000000000,0xfff222000000000000000000000000) := by
    refine (b 75 (c 7 0x591b5464e1397e96590b284b2e26d8dbf7bd39df45e1382c81713f1d8c5a35ebf888a28519d2c770aa5c67bb6d314b34225ed42f7f1d9b62f3f119b0374c8892ddc772727a5c4c9384e964da741647433e286ec189f9389977509427e41711b1b41129ff39e55422ae8499d1ffb10960d22bb9b4235ad0b8859975085a89e30b350972fb91034237bd51bbc2a4f21 ?_) (b 87 (c 6 0x12a89087061300603a3ff6257862e31b66c044b970b0a2769708c055e4b8b2e5015785bc8019b2ed5e86973cb89324b94684da7482c4cdb8921 ?_) (b 147 (c 5 0x11cf58e489c2765f3ccf7f0b12ea62cd08ee971b7136c164b9673c133b21 ?_) (b 81 (c 6 0xcf1fe1c1153f3826d928e7c09cae8ff9b28212a0dfc21f590413d1ff119ad8806d94fa5c353f8890803ffd300347d6dd79 ?_) (c 7 0x1386dff3e9b69042cec5af0240277a309f10ffe49b7f8055eb254ac40d71108465903dd74628c254242166a004ac6a368436ae2167ac1fffdd284842e5c1793f3c4e2541809279dd2c1d4c8269c4121374468c28b888473ee85cb90638a89324a178a2bdcf0b597f ?_)))))
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000000000000003000800002000000000000000000000,0x800000fff222000000000000000000000000) := by
    refine (b 87 (b 163 (c 7 0xb0ff21b6c4300f6c7e64aea98c62b1e84d2c158e624597f36cb27e130b1640e3e2e8419512ce76c5dc303f4e5932bf9367e02329a55e974c89e3ade9041c3f2e808125d4cb152c9b00d3d65c44f2244b510e44e6c5109a0ca1bdc579 ?_) (b 148 (c 6 0xb0fc26ca3f42dc46d3b93de43f17426f209c48f205cab890ff9a63f8ad122294dc42cb115974fc5129ef56e2343f10e2a62b2d43e065d41 ?_) (b 139 (c 5 0x26f0c510b2f74c729c82aff729c887862584c2e5487fc714a8bca727a8be816d37f ?_) (b 73 (c 6 0xf3a1c9ae650b20ed8cae502d6436b282c0451073f04cd2952bc02509f80672695126402e53295872694171 ?_) (c 7 0x1360e010fc487a2d449fc3e7232a18baaf1d87d2e013f0563989478063e15a6f3ffc693f6cc3c3d07d1ea686e213a272a4113616229450c2dfe9425b4341a0b890ff8fe450f8061f44da8d1892f36d125638afd2ad329dfd447107a51719569a18716de89fcd13fe99f8fe4307cfc3f7141f1 ?_))))) (b 136 (b 79 (c 7 0x17a6225fe54db26c165d89225fc5f81974fd0443449c44305bf9580dff839944b6c8f532b21227816832e6a708ead93b2c9941f8d424826b32abcb3437a1aa852e1f8d44c194265dc42093e5c0d44509943541971b ?_) (c 7 0x9e4266d805fcc40f818acd4c31ace812e20fcb29e1cee27703a893ef438b6c97678d79c1cdd7f26c21ff1af5b28484b6df5a085823024eeb282315e496233b036965911b593a330d9442341655b1046a71082ca3c9d896597f5b19efe06ab612ca0706ab60d410b430e21f1e849b46636c2c86827f0f2fe7627897362d350f ?_)) (b 150 (b 88 (c 6 0x22497622162849741c7e079dc25ff3684a08366c504fe3f095907907258497409593b39c5ea76b ?_) (b 123 (c 6 0x12c5337590ecfddc592e878b2c52e8380e5d07c285e917fb6453febb071dd2c4210b28161a8eccaee835909 ?_) (b 153 (c 6 0x2f3ebb8da2b0904c130f218b0ff12bc80434427634c34d23112d0dfc01178adac2f0e46ec70907 ?_) (c 7 0x25a15f465bd7704c7e4780ec67516b68863f2642ddcbc0a3728579449a47e761e655fcca01a256a512e46534ff5bc18fb8a49887d3020e0b3fd0af221838fc1f7f18a3f070bd3091a47144838867e3687c2c5b06bf8fe04bc7ec09b7628967f9b2f06eca272c872810751310433f131e47fb65d1b4bc990f27622217a4a943c98878a6dde83994073f9947699590933 ?_)))) (b 123 (c 7 0x974b4484c1f01350024afe05816b2c5db06a210b1d5421e5d9421e86e22a42542ba20774d6177fb943e4255886ec36909944371165dd6c40e2a1434a12c8ec3c6db4bd4133512c6ed65932877a7428dcec6cd39958a0f62a619cba1e5b06be82d21078388d6158a0e59518aca31f090a6062b168a63edaa193 ?_) (b 75 (c 5 0x351d53cbb108a24f0d0d942071753c363b97a9f089e271440e35bb2849e6d0d7d ?_) (b 73 (c 6 0x53804da0e42c26187f817eab1711a9e43c30ff0b6c4ddc50d071e4263ecd56c790c76c34793f3b3ec2f1a825b4136d94eec039a98a9b530d65 ?_) (b 171 (c 6 0x29c422cc98b3620db8563ba0d81a62129c4ba6a02cc42e8486ca26bc22e9c49f620e01c5d1456ae21343bb1739e427e278db0f01c37840d933b ?_) (b 80 (c 7 0x18afb3b4e24f2bcbc6884a8f89a289099c487fc1f288a3f66a5d8d8360d5e9f66a0c46a12bd0b650b212a10d821a9dd8a23521070845953cf3f3749ea32cbf87f1a87851095e93d6c350d3b ?_) (c 7 0x3c4276591941c6522cea6ee52df1446126789c0e0781fbd7a1b7fa256e125e1d8fcdd62bfa780d071b09679656e81a3ffcb7443109f9d8ba4b0701afe5d3a92d646e8fcec4cd3af41cb25e3141c76594fb1 ?_)))))))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x2000000000000000000200003000800000020000000000000000000,0xfff222002000000000000000000000) := by
    refine (b 75 (c 7 0x419786e8351164760f0ca162a0a238352e8502ce21e6a0bc4a6e078e25d97834122c964bca841ed2e979165d5a84e29fe2f8d17dfe49eda74f04e6e4083d2f06138dd6eee29fb56a9ee61472eee2ee6c6a97371ddfa7147016dc271dd4f2f8a21444590bcbc18a7974f4d055c2229deb54d710541a2e651b ?_) (b 145 (c 7 0x731d8541b173f4422202b2ffc12dab9938811e888041f1e83a5a4a28ae80a730d8d52da40106c6a97c61aa05cf209cc843990fe873052093c6829a589401498f70c1b06f45a72400a0fe83e0120854851c0d254368604a95cc2af240a2c8128a2d4c350d50c39b3f2ffde635534b05c2f25a985f4e56648d40c0924cd4cf058d0b ?_) (b 125 (c 6 0xf2638f2dbee0a867a6355305a9628b88e6f34e864712c561f0744b3cd29e8e65b1cc85140513dce4e34b11de6536d386b1a8a39b740a659314e0a9f10806a74f150b ?_) (b 155 (b 143 (c 6 0x2b0094ced12cd91c923980497274509241518149c9502894847c9529fe84ac09171c4a1f0b ?_) (b 136 (c 5 0x1de7cb541194051dff1969c245a8effa9d3caf1b20c0a1b2153dc44b9096c4f0f5d ?_) (c 7 0x186852d4da8e1d1ca6e25c182b2f77024823e17c0a985309e6cbcc70e9591e9b4116a5ef229504213983c16123e2e369654a16978e23517d185c560b9e5029e479e48e1f090b48e1f413d11ea52f04813e20884beb6505107da63a0ed43e820293c124173491cc0a39a789e830f8485a793511c5a1f4193 ?_))) (b 195 (c 7 0x49ac42e4104e71411a8780d4107e8a18a6baff2082e0be39050c6ba6790a2354b2985ce225eed045dd394c5e29ae86b48a205126e63b82e59870eee8d493050740b9e1e1618c0f0b3301ea60b1f02425691a82e6cd558b74823b494d ?_) (b 95 (c 7 0x25088034965ff8b8533d129a6069602b88d41713976437119ed242820b8435d05c864bd6679086a05710d02e660d05c7c9227c9fec4b939c6dc273b82e2f5ecf874e33600c9c35710ba786b805eed2fdcf214d054428e26c25cbff431a91de44b9b8b478a68d3fd269eb709c6da72cee83cb9b74bc9a2e017c4422285c01210ea7adf3c72a7fc4494d150b ?_) (c 7 0x144f77a58944deca5d343a059e48e6291c944f23a581a475d530ca6d05399020136de92e83ee24a6c8e43ac4160a25804b227728a8f21a0888eca424392e424f732f1062241ec8ee2139cb8e6cb4e4aa9c422f288bd15f102a0b2f02e874e9a024c7a52f0bd4ea252a5d35cc36cf8e706820593e1126ff0469c142ea19c48e2887d3405151b23ff ?_)))))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x2000000000000000000000003000800000028000000000000000000,0x200000fff222002000000000000000000000) := by
    refine (b 129 (c 6 0x374bc186a7741d18ee832f12e6a2d836e53c17c184b774f730ee83111dcd477bb30d7dfe2cf7a4e5d3412d35dc4d831b ?_) (c 7 0xb23b88f061b3520c6a76030ff2d350dc1a0871329a8b2089660d044d2e482ca592e4e74e172e06ddc1b3bc1c28b2413acec362388247590d8ecd414eb1445e4d0b0371183728e36e820962239d3c18c983e51c61cd43c187f86c8c75144d482232cb888b0dd380816970d52e61fe750da5a78b9372789e16412718636410999e893885836054d15 ?_))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000000000000003000800000020000000000000000000,0x200000fff222002008000000000000000000) := by
    refine (b 69 (b 87 (c 5 0x388583bfe035382e5fe238a080a172ad3a82e61b ?_) (c 7 0xb71a130685e42824f48a22b9873a50e828e727ae3692d6604a940a8e11d2c4c110d4908e120e97816c40e9a87a451e43545212d8497a2e484b612a22d8d74949909784735c25644e1d053bdca9f08ffd170e04a5c85cc2c469e487765b109ccf15c9ce8c7312c5a01492f0d8b976850d976512282893835e9b4132e2741 ?_)) (b 63 (b 87 (c 6 0x86e213886242584814cf330034f028875ca7cf5119fe2214d09871f302c4858e968a24e286494e9124d24858b8425fa252b92079f73c4d648bbc8929d3884bff622717e37fee92141 ?_) (b 81 (c 6 0x21c079aa248969c920c4a2344adc26922688297892709a20ff2dd1912ea2252c2227a5eb0d41713a7bc6c4ab5484c1e4ab37fe24891779 ?_) (b 123 (c 7 0x116350e7286cb785a33694e1111b95465949878d76d2c938b1090e5896b92c0d52da12db68d3cf531944161685a5125145c4bb0784ffe48427108ffec4d47d49bac71b1cf395622113ebd28a74f2dc4f063a8d3fc34ff41eb90859371d4849f0e10964a5a79f97 ?_) (b 129 (c 6 0x40d8492d069e0bc9a4e850491a6b8e92705a0e3472c9c4818bd529eda03d0ad525ff588bb6c93a14ac9f460c7f90a2aff491a58bfe16d3dc5d477a397 ?_) (c 7 0x164da749d483770283709c700855fe10ac5ca79e9395d5b5469e248a299870cbfce2796d15846288b5c4df29ee46de54b1b5e53e94093b87d2375d3c7d177f9aee94f3b95d2c28870284ff89ee2eb3c878b253906ef110b38893a53a908a6457997 ?_))))) (b 87 (b 123 (c 6 0x227254842e278854a1185db40b120bce8511325912050326a48b135c852c3e014709d5e9709d4e29e25a243ae0171 ?_) (b 143 (c 7 0x6680655b1ad52cb25ea7d2e0327108a7bb07a25e4227252c4ba992c9c9553993fecf9f4b91236e2d23881313e481ee289431c675862e18ee2d2c31a3869b9525d2404992a6bc79011e407ae2a69e5ccf890b ?_) (c 7 0xb89007ae05c4a2d1c8905b889544bca740fa58f25dc94708d2407a5c0ff302eb99e47fe02c480f4b449ca892f4722496f21b5320b1617e212c240a22998d299512ec069f0a6e25785baa2d1caf008980f54a2c2de5f43cbe8b87144b0d1c17791b ?_))) (b 81 (b 123 (c 5 0xb709ff835cd0289c8ffce5f10f04fe21b4386ac4b15b ?_) (c 7 0x13f7292791705d1a133c9a8c9027666b120a09a34ab07bc84ba4dcbc45d6c1b11372d21e43c9701159a86852a4d9ac4f205e5a222e808360f4b6947095634b0bcc6226180887890781e87bf12e549c2a61d0c870dbac1ad234878d2419070e1343c5ff170261e0dc495643fc99aeb0fc93ac1a0f792a41aebb1354d ?_)) (b 123 (b 57 (c 6 0xd95d8490a7c22b2048d9b45db5e946e9f8500325b6c68ea1f63764371e05db75c02a34f ?_) (b 45 (c 7 0x1b48472d182326c092cba0b4c3fc2338dd9a8a272a5ecd2c186dd914ff90272977f96cc3fd5e9e14ef7a5218529401b690938bb114393c259c5d428ff34ff2e9089c0080c9622271084e215d8397 ?_) (c 7 0xb81297bb2d82ec32ee0d6e61a78780ffe20c26ecb60f3501e15ff61acb840f153c254937f953622bfe28cd3fca5b1047ff93c38606d1ae208a49c2da13f268c5cdbfc42987f8c5c30c3fc5c9f4526ff09245c30b9a7f8535e86e050ab9e197006e120c42232e021128a049b535638678aec422f5e2c5b4b23363576a909134924570cb8a3830f35eb ?_))) (b 157 (c 5 0x1a12e42860dd33642f970b173a635dd013fea9a30d435a3d3eb ?_) (c 7 0xc6099582f8912cda6b49560f097fca96be2ac7ad9e559580f4d0dbca18a54181baa51f5e9acca955a19a81fff6f9aae404c3cb621355ce7807fe25d3d4773d61b29512132c81f9e2f3fed44f04b6a5c4ba7a0e8fad3717fc2ca5d3d461a43c0d2d83c2ccc069986a049b7f8c3fd3e9f6a13a5d3e210260d354f2b0d8235d9464fc8ffa70444f04d29652ea61b4d71 ?_)))))))
    all_goals decide +kernel
  have part11 : ClosedState 218 (0x2000000000000000000000003000800080000200000000000000000,0xfff222002020000000000000000000) := by
    refine (b 87 (c 7 0x788313f232a4af18845fe012ba70529431832044cbc3d0d3fc462d050b4bef431578145e168967a0101997f896230095b99ae5ea14a7fc2f23ff7d2a47216bc80613249fc721642808728b233305d0af6cfc16461c8f52c39d3bc892390151 ?_) (b 79 (c 6 0x2e5160a6fa172307a65fe1d9ac18263f8d4ec7f2b6da282e3e95c0848fa450b8d85a7d1f7843f059e85cbc011e91445d77094a097d51 ?_) (b 55 (c 6 0x1e802089440269fe921eeb9e7622e75ceb02d89a8398444e86db1f82d7082c6a481113d29ebf826a92745e35ab2d952e60917 ?_) (b 71 (c 5 0x489692248cf8d0fff45aa7843d70eb9af62458094b3cbfa281182ffc6947aea917 ?_) (b 63 (c 6 0x4b6d85c69fe1b02c1b620250afa171a7f86e347f2c4b13b3ee4ff88a7d138b020ff2ca497a8a69fe17826c42f0d8245ea40d3fcbca3069729424a758d18a28385d7 ?_) (c 7 0x6a092887a3fa2924d7589987a588024b13ff49375631e3a9447f4b7700113ff499f02c96174525ccc010b84c4690c168afe2182d1a67c669fe0a672c93f09a2c8c132892c7f2892ddc463a9fca2663f944961381c50067e7f4583624f5c696828330108b5109809e4d45f9e9143954a48585d6d9cbf8fa1b2e872a925170d ?_))))))
    all_goals decide +kernel
  have part12 : ClosedState 218 (0x2000000000000000000000003000800000080200000000000000000,0xfff222082020000000000000000000) := by
    refine (b 87 (c 7 0x6d9b6817d789b6f11747e036dbe9b7e6560080dee3df5c77fcd7e70728e131fd4828f1d300253fee704ea4157a40804812eff1dba5f544812ddb5d24588ffcbdd73b7897871d70ebf777eb94ff9663f6dd4a0865fed97b9efae4585dfe0fffd729ff17a565e9780ec0ff6ca891ff85181a973 ?_) (b 129 (c 7 0x45c5a11032e72e2aec244b83ffe357650af5acd3fc5d84be94a2dcb8491ac69ac8d39a1d70d60a0dd281ffe4101483ae6ba1204a10d9584b896a0e3dea3974108b4250a086cac6bdc979ce23ff0d8458d11ff8978d34ff0437f8d1f9e75ee41b7109d1082920b1f9b40d41d083f051786e9473997f8ba79bd09a9 ?_) (b 73 (c 6 0x1063bee5d2107fba7dd6e778cbfdd277420ac6a1220476dba511c023b6da068544830a1b099db00dcba4b911ff9d905641a848b95ed2828bc82076d ?_) (b 136 (c 7 0xf2fe3f0fc061651159521da1c57ae15a49a99ea51c4034238a18718d3512ea58b388594a7e3884c76015905014a37a2a65ca92146a59d7498492ea554a8b988d21bf9166a3670aa4a16b17451fe3dd741 ?_) (b 45 (c 7 0x972c9070a127f8a35254af4ec5120c290abd0282564f4e108d833d7b81635a95ed282fa52daf412b22086a413d854934c6abd0d424c50234ac5832f0290684791f8dbe235204b2a12060c157a1ba15046d4296483977393 ?_) (b 157 (c 6 0xb3fd8a02aa57b4a1a9040a3990765532e208388197628ba51a95d849425b22d76970954ac80935025520a18a0b2e0941e108de235144260abd2a504167fcb90f4a597393 ?_) (c 7 0xa95ed28e778c59ac47fe7bd4c986b53458d7b6a9e11cb2e5942a94236a57ae1a5429e80a7480423ff54c08e61b875105dfe3ee52b2ad79fe592f1ad064f443f95282738290e36bd2a47123ff73931520a54a0882931be1fd ?_)))))))
    all_goals decide +kernel
  have part13 : ClosedState 218 (0x2000000000000000000000003000800000000200000000000000000,0xfff2220820a0000000000000000000) := by
    refine (b 87 (b 125 (c 6 0x34d3e07afe9d249c50c7f3de9c59010b098298ab712ffa0c0a363c8149ff10a7fc776ebb731448e1327d067e3c5b732735786651010b7d ?_) (b 76 (c 6 0x1785ee612c02af1fe6414417d779cc73bd1374e5f761b44e77314bb42822f23ff005322f6b ?_) (b 55 (c 7 0x4ebc24ee21832ff032e9f84efe53b895e260a1b9d35e5953b99ce3958bce23ff9d6d8ee37a9410e1127f937f82882af30ff77af45e977fa144b09d2addce0c2cff014cbfc7536c2e01389884cf24e1ba0c8ffc6d9c4d732afe77d ?_) (b 75 (c 5 0x14ff82af5de72adc6d833e8097a2f1c4175c7f1fcba0a7797af40b7d99 ?_) (b 65 (c 5 0x732890437063be290641e525c864112c2c2181974fc4b473144c14413986cbf05cd ?_) (b 35 (c 6 0x1b5d239df59a7b8e439d725ffc529413ca68be4bd12db647de1792db64292f44abf9e50bc96db0bc96dbd12afe715dc5d0240c36739ce2f0dc7836ba4bfe1c487fc821bcd83 ?_) (c 7 0x770518372b15cc97fc1cdcfb6623f23be87109b9828db235e8e67d510e4ccbd09c7276592f1c45edb413956e0e46ffdcefa6db98e957a9dcca77d2f08d04dc093e8712599bb61225b6d45cc7d2ddccbca71799bb683060fdc40b23816e2389fe88e22f25d42ba38f3ac42f1dff3905d7 ?_))))))) (b 75 (c 7 0x41a4d4425834ba513dc052401170a28bb954896c505beec549e129cc5b9548b82b2d2ea2cb85a3f2a574a12aff09734ff4b9929c53feb1c5832a41fcb957f829ff97f79305a932285e5dae25d1cb1a7991aeb9971b9dc0564150a17905d60d0317f0b86dd9380ab739c0d537d14a114bc18de4c3f828b7068a1c4140d83171b ?_) (b 83 (c 6 0x5b06aa47f052960cb753a1cc5728292e74a1e960e4c07ffa2c146d9ca2ca61afa549f43f051f4e21ac5c19fd140d3985b07ffc6c18620aa917 ?_) (b 89 (b 55 (c 7 0x1306a8cb74d83441d5835ccbc2d3882ecbe2965333a12c5a924bb8b989732ff3ccc5e1eb25cdb6e2cb89f87bc982f3ea7971b68c0146acbf82893975287706beaf44bc1b983859057f51 ?_) (c 7 0x8ffca3332890623ff411c416131fb9c3f989040b05eccb74338eeac4c5f1d708a92e708be2877f02dc634145882fe2411048ffeac418d0d20c07ffc681fd1dbeb82847fea24388ffdae83d602c767f050bc7d511f414e41794482fa0ee8b076e8723ff0ddca068bca2417d05dfe377d788281bfe06ff91ff80bd76faee6013c5f15882837f118a7e0bce18a93e2410d3142efff173a9 ?_)) (b 71 (c 6 0xd745e68a1a91cc83b64bfe41817bc3bcbf282ea0ade0cb71b94449849cc6e7741851165c2f9f07 ?_) (b 99 (c 6 0x5bc1af57241104e7bd284a507ff7d0d1bab7498829253628faef5c90ea751a5831630670a4d057b0a2e75e5eec12ce502db205b6a2208be5e0cb71b86e77512ed0614859f73 ?_) (b 81 (c 7 0x493eb2ffc6210ffae43c978cca2ee9f393c5fc515792e6e9f352a504171f91b2e0274a8dc5ff1dff12fbaf1b93748a6e8e7f94413799ba65fe5197a9051dc925307f1a137f88b2f520a24a1f585d01564042f3ebc805b9548b86826db5c81ad1ff5cb6e343c814972ca192ff8c5a54bf8d48fa28d596e874323ff1e206f384d6f4a41c292645978b73 ?_) (c 6 0x2d2e944a74b0d48241c391629ff5ceeac43f20ddd083fbb399ba4129ff2ed0f7203bfe1216bbb159 ?_))))))))
    all_goals decide +kernel
  have part14 : ClosedState 218 (0x2000000000000000000000003000800000080002000000000000000,0xfff222002020200000000000000000) := by
    refine (b 63 (b 126 (c 5 0x86049f9ac34ff0880d17ae187f8ac43248e45e7edb45849a57fbb ?_) (c 7 0x1770aa341d29b613ce4e206da1689c44bd0d8382629967f92645754fcb8a7970897a93a536822360724d7a2a3e1d65c1dff930d834ff4f2282a65fe938b05c7647fe01ff811c2818bc1fff75fb94ff88fff5c34f6c542f76122149eda2edc4934a0d8db4e31dc493272e01b6c418d0d912fe490913f2e4b9a7f9f46dc48a885a502806756d9300cea1a7fcbeb9c8836d8482a93978b3f ?_)) (b 147 (c 7 0x1124106c44bccedd6bb35dc85a16e9ffa249c5c031f0063e270b0b3fc0fa69065cf923e340c974d9374b767ca6c073e926b8559e0f9f42acf052c6e401be8380e3657a5d04e4158494203511aee4059ca086c23ff358280b9734a680a038da1b89621d8559efa1b8b ?_) (b 126 (c 6 0xdb3f8fa8a1f4ec2a563f924d6519f412a5154d0390b23ae74c8b05be934bc7f6d90c51cb80d3434ffb922df54411faced9e8b017971da2d25ac4ba7c06928b15053a417cf1b ?_) (b 140 (c 7 0x104b4a21d9ac2a6e394fa0e08b64ed9eaf117ae2a1206cdc13c20b4068204be86c449f6d415e551054769b0a1ac2f423702a94a502fb82e3735f94461346124bc436da888b720b85dfe3e4985f947146a28284f41915fca1714d0d84547c691c46987f814567223c3c0539714197 ?_) (b 154 (c 7 0xed468ca327c4be50503cbe5ca751889460bc4437074a22c61ff2e1b13854dca50c3fce32e365b54e558226e81284d975ef970512615972e411ef4945978da0752de80e379a1d5ca4597145c23d3e9141c034493482760d9048b3bcf2a49ad109b2e1b711703d421b05c23ffe503c928b2efe549cb768b1fc890bd71509 ?_) (c 7 0x43fe3d34ff709f4891e94514e15188b2e708f4e44beb88ae10749385463a8ea9f2ee28214c44a5519d52c25449348c893652e9282762581ee220d122276fe3e90493278ddfc0db881c828a2308c228b3bcf04c456d8ea06894b00c8c7f4d35d161dff0bbfdb776e22a25c0a7d2691e36e25ddc8064da917 ?_))))))
    all_goals decide +kernel
  have part15 : ClosedState 218 (0x2000000000000000000000003000800000000002000000000000000,0xfff2220020a0200000000000000000) := by
    refine (b 89 (b 63 (c 7 0x12c5e831ba4ca3278dc7f7720d4e0e061b93a9eea1b7f92ca3a529c1c6c1bff0144453828dc3793104a3072e29ff03be1371b23ff066e21c87d3a821c8a882764cbf8790a2f414eea701747fc86197fc1cb8af771b86f2e30ff750bd0a9302907462203a8ca37528e5c831129ffd706c51ea8c3fc7f0677303fc1b4e529b7143f0bbe87508c982346a705bb ?_) (b 87 (c 6 0x76831ee1e8917cfa8c4ba14db064fdea8d045da7e6c3703315d5f441c4aa46cd969887a200d0ce4739f82c73bae5c069295a935c0da7fdc047f99bb05 ?_) (b 51 (c 6 0x2952e52abd2e7e11a92710abfeec9a2e268fcec5ed18ec2aff977f9900a832f65d748ffc0f7586c7105cd ?_) (c 7 0x664f714696213fe1e27ae437ce749d2854f8dffdd87f4d2a4fe1a083e21fff73d48417f4a9248ffc1430ff66a647f20ae879d823ff0f1078a4f519f79c5193f9de23ffe0fd2e820ffc4970dfff39d9f49705c83e2b1a30518af7bd0281eef5c3b288ba3f4f14f2e3f9d52e760a1c32f3e045b52f060280a4f9d1fd3a08a9b100a37fe1720f380ac5bba3eb ?_)))) (b 83 (b 129 (c 6 0x112bb692e4c415c4aed0c3b16c877240e8c684c92cc40fffe7ff90675ac6923ff3ccd29dbb4691a1a53e250dc434b887189434e8b6738d39 ?_) (c 7 0x1ac11930a82a23ff54926156b950228215fd458014b01a251a708542e90c5624e18d07c027e720ac583826b9b7470a4c454ed6fe2788c54a3285ac05269ad4697a73f01a6dfe06b9927466b24dc32e12f945504093feeda469e13a4e920c4a2c543f450771 ?_)) (b 87 (b 129 (c 6 0x189cc9ae20240e04d8b883909f2872d5b19dbb16dacc91888269ebffa250c8905962074339a9 ?_) (b 49 (c 6 0x12e241ea901ca7fc21a6c8c97b2258af23713fbaa5c13c93120e239f0473e970125db2751d48c1317426920e9fe5 ?_) (b 64 (c 7 0x8b09499b27545a7e149f5d1dc9e0f0320d4a5d2f439fef752cc817ccbb9520b8a20eec7d65ffc58497a0f22ce21dff0243c2dcd2c278248a7520c9ea2062889a2c413eae85a993645a728b2f07 ?_) (c 7 0x13feec52e90ae64e82c21ce82ce5163e9cd244c21a152c260326dbe430a7fd8bfe06722e9a406928e01a2c312e9f406727e1f4e323ad993ff5ea2205453e258053cc41c81998ba0962a0b8993fe3913c77fc995b0247699f10265d1d5c5043b62abfc41caf617f917064f6298a4f9f4b193fe3bfef12658a094b05b1 ?_)))) (b 75 (c 7 0xa7498827f04465ff4e26b954e972e1752d3c112659e8d7124986cf8b0e21ff72543e9d732ea0896a77f0f08c221cc4496c9cd1fdd60db13b09f7250834a127adb88fea127a484d39a3744a9493b170bb7242998bcfa179f5cc5d1794ee67d5107 ?_) (b 71 (c 6 0x4ba096227905328a208ea9e2e1045eef36ff07bfd775e2285dce0c364abfd3ce74e3153c5e739f0714262ba4e69e0efaa3 ?_) (b 67 (c 5 0x13216b122c25c193ce153abd45c53e0e2a45ce706d88720e8b3b ?_) (b 65 (c 5 0x69ce720739c0bd673836c4ec41a080eb13b0f ?_) (c 7 0xe513ce3991ff81dff310690c1dff6d83f2a49691c8792e4b08be77f209cc440fe508ffdae249043f27342250f45ae21c68e7896ba49ce0523744e45c709251dce13c8292890d07047fe32ff6bc19dc10ffc197a8c6cc1a081e853b8491101c1a685e07a25067ce706a7d881e0eff9043ffee7069d847fe0f35c34e650942077620c9e1e735dcf8387307177d ?_))))))))
    all_goals decide +kernel
  have part16 : ClosedState 218 (0x2000000000000000000200003000800000000000000000000000000,0xfff222002020202000000000000000) := by
    refine (b 89 (b 75 (c 7 0x36dd97669fe187f9cc361cf5c363ffe0a7fee61c39dc86eef144cdc8bb2b409b7147366aef943ab98a3730e6e1731a3f05e9a5440889365e089032f469a519b6e6a236e5c0b7fc0b9445048421438971ba682c2f210053297bb2646f0f733e39a7c364f86ee473d74f ?_) (b 63 (b 96 (c 6 0x36c05ffe2cd105dc209347c8d4507c7f124229ddc24ff2490f28e91c49b0243761a7f8dd26449086e211dff5cc396a3f4f0ea960b3c9038ae113c1679a31d ?_) (c 7 0x8ffc1e4283c02c6a241e41fe451dff2650a0b60d0a221a7fa1cdd6457bb8a82ecdc0bcac515e83d72111a308ffc29ff8901447fe39046ec70915de2477fc259de242123ff135c377720dc34ff1b8fffb360d7670a1714930bbfc822243ae6caedca870f97 ?_)) (b 67 (c 5 0x8ffd7200f5a08da0d3fc157a4197dd11249c682841fe32ff1b3b ?_) (c 7 0x17a4fd70a8e15eeba089a6c8fff82d13ff0fff8787908f0a9d7a26e28e86dfe107fdeabdd3e20f3ae7a4512e8dd707a683f0526d345cc507c1ffd9a1c9fa09080526834ec82377213fb22e5ae6e4f0781e9a15e53bdd3757221bb074312f09f0f5dde81d1087aee8d34370586ffdd651ee9ae2a0a50bacd73b6ea78c5b9022d9c5d741b1 ?_)))) (b 139 (c 7 0x8e23a98e6863250cc431e8a2c8628a99788a471125e51188a8d44f1a9ea585e3122e243d510310c8e352524c1d0c60c45179084912172c8c45e9e5c9ac689ed31dc1ee627d881d8b2593cf44f0ec98064fa0e9cb153a5884541b27884354b4595 ?_) (b 144 (c 6 0x6b1294f060a8292e1520e847c9727ae89e66e4ac426cb93d420f175905c9a2698a347423a3664970aa847ce627ac91a4d1d21 ?_) (b 59 (c 6 0x10a7c121d22e0c0ec08cd06a63c44321b9188629a2e22d143a6254a8f092e9653c116ca2e0c838722e7c27a1934752c26908458fff878554b06a10254641371f ?_) (b 79 (c 7 0x4f877fdae971b7846d3d102e5470766d3497028e61d4f12e350927a19ae824a8153514cf150bd814d074408497282924d34ff102a7c222029b20290dd53e2850a65fe9b97b91707a1c8b914d1d7b91138bfe3bfe08a5622da8497a5d07a0c681dff077ff43fc144a514d094061ec68960f409153654518b1f ?_) (b 199 (c 7 0x298a1d16e689a107faf50b9bca4b84aea1c818b67307a184303268945fca13486d1ff1dff68875bd42dc8769c5c9f0cbfd7a85cd0672e7512a7c435a8e40c5c0f5e8fac87ae1499344d0c71473e3168b8835b077fd16e60eff82e48172d1d11 ?_) (b 129 (c 7 0xe4d635b9e34e73596c17ff444483d0c7e1b03dcd1a4d1351ba3fe3bfe094141a00c4a1e158f41bd18943034438935a48f705069ca348d1afcd7e393100a0d8911ff8864d13e8627fe8d0f73f8dc81a3909372d1d54685a770b60c6ef2b34b29e861290c628d4dd7 ?_) (c 6 0xc53987473628769c4d398e6d65b1135c3e5e8244516b22daf50a0dd2865fe45b5ef50b4e01436d67322d6c44398eff86cb60effa68e65b1111c9a8b1f59cd ?_))))))))
    all_goals decide +kernel
  have part17 : ClosedState 218 (0x2000000000000000020000003000800000000000000000000000000,0x200000fff222002020202000000000000000) := by
    refine (b 89 (b 123 (c 6 0x207589ac4d0390e1c431ac0f8a9b16843fe00b59cc86e43b93df449b69dc034f730441103833594ae14283e83110fd46150321d706cb9870e6c5d72197 ?_) (c 7 0x43feb906a34f535da41b39a64ac39a786cc4052cdae1a4ea642ccc971732fda02a6c4f434ba993e97a11ac6d345c312682123ff5d89e4d28d2fe28dd7731344d25ff6bb59f80a0fff7886c269f87e21f1d7151027a21a240c4305a58162ea786ccc1b0177225ff3ee28b40b4f5107 ?_)) (b 87 (c 7 0x1e23ff25ff26cf203d706c060eff86c5ca504a5872f3ca3dd460492ffb98d3ae1bcc942034e11ff9acbb0fc0a723bfe3c80a07aea1590f13923ff5d829ff750e40cf3ae4204ed466312881e23ff25ff0ea79a50dc3f7983072f275bdd7072bc8e1300856ab3f1440a330b8b ?_) (b 99 (c 7 0x3160d421a9094a9e1b0279e633303c7323ff5108e418314aa242234cbfdd2592e8c3fc5b3f62a785347069ac6ee41b1d3064f0f2d8a20b07b992ff9da8117a9e2d46207061227998ed0311de5442141d7 ?_) (c 7 0x13c0bd707cba8220dee3e990d482bad63c4990491bba4c2db5c3bfe8b23294225b065a8253dcc1705e9c96359cc8239896d7061e04562d74210562bd539b94496091441751a9d2c1342b20a264b98527d296413e8d4bae8211ff853fe23ff739ab3c67834457650baeba2dac6b03f4203285d577ae2e11a7e0effeba2e941dff4f732109aab029f882b24ca84ee4f6b1b ?_))))
    all_goals decide +kernel
  have part18 : ClosedState 218 (0x2000000000000002000000003000800000000000000000000000000,0x20200000fff222002020202000000000000000) := by
    refine (b 89 (b 37 (c 6 0xfa2e31098792e31234ec142652e0a2e074307407e7758860a16022033b0504c2cfc4d945ac169a3e886891f828fa264d15 ?_) (b 45 (c 7 0x1b4f4160fc162f46159750a2a058343f050fd343b039ac3f7333112f4a96e82805e54180b8b460bafd9af102869fe42e72e01a5c972135889031529ff1ac051700bd67f76089efca5e94714c511bb92e11830287e591da7ec80e0d0942b03170ec1a034f26a180b218fd444682c0c4a6602cfd340b9f89a76152f9b ?_) (c 6 0x236241a2889843133926962e710bac43dd06fb2bb28c452ee62e13c5dac21b9827ba55887fc2ed61607626a20e01456220dc42272e9b13676c3085ad3439958c4a205033f ?_))) (b 125 (c 7 0x10c26e6512134dce13b37595625c168887ced0c3d759ad1c84667fa951c6205b89fe0ff9430c5aeccd47d1a6420341faefad6162c413b33b04ca228b58a2e6427e0013f217d00a7352008e4587f90f5c0539a90b150c4661890e2135090874add0aa897a0ded53a3f2ea7870997faf4ba421509a907 ?_) (b 81 (b 104 (c 7 0x39fd1cbae42070fd1230c89d769174cbfcbc7304962172f33268d72121c8f7bdcb5c5c169462a587caf1703cd7212f04c5e6d849982e21053d0dc9681224ee1d090fd3432ff5782f481ab6c9a17b48ff5c84e126f5ac4873e96ce639dc91bae2f464492c1f0108534008e7f972a96681ccbfc079b25ff0042166a6eb8b2b5db41 ?_) (b 76 (c 6 0x12e210114a6d213f443629625b6564891780c4a5d098b8d94b2e83d424f2301ed21377a13172f536034e0142a2e66a5f284b0f2eac82a66a6c3c8ca77394e5934ff28f842bd60725ff ?_) (b 62 (c 7 0x12ccbfc1a510b684125288209c5041a14b47430a304efd081a5c2e8396409019197243c484c5d3c032e5522ea700d36466e11964a92a75d7272818b859b312c262fd60a0a3d2a320d0814da05ccbfc24411b9b4121e104d3fc2f2ec521 ?_) (b 90 (c 7 0xf18cbc0606ae88b722088564005d707e4f58839bca591464134ff09b4aa30a94283ae429653964155c90808e5b90effa1c133ad0c1f5239a9dca0bcbb53ae4484ee68c2a29cb35262a0c4213b910c21b9d74117 ?_) (c 7 0x2e83d422e83d43720f84f432d2284c5c21011749e1284e848c5112ff8383e0f88d44da0fbb93342698e447fe17c4aa41e12960fd2a071352a2a416d842170391ffd583aa1a90fc8edb099c841fe5d42c68722ea188c3e42a852c0f120fffbbc421d0dc7ca15d0f03 ?_))))) (b 73 (b 37 (c 5 0x142d635878741702811410f7339453fe39a649b019f150ba1e5b03c26e61507 ?_) (c 7 0x1740a2946e6d35089084205176e8063b84564512129c0670a97653c1c1d278db422e8aa1401454e64253fe2081c0706b981ea1499650a076b1119a5d04853fee61e14ff8e8220d0b9cc4d41213505c59428884607362e824e608c96062a01838176477029ac2a070348504cd90651032841e093521bbd7 ?_)) (b 87 (c 6 0xbc96a703853feeb0766ccd03a88192e9bbb01d4e2581f7d7e259425e5d210a2e64d208424b050302c9a410e4828e861351c421d9bd7 ?_) (b 99 (c 5 0x9e9f578b2934fad887974f82ea7cbb646ea2d625ce939a092ea24f34ff12ea241d721 ?_) (c 7 0x243e5909df72e8260c9e5c9464f04a9f5e5cb22e5c8d44b92ffbc4b25cdd8bb98b2115899ab13f35dba2e3a0b23f21ff4107e4134ff0bb9843058bb472e0881ea107d4e5d042ccb875cf5c846b859726a12ff9cc5c6bf5ac4996bae4962e0a1b42ca0cb85cd3fc11061fe9a6a411f87e178d0bb2e110dd7216b ?_)))))))
    all_goals decide +kernel
  have part19 : ClosedState 218 (0x2000000000000000000000023000800000000000000000000000000,0x2020200000fff222002020202000000000000000) := by
    refine (b 87 (c 7 0xc5392ac727e1fa250c8fe207ffc42f23f7301fff796d9c8fc3f1b02d48c5ff0bca3ca5914485e421130b2a77907c09a152909fbe84225ff2241439abd3201e5077fcf2b22380d6a2f1594aa205217d0b ?_) (b 136 (c 5 0x4344b6d1a64d4802231f476e658b58433b070571a1da1909a8352d838a2d67d0b ?_) (b 150 (c 7 0x42fa0f0394a6d0dc4690a1e0c2483179e23151070120f5912c474a853514421351d1449601119646a218d4b20258a1b6a5d074f3b106760ee945e09210b2760490a78fa3b1d3f1063ba502c761e851f4373b4f6b ?_) (c 7 0x12424683e236ebe5a66a0848c3e013f3b0fdfa1fd887edb4690b994ab559ac41346908fdac2136dac513f0b036311283962076b0e66afa0f8044676398fa65fe510046cfc510fdf42c038b6733f3bd19306c216b02436753b0370f9093c1c210db98a2d6279dc9835084f27e76059e442e659884163f6b7d20c3a1f848969e374ec0eff9db99adf4035ccecd607a9b153 ?_))))
    all_goals decide +kernel
  have part20 : ClosedState 218 (0x2000000000000000000000003000800000000000000000000000000,0x2020200020fff222002020202000000000000000) := by
    refine (b 165 (b 53 (b 129 (c 7 0x94ed0c1cc8321094560a760ac149c789d89c6d0e24699781f6643790bf4421b99e45b10816a4fa5593de27d10c8497053b1309c7d0ce94b3ea12c9cfb321e51242439cc424f2e1647801ffe0cb64212970ac7a1f479bae92c0d128085d3d5dad30f1f3cdda258f038d ?_) (b 164 (c 7 0xf75846e93abc81c039da0cc5590dd49d2750bc1c1d3f272094a0bad242473cbab74792388e16178984a5d09868393285159b4fc270da14b282fa04c46513b1f836987fb640517889d99e733f209082c3b047147e0e1781443890380e7e7d20939e85907208230325974b51a8ad3c256d998bcec4127b1 ?_) (b 171 (c 7 0x6b81e4f0d42f2d02a375cec0135c3f1fff73875bd72ba48ffc5d62ec9d905f4519d877fc1a9d8fc079d8d477fdf6cc02485661d3bb100f75749db74db4112c1ffedb469047e7a7d2709c768704aab4746b6c1a559f8661b36e6eebfcdbf9145b65d417d3147e2eaec226a7a03c1afa27b107 ?_) (c 7 0x1d422421f813ff5f9fbe48562760b51c1a1300d361b3f0700fff3b2108c1a0e6a08dd72113fa8b21f2e8381307109aa08850e9449e0d40a1a8175fac473ce98b2e64212a9c06db17d880a4309939d904162787410aedcc824e7e43a0cee1dac43d4a07a94850a6c8a7fd3c336d8f2263f27073d ?_)))) (b 89 (c 7 0xb03be8bb171d887c44b85a3414234bde576431b6fa6daac7ffcc5bb0773004160bc42e67d791762121b9c4814540f90dba0a31039f40ecea34bb056daac8651a5c85cc4ba6cbcba0290c0c54fc9d2c714b125c857489733ac2a78b982a97213f41 ?_) (b 87 (c 7 0x4102d9a740543a912c5dd1085a625b983ffe1d31a907c5e5d01bebc9a2434e8862f25e282f7d591d4869d5d470f2fa3b0c40a7d1d81882755d3f0a70b29de403597d2c4bd057a6cfff2305bef8aec3e859a4019e5f4fc7d4121db ?_) (b 81 (c 7 0x68fc07a423e1707d2cd40b8fc8415a68618b4de2058d22475178ac96251e4c51a7a3a894792197835434b530963e0840e8712d32a0f45a9621ae816cc964bc5127a58a6a15d4702e430291ff80a3b1a189f4ff44311e5a695210635646e9ad8f2970ddb ?_) (c 7 0x1050e29c1c82045b29783278e6b22e1e112ea44cb9e50d1a4b8386ac57b974e10bcba080e7e06965cc84166cd3a8d171f8e879058e9642102d4862470b9361a13cc3fc4bfec57907234070d0c3fc4bfec5790849fb6e6109424f07679f84193c0c1c29ff1cc7fb6d121417d ?_))))) (b 123 (c 6 0x2348ffa071128a422841e429a049cec41b0489a45590420b4d038f6d6a4db4485962c198b3e2af140f25f5c3ffeb11f214d27 ?_) (b 75 (c 6 0x11a8907d1c3eb84b53d470f6341c14d1d776620cdafae11e8384d22da89601ab12c2607a68f909a87beb90814c54c965f4db270b ?_) (b 63 (c 5 0xfff91535b64e36d1269fe4207d8845210783d519d7848a114d3fc840fb13b351b6bb2707 ?_) (c 7 0x89627f85a751f5aa38259e914848e861303a4e03a647fda83fa7a7ffa289214d094514d098796a27c85344d898d04c452383de409bada67a69a2909128d07801697581e3e429a0243a423c87aaec4d42f7d94c96036d84cc3791a4f31a01b779bfeab4683cd4bb07aa44e3be10ab357d13d88860245fa669476da34215489c2c8d2341efaa9353d07 ?_)))))
    all_goals decide +kernel
  exact (b 101 (b 147 part1 (b 153 part2 part3)) (b 97 (b 136 part4 part5) (b 85 (b 143 part6 part7) (b 77 (b 141 part8 (b 75 part9 part10)) (b 69 (b 91 part11 (b 79 part12 part13)) (b 61 (b 79 part14 part15) (b 141 part16 (b 149 part17 (b 157 part18 (b 125 part19 part20))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block5 : ClosedState 218 (0x2000000000000000000020001000800000000000000000000000000,0x2fff200000000000000000000000000) := by
  have part1 : ClosedState 218 (0x20000000000000000000a0001000800000000000000000000000000,0x2fff200000000000000000000000000) := by
    refine (b 143 (b 85 (c 6 0x13a033be74a8c69d0ec489c25318323949d32743a1605a373b03918a31e9d81e0c4a0b0e9a92a0b57872d18915 ?_) (b 73 (c 6 0x8ddc9e4adc87292023ff4eeb91a54e4b935833b08c161d170d41a4f0233954c09521a3a2783c4b834519 ?_) (c 7 0x68a374d2464ffeb8033190869eba4c38158d1d234a81d0331a7624e42e497fce495256645a926a17089b910a1c2a07390585c9c25cc746afbb122499d0f5661c3182c0d323dc506e13c2dd83d3706c3c18c9391a92ad7ff0c792721600ce46b563a324587fe4858e81d429c82e0e2409cb30776548e93211c18223b0e0ec4cf90e02e4439491d12f0f8a5dc485a4b594f19 ?_))) (b 153 (b 157 (c 6 0x42f9084e7a6026a4348e760e93c1e869a6b66bffbe42cdc8e3202c743c647fb7f2c1144bff7a213d02d2c242d97042160f376f ?_) (b 150 (c 7 0x106130ec53ae1dc2137090fb7e1b9d8fa1320ce4a68d9412bb8dc99657f89613cb1b9465909299538812229b93c3b737fc27fe9564d591c163a0e8de0c963202596373b32c6e323286497060746e3216076f ?_) (c 7 0xde37c986432897fce425ff078c8b8396502e45651c5cca47c94dae7214df44bfe22dfb252aca762288a76de7c8a76a11846a746a51999036ca7102dbc079882d2a3223ac3fc0b23c28321ea6960785251dc8d3cb4ba0c6eca724e96c160f192d ?_))) (b 148 (c 7 0x1bd583c9119122cb7e0198f4c26eac9d31868b8970f69a99c8c68925cc65a224e4c6061685a57819c8e8a82e7505c54fc3f024d3cb0358ce48b2947dd8ff3b637f81efc7d6f0731613950752289319142647193d ?_) (b 147 (c 7 0x23c5c0325c58e4e23e832f08e474ec129d496a6452995052178125da926454aad536710db784b4da99022a172f06e38a556a131e458245f960e54d2c151db7a786f0b115331e7122c55e67fa6f1bfc0e71b53d ?_) (b 173 (c 6 0x4717853472d5246438a98e22a264266e8642b56127a720771b9663a127a73921291c25008488e00dbc249e0e1bc3ac9030752c5a3213c0c5a0e808a852193d0b ?_) (b 88 (c 7 0xb224c67249055bc750540efb74c1a9272408b82e1662124e4161700d2ea240672762901a7a03173784da89623968e216ae85a4b594e9883bc52c84b1ed28fadae629cbda8f30b0061617009880b97b51d19 ?_) (b 83 (c 5 0x150945c150b9880e0b22417633914c2a176537978461705cf3699c42f6a8a1519 ?_) (b 93 (c 7 0xde93a6249c8ed13012526f5b0b08f25d87f858e4af4c804547481018162e4092d4c7a25a641a148351481530e407293d0a45e0c3d2485449d301c5b970b6f0d523dce5c15c90b09b16cb85ad806251ed591c169c92f61fe1a3b6a26502475308f1e2d408a81cc39b8740d6f492f ?_) (c 7 0xdfa614eac0e408a814c09dcf51ba672132dade290b0e6423b835f552291cc3d01ccb28b8633b37844804ed2481018dade2a72128b8076f4585c2cc43792240c991d4f4cfa0b62c77491701b1a89319c809a49387d656f0b0e5ae074ec4eca11df62c896f152f ?_)))))))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000002020001000800000000000000000000000000,0x80002fff200000000000000000000000000) := by
    refine (b 165 (b 127 (c 6 0x7a8325d3c529324c7464156448f0b1920eaff89f4b8c9d826416f071caff1995204aa2ac99bc76360641c226f4d ?_) (b 143 (c 6 0x55233b87b0a8ec9cdc01a788c557739da9fa0dd4c731d919382c0f3a084ecee1596f0ade1213e4e6e870dcaade1d90ac827fe12c64df62087fc642c42271d ?_) (b 159 (c 6 0x39054c7a08edc4f1bad89211da94411dc804ac7464b7062410312eb26eb606ca3523ade2707a322ad4c7a4e1e86dbc6f159d ?_) (b 207 (c 6 0x3b5a4b710818063a409da2b2363150ec3714ff89c5638998ad58073b0b4062ad98ab56118a8cbd8fc0dc65ec311513 ?_) (c 7 0x55398a655155cf8c28a995451699d036ee379686649379bac8aa3b0dc1be124955bc24532a92ad23a4a8aa367e3d8642d8c83ae7623dc88aa23dec6f1319712541bc98732b551b0c84c620d9f9049eac189b89d521ed526e4f1913a3f2707e4e4b772787e0449eacf6476e1d06e13412055662de2a0a504271da942b553f00173311bd0427208ecfc5515ab21 ?_))))) (b 147 (c 6 0x1ae498f4a423cde4c2a3d3b047ace2c223a0547b16427611e9607475594ca826ca7ff17fc24c7a53ff8bff0bae8b015f195054c482764d86d2a8ade0eb6e6f952712c4e0706d1f029155 ?_) (b 159 (b 89 (c 4 0x1c40d49694e93ade1d ?_) (b 157 (c 5 0x7a81a5c22269beb81a16c255618ae9b8065900843fea9111d194584d1dc9 ?_) (c 7 0x1921dff5ceaff841a04128a2cc98f4a49f5298a5d2ca2a787a453c475587f9348d4f6e6e2d92f62044b1cdff01ff3dca3fea44b089022308e4db84d36ff08cb2e658964232f724d808e8062c8acf4346477068dc07359481bce91cb6520d198b22c6e94a7c1fff1d4a3fc0200d89b8b900d48e896595b16e2c645b0f641852d82a4137c5ffd70568a3bc285641371a4b62919716f ?_))) (b 135 (c 7 0x64874730e83a36760e926460d08cb2520e9b93eb72c47454640a6cc243ab52f4018515ce8324e8da38564b0cc041b0c8ec9ead54510a42477b509c52b2e206f6271038c962073b1349d2437134a20a934153ac9e2ce8b61d674d70cecc294e4a839d9525b370906411c5214320892cec26d43b818a22d0263c566eb21d6f ?_) (b 87 (c 6 0x106193feaa1938b4904dc0cb4c08ee23138b125aa8ec5d3ba0c9da6dc0a7fd251676271abfe43fe3b2453554840c989342deb8125d3b9da0b78aac94a922326f1d ?_) (b 143 (c 5 0x42aac913e83279389722320c8324e6f411bcf35507 ?_) (c 7 0x1ccab0dffa4a5484b6191bc1c4a9d8465112cf4651c155abfe76e6288c6aa01d445e92139e9676a3224c6654341e8c89c68a49d9bc0cd8a444f56148d3aa21ff07b160388dbc1b9a6ac1a9276423881d6d04044061949ab0213b098f6aff49b46ea81e86aac51471901dffb708c651c82d506ca9c4118cb58438ca54341938d593b48438cb4851024f4651c47fd07c9 ?_)))))))
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000000080020001000800000000000000000000000000,0x2080002fff200000000000000000000000000) := by
    refine (b 93 (b 88 (c 6 0x5dce8748328ae8837d439ac9d2ee28385e9b8a41a2d0b11ac82d22b13fc752cc52594e155971 ?_) (b 99 (c 6 0x163d591f47d1ecfae87b32196ec03328d49f40ddbe87a651ac3c183d9921c8a1acf8cd743dcb8450b6a5221cdc520b9d ?_) (b 149 (c 5 0x1ee1c99428543abdacbe8697dbb126b24529024b2498125921ffe3166c3fc59bb83 ?_) (b 134 (c 5 0x24b243a7cc6ff05589ff52bb8106b528a2281645c92d1d0b28a9929 ?_) (b 159 (c 6 0x21c74151eb8c9db0ff3716834ab114dd06348d6c3fc578eba9181e0688e3c29ab0ab35189b9440328cbd87f88a237559 ?_) (c 7 0x268f7630e58be90eb31a54c3fa9ace04b30d1d07bd61eb285b62520fb7a3f929b87a2d409eca47d1487436446306a6424bea1dec24c3ac5660d80e45a42292594d45355a7453912cc03916908acab3351d26c512eff1a4654da2deca37a269a961fecb638323 ?_)))))) (b 101 (c 7 0x4f3f46cc6df2b5a83aa20d8bca296165d4f62786c5477278752da41089e37e38d3588f63a889f6b9232744d6d216a9efaf60e0c51f02073f0b5fc0a2d635d590a1c8c0e118e8a4d429245fc1518b49f44f0771 ?_) (b 149 (c 4 0x6cf606dadba160d8d60f0b3dac9929907 ?_) (b 99 (c 6 0x84d7468ee1e7b144850e0d6501b6a0186e77115113a5d7d06999be68a7c07a69a04974d52477e8aec931e896a2336529 ?_) (b 134 (c 7 0xa86b353fa287f0a8e964b402a3a212b188482aa24d14609214389a3a6a3e83a1ad5a1c24368a06b92ab1d06d64b4268489a4606dec7b07bf8fc7604518548c5a00cfd8b029e761e8356b32a28f6452d29 ?_) (b 159 (c 5 0x8564dc29854ac8c1a32595162054dfc4f85b92ca7b08a121b7f5929 ?_) (c 7 0x6f9a9ed947b490cc494f90bf8fe134253237911ec367d1fcdf7e044d135dc1b3e85e426e5a0ed527d14aa6587fef9a9b8362c7b2443353409f8169eb29a96240a9809d31a9ebf9492a0454524b702aa226ca2fa8709657b0844f86ede543328b29f841d09dc9e0949350ac3e958481b9580d4c2a7e048127d3b35856a649358b23 ?_)))))))
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000000030001000800000000000000000000000000,0x82080002fff200000000000000000000000000) := by
    refine (b 91 (b 143 (c 5 0x1cc71bf8de7e353b0e76237971ff2227d2d242c646f15 ?_) (b 148 (c 4 0x1061a1320c26b60f0f4da0239938260115 ?_) (c 7 0xdd3f91a0b151fcec3f8ec062a9fb98fe7d153102cc63d11916235d0d22a651d81823314a9f852970ace3956501091cc0b42974241702191718582e1aab651d958d8292ab99fcab079d895ab059bc07988df56490965350d26a1e9ee3d1699bfe6b52587f9d5bc35010b02e65a937ad8166f459a4545a82e46590302c04b53d12a2b0b35ab19 ?_))) (b 85 (b 143 (c 6 0x9231924ec0d558c8fc35909a86b2195002fe031a43240bf9886a03205fd253a16349040b6b016956b7f27 ?_) (b 175 (c 6 0x965aa484b3b0a9c5a4411dc826b1b1ac82709d594242c3d06fc275091986e3d4f3f0ca4610995c4234b0d6b6694e859a8352316459fe4f0116cd2357119 ?_) (b 127 (c 6 0x3d413e92e651900c0227314e859017f195c401265643f8f48424e26a1680cb20f50456ba9d0d40f320c41c2b1eb5856827f092d53a5d4f0b ?_) (c 7 0x4a89c1184975043d0080e6a2609cc4fc07a59c56c1bca9044b38a44fc0113118a8038486d2b7a6b1383484ad52462821a898ca0706f84ea1ea08fe3b48a78626a7e4200cc635cbff00e1259b506e6427038e235169bae8ea03a791e8203cc9f87d0d848e13a8493dfc34818f4023241911163593e556a1226c24d4b541490b ?_)))) (b 79 (b 143 (c 5 0x69f233f94b6e0d5265499628fc9c3f1aaacd6aa0354923718eb2a76557d ?_) (b 83 (c 6 0x1fe2ca5552940e52911c48b3f98a442c1fa46dcabfa059cc0e41329fc7f350d0ca6241ab ?_) (b 153 (c 6 0x612410b53203771b8fe05b0be318c78556b07c3849480309558418b07aacdc058483c41ab774905c8216a12927f3b3288b097d0d ?_) (b 73 (c 6 0xa5b214b2887fdc20738c59fee1038187118bb88c52ea1dd242b0ea2e139a019d6053c01a48936e6541 ?_) (c 7 0x40cd80c650719465f1e13a8e2230687697329aca6d42910ffb84ea7f0a5a48b69b8cea165622c034923068e18f43a04a5cc7f1fca8522341652a98b1ac4b009dbf87f08cb406769207eee37069ddb895b7149fc9c0ae2c76ee458ecdc1a4394b2a082e12e02030900cfeb25d104627e760c51a2e7f1faa87e5d274f ?_))))) (b 67 (c 7 0x11a1d89c33564684c3c2ca78251a1320ad881194589c2c1d89c329f2305a688213a68a5651b0bb0a3b0d95eb209d4ed7b0ff26c18c841779f21502059fcac5281e04138a0989cb27a9e1a3580d1a0c8d66509126121beb244626b45b985832bf8966a121e0cad94832248a43c590cad8133702e0415a64dc71813114b9816314d0b26e8120e6407090d7d ?_) (b 73 (b 127 (c 6 0x314ba14ac9b8364d1338a5d2c8dc660c6d168aa8b9d2e86d491c40f038a594f0362e27d3836b20709 ?_) (c 7 0x116ef0553c590b3565a2b06e64060b99425dc2f3fc25265d991682e566e09cac03773305a03830ad3203779f09c4d04bb84ea70381571174f813c53e26a7c990198c1932234a93435130257a166e13417034fa7c08068b0780eb60b26bba493e810c51a0b730ec3c195b29 ?_)) (b 97 (c 7 0x12c35158d82b1e92dac24090f2949e5aa581e279687e0f4b854c85a0302c1e1fff4f1656a258fff8ccb816f8c87fc59ffca16797841fd16d6a932858d6e625ad8b206bc627fe31650fcd13c7ffc263c590fd2c4b834280c974f0da64a524d3220a5cb80c667c038cc080e048691a075b0e2124f0f33 ?_) (c 7 0x12e762708b83629daa4249a16d8a3741b2aa48d358dcec0b271b18a325b16c6c19a90a7fd16350d9d836ca14a33064f9ff106c060b458765b3586c5c1b1dd3883008db29b29732a7c7f1b27b7 ?_)))))))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000010020001000800080000000000000000000000,0x82090002fff200000000000000000000000000) := by
    refine (b 144 (c 6 0xaad21bce9189c09368993a1b8a60ca32711968a30d423266e18cdc5a158502a6e0d830b72b08968265c08ef4ac12116d8f01a52088a46aee7a28df427932a946851551 ?_) (b 89 (c 6 0x164360d9f68decffba06d2af6ca205b6bc4d0881cb7eac9a693d8b8f647462998e947ab2adc40d5954fc7d2abdb6b99fa7b036f7560d8687b3fc0a0c496d4d3b ?_) (b 84 (c 6 0x1e80c8f4b95a0c153d934b42d1e868eabb3d8549a47a3452772d1672e850d1128c7b518563ca21cb7c7e56a523 ?_) (b 124 (c 7 0x659a04e8d95520683cec51df866dc35189c8133b1f851390d2d86a024357e7216c8bdbe916390c8563dc0d882509429b502377d530c5091b9d837fe3727d180d63a59312ab93b0e6d5ff173d98c9139190edbd342d0fc631e1895723464599634547b29c249e1ee35b48d1555 ?_) (c 7 0xb57a15b1a5c3195a4c0697811487a14c08b60c1c9560494055adfe620d54dbeca2e80c978536ff378f2048516c7895dc149f6dc35192a96e19154e63c8306c332eca1a328066dfe350d4062ba7130ac7a28bd839735d864f7564d0f454530873bb714e6acc698d810a4ee0ac7869498d2d1cc320bac4397d650d11 ?_)))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000010020001000800000000000000000000000000,0x82090002fff200080000000000000000000000) := by
    refine (b 85 (b 84 (c 6 0x932ebd96c2a126f65b0a9b88ca3555100271139b958410a96c9a6e7a1c4574e9301ce212110566eee06004e2113711834ee5a1b8b42d4d97 ?_) (b 140 (c 6 0xa9b8b7ec1506cb86e6d0fc6b764f1540672460fe6e4fa336a5c9c4125c9c22e23d8aa2ac2a88f45a3d8a46e150307 ?_) (c 7 0x22231ec9c7b268541526c0834034c4349b834aa93be01a9827220e0a83c070a9b8aa1ae20f4a7ab37012ec9e28838c60d3918dc4cbff559a8aa634d2309024724d056440db31341a2d071fd8a4e010e43513004729a473a0444e710d18a22137149e0426a7604a2476a1e8ac18c78f41c28d5a440432d59392302145075691233f ?_))) (b 157 (b 100 (c 5 0x10a3d168a6111c42356b5c5006857d068aa5ab21d804e21709 ?_) (c 7 0x1c9342b63afe74ba0c848320713ac8ba0c954244d9d25ff01eb67b1384e23174b243ff8dfe1ec24ba11944545d2705564e409ce8f6ba0e3180535f401df4dc42ce8fab203a8c32ba268760e120609834f4634e80e4d372d14b6a9d4398a1b0306188b30601e952a1328be83d0700964e21a38c096ac52caed3e4e964ba064e62964ba6d02a063509234f ?_)) (b 169 (c 7 0x9eaa01a043c76974dc9d09c08b4062a2dce52a0b8c95534030c4fc3f2e8fb022b2040c172d7b07e19370184c775513a3d01c1b98e2f7560e64e1e9d9b8b4fb0304f470228cb37a418505d022d970f29 ?_) (b 175 (b 97 (c 7 0x7e350c82b3716988a52b390813f1c8645c030986ea52300613176888c9839173d14b1e6b0988d55944bc780c7213119028511b10c4721111a049d2d06a467d88818227b660fc563d1c9b80d0204d0b7639112d54a46a61f9a42634ce86e2d0b65d54047b1f811b983cfefd2a102e60f3f23c53037b39270dc2c9b9034b7a1aaa806131664ca6559771 ?_) (c 6 0x599c415158b85e132706b1e510114c9d1781059373b8b804b43b098aa6293bb83ece8b804e22684cd29d274f0d ?_)) (b 127 (c 7 0xfaa905cecb325dc4a4ee4b8b61314cee0c1104bbda92e830f406ee1e8ac24a52960cef6ab20c4e28d1cc282e71970a617311e9c51b06ba048a3061c99432ade15dc5c8b3b8a6cc8b20ceea2139ea054e74296282e45d9ce897031eac8a5018f60d767ca51c40c230bb141271b509cc523314122f3a2c5ca2e0980c1ce25293ae8031e849449f97594f ?_) (b 97 (c 7 0xfa11aa82e558d05623313f0ad1a092e9064681012721cd98465308c7e7252846359435070dd02e37ef61cb4daa169893ad53d8383f37194f6d509235b0d49743b287e4e46b885338ae8064681e304e2353310f ?_) (c 6 0xe2122d2880c299340cdb06318ba41004fc3c2a839c56c1db556c5c4134cd2320bbff23fc9cdf1c8b8069d1fb18a8723f4d3705c1226ac916010b9f8b25aee01f4c724e98c5c173f81 ?_)))))))
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000000000020401000800000000000000000000000000,0x92090002fff200000000000000000000000000) := by
    refine (b 143 (b 85 (c 6 0xa2d71461cda4882e5c2a6b0a3fad73b00c76392a8720b490e9189b0b4a82a3b032aa589623210a37fdd099c51fbfb593936250aa4a620d10a12554907 ?_) (b 79 (c 7 0x2e246647efe0b8e81a9131491693725e645106bf9561286ffca8fe926ca441a4b8487e094f033b00708d2ad26e9901f2a49033b00c3a2efa1192453fe4fa84466b819d61411cd86ceb7a5298dfe694c8a846766b2b55 ?_) (c 7 0x4b8660c0e1111b323fce89f6a4e0237b6e0b9fd2b9ab10c5624b858c832232892d54bb1d684da111d6947f07e7357ba4aae4317f3b271d01c071dd064f2708c224b039fcec0755870724e0b1d4905c4e1b80d32721a4ec172a05c166e2740d3c649d00c3937278c99a4b039d82d24468b81731248c8e8464b03aa84e070d7d ?_))) (b 147 (c 7 0x12c07691e85eec690a85d6615b1d2c743b90a540f378229b212f91096ca1110896274f08c390b510e6d4932a8d84b3d0477dfff72a2f09c0bbe86d9472952a8e92a1497c8d58394892c2e0a85c84ec0aa582ae2de5b8fe3b21379384e6f1d04f2137b885c6f1d5531 ?_) (b 163 (b 149 (c 6 0x39349b8c9447d06a780d054dc64421b0559adf3206efa2e349fd546b15439ed4c8a81c157f6f09 ?_) (c 7 0x970753c5f3e25c65945111244963ae996a2e074652a992640ede160b88c550b848170b1d0342f6a05d59c9293a6f14e0c233a956a63a1d82a0b232141e960709064272b1b2d4a62702c8c0e9e06019fc3e88c2e3a4b8067f730ea78bc3a9280c26d41505c46d66f9d00c5b32c604e421d7f0b41c99398d ?_)) (b 138 (c 6 0xec8719250533b8d1242cf43fc6826785242c322ad7ea655392514c19ab3d270ee5349071180cc98171e2d31c4212c52901909496f71 ?_) (b 173 (c 6 0xfa291d852379d929fc1cbe8a5c47a02cd25202dbd24371bc5326128ad6afa1a258e8c8717d0fa1a560e8c8d8324902c492b2d3f812e23d4f0f60705929fc0b3d2f ?_) (b 128 (c 5 0x2ce49c0e4a0382c0913a3a4efec60a5fc03e883c96340e888531113068d216073d ?_) (b 158 (c 7 0x522452d8c231bc2c0c378584cf4170892c170b251cc157d016fadee24f82427c50b3fd61fe39492acab25ff3eaec1a52488e2134906b780bab2ae7413491d19029279d136972d14a3b27118186474030903a4e7a149bdc4118764e3ae507412a57d09c37153c270e8e26f910b6341392c2e5232909bc2c394ea34ab711ac44d35f9fd229d270d1b ?_) (c 6 0x2917059d4ab0693a167207122169d0300d2d365f924067f630a41a133d1f60efacf9d4a60467e6d3a148358cd316a48871ca74a44948b79560d08d57462492e3c74940d3d19 ?_))))))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x2000000000000000000420001000800000000000000000000000000,0x92090402fff200000000000000000000000000) := by
    refine (b 91 (b 85 (c 6 0x9c4d0d8be456659bb8345928c5e650abb8342c0b0643423ead45ec041526a58357b059440b4d23 ?_) (b 157 (c 5 0xab170bc04357b469341900c9c2c0b278150105a88166a4d77 ?_) (b 76 (c 6 0x313945b28b8523b3d3e954172a8344b42958d81a0682e5cbc854ba7817c89f4340b2302a46623208c22953b2a9460d194d ?_) (c 7 0x730abe87b189dbf82b72234f746970aaa8520d0892c640ac682c3b0b82cab2f1f4d46c0d5982a02159182d4402e953bb72ad5a682e23148ffba3d934ec2a9f9a0cb4ab70f6f45c653e8881759012746a0b80435c72782e4a80d5988971a1942e19ab05cc42ca40dc782e191f4323522ff7ba34445cac85c5d190b02bf58f010def ?_)))) (b 85 (b 140 (c 5 0x20c416d072322f1a888c6274e8d492489883823391a8ddc40d0f4a42f370b ?_) (c 7 0x54dc520d00946268c9185e4d0b0441177118dc0d190c405809c4466a059c446a346034642306a8545f471154ca6a191b0440e0a8f46e165e0346e27df07a73224885a6cc8b6211340b0707a164e2ab8868a7418893c6b32856848f14990193e3b1108c26cc86d08bd55249365c089c40c5693017363e88a4c712bbd3759 ?_)) (b 79 (b 140 (c 5 0x6c0caa6d4c81b8528e5ca455d28bc49358302e0b2f0d9b80d7d139540d3b4f ?_) (b 70 (c 6 0x2c4ce6988965949023320d81956ac651d9567c0b1fd04362f1c544a499044a3fd3e4cf786842a886d54b629e94da113b23 ?_) (c 7 0x8372a7e152e522a8fb6e429d9193e0882d7a7d7714852ab0c52416a23b8a41498834e20b119a8520d11a8d18460d148d8559c80e92763baaa6cc81a927562c035449b0a06d18dd5493337853e06c5d940d46aabf82e555b1dc9a41124232693c1b9a5093fbe0dc23b93e5c11373b59 ?_))) (b 157 (c 6 0x2659a0c8d49b3e018079a9f4f023562880c6a05a6cc8028d269ee743daa80d65dc3d938642a0b80e82bd2aac86a2f15ae80e179d37 ?_) (b 73 (b 106 (c 6 0x24c2217ae97a559d3dc2f9910aa5412aac851af4649e620889cac5ebb3e4e992550222b0d3d87b9b73dddeac8b2115def22caa3bcd ?_) (c 7 0x28b84590066a2f9929422a34639a4d8a077ffbd6201a74c528ff65a1144453f0a5281999319d89a064ca74bb0a1113f3263018ab691e90a7117a50bc44a4a54f8440bd2876225201a644d9f23318311e51fecd4fa78a3594c87b594c87ffe3c419f1643ffe9d2842332157340366aca740b0c7faf4ab335600d644d999f3177 ?_)) (b 97 (b 101 (c 6 0x4b0b85e510d8caa3b8ff06fcc4f1786e7c347b1463741650c4ecd61b06c3146b9836f66b564b8dc96235b ?_) (c 7 0x119c8172a7f388d2d15985672711a6827bbf488ca034ace44f71ab09468c7bcc3556458bb1e2ecf83227b88aead6cc435208642c5c4f6284127dc7fe68bac521564fb4b96667bc4bcc80cc541d28babd3bd64deac1793c32855d4cb167e4c2f2886e8220835231a0bca22c8c86906ac252e88356910b3d ?_)) (c 7 0x5d2ed9aef5905eba31cedb8179d0aa36a3591541b5b882ca4e009dd5bb817269d88bcdab01fff1917499167b1e3288bcd5b9df7c182f5d06e742b51ac81a8c86d4635988b801ae8c86e4c7a2f26c182f3d26955de7c5be2964c52cf784e599f4f ?_)))))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x2000000000000000000020081000800000000000000000000000000,0x92490402fff200000000000000000000000000) := by
    refine (b 166 (b 150 (c 6 0x372fcda038500c250421064122e71142120e064dd4a2ee0c25642ca668c5e09773502499072cc06ab71b506ec53b83816772751 ?_) (b 138 (c 7 0x1253a378885611ce93882a55a8388b139bf840793064926f45be858a308b7c839745a4877a1458dc2c5305cd88b0b39012e4768b07ffdbc099d9bc3f9d82cdfc2920060c651bc3a16a5239301c2b0b69116190b08c43461081e95f4d46537cec0b272a8220b358d ?_) (b 146 (c 7 0x833fa94329c4a516119d9be8c2dcec4e653e87aa40bab2acb2de823daacfb2481c2482699510677090268ed4092096a0bab3108c2137a08de8b2a85c0b908dbfcb2761242964766d7d2b1c6ab352adc4173ec2e6a162ada8c4b51a82c2e56363f856169120d3f2624dbd246d177f849355ae4865ccff52ad74ffc1585ad7ec5924a0be9561d5519 ?_) (b 158 (c 7 0x6dfb2346a710044e1a804ec271900522b22cb8929b8ba0b9d9468519274badaa13be5817489281b9906c74049f0d905765c3708c16607f9c8446a2acda2c0400908032224b883a35172509 ?_) (c 7 0x3ffa825c47112a322f2e9c9fc94178472bfc04a48c4e3be9b010ca46710531df51d809a822170440e5e088d47482c65282cfe950464a774dda80e575c46925319884a634dda8c8df49349c43765a9832b16a8aba33b011bc3619633599 ?_))))) (b 163 (b 158 (c 7 0x1c49d09d65fc53d32085c010b02c262c9749fec04a141fde5b9f5240bd1964770e50b3411508e21356f32906eb220ae9084a5d4c9b4a1039f23378720b27505dc190b9dc17fb119f6230b4f0a6aa4d0050455aa934e4d2179b ?_) (b 146 (c 7 0x982ca2ba9d174240b6f8a65dfbab016695d1a417962c9da991dc1fc8823b1a9c21756460d802760777274b22082f13fc6293964632c85fd9dc4ec282546469e2982c0e42833325282db5a46d419b ?_) (c 7 0x5504b7b061a8043b5d2114cba627f929b81afda9bb8fa6f9a8642a8c92cd8a35a8c9469ac6298a70e0d54c0bed0d4163799fb0d5660b00dc7f86a01231fc4601046fb33361f652cd9a805f4aa4ddf51 ?_))) (b 169 (c 7 0x12e4a9a3f93619b51539bfe0c878323bab4d030c6beff089c49571fe318642c26164ba320b27215260cac86c761a4649c9911aa3b8ff0929016364d27d0e323a461a413324a84c045e1181cd8ba059b80b010909d6a0b034f26406b11052449692a84a9aee562e3fc2b253700c2f9f7713441ab178124aa51569ab5179049e6c690b3d ?_) (b 160 (b 150 (c 6 0x50894d65ad2869b8ff3794a2e12a977c1c990184c04ab18bfea6016905e555320ce93835ab59ad5c41d116a2fb594c916122f0b ?_) (b 158 (c 6 0x8537049280c135887f3b35904843fca95672ca0220ac46f210c8033fa98069d7d65111ec694a808370111254d2a64e3f924688089555c4693d446062517 ?_) (c 7 0x6e6f4d3e954230089a55dfa318dffc211824b29d55164279d7d850de3526838fedf059386a478a42904249a4ff2a2aa0848633f8885e743681f0a00b7b498d34712ac5ed40c0b155cd2a2c5bc761d8b9a94a08a8825f400fedf4aa171b06afa550b8c8c635b599 ?_))) (b 88 (c 5 0x1740214417a3f905dfc8b07d28a69d41144199520858181d81939c42e562893e8b0b3d ?_) (c 7 0xc4ff0d404c65d03d569d0d2b2ab3510654014d0306959353d04f2a132b053df1e838f6072722c2c536f8ac05440937cd434a75049a0b02532ab35032741606416064d535a8d402a2288d49b965e84d3a032a904591c464191d85c9cdc41024da6a42564622d4437d1904d435031046a56288ac82a34d0ac7a5e0184516170977 ?_))))))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000000000020001000800000000000000000000000000,0x92490482fff200000000000000000000000000) := by
    refine (b 157 (b 85 (c 7 0x1f465038c832517106efa19010f6562639506067100407361c4ac964181ac96aabc54100c6e12e6d056a9900f32389ba8858f97b20932b369933e2210b106acd4036e86b29ffbf314136e00d33bae50d6d4ec0ca8e6411096327c76355518c19d39d4d ?_) (b 79 (c 6 0x124a4f8d574020d664c69f4d2a4a50e68d34820f03f940cb73653e760d42409a365170d42e2516faa5b0b46c582893ce42e7613270008a9c95ad48d5101d3ca5099a80e354d55 ?_) (b 67 (c 7 0x6a1594497fc35458b2062689c1e4bfe620ca2caa271df28b64d3983df42d8069a7627772744d2ec6482a3031764d1900cca7627990c6033b4b8310441e50e60f1926904c426cc92e0e7c411aa7c3b8b4f ?_) (c 6 0xf05a0c8b4f2688bbf28ff0d4070300c6dcd4f00d324d264da4bef831342a6e624793c5120934153ba0cc7bff4cd22caa2681bb916cd4fbb274195d064062ca58769b064f9f ?_)))) (b 85 (c 7 0x3d82e4cee02cd43641e12a87e1f9a4d4837e4985441250044a729d00c7e16019947219713ecd6acfa3d8d49d0fc2c6b563a06c821a82c82a7c27d1f43651099055406f1e99013958a07562a00c4f569b36016b5099902c0982ce4040a9c865c4ac3f4b0189927464013b2b25825ff4f9d82c4f19034d91 ?_) (b 79 (b 91 (c 6 0x31719d855516501662bf730a88b2a85dcc2a2a85d96ac0d6ac16e65b9d85405a8b2e694e039f ?_) (b 97 (c 6 0x1813651ca0882361944c7343d19aced348ab560c51a3f6534a8c831e3ecd9d848071d96fbc711d96f84712dc98698d5551 ?_) (c 7 0x2342e8b1389a695504d32030b91b162680d1aaa45aa46b46bdd57cfbc348caef66dfa55f44fe1004062a1c9c45c4e0d416a6930bc58691b018d5563c1146894065bbbce43f954591616ecd0920ae8045d948b018d41576a793436aa0db349eac52ba41b65550b89c251547606178b871b476554c8aa99039f ?_))) (b 67 (b 91 (c 6 0x2c249e048aa2b03008c855015126cca551882e932ad59a84b0182ed3ff31559776232554d ?_) (c 7 0x4c9b8c91676b626464ca6b0f20c094f730ab71fef34d174b29924caaa22ca58138ba4ca228deac9b86e990415939c2a654497c2126bd371f54496b203cf6ca29b8cc8fa8b329c5ce8c488ec8b2a8eff8aae22995595f4209968c8b299a4ecaa6be10e2b23d96476ca6b930929 ?_)) (b 91 (c 7 0x122bf288d4b10f012e6655b24462160080c54651cf85622caa972272aa68ca2a054046a5100532514d19ab156079dc5893a50a82a07aad2a9a776e0aaa82a558d82a0b5165cd1324ba712d324de14184f4b039f ?_) (b 97 (b 76 (c 4 0x146062c974acdc31a3d366b324b ?_) (b 175 (c 6 0x11eba0c4ad1e021377e563503171cc1639095ec821cb48ba3980936062fc2265ac3647ad86a1b18a47364c194766b2b091c52c5b032ece63b3755 ?_) (b 193 (c 6 0x16c1e728a6172af781e5bcd09ff8165b77e315416359dfaa0b5b1a43cc40bbd83c07f79885518f781bef8fe39b ?_) (b 166 (c 7 0x174a2058192d324ea34baff7102fe2161242a646b09cd05caa71177f8b6ee4985cabca3886a821346ddf786e034c81695728323bef02ddd7dfe13222348d5bd307871352083f6538a8bddf83f374c82450fd95413decd1326a3f0d2550bf7eaad83c458ffbd9a710b31 ?_) (c 6 0xf60f058125b07812166205cd8020300c5d15eaad9321600a34e2030f099012b02c0c97222880496039bef ?_))))) (c 6 0x22caa28a64ba36a64aaee4c9b60c834b16c2be7de0556c160f1b431849b7353c0f0a954de3c26ce8567e9905574a125b2c0c8eda49a07064f9f ?_)))))))
    all_goals decide +kernel
  exact (b 139 part1 (b 145 part2 (b 151 part3 (b 136 part4 (b 148 (b 91 part5 part6) (b 130 part7 (b 142 part8 (b 127 part9 part10))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block6 : ClosedState 218 (0x2000000000000000000000001000800000000000000000000000000,0x20002fff200000000000000000000000000) := by
  have part1 : ClosedState 218 (0x2000000000000000002008001000802000000000000000000000000,0x20002fff200000000000000000000000000) := by
    refine (b 153 (c 6 0x133f926059e55ea42e2596608f59e55c8f2596606131705a4a708184e4c97076700703670650cfe8a5588a032588ceb1fb355 ?_) (b 63 (c 7 0x34a755dca1728d4a4e02d64d72709cf22995c82b3c2457f0d64e15b03fc66022da7825ff359645c590111f48ed5421d3eae4512d5564462b915e42b1786c5cf71787fc94b8140c9d9c3319cdbfc4ebac834667579384e9623b70bc6717228c9c2450143309551655c0cc28b34a555171 ?_) (b 101 (c 5 0x25897d60bcdbfcb22e271adc4bb33aa4716b05 ?_) (b 149 (c 6 0x499988a932b8ae8ea2529644b472b0ac3315c98568a570af0a3752add4464873388e9d6b05 ?_) (b 136 (c 5 0x85032755c2c89d5c1b0282e1206ce0c8f2ae0c9640dbc2b7f ?_) (c 7 0x2380c4a6904e0601a9a08819d218ac13a0864192d250644c59138f2111928c5a43158d81c98c51b02cce8200837c256510dea241e5072b348a77ac16209788ea219c6c32708042cad64871fdac2b074e4de364eae02cd25b02ffe8806130bf259c1905ec65ba1c7606ce362e026d235c9bf952327ba7c7609f08c5112589d5dbc13ab8f227e16705 ?_))))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000002008001000800080000000000000000000000,0x20002fff202000000000000000000000000) := by
    refine (b 89 (c 7 0xceda1c924ec2b36a868c0182815ff6bbf8936e552f7300b7f05ce4ac5e0adb5bcbb028bd546c01d184a2b050de063666014e4aa6f1d83667a515c0746a22046605295776e6f3916b369d31ca93e92296f49ea367036daa3554d ?_) (b 139 (c 6 0x37f5545573a01a19465a9246686ab952ac864a2895c4a033b1444acdab89557251b47639036f02a324d80c467f6f4b12aae0298a364dca93c0c0888c6544034b67 ?_) (b 85 (c 6 0x1191e2d011fc063f95936a60a91e0a24c0a581ca3c94569b950980856eb23c905a726d00c5e572b0ac2647978088c15bb88d2e4493178c69d4d0bd6402230e51e7f4b0b ?_) (b 81 (c 4 0x464b0562d1125bf952d11466a1b6717 ?_) (b 77 (c 6 0xd238cd362d04c063ba688a6a2f0721a1cc09146c5cbd3149f3e1b06a2eee054b13f4e550b82e551b012742e550985a4a4b23 ?_) (c 7 0x119560e455472e9f0d93e019c946d2c64b928d2c39b1a8b86e2b0ad5c68a54a7924e8ac9d4d0b112f46385cf8110b054b23c5a27c55479212d0d36160202625cdc90ac2cb14b23134c69b058a6019582eac6a491706b5206d5257a22a7b5568622a687f178088c972a0885e02239d9119 ?_))))))
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000000002008001000800002000000000000000000000,0x20002fff202080000000000000000000000) := by
    refine (b 147 (c 6 0x10a219e485f19505728f29ad4c963c84674bcff08958282f532591e862d4c766566a06e6a12788aa6b461e4226e0a4a2b80f2602aaa148a4b1b ?_) (b 84 (c 7 0x2895c5a15c794e063a54e06aa019a432b616a3caa5393c0e7c4d25a3ce93a8ac8206762895c0d03037fec4ff0300dc4ae6b128e20312959bce91e2b25a8c4b0518dfe3e0300f14018f15991fed66e1592d3e46260198a1a26e3c564b7710546192d3652e094f04e79250190c01dace855010589cacddfc571bee54f0315cb4574b8dc069f2b45 ?_) (b 77 (c 6 0x8242a686c27a9fc43624954d4111ad2c0e9a2777204aa3682502264a86e748c8111bc82704bb8a22d234516cd641022ae36350d0f34e3f84d2c4e1105 ?_) (b 161 (c 7 0x1ca203bb88c072d58b4e31444cd3cd3c08a2463228966913c81c2462d381cc581118c80224895e4f77711f8ca81c50a068fb50918aaa452b15437035114c225e365388c535a80e041b647fbb80e508464f14a320454163e249d4b8ff11044132aa4e9dc40e129a0d9c45eba4dd3e489d888a73715c132249e2bc8c5cf2705 ?_) (b 168 (c 7 0x96873c962cf05068b1192a8f20a0da909a931311509024109e9c7608d4a4cdc1913e9679138284a71158693e3b115085a16fba8ddc43104764a2b371f154262044c1f630ad148c133f87606220184a760f88d02260e099fd2c3f8ec44965e3fa1492457909 ?_) (b 98 (c 7 0x538acb6019fcec03850d2371f4d898552f4b041fecd5b3c59acf1316db2224b7110a1b9d8886e3ba701077fcc637c7ca22b370569b13d9145148c37478eac6019d8714dfb8051e2645071fd0a5718d24574579 ?_) (c 7 0x37068150a4f508c5d534902775b2f546190646d53a7e68da81c53dc4b13e2828980acd628a6c60c8238acd033b31426277f00a0d97509dd540d55d0ce204486f710f177cfe06019fc23c52b092660501cbc494d1fd8a112b25371f ?_)))))))
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000002008001000800000000000000000000000000,0x20002fff202082000000000000000000000) := by
    refine (b 101 (b 61 (c 6 0xf19528c513714f2ebb4f730d74e3719d3d34230478a1f371918a3277278bc237313d4e9b3e16e9c0690ff88d3c23539b829fe239f1b ?_) (b 127 (c 6 0xa366aec647308c6f141f5a8bc373e056e65b338d828d3b3f8bb8573b5485e71671cc36270059eed3c3b008a64e0f8069c1b1719c37ab7105 ?_) (c 7 0x13ecd62011d406e21cced526b0d8b95238b589e51acb38756b33a7ec52ca91d83267274ec0c175899cd53e1ba713c27819d5cc4f87ff8078bff52b12714e5b0913ac4133a8d4961b23164e90cb994ee909164595b09dcd3c9708db48ea774e29b9d2011ad2c2e2709c366b33d38297a1b2c9cc5b0caa5022313a7867a7059fbb ?_))) (b 141 (c 7 0x15792ed64035284cce9f051e4b29e2599af266acc185e1104c220280ac89e962c93bf3fa0de74c36f848062525da83e663513a6e8102cabc9d8f20ddb98a0c86edcdc593399e3b09926d7e133e28280b760d8cc3b058709667050dcf819b5164bc2c92a765403330d84a03418304c060cbfebf14b167136567da08cc7c0325da85a4b594f27 ?_) (b 77 (c 6 0x7911834439183485bb830362789e634d0dbb88e1c23bb03931bb93d34376e3b806694f0d170511d5b30ee6ee1de1d3d763b869380347044f276166944c4b9f1b4229f2705 ?_) (b 61 (c 7 0x13d4627ef5064f41274694eb886e723606c33a33727885970aabddc45a10eb4e372158aa34fa573176b15788c1b8a06b9802a71185e030d82fe9b52bc473aa7c5036e26d0093c1ba71f09c9f0bd3b99b84fce918345712837fe13033783191cf8a3f1c9241b1c85e3706a4b980d11e2bdce63254956cdffd1173b ?_) (b 89 (c 6 0x34814374192a39052ec03056902a4557ac414473a58839d1ff21c3898c98a190824dd708c640b3a0c8146ed7066eda5c4d721d76325d8dd34694e84c8a3b0549 ?_) (c 7 0xa9248172ddd9e40d03647fe2cd4dde287511c38b7760d035653c97018074a15ff19acfc52c898371f2ca3816fb889e4b33a549653a09b37fc93f2353c9d8281a26856ec230369d3c111cf94737ba1e9c1416eecdd0e4529c1446b33e4b83e599f094069f428aff8122ec366e8111e686e9fa99d2c50e26168941a8e4a92a79051e40e239d3b8319 ?_))))))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000002080001000800000000000000000000000000,0x28002fff200000000000000000000000000) := by
    refine (b 93 (b 91 (c 7 0xba131700524131511e2e0abf8e416ae0669f6d10d3dfc4d24b182c9b390313e4500a4a742f6312c08ae47c993406cd89eff16a2017ac9a0b1452a6a90c13f913c571bfebc511982e0a4d3b14e6e0922d2b920b9fcedcc2a5cc2a268b128084a4d4a9a9e89a4db9855160b4b ?_) (b 141 (c 6 0x524f29cdc1c9ba046d830dd0219ff498720652ce7192f164bb0d0c0a8983656d42d9481b068716c2ade1213cdc43139d124724985c146f00c96574f5b3f4544b0b1f ?_) (b 161 (c 3 0x4d814782a570b ?_) (b 71 (c 7 0x1772872e5bb0b3b910d9d2a7605c08e4a423069ccba5db959cb29e1c8b2294f14e13178b95c2a6f3e00c342a8b05b783913458c3134587ff85722cb92acbff3b1aee9260b8f99cb2e61b62cf5430b05 ?_) (b 131 (c 7 0x24c379c8ae6bba67837fecedd1bccea57bd88ce6e84f62722b9a85f14146eac7342053ced620a6f4d1d61b0e2154a9e2971414050b88e7c127345c0f829c91e1f35377319e72af009879a6f15 ?_) (c 7 0x2cc2e9b872e21a0a8142e0b8b255164d1345c1635d50a754ee86c172d4f40c1b528a2071e05c9a3e8f408667ac61a1179a8710ca45c4d397309d1e2eb1a940621922cdff1aacc93ba7317053b ?_)))))) (b 85 (c 7 0x254492689add0dffd7a6ce49d2753463350d458ce1d0340d108dfffc81bd60d8d457828863d951a89a2c14cb9656f745b10a2c3921a7434edfc1a8991618c069a1a769d0700c936ec581c2c15e9bf94d136547126c57fc3a627257bf95e03cac58a8ab5cca876c7369880e36153f ?_) (b 89 (c 7 0x1b93c42d70660626ae8e86d731d8babcff2c8a8987e1f3d6d4af4d82a6665ffda82a62265108691737c8ae161afe1c80b8edccbca397fe068282a0e8b81d359c4f23c3e1c89834bc0b0f4960a4fb52880e0d4d49126ff2a71 ?_) (b 77 (c 7 0x4813e27301a662fcbff15e97130e4ec3a9a6e9cc6c5c10c3676129516c8666014ed445b108dff8b605c346f74210344212a513c023b051456a390d8147eaba0654a5cdfc5b02f6a0f8a6ae66517f0b08f571344a09849e8ee3e2e02c5cfe732935085e2050d82c0e99840d78e8ed34362e0581436957f152549a2db98529d1b07 ?_) (b 149 (c 0 0x0 ?_) (b 97 (c 6 0x1b188145b4f1cc1c070b0c4024f0d9f93a21e396a51810160da1e3a061c04f1f941b63aca7862188d8d405fc10ecc21cbaddc8331aab869c8fe3f01c34014edbafe071395 ?_) (c 7 0x3a1b038fc52b84b69e02c14474e2a2181f018289a4321b916a3318dc82a0f92c4f0e9e8543bfe25ff050143a10ee53e044c0e6e44da25a8e53625434e86bf886e7068541f8dd0c431d06b98367387022121f855440d2f0fc2b721b8342e118dcfdcc862c05c87545a8b8e4a2860e65e2ba88d5fd161a4d2e53a1dff29c345990f5c4fb91705493b ?_)))))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000002000081000800002000000000000000000000,0xa8002fff200000000000000000000000000) := by
    refine (b 81 (c 6 0x1d0480616c669e3fc184a847f01590064159e6ac48c3d198bc12018e4036d3ba68d4820e65ff904010f9a882e94d21 ?_) (c 7 0x15a9888d2e31f136d24906d0c042308e7c0089da5fc0138c2a08fe724ba7c2da7c1436fe00d04370a1635b3c7f09e48da42a093e1342b59082cd41b0b5022e8240e141ca68066a2605ce8c54d0daa8383d2b8225d9f428190a0b7f07a49ee9ac1cb72df74d79a33ce5c44c64590b217ba66873660b191d ?_))
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000000002000081000800000000000000000000000000,0xa8002fff200002000000000000000000000) := by
    refine (b 89 (b 159 (c 5 0x3315d7397fe25e04da0127561fe56362e8bc149d0e9fc0ace219fc644313c0aba9271 ?_) (b 77 (c 6 0x12480a0f80a02e63b7f1929a2e398452e3b02a082eb9268a529416b1c6437f098c85e4107 ?_) (b 93 (c 7 0x7f0dbc481bb0e676a7b708c51ab23c7ce659e50fe3489e283e732cf28286e399640d362cbaa785a5b9cab73b008acdc21819d53d74179da04022b278ae0b3e216dc9725d8c5d033b2d4bafe3650d36971383 ?_) (c 7 0xcc2151268ab34a6981fe56559a4cc5c748cd3c1c2e89441d50984a3d056906c82105a54c233a174cd3a2054c236a2054d450dfc3653b4a85b7274b515c995429a09b41f01690950dfc4d2a83ca803511cdfc4f0ec14053f958b997fe734a935ac4f2883a48e60ac67aeaa318cc1c829d71 ?_)))) (b 99 (c 7 0x38a2f84716b22c848f0198d93fe1af45a41ecfa384c64812485c0191cba328b9f2dc4ea40ddb881953bc0cba1b28906972f29134d2471909a2d9ca727dcc2ed4a1d3cce179441242017bbd714ffa78846d5418b0e9e210daa841d91a8073e920c8d437161244101ff06f5c026e5e9348b09529060c8577673b ?_) (b 79 (c 7 0x3383a15ff1fc9767410021f7f171ffde9f3573053fefe716b292a8694d2349a561ff5d72521a8b65515ac8572e4d671714a6d13e85fcaa40a7c82522a8d51646086e60e824d5fc8b292a808ba41158d4394d173b ?_) (b 129 (b 77 (c 7 0xce28d1c65c46d2aec53f143a788f030da6c222ecbc1863691c82c2cb492a34a46e892d2534d81892397f07253a51f1e8dd34a6c0c22c61c8063ccc691d86e52332cc86711904a8d030fa3c7a136a00c445c92402322ec29b8129e3f82e5c058c9ba363a560865a0646929a8066309f92409cb4806393190ed2aa1d4d ?_) (b 65 (c 6 0x34301669b30060a8137cdff0149e69218746946ad9e2873b550694d59836ba433b391666e1d204975d3b49 ?_) (b 81 (c 6 0x64c7886fe1dff06312eab4acc26ad50f57fc9b2d50dfc0dd984a0faea18d29a724f9369fb7789b20a93721e87c252eda8c52ca7824364b829584a5d46999e2874d55 ?_) (c 7 0x7206c0ab6e231774b97f0d9a2c9ff3fc383fdcb45a5cc372d49b0653a7db97229164ba6e2ca7ad85d12934129a49b6e21ff05ffd11d19134cd5b94eaf49a7c65cca725ccc8d1fd1e865634daad8a74f35c74975b8701277164ee4f97731b55 ?_)))) (b 74 (c 7 0xd600bfb38e2508080271d717b8a9f06d6ea925d9c3e02288560b2d09ac9c55c1d64886161b87734e29203b939a074444722216bce697714d05a3a834f93e4c64489c9a433a44e346e91e808915880bfaa93e0c9dcaa3723025179ba5d433e4595e0c488c9928b7f1d013b ?_) (b 124 (c 6 0x1b0e806853d24907263213492931920b984d1ea4c644d1b6b07a821e92526328b1223205949ab38023934aa9264d0e439ebb3033939a2ac88aa8bb13b ?_) (b 84 (b 159 (c 6 0x17406827f670d9ace22458a1b80cad5c03389e8662d93190ac02478b049374f96c8e328ba9 ?_) (c 7 0xda1c65522c505ae6b0ca2d9c353f8ce194123a1c01824142be2853ca6e760ac823b374bcf87f294587a4d2b8cc18aa4105362917f07b66912b8ca78f89f190d9ac498caa474690f4642c4a5a43d16a1bf93e8e0c8f44d9c3492286fe169451c5713019572d28974dcec21b989e3227b959a9f3b550101339208e93727ad9268e326b71 ?_)) (c 6 0x38526d60e83b3e0e83b3e9a4fa49bad993191263209b586c9f1da914682af0ae36d60753eae1c9048e9a6cc98c816358b67 ?_))))))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x2000000000000000002000801000800000000000000000000000000,0xa8082fff200000000000000000000000000) := by
    refine (b 91 (b 153 (c 5 0x268ce0a761d9f80a0baab3c173b730862aa3f58864726e689a2e2580443237319 ?_) (c 7 0x87a23087d6036622c76598c808a80dff829346449151710c31218970298a2c86022afe5d83db7ab18a6cb71daa62c31cf4c6ea9b4b87b563255a4827430ec55fdcc24934ec26c9dcc76eb17001e9551d9bc540112c4beb11e480543003622b6632723faa44e6f05c4fb9aa8e64e0a09dcc2705d5ff2a4218ab79543b29953f ?_)) (b 97 (b 151 (c 5 0x5cade54ce2a8aa427e07a0271c319154ce0472464d41147b92323507 ?_) (c 7 0x1c3f9518ae4138d2fe3f0cb784e4ba927d26a3873381f07c2564574088865fe960b95c97ca760a01c8c8721ff5c8191d8d7747e0b89da4150ceb3883b051b8b8171aacd0d56960b8fc17432310c1d6c2b0dbfc023b5728c0c3f810fe57411d8ae1f04808e2b9811103f6f459fcec0eb65c80a023f9d8e27f818321 ?_)) (b 89 (b 103 (c 7 0x1b92c62c08ac013725fc83f810dc7c7a4b11076e12b8dc7c6d1b9e96a314b7507f8a6725c566e3d25d2e7cb512d75fe3d5abf8b267c315d022b390575ef31c9f83e08804f40f99c789296d28624972e67125d79fe597f0da114bf0a7d04971c5cc5daf151f72e53a0cdc37f74f8c926450f6ac339fe0c66ee09a313341e2a44432e0e47cba59113b03 ?_) (c 7 0x12e771dc7ffc2f1b86e2383150dc53fe1bba85e499bcbb98ee833747ffc01a690c11eca792f06e70e6f1347f0a988d7723f955cc73231cc9b037619c7ecd2b347fc81cd25da3ff0611410026e8166807063b8c5e241112f1bd9e170a8ec151d9030611394d21 ?_)) (b 85 (b 124 (c 6 0x1366a3c41c32725c9ac1ac255ea1414dbb0647e31a6c0e411041ffc73c65781eec540395e6b7619430646a415b254e92da08c63d1ca68ac7484534866aa321 ?_) (b 99 (c 6 0x107dc020ac782222ff14f1bfc2684865c4027a21a144a06208064b4d12ef5dc1c9a534861981 ?_) (b 130 (c 6 0x29c43f20e52c1f1d908182a01134e4052d885fc093f1102b4b2756a22fe244152a0f909f9663b3943 ?_) (b 136 (c 4 0x3f028050ad386eb27490808061971 ?_) (b 79 (c 5 0x6d4b8117f25cff3c208f9647e0e7fabc14ece90880211749bb59d212ebc023bcd15 ?_) (c 7 0x10aa33b438cd3b051b86e1f0242a7a026d0f43d773683db31c9b8ee0609f5e0a739b86e2a022bd34af008a9dc0ae34e0d612154b875b1598c9b83d4f4885b4f4884a5d3637770fc762bcdf1c02d889b22722223c566e1b9e95c04010dceed2029cb8ac8b62da78d49a25ec5223f0a8647671054b ?_)))))) (b 93 (c 7 0x314ba1e8d4352b371468f031ccae5cae0b2b6153719a0444ab0d5a4b534a18f73751ac8768123888f83e1aa5e9cb211010b21f1fcd52e9e4b87f4f159a94ec740b4e291d2cb9398540367710ea9f4b27e0cc51ef2f4e590898a2ca5c97c569315cc8e960a142962308f47fc0c23030e4b88c578a9ac9707d0c2ab6278552ee66e1526e819f00e6fb29783b7 ?_) (b 77 (c 7 0xb65381dcc01ad45d34854b82a0ea737408824fc28548c42a97946dfe2aa2d6417388069c4f4191a06ec7f146bdeb170feb2e573154ee832340c39d24f8d486bb3b88cbb6c9dc47d25b08e0c77451702483164253839031d886fe3555104fe158b05 ?_) (b 101 (c 7 0x13d0aa5025648515cd0ecd70e12c54156bb70fee62cf482fc0ff137a417826e4b517825ceec01b7152dc42d66e21876070205d97fe42108ec199dc3a783e81bd231cc573a804a70dffb344381fe3af48b2a7331512e2e011b34a154ba592ea7593b05 ?_) (c 7 0x731b88d3c77a3211cc142d45d860a2a024b3166681fb90effa4a7dfca9249fc4710c582e8b73b71ba738b16dfe1c5181233b743c59188607c853e04430880c038307d4a2b0acb8090adb2599716dd28611b94905c9e2785b738bcb856e4cd48832ff9762ff8b8eff82a9705497fc3bfee1217f053b ?_))))))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x2000000000000000002800001000800000000000000000000000000,0xa8882fff200000000000000000000000000) := by
    refine (b 129 (b 91 (c 7 0x886ffd761b0dcd36e4e4096f4653aca5caf4b8aaa90218c77fca3fc6966ff8dffb44ab66ffe8ff9020dff95aa8c839770b4370234b3ffc72335dc4e7637fe25ccc463754c563981bb1084f03409032e3b1567 ?_) (b 103 (c 6 0x6e8842a31b588155155a4c62c818c8af55019396a3510c41fe0663327fc63f321b485d3706a6fd21106b5609045640c336915f565d04b19c80663193b ?_) (b 101 (c 6 0xcaf77054369e27a9e5ce9538e69e53bbcf92e6b2053e4e27cdd02274fbb0cf02147024b1f33bbc39021b40c9633c0f4836371a4769e77cd21 ?_) (b 81 (c 6 0xa33b634dc4655bb807189b93dabfe3233975d615049cc8111a7a0c6704bb9c80198ce5dd030e207a4378321 ?_) (c 7 0x1ccdc5d2cb48376971057fdba13e7dde778ccd272538adc6dc15ff5b9088523426dc8c469c41639b703e2bab618e5ba062953da60429c08e69e27b88035298f4ffce403bace6066387057fc711cdb90bbb3815ff0d7740940a9c912bb737063371cc0edc27eecdc1f81694f19 ?_))))) (c 7 0x13603071d3ff1fff13e23c673856ac7513a366b33d9c44b3766e43aed3c31915dd06214e48a39a7a0e1c424e0ce0ea76a85a5ac087c4d84a1545a45717b19b80b17944dcb50fc08189b1ab4adc5d3485a2814ff838fff807cd213b6f ?_))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000000082000001000800000000000000000000000000,0x8a8882fff200000000000000000000000000) := by
    refine (b 125 (c 7 0x1b9743a975641dba974847ce201228774784874570e97404293b888970885a02371e82a1c057d47a964d80ad67d644b0979f051b9de451a3efe118421d7712d66598067d56527e01484051b0a8820288dac1b7f6703656b50dd1e2b904fe0a62521b80a231be38c858373b846d63f211ac6c3a08c4577210e9d8ee1d1ac159c6e8e9263d0519042766b5535 ?_) (c 7 0x6eb17e80b22044a7fc6a423aa6cee5d40903be4a974feb7910856e7f12e42ce02607f84411211460c7c0ea438bfece161c90eeb6707293880e910094c566aae80a93250bc16079d0a5aa61a742c0e0613e4c05157119 ?_))
    all_goals decide +kernel
  have part11 : ClosedState 218 (0x2000000000000008002000001000800000000000000000000000000,0x808a8882fff200000000000000000000000000) := by
    refine (b 141 (c 7 0x3693d4c5607c17545a8ac150c46b17fc77fca419198c4111b95839330dcac632e0e4ac639ffe0c8c44305692717dffe27300c962fcbff0ba662f1b0bc643706ca4ad9c2ca784bc71dcae1c33013255e010dcd4b91a8172ffcb76685c00f58842e5236ce0966d5b051b8c8771bf080228ae3fdaa8675450de4c05156f8b ?_) (b 85 (c 6 0x2cea83134b17ff556e420dd3eb227050302329ff08d9d0a065d5b05a06560140c1eba9bb882ab70ba5945086144537d508f456b0a8656c57807ac2a5b3b414373b161d ?_) (b 89 (c 5 0xcfea3a0280a1ffe02b8865a4029159c0194b48e2399d41 ?_) (b 97 (c 7 0xeb2ffc364eadd0400fd44203e4ff80f3a820a32e96232c81d3c4ecbbd4ac031600757fc288ac033a5b8b0dc57455d115169630c9de7029729dd5ff410ae2c0c6422974060396a53fed2b76700bf6310ad6e2f2403ce92eb7338745ce42b0e61bcf9d19c45093d4e51b7fcb9986e62b505a9e81691771 ?_) (b 93 (c 7 0x4e8b69f0e62f029e175c41795cdd073a3e4e6b62312f522db89ba0c5edc1722f541769004ed419d2d43e59164672ca7747fd04289b89659038b1043759455b0531c5612ca3fcce028bf47fecc3117ad457a212e51ffa3abfe0dd036667491d ?_) (c 6 0xd8dccc5b411588292390562f0ddb8411a9b88d6c845b8706ca31096c926a3a1142ab6109181f5b4e828b72108414366e15643730adb8142302ea882055b00b9ed79d678b ?_))))))
    all_goals decide +kernel
  have part12 : ClosedState 218 (0x2000000000000000002200001000800000000000000000000000000,0x80808a8882fff200000000000000000000000000) := by
    refine (b 79 (b 167 (c 5 0xfd6a25c7372271499e0c1f9d8a462b6418d82e014ac445d018b ?_) (c 7 0xf46a03534d85e259526f44ba2e8a45d01138aa27170ac2b1708c5988158fbb81f9f249b971fe81290171f096d5dc412a916ce27371052a09d05a4a7f4291060468a08674169fd1862e8b15cfff07c524f93852678b058d07cde0f8449c1f2906c18fc9d81be941938a45c8d6a8fd6a9d896deee298b3f ?_)) (b 87 (c 6 0xba02d21dc0a22766f00a77918b0053b2a98b8c675d87634029d99c57828ca18b873b710c14ee0da0611054127 ?_) (c 7 0x1705ca4ee0ec445d01114032e988fc9c489a45d159d89cfdaac5ff024ba622e158cbff64958b8462c22938a42ae6c5c682855051b80a37b108ab23b9152c23221741292124143f771b97902014b48a249bac80a029bae86e65ffc0848365786c14fcac0515727fda3fe0c89f0c5d6aa4988777300c5681f5234814969b51743 ?_)))
    all_goals decide +kernel
  have part13 : ClosedState 218 (0x2000000000000000002000001000800000000000000000000000000,0x8080aa8882fff200000000000000000000000000) := by
    refine (b 167 (b 129 (b 171 (c 6 0x1dc08fa4850e29353ec4a2eba4d4145c7f948ee5e768da03fb154d44a0a72710ec372f0bc4bfe1b8bee44e0a9205eba7d8f828c80605408c9ff05710b4968149b5 ?_) (b 136 (c 6 0x7ab16d4b23f2e9246a2dadc521220412e2671b0a464311d2aa4b0c9a8322700ced24143d0429e6a06d9f7c37b52b ?_) (b 146 (c 7 0x72c3371486e870dc464259949aa041f129241eb2ffd54921e8cfd827aa8c9a8ddd70d44a3d65ffaa86422ff65ff873fd5e92760a0fa3c85231b9ea0288c9b29392d1bfeab8ff812b03279db884dc3b0d46414029d93c56527986c560581b5 ?_) (c 7 0x7c8c52190023e813883e4a40becf4140f924bc40848bed42910924d41d89d24e21f050d4929b17404015a8f8c9b8921f8f43f46924dc3f024f554c440ba5540256092026e008f4a4ee5e2a9dc1796804dc1929358f ?_)))) (c 6 0x229c414b607056511ea2896511ec78a80e599b49e6e18bfe3ae60ec88840e8a0dcecd61f4881e3cd4089b8aa0f9b80e5d2594c788cfc319d ?_)) (b 147 (b 125 (c 7 0x31618b80b88c3e766f370a276522cca3fd3e6f14ae692ee2351e6323cc74a760ec5662c355fd21056513b148ee29550374f0d9695c3ec60f81cde55053372137955dc10bb882512d298fab011e542c798d3a2315 ?_) (c 6 0x16e5212a3c8a0ed8c8b2a1797717fdbc72491660a4d9383b4082b2ffc4f2bc14a95b8ecb8b3050dbfdcab621294d82b0945766c5ff050145405211b1660a6aaa4740521355517 ?_)) (b 155 (b 103 (c 4 0x4e9141d2a9a81dc3158b ?_) (b 87 (c 6 0x1ba7aa85593d0436716723c0692279dc36ab6e327fd9c09551d908b8220bcecce55211876e21238b00c424676eaa3b2ad9ffece2e691d ?_) (c 7 0x4134b3924b73e5863aaa2e154d4275da085ba08d59c4e04aa85b9bb389c64ff8470e298b00d0e92761d01d0975006ee5b9bd1aab98228b1a86e1d551d8a56c5eac228a7fd9c4555b54764e0aa8f3b0eeacd457228453b770eca5062cd51485715d59d845694891e1b1aa2d8bffaa159046b56ce34aadc4c300ead2404988d561aad3c3656769465bab35551721 ?_))) (b 163 (b 87 (c 6 0xe46bb496e5baf008c8ba716f102052aab87a961780a272aab959a206f555574587f8371eaa277117 ?_) (b 129 (b 175 (c 6 0xc67518c925a1b9555c75198c6ae3d24a054ced248f52c551bf2e11064a6cc55d10c92d638b2b11eb0ff14ad8359b8b74a32276925c6b295571 ?_) (c 7 0x208ee2ce20acc7924bad457350256ad6aa2a9c924648c8a439a7a9c56aa5482bb379b98ec583b0f4ed631d348c8369718da557444537da4df55138ae091b94b88284b408e90376291a23a0a47814412a474b2b7162a4ec4e084ee2d2463894b6210928c353d1d147f2a55d55d5 ?_)) (c 6 0x9d710082aac951c949564e174e2d2b71d96dbc716b8647602833578603e481748c2366412129cda110512c5523ab358b ?_))) (b 191 (c 6 0x91139a4596f05c769d4895229ff1da44679db32442ed21d938296e139562ece75c5b9817c959ad83d2294adc1a9d877299dd5c58690894ffadcb6ce1b847d25b6f21 ?_) (b 175 (c 7 0x2b9ce7160b99f17fc4506d8c638b0cbfd5e1b28a2cac10ba9280a235d0548b3792484171382819d84229138e6094eddc531639884c91c902c629c7851531448c0f4ffe56dcd2598453aeaffc888c0e3bc5846072919c2a05279d ?_) (c 7 0x1bc190bad8496322822064af988a2481997f88a03af289d827191d8e393fe139cce80519378921d4840b2a7664ffeefe8de0de152102ca8d4ec389bf27fc7627dd071008c8a44e3b059dcfff19c032b91425b32e8a2e2de17254e24e339bc438c99e940b9c4641967378ce9d27031a24a3aca80cba4a92674ec0145052dcb7cfff33c1422909388a145c40a065d6f1569 ?_)))))))
    all_goals decide +kernel
  have part14 : ClosedState 218 (0x2000000000000000020000001000802000000000000000000000000,0x2020002fff200000000000000000000000000) := by
    refine (b 139 (c 7 0xfe2cf64a8f4aefe00b160d530a2a603579d0530d8fab6f6a3022b83f267d13aa2238b03bc2a94b6a24b7b09e387d0c96decff030e1f5ec3e9a8987b198d68cfb9e229f516e61e073e59737565fca1398c8a219bf96dec7e2d84c1d3c00ccc2cbe86d4432f613066f60e9547 ?_) (b 148 (b 101 (c 6 0x13801278bcb82e23a509e017b0049e2eb20085daccf3f8ce2e3d9fd94476b131ec260135 ?_) (b 136 (c 6 0x4ea6483428090346a665c5c49e29025aa8c28bb320e1465c9727b590b4a4e528dd8a52824ac2b1451c1f0a0483d2e439959 ?_) (b 164 (c 7 0x49dd4a0042c27358791cdc5d289ec8c771b80f0b02004f6511304cf70aa5bd2047f05a2cc3638b9b93c458ad326eef91fe01975024cc59ed0c058645c0082c5ca27b1644c143f8b81c13278197 ?_) (b 129 (c 6 0x7d32970f00a046225cdc020f087fd761f2b40f38726912627a3164249f9e1593d8c05834aca509a78fe690f97030b67f0d2057a4cb18581662051b1e6063dad80235698d ?_) (c 7 0x1c3593965ec619a41c431c9a4646a239751651098376b2365c042c4f1881b6b22c042c1b4580d0c8efeae2640140fb887374ca946c475298e35eca50d014010d570b2fa35a94b2361969064ea27ab8d64705aada269951393 ?_))))) (b 153 (c 7 0x982af4a75ecac43bd8fce4094f008860b4684c51144069e4895bd8564f7f45016560282d3cb403509dc193700c24bf09dc86f590b2d66f671bc246f3252a6f0b18898083e50a34b4972b00a782de927a7402721a348d697132fcb4fe2184cea2fcb4022e2c9e8d632cba28689928ac82e590d7b0f ?_) (b 173 (c 6 0xb60c9028604a2812ae0494cae620b202624f6f0c48a1efe10c62fe720c5fc4fbf012d68e160703d021588c8a7e14243fe7d6b11c8a1e11a78bf81510b016de6b238a356320713 ?_) (b 93 (c 7 0x12e091190e722985a069e229a51c232845a3f81a784f0d349c93635a2806462d0102c224b11434268e6242a0481970461f168b85b263d1bcf68b42238b28a2cbd88c4501530b48a099ec5c4501034727b110726f0b230324cae05a28d958450b21863f1afc9e8af61301c63c980efaf7024751 ?_) (b 138 (c 7 0x294d67e2aa4ce37d5f94a551f7b2fd4a1f78c0ab2270c7c321f1afd9463ac89c63bd84dac13650b1f8264f0703c749593c1eb2fe8a06dec07453fa380e3f219563f8d2d25d46a519422e6155937e45238d84e13b5a940efa154a6cab9016ca077d1381 ?_) (b 163 (c 6 0x230b1fb588f37bf8699422808b82d39bf8e40b0d08a5616914045c147f0681c43914ac2b02808b8d8597f1f837acbf8690a970688c972d1713a1a47074f003650b93c2c657f13 ?_) (b 158 (b 83 (c 6 0x2c86923ace791613d6775fc372284647baff1166c094093c35164b6b01a2322bd81716e60ab57022d3f9f9662c9ac340bbf17 ?_) (c 7 0x1a05c0d424606dfebd0b45114aa172359173e72e46a841ed63d8061a00c2d1401aca848dcc09258a1970585501d08dcd6a514a93c70fcbbdc091c4bd582d165a0026eb2a50b2f617974508aca17204fcfe263f85c3716ac9ac17078065c341425939dc812595dac7ba515d464b590d62d06ac85a0d17974f ?_)) (c 6 0x299f5221e2343c7246078682e910688d3c3dac9fc1a454712e1e4f0f43e462ff1c4f97450d2970f25d3cb4134705 ?_)))))))))
    all_goals decide +kernel
  have part15 : ClosedState 218 (0x2000000000000000020000001000800020000000000000000000000,0x2020002fff202000000000000000000000000) := by
    refine (b 139 (c 6 0x1f2fe2d462fe25ce454bb1f46e19289c83898b57f01674028de75449d06f3aa29ef606e4f519d3f ?_) (b 157 (c 7 0x21c7b0f53c345a230b221ff0fbd8f63f0b6ec7b06cf82e19034f2b0329b9b536fa6f7b1bcee1a1ee6c863d85a78fa450180e76a78589998557d00c4d4437158cc0b0d193fe9d377b2a80d5fcb84451031305045002bac537b74e9a45c261644c2e163f3126c3787379be0a25e74aa0c898021b861bcfaf65a98c4c1c111364681133f0229b130b4d ?_) (b 79 (c 6 0x813f8e65d4f0d8155d1f8ab8a5ab9829a7fe1892e0afe23136bf7f0196a08a39728c0c0fad4c4de4635855144c078b8deb714ffa08823633a786f519049efe7c89b58674f0b0d ?_) (b 127 (b 88 (c 7 0xf4ae2d154fe131f1ec8a133fa967403850b4262d5ec179bfe03832f6af52ec87b5509be89a1f5a9e8fe0385904d65abdcee28627f989b9063e1b7f82cb466708a7fc36751ecdc33a523ff0a50341b85b50a70abe2ae8731b7f9ee940137672953e158f4dc7f2d59 ?_) (b 85 (c 6 0xd836ca134cc1c175550ada77164595726cba081b7f2084dac2999814823d0b03605c30140fd3ff64ffdb99bfe62ec964faaa9d7b ?_) (b 82 (c 6 0x1ed2e1ea114c06da3205801b73f84c64c49f42a080f7f02efe54499165c997736a14ccbb1c303ae0389bfd4e1e414d ?_) (c 7 0x172b23ace8c516998b2992b1b1b481411b46d343d369549fa707cb2625dad49f9905d9c3e1edfc2655592b0562e07368132ac3add3ebb1927e8d344d062fe7b05958d9b86203c5cca8deb235043165d542d05f17841720db865cc1bdfa74fe1601f6fc64a9b8aa9f23cdf1522f60a0aedc260ba686c02cdc26a1a32c9b415f4b74e904004dc6483861bb27fcaa9d7b23 ?_)))) (b 85 (c 7 0x1627f1b40c23349fc3ffe0507c88aa621651414f0ccc47c634814aa06d34a20500ca2374f4516a6e2300f0c0365ffb499d584ebfa65349d4c9590446209f4a67e90c0ff1b4a69981b3ea683666268cd3d1645ec1ca68acdd31594140795ad46b20a6919220545114c43ebd83c41315584eeebf828167b653313 ?_) (b 103 (b 131 (c 6 0x9b9b4158183e1b9fb165e045a8c40d3e2ccba280f0dbfcdcee062980c44372fe7451db955cc3759122f6abc59733 ?_) (c 7 0x12e2de119820467fd94867225c6aa85a554f81855719fcb4460580b2db526d58c41fd56047f2d0b4dc7c0b134177e3109bda2ea99540756662e1472f8a4f11f8a6e7f0566f221b918065d1fd64689d4063f2200da6ac8103ffead542cb14de7ccdec3f188861581a5eac1e4bac82b268f964ba02f7c3e8f4ef9834ff5bef86e4f03ab7b45 ?_)) (c 5 0x150584d058551a6e85228b82a0a919140b8113 ?_)))))))
    all_goals decide +kernel
  have part16 : ClosedState 218 (0x2000000000000000020000001000820000000000000000000000000,0x2020002fff202020000000000000000000000) := by
    refine (b 153 (c 6 0x960a1ac8c01947fb2ccc452fd56660af63ccde3905132cc47fe22d5afc4bfe2e2ac720d994845cfe1331 ?_) (b 161 (c 7 0x5604c4005f5ac05d11f4e51c29e04467d050aca251965dc074f19eef6e4b86cfa0a8ef65986dbe4300c87c605a624ddf01801baff7a9350eac5d269eefc5c25083a2ab1c856f6ee038ce2e234f0f79a0a1ec469efa1a02a0415e7918cf6bacd6af6070d6f ?_) (b 129 (b 79 (c 5 0x37c149e9b0146cc41b04c72bf3482834ac2d1ac14a50d4d ?_) (c 7 0x5b1904ac96a1646412571e1359ddc4d1886458947fb86ecc58700c8d3c34d58caf62bc4b847feedcf34a30effaeedc5b887fd9b762acaded9454068c459abd701bffb719ff391643376b60c75cb7390e5779bfe06bd8d84bfe1f836620db496a8610e0482b76e1065d2606cb76f4e1d482d797b12c8cff8ab1efcc67fc311f90c20cbaddb8eb0dffbf656b05 ?_)) (b 127 (c 6 0xb75f88fbd11b79568d12ab533a1c648229eed0e360386d3cef9f221d49e0539208324f1b5bcc5a5070b20a79b794a234f7b7d ?_) (c 7 0x25a6b78b70dc680a236fcd912846e25945028e24a6be8ee269140f91914ee66de28c0eb2165ae1432038dc19234f165dc6fa6d3c65774911492de529bc36a10361ffe8dd1114b147f3057d7b082ee871bc12f023322a6b7e7c886e233280737bb003daa3e18597b20f981861bd8f40e61b48fefc470281cf8396f064d60747757d13 ?_)))))
    all_goals decide +kernel
  have part17 : ClosedState 218 (0x2000000000000000020000001000800002000000000000000000000,0x2020002fff222020000000000000000000000) := by
    refine (b 127 (c 7 0x8fbd3588f99024168a320dc581f498868a18ab862433d7f374a11eaf3316190dc612ff62065c2a309315b40e11516eeb22b888fff92a431c6951333422597f194d3507939058981216889e409232cad8195b8b7d0b32b7b0fada0f159a845031e8582dcd3ccd4e31b188596b4d7f9d ?_) (b 123 (c 6 0x1f3730c0c65f41a99a04c41f0f66eb28b4920516021708f8dc139b024099bf809cd0c8cc46c63f81502231391 ?_) (b 131 (c 7 0x48bd8fdf4621b81462cac90f60591798c4d41fa68c46b0ae689b319d03c2a08c08161527604c49d1a82998319d1abcbf816394088c0a4088c0ba2058d28a24c08660a014e5e479198d2492b02cd29a473a11897dd598c43169053519 ?_) (c 7 0xb118c86f0c639e02c46321b188010b10c71b29fc2c339a0b3a0c59a0a770c4ee051fff351ac9d6e858fc1b7f858556cf2fa0d99a0a14ff86fba5b7d09a269186eb579156433191a0524034fadc167437cac29ffb59d20453fe7aceb48cd81028abcd18a56b59d23b79114e913ca293463a29348c1bce829a8c88a266048b2a336446a45050d43595797f7b ?_))))
    all_goals decide +kernel
  have part18 : ClosedState 218 (0x2000000000000000020000001000800200000000000000000000000,0x2020002fff222022000000000000000000000) := by
    refine (b 153 (c 7 0x13118856d02c1729b587a4a3d9184cac1339165560208f342e3d3e8126745aac04590b9f4fe1e39832d41711b38fe3e16cdd2eb29e1a276ac8a3d2687d6d1b82647065294e6e234f7913b9a14ffb34c408f8c62fa1614ff9f4347f1e675ec5fee956d23e88b7f3a32ad8b862b31f43cf6391305 ?_) (b 88 (b 129 (c 6 0xad0a1b7f9ee945b5bcb90211877fd4e0a4da9d24453a8ff361aa607a2c2eefa74df53479a4cc0b24834ac2d06da818fa0d2e80dc5668f90e0173a1 ?_) (c 7 0x16c340d471647b4907cba8e11c7cf3021d7449f472498606792306f4e23728bb37590d7d1f4953e868371f2c97504030fb4a371f1a6ac5d06814476af7221ed2401bea381418be87bbf4702c08a750899ede49f3a85af203239d ?_)) (b 103 (b 161 (c 6 0x202cdf34017d1c8d92da954401b3c0a08cd3ec583c8139130dc4b9ba29e449472048dec37368af2e03174da59499192e8a2d8de04011576e0b972d17 ?_) (c 7 0x3946dffeaaf00a08b61a7912447bf5bbd857009c83bfef62611c8a161b7f8dc8e824d3d8b61a349ec4f4440a7c3ffcb613268b21a79c30ea2d3318934231893497335d0dac5a30aa0ed416b68d27ba30a806c516c1893409893457420acdc5b2e3e158b47a16818032d4b5917096f6570f6b26e5f98cd23d9341a6e20934f23abda38f60d037d91 ?_)) (b 82 (c 7 0xb33130b45c133d82606098a60333874913522459047b037d470fe4d48e6bc87bb5268c4822e9360361b4ffedc0732a6d16034730c1607328980345a3acbe8bb0d89a07ddbf134823db6806dc43058016b317f170d1ecd2528dd0422899ec13209ee6c518b0348206fa5b81f335da4826693117013393dbebc80309b360387491ec8bbd219051c7b799d23 ?_) (b 139 (c 5 0x11f344d19a05764707df82a589361c3fdaa549b9b222284c517b9d ?_) (b 157 (c 6 0x1a040313134164110614b21a4a8bf9fd17b08ea2348986fbed3bdce8473e8a7fdee44594b883ee16866f74e2e8054c2b0317 ?_) (c 7 0x1028b03c1615132682eff5b29c54af0b3b54e9a2e116d4453f959041b4d1fc3ffe65339bad629e8d2f6e174c42d2b5b170a51372ffdfdbab78710a5facab8f4c34dcd9110b6e4290eb22cbdad98600c28034626fa1a1149a34936544117483a2a6037d1151641035ee444d104f79a45816a6037d9d47 ?_)))))))
    all_goals decide +kernel
  have part19 : ClosedState 218 (0x2000000000000000020000001000800000000000000000000000000,0x2020002fff222222000000000000000000000) := by
    refine (b 129 (b 157 (c 7 0xb109683415be85b6500406a767210919cca03d9c2a4607c3c0e2ca15464187370f687374d8b5dccc0b0682a56330842b1619cd80f3e0b41a8211834ac73209363481be834cd9d3c2d0dc2633fe1b83797456b2dc847b1504cd734b24f60f8314a692da10254203592bc027b157d05 ?_) (b 77 (c 6 0x3c404c1a5d049a4eb746f344d13614091b134572f6e28c4d15cbdba796e3dad881a5518483c83077d ?_) (b 69 (c 7 0x1b0dcda3e2d86e57023d83d37352ccacdf35f1a283520a1acdc65a8aeacb422b27fc6b7f0b4b7561d5ac1f7e167b0544ccc098a8814104c8a2dc0848463642036ed719697e66fe3fa84a121204fe36b6174dcf57f9d09700b5bf82a1b9d29d6d14260a620dd4ad67ba5cb21ad180acd413e878f62de5e0c20dba15dc6c35210d ?_) (c 7 0xb48a3ac08a54f268389a0b1b1ad7e5b0826e52c0ce88a262a2d84c450e6423e0196d0831d2998d68a23d3b4a450196c188f09104bd093b9991403509dcb56481198b406451b05b3add5b839c5ff13150516c1160c9f3a1060d264f10842daa32cadeb80b72041a583075080e214fb70d ?_)))) (b 73 (c 7 0x1309d59052746c1e166b88a74d2aca84cf6eb3865a52c8d946cf3287bd819914a704ac88b420f053509ece3c87bdb980b03cb4c477793f00a660291cb5041a9086c46a956447210d8482d05a139c83535087816c93d8680d210dc6d3dac0599892a2410aca2332314eca4111d3e13393457f920b0515 ?_) (c 7 0x6c823d904417e8de6c880dbc91ddc460d004f6059ec822a2096422cb804f6d61ed7a63451bcd059d1fd2229447fc3588ff86e74b61303f88ffe6a45aca7fc14050d869a8108d81b7fcd911cc0a78e6b3c825d80d2885e68dce822f1bcce355ce84cb62ca0ca7fc1406fff980f090de68fe13910d3567 ?_)))
    all_goals decide +kernel
  have part20 : ClosedState 218 (0x2000000000000000200200001000800000000000000000000000000,0x22020002fff200000000000000000000000000) := by
    refine (b 139 (c 7 0xbd3a164a767d5250f09d675714d144c93aae49d511654ec570164d6245197b03d11ff0c524ec4d760684c4a8989723fc2f09e381a1304f23fd8e1e5c99c57950950d4dd8898082606ab91675bc451698e2d298d ?_) (b 79 (c 7 0x22847cf67062028745e8f9aca0dd1cec03e54a42c8091616019347dbc48c59bd9c8347946092500c9a3e761a0dd141f2d0689a0d6f0dfaeca6703d1a1691d9ca504371daa80b6f148f76f6b3983e766513 ?_) (b 159 (c 7 0x3119834141bc38351c0d0ea0a8ece004cd83278692625bd834149567844963a32668a7fc6e1125a2c26158532295ac9c69b278b486021ade2b844961691c224b674e8252293cac8e0a7d25622255ac4a03010d0226f0d1329 ?_) (b 154 (c 7 0x5387619590883b0caca78450782542d61b338130893496f616879d84b01968cd5467b35940d26c88c828024588f0e0c86ac9b81319e2c15dc4d23dec04804220a32bb998110dbd9a482019b8f6ee5a28724ca324240115d0ac98a9b168886b78823da9a7441078198bfe9d20ae891050689891648791c1341110ae1a470d233135903c8e3d34888088a134b29 ?_) (b 144 (c 7 0x245760f0bc125d4729135bc338b4ba960a2640d87412670cf191d14660a4891dde2c291372a4d6f29c2437cc94e12ce5381eca0bcb536de3a05ed69b9503cd6ce19058e8ff8effae5acc932878d60f673b19d9e3b8b0eccf35e4916cadeb21a07a37598f1bcc43704cd8ca0d2645509053313 ?_) (c 7 0x64ac4624923f7c22cdcee572220cd83db2b38491eb2ef80b22664580a1d15d9252a60e8a6451c0d0f4d249912d22c6f0ebb867412a94821daa44a487079bc8eca08e2d655882832671d8e88f316f8b454b ?_))))))
    all_goals decide +kernel
  have part21 : ClosedState 218 (0x2000000000000000200080001000800000000000000000000000000,0x22220002fff200000000000000000000000000) := by
    refine (b 157 (c 7 0x1b874726f1bc3cb32383cf933b17fc8eb3390a7fc37fedd6f050737ac8ff15211d3e5872a6951318ca22cab87d349b3187cbc01250d02c11df8e5a6a605f6891cb76ea98f2a257b0055d17ad80a2f0dd5efc3a24596ba2fd531c72328289894d53987a131295c14450fb317 ?_) (b 85 (c 6 0x1447a09828ae250d0251445114375c452b84ec4453187402eea1d62269a2cc4c07ce8ec1baeb129 ?_) (b 173 (c 6 0x532283c260a2720f131292c14898b1a54f04d3a0aae2d43f320789a68527a03c4cf64b4519 ?_) (b 93 (b 143 (c 6 0x10f9bfe0f558091c720085c8f760e4340bc3aec8c3686bec184887e1cfa1a2891a78723a078cf9bfe0b31fe4f93905 ?_) (c 7 0xaec8ff6d7991c66ff8bd4c4a1a798045c290737ac8ff0d3d82e11e0c3aa65e6982c15ebd4c5aed7b5d25e2ff8635312eba2f00fbf5337318945ecc418ca092902ab8945997894ae2955c4a0a2f3a2ce9daffe5aa3c16d516f5fff247306f1e0b9bfe4708b9a1886223fe1a2d847fc2e0a7d0f08c6e0281a3a373d0625305573913 ?_)) (b 97 (c 6 0x3c1a23a745725d9bd84c0d0998bfed523acca90389b3e482f2ead8748e4b1eecc0ec798e3459824ab0d579d39 ?_) (c 7 0x2ac1d62ffe384a1bce8786e128793a3b66078849d1d13077fc0d9d3ce34054d09aee2302beae4231b93a3a2f2755c0f0e89b29c97a4b8998a2d0681247062137476850688d3c76898ed132da7717fc87123da265bc9371ca05f6836644d03c4ffc16252d18e26253d1d67 ?_))))))
    all_goals decide +kernel
  have part22 : ClosedState 218 (0x2000000000000000200000001000800200000000000000000000000,0x222a0002fff200000000000000000000000000) := by
    refine (b 143 (b 151 (c 4 0x4446050e81c9134ffe7c07490d ?_) (c 7 0x8eac260385c390e7940fc3a7873061ca0c854f7db8ff0e4561cc193c2f561c8aca30129cb2174f0e43d01839f0d676cd0e41dbc343558626460041c35245882c2d0f66c5c26466685c34921ef22f60b451d154260d07c5b9a164ea1b220ea74276222a742c0a3fd438e6d03b525591559681da90acb5561a06877529d64aacaabf1f1705 ?_)) (b 151 (b 127 (c 6 0x1161181e262f218063d00a9e6926009e8b2117d1326e1d49650232d8f2491644458923d13b0ff22f2c3d818f54c8f2b1785906232d48f1e8f8987a372f07 ?_) (c 7 0x1a6ea2d37003374191c38222cba8af59450168a0210fcd2c1421ae8ea2d110082d234b2449601451d2d53232414051dcdff014019195e65451d006b211378b01c3eb281cdce473beb58fa050f1312d26530b42d1f0147587230a6520e8a07cdc0a1d5502706179b87405ea92d2a1305497b ?_)) (b 127 (b 129 (c 6 0x5329593de67980a57aa1ecade6c924a180ec1814f4042d23c1656d51925a3d00a1ab8ea2d25 ?_) (c 7 0xe161e85e5ada7986e221b9640e3e1e458fa531187d95221e98c1c038f899c87d249182303168f811b496c880a110dc8c1f511e88a572d0b2b0fa261d1241d24b2a468c22d14261d6515e440f86149f41fffc930c860e690dc59094515c5e5a7a14897599f19cb30a559b82fab1d0b01 ?_)) (b 136 (c 7 0x6f04cf69209811d5bd84dbc638ac4c2b7b493716255651883d0125898a9e53b561fe4b313b55e49431b34ab569171d22e2332bd95e315585baf12da45c2b7b0b0510c2e22cac0b6d03012463d85ae862188b924162610cf41602059222489a1a58e92e2db79ac2e218bb8e08f8c2e912b7b29 ?_) (b 135 (c 7 0x168472604a76662d4e9da3e2e2940666a629ced5c2578d565a5faaccd541487418c6de32c7c2523169b851331682a485108c5c1611330562e552d248e853330fbf65a19c0e764f5729 ?_) (b 142 (c 6 0x2a8f4de2a8e84b05118963a620e8550555d9869768280aab1d9d154667fe387c068332ff31507da639c63ed201724a50c234785206149ba74ab1d0b17 ?_) (c 7 0x3783c4c7210c44250707c7a16ba5584d4410c16622602046cc5ad4b68daea4b9640b9b8895d32ba511ca07988994404140f8280ab6394064b054922c2e22c2fa6b6337fc0339134592ca20aab310923113092b63682ae946c30522e8b3d0103903134b155450c1307c062b5d0092c6f510b23 ?_)))))))
    all_goals decide +kernel
  have part23 : ClosedState 218 (0x2000000000000000200000001000802000000000000000000000000,0x222a0002fff200200000000000000000000000) := by
    refine (b 135 (c 7 0x2d1f0b453d7110388d5220e2ff8416bd49f7242e0ac3e238881c2e1a27574a2464b8eefa0f92c0e11573245cb45ab17fd920670ae91e262b974263e230b92e0e8ace14c462383baf52c5ff0bb28224b12fac2e29aa48c23076739012370cd4e4c1f4892c650d572f40a0b1181d15bc16b29049e1ba388a27968b95659a3a582e024ed9417ab2355 ?_) (b 147 (c 6 0x1eca0291851953799954028cd545c0b918cc295cc0aaa952d410a6a201282ca172a882de064cae8410bb280aaa6f4b45 ?_) (b 136 (c 7 0x2340f0155c6b047fcfa1e2620c1e85373b83b05438491a1f03e0995011081c219da5cba085d9402835040d0992f5ffc6ea08824648b8d922e070080207572e92e3406848ed2e1da08780a048981a82176b670ba4b6b026436bf946aa837010dc467a51042590157024aea13293d2e0240446760613c0c1c9709ae857134b6f ?_) (b 131 (c 7 0x410392a5501164952664462020a2a802ce21c82ca20b3e6ff80f5201c0dfed22ad7a6dbc09008aa96d646002236b1081d9c19e6ff8fad6a903a85374b958ec7d0f6514649859427a020f15b786992338a2672a9bb583e86815943b670f47 ?_) (b 151 (c 6 0x3f4a065d0025a5e0d954a5fb4b00cc7ab2aed6ca07cbc06ce07cbce40b0f803671cc78cd4403750d ?_) (b 148 (c 6 0x18a05d19ba5d0406d2c282a8e40c33d9928b82e67071048c225a0682eae022e4ce46aa8bae8160751 ?_) (b 154 (c 6 0x8d0c16258d24b430dcaca3164dc9f2ccb81a09692e09106820f0bda4b6179da74565a012886816338ab2e82235d ?_) (b 160 (c 4 0x5c1712e94c65541008460151 ?_) (c 7 0x9d75bf1897402218c41ad54d2860203b0b1eea2e488aa029cd58390093d54c4160628342cb818cf4a19c0c5e753703c956503d9cde761cc9bfc0a4355412d06dfea5854b8c5223e807570bb28762300e23dd1da08469e0f6715dbc128aeb2a5112553a0e23392d072220711a8856510824a2f2d3d01785671bc01ccb3b4831a3ce4df72018068616c6b39d895391d010d ?_)))))))))
    all_goals decide +kernel
  have part24 : ClosedState 218 (0x2000000000000000200000001000820000000000000000000000000,0x222a0002fff202200000000000000000000000) := by
    refine (b 136 (c 7 0x5039bcc43282a4492862c52e0a911560a434912fd65b6f4101c0a2b97525ec16d94f7163a245571a14ffa1908ee7d096d6ab05014d71602bd884eb3d8ea386f410e9f8de7b10a686e05004970e03a449ade1ed94746f147a4844cab3594ee5359e6b64bfe5e8ac277e13c366205211b475971d17 ?_) (b 148 (c 6 0x3d86f7d13070de26026e3da1c874f092f6912184dbc3a46098b8a25d162f61320918415d2b84c5c627f91c6226170105 ?_) (b 151 (c 6 0xee8712c140f9c9ac3681ce4d6462611874410465a016b058b0466e3b9684b6508ecd620a1d7b ?_) (c 7 0x31075344d750929a960ba2c3e0190496993124ae87d3124a88cfff13237591df2894144f368e80643310c430c872ffc07f90fa6812ba32d350d244c050e80751497b01c0200be8842e07ba535a580524016f004842eee188516f10a4918236508c5cf63a0974ef618877cba843b972212fff98b86e1bff4ba085392ff8b88c97278ec17a74b5b052d ?_))))
    all_goals decide +kernel
  have part25 : ClosedState 218 (0x2000000000000000200000001000800000000000000000000000000,0x222a0002fff222200000000000000000000000) := by
    refine (b 129 (b 77 (c 7 0x2279187a4b018b6828a0045a6e231dd15f4518240c1c83cb48a0480c1803017718bfe069e11a947243e4a68681a1fff08c4c23114356c845d1244dbd1b9681616d59181605a4aac2d24aaded14c9248924a1288d362d4d0d1d ?_) (b 157 (b 69 (c 6 0x8a25915ad6c0f7a3fe3bfe115ba65ff534a22cb85a1e7622898280a0f870dc0a5b294ee092304c415b452115dba453d868eb768280a0b3718c06373b998fa8a0d1d ?_) (c 7 0x156c736e8e86901878741d05116427703c03a105137163a5a294840e22c85dc8b1d02a28b9459091835f487077fc4287f547832c074a25212d04c068aee09516519f9042642873d9185a451d0f62184cf7a3fe3bfe22873fca5279da3a65feeb0243ad352106cc4543077fc43a9d5d705082453dd48d645b90d3b ?_)) (b 69 (c 7 0x2c86c3b0d8374a2747276139725c9dbf1c879993a5b0d836725a2a40c96131f4d61b2dc5a28280a5b002125b098148c132462d148403788ea5dc50abfd0a6e05e677a188e4144dd18bcdcb4559ec073a0091a7a03244ae2c3155a74e45f8dd49182b7b0984b1331451d0f7461b20894ae4e85a0157390d ?_) (c 7 0x5b1ec6c5b211e632ff578f6360a08c4c85f4730b484ec3139cda16d1b9b74df189d87b6ec887663523a1888c664e8e88413676fde61a23cbf3311d4a740ed486be93a3b244761d988e87b548ec74cc3b1891c583b0db939 ?_)))) (b 127 (c 7 0x3b0a0947244ac24a88b47a720ac8a5a3d6d0ca2139158fa572d15ccc44650932ea15911c4413910b45b1da8908f8329ec0cac64b4d9d1c1f510b16413670427d137327c6f1342b584f6b4706c5ea32ca5c22b28dafa369eb98e8971d1dc9ece59048121f213b0113c3d6d027c29f4281276021789ea23330c07cc298cffa447a493907 ?_) (b 124 (b 157 (c 6 0xb3009b5ba31cda164300612a3210289842438177487108144f27fc3915816076d5b19c6b21470d3213f0732dbee99887e09ff98d589e09473b ?_) (c 7 0x7b35a444b099745a8f3104fcc87142d60a029886b472117ab636bd99aa93eb980947189d8e87b1dac48756916f4513ad609f99421d9afcd36339746d1ca10d8fa9e3692c74c45d1f46d3722a63d9ade619ca7fd9e3bab333fc3722144e58e6211d97fe3585a0c254223d2a28d6f318a448ea7262940e6291378910531cc410bea45cc763a0cc74d63b473d ?_)) (b 136 (b 91 (c 5 0x38d0c26c3667fb288e763d16436093e9527d7311cec329f5cc4f3b3d4b ?_) (b 85 (c 6 0x511242c1c1584ac8a20b488b60b4912485dc7b20883bee500497e649358280b070152c050b49603775931 ?_) (c 7 0xd6a70046e2d0b402fab23584c1b5b27a581f00bcd56b24b67051650e3712cb20a07490673e92664149915bb80a771f1ac361f41eca3b774b10402436ca673ef09433ed605bb80a388320892160a7707c0a0081c82ee262481c24a08ee1ecab64ba9477508af0da6414ef2ea565099cd1f733fccbfd5e376b471044100a491c1f373b21 ?_))) (b 151 (c 6 0x5d4b81f5d1e8883d27a5c7c493a85ac850baf33fc49f3050cbfcae00a4bb80a371b2d0dc110082998050d968f62d371d ?_) (c 7 0x12582a4437312640f84402917d77fb14e1f00829e83e378066f0edf52cf651770da016eea822b60a925281526046f54a00828566e923d1d07d0827a62ab6f06f1f130380e9902c0d6524dca537852a8cea641f135904c9e2d010514c7a011d33 ?_))))))
    all_goals decide +kernel
  have part26 : ClosedState 218 (0x2000000000000002000000201000800000000000000000000000000,0x222020002fff200000000000000000000000000) := by
    refine (b 127 (b 155 (c 5 0x8d068a8200206822b4f0bbeaa5129980184958066641f323d3a4531 ?_) (b 158 (c 6 0x21844578c824424f0303e2ea78cc9c47ea03e86112865d743325c7c271fced3c5c7f88df61ff5370300d14149f08c055d4e81806431f8f0461f19cc9363a2125 ?_) (c 7 0x3f8a68f15c5d3b43010ae027f630fe0f036f90c7c2183c0cf41f1e928f65d022121925b503bb933a19a73a1a51e060eee43ba90959d0c339dd980972a94e81ece8a823cd745d251e454814120254a7ae8950c2509406cc253cce989967f04f6903089f64f975d2980781aa5dbea239d00d3ab32533 ?_))) (b 91 (b 93 (c 6 0x3d2b93c06664eaccb43f859ec01d49ede454d9969b8f21304dae9603451ec5653058160618a58d39d2581 ?_) (b 148 (c 7 0x3dfad290a7f18898f64e1740c2c9915cdcdf7d981ff222a59487ff1bfc3dbc4f1912a715944f761fc01a9c8ff2980ce436887ff1bfd7639b70ed169e0a1aa0616c9ff37c4a0345828250b3dbb993fe458c7660a12bb9896827d9b54fe068d13a5a4b022785681976f8df970345 ?_) (c 7 0x18aca6293cec144d9d86eca5793b9801777d0942e89414f6d409c04dc9e0493cf4c405d980405d9804dc4b01832ff34be89cb56b9d8fff817be4ebf8164a0a3d8fe0a560acdc3b594fb6634806744e4e87376d4d98e4ec148b09ecc8f9d4f312d05a0a4584c4b1b8ba5a9e458133b00a9d9424c48f00c2403168295a289625274c429c7894ac2b2993e96034f81 ?_))) (b 79 (b 130 (c 4 0x94f0f212ae2519d1a063d53c4a232b ?_) (b 139 (c 6 0x997732ff1f44e2e95c4a760a1b8137d2a4ec143b3ea789cc44f83c4e1cddd9dfc390a9944c1bb2ad8268d459affe09f6a6ea44e761b40c6300c7b7c0b518f8865d2d4f2f ?_) (c 7 0x131640c132b22c8b4122c2406ee20a2c265d1be433d009591e5310cac0c1421504092b2790a2b450322c063483cda3b092153d7401ae8055d2b3f00a41b722cec048c02d753e5e1883c652640db402417722c11ff087fdfd6ea9651ee03538e9a50a83ea50c4103ea717fcec1bcba7cd93b01938288c2c99d0c3b978140c2f5d0c40a232b4f2d ?_))) (b 139 (b 163 (c 6 0x1908c769b83f8a2d5d2b895160a0ec4e0a0fe294a529d9dc6e5a5e0983e57098c81c2a1ce1c9c817d4f ?_) (c 7 0x95dc6e65fe09826873719285d60dc76df3d729fc4bda3b5b476a19cebff9aa4345f9828a132ff14e2ec39ba046457054f4d865feed3e9db2216e29da197fbb4fa5a054cbfddb8aee3390632418c601e50f8283b32ff873710e6f5e1b9beae57c78a36f9b876ee3e0eddcb53c2d1284c87379b2f ?_)) (b 103 (b 136 (c 6 0x1f5d22c127a1062cb45d45824ac6b07f4e59419693e8b4f4b37ca69d218d23d72b7cacdf3303 ?_) (b 142 (c 7 0xfe9d1f650624c9a47d0c5bb31ecab319d1915286b30c67420c1b146ece9ff33fde65b5bb295316d6356dcfe4cb27fd1f3a2a1b6640f3702c7e99037d3756e5bcc96e43030de74fe4e4e85d25432745fbe0bc7dc24f05e865dc91e8b24f0308c1822fa4c8d6ae31a58b543cb15cff3a07d0d669d2510c6606ee3e4d6ab9d044565db316ce96b43313b ?_) (c 7 0x123680c4a1d856da3e1284ae9ec159740cfc1ba1a2c044e958110f1302c943736a2c220e4dcda438ed7e8b1ccc95c691c82c7e5d74089595d1602049b45312cc8138ee5e64adec04f19a95d9524e2787b4932c6260b0333 ?_))) (b 67 (c 7 0xcc060fe261e0afd426f62f574a62ed985803f516ae6432d43cf6260185a29b87b019b8027b23c0c014b14d66430b4f810ecb200c6614018c9381f330f004f6a3174063200a05060cee3b916da814f23 ?_) (c 7 0x368ec130587ae88d1f15bd8040a82c1eba013d8f60101ad48231833b918024b8122d360327c8c00cdc0a78820314a8f15a09ec7a97a2cc4b30b370f666411051662ee17b7d169b10441ab5d8166e771181a79682b25d580601a2fd48b78858410315899b8ca8b4f8a3fc8c8b310cc06097745 ?_)))))))
    all_goals decide +kernel
  have part27 : ClosedState 218 (0x2000000000000002000000021000800000000000000000000000000,0x222020202fff200000000000000000000000000) := by
    refine (b 169 (c 7 0xd6731ec2c0f5211c1a13668585a0169b3431d75ffaaf97e8281a37d3a97b650f20b03801057ba9c31e56a2e8286e5e330dc4bd1ff0245fc2bb0047dedf4099e454161e4572ffc7b23e988e133f429e8e9bd85a79157d390f6662292d1c028dd94721f2d41 ?_) (b 161 (c 7 0xa22d23186ba2d1f0ac15bb968a22b2301067a905016541d07c9e76528c61f09657d7904f230683d9b88c241ec24353ced53e273071ec0e789f5860779150c6fa31062f2587f809686f793e9b8b0ff279d81cde467e0ee8a020741 ?_) (b 73 (b 81 (c 6 0x4f288a25a3704c8e463c80434b323c0447a8bc83e6e009e43e4b29544a173a78cc8cfc52ba5a3ff6270804961f1174594951788aa2f2f60f83e5a3741 ?_) (c 7 0x37215d83a7a87b98f2015e75c1d0f376078078654d5d3657b35823144144272014e4f6ca2a11c8aca821b664020043ce67e6b835ac0b02616ca147d402722a02b09232580594232c804050a9c9942c1d2783a4739074a2caf2f60df5c136541d1 ?_)) (b 81 (b 123 (c 4 0x1f0cc469684c841b90a3847458777 ?_) (b 163 (c 5 0x1a23278230928e984613ff4684c7919944261a720f8e6ee13c5d0921233f ?_) (c 7 0x4f1c8fc289f8887c1f8487ea20e6e07c847b8302544666fa15ca9e46008f2c9ff7b038d1799c89e0fa61a34d62422d2dcdc461e74c34a51c8370d109bc24e94f0716e179145a42ee231505a51110387c091993c8cfee406aaf27fd6e118992a5b86879f3870cc45011d7b1e4795b8f2426e0ac51c9ff21233f73 ?_))) (c 6 0x328e965057b114460ad1466792c5ec16130515033093382b58b909071ac78a7839886f3341 ?_)))))
    all_goals decide +kernel
  have part28 : ClosedState 218 (0x2000000000000002000000001000800000000000000000000000000,0x222020222fff200000000000000000000000000) := by
    refine (b 101 (b 135 (c 7 0x10c0cab93e4a4ba6cb166cfac8087d2d4b1fb3e58b266c8c25408b4ae4b114de0d9701d814b0754c1a5e8648e6c4d0ca19381bcfbe8127d20b78ba250d07096f90acae2f25ef8977e0a3b814bb270d0461f26c04dc9d4aa344b00cda7dddf43e89c5a024b1d65 ?_) (b 143 (c 6 0x7e052281d7f2ac3a73020c92f02960fa9b3b0c9c9187c213e9bc1c3e5a752bb191c89f390e5bc1c341bcec59fdcd0438116918863e4da5c88fa3b1f53c916f0741 ?_) (b 147 (c 4 0x210ac09148e2582840cb80d2c9b0141 ?_) (b 151 (c 5 0x5a511440c04aad052c5b814247d67245873a04874ba1a0212d3c371313c421a0e7f ?_) (b 155 (c 4 0xfa89745d409c88a81410d ?_) (c 7 0xfd218321baac86723bb189e413d23288073d45062061ecf915741f0399851230badeab010aea21308d74e42288a6d3d2891825512e80c7c2e80ab318e18bad35204fa66923ffab5d8ba72023219cb20282008065725dbd44164dd44024a1bc437697328673eba0e1a0daf9bb37868de8f028ee4a32b353a25410109425df0e4de063e4b7f ?_)))))) (b 161 (c 6 0x4c330336031046d4089a536f0d11026b2068250d27df0340d6f110340c7c2f2293482021298c128c816d4189d9bc340f1d864316f1379 ?_) (b 89 (b 135 (c 6 0x40a8c3721e0cbb088eb99783a37876040b454d37c2229c7c560d229b9b4f24b0f2d1ff252d0501f00c39e4dc2b4c9b4f24b16828c96a16b020dbb9b0340b3e794f ?_) (b 127 (c 7 0x1345a875ccbccb074bc1f4dbd2868e0451dcbc49a1e1943ce60a0dd75fe1e1bc08c8324d518ba4d02c3f91fe0ada01a6c810b0f9e4da9e1dc6e4d2f087f64d051025e4da31353c4d358c8b24d3114ccc046726c6f325d13522d1530d66e2104ba61926cd84b2222509b403299b8de21111f2b ?_) (c 6 0x569b0f8df46299786f0ea987d44734f0743e621912e4c986560a37876054c1baca0441fe3e37a042ccc5ce5ff864992643ea221da828e63b0c9bd93fec33179 ?_))) (b 81 (b 131 (c 5 0x21c3a110756a2690522c929888063e43020d10ccbff2f10d4432218bca20a3179 ?_) (c 7 0x9f596b47934a70512e6e77252d4628f029440f257909adf01ac884f23e167242243896df622052c225b8348d05f3651dc2201268ae25206341a4dc30e6cd1bff2d9022253fe420492c22471f82225835650c9b228208a3c179bbf4942f074de12416514a469cc331e259297bc89a04494ba4b6512c992f79057b ?_)) (c 4 0x19c59d12686877416f ?_)))))
    all_goals decide +kernel
  have part29 : ClosedState 218 (0x2000000000000000000280001000800000000000000000000000000,0x2222020002fff200000000000000000000000000) := by
    refine (b 89 (c 7 0x251dcbc8d4dda8c4d7210e4624312df8868d1894873572d4c463911bc2c6f07ce81e01250d1760f91032510f0b145abfe6882866741f02c2f0c8cffdfa44e4650543c1edfa44e4c4f9058a63d5e97746ca2bc1775bc4c250a615052b86e11ff06abd36e65e01894cc7314c149d4f0ce44df2a14e4c2a452b8d887911c61643cd197b ?_) (b 85 (b 161 (c 6 0x3843b0ee4dc21e5b3842cb57b31c4a0f058984f050d8c4354c5794464f931570c6af133dbc43730d4cae322a1b47cc65745 ?_) (c 7 0x108fc6d00a18621a7b0fc9419cc836ce3b8dd64637b02c2a265c816da970c816f6368544f3644952549419e9cd98c9541894a21902e180a288f98c1ac3391f8951989c88510de0e2d22627607c25064f508dc4bc5836c4972f4249e1f895478407805224a1f57066b25725a291609ac867fd6bd181a5b193d29 ?_)) (b 93 (c 7 0x1d172664436828a71c1d0750c16021e96215914716c174307de68e7601a9c19a1a4417da14e5ed45b0591c7d3c488283e01a4cae1f53004f4a4731b9d84c07ca5223b571e869c922218bdd98603e0a162e04c14ec3c40c983eae1522bd8532288a8627ad85b4f0b0ac58ae15097fc4ce4228293c3c253184b6a450061625957b9d ?_) (b 77 (c 7 0x67fd9a17b45ba0285e379f220548a0a12ffb3dcc373a0e8d30d8e93c53b3de273151b64c8a0af60e88ffc1e8b132fc725ac8bcc919d0d3b2548d51255cc051b0b276dd04d964c02c5d88266e994f7e20bce4f62893e2dcc7b10916e636ae0d8f6ae4b450148d5104ccd2a7a524c8525380c240b2440d3a9e665c821ff32ff2f66ddc525e0264445998bca5cc36ff1780d29331b17 ?_) (b 97 (b 136 (c 5 0xec8427b981436b2279ca360f869ed5c2953d0ee63b4b ?_) (b 150 (c 5 0x51940a7351014266604c243963a8814594f3103327b9814b7166595 ?_) (b 80 (c 5 0x1b0684c057b0621b8b62ff8b92a2f4ecb687f1189168d3d8dab8067b09946ae1765 ?_) (c 7 0xb69521c425b32f881f090941aa20a7f8241a66e621c9e0d73329884f22e1d654672844ec6c8d0148d2182dcc0b028d8330f9d93d0e631621877fc678bfe2e087162e52a982e9719564248b6ba7816c4058489e622d62c1ccda3c0c7e2546a89461f4792c390d09ca83e4691d4404ac813ca9eae17e1 ?_)))) (b 81 (b 127 (c 6 0x39026721f0926cc6911c979441e8958686667cbcd2221a44f48a173138c624387437fc7b6be68639bfe919d ?_) (b 91 (c 6 0xe414363105f86ffb36f44b7221b4dcee61b8b04b2a2f0959e650503bfe0a31a6c4a12e61784a12360a914cdec39f9a75440293ca2720f086e6b98b13 ?_) (c 7 0x2548716e6152d85e097b2e4e6087fe0d8a121b289b8299280e4c8a3184e87da8cc0c4a2e2743e724e878982916e504d642e22a2c2e6f0e5e85c170a898dc708544d1a0a26c6e0517099788d15228dc150289a8908a5e50545c09f2828e6c504c388b02b5f350eb20188a57370bc5c8b13214f ?_))) (c 6 0x5e688d8842cc8e781bcf668363b3a4980f33032d462262520cb22c8786e421b9dc54bc2f16a0a310bc43fee63a21a303c43fecd2458a3a188bc8424872f4141a1c8c53a8d1d1b17 ?_)))))))
    all_goals decide +kernel
  have part30 : ClosedState 218 (0x2000000000000000080200001000800000000000000000000000000,0x22220a0002fff200000000000000000000000000) := by
    refine (b 135 (c 7 0x112582a1c4b008eb28221ffd01496028880509313fc74ba03e6036415975e481902b39559420496a60a35cd2b23616520d8141f1488825469d8a404978603b9a0db3d9c2b8892c112b3b0bc965319d104bc2ff3b1482b29a505ea99a7ba3c0200e78c84b1d3b9591 ?_) (b 97 (c 7 0x660f8cc961e969262125a281601cf10eb3ba0a244370b59108d82222d8845af0dc892616321a5a61e094ba022e8f8ae19a98890ff84236088c8689f1690702960f725ea2219caa96596525484372b89657128487cba02589622d0f805642208c889f45218b022d1ff6704595222594c84e4117e80a55650363e2947d9c5d01218d41 ?_) (c 7 0x371d21c43e630da268845ac150efd5885bf3650046694ff96fcc00b36340108b5e190a0883591364345bd60c8b8f08242f325010d3b08f013b2a81a372782d5905804960a198dc8a338660c3722a780a008cb7477362c554586b550ce78cd5883411216b3b4191 ?_)))
    all_goals decide +kernel
  have part31 : ClosedState 218 (0x2000000000000000000210001000800000000000000000000000000,0x22a20a0002fff200000000000000000000000000) := by
    refine (b 134 (c 7 0x2fc823482caa38d0c5a0f8b42d945c650c45cec654f9c631172701d89d0c7e6909c2c5c672fced04140fc9c653b410163f16ee421de444dcb80aca76029380b16de4682e3b8b1d03c2d4158c655a83c7cc5ff4a9e98850c597dfeb532b59bd8c27d0a54f50c953f03c1f8b0b01f7e38e3d0e121b21d7ee34f25d068b058d29 ?_) (b 140 (c 7 0x1f5b828a437e56282997874f80a1f83034529e078c5168d1d0dc35989e8fd1a158521e370dd3c2c0284a5c6e3eb227a7c36279480b0d1bb786d1b1d03ca625cac2c374ebb47c149c159e98d1a02856a60b2723416b24b8dc52051f21 ?_) (b 129 (c 6 0x5eb2ffd0a43b43fd1e64e47f8f5a6212b0151f61fecb310c662bf13c8416b18aca50c0e98c6856310b ?_) (b 143 (c 6 0x172205e78ec9125d3ede014ec0416b206908de0f83e1e1dd3e4f8710b58594135b7868ea05a54991d917b27 ?_) (c 7 0x67410c8cc7e138588d1581ac54f07949bc6f27083296fa0908f8832786862de02cc61a311d0cc124f14d1b2e5202658ac27b541e620d9d48829058d132cb244acc51a4211ef9cd14bdb8d3a01acf14caa3e449be34309de3058d0101b2b2754c0d95aebfc7d1ab22141b2129010b8b ?_)))))
    all_goals decide +kernel
  have part32 : ClosedState 218 (0x2000000000000000000600001000800000000000000000000000000,0x22a20b0002fff200000000000000000000000000) := by
    refine (b 97 (b 123 (c 6 0x86010292d7e032bd97c52791aa10115d2c033711e4a3105cf4bf2b46e4ac8254318886314bb50b0ff3101a445cfc8d24494128b84b2655970b2062b12a36946f771f ?_) (c 7 0x192863917264634da1936d23495808378023b25050c945a47c950d89406161a034ec0d05a7805a78b83e7ae602c5cd22182e4c6c17458cdf822173486600aebfcac2b02e4a74339943058fe441702cac0acbc5c3e07c5d2cec1e0584e571f0862eb29e07d5c2e9d4692c04c42c8ad5caa331643301937b ?_)) (b 85 (c 7 0x6b3107d04162b814d2f61dcc43f0fa082c8b2bbde681fa587d0426e5645ec990f869d81a688f5947b1e9a6447b1f058043f0aa4a0300e45ec0b0d599d02c0b6502dac509295c7c488fa08258286c821640e4da4aa577b27 ?_) (b 79 (c 6 0x19a15104362e47f2ea128483fd7a0f051709e03e962501dc828b8030548a08a22f0d3b3380d0acc45c51029daa8178975c1e6b0d0fcce1f4127 ?_) (b 91 (c 7 0x9744063383bfe1933e2ff858fc62258c41599c32166bffb4e2c5cf6499544bad4af342e1b220ce190b1fcb9a469cb9a4c4338b8f632221ec644f55591ec067413ba60cb4868c45c17458c4048b4b3b0c40946f5c01488786a34250220a1a5a3223656337b27 ?_) (b 127 (c 6 0x4a5ac89a4723115856252ba4c440e494629b15ac808159295c9e2f3a32b15321ac9ccab21ac9c2ece1ac9e742c0f27d4aa10892a2c128288248accf9b93a8b830b206574f1f ?_) (c 7 0x1fcba642c32550c686358642f8ccb2187e566206d0da221aa864ed07a3255318b0976b07b283e328322196341b06d54323f3482c737d954320be306b652f31179d0633a2b18d2c062512f4e4ba7d64ca03413b2dc9701a093869327fc0cd1ff25270068b1549c8bcc058ab62b2919d7b ?_))))))
    all_goals decide +kernel
  have part33 : ClosedState 218 (0x2000000000000000010200001000800000000000000000000000000,0x22a24b0002fff200000000000000000000000000) := by
    refine (b 97 (b 89 (c 6 0x4dd3283428021c83c5cf64f90402224fa30f66e17c0b582f813dd280a4985cae1e14c0c010d4114c2e578197 ?_) (b 144 (c 5 0xf53209127625513106124c868dd64459ea4c448b1702e1a188784165430d61a8b0b57 ?_) (c 7 0x695a6da472489f8159ba64120a0d311ec0a2759437914105d6215c7a6f221e4da745709a98267b0222068ce1e39488fc0506988bf53498254a1268287053d9b8120974c272e1ab2102a72648ab9027a223e207b4068186cac4a0340c4a0980c2259697dc989e393381e4f5908a99020d0341eb211570b ?_))) (b 91 (b 89 (c 6 0x3f2642c626f7e1d5b4224c804dc4c6be883cde08808680b6d528441fdf8b816263181134aa498680195a6d266e77917b ?_) (b 144 (c 5 0x650d028d22e22e647a1bc4cf66f2202a0b10f35bc4d173a1ec1791051882e650d3b ?_) (c 7 0x7182c88ced70784a729a4e8f30f3b45954fc0782a04320cb38580bd709bae1dff4e8579d6533954e5f20f0d0761582c5a0472620346219338b81a06a982e741582c88a218a2cf66e09c0922c5773b110ef32075050a988fd952e6e0d0dc1a7603d94de1ecdcec440b8141a326f0b59 ?_))) (b 85 (b 89 (c 6 0xf9acca0b15c5e020340a9a06dc816c9ff3113d0227e5d460bba18b580a3107b2898163924c34088f9dc67b68464c0fc0a9c8bd81f9741 ?_) (c 7 0x133d9179b220150c99604c40a262982c3674c716e05167b3b14e324f0f60a0d328489155035365c4899415dc37068891605036742d644d045173a10604094c8288b1f4ce680a8b9d0839a152abbc883e21ce904c4990d3dc120dc247b1f1111612ca45cc86e0d593b01 ?_)) (b 127 (c 6 0xb2a99465833b99c5c1733956741ac1f2e048732f061280ddc5c02763350205e2cb8440b00e656aee1da160c4cbb92f073e4e5287c4db48c47218a77d593fe2e0bac812020b4f ?_) (b 163 (c 6 0x1ae5f1d746449b58e4ec66ff9bb5c724e0049c930f1309c133b0540d041b6f87282135514c7a0ad322e3d498c8973ba949e0917558b ?_) (b 181 (c 6 0x9332826d1458e47e134a6251f134ac6b1969171263d0562e9a768b02a6e51408c8887e31c94562601a0800c3da486264153271ac691665c642c8cc89ae0f270b ?_) (c 7 0x760f24dac3b3f3453a190b0650ae6ffdd867930f130b2165b8f83f9e2c9b64ca600633ffaa69058a849cbe39d464770f841fe5993003aa69153b7b0562f811e9b50433899044b80a180393264542e2c9d082332224dec82765b8e45d107fc8841fe9d133e5049c03698832209b48e45c20c8994328b2049c2e222684c4d1121a2c044e8a82a19173d8d7b724526157b270be3 ?_)))))))
    all_goals decide +kernel
  have part34 : ClosedState 218 (0x2000000000000000000200001000800000000000000000000000000,0x22b24b0002fff200000000000000000000000000) := by
    refine (b 127 (b 154 (b 85 (c 6 0xd64e041b12925ced6422149048405289049e4ed2089e67600657955908994a403107f96482293acd7862695e549cc4133924c2c4d134a21b279389a4f599d ?_) (b 88 (c 6 0x1c68300cdbfcc329f282c29314cf0220c386f3e4e0cb141213b3d3848e49ccecce4225ddf71fe4383b1719fff304e0b222ebbca4979f59 ?_) (b 79 (c 5 0x16a373b2a9025248b17fd2a82208d87a55154ed44834d ?_) (b 76 (c 6 0x8922b20bad60c17290f42e9502e1e6db51422e36c985d37552b0524cae360521e065d0aa6e9725411ac3b0f4d ?_) (b 97 (c 6 0xc52b1cac8115082864120251add060d7ee6737e55082465510f09403087fe27f85d2be5176e3fc05e8dde4a57f300d2a9d8f41194132781 ?_) (c 7 0x137789b6e668aa3b04a64da04917fc894a6d04dbf2841e509c16319d42e20ff20c8bcc411dac8836e0a25c162e2725c4eb30e0ac9c021737cea87598f370ca2e25c5cb2653b4582ece408ec1e6d2093c18031725c2ecb9dac86d7b2729c764109c973b5905c22412cc78b30e6e0b8b2093b83c5 ?_)))))) (b 163 (c 7 0x560a4f6d43ba3cf5649b0198c036f9d09d4d87819536f0326d1ec62215ecdffbb15cba2b6b1c9e89eb54eb18b8175d3b8124f3bfd8131e278873209024a4f41484cd9f6576304e7727fd85d378f0a453773ec529e8f3d1366d6404913186b1c94864de02170b ?_) (b 160 (c 6 0x26cea6456062f09a3a9910674f44a102b103530564e6f4d110569d0f30bfc63e34d104945c0f4743781aca68ad320de26830323cf42404170b ?_) (b 166 (c 7 0x2217264da770ba126e0201812995505e6f2611264222093a99964317250a211530b82e4b3a208392f20808535c7fa0ad45cf440a190202104dcae22218bb18ae110b8b53e4acda4e488a5642e0609d4c2f93010b ?_) (c 7 0x189ff321ce57f928021627d71feaec631804a67a0b98c695300829e67ff687b6a5dcaff00caa0bde7f8654a81ac8f43d532748bbaff4ab1dc7f812aea6404164b82c5fecac008598c02fd8550326806e3fcac5d7f9045ce3013d7705d768085cac14808582e0b95b18c9ff05719ea784e1309c26060b3180f0331ce802533d81 ?_))))) (b 135 (c 7 0x2706594630cb8e1f14c698e290b0960bc730c7fcc1426d9416237e76815f6950cecd13b78a4059d29886299b030647612c14270b6f0ee22065615dbcb53f594a58c3a907f904158aa4c9a76190440210534ae4e0986ddece9d6f02256b5291f91 ?_) (b 169 (b 97 (c 5 0x96d54e9a41a47c3c630f908985c4ea085d0c55045042e7e0b ?_) (c 7 0x4b630887c1f889626c83d2c02d8889973c26ae454316bcd044c707a59d8624ba8f749317b29ac9dbc0313883031fcd89e056325c164b2b3b422f94d8f909761b3589603079d81f4d058c994cd0c49a7621b299c845c010644e2243004c61f65015c54b0093607938047dbc37cf4c76a4d9f89a951f2141 ?_)) (b 97 (c 6 0x25a342e130ac436302ec78e098066c37898f82d1bc60147e4e2184faeca00c2daa0ac9d0c5c2713bf ?_) (c 7 0x530080301258993a4b17004c61fa58023482d2c5c278e298990bb51585327bcdc696821ca75c6bf131f03fda10e189c1390dbe743f2c4421f844021f3bc30fc3f210841ede4e13cea0827154113b6b66ff8e5344d86d541fdb93908b98831398a2ca4e9d01eef313b015938642d8669bf188aa278d171d ?_)))))
    all_goals decide +kernel
  have part35 : ClosedState 218 (0x2000000000000020000080001000800000000000000000000000000,0x2222220002fff200000000000000000000000000) := by
    refine (b 129 (b 93 (c 7 0x618ad4b4baff1cdb4a53b0061f6dbb02cc61f1b40e1c0331d983141997fa6c91af013709a1e01749ba76055b5d218808efac372d8efb431998765e4daf050c425b5811356a398ec8f01c384f777e0196abf8f9114ea51de681537528ee44144625d356a63814f08f373331894b5268464a06059ecab012d1d ?_) (c 7 0x34c9761f331ed4e6d2f18c03b517b9809b9815b4dfb340989567b1420932ffed57be8f62f1b334cacbff074b6077b55eca0a21814c402b28c46c27998bc1b578280a3f317d8b0af65050d9f404afd36076a12ff89b57bb835f43603a55fe11f2b282998997d1da69c81da65fe9b57bb88c1a665e97be83933178d83a62be8461d0760c9913c5ff4d67 ?_)) (b 147 (c 5 0x5257798ca3b14b98730f21988d1931b0da14cca995df4396f4c6fa1b15 ?_) (b 159 (c 7 0x571bc7a14af0d8540f320655ca615ed08a0663cc805eb768355ed468a295c2a3289e2a0a3794a9e371911526151b314464f1942b91febd7d5116aa6369dc54bcc71281a8a0a4dfa919329f55c37ddb527d051595 ?_) (c 7 0xa530cf0564fffc857a3f55285292ab83ea775fea20b51d1a1192da82500de8032e76b1d142563a9ca867cf3296a63ad514bd931b0951b2a198c4ae29ca8388a318ae020a3386769441ba88cd2a3e148180a02866618f8cca8068d51234076aae15ccc5e0fa88a6515abd8360fa2723299efa6f30c32673798653fe3869ca5e5a918a2d397d0505b521cb9864397d1d15 ?_))))
    all_goals decide +kernel
  have part36 : ClosedState 218 (0x2000000000000020000000001000800000000000000000000000000,0x22222a0002fff200000000000000000000000000) := by
    refine (b 151 (b 101 (c 7 0xa2828b1c9ea514784ac7228b415ec081cfffb51e944ec3736d7a08e41baea045a517b231af9ffe165420a773e88a52ca22976441b9285e41c716bd81b928b5ec8bd31905a0a511785f6258c59c85e478290a83864793e057b459f934044f86a1c43c78cd447e4d034464d4f07 ?_) (c 6 0x6fabd8ca41391e8f6168c83e3dfe832412981a3eca722203e8a537b1e9a3fe0cb29c91853233f006f619048bc663f208086eeb00a7537af01409331b088042b69ad466460d0b ?_)) (b 131 (c 7 0x1440e228b8ff376f0b11998fc03df8c4f415558c4ff14829dc651d4511847220218c051b99a092a19065bc2c723e1cc1c7d0b0d0863e00bb47f1e12e09018b0bca64dbf3306f165fa187f2e8a00afc327aa5c026e24536561b8263c8c4895a28e86b19458023a008281fa10d6329a012312e0f4026efa158e8c81f7dbf453117 ?_) (b 127 (b 143 (c 6 0x2b20975fed75580ad67608c0b6e016ddf4e41d669f4b705b6e4672ce09c4c9ead46769cdff1b6345c13c8a080a72558e4a2558e53c396f0755 ?_) (c 7 0x251688c1750a4e0623530ac5e1da9c9eb2070dcdaba2d094869b511f00c031785a032b1548aa23f162fc0c2d63128478187d5472252b08f555f81896d45c5d07a824f368e48c13b48f43128ef8cb86391f1042ea086c62aa3e86cf6722e00dee2e340ad640c4a36c68fa41066ba198acb4e41b2086b050cc56364165bf170b ?_)) (b 123 (c 6 0x46f35f8466f98eedf9f35f8fa2dec0672e328a2e3f0020746a28f63f11aa94823c042eaa8b3f31 ?_) (b 143 (b 129 (b 163 (c 6 0x164330cff8a8d6360890c73d1cb8c8a95527047fecfd1559ac6b0daa8976b193b0ea6e4f029c60508c5a811d8cdfbe92e0da5d54d1191d ?_) (c 7 0x6646325504eaa2049c55338ec8ce43d91a94836aff9d8cd5816718f6fa27b72a94a40c186616337e2a4ccc776919ac0dc088df44e3e89c7c993680600cbc095e53888aec3032fc16c3973301e06434b8f87dc5ff00d2e439155968c80331cae0415df80ccc1b1980635a1c08f89e2b1ecd6765aaa04f022d04f023b55ab3905 ?_)) (c 4 0x13845168812b01828749c0f56bf ?_)) (b 147 (c 6 0x198450b48b79ff2e35a19884dd4988e9a6651549e232d446f62a80d14142340814f619aa815a95d9eedc76fc5c0b0dd663a1a6b6430faca070f23318b ?_) (b 155 (c 5 0x3e57e0621b551c8e8b87b1c82ca43d8048c7b45168e82d7b18e57450b0b28a2d15058b ?_) (b 135 (c 7 0xd660b0e8011291812b2a8968a4012ca028a3b560048c11b28e411ac806acb414039688c2f1f9131c2523144ed454088c7c631286f271191e9b15cb45745012b003012982865168089c76545f561181efd542d768ba3e76b185d030465ac61680958bc5a96804168f80466442281df82d768184618cb48a061680958bc5a9688e442fbf1d17 ?_) (c 6 0x995280cb5199195601df8d215cb8ca295632cb92e325a02322c8d4b5c642e8b6ace411867d52e4b8dc46ba2dbf1d ?_)))))))))
    all_goals decide +kernel
  have part37 : ClosedState 218 (0x2000000000000000800000201000800000000000000000000000000,0x22222220002fff200000000000000000000000000) := by
    refine (b 165 (b 163 (c 6 0x1d1dbb5e4971e2ed87fe9902b0ff1e45dcfff63118a8094ee66c3fc23632aa6825b0ff0ec295563052555d8f0d ?_) (c 7 0x8b7d268a404be9347b2920918158180416430200c4ef51d63cbc75332680631d71fece9a01998b8ffc376b1d8ced1d4ce3c7423198bc1b80cc6662f295b790459bbe86ccc42198bc3d88ccd031e17b1948631f63cbc293e99bcf18798e99865aaa6646c3fc3363036ba250fb8a2b9d998375d2b20c78ba12998563e082faba758f690d ?_)) (b 101 (c 7 0x1d25b4f1dccc0ddb84b22c34d00cc72ecb67b1f810ba0db0c0d048f2b0d0ad141386b8c0d71e8a44cc4b11404c4a422b7db28b31114a4030d0ba620d4f0ac6c9130c3534842307f1e272b09586913317466624c81bfe2a591386233254d1d ?_) (c 7 0x451042081806048a52134f722ab4091474031e9020198cec3a12b4a68d73b2d91ed23ea14ba8a821a085034c98f8d345e129345e3a07fcc5eb6f208d8c0645134b6f211644b679210f45633208d29a1a1a6ad92019e522fa16722f3031b034530198de5347717fd9c310bc62f210c3a1241451e4620d8c4770c6aa28c442086abc9ff6a94ee8f679046f636311d918b ?_)))
    all_goals decide +kernel
  have part38 : ClosedState 218 (0x2000000000000008000000201000800000000000000000000000000,0x22a22220002fff200000000000000000000000000) := by
    refine (b 165 (b 131 (c 4 0x24746225d9c4d1b978244d3179 ?_) (b 91 (c 6 0x1e8366618dec6d99b55d0954c4798d74252d2b258661eccc7a18e5cb4af17fc19938665d258ed050d9683594ab67b30158bfea95b8408cf5e64f64e1186caf79674d ?_) (c 7 0x1e775affe0b207ff05993da6acdf402b5dbaf237270cc5a688415d59f53d8330de88f6876e5281a13ebd981a868b1fff290ba0d83cfaab2d066ca7d79051e5667d45988fa670d1173204bd833993dd289e3397295b ?_))) (b 125 (c 7 0x52910af0c0cc63d0aca61594d140dcf803167ff187cea48eab27ff741b0a93edc97116ad6c141bae8a68a6266018cc01df959ec159b9b6bc8cb50bd75feb65a8c5b42f23dea7bbaff36a78b5bfc779 ?_) (b 77 (c 6 0x2d9a291f5345232e7b05ad67b2ac74f20dcdff02f190d998f49a06935a4b6096031912c6c744b1ec0da4731317881214d91c5ff ?_) (b 93 (b 169 (c 6 0x45b72a474430efa81d033183a8a0e9bcb8a9b70ebd80dc7cad61fe5081e2ff803a95ca680d2b258949a1dd169 ?_) (b 91 (c 6 0xf42e999347babfe1e93717fc651e49a38c9e6dffea09cb84b28ff69a909a51fe69d4eb8130ba662dd1ff1dffab347fc51fe13047362d4d7bbf09a79097d4253c9365cd352abc3 ?_) (c 7 0xb49a6e231370c0887ffda4455b2ac7a4d12eba25cdd4a9a5bbd99806460f50cea8b7e1347d57860a3485a57a5d75ac6896d58c5ff1dff68bd948531290fd413973d95786f23b482587fda8ba572b1056a20ae869031ea98aecc3d43bf07c7ba2250d ?_))) (b 61 (c 6 0x2d8840a1081417ff4435ea4d7ea7b15f526b3da684df4116a5ae0a018cc5a3aab02b5d22e8869384f0de89acf6b929 ?_) (c 7 0x453c8d65262ff86845050ac6c793e848be64271027d3987859fe1b12e9f5e64530cc9da23c8b757d40dccabc156b965cea4f10945ee6548f302372e3a3ec460a5790834ab35948ea06f17fdafea587f9d5c32e3ab608c8a52210e9e44c0d9f4cc337d84a3a0a2f7b ?_))))))
    all_goals decide +kernel
  have part39 : ClosedState 218 (0x2000000000000000008000201000800000000000000000000000000,0x2aa22220002fff200000000000000000000000000) := by
    refine (b 101 (b 91 (c 6 0xa2712e564d30c2b69bf134c6042722c53864d98c8b75e1966d37e12afc8bc33148998623345 ?_) (c 7 0x2f44d1f12875c70f96e69ab2b23c2b63619875614c54366b913310da200c7e44b4688d81b5e7fa6998860de4837225a620cbfeac628a4096c2dd16181f228ba2533052ac0ab60284da0968ceacd2e77e394e6d7220565a45730b48ab6625248814ee29014da2e80d3d144b01894312b04b22c34d8121 ?_)) (b 125 (c 6 0x11a194a8f118ceac2530ccc37b5790cc332b0be6d863a0ccdc293b9e467ea25118a61b8f31 ?_) (b 181 (b 69 (c 6 0x3448619929f62319b1866258f9588663450822b031041f09a10145a5e5268856527d3102646176843603451dea4848115c061b979d82f215b7905e336323c5ac32b06e6cd5311d ?_) (c 7 0xd6a90d812c0bba683df28d8d67ba712fcaa7a929c26fa13487566baa7449c1448bb8125d129520a460184d14846a90eedae6b014b7a208ffbd948408b6ac9c11eb9ef442340d489b4d2e91e4a5595771fe5613331d ?_)) (c 0 0x0 ?_))))
    all_goals decide +kernel
  have part40 : ClosedState 218 (0x2000000000000000000000201000800000000000000000000000000,0x2aa2a220002fff200000000000000000000000000) := by
    refine (b 143 (b 77 (c 7 0x6b83cd5b9d955a20947c532acd98da2d203cd676b704a2bbb69095564463349c8266ec369f2b1e80c8c232d204333d31847362dab06c3474390948112a0cb427220e95434841f4776315e6ce412ff9caa50c4c6bc3b34ec09cd9a62718d364613391d79 ?_) (b 101 (b 91 (c 6 0x23168662dab08c4e133927c325920415a44f9c9e83339169281a1988ce58c15df84a23099c84aab919b205be056662d0512cb83339118d857dda5fb44a2d9b31 ?_) (b 79 (c 6 0x47a9f4d86cc4250c4ac61997f9be9bbd1f810ad36912947c4a1a068157e4c9c80a25912d ?_) (c 7 0x5d813ca3d12836624f86c7c35928f4433a86cac1f1d4accbfc1bcb8563675bd810f45d253199a635aa4472565a0063f2209974c43d008a512b1ceb7e5d7fe1b48d662562e86212df959c9984e2140aa58710ee7bf0cff9d873bb0cff93d58bb067fcc49c379bfe25c144a1a4877e4e3ba939c251b390d ?_))) (b 165 (b 73 (c 7 0x204f20d01d37313c938119932ccc769ba64ac9b03012620d632307b52270232b690ac1e153bb91022d2b294cc04c08b47a076e16835a1fe4c8248d8c14231dcb467adc0b7e91811dd32633118c34945498a45727913 ?_) (c 7 0xdd02427903ac61a074067a2e6fc0656266e4bcff316305b32030b4ac3d1580ccc99169758f43fc145300bae114fcc94e53333b4ea564d9d45a0642a6412c646164b46631868052d40908620d0cc31127fc092e1b6e3a4a130b4690aeacccbf15e77bf136bbc823633484cc44f15e05b1109cc3633fe26c630265ffaac62052d061ff46a533b71d27 ?_)) (b 93 (b 91 (c 6 0x304b52a601cd8030441461998b6944a5606b182306b46944b36d239854d23ca0737fc0dea6474433d1ff31 ?_) (b 139 (c 4 0x3f577ec32fd86622aee43ba991 ?_) (c 7 0x6569b0f89c1f31d2848a18f8061b5312206a59b10d8e0ca51a58d3c618346f99b1c3f7e56206fc5a01869298ec6133bed2285a6fcb52c8192e750cd56b503532657e0781a5c7e4423638b7c92d05b320681c8a18284cc8db956260eff9a322d23acd30e62a65acec11958f4a31ecc8d34a15b1868a54c84ea452db986d213277d31 ?_))) (c 7 0x5caa4251594a7727918561a18c56d20dcacc431ab3305062464f86908460d0c6d3a27b558e873278acdc260ec0833068289ec70ccac75a42eeac34ab0543270212307c4aee4088d3e9e62408e862910ac03250fc08baff2b33057d ?_))))) (b 139 (b 163 (c 7 0x7504c6465efc59be06e3f45967235c1481090a1bf47ae9c8b35d2a44c09d5a18c810a0fb55ec7cb31d86a6048323b14a7a1c59e8279680574262f630bf395d1785b051d8731f160c99672263e0f96a00b539bfef91945c7832096325 ?_) (b 167 (c 7 0xdc642605030ca8bbf638caab6384864f4c99b026720184c2457098c832ff058b1f0641309250ec650c898395af1872b5138319cca19a506da71e52af4c747828a5278fb1d1e52c62d60c3e639b026ee29252f ?_) (c 7 0x23c05571da3b1645da8136580ccd6b36298241905098617fd99680796666397b188b598c84fc7a6c0c5a5e07999285d45cca3c061f06e68c1aeb1801f6834f43e120d974975e7f8028e96b187c0cbf2ff8c46a666264ba53459d916b69b01452c65e338dc03085c7963e631923b1f424f4031fb51339 ?_))) (c 7 0x5d22dc64a662d824661d9a644ac5e32f1c332340866c619958690ab677e664a5a89433631f4acb4145d204c609b51565a812b18ee38b2e97e8b25331d0992b31ae9a65d7fa9456d24ca048fb513652576643250d ?_)))
    all_goals decide +kernel
  have part41 : ClosedState 218 (0x2000000000000000008000001000800000000000000000000000000,0x22222220202fff200000000000000000000000000) := by
    refine (b 139 (c 7 0x378361ea78950effb986c57498f4dc15498f48c740a8f65593fe42144f446254dfc4647fe19dcc5bcec15072a6573b0de764752024094f0d89f62935301ea239848129e7a52368caa53b3cc99319474472a64c80c1233288a81251230a24b20e654c2d9d81e4f733d297d ?_) (c 7 0xa6513b16416521dab04aa25d310bca623ca47c2c9485a38fa1d8e8668352a3d1c620bcec3e6e0f804a5358424b1f00aa80f263d292d3bd3e68c9976213d3447a3a0dec0ff72b4474eccf1d86ce7260cc18c56e5bcec830494a9d5836778486e09334702b3300d3cf43e86d764c7d1d4965228e883b865d533123 ?_))
    all_goals decide +kernel
  have part42 : ClosedState 218 (0x2000000000000000000000001000800000000000000000000000000,0x2222a220202fff200000000000000000000000000) := by
    refine (b 155 (b 177 (c 7 0x13d8a27b0580a1d1d80a5202488c4f514033191411119146301050e9983302c2a3d8573d1414011982145d72cc42aa523e0a4ce0cd14a6363282bd92a650b1763609188bc1c54df96c761eae4763a2af201f01198d8157e0f81bd8016b0b0d ?_) (b 193 (c 6 0xf20701fd47bd31e4b51d14815faad48cf2017d95034f2145e44610828a904570c4b41f371e462463c87c021a760b4ec31a9bc94857290739 ?_) (b 165 (c 6 0x3d88433237d79238361a005ec960287401828f883da992d08f6a2f18bcc88112c866ae5302429955cc8f2ae9a8909d9041b029042c2f118b4661f0729 ?_) (c 7 0xa2f2077b649041d950475b8746c1d33cf22a0572593fece2955dfa73b3c55941402e782a3c8eb283a02faf62d5e4bf0d2659200ea80233c9ff050b0425a3703e5a0a832219e0b2204857fd920e7953b67ac8473407d151c1f0443f2a7642822d727fd921184441fb69944577e20ca858821f0fff99322950729 ?_)))) (b 159 (b 151 (c 7 0xae990511466253abb8f66e0c86857330cc33c0ff3ab1ddcc0ff1171c1eac885d4f26e0191445c7233ec4157250653e8f0d91036d14f8145d0adecdc1a1595c7a35cc99ac8995d110cc04967929 ?_) (b 127 (c 6 0x644c01cb375fe394f0ed95131c808aca4bf1956c6f5b96d7ef6148bb5227863c8f57e1391 ?_) (b 139 (c 6 0x6f118dc6f3317993fe5b051bcc42f0c82a0a0ce6c8862ad9cd3c4f16ce402326a96deca43b84f0d0e538af0e722d82a269e0980d492268afca7fc6d5f8a5059114ee96c29137d ?_) (c 7 0x17e4c80c47225fe18dd5fd582b4501c8b7893299195c030281c4615e66b22300f19960315c8a294806039e852032ec8aac019dd2c48818f564c4489595e624603914462aca4930ac8b782961ac88cee45313313 ?_)))) (b 151 (b 123 (c 5 0x2912e3b77ab156773959228446e17e39590888a425222c88f80a7701 ?_) (b 165 (c 7 0x14bc80c233a80ed41a01acbba06e9979a6620ea3c3da51f60c5311118cb2d01330f276347fcedba7915c2fd1657d0d87916745f4142bbc94bd8d3fd1d45a0d653c8f2c9ff11834ec0b43aca0d7dd11e469bc9e948c8522af740f657d1f4523eb2e994ecf2a5946c553ab1c4a1e9575ffc23129d6bc3ce67fabfac360d19910cc5a19918d17d050f20a2300c4653339115 ?_) (b 135 (c 7 0x246e230ebeadd7e16412464d809e41d0892c02793b0c7667913766777fe60031e533318cbcd30c8463656165d54a2cd88960491b2866020af5e118dc7866a6f2fba2258321b03367d679d12912cae178cd4c4b11c791f6a5a8f82211916d423df2b91 ?_) (c 6 0xf5ce0d1327a3a8b58c02fba2258968a259e803a2bf2908cea012a7ac63129d6bca93c8d91e1a1e58d32b512cf43d012991 ?_)))) (b 139 (b 163 (c 6 0x16c341e05eb7c923a61a6a6c648b4c955f96f0cf41c04c7c5b07570521e1cca74c07658685213053d39 ?_) (c 7 0x4c153b026fba2c30a6575b291f0c623d112d5cb0ff09a9cd80d3b06ea22999df897fc199d8b232144667627ade9814a4f41cab854536312a4ae89d87252116541505c31f0a2ae1ef0da6a64a344ec0e74cccc9510de541505c306651390cc1c0795293d430bc7d2b854cc53632642a0732cba4314c540e660674e54f4c70f70c33072591 ?_)) (c 6 0x887401050af561d02852fa0047644b42a8cc4a12cd87e3c2902b19180e8087e3c3b148032233630d ?_)))))
    all_goals decide +kernel
  exact (b 145 (b 135 (b 97 part1 (b 91 part2 (b 85 part3 part4))) (b 139 part5 (b 127 (b 85 part6 part7) (b 131 part8 (b 143 part9 (b 151 part10 (b 159 part11 (b 141 part12 part13)))))))) (b 149 (b 97 part14 (b 89 part15 (b 101 part16 (b 85 part17 (b 93 part18 part19))))) (b 153 (b 141 part20 (b 139 part21 (b 93 part22 (b 97 part23 (b 101 part24 part25))))) (b 157 (b 129 part26 (b 125 part27 part28)) (b 141 (b 139 part29 (b 151 part30 (b 136 part31 (b 142 part32 (b 148 part33 part34))))) (b 161 (b 139 part35 part36) (b 129 (b 155 part37 (b 159 part38 (b 147 part39 part40))) (b 147 part41 part42))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block7 : ClosedState 218 (0x2000000000000000000000003000000000000000000000000000000,0xfffa00000000000000000000000000) := by
  have part1 : ClosedState 218 (0x2000000000000000000000023000000000000000000000000000000,0xfffa00000000000000000000000000) := by
    refine (b 83 (b 149 (c 5 0xa64d351ac5a35878a5fc7e1497c054685756475339 ?_) (b 80 (c 6 0x78f8232c9dae40e5214b15330614a0cfd0e4ca8ebc391ee94fea301d976c078f9684adb168764743948fe1e4d79 ?_) (c 7 0xea0d4686a14c6af8f6db1482bdb4d21c6a7f7d0a44abe3f230ac59870347f51a69f69c76108781e0e1ceba739a7f878cf4e07a9e7cb2be3e30e25b68d0621a471901e8e0398a344a03869a88edb469c8390d09adbab688e51c232f89cc51afe04e3c5606afa649a7ea636ce40d109f81a2907f088e2783c3465db13a320f675f0b447d34d79 ?_))) (b 75 (b 86 (c 6 0x8c4c117b047f75391878345119c1a3221d853a1e3f0b184612e9fc3dc41e8c8be5d0f0ec1e4d9379 ?_) (b 101 (c 4 0x26b683d2d3ad7b3c07871494e473f ?_) (b 80 (c 6 0x289741633bf9ecb23d9fccd1cf959ccd58886dc3ca907838075d1687ec2332880e3f2f2923c662b2e85d0d1fa9a78f6793f9d84ff113d84e61683534877d27 ?_) (c 7 0x5c8deb92b164de07871ecec12b6a1c762e81d3c9c4cbe9ee75a30d4627f038fe162682de4bcf7739ce4bb21592feee7125c27d2fbd12bce3e937dc7f1a924bc0991dd452a6ba1e418ecb26f10e0d3d2687914ffa7b385e4d309d90673b70f184ced90ac34e18727a7 ?_)))) (b 67 (b 79 (c 6 0x1e290d48e320660c1a3f4d0d70b0dff9ec647602e7d889f11cb964e7266d81ce665551069e2f51853fe11158cbfc266773e1 ?_) (b 131 (c 6 0x1e423434e8d4113c94ce47d2d8342c64197b0a632295920cda2a8fc34deca04724ca078349cf23f73 ?_) (b 139 (c 5 0x1b6169a399e9fc3c0f03cd3fc1c0e6e74307dc838364c048f42793070793784737b ?_) (c 7 0x277f1fce6054d09251611a893510526831057f024b986494af02544f41f6c2c23388151c248a5b6030726c68499242d846ab9023ce8d36cea86e67e26a4c2239939260a28b441c271da8d611a8388d833682a4bd81e188c9263b075380b191d89e7d651ecfe3f73270d11a733d249ec518457af7751499c141c99c24323b039b64e1a2bef40a0d9359 ?_)))) (b 139 (b 79 (c 6 0x24a25ce896a1297d44f44f1b6320fb113ca2bea635d866d858ca685e7326f089e0383ee4e64d93 ?_) (c 7 0x1915e125f17c36dd8354c5127adc980b6104886326d02cb69e7a0e11ca553498b9611994412432381a627a4d3b33c3d193f9ec6d98934edbc1df582cf6b63fb38795217d6d62326513012bf82cf4db4d0f0941e4283f5c1c0f01c1ea64de11bcb65ca9c9eca338f4a61e4d9373 ?_)) (b 155 (c 7 0x1fc9cfaca138167f7d73052bc32aa64caa856d0e64e1397d0acb4e27db55e1c5956e29b9c1a7843059ed942f5bdb071ccaa6d8390962131fdcd9c42dc8b6c2499a9d9b67b1edccfe3b29 ?_) (b 131 (c 7 0x33827670f0724e26abca216b61a8e40326859080d9d249447514998ada789369621cc981838b621679f89a3a8951e36959185215a8ebced51c19b47c01c3c3306290b7b0e46a7b1269e0c987a57262bdcc34e0e0c81d26b600b728ee92790b284e044d4f60a3d8fc3e5305908c205a7807d23080e9c1c13a480f9e670f73 ?_) (b 147 (c 6 0x24dce7b1d96d846a19584a23bef1cb4e33fc46a613b6d84843bb19434b77224d6c5b431842c272db8a78cb61169441e95f261623db730717d26399483eaa424d ?_) (b 79 (c 5 0x1935b6f65990d12350f8a23549388db57aa8c61f9307d25ec3d38a2473db0b07 ?_) (b 99 (c 7 0xba5113c7614f4c729211277e66a16b886984a72797c3531894091f01c985112ef8123e92f61189fbe0e462a61bb620c527b33018b336d3c4926a21980c70c1a887893513180c992514cbe49612f49e07a154483093ddb0b ?_) (c 7 0x551904efaf608e4d1f7b05878461f1b6be1601b6dba4e179fc0bdb046037b00c327f0b1fce20c85eec1a681197dfec4290b38a38b2710a46d7f27052737f0642c033682306f7620a0c8a429045ec17621d9c562dd0f14ce20b5b0d31 ?_))))))))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000000020003000000000800000000000000000000,0x20fffa00000000000000000000000000) := by
    refine (b 95 (c 7 0x2b430e4446f0c94cbb54843fefbbe18864ec1c6708bf41507cd14a0e175320ea6175ec9d6cd69fc8ec409c68ce7f4701c957c7e9c8c40e0cce80f1a024c974ce0390404843483454348489504032ea64e461378382a6120c9b8829410a85d4cd8a1ce6326710432673b79 ?_) (b 139 (c 6 0x611842a760bc13260af081abeca2fb78ea1ca08827e469d854a42123889631291d7c17dd8cf122a320088ffd9bfe17c493a896f4d ?_) (b 149 (c 5 0x59068650d1547552b4a3838133483904312084ce454072ac54827e7f ?_) (b 144 (c 6 0x1d85503ac8ed047b2c8e621076524c3ad4ee6f6411ed95568c51649951253834e4a91ca24bc3932898a85efe0f6baff652268c82aa1493fb2675f0bc4d9c898a87b274d19 ?_) (b 93 (c 6 0xa61a34a39b2f600e750406b18530d2514cacbb11a3af84e8bf577621410b3fdb25f7bb104c138923882a62a0c6864644a9812438894ecc2961cce7f11b106711b12102a8953274d ?_) (c 7 0x66a09ec6759518f611a0b28a314d65045888504f6e675ac4eca457ba93a8d4111d4a75024069ccea0dc8e6a9104e5bcc223b4dbe39886e54e6f824f676589f6bc9d2e869be46dca9e0d941c2730994651327e4d2244c9c3f94afa98f607338274d1a51d540191eb47e65132315 ?_))))))
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000000000020003000000800000000000000000000000,0x20fffa00000800000000000000000000) := by
    refine (b 140 (c 7 0x5b27549bc114b80c8d7111be82b530d32a317915056b1530f5e464970a8de19a37b0f22a0acb879393dd18033cd18f4640414a9802f612bc8a67947034d2b733c69d88e711c4fb69a3988763d8d7f ?_) (b 161 (c 7 0x7ad348067220882221bcd530ff097d56216b4eb8de613911c7a320fbe2085447f55311a51882e6f7ae469c84e97190119c7aa997ce4d2f201c6915d71a42a53004227a3ca68c8016123de5042501cf2062d390b ?_) (b 77 (c 6 0xd525ff02527ea02ce326971095871411509c0955a0bf82300a081556918044c6400bf504ec1c443ae3b413c4824d7f8d02c4246bfc38e61da087a321579 ?_) (b 175 (c 6 0x644db1189e51a5284a320a9043c9c5a46bff54313c8931a76469c407ea0e43246238f54ce20b2b09 ?_) (b 81 (c 6 0x314688e3d198389a47208727f8d531049a4720e348c5bc6cc80e1887b6282039cb088d99012b4499c904f5323a91a7a1207bdade196979 ?_) (b 126 (c 6 0x2d1a0230a39c24a3d11ca55192bd88709c6287cbffdd7f11c7d268ada414a3804c4f22a17c2d6227094558d238380e471517c4e3ed8bf86215797307b6918928f48e7919 ?_) (b 133 (c 7 0x7b1a4704c4e79c93791a4337d5a1283988863db110de50431218c84bfe3ab7d2efa095b287d76f0de4a5b1f45326820959643490054c113d1e4929a323a8a426972187af22a160a4ea2512e0e5a010b218c41684a4e0f1a2e3fd7e7a18c79265a8d7939 ?_) (c 7 0x23e9408bea4cbee66cb268c76a8a04a51fe8c324a3a88c0c39938927112ffd494a3d01b784a269240c7a33abfe61fe02d24ed7110ff8fa495be491a417f077e53d0b71aff0b493e8cea8a225469928e47998fa93105240fd4711384937918fe1671a3528a60b192b ?_))))))))
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000000020003000000000000000000000000000000,0x20fffa00800800000000000000000000) := by
    refine (b 79 (b 143 (c 5 0x82ce2219d04246f87112221198c2416f243a35923f55 ?_) (b 101 (c 6 0x3854011323839130a8268d7b2b07a4907438e2260384dec2347510a2a6225445e02713f ?_) (c 7 0xc8343d0185ae48e0e14898323b7902a7e15aba7509176141c008981c44af855e464bc6f2b4063d652c8cab9499727e67292bcb244b38b66709194101a8d092084c17a08534b938044c64ac5499c55c232865f44f5f35c3d1784c1e143f04d0e324e0bbfc0c09b29be1409299351 ?_))) (b 71 (b 139 (c 5 0xfca932838d73d0a8c80b13068322a4e174262f15174262f5f851041a2f4d1530a2993 ?_) (b 131 (c 6 0x329ec390942c390591964650584897ad12e72a63d85938c832715c812c26689c12bb30b28381cd9acaa9850793 ?_) (c 7 0x62557b02ce22f2a9f85d515e9f48d1fb08ba1d5754c7b1ca377c151ea6c3f030559614b933594328610cfc5532a3b88483a9fa345543536f97818b8eb984cd650c85f85499785838612e6a41fff66aed9424054de062b2308dc4593288d1ebd5312aa80e5f0b216650901cbc65040b0d ?_))) (b 67 (c 7 0x2341e812a37376192ec4688d8aa4aa8e3ece7bd6109219e754848fae14997859766f2346f270b2397649955bd0dcc3c954bb190e2129d0743126527399c642c092aa6a085d235b85e5508ffce49c10c1c26a5621c9bd522aaa69c30aac9898f2130a7fcab76d754c28a8a9070c8440de13261507850191315277b09c273e8f6ca0e6b81605e6ffdd8e40b66ff939ec64093b0d ?_) (b 87 (b 77 (c 4 0x89791e4bc262249a022ac9a49412355 ?_) (b 101 (c 6 0x4e44a143113013144e49aca9d4c2b4291b98462762abd4611d3d883f270a31afff51fb1564532c88f94a3b1b7002f63f208027151104b25d04898f6470621219132365 ?_) (c 7 0x295b80eca2f87bb2a1832ff659b1bdae060e1bd9452f3ce2086f712e83d4865fe2b1e5743283b883f5d15ac4bc1eedc640e7319432fa264e329f4413cf3aa4b154962a9071e464bc7b448fa73449387107a933432b7b11385 ?_))) (b 99 (b 101 (c 6 0x13b984b9a7fb64348e6cbdbe9d2238e4090d3dbed787d7b0827286de4987e416d1bb26a742ec8c5854993c123faf65 ?_) (c 7 0x830caa473b08bc867b6f06117c18659552308bdbdcc0f4645e8e7641858998be0d1ce60d7d0b9148f7b2a26113178224e8991a7e189442c86e6188693847612e552308c2cb6220847612a545964c4c21836b5022eaf8ba3f07edee7265f0a0edf5c2491baca74b74e6bb1cdbe4c29d946bfc6f3f19714767a1ec9d72fb063e8680cff117fa34c2762fa4d94bd7daf09 ?_)) (c 5 0x3b113842470848bd62ce4b962b208ffcf6ca237d19562ce6f55 ?_))))))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000000100003000000008000000000000000000000,0x20020fffa00000000000000000000000000) := by
    refine (b 86 (c 7 0x610c8bcaa13038a6561c4f33e9300c7a7105c469a1ebcf287823713c81ea68e006923f233a42aff932cff09ca22341f2c387d0f1849bd2933b1ec5e72a7c3c7b11aa81e9c9f7485603607fec824dfc78f71c19064fa2aff6ccf85fcb5a0c86ca3060223a1c39ad15a2602a759 ?_) (b 95 (c 7 0x751f0082e0619886bf1f0198bd8f628cfaf72e478f4267b7501c2e03898182e869217c62f6130b94c24bd80ce9fc172f88c230b846873e2a4aa532b1dcb846369a1886cb3349fd35c41f00c9202359fdc4832304ca51c048cfc44738b095a9a338d823cf08e3de543190f6f51f01a646621b2bfcf4c418ca90c9a673b79 ?_) (b 74 (c 6 0x990c84c2d5500709d9024aaca8606802070c9787e4303898d60d1f8b5546c7b01cbca3002f64e8911aa832ff27365463626060484c27048cbc95a7b06cc20e5575 ?_) (b 81 (c 4 0x494a98a9a0a4e1381c521267 ?_) (c 7 0x28c235501d32a33d80e235516c06a900c5e2980c4c9c0c9ea8d54e42180c24ad1194c3eaa57d20c80c5e0c3ff95d6e94f8644be3d1aa86c04099e41c593894c65e52b4055430b89e455011b4f04dfe4d1784c07625b5487b65187f98a5e090bc7b03190bdf49c00415df264f046279335f2819c59f51aa899270088c3f8effadca409004bc6423551b87 ?_)))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000000100003000000000020000000000000000000,0x20020fffa00008000000000000000000000) := by
    refine (b 141 (c 5 0x1f38848bd94d71a3586846ba83414523611da43b8d04b1a476b0f ?_) (b 81 (c 6 0xd6340b848684e23835ac358d11d1a12a68ea29129abc8780a308245a9a1a935c21e0d1b ?_) (c 7 0x345a3acb8131affa302746a52b0f05255a32cad92e592a9082611e1c344d014ea2506898a6010bb48786916a684d120d1b012425b0d84d25ff0f44bc8c8758d0c8175b0d899e42485c643594239481f5f539e43c3c9343c1a2e03d1c089282e5a9a09822d2170d002360f79196b ?_)))
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000000000100003000000000000000000000000000000,0x20020fffa00008020000000000000000000) := by
    refine (b 142 (b 97 (c 5 0x645e2751ad61e2aa14360f4701b26078b81b7b1a85c7cac0f8781e36173b ?_) (c 7 0x70c81430838640a361e87cf638a38143c1b0884f5f1c5242e1fb2238ac4e13464bc2b67aa8d63b0380a1c95e783bb95bec87a1f238c87868fa17028360be9ca92705111843612ffbe89f4a0bb965c4d124def746249841708beaddac4d135e461248b94630de8f9d8784ea9c922e28ce9d9bd1f0f1983 ?_)) (b 97 (b 151 (c 6 0x871d86a0ad4cbe360dce8ff1a223c94c192a5647c2423f95e41b0104d06a70a184f2766b11a42fe1e25d7c351c8f87e1fb580aa80f7f71 ?_) (b 81 (c 5 0x34b1434a8c2d1ff354d72a437907cf2951e43c6c610245e362d82ebf4ae687a09610f8d ?_) (b 144 (c 6 0x6a611338809cb964143f09884d7464e0abff0cfe20c445f46361086e1418eeb6543d182946421b2c5461b6b5502b257b235fc7f9711af6469e4d48d7f6b0f ?_) (c 7 0x162aaa51ed464e190bc1cb60c8bc84170bbfcf6620c4c20a433df2822090d9547c0d9fa3417130bc1c9909bde3c38268d03ebe30c99548d177b2350efe185ec877f9713a8d7b2dcc26a23e34f6fed61e198fc6aa50c81e356b10c1e0d0f6aa1331061c70f09836345cd10b8260d6906bd2be0d2221a8bd19ac3ecc52c6826620d53062f600dec333a35a9634fe351f2b ?_)))) (b 152 (c 7 0x4986a923d0929c4c7b4c83e01130504c64090982235c3e22713c848380e710faa89a29c444d1b01347fc39431f3c8c8688f4723ce21f0507c64aaea1e4a20e6b1e4ec4d28c7a021f3c8c8e2fe046fc6afb133466b234ed0a9a3493784999307d1e3549146021abc9ec188f1f3c8f44f8faf83e4971750f ?_) (b 132 (b 67 (c 6 0x5b970486c652704412049e8130a0e2147a4e314f64e9d0de26793d836156c36321ad4a5885f663c1735c28f217a301cd6193d0f08f073d064ca710bc29ac17a355 ?_) (b 62 (c 6 0x4e76a702f0a8f4f06c0b98a92764e0a2393d4e3d84d62432729d0ab61b192fbfc9205e8cbe3e2fa88a949044f25f470b8a6051ed3e363c47a98e21749030f ?_) (c 7 0x23ca2be06c64138a2d86c1346079e82604a156c1319028b66b5511ebe2a86615463629d7c0f91ce2920147dec213881d18e27923c5e1438819e87e783e0362822c53ec2e2d8284e3346278dc7824ff019941cde190881738a49463b030f01d461913d46c53b273d05c7a05ceca76b0f0f2a617198583 ?_))) (b 82 (b 147 (c 6 0xe492b61956dc4036e46212bd00d3cfa4e1c932e2366b802fa9302e936524899341738ad8fa931b05 ?_) (c 7 0x1523b00ce36e12e65a9052688a14073d9fc6c7b3f994764e1c87ae2a52c87b0fa30f21e073b0905c8e6302447033d1902e427d10f1a766b1ec4c6b930f4fa00c9ce21213a3c4c1308c283897018989a1226c28c96abaff5291afe63ae3fc5e352886a060447d6acb01df7fd18ff0a0b82f2e3f88986a33f81c783243184441735065463b033d0f49 ?_)) (b 67 (c 7 0x563d24944d6158989c348085c47530f47cf255ff81fe0c89c5e0c898391a7f958f51a4f94622923581dc43c0755ed27d89fefb4b82e42e27f98862beff792fbfc7a3e2ca945e0942c7d686b0f03ca20e091e408a69a7f8b90f176b8b6137d19d9 ?_) (c 7 0x6c1b0506c643e8396c36aa0f8f4e201c6cf205cae5c1f1e9c7b4abfc1970a952e6b394eeb43c134b8447d0d96d541335824792aad98a3b538d8c8f2972b50c1c0d8c81f9f0acbe36796b09cec3f819e4713cf6d1879a7f92e131d90a1b071fc0dbf80df552669d80e47809c43f6e1e5283603819e4ed461204c136b2700c2e1f23826173595878be0f3ec28b6121b19d9 ?_)))))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x2000000000000000004000003000000800000000000000000000000,0x120020fffa00000000000000000000000000) := by
    refine (b 154 (c 7 0x13a33691e43898b836730159d54a6178aba81513022ea435529364dacd3382a1775157d42b530d03233834ed340793299b43dfaaa929a61de19c426098582a72039a8391317009fd24c8ff0d844aa27c145782dc7f8aa11b5757a822554d2d ?_) (b 161 (c 5 0x228839ec1711927f94ece1e8b41b191ce5cb116804f23e924796706ffa3111b409154d ?_) (b 77 (c 7 0x2d24904fe0590c8e79193684627150652e149249734ff498544c7946822820a8e62f6a0a8492ffea83e898452655a3168aadbea368e20111d1828a713178442d36856ac4d8b49ed415092b0473f88936343649844274d793b ?_) (c 7 0x1261646904262e0884de40b9784c9c795302b5a239e4940b1a96838af17a15b23d752dc920b8f4a6e21a159d44d1e929062149191488357a3cdbfc563a9e4f45e05d4c2324c1a69d81a91d02ea0d17498f40d4d1d4110cc5ce2238349a339546a73940da709d6e92261454c66234d1509 ?_))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x2000000000000000004000003000000000000000000000000000000,0x120020fffa00800000000000000000000000) := by
    refine (b 89 (b 97 (c 6 0x32b156444260a0a978cc1f7d8c43f0fcfee25e0f99b69d26d0c4933f2f3917dfe77177fc09b4171e454be1c5105cbc224b854f626565182b17c7826620985c7c14a32c8d83f935101 ?_) (b 87 (c 7 0x389fc870b3c80a62039f8711892434070dbd85a513f550f6323b1795a7b554d0fcb51f87d46da2041e9c56c49580b03a5d24812182cfc591fd69c936188f82dec4c9f1e4640e389ec1b27cb3467eaa145367e1f1301 ?_) (b 77 (c 4 0x68f2421fc445e1305 ?_) (b 102 (c 5 0x135ced40b0bce8e249839f84d3f5500e0d43b16d40293524fca7498649aa31f13 ?_) (c 7 0x3e994024f595394f463b0f232a31dad83236191feea7b0505c043c8845d26492f0020a9a1669c3f0f8089c18329718d79ff465e9dcbc770902c32260ec025e27a9c0227061d8e43f4f1ec7f02ebb20b9fd1a2c8eeec0e1dd49ec04ac8ec3d898c81c0b93464765f060f4147b190f632260c81cbc97557587 ?_))))) (b 83 (b 87 (c 5 0x1c400828caa2231474f12aa08d92aa9a549ecad890e27ead3913004537919 ?_) (b 80 (c 4 0xe3bc5134abb210476524b9fd1852072d ?_) (b 164 (c 6 0x75409fc793fca80f3a7d0058f75288fd54cb07f1e4a2381c7e42acd88823f7d13079c5158c8147637c640a4a3f4d ?_) (c 7 0x22710f8046708d64e27a8147dd407d04021ac0ac9481a6f8880e463d9047c6701251be22713999c3e5a1294628ac808a205712fbfc7b8f158b47cfc010247cf24181223ff0d6259caa05252bc0a233f00b661f3c96a68460683834ff0d1f84a052d33ac885419f9bec57501c021bf64d7d ?_)))) (b 77 (c 7 0x5c5e874116c4c0909a222684c385e43a686912263213a2e65589ae8d37ada08a33999432820b86c3aa8d713444641355210640a433022220ac55426b24f051251239a3801134d15a26323880413090515 ?_) (b 97 (c 7 0x1c45e0cb2185048dab62e42824f43d848a899520908854dfb29c45908826dcde272608e5cde1ec5c7b21118a8b975ac4149315378a235215905b970a9bc5c221440a2ab2288141315213f55 ?_) (b 101 (b 147 (c 6 0x5107428225b03cb834ff0d57ac851072db785a6d518daa3853796484d5ff20b4c9a6f1ec2b1f15f26021cb88296a2b18c78b2215115 ?_) (c 7 0xca8cc50fcb824fff558ad44494d3c2497378fba8e5174e8058a378fb68733dd881436ff42d7962050f50ac5af2c4d3fc3564014835eb23795eb23e5a3d9341194eb4477501d24ad0c4a20ee21204fc9b9b145ce3ca53b50145107388da73019d0e223412dc4762135255a623289b0aa74989ac87b5982a2446395d41a49130261a49311f15 ?_)) (b 98 (c 6 0x4c9a211d8b713388a93c14455620adb82afa0a9d5bc4c2f1f44d531a05cbc7d4987e2e3a9e9128d491371071247a0d05c930608ffce4de893d8a8175b0b35a491508f63069a9d19 ?_) (c 7 0x4ed18ec2d068640f2e208cc71cf1c61c578f70e0d130b61a9a32315d41a2d97590667b0bad8fa26099340bbe8eea4170983cbc19bc24c2b6a59130be343f2cb8806855641536da8998a9d2f1985 ?_)))))))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000000020000003000000000000000000000000000000,0x4120020fffa00000000000000000000000000) := by
    refine (b 97 (b 141 (c 5 0x27810b8361a678ced61e0dbc8360ac9c376a991acca176706d26253f1bc1ea3092f ?_) (c 7 0xf1a03c442c07059dea68502eb2611108f1e5e3088f3b5a28c445e1a00a6ad60d8392808d6070b80e03a380f1a4681c2c44b4152f412161a81cbd44369781c6a0362ab12f397906b5f3493a14f517f8ef55e98c9e4c6f085ad540a81527932f03557540d6e4625e61154154c204be8cb212045d6b9811734602871b0550543885940d97b596a35078d3f ?_)) (b 86 (c 7 0xf515904ad57a8c2425cbdac46978b8d482c2128b41a168345c720b4da9a6a184362656904ad1737d2e9b0d95a68aaa95a7aac44c220596c8e151635a25248984584af4384a498304c541a127a82a26b20e0669a491505c3483068441f140ab094456a04bd3c13088d87a5109134de430381a4d1b3586a4d211ad1e5115553f ?_) (b 95 (b 141 (c 6 0x11a252184a27268159c0d1040d3c904eb4615cb8b7cf13b5b385a4c928f888ea250824b461509 ?_) (b 87 (c 6 0x5c670fd3a681753a49b532b6519397b640da69d44951105e4244d97824ac26a48021a1e4365ecb2d93 ?_) (c 7 0x1aeeb489a01874684c3393494833aa48341f2d0bdb411308564d49872f5251f096744d09a307c5e5315cba09ea514e82e6d12846640daddcfc608c392584791260c1a120e35d6e2255106872f088366416888172d519782e179ae681b323e1784c754943b08ea790d802220443656054d1d40a1b2f676b ?_))) (b 83 (c 6 0x128345a82391d4d4390aa34d67e44826721791a12fe329a82a85e0bff1aca1c8a9f86a17bf8fdac145b0b4cc2d830566457e2a645a16c1888150363f64830685714755f1307 ?_) (b 99 (c 7 0x429316d52875916eb200adcca27066f1bcad0f9847e992f02aa7b36581b26262c92aa8ea3f06a0c22289542108db87d308aa0d94836f130903aa990ee7690b0b634f20596c2a7e0d2f075833f24834a7151327 ?_) (c 7 0x1fb585a432e358842197830d4fe5f6706a7f674bac9062684c546ca1edd524202d946a7f67090bc3f438dd43cb97b287e8d19cbc12fe0c4bb54c38fcbc54368b854693a82a732e264e0684c49cb8249e5937a081a4139026ea6d35065972bd6414136b1ac84fc188283427109f869208fe4c129a1089c979304a6c4caf4da7c7513a71555 ?_))))))
    all_goals decide +kernel
  have part11 : ClosedState 218 (0x2000000000000000800000003000000000000000000000000000000,0x24120020fffa00000000000000000000000000) := by
    refine (b 131 (c 7 0x3e1ea986529038586d1f1263c3d390b652149540e3e14a0d4c16c27e02c2f1e2b05c7c492a902567ef6068be932b456aa393f2b6743d56ac814b2dfa542e391f0a42e0b1ab3808d61b554920e01c7c07208082c48650703c2c2e3979 ?_) (b 143 (c 6 0x34611d834b40d490b44a0585d8556b505c7cbc33984fea352928f69212338165e308d47e7f3b3d8287e0f9684e216d55 ?_) (c 7 0x1d9c8d4161e12838161f17cb61b053f6102f9d8fba81e246d13ebe93290383c49170109c99038ce0afa4f932610f0033e524283af852410580fc71f0fcc25f079303d24b4056a6013b270046c1d54c024e338248404a4c4ace430b1d45c3c008280217048794bf81f0f03e990f5310d321f16c983e0727c531f0f5f79 ?_)))
    all_goals decide +kernel
  have part12 : ClosedState 218 (0x2000000000000004000000003000000000000000000000000000000,0x824120020fffa00000000000000000000000000) := by
    refine (b 131 (c 7 0xda9a3f054360aaac48297b1fa24cc23d471c0f2308c5e421c90d364e331f2acc23f0a47e46078f89b3f0a4f43d309992f124ea64283c5221938583f3d26ccc337b178423682866245c614e8d615368141b293f1367e1f0d0a77ebcffad10a524487e7c27772501 ?_) (b 128 (c 7 0x13544a741364e514487d5454292fcbfd121aa84e360d89e7414fc6b1c93a524105cfe0a0f3106a510087a2414513be4e11051f858014b5553a0f171fd12a60b042775116686112d1f47016ee630047e1f87c9d4c434e8fe4f122d0d ?_) (c 7 0x611b05ca70dd7968fca75e98cee530d22466b7c3e4a06c48881a25288080241204a38e530958d7c6d0b918da0d0a85c7e420fc34da7b27c364da7e9c3f851527550a23f11966921b4d8a8309fc6c82ce4a0924e89530d09 ?_)))
    all_goals decide +kernel
  have part13 : ClosedState 218 (0x2000000000000000100000003000000000000000000000000000000,0x4824120020fffa00000000000000000000000000) := by
    refine (b 131 (b 166 (c 6 0x3f1ec7e3d2313a66209f8f8351ec48ea613f53083460c4a4bc1fa9fd93a5935010c20e3579 ?_) (b 150 (c 6 0x2144e0f2a84e0ffd0fc9a268785833dec48b24db3a8a74c244da98e613f5303261271ac321ef22086b315694c72c232e8ddeb29d01 ?_) (b 102 (c 5 0x1e498393e025f10c9c30f0934be9317c3c935e8cd547c0f1e49c4d85ad ?_) (c 7 0x557a9eae6353d93a020a44dad110054e4e118480e67144a55714136b40b3a8f9995b1279084f2a2049545311c08e436ff208e55a81a7c502c0f105a449f51c8fd1f684d0d0d632ce0059dfe8e52299e40209cdea679ed51002fa309caaa7d3b4cd4c9b5b0a0166101295789d01670e416790020fceff53510b25e7fa9c08c28e39078a65901ad0ceceff4716404070f1f5f ?_)))) (b 143 (c 7 0x17c7f308345a22176891b2d90e82ce3b9e434242f1e43614210d9386719c1abe22338481a324a8fc327f3d938283e6128cbe2d1b0f5328306a993e27e8c67a77919c84794d9393ebe5e0d4ec23791dc23463b8680a139e4ed9c79af090f19cda0d814d60f693d9022f368b4d44959b35040d3f55 ?_) (c 7 0x184515f0921a4e26c9cfd4c154a51c1a411f80b3a0216804be0281c7e4e4309e742c23a88aa7e6f98404272ac48c210d1cc38e5a3e064be20ce8d99c3394f84309d9bccf264faf879c23b65416310f0e61e3b932779 ?_)))
    all_goals decide +kernel
  have part14 : ClosedState 218 (0x2000000000000020000000003000000000000000000000000000000,0x4924120020fffa00000000000000000000000000) := by
    refine (b 143 (c 6 0x198a8b4bc89099382479168d8440a9386f35939faa8068baa86c098a8fd12a93d9387e120a248441a248640d2484d892609050f ?_) (b 128 (b 103 (c 5 0xb368926d01288c64936c4836748f82c1a5a06672022184624432d3f ?_) (c 7 0xe715048440abc82422ce02375fe2608a0ad90a58ba8fcda225d47e6d02f0a5ab60e288545a411120e0b8a9faa85d8cbc8f22fa88ab12ea3c96802553f1b02a0e448040e260044c5a00a245a0e160b41cfc9c2245a7236270fc5a1f550d1e421bc99815791e4cd1c2aa3968820d99caa8e023c85f51099d54c47013f29 ?_)) (c 7 0x2b5e4f606c48047e0d423ad79206247e62a043f8f330cc16173d090f27b44f68ea81568f4461456bc95a027b1fe5912011f91236808a201f5184ea490688975248c8a7147f0a448fc3f01a70347e499353 ?_)))
    all_goals decide +kernel
  have part15 : ClosedState 218 (0x2000000000000000000000003000000000000000000000000000000,0x24924120020fffa00000000000000000000000000) := by
    refine (b 131 (b 164 (b 147 (c 6 0x5f1e888674eaa04594de1463d961ea6aac28511eaa83d5585930eabe49c78d8de1be4cd6c25201586aa614492e114907c7a513927 ?_) (c 7 0x4d85139e87b1e368a6044d24a880b013a9e49224c49443d2881ef24d8f627b59c3d19881c5a703492ab932b4c6ffef5e892661d42ae619d6a8c2ac88e3d02c8e11e16b486524961044c2d6999442b45614220d3db51b4390780e29079b6f56af22683955b300b4e6d2789124796d333140aa21e4da8621868463349931f ?_)) (b 86 (c 7 0x2408066c36c7924a26600a24f35a01e16127a28892178a998f205f6844f50c1fcd8f4a231cbc235a9a079139873bfeb4618f331d4fc3f338dbee590667eab2cc7979fe59ad01044f226998b2ea35584b2023f3dcb ?_) (b 80 (c 6 0x47e39780bcb17d466d1f03574e396447962c88c78083e1a56e3ebcff6d0da7e951b50e3ccc0b0f8f212a21a852b2795e7f83f24d87f8888621949241a3fcb3d ?_) (b 74 (c 6 0x3f56baa04ad409997644b282c4d170caea0d793d0be3d56ba87eb0ff5f7fbb60c010d1117dfe4fafb147d5a6d2f ?_) (b 68 (c 6 0x3f8f331347e7a813b48937aa8afa3177fb17dc241383e8c39c51b6b50219c781fa362a3e6c27512f ?_) (b 62 (c 6 0x568093e771f19802791b1e5121947c16020c493968f332705f75248a47c833ae2984292f87519aac79f888f217dda79752248cee3e8107f1e66121e46c4e1e416ea330951 ?_) (b 170 (c 5 0x23d197cda7e3a9b5e47c3f9b03f8f05e1e3f466d3307c7ead08808ea3f0ccea3f093d ?_) (b 143 (c 4 0x5e0f8f42a004640a6a1a490540a7e6d ?_) (b 173 (c 6 0x98444038844789198f8c5513d8586715790901f72308323e19dc888f28922466791f09b30090d8fc49ec0f84a88be15795b ?_) (c 7 0xad23d5a2202058350b095107f8e77124be223d5444689091f0523e0b3c8923f113d03e33110f23e3d23ccc51d7832298310872816ff7091662243884de13721e882b9738925e12b603f12333c84b38750911cb63e791b10eaa1b1e47e33112743 ?_)))))))))) (b 143 (b 101 (c 6 0xb84a9c8928c289f187fe57f9367b20eab15b46302f8a051f44868826b18a4882358880a3e5a3d82b85fe3d854147b510440a516b3f ?_) (b 98 (c 6 0x44a387a821e82e661e050b73b53061fe7a1fcecb23e322c828683e20c18829b154916e36353f ?_) (c 7 0x4fa6ec49f008d6f34e0eccef3ca339080d33cfaf8210514e210d168c8d8633f8681a308d6ce2b5a2f40b124d999681e26c2ecc62923f2705ac23654c6762cfaf466330a00a02630938a30ff078147c340f0594e07d8b48330f790ce0a17878ce59a76b00d4719078ec6cb4493f11 ?_))) (b 167 (c 7 0x7f0b9a8a2920f944c27f29a38cc1247d325a610a68e1f891982d8385624fd54351998418d7d4dfc530fc4805448f95a51533f1b3842a11ffaa4de522257c2a3201276fe298c9840a9d8dfce65daa4c7c53330cc2c3de40505c2282448a4499d8781e2af202858f20b0141e3b1f0d67 ?_) (b 170 (c 7 0x59a3834471f2d198ab470681a3e08858080b013a8ad6104998ea0d1f790c6721fe55660880858f2490b9fcc47f248681a29308be0a7e4e1e51c311f0c2390a9f834620047c2d331a87d98d8150282ad67e03404c402809661f2d4755 ?_) (c 7 0x5a4d4920080e6a160099801471a8c2923e22434c23505a3e8eaa07f696b1881c34188281c2c9c5b07c5b9f5f024b7c27a8ce4cd12f926660fb466c0a9995a02164ef22380d791f01a499301097996d14924cc31baab444839127f050b02e0a620f804347930944fc9c308e4fc62568cc3e0f8cecc3c6c2083404661243e1a0fa3c48ea513f5553 ?_)))))
    all_goals decide +kernel
  exact (b 125 part1 (b 137 (b 83 part2 (b 95 part3 part4)) (b 140 (b 87 part5 (b 77 part6 part7)) (b 146 (b 95 part8 part9) (b 149 part10 (b 155 part11 (b 158 part12 (b 152 part13 (b 161 part14 part15)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem block8 : ClosedState 218 (0x2000000000000000000000001000000000000000000000000000000,0x2fffa00000000000000000000000000) := by
  have part1 : ClosedState 218 (0x2000000000000000000080029000000000000000000000000000000,0x2fffa00000000000000000000000000) := by
    refine (b 77 (b 84 (c 5 0xb62902806052d0b6bcaf16d485f576d8b44a4202a25c443885766dfe6b85 ?_) (b 76 (c 6 0xb288524a0503c0b760883e2eb132a9e0c2d8c9bc5205ce81624588f52606572d4862bd5928323b2fe5 ?_) (c 7 0x668ff0e1d0f49a5f0babc6d90e748e777622474c2875b17aae4492913b6421c79c738eb54853a21f9d0c167305c4252e69070eb60e2d8fe29ff6d96c77766127474bd74908783f8bb6c3d12de10d3a1e0b18c7214ff859082d4ef38851c1110b95cca45b11ca45b3f87624128a6bcc73a239766b1da905 ?_))) (b 65 (c 7 0x1468c1fc520d2f1e419e859292481c2901ed848570728c7a4729930a4b25a438092c9b7f944afbd070f4a5066b850a652374a73c9ddb0a5070e364986cdb16d78db192cc195e05e738526109e9484a6b289765983871d ?_) (b 83 (c 7 0x7c0b035716514be239cc1e3305a99487f0bc068e520b44ab26119cf114b2072f829ad128cce8212901dbc3b124eb5cbb6b96d72326fdb2253a07edb284714dcae6524e8fcc7b61483c3b5e873b ?_) (b 81 (c 7 0x1147a2d1282e24c1a1c0f04d7979062d024b93d91e4ca49d178ae3d250fe7025260f043ceaeaf531ccbd52c987e1262852b30a06359cc0e190869d32ff4dc190603c743ecd2c968febe9c33224be44d7912499bad1f894bcff29924867a62984521963db ?_) (b 69 (c 6 0x36e1c595b2e4b60e0b27aae3f0676c2457ce80b6d02ebc5c2dde87a4bb61e5c96c1e6b03c84dedb93 ?_) (c 7 0xb5b6364dacf8508ad8cd25ff6b13a1766ab9b5b70e173cb46af2c87a2c6b5b6a32c84805ff6be6b3c97b99312f630a0f2101293b0ff313fc25211f09bfdefc2d65c8bd85049ac8ffcd766ae79ce7b1872936c87d52e423ff8549ac7740284a4caf3987bf811ff83c2a4c1e3a0650a2edb5b6f ?_))))))
    all_goals decide +kernel
  have part2 : ClosedState 218 (0x2000000000000000020000029000000000000000000000000000000,0x80002fffa00000000000000000000000000) := by
    refine (c 7 0x2bafc5971968530706453659d1ecb62b97cbb1ece8ce784eab8f466a49d7d0cf4e1ec20b4144d0c815bc610f910148405168162f87aa584616f3103c4eaa42e0e339843ccc6f30993fe0a3083968b3672c8fc852419065ac4e82c140ece24aa4ce0702c220919215b8190942a4dbc378599a4200cda160e37124999c12590b4069e274c30a2697d5236091947 ?_)
    all_goals decide +kernel
  have part3 : ClosedState 218 (0x2000000000000008000000029000000000000000000000000000000,0x20080002fffa00000000000000000000000000) := by
    refine (b 151 (c 5 0xcf5499c7b04a144a6d19127ce670f62219acd492603b131948037b318a625191b ?_) (b 145 (c 6 0x6dd4da37adf27fcdb5499d6c3128b6c2983a5d6f93fe14ff9ccd61bd5290ceb60499f54144d4b9ea97d533ccedb5b1918c5e0514cbe591b9d ?_) (b 157 (c 5 0x322822c26f19c8436c859c2501b35b6de19d483806511ecc393febf05 ?_) (c 7 0x114684af63f0b8b23103290947e0b80cb252de02ecaff8709d590b959990a7a524887a036d9881e5119d5b7a28be15f26596b39d630e5204b9f3a428976cdb3507b288759a901c1ece5d97c1f94ac8d8a63d2f965bc2b298a24a0984a1336ff2744a5307569e8cb08113d83c532b8964ccc63189e82e2ca281828db0303d34ad718c4a401b6c243e2b3d21 ?_))))
    all_goals decide +kernel
  have part4 : ClosedState 218 (0x2000000000000000000000029000000000000000000000000000000,0x8020080002fffa00000000000000000000000000) := by
    refine (b 84 (b 154 (c 7 0x3583233250eaaf25064aef4bd033b4332b152e635a3064f44443949543abdb58ec0543a0dbc0e15c850e32120b41c7502a0c5a334e16c0a325c7f9080e5ace11cbd7b293141c2bc498e8e321497cb46cc5014c4229481c8552014a2769294bd8672f8297a51072d93 ?_) (c 7 0xd56bda6625225461857d461208c987e338501c0733255131ca23314466a61ecfe66226d80a1933172b15e1d048af29172f8ae0e622b8942a999141c5f11c66226d95c5ebc4523984ec64571cca4613984d2a25448389a89238cc29e912831286266570f54c23a6c64894e8e6145c0c8500aaa3380caf26851711a7a41ab8029c9277d36060e308afbe03252d ?_)) (b 154 (b 93 (c 6 0x1842e04c2e673a0f6c2139d189c84a45094b5fc48b7a68223a8486d1c054e8e55f15cbe42362d586ad5f1e934443f84c849a470989 ?_) (b 83 (c 5 0x4d6f448f652144bc9f3a96af84544838be0fa321 ?_) (c 7 0x1bc83291dd862f0f0bca957c98f772996bc3e5c3d12657c1998781e67971125c3b0f15c9a25026774918a2985bc499ccc2de05339682209891bd2e520e0239a523380aa3450f03cce07971ee1e93092670f14a2a25bc8435b0914ea8933544572882e7e1564c12527531024572b7b1eee7290383c84f531cacea5a0151cbf2d2f5f ?_))) (b 164 (b 133 (c 5 0x12649e4ac4c90f6c57c6d9298c6a891e838bf22038145f128cb280e5f568ac193da7 ?_) (c 7 0xd432070b82e061bc3a9a0c40ca28fab07307ab2904526670507fc54e956ce33c78886c2126848c867050eae9212926d3a3d195f890931d294b8440e8fcc57c148944422d68f57c651c028a5541fb79240a290f49926149d92e146ec9a76322217833b6498bca4449febd5d7c8f4495c8f2505f261b290733 ?_)) (b 169 (b 133 (c 5 0xf412b0ff03c0acf250946a89064f4443d998f5122d5f ?_) (c 7 0x5aae2f0cc264a1113c1e2e1248a3344c285a3d9323cae3d15a248e222b48e9b4d0ae29336398cac5c070521ea917211d11c1d890944d89228388e45127cea91d5a8be28c63d3f822a24507a0f12479d00e1901c1624190886d1c240dbaba46dd795ccc576d91c8a126d826db892491489571b4ea2f2ba3e285e89468668e3d9d5f ?_)) (b 94 (c 6 0x1ec481914c491f7c135ac0a5a114a44d191ac0a5a8e158a40b122e7481312026245c1c6b194748d0be7407b5a2614290c83c0a562e158522207df33 ?_) (b 129 (b 145 (c 5 0x24478184d9d1a0aeac8e3200693260a033ad5a98eac0c218d29 ?_) (c 7 0x1c87235268feac748d291fc1446818eabf1e872675a2b4508f1d5ad583f818ac749a72430ab56296aca4fcb415ce8437f63468d42d3d1f9886a05e1f563a3103ca4418795420c3cab563a078ab5652312d22cd826358e8868d0194856434e8286233b16ac09c2da8253a328e1da3f2d074cc768190d3b066bf5099da2b6d90e3c19c184c2dc9ff47838062d0549 ?_)) (c 7 0xf68d2d30833ab954b49a6a0292657612518e752d1158c45313d08d571296cd88a19c3a5a751eab83a8e969440c121b6c6772d25490db39469341d490312984cc3383b5a9a3d13ab0ff454908403451b36c51490c4f4248d189255a17cec9c48a27b0ac1893726fc3d7f0f63ccc7524a4c7a4d891ec2933470df512b87e618f1ecaccc334d98c57120c4cd12633db311 ?_)))))))
    all_goals decide +kernel
  have part5 : ClosedState 218 (0x2000000000000000000022009000000000000000000000000000000,0x22fffa00000000000000000000000000) := by
    refine (b 152 (c 7 0x478193d15859cc4485478352d15a3c8f71490163247969c4f4a61e15a62587fb88b43e4c2487a740f8f31848310727463620b43e444918c35c5540708c0e325901e0e5953aa8670f795b ?_) (b 158 (c 7 0x3c45d722067541a1fa4d3a1f620484c1a49a74121e068cb28091504c1a3484c1a12325faf3fc09be9bccf265f8487b88236f878a77158aaad85a2f42652168cb2893011f8b6c4168cc8a18019d498321203e75260784b3886356f0b ?_) (b 142 (c 5 0xceff2351eaa1be0e72712945b8f3537d8c335f31c8a630b57 ?_) (b 150 (c 7 0x9e4570b0886a113ca98c4ff6385a453baa078244f8a88955dc22acca6d50937c1e37d23a669159d00ed5df3cad8c8de5503464130c954545b31d23261ee20391e223786452125563 ?_) (c 7 0x7b88fd44df10c1ea67dab9987e0c9545f84c250aa2e22254cceb4532777c0bb0ff14c135a0202a0a8c954092d87b886271299fa88ad713316662713451229d9a761437a98480c780b07228cc1c40e29152d84956b4112b96d79fe098f63 ?_)))))
    all_goals decide +kernel
  have part6 : ClosedState 218 (0x2000000000000000008020009000000000000000000000000000000,0x2022fffa00000000000000000000000000) := by
    refine (c 7 0x882a131e56c885215a1442716f0f1bc3d291dd55142b17acc2b931285217a143dbc6f122de1e0a83ca474cc199156212866459d0f290942e455531036122f039b68556dbc3de40782efe526f03c74730483a6f0f2315514189143c8409644de1ef2761ce140bc543b7212049082f15058864c6f1b89 ?_)
    all_goals decide +kernel
  have part7 : ClosedState 218 (0x2000000000000020000020009000000000000000000000000000000,0x8002022fffa00000000000000000000000000) := by
    refine (b 139 (c 7 0xd2aee6b40672198365b078181507d4809bb0e8d96eb4032b8365b098719019ab80ce4a42f054b60957078cb2810eecb60f1922526b42b8c83c6214c2819d82204c28bc24c38c85e520f002331942ab82a5b0eca311630521257850781b383905a1462062ad6632393301e666a2999c9202258f ?_) (b 145 (c 6 0x2b8263cbeab6506cabb106c2ce44d5cb9c650719465911957c34ff56a9c04545904ad8f64d256ac15048beec6c6410ff8c85e0ece055572a190649267073b ?_) (b 157 (c 6 0x233dc3865193999c1a1e00d318d3db2acc0f91550620d7d0aff30e8d08dec1c55548621e7b1d ?_) (b 148 (c 7 0x190d9ceac24edc265f03c894c5141808a95655aa4040cddaa64446860f008dd82f8bfe3356a909576aa1344bff7e72196143c742daa81c2a298865d9d40e2b0a3fc982aaa525482b65551d1545212944762ebfd94a5cc651d0f31 ?_) (c 7 0x14e3c8f2b2528856020300c013f89644250080e3c743d1287b03468f4d51792c787b3395447560f5dc5f1e11dc7f85e6c34072a85255d50ac553d770a4aac6148ca282bcac8d1e02350349455038a61956756aa46450331 ?_)))))
    all_goals decide +kernel
  have part8 : ClosedState 218 (0x2000000000000000000020009000000001000000000000000000000,0x20008002022fffa00000000000000000000000000) := by
    refine (b 101 (c 7 0xf57366158f64c93450af048081b93330195918b4c904779ff72090ae09b75b8f10a7b293386dff5e2d96de9264994ca3033311a3ded57868af0d090acb5441499cac066aa3cab3123dc4342b06222526733004e2ab2d25 ?_) (b 86 (c 7 0x23c942547999e4158f7f89a939553c491293134b75b19038323d2985bb38fbd572e41e8aca64c18a24656c4a2600c4a5203c38b60c896e4496716ea56e3b0d065141481e547794b9c481601ef8031e257909 ?_) (b 98 (c 6 0x6008963c5f00864ac4791e1fffea5d8a644670bbfcbe32560d80cec3429bb5447a1481c4c072bd7c02251ec79468f0389032bf3d3547606008963de43c80cf4771883603192b45 ?_) (c 7 0xb61e56c2c3cadb88c8a41917632070325a71b3b901d6c4482c65359c670d4650b1e8cca64c512e49a93030ad1e4a04a4d494f8c8a46909a69fea71963d5812ff8c8ecce0cdcd98963e240963f1546519ebc865598c6e4f63d928f726338382a28c55765dd9dc894254d193311 ?_))))
    all_goals decide +kernel
  have part9 : ClosedState 218 (0x2000000000000000000020009000000000000000000000000000000,0x20008002022fffa00001000000000000000000000) := by
    refine (b 77 (b 98 (c 7 0x378631d37c7825ffc772a0d24158885e25627f88f64e9125c57b36064d3fcd52374846e97107a251938dec78682b1eb18eb0a21c53caaf0a6f46514009c6b44a41894f425094f58c0f14864020c8a61c4a82c64e263a30308503129c48c14c64e20625bd20c711914b1c7bc85e3b108a317e3caf74808e84c21ff5b16cec641dc782fc4ff01468380d077189 ?_) (b 101 (c 6 0x2cd0dc611d585b8f1c49425ab0d0d3265b1280e9a169a8e956de18c8c2511095c465088e84a2dab49 ?_) (b 93 (c 7 0x4a1b016174d3547766069e56d5c89108981a796c8d23bb3128880ad9dc976894d18c943d19b241b08aed34bdb92ed6d5c252b898bb44a696c4a5e3a1e55c011e9fc442bd904c6609dc8b5ab66249f5342d25ab0fa424fa3c34f23284a9279ab0f ?_) (c 7 0x7915c5e1a09c488776b18bc43e4ae6141c94ff952caae3a1284371fe19af3fc79252cd5d8c7905968f2896ca4c4a5e1e4bdaa2b96d585a210437366168be4c2f251d291e44a194cc16791d5582d9c9fc55bea48b825ab010384a12ea897fc253b792d16c5e5eba4b484931fef3fc4925710f ?_)))) (b 70 (b 101 (c 6 0x8d6ebd29c9434de3797a0aa1c8c1a0e1348ffcb62e1282594741725dcc0ec320256194c40c8c2cc4d7a663791c781d331e8040d0e9bc8c96ac03074ac151345 ?_) (b 91 (c 6 0x71485253fe57c290eaf14958a23d32ff0a42f7a5c857a68c8d92752220085c0e290895e1585130cc2d86e3c571247bc82217292f20d7a41998168a05a3de4b92696c65298957 ?_) (c 7 0xb911ff96d24366e4850ebb3656c64453c948536e21cf23229a91e4e553884640e2a118328a5f8a7fde594e75496c2a2e2e7a57a0d8397a52de0d926853304c224a80c48726f32bc811889762187b90fa420ac2d882b05c491242451943445095a4253b791b19ab ?_))) (b 98 (b 101 (c 4 0x1d891515baf44a1a1cc4d144549 ?_) (b 81 (c 7 0x15a7097e6c358f1fcc407492dc52070d0a40e8a2ae54de64924de0f12006250f14b78a9631896c23478943d24c9378aebd070943d95e41e924061a128f443a0d240de42b0040c7a8a30bfc84365b8919 ?_) (b 85 (c 6 0x384be14a1c2b1e3f9c4192591006ad83490afda0063cbd030044a00c78f407abfe61fe3195d1e3d910e7525bd5792b4062fb2ffd56560aa0cf5141b5481c652989 ?_) (c 7 0xd44aeeafc1db93917c2f6e21c8c8afe14506d7393342f6e228e5c2fe2a05ebd4e23e4456a6e90ae42a92dde8924651af44607538496bdcadc84b712538360d11adaf8b75caa4b6018d86c38b3b929d475254c38c6031b053fe2ba3f2bfcc3fc85d55b792b4062f959caa703d481a1b7f81ef4f5146479114f22a2a4365b89094c603792a514640ca28ab078cbc8b8ae450765 ?_)))) (c 7 0xdbfc19a72e44b52008117910a69cabe2fa28ae523602f6e7f29930cb723fc989443aa5342f09ad894642d8c8a45c65134b632fa0997209f683b7c28de7d1bc77265b1bd92ca24c8c169d9bc046f14bc928794e1f54e6623044477a3ea9ee6cc16a8a68032328ad8563d2288caf76a8c9837c780c564637a4c1c2d012555 ?_))))
    all_goals decide +kernel
  have part10 : ClosedState 218 (0x2000000000000000004000009000000000000000000000000000000,0x20022fffa00000000000000000000000000) := by
    refine (b 141 (b 98 (c 6 0x2057e11cd8c41b1345ece5e94446aa1a19c9a325549154170f94c55a32c948790fd7b6506767e134ecaa3783c64191f25 ?_) (b 143 (c 4 0x191362e3a6f065240d1d83e491921 ?_) (b 152 (c 5 0x8f06de4466a89822390b45ece1e3391386635302367490be3c040c8b43c13551f ?_) (c 7 0xd846aa0d86510b38743c0a0baa8f208c92aa0283c2355ab6705cf23cabdaecde7f8ce1b29c02571186649130f0665e0a0786c2e3b33888af110089246198b45c3316b8aac98170f868cc170fde94446068860d650b8572902bcb38313c8ab884988948d802711463138d79ec3222570f9d ?_)))) (b 149 (b 85 (c 5 0x89338282e0c492ad8913090781f4901cc41f1755 ?_) (b 95 (c 5 0xceaa0f8c85a331545a3e0a31034328b9f8aa3e0901aab3a9279 ?_) (c 7 0x25df4442c88912ce0e2d8270a1b05605b3110895b1f6cd5c5b02bf5199d4450b67dab22d88e79850d8627957b5073660faae49b362ff8886c7c89248a5151108e892f1f492af0a1b9d1914451b5274925aa39460ace3dacd269d1f25cfced1f87c62119440ab61f9d4af3a9359550f1150502aa6068b85bd488ffdae2a3a98cbc2692323a81428d4a352405475509 ?_))) (b 161 (b 145 (c 5 0x19ca3568a8882a039795e1447b38481575368946c1e95c5e0967055262f1b29 ?_) (c 7 0xea45670d83c1288eea5165062a275408cecc515305918efbd8a22529a38cc8a0e238d49a460940e8f0d1ecd51a118755911b28f62f2283a39347cad1f95c4a23015511eaa67034fa790ec28791d631540a5e10a675736bc95e6d046b51c645c54ad91a57070290a110f166026f8048a0e3a986a2a6179149a3e10f0a1a47235549 ?_)) (b 145 (b 155 (c 4 0x670c5ff674aab84c671129 ?_) (c 7 0x9670ce12de146b61a2d8855ca3152a572c5016aea959850741d5703a220ec2979ee324dbfd5ead57216721485952a744bb35f0c79a36709190ae1504a0ad98ec299c111f19dd2123204a15bc2bdc8941d854999c3e1187c24a44c156883e5e0fb4552ae08c759c670908551a68544479571e47e541f13055260fab83e265201c3a9a136f1b ?_)) (b 153 (b 85 (c 6 0x1525487814812294c261f0145c023a918af338385d655455338ce120845c021e2288446551b29 ?_) (c 7 0x868d670283dafd952a67130ce138504d2622098d042075bca81357299159c530f9c8d948010b88eac619ec4c468e039882383997e44739096ad2400d591cf65205a67650bac82aa8216705c0eaa0b80422521e4683c0a0b9f407875505c8d2ab3802210f0ce0e551b293b ?_)) (b 129 (b 98 (c 5 0x750685a341923c34394694a3823792fbfd1cf58fad1bcaa7e2e4ce268d49 ?_) (c 7 0x134689267148164c1f90c16de390c83226fb83b4932492de7e17b9dc843069e49a3e1da904c21bcaac925ece1e2682c8d71a3c165e0e8de8a332381e548ea489826c182cbc290e89b3c281d1909a341e24a341f52016329a8d1243d9c440f8343a5a88d1f862d43e265e0f828b51c179865a0a16c79f90a638d55 ?_)) (c 7 0x4507008e8deb20914413070088df40a8887c46548b2021f11f58ab230f846c4252391e0f0d1f44c1f0ceb328ed110089a3efa134fb9246934276787e60ea1a872321c9443b281d44de053b ?_)))))))
    all_goals decide +kernel
  have part11 : ClosedState 218 (0x2000000000000000020000009000000000000000000000000000000,0x4020022fffa00000000000000000000000000) := by
    refine (b 85 (c 7 0x5485c6109c281f91308d8361730922260e3099c32090505cc21e19c2e1299c4c3f4d0f06d5dfc358482a7e0aac87512bd84d846c894b6ae2c92534b46114ed4072f8f89a935933124ea24525348d54348bc694d098260a314550667070905e6707854987b071b89 ?_) (b 95 (c 7 0x922e3c8c8cd0b8844ee6bc8c848fa3e9784c15094bc279a091521a050142b9aaa248b8f952056a464ca06be952833689b085b11034c206985945c8f309246205553f9f82bf11089a1a0c8283d253692447be85151f697c56bf479984a0222c27967 ?_) (b 77 (b 87 (c 6 0x7fd1c2bfe54a2489bb791fde2bb0d0271217210ad0a577d2a89da9448269d570eb52aa0a0345c0a0e3e8143d750680a891e2c4ff693c8cab80a7d1361 ?_) (b 103 (c 5 0xd47953a7a0d5c261d5f53a890b613891e4233a7d57191f53a3555 ?_) (c 7 0x1305cfa12f8888243cddbc55c15c34c3e23c95c120b97ddb581a1c899521e93494c52dba8895212309e55e1c13d762bf3c385a8730ada38518721935242d0961c355430a4a24f21f4f287eb472ddea44e28c3621a0e0fa253a888690884ceb1279571921184420d04d7d4ea393a1aaa02d8442190706edd884bcae1319891b ?_))) (b 101 (b 151 (c 6 0x4d288ae0b95d6d2625610c2b5254993564489285c9a16c98f85b3d8e4d6a9c31d45c6b098141b22120085c5f144f62a0d008893401579d ?_) (c 7 0x7153dc7a54592506d0e571f8462a22130bc021116c598fbd1188f910b31fa20465e7494340993aaf466b2788639036a4a707c13532248984660d9d152c8283f05012023f3f8681a6143014051184c5c04d4c88c2519d1531014f6599342db4bd87ed63480ef60a96dafe40d036a6370c11868fa0ba226809c98249b0e0d1502c881461ea50c1a4d035eca9059d49 ?_)) (b 99 (c 6 0x168d8b68d110ea0d54aca7c2ef3d52ae2f09c28b221418481a08dd8846c64548890a091917 ?_) (b 93 (b 83 (c 7 0x847c223c802ad0d1e60c245db0f3d3a069b6257c892257cda4b9345eeaa6073879e3c986740d30d4817a3a76ec69b7891504312611307cf2004f6b2213c8739b2218d1e131f055ce1686acc4887cf61184cd67a1c1ab265a957 ?_) (b 98 (c 7 0x89bb3082f89b705f76d61e7361c269edd4f2436216e2a4711c84bc4485c850e2772034ae1589164ae438ace82a4d175b1a48e83037356e164556ccd78b583da4461fe2b151e8895ca72f87a9 ?_) (c 7 0x2107944adaa4573ad1a5fde74069ed6d0e2bf640d5b098aa5d843dabcc2b6448994f52226bc63b7e2522f7461f58ab6448990a5c7c06ad94f7216d5c1b520855c94af1ebaac88954adb644a11098c57bba8f2891122a83c52f15a3d751309a9289095e55e746297889c530898c27957b504c891ed6cbb87575985 ?_))) (c 3 0x54848a9117d17 ?_)))))))
    all_goals decide +kernel
  have part12 : ClosedState 218 (0x2000000000000000100000009000000000000000000000000000000,0x24020022fffa00000000000000000000000000) := by
    refine (b 141 (c 7 0x5b86a41fe1a14ffa1a34ce0744402aa244055e7b04402860faa99c640d3d867613dbc9be79108f8043c02b38ce1e13e32ce050789d1955012f30c5791064c2021dc33f29b1f133e5363d0a4da4ebdc789d2933e191992910cc3c3311c04461f194d ?_) (b 153 (c 6 0x33826c202d6442070085a01224031a009ed0c6c6316b382180b3978f6613799c4ca483378c2260a0bc26023c8f233070046226c21e1f8b413179984dfe110155 ?_) (b 157 (c 6 0x2b87c4c059d37895298799d1a13610b4661ef4586911310cbc044aceb86178b644633b4d55 ?_) (b 161 (c 5 0x2d986ce14c64ee85331e85729e18c44c09826ce520b6ceae3d1989004f62f55 ?_) (c 7 0x1d4569890ac5ff67132542bc282422cf1a07434ea0e9a484f63443d951103eae2f15c5e42ce03444af0a3c8637967094d1347a0087d5cce26320250a2661b3c67074d6f22432333d979fe331e8383f5521816551ec1e35647b0c80f2a478799de40b4890c975e7f91e220b02d0f0c0cd8994179bfe005125243311361 ?_)))))
    all_goals decide +kernel
  have part13 : ClosedState 218 (0x2000000000000000800000009000000000000000000000000000000,0x124020022fffa00000000000000000000000000) := by
    refine (b 143 (c 5 0x1721d3a514aa38ea7b2fc8e9d03a8a552554fe89 ?_) (b 128 (c 6 0x981f13950d8ca0710b387b16af85a0e09809a80e0f1702154c442e0116b386ca42d0f7f ?_) (b 131 (c 7 0x382b3542ca70a311ec7a15809a8ca5715a2a4710c2962651084c499a3db2853fe42fe52149945c30ca4843285c36075d91209212985671da571105cac368ea6d53850455a2b00ecde7f95a2bd942e621eab4222b1fc296af726249847b350955 ?_) (c 7 0xc26a891c962217f003ba11216b201851fc8400d9a4c425ace0d512b2210d406a45ba1d070ac3108b8f62d1fd3aeb1fc92ca176b05c237aaa228bec24917c026a890515445333d8f40b10968aa17010fb621732885fc3c30999ec02317fccec2492d07 ?_))))
    all_goals decide +kernel
  have part14 : ClosedState 218 (0x2000000000000004000000009000000000000000000000000000000,0x924020022fffa00000000000000000000000000) := by
    refine (b 128 (c 7 0x1ab285c1702f2aa86c171082c02260983fb289224d48917b30d423aa99d122eb6448a41d1f8cd125153058aa2a99c26fe891703caa53198f9563f0b5543e03263f8cf126f86663910faf82c2e054645289019d ?_) (b 131 (c 7 0x3c891ac289d1a949bcc3221495429450a5127a3da24cc8c0d57cb2c2160a43257090786aaa3e0c35f0a0643712ae0370a526f2a9f91255ad010aafe8908d12024503c64422a9880144d690c923f8517 ?_) (c 7 0x309f9246bea3d8b4020a2cde85a1f184ce3c171f8f66a0b8fe613f1ab58671e1a85a943c59088fcbd52bf8aa0f35066246c22804142d19807d4333dc78f65f0b47a2e0fc1416021e045fc59089a8046d0c054782c910fbfa24f6199651489019d0161f57169b4090d03442ce8501a2223048b9fc0d3f8d43c578b8f6da06a48910d16422929d51554d ?_)))
    all_goals decide +kernel
  have part15 : ClosedState 218 (0x2000000000000000000000009000000000000000000000000000000,0x4924020022fffa00000000000000000000000000) := by
    refine (b 161 (b 128 (b 141 (c 5 0xbaff5f537d8f2c609a566c2194808893c8c867653c94ab83ca9a4402669b8f1e49f5f51 ?_) (c 7 0x39c80e1cd8b382daf935d42957065bb75194390b00abb38ca1954c651f5f1ec2d9c9ed5de4022a03b68c80791268cc10d22b1292ba3934045731bfc446b013f550ca3a26bc8147b268f64d5f0fc0555247b10c047b03aa9a8c6011240a02bc8ea8f5a33804ab1e498f212551f17 ?_)) (b 131 (c 7 0x254f60881e3236bb8a70a1194d1c429dcccd431bfc64eeae7a14ca40584299991d247507d5a011515e1436008ee611f090570101c7cef8dfe2ba3cc4f652678921c0a5d9499c2066c021f299100200dc7f8c8da14ab98852f6cafe499dc62853299c850489205571917 ?_) (b 143 (c 6 0x15a150ce3aae3187ca91d5b849fc490d99c2a0f62a677524849b40b3c99d5e24640cb0d1c1f491441eba9b48e446d1755 ?_) (b 77 (c 7 0x309248a204d629610e552a70bbc998f4fe1e87c05b4ab477ab12058151202016c26608c482e027f6300e8f358d61645330083a17004c232f23cbf8754d8b6d5791989af02c7900c18f2298985 ?_) (c 7 0x610f8fc32f23d083617d148ec3c81d8464cc290107d2a00a560d4a19c7bf831828431942c7914cc1d229f9ec8f195adfc7b05c8a32bdb580aa87d32b0914f6790fcf61985de4ec390b91420414d61cc7b08a917793323cf46405444b27919895b ?_))))) (b 143 (b 141 (c 6 0x2442e3d0447c2488a8936352e3fcf4953b884f63e1e295249b29a383b49512b98c113d0daa631dab223b951f19 ?_) (b 101 (c 6 0x1f2b43e261d2ea6d16c88da2d1d2b4da2d473503e26232541789d685ebeff1f16c8a4885531787e3b1151 ?_) (b 153 (c 4 0x926714a1344b38ce130f17 ?_) (b 145 (c 7 0x2f116706775248498636de07cb2ae0547a3a5915a1a578a8f8ad1e8e9674449318f4248a95c7e5444572bc440eabe283d5759850f46f850d87c4cad248c61f1b07c4ccf248541ab61eab4499bd102a5779379b293521207476360687ac64911124720ed68bbed0b25561fe631f5709856925863a25ffd70355c57210341d1dabdd95e3ba3096719 ?_) (c 6 0x2fc535896dbc7229c3c0684964647216c6417ff4419026191f1f87dc81303c28076ee6c86796f0c8781a1f23846de3909a904c471a21211cd3e8c83c0f3967 ?_))))) (b 131 (b 164 (c 7 0x117004d43f610426b0e87a2ad91142c48a20144836bfab48a35331e8048e0a42e221b08e530b121255b0a14d79dd86e44933ad401612d6b4a3b379fe0f94436989e8da1f804c289ad19dfe7ea217b8ab129368fcf6164c3390814151fb09bc0f175b ?_) (c 7 0x1e8230082f2bbd56aea2fcd8f8cc487b55350fdfcbf61023313d0f8120ad98be6c0b07c1656b298b087e9b7f014fe471e8fcbcff2b8fc04d4a41f915033622857292f1f2cd8dfe77052ee7e1a8a514f4a21882cae059f83d8930d691e3d3501b0ff11cbcff0a4450a0205e52663d0bcfc8f0f8f404d40f4d522aa19491247a1e9abf81f84a28ae149bcfc6a027f1743 ?_)) (b 128 (c 7 0x1263e0b24816492d431707e86957f12a0ba194876437f350fc7b1687e2237e44a64301490172d3d91e02d63dde9a8020085c1793431acae04c79454dfd5424ca86a08944171a80a9aa8078f8b449011709212171942f26fe0a404fe6a86ce1ed0c0094e3d54353186a0208e3519a1c7a94a2a6fe891b ?_) (b 167 (c 7 0x2c5c92254a4d43d1abf81705c764a9adcb58168b83eb2078fbd0c46a09126e4146f3085c3f2282801c5ff048fedc0708deecaa85a631f91c9333002c6fe1c9fcaa6501c22333b379a8d8c2352d43c36308f6aa1b0916abcff2d008ccaa1bd949d48c211cb405968fc3c5c0795586c2078b9d8168b878ca0755355b ?_) (c 6 0x1308cc7e1f804fe176b0ccff7a3f9d63c308d4b30b8fbc8168f33154fc6b05808d96b52bf878663f154610f350aa120caf3fc5509d97f0c61f19891b ?_))))))
    all_goals decide +kernel
  have part16 : ClosedState 218 (0x2000000000000000000000021000020000000000000000000000000,0xafffa00000000000000000000000000) := by
    refine (b 129 (b 151 (c 6 0xdbce3a8909844d78e84c841d099484d212dc683a0749bd67313870314f048d474422f3f13b0e5715d9e5a164145e09290be21a33f6b ?_) (c 7 0x14bf8c3af0a4e42bae8cc7c1c999758c1d03a740c05357b06baf13969b5343519914da5714898130eab8a73a8982b2d4daf38572130e8eca4db124383b126d95c84531a3b8c48f139e37e47988e83a5227934b413eacb63a073586a0921893f ?_)) (b 147 (b 84 (c 5 0xe3e5314c07108fab86b1f2f8760f5e06caea7b60c54c2d3d8847c3439a98423e6b29 ?_) (b 75 (c 5 0x15c5e3e53491485e13eeabc5f13a9b08523e884523e5a0f886243d94c3e222147 ?_) (c 7 0xf44c0d274491e9b248cd12a2184ec1a034951244835944744bf81b9ebe09884569791eee1a4e094a35e2f05e626613868846317c483a992e6d1084e10929d81a138ec440d0bc6d7c3b2103e8822211d87b6d27d1ff03407490ec84c3861943cbe24838846247351463b5f09c7642520d8840e13891f ?_))) (b 141 (b 154 (c 6 0xd9ec351c898277b2446487211ea575e0ccad5cda0180a565a621d84eda9a084e314ac92a46366b08c0a628e1b476520a4170d0e4d8d ?_) (b 84 (c 5 0x3a6b084d63a8377c44293a8621aa61e918a6238a2628d099ac445123af ?_) (c 7 0x35440d2385a620a2684a8e6dfe1323426834c427222221c9daf8536c6c332e9443903970647ada0c9348e8d3d9d91846871be23463b2125c224b8ecda1d2327032430d10c8e0e4348e37f244844462b9b49cc4478d0346689135338c130a51c27feeb9104cf61111d88fa8965044468911ca47611be9089a89276b ?_))) (b 153 (c 7 0xd61c83a1347752b82f4704d1a475753234d644924c2912986baf23e1d1dd42d3dab8887a234031ed391b8f2230a9ba91aae0e1c8068e21c74f48ca3559249a30c691f6c4709912a6309144d912998edf29c48381b2b3a8f48db47b0f44d122c97d1c5d12512260dae4876b477511c9a3111c9a36072d04c134d135120e236d1f ?_) (b 75 (c 6 0x157f8f48948b4c04e19e945d4255d47b865a448990e3b8d0309eb4dd40e87f0cb5348913238c81f2d2e847d911f3dd41d91dd6bc332691875231d5463edaf60fa353a4729 ?_) (b 154 (c 7 0x2b0d36a682bc84ec574f368ca1e623284d247d149b4273b1b01a3bd114a38c37eacec42cd19d46cb10db2ce97e494e853871af63a4913d4d468922244b5a36ba58c6d3d4d46e185731469a21a12946742e95d3c1292f60e05a253ef9b443405c31490c11e561365894c486f6b303a48533a3d81c26058d0122f7b0c4261b194739 ?_) (b 165 (c 7 0x26998340296b1a347a4911a5a332384a8d198a20919a483ef8334d238451e8cc4a9a475f0f4921b5864a3d4d09a341e444900a274d46a28cc8ea6268f4a226a74f6ea26851af7b1f4676c5223935b4212d82384b14e61b0e0f3b23 ?_) (b 81 (c 6 0x698442390bd86689062f64aa6a340684a493a43a4a35840d0861a8dc389df095120cc94a21ec4a6a354c1c4d6193a494487a9a8d071351a14998cae9477b23 ?_) (b 135 (c 6 0x21886c69d09a279547945251a31914668d0303c1a24ed9281e2504e5a9a330cdb68e31a348f66220a5b64d254691e1487a9c56666f80d5936958da758f4723 ?_) (b 99 (c 7 0x13a12b276c1eb182f30b18f70e2430e1a481a3315b2219a1ba84e23e936c0d1884687227a124c20cc4ec9faf730d78c6751eb6e980d08d26544ca44a63d4f3655f4f1231c1d43c894c46da0f25c34d30c4e61c484f4d04985244c6510f244dc318442c3878d ?_) (c 6 0x9816253a3a90e210d87a3312a9af8440d876bc8d340348e253adb0361a037af8db68e08474271b4dd3 ?_)))))))))))
    all_goals decide +kernel
  have part17 : ClosedState 218 (0x2000000000000000000000021000000004800000000000000000000,0xafffa20000000000000000000000000) := by
    refine (b 94 (c 5 0x3641c09c38eadb07592e50e07079ae7c61fe3740eb20f32fb82689174b2a2b7e5 ?_) (c 7 0xec0b791099e72b396e89d72dcdd119dd8838ba63094bac23396f225a1482ccc9f27c94bd4f96971fee55d03c5266f2ae31a244498dbc89ab911bc9a51449742cdb14b7c1666058d4a207959189edb0246651369481623238ccfe1ef28a0591efe269f8a5f4098fdb61611d15e4233c9122375538ea0bdb07591f46a54a241c0f288ac293796a28724f36aa407295771 ?_))
    all_goals decide +kernel
  have part18 : ClosedState 218 (0x2000000000000000000000021000000004000000000000000000000,0xafffa20000800000000000000000000) := by
    refine (b 75 (c 7 0x2f54e7abc30fba35521b7f88d345eda06754da27c68be172f036a61c27abdeeea5d2c84f8736abef41395cbac22fe9a729c06c3d48c20d24fa4bc87187a4213d8d3b1066dfe5f1ccba3eca8660bbaeffb8074d2f816fa2bdf5062e5e1ebe41903ae9cc2ed52320c19e90b41b7aafa70f ?_) (b 131 (c 7 0x1499e29071f4b632114ae7d2f87b1c563946546da17c3c0e6dd5194fa3e9cc6657dc06b283c720781e5c7d1195e5736ff14d19b407590a43ffe568b81e9ab103df4ae32062d9ec0cb68e69e5107a90c2321ad19cccaaf035124f05d9eaf36de82d8355c3d4558e78aead276107a70274f289122961078d ?_) (b 95 (b 74 (c 6 0x731b7fadc3d231f6f436ff74832ff79738308e0d2f7dd9a06bcae99a073287dcd7bd19f96ee79e06dfe65f7668c86dff465ebbcca0e1b7f8f2239b197faddce1c1db08b76573af ?_) (b 128 (c 6 0x937a5e8e231ffbe21c429a7d0d57e030736ff2f41993ef8ba05b0bfcfcdbfc5c3f8c247191da696e14a0cdb7b267d1c426969382c479691e0c5f943b5f ?_) (b 146 (c 7 0xe6269ccbb224189c9a3f075068e2e4e974149b7f9986a19470b066470901d747ee20c83d22caad424664d13526a2198fc3a0926851bd748cdcc9de410838dbfcca329f5267641aea74294eb9874512681d2e269d9f87e329f44d971daf23 ?_) (b 137 (c 6 0x2741a11e3c23bd944ac8c3109cf64d072fc886a4d238b8bd47a74462ea28384a622fa38593a2bc766d2b230ac51c785b0835172fa39f8a3330591c4a2e9f8ba333d79 ?_) (c 7 0x3f418bf22149467e5f0b3957a2bb9995e415de42c7d418a3fd6fda3885c0faa2f41c3273056517b39d197b5e463e8511ebc8ae7dedccff1447a466dfe195840e9727cca7d1915c79d92f4eb9f47ca5ff7 ?_))))) (b 97 (c 7 0x19d84a22d8c85e233b3f8a317944847f0b8fe634501c1a7ae600c5e726d3a5463ddb0badbc8bab516c5e9e895cd842eff43a88cc310d0e4daf2161694439e98e6870b61061075b36cdae61e8a22f213b7906c68171d085e51c0beb6c2730717c340ccf48c3d7908e6609171d3f074b6075525b932295fc41d4398ab632439a2b6c22bb983a0e85d6c17877d7b ?_) (b 88 (b 159 (c 6 0x2dc04c396d844d379f8a7b71856d7429ff2d9ae5717dbb9829ff6144864de2e868c28706864dee6a99d ?_) (c 7 0x419980d5fab95e921fac3fc8a6327093caa7832d1d4397c91a49751bed49cf9125d41b7fe19d4abfc36ff72f4c1818c6b50e6dadb03892347e3336c7f12468fd843f6d87e032e8cd5c83931cc1261492fbcc785d49961fe8acab55101b0646a4457de97466f32a36d5e219380706f210f7cbf1b1e0197cbaa23c834bea7893d ?_)) (b 81 (c 7 0x1ebc5720d07af20d1907a46951d41a378c9285a0319cf6253489069a8863cbd8646f44a69996a1a8fdd4ca13464af41de9ea887919848620d5d2259cbc6d90ed96322ef88d07ffefbd88c2f2fadd0e230d5d89af25b61 ?_) (b 74 (c 6 0x448877b138166dfe0d274b712320185cbe5e3d8340d109bd6e9a2e85cbc57a1c7ffd76c37a03512325bac5ae138b9791a913c8b6570b0f6fc439e55c933a456173 ?_) (b 67 (c 7 0x1241a46e3831f10b2ce6f54a6ed8920d02fbcd48d06aeee419a68bb2dedbc9bc6eed868c8be2f86806665e19934b1f7178167b06848b6069bcca53fecfef16ee58433d8524271a85d9c5bb0884a7fc7705c65db231b7fadee5cc6da6bc4e661173b62f192bdbc3d8841bb66da9bd ?_) (b 53 (c 6 0x17a0bba461468fdd4e9f920c4a57a89e85117909621a0fff8755f765b65db1065e19dcd857adab7 ?_) (c 7 0x5e86402d8a4ee6212d907f8b6a9177fbac9365d9134b62d883ffbc5932848dee6ce032bf52b12d99ccb5e2bccbca5b1265e2dd9d3eaf617327cb7de2b8345e4d0930d655b95eb77361bd6d0276157248fc2f548695e5b0172f137ff288d964973778c37ada7d8ccb60359ace65036a4249d65866c23384b988967ef0b4bc2dec859fe83afbddbe9 ?_))))))))))
    all_goals decide +kernel
  have part19 : ClosedState 218 (0x2000000000000000000000121000000000100000000000000000000,0xafffa20004000000000000000000000) := by
    refine (b 89 (c 6 0x1705dcdb4189e5ec993f5f85c3ccf5185ca33f2917a7313d7a73d529ff18512292250ea707928bbb62ddd0728c74199e4e61e051e4dadb43cbbf80e1d3fb589a3c5bb7a730f3b ?_) (b 154 (c 6 0x15e2d0b5bd5207b381a02beaa4cf2e1f43db20919d7c36d63d85c0e23a1daca4e9038ceaf0f3b2f4e529a3 ?_) (b 74 (c 5 0x6f84adf0f1b41a0f02d68d6a502958a30f03819066b2bc1473072d ?_) (b 129 (c 5 0x20ce541876f4d60b60d5e6b438286b5f1ad13ca35909491a3f0fccc9d1a8fcb43b8907 ?_) (c 7 0x279761e4ba8cd6079df2807eebdb3c0f651d8740f148c2e33c81452ce1d6b5f1e414815c4f32e14b59084a6309aba289295ad126b1bc88f639b49468f28dbd1df02c9e395363613946d07935e40c5311a76a2065e5db1fccb18946d03890fdb60a41dfea65fd9332449dfd0956a12a36fc67034d2d07 ?_)))))
    all_goals decide +kernel
  have part20 : ClosedState 218 (0x2000000000000000000000021000000000100000000000000000000,0x10afffa20004000000000000000000000) := by
    refine (b 72 (b 78 (c 6 0x1debbe7cf069fe4c99ccc674391ba79cbbfd7a1e05c156e4388b34a47d0a61e5c0b878a474291b ?_) (b 60 (c 5 0x339ee2902be825ac993099c527619c141204bbd841c215385209548397a7d3b1d ?_) (b 69 (c 5 0x172877d97048c273368ec3c02a0c24e6bd0703c6c5e984e60e5f6f ?_) (c 7 0xd60a6daa4ce0e0fdac7277839481b6f4129a0e353b1f436b585c7630815eca429338ec1c36948246c05368a4be7d0db790e629525dfe0e177f948e8ce0b9d87ee97235948a9e7366f5060e1857a1b293e9be1c379f6f459fe230f2aff00d368d61d2d7d3799c146b5e8fa17054d084b2363765cb25f0ec75443b097f ?_)))) (b 142 (b 79 (c 5 0x67398286ca2028a4c69f971069e05398b636510701c52056b0f66b2886ca40edb59 ?_) (b 97 (c 6 0x5cd67f1656af62d91af66b1ecec7ec21f83ef6172b13e4a115107b2708d1b841797358d6b20701c2e7d3b33 ?_) (c 7 0x2b27bbc61e9c704a6ba312e9a617d278713c87f3c6d743ccb86e7c35ab8d6ce35c19982cff790bbbef41b1b43a83171d3463286a0c2fee85db5ec06925ec5717730f617a93e99dac01c18d6cefe0a358390beeb98bde93bcf41bdd3b16ccd39ee9ec0d2b967fb28e132af55ca7831cdb5bc2b8ddbd77b09476c0639bbe359c27af436ae44b6874ce0293c36510da907 ?_))) (b 156 (c 7 0xae8a79358584a6d7f08cd457170972b27868940f939e5b40d3160cda92f61983fbe29e943b650cbb6061fc50cbb63f12cc86119ccb655c39016ef611a8cf6c9f1e224146f613d9bae244d4b6877b08cc9bb63f1dec205251da66ae6d13dc4308e93c34f41c11d748a7900c5c5d62bd828f27b090147b1d0d81ccc6e90fde0e3b234367e046a4338d7b6129 ?_) (b 149 (b 99 (c 6 0x1127a450188a0330ff3a5725c7f987f873fed401b68e71bfca22ba9c72661ca3406a9bd29c1fde33aa424650d3fd3ebd6d078d801bde7a244e70994dadea94f ?_) (b 89 (c 6 0x12e0a25c14664d170a4367e1e21e1b06f74432efe2ea8d8a593681a217d2681ec227a1c5236f604c1a566d0d9baa70f6b ?_) (c 7 0x161702e175a41cb8175729c94da6a4c86d977f1f85ca4338d47ed619c6b9e33b5bf9466d248fc5c10869b5943c59868258329c34061e024aca22d9accc8d61290c21eca25df442831ad9e5352f607859529b73cd6523ea241eca438a6a46c1fd68d4591840a296d7b6f ?_))) (b 135 (b 97 (b 133 (c 5 0x128c4ff0eff2f59fc23619894470590f54cf1bf721cdb5209e1cda3b8d ?_) (c 7 0x33314e856331288fabee3691ea4878d2940c0300d44fb331c3ae6b1d9583b2b19e78d800c14bbfcac2b6f8abff641b1de29b6f4451184a03053b5b20fbec940a660fc07a25f12915468c1b2ed9ea9a311c36d6359d8491aeb04a37fe130b2344a627f86ffd74263e35939d60dff84c2c1bff098fac83e5f06914843311eba331f2749d68959f9464a466da344503177d ?_)) (c 7 0x13acd0bb3c0f2cbe89e07a903cec473c8d88a12bcb78f2174b23e0345272f4dd3fa8e1c7405038050f0394ff8b70fcf0240e7607c4a46210aed91f0582be8364f03d480609415fc9c0701e1c74343ed189a3323ec95c1a094341f6c019984aa27ba74c3be0941e64129cabbb31e36c1f160c29c1b271f5d02eba1f17414ac791e43c4d02838188e79256d ?_)) (b 79 (c 6 0x5cca6e9965cd92ba0dac74af60c1406829ffd5db2db29b214ffc3d4835db0d43586ce0e2248e2e6bbf9127923b587e6b0901c6c01c6cfc876b5129 ?_) (c 7 0xb6721ea7b6d5cda1c8683836b8ff27c34f25c7f8299414ffdf96c1c2c5d869d8462b8341c3a6a3588a896d419b657071701c5144984f26cbf8e461070443a79039f8a68d17290ae0b0701c761e02c1f676c0f162793f2909452a9070def ?_)))))))
    all_goals decide +kernel
  have part21 : ClosedState 218 (0x2000000000000000000000021000000000800000000000000000000,0xafffa20004100000000000000000000) := by
    refine (b 73 (c 6 0xdbc2af21c0ab21b452ffba1b48c5f10828a41682ac846972cbd8526f3fcf14b4eb9438a7a51b48c3d940a48db4b172bbcef57918789c9ed60feaf230f3b ?_) (b 66 (c 7 0x10e43bd90efe4e197f8b2197fb2812de677f2dc266537bd8be6735cf1eea4d61745eda0ff3c4e0d17c8a5b4ea90c528a3f27ff753a652ded8387b3f9acac0729914cbfc5cac9ac24a54fec80e6dbd291ac522a4a69e29ed8380ea335f280a1da701d655c72b390eca32db8cf21290ca11ff07195e76c3c7f14dde32abde43c4e073b ?_) (b 95 (b 81 (c 6 0xcd846153070c27e473f8069a452f9182fe52ec1a0e11d348a463e26b948a398ae7f466697d94457f79 ?_) (c 7 0xe7b0c87b194709a4a572385962132f89a5f7f1341b6e3d879452695dfc571321cf62f9c8be168e37994f76f239e518dde57788cf2d621291ee24ffcf0399a9918e167f233c81d1435a5f953ebf3a0e91c452fe79a93a2691cf63f232f89d612291c2c0eb28ca293f79db ?_)) (b 103 (c 7 0xd99f17833ba8b5741213aa4353c44b2aa4537267c38650d16d395254abdb4a5a71bd522d7b01a4efe67aa4473fb3b5a68b12fa794b4e14f1216184f2890bb1652e4ca137fb5c14908bd5f625fcf7f1639ea914b5a990e1b6b45aba5c9b40c2d3a99f0f7a1bcd65b4e8a1955e9e67d384e43d496e4757e7995ec5bbd9222744b2858ca36a9c1cd41ae7aa512296b57 ?_) (b 99 (b 81 (c 6 0x44d886a328f8fd7435675f03401869a8bb798d1d4fd5c3500cbaf65b4513ec5611e73418835840d89b74d ?_) (c 7 0x134ae2bde8ae65af1b2df3e5f16d3e6b27d5ede33ec40d0996d5d946d2b836a53c992f8b61375186356f33eea945b651e41a378cd5c99169b5149c5f0265b4d2fe789c2d4589a704561049746f3c8cd5c2519c8a57a5bfdd034660951216be05a2ce9a2bd184290b570c2ae455d5bdb ?_)) (c 7 0x56ae5d9f5f2991416ce416f21d08a5f0d7f1f8238cafbded8713c84c8e33722cabc11af9140b791ec4c1347190570b130c2ae457b04dfc7f9e0c9fc7923a2b9c38463d8f872978e5dd51ae8257cae2bbf9467f45793b ?_))))))
    all_goals decide +kernel
  have part22 : ClosedState 218 (0x2000000000000000000000021000000000020000000000000000000,0xafffa20004900000000000000000000) := by
    refine (b 131 (b 146 (c 6 0x4e3257b29cc6ed78720b1a85cb912a38c86a971f6bdbafe11c655ee6238d4e2af10b28783236bf948da391b41e39a707 ?_) (c 7 0x1c4a727193f9ccbd3b9c4e13e97c9710ae877cf3e85c3e997f97756f45f57f70d4fe17e72bc7357f28354d2e9e4ca732515d4a1911834f2fe38abdae9c3c572e85d5efbb9c3c3c8cd5c13d20f39ea90ba2534452ea24d40f3301e3ffe4d1c49d12138273d869c1c5a8ac5c7d02bf95ed60729 ?_)) (b 139 (b 95 (c 7 0x39b6d861877e53fe9d2d8384e8ce1b58073989a6d9e8c9c8323d249370cec5cf988e320ea687ab517935cc5c17df82f270b8a5b6b657946748e162b8a44a7582c1916b5da972192f07a5a5aab895cc5f0f4e7c245517f ?_) (c 7 0x2fc873b4d058bd77e68db288c8bcc30eb616ca4de6dc3b98276d09d6639a70d357191242d3c8e36bf82819d3059fc09390d0b62fdb0bca25211c64fe0705210929a2185f6cda16c4ffc4e72610f457b9309fc2e520384e727f051d ?_)) (b 127 (c 7 0x326ebf8d4750e8d13438879a80514fc875fc16d6548bc49227241614ffaa4e69c89248d4ec549c8ec45219ac387a4938a74e30ed3a726a1e1c89239250bd8c513d0587304d29947a0b35db07 ?_) (b 155 (c 7 0xa245165ac2c87398aed66a139b4e66b7f05114a21685a22570284e5e9a1695cd42d17873fc4b88f784a2f12471579e88906af7ac2166f6e463ba95c318bd34164490ed8486db725cb30e217307 ?_) (b 151 (c 6 0x171a9b6228b9978ce33f82c3868ee9945c353b3f839193f8fa2e520b4641474353f83a3205c645a67b88e257af978783a2f296b ?_) (b 159 (c 7 0x14ad9fccab30587084274929cda0a2683c3328a2b89da2f126ccd463578bc37d39b73c32ff289dcc62f389399eb33521ca5851214a2430a29c653ffaa1a88c8a899d18446895bdb070440ba6a9957a7af8455c449869ca987072bc5e290f6b ?_) (c 7 0x1b5b6de22846253315c4e5a3a144477a2884a49660e9db6cdb1208ced221961863a51e83a6d8bf7ca64a233961124de11c38dd1705cec7421ce5860e1d610f07454c38da6a16eafd34e0e7f05075126108cc30e1b41cf735549fc14169869c610efb8c2492f0f6b ?_)))))))
    all_goals decide +kernel
  have part23 : ClosedState 218 (0x2000000000000000000000021000000000004000000000000000000,0xafffa20004920000000000000000000) := by
    refine (b 85 (b 89 (c 5 0x335c4144f3bba4e930ff20ef41c4d3081564996e8da0b466b ?_) (c 7 0x4c97816c25787a2db3bd02c5e6126ed816135d7fb650e1fc19b289db09184fe049f4e99b33dc55f061f59e308fffe887bcf3107f46797f1333cda3bb71b75e831687a45308b5d6f41ebf919de30ff0b4f22691d185a792f1323209d1b09f48367de928789deb3880e1dc7158e3062e456af5e1f59bd257419ef5e5796fef9e1e0905 ?_)) (b 89 (b 103 (c 7 0x62df0ba62992b265fc5e00ded3273e518471891cc8ef5b4733167d7a07225b43983f280745185ecf3d2184f2f636ff3a5ce8d5c07519ca233e8e306a3bd4f96494070bdbebd6d08a0332ff38c19fcb4328fba62de182cfe3232978fe1d5bbd94665a90d ?_) (c 7 0x74d69a130c42d493f01b7fbe988c9ae1c7b1ec4d3b3f0d06b43bda28f7321321cd6164c9acfd842eb35323235f88d69a1f9ed8417cd85a65fee6f20bc241d068333c858961d3425ff068c8bb05c49e50e2a424a9bd1786f89b633d3c2cff3bdea4865fef29f0b6571933d3cddbd8761074cfb733eecb709868451842c2fbae1877307 ?_)) (b 95 (b 73 (c 6 0x21c26118e80d233b3667c0c8b97d3c06e7827b2424e8f6f1311d4fe679cdb61c1ccf53232261df3c766d3f83 ?_) (c 7 0x1d4850e10eb8b6734e94ff825ff87069e76c61bc82415e0fdc47ff0e087dd6ce79e098832bbc835ac33e0de5cc570687a0d7587cd0be1b414e62e3a038d59e398b81687db1cf353d3eca04a659a1a9f85f4d118e8122f3343a9af2109e4122fbb03b4a250748c3475f8aecbb1347fd665231ace6bb0ebcb09d80f88ef5de733bb7 ?_)) (c 7 0x2b909643a0b55ea91d832a4fa3e868480d16d98e5b64f886a4ca83224db7917a194d5d96d84ec1e97e24c2870ec3ba90d2a47b3a835127692224f4ca7e2ed1276a94395e5f65db0907 ?_))))
    all_goals decide +kernel
  have part24 : ClosedState 218 (0x2000000000000000000000021000000000000800000000000000000,0xafffa20004924000000000000000000) := by
    refine (b 95 (b 137 (c 5 0x135eef4195d230ba465f0b046333f1703849391345c333d15e3d733f0bc65310b79 ?_) (b 146 (c 7 0xa302c532e0b9a8faa37b038ca071de689a2f278534628c5c76fa7e0b81e74511ec76fa01f653c7516834647d397dd7a5e419d60da3575d274473c9fb3c792903b9865170fc52e6231d ?_) (b 128 (c 6 0x1bd9a1ce0c190d43938e605328673c3cc1b3d5e0d3b0d6be521ccfd0e1d7d09d4a0b21d5e83793581cc30cd248e351d17 ?_) (b 38 (c 5 0xde7d3dca6ef0cec8a6ae0b654a6ef03464532bbd ?_) (c 7 0x5181bde068a43bff2c2640bfd446679ed0340d0eff2b1741f1e83a61250747506e2ffaea672c6d0695de8c219a29746133ccde55caf678a4fa5f0345a75a30a5ae34ff6a8af36ff51a64790f8fbaa5b9632ff0a44393b3c527dcb384fa65fe4a1181a6d532bbd05c69fee12f9f4e12f9f497646b5e8e21f8d4b42932bdd182fde7d08ae2eb3a8b47d0d195d017190ed18d6078357f7 ?_))))) (c 7 0x54d18c9643a2be92e51c1d07572560ca0cd61d472903866610a9190b828a4e48e05c14ae1c7b175ff7ab9073b17a0a5e9787d7b4c9cc726d0b22e0a07e90566dbd3ec38834f9cc1f6c76224cd43bca68ba2f43b09cc172a5cc153c30c39ce36e78340d87051927 ?_))
    all_goals decide +kernel
  have part25 : ClosedState 218 (0x2000000000000000004000021000000800000000000000000000000,0xafffa20004924800000000000000000) := by
    refine (b 124 (c 6 0x106971d85d3d15cf876737b8253a8d3fcece697bda328c6dfe2c68c0fef5e51a5c0eaf01242af3bd9 ?_) (b 154 (c 7 0x15c36ff3295c92263f0a4de41894ede43d9cc6dff066d0dbfc7f09bd9ce8ca3971ec3216cbcf8ec9c3d93994fa11dd41a25334ba5a327bb34f71cff13d744d9f9727c77092e9d9085e939be0c2d211367caf3b07 ?_) (b 99 (c 4 0xc9be1c4258d782e4d1ecf8125d3b ?_) (c 7 0xcce4264d0ca3b148e83b3a09472e3fc3a2913d248e7e049cc767f144fc0b936f5ea15c74cc491eae9b7f9d28310842835d2ec9b3e269ccef943bbd474179d0481267bef22285abbb2d1c9a3f1709a2e1d884e44f1c895fc09289fbca98923d2d4a2a64d07a129d2ea28092e939e4ccaf4d9e51c2c313c8f2a61268c243d8bce87a173f71 ?_))))
    all_goals decide +kernel
  have part26 : ClosedState 218 (0x2000000000000000000000021000000800000000000000000000000,0x400000afffa20004924800000000000000000) := by
    refine (b 137 (b 139 (c 5 0x11c52a8c3265396f9989419064ccf48f2f9744a3d3f ?_) (c 7 0x72d0925f1d0399841abcece63a18444be230398a689f6110924d5310b146650c9fc947a350d0be3f919d9cc23650d4f65f1fc8c5f0b31471ec620a7ff557e9d070855ebd1325ebd9f9711c19310e863b2bda3872b46a9d09c0e47d58a54c19825f49a378843bbe9cc9a76564601c8f189da996e16c2418bea62f858fa461794a35172f856ad233b473f ?_)) (b 128 (b 151 (c 7 0x579b5943583f2e57d193c3a2e0b7442e42028727f05e885d7df48336836448321c3a2e0b87c84be6a439f4daa307cfed65207421c19f9ac5c1712af8da5f1485b5ef24aa3c79251f3b ?_) (b 139 (c 5 0x19bf29ff0fc4afe26894740368cca3e0f9366c4d253b2fc0f9c97e513f3b49 ?_) (c 7 0x946a4d9f88f250fcba56c23e8ec0e579084a4e72abd3ebe5a03b56293f028b80a1702e5a5dad158710d16c784a9f969eefd240d1486a5d17c9217ddd50d4176e16cc8b70d8f01c039f96df95e2915e9a5a0d3b1f1f412cc8925a29c7c18fe51c1c38de1905cec176503d781d18bd83e533f2933 ?_))) (b 164 (b 122 (c 6 0x42efa574d1b94770c8ce0c0386bce42ef1cc653c19e785c761db09d412bc8348e198fbf86a0745af ?_) (b 56 (c 6 0x1bae2069b44a33065f0a65c293a86a1a034b3fc52e20d4344a3208f7d18ed6cac68ca30928cde5625af ?_) (c 7 0x4dfeea0d1de0c51588cc56a31467e0de7af0fc520f8f434ea077f86dfe65fe148347f721fcf27e0de7af091d4e5830350622ba28ca55e0fc6aa21a6d0fcf261289288f069b465de7726ffd91326d137fc1827a33b84fbae2ef0da26ff751b4998373928767d0d1906b46990649e2941a1f9c840b8ee8c3b0e9b7f9b43088cc8613c9d8f24517e7afbd ?_))) (b 191 (b 173 (b 38 (c 6 0x3bff2206b282c0b6593835a193b94330f865945149228ba7af21e838fa3d2319e3b3ebd8f7a32d5f ?_) (c 7 0x67e58a4441f8f466ae4d87e1b964e0f4a22d1132ff2dcbe0b466ae5f11066ae5f22967fec81e88e5de88e039a86a073dbcff3f4921f8f8f4a2450fca22761fe1edcd321d194073b612503429515bae9e61ec0f22c3cf194326b3eb3c0f3a33d7c0e6a1f82ca40705812f63f27f7 ?_)) (c 7 0x570663d570d41616a48f4472ce36608cf43d4904612331f38dd7f871133d87a510bc71258ed92502e45d92bae82d34ff2f8f48a3598457732903fa36541864d62f94ce83d112f81cd46bb8484af6f09cca7090b968cbf9e122494e9c424ba57330f671a30cda83a2104ffb3cd45c32b3ce626194e6cfa33f43874276b7df7 ?_)) (b 173 (b 38 (c 6 0x653e8ca7d1d8f7f84e35678ef746f32a7c7606be967f83fafc88225d1f03866110ed75e46e888aef4b408cfaf4faee4b93c77de0391446473c8277d0d19 ?_) (b 56 (c 6 0x5187445970077b61e787e1fbd9ce743f039ab799e7b20c3a237335be80e972f5b47b3fba80e3c87cfc349c091f87ed6523f93af63e8991c9d61bc82b5d11cfe451f0d19 ?_) (c 7 0xc8d46507c8409793f0393acf1fda29d1943259fefa578cc32613b14d88797f059ec6d1f434fc9c251e48e339b5babc12bc84c4607058d4b7289fa48211f02de4468a358ed7f640c9d846fa66a64c33e65fe0ed240cc18a4da7a45bd ?_))) (b 56 (c 7 0x3bc3b946d089ac42fb06e14b8af5e138355d2b8f464fb369adf4e73e1cdfd3a135ff740c9081acf7d1b4ae0d65398987d06a74c6c4668682642dd04e97dd296b1327357898ae257f1c4123312cebc8e55d1da3 ?_) (c 7 0x5a3e197f9a83ce590c44127a0fb883f8c9dd5c5a2b9dca4cc734c944331a84ec85771bd84c193b869582da33e8728d5168c9e06897fc42fbb20d68cfa4f5715c657451af8618f81c6a0b830d43524113d25 ?_)))))))
    all_goals decide +kernel
  have part27 : ClosedState 218 (0x2000000000000000000000021000000000000000000000000000000,0xafffa20804924800000000000000000) := by
    refine (b 89 (b 67 (c 7 0x1643baa4f26f4d78de8f29e3d8c8bb832ca7c76c23377453feb717b14cae6046eb3e309145903a48664b0657185b429ff3fbe8284f4d3098a59730da59833e828a474076b1083d8fcdb7a76018bdb29edb07f2b59050d ?_) (b 93 (c 5 0x4f1ec9a76db7909a77125e9ad3ec207e0c0351f2853fe133fa79ba7f09f486d132b05 ?_) (c 7 0x617b4cb58663a1fb987b570b41ab20a04decfe54b985ab241a7c1c42418e9c81c44bfea90511bba7754975845f7b060ae6cf291ab754debd8257b2a42dcc168c2f26b5b6809bd9cccd39ecd1964bd2c85ea96b4f83a782e2bbd82e1f4bc12e64218563bac51bb06ca9f07db3c41d3c812a90d4d16e9a0d613b ?_))) (b 98 (b 81 (c 7 0x518b27a7f21438bd2106b983eb36b792cc2e0d3ca387a5988cf2171d07cf21a7e5791b7af630b0c8687549ec438d10ee77921e355c39468af833aa68eaf69258ae46517fa6bcfc449fa34cd24a2489215da1849337b21db22bd4a6ed9b629ff315c2749d6bee4e914ff87e03b9d90bc07621e847d289a90d07 ?_) (b 85 (c 5 0x70267b292b1d53c5e885526506352b9c507db ?_) (c 7 0x5cb58cf43858a491c5c2287836b5184f43c190d49d2b90e25ebddd4dd1fcac35661c3afa2e4af7343ed8573aabd3cb1109ae1c436c9ed7a21db650340d8713c3a4243acd48380f5e76c792f82772db471e48f0e4205c7f727d5baa45c8eb9a1e8c58f4ae43e815728e3ced90aa41302c38792143b9ac80297d64f21ec9971590ef4a3854ac958b28e1d876b29 ?_))) (b 65 (c 5 0x1a561de91726b83471ecd6520707423a5e8c42830e828720f0e27c420fb63b ?_) (c 7 0xe923a1c1915e3219835f4337330ac857a38c27e3a766b290cbb63b0ee1c1c02b6d0f061f465061ecd652be422bca3b629135d20ade039dec88e0c877a47d871f473874847b5937f4ae459378761ca40e0f42f471f8e9ec179f9ec2ca68a4f71a3d89bfca64c97dd7f8218d179c839d8f6735b9f42f2890a1c41abdcc9f87108874d10932f6766507dbbd ?_))))
    all_goals decide +kernel
  have part28 : ClosedState 218 (0x2000000000000000000022001000000000000000000000000000000,0x2afffa00000000000000000000000000) := by
    refine (b 127 (b 153 (c 5 0xe80845943cb61b388461683e943107aed940f049e9f2650b07 ?_) (b 81 (c 5 0x2f149768912724733e1c8d8380e5986c32072901162521495e7c559769 ?_) (c 7 0x6309c333e1891ca42739dd93e0ccbc3976fa129447a48b19ae93920e24a1c2313cb802239f08ec65111992a601292241c9113aec521e838cb481b15c36ce1963248f40d8382b6252722d8d71b2a634df5b09ec4542b8b51e47c48888f1114cb813fcdd84f120d9cef83858ef0b24c4e2a5b07825248f4e41cd8a1c3c13c3a7eec09fa63d3e5f890765 ?_))) (c 5 0x38a443c86baffe9518e28e053c9ff0cd6b4944b7379f8a815110548f3e293d ?_))
    all_goals decide +kernel
  have part29 : ClosedState 218 (0x2000000000000000000028001000000000000000000000000000000,0x202afffa00000000000000000000000000) := by
    refine (b 127 (b 153 (c 4 0x3f751a1d0d9521b0b388ca9d07 ?_) (b 173 (c 3 0x8e1d194e21927 ?_) (b 83 (c 7 0x1058fa05b2fff5dfc1c9af76163224c1e221dac89edc5b95b8841fea709c4bbe11c54ca7f2305756318b512be3197c51394485d2b31a1c79473e020487256e2aa1445471d70c8ba9d6507 ?_) (c 7 0xe617be8e81eab77a7c5b0a83fc4c4074bd94e31a0a874a38d27822171904e3a11389791e2513988b205484152db2847ba620045634a328cd3fc65af0a8ea8aa821ffd30c81d192f0e49d65249881eb1024062751274e2092f7d07 ?_)))) (c 7 0x8c152903a67560259415055948d66620e35a34cd998570111988651b04301a3210e454ae24093e9c5245d558fd1c488a40e696a56227316f02262529aa4892e20988c8f0991c479dbaff190bc1793476fc1f9346a3a130b486ac099024e11a0594741540b789a812103a4e5a623288c217485213a3bd475517 ?_))
    all_goals decide +kernel
  have part30 : ClosedState 218 (0x2000000000000000000020001000000000000000000000000000000,0xa02afffa00000000000000000000000000) := by
    refine (b 127 (b 153 (c 7 0x3946813469e5942e090f05c320c84812e6b60642426a91780bd18bd943c745b99dccfe22d281915dcc83fcda16363c884091d2d86cec252681636510ecbc391d07acdffa90f4e41f3a0881b57395dac87a22b159cc57d14a23e93b0907 ?_) (b 138 (b 159 (c 5 0x3600c7a8d0dc89228f2bb8ff16c3662627f9683b8b59c691919c324f22c507 ?_) (b 141 (c 5 0xac4a47112f88c47018940eaca7f7c0323918599111af89b2b09c0c7a255355 ?_) (b 165 (c 7 0x3159e947a1481c36761ea345d4eaa8ba760f41d9c5411aa83125248f41c2915650a4213b8b454763a128f42b1287abe0a8091201230045a3d12b2aa89262b28f41c641e838ce2a06c7667070ab28ba07190f ?_) (c 7 0x48804464493aa8dd2361d54ec1e82a3d6964aa847b7c554a8e27455a5923d673450a77154d262920792aba5f9259cd5c965072249212644a607a19e844e8aa81c0701e46144e0f6919 ?_)))) (b 158 (b 97 (c 6 0x25416449c8e2311703c72fe18b2dccf10e9d81539bf8ec6c3108444bd5702c42711b2244c64691ae975d4e875fc76192f ?_) (c 7 0xe31b129c71e0e918a6213e5c44c131c63c092315244cb712f8f9bb2709e3c716f92bf84a1310c3f93fc81e211749d2262e3098c9121884e44a62339d309c46760a97c263f84c4a04c780b7c13c784d4c191d91b4826988746412650849c34d583c128d8f17 ?_)) (b 163 (c 7 0x174c8921738896ac097d404c6ad345a5742eb898c4a723f8b269274f0d24e254d02d3205ae9329d4d09caa9e0e59b644a0d96d5c1b13290fe09c55544711fdc1c76ba2058e74bc1241eb4076911caa23948b84719176e3193894858aa469480e4a720188e03297f09132aa3b0674c38ae81c527204d7532297f0f ?_) (b 128 (b 95 (c 4 0xba0e03895a4190109425297f26d1a2539 ?_) (c 7 0x4e91c5d12e483892256900ed2020aeba1d0f2435d4ee98389515038408aa8e2555a58cd75b9c4215518c4a090a58f635d096741c298488f7db1925745552e28c93a5d19c542458c92bac519651244a1284809079d23492ba767201b0fff49c88e762ce389382d40888e3be3891e6df42c24938e37a47928e7779b476361d297f ?_)) (c 7 0x10aec2c0b1502b56fe0a9fdcc89129c9122501872027488e030b1913838b207de94a362b9d8c5957d19d2a4e08dd22744dd7f8f464631fc2a630335d1a4e29a6c691ca658e242300d3e7a34875fc3ba325554d ?_)))))) (b 129 (b 99 (b 163 (c 6 0x63e93a812463e89a7d11066147d0679c24b7063aa3431dd7f88d342a469342a12269f9387d548885e4f270de79d909a5 ?_) (c 7 0x8e3883c4c7e239075e0ec283f1523b19c424791f91d3c79025d29d4711cf27a321f8b6153302b065a4ca747e8e1e4be662da52f00c4616c187946d6b2c338f0248ced1189f1e6dbd2341e46b396e0dd40a464fa33848989e2291c260cf44711c3e94d437875e419af4751979076440331a75328e460cc5a236f3381e0947a54d ?_)) (c 6 0x3a6615a2a441bc54cc8a6213914138a96c130f333f0f31a8ed5a44631a0eb7a3a210749d348d2747e1e04918650c99c74150cc386235211347 ?_)) (c 7 0x5faac28c842aa22b91032564606b76860d5bdcc5d0040e7e1e06e4454cc1c446420f190cc540e3549013cb965cdfcab1c83c641cb4e04213991b28079988dfcd1691c8a9880d884bdcc0e34862720d9f8a82f0843ae615390574c662410c841e150e22a6272070a70a773f10c29249bc84d51439af8532f070c88c6a7147 ?_)))
    all_goals decide +kernel
  have part31 : ClosedState 218 (0x2000000000000000000000a01000000000000000000000000000000,0x2002afffa00000000000000000000000000) := by
    refine (b 101 (b 151 (c 7 0x1921f07dc5361087a1f1500a21c95587ebc428ee7ba80a048e809cd6590ab893558e8af6a3a8fc3817f287a8f8575013ca85570ae3a876b6717dfe394d2ec42a68eb16ac8518da8623eda33849977fba5941e5890a1c1406ffd18240a6a5a87ce9093102a8705079d6437252023ffaf051500a35cb04a4c74d61465ec3b330e4ca3cb35c380a61afcace935213f ?_) (b 136 (c 6 0x13c322907ca6661f90c7a1f569a86d3d0f98912711a8a67e0a12206355fd68352102a195a35c72b ?_) (b 163 (c 6 0x10023d438911242da04d1dad3698ede665989c120c93c135a6d89150ac3895848b9052e47b466d015b9052b890872b36d69467bc73329 ?_) (b 154 (c 6 0x661d4093f21234724d0c8a856d7121ddbc43221f86b5a07ba828123d802b92b36c4855e59c6fc06353329 ?_) (b 160 (c 5 0x350087e560e8896f14874fd5a753311912234d ?_) (c 7 0x6a2b2b4097fc2a677536a68536a7a3f0740a2107242ee7b3546886218d55c1c95cdb7dfe1750c6bf75a02ae46a52015a65235c700a52971a9f95c487e7102b121d1fa9806568d0fd126a0551af1d35c8d4a4893887e449495829c70e85312a6449a8299836a68fccc00979dc5d44814cc466a31cbc438500c5266232b06a66238d91 ?_)))))) (b 103 (b 65 (c 7 0x112ae024721c8e920ec19c610a9c54792295d128610c06da3155f64a715490d2de6528c2a939e4fa5e1c97378726f650c8f2450194e4f334938c19383965388caf139f18aec3e71973c2b8cae61c0fa77dce61d490f1f4ca00cf22a4bc390c9c4eab888063881c5506398755c83114993 ?_) (b 74 (c 6 0xa8921e088256e15275735e1151249031ab8b78ae239160df4571fc3c6db115d6caf3e866e5940accc460755c2aad8903224ae27e24850c0caf9122132ff7927 ?_) (b 95 (c 7 0x332392eca32bd8523ebf8cb3dd1a7cde2f2f45f26cb5e33cfeb927149bc0e74447fc2f6ea1ee5948429be84e6fdd03eda04d782f1f7565710eae7e30baea57876193a3a85f06571f4919 ?_) (b 80 (c 6 0x13ae438f38424ea6578714700889b4335716459fe44bd8849c0c7d5b824153c8e7124e138254a97652f ?_) (c 7 0x9d012bfa43ef493ce914b289d177f80893d224c388d88dad510e4f9f44892f25e20c9e5e418b3fd46aea60aa0dd65736865fe9e19b161c0c9c7d22464571640d8ae27b9087110be832ff2cb2d7848590320d5e2209b1b91d36210abee487112243e368da5ed5f729886972b0193ec8ea73c18a41f51885b40193ab8ea29419b4af737a21c4432b888489192709d0e6d035b ?_))))) (b 73 (c 5 0x1fa44033da487475230f5140cf281fff66c19062a3f25d9ee4710cb5a386a4729 ?_) (c 7 0x14e6d225e273b109b0a11a91e412ef5e9cc3c331785f224907a86492bc55e6e424c29ece20ea682438aa5d4ae6dbd22471bb0e57f6e1d2f270ccf201239486689097fc293323dc92e9f7329ca701ec8485f7ace44842f23386ada571d0355b3dc2804a4670e8840ec2b687b852904a39560f3d91c6d2783c8f6a33b1c8eb3354919 ?_))))
    all_goals decide +kernel
  have part32 : ClosedState 218 (0x2000000000000000000000301000000000000000000000000000000,0x2082afffa00000000000000000000000000) := by
    refine (b 101 (b 151 (c 7 0xfc9a5aaad1fce2a108dbfc1c2b268568f2ff38e8420793d2e153f02b6262728c44d3a8fc3874147f2b843febb0f9499c9b1c5375a579f83ebb10ff948a8338f0fba873051499c421343c74b5ac1f1f9120e47bd85a0a1fc5a118f24c9b12051dbd ?_) (c 7 0x2d0f8da36998b49c278ec1c3a1589029c70fa3eb4ad331ac3a0e94c497a270ae25b5ec36808d42b89113a2663f8c6712195e244f1d968284f224ecb405ad4d3121cbe750ecb45d4e998664e9698e27998625a562f9d4665e968f82805c7188527533274152b2d3886736158f93886532ad9dfe5796e9b15e12cc3a05b0ff2cc4e9e563ab1ca62b1f893f ?_)) (b 103 (b 149 (c 7 0x1b6b4664e96a24bf1f0ac3e14c79a4293699a2492f62192421d8b487f5d4e9861ca92d83dac2c0a63c56c2078fb14293284a38bf5d629522203a743e25d74b5124e14b4ffd12470f84988293f878064e148b66927613f ?_) (b 161 (c 6 0x327fc6fb1048b93b04c984936bc8cc6d0fc920dfed20547e676e3c9b479491faf99e975e969381887c8649790191d5c4936c186f79239f89faf418ec4e932d5b ?_) (b 167 (c 6 0xaf1485a1f492fbfd1e2d0b4ea2bc714c7d1c1f0c9bc2c57c98fe52056ad0fdcb09fcecde7e2b4c6c2b73f80f08fff68b55eb76f02c0b0f194d ?_) (b 71 (c 6 0x2d62ff99f5230a389203791bc2b613f00692630b4c4163f270faa92dc324f86c5ff11cc30e378ec6f273f4d ?_) (b 65 (c 6 0x62490ea6689168742cad18c0ab19c85a1f310542c9c62ab9b4472d09ef64d343d8accc4d1f33d0e8e30b0c6fcf438582d0b490f ?_) (c 7 0xacc48947874ed2f98a485fdd348742c693f0fc19471842d471c9581d2d23858033f23a3c3f019065a16922987f5a11c0cfe199f8b42c3f8b51c2d0b2fbfd7e2d0a57f8e7e566e8328e14de47e3aa39d8fe8879a207ec62d238335a2372238fa16378f87831298e4cc63794495a5a0ed5c2a2d1f33cad154bb5c15190b274d ?_)))))) (b 145 (c 5 0x6d4d025c416a696c71218642d738504b384d75639365a3f27 ?_) (b 89 (c 6 0x3b36805e49b3a3d93452720c266f6e23d91ec61f38988f23cb68a43c93584e2eb1a09ad231612751b6e9b0c26f2d713f ?_) (c 7 0x1f48d8fb94987934149c63d6c432748671472688fb93e9ce359e0c0f0b6a439274b476295b1bc522d0a4cc2d14a3b882dc2ff468b92d473cb3d281e14e5a1e11f524ccf4a1d43c3b671b41f271e7a8ba1d30a763c9b0b7a338f23307e33856fd6a67d41f6c97e942e85de933571e4baeb1e16cfc0eb3a3867c2ff4d2d6b ?_)))))
    all_goals decide +kernel
  have part33 : ClosedState 218 (0x2000000000000000004000201000000000000000000000000000000,0x2092afffa00000000000000000000000000) := by
    refine (b 98 (c 7 0x3d93854e20a9d5745bba834fe9a1d55b6a24a3ccc7b469a8498f114f57467205664708e9162ffc6b5c4eceeaad4d070fe193886879055d2913a8ded578af8d03dd91a469580f6bb209c0a9a2153634150e88c0a8eea0e8692b0d0cd348f8d014ea0d47a3d68f60ac346b1a0ac6b12054729550ba06a69c41449388387a2b0f856450f939031e47553f ?_) (b 148 (c 7 0x192349afa139355c195d112494e938f6e202dd42bad4d0569a2698c5a712709c9a639357274ba573d93a57470832d112bbc819574d0f051b41d0549c461682a68571d14c6885518e88c0aad53a571d054755 ?_) (b 101 (b 153 (c 5 0x1180e8e7b4682d0f91e8d8a16958ee1f8f3f0b4da11acd3a8e7b46875053f1d ?_) (c 7 0x3f9c49d7b1d41d894707f3a0fecd3ac61f8f83a3f0fa751c9d449c4319c6ccfc9d3891e1f3f7b14d3a34a19c51ed41409da5fce20281add690ebd8520d3493a3a874723e34034b5f6bf13d61ff1e4714c7c14fcac23ba90e1d4f90aea320df7a4f0705634151a7f8b4ce6d1d8901c46869b714b227a8c749c872248e51854b47414910f86f2d273f4d ?_)) (b 97 (c 5 0x15c51a270cee28d146564e220e2ba1f050f ?_) (c 7 0x1e481226cdec8e409e4ed3677d93ff4a5b8449d96b38678919185fe23277d114d19c473e88e322226879a8ea1ee8ef471e51767c26cf96a3515b1c98de7d00e977d1d9ee337224e04b516534ec0216959388e813c9461d379f4769a275b2d44e1395b88893a3dab8f6ba6880b1fdf8e4fe862b86674577b0b422e36a1bc333a08b89a87b5d124fe713f2b0fe19114d0f05 ?_)))))
    all_goals decide +kernel
  have part34 : ClosedState 218 (0x2000000000000000020000201000000000000000000000000000000,0x402092afffa00000000000000000000000000) := by
    refine (b 103 (b 101 (c 7 0xc9a41502a5a9a1495d1dace30680dad1515a2d152bb5852218a55ec4c40aeba2a622ba388a0a9886c382d0fa69676a14afcc42ed1ad4ea6a0b302011688958621f358627515573f ?_) (b 95 (c 5 0xea295d0dded5d873583e26d59248ed23489d5d87052bad7c607d1e2b533f ?_) (c 7 0xb26f0df4efa2210fdc75328ba521362357dc8103862438afdfb42e988fd4c44f709194334eb6379943a8d5bc59aeb2848d6175ac5403575f61c150711a9314ca314ac440b4e42d2b0af5447dc6101f14070bb91ff0e22194224dd509a90bd4311ffb7d5e9c004c444009d512620b34ab8ae113f5327 ?_))) (b 99 (c 7 0x126671d4c214be9386a613a8a6f4673d93464176253c1a9d574644d44deaa8b66711c664d7d23c47891920c7247bd1107d5eb09344455124660d7d0cc6b7aba268c8789a5d14cbb12234f6c24d15202624709acf1247998885d111021f8952a683eef176cc0144a4988ba630fda858a6a35d4cf64a54788a33833509 ?_) (c 7 0x812e8896a5d571c6d63103f9fb435718c47ea6088ae00ae848d6344d1f86430c789e4f0e1391b12139ba37b5c4a689a7e2a308641fb08649a2a175846a19268fdadec3501a62355d1a4153f35a690846b08cc6aba4d0f55 ?_)))
    all_goals decide +kernel
  have part35 : ClosedState 218 (0x2000000000000000000000201000000000000000000000000000000,0x2402092afffa00000000000000000000000000) := by
    refine (b 155 (c 7 0xf5d47e1d59c7222308d49a1ed6c1e491cbe8024d137659d5c11078224e5eb38c6217d5d066c23d9fe3c4d84476246d1b457de3ade8240e868fc0d7527034da0fa647556a38eac62b129a51be42da5d8412861108cd48f0fbaaeaa8c23d8f6c2a3550f6c20e0c4e422bd8770a63610fc1e0042546f6aa075d29 ?_) (b 140 (b 101 (c 7 0x742b8918cff3a438d62a1e86adac72307c66358540e5a4e0f8ac670ab1c4a68ad087da2b122d10e0210e1cac4eb187dfc340d639135a13c55472e014340d1536cfa69882908db404a35f9472e650c4a47c034e4862a5714b185266369abd91e0280a3a93a78d4057aa3c6d4f2b2d25c6a8a4b84452353318daa431a9c24f2b893f ?_) (b 95 (c 7 0x548f6fa0fd34c37a29aa53c4e9e87c64973338c2d1ed2832d66a0d4751aa690c9d5ceafb93a06d9906f20695da442a6275ca7f193d8ca1dff4e89cb43b32b5d389f4d12434dd4390f9ffe55fe064f63c8f8695c06e5865d79478bca1ee487064ecfa6cb2b5d48281a4329 ?_) (b 104 (c 6 0x7d14c19a7b93dc86530f416491587b3b4380723fc05e598c62a606ce90e4480723fca687524e2754ddaa953ad8281a3f18c1219431134e9a3e8659c06d486419a79d07 ?_) (c 7 0x3c81e9c1953019a7793a8f2359307af235074d014438c43100e47fd485a31a729c320e290c40e29532743032f2431a81d299382ce84241d381a491a82a8306a1827a993bad486a4315c492793a533919c05e44f751ad489d33bc8d4eb4e0e2909 ?_)))) (b 143 (b 101 (b 145 (c 6 0xac0715ec869262b074430ada057865a0e86a8c2c8883b0a5684bad782d072ed2e2b1d07484d6ce03205114ba6c74568882b2d1ea18c70a621890a5a756b15 ?_) (c 7 0x1b456430cc57de075cb089e8ae1475a71907c4295b6865c2844f5d6f4120893e813190e3e3d0d0c41daf0a96946097527cb2069d81b2e21c453e97153a9f828a9870e92eda1ce1c54f9379f9766d0fc0e2a5a01cf4667c9fba9385a0af183f1515e32ff152d0b222ea0a17b0a7a09236b ?_)) (b 103 (c 7 0x29c5bd3b793afa6c8c6068ca98de0cd78b25a37bed3dc81da729cecb97d0334edeb63aa9c75a92d8666335ccbfd7a30aa56ceca97d0916c9d046e4b6de5cbe86a9f04d4c98f2071e5849fc50e8f3aa1e7143b4eed315d42f6a5d40ad4885e42422064454c9c1381d1f9d9b5bcfe0cd5c669c647fcf8ccea3a84d481911530f ?_) (c 6 0x1d422090f21211632145a7e1f14c1a3a8491877e17f968352d0f9d42d6316a5a9b3a98f27fd5c19efa647a134a6c8f34e1a87cc7da40903b2a6568c8ff67a71189 ?_))) (b 161 (c 7 0x17a3d8de7e4e1f91dac1369e625a613a8042d3a804d4a72399872352a754bd278669de41c0b18c492a91c443135b28d73e3581cd4b46fe398dec0d4b554fc1a985fe8eaa27cc49c04bd2f5ee54f69da2d67af69ccde4141a91c1399a0415e47e7f15435050153 ?_) (b 158 (c 7 0x14e2d050a5320e9fc621a448cc5a8e16861b0ff7088a6c6a7e0c2c647810f83e2caf56d96272d26cfc04b180bdaa83f1994c33011ec7fa20a1f87ed6aa1e64ff81b127b1fc592d13cffd42cc089e5b1e035ad4a1e0280a623f2743 ?_) (c 7 0x1405190021a0702a4f0503f127f8f470c2b5754d8d4fd5419bc804fe068fd84029f9ea03661f835543c0f8b47e3d008281c07009ec7e6a3d83e0d029880531039a82d0503a381e4f518658f09084626316829faa805a6414b47a7f1f83f3c8fab40d63611fc03f60fd54f21f812920e0b525123f05312743 ?_))))))
    all_goals decide +kernel
  have part36 : ClosedState 218 (0x2000000000000000000080001000000000000000000000000000000,0x2022afffa00000000000000000000000000) := by
    refine (b 127 (b 77 (c 7 0x10c9a3200464d63b2929c198113804760f127107a9a9522426958113404e20f0441e710508aab34a755c73850493269112751a7246844360215c5ed63b0f29350649d3b0e60995dae047618cbc04650f297f ?_) (b 153 (c 6 0x90bc22094d08a263aa68d83cf35fb88e20f052a4b638867fd723607d5d0a936d0aee20dce8231a721ac4c1d8d010bcca32ab87948438495c0a9a8d3b ?_) (c 7 0x3f21594b90d9c82f05038151a51e765e478458c0e924e04c6c0e268289a0aff82a263b02d6c149c66244a8bee4ca3f15c7b765cc380e7b1f8284e13449022707828c872b51881e3da041e2a079f8e4bc1240812723252e229d3e5e054bc26712cff03ce2324e9d803810092aab35898065714d3a036d1d8d902390db883f1b588e215ff6b95dac57650f297f ?_))) (b 131 (b 141 (c 6 0x63d271025286025443eea19465e12f8781e7a2fcf43f4e4a00689078c82a424e0bc424ece3695e190f6f49 ?_) (b 153 (c 5 0x33cde125462133ab84a3a8959c4dc3114ae921e3209f67571989036ae0906ffd5e210f29 ?_) (c 7 0x12b0c570f8955ec2490a4396f1a472493393b88ca1c93862de0cc728d0a47cbc5714d7b08a72730d8524449492e69270852e721cb7b88a8250fa7624921cb88c37107d022a4569c568a894062444e504b075269892252f6a9323d198970c6939854b5d33189069673954855c49c710f19 ?_))) (b 149 (c 6 0x18a2eff0237dfe6d07f28d26d07c19bcce02b526711078c8492b9a5ec692d9f93833aba79b4110f35 ?_) (b 155 (c 7 0x175952217527f1a8a60fa492e431506dce2bc5e2d39670b4f60749218ce073d8a8d55ce718d9c860fa0d241b155d0c62d0a924e534ec32af86c2a3d8f676070e455740705a6938532e95e0c2d1ed741517d26153b2f1f29 ?_) (b 143 (c 7 0x5b390d62557088d8ae6d2a4564c0ad386cb6122187804b483cecd6156f0221bcf05a573901fe41e764ea440e15da4edac0bc4bfe72a93b15670d74e09dcf395db38883c6449318c62d691bc1c0b2a5a4647c8e41776a91527 ?_) (b 140 (c 7 0x1240b0a8f6693b9517c0fab8151f31969c815b10b1663e2fd69245ad33a18c54693b0ca180b2f2f4648f09088b40b4e8765a19270443b058e4250d9c094ec9c4f1aced9d6c95004111f2f02a9e179ec7b153ba903e2a9d6307d061d2d1b0b4f60b0b42714859ed94d6218c88e9d350f ?_) (b 122 (c 7 0x2c941687d5229952a53e33252987849b30393b0a8f8661649950bc32a61f864f64a4e2bccb1933408945a2bccc4a2d4f9ea05999244a4e3389d6f3c2d77abcaf190163e4912939deaf5bbd9d0cc8e250fc33128da741f12949bcbc3f0f9693a6faf06625271943 ?_) (c 7 0xb9af14aa40ac98da154927d4e935f24c83490af993e49d89637ad24e1243c4eb6248a4499d092c629cecbb65358a50c245f349bc15952724c921ece339c2933b1487667150789c0f8a83e5a259d1b ?_))))))))
    all_goals decide +kernel
  have part37 : ClosedState 218 (0x2000000000000000000200001000000000000000000000000000000,0xa022afffa00000000000000000000000000) := by
    refine (b 131 (b 145 (c 7 0x14c6d3380a44338094d226c9b49c5c86b28d86f5d89d0cb1733db589b174c256020888d26a6271508c119114c466d0a9391a2b4d8d404843919d7c812f8113aa5c64154b9093a98da830659c2a020a1efac13a19edacca1782436420d8a91e9d12a6c5580a054c532b0d044115324c12251e836092b01052902a4e00948392b0aaa8272112e752705148c82a21771f ?_) (b 97 (b 144 (c 7 0x4985317a371c870248b37fc298286eaccf0c5941b150f0ba5e1aca864811b6b0d08d05ab0d457220f434c46b40834255401e132a351586cd8210c868f8220f8a6ca15931321f14eaf1c55e39dc3a86aa6666ff8dd2a9882c3cde03cca270d6b61 ?_) (c 7 0xc230aa80a1e86984051f6d04a031e8282f1aa9a443d310627ae21a0e97c23650a6ca7105334d8cf7d1c46266550475e210d1f03e056505b0878d6272c8babe05b085f38829980f332a8da1a3e560f406aa0b25651f5558cc3d02a7be355aae3a6dc45a818be569d0366e449b0b1f4c2ab0238e430507a35bb33868ae93e15381 ?_)) (b 101 (b 153 (c 4 0x309e623751c52221571c4ca216d ?_) (b 73 (c 6 0xca1f46593b5b225971ba6597bb01a330335ab8ae034ff534f87d1a5cb21a6107cc2475e30873910d2bb383e0f9c4341f2375 ?_) (c 7 0x1843d4d80a4a4612ff984ca0271057c9ff310a81a1dcd01a03811986d2106918221c818fa4871248cd5c6b6d6f03eae15612706c01404e4de2a01b5e0a1b650de2aa3730ae020f25cdaaf2301436ca0068cdb4e1840a2a1b5d875673c97375b439029c45436c0909382a2104ede1d3a8da7587cf6b91 ?_))) (c 7 0x2640200cb8022a3a89423497b06dfe7541835943de4a5c55c463a4934e1b51d4e66281210710d63872ea15a19a3fec3251ea995329c063e924e9d1a8c8121b0784a1fcd20c3375273e40113a1ce8d5bc0ab78067510c07560f191c4126ace0e21a3f0f646921cba938710f1580446816f7d ?_)))) (b 127 (b 149 (c 7 0x58ab89c6706c9cbc2ddac7362670d848ba159146c11f7846be3d229885e7e1e1799c32054652cff0c979384e120a022128c97ad41286ffc2bc6472b04ff2914d1b23c15271290e0a7e47852461482a7415273155 ?_) (b 95 (c 7 0x12e59fe4e194bcec09d74c4646517c220191c882208b286442011340646fa339d8ea0a8888e75541132c4aba570d4350fab83eba3f0bcae4a328c41f3f3685f2e0f8a81ca8ae351e8ae08aea38ba4a5d99c0d0c0d854447b13a157431579d29 ?_) (b 143 (c 6 0x33425d6762709c643e8c61dba188d8054a8fc4b22fd0740dddc393d58870d938764213d5fc86208df47642fd3955 ?_) (b 83 (c 7 0x158964447128084a9b14caf4411008013b050a6be11294302ca614dcd71feaa299d0021113a180129c48fc8e13a258c531f0fd4e87004ec95555c04e562214cac7c462180aa82252156045610d5404242b0f8946d1d94ab818970888ea62311256250112a323eaa0254cc647128c6250509c00af9d9482d0c3b1ed5452859d5d ?_) (b 77 (c 5 0x9d2f02f5d434e948668c857745f11886023a8755 ?_) (b 101 (c 7 0x44912bd2b122c69b004c7960c404ac110fcc64e0c4a4054cbc1da55fe34ff151101d6dcb9707dd574112e8119118d4cbe74571784210ab975a4625d8bcaf0e862c48421808868ea71d1f8ae3f0ec3929561287c2bf10ae6da42b78a6c3b0e0f9f83e239d34ffdc6ab225a4623f9508c0211805a462874303 ?_) (c 5 0xc8564b967f8a6df16216bcff29967fce864bc358083b023d9acda35c0ce8baeb4329 ?_))))))) (c 7 0x15412cea549c0f1906c8e0b6304a4901488ca53471f84e0b6746c1e165e06caf670c8750cc8a75573caf1d644ec493a8fc9d341483e0b8f15935ed5e2d0ac5f5887e752709ca54c270b2f8d ?_)))
    all_goals decide +kernel
  have part38 : ClosedState 218 (0x2000000000000000002000801000000000000000000000000000000,0x2a022afffa00000000000000000000000000) := by
    refine (b 85 (c 7 0x44fc2a139884a3313a0e2b9129c7dec1b578c42515bd8087224bd843fe652cce455c4518e22b4e53a07a4b912808c85a9a8e4e20e0043eda297b00527730386a6d2c8ea357303909f8992103810ff9782484fca700b23fdedac308c47121ffc9ff1ec1f2f135c47131391555 ?_) (b 97 (b 101 (c 6 0xc21d2e8661208812675ab50ccc27a0ba026dc364ffb482700a5eca2a6b1ac84fc050e88e216b3509c2a0db58d4710d3fd5b02470ac12a301657b ?_) (c 7 0x308a36117d026909004da071b1505609953f2047a0943e5e0a84808ac641f708f5260d8c352675f3530c277104386004bd841260222008489f0d94c92d4ad09c3711503e2a06ebc43867e189a8560f8cd6a2b717b01f2743e7a8e01111905 ?_)) (b 93 (b 144 (c 6 0x28c7a8613e37b26d0d13e1a1d3581a42ae218421b0d1ac42af5e06c74434d8d4859c1b10d373e1115553ec3e0d5689427088ce279f434b857253505 ?_) (b 154 (c 6 0x5f29cce0692edaeb5c8d9ac36bd81a6d39338d48456e98e41087ffbd8aaa82a109642b4e470440d0334daa8601844549c0193b399ad16cae41c8a9393447255505 ?_) (c 7 0x4a3d34ff2f815a71c91c1b13e4a598d4adb42baf00e1a216720466fd598a9182712d6822753d3488ab5158ba5e721091c9a5bd49aa9aa8ea0d0f4546c9d52eaa1c9a4440e3a8d20697270aebe0735530507bb71b4ea3293e726967210721ae70427269671b358cd139087a390d1555034ea3acb99cb5035642767030571 ?_))) (b 77 (c 6 0x4d74b88bca7118070c7100b4836bd38872012f0700207c33b83a212f3507435bb6b12e0e0d555ac434b8ab08150527 ?_) (b 89 (c 7 0x1c995b4ae02292f60a2a994ad0bf0dc43461aa92e3abd88414fc3894eb949050c4312f0f55a9a369d66dcd1b014427eaa154bc00a9c15ed944d0446c69124565e3d908c4a771053915 ?_) (b 75 (c 5 0xa30d4bd0a1b6d1b54eea04a143aae1c70d93fe6515 ?_) (b 87 (c 7 0x1ec1c992138846046b47f221ea98030dc9acc974d0360612e20475ffc0d2eab6f3fc3fb326c24070c21ff08407730de69462f02d485eb108c86e727fc18a78ba1f2f1346c751cd6fd212298043e710539093109c414108088ce2138639c280a11b9bd89e049c9ecc4530f9c4bc388fc14930d1b65 ?_) (c 6 0x1ec7b1783875071edcc1a1ec1cfc6c59005cc4d17838a94cb981cd436b981cfc84044bc3e36210da423a9b46cd438b68375e12868381baf7b65 ?_))))))))
    all_goals decide +kernel
  have part39 : ClosedState 218 (0x2000000000000000002000001000000000000000000000000000000,0x2a0a2afffa00000000000000000000000000) := by
    refine (b 127 (b 103 (c 7 0x2b81c0388816360938b38d71b1963463672340ee2520fd5c9d0a8b68d4e8581161b4a74fc671f87e92765e33a3c56059d29f152cff01ea43f5708b189d0a8581dc4cf1d82aca4918d923b12836ca4957019c5ec9c0b63a0716dad34444e320e444a7278f85e5d46809c4269757c022cce46d1a7619cbe011d190953a0e86cbc0632ffc6dc5ec151d85aba573f55 ?_) (b 93 (b 122 (c 5 0x10c6c812ddadc400cac74732e8996518d8b461561958246c1b6155 ?_) (b 98 (c 5 0x81552f071551b08eaa0e062f80667551485574166054e470d4061a80f0c5e1b3b074d ?_) (c 7 0xba008e4f64a3d88c0c6119d35b2539285e3381974d9253b0700e5e2cc1c461f031345e4a1296d75a5541296625032eaa9c46299c76187f8ecbc220e9b0a1781c2d60401b91d978daba598bba659bd8ec0d542e9c5545459dc85fad4cd388ed3810739a762d604cd3b074d1b1ed8601ec94e2a6d02fd31370d54d23b0727 ?_))) (b 89 (c 6 0x4611846d5c0136ae836694083af61d654c27e5e147ae651b06c1b30bd9a4543d986c42f2edec6cec1968d2e4e94c54765e5d3f5500c73478aa1b810c29f3e5e24a7c1d814d07 ?_) (b 81 (c 6 0x461b15c5ece166d2b12c8f8329b7faf804f6361500cf65d23175628d21174ae7eaa185d2aa6701236ba2a8d40c33f888455614d07 ?_) (b 77 (c 5 0x38849978380e6a7480502d6523a4bc5a71551c41794e36721796793fed7695515 ?_) (c 7 0x897c5d0e486ae360fe541f9591d863436ab81b5c8a8e4bc0a9ac6cac8d3d836d612e208ce2b639908a357019aee253b28d89a30c8836a60ea66cc7b28c4449211f036692f24d7404f30da356ee207424e61b231513e212f17544152458a429a28872c34d1b06d841c9b048115b0cabe111b04454298a909020e5e0446c2a075d3f55 ?_)))))) (b 143 (c 6 0x1aca9152a4111d56c1cec21ad8c8a6ad0c8540906445a40b77c1d669139054ae53978442d9c1d21832ce12272d207374ed1a2a4e09ce22a3dd7891696755 ?_) (c 7 0x3f0fd7c0e9589443299f8649c2dce85a63270b04e8f88602ce55471f80e9d15c94561a6ccaa7e4e168096743138597800b39798caa06d0c63270b5d07e1f8549c0713859780e158440f22038fd4c271485b1c689db313a2715690540733b48651c2f10cea0d968885e4e19c6d5c2c291382769072cc4e290b8d71 ?_)))
    all_goals decide +kernel
  have part40 : ClosedState 218 (0x2000000000000000020000001000000000000000000000000000000,0x22a022afffa00000000000000000000000000) := by
    refine (b 135 (b 127 (b 89 (c 7 0x41fe30d393cda3630c68c27d3f07f1e35be856811b2916a3217865f4b54f2046c8f17ad424b7205f4932a0e0fbf49206d5d142f0bef3fdbf1e116dc8f550c818555b8a807b30d8fc59fea9659d05 ?_) (c 7 0x1845e0ad6f023601cd437524e85fa2450f11f7a2307f3a4aaa0ae2fa92d9488fbd16c9446aa08ca43df422878358115c8e4507079546c5483b5a1c6406c135222879488d29549f554551905 ?_)) (b 103 (b 133 (c 7 0x12586aa0db788d1123424bb55057fd86871b1143ca40db795674452347eaa6a4b96443e4ff90ff858e4ff90ffb256e0e0ddc9ff8715ff2751ab12a90ffaa4c9b7150928f22ea857df9d6501c87691927 ?_) (c 7 0x57650a81574e3af412824ad6409657f8d56a467bb14b20a84998569d45156cac34eb244503844b36a8e520d8938bfe0fdb954489248b79fe751503849151272bfceaca2287c56ad03270ca45290229cee9f8a4ca49276f052591a8883d3a125d4ab032719 ?_)) (c 5 0x3682b023683c2bc606cceaca40f044eaaf21379b42a923e81e1b2947 ?_))) (b 127 (b 103 (c 7 0x7350720e039a822090b02f6b0f3f2912e59fe1795c2cd15d94cc31e82da2bb2cff34417520e4e1393e632ecb95eb2aa688592d164c20227c06aa7a1855caa1163c30a48d5daacab2cff2704f1a4e91ffaa9f8b72733b27fc979d0b09a40948bb521fceaa9c8a8fa158041f2c93e18d113888bc2c6a5516c62071f46a2672174e44e350f19 ?_) (b 89 (c 7 0x362f0021204c04c65e52136a43613193590e46b2884438d80675091515440848aa5e2a6519f3ec26b293f0446d0883edc30abdf90a1255b27fcb530e8aa902633a978033d132cc0f1d47a26a54d0ea01f72f136545aa485f0e8114c9202138629c244f7721c5a5e40af4bb4f04c29f838092b328b74e84d3c30dba7426b50918cba3a977443f532f070b ?_) (b 97 (c 7 0x2ed1d022b42380caad42401319784780f18028ec20acda360db58c81b4997ad41f0c1b11c5b0d988c84eae8b4bc1ce40044436b5158c8561109805842ea389311b586c04242c5507d7ca62c8ea4518ad45e81152056ed6122ec04653587b081161408b4acfcf313aae3d018fc5745810b48a560f4b48a721ac0e1b135f8082f08b287a456b0f35 ?_) (b 101 (c 7 0x2603f3c6c1361c422608b4522625b88e00c7c88d9c849c30b4e4a900eec1ea6914e592261265e3084ad70c13398f1945e26da97ad15be492839529d0366126e18914d391306c1248824e48c5426878366506e1d9b22164bf2e61b281e23c3f0da20efa9d3f ?_) (c 6 0x6c35092748e1e0091c44bcff1a8999c55b5d760fc32dd76049372ffcb7099c8b5d10ba90e439b75484cd148b3be802531e9141f1d65401254d3519 ?_))))) (b 131 (b 103 (b 153 (c 5 0xa9468b212cbaa984616f00157290719c610f378e3673919 ?_) (c 7 0xa459272eff2bef442138c36e2537cb88aaa648270effe4b27fea4638049c915514c689d48b46a422aa89297278dc310245291958400c6939f992649fb78a8229870c7e2291f24a445248cc01b6a3cbdbaa9270738c0e00c8c9745150461f239145554e427055ba4ee8d49d6dd0f09c9d68d483cded2138382a56b388a47753919 ?_)) (c 7 0x911894406230e4320745004356d3a8c20fb2948c249b2d14fc3c6bbb0c20e191a8fcea0da7cea356d4d0bf691f8d8ae29da40e27da49eb4873f6110852911cb78548cc38844e9215d8e52c9ff01f9f22271c988a86b0c21926d6944546107c30b587153947 ?_)) (c 7 0x4e8d155229d6191a520db1ad24e2a549a40e548a51c640f378de2bb7d7e111bc56a67437a3444cdff46ab8221e52438241b111795c6f468391a2a19270b15c5e1783854152a82d15e387cbca4fc0901c44cdff5716cd60701ca4ab1a3f35 ?_))))
    all_goals decide +kernel
  have part41 : ClosedState 218 (0x2000000000000000200000001000000000000000000000000000000,0x222a022afffa00000000000000000000000000) := by
    refine (b 127 (b 133 (c 5 0xca52078530a0e18ca40f17c140e5a3d1fab8ae072f ?_) (c 7 0x7e8dab801579501ea6f31451c1f0108aca3d5a9c898130b4e6d474aac070c7a7503cea11da87d1d341ad9cb69a08ab8ce260a468f7262e4044c158b48e36468723e0b930365a456713e591b33a4d1a02ae2ed1a2628d9d3aaf0a328ca6b3380802ae0881878f60c89826061224c1c9d168fd7c1f8b57c7c09bea4c635f012f29 ?_)) (b 131 (b 103 (c 7 0x32e18c4f60fc7b5e755933ceb2e0aa663d1b405875ec204681006448e6165038832cb281f0ebc45469bd520767908aa6f15724ed46ce9881e7d6483eaa0fdb8ae456f7b29001a311195f2aa2b9c8aaf62b9d5bc11102ae25010f19 ?_) (b 69 (c 7 0x3e8a43e8c4041103213d8a6070ba1e54b98883e8794809eccc1faf94c5704af3fcb202578843a3ec3888222e82404a51c530383a2901450ea2f90a1d1c314891d1417af914972c99948f825191d4247b1b23 ?_) (c 7 0x11a9c4700acb586d338e86714ff8eb599ea98707c469211daca4292a4577d11ca5ac14b58e4cf0f1db3eb08e0468d6a1e758eb984ab92683c2943a395e7d548a7adae440af863f0f610cc7bbf308e9860f219ed2447ba95c7a611d4ce7b1d47070f6ae00b68a43124918b2a303852d9e90c4fa328a1ecae876b039243dcb0bee61b53c5e0e29e915c5222194721 ?_))) (c 6 0x1fa742d0cfb3553f5f0390616af85a0f1a13a1e5b0b46c2caa218321e55470a4aa14954b491638d5d ?_)))
    all_goals decide +kernel
  have part42 : ClosedState 218 (0x2000000000000002000000001000000000000000000000000000000,0x2222a022afffa00000000000000000000000000) := by
    refine (b 133 (b 131 (c 5 0x34944720fd57e411c5414695504e1561aa9f888094649ce4aa0b43 ?_) (b 103 (b 128 (c 6 0xdf329d47cb30eda51a3f111ec32198b5a40e47ca71a2a4b9f9392259938581e110477c8609da4d63f9f01 ?_) (c 7 0x2542c0b6702c76b68d16d22274e9f28d3d9da68073b5483d889dc687b2688ce952530b48a3ddf14dd49c3905a1ab93a5f0b4324e431ad1aba0c867273b4d0f0f631ae84e9a2257816c6861f9ed1a31a35742709eb535d4243f0eaf61ec7622973ab4ae822275755 ?_)) (c 5 0xd211d6dec34a361cec114f9345e2a2b9f81e850f60f559702534ae18afaba571107 ?_))) (b 131 (c 7 0x18944d1e80e048e79b0ccc3583ccf138a833ad4cad41f0c25238a20e0191c54e40759a4c0767e18054519939fa980a10f7225268c8140543e7e181a753dbe83d018cc5459753693918ca518889cd510a7e39cb1448401844ea9a33c30708e3aa69fb589e34b9827391fa6a542105159100c03488a88a03244062a721c8383391108bcee7e138ea577d7b1f ?_) (b 135 (c 5 0x5fb7cba099523cac868d073464a0210c22755d1f91e5e045745e75251f25c861123 ?_) (b 147 (c 6 0x4686229e48a62b391753a2b01c0c3c0881c6a884eab006a21e0ac6ca872092bc784d2bd798c5e2705 ?_) (c 7 0xa2d11374c0fc30a3222e9444439011d086ba27d7406a2d227069872710989a6029cac409446f9a91c83d743903f7545a4269c9a41e62327fc0a9a571d4ae5d698d3b1868a751a41ea20512221510289d34016a44442272f0044619442628d8f19442a2235a49d745409a4f97089882574750c49a095d2504a9a116a41e620627c76c52e3fe1442ba03072ba03315107 ?_)))))
    all_goals decide +kernel
  have part43 : ClosedState 218 (0x2000000000000000000000001000000000000000000000000000000,0x22222a022afffa00000000000000000000000000) := by
    refine (b 133 (b 131 (b 93 (c 6 0x290c12829c80a974d24e0ad8aa9880882d49f4528e08886250074cd24e0f9d2a429070b ?_) (c 7 0x1f44e3e87e7c47ab51d3a0fa353ad21ad1c1c3bd96a51a1602371fff65f4f88d858f3f290ad392719d1a6f2d4526f3f08d69134e4c70094cfc9c54d323a3491149bcfc1f09cfc5594bc6f6185ecf002220e0d8a94aa6bc14472341c37c28bcfa0884edf9e43b3ca5867e1381c7e0f9880f1ad203e628d690399e293f6b55 ?_)) (b 127 (b 128 (c 7 0x34988773a4e9c82c7c56058a6344a0e54d660b26a385f2a91bf22a8890c7d220b7b034967fafcf64e0a29a4554318f8eaa6527e19e4455a901cca7606dacaafa046c43587b281ca43da3cc4f90fc5546d20b2701 ?_) (b 143 (c 6 0x3e0e48854763f03aa8aa77a1c5d9f070f0250fef9d46c86120673c0b67c1df4441ada464053f27 ?_) (b 122 (c 6 0x1d8650c43534883216ba02886631f05968fc078d836ce55072340f82d745a3f1b32a7d64348c4165a169e8fc9c01e9c943e6318cac273f11 ?_) (c 7 0x1ec1f008b58d0f80594013911c3f8652190f48e0e01c36761503e1287e47f87a2501122d256622141d1c150f82a3b48b4c6aa8aa2f9644e1c82c771a5215a74074701ce4398d058d81905948150c24551382b1f0091c0504e0a571a2a16a141c015ec02523e83b28aa471911 ?_)))) (b 140 (b 159 (c 6 0x2fc35b78ae32861f269beff2881d9e443d4995c2d4987fff13fc57e52fcc64a0890d89fe2bf28a938ce1b10c362180888f663090b4c71a06cd6f62d0f29 ?_) (c 7 0x24ae6d244b4637569074a71786c67eb3b19c1c23488a9c81e1698e56632b8ae55259d0113a93a682b8f93acd79ff3ad200ca8113a8f8225663917b0ea153b2a80e652912e433a8447c9d34c8968a60a6723ebe1a4a62a2206cec6d6714839780e0945a722b91638d1a4720780252552bbd8094ec52ca726903e580e218f8058c291947 ?_)) (b 152 (c 7 0x1220e70c9916839d87b67d78a48d2d0c8324691c1f7c3f07e771b221fa9852190b03d9d4ed7ebc322d1f5713a360eb940d9994cea3ebe14d3e36025e318644d0c69af6ae0e5229a9d2b4b616268b634bc2f8ad325e2b8458cfc9c3f3d867af09d8d34270097848ae238c84e293f55 ?_) (b 155 (c 7 0x3d168662d0b59727fc3f3d8b644ec7b37cb6747b20cb4a40c6ea123aabc2716c1cb444ec7b1faaa68753b14ca435b395a3a939da6922159d49c527e3387e038a9d4ec3b0ada5be3f291f1351c2eff21a5c3a831d38e751f2d2f ?_) (b 158 (c 6 0x15578ec44b4da036a7110fa691c268cd7c3d3d829732d270b571b4222700827336396978aa05b86b34d06c5eca76054bcd121b18b49c27293f ?_) (b 147 (c 6 0x796a6305ab49c52079559e290ea3e630593e58635381f113a839d8112d3dab40b63272aa6815c3d949a76290631d8555cb49d0c0ef0d5c52218a4ea5e154ec52276353 ?_) (b 151 (c 5 0x18c0e31999ec0b0be526d012f0d60e0bc1d9caa194d ?_) (c 7 0x9d18d5c012f85a7b0c938da5716ce8da16da8daf6011653e434bd68f80f96888aa079f3d057c368b4ac41b0485a220e16b44368f88ca61100b480715951b45a573915d766f15ce50c9d8d3431ba831e17f968883693b18a7298c991feed63330526640b19695231ce94cf55c0fb18cea906d53229d054ae4e6606db404046a40e8886f3d9c1f272d2f0b ?_))))))))) (c 7 0x13cc30f1c80f1c839d84e050f8a80f03128066300c5f662206c144a2f288f88dec37c4426838fa45441f1c8bba64a30c1cf6468e0f89a721447c46f613936f643ac4eda6340297827d70449a1e8d911d51e9b533f ?_))
    all_goals decide +kernel
  exact (b 123 (b 125 (b 139 part1 (b 149 part2 (b 159 part3 part4))) (b 137 (b 133 part5 (b 147 part6 (b 161 part7 (b 84 part8 part9)))) (b 146 part10 (b 149 part11 (b 152 part12 (b 155 part13 (b 158 part14 part15))))))) (b 125 (b 101 part16 (b 86 (b 83 part17 part18) (b 80 (b 128 part19 part20) (b 83 part21 (b 77 part22 (b 74 part23 (b 71 part24 (b 95 (b 146 part25 part26) part27)))))))) (b 137 (b 133 part28 (b 135 part29 part30)) (b 129 (b 131 part31 (b 128 part32 (b 146 part33 (b 149 part34 part35)))) (b 139 part36 (b 141 part37 (b 145 (b 131 part38 part39) (b 149 part40 (b 153 part41 (b 157 part42 part43))))))))))

private theorem main_closed : ClosedState 218 (rootR, rootB) :=
(b 105 (b 121 block1 (b 137 block2 block3)) (b 107 (b 121 block4 (b 137 block5 block6)) (b 121 block7 block8)))

end OMA.W315RedEndpoint120H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1.H2 :=
  OMA.W315RedEndpoint120H2.closed_to_H2
    OMA.W315RedEndpoint120H2.init_r_bits
    OMA.W315RedEndpoint120H2.init_b_bits
    OMA.W315RedEndpoint120H2.main_closed
