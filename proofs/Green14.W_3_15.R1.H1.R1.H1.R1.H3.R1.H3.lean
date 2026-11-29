import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1

namespace OMA.W315H3R1H3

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

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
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

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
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
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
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
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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

private def force15 (M d b : Nat) : Nat :=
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

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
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
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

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
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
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
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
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
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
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

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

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




private def rootR : Nat :=
  Nat.lor (Nat.shiftLeft 1 108)
    (Nat.lor (Nat.shiftLeft 1 123) (Nat.shiftLeft 1 217))

private def rootB : Nat :=
  Nat.shiftLeft (low 14) 109

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma bit_shl_low {k s x : Nat} (hx : Bit (Nat.shiftLeft (low k) s) x) : s ≤ x ∧ x < s + k := by
  obtain ⟨hle, hb⟩ := bit_up.mp hx
  have hlt := bit_low.mp hb
  omega

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2



private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro r h108 hp hgap noRed noBlue
  by_contra hnoEnd
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hc_lt : ∀ x (hx : x < 217), c x = r ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hc217 : c 217 = true := dif_neg (by omega)
  have hnotGoal : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbound, hap⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbound hap
      have hlt : a + 14 * d < 217 := by
        by_contra hge
        have heq : a + 14 * d = 217 := by omega
        have h14 := hap ⟨14, by omega⟩ (by dsimp; omega)
        dsimp only at h14
        rw [heq, hc217] at h14
        exact Bool.noConfusion h14
      refine noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt (fun t => ?_)
      have ht : a + t.val * d < 217 := by
        have := Nat.mul_le_mul_right d (show t.val ≤ 14 by omega); omega
      have hct := hap t (by omega)
      rw [hc_lt _ ht] at hct
      have hfin : Fin.ofNat 217 (a + t.val * d) = ⟨a + t.val * d, ht⟩ := by
        apply Fin.ext; exact Nat.mod_eq_of_lt ht
      rw [hfin]; exact hct
    · simp only [↓reduceIte] at hbound hap
      by_cases hlt : a + 2 * d < 217
      · refine noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt (fun t => ?_)
        have ht : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d (show t.val ≤ 2 by omega); omega
        have hct := hap ⟨t.val, by omega⟩ (by dsimp; omega)
        dsimp only at hct
        rw [hc_lt _ ht] at hct
        have hfin : Fin.ofNat 217 (a + t.val * d) = ⟨a + t.val * d, ht⟩ := by
          apply Fin.ext; exact Nat.mod_eq_of_lt ht
        rw [hfin]; exact hct
      · have heq : a + 2 * d = 217 := by omega
        refine hnoEnd ⟨⟨d, by omega⟩, hd, fun t => ?_⟩
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have h01 : t.val = 0 ∨ t.val = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega
        have ht : a + t.val * d < 217 := by
          have h01 : t.val = 0 ∨ t.val = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega
        have hct := hap ⟨t.val, by omega⟩ (by dsimp; omega)
        dsimp only at hct
        rw [hc_lt _ ht] at hct
        rw [hsub]
        have hfin : Fin.ofNat 217 (a + t.val * d) = ⟨a + t.val * d, ht⟩ := by
          apply Fin.ext; exact Nat.mod_eq_of_lt ht
        rw [hfin]; exact hct
  apply hclosed c hnotGoal
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1, hc_lt 108 (by omega)]; exact h108
    · rcases bit_or.mp hrest with h2 | h3
      · rw [bit_shl_one h2, hc_lt 123 (by omega)]
        simpa [Fin.ofNat] using hp
      · rw [bit_shl_one h3]; exact hc217
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    have h := bit_shl_low hbit
    rw [hc_lt x (by omega)]
    exact hgap ⟨x, by omega⟩ (by dsimp; omega) (by dsimp; omega)

set_option maxHeartbeats 128000000 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
(br 125
(br 106
(br 99
(br 97
(chk 8 4 3 2 6 15 0x013943e164e6473110f21e41b04cf41e528d85f27c53d1b51ca6ab28e2f0d156529063f6470124a2449f23692a52ab20d9e5250127c83919394d93f26e0f05069e3e7b28d4380892c265224b1f203238285de7e4fcc44fa03258884dca51144e1a14982a5292a6a86d7c4d6bea9c7e364c486a4a98d8454e620ff43297358084c6bf434fe1a898b84c513174a61e21a8f8951cd9287ca4a9a871129292c8e0ea7)
(br 82
(chk 8 3 3 2 5 16 0x08ba4643e2739053ca61e1cd239593f31113ae99a45d23a293b5fe5a156890e644a9ca597faea1e668a322c896491a3248d184ab122cda288d07faec2c9b0e6d396ab66223eb0a7f454d4a9a4683a7f2d060ce4adb6c4d8b1119a9693e26645d37bfa7f690c534c9ba3cb55a2ac4ab361f2507396a524895b08d34c9f1fce64d95d51a5466c4c1855a8893e4ae46a7216cb988aea074d50d3f07f23d1f569360f2ad4fd8c9fa870f51c539569acae4a48d112baa3c95354b491d058b09095225fa9a9369293e6789fa97353352526b314ae2e2553113a50d9aa0a632528662d3440e129f8a350c9b9ccd64701)
(br 137
(chk 8 4 2 3 5 15 0x0559b454cc59f93554c51a8ea9cfd571126a92a5a292b6ae3391012ad2251445a451266cd419a899ccb4226722c34788c967e26a4e6775d56cb0d1c9f97f432035398c5c43821291478bf3f5466f21c2257eab10e549569b9881bd1121d5a50a2c3f57e8888744a8cab07f568872ae629b9fc2c9281fe8e9b558a32ac8f85b0441a1e809112229142c8d0da69a3c871399488f21c29a0c9109e869e6225748f84a6c98a6a8bc055acf0cfa189126d4650455ce4276724dcd60323)
(chk 9 4 3 3 6 17 0x046c0e6ad679570d106096a0c8d56ced3e21b334dd3f4e53b2ff4746d5620c751fc69aa4999cc55a459f110954455a08f88ab4a199823c8d88ab4e62fc8751c2ca3a72292a6a831f8084f91aa72b6232302aea3874e450d7e910e72b868a11425395a65ac70d8b853d562ad1b3113f99afc9b13f0e69fc2c7f559164781e666cf0cf3d9cd0327eab4d89b0f63a91ecf0fe6789b3daad06ad1534fc4ce4a7b55a9e2224abf0ab26c8367a849fa2ea78291b41c2fca92ad424e54f2524a4954e07bb1c953156c4495bf64623e99aac47e7e1376946d9f111571711b4d87b46d4e1371b5095aa1c8e02cd055ced4728e9fcae4a4b49fc94ad24a13392b367e96aac4959a872761fb3b9fa6a15b2da992da3cc6222b53f2fe9f94e0e695131468fead276cb256a72629fa569dc94f6608999cd034daae520fa439370d4944d4a8afa9f9964a4ce5b116789d9254ace6244cd2764ad430951acec879bd1e734fd1643ab42b52d495494ace6ab0cf23d5a9b0e6a3858bf1dc95a9d0103c91abf29c5fab4e648aac83095923635fa6c53871234a72555623506062ebe735faac830bf2252b39a9ca693e2cf259a9359fab4f614e56a6a9f053c052b5f8790e6fd4f9ed3f33d37930913252b53895a6c95cc55a40c8b62c1c418b7922bf27c4fa0e761fc234ad1e4e69f4da7f430ad20ec68090114f490ad4057e4063e2fcad4fd74e64ee064da8e4709)
)
)
)
(br 101
(chk 9 4 3 3 5 17 0x10b284890a398898b0d121868992913628cd56c440915fd9e4e4ce1245849a2ca91dcc308b30e8e9d97c8da72479861928b2557f1111e07f28e8ea19dd7f0b27a30c8b3b8db2f9882f94717d0f9d90e1fd2f21e124bcad93a4c24ebe87893b250f97a9c29cc63b89e3250f4dd52c38392f0a956830d52b3ca61e4f056c2d7e245012b50997a1e559dc2d4ad498ad4050e8b4b845afd2f2b4a99173b0a3ad4ee12e389d55212e3fa5487aa662c32022c672568b923d531325f0967c340c74366841a7305405720a7a6c05862a44a952c38888fa52889291fa88afe8e26a97a060287b0c2b65e8fa1c87aac2c32d4bd414052925a9491656d15726f4ba260ee48a9d4711648afc8f17e479b4a3a1e37a5c899465155d2c686574cd9a9a647cb123e721b4890da8f20d522a51f4d4d34bc445396a5595a15a6f4d5170198887b14a09624f69b394d42c5732915632440c7d4e4b896cc4b94951e4f44bcc54f8795b111271cd4e5cc6f4b831ad51e23c6f5193149431cd517015292d11b390e64194392cec80a8656d1480a2254cc42e5fa22e02a51014b888ce5254a93517255943394069e43488aa662c30b655c4d9f170979572786897b0cab889358b897c052912f0d25297c269a4d52549c2e51e30d274bcbc9792547a7b1108797c254a26b17415294452522299a524e60a223452a64ab94344f456cd4a7ce5338892986a4b1314f9aa670967897c9c49d514cd4794c3425e5f114960f03)
(br 97
(br 129
(chk 8 3 2 2 5 13 0x04fc972f42e293a7e7a27e4a21a919cc149aa9292c249fa462452e2473727f3d247074fa4b110519374d1369f5292f4452e1e4a549452d36470113d4d53e4392e518974d4cf978974d64624f3f304cf25c3d9274b99f298684baa48b8a94b99f393248da8a93a829f82a8491a525b6229ca0213f11296a090ea2c05399289b1369f4e60a1373944410f4f4fe7292cbc83ca61ab92368b8ab1364bc150d12724b2346e0a9aa1a9fb1a2241549435924951f49ca691b9ea6a51c8e02bf)
(br 139
(chk 9 4 2 4 5 18 0x08727c46887548fe55a242461a828ab53d3943e22418fd2ad4580a5c3f47d157454f9454ba032309120c819c8a919cab43c8328a9712db3a7e229283ba549f0bf4549602a5033c6cee07755b047d27a4056a92d1448a6a4d54786cc4891279e9732253d80a4aa54f813d530d07386a0a89438a92054628c4355335153232028127a5ce02a54ba843f93120488902894392d28aa78bf394142469f11083a7c3488cc4508ceb0cbc9691198c3d0147d2e19c859fc9117a8720281519234bd2d25c48ecf274c49888746a4e86a0a88a253eb90816494913540d844fe86a49dca6cf52f9c8a2b14a1a963268b3d8893909cb267b2782939928a9988c125d31225630ee1224ac9d824fc4392a46982a39889aa7228e7e7f2632f44b261a2042a4ff4341898a474346c9a84ba068a98cbd1f80939435254d4245834525e4288d1f62280cc498a4a42a94918c982a4a46d2f88911296021456490242b053525e62a964e27e9ad0ca1c44b9c051b98cf458c96a99234949c91b3149cb62a67f202216629396c4c45f9c98e5e4f49e90a5b2963632492c4452a6b0133a253e1132513521551a1a7f3187a9c7ea6a9397a2149fcc436c9d3e2629f43d014b8fe4d444a6205b42d1c48cd52e51c4fe6a64cc53f0d4144f8fe62c468614fc78ee731fc3250191a9c27b234d4e680a4a0da7393a7c1cd3e3fa53318d89fc344e91aa6c0456e6a92a5b111fa40a4a0fe573162227a9ac9e032328e0ff5b53d478089526aa3dd62331123205114c53e3f523205313a83f91a3c9033580a5d46bf)
(br 94
(chk 8 3 3 2 5 16 0x0c51730925a94a5f0d146254a94b84aa8d7e09b4b98d72314b94a53544c136b9278c53bc244fd73114f44b67e4b613250b94b93f24e972252541d7f0da3a44a704a91b62a4f3d091546b22263693dc60a92a6a49c526822549ba3c8c4fd8a93cbc91cd44a91260c961212a41d4f452469ba5e969414b418a5b3d4be7e4251f9ab1491a0e12f454b67eb909e3995325888a8d641c48996a4b114d493cbe1a9f2524b612888bcc441ce232f628c54be7a0c5226133f92860ca61b0f13d9b9414f65e4f45053da8a369f5264613d9797f49938cd28cb592809fa8a5d5d26e132312f91c9e6b01)
(chk 9 4 3 3 6 16 0x026e3f0114f091315194d9c8bea7480a9cc5496124f4c98dc8ca2a624c442a728925d5667c44499021024bcbe02878812029726c4092a4d9290ba9143d014ba857e0822460e872fc9307f418ea0318f5053794d2242a6c2792f6989748a057224488a4e87a167325c8da7e3d92e775589c939a69393bc9c50d2589a3683c443d860b260e14264a452b2917e83c3c4093f66895508c11036131a39c1c408ee39a259217b3b8e6a9cc4a5a7239d341dd832725e0211283cc492a061f2f53864ca5114bca38bf29c6917522888aec9d933f0a194a7297825cdea7097a3afd224445098abdcbe0249c34c55509224aca4609132f649dc25cc193a4a27ea71be5e88a05464dd1b4fd2d1814feb23051b41ebf2713118cd35a839c1d7209cc9d833d1273f92246d0f42a25075391b4dcbc8da7e33e5e92a0e5c45cb3cab98c453f0d04c542262b1db5730f949294e4419224b543318589cc4e4643c29f0f1ee629193e4ba866a25a13e4f3f25ca79fccf142496622e4a713133cc71b9c89e88992cc61e14f072851b64cbc3a851b0747988971fd2217c752447b126378ea970f637b3d422547f4e52f20f0f538989465f1ec3d92f43e6212b3f49e0ea764ca61a25243cfcb8860d0f319aa24ca89fb25399493f0d05143c940e26d20ebab094f43d075865a51d139285a9129f14f226868313f0786ae44b55944e7a97a4a1069b60d2d27e4baae1a53e6ac58892d4e488aa2113595384ba449f48d433d0c994a836d141446c72506794737ac848ae4a153e5214f48cde5a0c683a44c927e369784bce49f2738109b9bc7f4895910a50cfe735193c360aa9)
)
)
)
(br 103
(br 80
(chk 7 3 2 2 5 12 0x046c5c8974f68669c5d13227231135297f3526c958ab8ba5e2b50149842d0237a2c8310f94a1641aac4aeb22ca7215d4e6565920e52935c841cac9f9264ada656a672f13945953294d88597254aac54a6c871724d9529389c341172b8692b8da5a8ba06247432569cc2c9ba2850e022732b419270d48ca4c5c4ae725aaa59b05)
(chk 9 4 3 3 5 21 0x02469f4ac24a98c5d2b1314452b0d55b341227d14b4d93539a7c2455695c0e4a2661b0908b88dcf53191a4a95aac9b66a6a5fe1301222869220feab80a1f132269180eb3398cb469aa325888914460a29292a468984953f4d98ec69143c4b6468da4a9f25a27d615155192c4420a9b92c057a43c34e7251c8d1e51631813c8da18de8b44d3f08b5b49f39418794152f80a6c4d94f94a0287a5c9493646a161c48323d3b42d16ab136458891a69b9c95187aa41525b4ff2d4e41fcb69d4899696b318884c5530726e5e9f86833a020d691405a69713b4c446953633991b2c6654ee4647a26ab11612ab14348129f2d4ba0ca48bf9da6217e7348c8f5588941a7e2e246b6c4428711a2a530525e94c344fa8725055c94fe46a470110d44ce60650d0b2a4a7a8ab0ab33917aae885db68a54ca5251822148b588ab2a49f23c41a2c4d95255c2ea220d4f2a652234a927c54a5e9319a1c5534798c342ac9b2965226ca597a4685c2491906a192f24c8348d3669c0656b925e1114ba0c8f24d9a23c7d24e264387925c734bd3625f1124697c243366a84a029ca4b13113294cd9a89da4c80cd5434e412647a5f09b4d464a6d0ee1fcb921c71498d34784d47794c252f0d236064b421d3921643a5e5a46ae498b3446e63131e49188d4bd2326d729ac044990e3d9032c4e2858b91e537114a92344497a46730931cc41d0cfe1cd1ab90fe69a9487111494b948cfe9b4f84dc450121a859364b62291a6a8094b40e4b091251271140523135e894a4c2f46538a6c0e2b92663fc4d2613e43ae5354dc4552ad)
)
(br 85
(chk 8 5 2 3 6 16 0x057d1112580a92bd0953f48d3dad72b0a39194950583030f660c34496de86839926710e2a38718b882a8438c06469f09291271398ce518531fa4f48cf6959391627e8ba548b8991744c6088bc94da919514066a889c484a2286a268d1127f81a444590945c42c3438c4484ac64269a86d7d1a16f36ca486c444aec298c8d1725a98c4dfa2066d14799c1427f63536d628c7fa3c5c98a932393889112bd1fc42a2d234ae16b9045c05252457a29a6722f314d498a8248c9442d22a0c14a8a628292285c34da1114252a2352549e02bd11399a6242c85cfd1644cfe39c34f6cd048d311bce67b46e5610b231234450a6313c4250146d11919cd7a425010e642c150d26291c453e092a235f91dfc91c6c4a6dea7a3e069b)
(br 95
(chk 9 4 3 3 6 17 0x04351320e9f8e31101b51a3fca4afc9e1ac94944cd0549d3592a270113f848a7ca61a93cac88c3c8890792a02444a89822347f5cca52513f1d60e9b8690709b94c36564352b3363613f5cc351b0c95361b0593852d1a93937294fcbd89d1c4951f4b67620238d64c908f86d1c80ae64e103633244ae4b4784892cd4b093592cec574bd4d92554d0d96a368fae49acc6229f073122a326e128d873244b90734fa6ca497221294d24e6525474713523612ad24aa9a929e87b27c9126d3f9ac04a395a4d603270afa4e4d9fb47147013dc4d7a4142f2690e6953d93f0904f8a74a582458c15893b094c6ba2f52e9b105a29094ab36564250127ea349c4153641c5ea0e9b28e124f64e9f81c8c3b9112929a8939393592a468e2e61e4b458653094d5230c31349d2556848ab49719a5c8bd1dd132852225497569131029164a4c5c8a1488b949452d7f4fd4798c4d5a19b3164a2c28f25524ee0f6ad1bc9390a9189893214409bc8b5ca8c16989cc67e45ac69b8689308f244ad4ac2411e83a9aa4a6293938934b8971bd16b91094c52549b3416d269b95c2c1429f29895495310814ec0446c1b9190d404c5609bd461110e681a34fd4f8516467323cde8b20a51d2586a2294a5a98a8d7224681a84ad23c29d9288a02636681988f11f0131a2c378fa31a8e2717)
(chk 9 5 4 3 6 19 0x028c4dd2d4957298c452743c29c9b23e1a08f5cc360a1fca723e2287849492c4e7f110548fea314f6b9f89fca69e1733f47c3417c8f5caf412547a6d730343d0f3b0338eab917aad4785f23d461394ad730d21a4da6b1128b0512b26e1b0949d4e11151cbd48a56b92844450d5cab52e172bd40c910b986ce44261a81b244f61b0f43cbc144c18888f8ee4baf44456a4ad8244a9c4492e3993625d3188ab6121355691295c2426d092258a0c9224799aced5b115293d18339192818a59aa930925e4fe3e848ee4bd0953c164e9f1395c8a922cbd438a5478873b84364e84b140af2f24c6b23e564ac8f41916b9046926b986a12ad1724788f56af52f0b0815c8548b99897d0e304891473f0c19ea1a56cbc8290e2251606f8fa1a93a24c7cad02b9276608b798e7ea5c4d4e3145094f0d404632728f8a4ce52b0c68fced224194f0814fc6722c83a7a3f3929f2b7e81cc6b12e734f25f2b20c37ab61a1461921c6f80a62153312b622b94b85b25ea72853e3144094f94ae44f9024493f44d8a2c28710e895c8733148356c454b17)
)
)
)
)
)
)
(br 100
(br 98
(chk 9 4 3 2 5 18 0x065c851f24239a4e206cb3d87722c435ae52a127b5181ccf6cb57891425672f0518e72f3f5076b8a341d5e0f669a754a84a7c21dae05fd1d46d74fc6cada5ea6a728382a49f2665e9ca6e5860f2125e9cc0d3a23229b6b16641cfd439cc9c549422493a5b53244c861a56480922509130d2c250aa303048acec2a8cd49ca6b218db0c565129f827e4e7b5189c9fb274dc4869a7ec7c9ca9e9bc6d862368f9ed2b5789ebf6123f51b11695abc7f52aac54d6d86a368495e47c4ea3e514b32a6373526a9bc0c9eac2a684f94f21e9952cf63653c41ce642d4e6e47d354dd3fa2c8460491516364fd394de430d618a78b4cde133516d9ac844d613030c32be9f0d1354854a5ed1428ac34ecfe5e15251c8490a069fa1b2f07b12f569cd4a6ba7c4393eaf2fe76224a79ec28b4f8da1e9f9458fb0c485864fc3db0d7e30e3f13042cfe43090bd4351254abc8f9162a48b5789eaa4fe81a9557112c2a292b9ca2226f432ac30d3a9b93f5597f119a826a9fb0ce465c6465a7e2be5e2760f2182855b5c9f0a5a448b57893a6e5f4facc30c9f13ea32ce730717e264832ad873f86c2c5f99625efd1fa1fd5613e671fc97bf636236911fe1ab322255a1a8929e8292f4453986a8d860f2c3043b2d224593e2fd46b357836cfc7e956b314332e969c89fd0d3993c3626146c311643b2c518af49d96ab24e1462a5fa7f27d871b52c5c828a2bf55e27e4be429c93d4de6a41eb30515b9eaba5867e2731f2153facbf4464a38bd145467b116184e53d51a0e97c1426e55c84bd9ea77116b857b0cb32fc8b1525997efd4d62625f2113f5fbf45fcd61323)
(br 130
(br 128
(chk 7 2 2 2 4 12 0x0438f645b2cbd23291a4e9d1114d6468d92148d3f4d64e4644f7032797b5c243374bd236ba764f53532e4e2cd52a514f166cb47e6a1fd359b9594d6460509ce8a950a7a2a7c39ace5e5490d4f417ea7c5e3697a5451453a7d8291a742867a90a945989d5165f3593b0c5352f8c94553493428a294eb52949d2a622cd)
(br 134
(chk 8 4 3 2 6 14 0x083a9ca6afc4eedea59529392f21c9f24c479134d33d3a135a2a76458facb5aabc8da221f43891e4ec88a7d2641d7e955895924e95cec6992645cbd4e22247a4c10639c1ccf3e9129d5787d13ed34d50b2c2b6cbc97c9c65d656a26b1b4dd3b42d274fd561455909f8aa65c09229d1565fa5e9551b5c3e97e53a8a48893c1d4229ca1608539229f285122fc7f32c2a62250a64910a12fd119fa8c538ea48a242a4a3a793d938a7cde73070932aa860995397ca11dc831be8a48b052a2543e92acb12a558feb32256ac31392a4b16792706f352c566166539873983858e32b329c4794e29c638d767a3ce33518e4d5665fd1622063a9cab9cd8483c4532cd)
(chk 9 4 2 3 5 19 0x0515399fa3683b0c9fa0e4ed521f4a3ae89c9f4915147b7ea742a63650ca99184bd66fd2b62cf0b1b097bf5671f48e6acd1218392997a728d89d48d1ba28225965356d31cbd839472125f232865ea9f1b6ba547e996254fd599355793f2757e2951b0fa48acd8e237390cb52cd49ca6b231865f9234d53e5591f3f07155af52b18e1c57a3f6574f1079f849af5299793f29ac195db5ae25489244224b5a52c14fd114aa74889f44fe529cbf43e94e529fa23d3a1f57a27596afa284aa873912b5124295d94224b3255461666199495528fb5d071268fd46cfa2fcc34ad343e92a578c16991b13ac120caf3f5874522ea889d90a9a17e41b0cafa2b2e4e5148f12b4d14e93a665854b95bf44793a9a92b2f14397a6681a6acb848bf2469993a7b26695871071195224292643acc93aa48b5588b63bf450a9e10aa15589cd2535598b32fc896184cdfaa2d25263f54f1b0a99c4d7559494d463ccd2b678b329c31d6655926b18ba3c29f494fd665391f0708f59a1224dae61cbd9b191176594225e9592f45d669102f6a2714f891cfd2b3d926bf32e4e1278caf4294a98b966cb0a18ba565eb3c9f578a72fccb135979965fa545999ea11fa97cae124bd1948c4aa8653c6c8da4669cac6090a46d27305073184ecbda6bd6b82bc672a47f59a94499426092249d528ba544a827d4244a94284da959a8a529e3f97e950675287d4ad162e731123f8b54f9522228dc5d392a52aab1426084ca36a74d53e191509f4a554a75873d)
)
)
(br 134
(br 90
(chk 8 3 2 2 5 17 0x0d725e65c24af01a59f772c54554c8d43808f9fa5f3b43a9c20ea922d0ea325e9d88f588a94ee6a9f152ab6b89f24c5165f5d52d355782aca31fe7e9ea6e4fe6a10f3197b5c9fafa4d4feb32bc9f618bba4cab23c4c63246c54cbe6ab30a92548f9aa5ed730d9b1119667966438ad24e21d66cb578af46c7f15e87b2d8626aad30d9b1711e2cc93a8a9aa76cb52d5e11ecb22241a7cab22dae35c3facd3f27d8612ab324d9b0b)
(br 162
(chk 8 3 2 4 6 16 0x149254b30a739946d32ac59b2c608c154d7e65a5e083a1b2ca1679534bcbd59abc09ac05fa9ca24c14c51b1313e4a8a71fc7316753a64954489d2542554f4d608814bc7f59b0c49e0246ccfa9a72988fd618a1a6b59132c397b34638234fa935f966559656785fa247b2ac9f4bc1dc9924c2aa7d5acf14b54cea5eacd5e1227b2640fdb2aac932559e3fab4af0bf3da9c4886307b54c6f191fd2a9bacc2555b2f6692f13e9d1174bd4e952cc9aa6f6712f3d8954cb3587111665f9962cc5fa2c4457e59996918996f11159afd370a1a1b3c679669bb2c3f56665cbd5e142c1224bf25eb36185f99ead272ab0a167abc9c856ce511b5acc61cbd9b0b)
(chk 9 4 3 3 5 18 0x00b09667d9383e9472717ab34fe528c9274be4232c97b5cc32aca32ce622b50766c2c1167d56a260e65491ed7988ab236bf2cc9323d9b1102c6dab2aa5ae16253b5c8727c4fcda8386da7a5e9e96d6183fadac344d665f9774bcb167aa455aa69790346d2f61c6427ecf51d2f4f5521cc4be5290aa5860b131d53314f494d2e2616418e7b54cc59a8cd96220fa54b4c832ac9313294956c30a79be724c697132424fd316189f8df3148626187079392f41d19446976507559926558b324cc32ae72cd8581cca3264cb989342fe964e663134ec2fcab889114c8b8cc55acd8ba548b8b6a57391973367ab6a59612c42467e678a7cfe32978a98dc446055967c2dae14b8585e9965695f4b56e2e2ae36b3054db6662b269ab4959ca2e8db3c80a726996958469ce5233f8989134ccb1669f9970b9386049125546892268da5e7b22265acd8640e1216365c3c14717548c0ad281a56233f0bf12f2654e5993ea797ec388d2c97abe5f92f2a62f1b1324aa9a12b2f85c9c8da9687a4e4fd4b49d1b28dae84ab6620e2fd2648dcc433d6297ab44192a39ab620c93a189156ca17e8c397c2c23c7b559621ec831c4678feab0f667a7ec75695e25f3f31d4e12b3f6182b4953dcc429e955592612a7b47b3d7e126639fa75126ad23c9fad253c5fd2ca7acb3f46c6e9559c459b35)
)
)
(br 126
(chk 9 4 3 3 6 19 0x05c436ac427f2748ccf85d9429c875290a1c4a75ea2e2956693953290aedc6460c721cbd91cfc9dc5e229cd1419653906d749cb6a229192f4ac89987234a6eb4122223cfab6866d8d1351d23c2ce449cd73e9974d52848ebac74bd2bb29112753329657ca430ca31869f22c4e6a66191a4fa82af8b821546a1c8c91a52449158f5d0a72748591829cca8d2162e59a049f8a6cfd41918a9a3e99a475d94a4ebd0a7a0a4e31d5e50cbf91cae8b1918e5f893a944beca1535954ac710abfa085290b09a6c8e32505134ccb2cdd2f044e169b3b8894d294aec9c59c452fa2c044a4c38887f28e4614280d954597889c8d290ca80a9552060a04cf4695a59881668591428142d1440513599134ed276589111bc2abc851fca2a369f6184ea7cb3698cb1679554a962e34d2395cf4c08cf9c9522cc5fc8c3993724ce254b3d5e14e9b9973b27313528a92fe4e2953f25289b3dae24d0b1894ec8763c8ccf668d313ecf111848cf45d9ab32a32307f4bd664fa948993e48c89acca53362e84a8414aa74f847a152759859a159a899e8af30c61cbc59867d14b32b7272a55e11654a96a2c4d3b49d4a0ca50946a561c5c67aa25f854d5acf2fe129da4e5452761c8e033508ca722f45eace524a59f4511233cb35788d51626166a166987358b96d18259a734502559cd61749)
(chk 9 4 3 3 6 17 0x067c05290715790a0cfc0955ae44d4a54867aa655c4d09152d79e8bf29cad19e28c4a956b34895e52c4c4fe263894ed78c85299f1314ad780c44101256dad788a4e4f612426332f0adafccf899af1b25e9e822f434aa9cb312a5784aa14216628f598bf23d4f1907b4c47f45e8629c4998e7113f3495333c7b38a56322565e17e578fe9bb1d2f85ab4166ab42893156852a51e53855a3c9a29ccf1674f10a47aa63da36bf18e53a5e4291e11eb30ab429ed7e047d14c746d667b67c652a0fec723cbf0458fe26398cf2fe068baac4dc7112a389ed9e9312633c7b6395283087e3489ab73f8ca3e8b87b8d893979194bc9385acd5b3517e4bd9e618cf2fd2f30cab9f92f0579328ba2ad62363647afc42b0e2e35cbf17e17e7b55a557a27e950bf4bc97b3ca724d2a5a8cf528bf42c648fa469785fa3e2ea91638d8245539faad371635ec6d2a2ad1746c595569b87b8db3d5b3559cf6222a6bd17e539871704692f54cfdae053af6a67b2157e4c52f59c448d895a54a967ab442a6250d2f569172fccf2ccc30fe61cbc8d88d1602cd)
)
)
)
)
(br 130
(br 97
(br 128
(chk 9 4 2 3 5 16 0x05654f28aa8a9608d39d154f2ac9d6594f29ecb4e54735063d2eb3250b0a7b1752672968acce52da9892abc296735f5be861611bea62a4cd63cb463a82153174854b39a7c6c52a9a65a8a14da9ab74514559952cb9a8a5a6b59929831f1252931b4849721a63ce6b253521a78a6c6e8a5655353d4514f8dd7c90aa74360889534c151cdc53692908a5a92bd28cb5868d1434bd5c97b2b6a6c3435994731512a493284a58d8d1285398694d4e5731704bd6d5232d9ab4854a967353a78b526ca12425fe2e951369e92a469464ca7c5c95e45c6554d4aa899ad11116793a52e9a29ea735a285ca6c73274a5296a98e73559cbcb387f2fd6625e7f47d8217ac117e9728aa78c15791b3053f4b14590c7eb212a4697a4eb045793e5facd260af3b93eac850a8b0d97b04de09d5654392827ca34e957252867a9c89527ca3a2c5ca2c854a0554e98ab32944a97a4f89d2acbf4f4b0a7acb5994b27d4b25065d7eb73915bb0a8b2f9ac9c6399a4953d50d49237214d44d54b39ac89f2bc5194e90ce49ec6d2f4d64f23)
(br 156
(chk 9 4 3 2 5 19 0x15324b034d4a6a7a3dc8d6f13eb7a7b1b246afa7b372434315f50535928cf5342859e63295358d89aaccc726a63ab67b526461c5258bb344bc62c6c4ac65222068daa488accc74b572222b331d9a1374ec852d2851b29b1758455a364a98f19141445525991963ae48ca2f3d52885a8c0b93ab4e169bc852d0b0a8e429aa87179f8b098e5857317173197e859a222466e11a4ab04a3215730d4d53d94d3c51a4a8c9721fc4b97255a7d665048cac35d123a1df4575614ec954d9088d9975f18b3715dafc948c8156a39fc8d2fa8cf44dd4a9fd3c8d88d94f3d9bd360627a9f25d4f2bc5299650a47610a791aad4307f0b29f52a9a50e46b915f92a7aa7c6e2e28c971ed4d304b9a529fa86932b624450a667e32cb9a68b90ee4aa45821ec49a45676b869612b6a6ace122a3a7c349fab7259ac9cb8a6a4fa065ca4232c5495e27ca72a90748a844b936445121fc8325d3227c7b25c835091a146468da599326548b144d906889421bc7f48b34a59364888532d1ab9869736144890762c35030c75859a7ecd452d75213064a48c9bd7c246619b851c8d573f10b171424d8246d72746d1762c367b592ba45d6720657e475d143b392750d2345c529f6be1f55e2969f210712452a32d4a56d232954266cd6322872109aa76d3171231b166cd48e9259c912b6a1334cb99a4de2233d439aa5e63166264a1489836b8691b48c4894eb4c0cacc342875f5be46b3c5e7b45)
(br 107
(chk 9 4 3 3 5 20 0x085c1c4c9071733f4dedac5043927075c9568da6f251269fa3691ac7490a78ca4a24aa4ac4e649d4f247670ce255192252e12a4f43927538bf3f0c54647124d4d3a25e9925ec127f259b8b12249b0e6a78d819d0a9d24c13d0aa70318bf2f4dd2748d0a975c84644b9f94f8da6e93a14fd55af42f67a31491c9438a6afd27a92a42c128c93c1d3a1194eb04a0a8c83af57248d3749ca35582ae7a8cd44a9a4697d24c0ade9b89b97c846066f3549e369f07f889821dd235185fc1cc128ce61469ac445bd3531622739b8b7a4e529dc7f044af50a519374d4e6938fe52a7c3f8a542a6e3611a9f09f296429185850b4d93c1c97a6f1113f2d182fd46c5f45f4aa464fc9f52a8d72d110eafab22c6974f9461071eca3afcfc839973d4d64e1825190a4fc44cb147259b8a5cb44fcdd3549e361273f07548932bfd25352374d52ca5a4aada9a9ea6b27087bf8d196926949474f97c3415928d194f65311095284a3294ca28d3a19ca35cc967e04ed053dafa7f2529acb46e4e12a39c9492a7492ae51b91860c9511125afa8ccb46e6f03026d6b52e4a90b051b9b9119f842cfe0e0a3afcdc595595250b3f4b646c7)
(chk 9 5 3 2 6 19 0x00fc34445ea3355145b7e8b38886285e63acc89256361427b224d151851cf5450fe0e8727a20e8794a6e44556971120538d90683a858e4d839c1d2e6f08346c1949d294ab9292afd2be7b1239392a42b0566295a27f27a948fd46e4a46e6e8389b3050750852b04fd41da2cf08d3890d255464c89924e9d5990d4644ab4430a8525638a7c6ca3292869dc8325e2eaf0b30df3f8f95b28a95918ab93949287458b826afd266920ea853892ab30ab398b64d9494c92b0314193a47178d903127b086f1dc7b1497e946589ce362cd3a28e1b352132929b4150cb786799c7f55a1a94cfe4a067a9a4e9face0ebf112918cf2cdfa21e0e1fc6f49495435821371ad8e6f2fd175191f2b3258892eb913f91a6a28a84c8d354668652d235663650d1946e4e4d4524c539d0d1928b1b0a153973273393709d90a836128288a3e50636d12861cc9d8da3f3d12193c35822ff23294b915e5cb04aca8aa19592be6f1112a4489122495a4c6d4627f2147d1b27f2d12e5ed244bc353d1434bd1428e42a1a5aa08b94dce69e94550e1a8dc9e0e2464d94244a6e1239bc0d832518a68973110fd8fa324fe4a23345495491fb35919191fb3522e8cd064e2a2a0c966f7f1355253d4967e4d52522292ae44c9a262972915264614b25504a0ae64e31462c44d19ba8ca49a256c2fcd1314e24d9134948942103c29a2a5a92bd9b937a093723e4d66e739e88bcd5371329ec0cbfa28b32ac2ce6a5de7abd1231926a52a329ea6f4193c6c505499ba7e5067a2f4a6ab29ed064e47e8b070b9ac91b4350992888a164ed150d2be526b31b9a9094fc5ca36a5939219bd0ec69f)
)
)
)
(br 103
(br 132
(chk 7 3 2 1 5 13 0x058e4a85cfc28f197e94788a7a3342e6325fd1e4b330b1888b99089b11e9f42e4b371823043f4c168cdd4927e9ac944fd3592a9267bfc8c3f49326cb36894246572a48524d347acd359285ca2292a4250a4d236bcbc339269e88c9a685d844da16a128e1f692b104dd750b4ea7a5eb064b2b206cb)
(br 102
(chk 8 3 3 3 5 15 0x0a19fa3f51bb0ce49689b2a6da9cc4499a9a9a85eccd3541e8a237354fd2340dae0fab318e9fa2eb909163a2e9ad16725c4a3a5e52a44b195c6447936236b33d9374b60e4d4b95165e9c89bc6d2d4bc936b9192150795896c452b41c3413541d3759972859354fd3691b1858a6c932949d13fb1c35036b844cd5199585290d55accb91225c94b599cc946b935558875990d4d8d71368d21a819ec2e5372f24c83479254649cb1ca4a4b2b12b23d070d83a842865e94f24d528f34896a72a4aa695c6d3f3d850a4c435729b11ea92bc28536b3978bd2151b01)
(chk 9 5 3 3 6 17 0x09f4ad3914b4bd3e95a72419ec91a362d495296e259c7541e563f47b48b449ea1a275393d91a4f49543582a10a14bc93609670114220e1a1d4f61cd174bcb380b2c948fd4a4c75349b9531b16f8d8c788cb51740e8e45d2f18e436530722ec12921f53a266a6907194a91a81a46721264db06422a62be5b1b4fcafcdc96a969ccbe0224ca1967391393491aa940c50e4294a728510b50c97908b6e4d5d94a962545352b8f9c91981b06563f56d4442227ec651b99a5a20e7e8fd48c66529b92997d1c49906579364852f5256126da622f0b4bc8d48ce49791a42891286b3ce4a1d2e0e2544292e9ca349d28f0d60cac4693a8697a234205224ce571942d1e2574b31c8c98e8d2750d60858687114648b98f397e81064f60a46398714891e8d11abd21a46a55369f13e4d860abc834e51a4e52b8c9a701a2ae45e95e4e8b9a7c1f56aa12bc96a4a88a429c90ab92751609f529073f6b29c92e8b1478d9faab08d57488a5c88aba9cd651617e8b46d37433180f7535793b0d090935532157a2546f5793a8b1294e5214d6369b88db445e8915893a42cd425d7a4293b21a1a6c2e49d86a4219735464fda9a16ab39842e5288b449bc349a936534a7cb49da1c847ea8647cfd064fd391299b90d4fe5e9ac4422d5315e52a9652d7250db65f192869fc949ba7e10ab92744bd7a4e9ce872108cdb54360a0f2b498bd2e4a1afd4f0b1328b19ab2c434529631194847db64b3f236305272b818b1182af27c83a6e4d636286c141d1baca6c88aae46d7)
)
)
(br 85
(chk 9 4 3 4 5 18 0x0b785094efd2649b66cfd1b1194fd1b111b3c8d016694719b3f848959cccd539ec4e91a2748d6293b2850157b043b9361473b4aa0224a4a99c66c6c60a45015089fce50153a948fa567e93526d4f4647b0fe8fbf443c6d9ab306d8c91a51d23202998d8818e6499b5339284d13350cf4a0c94a6a55fa2c73f2bb470a3319277e9cc1c4a715122dfa88946959f96f48e9209592d8e06910e69189dabb3f24f4792cae121423dcfc95acc1c4a123633230ad9c5662329191c6d0d0e31128e918389b44ed11389ed23250489b49a49a6624eb38da4628e9b53d3b88c059a2567b202a9a572320240922c15782f5223aa14a3222fd040d21436669f46b0572bf18a80886a4a80a3d1f598a7cd51747d0d4ba1211b1740cc1040c5e0286a069725a46d1749d0b47a3eb35c90b46c46d0b25ca38b89ed1e068f1525998f1f52892b1d19434830c1518c9a0e83170a38bc055ecb038a9a892953725d2b478fd9f97e24f474ac95d4cad9539ba16938fd95a249ba5693a5ce618f6324e3dcfc7e9968907b57a950619c2fcafa99cd3f22d2627c939ec9729417f0d2964e63ced465fcbf4fd5109e8e67b62a33112c62fe8e93c6c314914f8a563a8e46d7)
(br 94
(chk 9 4 3 3 7 16 0x10b45c4b8973792522c929170b4ed1f4705f4982e65e468ce9347cac1472792c0423da2051d3aaca450d59c964e2fe979340daa559a3e129f1724799a3360e8d8849732346cce4fc4d90749547230b32e9021671b25525444a9a5673919ec83a3627f253f51b071a2c1e8e934884991f0746d0d0d34792639c947e85192a912253a089b0963254451f0911649549145463f4934491149e0e28c7d41d2eb94f89348c9f1414989d4fa4648d73252462ccb94f9271b80afc81a0e4952121aa9caca1a7e4853f4dcdca3c9c0c6a545c6c4dc1d3e10e3788e9711e5c8e64b94e6341c23c735393a4388f18cb91cd3e52d0c318e64fa6e9b0fa12aa53d82764f9f916874d84d274ada96a4c353ed397847c4488a5c54d4e1439792ea72f97e173114f879214b9a0688842c46760da851e65e5b19d1f3f068ca622114712763227ab6cbe1a26ea1a7c6f21a80cbcb6a22a1cfe4227c8f2bca0aa221a9b69a872f21a9fd1e4ac113f698d386a960e2a7cbe3234e4a90a4f07499493f47ed6c6993e25c8552d2749c1d2508f4f89923c2fa8292c1d26a5090a4f2b4990d4dc4a937254fb06164a49f93ec113f1115e4fd0c9b8e72f25307081a7e8ea1a5f1b91b5c999a642cf65187b2443f51b54e32315369f13f170d34cca34864b0b528c5161a29af1925b012024043d87b0f6995fa6f2651c944ed375193695bf44d89fa29af1b9182569f4789f42d36d76092b4ec959af2313651a7e0ec7)
(chk 9 4 3 2 6 16 0x0276a516641a530924453c344e89729c9342885a768718c5292f1724d46b9048a57175986f166b920e9e0a5304caa31ec9ca470720e29cf72b9d8a49a2a7a334724a91cae12c701bec2b9a790d21b0b0a550d0f179388ba1a9ad8676335270c1296c33b25a0c152d867693c5d060f68c9064982ccd1979068725b1724d734f0c7528c18bcec2f8598c681a0d1e334c11ecff27a3b2c379264ad5e12b49cec9725642c8d722de4e90b25524b984afc27f110cd4dc95218190d83860997274dd2510d92caca192595a9f0722213a66a570d27e43c850232cc14a9a228e0f3b4994910ab90f72b0f69d865c1c974fccd1364891a4ab052625ca726c6092e9569c349591146cb54d849c1c9b69b445c8b50f6811de1aa3978b95245c8af47cac20d5e5f93625653da6a5c1d262449560c3412695abe0ed10e6c7858888de6092aaf0f6a71a283a369b4bc2458e3f8af1fcf6a304ad8d0394a36bf91b5c18ed12854a4d97e2226946c2fe1a28cfa810b6419468f0d3639114bc49a5b078691e50d2f48e36950c73e8c796a94a1a369ba569187d20d0711f0d2fc41a56769d6b8952a413a4892b0d6097ed72c28c8c11f61a1174ab052252b4e4e13a4dd2ac10ee5265ed329238afc0f6d34452a0fa8f52b1e120fd9da4e49a74849aea526cb3025c83a0a95aea309320e56599c5729f)
)
)
)
)
(br 103
(br 134
(br 148
(chk 9 4 2 3 5 16 0x02accb17a84a6289acc4d8b241cac13649a0d1a5edd40fe835ad1a43c83b2a841368d0f65e91a87d96262f4256534990e1fd2b50c59baa35721a23ba268d28612ad2ce9ea86a4883264bdb48af2ad2b44c2bca9378ab2a526d706f58849c1c9b5ca0c24dae1c62657972ad468aeced134465a0934dab52b50e320f68d4ac21caf46932835084db5d31266cb26696a6e4b676a7c1c20692a794fb5cbd4308754e624ce9e24d2d9d8d72bcb9a696b978be95e93a1ab426ea7a7f5122daf11b2a54286a6da53a1074fdae5f95132a869c96395da52a0bf26cf75f027f5fc0cc6674354488a76b085f8caa940e6240e129934cb1568ad35c426a2aca876951d7a2a4d320d2b0834ad029d09b3f90e5784d9bd62ad50c9461a124697256424d8684a674d27657c1c4b909215265595ec11a65497b250fe4b9264190e5095e99878419565454d83a4ab92bc99959331969d162611062328165898c66229712e99119235964ca4a47aac2222cccc634ba2c8c933030478b48d6588d5590b2347145aa5ae494d302db0a12991562d8b944d2657a355ab510343936618a926659bf442666618a9a3b2d534ee1e2a44dea299aa6a7a8651d434da5b1312d5897a5fd1b09152a193b50eb284abd5a2129d2f4b525456916126cb23e669da7f812d647931889317e88122c95658cb5691aa90998899656c0dae15f25958cb14fb6ab240ea713196d71132aab25b69e1636da1b0e7335)
(br 136
(br 156
(chk 6 6 1 2 4 11 0x00142ca78839fc644191b4bd362675d59cc78cd148ca762328361a269696d4644da33454a841acd9a28a8da5a7b4bcb156cd44668a5cb4c2b66a85)
(br 107
(chk 8 3 3 2 5 15 0x02a442a7a9b97798c6c26ca9b2abe5d4cb9d895a78afd966e9fc8412b3161a665d67b2f10bad87ba78a90a9328f64dab4858f69f843aa6ee2b47b4d93753d3f58a56cb2d27e99a9aa39334fea2133b6d1c99ced3f96c951904fa1497618a8b0c4f91eab24240c6399a2d5222d3153d2f29b33859475344b906969734f8cad44dc6591f331625497a5f95b3f929478d8a7ccd3f9794f4fe3204dceb5189b365b35)
(chk 9 3 3 2 6 18 0x028683aa48304d6367b2150727e8359b342acc713a4aaced209e4bddd6a156b55889aacc9526d071308f968752c63220d6a1e57ab916d0a33546485669732f2d25aa32466a296a7ec307f598d64187b4992e16a9320cb32a497a38931628597a972a50e42c7f0c71dcf69925c2ff2d85a543f92a36a3c10a3a9c5133f9132a3254787b464874b4751fd2ab31664392ea18692c4186327b47a0c5986d2549920cfe20e32548e293668304b32f68a9a8bd4b8a2ccca2c6e8f1303da76c72664f1ce8683a0c1e4973a8996686d1fc599e48317a972374789a54a2a7ea1a8e2c59a89c946692a92cbd362ac9b20c1648510a4bcbd26558a3a4a694d93c11e75639524b926d31a643926bd5c8418e659d1525075264ca4b8b189665494d365286639670b23696841b1c7746cb3a2859acf454d4975fe265fe4a7b2ce3d9668ba4c5be1649cec59cbd5ead16a172952640658dd0cd3b2ab4196ca42aa442ad66250d3707f24c8b26d9a5ccfe4a236c18cd2a6d74f28b474fc639a62cd87379687b16a96a6ec39aa76172569672d12a26d5a26d665ad14669733f0ada2a7f3597c040fa732a4851e4419d55a2fcab2152a1665fa749521451c9e5fad58625ca2a7426a7b41926b52669ba168ba4a8da5e20c932d676ad2cd5e1067524a08339a3d2b6d0f25492ebd2d5729f)
)
)
(chk 8 4 2 2 6 13 0x0c316b5923212b4aae4d7b5a4a13b11f2b4bd4356c948d24a65847c9502b5acac47ea862b6724c5458c858d694decf514e64a26f254e52f95cd4899864792b598458e7334dd2f1672b4b5454092b28b199aaf4a2a4a2d45aa7246db586494b52bc172ad3364a46865a056b595882b50649d0c234b14e686cb53d2f2864e65e2a4b17e85fa629cd0d478d880a73432724bd1d96c30a14bd324796216639ac49356b366a2cc991a226485598fd4bb0c12f38bf566af30480a3c80c4c92842c96b2b901ae9eaf4996689ab57b17)
)
)
(br 126
(br 154
(chk 8 3 3 2 6 16 0x051511246a294728ea1e0d8e8dc4c5162e88d3cc2a8aa8cdc969379190b137bfc8f0b0928a25abda8a725741e4e244493899ae48af42171320ccb88a72a518e4b626b13355b612a217196af4a94899a2b32d04e97ab32a58628a8da448357c5da349048ca4adb8923a8ac288891a45a33d16663852ed347588a5a6e54ab6164dc65ad2a9acc9b996a90d75a61626f6352d3b87a565212b5f2ee28654da56261c463616661c465e2376350c27cb34dec646d4356d7c59cbe47310ab4de26a289f9da629793b2352f1525e956c38b856d569ba637f22f434be4701028952a552662b0a029c89b2456215acd054afcb317e55967814c8b332d4a56cc45f8cd56ac539586d325)
(chk 9 4 3 3 6 19 0x0aea9415aa5ac97aa49315261f2d04dae4afa28a6ae53726689dd45c9665e8bd2cd5b4596852afa654f54520235c59cc45ea77011665e906ad4f54a29e45a776952ca7d353d4a85ea5e8b2d29e4f54d52933a2c667e57c2be8ad10c72ad33af89db44a1b1e2731ae89cd1452aca9e9474068b3f97c44194ada1aa612f215854c563471620eb65b3e0cae99491688809948ca9a97945a1a467e2c25e488d86baa9d1501145a1a26bc82cd5b71b09132553b80cb489a8b195ec8c4eca1ac33909cdfe8b1917e5694a59cf6464457544c106899238568a7b3b2224e6c22f488aeb4f8c93b5667aa50b9a3d165a4ec53d66465015ca945369e215399ea934597c5c53d72568a8ab50f9890f8c843d0b24662952e45d52aad056a5662a7c65522229515a87a944aa14a9069ab54b610b1235235d52aa295d04aa3da655966ad52cc454c9faa6a598947a2c658e5453f5742b45f52d842b4b3a29af195e8a284b5629510658a969e10656d3ec2b9011ab941d1e8b1914510a2fa1e9561cf62e0c3488b99d8bd6ba62952b345a4ca4ac9439182e6fa5151d1994825eb984af415d52acc4bd4a58aa6621826512f8795a41acc28b1e122a633299f88cca69251caf4e4ad15a5e50b2ccb92baad5289f11f2f30c96a5eb35e8a92f52d58d662f25)
)
(br 102
(chk 9 5 3 3 5 19 0x04c46397b2525696c1caca5a9aab414a52d66ad92c2c574a92d5660c342d56bf2cca52d44dcfe265522f5374bd36236b59acf52a107b1a444aa6f0f21ebf26e23c9354854cde6a24e06d7928a91d50f2260ce3747a0e28b358d961978144ea7b11e839c87b87acc2c443aa4a546d1e55b5e3212fa89fca2c2c496c2a2c6455a1e2f73f52c738590b9b91e27e8358a5e2ca97e34b18dcd49892a254a6c665a9291948c4652b2d0b14e92a4dc9499a3eba14352e27310a255c94a1963191622cf134dc89a677fb0cb66ac7246a184e9335fe8b772c63219cab24c8f2c66a2ce5f030e23f9621664acbd2655c5c31d1b3d90e4fc974d89b9947323d26a956826d06ad23c2b68a166419a4912f64b3f15a44e3250d192ae8b03145978ab58c5d731111956828b1956d3485236bd8b841ab496a2e4fe5e2e48198eada19fc96a4a45d2d30e8a97c6452a6e12fb0a768f2ad3731e4a2be5aa92461ed2f294bd9fa6e2301)
(br 94
(chk 9 5 3 2 6 16 0x0b941d232321ae3dadaa8a5669994b5948b94ec5297e5ad35294dca2cae172513756891cdcb4ca64b3509f4790b0974dae447c4d5a2e49b94b4bd734721642e2626c755c8e6ada288f27b3744d6a116d11223d9329b099d1e8a89c652a1e454cb44b5664b53649c4c94a761c49b2b68a25247ab494b5cc3a793b514b325c9b25e9309f3c92e42b0e6e35c9b2b626d113e978a9152b56b8d30ca4adf55b3d038a9aa7db5ae2455d0932a94aad126d78994730e8b199a89aad4912e49aa263998644d4545c734d5294dd662fd195cd1ca3a969ea869b8bf26e7d2e6130f042a6c931ce120fa27a6c87a4ca9578be9266531e2626c81a4c9f5c832ac66d12a5ca2e7321427d2f69c0ca947ab42a67e8187540d6a1265791665116b5949214fcb59b8a92144595e655cb5e4b1115a8d95d4fd134ed6d889192a5434ec6b89b2157263a6f110b99dc5e4a1231345d2f12d4fa5e44e4737226c721256d4e6b01)
(chk 9 3 2 3 5 18 0x05699697117b08aee4d4ba181848bb7a96d18596152c9fa9e89a8ad111e4bd5a4fc5e3243cd72648f27c7b1262e696ad54884a26b32e44793ead6994528e4f9aed12b4959ac4412e5163254b453528a98acc54a6ad388c0429a40a156681a424dd29253039a844e32af9a644cc358d31548a530c9f34d438b913295099ad1c2a5123e9314fc4f49dc5d2d632969fcdc58d86ab59894b0d7e52d2a45d2122e952a49f5cc3c50d0a10ab92aca9908a99a93550e06d788827d2d5c8a925f036195e1af3d52c4411f61247379ecd602294a6c243d89ba89314bda68c8cca86a89134ed514aa0c11e835c95e4cd1323d3611ed326d4352d758e1264c54531cff431019da2697b4c0714ac4efe6bc66060a2c0cfe63d0c9693e4cd434ed8e425664fe269b13384a269fa76d390c445893b50c8f88959294c714334d3e2acd363a8b112ce4208552d76570b14d528a89fd1934c27c836991e55a32a5163130e23fa5eaf88c5c4c62e2953f40c588329fcd32ad4a5acc4a1a8ea5c4c24d3e81b5e2242c2467eb10a5a4d6658cdc0e66785a469fa8ec784cd444e6aa2913514a19ed63126d71633b4be0614789ac52f25eaf8b87b28aae90e296d25128a3dc658e34c58cd44ad3669a1642d4a40ca517ea3ac66ab308742c9b50b1e132902468eb324c8735c89966af2269b26289b1c40d174fd264f90eb988aa55b25)
)
)
)
)
(br 133
(br 94
(br 134
(chk 8 3 4 3 4 18 0x13549c5c89da8a42d357f250be2a2854b897488cd4d517091888b9b39519da932d1865c94d48c95275f854956893058f470af14b56e8f2d4ce222972d83a6e60a424454792a5e2e49334e7612e6096683b0c83a4a4950748972bf93a7c4950720e93a4ab35f849ae5a72b05ca265724d1e4f8304e6af44d8e254a8a4aaf2223eaee9fc4c498ea3594d5c512b95fab41ee4e4aea224f4d949334ed3711e972b6b3a8ea79ee2216f3990f6349c939291124e90d34448f75b9794f13e4392e9b12f3d90ed314b579165484469a40a2d0a4ba4c1dc9f97a8ec38389711e9b2bc26c9128a7c4652142a4a4ba4d82d7)
(chk 9 4 3 3 6 23 0x123055844d24a25d48ca562d04cd28268ac2097534b384a768ba26087dc503493470a951a2a0902b0b1462a934528aa3a5723113a0a95fa0a2c8c93a1a9b09568a4c9e0f2d28a186b32fd4517196a82917ea4622691848b0d1335c65336c235caf9bbf5a22658a052c266ed15855b35052ab6869a8935149aa4424cab95966879ae9194ab914a25a712e448972a5b0ab5fb29126a694a9a8ad4d65e60c849696d1e452adb2d2b72f9a85753594a6e4b4a547b5c294b39aa5b0f039a2c9b6bab452a0e4b5359ba7da229e97cd42966a4e9562a58ea9a7e2f295848a52a64e95697b6a972d17ea7a7f13628b6aeb294bc2a785b696135d4a4fd5362cb5722df2d25290ae52f1714d53ea3a5e27d474bd721e49fcb52f56d868b1114d0c7a9a8b351732f569820ab30e9e136bf27ec6a445f95ead89838db54f44daf3505fa9eb384fd9d87350ab5f98ecda3d1623190ee9a8bf8b87349cab41c9392384afc8894a91ae53e2cc47ae5070be18b095149b2e53ec3156c70a8d866a5c891c4d457ea4e0b0a469b494d612bfa38a528ec7c8c4fb04a098211e4aa474d18e4ab0613490b584897c454a91cd4a684d9734356c60ced2f88c85ae1aed32bc8f246bf0c14795eb29942fa50d629795f5d58e1229abf2bd2f2ce9693aa33545c2fc93a6a5e15e5cd0c5be9b3b1af2f88a8b21569331cc84a244848f84a94449ae93044d34a6a9612d311727d4ac31aec125e9aa5230e6eb3878a0a92a8956d7514bf172d32cc59c9c6994951547598af4be46585292ac9f60c265725)
)
(br 97
(chk 9 4 3 2 5 16 0x04bd2513754a9a5164255869923619fa9615e97a7e52d142558396a9b3715e5fa1e4fa6eab9a94d1572192c444a94262911234a55c8a5ab6a7ce498c3c55a8a4bd4b94d2566504c2d349cc8d114c44450f61093a46bad352ab9688a0d24315454c963390bfa0c945157292ca46589ca5c9f6286527d722529719c9f50a962e25529139a7a9697acc4fe524a54229729598ab2753f31292286c294c94d19a84e4eb3f1322e5319f93959851cc54b2d26a5c94b1727ea1ca4989732315e8793e4a54921f354dc949fc1d8efd2524d53e13a4d68f251214c5332d59869a7d0f1458c8a59294b2fe633524b2188ad412b31558b34c44bd8b3513f4e66ed188868c3e122ac2ae8f45426322a49d2233792923139255a3110af9ac951941d8e17f258bb342b98e3062e12f35938acca4c5515354467e29e9f9514c9561568541c449fa5ea7ca429e95baa8a62d3429f1756d2e112910cd1b542b12ae7e091a7daccb09139cbd67359c84666a9b8a393d3c246d6194914454683cfc4c4a65fd4325dfa65865518a6a5c4d52ecb25a98c45252cd221be0ebf1252848dcaa9a26b95119589665ad34eb2fa3893d3c9ad9d4b02d9354d4b8d72f29e43a6a949292447f25c855887f2f6a3cbd075a9567731dae2729d31425a3440ad49f86292a999684da56629b846a665e51e4a4fd2f34d6a4dd3f28d571110e558226d7253453f2962d96a39cbd320be97cc4a4a5c5ae72b37e892a4ebf112d151cd53f0d)
(chk 9 5 3 3 5 20 0x047b5c98966a8cd42adae97973212529da9a438b30a1d74b339b1e6a2674d31c1ee9b434ee422fcb3306570907512e8cab4b32ac2e4cb56b5c65845ab48f0be69a4c832acb320e59a8ecb5c9114d9214e447cc5511334ee0e54662a5a5f2910649d35ae95ba896abb4750cb5d4435e0e126b1d2d51989672917e4f91e31c9f2fc9b8391326d67592ba49d115772235c9b244428da795692b4d9284e4ad15a919f9316b95ec71314d9ae2564a25d2724ad756afc9385457e9135d2f9896657b2e6b0d055a469b095a835d98c2498a564ad1ab926249d094c52b968832b4639a665cc65208d63cc4a6906d188e152a4245793644c9525cb34789b2bd56bf10d2a66253d0f5995ecb131aea2657b1e6a4ac86cc53b04f91e5f96697c351756d6409539c24af638af5fcd48995e5866a49e564dd064afd09f21d3563a4232c0db1c8f84a2e2ccc108f459463d966c70ad638772b62ecb7ea94888a92630d0ad28487465668695ecb19643d5a22d422850f59b1e6a32c21da29a8c756c4456bf54a0d7839570d11322d5e1cd1348d56c745c3f836c3d8eb392b3421ca604eaf21c889829f0c14fa3d0611186a7da61313dc446089f35d2a89c3422e1a9584dc353e1369f4a527255f87735c3b9270f45d9622e86b2d56b5)
)
)
(br 145
(chk 9 4 3 3 6 20 0x02b451d1d2b19a4fc0492a6a50d1312751a86af0a8923454589f51ae446d5659b35fabf26a516828c892d04b0d15351278caa29aa7ec624a2d9469ecfc5064a2f5729f05ea7ce63f92e0a2d064a85584494eb2951afe8e58c2534353d64a0d1451683191595154e50cf49aa82d114d47d32c513e4688d53ae6722722b2a59ebf45654d528a1d657b251465855131dfa9c8afb1e873580b0c2329f28aad7e89f2a34151e4a51e5a26d134b4ab27e02232cd2e419a62d4cf69112528a92abc55c4cf6ad11a4b6269dc044aa5a928fd1524dc94975ca7d7e26ecd0bf2bcf69793f2507b63a372d05f95f5327e7a2ff3f92aadae4fcab4dcb1a7e9c9575917a143b8a7d39bed14a2d4456e72a3aa713029b5162d4d5d464d1a09519e851e33414f543a28d151e62286b1c5c3db442158a639a25cd4e7217b539782e68a5298b6146539151a2cf67efd059eef43849614f68a27b675468e27a5caf454b15ae13f4d98f139ca022d6632d12f6883fa629525f190854aa9c81b148ca264aa62bf488a3ac6a9232c728e57b4506254674bc6898e97a067b80b3427e8e16f4c68b630c5a28bf51d1d438b86b96c26c38b5d635e96f62a146baa4a397e53b367e27c6b93e51cfd2f81c958711)
(br 97
(br 136
(br 146
(chk 8 4 3 2 5 18 0x03356b1ec5e8bdbec7c8ba8aaf014eff175ad19079339730328ca99fa96294b5a196928a54cfca521ac19ba0e9f0c511956efe83a0e7e434869fe5e16c96aa37328d431519aa9737062a329d2e67e86cbd074f917435070a3ada96a1a0e9f5fd1c5bd4b4f8a2d0ca957898d1d7e27caf9b851531adc5d358f873334a898b03434a92f53597c045397e50ca5a8ea1c5d3f5c859c2531083af6b3212133f9b83393527acca9172ac94ebd9484fe12acdad17558a7254a394ea1b358f0f10f0a52ac9b5e93e0d58e44d3186a1487ad64c60ea929a8498aa88b1c64a9314bf26eef039f889b1d29a1854cfd479b898cfd354365ed7)
(br 102
(chk 8 3 3 2 6 15 0x04d94b0131cb34fc9fa73070f665a0e2135331e861337b9fc3c43d971714741d7ea789cc4c8198f712ae7e19659d3c48cfc80afe2e27e50e5a53b1cab87cc49f97e44ed6a1996b1906264ab0cf179c816d42d3e33530a78cb1c22e53cfd8f3187cd4808b31394c53559a1ca78789aacca7aa7315f8accb40ecd50157c6c1dda259a6a5e98e8390f2be3654e624b67f370fd3154d9fa6a8b84667f6b9c89f9573d4d5318793f26b534193132e031f22e2950a4da6a53a6e10eb326c4c92a7f0c526e1a9aa7f39489532a73726f594649acc53f8790354ca2a6252a7a25ca57ec5c296b296af6032f)
(br 134
(chk 8 2 2 3 5 17 0x028e50e2e9ba0e4e52d4d53180967234332552216a98c6d296bd3cbeaa29aa2e1ed071fe8e12d9bdac5668e20d0e4d92d2b298d1cbf0712a2fa323f84b9364f1fd6a7b1133da9cab12d9b95944d31a3a8dae17a4ecd44392e53b15452546292a3d9fd233f0c52cc9541ea222698cfc9aa631b6b8a9a9ea3cc602bf0a1a971346c4692e30507179c8ac8b59ac5e022466eaf09fa96adcd62e4d55b17eb3304b58d85e985515399fdad1b26a4d5664d9129f8c751cb66e0854df269d2365f94645d3728d472f932952d66213f4e51a5ac8547073b5a8f2d83a7c14ec5aca8a9a8c52d246d1531a38b9273592ca9acc445ed3458095b4c44ca525846357b5baccfc21d8a5ea7e4ad1cb6afa98a6b5309cdd43b89f932535d24d3dae224c12cd232f)
(br 90
(chk 6 3 4 3 5 12 0x054daf2147d2f15390a3697a2f0f034cab9faa44a9568c8e2bd6b9172f4d34653e13d10d3d5987cb453d8a295196b8714b484b161e28a69b15192953f350b92ad5227e2f310a54d54596a6301)
(chk 9 4 3 3 5 17 0x009f69b45192a7012e44f922a586395d4de168680887d3e3226ea2952a241ca8a3283d1d3f45137978ba95f4152922286a7c3c97a7d6312ed74a842c3c4893eb329c21716d78c842a554f042a5ca5a2a7c52aba4dd2ed7688a7d3489146a52ce0335068a5d1722e5eacc2aca331f0a5ccfc45d2e59a7f4521e2cc775ea7e0af65c6441a1e4fae62ea59685894a5ed3d614fc3d922b29ae1068dd1e8b193260bbd9e8a958bcf65228b192a50f087a567e68cf45acd1c2a8b398f95314b1702be034fb4a7b451459ecfe5e47c9f4bcb7aba0faa72e495baa8a43e8e2bb292e4a55165e55cfc9f93f4e6fa52a8b539888d5046b906878d32149f17d0f4b966d1097a68a2a9f1727d1f5296697c04a794b53e1ea38d153ea656cb4d155397cc66afd14f8ba7e21e25eb7174fe5e13e83a8a3d8a9a75454dcab28e7e5ad0f68c7ca7a6e43ea71b14f46d3f9cc5c2a252d4dae0a783d4d7787867212294e68d90255a7c54e1252c3d1b2113f9caa26baa68ba1f2f9e94544c1dd6b4f95f3743c4dd0f2bee2a68ab2a2b4cbc4b9124bdfa9f2bc4c8e30f5ed4c4252e54a0e17ab9535aea59072e68e53e725582b4e4a987cfc4fd37b5aa646c52ae4ab6b84c93655d3cbbd4d4d87c84a990e4bccb2bc9720d4fa5946516c3179694f0894293a36cf54d2352d087d4d37a7859c6d3f54e269114f5e94f2452e46a9b6d26e2349bcb4fe57a3e8b82fd3e5e17e364f89ea9a9953e1ea51122872f4fca5cb66e2a73751d570902968697a3e9f246dab094b2cf478c91b29b1747d2f9c9434dd2f14aa3809674bd4f96d166ac5)
)
)
)
)
(chk 9 5 3 3 5 18 0x013d5aa9b2514da289cd2c579264bd14814954acd15928cc192af413b2f13a46891a6b2ca3628c75ecd414d304b35e963274be325254151c2c69f0f9685142ce5ac5a6a6493ac672584bf23643c7f27d02b31625eb0429697af5391225ca5eb159d664a126a38a3d269ebaa5412f478ca72a4d14182952a68f3d272296b3acc9652142913353d19a13e58d2f4c97b452fec710faf90fb1ab71b688852363fafd2a2c76111bb1afe4a43e7a14327254bd52d2f80acc14e81274bda2842d0e5256d56979a83c93e7d404832724f817ec263d0c92c6d2f8095b15e92a53434be32a713513a9a902658083bc94facb0823f8ee4196343d0160946122a6aa658abd4743d96950fe4e525809221ac4910f4b8a7274fe4f99c99408cb28d560af3b8fe4fd0636c52529c8acc04ca0ce5f27287a5c97a9e324fae412f33ce50143c832c68153895234771326b244205968357840a6a5b4b89ecd53ea152bf421e7e284894f8fe27c7f5f8bea241466258922bf3141c6624495ea1a189327ca6a529ad0ca6a525a55b9a8bd2c5292d250cd6869717aa694f9483f93f639aacdfa27329286adcd49cac4589a2988c5515354c67226b5b5353951531166b5272b6a860299978ad9a29917e5a84894e8528e878d14f94e48a666a10e4992239a643f6c22d465a8a157a21e48cd5494e562b30935888791a850d14ca7e6b318d840a5c8912e5c91262ce44d52e0d646cd663010a6afc814ba444888117eada5e6a4bd7a9f518539064397c10e7397894902731dc9120d5eb30912bd2f07ea16b30f948a2d0c42d2d5b296adcbe6a97659253f4952d44a96a92ac45a90f498b5494a3a3ca429e4a94af5830d)
)
(br 139
(chk 7 4 2 2 6 11 0x0101a9912730a543c4c52a3629a26ab2262b4a393f112270152a8c1571326acd2e5fa46c9f20647aac57901669729fa4d121012e69a2e49ac04a6934b88523d1349c6695e8d8b146e4e931fa2ac938da7d6627cb351afc4952f86833a22974bc24dfa8890ea320287a5eb35c887898b327c568a34be7689c454ad3)
(chk 9 5 3 3 6 17 0x01ec87a0618d0347a6c404505734dc967e87b4c9288f4951fa688f2276153cad9f946c72bc478388e6575f9134955f34e022fcaf15f07103214ae8f6b85f91e83d4d3f87827a0651a3c9ac3c2e652a989fc94cd2e45ca5e6689a3610a4bae55383afc4dd364cd075f8732fe4ad714bb591e87a0e137138dace8e9307d0ad63a6c4b5a28f699372772524a8f9a28f24a495359dafc4b58a26a9fd1e4ac78495e24a8c9ec485259fc1c22c9b2325783ccc99a0ec726641e5a4fca950c2ff61436674792a3c14aa9969214bcdc18a4aa5d259b9cc2d489304a514a8ba3c6dae09b3192681a245f8a924b034592707294970974957ea32cd729f10143d4a8989292a46c249fc4c4aa7d5a43d0127d4e062bf53da998d1324c44e6a4590a92a3c13f539f84dea689cb6d6085ada6b538d92d2a4ada328547a2443d5a27f3344c99a263f4790a0c68f5884294d3e9711e24c8b2bc215419fa3caea510d4f4c58da7614da9c6ce608f45cfe267b6b9132a64f6b71b0af244372791681a3c64ce64894d6695f5787326a4ab35452bea6518630ad998914594690cfe267b5f93547d2542413d224dc4d66ab1255868e23c1d50f4393e26cdc51d3656d473150f2510eb9848a9cf4b99d9292d2ad9a6173074dc34d3e3dd6e422b652a7c8cb4c93a9883d851950e7f2d25256c9334ea69f95b9bcf44d88526d3e4f4a714f61a984f42e9f26da649c3456d6154642ae9293143376169cee7f2507323eda21d5325b3746d4aa78b698c13ea9b6b4eb69fcd5af2f)
)
)
)
)
)
)
)
)
(br 89
(br 130
(br 128
(br 97
(chk 8 3 2 2 5 18 0x0979068fa4ea50cd5496a50c34889354849a92a4e24f1743d359e927516329d0a925edaa0a4eb9286a2a6e9e8a2a646710e4c9749327c5ca964e668b91fd52464c518a8ca749b14a4752f629cc92a6ecd122529324a84ca7c7f4ea7a3dc9cf249d3d60433e4e54dac3c99a4ea4c2bce68c9363da9542039a653f5b2822668aa4c7d375589b9cca5a6e55c9ca93345165ea194550e4e6567a7b648a9c1c991113d933275f95f5bd2f47c47d5bafc9c47d454f64ebf5bc6c27377aca5e9380f29da19254e51b62d64a5c749ca6ca914b4e9568dc9d325642666ea9a72a1c6c9ca864ba6c3dc9e0e2367326c974e41cc9da18973f8bd27537592963d87b8d9572729697c75825bcb91113db1c336b69ca871b49d6f23)
(br 145
(chk 7 3 2 3 4 12 0x027b814e45e99e9b1539a9359c99f4b46c4dab68d864b1d5317b1b3d93567d8c446fe8daac9ca922acc526d2b2de4a0878389b8d91b55a149f8c79c9ec495112fcf6324cf97adec6cd13597a72a189793ab53d81f29d6bd84b933e9645cf92dc33d6a45d7ebd1eca78d8bfc445fc6cb755c9c4ea364d9725591b49d51538b4d349e99f4b5651b5464a132b70bd18e5593645adc9928e7e9bc96bb1d)
(chk 9 5 4 2 6 17 0x01ae2947b93b244b492906894659a265411ee4eb707ba2a4ecf10a9294265a4e4f848c5c52a2ea111d548a2cbd1d1c8cd214a949d1d3dad59e26d2713a9f19a5648123ca54de4e8eb3d7a19a12d4f6d6cf93a3a2bd1d296d74f4f6b506bc9e5ea71459398e4757b17648bd19aa2a3a54ccd23c932464ecf0cd628a08e753939369f09127eb7175f93925ea194e92992cd28f1d1173459f2713da38d12664ebf5b85395992b3496a7a51e6f1d232d701bb34b91f2a521d6a4c94f27127bf93d49eb64f8cd5fc5d571b296638bf0af63cbd5349824cc12652f5799ac92f62e196a5085659194fe4acd26cb18e63fae5561cc83936cd4f89b27265abc9291b11f25a193954a32cd04967a458faa5574aeded52574cb516331d6789d2ac972369fa723448dd048dcbca747d17a2925504a0c5c6492ea2a732fb1b344797b46c2ff168de4cbe45d1bb185fa2d3647d45398cf9794741d2f4bc756e4741feee5bc7caf11ba391b5162e26556152d1514a39328ba456ebf2ca4894a17317418912a4a58e8a2d1c5299a9c93d4e50a6d28a4f5458b95992c763608f24e371d02d51f1b8ea959611d8baacbd2956e54cd1565250ff4b838cb1ed4b4dd5ecf93cacb39254f99625b538fa0e8b9176796b2dd07494cf05b47a2ea3aa68399f27093a3d5624e47e3a9d5b88ec94b767ae48ea6e56d3)
)
)
(br 131
(br 97
(chk 8 3 2 2 7 16 0x015e4b8870a59c90ecf2fc524e69ca7e6e12664a7297273375165e242c904bc85af2f4b53751490a9339a18b90b91f9271d4bca0a7c9532409f4b90e2b279168331d37106458cebf9fc2c8e9274fa720f29326c95294732399215f90e4c52ce5494f41ec7eca67a4f54931673532bf4387857e3a9cb3c6743c24c9b326be9f9b95f54ca18af9ee1a49aa72713e64927375fc6c524b931d378e83297a8729292a8607e7319d255f8bfd853d49549579ec9ca8a9ba3a8b27e36524a2adf4359e1621e4a490ae4c72929ed16f64e6375f2b292ac73750d3723)
(chk 9 4 3 2 6 16 0x052936294d16ba4e14a92b5d11515274394953d2567cbc294c95269635d4749a4e49d4b1a62b33d52e4f2512193b459f2b14b9785cc856b152d14e54b67d0c8e95e5ac9354c526967b03da84d719a2c6b9478e92657e4e12b5f46457ed7272954325094a14cda194f516325487b4ae4eb52961a47924572294a16b89193b459f1b07d275ae1ae7f23cbf938297252648b49a763a1ae41a1c9766893a1c1fe962e47f438af498934bb5c6692693afd7a474d72e4cb20c8f1a651d067b1aea2a4e5ca6e418a3d4d1e9fa1d4a253434bc97a5b4b49c93a925aca5a2cac6984650650a04a53e8ac9426994b4f52e4b39137459394dd4b929194954b1d67847c3493a5e949ec934849712710b4f3da648688fa4ad5930b14f97a3e232a5116b98e91d2e64e0a4ae51ed32fc6390e4188eca521a7cfc292b0ce69e669932f0d320d4ba79326893992c9e16a18a54bc8fac74129c25b933992e25f3f516c6506971d0e6b19399294ecd296669724ba6c68a82658a0d353f4354b928516cf0b5c94f279594109387d3ca119e398489fc9950c74cd24a65c9ca7b249599a93afca78dadc3f46b1c54ba98cd49d7e9280dc9c9b679433168e5b88123d272e4a8a338724e5cd0452dae27e8352ca0cde4ed12966ba8e4dd275fc961614224ca59299226ec3d2c358cf273356acf10b54e4e54d9a16aa0d4c604f7476b95f4dafe3653a7c63a4e0959ea4ed714ba4916cf232628a1a4de414a852a527bcae56a20d494dd6331c4de8e46d3e0e6b734cfd95d14968b9a592f4aec6d72168da6ea2c9da229646d4b11b9cb36c62bf1b2e63b4918e4e56e4f831e967b21c9f4b5aef9066ca539a4959a5a9a52e8e9bcae4b23)
)
(br 134
(br 149
(chk 8 4 2 2 6 15 0x1432845a98a66b249aaf458890972b1928bf8da86658a7b1c9b2bc306324db5e5e93058c957e97945224a1344b528ea7a87251aea7cbccb49c2c5799a32cbf172935897b1724a8da4e46c16a712850acb66887a4acb5c93623f5351c4cafdaeab24a4c98a669474d8a9b05391a25fa8f1b2169aa732f6b847a5e6b936c169a7c20d7220d9a8e82b1b4a949d1d09f26d256682d482755c9ae8ea1636102938eab524e9522c2d48b4e92ad76589aa74a922c20d0245a555ecf18ea68226d34b92a3622e9d2fe4e4bccf29e22c821d48b29d174963a9d3149f20d721565f99650d0653d152d2c3192b24be9e53ca451eb2a7ac253d632515d9fa2ea293e58a5ea7a4f396687ca5a94db5252c463ae417e754594b92c7463a6536b7)
(br 161
(chk 7 3 2 2 5 13 0x01368f245263349b4f96e25acd49c15f2768a2e9f4e4589429b95ec943d9e43c524cac92dc15e3f995928798c9b942d161c6c9c9925784956ecd5f82de529a8b727e91aca8b391293156e8d982c961c2c2c4af1067b938b930c94abc61906cf9c8938fa4bad45658a3e831d152ac36494911f3458690d661ecb)
(br 105
(chk 7 4 3 2 4 10 0x08733c9f2ac4a97a35d9226e3a8b853c7d1755854ca293a2ec14453f4b29e3e9a2928a32accf2c57224a918e85acbd3932daf0b127488a7a5e92a463a11f39d2d0329655a172714f3a845a44b14863a87ae53ab7)
(br 133
(chk 8 3 2 3 6 16 0x0544a6ce429b1d4e59f450b52fcd1939398bd4c15e6565857b2d064bab6558d14f92d25b735fd1c5fa9a5ac8f20e72304a8a7247c966a1cca394d3c2de9fad86bb04b5a8b1b28ab7a791f4b17e5793e4e5514796d10225562d724c5fa44d11a25aa7c589224f9928f11d3ba4e998d89cb3c5f9a29f51892a52a7b5c4f8af61c9c6398f27d5d61c74135874523aa295193afd82494cf11d4795e679927712661c64d165cdca7a8e575595ac5b9063f956679474f18651abb379ccfc515964894518691122979c8b527290a8ac329e4ba972712e94a3244b35924dd3e53c931624993e648c15ad2c9495da7a733724293899a7a5daf2f)
(chk 9 5 3 3 5 18 0x04399f4f0476d6c3a79ec8f28c0abb5c963ab70b5d3cf65196e30c872e6b1b3c8f51d9727035ed735051a6b04a2a96cb6189ed7cb5cfd6f1f0b127e8f3709cb0e9e1929bc44b732d9a192cb2464e4f51f08f54d3c938e88e96ec34d94b4fcbc5b5729388f26c811c59a2fd6252c669734f5b8b9558ab0c33348f559ee722ac978ba1467249842c7c995595ec309961a2e49537a3afd220d1a7a6ec32b253d374be922ae72cd878910b724ebe939626799a31ca7c3c8f19a5bb3d573914953573ad9212469f2f18a979233d2fc57ca949d2651d561d4a12c59f378e88b96a2fd3793abc4c91229d374896f53c1bd14bf4a96ac30912249923d8a5ac7425e93d3d352d51e2a40fe9f492256e16ec32254e49e6ecd6492526cd145c68a4e4d89f371925b831982a124cc92df0268b0c256a627b27b99259b96e4da8ebf4f83dc648790eb5325270f64d53a2fd2a2fd36cf09b49cb92756a12a852649b5fb0c26eb526ed1a38d1979863441fa98d126d7e9f04fa14c62a31d93861a8e854d9324d54f13f2796861a8e852648b5faadaf1b)
)
)
)
)
(br 143
(chk 9 4 3 4 6 18 0x0c787b4fd4d171728baa6a4cbc5889acf53713b49292b926b1914ea561832a154b2967b30d925b8b987884a3e2f430a5992cb127af9ec9b5b8c129ab708ca96c12dcb67b2964b85d3f9925363a9bb2c9b61857d8b4b4f9615154d314639362dcb130d971d3244da7e5e23acb23ac10a5c75971713f3249121cb9b5add57030d731cf614ca12fd6e4f854e9aa4cbc58d373719b351327ea9aaccb42334997a6f1d1a25ba9345ad8accfd2d4bd3d0b95b8c73065f1d12d4f56e1cd0fa18ada465ed128654cd19794360b5e9613d26e3ac535c445a64d57b62dfcb755c8c4249ab45fa5c8526125cbf55613f432acb917ebfa86fd918528b1a6abf2e53e55bf460d0e2e2c54b15919b2d2a5211592a7236329a314a12641fd6a4c89eef2731f4b11f17a9aad9632e8ea9f6b065d14c74a46392ecd6894132d8b7f0a6dae823163a536864fae41965cdae128ecf417f4bd04b165c9d6e4754f0b1d4cb79e8c5a0961a4c242dcc92f4a514a53d6f41b08b0af319526a694d2c5bc842e55369a7a34c97535974597caca4ade06bb7b5ccd5f8a11324d8f6bf21c4dd0e2fea6bbb5c1fc53a927b14ed1132c5a995326caca92b9afc3c2fca12e5a26285ea7a7904968a8439afe6a4dcbf8894a9f0ca54e921ed494d6322a5499e93ec961848b0ccb13f2b2429eaa6a49639ab5c4d53d525ae62b265e33419e329387352d274c89549d6ad71aeb90285fa8cb5cc52a50e127b798a875387b5f8b93b8fe159428e62558a87b58a92447f1aea7bb829335bca835326d27315194fb0d561a2b19112861e525935f18a192c3b1dad2b1f24f99295a929ecbd6f1b)
(br 149
(br 107
(chk 8 4 2 3 6 15 0x02954926d351639ad4d432d23f4fa4a6861f563a9d2c938bd2429560972658af4e41f8bf4b4dca4c3c3293a65a5c2161e8ea733d1a258ae65e9315e0fd7e50e1e43c9717d962d6974e54f979532a70f49cf70b068a329292abd2c48791d58e5e9f97e993dc8c9ea327e96224a58cfc993f49ea3258d4d3a5c8632e53d133399b852c5bc78d15fd1c5b4b58c9369acbe369f21e275275f93e2a693afcb927d3f7e89927c5de1e93a32a79275fd4e362e47765aaca193550e92324ab9c8751ec16cfe3d88145a7447516a50b51ecfe45a5445a1249e4a930933baad96cf)
(chk 9 4 3 3 5 18 0x02ef0b162558ab2949385a2e0a6b9424ab173212928e906a15bd3c292b125269942b74f612524a7294932d4a166869ca5378ecbc5ba8e8bc9ca4a528590b4dd3584858c252193850adca949e3acf03da852167abc7e9820914795641add8e45c2449bb0b3cab212b10932864798ec92c4ab8b9432ae46fd04e914811561c495229ce124d95ec10fa20492a75418487d1c59a4752720c48a82cda2858e4a28291669f652b72d6a394727c679565ad4d9a3255f1b5f84963a5299a58aad0b16240adc494a55b9178597c5391e204594756e425932f0a596f4f49d3a1429d8e85cad436c2450c754acf1128589d2849522c7b25f1d67abd9719024dfabf5e891a5e5ed152931d6e097ade4ad32ba9eb2d4a0936592e24c9742ac48daf420d8e212bf17e4bcfd4b43d4f4be524b4a4c8c832d3192968a8dadd9a16365a4d23102859621974920c9766adc11e20dd43e8ba835b926a51255baf572122bd5784091f4524b3754d1b15da2892dfe6f0910297a4ad32e53e494488e68d9372c649a6f2546d7a58afc29a3ed3d26cb212588a5858479a6c5a0d72307411071914b21a2a36b7938ba90b41a949f26c106a50a536a5a8f9284d50a45a9597092a436885a956e13d41926a56582969b198dc9c528f654abd9ed1)
)
(br 140
(chk 9 4 4 2 5 18 0x01ae478f68e93f2f2accf45c93adc4e98e518b9484c75b9822e53716ea1a4e2dc7ba2d1cad95e9bd8da209fa18f709286cd30cb749c17aa32deb71d5f92f4dd1128d432874b6b85bafcd727d5723051da2850c54e972c12ae7e679470915cb156e116cf2dd464f86099ca309b2ae7e93add7e18a67c754727d39478bf1aecf52c9ba194728c9f50c8f9bc0c092af58a638c1214a324ab75fc24cda399251e8a28cc19c8bd13592a744fcdcb96b863cdc186913058b392462fe8e9bc963b0b2165b83a93ab908358a86cd478b79784e865a1ae59e578a1c5d0b1fa52adcc314e8f14f3f5863db3c49d0b61abc85cbe7225e67895a6a7a7ec24c30698b8f697a1285abd920a6c85494f6872f05f67c0c4dd9e57852dbd4324ccd97c2dae45c4951e678cf535475164f0305292e47d3e72a3c2d37252a9cbe3acb02ad9a57b2c6798a91a38ab316721534f69ec33359215f14248b35a3634f8a7ac6a9b34ad8c94869e27b633266ec35f864afc8f17e9f51c56d7e5a94e515a353938a7ada53ea64de6a29e5ada523326932f1fa3d93650946cf14b53cf60cb16d854b1469b4d47b6787b2d4a764abc4de8e61a5e0db0352535b686d93893dcea69f0ce4faac5ac51d8e6ea1aa62529ea6ecf30c42aae9e93afdaf1b)
(br 101
(chk 8 4 3 2 5 15 0x11b4855d047c2ec28d85769e67c5d215c95f27216cd1412865be830b5b88da165d558296b9afd0c67cdc8d91b53a6e559372acfe5c96f4f61867a9b3753c5b85bdbcaf97d0d4b8484e91241adc44b0c1e841ac5722051293172ab2859b0f12645d414856e6795653c67c5cab159a1c3c55c6c67cdd8629e47adcab121a78a75895650a94c333e4e29487a2e51d3785a0d5e1133508f55c5cb1d259b390a4d7d2f49d37a18cf4de061aba7a1f430cf41c9d47132578c340e9f3714f87a5e9385861cd54726f0b8d90b0eecf55b5c4e5415455f8194151e1625253ca3508a4d3d57411493e69f4705299e2ea3cf636156539a7390abb9d055b16b1ee9e0858bd3d5f9ea8303938a5a9aa7a7aa8c0e5e3e66f1d)
(chk 9 4 4 4 5 18 0x097a868bc0d3718e5ca5e9bc8c91a7c53c23ca59ba96a7a92a1c245665ab92b25ba52cd8592f159336cf29292b92b34391c3c26e39850a958e2f572a5c2c5b99e4dd7a294b996c8e1242d9b4716f50432d0d374f4b910a949734f05ed6cb69b9729f2be2dca5a7a6f0f6183d8c326d0a47c3c215869f2dd9b1b057b0c6b142cf26a2fe82afa6e5ea7a9f8d8bf46d432e68f270a59c66a4da8693a6e26c5cd0d4f0ee3f4a1b08a7d0ccf0ae87e9f2f94850d24c15c887d9d8f4b126578e607d3e04faf6ba819e4965ca4e67cdc9389913252b44329fa4cd3e864a4cf3da0ca3a861264f840b468eb5dfccf9b95d9498ebf8591d28e978bd1294ca950f0b07b85a5e9f698af2fc5797e9ea64ad9724d90b9493958e6e534d39fdfc84982474689835b639722bab1c266f2f19e5452d19f39ada8c9ba969489b4a4b952eb3439182fc9f4e92a5094a5052724f4b525fb0b07c9592fe6a69dfd33235594b13ebf13e43cdd232a24fa824a89d1fa4ea4ec32a251b3d422d73748d4317a67a53475f93749d47163a3a4ebf55cd491b0eb78b1c8caca3a85afc9aaa2aba38cf10e9cc2ca8d1e9f4914f679592fca1a069cd3e160bd31cdc68afcaba3c8636d7)
)
)
)
)
)
)
)
(br 145
(br 142
(br 141
(chk 6 3 2 2 5 12 0x0098a92c32d6f2f913615b4dc9b52b0c852929b94eb5bc90316f49a0c041534133cc31272649ba0af602d727aa0abe515314e4ab7c931a4a6b25)
(br 85
(chk 8 3 3 2 7 12 0x03f4429825bc247ea23250a17eb0c26264bf44ec457e186bf4f93729c4cafd3932484a4a2de7f1113e4b85f6cea4d5e96c38fb14ab83d957619fcc725d8a3f4a4a335715a24b5f152cd19a54a45fa4f5192a4c588a2d7e1524cd2c24acd2a4855f9728b29d6f1318a334a547cc37e82fe96f94fe4a27e2164f110cd295924d58615a9167bf45361233e7ea0c96fe28267a268b2948fc246695a52895a6d9e5e9f32529d6f011f22145fe7a98ad4ab8f6a51f254c962227b111f2528f94cc955ad7)
(chk 9 4 3 2 5 20 0x02b6c31255f8a6d6d4b26cc13f5870116e12e80a6d870715b3050761c4c9fa130b4649fa12cf13d1a69ca75ae5f8628f2c94f8bf5b8810b735c043163e2dc5293a7b809094d4bd8c9cd86222a74d42af8f61535a0c04b715d7c94f31059e22bda0cf4102b531507ab90997a7349a58a72fc2dd1915e8161a970717e26abf1fd87012227ea028395f3f45bd2d7f13458a69fac99586997e9fc65315261667d4c92a9229c1f29b61cf4bd8f9a5a16216bf9592b67c94606f6a58b52b61285d260e13abd25ca72b6c3064cacc34d6b6a4a4abf206a4c1ca4a6a9594983b3e320bd3e57e7b2224c92e1254cc44fd5f8c595e8b83b0c56d5726d4b5f89fc949b576be2fe3eb7222cf89d140a6bf314a68e67ccac34cbf2d5f29b17e55d116bc2d074f84d60232bf46b93580c248493ab527f256789d0fc4ba4e85a32bd33c98a023150b928c522c9b97a6415e8bbd93e39a170710b4949b5ab0587371074645694a80be429c4593244c054a0ca99464a51330956b24f6292b3a572544c8324a3a94a4dc056e13685c1c22c895289b50c042034b22c3ea0e9b19619254ac4ad5b491355685196e4dc254a4282855a994aca592c059e10b20e1eb762b1c116d326d6e21eb727e1641c1d56ea51199fbf43f93e1fa8ca152ebd618c30851c60e88c245ba1e29501698a550a27250838ca624fe4afd67835a164b936c113645c1c22d4a0fe8527e0ecf28d6ab9)
)
)
(br 126
(chk 9 4 3 3 6 17 0x010eb109ccd5a76195e992f42fca2c6ec69cbe4ada8a13ec366c5c426b62370f5fb3c8b830e734b0ad5b98711a2a6a344a2a7a650b71865baae971711127b0f27e62212ad928ad93ac39cbe58b1f09b17ecf888bf589317c8f95297a19e5ba74ab24abd156f9bf8222c39ea4b3f1113e6971f2bccf9c82dd8a9aa82d112a5590e6396f311565296f3d0b74d956cf87c4c43d539ea6e4dd434d8c72fc8fadcbd21c4ea7e9605f90f4198a54a74dc52ec7258d84c53ec31429698ad10a5a8672b3c961667c1c4bc9f6989fce42874b9fa3e83619565f82dc7c5297a69a7cbf2c75b2ae2e2949fa7a84a629f0b1254a52de966997a55ce59f190939d6ca62849e3655a6ebf5e94a0acafc8725d7b5312e63a54a5618a14d4a9afc6196e8b17a566829a862a7a9294a9ab0e874b0c3338c3ad9415baac2829eb0eb293c6e2e27f4d0c34592d4c5353cc3c22e998dafc1ce6ebd109a993ed322254d4a92869d4c9f9a986ab67c0408945aae7a45c8b08b55c4c42b0c214bda2c26322b655b0d091569b88329d37a293784c64698bf25d562ae6f13628c3334117194b41ad04895295b44cc39a8a0c4c7b42b1c33421d3584a2eb73715b4dcc521e126697f6187b2254aab15949e2f1b8094130c62be53d83b24404b984a265044ea7d292ad7e5045ba62d109fd056e5ec4c45aae1626f0941d1320e17a5b933092bd3a4965245d578989f9b81173148a4a4dc4d56bf7c8bf29c14b01316822965a9b8bf4bcaf2966a94c2415e48afe3253a7b45033516ab5f95e2dcaf63c4d932b)
(br 154
(chk 7 3 3 1 5 14 0x055c4cc30a5ab2d7858ab142ad2874b89c952d16acd13e4c4c527d2b649622fd7a2268bb44c56094319a988bd33da32b1375e9926199f19978d731427dae5597727d7eb12524c929569562b57e51af450d5af92262d4949a26712239afd5a56d46cf0a134562cd92c2452a4a96897b15920e73745d7a45d2f26cc12f5862f4619255aa0497b1d9e2f4bfce443d3935d3f426ff2555c051b)
(br 146
(chk 9 4 3 3 6 17 0x0a529a2ac9917f4d56ac455a865c8d7345492e4aba6af45154b5f8c357a1f292325b8d14ad4d2ad3f5681435968956ad28d4a2953f2d5322a22852b85ab456ad441d5ad3948a35442253b191cc5897239b4c51932b55eb3c2ba9f45da65fa0634e7e2cab0d2cb0a125f88cd6d2fa2a5234cbf63d742b71345c5c52d7e89cfe8e212d31a28c96a59e0f4b0c333da35bb18aeb448398b7d0aed1d3f4f5a3290aec2441b35a262b1e1e2b4c32822b4cd15a42d761296b444f8a0d5e1703163bd98f3f6b822e9fafe274743c5aa33632ae2ae84dee7ed755c44b197e574ab34cbf9884de9a55b34b508b2d5325bc5d86424c09369f861aac569024da851952b3455cd388a56b56789b9178dd6445e32276b24dad4d31aeab4257b0110e518c5558c5698b55f907404732ac404f255b141fca5d6602b561883d14a95785aa752d10327c4a8e6915faf4ad2ae122ba30d6a9e95a52cad0ea9d5ed1c50ce4ab14b5fcae2627aa527c85afcab2a457e6e9484e8e7294dd7e55af5aef9)
(chk 9 5 2 3 5 15 0x08998783a3697cc41564d8f6bf17f0b9889f97a8b4e4ad6884a8af68b0ccf17a8ba269b8912553764afe3214b26d8ac32b4bf3263e2725694a4fb4456ad49b29e0f11041d02bd5aaba2dcad8b8506928b94f1b2acb7648b2a065eafca70bf38a0628f139fb0c54a7e1567f0e3195e89faf536b51513f96e4be07412022b4baadd5f296268dc5c30eca5296ad1888a19ec5fadcad4bc25c8727d37077c887992a1a725595b13087c1cad4e53a55cc52f1455f8ab264b7262d3529179f84b906c32f51f688a5a0c59696ad9a7392b4c92b65baae271162cf42f4a68639ecbd4ad92ada1a5e49cc9315498389527e6b9726884cb5cc914538956ad5e855b5cc92e54b26d6a2b4c931d8b1328e51e162d696314b0ab2a990c1e222b494b2a84c1c5295ad1061a129583a3ebd14b5091b989a256ad5f214ac316f410a564b142a6362adf2678c334e22b50c55b94a34586638c7648bd2d59e16eada971155c4c648aed4cb9888a1c45072b696192bd1f25297ac333c3e4f2bf346360f65e8c71b2dd57270b95e85bb1cab64c26032d)
)
)
)
)
(br 133
(br 135
(chk 9 4 3 2 6 18 0x11b1061329525ea7cd5864dd5b558cf136a78fec320d4afd1fa2d4cfa1cb4969410a9a557b0953dfa5a8a7ca6625c8a9a12a519a17ab127ccf296133516e13f4953d319abf5a32b3140cb345674eb0ccd2e4345865fac465972a5ac8d72c44a6725de6aa090ec3196b722e4ae52a497ab9a783a8f6ae9a6d14a42b25bd253258d04a50cf6b996096c314b4e97eacb3e86a7cd6621a218e611cc8733d5a1159a4dc31d5a66a5a4e91ed152d6421d5a2ad9a2ad8626f835242b66f4b67cd44856768956005f02af5466ed19aaf42d5324995a3c896ab467ad4ab23d974d2baab850ab4b516abd9b86bcde9e32e9a19a56b46972984854c845b94d669a65fb1cab4a45e93e6785b5af57545319acdc90aba94d3c6699e2f4c73c8bd3357e4c56aacd2e232529a3259617b4d568953144a962a68872557a1c59ead2aea1a9e67b2e6a11e399576f0a5cdf062d3375e9475599ea7cd42b5625e96e2dccb4794f23caf52d364a262d14fd5317a30cd119664b16622db5723caeb2e9f351352dcaba7c96231929e9aace4d66ea38c353d11109a59359ba9f256b94d14d23e6ecb2dc51d4f9ac9452d4f9a8ae9c44e683372e54fa98b51572dd86c59fc46331d)
(br 140
(chk 9 4 4 3 6 18 0x023cab62b249795abd0ad2dd7b4d065a5ec9628979a2ad3057b351625b99633ccb2ae6acd2c25c9562e6566b8ab20420d495686bb4cab0ee51afd7a2d54b47a68d719a51cd75e9873729ac717ea791eab15a95a96cf9ac946081dcb95ecac4dd7a23d9e55cd42ad7e9317a812dca5928b724caf14248b3d971d1a24a8a55e98a4fd532a7135a8a3992bf32c534cb61b14a394754d619f8c7d1d5e678ab33e7313147aea734f16d44e8e9ba5eab939a7b5e6a4b430f16cd0bd9a99b8d2ba9f82557ab511b5fb0e6a30e5b47061b166aaece68a2bd5d1375ed3c5349aaf6a663a6e55afccf05ccfe9a35d2d5e827d7f3f9b94f679f49a855d0aab628854fc9f2dd4a2142750abf2aeab5eb0c2ad8625b130fb375e89acdd9eb58e896cdd1353cab15189a9f475149a860afccf9bc764b1119e4f9565a93153c2c5a2a799e33d564f96b1112b53d625bca424495d157e38af4a28cf4a69e2de2e5ab259a0b18bcc4255634f12ba7af41074528672cf22ea3aac9f2d57233cc92e49599e45c9123d93455790732cb7071279425597e9126a20ed1a396e8327e5b491254b598a7c4fd4f8b8eac927ea7ca58615a88ac425e855e993650429836d6898665cd433e2209f3e9c57a4089727d92b56b8bf2bccf3153707d9f85ed454bb29512fc9ba72cfa2867c466a62d3c5c95e515294c69a9c9971701c66f113057a32ca323d9eb513f4f84bcfd8217e4fcfe0e123394a56e65b0e3b0d)
(br 134
(br 100
(chk 8 4 2 2 5 14 0x0096ab59b3119b450bf35d5a4794695474c509733d9a33d5e26f35255ae17a67d14888975ea6267a4294a54fb4f14b263356b94b0faa2a975d4855e2fc4585fd2d5e48cd57a53ca58a93a9064bcbe4c5164fb5d2a2268ea5ccb4c58a9912da28939969524e4f8bf4e696c54885fb14a117f4b578bf4b452d2956cd5312559b17131388b7a2a6a12e991314bd37484485315fdc5328b224810ea4592e19735418e64fa458a31c29a5c8904932e523a9fc60a7cbf26ea7c1d2ac3071a499a14652d332f12dbba970746c8f9894f28e9fa86a5a9f690cdb5a96a798745296a1a9f5d888ae929be9249792b4be8a9abe5822bcc30b642b5)
(br 105
(chk 8 3 2 2 6 14 0x012e5b95a9591e5faf425a5f5b90eb12ac2550e29e9d5b87f23c9155856e5b3f4dc3aa6f4f5e8419f59e26e5723c45ac51125a08358d66727d568bd2c496adc5e9f6571309d5b84b56e9d255624b525043b496e96cad7a88ae44883e94f5ccad8bd2d6e2227929e92a229ada5375e8215114eae59e08f92a2e91558b92f56b1d0ad8b795c943c942d14444ae4a50c75229f14f4e92a438bf53c4d6d688a4ea792f2f5e9274bd2d0bf2b66e9582b4a3355647d97a5a2b623252d53e2d556d7)
(br 90
(chk 8 3 2 2 5 14 0x0136bf24e565134c55d13566dc55a07f352a245c449aa4f296b84a502854d65610a9aa9b112855d8eb3c44e8e30453d5932c454d4bdae5ad4f4be52445075754d32cc146e3ac317e44e8ea492b183274f9354a5494bdae07e0e23f9a937113063abd1366581032bbb90c49d5e2b59b356784c927b5d1d864bc9ad1c9aa22cf6b89f26a49e22d75ecb412b314d893d1d4f475135e846d115fa7ea7dad434bd8623660daca3cbc4092546d374b6a29789994af5af4b)
(chk 9 5 3 3 5 16 0x04d48bc9c4ccc493a7c22f252631ba785edbd774462683c74b7a9e93b5c4d46d644a12f64a0b74d9872549ee683d1c52d5d9399a4d82989f8db5c4955f4514394c4d2729e49e4a53e9294c757a26a5750ad724a9a932ad26b2b24aaec759e13e910a68db5d4513e4aa6d62515475744e92a628fa41d2f690ca856197d23cad1fa47d740b9acd5d7f4f91e0e69d2548b53c8f09bbeab59e24442b5c9b5fc944f91e89a3a5685d2fc46cf29f25dae3e49f48a64608ad983818d996c355897a1cc7474bf1323a866ac451a049913a759c94528a9399b35568994d63acf05799a93cd51d67a7ca799e33e4a4c996ab0854e84aa0e428e50617e954f86099642be51d48b0d43370fe638c73a9064dc9a92a66a0c44ccd1ecbaad679354bc4195e48d1d8614589936ad4a56e20cc34f852e4e58a449b0f6cd12522e4ca4626579174d59a22e91336e2ad083245865786195e99574cdb897a4964e8bd1c2be4e66953544cd585215e848c9d629aabb2b0a9d95259b84cbe4b2af529a58b112b7124a88a4ebda381fdacb19ab5d7e4a4b118a0bd9ab5ed69912a4d532132bf16f13286fdb889fcd49a92ad7948d744c915eb0c256bf7e99697c5d2e4c4cf15b88d94c513932d9a244b755ccb899731715749c4797f371af4bac858afc8fa3c944c9968da96a3b0d572d)
)
)
)
(br 142
(chk 8 4 2 2 5 15 0x026b4913550692fd236a78c37ecc44d59e6496e558852dc5fb0c5fa7eab50825a915fadca5141a2b24a2b0c6194a47936ab6284b5375e943495c8b12969ba645bd04a0a96c39885e986558ab4b4bfbcb142b7419f941a984cd06960fa6196b3faecc623130a798749446ca53ccf30e8a28331132c92854a26ccb2824457a61afc45b4cc9629315ac1ca4ab69394942531a789a9a6fd29298a6a8885897b6f515115f96b131315fc1e962c4bd27ca4a6a9392b44d6e5897abf2deabaac35e0711a08cb0c32f4cf84a22a094f33d97350cb84cae6f25)
(br 146
(chk 9 4 2 2 6 16 0x013ea5117a089f95afcab047975a24ad47489412452b898912956112f4ccdd296b8bbc9c93d1c14d32d75f956bd0c72adae5792727c6b95e48b3c6baac116996b95ebf9b843b1ca349c2dda2cf13731dae57afcab96ab44f8cb30c9fa28bf8d94d9b868a4f415249f4dd7a19eaf9594b56ad4a0a96978cb196b127e6e4e413547d3e729594f67c4c20e9ea48b795ae405d4ca753ea789a9cd29294b95eb5da609926b1b236a0ca58625420e9da5be452d33294b59e13a93a457ad70cd5e9622756e94cad7e18a93a6f3909ba4f3524d7ed708dcdd579a902a0a7c4fcad56fd26a4d54595850b3cbd132409621a3352057a2052926440b3d4214335698cf132bd5a89f53cbf55b5c14ab499a5e8bf67d466a17e5584cda4d15e99f51948b1068d755acf0ad58b36b32b1722f43cafca1ae89a85f9e6babd68957479b8a52f51326e2ad26d74ac2c4bd568bd6895747968a1a7456ca4ab16a97956810adbe96b350b95a97e89a862f4cf2d65e55e6c536ce1455ea5ad32845857abf7c9670b518abd68cde6a55d1e97090d341cbf5466e55826506c308784a4e899272e65e425274fb4c266829694b5166e63afc5fa9e65a5a4faae8e4b468936a8a5a56cdc26a67d452d27e6e63afc4a57a2d4ad4a65e2f53ed314163eb63c9376789ab36adcdc3dd1d7ea7aadaf11)
(chk 9 4 3 4 5 16 0x0444c92951b25249e228d83dc44cb46e5acd09d12a25587290a0cd5871b5f911969a612732e6e8dcd4932a7111279ad05562ad4afd05057e67c466294865b0c57b240ad5fcc4c5346224dcab65b341aea595ad117993a96c588af431623399a82fcab62c44324bda183eaf4cb29698b14b534622ad17a648cd65868cdd5788b5c9fabaa99a3399689ca8b3718aa4d0445c6bae6c244579628156bf64db68232541a49a32d22e28655aa72d1175fd2d4f1af37506922c2b1162d32fda3351ae5665a4fc23e97356982febaab2ba9cac435e1268b3e6ea0cc5fb13065b34a4a8697c266a34537514a1c265a4b41ed2a2b5925b956324af65d246494a2ae72244408f62a6971f9574196b14b2ae4132b72c4a5a0a6b3118594a6a5593e9684ba544b55ac927caba497298b5c11e54cb4b75f85e933132c49f698b149e6ed17ecac4be22948a3a5c64a633f0a55e97e41b445ca6ea2ad449cc94a9452b56a19a52c9d59688d11864794ab598be65a25e62b0cb11f24c9499493152a6ea117a5894a67a62a793f95897b5e52d32928995e255ae2566bd06625065235d86bf09cd9692264c362b25fb07)
)
)
)
)
)
(br 139
(br 141
(chk 9 3 3 2 7 15 0x014a5799ef905096f4f8799e07f619430f688ad2d48eaadf3250912dc9f2b5f2122c39a82dd3567b3458ae49f091ad9fac35597a28455b14950a166a3acf2f44953d25542c319a5e94361cd61e172578af87b3c1d4c64fb0d6a11eaf2f42bcb749d22122af43b1424e95a3acb57ad4950c29a92a53e22989352dc4ac3d9ecd03f996912648b2258a14e9f22c7f53d2a5ab0d930d13d1f32510a11d52295532f64f1d6792f49d436182a532c3a087ea8a5b47456e5ea28c549e56a185159f2730e7b4b11d336622f55b5f64827c8fa0d6c065c75535ac9d9e4fcad5624aa48ab324a12d6b2cd0b530cc92661a92cc61f0126a19a7e95f45315f230c2458666ab6bd2c42f4c50ad476195ef992892adcc52a5352142f8ab24cb1296ad2f64a2ad2b27127296952b5f221efd5e89564848a634923b255bb344aa3a64abc9e9892de5a989354c43bc9c5453187abe8524ab7a1b0e1a24b4131451e569e8b7a0c9c58e829283250ab79889585e49d2d4193b3493992af0999ea8298b0e02bf)
(br 129
(chk 8 3 2 2 5 15 0x05ba3a97b4c848ad2de2680afc53e6a9ea4a8ea3e15f4c93f251264fab42664a56a2d35ab8c916c19a84c666a9ea4abf0b592a6a45a32cfa18c716a2b4b18cb3c5fa7c80a2d1e18f0153d1d0d13169b1f9783151e3fc4c8c9119296d6f4b1118c8ad26626226d35048ec643e58f1f27cce1138cc043e55a2831166afd1e2829fa3f0123a49ccd92afcc55baac11eab7c84f6971f4bd8623e97a531d64880c644053d5496e5cd098cc759ecb)
(br 149
(chk 9 4 3 2 5 17 0x023e2728fb34fda0aacaf0934791647d3e3355644ccd10d2b5232523a86a4ac55b945122ab50c92ade82bf0a7a156e5593e1429d2544892b698698a5a87f27d4ad31592de1a6290d29abf6695e52c3c7e99619669a8b0d4a96a3454a21a5794b2792cb41ccaa23c9f5788eadc972be2627ccb4bc8f2bd139a832e5f09048d2d1912744d2239a268afd428aca5e4e4ad9a91f0d03e49f505faa1a268a9aafd9a32c30440d2caa93c25133352a2124989957b2c9f5a887bf4ab09aa4f1d3f51e0dd5ecb5283aa264fa3c7e8b7868fd4363a11e3f93eb793a26910754797eaf294ab62b240f94b525505a286d3d0f4bd6e25b7f4bd27156404957ea5f0913aa54f85166a28b1d49d222559afd12d9399b2520243438ca5fa3f48549d194a55a52c808e2cd1f41c59a3e92d1e930fd66a12ab12e3990d9288c96d0a3e4d2c3501939634347ea1b452964a6824353f25668a2a874984a26b75faf443d192be1a7c94a4350fa1a3a08f8e91d52a6a09193a3d432bdf34b0334a958d44f986cb50f1478ea6b199289a9454d56b011355697292c3c2034b56c64d39783e9d50f080c7522ad06b8989396c8b48972bd14ba28bf92a1ecd14d43e02a55b8b522649d355a8a517345426331d4b457952559729a89522c419164aabe330d43d96cf)
(chk 9 5 4 4 6 20 0x026b4180b0ccf21a4b9114345354a5166b0129f47619014a42ae4aa0e7256c3494bf59f19098a12979f33d4795328a53ccf93c648498630ebe5148fa5c7dfa54d2f29616a4a92f1f4be8ac325e07780cbd3da5c253125e1469667c9e1ac9186529fa588f963a6a33c932625b845b1359579260fd48cf5191599ab452e13d9aa4a4aa84aca5c9353b0e1b0f075a5a3a6790114aaf33e320428856298d1e86b2c939412f66a8e863cd4d631d163e42254afd254ad65896b1ccb22d1d0ad639973523e479169586865917455b91f122af54c2f95e47d970d11910a893190e8f62d2c1825ba591f0f9a2b14954a415a8716d5e498ee45c35975f648af464ad19267a3c5b92652d1f2bc7f619191fa8ed2d9e6b0fe2bc7f2dd868b418968872bc8b24c8f86a3ac923e224266968724c40a2c83578fec3106222cd4b424d9725a591e52e3acf5a8464af87f8b2dd2c7e99cb707e92b4140a1a4350118a9487786b2486a22255932d0817ec740b7534a49d4755f196192647d6e47b2d2e20256a1c1ad96971dc032bf58648b2d2e5b10a56d2d339254b56e569fc8e891295fa8696e3f4244b74b7ca3c32cb6488246023f95a8f2de9608f88b35254744893a2c52afd2de32cf558474cfa39fa9321a9a9012459a5696a6291d334bd244b17e85ebe4b11631d92a3c11f4531c2b48f9aa4f0d4a5934305e9c47f888974d5fa192853f586929464782455b4b1fd6e8b24a618bd2b4184b68526a52d1921480d0535316228ea4acd4787f5baad7f1311612d8cc2527b387f21a2fc9623abf45adccf0feaba79272e5252dccf9783e69e5f658b72ac659574f8f85f2fc1f99e2949d2b43fe2d6e2dd174b0a519cfe8faac7c96e8fb2e26d3)
)
)
)
(br 151
(chk 9 5 3 3 5 20 0x043d2125221a80a44d7968d74a56a87b0c424c362945252a2c9e1a90b2412d56c25424056a0c58fc25926b90d87be48ca1e12188ad4f99292d464aeb250f86b3c0a3cb5314dd4567a9627cd761c344659e619316bcd453c93a5433cb7a7d14c524e96a8aa5ad4c38690d4f519334d730e6ac91199ac3c28ac986c86223f426ec350829e9eb70c7b5cd4c33159232c93b3c6baf49b087cf49b27cc6c35ac345acc3968c930d6b9ba97018e94519e53ad71d098a4ed12554f508a2d3cc56483f952a794f93b3c9b5ac351f7cc6c2158e6ba6a12986d3d09406962024296a931fb298c93e4a56e3f5195e98a212474a95299a9325cb716e628b16694b0f2bc4d5625289ac35924f90d2830f9ba4ad77c85b202c91254d56b4f20e4049aa963a41d01668ad264f94a61a26a94c24a943454a6b015a90d41d0164cdc24d962e53754e0286a53190ad9294a5a892aa51924ab78689ac245361ab57cc3d9f2b050e23254d42e59683c750967888a9ecb47d8630e8211f4ae3a5ec0494c1c6698630c9a97a5bc76970d0f621a8fdcd4f41d1161b159221ac91f2cb0c564b0c3ca7cbd9bc0c26d1e11d92a94bd7c8c747d924945ec350e2b4117255260e98c7488c351f5b93e4351f2a250c1d312dc8fa7c0be4f8fe478e693c955a7e91d2b61a4744d53f3708b4250e93a3b0721aa9c7d7a2c25eb150d21b0747d9311041c91a3c950d326129388697b4f063db64aa4997070bd83a1ab78e8b12f50941c2f4a592a1dae222adc34d721a6b853c79ed3ef9a585b09b2b23ed361af928a8c84957a94c2483c7453e962f6130d7cade5622c8e8929731d5ee0629e849724d96b1da491da9d2c3e5372b02dc8f8eae49f1029b95c359ed3)
(br 142
(br 149
(chk 8 4 2 2 6 13 0x04dd4b28a35d3e0bf92e3e9624b3769d1c1229d2954b69adc8491b8086b9a70732e8e53d095bcb45a86690abf8d94f65a0e29e29e80a95968f12245afc535574b4d7506ef1f19a80a134755880d4d4d0995f9aefd0c5a9c1c2657f1b4f8ad296a0a32651133e8fd4c9454a6128512284886a64ab65b156ec914f898bbc6c4b4cba6d753780855eba8dcde1a52d378486495337544d3294abaa6a39365149d14a5aae6962d5459b880d14cd49e5b09839454a55128b0120228f018da8a94a6ab515983a1280a7ea2884abb6da3cdc41d0122e96d3928a7a2c808ad84a9e22e9acb17e24d965b94a2dcb514747cdc34d14c780c9632cf)
(br 141
(chk 9 4 3 3 5 17 0x14909c96aada4be44e5352dd5a2be2fea656cd5fa4b457d119aa72c3121abaad8a222c55cc4c16b13af9134452da983e57f6f57cd7a5830ebf0f324c52d4fd35caba795f1f4c54468331153a0840d12bd04858b575fa9eab26aa9d2e273d14f5599e13940d7c9f51d8650893d7c56cd4244991228927d86c56494714bafcc54529654c89d2d5f61cd4afc9d7e32430d3da5c9c2db6ba597987cd4498c3a58c364cc56b0d0a92fd2709b5589b5fb0c6694954a4eb59682acc3a4cb6969e8c930c336b6bd4f52740c6184db0d8b49a0c042be7f2bc9ea7d8626af96789ab0d27049b0c7cb3e621fa60c4e6b5f2b7475f8a7d7c4d7024e68ecf19e17ecf9abf61e2be994a50f2f4ab15735406832521a80a2615266a4a8b26d7e4f89b35d2515f6497a9310d404c564a4aaba3815d265284c95d536d2f62f4ab3253990901a48ab3261ac510d085acdfd3f2702d4c6649430d4fcd42f4b52945296aa9b68912f49910d4295b4cafcab6290d4966b472620814da7cc58386d1475f70a9f2844f95eb512742afc6296ac9868991332731c9b80d7d86244436ca5adb5351357cc950114a4056a24e7944ca53f69e51c5f96a50c353592d7d9f37)
(br 129
(chk 8 4 3 2 5 14 0x0889fd4f47c64b1c8993293afccb13d506be24b3d272b5b263e14b5fa73119f8bf1eccb93adc5a8b74457e15341464bf19286d7e9e16b4b0b54d6324db05070b5324fe15fa6d2d2ecb11924a4dafe96b78f94107b8c9731104d4b51fc3632c141c8c97218a45d2c7b2861ab7226b996b83a4b5f9f85ad2e2d4fecb057d97413faac9f2fe4ec312931d924c4c94656e5a88c8be3d8b7a5cfc6593f649fd8625c436225b9967f23d5635d274fd1c4659644465cd4b94a4aea9f77a58aed2e8e1865a8b7b9e2c405474796e9cd2e7e21acb13d4a4a396b7323d971934e4ecf)
(br 137
(chk 9 4 3 4 5 18 0x03165b58ba5a6ebf0bd5f96a87be41f42a6228bb596ac908f64b2c8f93f08b2d4fe4bd7da635c915f89ace454a9e295325396b1115a5292242b2cc50a517e47a2cc5a094efd6493722c87ddcb514e5aa9e34e4a4454f4941ee96995fd7df2ab0ab0bd314f70d5fa1ea0819e8eab156c7a8f372af4b01e68eab5fc6433a9619d522fc9f88b9ba151f14f4b6285fd75369928e17ebda981fe96b54ea1a0a943519b5d3d1f4fc52d453cd1d567b8885a90d4057b350ab2d4fe4ba6d1960825e7f1921e4b87f25d034f053c7f5345afc4ba6c1d4a5a62c514538c943d8ce45a857e52d362fc9717e4baa73f8caac528bda7842d5e3229f5787936b97e8c54352915f9ea9e8f92eb5097c2cb42a535578ff372be4a547a79130f09e9127f25d37af862e1415ed6afaaf3d8f857a7887a9e7fa3aac9aaa7196589b1964dc3c274b263abc4952915f45cded6bf83b0c4da7243cbf458bd2acb2a8abf13652a66220fd5ed4c25acba997286d7cbdca41f339445194b6b6ab25a94d2e9e2a6fd242192c5295325e845d4d7e1b53d1a6a5a2d5711a084e4fa52b4c4590d1f53294b26d63251929eb5b4d4e1164da5c17d02c905f9fc64a99730f2220ea8b4eafc325329cabf0d21b296189f856a7a55cfebe322afd3d477cb4d1943c265292f49e1875f5dcf65dd16252f9b59493e55dad8f955afe4ab71fa50a1a4662228596196a59373115a5ec050d2840ab44953119e942869fb4f4c92d4dd4b3f43f53a52a9e50b2d07618699458ca5a9b89ad15372e697115a865ab65b9370f464adabe0adad9ec9b1512c5564dbf61e2ad5b2b6fd8ccfc54519add3c246be419118c851df307698a7abe7cdbd454a57e173115a8ab50d2e4acf)
(chk 5 4 2 2 5 7 0x03263f5326c4467ea78c94948f8faac53c47c1e4e58d5f2c7118fadc5e96aa4aa641e4ecf)
)
)
)
)
(br 136
(br 141
(chk 9 4 2 3 5 17 0x03f52d0d166cd44347b678cb058d143ea561acf54e9ea084359e994f94e32d4129e752156e44d8a1219e9fa96b14c6b34968b5c7d4fa594f0ca45dae6f0d61b2489a1e6797226d2719e294ad44c4d3247d4f0d690a6b5f086d3ebec727d4e4347ea1acf21aa98a52a592516031f2a62161a988c5254fd4d63e10ac58ca7ca9c3d8621442b0c4f52d46587352825393227b1f4649953cad878fd4d52d2b5194fd4c265194fd1daeab1139aa022161a23280af59a226cd11966d3cd7265564b5351659ba069a9194b68ed710da390d4c9a29ac9d31042c34fa326628cb359e0e2991a2cd1a298a6c1a2731c527a3aa6d74f86889b8fb348095a12d45b347da9929a3c4ca09a3275b9194c5012541233d898858ca02bd1a28c8d798a02fd135329212649127d2a9b97d4650b0d26ea7a3e44d4f49ea6988d12144aa6f191565ec4e8e879452a72d25b3713f3180b1586bf14a15e755f84da32a9b3424f0d4657aa9b5d3e10e3fbe42f63e4fa4ea3b5d562624b5137cb352106315fbbaa65a043a7aaf779887caeea68b64e9b89f2a50b0d0d157889e1d9a528d715fc3b366335678868ff1f13238abc96a624dd2d49e1ad719626d4396a7a296a8a872725abd86aa68fc043258a514c180a6217a858c8711f61a9f2323366a98c3d86b5)
(br 129
(chk 8 4 2 2 4 13 0x03253149464cd53917a19a62dad4b9a9195043359f4b9ea1b4709ca96a2c666a86a4b4f08533cbf4f69e6b88c9a689b3cd730e4a0abc1b3ca5a6b479888c9a6cf2acb70c9a2ac6c324b4b94cfc4f97e648cd32c495354a696b521ac9116bf678cba3d0c57cb624a86b3da60b516b258cb3d4130d965f8cf28eaf93ed31655a94e4fd864fc648cafc4d59a928bd5fd0557270f9928cda096a658ab30c486f69f52e8f37)
(br 105
(chk 7 4 3 2 5 13 0x09f8a0cfcb15ec4d0f11f1014b682bd3e62693a1f5f0bd9aa1a2129b9b9012d5399f87ba384d957479285cc042f6028496a2b64b1324b07a5b3c13f98a5afd496be2accba3898a522b64b130ad92c9c68c7e960a7496275f86adc21a55af4c5424a593a7c4fc96a1a9f2fe4e2dcb549e3f53)
(chk 9 4 3 2 6 18 0x024286b0c54d1e92adc5a9194de1a90b3c495355a8435078721a978c96b4d5255166e3e525a58c94956f1f04958eb726ec3a3892b5d4730cb967c3c11627f254f5354a537a5892a6a86a6e90dad36bf5e854a2c3350d5fd2ccb648cd202c52f435e7e5783f6e294d2c8b41c64948a2c7d2d8089bcfdaeb507ba5a5224a42af4c5435224355b17a86a2cfd6b89d13a4358a9925a8fa4e9baf602bf19a4f58a7e98f084a9a6f1f2fd3f53c7c9168986b258624b4b07d2652547815a4890abd336d72923d0d3d8754348691e42c0536bf0cd9aa7e4787b23e5a2a66e4fcf94d441cf6cd2f425a41a3cf65cc0696b507b4c8ad848cd4b56a1353da649393754ad61ac9678cf23c8b0c51d51965a5c47d36a99160a0d16622974594b344651e5869694c9494a4e98c368e28f4b25a8ca4a8b56afc31d29669455e856d4ba7d161a54c5394652d170d62b256e26e4f69692a6b1f13753caebf21a9e88b568c712dbf896b355dc5a328b2de7e47a9626a9ed0419b62b267aa2d2e3e1f2910c5254852db0c0ff1e8b0a7b3516b75fd4ca58b73fa4a404ad3e4912649b4957e0b64c93f49516bf6bd7c5ea7e32c15a8b5fb3417f3f66b0c1224dafcf647af66a0bfa5cd44dd5f62c84afcfe7a514b731c2fe7f4b27f19928a592e58a2cc8c945ead4c386d1ca3a5a4669615a9b1fa912953256d6b4dc64d2c66d1ca584880daca7a7f2d4dc9ac6586465370ad3f9863da325b1869fd2c8f19af95ab3d5713)
)
)
)
(br 124
(br 141
(chk 9 4 2 2 6 18 0x01265b8b75f85bc059331131898d1a0ca40c3a3cdc51d2b4ded3452a64acc57e21f5326ec35589cc3c4a9495166e95a4f474c5421f45eadcc529c4dd3129e83c9ca94a8952258ac3648a6cdc27d8655a565366e40493b059345193315ac343268a95a6e21f5f05bc3c9f2aebf4154e621318795b0794bf493a8a0955fb0d4f14f1865fc9eca5c551a2d1e1a15f61c1c66d04334c386d4e622d6c30951558655b34132955f956bd808cd285a21fa83b2c325396197b013454a0a5186a1a6252a64ab808af868838b2cf569a32714d294c3989312661a086cf56aa466899619569b5acb443cc905aa3d7ecd898549519692d4dd6b5084c5330f2449f3349d5f992c3095648b0b0d564fa9ca8887cc5613a89b30d3e1241449331648c326d82b58684da5a21acf27d9ab556889a1e44cad226beab23e5584f90e898797e64b0d8a44c9f10ac33144fb3487922498935693e13f5f7e94aa119e27cc38698a66afc4d99a52ad5a33501d4adaca935f86a821439ab3c2568e4fb0e6e1474d64e26b4789b3c3f9824294b67a4e17b0d41d3e4dc4d952a1d0602c35a86790da397b2709aa4e932de8e256b7a0c4caf0e612a73af96a0e64abf4bd48886d2c9f1ccb749e8e49c992de02c35f92726ea0a721229980b0d1312d2b4fe47a955725)
(chk 9 4 2 3 5 18 0x01fa2561ac921a80ad486cdcb712d2de1a4354f4868e67c3c2b5926696a5e90d6584dcc943e870d094c3d9a4e44ab2450d399ea84b0ad61acb0c924e98b167b070434f7275059254ca5a833187bf5860f63f54398a534b20e65865df5fb0f27287a8484a6ac9087d0e1ab56785ed14c5065147a5b16622f4c52b64e90afca9a430f1a28697f295b85699ea0ce49e929273355159a2a73955c9bd7e1acb21a32c99a5916b7084d2ca59ea4e9c8c39891614b54e630921ec30c943ebea722e6a4dd5311f27a0bf556055ab4f7350b0a4eb75698a678949e57a2535d1073aa743ac34bd2525491ead5ad1d390cb17abfa38c39cd064b1310d40507938b751c51c91929317eb3e26d3025ce72d52e3e44e9e53da68790d1fb0f6b97e4254d12519b454a53d8994584a3f4121286cb444d7f5f941a78a5b163e878a7932914265a34d4b535b8af17d2509ac9507a5847c964e66afca7b2c2fccd9ea52a6844d174b92883af553969251174b32e1ab71ae9ba5aa292535e0e19a2dd3526e5a2a38fa5afe1a9fa38a1a9e4d6722536b53e6e69c344369e9a9a25ac4c6595396a8a9ac24b495a405075a82b613352d4a908f848b52ad93a6c9e6e51cb569884a3d4d96c948989ca870d4b5a22a70784c3d9f2b09d4a48f405412b24ad6ed34dcab14150e0252e56b51436796e5aa6ead9284dd3d8fa42c31873526b47628952aca0957454d59b03)
)
(chk 7 5 3 3 4 14 0x09ea8b0732d352564ac0f6ad23e261a37795997352de9626b6b9b84dcac52e8f1369c946895a14365ab53927337898d78196514758c9466cd4a6ad45bc66564ac4dab5a6196a9d1c9fa6a5769a27ea19c8b54d4b7a9cae1e13156a6495a4e6687d89a550925644c45a27536592ba1ad5930d04957a9aafc41f0e92c3c4669ec98d9a6fd)
)
)
)
)
)
)
)
)
(br 101
(br 103
(br 129
(chk 9 3 3 3 6 16 0x025f014cc9a9454e53593a36a191d44d435166697c342b52b4e62612b9aad60215a88c4c2a65614247ad65f0114d5b56a4e95a296a214aa95b8b6ad54f4bc5a952ad2766b3125e2de12a7c1e3a2649d2850116e54ab422298aa5358096e535359594d0be89a62b7187358e9aeb592d2c44602a6a562866bc455a94931284974a48f08b2a5313a8d2b91166b88b98836aac2968896e02b52a51e1dd7d4b93522d3d4049750a94aba8aa6a342749744922419132945ca5cda4685ac4552ad8e8a3cc4ad14798a7a153299994788893aa63ab517f45099ad4c3426ff3513339a4e7f90e51d86952521af578ea6b2b22227451ad48b7fa6b4386c64a1a7a17393a0dfe4cc4f686835c852c9d096482349d2862eff045bfd1a1428b4eae4274a550b0e7246d2724f4316a52c8f5ca2dae142284b95293b1749ca78a7d5d1f338e83aa669cd145a9929cbfc8cb0c1dd722cf27619162e66697c7446d275a916d78682aea5a7b0d270a92e6b25b8b90a9589f4890daa152c7450e3628d4393b5e4a23c4796e8309ea8b0d5aaac409568e91a9729e8b27a4189d47868abb2947441a933d4e572525393e956ff0a120572274ff23c973ec244192f51c3fc674b23ab1a166f232a389685a0d1e4652e4953d55a940f6469498ead48ca7a9ca4a85a9415a921de3ab147b5e5705)
(br 149
(br 140
(chk 8 3 2 2 6 13 0x0b524b091fe4da121a21bbfd09ce9013fcaeae424daf1169daec2492a125cb1b275089d2374d05969b77a58839cbfcaea9a6855d536964bd1413b734cd725349d5287b5796b4bc9e8624d436bc148ba724b899c2c9c92f1757945172a2d34a3d0cbbaa64d526a92863466b397f827a7254972ff1629b4d66224d336b8c90b92be8a9cc1454cb0d160b172d6154d7a9d364e26b1784c34508c22bd2e13357ae2a140552568569849713a508c22a34d4ba2c49a4e2b53599aa61b1d)
(chk 9 4 3 3 6 19 0x042d35099cdc2855b2968c948ba62d51a2989fe424a290f4e67b136a9432daa6ad4d715a5a939579526bcdc4e5332a55e6ba872d92be4a58b54944d5135a957170a19c62e50d3b4c69a92a6a89c3daa09aaa5277fad65b011fe9d88525cffb1894ae4929f29b4d44aa6a7c91ad71734ed63a6bfd264ee26262b6aff4d45c42702a6cd66626d352bc9da9a2cea6a2e629ca6affa18a2a735124aa915d4cd13216ca20e8d5356a425aa51d5192ca454e9a355459cbfc54cbc15f453fd5341913516670b083ac992b594d7fc9c8492e58913548a94955e15245a4daf359b84689ca74ad58d642e6f2d524aa28c9ced274c5aa4e5930b165b08649ab5da18286e2d59cbfc5793950dfe8493325daef914344d45579fe84953939096bcd65b0d13580a422265cad4ab06f59d92a7a949a94b2d495529b8a926684a6ac94a49a9524ba2699cdd2d1671333ecc6969b8a992ad5f215d90a66a942d274d485a6a939532586c744bc9be0d264953999aa626725858abc85254e54b4b6864342761ab745c90aa68ba66a48a59c8d1a589b12d2f4313986c2c968b553cd145d0634454e730d9989cc34950f6d122c41aa697a1abe8a5b54552c90d3c90a7a6d52517086d356e8320290d4d3907b49aa73509b296a111aa511a34a92a98090d94845d070d9cd0dfe0a391e50936931f55301116093aec85524b9370d11e94ccc999262a54b258e854c5b4198125d5e2dc932be670d15212a83578ab52c945794a2e4972bca554c0456545536a6a1a662bca592c845494a5790d514b3d354390b464e3e49d2953549c3fc8f5092f4b95358d3d25d2f24d4ad18490922c529169321e49d0daf05)
)
(br 139
(chk 9 5 3 2 5 19 0x029a2aeaecf4ad9ad0cfd0a98e88f93a7224d85354fd516769a887af2a6b56874b052e3aa92de5e546722a64e4e4514b94ba972f08da294d2d4624afa5a34a37fcd49e8a12a441abca37fc9e87052724e44e686af26a9cb0e8a09d25497579964e545454d5397f8b9cbd3942d338e8651069c95aac9929acec56ea7452a6546e6ff16e5aa6a6ac2424d3b4e8832b616b92b6162ad5ca133328eadb0e5a0fd2a51d16e7ea0ee73b0a8d9d5b24e1228eb998a773302ad9e66c30739d9260f28b10a934d5fe4d4ff4bd5e27297a628b135acabc7ea4c4d6b29761d0e1f0d2129ca8a4e69e21b538e92730d311774b90dab9fb1d14298c3c4d6c25b6726495a488c32463a436624d48ea6a9784dfe661514f4cb2711a9e93aa6a7252e6aff11a9e857a759252c979cd14306ff25288992b54d6625cca316a4aa0c651fec94e4ad9388317e5792ec9162ada2c34515052454d2b4c91fe488beb1938ad1924a95aa551652fda1c64285054b5864b4296a93f63a93a4ee613aa15453120b272dcfda79190146832aeaf05a7ce50f8584192780855d4a839cc14a6a9ea2a53192fc8da1a14a8b24c80a86630fa18419ab113e4fd21a7cce424e932dcfdb9d2e77250fd574c22e48d244a54ba4e548b15155353efe1022c4fa46c359209151acf590977ed3c61523539ca3a0b68f13580ad53912e4cd3564bf425c757e99225cab2855b2d0652868f2516a3f53d405531d0977ea4a93a58516862c51e64bf52511e80c763313)
(br 69
(chk 9 4 3 3 6 17 0x00a587972fd051c852964a726b91d212c935e5e2728ea9a4dc5f35d27734d61e4ed314bd3928e82a0cc08a6ca6629dc3c84b241ba1e648abd9cc99495b4792917e49a7a88aa4a3a22aba6e6f1d172153312061e64888a3aa92356ad79992f4e49ba668316b7fa0a97a6a4153a416430f05acb5fe99b2686515391339d89abe482a5f5961c3c4ed36479052fca16196b1d15ec920a475115ab5e370d096a7b331312861e9cc6df20c387a731b21e6ba721069dc3d3921ed799ca44ce1f2f86886a731b0d30f35e0a2d5050d799a730d8889cc14f9147419af33908f928e5ac345a90f2361b3b52e3b07086cbe3a4b44be5ab5356425ce1e4344365e14aff2e61f2d0a91726ba5e0a3561f21a184154a6ad4d430a12a49ca960a6ab0cf920a6ac341075c9fe8d829fad123a8689ec15112431d1ae88a630d54ad63701137868a58ea024849aab280b0c8db5d091374ce1b1d828868faa9152d712154c044ce1a9ac756a16b110eb0d262fd09399c145489a9533786c7443637015f8a4a1aafb0c7e8a3abf294bc5f9371d8689535e6b3310a9a936486229794244662485af4387c9488a524464a25f0132492ce4c324297a6a345397fa8b4327247992a2ccd090b58db5e0a28705445fa14787ccc99a725ac44c926650c934467264d1428f8dae864a54649561eff42499b5e1a051afcb72e4b14e8a923c935ac363b19)
(br 49
(chk 8 4 3 2 5 14 0x04054298c840ee8525481558c140481468952048750c34989522a6a186a02f91058c8adc04954c64228a54c14195531108f2349354c7449c9e1a4c54523b0d4ddf2b512780896a4f014f53743e0a98880d15274dd314d5fa2748d86b4421a93a938f04dc371ed782813aa92d71f0d8e9f325034552fd25b0d9a939297356a8212c9b08d19ca4b0d9494526a64d1c515474f56a849a3371a2489934b8882a662fd21e52d4284b5480842cd487cc52986ad5257c919285214dcf90852748d9bc3451d523e6964dc7ca7b4b88ad4869f3258ec4c34521889f221ef9405aa43c2bd0187b45fa23697946d12a490c9e0a4b52f20b271433920a2432dafc045dd5393a0c20a61a6c932becf0f24ec98685acb5054bc48480906d1829fa20cc986d4e322bcd721c9d2fc83137b5a265f8d126c6bc150d87d9e4b43)
(br 59
(chk 9 4 3 3 6 18 0x05fa1e89c9428649b5e4a99c153124a49455a5a5fb0c5288f8e91b98ad6224960a23b1380855a6e5f9931316a5fc944b63aa1c05192328e88dd0e022034f92c1642a904c66a991f62623b131338797e44c8d55cc5fa15687c4daa4f60a2351d2a40d25593329cc48f8ec4d6a10f4bd32d54b505087cd6264b53521e8697ad60222641ab4a90d785a26ab06ba5562475530511e202931f55285ad64af926257a323e50942d0f22285c4c20d67406865f8474995247c956a202bf1fe8da5a85a230f49488aa7197e9194943fcb2832a6286c32be367fc050f82b444c87faa72923a43ad4d127325419869790f15124a5aa6b6794a236d0b12329b2d4c335e528584eaac7925cbf2d6223e50b64cc42229aa4e3264a5b450850ada8a5b35324b594c244e82ad1a4997f531b8b92a4b127426d474ec9449a125fa32b509ba3a16521f439a74b547c766617f2554c9ca62879ae26a8d2748f2d63a5fccc445725a88f8ea4c2bd1a54947558d726c938c94724d7e5ab0e3643c8590b98ae4af2ba23ed6ff27280b0c619ff53a18b3d0c5fece2db676bccc4ce62a2aba2e5454d49ad1d0b21783156ff56899ad6a995aab9c8972f71b4e47fd763b371feb58b5495351355a67264da25a8b59292767a38a8a4b2917ba8c7666a1c3c51d6a8493928b6157e6615e49ccd53a1b26270d)
(chk 9 5 4 3 5 20 0x02b4a12d7010b58e9ab1327a899fa814c42b47e9f444e62b54b5f208dc4d6a3994b1d3f6024060aa905fbf4b54b5f21af2149e0a95272a1850a870520a8ecd5531925a25ad73252a16590cdc89cb435d1d37ccc32a0e7341552256322e4d711940c242132939a8641abeae12d4dc9a4dcbf93cec8cd0c2a495214de438b53fc4dff0d20225347212464b5578e7572325fbfe1a20ca324d1925dfa1264bc652724ea1a0c938a38dc060ad108ed260a9e861a67054a85155f334244ab0d1d11da4ad5f209acb56a30dfaa915a879faf90ad4f5f31d8987e8a13f5865abe410b332d44f626d54b5f21af2d1f5357eaa6622524a51d153bdc9d6a831724dc6f41893cdd2d20e6664f73474253374a8f964a3a93bd88e9929939849a9b7387cecadb0c49d2a5488487d5aa04a9255924a55324f0515ac99c888ab49b04da5d354a9532d6b9314ecb3a12545ae9dca61e10a4b842ab49b94856ca526a98eccc10cde4990e5fd6d35ea63f46bd4d871b1392fe4e90e952fe355112ff35b3aa737568b3a67114d44cd56a996b376b9332d63a25c9321c5166684a7449d2db0ad44b92643a55921fab5d44499364bcec7ead73716a546676787c4c4dd051d6ce253214d420e6639cdd53569354851387d0e1a12eb550c2950537893204a56184dd5399a86932256aa903ac450f325214d50b4152f9992f52d862d51330ea6958c91350d3704855293c16669da273926e20b3342c99cdd1354c742850d999214368652d4389c3e4a1294d66f0d13188c651b44ca8883156668ddfc99a264c5357e87cbf4a8cccc32668386c3c2672d8684bcb62633a2accc3f926418e737bf90d12f2d9c84dc94a1c3494925204a54dc4e1f67092a6ece4bc15a24f)
)
)
)
)
)
)
(br 97
(br 129
(chk 9 3 3 2 6 18 0x11d4c50b0d6989fc66bfc19af9809018ec7c8ea4a495ae23a6f2627f12eaea8a41e3b1f1163553143a6a3f92f2f80894c345361a4447f9284465f7398a7a24af9a78f94c63f1d15f8e8b5d3e228b88723698d3d35979318fc048694d4a494a6c978eb5e96b504bd3c9aa135f6291d097afa96474df351fd270297178eda4a0d369f2f808f905069e3ed35f2d51f2a08ca3e54144c763e14f8091f4bc55d3e971d98884a72a0a5298c760e12e4bd8a9a87fc9d2f4cebe771aa9ca8f0786b24296a0be63e06ac7e9b3349c0f92d6bf1f285ab358089393d4cd276ad060e297134a480a3a8892a5dd35a5b366220e98a6b013e4888b5255f298d2e4a5348fa229a911476634b41e1abf27a8493d8893d2422bea69b66a9c88fb5e7af92267fa5f116294744509669113441234d9492f545454d54d88894cbe16971855a9939ab0432623078687cce4d7055ce69f0b2fd114be4b370ff888a28df4f222ff47e6a4ccff29a536234f4c4536031f29a838ea94a62bf8e88b274a10a57f97e43c445152752a7aa6c059a1bc50afe4a1397f99a851024bb142a6a6c75358faa425c956489ec1d4d4c63abf86c64378a5a7852d3cff276328693d2d65298b4d2e4c10f946cb95894260c9426d3d25e9a60c343150d47e9a60c663a25497a6e2766ac508b224a54ea3b191294ba6e60c359255d7f53c304b52945292f353692b1f23292819d36439b58218a52d4c51c95f3370368ee44a7b4d3fc9daf05)
(br 139
(br 135
(chk 7 3 4 3 5 15 0x019aa55349322cc58dce453613334bc0a77fd368662cd49acc4334fda1c642be9e608c14be0a0a74a95649a9531306361aaaf29c5ca5e16369a7d3488cc4c1a1c944e6ce988a717e7c88368cc4c113d546e6ac9357e8accd50568a5e8650e370d)
(br 143
(chk 8 5 2 2 8 15 0x052c4b1532d8c940696874b458501476a60c99ea3a7ebe52da5a5c7eafc8ea8ca08812a51211a4bd15a2103458c88729c89a0260a3244a044394641a544b505448a38ca5c9e96e5392ea96488926aaca8a3e53d7ea6286b25199c99721a40982988a5415f33d0fd083304977e8b9aba06b698c663a404a91531d2028ed6c549056892a26aa2c051dada5c8ecc57f33145a5a6a53c5469ea90a34692ed1829358c82fa1cb7296a7182af1024aa8c52aa4445099ea6a2960a4d5457e8fd29632254fd948a5a447cafd19123452561a97649111f2fd159af9830d1065392e60c667343)
(br 151
(chk 7 3 3 2 4 15 0x1354b54d4c5534a4a29736355916a4aca52e98c343355e8296e19aa595343a681dc7d1aca12dabca75290d608a6a0b5b02c946a5829a23468a9e890d14d59ad0c68c352e2874198c0457c975ce1a8ca63390cecf6be27b5f52c5ca6b190979ec36b657d4b4363692a631d)
(chk 9 3 3 3 6 19 0x04e42a5071925ca0a0a2a66aa5905336327ea522dcfd2a494ce48cd1e4b432722d6964e49cd2e031b1394d59225cc1485254753a94969969ab13064cf5f213950b25fa3f63a324914765a3542053a6a8a962cd44cdab211fa6294b270a6d16671d04854ad59ea3a9aad493a729a8b3942812a456ceec599aac2acd52767a3348d3549da1c149ca4ea2a3a4753d51539a58a14f5571b80826b6f4ba3a654f42648d5a91d4cdf224f132274b4cc85ca52ec912a7c92e68c14b796fad9397ccb61a51d113e51d0a550c044194b2bea0d0d358094b8ead4559f241a8f2d1822949d418c52dca92969ad0e0252e3b05928c54144190253922a52229715ba0a6aa6860a05925055f536722855ba3d1453c7752a9a6090b216a69dd2eab24e3f666969435a54d306722874fa3d4c53d0206b52982a692e81a2aa71d0fd326872908d649228e8c7e252f0d8cabc9888ea58a527b314641fa251609c96d4aa698286d0c4d6028e81de97394a59296c4c2535f135809929c9de8719579432bf132870d04a8ee5b52a62101a2a735fa1c645ce8686c1480901474c113580d0e3244d01435934b53852ca5e4cee538cf1355898c34d515305135a693553494a6a3bc654aaf41bfc7e8ea3f49764a3a3e41630b7ca6b2d4c48493a4692a7c95f25662c92168dc761a4342461a972247ea1a4489798b24a6a631d8c931152a59897ebe47ca631d928d52d5572851b5345a8a143666973e43e54325054c4e828da4a9acc602bf)
)
)
)
(br 104
(chk 8 3 2 2 6 14 0x05351b010a117e87d0d3b0d2622c63226b3187bf410e657e9076685fbf441b366a435014664a1ac57b352a02755f434192e97a3f195291b50c8398c60bf48b87c441d44d5318da5a4063ecd5f89690afd5088dace31b3450d4e46d1f7ea561e1070f52be41fa86a5b4710766c64a53b87ec961f0b137b39428f81c517334dd2f8388d8686510722e36a93049092e8fa0e4dae42263692a1acd14e4ccaf4191f1dd5322d3d3793328693a3eb94ba960305)
(br 124
(br 146
(chk 7 2 3 2 5 14 0x046d3342c31a7b3707d94a6e50a364dd1b434c1ac9ae314a52a6022375f8ec1457cfe4195e1318daa60244c3bc6d054de3ab52bea7a3a2bc4dd2daf9de66899335052d4de16ab12d4decf1f11b25a4dd1b4a56aa92269bd2e8e8ea02bf)
(br 143
(chk 8 3 2 2 4 15 0x047529a5a6ea0a6a53c9cd2d5f5053527d9c28e7a444fd02725c9564cf6969a86ab2535a08279bd4c5067a2b2ab9a89ea82d582855a5e5a4261a3149cc363a434fd47447512b514d3f55686897808a98ec14988c99ea0a9ad044f6d653dfa43cb48697f4758b372624f44b942fd4b6e2868fd4b50d6b9314f63a4fa9ccc26a3fe62a0a96c9404bba032da9c6c090cf6be636494f21b3d35d0182882cf50d4065a1139318ad79b97f43)
(chk 9 3 2 3 8 17 0x043c4ce1f2926ec54744a6deaea72648b6a62c59a898a843e94b4ce62c908954921a1c3d390a925c8564a7250e1e55887b24ff2ae62c59e84c66a752833926244a7b0f66887cd4142d55f8a128e2fceb7157c4ceceab87cc5fa2d4295426497e0b7c3bfc7f2ad6b3109ca84c92ad4b3d156539460fe6344831c3d374d87f54cb5285322bc9915f4093d2e137378fe8796b5f1d49945b163b130bf35e528d8a2ca48592e9ccb442a6f1d5085ac6d0b2834508ddfd5f51e1efd0b72fe3685cb48dc7662324cd3f4152a190a62d52a657a1f334167a01f5336a902c99ea0aa2c8457caf9bc7457c6c9ba662bd394c4a78dc3d8b0716b9482d55f5e6634726e5ac7450ce452d3998b262628ec79de16474c941441d92559433950d31292a59fb2d12264b0f37113af844ebf4b98a5a22e6ebf8d8a92448ecf56123a5a8ea6b9229b4b4b096a4254583a7a96abe664a5314f44e4b545d1c2a28b56673370939ca0e9ea9a41d3d45ccc22e96a3a6f1b16b96a7a2c45f98496cf4b545d0e1f0d11605fcf4c29cb5450d6a5fc345a9aacd2ac6ac844d6971d8988b25a8ea2644c8ea268baf9bc6aa1a2ad0d3babd0f99898a72cd1390fa996a98a54d349cc14a2831c1672989535fc3414b4f8294b98c742d4a13c845aa6b752cb63701)
)
)
(br 134
(chk 9 5 3 3 5 18 0x0acb240eac92ad4c8b1ff0f23a49d1d4a52fa5845afc9b1de0a4761f33133648be133a38649f4f64aafe2246c9e93d5a845a67255351b5fd2d198e822e8e8e91d35d6a474b729d420c6a912db39dd574b07757e96634a3a1b24c68db277f8ff4466e3269cbfc45d1d294dd1b0b751e3b3326aa6d0e1e605191b48cabe1ee5287d0d3797cc4519694dc770eec92fd194c63a25e96b5e222028ca42649be0a27221e9ba6a62b09bd7f2bc536ff2f0ee3aafe527e95322d0f04fa98ee4bd17291472557e57a664a65e8fc444a91687a5305a1931159578992557e2fe631189a5c8099216aaf47d2f9b93732416a29d2a6326214e95b39dd93437f815e7fd2d373bad63a4bc516a6af2a6ff4763226d431369a96a8cc761e2668da5e7fa3499859e8ac943e869582b04a9a8a45a6e046a9cde5fd7e3aa3845c3d2d4bc9ba5a97a3e51d455fc442434d4f5395464e45a8b0599c1c474af99a325154d97a8617f373f464a325f119475291fa94cc54d5f98f5798f37890c15315352997a5c3790ea390526ea2a8f7b97c1cef0b)
(chk 9 5 4 3 6 14 0x043c9892f1347d2d08fbfd1d42e62a110f529428ec949e94d26e87b163e26e5fc6ca7a3f0f1574b98913535534a487aaca68cd949374cd1f559ae3222485a1e8fa6eab112b516a55c64bf92c446296787853ce4978c9399288ca5d43050fd2fd3a5a91355854e863bb15fe06f534c63a3fc49ea73382c0443e5e7f85ab5d414650f85883cf426f3d83907a6b1425ed783cb50f1335597e2adae05adbe9b4387c962212ec549c28689a9b5c525924bd1b6bc1c49850a7593190ab46daf2505cd0e9a83c3ca4a1e21e9cd2487b160ea1831a750f9294f3fc4eb2632a914da1a669c8a1d754d0a34eb248db5e324e4d783a2e0a07ba689d53e6625f6f4e637050a78c36f20b398dbfc46e5a54d4f14b1b0a5a6d0e0aa98080c6a1316368891b51d1697c1c07b4bcbd571aa5fd36668d91b4d425d8a46cab52cb453e670554c0446d522af3346e5a97cc63b21)
)
)
)
)
)
(br 85
(br 129
(chk 9 4 2 3 6 15 0x02724e4ad9ebe42b5fe9ec44c90ad4e54515a99a833d4adf2d50952b5f251d1798b343058a9e8a3bfcbf98850a94958ff64b14648fead13362a62b57cc7419a8eab69a9894d9e93d4240c9aecde6a295399eb1407fbfcdd5a95a82cd06497ea7cc6969ec75f31f14aa69410b7a0a94978e89eb55312568fb344f535296971d7c91d12ea521d9246d274f53111da0a968f19a6aafe2301098bfe2211f52b266a31495a953d1519ed3501127538a72d51e5fc442d68e5fcc63a14d52bfd0109aa6ea791da6bfd4a0a947ade631166c64949417c85b90152c742b66e34e3a5e626f91f25fc46be10152b549ca3a56be62e12b4761288a828cd3c9bafe172525629e3a66952255513349ea8e9bb143094e3791d23582a17f89cc452b07b7f99a849412c63b4d0677f9728494f0b9408db178eb051e45cb926c8ba3a6f4b846972c15f8ff15128632a514a29ea5c65494f5ff2b08d1277f99a52d363231333628a6a94b18ceff9e895d35371d2e63e42d27334b9294214b98f852d3e162e4a7d062f1d27a216a58e9733992c148c936438d58481dd2b849698eb5447c448fc150b4b88fb250b6090b5f90b04dcde16bf9889d32491264a91294d4bba6b2ba5a4e325654e66e2a68f3115a284ad5f91a5ab05ff0d)
(br 124
(br 146
(chk 7 3 2 2 5 15 0x09baceaf90529d8f63505390a7acf3b14e6996b5f2b63a6b91143429c89afb4c4e677054b49696ead6388eb4ca304f9ba5a80abcef3327280a3aa792d1cc7ea8ebf1b13d6b9675e63a56c4c8989ccdc9bdbd5e3363bb5d39a797e56c2c18a5fceee6698969fb3b47c316e6af44c2de62ad9c8c5244a529ed38ec5c10d09ec683505379da2e898a94754152c549af2d25aa5ab69e16f4b2a57f2b)
(br 128
(chk 8 3 3 4 5 17 0x026a549459ca36af35c998c709b31ced318f9058d8a9ce44dc36260eeaf415318b8a2abca0bfe564ec57a96afccd1146e3ac507726c2661aa2a7a918981a62e50a3436a64468da9157b548288b91a6322f059e8a727664c6e3aa521a43d4b98a3a0bf53a2f3b4e63e44c9323ca0a0a52a9e5644c9e95246abc8ba3d1f16e5295262c3c11b37ce51f528a79bd530599b344f54b95a664362e10d4d666898df0f4758e049d36568dabf0f21e9925689c5c87ccceead041d2c974ce1a4491a46e3a26a98a670d15f86d1495a3f1d4d88941452e371d5291d062d060aa8a928ecac4ac8d4088f1bcee54ccc4291e4986357ca988cc59a435350fe4488d4c62e6d20a1be627fa6a7743ad428b336693247539133115285292e8fa1a99569532962359a1948954c6d6b2d)
(br 134
(chk 9 4 2 3 6 16 0x09bc2c315452a73957e6f1326e82c7c314bf2b53d236770f1ff2d0578f9469692626e87b34d73fe5627262a6aafcdc4dd79a5c3d454ae276b0c58e8778999a2449b44d5244daa4a65a44c2bb5c874795312e21c9127b24c74ac26d53054b63e4ecd759c24c614db1d2b13144cc954a5a7787905142475133791ec520a50a22952344f5928791395b55451119ea8b2d57ccca98a9a6f1326eb0ccc5cec687cee524ed335363a26e4ad4cb0a9aa993d64cec6acce3e23e1faaf9b9a753175a58a8d8e6aa2ac2ff0cdab9514de7aa9a8b3b95832696912528f92e953347e9aa9aab65b090938e8b19cd398f869ced1f1399bd4e260879bdaa4993c3548daf926c70de779995323e26c7724cdf338d815925e7a6f9dc3c82c7c4dd9abf95889afc2a2cd4265689a4dfea70a9d155995a768e91342446d5e4bb15451529522621c9762a8a4cd394892b5f6484bc24af0b78495ed50d55fceca592651bfc95d165a44d39139a5bfd1d4ada631a9ca564a895a368a2363aaf27299a56cd8293b08f9e89e95a7e9bce657a773387c5c4acfe5391357d1f3fc3ba76a4c3d614459a2051145c2362e9692e5912d95a555e46c7fa632b1a64ac7799a370f153114d84ad2c974388328c7f09b1fe224ac7d0f12646935888932971398a5a51bfd5ab5)
(chk 9 4 3 3 6 19 0x04cc3f61699ca499c8511063ccc314ad63cee1e7fc7455e929695a5052d9d857bf5054f6524164229f538e819d3784a6aa6c3d2106d1dd5a937fcac88ac22d4a7b3887a22d1a0ca726f094158e8d90527a948949be0b3b3fc41d2e5615a53862b262e316133d052cf4da6bc149b8d782cd4ad94b4469abac74828a5adf3d648c98bbf44b5213983362e84cb6aeb196331ed7a5cac82a829694139c6ea61fa52b2484a5ad70a5314a19ea631d19a5694162a128793d4c5397e862abcd72b69a43d419aa0a0fd569af539685f623311426299b3d2b63a4f19ab0884a8266c144c55266cb54b25ad7a9cac43e6a15f87cc63a57d099694982b1c2b49e92d56bf4141bbcae7ac5849414e4fd41676052b167ac92af2d9893d4c63b179984f58b1145d051928ba3641666fd4b49ba0a8b8c79996b1d22e3796aad51c7c43d1a4ac57b2457a730f2467a22ea992a29e6a84a849c8c94e4285926bd2d0f8f8abaa6216f2a115e4ab5e573d212254b1284d74e54e99909296a2d04a54ce57317e89aa34a0bf53d2429888952e229c93d224632a4817ea6ac9099bf48d4484c6969ca43539eb5c9d88d9aa7b0f0af43cff9e9535154b2a6a0ce4a9cc5fb2b6288d5a8296bf98a7b2b35c9112298c3c4de722929bbf5354c656273414c61ec56688ba8424e7a54a2e4ad174f542a53343f91a4292e614972f29eaa53231d3d99837cdd4b4ce562942a75121696c98bb1454c6695e90d5c9b4458ab58e899ce418b5d9bcc41b6a63b95d2ba5a98b515254f4ad1b9b87f4acff2fe97350911fe6e4dd4e18f1f99a2e1ff311dd6b1d12e0c18fc5e9652e6e958fe5f8cd26eb4bf49b2352a17f4b35cef3d15198949b491a1bd8e5754f2935f3b8d74ad3b9ec3d5b13)
)
)
)
(br 134
(chk 9 4 3 2 6 16 0x043a12ff2a64d9ff1f0a998f1f8e86baa71f82869c15fe47e1f3b20a264832d5fe35ea692cac2d457922c98e8bf34c2fd523bb262251c90aa69dabc8782ccc0775797f7f82a330b1635f9a62a5929593d51c774ad3b8784ced2c744d2b1dc3ba1e4d4775f87726d1e6d0f648b263a2e49b1ec8f15a4aafe22256b52648c9ec4dd1d44cc949e66928f6bf85889afc5a8d548a328f34d0f8b9372cb3b1732c5272b058d2e22b295152e6b1305aa2f575453989a571d14d5ac2c0a9b3ad676938bf2142c56a1634bae9dca9899edff311474d849cee9dc04103819da8a8ec5d5e102b522e8d5c88e902b545c2fe9682a1e235025acec849325091a0812cad4fd2b45a8fe8d49cacae9292731d273355387734e2e475294d48143d2b5ac4dfe3fcaf21c45c39d35fe9a90e0ca874656a81245922c5051fe3fd269285790e48a3c6f8b97e8185b048795e478af23c91a9857ad46d2b42bd8b392463a2d42664f9e89395c7447a1e95c5c9b26695a764ad3b4c4424ded38b829b1f9dc259212b5ccce1e9521e776a824c9e3bad4579222056e9929c44e3e9d95f178889489e34d339588cae4cd8bc7c0ef4d99abc1371d4ee670f829370714ca2e7344e1697)
(br 99
(chk 9 4 2 2 6 16 0x1331fa18b318ec7c50663131318e8a58bc64596665067628f334ee3a89c948ba264ac8e917535319d894cc6571f12294c4e1214541169506627b1224da2457a568fa944248744d12142872148926b0f52c5e0226e6143ca0953a2a1e5f93b53c4ed338fa275d236a2a7257e3b5353a1221f5d44d479284d4719d91a7353c8321e2f3188b542c699c946a8ee95983135782266ed50d598c4d7e1dc95a6e732c6af26c3db5e1e10ead2544754d52adc5bc46330b0a0bf676a5a3629d178c94b4b5315051d8f835d1f23483b18834c547089b491a3bb5d268bbf6562da6292b31098cd6969da9c959195053552c5c568a5b158252d4745e631189913135898106c5b1cae9a089cad4b418dc741272b52b346684ca12a58e8f72d80bfc1549990e44536c58f91d4ac6ba564a2a72b0cd4ecce022a72b47e3243c8786ba1f0b4aa3b25040d041ce567b4748d21d8b1f0c58e86f9593314f2b8f8a71bc936bc6410b194963a29d1a06742ce699c6525bba849993324c878ba6a1dc539363bccc939592b10f1fa9c054a2348321d61049cadfe2861223517094d3ebaa18ec644e52b9d881284858ec942567b7f92114b45137338ec058305)
(br 74
(chk 8 4 3 3 5 14 0x014ac522e25b414a656ff0c93355796c2c314cd8ccd54d025d4ad38b814b1796cc6269ab542c52b85c9444d1f494de2624c5630b18a588932048d2c54e4d612ff25e564b5394ec48c4d0f2568fa26ff2c62efd0972256a9288f0bf98c4c64a6625e271f43d258b8c54951390c4425669c7dfe4ad2d6ba1209b998a9324df1f0c98fa9c1bc40a0d2143e3e35abc0eac53252547e2e8709348656d74488795f212160a35051f0b5de7287c5c236428bc7c267393262e15ec5909422a63f190da469ae548d74948ba04834855e50cad4a25b4f43c09f3b9081aed3a49d434cdf3b95852a663995f2b8b9471f051c5d1e8f8759586157c652f05)
(chk 9 4 3 3 5 17 0x0464852e44693a0fd41a744e91b1908346ae63f050b920a1b48d4ad0f4492f1947823b335790f191058e92eb98fad45c8b7266958474a39990705bea3d0f8c8bb9fa831fe9ca3ab92a62fb058ec663ea5056ecf054e96a23cfd2d52e14d4663a1ac632bca31cc8346c14fd52c042a8c64688e94e4688b191fb1320b0152a844060a1395351e7e9430152b349591d3366606f82a5da69ca2251457c9c13aa52be0b1d3fd0b8c8b92bc8734c46a8a7ea6a264ff8e9054ba96020ff52bf51189b142fd4f8284493a4754b050af2fc8f41c2c85bf493a96c5336e689c942254a226ff629aa1931d42e669a8a53fc20424d1f7752c4c6291252a331f8b895a25312c64a47c44c9489835c7f7fa249894a4492f195aa4b352262d4d598847b251944d8a43e4b17888fd494445214b84bb155e54d1b44423c858ec5d4ac918a66829ea6cad358ea948d4c889946a52262e1264b6c32b4844454a98cd56aff8093354c3153299aa7010b75ac644ad8b2507f1bc87a0246a3d7223d360ba9d2348f57a249495e256b926ccd47845e66c54648cb34a0a1e958b546ae49b8f8be947174ae02972224ad1d5058a2432b475415c86f039a05272be662731d85c5c47912499032b486324749aac68fd045ba5657a3e614448fc864a4ecb994199c5c5363b2114d4f6c64988f8dcac9ca3e45c95b251f5380a960aa9)
)
)
)
)
)
(br 100
(br 129
(chk 8 3 2 4 7 15 0x029e53901a2a9298c752917e2129ad3c4a63a9ac7c8ea6b134c48ec64df1722618a31b5c6f232a72fe3aff1174bd2e5fc2c4269a80a26097458f713292a5a8a9ca831f0b5bfc91a6c64628ff5acc5298eadca48f947d3515b4d8092783a1c4589125d078e90e98a2224e12ed584adc84a62879784be96a70ad4e952509320a32b465375394617d7f310e63e90e5089ba8d6ac17f8bf1824ba66170d1fe4d43ea6b6123a6bd263e14a1029d2546292a2548bb5d3444a95fea71febf0de97036b048b7f9464ba1c424f68eade321fe4ae5ea725c284997f8ff8eb061b05)
(br 74
(chk 9 4 3 3 5 17 0x024f3125d0722615a3f9bd2728d0b98a6ad512e23f1727aff53a0ec52261fc8710e715682a5fe146a71395392f132062e43cf453d148d837a9d356bd358a2131f1feb596be489a0e22e8928c98a7a54c4d076a8f912e4794628c978bc7c23c971ee7a44c4d0762c4429d0b0ff274978bc458b190d77c90720f2f28c3abe47cc4c4de22d74987b07d2d5ae89c4453913569135abe484a268b09e4ed6a9743818c1bafc8f3987352c9a98a8f2fe765189ab064f090bf23df2608f9305231318a89a5ca1a261f32f44d4e3e446b051e3063e4ba1e2e2d487a9cbf0875a9425888ccac1dcc7432721ed53135389b9b57f310875aa722a5095f89caa54353be4226b11a68cad51e084a2e95954e74310f2744d4ec10ae468de2d51f2733716b2d7ca8dfe0b12a4bf3ec4c5ab5c0fa8f5abfe170d1a641c8b4bd0e3052625e161f214ef99e9471f18250c9397a17198485a97f0d12750d19539532b0b55394643a2490a56518539cd172fc39a8e1ac17f9171fe54b150b09345d8229d6285c654b05)
(br 134
(br 69
(chk 8 3 3 2 6 16 0x02428897f3b0ff25ed74eea72b159ae894955fe252ff84d0c57d5e476129dccc5b94e9a95221d2b1ec15ea129e56ff1355796f1302e9c55ea9425aa22ea706f8b8e62bd0ea106f8b9aea92dd8a58821c399ed3557cecff22e43cd799a6b130e696a6a58c248bc755a1f4ad2a56af907b1b5aa6284c8991d55a589424e8f9629ce124e462aa413d6e13ca934a8a7d8990914e549424cb541ed5b4528c154fab57f85abfc4266a936b8ad04f1cc849ed5a588dad546449946752128bcd48ba26c50ff1f69699ad50f3109796e3f080a756e8f15a6f1aabf398d25a8730f613e762767320e56b71bd335785bd4c7b28a5a56a7d8981d66a932d5ae2dc4647b39abcb544d0e97)
(br 84
(chk 7 4 2 3 6 14 0x00a75bb54c51f407153a665d1956e1ed8a468fb1d12923e66a184ae0b335b8839f333858634748f2448d07e9be76217338e906978babc47897cccb520c8f37898cd4b149b5c5785a923313e56e43cd72d526162d5314315f2af12e479f4938bc4c4092b479222bb311214c69b2b6aa0a20c1ed5d62cc5324ac43d1ec54b443d4e4c88f62cc62e07b98a9a379ae8f2423fa9c7ca8d6aff)
(chk 9 3 2 3 5 19 0x02be2e43a9c2724990ea76aa440838babd8aa12c415f171d48b9cd2e2127545d2625ca743ab444c874991a2267d2348f4bad415f0915e41c5c4b53d28d318bb554225651abcc12c44395e3f9fe4ac348fad530a9d1a14e277174255e51b55220ca934ac8d28d6a6321216a57a0a7d20d3a082af4c8a198c6b95f2b0e69994d4e2c4a72d5260a6b58c8489f48d5f8551940389f62e53abc7f508bf48a12d5095abd42c509319535b0a56b57c86ac24872443e862904f607b1bc2f9d9cd1316e8395848c5d098cabca30f649a9c1f47b4194621361536525862643ad489922bf4b93546445c6ba8d1e20d322e64ecf99aa32654387144c874b92624d0b23429a5cfab522e29dfe438b52fcfa9d6089d849a463a476d6a709e9ca5a0bf1f60a85abe4e6bccc439464b9261af333ead44c89728d6a4ec260e8111d3e489c3d05999135a860c9c39a4e47a445f91e2fc8f48c4c8997f47a1c2651e4395a4692211aa723c46a45f2af0af2d62669946244b549a5e2e02692d94a86af0de8f23a83a5cf661d0f332867c9cc23562274971fd5a49c875aa4cafa0e4b823e1257c5e86a397823cda23d823da7422f4357a440b560abc73a19069906f3e473a989898a6a9535a91a7c98e86a70ad2762e0ab45538a19a74b5ac4c1054e96ac1122f9a1a8dfe06f0867d579625fa62754143fd5a0973accd5e9916256844d2e6f57c5c4bdae56d073e55e7fad61677)
)
)
(br 124
(chk 9 4 3 3 5 18 0x04c5012a298912699531722622689488812fd1f13d2056e9ac4d420737fa352d51883cb50b45c26b1341c8146cf47d0fa26689a9697a573d4d51b015785153580a350b5281755f3d54b542269d98c9ca2c7d6a90a44c7fadcaf29444d454ec8f9f5aa05f8babd4aa111f50a167afd06343a3a4ed454751744c4edfa9aa8a2de3a2050e89042e8a8d4266a48436c248f86d84903179e94522f397e851502959fe8dc5e3aa1578ff45c399177ea1c11331c5d5e6b84467a614395d7fa354e26a8d5748da56fd11f4bd0e47dff3d4749da668089723e271707346c9ea3e8dcbd0e22c6f1dc7911e8725e2e1cdfea7529071dc892268b08727a83a34c63ba9d4603ea3caf8f88f27a52b56271742c0c7412628ec5d1e0df415186f1ed4eff54b1410e96a8aa1425aa4849ea848927a9ccac53b5c2045bc6d3757c748fc258a46d3547443a2e499533d26a96a8b0152c142ba7d4c5214ae0242507a693b18b130893151b019a8c54d545295098284babcff48511082a774547847a94af8d9ff0108f5288923d4f4adff318e90714a1f55223d2f0196ad44ed0e49a3a3f51d3989aa2c43abc98a5a9ac24ba90b24e6b136a88710eaf0879ac4d1d45e36202730a98ba125aa0c8508e9cc8580a2c27a62c04e641a1c8fa8c9c8a91fa8b214a39ea621175f8ec4dfead)
(chk 9 5 3 2 6 18 0x0ff2bca33f428dfe24efd5787d5ac04629055ac6513142424bf1423f53aaf0736aa36022748d8c857c65015a84ac8741abc9162a2697043c14fd276323eb0424cb7089a692e52c7482a3a5b8d70d552d3d09a6cbc4494aff8088489d3169b058c852a3a46d2d28cd37fc051998a260b74e8931bd5a508fa6296a3552f4748d1bd5e2bd0e97276414976295b4adfa28644b552f12e9dd6e6a15efd315358e86f47a9450d6e6994aff01ba95fa468735694d11e23d3aa695aa584848cac214c5a9857a26675b29e578569cd4fa9a529aa963a1432b50c147294f55d4e505a1a95ff190757e96a1bcff23c8cc7415afd9e91d3f6036952c4c4b85b946852b50925ca514380a73136a821e131911f13628a525d2f23e3b318ba2c4d4f63162625b134d662314b518b178c898cb43fd1b4be624bc7423ac518a5acc5ff2b05a98aff25e3b1715f358086a9bd350b78fa0231632858c589a5dfa122d5315014bc8da232183891030d05fe44c4188f8ca462ec508b08323c7731c5d8a4c4fb1111d3988eabc2a6c5479be2e1538ea3d262572d06f4794641c75ff015284bd013dd34266a14048395c1c202c546656ff116499214ac8b62846d1e6f04f4df2b47bfca983795f2b7f9ec9380a960aa9)
)
)
)
)
(br 91
(br 130
(br 129
(chk 7 3 2 2 5 15 0x01f33d18e40b14b90a5a08bf998a15355197c944bc34b4a4a2c727a692f1914d2e5455f84ba331f0bf669725298f77b58a5a8a62a8624b4b50d45b4a7aa50893351d2ca8a9ebe48ed365e2fca6a3e52dae4e5748cad34b169a0a0d3d27a469364c88c8ce964188ca7b4b20cf6232d13153d52d35ff2b25e23a5ca5e1a24e26d1d536fe8f8cd1c29d1e225fe2e4ff868a549e4b39)
(br 124
(chk 7 3 2 2 4 14 0x0485172568dc040e649c6d6128b299598a266a192b9cc5d2d0e60f3433195249c6e02141acccd2958e3e2a4589024cd161acd014a50b1e9f0114294c94509270d21b3d22666297494f48091f45314a3850e04cda2893a5c36560e695ccc6319a92a4e371d13d94a8a25a9eaae4f4d5b1cad3321ec78f894ccd2b50e4b09)
(br 134
(chk 7 5 2 1 6 15 0x0c725645880c753b22cd199abca1a56ff1532715b0ade05295466649c3cb0aceafce49ccae7608399a2d2b14724e6739a2869ce64e1432524cd38ec1ca28b4cad1f45eb211a5ca061622ea94ac234594049b4588e9ce566f9984750154ae5a697)
(chk 9 3 3 3 5 19 0x056c4bd4ab9173391724b88d2872f2671d52c0450d7228b43a6c6495a670711b4cd724cd1b2774328663808b946ca1906a5929018fa3211fa0ae457a8449573a708fd05215c8b4a96324e51d4f543292864994a24e5e93c6c2a8b556c7ea0d120e74323296a0d4aff95aa44651f2368a7f9523f43fe574d1147f94d5a99a7b2daa68b51bd9b2f2570b2428d93b534837fa351246490a3f0f097a2e43010d32f83ea1494d852548492cb447a3f4d5881bec67320c50c83b1bfcf64648fd151b106ff468ff4a545284a2b4e5f2b12995c2d4a0a0ccc90cbe028b01ce9b45909478c96994a1e97cac34ec294c7d2e2933b0fa8b46c4cc46c6d170111690c3c4991f4be8a23ecd94a372b83b444752b3fd195a91a0ff1d69657a8b2b4050fa1854c7d2b43e6647cde1fe7d47da611950d1f5caa4af41880c3c95a322a57243ccc68a3e459325090e83ad846a042d94e20289464e643da33310243b4c46d2551686631274956a3c8e68592b50d190269650a8d42da28305cccd1e04b35a568d42ca6bfd06a91331068d13b99c76024748d8ca2d4a29b394bca7a4e2868b2b1a71d25e3c8b9478cd13321a3d0228a8d4bc46d0d4a0de52ae5530117234e3a9592b2574314ad340c7cb09720e65cd148aa18a520295ae51a4ac8f43c6f97b452f1713a8083ea4aa96893616395a168f47e322758a4ed4d5153334c59e160a13ecbe562b75d4852b9995b4bc6b51f2b29f1d69c94ada3a1ce571f2164ccd39590911e6f2c669cac33a2ca18ec648e8a11e4464d126ebe879ce67015287d07d3da943fa7411a7357a644ee668b0468fe7539a8421eaf2392b11a50a570f486669b07f5ca4c23a87d252b9da0e0ec7)
)
)
)
(br 140
(chk 8 3 3 3 5 13 0x0334ad2d4c540c1ee8a10b2954e1a097ab52b94c356a136b529d1754cfd8e98b3112b45e8240d178e88baa74325b2b12b66a5b010a6d062e53bf41a639a062f1d24e95c0ee6a50817e895bf434d1650e2e90a5681d354a15245d8e45a632b13da6c0e3a89063a5e7ba688ba074d5054a2954d8e9450a1aa77f2a72b98ca44a65654d5b8ba66abc761b0b2ba8e8a5315162951392899a164a4a6ad496a3ea5a99533ab34514eafd14352c95a22242838d4bb3499a2663c4ba877366a945cc97534934c59ab516131e62a6b1453d45a1a27258b841a3c2fe6299841a2e8f2fe8acd24e99a9aa3abf1d10b47c96064c426d5ad109743a2e234aeae68b45ceb4514ec524e42e62136d12343891a8b2a55ab50935a91699c761b11)
(br 135
(chk 9 4 3 3 6 15 0x04c40d2a598c44bca131314353cb98494f50e232513188c0429b0985d2480a3e4065a4448b50e7a8ea264bc84c451392c842b64a4c56a909fa3f5fe31e16d12120b954bf65212da0c0468bf47eca46a98a4cd35fe496172b04b91a56b34ff988ad42c8da8695943485feb523ed5968ff6289498a95c1d1f7e92b0d195bfd294ce7a0319437998d7c121bd91741af852c8b31485fe121afb56533d8989c95751e6299894d3d339ec4c63c7e3af90f94b59a7e823d03113e46288d9891e48686276814ad2e1339da146f2862148f9da0420c8f42a765798e7ad5069cad336abf6022951133488cc434d4b1d92c5c0fe934ce0ea19334b89795f2b24a98ccc4ce0e9ea433b948654ec83a62b520ea113345a5e3a083b98de978b8a14a62606f63ccd2b054b35aa4251d6291a7314246895cc51d629432356a9b1174ae66af2729e9312d533a3a5627ad594c4df212fb9cec52d272b14d25e9395be47b25295894834afe77574e663131aa97827b713891b3124d2f7c83e55f8bcc52fa6d0dff0d)
(br 95
(chk 8 4 2 2 5 13 0x041c97a594b45c34274a126e0e4bc0c80a5a9288b284fdad840a4301081b9c352e20292a3a8925e63171072c9fa1624dd361a90ca43447b4c52b8f850656d144dfa11b53512354a998d04536432d8088ed2c2a72ba692b34e5216b4b8e9ab3186bfc20e56989a2848a2cac839aa94cb61a20d4181c2c245474ce0e16a4cd4d2e4c4a68c6b514d31c955244c9746c4ce764dc1d1612f0d06a8a71345ab4a693d334fd2a683010d544c962e434b89fa5361a75494a290726d6a92c05a212541d1345ab489c76422a74b125a0c044f682a59079294b4ce631d81c442862e66894a2e4c95346cff9694d1364b9328386cac1f5292866213288d2d1b86c7496937015a829ca294d052d0a5a5b3195a02b50b525e5648a85aa1ff0d44c989314a516d525245dab2d5689589b8ea02b524484a2696ab64af9)
(br 105
(chk 9 4 3 2 5 15 0x12b13b22f2d95848b1c8b44c0ff45a965b3156b54122c7485aa27683b5657254f483a4a52a7b1d16118f310ff23e272d2b68ba073d6a92725e81ab49098f4745e4a2632f2629dc4d2547e3b1111dafa5a21d6a29a2858e23d16117034bc753b18e4588b4bc5daa4b51d7fc047f9134ee3a9491d4263e14b98c4d1f88a4a4ac974042e50280d35258b8ff098a3497a2c452568bf49ca4e9da564e49dcae5e49445a8a514ea92ae51388899d15252d40f6a19892b24f4b8388b4bb563a0738ea4e9db544cebe88cc62e2b52b11e5ca269596b69476164250142c8491a688444d2ad5aa2e2d65227ab545e3b317fc348084ad4b3112b246622452b9ec4c27a95c4d43016a89ca8e97a56a5226a90a7da65680ad64a13998c4c57d8e47a528bc9445d29a7cadfa28427aff23d431322f010c723d4a5a8a52d653258e812d8bd2dff394bc89cac3ec761af9)
(chk 9 5 3 3 6 18 0x023f1120245cc521018e0241a17317c8409f28ba070188b3488842a9481c4413b40a9497a675b8ba62d580cf4a2d3414a3360681344a980a16535f32520e2e2a54c49710740c0c8bbfe022433d405254c6231d10d40e22354ff47e528b8a1a3e7fc35f22227fc0ec60f654ca423d9a23d2f8692f16c8331898c351381c4481906f913349e1a44e4b17a3898811e99a692f94cc5fe8bc34262cd20e8a4c4a9ca415a2ddcdfe57d361a29a6192be6561364ba0e9884a65ea6a7b317fc3457e4a98889a5cafcc50786c4486a9a21b4d41d0654d5a284287026192a2224c63136a795b2998be63b4b28a236829498a84a3a514fd529099789c94b52b1ca9435fe2666f14b1724a98c35aa1ab4b21614b48d154a548ff3122eff25709475f21aa3ac4454a4e3ac3454c1c4a61a24254a2cd154e22859fe8b899a1a8fb34a93fdf289ab47f8d58683390656a1acd2a4ff7ccac9989383a271d23a5755326c54c362218c43b352b132a97cc056a257174249d909246524c62e95c342268b839392268b1175323c80cbda254cb9d0caf95f98c4d338693b27298c4e2f1108186a2695c2c4c52956a3a28a8b8094586a164350947e862948bd14d522f0d95be52f2d)
)
)
)
)
)
(br 106
(br 139
(chk 9 4 2 3 5 17 0x00ff2e49141afc3fcc618d6a5c86f495528f0ad4769292a9ca30cd2e4539331d828ad848a8b364a0a37f99a48972bf11aad80d340de84b4d0f3e8a324295a5a89922a15f92511b010993aa02bf20c9108337a7280a5685a8499c3d5e0d3285fe66c352544d5222250c34514ff4851b014956a1066f11657bfca712b4b4809bd39485fe89a355af921a8895a112a7b4d4625437ca458972632260b2a1264b131a2c808f94450118d1aa35f909133014742d32b4ee6a88b4c2573b11a5ad0cc637a670f5393549c54ad51d1524451a58cb4b987f854bfd1b432c4c63797d99a170f47cc444c837e87ccad1d1032751a0b68198e4e1dc8311a93b1e18d3a8f29e97015a89d848539495355798e864f667018794f4751f4948b1090fd9ca3b13494de8795aa769a9447d4a495f2448b912547d0157be60a0f980a9c36ac41f34f9ca4aa5698894c498a0c14b9a98c8d529f29887fa9f3169c056a3e4b556a1c4c65a23a1055067a56c75398f90f808bdabd0f9590f98ccd0b23a2b60214bbeae51d8fa621030952b4c84c0cde1a68f8db011468fc3480ad4a18814e63eaf1091bd3147d1196ab50e97)
(br 133
(chk 8 3 3 2 7 17 0x1271294758e7ca57132069393a8e8f99590e9cc944990e2a52f21e664c4875ac340ee1dee281ad5338684c6e299c35458891b44e8e848d331e4a43497094c4d8e81a4aa19c89abe50725299a730d2a22bdf3250bf26cb52be4a4bc265620e4cc931bd394bc3459d475f8dec78ecdc25c899ff31028d2e9193a267fdae1a44c95afeaf1313f656bf4bd1d99893a630d1f283a2698ab456c4dafc974c48f86cad1d5a89daa731848bf1a6c71275fa127ccac7cce52f92cb42d5339d89793857a6e49a5e3a12ba795e2557e545134d212f9929630bf1be1acd10a484fe4bae43990d2a52541847454cacea732568337abc3ba1e0f0507b2622c5119a942930e6af6395195849cc6430f)
(br 127
(chk 9 3 2 3 5 14 0x044425af931e12152b5152d388ab5394742b69a1354f66ead4e5f303109263415f8f9534a597f5396cac18b0312db08a1b14af2e68290cae9b0513b95a6a5c53b2345391a43b1c50aa66208fbba2cb5030d74a763cc6229085fcc5214e44c57f2b27a06f53b14bf98c3c2634b5f8486bb3d87ab42b52b285451f662b57cc4c9d9311a74d87a0a29a989433524c9aafc89b4d056389a92f5767aaf15e53ab493089cc6be9094b285419a936bf07d98a564ac859aa42b50b589b4df301181103379e55a1326f548ad1bd4e0e351207215a84c96a2b55d5466e9cc7d0f152569422b56b2d14e4266a037a5afcaf96a732b7c858cb48d08789ab4a908f5fa6456c248982966faec4d4349d7ea7284153219da6ea191d4788ed2d3b2033520254ac29ad4ca5a42b4d1d4389854d0e4eb51525c95a58863ee34b2ba8d4b5275f92f43c8324d2d44d275a92f50cae630d)
(chk 9 4 3 3 5 16 0x01468f92d5796a6993934c9f530af5edf23e56a8398c22680a8492ad5f2236f982815ab5415377cabcd38692e2b4b54452d25d0d83a2c328f91955e4355ac722226689c1d319090f42505088d1e63132221fe3a87c1d01638254ae82a3c92a2680a4ebf2030f23a23e0b479589149c2fc7121e2644d4387a6e9686d4b657310fd95a5c8e8fe43c1c2263692f4b12f370c62fc974598e1c4b54de530f272a392f2d988b1c95090f24b906b50c74ad3646a4ebf26684c3e0f3b869071052868f0d29f25092d3c8f44d0da3898a264d5259da434f8087f15c44cef4787ad44d91b668a128cae041cfa75264c31309b8691280b368ebf0bf52e260a5c4ccd3f91abf9d9131cc8b089a8650a667a8891b3b87ab5f2930d352a625a89aaa52188a0a415f22b5092844948d8789b19a5f1b56a2565f1b5a73186886cc4a509a915215abe4c78084ee931d43d0113bc7aa6f9153b193621f4b4b67699c35210a7a5cac868ff27839212132b404244712e4959dc3355a8b94c352e04dd8eda93c3531263390978684bc3535848a17ca444463e3e46d1317ca84329223ca5e1a08b96cce0e0daa3ad606ad29228a237c8f925e1a445279a93528a92be6822428b28662be60a63c050f2f)
)
)
)
(br 88
(br 127
(chk 9 4 2 3 6 16 0x01178cc452b3e410e47907199a90320c50e328fb4441ab6224ad0f4b5f2cd21e4684ee870f989354e50f2769ccdd4117e345a60a94594f358789dc3e5657d2b4ec87a0cc40fa50d85312a54b2d898ad146d309f372632d25a9acae3e282a515a41a1d2908315e41a54a994caca9a56d104991b4323d2a4b420e8729504a0926a152c5e32fd044e6a96be55a1f28d2852d0a147e6afd0fa5094ea51f2b545e6225242a2281cc5175c8752572918211a6990651926a57ea63178cc749592f8792f4e5178e895a16a18f72956843d273aa6ed14244590e4dcd368a4e1fc4d8fe3da2d273aab6ca31b43444bebf48c88d4653768d5c21d0b5128e95c9c87a33179a843a2f1934d2d23269a5a7ba2869d752d4251911a8c9b4a145d2a2969909daa357879ae95a865f0ee51aa681a4e2874b9591944d2b6b9575461f351614b68f1128ea990344d37aba22a8c756a26aad4752b4e4a1d149312b4a95b2d0ea45c9dcac3da452a213352555abf098c4d2b4eeca0c33b50d654a92b4ed439ac3c3a891429174e52ad31464d91645d062152f50d374b65644d2b8e89b21499545358788326d0eb57c88d21446cdc8bb4c126ad5f9435451a4ac648ba7623c4a531a5aa29da6ca36bad425e9bceca8cad2689a8622e8d9cc3d830d08748405147ce4de84903539948b98e51e06a10ea1b65641a54938c8aed0c8511a3e8de49cad1f6892b25447903519d446926d720649c749c8696ba1e35c598ec358305)
(br 139
(chk 8 3 2 2 6 14 0x009352c74870d343e4a09cdcd43879a72552bf43353598a5b0d10d4ed2a9291d21ca94956a5145797e15f0b5ac349590f1f12b52c965a11392bf531016e8a7d929271d25a97a728e90f0d6988499a57c361ef908c9d4cba0c869bd5e4b45384686f95d1d5f0d10d8ec7c41c95f229a8f29c579bc47a066994634ca350c57a8653a5727474c72511d20d1e2e68357833a9caf20c4e50653e069795395a668f37c64a29723188f145586325c9be571f528a512b43d1d20d4a20d1d7cc940b241a3ca152c650d4993914223cfd2850623c8328672a51a613aa52e54341852dccd311b52c9d43286bbae4cd9cc94579830d47d0f05)
(br 133
(chk 9 3 2 2 6 17 0x01a27f7e83fbf5f28e8771fa8ea4da64c44acfe4ddaf254756a09b5cc84d10fe40e724dc936ba3b250929a29ba4cfe5ccae0a126a5126d74c45f8cd3c13649c366e04f49c35a626cd75a9071bd0d2069b05ccdec74dd26d782821aa3bd9ae7721225252b5d26c78c83f9bc66a32059378bed782869cdd198696a9395cbc10e52a3b377ea1a10995cdc95cb4226f99bc351d5a8b920c5cce50909bc0e9e4d8eed74745859b4dd2f92927689732b11d6089d9f5f30d829034252b0b56b8b54e9530504954a88aa69f1d1823dc36328f20e3985b89a328693914ad11830d272f9419221422a6734b5af053f51d0c7475424756b250e65c8956b8529cc52a0d425acac3e56a8ec4c6b9531903a90d2d4760e07da2ccc94a544db351d2768eaa60a35d1d4ad6a4b4a947491254c18cc34de25699a86d1494a1a0b0d2a42861a8c92b688529cd13244de2563e5432d13a40c6507873dabc2267b5793649c774188f2744cc6f4d9271349c2056a7e90d284deaf1363f5064ec2420f2749ae6562a4f92529aa76a689dcb64a4cc352249c8524e7731c4d91e4650d3daa5038e88c9bc4a90a7ca4d5abf19a8e9310c1295314ac843d94ad10e61cd1e1ae979dc6549b1e4a09bbe60b4907ea132952a9b251295654d92ae43f653319594d1a26392a49c46330f)
(chk 9 3 2 4 6 16 0x0ad11e41d0d50cb296ad42930d99a86436570f1034db4c24a7f56824b4f9dcddfa26e1a25e590cd868fa96a971d0cda7a0d6a18c3fad41469efd0d709b8ead49197c35a6113a5caca59fb1d2b4915f856c74cd11a41cfa3f52a568d76392911f1331e8e97cc45096a25933136b522c9146826da6b529b3550e5e214950ee45ad68f0d87a4c4955a0a556a733b7e84b5ae9ccbd130a7c4e76fd69898cbca123c8340d135aa1c2a53595886c74d726a3e9532ba988cc7483a1b0f99839a972b35c86c3e862572523b1f43606698a53e4a3a568e92f25e9d29e4ce568e9074d52841a95096082554a97cec508599797f1d7cc9468868ced2f1429dcad7212f63ae63a4be4f0703dd34c10c78ecbd1e50c641199ba3d6a2fc8f4e88343d1d25f275c8b8c3c831fd9b0d18e4ed437c8f91f24ac94a12e65608d63cec0dad397cae0e25683cbe322c24d8c783cecab86f2365f2b86b5d260fb2150c294c156d499d9f34740d2f017ccea54bd03a3c647ca429c8f950c1c998f941e763350349e8e2a6a398f3b41c351f21a638639470d0c663c7c24b0d31c1e76434a54ee363e68681b5d0f05)
)
)
)
(br 127
(chk 9 6 3 3 5 17 0x08093190a56a9257170a980be418250d2b2458e29e0651cd6322650945c45d2d46907190a1c5e330f88850b1ca98088d2bc548e70f226d321e44da73d7cb149a820da24ad43358ca5a4b5295363e0af11753b14d1468d1a8b432b48b41c6420ca1c3cd78ca3eb588814e47cd626419270f47d2d7c9271274ada3193e48ba567ccf4959f32d80b346396a819f226e8ba84d32d41ed369e899568aea97315ac46262d52d34e3e426562d45ac0c34d16c720663c252b8c92122e50c648ba423e489a3ea64992751ad4379168380c7418e8756a8284a2e0875695e8f93953926f99b8a19414f4b995a4c8325a9e85765741989319ac4d178788d26221e268fd4d2915e11a41ae4a1abcad285168492914d234c62be529553cac5088798e860ce4894e6323aa18990e21e2c92256a34a14994624ca0d0d07178c8475354c5418992d1172b517135052954e328fb1cf969bf440d4e5ca7a14d4f58aa0973038e847c0c9a935285071731d212062bd166394328649a362e53ce45388d50428e6a9ec7c234da45cde065349390b5c47d2781c763240c304b92860645c674a9291031954a3cc711d60850c0d8a9e8c54aa9c1cd0350e328b047ea6a18f7193aabc53696578548c66f15e8115ea18ca42830c148483286329ea4e5662d432844dd1e57a9a83037aa47b479175393623c7b286863346d1bca11f5260ca11e638cb412ca426d46a7a1ec8cae50627a93a0d5f2b0b4d8e870f688b956c2d48f286af214c61e4e65190e146419268d4751717022e568fd2d274790e4f49b49d352368623c6722d260da8d3985aa1d06173a198c88a0d5ed118a4d89326e56c708331431686398a98c68e95506518bc9d4782a9168357aa60305)
(chk 9 4 2 3 6 16 0x03ec94a9adb1d1299590123a53e02730a939caea618ea2c0454e3b3d496664953d819534a5454f525a1c1428a63c053d998b52b68692cb499a5295a7b0f0919292e6bb4c7ea8a84a4a83a3620ec597833c95434f4d714f1f236929538f91f0116d3352580a7a28daf2f829053f52512e8dab65a03ea528f89a6e4165ec1698830ca46854cc681cbd1e40c056a87095a3b4546a4a0a96691aa28a7d45458ea7b0114646e3aa1c946295e1fb3318cb72b8291f15e9dcae5a27b01878474de94d3c0dea7a7a8e8ec950f0e61cd2f4bcada717084a428ba366d2026ba3495a2e28e8ba574f92bf426f690c682a2f3d50a031d6086520d2b4744444ee5e54c752b92a2643a3c47c056a11eb54051712b47a2f3d8782266f9ba368ba8446a368bc3d5a9329e1bd8a5691b4a52557854c9423e4afd699319688bc9496cc4106af96cad6a0c720ca19ca13251399da5a2126f23d5ea292f2b0369435d9295ed78284cca998b5e1f0b)
)
)
)
)
)
)
)
)
(br 85
(br 107
(br 141
(chk 9 4 3 2 5 19 0x04051f11f4f83886f53d3c8094e5690586d6ea6730bd31e3e928bd48602444bf86b0c2d6a62a705405252b50dad9fea32022b70d618c31168f94ebd2d42167230d739bc35210a78c96a30e6f351165e90d10e27d165393549d6abda9821e26c5434b561d6e2218630d37adc36163f521404899fa80d6dfe1466197e80c3449d2d4057a116bc87929ce75328cc386d6cb7a9b2182a244ee1a435861ecc307956b244e5928f3f61647652594fd3149baaea7c3430e9a0c929d8a7e99b41a98c99dcd62230d01594aba768e9132fc52cdac37ecd496c85ff31061a648d4a9124c5198882d4958294256c95194f82d5924da6b3326ec31392168ea78a344c28d332153f374c855d9aadccd1611695618a949d354dd1915242a2d6b112ae2a6b64d8ad2d2b50a945aaf252ae56cd66f1d15308bac8ee4db0d0a4792522d47058684dc342655256cb48e95b37465354948c9370590b3c539868ea164660a505054b453c6418d1e8fa0b010c947c7421d1dadc4d7a2829bcc452e629ba8250c947fcf44f626504b522d532a6c79889bb1d5a29d138cc448fa6e9291963c166a3149699f132e48e90b014942153926d3761c1482c642a537808c5828c592a32a32b642a514da4a1a9894a224063dde96a3d055152c4ca0ab64b54b330a0dde9699cc5fe678529129c94129e4e49d9e17e9529c4c927ad94e8939d4e0b2b0a4a14b9b1c8ea5a2a67b2123a4f643370bfa9c9e02334486f3058c8bd929792b69bc966b23)
(br 145
(chk 9 4 2 2 5 16 0x009558c2c334e217e7b6292d2fc1e53a509b53e14b8494b2d2fd2b0503dc158f010a14053ecf0cf8eaa48082fce29d2960a2fd2b0bfab8f69d4f58a96be46288fb2e277517c9379f98f1d1f32d809011520bf80af4f663cb6261f2993149daa65f8c563c74b5988d31526693f62dec21521549f217f012557a671135ea3a8299a3e53f484cd629ee7a2a232b0c5ead4a70a9dfc5aa278b5ecf493c1462cb55e93e539ee321ec96cec4aa9455e0a214b15051d0f2388c51c50a9f1195055142a457a23a28af4cf186a511d61a65533f07113e9fa82852a57a13fabaa54162be64b1119a62a2611b0f44d4e2630f42cc5998315f33109931cc598cb44d98b3d464b58889f17e4faf4cf1092951d0a542a3f3f2457b112226389b9a913444bf62888a7e16f992ab43152d2b5f20a561c060a1e4832e4be93f7c98e84a421064692af94867a484c796b1425b3d4752154ad45aab490c162217f1d18e52c1434cc54ea5a5497ef918aad17e4a95a54b3e4aa3)
(br 149
(chk 8 4 2 2 5 17 0x10b4b44de16ff13299a1696be51927e133a3d94a493f31c97a8c75393273118e4b9122a58b411125ea833512a7b7f862d044e682abced351926291ea5d4c17a89254a1316a6af135a084dd31a0a2ea6bf7c818a24d1f814e6a6f947da608bb4a5c54d4796aa29489755e6b09087d4d1eabccc3157a4dcc54b6674d1094bae40b987a3e66a54c44d52a1ed2d2b64aa5c4e61ef92674d2958a266ff98d061619cb912a5ca4c314a5a092238972449479f93e8fb4e0afd11d52829e5c90ad32be0aa585849d1e62b4cbf14f2bec29b91e1268f27d7a5fc2df23e535294869f3134159f25)
(br 133
(chk 9 5 3 3 6 18 0x1531413364e4ee1f350c596a3ac714124cc34a94a0df4d6294122c8924cc39a94b4dd8efd0c5969118ece52129e9ba5a49c51d654a8835a9861f37f55ccf99cb44495761d534186796aad2fc10aadb298a5a9368f0cf56d5e6661cdc5f99e4e445ccc9347aaf4f8889549c153119692911f274c66f3330dfb0d15d8694b4dc3b98e1375fbfd1684987310bfa5c9c84cb44b4cfb3a8ea5ccc2fcc7988aea4ef931d8b417e819367cce5a5ccb92b4c79bd444d66e3dd1c5a8c74a95956d8a5cd0451d1e28f415fd4e222772d48488d049095e47a94f9abc4c2954d4c44d68261cdc67ccc2734d33e6b4f15a4285fd3ccf5cc8345986544854b54d5ac36231908f8299a2829f39818b27299111e6de9f43cb7a5a82a3da64dd4f51c6399c444ce31cbf44cf6b123e6226e9989bbf6ae531ecaf53c27e4e89a5aa5a9e9b926bf01bebad32048344d41629268f014c8b4790b4d53d4188af4939264ce6e96ab5f24dc9ba1a96a644dd2d26eae33bf499ab41cd3e7b05f516968ef0d3e6668f0ee8cc4d9e2b426c83338f690c3c1ee2649906af10590b3c5e8458eec52b52d7ca3d4b25)
(br 137
(chk 9 4 3 3 6 20 0x012d9a896cd52b0d1417ca5ac54647f99e62823f499ac3d3715d4c521a9b15277ca32ad14996a322ef5d30e62232a52253506798a323153544b1e82132c5282c90a598a92a0942c317e44cd45e6ba53852d2d62a6a89a0a7e202894653f2b59246586c711208f29ce3514067e404ad52861c066a4fcc3a0af63a12228c8d84cf49dce44ce1e51a6f352725866b27179a89422845fb1450cd6931d1524fc8b9d899ceeb24ed3528d8e43c956193f1395febac5a989ba971d2b73554d7f3127a2949515752c89b9a7ac51fe9da96c713f62aa64d6b6a5afe63417c896cd49ca7a14b9aafe62f926226aa521461c05531d67bf4475356296a5689fbfe1a4cc2fb337ca1a54c752918a86c84a3a67270a999a4e9acc490a3a5897e4d6133f1322f4ad458b92b4895aa3ed3af8abcc5535949895147cbf6196b0d2627ca424e6a65ac7461a12b5cd4ab91eb596b61a1299cf41475f99cfe6e0a5215f263cc456d7a2f4cd6289fd6e633519254d7a26254a258e90c745e9f223a62d6e433da0851a6aff0ff9fa4cabaa69f825565aecfdfe27e5fdf5870d16f9f953210bf2d5273d95a47aa622cb510f534f4aba6aff17f5f9faf4988a555cc52fe7ec79693126665d865aa833f0f619a21d4b5d14ac30f2b5c5af49fa66044b0dff3f54f16c78c90d12799a122958626a4ac356b3704cd94b130c7786cb423d324b5860ad6aa90b59fc659f11262a0a1a51c0a924f1658682bad1d5f9faf6224444654b28c9d285531d678a93143d922fd27e67a3c244993791ed313f6197e5f53d6297b4113a2992645ab5f325)
(chk 9 4 2 3 6 17 0x023a9abf47ca3a5691f2711d54d057ea4a171a6a62fd496af1f0ad7fa024047127c56e1a8ea7e98bfdfa434b1c653d47c5a98a5caa4202bd2b4a79a8592351929a9fc7d8a2f50d5aa245e93e54d5f27e1a8c851d6d3f8fa5c9b836b1592136b52c485868c563cc4314ff23ebd31d219b8b55c94ea58892947409b98a6f1d24f0d14f3d6294b1109b98a7afd7c823e8ea5136f992880c748697e8f8799bc448897f25099216228e912529ac1194296a52c444fe3e4b64a8cbf50618a9b8c79896b92a33111319fa6aa4a4a8cbf47f571f23e4628da4696b01494cf21e7f97e67a1622495194c48ca631133c87be47cbfdfa6721a7e8426bf252fcfd8e95349423b41b5c7d4f2fccf8882829f3fd8a5ac441fe929dd5263a947fa4a1fa95112c54fbe4d6a361ccc22e1a9890d8e92d569335044cca786ca51d415fa2f42648badb153d25b0513f4d6b6b50aecfc4dd7e6627f2d57c9fa7d6a9b84fd3eafc9d4f0d1334b58a4dca72e54a5766a3fd6b31888fd141889fe4460aa38f852cfcafa7a4369ef913f2953d8289eb15f32747e4b3b)
)
)
)
)
)
(br 95
(br 137
(br 146
(chk 8 4 2 2 6 15 0x0282669523366262a431110ba08a158bf447af46a891608a19fc345498e2333f48c91a7f415e8c133d311aac72baa927e18b3f91af62257d571425c8eec14fe1a2a4889125098247d317e8af26c8f1eca922c38a858a222795ed2df31d2224461a2458e4344fe1b1131e3a8c92145d3f31d0b968c747cc59197a08b4d4fda5c75f2ad1aa67a3245e5a42e8249d3f14210d41926918bd2df222c60aa2c591cac28f0d6789fc34c78e8cf3f6470f)
(br 141
(chk 8 3 3 2 5 12 0x030c54a0290c743157a90c44434911338693b63b543f5522a75f86a06c38e90d2a6c72a4c30854ee1a7b8885058efd315034adff311356a9fa8c98a818771264794e3d8ef1d86b0440d21889fa29e819dc43cee54c761acf1424852b1373562854a4e913361a3353754c9bd7d4e1322648b62c7457e6e4464f454a69e4349893129e6ad53f424f119887b9aa534b07fa9a630f10f9aa3b3761880a3457e6262b3498845a758a153988dcc566cd4bd0afe054243e622573162bf682f9)
(br 96
(chk 7 3 2 2 5 14 0x01363bc4421e40d1e50cd6025c8284c6f99e8b74463a2ae9b9884d9234b1363fb1c5ba3a63c0d2729649d727786b545161a0ef0d88ab486881888d507fa147f639031113547623034d886a428cd5c80c44abc755ec51115ca6a7f89b24448a8448ab426f1d1372b31b15f224caf20c20ca69b1fc6728d8efd)
(br 136
(chk 9 4 3 2 5 16 0x026290a1a56d31116c5206d58e8af6495a56c7f5708b5c8c50cb0d619357f8711d52254a8c318913f8435aa4e95b313151640952b718a408428c68b5e8429229aa2c42d3556c24993167e54a3c6290a4692a334c515845d4c48a3f3f5e8cd2449b30c2673bafa9661a2c6494e61cfe1a23a61cfcad909ec8f88bb3449d9aa72266257c9ad2ca90c329e8a9ac9e1a1468923c9d6294b574afa9623c4e91b0d296c593d14afcf430e629389d6a93f52c8d22d8b358090d0598689d32cd42666e7509d3366b3101fd1b4b4c97d3fd8653b163a28c57662939318e90957457e7ea79ab348ea6223d31a5a455af927a4aaf2808a9519415749ea968ebe44ef0b179895332e80a3a56be4a927651b1c6395b2128a2b67a96c5d8b23061e5e7e2b4957ca06464a94d62e2ba4abe5032a51d4781dd5acd28ca926c6695d9fa06990772566ec345e1acf)
(chk 9 4 2 3 6 15 0x01418ba24a4ac32333c2baa5a2eaf31099c2e7e678b749e3e28b0b45d4b22f5749e6226d175ad8b2d4d447d6b4499e98a470147449ca3c2d5f486c29a849c672d16f4b4d49b16e26cc58ea2f579890f45ca35859f0d087cd63e14ea09179ec064e28281c9e5612295cf535949014f480a7aaf26e42034a76033512a44a3c64cc4578448ea57a7592a12b6c23352b18a5b9233dab8aca529ad2d5d4ac8ba57271294ad3ba5d84296b748d5e1af9153649aa246822972b22f332a63a4254b50616475334f5fe0c6a147e6a23cc5284a0a9248b24284c554b0c12349505aa9a98a14e9150513171724a8a92554262a6a5452b86949586830b9f885256a9d0496a569bc045ea6e5054564c653d15728d8e2452a2028cc7552a1101969374fd469ec7e46146c726a8698e5694148e570b26a62836912d563c7422e9613648d04a5a8e4d692a9958c38686729c33aae519a58eff9889a851cd662a90ee9faa68bc359e5142567a4f4ad9394595c3449e929eac256d535454b95cd411a1ed2d424aca4a858b1d13a66828d3245d74a762822d3566d755a3fc55e9723564a5cd61e14b91c2657310a5cad27628c923491508a148d2703fd1f4b5ae57499a863d2d3f4dc516feb0aa72b98d05f2fd)
)
)
)
)
(br 140
(chk 9 4 3 3 6 19 0x04243ac34c52569b256112818e89da0c143fc5caca9a8eb1d569090ffaba129126c5c93645ed28d828ff62b0498a9e304cf19f4f998cd9f8cd29e4e0b941a2ca73066e29d371111735860ca65615a6b26a94cad9e4dc943163a5751782905848a691d9e9011ad6946c145360ac56085ec14a92149f8bd53a828bd9c1373f2af3382851a7c3356129cd6bda2a7b1f0ff42a0aa2a844260a5890550a547f8a1828ff224af64b1416f4b515515365667cc5fa1374fecf0519ac50af62d149b07b6698b3115e5e95b53c76220bdb395a5089fc458b1d20a8e95a62942cd18a4a9424899f0919a4e92a518fd28cc55eabe4b23037b194f869368485798a5cc1495c358219a4aa6caf2b423a9133467ae69e6295e8b88888af22f4ad10944d8d1e628dc2a60a4a9095ea6c5698a50b344799a51abe4b0b0cda994622c95a9d0b1fe93d6d123f486a0a9a89b62a9c57ccd8240c3369f3349d9e0999ed9a5c9371114f86c2cff988a0c9d314d4a0a663159a93a629ad6e460a3cae4e66a470519b0b4d64b1b1422f3235e891c058a3148515b4c5231fa1a4cd230d646c341ad3e4aa4a8eb15468921acf038cfd7a29c9551e1a2f6467b8884453514d462b68948d0ac5105a9896a6b5b44c7d310f64dc363659ca12151f3143892a254c51c4889ad7a7b33c3dcc48dc35fac3)
(br 134
(chk 9 5 3 3 7 20 0x03f4499074b0b9a9f4b414d520a854193310599c9d2a91099a9f113f506cd08f3f5114192aaf10628e95ccd2a9b04cecf4b7ea9e88ae447847a0ee62dc9b4ecc1a784fa3ec613620d1f73a392709f4da4e5c982a6ccd492424855993cec60d1e0a4acb9aff4796c9466899a7e4e57511305fe15e4dccd5d304a98c93fc9b2be66fd126a987fae44ca6caf99c444ad9e36ad260822c6f4f64d222cf334d84a90d5f2547cdc1de6e24f2d1259390b37488894b57253493cdd5ea30bd39842c151a5b89bced4f858bd548a2c5c27698dce2e4fa8e0890ba4e5725292afc049289e95cdc1527323e2e9506d7c92a4fa9e4e17a49d2d2d05bb5696354cf939531d1339ba970b11653c44214a96798293c157225b534d449537c0a4ca7ccc2dd272b0a98e9331ee2226f3385cc49594ea78d51eec6408b723d8149be59a264a32567b0d52988f09c9949946f911a1272b8ba4a99b055e43ca58182a7afcdf023053199b1c29e6e15f5ae2285cde66b9a7c24d9e4768f2b4dc6c6a842d3526d2280b551e25612d069126d0b2e56e5a505324a92232714e82a6c5394b88a6eff1feb9a6f092a65b9928294d858a749cb926e233f448992dd3522211b4966e6f8596f272346a9258290537a2253a6c2774b4a5376ac2464c84d35119b8b74dd4eff0c27fa0a85a22b9608c14944ecff26ece95add1b04e95a46bfcc96090b8da4b37988ff46d1d4a5351254cd2b20d9a4a85ba228b5cc159f030d603696d0a7720ca627d034cc4960a4de227f911356660d71149616893e54620b253548e993112226a95e7ea0ca789fc7ed69b3d9532a6a5be49693d43e9b4f4c433d0b0cfc0c75473bcdc818de3da6e36c3)
(br 128
(br 97
(chk 8 3 3 3 6 15 0x11d485350d71717a56d6b1463d8f36744a631114d9088988a628ec9419aa5c9e7a9a9514d52126c8eb1531a683c952bda973545e4a0a38f8f98e92b51263271463db16232302f499244fe46850c8d36d5338a9be51d0d7232469bc954624f674c4c526e230312d3e58a989214c66e2428e99a96a34f92a4919455054d495f29693751642267238bb14668f331ad8d50d59bc0c7b4d80ef4f49e83254b4cd096be4c08a677a993f05514ff1f3114c63f1b11f9986b151a0a7a92c5c59efe3d9433547e464d59e27e62fd)
(br 129
(chk 8 3 4 2 5 14 0x091912a0b544ae472506556b3c13b1d7c96e4688f47d112849191f27116939fcb723684a2245a35aa1f3254f51106f8f8d71d23f0908bd0512889f28f5ea44a0836c74a6c8daa45c98a831d19f3d13d506e7238d93149c4c516cf04c56ea5a77679ec8c9ea8a47cde2222e9193a4a942d544491b3e4acd17a4c6822428db54bd17a5b95325918a5b3c3f96ed58e8bd11e9895a4a97a46a2e22b91096a923bf9318886acec4c66f238d8448df2311d4c646f94456e2234f4dd1e9b)
(chk 9 4 3 3 5 19 0x02e54105ccf62e62c9ccd424475056287b28c8b2129095e1eebe8d2133508d98a828fa6c4db15aa0d59898a40c5c3263a7f98abd13d82a62a91aa9fc24849fe9b5bd344fe569a898a7e7b0f72b0a6df61257a764dcd5aa27d9e0952758ad55ea2e5485793784cd482a2e9fb14a95192b08fb567ebd45d6e159a5c752d137317cc9457a3e1aab74953f19af99d85ba9d9f1f33b2bc9b8e9254dcf927e7ca2ecd22eaf628c745d7b31452df29b9891d4b53193c446797a54a56509162564aa2e9a885509ce1209f39a3e6b3146aa859a0bd8ea7ad52a52510a92c7c9523aa15c8c547c8ea22b728536504354bdad953351172b45d5e4d454e6aa0cdd2d13e4acf64e136a5a4e3267b28d8e0de7b2de56d50a348936cf98bf49094e11d4f54eff496563e541141515f2a14c62e2149129d412f25c99aa10b72a59a6a9fb31079539fa96c7c45b16a616ec0be48d214c7039c7527489724d99aa118292a2e3ccc498bf44a9f2579365ea3d262a48f3f537303272e68fa62a09171cd8aff22e63916af112b95188f53c7fc7d5f0ff1cf020a347c14fd54a243f5aa888b72a4c58b8c57fcc43fd054298ec1998793f45e9f341121af898c866f3311182a6256c506b79d4c67a7ec5c58d9a9d91d7cc96471b)
)
)
(chk 8 5 2 2 4 15 0x0414ff45c44c444f87b4ddac888f6a343c7ca0a0bdb0a5b0943d05475aa3369a28a4daa29bc253d025696f984cc4a6a6661c75fa33430d46669369f07ca85512f61298a831d2625ba830f928425f273131255fac312aaf26c4749f4d98651cfe23231aa608d59a9510c1a6be63a4fd37182d58489b30e4298882a469f16b5260a988b791c764b0310524261a96ff4c53e30caf40d9229e9da6d5b4c61e2829399b054c4a0be6571b)
)
)
)
)
(br 92
(br 103
(chk 8 4 3 3 6 16 0x030d254dc848e823b2554916938d9061aa4ddfcb791cac0dad36aa0a8e90647c5c92891a325bab3258ec0c0ee85a3cb799a76202ab8e6360775697b8ea3d3b30c37982516229291108b20d1e4dcccc3083acc9672254b530d3e0ee4fccc4fc955b0b23a859868881cccd1e45c6e6e5a53724c478a7dac3f03794a0a8f699061be1623c8542d36d511e11a82a3d6a51c931bd0f6ab042167722f69698778790b96a32ad1a6819264193656adc9684291ea92dd1949e0a24d21126a3cde3b1b95c3445daa8e834e53038488f4941c55f69847ad633031254b6ce8ec844f4cd2b6464865a47a331788847ccc6b4944651f177e92d0ad43da72908f6a9452d6c39b933879172c65a129b591e85b552b3913623e524aabe4a52b8786ac2e5b252b26abf411f595ad6a30cb596abf1123a95c6e1b13)
(chk 9 5 4 3 5 18 0x1171bc7fa16b5946339fc4cd417fa1688a5c809fa8786d21486b04893f87e97a85a14869fa85a552e7729e0ff118993f80813d124252e538681fe126781a6c356d614e7e1dc673fcac339460ce51ad4ee4d848e02d50c1a88c2ff1fab3c141250d6a9fe82905355173ba8d114bc7c122fd89a1a4ec12b2b40e128ec4c2632b29f0b37889475270d097818de49917016a8929fa40cac37c7c1846f6a9fa45a5c2052586b043f5258f916a58290d414126a6a731d23f0586b0444d1f5ebf5fe27e81c043552515d5052545af4a99fc4c8988ebfc9fc4d6a13b9fc4c2d66eff45c3423aff86c7e228f23e46a0247840a4a88ad48d86849a846d0a68925c3f92189829a24978691e8b6aa9c08199e22974284488948c3f6ad5c889094463a9ca8c88a1e7fc6e3e4f45f58a6093d4951d4b44958a96a6248d2d22cce474c5519fe7e1792633f4854a5a98b1d4b5fe13d5ec75258fc450f8988d47d134f48fc5c8e94a4d92f2107f33a268fc0c354ee27c56d124ba46778fa8c9289b2d46aa344dc153ec18088ba7e4a88ba0c419171d4058a508a187c4c48c3f12315c4eae2027751a371f08725ca589a17317e860c0c1dd8313087dae268594c415114fa1e5ae9e08db5cdc495130545c8cc454e29d118995b30426e9b118fc6cada7e818fe25c69b04ff3b8971aa4ac04751ae26a386b0c2f4c2152d514b4f379254467e185fe20282a5c5162e7fa228294a8915144aa452a048d8f82257b0515352e3a2334f496164cc9382c348ea069f8fd06d2151653e4b0d8588b7f84fd25858e28b426231310537a071f478ad49481a9490a1a80a46d54154eb7)
)
(br 86
(chk 9 4 3 2 5 16 0x039ccd0328c8343d173fd2d19a299464d6068e93126a84a3a23b0992be446c46468b8fd4d54d7f91b96c7c48d1b7f92b8587fa9d254de231923e20d35a9883a3a3a276f937a1609e41c5d0b0993fc44cd9691f2dca39186f8c84190e45a4637be61e48d454d52d4648c94f117fc4c5187f13164c7c88a8f374ae064ad1f122958a33b94e7321e4614c8da8e8cc0c7c892be49294ad59892b47e3a4fe13234d8a52449b0bd4b69e26f538fc448cc5c518fe4d88b5bc8c9192352e6af98992d28cb2a8a8e9f3130b728e9a8dc8dff0108f9e5aa85a221b44591146a9c5ea3d4a44c4d24286a22d54d89909a690ce8c91926a6c3389a86a3c7e8b52651788c4dfe11748e56771aaa7092c75270a38b91788a3b135e89196ed55382f4da45c449547a448e91a1e444666a59dd3917a1de23130bd3b829cdc854f92a8f348e6ff23e899030771bcf29fa272313f1125c1dcda49a228f6a935267394744353e6397b117fa6e02d313e4652314a45cff8c8679a9a6779581dd2e418fd4a942cd03f9dc856392aa50cd4758e4aa46260f995c0ca50ea66a06529dc9527d1e1dc8db1c4ada69f24a9511b638ee4ac8d36cf)
(br 98
(br 91
(chk 7 5 2 2 4 11 0x01fc958ea892148d21d01296296724399a80cb48891a7fc642bcff14246a1e46112a123446b3446a5a87a468708940622ff466262267e8daaf19a81c14449237ebfe56832924c87c90f85a23330998fc8d03928ff0572351121e3f234187cabc9da3b1f2972311d4cbfc91a5a92c3e262231340c495054463e84a27230c288bfe029b)
(br 97
(chk 9 4 2 2 6 18 0x0889ab331aa40d338ed3d3745c57d4fadc6c23653a7c3c998679ba367ec052308ea5c7b43e2219dfb191031189193f5b1f88ca475b3d840454a0311496d75b48c829199ca4a0b6233ff1624b1d282f92c71145e6607e2dd6e46a30b62821f2fd4963a82a227fccc6aa4a888f97ec8eb67b3b822e0f7ea7e24a7927a92a3a80850a7e62fd14b8bce44fa3a84a973f3bc8ca610e4fbe47b18cff56c1ee029c888911204a5265f27fc05354e6b6778dc7c0878fc8d0b2989a9fa88be4ff4644dd1142d3e87c3444c763624629888a7e371f6a87cc6ca72467f13e7709f1fd0f226370d4c82067f4cc6e021aa54c451b0fe750de445fe3fc04f60f7113f43566ea787727e3681c050b33a6c8fa161364f1fa3f19745e9723466ae4650b3383f5399988c93d2357c7ca73da0c50523278d34b54148cfe8794743c98942087299129d6488387be4b5c351d14f26ed68ba3a91917016a87f2bc9727e263537c8f9918a8d5c6725e2f3d17a4bc6425ca620d013d899be4ce9b0ca8ca2dfa0da3890246a0c97139aba3aa72021024fcf69720c8553bfc4387b2149753899a1d071f2029ea3a2043da3499359120b233c75014d94b4843f08b3293667419fc5e9024a87b071254a6f948c8b4648941abe22022aa49bbe5238e865809fd4626e7fa3a7f1fe8e90fa9a9e3713)
(br 105
(chk 9 4 3 3 5 15 0x0202fd2467cc94c115791a231f23a7c87cbf64688a9c6b27685a22415174454e0d5a7c046f0f948d11aba9c495119d89e85a3e268716a8490d609fa7c909405193488ea62a093486a6b1126698bf44f8c2848c19aa8281a3c4c9ce3e1bc4ca9e8ca3c4b5012a51e8789bfc1f8f6438ce2729599cfe8886122c7ca068c92d3f5921fef94748ec0efb132225e9fe81c7c8ca272b4784f4c10ff2533be445d23474ca19d2a40bf5111059587f1cc81236af1f08eb060b191f28f53a9412d0a0fe6f44cf62a52e4790952827c7f4feff0114f139184ce4b1d4349f8deafc4c1be9e9fcac3dc8c27c8099e7691c3c44e022a63a4093e4e4fd87a3df24344963a23e771f1472764a6ac060a21e3391e84cdc2f66605ec753e8f9d91d91a131f04057a40df4fe33a3e5f51f138891914d86934468de4148d485330144c2f5418087ca1a3aa3c6748411b4b40ca94793b33ad5092666e2d446a662711019d8e4aa65338993b48d1d8fbf5fe9b)
(chk 9 4 2 3 6 17 0x0793351910151c8c7fa0623a9f51c19c9dc6d3f0321b0b09f2bd198dc8e6e9b0f6419369ca627f884c050f15e84a4b1d1faff1461851751446a6e4ec255e42484c150e0a6f96688ecc52d7fa0c7fa0a84905494d519b11aba6e462644d89966be487d4d0505260a96cce02ff27287cee371f0cd8f888a3b391f2cd21ea53fe660738f94c55e3e7b46e464648ca7691a373720a8da468bc7c4c51146e3aff81a9c4ee0a20a534c5190af80845a135d29ccd4ee0a4064a7b919198586745d01246fd7f854e3a7fccd178dcac538809fa57d044481aa64a74dc75aa504234ca4db54a994ca2d5d1d27287a82fd277257c8449aa834649b91a1604d94cea23b574194e33bf5fe54d0151d1d24a3054b4187c93560db53f9c89b27f25264a722e3a4753180d042993245cb51909ba59168cc8e224b50f475470671fd32ff139405194dcc26b07ed05357fa1ea722e3629444abc9c8de3e55e7f9118ca0d4713)
)
)
)
(chk 8 4 2 2 6 17 0x00ff8f99a62c7fcaf27231fe1f28ecccff48d3648d258cc6c2ee8fa2f3526ed68dc4c1ed1b91a26fd0c72944187fb1c974da331f3d84dc14d5234bd53cce12560c75114dd17818bf87fa96f6671a73dc7e460d3c753d4d54a1836b5e87b86c443796b3fa462d73587b562623e8ba9f27464476be2969e414ff4463e159a8c151d4461a9b1aa23f1186a7a7f9378ec4e36435172468ba371f7eb0c4ad136092b1fa22daa9fc8c89a56939138790d4f92731e7e1230f475436b2983fa448b0caa13380a73f8289b48d8e24542d53f50a18689a3ed53f52a21a8fb54fd4685308fa4a8533a6d6ad304fb55228f13a3f51d4091a1f248c4c8f47516b7)
)
)
)
)
)
(br 97
(br 133
(br 107
(chk 9 4 3 3 6 20 0x0119a6c448881acb544a944db04718caf417e52a129d1e4a14c97244457509978ee3f8951dd3ea7b4c9b2464f88b27d32bf5e903484bd1474db048191640e6e5cc456b250c792931494c7888bf26ca57ccb4136b53064a6289ac649acc4abc942963292a62c715b5e99f3788c7447460c666a96c6c526465294f1215cdd51d1434fa0d82142a19a28b27c9b26a9ca872313e22c7f1dd36a513e0b5aba7d4313f37136b1cbe46116638ef2f52a6431d0318e37a7d3627c4d93a934a89f4184fc848347572c192c144f98a25ab99098e2fc9717e4fb15f2273294b4ac97f23077172a7a2e422e5a32f1395ca7c4f923a4a9f1b1261725ed851b4fc9c5265ec78284fa9e45c84c7173118ec1c1f263a94b9828a129ea5698b926aa52a4cf878d115335252f95f88d236994744aca426b29a59355063623aff26b291171b0ea46b1e1e222953151b96aa4a1850c3e6a8d9250ca951dd8ea52e66227cb914249d475bd7e085a4af573254751b1522a4a57cca434e5ec783898a5aff33c459fe508bd5cafe26fd19e4b94fad88724d3727d823042665a92d1d4f0b94b93e67c9c535254e53f3713909d4c4c92d5332da382d6222d5829f9b9474de9f7f298252474dd6a4a52e9912e98bf4588b94f9365ab065e56cb5ab2a6cbc2d5638ca5a4a565a8a9b3325e097bd9272f829338c9174f19527cbf2d4bd96d1e0e2969f26c8b17a4d962136b127cdf0511613ec129696a6e7f22ed6b516a45b241bc9b4f88545afe370d)
(br 131
(chk 9 4 4 3 6 17 0x026d394bcfd1391271d21e0abd1165263a4ba23211a653e52a389b22c4d87745cbd2224e97136cf51e3b0d21a0a92990ac710d51c9129a1c931dc56cee8b698214b5174ee36c353117a459643b8774d9525ea452e53c3784dab70d2f52f1d9bcfc828b73f61a23aa923a2dc8546553052c298bf415cb78e821da645c15959c887a3c367e22c9c9fb0d67a0c26691e3d2f9085b6b3211414ba6f1d9f8b0c864e8893f7e8256325ac444ba4e475339fc161a0ee971c57a9f0af8e9924760a117373f43f68e3f67220a9764cbc8ca5a11626e066eaf8686f08b1bccf393240b2d19dc8b504eaaf7c89732449ec28dc143f5255c4bd919925051b50e0af92665360a93a5a7e90537c34828a3a621be9a4d86cdd3e4351913906d1f8ee389029f29853159392df5b44d1d4651622286cb4244751be1b190549166f8e9224ac15369712e48887519163b8d6d30b597b2d536228686b82a3222d1326cb5a7e3b379fb1420cf99687c84cc8c8396a842e64a9fa5ed37e92d8c832923371654298b19062cfc62cbe72d38683298e6b20d3f11b2e50d9386f4bd3f50d0d20ec69f82b4424e524354d8c945045a6496d05f33117a7cc940cd4ca0df3114645189988c849692d8ccfc5e96b12e488a93349741a64bd96a6f0da3894a6f05223194c4c50ada0b195267ebd13fad8c588a63210b4a336b9f8a2a7e8b9b8a2cde8f0d8e90d10554902265294152a264a386cfd9226ef928a5ea4e262b5274bd7ccb4429a2232a4d8d3a27f212a5275cc143264e51d438d972fd2324089fc149749d728da6f1d19a938164851d1fa6f2526698a3a58d338289fd9466d154928f59969479282b90c378571bc868528ea325e6e5253720c6f93c353ebf)
(br 137
(chk 8 4 3 2 5 18 0x123091989425d4ea5ea2e111429ff4152e6a2de8a296d52baa5a2c7cc5e4abf13621d174182dd7f4b48daa5ac40c95572464597cbda293f7fb1424b177e83f8eb235ea82b9131a2cdc9299a1355ea46231913f22cb55b845afca1dc66f0d1357e8b2a6afd4693124ab72f4a56984ebf65a9b9350a64596e51b4d3786891867cb52341bf456d4b28b371ab3f69851a24a14fc9796c357234c4b8346b30d4465a91a822232d9bcfc41a2eaf628c52f4b98cce492a1a3a8c125e52444fd294d54957a6784e972a92f498c4452ed228aa5c466e52e7f0d5f90d09ba2e1a54a6486c5c2257e27ea322d2ebd62c74458475214de9e8c97c4cbfd2e1aa7ea2c7c947175788b1f2284af28e1ad54742a47d1dc958682552f0d94c4409697549451d5357c91691bf57ec9)
(chk 9 4 4 3 5 18 0x04fc4393e4fe864658b0d1523fa5267886c953282982d1087888b93fc875196e17b114b44253f0507ea64a51d49d4a4cf509438289933c5cc1482983370fd415174f2f61f25688850b96a9fa4c96e51a85052d4828a38ca5c1055c9bd6e344fe2525ea0ab94ba441d50a4e8758c91b2de0a46d6a0ea37a8c1bd16b762c743b82551b1924a5cad5052d85cad460932a19b8de9f1474b821c7f416733f2988b678c52e468973054f94f22c2da7d6e8386a6c5c902668f94a5318ba0619b4316fa1a74b94f96f46d3718b4d1f317236409113e686bda391b2e52920c445328ba5331142cf8787e9aa106997c92e531251be0aa3117a19371b1358282df434cc951b5c459d6f27a59279fa7c4c69e29f338296b2cf4d4c69629690d9cb394b53d6f4d4467e5ae371d242285216aa364cc0d5b0d256f27475110992de7f294c51ba5b24b393f5ba374705868a98d0e228b931a5a3693933286f9146a1cfd31649672ee28b6b2dc516d6a3b3be43f533430589364a9464fbf5328bcc4122538897b3fa3cb451850cfc40a7f4d8ea8ea18999326b20c5653268cb468d1c0d651daee213e45dad2e988a36784edac4ea8e7f1d262c929729888a594c67d149897aa6d1e4a132912d693af427d365254f67a631d1457c9a347262c98dcde1a2529896b0d3142e647050c986a524cd23153298290d45d0c91d6c4f90d8e91d9184de7f1d26f0d2889f0a1cfcee3c8ce9748c5c91d40a46a35e89f67a53110b982a220af674dd4391a5267c940bda6a24cf9a864d3e0a53d4786c6e32bf)
)
)
)
(br 141
(br 107
(chk 9 3 2 4 5 19 0x00bd2d4a37fcb448d7a43ca544d3748e424dd238188d0a54ca3289af4c713754c865a0a352a341ee9abf4b48c87b5f94abd08952ad487a6f319ac449b937a1a4e0914f9476f49e6a14a999694114abd15b1cede93cd4b7c849ac0d8a13790a8cc149d7213a9f29a43e875340e7a52c42a06344c740cf74da482f51a732b6c550c5e94663d24b7c84a494e4d91637a4263ce4a1a8327809034f53514b2fd234288520dd427c52b448b51b1467a464e46897ea1c8d0b498c9412932d4f49b17a53e42a4ce45ec9e0f0509bc849ca06a1ddd6b14b566d6a1d241368587959a5a4ead836ad6cf9ba8613656546cf5fcd4ada869b9394dec72382c9462a7a18b8718a3157a732830325a29646a9153adc9c247052fcb55eaa68192760d2e021e4549214da948d206c5207119894b146a917ec517f11898b5304c741462a22b6a0b219b949928a0aa7319ac7429654c3d2d282d12f5fe43c46a5abd8e93d5bca72de7fd3c9e97b5b50d2f52e0a21592098c4d164f9bc3d9170f12d49e0a88894a2d7abfa9887b052d2955b2fc5097f13127829055fc945bd2a55d1d5080bf5745aa4a127d7f319abf44bd4e3f952a99164f54f2274b1370f5a89b2969aa62991eca35f8448f6c52d54d6488b10e5ca74a5a5e5deb62466e5fa7c64a6ab108733ed65354f97aa6a308953c49d354eb04a65dcb5cdeb6a711a5a9073784499f592fe6a97a6e0a29ea329c9f11629b19137935448b4689b40c8b5349f5acdc22e6ea789b2247ba6aa698afe230d)
(br 137
(chk 8 4 2 3 6 16 0x0a1a5a5f98abd098d0498a864597f3554e1efd04590eb562828a8b86cdd414840ef91a5c957e2fc86cdc335ab41809419c85fd04a996a5fa630d136668fd22d42354896287e99f530894ca2c33ea6cd5fcd61ef912552d0f5fca43e57e8688693162aa6b51f25e87767afe0231673110cf57d2d3f50f24288a1ab55c890aa4bd066a2c5ad4e6292be445a621531febf31a5898a2e6f0d0656a6abcc697035f84dad4214a9152a29d51681afca58f95052dafa1eb71169aabeaf21e3e6a681a9c22d033e57ebd62c747f92126288c351da998e54a0615f539ec3f5357ca1c53c0c43a2d8a48498c0c2655fa9c3454daa7e90d4d49abf4eaf94a57ec9)
(br 131
(chk 9 3 3 2 5 20 0x02028683ea7e5a26d4387afc1d57e4c53962b242f53e64ad45c6d6adabe2555f344c9a794f242a4ab7599982a60264d3ca4886d7ea35910dacd344350e53cc9afb166e53d4913790d668625a86b368a4367a325375149bb449f09bc353e3dd6d439395f12a50837c34b752543318a152ae4486bec59cc14639a256d5faca864f83f52750d3782b4457e0ac50c5829fa96c3cb518ac92d6939524d898cdd4345afdf2415455c4284bf4d98aa19f30f18a7cce4c990a07410bf50d21a0a728790d1ec9ca875f43c999192b34193afe0b5304354264cdc4e69f0f62866952a1cb41469f39c957f472625393124293a865ecf5aa9695933e4a2e4bd09b80a924e68b21292a292d49d42d114a9094568d0c99a7a9c93990b160a4dc3154b39524414cd5f98b4516e5489f628c55ec9450d31285a32d7c893a83191a3314f496862aa6a109b4f916a9afe625154792be5fb232465f8b94da862fc5fbe68e27a0c757e92a991705a7ae4504a67cb45318789ec167264ca4818a64d8a9c145315b82c8480e2cb507eaa539a489b22d0190a85035c87cde427e0a2d5f2a1137035f89b304538909e57ea09fa2fdf3570a72fe033753c7ea83539884de1c22cde9d06f31ed64996e4fc150f2d49baa698a4ebf8694f2b737514a0a730515b16a5fd1464d366e9ca62f9139ada7a98d4c87ad609b4f95f370a70f5096a6359254d315fc341f29b91c0d8b1d)
(br 143
(chk 9 4 2 3 5 19 0x0324a9a869ba82a49f293c144164281d1456527829425854f648c0c14c1a2c3427e0b253f44c4ee4da064c452a627ca840e536b54f88d026f5b3bdbc9b2a642a54c4929252db415260a2835f9ba9af940e02284f99c97f50cafa7d4b4dd036493116e4c53e9b87b140c5a697a9f888379dcb711a54cc75396e4dc0454d7a3791a5288d2d82d8733791a52dc54e31cb7234a51fc6f2a5369f8283e5365294e9ca4426c26d416094b718292d7ca7d421599aa1a7ebe5311353c8afb1e0a4d6229b87b4488a520b76888d075b8d6cee435032a5369f1821dc9b90aa701828829ab013f482c352950886a069b20286a7d6a14d4d93f054a4a6d4e1eb907740c9b0b651a7e0a1dc404b69f88825a867f13d0328c948cd9a9438682992e02770c52bea3ac9059394d525593fe5a5645358e4a4b5257e8519d42da666a9f20209f954fa2251a6df20a726ca32d69a9a81e69a7ea7ebe14cfda9be52913ea9c46621f2c943d012544f1f256d4656d31809dcf6bf)
(br 95
(chk 9 4 3 2 5 14 0x15b50c7ea6a4290562a631740c45df21cd4382a7c628c51277ca85357ed1c98c3c3996e4d95223a4ec9c26aa49b7c891cde0608d53dab4b8b9fa137330a5d6e4ef911da0a4293c8c9093691cb428eb21329da299a2663a565271213cc764737628485ab2319a62cdc8199a136f940d8a3362e793f66301080c15a25ea42938ad93f052b60bda2b166a81c451231482d25211363b91688905495473728e64a43430b550d0b359190f0fda395387a43432859e26acd314fd98c6499a5a28f0f7ca628b8536028eb3c3f4af285019694ef94c4a61f3472669891a51e1e8b40d3645d0512dafbe47c87ca45318bd8c535331a2a6cc4bfcd62ea9c3c8c9a29ad1c538f64b5f298b268609fb5c44d5101445371d10a3b8773453e17a9f8889aa2c1dede26ebf818eb3c9389f628c522d424d89f22c9b2a54627ca7a3a54a2d32f92be8ea2268cc66f0d)
(chk 9 4 2 4 5 19 0x082a8413f0507fa7e0b3568a43191053fd2326222c9f91b16924e4a990c048796a57e0a88c341f22964254c143e58ab540e021218098b054a5118c8f911a089122c1afdad72285a30515fb5972b511148c661a1f2d1131909f2c5060ae4d18296b116c58ec361f4f09b0b6a5b147c94aa180826ebea5dacd1869051fa2843f4f2538bc044da2eb5c3486d4e1e57d0f52c2a62e1e4fd49ca681c05924847fc0c82c34316629494e32304f92b30504954b694c4afd362ea4aa67c8afac31728af92734b26d4927254c860a263454152129690cf449e2efd649053443362e6a97a90cf49ea4efd49647010c59c85ed4cc74860248cbbbfd5f4f84fb14fd6489abfe1f1911a1035f52c989f2c56488d325358c84faa664be43f69e9ea6a68c5e1f0da18fd414628c58e844ae4d14fc34143054fa722233962a1b1913e12b2127d0d52e32c9ada9c6aa062db5953418cc727d425ac745e88567a9a4896b60c145ac461a10d88a34a10cd2a60250892a850d4f86f4be1f05688978eaa32146710a8293227ad52151a5ad6a9f16a7f2628894a2234d3e50b0f6283e58b27d36475454966213e9b628a6a4b23a18476632123af9053c2c8d3d50a070110f24d590ee31c04d12b687aa28d82849d3560c14609131d0c5346bef95085350cc564c34978a1b04c5828c991c654f37)
)
)
)
)
)
(br 77
(br 129
(chk 9 5 3 3 5 16 0x0285010b53e4b9172a6c063ac11216b97e518a36296a27ed32d4c5146b918b59daf232fe3b2517752e7e1012fc649bd1e9e23a28c7b62c648cad5fe40463b5d3e13762b5d2526691c044ce4648e971d5fc442433728226b090a3ace2d4d2866f2309bc8d4655e971f8094b89b541aa1ff4b475397cb15198f888c75395ee2644d8b80adc29a4f6a24768a11da8a8af99cd7ca8a9b679189ea67011319e963a2a9af90d72ae9f91a9f111119b93717298a7e462469f8cd1c4dd7ea3ca46b8d52e53131d3e89c76f7071aac997b17b0bf4788a7292cdd4614d4a44fe4b5f5fc753923f1951d6e5ee0f0d2c698891a7cc562e0e6882f58b078885cc744e9096a9728d1115cad42471d62a860220ed54d4253375cad48e821d72d5446963553ed386cbc1fe6e5f89ba3f2f2de964650d21b634f89fa32122b70d53d848a7d6f4b29b2f8fb1416f0d4669abf8e862a9f0d9c84fb1d0d0a77f93e0ff33e2e7e1fe7b8f82f46fc5a4a679b93f86b0417bc2d35fe2477b92a72a324624737bdc45af05)
(br 137
(chk 9 4 3 3 5 16 0x048e22cd048a547598a469abf46997aa1a6250c94142d51ab3549498bf5162828887c4c5ab4b9fafc4a5116a86acc45bd2c8c94291495fab90fd2768a1ec43d14912e622444a5c8daa52e6e4fdfec5125088e3d7e948ee7b1169496ab7a5c3428531297234ddf28c89d1faad99e8388a520f991923a0a6a5ebf5fe19e6ac8c21c48b3dfa5ec4572284ff44488cb537069b04cf94851b4e22b98682467e8fb4c2fc64b5892d04a169be4a29726aab72362ce44e8cf5c97e9a84b6928cae47f8bf25e7ec55e8ff1fe9933c5bd8a15b5c5511ecb2c59faf44b5372d44cc8d8a3157267c862216e4ca24a1142fd13a94c949095f2f53a4c533297117f91141e6ec57c86328c88a4a6ab14b5afc22d7eb7868bd23233e6250bf469c358f1d23eafade7f99e16a679427ba595f15155e22839ab370973dd2ef60f6a1a0ebd3f469c34a1334b529666b54ee262a9295234346294a2fcb55495b9ca8c15b54fd17248cb5cdd7f070977fa1ab74584a9328e97a6ab4ca163c045ad1d839824066a24698be462c747c891d949504cd2e63356884c5f2631317ca7a99629232fcc55ebfcc70852a63a5e90eb97e867c764a33cf90a19ca4a8ea6ec10ff7ea3a4764a7b1ff431fe9498e45ade1b0f)
(br 145
(chk 9 4 4 2 6 17 0x027d1c5fb3c2fe8f114e4263437e85ed0cc588c3c9ba1ea1c1407b8e9478b21221e2251943a5af67e3fc4fa7292d0c7b0f71d1feb70ff8ea8df24166a26a4c96e4251152ec69f4e4638b98295950e222749f4147ea0ac7a5c3da31f1452f494b35258889503e96e9f63d8e0a4e5fe2127ec7414f1d5167f111faff27c90add8a2dc7f9631675cc767efd1314fe8e52e3b115fc644bd2143eb2848cf0975cb55111a2999b9110f925cced50c2a33f57e12ed528dfe1a290dcc345ff435b850bfcb50cd7ca429ab5430b04fd052c14c52d4b93f4c266add3e1114e58a65304629a2549052d51d608c151bfc56d3923ac190ae4fd02f66ea1c84a13e52ed53b83f4cd6896e28cb75c94b1f0838294a6a99b37066a6a7987d0ca163c0498a02405434c58e27e6e16b291054054a43c288cb691dd7a50b1e4a052bfe0292af431c9d8085297ac70cf07c9e63a764a57457dfe63a52bd08d4e58e90a76324dc9d9ec144fa6225c9f9b9054c41de970163c75821fe770a4c15fec751862a7c809254048d5e95d4e60ac70a992a332988b5c21e6bc45019690917aa1a7b012a5aa15b9ec453109745c063a0ef5b29b8b4dd4323345828b92f462952d54f8d756c8798a6bdec43ebe4dd2504ec767aa0a4a988829666f8f50d7e8b2b68f9dc6694a7e8a7214a94b5aa9f7c86b85fb553e5c87c829724152e0f2bf7c95259d7a3e6526bdee9220a5ea5a10a46af705a4ae44149e4fb5ccd3f58f07)
(br 161
(chk 7 4 3 3 5 14 0x01f33f41462d2f45a7e5f0d7416d71f1f214b5c9af113e56a21b712f63221b5f23297d2d0723e4feb297e2d3782a7c8289e4b91911a96c344353f0568937839aecf10d6a90d4644650d4f925b5d1c8ca6ed78889f82afc5ae7eb3897e2e0a4b50551d2f86896a9a7c88782dae6f0f15d889116897a11b112850f869aac71059c96a5f8b4d1d3912e96c04d78887c9829b85b5b97e9f8f8809aeb5cb61eff)
(br 131
(chk 7 5 2 2 4 13 0x09f0bf27d7b4735c2a53e4ba726bc842fa6e678834f85ac9b8becda2d1cd75fc34a3c3c9ea4a67a3e8790d96be44b96e33e6e6384357e5c98f774fa02137acdad0d8798b4367305111a398e5e829f2d6ad1ccf43e1a4b54190815347b394298cfc51d9e98ac70d4857e2fd0f17e5096b6b25dae43487b5e73292028297b5e981335398693e1214060a97c598e524c54361f2f)
(br 153
(chk 9 3 4 3 6 17 0x00df1dafa5e1465b8b75cc760b0d13982a6a8e91d63c648ea72ff15f2d32f27e2531d4e57268c1403bb060a5aca63b4b12962d7268cb61a51c60a227ecbc9fadc20e2282b448690d82886cbd3f88b163215c2e5aa9709c92f057fadc5194e086c752ea3378ae146977f9dc3e906869393550d495a650b1c88a3a63c660251cbd143253144458f01222ff1a22328b31d3f4748ec954d5bc361f4f282b58a32dcc70ee0f65b9ab5f63c0463a7e0a2024fc152d7c8a6c34f91f263d6c2dc9f62a022e58f6b8e825cb7869ab5b23b8b23ac3a7c4769669b1e5e2dca329c7703d96e5194a41c060a96b1c4c5352d6ae1a34b5ba7dfe3444151d8698e88ade1f1f0b3a236b3fd464463216b8c99e8fc442e53f0520b0f3fda2474ff1395351d20b256089cc851d6a99c7fa8c9696a51c46020918285aa5e3a474f962a026f23f110b5a5d4f37d1ccf05ac752e628c125e029cbfe1b370c543e228282dd8ab1a7d0f4763e26f05252b593f53cb94c537a38518f6bd4d63a4fc444c6228e9054753a22262c6b5e9433f94bf632474fd43d2518bb3dac2449f889fe82a1e535674c5114963ab708b1d68e167a2cfc8b62e3aa386816f8f7fd6c829aa88cdc436622dd0d3f52e8b1aa86a629f80afc4dcff31e2221f1d23a37b045acc194846af58f1123a294b530414b1d2d6f73188bfcce4742f58e4bc44ff21e475494858301978b3a1e14b3f8ca632912d33a3e87bfdfa0fa7ea22d30928899f194b4a5c3e1a4bd7757c97222486025c425e5b8b86a3e2633f22e6eff0a5254a1968a58ca4acf0ff2350d112572062292afd46d7)
(chk 7 4 2 2 5 11 0x01113553e531a218e6abfe6231ca647452acf050d125cee1a2a563bfcf69fc7c0b88cce418ec122cc586c769e4642e4976a9830d9b841535249fb0d1823069253c65370c79531db4c95ae292ff434d507b6b83dbfe1a88b1e3f2f)
)
)
)
)
)
)
(br 69
(br 107
(chk 9 3 3 3 5 17 0x01738c8a556e4a869254ccbc4955f2fcff3585fc247cbf4ffa590f09baa64a25e322d5311065fc94c54cc4417ea95c88c99e98d4e3a7ca527fbf4ce042c96d663c45192324269729222ffa191d4450f3f48ea232501743d324b6230d27e27ea57ec665e17cbf3f418d4a56d374bcbe21a5c902895fc452916a849fa86b3c5093e67be40ee2fb4c8d2fd375acd6a1bfd465050f0a317e3897a4bcb45ec9572464b55dc858698f112325aa1a92ca60f330b92d8bfc6435cce22084c767f2983807113e0ed3282bf9f9ae4aa5a6f0304ba6252d04a194696cd4bd1a64355254d7ef90ff339469a8772fdf254d7a2f572464a163c75fa43418e9917ea369be64a0bf5b4dc20d4a4a8fd4349525a8ead532436525ed7aff052912a940d6a7f1fe40a1a4749bb14fd4943dc35324dd0d3fd7a2f57294afe222633d18f250b9b58b954c7cd6e7e63c752d0bf8e8bf5c98f1116a8eca60f13)
(br 131
(chk 9 4 3 2 6 18 0x05fd6c5857e4bdac7ca82868c582c851920aa4a427c85fc66a6077ada5e5f010972f9115f97b5166e8c8549a311088aa66f0d3f488c649bbe507470a9ae50d5160a28b118c9453f68253e6f39119a3ad64657e978d5444a9c14f941c3c988fd3e89f404fd5c9013b945263534dca2a327ea029be2d7e0f9b8a7c5fc3d01508d11aa82aa452a0a32adc66a0b1904ebe54d415a263bf5060f2688a16695301254d626e92a33472130110980a8a6b43d8a0409e66f21059a2be46392f27d492f8c72a506b98e9594b5454f480a7b1d06aa22711963a2a602485053eaf42838154be47cbf45154982847602d3506425493925c855e8832f5fab912db2a4a5086b2861228488ce68a1435982b4423a7ece545346a60969ec74b7952a6a73019093917e57c748ec05f20a152c84bda0ad120a5096af94fb16b7230b90c566adf2d3f61282a7a9c8fd3e68a2fe6610996a325cc45474050fb5d0c336028795210162c84fd2473117f251a7397c9251dc8325b0116f2f9733988892afc751f30f4e6520bda295e5f25290842d14a94666e2c48527e92a824c97a9d356b6bf2221d6429497ab910687b1e3b1309796f1d4950169825e531d8c8a0a325be4b1d4cd0144d7f03)
(br 137
(chk 9 4 2 3 5 22 0x0033a95a64756a7f0a5329123e4892d45eaf146439bc6491a1f26580847868b548cdeb708d3f8de45c972c8974748babc2be8a86bf59228c26b117c92f4f80825d0196abf6f087b5cdcce1fb310ff1d48e1e5f202908995496a2a419e7f114b832b555e21e99294868ca975ba0c4b96e3f443c45020b740a0ea615f119bc64194812759a5e88c9227d8e917336020855189a97d0348c8928ef908238c85328b84b2457a9d23a44af225e0242a047b62864d0c32922bca7e909927b2d6a32161a4f4c514731084a150351b250f18a98c744d58a66a0701246b5831a2e5d2069d22e949f5f2a10a388887d0d11a58a1b5c35aa27af916a8084ed4d8b112061317c9f488a1296a251d4053ad52d69092d23b4b889ab0d5b8bd17b4511718abd91d4c10aa362a2ed528e8e97aff14335246f90a19a8511a6c52548ea85f3311f2998a8d1e630d7e8444f74b2d65acc5286961f35b91c750f92afc14598d044c90f98cd4bd7ea0215e265425189cd1475254bf98bf4438c591a5252adc48d476997f257c89734c3fb155b0feab8715b95ead85f8fe5796e86d2e8e8314a96a470188b446292140ca921cbf6a8bd2727f112529dc1d512bf51890b548ea028d022c5d213151d52a0cbf5b8d50ff5197a8e92d2d62289869113551d2f422f1d509b48ea020fe5489e42c5d063b97a87a95fa17b1d3145f8bf43d23222ff4188b99e3afd0837ea1a62add2eb9)
(chk 9 5 3 2 6 20 0x10503456199a4711628b96ac048298a7fc650d1319983f19e4612198ccc56c733351d1f95b98c8c90835b2e5093646672676b6a8416433314d4d6b62435b3cc8c4c66654e47113d93115d3ca232316a9898aa9518d54450508493d90d9d316aa0a2753162c8d6e09745eb7330b728ca11529d2e6b7234c5fa45c1a53a4f833d6d2e98840a24cf5195b3dccc4de8a52d3f8ec8c27e1f59e51a74b90a99fcc6664c4ff514c69471728a2758abd4fe46fd025e2f451fe4e9d5fa445295a8203453f6b733828812758ab78c8b70c588a1e334338f61f29d5b9314d55266d6c45c7b4d46a9fa5cd9eaf4b809458c90128c51a037b9bc8c4d5297e8f65b9aa908a32b6d14866f33929170b8a254667901244f610aa30d2c56a84ea8c7b2974f325fa1bd6b5b9372dc2e6973128a64cfcd654c6f12ea6d2d073386845df267a621f9370fdaa91c0435c64b7064b5511044e2e23194967f6b8184de670f0b988a129aa0a48e8e444fd26aadc8d92263119b8a5b25fe87c64a3895648ff8791757c2dd12c943d29a5c3686bf)
)
)
)
(br 61
(br 95
(chk 9 4 3 2 5 18 0x024e3264212a9101de7f434ab24a743e1a4153512764a1f118c90d444ff8f8416c688cfc6b9281c6326b13f35c7e3a20e869ae03331274851d4a5257c99e55ca7a4af91aaa7993293fef619b114743566a514fd4d682f925a8cb3d07a9c4c8f94d2c61a49e6a15250854cc5ff137c9339487cc4d018e819e892f6cf332627c8f915331b897a67a53131333bd0c63c80926a669a6212b712f5f31f23f0f23e89a533f888fd2267ec7421a94adf4718b1d3f626f91f25dc89d1e1a94a1f119290d28e87c4434d1312f1186c74122514a626f95b851c18d4f1d86ccc5395e15e48a52f95089faf5318ec4c444912544aa861a0a12be27477cc94899135e9274951f7cc05ab4b24e9991325a9a99a405274851947cbda2c442833d4045ea6b1988a0f1d28e80c950212780a5abd11f4853124ed319a8fa434128f4b89be440428e02bd99c14998a34b6271d6a9271a33326a444fd356623e55754e3b1313589a4f190b7a6a228ea27217fd6c3e4335f2688994ac4d197ea022862d652f992840a52d188901284956a929444fd077808b7abe26d550d7a1066494718b253b853622992f6a6810f9344957ebfc7ca9a32e7e943014c4265f24057b13494eed5ad84464b2908ea9ca189b567f23)
(br 107
(chk 7 4 2 3 5 15 0x0494adcbc86a5f1f13a808c52962949e9d7ca224d48f9a28cbf44f54a62c75212d52d7f87ca229ea32bd476521354a5a687b052d3143fd4e96bf469c94b516a56e5b1186c4c2548f93cd123e81a98aea730541d8e060c15a2974f5fe405094c51d13d4051982a3ac125253c941a28cc154ec7a5c8c1834b5396b5a9463151d4950d23a8fbfc9a8b592d2e2703)
(chk 9 5 4 2 7 18 0x01fa4b5f2910a3698ff4b94b0107eb4df234e2204cc8cd39cbf5fe25d452069d3fe024452d86c4c25ad37ca220af1bd42f94450d0ee97adc1c638d6a1a0e18cc710d4b90e519dc63a870780c1414d4383c3c4fd2e4a56e928589c43184f579529d13f4b96e48d5eff7e825e232d43e1a444994954a4b48c9a71115f234160e830fd446a60d150992912364650c474d3869026ad6c2090d40cfd3e4a5c463a436722bd227106aa22a91c592206d54452240a54a18446a640ccd23354918deffadc052e438c382153a6ad6da622251ed70d4bccc5796e17a9d2344ea1cb725c9e17aa2d4cf9354ef2340e0e0850fad6d348c0fe5fa58de1d646b70c944522318632fa0eaf1a6296c913a83ad5f213e468725e2613b112b6a92462473f435433fe96972a6918f9a5abc25df2b711f5481a35b4367e99888f947431a9ed51f311578af2a452e230d15ed543868a326304b98d5f4b5bc4d06c52bea583ba7290d6d2f1fe8ea234b868651dc9f9f31d1924e43fcb738d45218ec360a1bc50d4d8692f638c10f34f50e0b4b8083063ea2d2da23250d2a68331d3f28a68a1a9f860c058f050a3445522235b5e96980c75298c897b2501056d2f0564a026f20e0e1272dd7c4461b4b27e16b7ca96d5475393f5119ea0ec54a4202bd8e888abe7ea3a637fa5319898c51063bcfcb3a2692825daa7780af48ca22182ff27602d10c9415251934380b1c3ca2641c889fa81232ff3b87731c265fa5e99d2568d6e462b27fd0c3fcc63fe031323e9ea323fe26a784cbf50d4a498a471115950e470568d2e1e52c7fa52315931348e06a7)
)
)
(br 165
(br 91
(chk 7 4 2 2 4 12 0x07c8ca8c8810ca27c819ebe646c50a11fda621c414a5b890520afd496469f689ac464c5869231051988191a7da213117c3452a629ca1e58d11106fd4150f91b44b681a9c1a29f40c81a5e660b54fc652547469c34f935afc3f62e4992929486ae42855ec54191145c1fd3b0d10d40b163a3e59313)
(br 151
(chk 7 4 3 3 6 15 0x04444cd3ec125c8ca1ea70b586a2e91a0640daa073585128c8ef4353ca190db0a9e6b2320d640cd687230c164a470353c0445d229c84d64743436028784c94c496469f21a48dfa96ce42360a29d2e81a47018fa6ed109ac8d4f40e0286a6e8cb1429e8cb263a5a8b9b1c5f21a31d0d82a9c87699012a70520a3460298a3a92a66464748ea7c9a9354060a8ec8cb6d7)
(chk 9 4 3 3 5 18 0x01035ccfc69cdc539934fa6e4fd37829337f99ed71a229cd13fcc760846b06071f19e8fafc3f5fe13d1fc891ddae5cb063a304304cf35ae4d112ebf88c4c1dc7f1ac43c7c35bfcaf1ae3f96a358bf284c51ad5ef90fd4c8fd4d45cc75824a5f2978994c8698e9a882b06328b820a8986a6a9f1125e967a8c5c4d583191dcb65dc8ca62ff0c18cc5e263fc1adfe4e6be2bf3dbbb55255244f49f6a8c17f903352223b8711fc66c79184463282a533918e6ac043f632808ff130ff23082a7d2927287c4e1a253136396d7218227e0aa7a3e7fa9c8b9dc18301828183714fc14a14e63e6b25a12efd8c860c660313025532fd0b925c163e06b8f88325d4efd12e29d06b3c467205ca9e0ac13f6032311725d4e8987f892a0b6721ca6a791c3da229c16d4f4654e45e3e2b117132d1809118c8a53fca7171a29fed116af95bd3f8fc8c2d9391acc99f939464c98b84ca9ca52e47f8538bc452e14e20d0f29a2e5b4392357c4d8a465250c998ccc1134d4c61a446320d544c3519648a69fe9f45e1e222952630d3e50f8996d7e4052514a998529d4bd4cdfe94bf45ca52496b247d012e477255ff056bd0c8e94a4ce0a5e94f9aa0620d054662e17b6140d35919033fd2324681b54498ff41c4d722c33345d0348c4395f134658a0570102b3f54580c7c8084c94a26503393062683123a1880c14a5111a292d82a4b238fa7da20a927d6a48d8a4de4a45d1f40d334c5231a69a89f3c8fdaa24a98ab7237ec0427c533a9239291d3f50b195f882d846996a5fca4cf4dc5a93e18f1d1598fa7a9bc149bcd452bfc7ec111d2fd19998ff89bf5af57)
)
)
(chk 9 5 3 3 6 16 0x03398f014349190e4bd8248d17518638afc662f331fb235b89f8a32dc4fb06333386c7c9987917d464296e4f828df29786d3ba321dd733386a9c8b8336227e97b238c91169886ade0a043c151b014e46691728b1128d1a0c17fa7d635160a45c5160a9f4e56f2314e91b4e3ed1063a82416a6d11bc31e0aa99539fa3e88b4c27c4fc14b8dad8b372a663cbe6612f2bcee2dc9e495451019097aa54fb14a98889fb39a2a0ad1918484f95395e1aaa54fb163b0701f3174164b636888291d32622a313e8e89f106d12260ab702bd7a913264667bf63227454ad4cd2f4334274f97ad5222909aa929fb310e666a2e13e733345e93f8149daa2344ea644dea2a6a7a9f0cd8b9e4d188882a4b1727c4f5258b813b54b519b254f9e45ca7a96a4ad15b8d116e282bd2a547171ddfb2380893a8a20cc7011f2c90bd6aa8a928d182827b814ec15254b493925c092d494f2d5516469f064d4e673f09ebe5412f6a6213272a54117a54e045e9e53f1d83afc8889f8e91131e5e28c0bf0d5189cb253f1daf857e4aab8c99cc744fed7119b844c45075f833a9c9f7f90134427e0227d1f8284f65e9f8eb04809a2609f29c89f1dcd182a8c30481a9a3e98862a4e9f9bc44849724d66f250a94f8a0c749ec16a70791b5c4e9112f5358c8a9698b722291a6a6aabcff628c135454adc5ea8d721fa9298b4127e5799e34dff191a65ccb454c5bbfc9d688284daa49dd7262c8e721527f20c5291283a46af0ce3f93a31d1751ae4294c68b97a57c4cc8d192f51762a9e3a051c5c4f9f95f4c45496f1d379392a55e15ea9215fec5649411fac9086d7d5331d4667a0f1d2eea999f110775c93b233fdaf13)
)
)
)
)
)
)
(br 133
(br 107
(br 73
(chk 9 3 3 3 6 17 0x029b194c51341c8994d8cc342fca13a9494b53107b7ca0e479314855a54c3498c6456a159220efd3451911e1c69e5b53768893d2460a0e4bc652142c3456a1a8cc4c8ca5a13b075050ab95ed9417e60a2668ab61a1a25fc44a1129b69313466e89ab59a34cbf284568c186b25fa0714de23190713dc342661a2263268b04464be9715f135ecd483a1289889c266a1933166815a4c8c2babe4c1958bf83af531285fa0b14fccc8b0f91b51e22cf64ce0ebf1626088b5f88f1bd3ec986a544b55a25b318897a4b4256c17fcc5fa2b4a18e8fd5c93540c3465a2f63b370fa68c4c832e632a509f5f97212a4fafe220c783a9294a749520737107328f2d3083ced7f2d8684fcc59a528d31630d2b44a95a0eaad4fafdf22741f51e878fe07db48951c5a3c78ef2b4fb4c2152784a1a2867ed2d2d133372b481a5a93a3c4aa7493a6e56a4429d05f22cebba825dedf4b13f2783afd7b25037ac54d25e1a2f44fb45fa14fb6ca4a8857af69f0d27c1b4c72356224eaf2149f52d7ad1838bd20c5ed3cd18c89523c10ad11c51e2fcc7106a1a3d6227cc757be4276a3afd625e9a7079287eafc9918e25d7f07508b120c9b06f2f4af929c486a241625ec264a951372bc9b5eb44a16089492731d4b4a90b0720c508be359067e92a4e863c1c8f274851f56227c9b5e94320c8f57c9431e0e60c654a08f5797e4fc1c970d153c7f1a2a792c7325725096468e64b49d92a9e7118e858392eb13057305)
(br 77
(chk 9 4 3 3 6 17 0x0a1334ad4148d13e063be64a9f5f91125694a6ec15aa0e4dcff4baf49585ea3c5b4fac498a5a9b92d334a192a3221f2b27c8b25e0acf2563b92a46460a0eb513743a5c21afd7a293354dc85284792fc494de1c537496561324090a3a942bf4594c5fa559e2845889aa2c8567afc5ead46f0819b81e5825b5a84f0da8f1e46b0494291e4a96d7e434fccc90a0a20a9f2564fb056243c9ac6427e3683a87054959e464951338cb3c9f1ec45a5d255e9cc26ef950a324b9375aa9450cc7568e24bd572c5314a862d75579b89aa62ad9684aac4bd27cc79282b65f314dccd25698cb42f57f257c817ac74cd7e5ac962217a63c95118e83c94b2503697b254658283ca4c7c6c29aaca3b49928b5336329f24a09f92afd2f41d7ac713e4699ea8a7227c8d4ca373782c8c4451b5897e262f96282d66f195e84cac45ea2252a46b511e5897abf928bd4463a162496361be6f4f26e398bd8d8b50a1db5599bc96fe9f2364793ebf82823d823dad460c149711e4aafc26a46a3d823d92ebd86c0c5899e5296a10b37294c507b58ad622344a58f262be5030a60a70539a3a9f608bf13e5f8a567c95fa2c4819ee1a255111055894af9033eceb199c34928b599a7e0e83)
(chk 9 5 3 3 6 16 0x008f9b88f1196f4dd5a3251b495053792e24b1941a7c1192850547b3c4dc8f2b686b5a7e4a27ccf8883a9432589ac150a4cb3c2634f679bd3727e36bf1312f55a509314152b4dd19494445194955a828891bd32610ad2e5fa8e8f9928878c8b982a154a21e978a6ad3da0e44ca92f499084a324aab4a9649bca98a6c96228390d4659224b5b41d19529ed1e098a2e1a8192a0fe979ed7a0f6bd4cab415b0d3797aa92e45e8b982a1ab111d4b60e9b91d3f6625c88b568bd4863281a56a54b87ea0e7c95c839078ca1a9196a7b12a86813d827b1474cc9f0744506b15f87c92788a421931196b1463a6b1d23afd12d18256a5f2725b211633168860da48eaaf3715d25e232d4be66304ad5ac34304e62aec120b2716b0d4797e434fd97cac2d4ad588a6a471110947b057a4dd8b0b52c69a835294d4e4bf82c641322325388a76ad6387b3053a1e4b5183374b49ac161a504a5a5a9da1a9794c2128ca72510d1398f7111c51e4ab04302532fd2f6393b235e8950850bb2b2572d4788f3b84ccb52a4ac8512b399e4fabd2842851e1435d4582775d5eb1d0d3d906bf062cace63b89bb150650aa5f20a243a3c56a562ca2c9695a7b2328352c953ed3)
)
)
(br 137
(br 103
(chk 7 4 2 3 5 14 0x03f463a8c9b4641ec833ba2e1ec54a2e91b88bd2a63a49492a0e83959174fd1948d3549445d2371122c91fa86a4a435255ec754617b1126292a0f2b4dafc21c835b8a5a9f252d49c96c834794f14afd444834b8bf284a5139869bd1914295c94465255ec2536b9135469432dcbf7ea569297f4c4f95084955aa1868b548d19233711428cce546d1)
(br 95
(chk 9 3 4 2 6 17 0x0549174e972fd04ccd54531e628b972b12624edf28ba42d513a7e99a2c4d5ca8c79d848be4305fab1464d58bc94588b74947b05bb4533988b12de4a2c62e93a5c3492a1a8b91704b8fe993b87d245164b62f0d25b254652648d27146c708b99854e5b43bfa8e51e7f0d09949be451c5daa11e8b05767f2d464ff45a4d6ead12d48d694c66a4c6824a4fd2b50d928a0bf60e0ad2a5f3250a9a092545df2fd25b0d5b89b0854d95a49a7e989314fe1a525314d5fb5d26250a1a49b3421a90a4a7ca6527276acac12685639522a6224ed3711e60c961a153170c590c4422d3fa5a4b0d5b852d5d4ca8428e7f31445334942ba5a8aea664b31a5a7f0d48529147176ac749ba8a48e2290a321227b4fe6a28ab097341465232928c8f98ba6a91929274fd378684fd5d88a3d254342327b9f9f292a0e084985aa7b91a8c5fe5a2a30d9aa428c848c35f292a0e93568a2d84f943496a6a3da4612d4db1682fd13649c9424dfb0795925504a0b1416ba29f6320b745d6c4b8f75362a4b114363abd07d7e88b524c13e55a2764dd11a2cfc568b71ecea971174a696c186850c34cd4a8bba12a0a2f430a5c3666a9a8311989118c8c72f5192560e354c6a132d1331d15e2bd5a4fd1762bf445a7e37a624c53f96c3546c9)
(chk 8 3 2 3 5 15 0x0344689f2ff16eaf17a84c64116c56a84c9734b48d195ba8468a121112f9fec50bed1918b92b433a4a5ca1c23ac54964686a32b726e91b5542a31a247937294b946542933242c42ae37ab4bec541e7e435fe0eeb129572314d11a25c98a6a9bc37a8262bfc7ea1a4e507a78fd4d50d284d553cbe28eb97fa1c4fda22f5114348ba15727f518c919214b11204915e8f937a2c629721d4494d773464b943b1d1e096aa48ed067e848494d647af51720dfa2af333fd4f29e8bcfe1ab912bb282b6734b86a5a52a4ad15b80bebd1f89d4de9e0f945a56a52451e0de918689fd25315049fc45fec51fa2c33f4243b91efd5e83bbf62e23c41add1186ae52ed3)
)
)
(br 131
(br 105
(chk 8 3 2 2 7 16 0x027e270d72b06a91ebd4a61aad27e82a1a92b144356ed124a8691621b4f233255690d50931324459253d92ebd62c7410b5322d7e4fd1d1fd275188b4b85695728653251572f906852544ac9d2c94642885489070549849aa49ca3a46a2c2154549420e9e8b86ab494a3afd02fa4c41916a9468932a495a3a8b4ec156e0b58ea5625d163bc34929164ba549294f475164baa5aa02f92d267d22c524b1a4e4a45c7422d215bd3c49837275e847c94831dc4e4b5bb897ce69e50a2d9eb911ea389fa3e3a07d8299f21418214fa4b91ea0c1531958476227d23d7a31cbd24b1156845cfc379162fa5c13c8b9f9f295a3d8a49c93be42de4f0568a942464e12cbd0a9828a9cce1a6885bc34cf3f50692ce42733f1de1a9117a4a9aa13a513aa2d720de47a8d8a87)
(chk 9 4 2 3 6 17 0x09296a9f0b55794a8c89f82b4427d1d446420bba0e668b47420d1199a7e1a13723c6f82ccc50c8e56465232469f1432b56a6c929255e94213c972153e459334c499ab495c94a127cd1938bd2b44fe964b05fa3a662b5930a74b9da2c9f925b1a7c45cac259169705360a7ea4ab1356565693e5ec9d7225d2711da3a4f2b52ca186156a3a95a2d5e1730546431f0d99a4641812c9e9120c12241be6466f45841466af633339fd1c16ac0a5c8690d92a62cd2a50650525336472b12b526471d17246e7629b0d44454a0ab90a3c450586a56cd999312e45c88e462938f8e90d2a44599e7cb345ba15069f098d8cbd9f8858e8b39f3314753f17a854f85cc153795a4d362f454c94514957e98a88a1a1a36156e0a8e8533064b2713a27d4125a82a4b3b08f446831d49d7ab902e63abd9fa6c93abd46bf0fd988d19286b4dc56d155e495372b63a23a4896e6f16e548f29f16ea15c85caf4c92bd7e1228cd8c9f4745308d2b49f99947371317c91a829498ec8c266a5ddc575e898c8c4753791af53ebf4d832696af09da576392c7423a8f14c8b26c999168d27e0a11b4b2c4a55088513e95a3abd5f839a7c8b214deb9082ac5729886b52b4526c7)
)
(br 95
(br 140
(chk 9 5 3 2 5 18 0x045a2f311267f8f6b128a7fa7ebd33c243355e963090a4cb69a0ad2d4917f99a83085b2ae545145958315072b8e87f92b4da96a3a9e83988a7d95455cd361a28a5499a58ca922d732b09d2e67f23149a2895923494e99a25699d3d21112a6a47091222249b95917455cd0e0ab704d89b57ac4c98689113e4891e4aa6f4d09d5bae426d62af82895c5ca326cc518a4da7cc712695a9f038eb04075a3a0d2d5b99e0d2c8a96835454551ca6aa23268b370499469b5ecd441867ab49f4d4bd5acb5fe26c911d438936bd29e4db14ad19e28aff56847947375e8bd40d8a7d1069bab627cb12f536b58e85ba7486a521ec7148d7a67a6c2d57a14753edb45344b55ba4d9a53c56a8f334b491a9b4511640eca5195222d0b1d2d57208ed356208ba9d357a639a29328d5f1126a4c61a82a8a416b6324cf09b67993319b857c343261a9097a9326c9893703a7c6c4a4b94de3a2069ac762209b4e9730507b26e9ab11a6ada463d8a6a3d361227b4992351af61223c4457a56a4ca3578b9274a945c4269a0f69b91af59a28c2bb0995847c0ca38ed3c15229ccd235e9469b0b74db359f25)
(br 134
(br 105
(chk 7 3 2 2 5 12 0x012745e9ed53f4588d52f64f255cc277675ca623fd275cefe4a52545cb12f4a685cc5ecea797b71a5893ae493bfc33cbd88a9b719bab45ba4a889712224192aa4c9d217fa7c20c8f41676252914d4a4922306d298d349894216e58cc52260c969e1034d4c44b99e5ac444093ec108f67926608bd48c966f1d14d496d29b8b79392d0d5478bdc14855bd3442bf4484a16798258c95732b)
(chk 9 4 3 3 5 17 0x01134d236cd19e4fae44199a276835b93e7fd2c4f9ff3713a42a92274ad13b6aa84bd92906524a4d352546e0a2374f214ad25e6e0b7bb88ddcc8ed3e96224d182c941bc9f2990327cd18dcdc344815b8f6839384e93eb708b6aa840bf1129929a18a127cbd7e8c9286f98dcdc1b49f5684ca04d127d6e8313f4a46d45d925a8ad444fd4f88db2542951329685696f296a93f256684fadc9522c96b548516e2f55a894143e8ad45a569690a8b96a07d22d6f3f82a5c6ab057249ca6c74584b75264e8edcc8ed3c53d5a4a96b4316260aa29384c90d1ea1cdc1ec892e68e6a96e172b54795a7ea532d7f815a5fb9864ac65f3588bb2445ee72b47be49491ba7a8631d2b9b8832c4c92460ac12567e9a250d2b2b64a0c1335251fa04d1419ec41494a227ea2f69306869757a4caea369094b4848dcde66262ae92f2d20b2146c88a4a6a82a53331a18538296d49696354bd9bcce8e24a5ea7c31e664fc16c60cfa8c94a692992d3c2149297c9497ab9b3d2c2993e8899f378e87ebfd3526b054de560b9998c79290a8d93f2dceb4727e4fd7a63c749510a929724a8951aacd3f52596a6f2b0b95a92a52d7a82925669052f50a9f4984ba5763105a38959edfe1f4992d48b6a92d67892ad433c43969ed050b198b04854fd0c4b59a429052153e20b474753f21885458c12d495a2d2eb741860a7c1731d2f5372b93e134de8f0a6c7531a7a6f1b02e48b98c954d5ce3a14395cfe0ab781a6c4a5724754d15292a069b2bc48ae69e111246e32708d489fea392725e3ad51118e9277caf422c9b8e93ecf07fad6994cd2257b266e1a292cdcb7a6e5fd525c52e15ab59396d49c5a906aea4ef94c68eff0976a9175eae4af0f925d7a5ba6e5aa3)
)
(chk 7 4 2 2 5 14 0x067c144a460a46b95360ab7058e469991e9b24e6a5ca5a4d52d2e64e1337fa6a91a6c932e662fd0f92c5fa5aa221fab14e8cf2c458a748108f8793ebd0b78290212a8f2049d28c935ea46122dc5ba8e40a8c9314649af64e20a98bf42669b67a464f92651af5720914994691af55e46c87ca495888d3523a1af59b25)
)
)
(chk 9 4 3 2 5 15 0x06f45ca14142568f8c86a90c22c772de662064a286812dc77418df0505ba2c6f44667192672d4db3c1fd466788724c43afebd4781aa8147a5c9311624d1ebd12e92ac411ab1409163793f548b4c9d570a16a8ea1d6323060b4f2a250a5b2547adc1b69e5acbe56d309b19a50c3e4a16e9b136fd959352742dd36518b18c8b19ba861a24af91234fc9dc3d372b8289aaf50509ccdd460b21fb4398a0ca79f24b60aa14dc9422d464c44d55a9ccdc1cd35b8c653682c3482850c944d6330d1255697a5b94b2d24a96c8c5652d1f48f84c15372b67892a1a9f030613355e8b5039c253b4faf64a0ffb8a7d3920e1a8f105494fd20a2a4b15cc356e0b69f2b4182448fabd4f95a5ac2492a6a17b252ddf22f52d14f92a5f3b13f275360aa510d14d5052d52c14fd5bae51f2b69b44435360872f5871724397b4b3fd368d8c91991888a9b198789dc1421daa5ec3426d1b199b87f85ec6481c16e616f051255bb464624ab74661e9ba6e564e45287e1faff51a7c529f297084a7d7a3e4ad474bd16ac9868439fe869258492ebd1095eb26328f037a5f0d4b8d10fd5ea4424abd4651ea54fcada6c5)
)
)
)
)
(br 141
(br 107
(chk 8 3 2 3 5 16 0x020a92a950713b988bfa77314ae3a82b253e08ca86a752c14bf4c5fe2d45b09f47a9627d1d2148d82afd9e2d5232fc9b962bf860af426f25c7a7e7605ecde4a9f91c140c1379ed3b2fd2382bfd37032e623aa59b8fd43463a0683c1426f354858a7e933254b586893afd374363a82a7c5ce0a23b37415274f8f72f64827cc94661a4842a2b1328f61ed3e45c356b111529a84fc3489cd49ac966f1d04aa928ead49bc94c611a2bede93b4449d435fc953e2fc50d7e9aa153945c14286bf2c51d82c0d9e0d15aa7c99a2282a3263a6a2fe06c91523460a81854c0d338ea6a2070592b3e4622ca0a9ec711f82c0c4596a9f13b53e4250e0773232639528188b40d9ebf0b531d4380c8dfea3)
(br 81
(chk 9 4 4 3 6 16 0x0354a941c6a8d543cdc16e7fa6e9e21c9f9b8b94049f8f8d12769f29e1ec6b26e76b783c141075b93eb9828c5162a77fc649b9013fd1d5384591dad8adc153f5f2bc7ca6e9b83c8c45ca780b24468f941d7a23439abd9222703808a1c0e4e5bd270ee63b0454e4e39be445c1e8e21503315273f441e3a8ca4e37af493b2646434d1122f909b44cc94287b41d23549f28b15f2f9729893683911354f9899078fa87035b82560a7c8f92f50580d043092a41c8123e0ad126a05350ec73b51df32504c53af9928c740cf98089bc953386c74829115e890adc60a630d3f5aab94f8c910348d3164a429a97b1909f3148ba6a62918a96383ccc51f7c97b01135819034d6623f535475f25ec4dfe4145b97a9112716d825055b7c93d4955b9191d356630120aa78a69f30528f2d9383e6e6a1c9d5e4b5730d8bafc16b2d4de269184958ea111d4fa0694ad51911d5a9fb23838a2a5a929426b086aa72782942af12782a942d50552a3c96a6f1368892b45111119ba468ba0b0112968a4b1920640e029aa2f1d05ed4d03a791722e45a634f80bfc81c4d7e495072344351ad14143fe028eafd36cf)
(chk 9 4 3 4 6 17 0x043cb9119a3a1e931292534787a32b72024752d1528e9fa90a5a80a94bd878bd8cbfc10a83d1daa18f477c898bf48b04ccae9645b5424df2bd7f819a2c94cac43e5694a96f95bafc2e5fa4ccd14d5f294a3a9284cc052521ab91354de1ad1509114d6323f50d56c12668cd531495f24cd258ea532b5fb3c415a24151d5c91d83856b553509f2dd1f3fd8a0ff51e56b768c1423f055b82dda24fc15ff192021f29f839a3234d841ce62e6873b1315ad22d7abe4c4e62822341676b71134ad4f11386b563a03eb55824d6633b13189ade224ed3735489c95352dea7c75f21f2cd13eb94752b82a4c4168657c98e2d4f24e031723216f137ca62464f923a7cc4d3149bfc9883c879809ad3e20e735ba327fc8ca090523a8092e4a222d523af911180a1a92a3a9f15f50e22b723b059d88ea4dfe20b634742af314f56e5ec06469b5f889c044769ebf0a92344455245e86b9809a2648a7a3a9ea6a5bd357cc4c4c525a8c057e1513e9422e4bf80c760f4b088a52b566a6a68a4b190a5cada243453e5664a849f4757f0508f41d235c90d4645491a1433b4c6468cc048cb2498a1a48e0ea7a6b1d0cd53e0ac1cacff5fa2d9f03)
)
)
(br 129
(br 77
(br 107
(chk 8 3 3 2 6 15 0x0f94344dd1e86a230512b4dd438295a83a229f0c52b4a390819c8f1ee4abd24a1075ec953ebf2524dd1e1ed3eb588823da64fbe63a09747cdc7b868469394a57b0d484274de9f97e53d1e6542c72b0d4393f57d374fc9430d0c2f65227c102956094a478f6b192c44a382cec0f69f4fcb52fe4a8e89f09f4fcbf5e9464f4a356c946299b35475f22d4bf4dc9f17a5fb1c47cce3d89bc951f564de5f88f9ed3ec109f2c64b1128e0b230c1628092bd13ea096251cdca78c8a1d44a18fb060a29d4955d3123e82ce63a09aaa37b9bc653b8884ed2b609ec38a3ca30c102b4dd827147af61aff)
(chk 9 4 4 3 6 17 0x031427d5ad513e6a868c7dfe4246ac1cd14697b23088942c52f5ff1908302865e3dc8e3e9f0a8a931d4d63e1ee56ff629a30523e8395a41d052b4569014bb546284064a84b15aa3546aab60e7b91847af4479096a825e8f84b55730723a888d5446770111f1903fae5ab0d12b4650d68c15260b988af486a02d54150e2570d125425ab1f4ec8e88d01be3f234ee3aad6aa23014f937017c765e9d8d51a3399bc3486afe13da6a62c58e88ea7b094fa731f0abb550d2b6768e8c53dc4dfed31417fa4a11a41a7c28df246a331f4ac50c064612397b446897241c3459d6d8e91d97891d265612395d252568892a3b235cc7e0ab705c9672e53d86d2e3a1672da0bd2bcfecf25a5c750188892a3aa2a5289d2df25ee0a2be57e0f1d04360e5795823d07a5c363a23c2d6bf078886d44602d50b5258de4c51d5460ea1be483a420bdab91e19c7383c0622504544c56a8e3078ea7c29b0d8e8a695f83a271d88820f11bc89ec46ce98c7529a0adc4265624b1d11e59d6e4fcfcb3a9f4d86c16764742f49f8394628b1d4c56f250b5838735e852d3b2e53183c744ec056f1121213752cdf090a8acf2584cac9da8262862c94a5a7e231d8382a32584a3a19c6f1f16a5097b4dd466f095c767ea488da68a1a08a19dadd3d80b542c64a6a8464cd9fa769ea8aa6cac4ae331d5b8b7223194fc164621b1f46421a9358929504f92d246a322ba8d4cc8cd060a7cd356e26f0d44d4148dab2b02656f4b60818d6e5191f0d48c257695bc669a04798e274b88c75febf)
)
(br 61
(chk 8 3 2 4 6 15 0x020a88a4c95a328290629d25388fe49482a1b2b45a7c324fe49882a746b20d3ea30a1ab592305264346b2774320d4620b3b62bfc7fc8c13e3fced2b465256b9a24ac49656d78295f107054654691b1c82946b7060c76321528cad59a869aa398278e67d2460e51851a0c21b3588c4d4325641c64212ad49d2c4a633256b85b6d64a65641c35a20ff41cac53e32938d695906d782b3c23c979799e439ae25e7f9ae978f84756f073fc829fe5bc7c5896b3b4191d2230d31488a027f894a230d68ade26d3)
(br 81
(chk 8 4 2 1 5 14 0x07f96c8b96e7f889a44d73fdf2bf0c94057e24abf6bb3c1437f9295251d60a7f0d5f91d15d53e22316730d50dae2132918b1d83849e022e4bd9289719307107bcc4d318eafc27e3ad7a0815cf95e888c050d4f8c97f8c91114fc0480c8486ca5aa1731192afc9e8c9868c5274a192b5e6e035a7c33cd7675fc044c48b8e96e0def9324cf35c1c475254f929679fed79182fd3e438d158b5c4757e5b93930487106b16b8ffa1c360b3b)
(br 69
(chk 9 5 3 3 6 18 0x044c9599d0711d2fcbc56a9c355728f043677096289d94e9791ec595a7cb586a8fcafd0c8ea829b9094fd3186a7e761673159a5c87e98d5c3793e8f0cd18c8f888f96aa3a92c4c4444468a94af55a47c662e4342f6329f3e48c92e899f2989138ec4495a424ae26d57f9190992b57a345632513babb54ff918356a2a182f622a09ab1d4fcec668732132b6a8d7d2c0e6c5c78a2c2462c96bf3b4fc8e0ebf053cee7e97880ced1e1bc68bfc444d5495728f29e262968323e0e119496d73f13f8ecac9989741cf94968650c8ec1d252670da584968aa0a9b775fc92b16356ff23959cc6a91e9895f8686a92f011054492f0d41891b54d14365653531a192531491c050d13143506a1c460f3b04ae8af96684c56d9dc463a27aa4a671d4ad293e5216a93b45cad9280c94f63a5ca5e971186c4c4c6768c85a69a46943235065cc3427a82a4289a6a476795898c3498c74d54ae26ff5fadc354b72529788f53e0a8cc36564ac4848f53e570532495a864f85269b2b494835bc6405666922a16a93244495d2c92c651e0d511a5686ced6f015f89308e97e56d3041b351da5c643553f231aa8689da632380894a478b4ee5614bbbcacb3909495494c551a5ced198eafe0e15295ad4a10ea41c340832c5fe47ade570568b3c19d924d4ff23e1a26af9a1829c874b9335fbfc17b1947a869f0a7a8633cdd4e24d7e47a822fe3a4fa0b3b8884fa943152b4f95a26ea1a7d7ef99293550c4a4f927ed69da3c8ca77116789f4ec5fbe48891d4669686b3e0ed7)
(br 53
(chk 8 5 2 2 6 14 0x0305934b2e4d111e83892a3b1341c24ab98ea6a94cae3264868cae0acf0cf3e64a20267cedaa7f8ad15a84a1ac929a7f99ed5a193b22ebd14f4ad43a5a0acf11967bfc2451a80b547e284ad464cf19e7319e435aab923267bfd1e4ac8e901284a739a4b3b23a0c99da361a92a329183afc86a6e8c8ff2029e8f95687cb254b1d0c94666a4ac358227cad2fc9788846c349f8a795ad7194460a17b3517abf13e1ce969db3e4a52c52a1ac94660ed703f4fd3741d264b8c12a4d51aabf22683b3d1e097498936790f0710d4bc7e5e18b2f538d12e449aae2fe0e21b05b582d50586a3e5ecf12f8394e67c8e56d3)
(chk 9 4 4 2 6 15 0x022e7fd0c832328f0cd4951d8b84353f4344cd57fafc07f2355b1347a5ecf041b3d053fd1e41686d7119434ff21a929f3435fadc6884796e64c4d9e33d011fe678968f06d3261a8095ab701fe22cf4788daba4a4449fb5488c956f131924a46a983371fe60c161a20b0d33cf992d0d7e4dd01222cd17f1d26e18256d5d930d0a195af933d7f250b60c2b149c7c96c49d8227e434392c15ae3248322226f0d94a2698891424afc4e3a1fd1392afc5fb1c86a4ad783880a9e13f019b96c4ddaa7fa9e678ad5b90d29ed71f3372dc9683087318bf1018e9aa27ea925e1a835b8679fe8f2dc4da73b1ae11f3f4dcb63568e17e5c8d12e4db3f294f910d9fa6252cec7cd1c4150d50482ced7e415a210d9fc15728f92d6e0c5212bf35ce633a7c5b9183451eb712c9f9784bae49f17e2e5314356e4254783a0c4944c94ad1a0d6e4050d465052951e4fa5e5b67882b44b905b90997c15a221b055cb4c8c841c354b46441c157246441c152f68b3c6793f2968cb3d1e232a5c34a0892b3e32a5c746099e565aa23286a469b053e56e414f914f82cee8608386adc2de969ba26d50a6c35052f56e415aa7cd0dfebf20e2a5726885cc76323460a25f0707767a0a97ae482b45a620acf3458e43486a762637767c7468be498a863e56f41098c7525bbd2c23df286cdc24ac1c759f1913e13b6b3459e13a5c91f6b1625cb44489730d5bc157e4b0abcde428e85cc952731f2182816c8d53d830586850cb6c1a387f3251924a4bc1446492c14a54796d9e33e0e414a10a546d35437fb5d272b)
)
)
)
)
)
(br 81
(br 137
(br 103
(chk 7 3 2 2 5 15 0x00a596a32849f67e1ab3b4662ebd3e44de763d936a911d8ca5a4da46c71094cd232472563c1c474fa06f8bb4cb607d7fa3a633d9091851d21a6a89c8ea02634dafc92a328090191a227c9232a43f647472470117a928fd4355312ebd96ce6763f480a7ebd25b0d4d84e97f1118cf6d125a918b52da494d648cb54944f3f9d91912d25525b598cf6d7)
(chk 9 5 3 3 5 19 0x09fa8e80892cfc8f5ec445067ea38a0cfe0247be40def923d8ac918a4d92e3b8a715b53b54de0c52fa4b3f202f93250f2313322d7a6489d9170d4844ed2154a94b1246bd5c87e97a8889754cec2253d9d8d66362bfcb596b4396b5384b1fea79060854e97da25ca1c10e5f1fdaa355454750d64a9c5ea5e77170505f3399fa9e50834547474ad9d84397e9e8fb4d198b86f2028ea4a8518a0875697d7a6aa3b3b26c18a8d43c7e4609bb58bd20cc59db4c808abdee3b230a1236f7197f86aa852608545a0ead64b1c44488a2d8a3fc7ca4622e02d55099222e324dabc6a86a8a3a3a7fb151a9b91a3264817b9fabf1168cec14ad55c8573fa2c5ac8343516ff083889eda6b710a0beff24daa5e92e24d231269741c49b540b54baf49d316226aadc37b2496098c44f99da3293246ff0af2e6022355a2b4f94057a5bd741bc936a83e91c6f20d6e64a147f8ff648fd4a50d3e5255baa51610188af43e57a47d928eca44b5924fc811f56f0d1013f52dbc92d498a3a03234342a63bc85254a50da39f6ba1071d0ee91429092dc31dae4ed515a99a9e15a8ebe460ccd294b6d6484649830d1aaf99dbfcf64dc948a9379ff231014757a7f9f245a1ab70c6406462048b5b9232024098cf6d54dafc4581fc8f62962d31fa45b25f21f2242949024793a63c744e66b0d25676c94990118af91f27b91864c34bf4b46395225b11648316229cb261a0fa3db4c96a82c97e87b204a95acec3f50db292a5a869ab418e3ab90d354ad48352a2dfed7)
)
(chk 9 6 3 4 6 18 0x14f4dc8710e67c1c2f907438cf35c8c29572137a689bb564688c05195fbfc7c9114050d7fb5c314bf939ae1ae4fa3a8b1ee5e1ad0729cafafd6e2fd9e1353e4be05f83b154b1d116b94241ee224460253a0f2710740516870c72fc1a305588dcf6d791d6c3fd164450545ccf202ff5f88b5387c9fe8b6bdac5ca0219f0d4589f13e40516ff4192722c2953e836888ba3b0d047c44549027c9171d13f090856a93b178086ac9c253277c9065b22d371ee1a9117a45c4ba4f0d6aae44d4914f935485312ba90a5b4d24e8b97a98c460227cf921a2459e21535989f259e4701459214352d4c52921b4f3dbfd7e0914392616c8b5b88764c344356e12345b5572266d53269e9bc054e2dc404d1a698263a464b14e2dcbd5f95a27c812d893c15a29104b3549d5b9625eae41929f419a2a509f4797eff13f204c748856860a953ec51aabf419a27b8f81035b97c354f47c20da29f26a8fa0a3f6021172f12d99a0a49d315a92a9f24c49d6a7b86b243f90d9792344441a0a4ac351d4dc86aa53e153255283ec3492c156211f25445235fbe47e92a528fa444855a905295162d4bf3dbfdaf3b13935c6b86acfe033b4382f88eb1d7e3f90747cde20ec543af4569a21ddaeb10a9378576391f23e6f80b56464ec60c7b8ea7221e6e6b93735e770d26e4ba3a0cd4f27f3b5ec043da763b8df1f46447d8a809af237f899a0e1ab01466468b13383ab59e9b)
)
(br 105
(br 91
(br 137
(chk 9 4 3 2 5 17 0x01723e87c56952355318b8bf7ca52159a599ea7c5e1a8317e5385a99243daa4b94aa927e5f98ed141cec23ac7b5a22af87e94125d3f3eae4990c6a0b45fe91845e22b92948ba0ed52826a8bc93afd3562223460b561b393e42233f12f0d31d175cc74c9a585ca3c2e652cf0b967c5c514b99fc8e566b01b4eabd474d629e90c752b02148b397fa4283528295ff115487f9ac834b89720e1a242a54049714a0da020fe405feb9919ac889070756812f21569fa5a94aff10e92a1af96882a622b911d8889d6a91d7c9f4444854e92f0d1f2bc8d53f6622229d222974ec9186bfd7e22e613e46a888a1a649f24b27cfc8e9aa1b53f868a97cafc94a4a8ec3d4e17e8895a3a93264a24b5c1c435729709d46572a512294a4a3e94ef947a2c3e542242b09f4ff5483e93d29092c45222233f8691e94af45f91e2a52252a2d5a25ca50874a55252c442b6229c9222b5fa52bfda27b)
(br 131
(chk 7 5 2 2 4 12 0x1090bd52a12ad212d12b6344344bd56a9487a594921ca756e466b27256e9e20c4960a4fe3a7cd3c73a58344fb5b1ae4631ea5a46b91ac4c50948e1e80a9d0e8b036afcad15a8694e4b284a58e90f21a43e0b77086c851f82a5247d0d29e3a5dccf9892d7229441a82a58b94b92c7ca524c99273848426d6a9afcd1294ad0e6529ae4f2b)
(br 149
(chk 8 4 3 2 5 18 0x0a90a2a748525cbd2048b2a6025454b25c852a61abf0bd808b645ab4a106aa9c5adf29dc961a0bf5ec945e95a474b645d1da0b560253d1f16c514fa5345b20e1a8f91ebf82c9c24abda29174eca727725868a2a8253a62d513b928bf4b9824654f1d1822b5fa96a4b2380c2406b23d7acf0a725d214588f5eb56020ea92c74a5a6226246b0ea912e67a2e5229d092629ca42a6d3e5e11658ca67696b5413153906a912e25d7e2254e97a2daa2b292afd7b1786847a3e9d282bd046a3a8b4e823e8da6a4b8b54c045348f4e9334748eaa4a7b58bf20ca73062e25cc19d8c114f219789758c360ab917e5c810d1ad348548d522347d58ae49789f29d824bd2591c260a2f451447a15fa5e96a92c25f2d105387520d726391f4d08f4f90658c944a54547cbe0a4b5254a5f2a5)
(chk 9 4 2 3 5 15 0x045abe828a922e0268ced190c19ca3a3060a68d2c56a428ea4e44844d7d1988a0a0ad86a4a2b54b1110d87c15a35b2125c818d7224e913dd6c4769e8b24e90a5a15b88cb45ea4f1d222bcc951e0e69f2a542045a162ed54b52598cec4c5251ee7623a82bfc48516a0a4a68ae6b72380891d347f891bfceafd0c590abd2d6b7111119995b91c9456e67058c854922ff5ac4f8cf9681ee4f112232d1fe5cc16024fd4f14f48c163a0cf8ea429fd342631d4869a60d3e1f3b088ae491459674f92724e929ac8b07cc953b4f8ed2e1abf109484a92b4bd0892a54e13e41a4448b053f5f88329d730d13e318569cd4ed120aa504353ec15f95a5c98e29cb927cff08d60c15a2346462c7055296e7618cc70d13198eff07fa5ca731c8c2a63a27f1d2728292e6091d54e7eb98688490d426222b7457fa4aad415a34b294d621f3b48c9483ea4abd0a70d8e89f8493b14ba6c35febf0d6445414a45a91b057fb440d705ada94f71f)
)
)
)
(br 131
(chk 9 4 2 3 5 16 0x06aa0a7ca6c5f8b7cdc8ccfe2235e0a0b92fe4abd3e5378ed2c4d8399aeb124292b54474fa6bc157e2f4f92fd1f2b0d7318c93454e14b5eb5ca7458474a72f9ae25cc732425d4a56b5cd74b499270955e89fb255b4b0b16b88f3163a6495a99b1cf62e47cc3d3916249b5c828bd31c87354938686a84ed2572989ae939f831d26d77cd2d360955e92ed729cb50868a994a9c8f5cb544b94ec910d23d7247426d62909b53d6bc16572f0b18285f1f2d79786aa3a82d4c4a91d7ca0a73538bd13a6aa94ad048b14b52b4a96aa9cbf358ad2a4485aa5eae42b4b15f9cc56a9497458952a492a3aa2af44ba0a0b1a5f0962d2f2b5e85ca0298a5e4254b544251d4c57e0ead52658a2947117b296bbe5360a16ac4c40a442c6127317e56b1ca515b8494a2949d4a5ae89a5c35f1e1bc94b5cee1aaad1f2a563a6cf60d74db04b520ab11165c83bb5cb94daf453b250f232528ea4e42527475137c8415529b90923534854a4a949c939531d41656a99094ae1a16a52a1297a4c2760aa997a126a94e6428684166684dde568b20a919050ea8f4757a4151d9092510b09959392132b4461a9b5c8918fa9b59c8f1234db1d290a94d89b49c844752335d4c4452f4dc349197754d231372f4a4c78489b4252786cad5acf)
(br 61
(br 137
(chk 7 3 2 2 5 10 0x0ff18ad52f4b110f5290d5e888a467fcfd8a871fe8f10d9f96f0eef9212c991886b0427ea588b15fe972522849110a27a6daa11656c4468a1a9abf4508a18695a1be42d57fafc23cee2f5363e5214c51d07d26d7a23d53111422b51f253f425cfa4dc357ecf)
(chk 9 4 4 3 6 17 0x01a29333c33e02ff4644eda30f0d163cbc82a5a31d210a9a7e3abd99a1e13652e9f3311190a524266621ed5a7cee1a21290a6b5b53d6107cbfeb711084a66536a89188a9f0d9382f4cf4d90d93cccff8c826e97091019dab71d03553f5b398a911e35af433d1f1943523271370f9284a9a2fd44424f5b88af42f4d53f4a148850b55fe1aa9f4dc047c98e13694c26ce1cc9b4fdab2591afc4955ba38ff0fc4954a58b1c8b14f0bead8688689f26ca5829864a93d6e5e475210d1adad42556253c87a5b5b2555a25e7f992c1027d372fadc456a22297a7e4f0d24213f1193a3b0118e2982748f5e9630505ed751f11ad84f53a1f253868538895a9f93c9676425111425aa230110126d8288c640f2994fe0a026cbf82a12995e8c5a6e229f1114650f4da94ad6385e9057ca6e532591b5c4651e296960d53260a324bd424a641847c444248f889029a94ad54db144051d4260a4050d17a8f88afc528a52757ad104e9832517afd828b531d4120622d79d87d296d5152528a641889584ad16b4b0fe90a6aa0ced3e638c727ca915a4fa9623e76a54db1418f114e453d8efdc994126c84c34b5a5b5c889fa276a6a970129252c9ba6c35aabf04f9824ac154ad17f85eb540f2d54db1cff2b64b884a0a54b548ec446a9faff4db1412f095e8c13f5fed115b15babc253e252495118eaf45093f80b5536344ad13ed57fafc40456e6a94a77054e53d6090156e225742229ab1d3e58c164ad79185e94a15a86d6d2a54c5f27711262a594d3ed731c47423a9fadc457a21a9aa7d928f23a0a568bfc182b1a5c35ae31488c344d52152a1aff23d3e254295ae38a1a48e22bd63a6e5f1f)
)
(br 151
(chk 9 5 3 3 5 17 0x01164fc34d1068b1c9f19e8b86cec27df210e1934b35d3c459622c61e64884b153f5b86843b2632a710962a6214d9bb141a2c57f868d2e9ebd2c4cf8c87c8b7b04144e637a0ad562a7c878d531cd1498f91119d9aa5eb153e18b3b7fcdc1aac79c845b54bd3163a126ff56d3c5161296849c74ada7b3e1a9b15a5e9362770912547982475314ec756aa6d0511d6ac5c16b4d23a44a9c8ea5daa2d6d58b925305312b25ee1292a6d9eb98693117a94c244dcbd4f96298c3428a9f2f4b1848935cc142a6a57cc5da32b0b6c457aa793612e60bfc10a3458abd0c735936a57fbf453a9e5cc9f60c16964dd4b918d108b4b936ad1262669b4fb044a536b513f051394f52dad8b527e7711093909fa13f5b09fadcee222965a9ac13f5b2dced82c92969d862a1c4ed8a4aa0a9f53952f91390cac12b67615b9f93e88b0536b18693b424126c14daa6474459273b64c3427c4ed4f1162a1af90f94d54afd988b1cfc21a8f4fd6c27eb73b2ba26c4e98e9f136b1ad8c109f199635ba5c1418e86a6d3e52896886af4c5adc44a7a4e7626c5317aa92969613e2996c27c9d1cd829b58be4021d3f054db1cb9446b61f29b9bc8e4a304fd2653b21a9348c3e80639864a2f8cd4abd09b25582b1498b108cda53d608993ed8445d4c90a7292c353f051262f5354a4b184826d214a9a29327e0a0795ea7cb114b94c164a092a3a93b48faac89cb054e9f2a44947d49ac61af995b5c1a26b29e0a1aa64825e9a98b14b131a9e2e0a893c2ba99bc2157a4c98dfe18d1e256d50a6959ae730ad8a66f2b464cad2d6b96c8f4f891a7614cde2958eff0c734468a76fd7f8c7524a498ed78285eb46224466a1fe6aa633b908bd0a26ab061a9f1458290d2a48494ad54fcad371f)
(br 71
(br 103
(chk 8 3 2 2 5 14 0x01525ac753b048afd3e4446335c9c5f93e222ad47494d3cbf27d364cc92afd37476770d1095696a2f57e2fe4e0ea9b088af53693afe67190ad2d50515ad51ab4d136939692d4b99dc94a98e825daa9ca4a24e6e0d6934963a4092582ae4509524748113951533b5c157213b49c753556a6e1a0bd1d4a58eb0415a5fc74a5a3a53258ccac1259dc75115c87ca3b2b5f8b917297358ff4446f21a4764a8490988ae495afd3713)
(chk 9 5 3 3 5 18 0x01aabf06bbe6560bf3e57b018e8d78893f2fd058c90187a6c688e65c8ad2f5ae3e4c73454a1d42232560b5c8e8c135cde35cd1405f288af4476564ae1ad54dcec20b2b60892a1b3b7c8404799a8ba40cecc91274e65653c14125398d550afe76f90c55397f11488326233b41482c6420b094451f9db454a2c30525a0f993c960a21414d7a5a94252c94fd4e4ad8e8aecfc6497a5a94b2788cedae212891ae84b244c63ad51130510d84888a1b3f21b2b6bbe49285ec45ae44505222bd8ca95161ae9bccc3453f56c718f9ae80a1b3b24a4dd3b6b862c9492c2656878fd4951186be4305338ea2226b11026afe6b0d256263118fc0676d509395a1e4ae323545e91f52b450d18262c04d79dc15369f22235d4f4354e13f0d4061e4344fcde4e3589b89f7c9aa82ccc4c622a790d4a61f3b4d862a02f90c52f54a5cb1c0a933ce50f639729b89a1c9c8f90f9649354f4b55ec0429737998d752ca95ac36221f3332d42f42662297358bd2b425d7ad54589faf488be45e84cd7ac186d3e2f4d549cdd37010635e88b9b88b4f822e6f4b5f89996ab9af429ebd999bc17a84b056db586a862be57b3799a7c1829ca2337a5a4d370d8e8444d14b98264c3652344d515b88a1abf0c63557e6b9388898226d6a2a4d152857648d10c15aaf425afd4457a5f96a8b4fcde3214a5aa729f10d5c9a226e53696bd5f9aca58236969f1399a90d27e979b19834622869fa9c935296bd808bd82a7e769b8f8244d72e4c6970e2185394387d18a99172872785eae4ee9b044af437a9572232a51bcad17ab94b8d55fa2e26ff)
)
(br 77
(chk 9 4 3 3 6 18 0x06bc14b93541aebd40582345fa12b8099ca96ad5c7ea1a5a845a269986ba2e768f94c45a3e8c99d7a0ef3718e5ea7e3b9f254c4c63952808ef1f17e29c35aa264484c53462631e3e20d236b99d4a23abf434b90bf588eec113f55c33c051948d1f44d7aad1fa2b5629907ea2ccea522644e468fb54deff13d4864624323a291f26647647012471963880c3d7f48c31e02677c8bf0bfc25a2734041fd2a42853389233e8919236bc9511809257cb1e0a55c3e66696829af5056087d56c04202a5c15824cc91d2dfa88a771f0a64d40fb6b4d57a539b88297f5eb049fbf647197f882a232313f446465319c88cec4ee6e26e85486662733791842a471d416561faa697a4d5414ace6a5a729fc8c46a233b8fc05aa2567ea4a969aaf94444457a56d2b4ddab570304b129d2f06272c13547ea7f2d9d86aa249ba663e65a424b52b7338e94ed6ff86a7c505ae0fed780a3289833c44b10b118abd7ec4c29911898fd91c644451b017f862c4c2f46791dfdf2063b5e47254660a14c5a9115e9fb01091cddff19029bfdaf050bd88a0b254f888af458bfc7fa7c27d82158c158d5e1a27f1313f89c044fd01202b98988510b393145386bfc10b019ba7daa8706ac16568782b912d54446ba6e9f20b0f1be760b18693f9b8ad215af332029bced197f81a677012029da0ad74646b8f9a3cacce93082cac4a92554cc46aa86022728b43d250ad949198ea0a429294451d9b8855fccc5490a5fa120f28cca53556cae1a0bfb5c3427f2d869372fc9f25b01b5a4b3b04f935abcde032302355ab917299a6a92b1ed71310a54a762af373564606fb59030d48c49602abc75055ccaca6cf)
(br 149
(chk 9 4 4 4 5 18 0x01ab31274992a480ab6aebf23e0cf531aa5694a299cc6baba9c3560a972d68f8c64247eb1431a4e11f4c91ac584a26d52c4828f91098fb558aa50732ae6b14a3598daab953818a33d5daa5ad934f22687a2d8e1310d644d17236a97a1f298a9c9d172bd21a7cac49915d5d7f170fd4b982528d72fc18f1be4a25519a3b5d82688d17e972b18281fc14306af01648bf14e677c8bf25c0feaf0d51daa930609016a98b7f8b91f0c58bdfe0a3e4c72628ca4a3561abf0b64b982c50bf31516a18e8c92fcc518a18a5fc35f207d58b44c58283e58a48cf95f9cd7afd0e627645d5e1a2447d2467c8b67762839a96276919b4891f5fb010730fa3fabc35275383c9f55ad521a435aa232c782c961219c5b46441b454a0e64364a3f51705045c3676f90ad39c8c869f25fdadae9f182152354c756a4414254c75054991623a674152eb9808bf08d152428564e48515a2aaa4d7574980fd0abf4596b4bae61a0949830d5ca5e26cf)
(chk 9 4 3 4 5 17 0x04fa1f0109f29c345cd274f0299cc938094f27cd512d8bab61abf22e639175f82fdab0d33e6e83137299264cd06d708745cc93553f5392e0de630ff1731cbf4199f132de8997214e9f39c7c266345ff574f99e43c8b99e5485694273848932f47eb3d7211db5a8456c45ff010919f5fa1f57a48cbd7f87d2f46767c648ba524749f8884b9221075787ac47f867ae4b248a8429a7daa45d731bc9f00de8358cc6ae29bfd5b0d5f880b5417f1711a4c8693b999098ba7c0326133b9bc04446b7194fc8c426220fd406af0f9d852d2e2e2125391a1d4e10e20dfefd314344fa52833a44dead07ec8c83295feb910d688ad20d8a106ff5ca5c21ad53e4de172d52640616ad5e626f7fafc1858e14a02d6025f25cec3f6a8c564a475743a9e2617afd1924b98f1118f0512e5a8a17e864bf457568568cf134648ca5d4aff24c18f112b5924edf25ad5727f3b299190e6993f4adab40eb6b7e888af4ad999119da0a5a94dfe9f6ba2c45d4e21aff5f81117f95b6b4f94dae5ac53d2db597eff89a4608729c349bc05170628f950a44b90d54fa5aff80837888a4450bfd3e5386afc43862e7e9394d3e405fed725a7f864a9d0e67c4e765b029572ff0ff3554a7cdae269b95b0ad6bdac4599d2e0a75719c89848eaed5a5c5d4e3f43f43fab9bc9729622c22eae4bd2dfe0b9318a737c0646d55f81fafc29ebf45c5fa5bfd260ff1cd19458a7de49aa62929234652515d5e9686afc2e467adc4d9e6b)
)
)
)
)
)
)
)
(chk 9 5 3 4 6 16 0x01a2fd4763e57adc24d235bc64043d8256cd676c54950e5e8629848ea34296adc8efa314a18e846d1e1a436530f5bbe411a9fc8d6e49b542034b529aa0b97e92da1a9426296bf6828e90d94ade1e26b43098b16829abf4d52f4ab96e6a97b1d91843bf4ad445291417ea3a94adcbd8cbfc3160e2f5214adaa0bd7cca42849098e0227f4b8e93129642b14a195b54f64fc41d318e85b9594b1352f6532b044c7542c7a3b5452e8e474915e892cac51e4a7eaf4c228e80922d566be5260a24c916fd444a58634ad2a23c4f1bd161329da6b4b4852d48d8e7cb542928f25cc608f9bc44d57c8531be46bd7f880a5a9081f91a52bd0973f57294862cfc494974667f1d0979fc057a45c4404cd0656fd6888ec3d194ad235ebfc094d2c9740b053111d98a2dfe4c5290bd4ec749dcb6230d0cda2a1a51dfa18daa5ee468f852d31a2bf4d528f0d95a4219a9928a5aa1abd8e850b550d476520e213b292f55f488c34b92be56ebf286549433b98e959aa7c8f94451d12b2323ca94c863ade124252526e63a5296a4a8ec3d191aa92c8e0e4fc508de8e9ab0d21b2548d1110d949aa88c2572050c966291a333f4347ca46a197b83a4b0f054a667f0115223c54cc4d59fa1b1d2468e9f22dd3528531435aa424d54952d4760f2b5f84bd0d091625fc44918bf88cb49f8f92de1e143a2a6e98c46324d65a5ec2de2ba5d0cb791bf4509f325056d0d42256f9287651519ca87351355696f294961e96c35a2cf)
)
)
)
)
)
)
)
)
)
)

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1.H3 :=
  closed_to_case closed_root

end OMA.W315H3R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1.H3 :=
  OMA.W315H3R1H3.solution_aux
