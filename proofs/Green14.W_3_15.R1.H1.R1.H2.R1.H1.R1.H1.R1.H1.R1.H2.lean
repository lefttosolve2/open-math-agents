import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Source for propagation, tree packing and endpoint lemmas (Apache-2.0):
-- proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4.lean, based on Michael Siebert's merged checker.
-- Each certificate splits on individual cells, then propagates the red 3-term
-- and blue 15-term constraints until every terminal branch has a colour clash.

namespace EndpointCertificate

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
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
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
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
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let w := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land w.1 w.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

lemma reject_sound {N : Nat} (hN : N ≤ 218) {g rounds height code : Nat}
    {s : Nat × Nat} (hchk : reject N g rounds height code s = true) : ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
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

  let w := advance M0 rounds init0
  have hw : StateOk N g j0 c w := advance_sound hN hj0g hn rounds init0 hs0_init
  let clashes := Nat.land (Nat.land w.1 w.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := hw.1 x hxN hxr
  have hcf : c x = false := hw.2.1 x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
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

lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm


lemma block (g rounds height code : Nat) {s : Nat × Nat}
    (hk : reject 218 g rounds height code s = true := by as_aux_lemma => decide +kernel) :
    ClosedState 218 s := reject_sound (by decide) hk

def redB : Nat := 0x2000000000000000000000800003000000000800000000000000000
def blueB : Nat := 0x8000000000000000000000000000000000000000

lemma redBitsB : ∀ x : Fin 218, Bit redB x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131, 71] : List Nat) := by
  unfold Bit
  decide +kernel

lemma blueBitsB : ∀ x : Fin 218, Bit blueB x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([159] : List Nat) := by
  unfold Bit
  decide +kernel

set_option maxHeartbeats 80000000 in
lemma closedB : ClosedState 218 (redB, blueB) :=
(branch 111
(branch 155
(branch 123
(block 8 6 13 0x50c496074f0fd54653631923163b5318a4064a8ecec4b8fd17b117d91d2d69686292e3aa9a5c88bee9eb324a81858e731da9862c0431563a28c9abc76766f2860ac568dd264442b9e5660bd468b37cc1419b05b89257dc448d80ad5a930336337182ace971dc19431921da8e8dee293192a39d83d5fb291fa5294b82c76a6cf1191c325a08b320e3a20b1da988ed4c324a12c8ac1be9a416b22374d8eab62568ed06c60fba2d8ed6a999ce61e47325a6710520b19474cf834d9710c9809f282c6c4adf61829340d432518a54ca764c76769f)
(branch 103
(branch 141
(block 5 6 7 0x4742728d47627050b3828a52e542ed0c9a1854acd9a13a73285c2f9)
(branch 150
(block 7 6 11 0x27d1dbba7743059a6cb9ae3199d9cc1eb51b988edde86a330605f7ca8c9ba1a276f2521371d143c39431cf073bb8a57571ea8e8c91669b1a280c7519b88b39591d2ccff15b8c864ddd3ba89747e8837fce62f4b252252777d9591eb511ea5487fce5fb4b8b8b91421cc58a8d1af522244676fbb8866ace5763)
(block 8 9 12 0x406878723a9d1f7630d18e88e894b853aad64d5c8e8f91c305030e6f4dd66cb1da991d24ac94662f4b1f63e5923ec3e55ac9589294142ba0c94a327959d443b4b31589324a598ad5224b533981bd9b0512550ac54624a52ca51108e97a6f59c1458a86c62f4a9bec3a5438c9195ca0c2957258a85162f42387cb34e137acc2a6f594a224a498ac75392bec495f22357249562a1162069869257c9d47ca555ac94e8476a6731d22955a284fb5cb1c5086e3fce108ebfc574b3688d1f6ad39a4c49450a9572143250daa556a6d83390474df535982a67d39cedf60b3a6aaf3b54ca991c7681ce76fb41652276fb98d8cf241458e76fb458ed232e9163127534d929a1bed8315)))
(branch 83
(branch 141
(block 6 5 10 0x13ea105ec155f89a066b2cc81866a36264982757a4751ab9172913188aa0a18a919cc4c9dc0c23a9d5c8c52e5226310d62a4c9e4ec4657a62c4d16e7)
(branch 168
(block 7 6 11 0x495192772b01a59a495725909d8289f235eac74188698a5540886bfc3198a8cc443aea618e66dc633050ff4eca4e33912944e563fc4ad8a58d8f2986bf4162a13ec89a0d72252a16293b4f88b2326b19a4192531ae4172518889194b15cf03)
(branch 177
(block 8 7 12 0x125475192529d8e78e8af9cf2986bf45e88d51925318a514ab92f43190d2bf5725b1d062f420696630d6204c6590a14985e965063717a2f4c62c4739295095ce20e75e9645741a8caa1f67eb247698b19338bd204638a5948c75ea0c2e57a3ed1d28719b898d17390e79d886a0c41bed0a2f42ba0cfb19a1f446b357ae75183718a9724c4285eb852e830e1a99532af3bb8a8cb897c1c2375e9266b3c93b0c4cee82a2dc43850649d4cce17a15abd73a8c8c85712d7a8345c546399a1acfb33866862a46526b0e12f507530cd3586b5085291980b152e18df73b2b84358a630be31a2dcf03)
(block 8 7 12 0x24b0324a4ed19475fb4b1572ae939d84eee34d1069775c54818c5a9957227393fe52314978e9035ec40e2a44ced3fe73718c8c506362b9c44e7644e7afd0be62e774b11d5498a435fa4ee07452e244ef6818bd0975886d5e98c475624757a711cec5b4844d6280c6486b16df15cca2c20325738528b38ecec9dabf137e92b09f88c0e964752b256eb21a475464951dbd91d10659cadd60405cf7b9dc960799a29531931d23a81894a3b7ba9d3c164af133fc2964a4ae26334b924abd2ceae729d))))
(branch 73
(branch 169
(block 8 7 12 0x17f03073ab839e2377b1c54b18b1a26ad818b10c960d5c19267c3d8e2a1838105ee161b6311337e2c6194644cdf879c8c32da30ed60ce9bc39be1f291ea0aee1ab89dbf696252eb2be7e8b6bae1f5713b4d8eb628c3cedfb4b26230deb394e8abca50513b81d7c75b1420e72e1608566f22d3595de83012e6187acdcd77a0ce4759051d787ac888b86ef0fa883b8c337c1470b2439afc7588799c6f828e15facc1859209c1b57e37398548ac758bf15ab3768dcde41415c3cce9b0619c2571b859b84c333a0ec72517e4a4829dac3de6c61c3632b365a58b10e65b4d160d5c828ea2fc75bb83b09baa99f0f638a8c12c6831bc70a4a18b874e982c99c8b12dab986724a629ced2a58779cf0e9d13626ce175b044f96619c7e9bd361666777d8e1f1d)
(branch 184
(block 8 6 13 0x14b1862b57f0304e166c31c22b487cf63abf1bd8c30e062c43a54a58b0c5162a87acec6670d1589290cf1d44419ec715599e43d562324bf5685eacc7a8e18cac46497ead1a8eb0bda0b0cef9e87a8e11cd5abf1869f46c6c52856cb53620a889549da0667628a51d619d2d0eb56d45cec559aa438470a857e2a42a4aaa1142bf7a816254c6d1af502ca3562c374b1c778bd568eb628ad18662c643a48ea0abd1521c2ad50b1672414e78ad8c61858ab57a4043aa858b2d2a861af4f2a31fe20ae76184fa94eb0ea4fb0c4fa26759872d1a22fd5b1d46823542bf17e19c809f679202bf6aacc23a514fab5362b4a51fe4754ae706e0ef0f3c83c8adceeb6290d1db150f25690d5fc6c828ad22aed5fc75c2c1)
(branch 194
(block 8 7 14 0x2844d91d7f8735fab47584f368e117a6f0e7a587538a6d3a182eb083618eb8e8dd0ab31a22f464a755aa3087dce762877323a23b43c1dbd461faa68fd406772520a2357e29b7721a7a9a365404a62fc38672c19ec769638461b9c2fd665494c5298630cbf70a8636f90eb738a35087eab50d15a50d8d921d74d58c46e1b598e85fb84b1d14b1c551b808568ad73861b9d3ab331c2858a3fd434ea8e73170c9b18a1324e604dceccf0f598a151bbc8ca4a8b84ee4a9bc1892e1c4de0e9e4a489c3ede2775122b1b28a24b8b60ea28dc06be12961afc8ba76c72526094358c54708bf76af6c703)
(branch 139
(block 8 7 14 0x2742358ac7206bf18e40c8ed2c6e8318630d92672c25867225b61a587a96f8ed2c495c261af6b21d67acb6a231b6f2fca1a2d8c61a2630dd652c9d29657e07510bf7a85fe0dc261c6e0227a4049dac6d34d2960ef738dd663a57c44ea38318e59d2e722f4a09d2c72bec30eeb314162b2418a2b598c561b9c3c8e6282f546afc2225fc94c6b0f7da084746eb331e966d3bc235863d4358e68d638709d75b51a86c7ad02b7383ba84bd5187eb857e30d13186eb24a7e9258ad8d92141a2d8c50543b1c549d945af8a52b492a86c7030e14693d61c6e025149da9650ed74d1695e68b631465b5432c6b988963e26fa52c77a7b1b92d663b99)
(block 8 6 11 0x16312543e221c3192c71ba09630b78ae270f94e0c446325f470a26ad94d7c5e8f55f88d136bf80857878f522ac123250b153f3b0e64450a2f5462f48894394d94abd64f24445de7287c74c49034e703294e8a34445f6c643f0729a88a1059d460a625839484dace229d1861eb2956a8e5a13959c4458d661fe70d955b290561d6e1a5a871d60830cae38592a1192a31863ac2b9630551abacde374182b9e44d93d3eb306d708ff26e520bf709547091b8eb050a4943861f1d17f294e8a12f4c951ab7330d)))))
(branch 53
(block 8 7 13 0x3789b609064650d1c2144e1649641988d13e069b39ab445864b04e638450b3606b112d45c62c6c22ef51eae9b1a0ca88235d26f8dc4c6a8334091946850a048d8b846c5c3552383378e14fc0d5222e899254fbd48c9293ec89abe2362e977aba5622344e50db1a6c7a9f63ecf59689da7c46c5dfa7307311750a35ea1d59a8307eac59a46d2911b17252fb7ac0c5ec465176f1eb293783f56246d462f1356b1c0e72d1421cc6746ba562c308eaa5d608556b848e8e154bac1b51a1c33d5881eb5f589649673b188a95a6308bbf4f5b190d75a0c3f5c2475ea15ae141a364745092d318ad41dc5d68da191d0bd13cb42f453152561d48b96a858607315deb631d650eaa1eb170917589299deb29b1d7c8d87aded6394dbc4a6c63e44c8b11c6c72911aad24a5062f017ae0e06bf)
(branch 43
(branch 193
(block 8 6 13 0x173032ae3f6a243e0713026253131193f4e11bd8d7e83142b182ca745098a9712e2f632e90bf70be496236e129862b9c4ba946497e3d4e94bac4c6c32264eea213babb062a9c8371fa549bcfb1ce2fc70a5e76630e15f8979d89cb85f64bb1820e3b4f1064e92c8b8e7466768ebf43ed1d4e8fb276e75c8fb0c53bc969766cb696b315980880a84e7172fb819432067dc94595ff199c82f632831fa92beec612c19301bd8acc5ec6324c5a8bf47dc54f2325252027a87cb263b4b24a4970a2871d0c3a18df298688ed2e2f3907539e4a7dc0d3a50c8ed2c336b250e530d2c623b3b272334f5a8d6697170a5148528a43355a5298b79248a1883a5bfc66cec9e47519286f523ac5308c312a62ae4f2075138f925ac42ae2b9d9bc8b8b3158fb5e98b4b2adc65aa3)
(block 7 8 11 0xcd518b318652d66c54663b71157bd955b1ca430c75a8cee0e154a0c1f2a18db0c44d7eb30f9a1a8c477717b898b8bad1321b43418528a550d16c5618f9096b1476152bf122315869731c748a9193be3abd2367c8a1afd198ed34b19f65c65b2959dac8188ab2470ac48303d5d32dac8c520ee34bb1875dcc969d689a5c3163a45428b639c8add689b9d663d4508c940ca6c6ec2142b942b158717))
(block 7 8 11 0x27cbf2ee3a4fd8b84562e8d15a454fd58b857e182ff1d28aced3e3845fca41c351bbc3ea67308bd8cb1b8454bacde0ff5c9ce6f4f91713f4f0f9bbb342749f5cb858e830b91fb0d9c8ad58e2a2bf0d2725b6a3539292913e37d7cb2a0a17b638adc6323345c9d63aebf0d14a4ec12dcf63668b175dc65aa325a416324b4929ceb15f92b0ed50b84122244dea186c6572c3)))))))
(branch 149
(branch 175
(branch 93
(block 7 6 9 0xb90ed5ca0c628c71ea47418c70c7368ccd6c30c7618a0bb411deaffb19cc30c4258a7323889bbd06c905ec4cc33d8618cc75986474183cacc62b0ce70f1d6598588b11630976d8c3ac8e7b39833a0c239ee26bf)
(block 8 7 14 0x73106a5afcc31d6162331f69f12d25a84d058e83b18456c683a188ab9d8644c58b0eb606c4b0b0d065a30e7250c5b50d25cb70eeb22a3fe5a4952da083d58e83192c39cd8c6397f1bc19ac5c8fb08d7dae45083abd4b94aac4e61158998c2151a54a0c428f918a7b08db8509b1a35423f5151da425fb63589cd7e226631f30d0c6282852f5060cd4d8cc26c8e7b3cc3c1987b19a9b4eec60b13e994e6fb01cdfae13af56bf599fc1fd06106f9649254244a64a50e1a20e12277298ad8df6cf1638487f8ff6341819c960964550b8f41864ca44243fac6524b21a43612ff31d8df62cc2f4fe455d68302e502910b1949723f5fe7f0599ca76c63fd138d98dcea7))
(branch 171
(block 8 8 14 0xc7ca489ced1f23e1fa91286a2a76eb5d95c2b9068bd2c8492925309778d547437ca4a1cedd647450ecb0b12f3b7e953a5b242eec2117aca9a471526f628f92630d202c7568c34ec20c3e6e6c3a293989c2c41856ea285d8ce644d762167318e8594d7ea0d871750889cec1cdf31f286a68bbb58bb9d95c12a735c8c574945535fb175f86b1870b09daccfe8595c399661d6830cd3bec67330eb61ccc385c5d2f2d2524ed29ad88eaa412d669d53839aa773216a5a74434c175ab4808aabb622334acaaa5586d8e720fe731398b93baad8c8b9518e88ed8e769d23a475539887f0e6cd9d9e5fa5144ee8a94d5432731a9859bf65279166294e685b062a1139d9fc8b8eb899875b1453991da1c2e5ae729658cc3b58e72122bc7ea62cc94a275b12989aee770f)
(branch 179
(block 8 7 15 0x11dc990929afdb19bc2a695b18d18e818763859bc2e2e1b196361c5ceba282d6c9d463e6f18a30c1426b08d509cc6f637ec5e13410838bd2c2ec4eec6bf8483fbae2a3f439b04c59c88bbf48092ac523a7b8a5204f97ed44226c57ece6822ec6798c3fcde31cbe3ad7e83a5b246194b5d8418669f216c75681b576c305db0d2a2ee265322e85917929cd4b21689829b0b3ad8d866f01aec6376190d061bf467170ff569da475d98e8350961216c30e65990b619bd2e27630cd626cc38f80dd8763859bc6285cd8dda15ba09cc506c6c37ec5d7f2d18630c4e5871f217630b38fd2c56162c30b95982761ac30b959a6ea22cc23a7561ae48e94196c058b1f0b12668b0b39850dd66322a2c4b9b19ccfee7226398c38f861be53e0637584a511629cd871f1fdcf0f)
(block 8 7 13 0x1d68ddcca190db6839d66ebb9d2c46ee63dd1ba088db9e8aa5d4c5457e25b418d9439d8eb30eb61ce42545a0e4c76c6ea63fca0a5b5b21612ec31fa85b9c74a12096832ec418418ddc242d86577eafe822fcbb1bc9c9418486b58b0c5362a584cf2eea2b317e3f57630e167396d8e2f8f04b5660f5b6cb52f63a8875ace9612d41d8cb1b0c5b4b1ce42fc5fb0ec72da8e0cd60e61062e4f5398cee72d17a1cd62b32269d94bd5afcfe17e1cc54942424468396d8c75d2d7630c536a24b551a0bac8e8d51ce7dd16ab3b25a1f673a8dac8b84b4c6a0b9d17a1873d0473bad674b8f889a9a0bb6aacea37310630cc62ccff630b375d4e1f87))))
(branch 157
(branch 179
(branch 150
(block 8 6 13 0x12e24d5b093bcab76975e7c1bc5ddb566a1913146630d66f4b8a19ac50d467f73d5c33d13458bf2337319eb3399191fa1fecf8cd94678cf1cf298ed0c3789b25cbe3dce72987f33c8f8351849acc89a2c15a6f499ccce14223b3cf70e614c1d9ccde934f8154cf1316645ca6bf172234730c2284a33c8b339c244e1fe534f83b63365172b3172454a7131991d77871f2ab8cf88837c067a58473ce51db2820b3992892a8c28ca6bb1d2938cd96e74b0bb0c6679fd663f44f6963f4decf0752327919aec4f497198c609b738e7a189c5d99233239fd464f41536d7a9de6f232bf49888d15191cefd23239dfa25ddf710ff4a6aa56e9a2daf51cefdb89b47784bd6e8a24b83b091994b4439ec23591918aff8a85f92e73acc6b9e8bfada54e763)
(branch 115
(block 6 7 7 0x2c66f09d8193e6b07340c66454c6324475d2bd24a80a3ab9519fc4251513b3959909084d16e6a58bd471f)
(block 8 7 12 0x9ea023f6726b11f42466ce6e6470ed498934f87e893b1d142b51739589bc495624952624e074b139b99391df452723bd87a29bc47d8e0a701a2d2e3a8d0459daad35a5c1bd26475824744f8e98ec5489873ad85119c399bd273963846a7c58dfa27c8d9ca85760bb23c548ea5c54e72a5a3e6f59c140cd2639839bf57624c8e81c4fefd23af75ea8c586723c87fa5612bb628970793792631d2c7c87324af98e8496b69d3ddfb392c647439ca4f228c9775c555ac9087a0a3a8f92510152e2e7f1257a89b8ea4e0617755207010bd8c901aac7494a3aaad5c92870c046f59880a4e074b22e948d592880a4e3b638491d1265d8c54063a26daab323a354bd628eb8cab4475723b45c91d555eae11db193792924b55afac62abf)))
(branch 175
(branch 146
(block 7 7 10 0x76afc9cbec272b17db3c3ecc9678a353be449889aec936495b58484aec5f8bf2832d80acdf227c67c06078520614689b24bf5d8c939d4f7b1461462fe069b17eb31698ad6cfe2c6b3136454ca731463f4953e4e6c9678272fb33acc408c925a8d4e2b46489c7d84ab857e37296548ed17f45aa860bee724f04aab456c0df66709cc0df6649da272f5829bd2753)
(branch 148
(block 8 7 13 0x64aec8d8a72868b550735dc3c648b15d90f59dec4e6862ee1ef917243d134985cbed9f0314643d8b27287ae443f275b3f8b91fac96783312e4149712e4b48acc408c91ce64c5496a3538fb0a7199037dce47e8bf6ab242ceda778edc3c3d27530f5aca864b42c6ab1518759c3eae4553d262ab9cc21efbc9d96c6454f51cec59c87eac421f93a9a4c18a316d315c9a8eb6166bb778c9a8c28672879fc7db3c2c5425faed720bf8da4c64b3c5f8b917e69a0856afcf56a8e90675fbd562bb89858e2a970529aa6731b24a290926315b1858c542962ac9b28ad9cbec354fd146cd146314c6c9189159cb9d4f71)
(block 8 10 15 0x1cf15059a4c49a9ea705115b8829e2b71b982038da9c169e5e459927535c6865d1728a820b79a1e1ea62066b2cef61724fc54c94171e2121e21ed5b189cd9424e1f3db88a8d5424eaf3d3f45dc3e26594194c6e73d6362c51b192d55549e91bc291bb189ee46eb411cf570c967873acc64a8d4e2361cec6bf3ed27538acc427d2613f095d8b30bb59c6c87867ace37857c89735428eb6e7236f911b87ac23e55a166f94c88dbe4961722861eed1de87be49e1b14628cb33f8b328d9e096ed2cc8ca8d764715a2cc35662bb768a1c6df25d0a11ea88a35262555b0694a973194454639d67391722e576678bb5989b49a7c4dab68a85c97ebb33d665445f8ef49c6cb0a8a2e55ba8e7ee6282becc4a2af2516db3db19cee32d)))
(branch 171
(branch 150
(block 7 7 12 0x2cc286a32ba5c7a8e6bf26228eb60b37aafd762547aaec77c7425d5a5d9510bba8d855b4ad8ce631692de4c78c78adb477905a8d8673170ef446c221eef1fac5ad8a517f6110f4f94a4063b5521e5fd8d264056118a446ab512b673894c7515c9db5461de24e1e4068a0574bbbe53551de25e236159873873afc661dabfada2c5c90e3d57ebb8983549cdf6f3831160a6b921cf55dc4e8771)
(branch 142
(block 8 7 11 0x1550f751b143f94e971461ef3d27a62e636da9d2c378b6a7c5e56d499bea64941bd26a3146bb8bc14226aa1749b136731f2e11c2c7499031718a8a981de440e7ab6d2c819291530117681c4ee3552b85cd04a0c0d098bafc07377a4d3e1de9311349afc1e41ab79555637189aecaf0f1722a45ca8cc627cd60a98198c31acc40d72a32b863112bd0c6b908998c6b81dec46ac64a4f20ca2d11325af5160b9c3d3d5584dc54ee7)
(block 8 6 11 0x424406063b49384cf4fd0406133da0c5c538a990170d057e2a7692a6fd73a1f1522644e0a1fb5b3fca9c152e2a74356c2c2f5b8c4c8ac1440c58c54e23548485781bd627555f96d0a7b8d555b08b539091392ab7b62c56e218c28a9e0713738731134995c49acc2aa6abb62644d0ebb87ca438526aa8b6bf60a28c1278b9cd4c3e546424298fd37a4ea6c9a58bb0f988d548a89b81db4127012ba2ee15f82057e7f16681814d4f01045a9e038ba99392fa6482bc0dab01bdb144054e59bf5cf25)))
(branch 167
(block 8 6 11 0x3ec7de3c5b6365964a7d86a976ad87b1e930fb43cf24b8d1738973ef1e1a2e7bdacc3f51b988358a314645ce54ee7928970934fc3c3594ee78ec0c8993d27a5cc7489ca4466ca0aeed87c6ed22873d236879ea50dfb2906abf52e2a4469729f8785195c87c7c2e4d516a9dcf1da88fd0b981af623703b5cf439cf559c7c7e85c8b93ca7e1e28c4dc0c59b55cf1da58b6bd431652fd09f8792e17b2973c76737104fd060a2cd1d879052262ce530fb48e724a8dda44163af710517382c3e364150f8ede55b09721f8b24a14f554be1ed239d0fbdca67353)
(branch 195
(block 8 7 11 0x1131139499c599fcb98bf18f551376381889d442b93f551662cc9b9ed8c4f98e55459bb63773b891d11d4dd56a69306a9735111b551513b62657b9aec9490f4a4415c31b598aa9ef514e6864e50923a1be9a63884b9e8b732363d4fb22ae7a2951b58d50489fcaebf212e7a5acc75873d14849ea8ed46e743b8c7c1438adcc47ee6516876ba688edcc4e49ccb6e63272d1aa8ec651fa5db43fe7a4746acb6e60d649c0c5985dacce72db6daea24545da7b2d3061cf15b9c947389ca8d8e50e8b1fac82fdaaa2de46aacc7fdcc809011017aafd66b986257f4505edf68359bcc9473849c64e72a22ee03058ed0ec717)
(block 7 7 10 0x14315539901203418dd4ca9bec58545119a6d46e24950522a456337154e363e44968abf466f77316159896bd4d6ad85d9d35b0d640526ad941283152825865b517a84665abb16da8c75db635f83199e3bc38673592db5124abf49c6c9288e8be504a0afd2a93a88749932dadd8ee717))))))
(branch 161
(branch 150
(branch 184
(branch 142
(block 8 8 12 0xa5856c069b670a5d9e9a63c5cbfca08b97fddec65d2da5b5625142e5ce2e59effa584dab45c95abd0ef39d7b8f2321cf01d1e0ede4042960229572c10c780ab41c58a5b57218ecbdbc5295aff80e243f562528f956976ae1fa8d18e831365cafc2e58239c80be55a2028d17256a0e9a310c7418ad5f976ef6517759eda5c91916f4bbd47aae44bdb6a22da5cb9c5b6522b5fe97abce4145809734b4685c9d459c150634454b14518ad294b9609d5ce9f)
(block 8 7 12 0x13f01167130b92b6ee0eb772962e6eeff4c63215a9b1cf770ed45876afd776f15a82955a88ad416035789c2c09eb9bba62041a7f2f631f60bd51d945c9269fa5dddfe60cbf2163d5f22f44fbfc67778d9452ee5dd46f78fd344e5ea404f9848ed2027fc163656c80882c04bb57105af951101a8ddc5c8ed5dd7f2640480bfc8099964d2b61abd9462a0a3fdeb3989d043b542284599424786886c26ca0fabf21286b15923f42c6a2f50b9ab87aa0c5e8eab9b1c355a3bcf90b95091914305238fd426ca142f54261a8305d1f487418b15c9133ae16bf5d96f04be3deb57089dbd2f8b0e725c8998fc6e8eae0a34bbd70f6d2be4161633428dd6c51fef586d8e7329))
(branch 179
(block 8 6 12 0x2ec4c546ad1de42e6244d09a0b14545fe1ff198a8eb2e4ad08591d069fa09093f47691c569734f216585cf0d94d8c1ea7fd8c7f96182c4e822c47a9ff631763fd5f618a373c34829eb1394ce42d2b0d7e0a3fc59d84c7a0828d8aff8c95f167058ac0419f871fe94d8e9a3e42e57eb114a2ce0a59a8867a8b011ab51a58c9d4482a974119e2e5ff4d238a5ddc4188349bfca58a331d06cf0531dc29a8d26e7a782e6a2ff0f582d047a89739edb299c8831ce5dc6890980de68a60c26dceffa8e4c28dce39f1f6f19e7f90126dcf57033dff6da88bd33c5e99eff8cd2eca146e72023fd06405934d1064db3c418ff80c153f1d)
(block 8 6 12 0x5dd7e523463b090b2ce4a6d54afa82b6964c78d8a0ce453e53558f8d13bc04e9c652d1a7db63a09e5bc7adb6523d54fa0c7c5bccf4585f30d7620a73ddc26c97b2dbc416ee344efb2d5d471d068b9cbf53eda39cbf406ca30ebf1bc7be4136c91376398aae324bb106adbbabe30414761648a32de56ed795aac244c8bd518e7166971d62f43aa7546839c99217aa35ddb418a3eda2bd519761cf395cd3cb58ff20b6da7873b46be09373d3c3fe9e3feaf6529f6b03fb9da35fd1825dfe12ec573df41a72226ea365c7d8e530d)))
(branch 148
(branch 115
(block 8 7 11 0x11d23b0311f61c6c648b98ec247e89329c49a176707f768cd7ec5ec628c24f1e12685426cf638e97428cfe40ece40cadc26ae0b37ea6c7eac47e955669ab09188fd1fb63081a8a131d2ed9454546146233513cdc6c61736314e8fa8e134f09114e7fb188c95b63a886323a2e462a9ec6790bfaaa742fc2148753ae71f518182ff1f551922feab570fead8b30ff5fc885ea442f523654285ca9cb36a8bf2ceab6384c34aa942644a13448d9da19a9d86d54ca3f468d1476859d44335069d86d54ea136a12740bf634dbf58a2cca10b34db160b39)
(branch 125
(block 7 9 11 0xe1aad143e61b39029e12d586886ae46b33e07631094e71e28c3854e17d8e15c4254ed53186942d478f868a722acf162244af8f1062e4975f818c70b12fdea710cfc7ae5376f17a31d5a2b50db6886ce5734f)
(block 8 7 13 0x11546c186a548876c6e32a10bb17719508ef6491c3f5763f4c1568bb13989acc7bb44618fd4543d4d1a2e6d9e51515afa151f8287b9fa851fad5056bf6ce474fd81d147590dc79135690d28b5514e1263554f0d42d8ebf158ca0c454fd56915146fd17b09628ef21affaa8a30eb6a98cc3af96306bb8d5ca28999c9393462b5f828f70ffb8853ee2a78ebf48b8f729e07451fec7a06b3c5632972aa0ed3f542e161845ec624612c31fa23ab3829715a48dd4eab6d388ad15ae110959887568bd1eaa92b5c205775909b1ace1b6d10343861c3456b842761a56bf6c621a9d75e450617647384708e1acbd455ca60ed84d5ee281bae260ad8abb4f50ad76c6572bf)))
(branch 152
(block 8 6 12 0xf90b9b7aef1d1fa8b91346c8a8874a97363569151fb1345d7664422eaf1322ab98ed0445e7a17f1d8d856bae2a22f09031d95f31b1017fc56be2170d18a3e6371da5b2458cb1aa76f85bec9e93d849411daf918624e170d8d8ed27b0123684c362e1826aa4c644b21e6962ceb7d2efa75236354b3170b2356967eaf63ae714bb8839e37711365c470863ab57b635cc342b52e5f8b3ab50661441d9c3b637715cd36160d52123de7a8aae6c767165768ad8d8fd17753cf69771a0862c0c545fb4b097136e762ce63a3b4a6a736340e2f19)
(block 8 7 12 0x454a28eba8c643e4b8d0459c76d68bd2c22f518e91b828ad09d86e45063ac8ddc4769097cd552a0eb8cdc4505eb1d5cafc3248bc76122e3418db9c39e1a28a61a96e78b8f54568218c1eabb27ca6a10c6c92828284f94c80a4d4224d92414304c382a86be33115a0a0a5045dc15423bd92471264343aeb2a9c154e414b961b9e360fd62d2c5c875a0cb3d968a2348b94e9762c641369789846bac8c9654f0521a295a26288db162631462c1466af54e31428b713abb5724647cd9428aa3bbc5c29d8b052e88b85bec68db8d148cc14a2951b7a971f18a4650d233713aa0a9bc4b9e3b39))))
(branch 165
(branch 143
(block 8 7 12 0x56be59e1095fbe45dbd50e15256afc85aedd63dcbfa9a0c8b8628c94dd4e1210db7bac3d54f0c9bd8e786a6f069d9c89b17b410a57a91d23a514ba86dc4649077375c5c8e90b868ab939436b2eb8b90d2daf51ea39d731db8e0e5aa312d2585c622fb2b896b15ce2fc4357e434e128cdf1d23a0a53ac758ae71aa315cf177595325a791053e46e6f18a82946e74dacc28c98b1df63d4263017aa6d7e14eeb43c4f5062c536bf8e93d2fe2f03)
(branch 141
(block 7 6 12 0x1ce53d1639cc639c8ba2f1618c770311d7393925a929845fcf4bb1188790b64d3c2ecf221d7e53dbc39d8a474f59c8bb968bb2f91d5387a8c939df3771f285d3e4a23b987a885c3662176f5176ff96a54a70f5bb862dde1a8bc945d90e1ce314bb96dddff830bf43d4ca69317e314e1828f911d96c169eb3)
(branch 139
(block 8 7 12 0x3ac82d445c8ff5beceb6c64316da39d733d1fa3551d8191d107631ea32443861b1afdc2fd18e10ef55f85fc750144c0e821fb410bd7093d8ea0c334de598a32eeb375c14778cd4eb242e50e758eb59b9e73251ea11aabbaca0858d8ea2f55d8a8d9e3a444888fd8cdc431eee8e87faed263d4eb0bb5cbfd463a4b8db474d6cc4d9ec7511ea1fa4f5eb411517aafd765463b912e8a8b54518931112ba0ec63ae1611975acdaabb028eb6c53be127fb261a176ff18f730bb7f8ad75a4c8e9fe0aeafbfc75a1757418e95bc295fe83b18e92ceeb11db1dbee6a31fa336c6414a52c42c5d35175ace732d)
(block 7 8 9 0x2ee43486d3c59a1b6fc1db41676d315d2b917157e7a3e5630b912703b38f918ae1bbd44bb82f58ae95cdbe3b310eb86893a98b3d4c81a1aa9d463a0b349d9d03476622cf532fa19b5f6a9090c584a4ea7112062a2a915182d4dd71d9e81f783ccc0c4143f92763bb8e740ebf670a8b8441566eb49d4e8325))))
(branch 167
(block 8 9 12 0x2328339c73d4c125a09f2c387c0c2a681b3d8e0a9cf622514f594dec222b94da32735984a5eb7151bec39e3aa9859a0d532a2a9c3c73a3a60e1f03a08e72e215392bb6d21db831db71a8884bb67b0f9495f3276b11643c1ec8f5f23b735dd065a43c58dcc7ea3260dc48296f28b71b984be1c82a4ae718f0fa9a2c3a4f59484bdc4314ae74c3c13660dc5d2e78edec43ce78ec0e731307f9ae721db414a486cb5424052916649496c0527412021ad43398282ed42ed3e464cc4858b331e0a3e5933921b2d16644c732cd9e2cc76dc5775f23827d1b1d11a31e270510546aa64167244cb323223a8d52ae422693af861ae5c353a0bb424d5a59be61f1b)
(branch 143
(block 8 7 11 0x1312533d2d7411862e42e58731b5c3c1d7391d62e5872db9c2c1765fa1dd6535292024b6123244b62f7375d047588721a96baee7395194523251ce480a2e94873b2440873c065b6706aae439b165b71a08e721ac10e651a2b2d9cbad875b20a26cf52defb0b6a75f70946eaa42447572b0d5c829ea1eb6d8ed445c8a70f581a0eaa2fe3b450e1bb870c550fab88ec0cb391d386ef0fa887d91da8c0c80c6e8b25a08fb111808f77d838506ed236216ed39b9c60a12fbaad1439c46d7ee18a8bf22ae1ab859c6cb390b206e1418c146d5b5523673c068b419891b0a8c76068dd04cba37551920c162dbe2a30e36e70425c355a28c9a8bec398cd39c20af98e8c584ddd66224c51f35161c3e7b53)
(block 8 7 14 0x2ee21f51828b4ac6931de0bd0adbcb85da9387882b15cf771ce2cc43dda93709150c387bb449a9e275fa090517e1cf7b89d548784161f9b89ac257c61eea779ceab410ef498aa96d82afc62b9c4258a77c3edf3d94885adf7312689d7c3167a18b1d15b15a09731ea93afafc6190bb89152833db785be82930a745854ab52713afb9e620e659d7c18ea9749666f0859ccef3784f9cebec90eb49862a4d860971314c62a4d4ee70b3b7861dbc3be27870ed929f23bc70c963b7749c3e7353))))))))
(branch 106
(branch 150
(branch 93
(branch 86
(block 7 5 10 0x53485a0cf53cc4b9312dc21a8375c65624447308398bd439bad1b170f20ae8348830cc474a17113a94b17f433d8f31eab70a1afdeb0b58a2c5e434ca2434ab49b58eba88f91843c8c2410e67ca4434de612a738fbd6823e4548f53e51a3d56624af569c7c3fda617d2ef39886704741a5d6299)
(branch 84
(block 7 8 10 0x76ae44393b52dfe1dab9878872770fbd8ed3e43b57319a78952dc76a64268da870ed5ca34e6831ea1ea731ea8318a235ea538b89520ac5071b088d1b662f54cb247a8b9262f5308e93d54b16e2e47fbcd032f458ff092c7ec224b1f98bd532d3)
(branch 79
(block 6 6 9 0x426765bc3c3ccf562850d0f75b0c8890eed5ca347e89938830d2a8d232928f9619c5c60daf562b240ed8c9852623e990674ac2566043c252ab301d99cc21eb3b45d8ce6bf)
(block 8 7 13 0x3ac5cb042e4f23acfe810d2315021eabf1f2d3439847587f6497e2fc7991975a04c3170653f9654ecce1a4e61a6811727f0f6731027929869a1c69883499d40fcfe21da68130c248c8fe1fc9766bb52a2834f1d3613cc3387119c961f220e1a65047418f925a54c23f44adf2d339c243269e06d255a6613981a6674acf420e92510d34a8d39298662f509750ce225c3c92f6962bad32b30eb599721d62ea54b71c6fd1d21a42b9847322e185da3ad66425d2474ac65061c642c239fca695648b30f23999420e1a991fe4ecb97694b2274307f39acdea955f8a4cbc22eff2e9224add28309108c9c59a2dd22378494345b8c0aeeb418ed66acd2eb1))))
(branch 165
(branch 105
(block 7 7 11 0x2931d1fe992ca22eb21371142ef725222a78b9445fefb1ea848ad5e91d394b69ee24a5385e6c0e74f63bcef61723adcb252b684c76932f0a8df65e56497c261a5443ae1684d3439c5fbfdcb41b3875acc426b355262a0838a6c9e57d411d4e657d4148b94246de84c769215af51ee15256934598bce66f23a2e5ff09216fbb8c7c7985c85cbed36933beee12eeb17992a1293105a0c7ebf2b)
(block 8 8 12 0x20c4dcbc3ce5e8b077a0ee6799cc5488fa4a735088ba1adc20d821bc77877d04de3bd33733cce618c735b8395cf1f1178f93a370c54c93c29452d0430a0d927f59bac4d8c5848ad9847ac2ce63d419a7556a2cb1c25063fc9b2121ea613f9cc42dfe27b177a8186c67aac612835f89b1578bbbc8b8fb66888bed374f22e2dd4f66897beca4a6e6f4ddbc3cd9a15d4f22f6f84854a0c54838ac59273309fc25f1775886dbd370b59a5c45879c5c761eead3a50621649d8c318f94c8637da3b434d8730737eac479b1439892bdde6ad528f30fb8f9e616e833cdeead669173cc7728629f1779bec49883258f712a8d149b7bece66f22e1cec6799433ccee217177da2deac7))
(branch 75
(block 8 7 12 0x7ec241d2ed1d30941adc9d81a46e7f66acc959c6c30ad42676396864edc6f70954258a2b462c24732b685b0d6e45c16eb1308954bdda7f0bdd9c39dae5f0b59bac418c3458710b14a8fd3292c3cc54d8d625d16f79866d44799d319b19864d3985685f26a2c748e92f8ed4ec661dc5256e37259cc458b7146863d488bb418d53171d222deab7b1a0c3995f26f4904b1ce5f17b1bccd63a4f3041c5ec63a4c539a64fe22f2f0a1192a57ab0e16c70f742ee63944a973a4c2ed64256f0f561c2ec6475090f35686f5bbaeb60eb8aa6431e16c321a30dea3a44dab6223fe2afb9b85e71ee942cef0992830935d7e56d3)
(branch 84
(block 8 7 12 0x22c730e7630ff13093b191fbd96344cfe4bc4c59b2b1633b39acc4ed7238d160deb938c718c579c7ce69f1f63ec92ceef638c9d9e77b3382449b50b144ed06b94588ed6c2e5db2b2cf3b08ed6e932f39895850bb676730b987a2d4338d6ef7095c9444cf6ad5e84bd25bda9f1312539cad8a4dc92cac8f8e54ad26fb5c92507d9ce571f25e4bce6256f5928e57dc2d660ad0f795ae4df41095ae5ee4adeb255bb4c7c8d3132f3628a7c942fa2ea79bced7a83cd32c50910caa129bd46a3a4ed888e90e676bd51a50cd32947c8f650b344ed0634ca1a6c8b9cca64dd4f37bd5f6c7)
(branch 102
(block 7 7 10 0xc31deb3076acd6e7f02b5f331a6871d6d2b9e83bd667f9d9cc1173758845d0d7215a52ced435bbdc1de3be868b418ef21cf33985cd6d430de631cd6e618c91368cc7c20e764ee2e769fd66eb162286b17a87aa84a1becb74655ac7)
(block 8 7 13 0x13715b60a9b7b2f653541978b7a79fc8996e61a2c50d16f710d6188990d61d64b3d34b3d065e30c61bec30d174d9b95b2f7372cf13a7b4c0ff637d843c639e749b5bec69d5c3ed8620a85beda679d6e3e0add469aa0c3c255ea43de6c70c385887ca484d6df6d3979cc9e8c5a08a50ed49a7ec64bd3bbd86193ec5488e32825bc7ce62642e566a53f959504b3d34a6ab7370ed5b8b73fced162e452b0c1cf0b27adc50d6e30cb71865b8beb650c5cb0e168b0c9588c9528e75b9fdd6256ef256a088ecae9273113b784c9c6b63969a39475ab6822e34d0a52b6164750db7d266e8b14a2e5362e68244492d6472d343957341979fda63b4113b79ad5af3035a455a5249158ba58f15))))))
(branch 138
(branch 165
(branch 146
(block 7 6 10 0x1a71105fc0e5f091096989b24c879fe06e721e66bbc529763ecc95387f2ec294ba37b18a0c3d0e1f6425935f9d858ebf1709615a4d39cbc649f73bc990f21efb34c9d8d397c2762f321e324649fe123245685d64aa5ca166e71195c95b410e556c44f22231f1e6568ad728992834d54cbda6eb)
(branch 152
(block 8 7 12 0x9d9ce8b05bdc622e50eb44a5ed321e39d162cc46bbd824bda639cbb079d7e7673a2c758ff45b9497b4d4f6b053cdee25c6164dc24e1f5f9d8b888d11aa95cba622fb23a59d523945da1d1a15aa5062b4d4a8d14e20c5da1d5a912e891192c70fa394dabb1e6b1a2d3e1713f9162e5cb0f21e459833b2a62a4ad265a63950e132d327ae559c7ce62beabcec798bd808599fddf6702788b3fd7e7622cd3808b377dc45dcfdbad2513410c9d7cb3abf759d859d79afcec8097a86cbefa5c448859bcd12bda08d316d95a3418b5f5399a09f16ea746c7edb71162e52f62309)
(block 8 7 12 0x759677fa3ad31417f9418eb94425d287919212e90e663d4c3148cc25d6b38fcec75872a5dfe5a425ec7498b8ff8ccdc1a7057599a5843cb35f61760e697b1b345da3f1d2222ec5b9e692eb8b9010bf8ed142fe3b4984cac2f612213010f36991d7485cafe0399116445a6a91111e6b9b0af68a3fcd30b932603171723a429c27d4d02b91722e5cabf1e719b09193a4e580c269a287010b3b190922d3b808e7b0c5e832f)))
(branch 171
(block 7 7 10 0xed1da58e53031139888d3f44a71b43a490326e3b6634372d044c6be47dfe7288912e524f2ad1099d90254b15d6c909db14a97491f256e527630e56e95d854aec22d52c529220c4f4d35f95ae5d7050c59b88eb073b4dd7e106c912654a16b32de22d4ec575b9c3ad31a0874d4e7a0eb30e233d958c311381e0c13f633382cccf6375d4e6e1264047ecc6e341046aa5d286bb6770f)
(branch 177
(branch 135
(block 6 7 11 0x61a4d5b88cf47197d54cbdd664a30c5cd5b8ca4ab118701a682e6bf3d027eb71975d9e832f24a3ae821862cdd667a9cdc3ed062deb614198d7d2f3f8b9166eb1d6990ce5fbb5273b)
(branch 105
(block 8 7 11 0x1090c315b453a96f7714eef0496a7119e861dc460ca6935f24a232bd17d98d7ea65a4c3b2a3acc926255c8d7eb229c2655a29d1b3124a77af488ac281a285cc24749191ca6184a069a2e4528e505cb955a3fcb954bcce63ac314b95489756bcd1367a0cbc2f8b71b4d616ea9318a92ca1bb943ee222fe82ad45844512671ff010a92eb96c21e4759868b0bf30d161f08ba4ac21e461a2cba371feaf97a29cbe3be4a30c61934294a728d7c30d4b294599cb218667112315522f4a0b155a6b0fb94a3a4451d1debda295d3647494baca48a574b0c94bec2f4c94485991d62bad532ed050b37)
(block 8 7 13 0x10d5fd0c212e31f725af8a195b2907f73c757f3b1017293d5144256f0173cbc52497d16de3ec8c92697a7c5153635afcce1ad2f37172548e59b929067588675ccec30cbb374190b4a429ebf3b079435622cdcb37166799cb2f4b8ad0a4a5e45e6e97b786749862a4a613facd92186b71364fae4338b93face0a26cc90c6b70c649b144bca74bacdceeb2023ad8a419011662cc36b8e0238d8a97af894d7c7f8538ad2f8a4bb4e68326297afcec1676719a61c352f2f8c88ecec26474b0ebf2b82895a86e52762b4b9a187d083a1840ac676b98cbb57ebb)))
(branch 183
(block 8 7 11 0x1861c4e617b11475a64750316e3ed3661b4e7b1f0ed5f9f6948f307172cc51650479ca6064c50d0f38ca1a212c998a5dd743087acc977591d21f0d584b59138cd951643d0360885d245ca1620b43a0baca0889a6c74476923ae87317294114985a8331136898756494d87ca4adc75a737286a09e61ca79c252e2b5921c513226ad5f85bb94425131cb3759b2444d66e7759010e589cdc5684dc05375bb9e063ac4c6a71d1319e8eb84903a0b941734d848302ad2e5d75ba0bcda6080b8ea73d1197590161d34b3d061f2f)
(branch 162
(block 7 6 11 0x47c9dc64899833725e406564bc3065e47e0b2b59897cac77dae6e1538e9e72f20256e3b37bdb4c738f339e1226f3126e88c7497bcda63cd05212e725e3cd2b9892f2cf2b40b4f26106f312b40b4c47e3239c569195896466a04f225f2b69acc8e97395cdf0eeb2329793b25f25a696b232a51f68cd3494a4a878482069b2f2f6b9cdda703)
(branch 135
(block 6 7 10 0x13d24a40559ad815abcbaeb767a097309375d4e9b2f0eb23ad3498eb1d6d3a9869baeb73709f1fc7da4f0e1fc2e5da93af8a9bb47da835f282ac8934ac76c669b873c823b4dc3871afaeca9d6d173b)
(branch 129
(block 6 6 8 0xa18808e78ed9e76127139bafc404f3293099d88cd0c9ddc65224e6f5f1ca3966e0cead09b71addce4f54d0adb9d05a72f)
(block 8 6 13 0x2332f0f38cceca9a26474a4c4dcb372b6424f3a6898a3b4911d85d347f84f5389b1871d18a56bfcd7539b8afd244269aa0cbc8e92ba68c3126ffa9cdf0ed3069d4e5e4bce7bb93b50ca184270b719dcc44c6a72faf864d04af99283276e7282d33f854e932b19269827ac9b3d7e832f1491492939198dc6bf3b33845cc9ad953a6cbc849495c6325c5cf3b1318e8b70d35c99dcb37bd85925e4bb0c4bd5aed2925065e57c2c632ed232a79d99c62898ced2f8c92f73c24a4941979132beb39b92f59c4c4fe3b57653d7d73a1b9457e925365e16195d341e51dadd066ed3cf89da0c95b4c2c6762e4b197853b1495ae60a7394912ba6cbda67127650cf3948538a7292814460a69d7e5639cd397acc1532f928a0aa58a23b412655ac92e62cc54b4c2c4b33c99d2653cdf0eeb))))))))
(branch 135
(branch 165
(branch 146
(block 7 6 11 0x12f0a0c46ce8689ec44176871e6b3b3d069eb9059b04f30e65496ef713e798a15b952e55cc74398b73f8ef3c9110e60c63caccff694e8ef222c72564c506b77bb3459e2224c798f73cec64b2a64c61a3de567397c2420a3ea0d722e4e618c40e5e735b879106b92223cab5762828c8c544472c667a0dea90fa1e4a67f2ee1e5824fa8a4c8ca121fcbba0cb3a5e79a8aecc1c7d66eb)
(block 8 7 12 0x888499773d14108b4add67b11988fb1777b14d84d4e5f192221731116741a79094440849cd0f4d7c84ecf622b39887cd3ca0a7a5047c9f73d39d4c0f2737387321c66d7df2b39dc7c889110f739cbe622be57edb2f8494d2eaf93f488a9ab91317cc248895b16e1bd66b982bae832b0f358d720f33dd72719d8f73ce6e2cc4467a3cea21ee831ef515ccec5a67a3f6b3370fdb787ba0d73313e8a98a7db6762ef6d1fab6dc662831e6b8a7613b41adc5e1cb312a73ba68e71bd66b9a09512f75b0eb3a63e5344369f515ccee131d))
(branch 168
(branch 157
(block 8 6 14 0xfb0b7418bf39d6c3992f5f83a9f5667f29ef7106598a64bd19768a50a5768a5848dc19d3e2cc59ae52a11d589fe1a7db1862972f745863086add5a3b57e8310975acd2e56d1f1197ea3a474a6c263f711197e8b38f8adc6448cf4adca51fa9a548f880d4d4af90b916f1d7685cd5e130d39e045c8e954d6e415327d87490ab714ac776aa47d876cbc8e8b997afcfe2e431e5253ced8ea0cfb49c0c768c1d6c86a644189521a5556bb5d60aae93cc79d3c589e68b0f24742a90d3cc6562ed5c8e90570573b572435d28358967731d25cbce12bb)
(block 8 6 12 0x14d23a3cece476076b23b5323aa7872c0ece0e65dbceb6476a72508ed3ed7310f91ef1da9cf42852a7c8c315f75c467a3b45ca4a3b622eb1daaf95f5dc26832b2aa3ac0bb92bcdd75b111aa80c6a979bae4b63b3909126425775f1da2e613299595b44495cc46195b2b7117598c61a64768bb928ed8e872d9ec6176b91255cb94f9bdbce7a4acbda564957b4aeda5ec71e1ecf6305d9cc5cd9e1249492cac4f9095dd9dd75b167848e3618465da2f293929bcc08e94bc25d753a6cbc125a090d94d3d7210b831a63ee0693618630832aacc61c0c1bc59bb56e61a5dd737))
(branch 180
(branch 155
(block 7 6 10 0x630cd6385ca2d6e8323a75845bacc754b4c40e260fb4bd8c54b4d064a58612989afcb70b734d42c3b795c116834f883116c506f56b358ef7086ae4ad698b334c3ecce4f8fd58e050a081769a6b913aeb54876ca453f0f3b14d8c8c369d4c3b4eb41d8e0693)
(branch 157
(block 8 7 13 0x9ed34275db5527aa985edec424e28c9093b6f713111bddb6ab292824f6aa2db41a6cac504aadc5538e876cf55554c3beab7194859c265757093166bb8298b9e864e833d989311727edb464eb65043b6e23ad5293598f9166ed5dcf6535f27a4f462a13850b3aa8f32ce7b711662e47692755c2d4e524f42ddda2e4837bd4c9e87d424b92b6e9388bb59dc63b4f2c62f238cf6be4c53d27b4dbd85db175f19a56e12fd9580c776a4e33552334d2da232edaaca6a72f)
(block 8 7 11 0x2a5db252f631434f377115f7cdee533d03e587050fd24b67c1875a4c92aeebf299e8415d6931666195b399097eabe971055c8f72b624ea65375aa4a6ab62cc888a90fab382bac61a12f9afaee832b101c3967bb87d9777b3172b257671c67697b92d8eb21e6ed2562c6cd3aecf25ad8b1cf4b19134f475c96b76717aad875a4c3988493d9259aeebf2ba097318675abf2b1c61258ee458175d4c1d6a940d26202a0cadee334c371d8e9b2f)))
(branch 171
(block 8 6 10 0x6187eb0e532b53c2ab719495956c30da6476f3538fd044a6f61db29166699252fb6d8ed4e3e222bce34143759488d88bb45db0e573d11d4a6f623a93a9861927290c32bc4c61a276b0c3cf4a08f961ca52753c08c328234e53132c72b0c3949265c469ca627831411871d067b193ea9179c3c0d2753c6cdc9e823622ed1fb09958ed1db551fb3113da9898bf4aabb6e34115562c263a3e41d2b1388c143aec7686718aeb192a9498795dace533b)
(branch 157
(block 7 9 10 0x504aadcc8c93da693d3f6aa83093c88fdac8c507f5ba0d6daaca4338732834d7b8fd0c776aa5272b0b9398e9418fb0baed599411db2b1d2106eb3b5672949d7c18aa9a08aabb42a42a6b65da0e244a6ab6bc685c683895af033712bad8adaa643501282fd959cdee0e70906639d4c7e850bb5532b40d272f)
(block 8 8 13 0xfd187948889daeb548ed3f4adc459b3d0d382859aab298498357d2e3f4929773b71aeb54d043ce322e62205c9cd6e30567530a1c0d6652564a9af38d2ce56eb381928eb0cee36185e6bf3d5547e8c33aeaa06379baeb76705ccf6be554f71ef7594cae8225280b8c0c34aa1aa1949918cbb44a71a2070d1eeaddef0325042a4d665beceb99012f781adc245b4c8dd41d75b5be337db38bbaa65741a6cbc8e8c72cd9a5c4676e3410c67711d4a70a129475174fb886198cbda0f06571d617341069ca6f75341bdc53cba29f3d50450566c54288381941264888611d619d726fa09755293c692524a3ed235923218a74e763b4111dbdd548e8948eb8ed04c349d4f0337))))))
(branch 132
(branch 165
(branch 151
(block 8 7 13 0x10d5c94ebb0bb7488b1e66353880a92891cb0d0fa31496bb17a66a9d66971665c9e61cc53a5e56fb23a3943fc0d722f54e4748b94e9759b9c62879aed4e14d8fa4a4f0a67f1ca254730faec1376d86839984fe0fa5718a4b5d84c9f41bc613e92d4e9759b240dc2c46e2c4b7b7c7ce62a31d404fe12afd3a49f0e6b35d8e50adc5cfe7323a80c0c47536404fe5dacd2ebf12b475362e453572b75292b0bb4c85cd25e74f538a72fb1f12572839b944d8e6c9a98b986d344daf566d3)
(block 7 6 10 0x324e7a7d445f853bae322dc73a98c518af918a7388ea0e32eb59c7c39e060e7b0df6be1ceacd7ef227d012ec64a334f17e498f35dd7eca54c75ace3f251fe29a57ef3259d8bb1937d1ce44464a333b5dacc64d4c17a9b888a57fb4e3f3112e12ea70b3758ff5dc7c2a2ff4b8831cc41d0d775f6483a63a9b0bb7ca235f698b326c970837f91739aed7f2b))
(branch 162
(block 8 7 13 0x11d172e711d8f8f32931d97853bd423a738face56d323a9583a6a695b4ec657c29d866297440a249794f87758254a797b4dee0e6bf15f0bf8bd6ec66b1178ca9c56e56d31a6287318cbaf2697111898738e734e23538f8e78b9170f3a8bd469a3b6923f410d3a78f513a9539d565212a5cb9cfb0a9a2273729e62a7498eb4e5f6f1fa2558a2547d3f56223b634f84750631472bf65763a0845e87311e617f1db197b23420d031d75cee322522ce5f13094a5eb3b38991d32fb1cada6bb0ed5f8bf57e4a1a6c5111aa84ea5722411ea5924a5b50e7aae6520e54051b6120367544b1b1eb3db43cd365354152b4c4056e24c4d9fc2f5c8932027f1ca2f2024a90128a757ee717e92bee5f03)
(branch 171
(block 7 7 11 0x1224ece61eb433f682b103d57329a0c0c5f83fca5ea314476869dacdd62fc16329a192949676f518aebaf83f5eb2922f31a0b2410d94d0ede43529495722e480c945c8162715c9fe872981b9c1eb532da1ce9b318f8aac7656d3)
(branch 177
(block 8 7 13 0x314e74c44b94d1db65a084b9acaf8978c8b35faee2e1d6b318a4aaaa970bb7a9d75f10d57dd6e70b12bea786bec1eab12e848ac412d6295136b986afe534302cd763b63abfc78ff12e47492de4a0aab29818ed1eac51db195dafece21b5112e5d89786d9418eb10fbaa992a786ca429d9a5d8bd81c96bf3b0eb7f825d4ef53ac1850662aeebe3ddf6445a625c8b91d7489d9cd4176aed7f2b07e9cd7e3cc93538f5758bf5d9251815464a474146a325b4d35a62035123a1730386ca475cc5ce14fbe94f27753b2cc4b294372d445f8bf25dd2172f36996f758bf112972c23a57a5cc15ea3872b77b4ad9c5f9d30d5dd3632276404adaec39dbe9b1911a1ccbb7e8f30b35db245d97e890bf7285dc64234fe5dafd2a73a6c5e832f)
(block 8 7 12 0x4c47a91d5c81f36fa6d4e631f29a8b842aec7a84ae3eab030b3758f54ab245f97215586dbdd6e71ee81bee534323a47d5fa08b31ca3163abb34dd611da0c7def2b08cc76a63ac92d4c34e06bb232b2a4a287414669b010f7a0cad2a535117c87da3343232287197ed04496a6496be207257d87322eb9406834d7291d24b5f125728eb8eb9c3364afb0f34756234ceb5c8f359c66932f020d76a764841a9e32166c9172e715f2cd0625592bb0736295359a5dd6404336563d59221b2b5cbedee55439e9f1d29a8ecbe073b)))))
(branch 129
(branch 162
(branch 146
(block 8 6 12 0xbb1e624cbb72ab44eebee30b77285cdcd6313bc7d5e6ea1129a98c39791115b5109b2a2c7c28fe71d8c8fb96befb1269d844c45cbd3a7f5bb9c585412c649d7e6e1e6f52a7018f85cbcce523a72a84548a95c8a909b5eab4cf1197b4c4e93d14180a75425448c9636d141405eb99172950edaa93b30e02f912f898a0bb43b543175cb946a31c4fa6c2033baf84ec065e0bab904ca75f2f5cb9fc7a8b972c7ca22045da02f912f8989b23b195cb9512bf)
(block 8 7 11 0x15176afc4649d8ec7c63e828b88bd8ca0a2f6f35888d3cafb1f4149cdc2fd228b8ed17a5bb9c526a2d38e830d72d32262b45057f01288bd618e5404953ea74b7a9e9d95f1f6f7bd8619ae2f3788cbc28276d54555da46683671f6176bf899633ee335f9d8e73ec2ee323d47f7dd7c1f6931dabb238e73b456becbabfa197b34c8cd0c505ea2845bbd6aa8ed4e3e222952daa0aaa1911fb6d345563a556261fa5562235186974aa7479850dd473aabd65f29))
(branch 168
(block 8 7 12 0x29e1774f8bc64378b70b9a79f5061cc7d2a6c329a8bb957e2b461d4da71d23a10673d3c5fd2e2e2334f09d3e91d2fe023cd1d7ac7e83250f54756b23b538f8739f76f086a6dda2ab4911d4da2deabfa1ca486886d2488d56be05da2dea086a6d735776afc73d3e3b3b0b7db62e2dc589422deaa910c77a824d373b76ab61a1e6f51eabf1f630eb2202c37a819ec6f549d7c27854d05423cda74f92825d374f1d6a7dbc758eb335163ad866b07998e31e9f3b3acfa3ad86938ccdc2ee9e102859d85aeaaf51e61cf6db1c5e5213bc7d5434ec63aca24062e1dabf9dcf6223d4e70f273880bd57f6d187cc87aca6d606d0fe5d7aafec7410b9172f37ab4e4a52448b9476d545c9220feed5bb9c728529ac7aa6e4a61b4e3b2f)
(branch 165
(block 8 6 13 0x45bd473d3c3adca7c91711772c644e8b70debf7ad063b1f045cf6768bcdca7a221ef4947c2fe93178ecbc09d5fc763e1418ec7e7a1d71f979370fe7ccec404939dd7c2fedaaf8bd05eafcfe9b1f669bdef24443d57f01b2cbc1017aafcd397826cd37ac76831fc084dcdc4057e22ebfb19a67f29e2fc7cb06761ce9b21a75d965e931a623ad33ee5ef7b489dcdd4f0bf9e880ac75f2bebf9d85fc065e7f29e304fb232afa84275eabf9d8f5444142f94dc065e931a63ec7a9498eb4e5ef71f2203612bf49978eb29b1da0c7f1b25)
(block 7 7 10 0x1eb0d94d0c44dda44e3a3b64b3b24a129babd63e7e83b6771d0ed898f5b2ca687412822a7411d2554af91d6191da9d05eb298fb4caa8bfa091702ff33014dcee4a0932c64753a7fa191d60e76bf94b9c556822842ff1aad768c5101186f962876d8c76a4ebea1093afaf662afc619017ab4e4b37))))
(branch 126
(branch 165
(block 7 6 10 0x12eff3ec66820d4eff0e6c71eabb95c5c97a2e34d4e72c64b8814da616677acd266e16749979831732fb49b4d46762ef6f151b8951b4cec56cfa25dff2ba08b3394b4877a48bf5be8219349a8bd62f1d)
(block 8 7 15 0x25ec325e85d4c9da5e4dc3edeaafca4729923d57f2f0bf8e9861932917f1d7ae4d0a20c193298bbd59b630c91f666d8e864666212966d8e6e45c98c643b6331d97dbcb1a3258c72c651d9788ecbe56d307dbd4305f70d948a7257414163af72762b72f12f8e8b11565343b7853c6429dea8282b94f432bf3b8ca0c3d6863fe56bfb183d4c342cada6bb060ca68644e5e16638e32830f5a18ff95afec644d294bc4668697aec979cc23b139b9297da337b11d7287dc5deb636387dcad192925266e404808de619ce571d23a97a5626495a5ea75dc4da617afb1055b98a256d380c75ef450bb5f9a6276bb113afc5c69cc48bc36564ed370bb4de9f0b14350592325771794898b944ed371e59245d7ef520a1de930c74593b53a0e6ef70e5648e51db2b5faec50425e934f9b8c395b4e3b57))
(branch 123
(branch 165
(block 7 7 11 0x7dd14a6cac4ee5ea0886b4ca89933b1e6314de2f6531bcc55382e4eb4969cde9f1d111698f31e78d21a314c7509a737a792b3cc39bec988c68bd4dc363a58d730f5b29515069b87959e6d397c9498a0a5b95113ec99d8b929c8eacf3b0b3ae53e20ab9222c77d9cea625f0d0a79ec443d67b05a185c63b3154c4ace64944370f2b4dcbda71f)
(block 8 7 11 0xeb444a9a762a6571d058e9f2986858e56a99291164cdc4465e2572f095c760254deb1fa08a7c35114966ed313b4949293d4ee3ac554838e3b3b27669c7d6f050a96384f54f1f12b4ed5a29a4ae1b29428b6ca495c9552c77a892a1a88ac482a22c7669634acb191197869a0e3ea712554a7d72fb1494ec3be77638e853e1729256a8a171d027d73415bc7e0a11146963a1ae45ca7c54e3e47edec77d95b283532a72f1f24769256c5bd4e3f6f11d978a9d04fb8f88ec7c8fc06de8515a14f2f8890526f018ea5da745))
(block 8 8 11 0x18677c9472885b0dd31d0548e6b90a156c747287966c95da2745bb049516ead13e4a52fb1ae622e70a908561a8456e3e23f2b39d05d2504a0ca44bcb7a5856a8553257a8929871f2532f88b4c54856aa42b64a61a56aa47e3a50c19c9f4188314eb34bceec62775316230f1d409672775354d049bb0dd222e1165bc5e6f6f2831f11750662106a75066f5f72c64538e5a482dca0982b3b7cde3a292bb16bb2dbe523fe5705))))))))
(branch 112
(branch 135
(branch 95
(block 8 8 13 0xa5cdc12e839badc54e562a3259bddc5ea9a2df133d854b1c75b4cc63ec3b5552a749b9a344adda5bea6b139cbc989139b84da6eed0674db4c165a4dee266397898aab5726ed31639ba0c257297e92b06f4b75c94fb26258e563166ec3c195c4165611b1db53abc9416325a5cc4698a9418a0a0f072b2a620ec620ce243431bb6af3b2b8bb87ed2e63730e61cc399c5db3b5b8a9a273b2922a74b9293b7d83ad24284b139d35db73979fc24b5712b2ef5ba6b4c47652327791db670fba8dde4b53a08949258dd5c92d2e624254b54e771f0a13c90a276b122777029c95634da7d8e44c2523ee6223aed9d9c56231542573f94b0edb1cac76a6f534ec9daa62e4ed27a7c56a1ce693)
(branch 91
(block 8 7 12 0x131a58ed9bdbc1cec6a9bdc2b92f0832ba2cf74b8f71064ca5d9a2524dc8b8ed3c9b9d6215fa3f51972d044bd37429379c9370eb0af3772d4479aa615e6f6354c95a6ad226618399167d1161f4e6e50f32031f72a6c86a0a4c439a074172a74f21bc76b0d421da4c4ae7ba2c54854bb63e2829f152ed7bb1c368a0a957a7f4188ecc48b14f26ee58e889af481a962a4ae0b4130c2141f6830517b1552939232855692f1ec4bcf7b1984a99414bec65754c95a6b923e495ee21a8b10d3346a730961f34112ba0a624f39a743989dbcdee9b3c8eb053638eb0ae6d27a6c282f9379861f29d1fe0230c851138e9fdd66321280909283017c986735088b40c4de266325e424fe731839bb0d2ec5)
(branch 97
(block 7 6 11 0x494933992e21b2f24a4c6362ab672735397bf5c6b126e26f0d13aebc184ec34a984ec34c513b059b90d13b051631595bac2365624b373c89f6082e9cc9cc153aed4989531c7321a82a743b5055088ece5054e97486b163eb9)
(branch 99
(block 8 7 12 0x82a34bd2a63f4b1c94234a98dcc41431d1626f899018dce69e293251637e846af4406b62069d89bf6cea4d065ee30739791d1ca8ad045e87358c95e611a2a4de730739da0dda1398189d27d06ed8f96309f2763a29b1526e314e54f915314e537c76820e7674dc4a454d246f4f92bcc9da6e43414da0aa6c7059591b29bb5264144e95234d171d0a5a6ee517ac58e84ea7c4dd3b8e93709d4693f4d959be0b411ca04b4fa55064de3a26f4113995d260aed0bd08554c74418bd4ad26b1378ed2974d257374f8a4bccd397c95eeb9)
(block 8 7 11 0x428854993726efd5294910a395234d0fd4945224c4047dda50a573ecdd7a4347d926fd12f057a49850a215532564ab48292b7292f4591d2944e63224e6ead1e63cd01a08852a7398caf64a2a64bef72525f0d7dae42755a2b4e638cf20e68550842a6c9291d10b2533a4c4e94a3ed0a4bc42a4e4a736487d08533a4c8688cb96821bcc9929cc8b0de28516b9628a9c7c3088ec0d7245a0c1066d148795c98a3ec3b6c6414ed7590531677531360de76a6ec73733a4d829f)))))
(branch 105
(branch 151
(branch 138
(block 7 8 9 0x2a428d864ad6b52ca6a703adcb2554afc44e825142f6b2c992941256326c7251929b16baaa83137a8b7132a9b2424b3d32a95d6b31e6898a50fe8d9e8f5618f39293d0577994d2c658e7b6172d9e82b9)
(branch 156
(block 6 6 9 0x11115a3ee7b191ca1cab95481acdf491722e552e5539871d029f45a4ab63a5bc9b8bda0ab626fd061d8e562f79503fd3ef6a717381ca63e283672de2dcb78cea79bbf6262da61cde3af5)
(block 8 6 12 0x505fa53439cf5caa109ed4e32095a9bdce63ad2eb323a4a4a9cac92cdc94885b1d05ea12512a92d357e02ccf52ac959b96122e4aa95344e52f510a72829ed6f5aac7606474a0941948b1cae6f2523b6f17e49494caca9d27264a4b2aab1db7a145ee265bd538ea5c525558ec0dfb5105cbcc7acae4a5243d537a4d3c7aa6f258e8e543472c4426cb2c369f1d81872c74a6872acd7a0bd3f8bdc3acea7251664ac7db252a23ebf325cb0d848b2a131d2ca596f6155568ad64d6453e922aa64ab6b365868cf0f967a6ea7257ed2c5682ecadea21492a92ad8e8e515b1d758852c72b2630d1ca958a9cad0a2b2ad2c6565cb0ba5c949285be9629d234956c75fa4ac5ed34494257633fa5542bf2d23964a2567daf61a14a734aace12109868c3186a74a50d7ac7c72c445394905f695cc760745)))
(branch 155
(block 8 8 13 0x4642b4a4931526ef4b7ec740a77715a938e829a8e171b23aa891d0bbacede47616e58d91d0bf549747fd8ca6dbc39552b78ad042cd412de2a1eb1550656203311cb41152568cf0b8da6423aeba29290f55bc762a226f922a324b7235cb112720d26b75872d5e26454aabf59f1dbc872c649c86b75c748ad7e824647eca42e502469ee4e4526ef4b7ec769ea705fc35d64a42558e1b42569a6123b415cc5414e3a146b985c6deac32222c70d18285bf454d722cdfb3994bec7c8fd2b85495e3651495dcc80d2e161d7450fd4989595d0b571ca545578daa4a0c571e2171b1013950e4c63b4b08723a857c97358c3f6c37ba9ce69e15785bf4b5ac62b50d22a6d475372b23a30ef58a93906d56c742ceaf0b7ed4c10f57548a91b45ba1542f96792b1fa8887eca6a658cb1cae826930c28b018d8fd9cbe6bf25)
(branch 149
(block 8 8 12 0x22a9367cc3885a1509a08a919d87a2e3c30d2611d56a4cde0ad42a4caf57061a155723b4b7e80e2e58ea84b3848b74262b770a5c544e60af79290d4f61220af702e60af7928e584a6eae4447ac548a94f6b23a89c247bbeeeecf272a28a2c7682173057b87ad046190520a852a68345094bd68339b388dd0430e3745a985163aeb18705ab8b70fb84a6e971f02864afd949254241fce71b7c82ec947ec24a4aa31ba092509382aa341548598b37cc9408face0b4139c6c888fda0c269629661cf62a3ac2e5265f20a69222fb20a3f5f3251ea2f424ce64a6c6fd92853603050e7258dd04508f509d49c15721fa5ca149d53b0e735f)
(branch 143
(block 8 6 13 0x46c54456a1745ad90ba5d9c8dd4c2af037a87ad4c3dea63d607578e8ad2aaf52a63dd5b1da2ca42be0f77b7aaa6364760645440df75122a15253bd55a4547fbd60229dcb45a98505531b061bd5558ec0eae15a72937530fb1eb4172a2aff0a9bd6370b0f67b915171abaa65da0a4b1da5cc428b4f8e8f53fca4a83578d91b23a474e5848a0b9636424f7b79cc1cb058daa4282e50b9a8bd63b031417a9ff15a98b3bfc5f95a3fd92326be8d1054d9097fd4c2e472afdff4105ea6e061ea9ba9c76973d1868e94950616252f517b7ac2c5c837d063b030b3729297ac6e9e0eb56c745cc54a09323ad4e7db96b63ec729ea1726fa0a4b1d1f645571a0bfc2932506f4f59c2e9739)
(branch 141
(branch 167
(block 8 6 11 0x37ab43fee62ccfa146b9808b7b79fc1eca356839552f959b3c618ff20a7fe2d723fc7f9bc1bd725d56a4c42e961f34bb294b9e85be92fd3d49e925a0c765247459b9451ab48e9ca568c924c64c2c9f4b0ad7a901a283ecf47c8fb6f72aa6621730b17282bfc2752af9061b1d2630e162be61264fef59ce6c03e5670b30d26821458ecf5522b43d63aa994851a1c404ad859bc3957256864c2c5ca4c9f4b142568c3a9c0c3d4a60a31acdead8087ac04e54389313dfea99884ebe428ede2b53d928b34cb944a95a1f2b74c89d61bd6722f)
(block 7 7 11 0x30c505ff31067a8c933392524a5f9fc2e62a9ca4c6e494cf59892a650935d7c618c39c8b330c30e825998dbcb786f0f937dbec220264bd44988ac0493af880850b963afd054afdcaf9b7d06624e42ce02f992d2c23b49828549278f101399275fa09254f4929eb4914915b25a0c765211db7abec31f2a5c946182a57ee57c85e6a75f92d066357))
(block 5 9 9 0xabc9494cf482967a085c9442e519c18b908d2326f72a9eef6f8ea5339))))))
(branch 125
(block 8 8 12 0xd2ad2328d24a8cb245261a4eca29495661b2f92bf45385ec945eb965f0909cbf62e2b472c263297095b06622cc95d169229eb30e64e47359b3dea51539059b267a1667376cbe221cb4b2dea2d4d290a7d4e732f8c93713795b3ca28a59cd6651413e733cd2e572f9280ce56d4ce6c114b41a9c152f541479a88cd0668e53c92ea745bd85050519a79a8d4ce654c4f96b43c144dcbe96b38fbdc304b6ae51a4e4a2d4ca2c36aa30c5cc4429eb19668a30deb318b96528b6f2733b0a0d3e8b178c84ee1ac117b45086cdd862c59f631379e8adaa861bf62f39948e50c398bd484897dee9e2132f18729a9d144267a19ef998d2c619ea3d519a78f5a5ce63f03)
(branch 130
(branch 141
(branch 95
(block 7 5 9 0xc306722e7f4a91f3043d9fce6b312a0c18fd0522429371272b11f9dae3418aa7c30e3e458fe4dede12527d16530d622ea67323ec342a8435a3e8b87f22e26112670fa7f5985bc7422e022dcfe25472ace3f412028f95342c94e6a9)
(branch 55
(block 7 6 11 0x8d18eb707cc053ae303dec6734f886a543aa75461cc8093a25492aa4ce9367853deea304ea154f1b8a7c7626936392b2dec196f16fb8e2f1f371139ba72284504e69ca76575f0b8d5ca70b0afd5e571f61ae4498cf28222ecf9bdbd4606f5f1863946f1f24a3e66ecf1179c8ed42e6f6f39854b3caf8c98fcec618a949cdcceb3)
(branch 155
(block 7 6 11 0x31cc311a528c75bb144f87321a9d3a8868e661d14498f739a7c4069aa28593989330d0a4762aa33c8cf03a97527253b44750a4ace6c350ae4518e633ca5c944f9527d30c5a544a8c94549f4c32c83950e4f19e730e664877618b430d9a19c734a964f2b3)
(block 8 7 10 0x47449492a7d9219a2e50b4f8ecec6398a33d672b054ddab9678932dcb3172534c550d0433cfe38d8e7ba7ce459859c0480d064a18a27d73419585ccac0e649bb57339468732dc958c39c8ed5c9c44c92b4e586f550853602324a9c0677252922cc50a4c59da6832b16692899126c31869d1c6cd508c512619c9d61ae51b3923d7c5b8a30e6b762892a8c518f545a848d5c94f45c3050e21a2e9e4e699598b708d518735bb143e9255184f9f51a28c63c5c86a3a8b50ae45194f13c519171f4fec91bacc660b3a8c7445d672b07f5991d27d722e42ce02c5a0c9451827e767d5ca344598a31c8e9472513e2158e8b5ca848f4b))))
(branch 123
(block 7 7 13 0x6054f539630b321693b8963a9d3e72a2c642cdd618aebb781455c9cece41cec55e77370c537dbe8233cab85270693a59bc38ca715b9ca8cde38d6f3ba7c7420eae0938ed2cba9f27ace69e19f4b166c7ce66e05c9cc39a0ec22af599bce426f63ac863dde96cf95c944f454e833b2761cb7376d14e62cf3b09f62d0c4f8a74389f39d4c53c839e96192ace971f)
(block 8 7 12 0x1151ca2c71722f3914e3f5674f8e8e5137149b1a736f8b8fda7c74678cd1e4bb2551d2c27452a56ed5c84ae9ae5139073b0cad72ed8a82fc9d8b1cdd7f498ea8458e7621442953575fc95fac708bb05ca4dc29c5253ac32fcbb6f8e90109f0d186bf17eff958c50bfa9c04628316836380819d27630e5a5941b1dc633370c3af8a917e7f2be7907f5c87f5987f5f99ec62fdcb2b8a8a8b0c378a727a336032baf8cd1830b476deb309522c46a16c614aed13d95a3582b92c61fc59b065611ac122f1db7b1672eb)))
(branch 100
(branch 141
(branch 155
(block 8 6 12 0xbf22acf12651d3c9e8a3a791592a7c1cd9e2cd3e5454ba791592d94a4ae3410a916bc0ad2a15f8cd1272559830e92bfc3859cc44e6cb2525741348495cab324aad60c74a8ab2125a5c348ad0453c60d2541b4c770a2734f1874918355e4b5923aa4ae341be851d3c7ed043f61b2523a7ab0ecb0b15fa88c5ac9594e4acb3452d671508ada6630d2922848aceed31dc2949272a5a922df63a0c74566969cc94a5c56fa3accf17e14d47830b3b7b0e7b17)
(branch 165
(block 7 7 10 0x18c3dd77a99cc29a8c14d4614a7b3f91722e8eb3cf730e4950bbbd4ce6b302949e7f598c70ff62a8c3f8950ff25a7acca60ad39a7c3faccfa27cb331d3233021a9556a7c22e9510b13aa59eb33984945db9ab43f59e85acd466f0a1498b33f93103fa3542568dce6bf)
(block 8 7 13 0x1092a69dc94166a3a79bcb7afc54e4a53c31566ef8e8ff8a8476de63d3c29819e4aa959d5c2f5c64947ea8d5a2de731ca6712aa359dcc508ef9291f9d8a323eb324aefab87ba8e9f8737839bfc495ca1cd5aeb25607f54d5e4afd5fd043992614725a0898a8d1a2cce3618639f47ab0e5242428cb3b0c9484859d4e4b6524b4112651a345183e97d269f9d9fe30c069b1c95fb4112b39bfc2b4a93e87ea8587290bd8aa4a86ced7e1cca32724545994725a088acc52b46c5c3d492b3d2a2cc51d2587290c771909469092af25348ef4542cd26fda0cecdf5f)))
(branch 123
(block 7 7 10 0x255673d25ea1943a7ce40e58c9398ede54e2931d223512a651ce69f370c58e8f547c3d66e316131dab875c7ca9a761d71f95c76a229cbd166f5072cde3b199cd0426225ea0cc5eb4d1432a6b388cf63e062c466f3d8c8ad1cab318a47d6741167091025247ed3d5213abd6288fd042cef74f72a9e3b4b)
(branch 117
(block 7 7 12 0x23e36cf51d628a524a9566acc4cab42163ac111923b2559b9429452acc4942ea320baa194a5e7a95628733fc88a825353d9796f4bea6b372c242225d5f84aa132b14a4d89b24acd3c8534bb257294b0a59b65e9784d4c24d1d22ecd3c90b72cdd6715)
(block 8 9 16 0x424fe7315a831179b9174254f2121fb17a792c424fa97a6ede1f43149597c24fe0fc37a6c475fb4f85acc8a915979310be595ff43318529747d2b506096e51ca396127d0969559a9c4dd257a8a0bfe1225c4c62e4258aff081254ba4c51a204a90de95b194309559cec45e1a2cd2b633c93750dcaf58a8b304693e32a73fc2354e92bd446895598ff5e8ff0ff62925599bc0924a9227105da09e58a1bc8759a9dca60c54a089ccdd0d8b8e5277411499bc5e3a0a959b941855ac192bf414efd9287f1bc434533f8388d28d1bd4ec51ca3f6a686ace5f09a5a8c24b018492f42457e8617f6f97851d0d4184c041765e8e9392df2f0499dcc51a72bd62a45461c948a94b92c745ee2645546275872f12b4682f8faa754bd44bcb1c95521418b92f8483fa164ae550afdfac7))))
(branch 95
(branch 141
(block 8 7 14 0x24a9485ad671f9dbacff1fa7289f2bf2b12a8e8fd3e64aad0f94ab1458c92d7e56e5202628c50b322e62e5a9dbce60d67313e9323a7eadf4d15792a1c1731da1c2d0a1ccf910b1d2f42de24af98fd4ce623e43be566e510b598599fe262df530fa7f39bf552474e50b3abc049ddc472824d72e57f898a55257e931474c2af33b80d4e2b4110b5998627c3e68222a54da616b31acce13e44e2a93639171f28bb3c45c24a6f56be46e9339cdc4589d95d66142fd4ec8092bb19fd2608ee515792ab43b12a56856aaf2554acc2bee5a08f540676454f927725a9c7c588f68b99e3f43ebd56e7f10e8b8588abb055a3bb9837a2ead15a3795a4ce74b)
(branch 117
(block 8 7 12 0xa1ca4af859d2e3f3b0aa2769592f554a91942bb423b2b86842d0c4b92b47ec28998c7350b94359324f49523a4751ae527694a4b0d5092512a4ace536cf49dc342456f1d59b1410b1f5893e2771f9591d0850e647d66c130839cbd1725569194744bd2a25c7350c245991fa588fab553257282a49dace3f7b26215aa992925b0d043964a2c7498ecddda22486a644284ac24c61018ea5d8622c4ad2ac339a8422ce6ad132434ad308e6254fe2648eb0d2eb362d14425622169f12e11938a2cfa27c2ce764ee6e838692b11622cab554aac44185145aa5da2147b27c4de6243612a0ac42ab2f928b92340f7252e91a7da0aa5ca24461a64408812652e2044369a9948acd8b15)
(block 8 7 14 0x25f1710198a5e16656ce72f8bc5421a7311d40536475013face5f091ca09576ac42544acaddb63398991da72ac52e27c2344aac6825048b82351da59ce82b17294110d10ae528ac516f50934d92f39872d0ca1a2c2c65626f1d4aea673ab81535526ee539d4ef6ed8a835841a15262568325897c9424dcb172be1644962f4b49892a4c2347b4a9fec72b1ea4a895768e5137a0a564b53399370f58ed0626b1226a183790a76c7485873a9c96c6a908b8983fc4c9610a8b42442c95361378b94b959bc12b4aa4cdf6309f22e4b5339a85fac7)))
(branch 140
(branch 75
(branch 165
(block 6 6 10 0xf71d63ae2f6f079c554f538c50c5759032828edc69e506bea7a1cc47b96b30427ac5b8b962e17a2358aa317a8329ef717a50b954f370eb293090b353831612b3a9bde3a3be1a5ec276b353d4e2b2f)
(block 8 7 13 0x4343deeb539e8bd19b7521a31d0d336ea9519aa5a6cbc9d9ca0b34ab342774d8092f72b15d638e064a462cbc505cb3714e2dd16213010b397b958aebb78e312a186a718607932ac54eb36692f14a4be9a9114d97c058aebb1c5481845ab43de9e8ba548b9e6595caa722e619030eb8ea7a5ad0345c5f6312a7bacd4f29a19411631d9d90318a81c5cc30cdafa0615f75a07633c8a1728ade3c799bdeea79bd1497953b7b0e60853b15ca032af54f4f819172bea714ec525ec30832cd4e45ca762853b3453b1587630ad5b8816298620c31b14c3b1a2ca988d286825162ee5758628bd76831af4b1a9e6f53cdcad8a7a9c5997aeda9cbdef39))
(branch 65
(branch 165
(block 7 6 11 0x5bcaeb917b010ff2bf3b5e879af6823bc7793e4b1524b0912653d4e0915e89f45d82ad07129f1f8e8b1c762eb972c0c14eb33c821edeb3117b7a8c5687d2b5462b5664f60bac4dd258e88b07d5994139b05ca0e6b32a64966f1d66bdc4583742845af429e2e26ef78eb9572c7)
(block 8 6 13 0xafc943b6761295cd0c76cdede4dca9963a0ae4e38180f276ac676b316394a6e8fb0dd71519a13b8aaf5e647492ab44f7124dc5395a6172dbca988ba1b35ee11d5188ecdc4fcece627d0ac10b15384aacd86cd7587983969f1153a2e45e53432a64a69a16e9143c7d3b22e2828bdbd4f53cde07451e62548b7688508553a3a1b430a55dab97285ebcc28c8b5e847e8b175691f11642a9d72e5818ed1da5385399ec6b305cbb68657c334cf37b1b0c4963a0c2ad24ab372b05d60a775d6c29d3d728a9d95db430b366872ae58e085b2bb6c23b4cd48cddef39))
(branch 80
(block 8 8 12 0x63cec7bcbc4588b56892d05cb1b23e9d92542861bad9a1872981d1449572618619ec568c58ed0517392767184299b451173975861c7e0619aed22c94b0e3633472c0ca08e318e6b9d8ffa68ed24a5c93c5e434e5172ed38c6c675f0c531e763dc62a14cd979030e71f18f3ba2866ab46698f3b8d8758eb4592f7bb1453892cee364bdeecd2822e42358aa31138eb1e9ee59c9bc3c9ca396060c575ac71d7b8538a31bbac29dd60a746b15460a7b1c758ee503163b413789527a9115b62a8d4ef79c8639bcc310d334df3b2d2ed8dcdc2e5163960621a475cab963845c8b56ac59a3dc72a8c0db014fa2c0eae55191d4be4a1471d3ac13e73a0bdcde0bd4d1ef0b45ae41eec72987bb1c7b9ccdeb705f45847673433d91d07b1797428d0e5f3c893046a56de2358ea337a9d8b4b)
(branch 155
(block 7 7 10 0x50456d2c4f49dd969e29dee404e51db3b8dda44aa3a30c31d0aedb2829ee2f719b3d6281a5461854f1d72ce481881b1c2f4c15695b62a8e2e618530d63dca6850adaf55a19a8762a8d4f452c60c1ccd8c5c98a6fbe8b9618b976875c04187017590151d8ca0b954f15)
(block 8 7 12 0xa2c74a2c0c8d8ed28ab1d066297c542b439ae5da0e6b961ce47193b09f61c7dd60c38bce6063fc76ce431d262b5473b8d9031da3b6721418a9f45c95aed9dc6c675f11d9893610f0351879b1c3955a25f0162a8e821263149ea31e6c78b8a312f51b161214658d8b0909f398e5084cbe02c5060c565eef519f440d8e4ed0a2027923b090bee551a9c6628c868a362c24638e529f3b0e217cf33151a9c3f4b11d608f713e538da31d1b51d3c47d67a08759cb1d8bd2e7240d1b22e40d4ea32828fd2e621c653a8c3055a37053b36e657e0612651d7e366722a1c657d4ebd2e5e6c79d8cd146c518ea729a2f6f363c5461a2e7b86d63ce46387314ec779829b94a0c550951d2e5e6f)))))
(block 8 9 10 0xabc943ad0651851c5c9956b3424d4612624cc6a356875a06975b872a5d3222e89c0c49bac296061ca811bcc6970872724e63a8d38848a54dea353b144ae1a80825e0242b163a23b639c853c4c7ac5e060ed959cc434abbd572a38db0c17dfa61892d34538a0e15257bc750d5c828c738ebdc35adc9911a10a818e90d818319471d7ba9d8a474988fd4e63aa714d4e606c31865c6268b8b8ce63b4120230cda46d398e8e507795d8c505ca42ea6531ca2a6c6a77ec95eac7))))))))
(branch 105
(branch 155
(branch 121
(block 8 8 12 0x4b42d72d9887dcb5ff111a21fe96dc58a4bc75a8b4172c645e8eb95a0640d1134824d722e57b032bf2b1de57a0814ab981bd65e29429d2652d035bbd5f325045b3e9e2032b928296b5dbee2c50528fcbd569493174b5c840517713e58af7a2872824c4f7762dc4d118a929a22eeb6d3e920a117252a9dcb4fb8d2c34468d9692142cf30667845b945b98a6ba7a9cd1b8d8e720577ba2c68ae339072d045bd3ee2294e5a4d8e1e0bd408ad3ad24a587ad26027d057b88a55e8575bb465b1d)
(branch 66
(branch 146
(block 8 6 13 0x12f2bee714e2530d7b9cb4f0ce46d39273450a59cd3df2c3142979395868245467c2d92068ce4bb410a9d8cda9cab2a1151568a13689d272a1689d48ab2652294959294f672c304f5385d1cb3d0a2c04bb4d50addf2f525e52d920a186ce468a1b1594bac43e2214f60c5edaed31b808a53e49b2530f17a0bdb5a6dee435d7450bd186a2d36d62943054a7d14aeb1f2c3abc6f0214c75a5f4d1fa2232f7baf47ba223d5f2cfa59693ac7cd642175756e522949b67e04758c57cb041debda9d06731d)
(branch 142
(block 8 6 11 0x7b8c5294a21f35934b042f4d23e527010570bab7a68f75ed0485a1e7b85ca0542608a5bf60218b5b44c528a107ec540d345c85b9754a1745299d03291ce7baf6828b0911d6a152846deb4f1165ad8aeb4084094a5f10249b14a2113a7ce4a0c565216fbbc6c4e6df13113638a52985bb076f11ac72fd3d9ea71d2a68c50f5b8d0672142eb8790f17f57217392b2a08a50ae3d69aa1504a660874a9450bd6e36f8d8eb046a054ae914914b71a0bd62ac3)
(block 8 6 12 0x29f4929f7b0f75e840ec7452aa3ecd1a2ce61a3fdcb1103a582c30ef5eb467230caabfe22514afd8e831522644d0b2be87d060230c7abe61a05eb0cd19c969a6cbe2a44e232b11315b458a82dda2f516e29d870d7c8b7c56171b13d888fd22a7ec4e824550b11b72858e7aa58ad0413961b167b11b885cbfc86bdc8a885acd4aeba69130917b9cb4f0f797a163dd13a0a2c4468a2b5fed130d7b1907cb0e1e1f2c39c90f4e412f6348a1ec33fc24d860eb599cbae1a5341a2b985c34a08a9d5497d8e1b0329e29f6da0856db424ca15c95b4d858810b92dda25d0ad288c3345427586ce5ea14253cfb85bd5fa2ab7b44c3461aeb15a64bd4a48d1868a0b2468a1b557a8e91d35589dbc7a95b3d42d2f5a6db5a22be30e9a606a6f57d9552d2f529b81a0ce4345d612f33d4cd12fb417ad8e2b29)))
(branch 99
(branch 122
(block 8 7 12 0x324b7d3439a4acf07d0cec34992b53939257250c239b259e4554111564c9481d3e9b2f067c2c3a95240d3b0192853c236bea72f9874d8dbe4619411ee3e84b542b7619d6e21267d236c305fbb87ea729e16ea56188129ea93e94f142c327246e9f7713dc45b8a13a840aa4fa2176f5294c92a9f2fa68a9ce4458a7308ad3ed2c4be9654e732567c7453d4e0eaa57d90313a71618fd0535f6a7a847a216a17ece464953b4c54c223afd2e7030499dd3a255fb3930eb496b18783b7c568213a2fd427506d398a13aa94255261275f3ada44ad3e4b29)
(block 7 7 11 0x2a31342c2f58b1d22644e17013ec8e8a9a161cc52c963aad0932963a25285c35f642e4ab96782b6969b0a91cc7e2a731222bd62c749283a94b5ec94a5d3e1ab997bdc455321138aae450b0e524b429e2a29d8ab930e222dccf19eb9093075a29cacfa79f41f45c922c54088aae51aa730e3ae918614ac3538132934da857e4bc3594624d529b0fd33a1e2a729142758ea958af9))
(branch 77
(block 8 8 14 0x8bb88bd81d8c0677b226d681b0c888bd97886bd652fb2060f952b0e262df0308ad042e49cb0e52fbb78aec7832de4b91913230ceb2581889116c51ea3e43a89c944cef545b0c02c9cd92fd50846be58ac15289d0f9439164cb144751622d7e1259ca65debd5487abec0c1289b47552a2c0fe02549152a5920a28b5ea655a6b23a86862a95f21544f08ab0d1ab93c8370c109e39b255a7d05640606c34e8ad1725ebec328444d2ad629315ea6552930fd7c8a9a96758e854e4b1db19294bc531f34f094ae5eafbb794f222a98fd8ec96aecf29e446021117ddbcae15b1124b1d67875c3ca5894beede3ec75aa61e572227ab3ed656c15f022a63a476b72bc78264599f6564af1e332d6b1852e3abd103b192ba5a964a40df65715a5e90d12ba58a2caed6fb5ca4e5ef7)
(branch 44
(branch 165
(block 7 6 11 0x3d45fbfc870d17fc442cac1a4939928b2ce5a31d0fb648ff3e6a61f745126ff888538bba8c52d5d26d10a33e888c554515a4592f39689d63b711ea14639bd65e7f8f57c9153fe223945c96e8b0ee394808dcf72f814662a51d45c95a93399f49587e9cea7258eb3c978b31eead8e888a1c44572166f78e9f64a45531445f624c88bdda2bd)
(branch 209
(branch 148
(block 7 6 13 0x3f43467229cfb7ea944e81852d56c3572272c3272d18e848986818a12b496a5d031488130c352a0d19c93974c748ebf54b650ebab8eba895243e062e4eb0eb5b98668a831d9cc945f963818ad15b03116fda88a8bec5fb465a4b48e852b465a3d0613aa84b794f282a7dbe16b714a4eb0e72f51034982b5a371ad8f523a87da43acba3f6c363a980bdc2cc6cb6b58414aa7bdac3634b69315)
(block 8 6 14 0x1251ff1129e30e931d16f9c93924ae588844dfb1b17255e624e5eb25a0a1c8a873c56821528d0eba287d4982f9f51aad1395bd864f4e909375d26c622b41ad8ff2cae913961bd6aea58e8f929c8dbd50e4552d21af913986d4c96c44509454e422e72d15694508aba587490a2618ada2da33952c74eb71111bdade444446730d12f89bf45065e88c554e4b51504c5cea592d048a87dab68a455ff1149d7c237318e92f08d97e9f1da492524afd46c7ddbce61cb112ae5265b1d5491d2168ed262acf02034f85ae50e07556c3454c04405115c9698ec9449602584577287797d138ad04fa505114c498bfdf60a3a097c27345889111257bce61a8aae477c7424d458abfda228c5195c81ae586bd))
(branch 176
(block 7 7 10 0x1254e4689732922a17315529924944950f1b7c86192552ce4a48fb85cb440eaa29445adc49b0e729d94bd47d92588881cc492bd68222abf2e421c3e6d71331a9ebe0b39cbe496c459ee50b38592554df22278f15789d24294e6899fe2271b2a72543d7e823fc24b395bbd652fd0b943889acc969117b880d05cab93e85062ab97d8ef2228aae4ff68851c5586bd)
(branch 187
(block 8 7 11 0x11b514a2a948da1f0d1f6e51fe5063afd11db887a99f4f8d94905f67d3e5a3f475986c907ecc636f91ca56c44a78751558da96e267c74e76f23a1271d879410cf3987adc69f1d8d8c91f7110cfa7c765aa91f27a8a2d951b2a353688aac4456e8b1d30c33e3aa7bc8a9a5ef90b7678e5538932f5a31da78fd5142b71db898c8da1c8e986bda0ce4858d13ec68cbeca29d9233c2fee228d7ad18e8344fb51af4515f6778fb7fab62223b710459af3b5315f53c4e8315)
(branch 94
(block 6 6 8 0x3fc8aa22b9206c3088bee5a51488cb415e1ee55492f1cb11818394ef2ed04fb8a9f480a06294a38a8830be937790d515eed1)
(block 8 7 13 0x1ff5524a2cd9253c30587498e9131f6ff88d9424ae5aa96f1ff3920672c46ca44cb18abbe626fd1152e662e5a0a1c8a8a5a085c91a30c68ae4e603d68ba474b04faa58e860d0429df30d2a6f5438f529ec954c7fa2b111423a47aa849cb454b1d3adc424b519783d673252272f7c889bf51518725a08fb3fd1388d7c14ab38588abd47ac4e5e166731ea59983397c8ff1fe8aa4aad22ae5888e52165485bbd6734f2360a27329673258eb3c22b2564824b0d5ca84ea254750b93ab445b90323b395cc947fbf430c98c94d230c5b986a1172d13abd53a2e492adcc91923a428a4d72216617a9d55a4b453dfb3101cd2db8ce5ea2ddfaa11fa1762b411534b412771a9ce63a54c96d562ad116654e2a40d391392a751c2bf4aac56f630c54e9f397cc954b29))))))
(branch 22
(branch 165
(block 8 9 12 0x494cf1538aa4b111ca7a8e5192f5a7893265d72f25a55d9e2f51149bfc758811fe25ea32fa4da22f6eb9285e94c5c52624d7a22d496797e9f1d12533c7f87fc66caacaf65e15b154945192eff888bd2ca60e9e1d6d7491ee67d4c2b61ba4da23de9f718ed8c4565e25e7cc95ea5adfe0e71d0f9c5c956b3dd9e56d8b3176f237010ebb7c7467875afe162f6eb97c945cbec1ce1616f1d7590b7fdae9a10f6f3fc42dfefb1fe23a42d0e53b7dac0b77ac6e1624cb78ed3ee22f1267d867a4c779cea6594b1e047b85f49e1cbbbec75ac658ee617b652a34dc3c965f2b)
(branch 176
(block 8 7 14 0x294969fa9718aa917a3ae4b1505cbd51a3a4749a218496a05eac32e54a49492be47ed047e8a596ca58a146d11feef14afd5ece43f52e252a58a87a9fb0b0b968971969fb29182f99c9d408b96c458a2f4958b72f672a57ea445e82a5eb2d1259caf61646c8b1661ceb95ec968229b4509d53636f57c892a2abd0a76192d7fb1623011137e8f992896bfc92bac3e63696b0d8a0a77cc6c8d94253b0deac92364462a46c5b844edf0b808b388cb462874c2e9a88c553225f2d2171b25f19a78ff7d850be4bf132eb2e64a1f2b7c6c17532519660d6eb53b144091abf2325362ab914f5caf682e5)
(branch 138
(block 7 7 12 0x12f444a491d4468a46c6291d187390a2c57a8bf256c37499e9a58d832a61d6e60ba7595a4cb1a5ea7c3b44888aac459e1fee73bd7a3fd1d0a78ec04a9a5711a6dac98898dbe1688bec314130fa1cc539f54a4cab4476a639c29d031db899d1630c7da4e1f41)
(block 8 8 11 0x7d9191271d75d14498cf1b43c5698ab192614b4d29b6b1723d586fb23b4f968a0d64b88a3282eb8e85bbd414deac37cd34c68e53d6e20a71dbdd3e3615a0b37ccc5195299c7dc3ce76f03e8e74d8e8d122c938787ac2c29f4d7abe4688d1aa8d139829ee33d0bdb487a9cb8bb8dbe9f1d8d88eb148ebd47a8aac2c729747f9cd336b222fb23a49d3e5aa9053b15f27a96f2cab8953bee2c858accb6a25348ed16b79111db791b4992f0fd23af5339c54f876891314c489ac3587a94c44dea5f8edbc4983ac75464f43e9e2b71d46cc3236358f5394c308b5091ac540a9e8339))))
(block 7 8 11 0xd18d8cf92925a9bd414b312362fe4af54388cdbdd64647cc947aa4b59a78f52e33129a75a9f19153678f71fa86d669f2541c2c649de5654d3984ace74d053a7af5721cc3de4acf1f639d35ea49412e758a872dee4b4d75cbc234bd8a85ec064a1a2346037b2c70da2c443ee5a0ad888ad97b442cab92795398bee2a3ae32ff)))))))
(branch 151
(branch 166
(branch 167
(block 6 6 9 0x7b9f453aec2f64b0323a42d76549251311e741262a9b9c7e07452c65d9f72d1038f8b1cf52d8e9032c767a08a547452896dee3b5b10d7bca44360640f0eadc7da21ef1947e6339)
(branch 76
(block 7 6 11 0x58cdef51227d8c363bf42c67d858f032995cc5fa071b2bf4e584c3c3ac4a8bb509cdca4e41cd6661a54a77ac7c0b339b96124b4728bf56d146897e4c6a6326c34b7a840cf240e8296bd4a88bb326630933c941d32b618e5848f5424e20b756bd4818ef1cb61b1963add9e8214ec30c3948a59cd4da315)
(branch 180
(block 7 6 10 0x39543094ac30e062df0bb98c33ae576711db78bcdbd77868ff4744d9d7250eb455e6495cb61bd97321a8edde574b0f98e8bd848a16182e6131d0d177c55fe4543462b2929284854d464b1d75d4c315d24651522b296895121b290c368af475aa2c9928c9296fd14224592e51294545ca46c22cda2bd849091fb2b27a948b91cb618a8eb92d9e8363)
(branch 89
(block 7 6 9 0x32428a943d52da58f70f730bd6c7251fa5cbec0f6956494b04adbc30d86a76352c245ca964c4f925af528215b87a5bde4a3bd0f0bd8e87cc94ef64d2e121ea84a1f5317a8692b8fd2df69b212424d147468b150212b091227514b8f9bd9245452d6330c94b3919a986491f72d8697090619292b5cb454aeb)
(branch 24
(branch 177
(block 7 6 10 0x13927ab9ca4878c58cd45612b63d58e14ae923af5a8ac3951ea1eb29b08c9052aa5eb7ba898d19286df43de1f7b98c943d52a19325729190f5868ef5edf58d9884b62aa52f6c3091735096da98b7948ad9451a25a84c945c95b84c742c32d308b3cb573155290923247509adbbc51bcd7ad12aa556de0c353bd47ac971e176fd2130f0fd62c647f8f52ed2a2f4bb77c548a85bc55eb25b390f4965741)
(block 8 6 11 0x3fa6c5db0c4367221e47e72c381dcc26d9b5df0e4c6a32b030e1e9b8196f11f9cc0ee6125a2e1e576711d61862c75a21258ad642f5e709b083ad867d8eb4342f632ff68dee7242472c543ed86455d6d122a4561341b78c34947f8f98eb14929f6172bb84b96a35b23a61c68c7423365bd84db2b19b7cc67226cb9272c31319cd7e8a5bd2520640e4b5f0c58ec6492a1261cc3dbe3b0fa8d4c494bd4d884bfc92e6caa9778ee661a24ceb06fb7961308c9497369ba9829452b961361062db486d6da31d18a4548aa54c5648f3212345fe755ec648e972729d65455b3253725bd85447abed414d94175e1c26c8abaebe21a9b3ac506ca3aec345c3de492dcc8a898bec7c97ad186dde574b))
(block 8 7 13 0x92a3aa522a3de1a4945ab90d6b386ba98a314291131a5ae61b091459590da58a5cc495bd6822942356ef514a7b94b47453cadeab96893105cd9e2af517207536a84b3a56b97ac944ad4a4341ad6e23572f5428f579b46c65f08d5c8968a6f53eca583946b5bb1c25420617a9cac70da72add4a731a23ed1d2127db957207384d6c84cb576ff0d1948d18a828c25ca08e1cd1aa15f96eeb10223a7ac94ea13192b144c4719294120612ef5e884c74a098a810da11d849d502a51097baf5729b))))))
(branch 148
(branch 156
(block 7 7 11 0xadbf40ea93a9c34aa92a2d2aad4e1b6f21a14f592f58a12b0d0a17e9c5d22c2954342861b557ae1c5ee5aa2886e2458eeb91a992d0ff86d548e9d7532e6ad90db08f50eb0daad8f2a23a9d3a48683ac36aaf53fc8e955869692235554e2b63c3b443fe1a2ab0d07561d4deafb2b657c7abf6563f47f8ef89c54b192b8fa26f5b3d041d2c51597d98989bd6f65a541217517e8b9c34b4d4def4f)
(branch 162
(block 7 7 11 0x1138a9d75514e1d755a9c742e5131ee89dac4dd4f0f2b1f225b6faaa570b14a6887388862c75f254ca7c75fa9d0d13a8a7dcde661cb6d54a0d9c8a85d7bdae56f51fa2e44cab5ea455e61e65ad4156c5439e233d09539d54346127b850975eb258187ee44911fab3909b6da4494e64762a75d56a62136d30eb387e8f784e3edb6922b551ee4259e425155cdce5763)
(block 8 7 14 0x10d125bdd442636d1d6435eb91af81ef6586a5440deebd1d6c5b482cf25bdd649284a98a64a86135b1d61d711928b3a94528a9e052a7312bc8826edb810a1c0e46a61e767ada1613638780f5a7def1aaadac75d8c5296762967ba95f21b651faa50bb84b16f75b96cf43f5761eb6b2aa45509c7d8e065552d2a36b09d89adf5b25a3ce2a2069342dea17224b95c3db496a2b5b2e8f556c56aa43d6fa1547f9eb7d2127a975323d54a953990ba7d8ece494fd0fdc0d6c7e8fd84d8c1ef6d7a8f57ed4657410afab5ea3d63a23b5353c989eafb095294bfbdc95fa1fefd0fb7fc343fdfaa50e63fe1b550f7b5861b24d1bd93dc996b2177b548fb1a2a0dccaaa3b6bb7bd65b49)))
(branch 94
(block 8 8 11 0x11d5cc246495a68c542e5364249d2b4d6173131729b3fc0c98860b243fcde2f5690959bf43464a496ce172d12065c892d15a3631793d495921c45c94b92cc45c8ada6cb1ae6cf418abcc496c6344b1c454f86859856d374b88c963a24c4954b0316628cb32694906bb1c0c6f4f222505720b90eb498ed2c51541b1853141c395e972b59a6e12f705dcc62a22b1358ca59155ca277da088acc44568b1314b7ea5a4aca2cc62a9b928528199fd461155c864bf6323a1c62aff688930ff79a8c5c898d15e69b00fe6bb1a5e7a49696c919e326962ee26b384bbc528c58490956c49c0d722b47d93114685d06c6b92f862c74929670911d9c884d2df68187da8cbeb9a79312aa2fcb94ec0e2611584d848a94b8ecc4a295a84c45fee5)
(branch 121
(block 8 7 11 0x455eaad14e92892cc62ac526250ae4454928a98aab492cad8a056bfe2b635d881a56f51722e5ea56cca8c52e6fb63b3c551b410bb13d84b164af91a252dfe2c72517ba78d15eec6a7a2868d8c2a5ca2b692ff5d83d4ad929cc5294b9889297b53b1429e06ada8d3d8e29751292296a5102e5a8c247ab445eec6928205cb5184da4638f74e47ad2e923954b81d3d731d0f5125a5c26c20f54952db09157fb15520a192b144251562bfd764941ff5ba0c555ac9)
(branch 103
(block 8 7 12 0x4e496a542cd397e92d4e5eb131424b44abf55b252723a8f5728e91d295608e915a92a54e598c547ea1215d51142ad7a87ec4c86c2425492f54696f45472c248a8a71858e2c33159bd54a4e5151df13119435fa2a31972c241f502488a156bd6ca45477c4c4f54a72c24a8a624252d54484a2b3159bd6fac91455c92522a92ae5135685fc0d0972c447e81ce4ae58490913ab318e2729da2bf62613d729932514584c4deaf910d1df69b1a260a5a4863ce6a6e91d214deab90a55b97217b898a51b9ad8ea71f24b5d247e620f7bed2cbd85fa5d2489c0ea27da796320753103a9872d46c745165b9945187a8d4dfa1f32b17d3ad25ef4b928c1142e518206ba7a9dca122b3a4a96131d)
(branch 175
(branch 76
(block 8 6 13 0x5847abec48856ded51a2939246c33d14e63b944f47ed26de14927cb425b25a5c26c22a2732c32b2de4b525b092526315a9924848c54096122b5372863bf6924fb28f5226125388fce6e52276712544dfb4927a2134b9284f5eb318ad4efac908fd26de1cb0927249696f5187b3c56c244c302f5b9a2767a2d04316125155b9285867b5127a544bb72d1626f9077bac89c955a424a2c4d8a29c84c4c56badcb11)
(branch 58
(block 7 5 10 0x12b1ca396f7451fa3f62b39145928fd5865b4925a426a20f54ab0e721fb25436924b5511154358739226868a8cb5eb49be9250e592a1b0921a1ea95435873907ad865b49acb24928730e6bb8492589be44b4e584a72395551f668acc4e61a72a768b11)
(branch 40
(block 8 6 13 0xe57a83965af521e729eb155cdf49e8add2cadcf6f6226e5a4dbc3f566496c745096d26de42484cb4398f54d9bc455eac321aa888ac36626915215b0d988a1409090ad86cc4a9d44f65d18e5244264a8a9514c4d22724ea6a5beb24526de0e57ad9e8a10fa4dbc396cf4552d04a584dc261e1eae5296c99282128d72d1626f91ca109b6d2c84d14d25b496a1a710fa9d49889b15022e4eb17672a044955a1768127aef21ef9628eb425ca2dbe8fb4242e58a8112521ac55c9d6932e84f495db70e5f484cf72217d8c13d84a9d8a7118a72a751b11)
(block 8 8 12 0xff0f1093f91353b9422b310b91893c3d502569251a32a2424484b94fe3d52642495bd63e73068a34ad8f8958ace44aec63f53a0c240d2b72adc9c86172ae5ea257631fa9d2c2526def51892b22b7312b75c7ca759895d8c89a7453a268f92b17ee53fbd51b410e93ad5a425ca424eb212424eb1edf41ea1275d952605f1eae4eb2e821626c5408a714f09115958a756ae472bad1b111ea1095b94a7f398396c3510a772d1626f9))))
(block 8 7 14 0x3f4f51fa4ad0f92925508f5456ab533948a853142e592915396724b692166e52aa4c62a454fd92d4d4a2735525a6107ece6aa1eb49969318a93c3d6c2534691331c929eb61109929318ad4eca1d6494e74b1159cd9c969252725465b137ed26fac92624c42ed6fa2c26262c2a9d2cbb142e592be43455a30c89cb47fa134b14e3dcf992d158a51475889b168b2572c44256729692d8484e6272d7e895bd487bf64a43ce54b62a394a5925b1bd41cb25b1e3c56e5a24ae5a5d2440dca43c75dbeb61df151d67ac96c7670977e909b09250d13964afda2cae820c54dc247a8f5a78754dc94274e52625be7afda889ecac84b968a53e73137c8758ef7f854d164aad0f75489d7c87fab62a5145d136a90879f45af99eb14758bb275d23fc7fa758a3fd1356b962395)))))))
(branch 149
(branch 175
(branch 160
(block 8 7 14 0x1251730522675aa461a26bb054a4e1f63175849ea1295ddd5fa3d64b5111b3d4be3d5d74b2c69690f4256106b898fd84c6d762136146e9624b2946c426c28dd2c56850a4cbebb2c64b96346c408a14997d765851ba59244a61e44e365de964f0d909075acc9394c3cbcaea24b69c5c6c7eac69710994ac6879132d28486b89e2e36bb212585d74b2ed948987cbd612494c7153538785dc4c3e627250bb17775899d7058da244452511f0def5a5b1c23e446638ba5d865a1cb11848fd2a6931935b212929fb510ad20ab949d8c94a3e75aa442652bb878f90f9728baca5fb31203091ca24e0aeb8d9cc3e64a56e0a222e514a5985de1f5346e9b057587f20a639cc39e1c7ed4c2eca494c7deb39)
(block 8 7 12 0x75c544051a9290d1d76124a45586a991318715b0c067a40561236f508da9e26e708da2b6907ab454a734ab0e9221ae906b5b8b929ce961bac14e61c36e217ca4b0c6052b2580bd67305212426ca21aa9976623acfb9c853c54455f69b44c499395b93968bac5b8b9968a7136bd9ec251a082ae6724e5a2eb0e54554e22aeb68cc5cf112a27592558ceba98a6c54fd13d82a2a4f53986bac86a7a55c3458b39c395134826475369dd2af56189ebac8a875c3672d111589c95cf2921e2ee360b33f94f1b0e57da6c87862aee36c39892d1a21a25b9fc508a16892d04f4d4caece614d50aed871b7a8c31295dcf42947aadcfe5d8a54dd2e124a43f6ae18b0f94cf626f9))
(branch 143
(block 8 6 14 0x47529a0854d473e414a2c745160b417b8435d73908ea829d235ef45bbd6c20b777b8f55d8e74c485bd4e622b1175987094ce5cf0f619298494b4e4448f59c98c728b73f8f5319e64b60a7331c9c97552e5b611ee9cca42360226509728535ca9913979a35ea296f782d1683671396191114543ef30521e3d47ab0e0a30e174d074cb5a21ce131dbbd5c5f90f07ba834d5cd2d6e1ef572165363a1eeb382d16ee43c6b21e4143a60b778d9cc87c55860b91d31da5c2427b5784c3d3753)
(branch 171
(block 8 7 12 0x2b50923b771090c18ed25d285084dde3a4dd2c1f27eb46eebb11d4a5d230df25854529b5bbbe7c618f9448f92ab1d11dadc14e63e4509f2c317a94c267a5c5290bb0f9469ce3b2d1a305a2e3c92a264942f6c32d8887aae45dd1484a8a515eebd1d60e6bb0e66f688735164b4d8e91313927b09c7909b5d540ad60c967a1d67ac96736994bbc272acc95d64e58630c82861c165349b585d8c3a6c149ec46ee3dc7c8c11a482b0dd602bca7033d84a4ea70f1097491d415ee42454a94d62a65a63b252528e93db48e9a5c2536cf)
(block 8 7 14 0x1411ee14a2967ac34982a4de93b189eca43f6822c7299ee0613530a2c75ee2130d8785063b3d08290f20b6139c569214d499057bc3e83690a6c770e3e45069b1d7799f4514e678888619ce0aeb87ce6a61874545430e2b0b16e514de3ada284c741d6220eb1514d15abd5d8d14ed163aef23a22a99b592d05f33c55f60e9499771d84b3c08aa4e7b53888a0bae0b0fb18731097c9098ea4c436220b9a2b45098ee7c1eaf98d8c5212a6c548ad4e22ef06e09b63c55f614a50c7612cfa5ddc828b910b7eb0c4cc25d230ca0a8aa5c25f256c516b7057587984a4f950a6dea89c945a5454554b4dc259e253411861f2c3498759f2934dd4c4a52da08948b3a0c26a66f176426a62cc56a4c17a93a995e224e4a98f74ed060b7705c8ccfe31437ae40e73d25282ce572c349b9e1f67))))
(branch 143
(branch 169
(block 8 8 15 0x17b1d17aa58a8c3d86e7206f52123de3a5c51d061adb038ed45ea50420cad7ad542334f7bc768b2920a4a51d23a94dc68a1ea7da341f49103957251a09854a39cf54cacc11e12a7872c2494c761eb7398f51670901c582e98ed24738e5325eb251ea50453dd30f3791d17ae584ae5361730f22ae908adbc85649038ebd5862e4395734b141c98c9b3c5435c6dff3d0737a94f8e8e555c728f5222e539dbc17a72a6e2214d5cb95ff4b848e9141425fee529e30c5f9865de034d7f94d55652f58d8a2d541374b2df517a892a6d4f72c76061cf414444c85ee4abd4d9712037d1eb677fd2c8e8c9297a788dbe2b31)
(branch 165
(branch 160
(block 8 8 13 0x18c9b14a7f85bdcf152122edfee54c8e71ce17c3c9524e9bdcb4f5e837cb4ff2df1d82d244c87ab944cbae5a2ec2065a9c8be8bb3fcb41ff17397a8bb11b010ad5da65cb4d1cb057f9151eb2518b638771ea8d39cb45361282a4a1858ee5187a28eb889154044b62a7f7fce6be136e53ac72c1475c2c3d4fe07b5db941ed76f54ca0affcdd9c598a5a694d7a85ed7cb3bfe2a29f578e85bec38320b5f20a57c3fd9e2aff9e86294aff099858629ea997fd9c476aef723aaf8b7859fe1ea993fc59d7c5e3fc59dfef55d9ce5a1725dbfd1912d2cead7fc5442ede56eaea7c767371)
(block 7 8 12 0x157085baeb6166ebabce47a9d72d1ff091ea7b8f53de6217cd19cd3cb88eb2f63a829314141eb03a7a4a1d6d10bd86c96723465b1dc188ecb4988b8ce5eb4f10d9292d49532eb85d6496886bac86c963a273870e584d9c96a728d2724f6131d7f8495eb2d1f6ff1ea2ce1a59e5a4b64aeb85d34272eb0a784a72e58883969f2d82818bb6afb15b8884b267a22ad19cc442e4a79ff0196c15cf5f))
(block 8 7 13 0x3a4618c3afbd47289b7ac74476525348ed067212505ddcee341398bb05c91d7651dc586f52922b4a4a456620c92ded46eb96c2c30dd25c5ea30c5c586f51eaeb949251257a9d72d1d6a4d06161ea39472bd501a285cb96837114172d25ff1b1451297ace6e20bb7ad044e8f535829ee3514e71e63c33f073110dc18539bf1f39b9c76065c41f6b916ef5c1dbd7b8587fa174d20a4144ca12bb7fd04a0a52146398ecc382ba453531858b8cf60a1873d94bd6374f052bac7b8e775d16ce1d75142475d16523cd0b2cea92ec729d616fa696f85c745c98b09b8d049491d39e165042f4a5a7b45e62950d75d265a132e522a3fdcafb24a504a6a368a455fe1ca1a2c538a2b7123296d263af30ad64894b264a11a5cb443258a6f518833154e14653b1423a3adc62aa561bae735b)))
(branch 141
(branch 167
(branch 124
(block 8 6 11 0x2ec80885bf576c320a31462aedfa474a923a315fabba2ca42f34d80814a6bb7adc25542bb688a50955dbd5672d0995b89298446a6576176536187285da1d1a31c46aeebef55390b29c538a529d22b714e2be53bd52abb688a90957f901af91d54aec30c872995f17636a1cd6a762852a1c42ee6690cf3d86943a5452a1e19ea9648871dc955ddf44e8bb53833cf64c9cd2a790875288743ce633d0ba59774959cc4176c362850aec2982f9fd1aa77a89d24b0d0b33a88d5d8ff16617d6ef53fe36162dc42d3ab314ecf0b7295a257d4e8da8868da43160a57d695b5ea9d16d7acb40b750bd6d22d2f5316db1d94886b0c274b6c36b2344599be9af514e61868bd4c342835a9c1cdeab337d4c29cd652ca6176c30a5359012eca623be868901509522ec2eee26b5388cbe14e6b49ddedf39)
(block 8 7 12 0x2cc9cae42f6730b26250531628b981c745cc8e99f310dea94e54614128ab45089956dc576ff2822df41988b9166618b7c3d734912d5c8b9538a5122a761ce60a39456c2cb7861c2e7305202286725f662cf8e85cc2c53a949e91d9cc1412ac35dbf4618b98288116f379d429d0aa58ed243593d14b1d23a61bf6de4f4b98a5b8c76735394ba40ff391424f532bba682b532b8d6480d34648a9a6cc616294b7da421411aa750ce6d25265b4d8e901101476932d11dc38a7bb8a529f16546e62e525a98a710d85d8414e6ba9c0736202932a22f35f3f94d20353b7d24a9b1c5f398284963a2aaa7b7cc545095b48c7b9895b091d68ce49896f15a42aef1a4b63b4912aaa852c767a17d4cab4216d31d548ad15b4510b3d5d96d2d33d15229d4a286d31d9cdc652f5))
(branch 171
(branch 152
(block 8 6 12 0x2f5ca87a1cc92ca09980dac7a9a34b1cb09a68e51cb013f682536a2ff03bd039eb16121765d2121870f529cdfa109a6ae35f0bb61d55eb2918e5294d7a8a53ac14b712cb0c618bb77b45423446898659186729be1e2f4548a937c3c5e85eaa4deef33e4b1d04aafca0b150e282a7295862942759eb314a294cf59dbce60f629a1c73212678cf5bce6b3a595515561a9c358e6bf81839afc47567531257a86f7f8cf39e5c9331d523444a90e1a243c37321ca79b88b42548d539295096576f9)
(block 8 7 11 0x43c80ab3531015e90fbd8a51ea80aa4b5d24e71d0e57c91312644d1dc1c0f1e3ac3e4e5bcd1482c76a64151d42e934123a24abbb68f50ad39aecb9868c14e71da48678f554dec5d8c1679ceaa17b051d641525b097464ae25c6ab651d63be3a212fdb0856dc6aa1faff13a6494b1da49ce8260c3d63b8f1414743a6836b39d2484a0a2eb418e9751676f87d4c186c18e8585ea40e137daa8849fe1f7b9eca4526264f5491bd8618657c64d6692f506fa4c74e6227711fe7a8ff4991c3fcde639a242e4b7b166506c21eb2528ad12c8cf3a45fc14f5379cd525ad41125a28a1a0d84859a220b1315affa09657639c92bd4829498e868c2dea4151d09943bd57673292082aece749a0bfe972d))
(branch 165
(block 8 8 12 0x504968ff8ace4a083d5f2bb39c9422b41b8cc4404ffa0853c1468bfe721eaa09ce4a202f9179a0dc6623b1d22ec877a82649e3fbd5f2b31418e84cacc8582569af9475a2476825055fc5aece62a7390fd5082569af550616394af839acea7097ccc50f6f1ea23b5568971a0857cbef51fe1f34d3feaad11ff419c8af9cca6a123955fa0dc4749f224c39941536e2bb7fdcc18df21f2569323739acc8e91d0995dbe4ff2822ec648995dbe69aefc290b4244aa2b41b894e6377)
(block 8 10 12 0x24c6196d2ab090569ceab45948618ad435d67fe04948f94169220a9d283150f5c8941b98bd2b6eb29aad167242432526a71294999c32652eb22aa8bfc8aa4a7cacc54864ca5d615a80afdfe6b98d7ca4ada8484e99252d263a3ac759ac5561218aaac25d643d876511da08a521e6d25612619ce7a23aa4b0c29e1a30e7a187498e882c74aad0485a52d130d0a1873d1870d11a9ed64216931d37bae720d6a706b53941339bc1eb55949f309115a0a3a2765216e6b16e0ed661f3792984bac4a6d21ce82c398dbc8a8ff358a8a2a931cc212cf39acc8498e539acce1ec505261a2b93988c33ce687acc8e8a76888ad84829ff55a09ae7377))))
(block 8 8 13 0x2df5b2f4b787adbe0aa720a304c233ce5b7d65410e90a752b95720a9bdc2e8a61c54dedfe29c5c9870b31b77029dce7142f375b0f52ce0a2177d61e0edf7128a3045ee17619c8a4a06f517656e7281be683250bb7a89c852ce63ae911d1762ed533d62be61f29067d463a2d7290b0e0ede3a41778361bd653390e72ef062fa2c2f594e0e722ee1f41b382e6a31d2724e6f24a55a4a54147566f50b7272b92dea982854a3460a0275046aa603058eba4276c25681736f829edd213264ab4d6e7a4cb54b))))))
(branch 135
(branch 93
(branch 89
(block 8 8 13 0xed92d2425cef6723a1f35f020ea2b8d05da1da877ce0e534f21a5443b6272f0f250497bb5d6125a8d047ce2e275f94cac0fdd61de9f262953c862c1453d3e1d6c5bbc747e90939cbe1b4b1627491d76882a7c3bd3e4adf4f21d21db7b7c83f506f9a7a1caaa932f1f23ac759f6821d67ca0da22e47c92f2d1828576d7e524bc8490952eca61c4bcbc96212795cdcc4197276d5c76a3a4b4c5438f94fd3e1b3b018a617c9cd57438ef262f90e9262f96294152dde79bb87d1fa669847c8335f2c5829e6bf1b)
(branch 67
(block 6 7 9 0x61b440ece6c51e6335c621482b8c96314ed38c2931b71d7ce69f0ed498e61e6d1206b7172719ccf22825bc7d061a234662790ed5c9cd1aad046d3e262523b6771396849c4e36a9)
(branch 100
(block 6 6 10 0xeb04ac6c4e5318da8586424a97589795de6c52127993d4ec4b4fda0a763e6af1b89bbc4f63644c66d265e778a7cb4a7c4c62c25e6e3)
(branch 56
(block 8 7 14 0x11b66b442072f278c3458c33e42794d1da34e6c517e05facb348abada211a3ac2ab34f2d12fc9e2f5162fc8d17e0f2b98a83cc551a17e8142bb4bd498525a2c305f688e384b352e1c6c30c238ce68d1137eafd2ab102e5da338984c88b42bb448af506a92060991734d97bb4f20a2571c66192c1a23b3b8425e6c5279cd1a9f1d6187298c8eb38dde4ed2f38c7ca4453e3a4a636c37e84092538e5eb118684c759a09921b0997886bad87290c34093b2b6eb86c74b991b2374d2368ece424e273d61be58a4a52b1578d8abca6573d0bdd66b63ce9a1e729a48772e6a32f2a254448be45450b1d94848c4e365cceddaa1)
(branch 166
(block 8 7 12 0xe90a14a9cc3d8f2eb2122129516279759192a5dab90b12128d39854ddc4ad635f7594f9da0c3b59a1f42c4fa7975c0c24ac56683aeb72f9482aab4c515262a842c4f284a3572f315b50842532a12128d39884dac4aa0246c6e9ee30768f962a863697809939a85d6c595b0c7e89dbb5723ae0638cc309558c2461a2d2e2a44cab43e662476768b07cd2c1d4af3b58c2495a772d418eb1e74f106719d6990b975b0c989722e50a1cc4c5fa4be1ab14ac251a4747e98af9212f31da62ae4459097c8eb8192b61c347995b97b8c0354abb5721314abe58671c6d4219)
(block 7 8 11 0x95bb455e5b1d11d1330da492d80840692e389cbc749f25eca7da63a106b776876c4e3616e8386cec71a222272f76897b8d7a2e45bab456a85e7251d22e4276b976cb55211af321aeb12f638ed86ced5b150c36881015265b5f668ed5ca3542544890ed46ae4eb54c146184b69ec7898759e50156863c4c63a65523cc7cc0479ae542c5))))))
(branch 99
(branch 113
(block 7 6 9 0x207531051171d9c8cd2074115a13b1d7ece4de3ed031f681d7e3e2629cddc2a65a0f6a99cc142d2fdafca6374f21a54c2c4e64d993499294922b531394588aa728b2ab63a9bf58607ec06c73115ba4840d3afd19315b3c4e832f)
(branch 123
(block 8 6 12 0xa5080b3492a8423ae5b188d2770938adce6276a692f4eeb76328292d2c5294b29a2c8e9425c56e7379b149292fad91659c7ea3b532223ec80bf4a9649b466a3a24b5b7984ae4b2f0fd58ca51db1a84e62dc7e9523cd3e0db255bb3506ad040a84a630f3709bd058b0520a2dcf22830546d34a582853f4b2984692fa68629be6f1d0a5d069325adbcc8c89f828b109b9ba7c4ae4a62c24f241458c3448937a09371d5093b14d888fb98db4294c58ea0b4121a5060b2b46d8ce62343b8ed46a6c548f24344abb51b5114d84a9e29937194988511d9289382aa4799533ce6f190f30c305548f38c89b97d3bbda7c4755a7983ac75ca23a829844686d379534d276122373789763178a90969f0fa394a2b138add06b9)
(branch 73
(block 8 7 13 0xa9142133377ca940ed9d9ce122124258a52dcaa14dafc62a0a4143c98a1e51a47454c5427651628c594c14df4123b0929658c4451d98d2ece1cb2fa48a6d9c5ed25370e74bb496356c8ed455fa7c95e61531b11a40cf2254a514a9b0b14aa34e6184a52370554dc42a74d4ed4f39c25dab910a0e5255627384839c24bd2a5362743b52aa921a9b105af89d62846bb536c10ed3a86f54876c151a1f5096294572e9)
(block 8 8 11 0xad0ad274dee913a531d213c960f95fcbe266303cd63192588b898cd2129d8a989ba4548a9898a12c59aad028ac63211a9d54ae4de3b5131f2cd226e9276096f3a58769bd16b95ba0c82aa62e5e6416e63a466aa43cd9aad1052c51ab9379090b184ba495bb49dd4c494cd568508df671623b51b7b5cbce5e730f953e9642486be44ebb676105a5cec9d93b277a7a683b6bf3b389cea64748ece47c91da7cc60625a5bc46ebf2da0881d3c4aa1a20e9f5f9cae5871f))))
(branch 97
(branch 113
(block 6 6 9 0xa598bf68225b052522f673afbf6931b54c738475fb5346e7215f7ec6ce63f48ea0b2d4a52f4f16b1397ed9d1616b869cdf60b34daf480925097019ed8c2962a2f515143397ea2ea72f)
(block 8 7 13 0x3e58b1d1db290d1316ae10962cf42158b39a9c6c8d85cbac8d9d6c5b5cdca79679586898a672563166e977c819f0eb3cadd78311a2e4b31666d27844af44151a11a8352ae4ce3b4c512f1d8cf031055097220ab9af897afdfa4ad8a734e852c64a09539bacc32566c517297812f15d4d6719315d64f17e2c572732721f22b448ed0230bdc98aea72f1db378c905232eb5c873ae4759137cacd8a6742a4c4a58a44486b165621b6f1375f18af92521dab923ac5abbac9e12d8cbb47cc0c4e6e27cc6c768ed589498dd5c1d74d5458a3b47cddeae173050797c886ca5d6c520a348b327a697c8baa735976adebf2b2ee20a9d3e48c9255bd6eeda089d5442ce36ed2122944ab16a2f99ed4ce71f))
(branch 89
(branch 63
(branch 151
(block 7 7 12 0x9e8bf12f4976dec7d8ed0a9a96bd3493cee20496b34718e33bb24a580cac1768ac8993ede971f876d4c338ed23d8c9287d198533ec8f4b49a6c1d53609d98c76b74b86314b4ee12b75f9091093ed44084ca657637b9c63f1f658c7e7b649cc3252652c64d4ca6394c51537298a5384891295a2444d12fdda57c2ab6394cad671da2ab3d9487691e775334872c24a48c6d11a25fbb562eb)
(branch 175
(block 7 7 12 0xcd3f4f31ca829e6588b106689ce64ec9887566d251327be69e29ee51e6b11ca7989d0c99ea25d6690c952be6827d17a6093b968c13365644ceb27689af45c8b7888b958b3506ed0cd3d86919ab110d33476ae5629d13b768ed5ca95062744a48ad2562eb4bb44a591f9d8c9106b9b18cd1ca3947ea509d66994c93983e69292b341ed9a79256395255286766b2536fb)
(block 8 8 12 0x1d612958cf6c72b125b2a224954f8ed2c948688d13487eb3562734183b5d684cad2f5303ed63291060e68395d4f0e2a673a7cec52d398e8cd14175c769a7992d4c455e82a598c324e74d3cc4e94a2971d5e94b798de122a45d0ba3acea52d0d1f23ce9689d3d264f2968998c0c2a512ab1649ccfa1a47b14b31bac416a27368ddc769537287314c3ae96113769d7879d98d3a3941ed9a533c83b47e0525113b1ef53688fd4a73418a985da4c742763f39d3d2eb7)))
(branch 123
(branch 75
(block 6 6 7 0x26f2b1f74b0e75329eb7101668c52964aec6637594b1da33d8c5be9621b09b19dd363ec9509584b2484b14e72f)
(block 8 6 13 0x3044957a8c82f6972f7ec249b919a994b97b3458f06a9894a12733ae564142b4e72522319a592b2a6671d653ceb1f287a593d821372ceb1cae9a3ee9e21c21d0592911689ce978329623b4bb78466971d86ddc338ed06e27294dbd871fadce75366a0c4c499a58534391d23a6891b54d374396397a14102532a7093ee9a21c95ddc92cbe92cd338a0b148db9495884d4c46d0f57c09534dd2fb7a144bee621cfba691bab909a983493687a7b34a490d416561d6879b8c10eae50f9a0a3ac5988315329b0933bbae5f4b279114148491d212f95b8f943b14928b1c950518a689d56e34468c153e24468ab50ecd399e45de3a19462a25d611166a1e9e1caeb4c88c87397b35f60959ed4c94cac8e92ba9d2ca58256db4da98850e7017e82567b5362cbe12c9))
(branch 113
(block 5 6 7 0x27d375309292566d4ec639cbc5349299b0539882b36bf1b)
(branch 143
(block 8 7 10 0x949298dd5c888d14f61b4b0a8b9ee61e48daa6bf3b24a9d94b0de29aa44f539a0a3ac5348a92965cc76d7e766f588dc13d27ac584d5ea61097dd4cafceef63143b6be4e67729758ed25a2833172be47cd4c76cec3b6be3b676eb8d99c56865528793b41454ae75b92d1ce651d63b5726f549534eca99369f15a3b552871537c93b76add7e52c55676d12a613f492c4de444b141bb43c8b13795f20c4a9626f548349e476a0d6ef96688ebac54e122fc794a898d0602f92be17341141988b9a7d7e9613dafd043cd3e7629f3ba9b9d8a73)
(block 8 8 12 0x1e41bd63192be22a4750a693cb14568c5378439a4a6c910a3c8e51ca88c94465ca62c242164aa96487d0d27924a2a72572c640fa69264f2c56093c55d53958b902a5366f8ecdc929da1da2b97d4c5c9094dcac5285ed2431552ef3791908e1bb16122a4428ba8376ceec60749deb9429e44250a212f943b263623a5255a2122b8982050129c94326830962a146496354d5fa09534ee3212b29628c91cb190e58eb17023148290595c94ed9cb05d667)))))
(branch 95
(branch 73
(block 7 7 11 0xed5cc4c7683b6af879da6c394ed8e83f5cab18483b4a2314fa4701fc24ba07e4da84da2e44bdfa1b58b090429665e9b288dd3a7322620639d4ce50e6fd18a144368dec652c1d4a22c9cc6291d36a10e621492a748e59c4a9cc13a5139b96a2b99784ad8c7ec4c72ae45897a1946117b65238b986a6cae7f)
(block 8 8 14 0x4dd3b15152e6f770ce2a5d6426764dd7709d84872c247b58cbce7632764742a50e0fd62eb39d4cbba762125ee936f97c4c4b819bb48e9db034d91d3ac948b8a266f13319090a4bad13b5cdd061d63f4eb49626632264f844696eb9293b10d9dbada283c195c4465627629a6c4edd6630bd548d10f90eaeb4e9ca11d42ceddb5106e89bf562832b9530b1424e615283162849cdda1cdd73b08ec0e976f2924c697775b8a9876c7429ae9849db63b99cc2f6de3b42a5db3b3884daa4b798d3b1304eac53609dac5da7d92ce6226eb31c0e5e7f08edae96213519d8464d13e4abbb4e71da98629cc21c475d68323a7398dac39472d0475b463b4b27a4dd4e071f))
(branch 91
(branch 63
(block 8 7 10 0x9d23e86a0c729524052952af43aca60bd97bb606458a93986d051389053b51aa91d21a45e1469aa541ae41c4eb3c89714aa11e6eb12f4ec4cc6264971f2a12136305093d327108d25e120a2a53e8eb25c8d4ca74e6c50a64ac41c0cf32587b14a7ba0c79897284c614b6d495064b0b9769096288ed248ed044a656afced4a7305098c2967633431a95623de9683258bec622cf30a99d8968310928899419090a23f4b9cce2d1)
(branch 123
(block 7 6 11 0x9d94b2533bb888ed2c94cee9241497ca656264b912b7e87186b449e939257097c84ee7b09978a51d53b8eb16a673092a634f095c1492a731d86dde9610f2915ab288d04b11ce6b9a7c367623b314ad3b27729b181b55acd10d5de56d1a9a0c2835b6281c5a33b9489cd6c5269e0e5a7c766210f4992d2c76a3a25305a4ced72f3)
(block 8 8 13 0xf314b41a5c2971d0ad5c831a943e94aed58ced060c2a9ba44141be0b4f748834bddab989a2c2761f626632787ca0c53c3bec6d141cdd2e14c1db377981435376a6e064f0066bb6cb634dcdde652c4c484c76976341a5c26e0609b8e9d73779874cc454d4a4b41a2ede570713e8f984887132714882e67b6f109b7d2c56df2f311d92c0d3a2352d07976ae5091da4ecc53c91a7168868a3446bcc8095a405a2f90794c8e73e58a2a5727109ea6271405f21a4799da355c84b69ef956a759b1f)))
(block 8 8 13 0xa910624d925f26c1a33b418f34d95c38d3649452ae5068708f9c41c5828cc350624ac949bac1f5c647d721429b628476a623b5341c7c1373b9ba4d830311da98c511a2343a9e59ab9798315579ed4c6292566cbdc6254e30851bcfb28ab48d89b37b149e88d424fb9d9050ed1730595bac8285c9bd8b3ba9830d8d3b0fb9dae43e4fb9da6e6ec14999c0eb92bcc50b15ee152a171a2c20da226c50a966e25e7d8395f72f28b8c7d9110be3089b10aa928d341be82295f73b4985495b4dcbdc6ad6484dcc41170d4dc74cd0e3688992624c945921231d1ef37378c93344dcbe244a31d50aa58a5045060a92b9c47672f30a95088d3e828c750537b14928c52346a2350ecd21a5064a828222a68e632ed1a3051064d8878cc959a26f410758e94182a84336128d62bdc20a9d37a4d7273)))))))
(branch 141
(branch 95
(branch 117
(block 7 8 10 0xa9a6f6f1423955221ae73f884934d642cff45d0c688d19b90994a3e1698adcc13e6353858afb44afcecfe18b1f1624ed227f095b789518a4acc6a65a66f0b29acc21ac5488b72de8b8a90b22c27b438f8868cf378594d0ac324a2dc98b46de105a0b9c45494b46a75f3f87fa76b11ea95ca63e73)
(branch 122
(branch 155
(block 5 6 6 0xde6761c2c22e613981cd6317819ac1cc9e4958e93)
(block 8 7 13 0x125a9873125a9a569a30e873124a2a48dbea1b3b0849acb7868c76ae3b2de1336fb58236d6f9476af01989091632d76fa9d245bd862f73dab909a1c4e5247c37927030e223602bb11a13b29474e247602d12922c4afd9653099dd542754394886dbd170c3cb88fb0edf53186187538f844d535192d5e7a57c92d4ca8c745993e11a7f2031f39aa42cd5f20227d7247689499285498f1d8baee77051174767a3e47c9ccb71255c6af1d2be59c7e7623a21df32503facebe2bef9ab9745da122a3094ac34101a694db7d4423f2559d7df25be3a7398d2c2b31518f63c78b0ac4494fef9af88b03e4cf5f4fb46863e4c31867318643686264ad62c541ee2621c471fd661ac3e63eb339aa45c89f1fe4739a26315250b139b4458c5d66bbab8ff1572990e3facc10f598593b7cc343e6762de4a2c51d8b9ce972d))
(branch 124
(block 7 8 10 0xa692a2de1ceaf8f2075f4394311f4aa3440e4ac59dc2413b05a08fd8486f13284aed0e07f0ad270324a22d12a93ec4c44d16345135d8c50bb4a894bf6937308fd06635339bfc4584058b1f0c58fdbce64c449d5c556629bb1606c3)
(branch 116
(block 8 6 13 0x2133123a166c3a9882d442c4e68babcf4828bb498b38ecec2c4e6176fd20b177f881a341cd66fd84850bf450a358607f9dacc1670933a1c415a2416a22136f13a5451a3ad5dfa730b142b0c761cc75082b447eb04e6ff1ca8ec244fa06c338d2445d9e345662166722d873716623e2eec74111739a4dfe1fa315ff411424ed671d8487322d87010c313b6393b3fa4c42d451a22a2360a735489bc151730e16b9)
(block 8 8 11 0x5349d126828e6588aba0341080d04e72b84c5c4c4e62e5252a673a0850a6e84dbdfb1d23e27d2665c95d7ce62564ad769311743848a5ac69309e738bbfc4e8c3498713584f90921e066b3381c6073b0e214382ae527133f8c5054dad53899fd0b45846846d5e3b031ca344e23941a2b7b1c157211a3956303849fc72a5225651256afbfc1c49d95b0e0b1f11a5453a13c628c37e8ffa5cac7f88d849ad42254ff11a27ce54a4ba5158a4ce6e7)))))
(branch 115
(branch 81
(branch 46
(block 7 7 10 0x13b0a59dd942b54f292527c88ab45db391250957f9bc669fea756b247299258cc91c64e63f3b669fe394568e377a44a227264b8c1f6621f682ad272d152af4b7917506728eb0c276ed129a4c149ba770db986342c5496586ab485a7e8616fa98750adafc94a2ed2164352642c66a8561a4c167214a5260ad130e3a262ed2a6a0c95cab9)
(branch 196
(block 8 7 12 0xed9c8ef3192945ceacd25a9ba3a4e48ea7343139a1c7da2c314a389094a9631fe84a7c5be9645e6e4de171d749053b482a7c9b90538c75a20feff77b047f95221b1d4e49cc7da209182a3b4319b3b718e314e7fce4a1aae45468b36c67fc75debd1ca1de4b47c394fa47cef1a88ee62f4a9875abc2c3e9393aa4ca60609d63a3050b82a7442c50616591cb1f828ef20b0b4263aa50e543539a496fb1af4a220a7288748a7440a548e9da47d867550872c74496170512a612a6b79de11db794e167311db7c0cf2b9)
(block 8 7 12 0x1f33b15b294249dbb4568ed9cc5c21d171fea756b2448898b8c4e49cc748fcece2d166886a44a2424475a24721276d94504ed74885cdda33952af45287337885c562e22ae38488d2b41854ad11d91d0dead10bb7c5c414e675846a9476d19b856bfc3a4e7170ca234e675b452a4247f0fe7fc2ddec10714981c63f1948838d0e3a4155f47447ea71974b0c20a63af91d3f8ed4e63e0fe532530917a49bb438b0c858aa3f9e4849da77840bb6166f3a90547d9a414ed21a1d60b391dae5126428c33ac7542b9)))
(branch 97
(block 7 8 13 0x14a318aee323e14d37b7862cacb1992e3ab9cc628c54994e10d5cb146288d5ca4ce64c4af8b944c22b5562a46df3922653b24af80bd735f086ae58b1f39caea629d2b2575f126539c6fd14e4ac7cb26c2284a742b16ae18a315731f10e47446ce49125a9e864f1a2234b21faa1b8c45d023f53a9358862dbc199a24157202cd451ab94ea4d4a67)
(branch 79
(block 7 6 11 0x38c24a1c5a24b719cc315c614c4151d6894458e1611ad149b04255fa688cd71ac4b190511d3a9494b525828ed26b939d5c3591621ca0a775f8183b492b144acfab98fd4c34468a9505afa4c1932516ed1af866ac6aee33993c7183a9acf238c49ab59222c931321fe8eb4482a4ca2a96295f4ac828ff07541456734ea4d7267)
(block 8 9 11 0x15a15a8722e43a158a930d6424c617a6343c0c3c875b944dcca910a624542a5628e50ae14b139bab57a8b0d61edc6139528bd3db24a6172488e546b1423abd12286b168657c62bfc5f6305ca358a4e47297492b457a9d12a0baff629c6c9319fc1c5c640c9b96326f1d3a84cb15ca2c70b38c3e73b78859c6730eb318e615a6353842676630e27371d7c7582658a6b38ce76f278632a67310925aa77708ea9d3a0bd8ea9dc622c82b8ca198ec6163a0ae5d61a31d292395735339dbc828d62851331839cac5c92b8a9fa910c62fb1845c0c48b8c28522415ca7338814e639da444ad4e3b4e6b921a09939d05cac54ed7cfeb7))))
(branch 100
(branch 55
(branch 99
(block 6 6 9 0x2164acbe8510a1b52aa9098b35f245c24cdaa92a224ca39dbf41f56245d1a24c2fa8d535f7aa9c29cf766913012ebea7b9a8deaad2be3369ee3)
(branch 51
(block 8 7 12 0x24c3fca6498f561a9c3d43e50f13498ff1eb2550546ad2de3e6be29e9a1de8cca4b7c167a30c6793114ef5afc967221ceb05349a168509389aa682b30b144d5a334728e6a9598e51f3513bc45e5a22e8d4ad7c778afbd4398cf59bbd9a21c598e67fa55534d98851a2661a9c80a4a44df2ad0ad217254291354ace82166fd0eb59bbc3d5fa54c94c4c19ab194acddf879ed5ca09192835119f17c78498cf59bf519c38cf1261f32567ab4335f224562498f551a9c2a5ea3ae3224b538291f19aa77cacebf3b0931cee642d663d445dea4e53b30c31c4df2a7af8b984898e2661a9c8994130df2b3b789310e85acddf37)
(block 7 6 12 0x1f50a217151dacc569411622b6ae274f8e3618ef19acf12554822e952a602cd778eb3d6175712a464c625466b3d536f599cc5995f718951247a99a1ea495494d4e1d671c6459bf46e4dc2585494d4f1f029bd54e1faa76181c10a4a9cd66718dede0e6f514ecd053bd6e75f0f5539733d55a19af923eeb25a1cebef559aa4299670bab89c94f2fbd471d05eea3)))
(branch 155
(branch 15
(block 6 6 9 0x3bccf19a85acc14a39b3d6653039c2d66162a30eb85acca717063a190b3ad669918a22f1d7586394cc57ab0c66819af967b1e263d4c76184f99d661ea2df153c97c6704e5310219b433892d46a7)
(block 8 8 13 0x19e630f563b0c3350e1e41e5de531057ba164f758851d63adca791ee5387ba94851e98c4c6de214951ef3d7794cceb31f214a538585333e2e6188d1177adcc22e494bef5b998c3d4be3d48d299e4619ea8122e30d172de12ebebbbe45a8753a8c519de146a5598cd0c751bd62e0679ef6339a7c2b91342cf733accfa13e730ce2ce162d31d32314a310b6398af5618cc618a130462a8e72264c36687ac5d520a6a30a330d2a33d66731663d451bad264f030e2ef54999eee282ad14a66acc549460ef52aa4cd5994c1eaad518b199cafbad671713e7d0eb59b0cb209333acca3146294cf23b0b5994c19d663d54628c77acca71713e7d4286130c22ef551ab58e47))
(branch 165
(block 8 7 12 0x31c45e9e3d453bbeeebb22e631761ea235debb958cf3dea6731f245c808a59294f8bb14a608b84f439a47645ca6f553a8c1773b2987b1b82987794d4f3b177298dd2228c07e531b9fd4a18c7a9f24f4385907f529443f977928278b94c958b142c85c04ef8b95f152bb0f958852cee02cf42e4a6113e85a64e6b31465982bacdf22cdde10d2874d98be501176ef16f14996d3dea2cddf1729e7799a24cbb0bea311751a76b37ac94a60cf3dce69f18a49aec5d8ef1fe7621272aec53d4a3dd267f1baccfa3d49f22a7ac2c7799a7ac5d3233)
(block 8 7 11 0xe3729f4a08a8d04778ef67ce6a6555538f94107d5d8eb4fa82efabc944a6869da320c57cb95133be83091fe0f5aba82b377c5c5d8cd0b366d25ee176c542c2857709073549f5f24e4c8a8447e5b3105da852a2b4fb517ad3c638f95192519aa15d93925b4122a80a3453577091ea5047ac14d20a952cb50d7cc94c23bc7a8968a998c05c6c715249a7c7187b398e34faecfa2cc84aecc70e30ffbba12735da3471a7d322cd1f036aed8af914628e3e22e8d1427cb1576f524a4b60a176c57cb8d875f))))
(branch 80
(branch 155
(branch 55
(block 7 6 10 0x10b61a2c5b96f4ad867316fb8a06216f53e586334b923ac1b98c11eac319acf23a17305a08a78b88bac4669724bc18a7048c343bc750b0b61dbca6a31266189592c33462a308d618c37aa4c22f037a9aebe2345320a45e066b10a474a6a32a28190d152f55ca4c8e8a38291d9dbde9e44ccd10574ae59ec7)
(block 8 7 12 0x31e2e8d0a6875193961c2c1cd861eb4b2b460853619654608d61ba492886a3ab93085361bd58e930534398ef7074ae52633546cf16e05785b0d16164c7bdc35adcc3398a6abec3102245a3730cd58891688c521415eaef561d0c6698242d720749ea8585dbd865351861a4c2a57214d867bd3c30cf549d7c458b99285cba62ecf638cc314c121ce6638a32063bce69f7b8c728643a8caba9e0974314edec38588b11735c0c29b0c152538ea8c206c5359174584b18a8751dbc589860f92c4e24b51d7d4e44c8b98c31a2c66a8d9e1f))
(branch 150
(branch 55
(block 7 6 11 0x30c5bc85d5d868b0e330ebe1266d22c71a469e33c0a3052aa4d523dc35bd59ac712a53dee2af73a58b91825cdcce3b78b915ab16682f8932ab1d52a31722e4274951a8ea3fd1a3e46343b054638d6e38c71a325be1d8673)
(branch 165
(block 7 9 11 0x3d60b5f5dcac5d93e0fe63d04c74319a7a8cd205163e45bdeb1729a8c3fc3d6be0f6997fcad7631ca7aec6398e86172cf0954c94f57caf8f9a797dea0a7175caec5cb1d262beb91ea7ca1c33572810a6176f568a3546471fe0afbd532bb958f5344679ea19ea56883fa948bae4a773498335622eda2173250572fbd4a773518a5474ff21b4f1ea66a647a90b77b468633)
(branch 175
(block 8 8 13 0x30c4f8d1518959cc4893d8739052b0ce651b346191f95858a26f5046cace6c35d81cd76f524ad10bb898f52e4e6ed3fadc2c4fe45c71b0ce61ac39cac2368259172b15d88b1c617d86bb1724ad8606193cbe750be1caf98f9b43a9657673a68b933439adc4e6864583b63f2b39b0c19ab18993211afd1f32b6184ad3458ceddabb388dc668a345836bd47aa4c48b8c71b344acbebb61b1c7a8e36185cd05657288b4f8e309dbb4e24a5eb7120b2b5d861a2e3b552930b9519fc5cc72a0b43b887ab0c61a4c2359a3b5867395aeeee33c7c94ac10e6b70e50e62829523526ed5c89f0f68d6688d1ded105f498e6ed7aaecb23e4b930abc905a4cac2ed86e307b1f27aaed8631861ae547438f8cd17666a2c7c926295c6668cd12b4a9f2f55db0d8e47)
(block 7 7 10 0x11731f3b14a58683432b245ea22a2b90e6b72c8b74a63e116a5282b963d3c31d3227d72cd1020818ea8c9f5c8735b89f63aa44994347c7cd3c7f9cdea3bc4c90546bd4195de5dd2a27c8d2cbb59a494053a1a7c49aae59b8bb572bb))))
(branch 130
(branch 55
(block 7 6 10 0x1fa532028e82352a5339b0427d9a13e73468a31ca9c8dc948eb9cdbc5069e1419cdcea6f78c8a30734fdce16b90a7bdc7bcac80b8ce6b72ae474cd1eeb9678b919a8eca448a3b3b0d6172f78c8a319a235eb73a8ce69e123392e4cd19a38d869d0c32f94fa2bd6bec7)
(block 8 7 12 0x27d9ac725647e821f34f226e99cb0424d46728934f874b3c475ee27dd34f9cae431cc621671d3ce6b70b9a189f3e45cd0e3e24b771eaffabaec526aa809133b42edf33b92876bd6520cdc0d245d8a57684998759296c741959251c68b2647188d74b0e7230c5c8e361ce461a73252560bab9bcd846685db0dc60bba0bb572590b976919668a0cae9b1f0c32a8959c6c33b522668e92529dbb572711da496761db29a2863976c39cbd4675f13e5dd761fcc60f595d8ce62e4f91720bea74690ef55182eca62a3738ecec50ebe2dc399468ba790b0a56090b5cba62f391610f55d8cf8ec062e255a32b0cf4991d7c8c7216bb2567f1768594deb252388ea761cca39cdcc51d0c6684a926bb7aa644ad2a334f592b446697231cb9bc8a529eb985849ae4a7b1c49546bb7a94c674b))
(block 7 7 11 0x504ed4e4a093176d4c76c7c3968294872ae42e6e2bb76d3c2a7251773b768ed948fd2de54e4a226bb0b2dc576379dbb4768ed278a1bb4e32919d7c3f5de43531496174b1ca3f44e61b0b5885b8cd58ab6522c656cf461d043366230e822e4e74f16e56cedda6f))))
(branch 130
(branch 55
(branch 175
(block 8 6 12 0xe309f19ea919eb7599cc7185c8cd66a31c638d4616ee307395ae53a1cc1c6b739c045c9d6e5598dc0e6f5968f532a2cca7aa8eb58e93539c8b31868b1522dd72599cc6188ba8339396e639566a39bdbc5383ad3e7309bb06e6a3468a309f3987293f7351ae55357137259014e861b444994661ba57a1d77312661a9cc5a7c6693e4e45ec053a8d17a27d12272ed67aa5720a775829ea6a376ae47698666af42758666bf41415c99aed1454e6a6f5348cd7caa56667101718a3256a72722724b4eb8d8624c618c1498a32769354ba44e463096a3538a911a54dc526ed5c82e5529302599e7228c9354a9deac7)
(branch 155
(block 7 7 10 0x42d460b9b8b170b61d5c5989dae5277314653885986732e685a8eae28ca9232b918624cc315a9d8e29c232b9b9a8def4f17351848a9e262cd9a0e68d216e908eaa526f75cb3c5c9861325c9cd6e0b930e177111d60941465737318242d8624da22831902ab0ceb0b5c94d4644cc319a5e98361a8d4e24cb1a8c668d18ea167318630cb9498c38599d676f)
(branch 165
(block 7 7 9 0x1195cd3d26c7080aa49f5c8b7bd47bae56e46466b3c217011494ec765a42e736f599ccb78728e967cb460a33390e95e8e96091f4657223b98f510ebd0ff74b0424cbe8c89cdbe16b9298cf1f31f11742e5a33466c650b9cdbd66a3)
(block 8 7 11 0x19e3fdfb77051d172e3e45464b411253b59f39bb91d0c1768eb2e68339b7d4c47f1f3b23a0b98ed065a29216f415c9cca8a8e720e35b9cc6085f139a9c6572a37b89dd44b916394a44a89634b522cd1c65e632274cd12651bd6a33963d3c3a57a1270b5ca562a2346e2a923f2b21634445ae55329a28c12f4d1039c953eb9a0d5c748e9638a724d720ce9309f2fa8c9da9ec77a8679cc9d99d664ecb89499d8732cce31c6f7c7896dcc4f8b354e3ca4ceedb4f5b825ac3a4b442a65630e7a1831d9dba4389529d0cd2a6c333acdfa30ca30ed5cce4b782f5fe61ba4b99cd4c272e9a7cec33ce627c2e53f499d8670ce93226cfa9ace3387))))
(branch 70
(branch 155
(block 8 7 14 0x27c4f8b71ee9fb19cc669eaa30c613a5394d8622631a9c4eb0cce2dcc339874b0d2d2da3a65a29d8b171ea62d354614ac313aa714e29cc3186cd19a539c53a6710b618f93456e73045e02a7618cd5e85bdeac3a6a8ec227c6096e7319a3a5823d47ac5d8aa3a58b44984eb0dd624cbd19ac3338cd1ea22b6174b0d46590cd5e986304a8b0dd22dcf52e2cd13ec3688b713ac3126a75ca1431833ae47a94a3b57247498e918a7d11d7aa9d460cf392a2f513e53ba586c7)
(branch 165
(block 7 6 10 0xbb18c6287aa642ddead1b19cc18a5dbd54e3342bf3b5dbd5a2a30a39d8e523b514065a2f47c9d2c520227dd2b9a087318ee94c880972f50fe2e58e3d546e98b84fa8ca8c74295f27b90123ebb7acb45d9fe2dce22ddeb2b6891c176f55190118aa30a39d8e523b514065b4f09514b016284fbdd73413e880bd53227c27d471f29e1eaa38085ca4d3e23ef55dcb4529ea50c738f8cf7bcada233)
(block 8 8 14 0x283550a32169f1d15252460dc54622f4f1a3431d25b9415c9663a3a5ca1725063f431ea7fd5d772d18a16e25576f568caca18a9ae4a1c5d9e42c60d4424d8ec509331ddab9a7ce41a2bbaa9438083a6a3491c647ce3518f549dc42a5d2e51520e35b9cda238c39d258653c3fb44b2187438fc042e71f398345eaa324c1eb01a18f5a4b0d3ebb96861c0447da3491a23457741958eb0d30114676986e91262a693638a199cbb61ae67253c68d0c61a832b4e4398d130d4761089aa5761fe7d30d465905db0d321cd7229f4913f2ba6c7c398e31860e73976ae53e1cb2d18b39519c49591f11f68cac618fe30ce701095a7d86126619e480a3e7368aee5a09358572ed039aee02c39cbd4675f)))
(branch 155
(block 8 8 10 0x1455c8b366dcc4a90b5cd5c2cd722cdee09f8ea4c49d8c858e5398e57bace974f16e3acc509f5c94715498b310e33a8c4598659872c55461f53d7c518a38a8b32dce6898ed0b313ed1a5bdd720737bae48bacd9acf0a722d8619c0eb0b758ce5359880c2c619d425a04629ea1d57242d868751830cea4cacc5c8bd17a8b898671fa5359986a70d18e8c57a862bae2a21cc33988eaf4808e2b942a8c3e09933acc5e98a7a842a2c85c5d7222f0b61a8c676f)
(block 8 7 12 0x4a52b23f3b0b9519664ed6e730eb23eb951967150ed4e8b34fb34398d12e52ba18345eaa3173438f89fabaec19a176f961add32314851f2729c4618c51fd6631c38cb2735bc053a10e345ea50d86bb5185cc545c8ed92c645d96671add3e44cc30c338d6e1db192dd729f18a315720935ca7ce234462aedeaa317609e7d3f89930c8913261a7cceb319d7c19a5ca7ce63153b2e443bd5462644f8c54c8ec539324f091a787addc4e535987aa8c315271d0b73990110b5ca7d263d4405ea74ae5460cd5cb449959cb45d96e1a2cd59cac2831da79f22ed0b7ac948e07d5c8b716eb939a7c1fe9e1fe76b311d3e462bd6762f4c511774bfc62bd4858817a9d2b996a8c674b))))
(block 7 8 11 0x5542948f39155b1a722f1858acdc57c6198f37b898c1775f4dee23bcc28703356214e49d0d735f338b70cecf146c75689cdc41733906db9909359cc44ca22b6ca47b8d7d773b1fa1bdd6282a308ace69b5321227353a6a835f77bfc5d8edbb876ce6a60ed5cce69e554a09da27dd7391da3b461a8e734f3783fe9ad129e98d0696039a7d26b9146eb14f9cb0e6f0b))))))
(branch 129
(branch 140
(branch 155
(block 7 8 12 0x5456324aa2af4277658a9fa30c33982932a2b1cec60a1d4a14f390a2b0cd667163a2dbd7b4124a13f25a685cb9682f305bd628b0fd58d469a58c89bf43aea2a2b9683171ce2a6eb0bdc6d0473ab6c628286a4b633cea3291ee234a2b9c11b4f7b85cce4a7a6dce79b167a514a89395be9ee714568849d94a9d8d39a7bde1a39cf3929655048bc4dcb11)
(branch 67
(block 7 6 10 0x345068d1ca3f48bb96624542dd0627dcec152d04a194f19e7630c5149e94598d3dca3946792d062ebd08bd8e8a5945d9ef454ee1a45dca3944f69f170b199e7a13e973b92c44a293117e7dc34738fb7ed147997e7dc568617e671f63eeca2f68273d7e7729)
(branch 56
(block 7 6 12 0x14e4db963b3908eb96624948eb967223b39a5c5c5362e0a7b5d2c54dca3dc419095fb96973d029d074f72ce63a94c7c53e2e0915fb945adcb4b8e8b280bdb8a9e9eb972c767229b172ca72c4452d170ea5ed3dcb1d9888ebf47da2675c5653431d626d291c71d7e892c44a7c759a57ca6a53870a9c96bf63022d06b979d2c3450649536454e75cce57b3b)
(branch 23
(block 8 8 11 0x10d0a789cd7e4b659daf44e4a2b0d7a3f4a29fa92c5d4b4129e4f6961d74b92c44688f73969e4ec9d93b67ade8fd4c1ef539cd3e8a4f4899458bd3c54e62227679cd0c39e9f3ba8c749c9252deeba589cdcc515ee51653531d60bf41bae3b4b8f8f3041dbe625bc8add4b7d4652eba18528eb5fd9d4f9dd349c8476a339041a9edf31a7868863a954f4f08ea2e915684458b4f45d2a1d63af1f6f097628c5394798dcaf4f53cc4af88bb36921e71d1b841a9ca0d7dd729a187385d98b1d75d9c718ce24cb705ed949291d62bb94d7e7763)
(block 8 8 13 0x4243ae4b4b2722e641bdca8ca6a64f4425d71da5c7c29e83538a71d64189753d16521e6951063ce9ea798d0c67b1e2b42edd6bfb3a9f3b27218f390a7b7cc69e1721735cdf6a34f08ba455a505174a96f21b650f317ae5a7c745ed05175c8b88fb39f1f6f31a25c798df1f4f53cc47585f9cea09f639c335d68353e3c4197f6bb785dbac39e2e7dd16bf29a1820256bace7b3afc798bf17e93122e307ea556d588759a441ac48ebb94d7e7763)))))
(branch 115
(branch 151
(branch 78
(block 8 6 12 0x8694f253438ed944f5415fb944251d4b829d8a2fcbd4dc9445e871d3f92510da497b1db291122f1db7d2c4a5da4067a0e514b4180cf62e0adaabb43358b3d888cd3ac30ca5a0861a5623010bf758ed50572e5928618359864f1865d53df418d4e344a771ceca4873aaca63b510e638cce50d11434fe4450daa94f4349489719e23635685bc249291353b14446de3ac3a9418b8d48888b5891117b2584944febf7287cb9439a83170e5296827cc941458a2fceb72c4602149508c368ca450eb229d49b2949b7d2c295a23448bc04ca1d4d13d8c313b808f9509754f7d2a259e92344739497b558ed141cc9b21b3b5ca262c6c3498b9c74b77188b9638ecec8086f62c4c3195327b0d4f39)
(block 8 9 13 0x19c1cf46a191704dc062a2863b6f5f9fc26cfe19d86930e6e30a930c45b152e0c64597cfea70c5808506de6f23a8091d9ed144eebf39338c314b4105c98d7e294c56194416e2058a6f8e9e6a2226e324a52e2b0118b39608bd052ae6a22856f1d8482c4e67f24c22ad13f8c6b730c618fea7b18bc5663a43494c76ca72959187a9d5498931acaab6304daf6022f63b3d8a965253551fb01089cf493af8bf2e5118bb94718e514ec5be851a9c6098ae39d8aabb43e50ac594c76a2111c6c548ad545e8bd8a9fb011262e54ee5292276a7a8917b78bd5be1b1da589b2dc1875333a4c5b936e30996285eb957254d86a79c9c42b5825b87eaaa2f71356d448b8b944d7ae55395154ce52862bf3927351a9ac6933386711653a4476a228a9638691145475a26894355b551fa26311137418ac045e8a78bb96df37))
(branch 148
(block 7 7 12 0x9d1151dab7418574dd8cfe5b41371d92b14aa8a0c753a556c67f60eaf3b15a476923f84d9fd27430a893b26383abd54d62264f49cdc5551d0bed963a5d1554395511d5cd45470d2ab53a187ea1a8ad8c5ee2a3b4b1c54e650e1b559bdbc4ed4644e6e2765950da19fc66ab6c6594b1841afe130d15a2f4b72c67da44fe21dc73b18630d2737aa93b24c5c98aeb0314ce939bb0e735f)
(block 8 8 11 0x76afee36d17e116aaa257b41157b6cec4994124e6e084d9472d168711b7c4c396865644b871e3d4743a79575bc24441a5ca3a1d3e8a2fc9bb162b1706f8b96f1ca592de0fe75d8cb22f2fa14f4fa59c68630628cbda1872a8c315ca4f0c3ab9632f37b53d14e38bd3e7259d57296ba9012fa42ae6ae7f10a2929d86e0c35845b1451ae54e18b5171d3e771d14e29c5ea749e0ff450a77e91111d6194153bf49f4f8b83ad8a6b09b28a9d8e8a128a9d808c5ab9fc71aae38c8b628a718b3909e315c62f48b53d5dfb4f1825f8b72fd39179a084eaf613013f8ab9f53916e424ff0171d7e762fca9a4ca32a69d93b53a2c5398a7599a45c76ae4eb9c8a0a9ceb7293c13635e0d7e33462b0c93af99e6f25)))
(branch 125
(branch 143
(block 7 7 11 0x5654f2535328a252b99ccbc25243d16a62832524b2f0e598be696a784bc496ab29a2d4c2fe621cea63d53997d2d376d009ba093dea4f45fcbe12e5a58619eb7524b171ca2fe132f0ed0adb6bd6ab29a2925454c31864bd295cbd6735f19a3e45365f09729311632f1559e863b3cb7d3662f92d6a9ca5eb51)
(block 8 8 13 0x67b5c444eea650c5571f11b7cdca789dc56da137a6ac6a25048a84571f639d8f5a7ac687170c37e8a8b0c57d3630c594dab976ce6232f276172f51eb45a19531eb519b8435622fe7b3b1ee435152da176d2f55885fc54f7a0d0c6196d0c3a4a8315b7cdc9d85d0f5c7dbc339ea4468b5fa18f557e6eadb18c3186730ad18ea99b965a1c5415b370ad7ad0e2a187374eea30daa8075504a15cbd68630c30dea939b8c11eac70b167ac2b99dd7c33ef638cc3b99551fb0da9cbe732928a2c62231ce3a093e063d06a745aa82953ac71f2c11dab99c87ed8c6783f9cc395eb41afd2e2e13c53b1c15a5db18c3c193949d7e6e2fca8b0c66898b0536ad0bf39b965f25))
(branch 95
(branch 155
(block 7 8 13 0x7a98a9722a3964a3e5869b1177298ca08769838a99e220f5688c386d56520893b5366797dbc8a98222e523b525253510ed94a4b570ed94d0c1532945d4eaa22e75dcc3adda92d4dca4a47a8ad22e9194d7ec62f6ed1db6318a2c4cec322e45c3998a4eab65213e4af5c188acbc22b6397e1c2a415aeb54a2e2b41b79ac172c11b844d5ac11ea20c7d3b627552788a91576876d8e4a9f1727ac058e93)
(branch 165
(block 8 7 11 0x84b1441bac2dece59da25262ef50ebb793d212bac547596d8ed5e77311062836d7a83163a7320cafa6df247428363588589cc9d9763af58bc9410939b967a05bb9683250a6b967b0902ded6f5398e50e592d4d37317c93d084a2eb9c5b945067a1be62f50de1bdea8486f2db8392a6c4f61a5050dc1bae3b1f03fae42e4ff3b498475ea13b1d3fb3c49cec3fbacc609f80a3427e127eb3c72811b0972ac492ab4c22a44256293378ece62228ac044f94d17b15808f98ec2427ce63d58e0f939b1d260f5afaf7013fc95372f)
(branch 160
(block 8 8 12 0x928e53d6d649454ca492dcebe3b4405254dd5c23ac3768ad1e476a3a9d94d14729297a858925288399364794bd63b51a9c7c7aaae5bc5cadf578485cc762a2de5bf1e3d62f1522a8e872ae42c2875dc4f1e3d62f57988f91762e55aed1da58d2a8a9743d62b6594d0c3d6ae58e2a51456a145682b6af65aabd450dda15aed7ac565207fb1bd455501b3db42a755041976c6b9768bcd8deb5f9285dab4496c650cba17343abbb4a1aa22aa1bd3f51abbd63b3b02b5738baf93b4069a2e45cd0ede5ac94a76495fb6705b51abac04b9b95ea1cb110729fe4aa117372c253b5fa28bcd54aa9eb3b0e5b7d0c39a521da72a7494bd7336ba8828b0980b9418e7349bd4b087abf6e6394f5a18fd17b61808bd57c3b6c227deb435cc547a8a89adca0737abf49b498eb5dc96c72f)
(block 8 8 12 0xa8dbd3db5c746797b9eca49882f69d76ca68b5313255dda3e4274a12b4ca3ad2aed09d688b7ade136523a10e837a9532548375c3653430ed8e8929cea64a4768ed84c76c63e47cc9492c768a3e489a4a3d551b281cddb457cca6be424ed584768ed425f3250f556884bd4ed1da56c95f329212568a92128d758cf7a84dc9444c4ddb1dabcec2533bb393b0eb9d9c43ae52476034da982f301a9d343b65289d0ede2023ae4a495375304aca5a2406f29109f759eaa1d86c64ec275da2b5eb2905495af50a939bb65239276e91fa446ca404cf30e3a91a8929404585da1328975c941278f23b6b9d97a4a50109f75c96c62f1d2475113a5d6495610989436f44c4dda9d113b591376bd68b2f))))
(block 8 8 10 0x27275b145396e4e5878725e55586ed2a29c8ed25f459893909cd05ea76d56531314d2be5eedf3d808a6b945cede29b512c2b1dbe8af5989734e53d94c5c29676a9829ea34d262a2d049caa359b98f90f3a68c32037b7cb141f3699d8c7a0bf43b6e61fb73a0d469e1da61901668f3396e6a709e18f63a094b283637ba6c3f58e2958a094cc6d3530f5c3d8ea26b978c718e8318627e0c6384fd5c4f76860682c77aa4ebf25)))))
(branch 123
(branch 125
(branch 143
(block 7 7 10 0x6694f125a0a5f4b32acc4e676e31258889ec4454d734182866bb448bd6724a4a0c1494dee5aa912d4e54525ecd426922634b20a172ed9cd3ee21cb31516a71912b4459a728b3277532765ce562a4639cea7297a93d167713360b51)
(block 8 8 13 0x1632a73729605cd169711968b1c2e5622263092b2f3bb1a0cc3aa68b2d6a9848d44b58cb25b19ce6ecf2ee1659c846c368b1127219e951227586c2d722625c6229b9682e5eb3912e4d99228e17639482cb315c842e8a9b56dc4163a8ac433e870b7aca66f6f0b19d95310d536e231ea696ae6323d47a883163395ce14116b99cd4c20d9e2de1da86ae672575184e5470bb1dc428c5994763a885c61b050b954e16f59ccdc15371a896d0b15cc36733b94d3c4459a7a911a58b90b2a542459f4f8cd4c85a32668cd4a90ba28a7dcc59d4deb0d9c85eae496c65ca136b3066a984a6a36b54d66731fa504a0bf439936795996550cb2aee9b86d2e572f))
(branch 130
(branch 143
(block 7 7 8 0xb725a5147a8c9a8aa50ea30665b5462e4b72a64668a1eb519da8ee66f25a2e50a31ca1cb55254d3b1eb2d1668c92b4ed6f4539a0ca08a8c767650453e832d1ea21cc76ba1863d043146293b68d9d3e73a994f16f4389b199e4a7a0d674b)
(branch 167
(block 8 8 11 0x5990145d9c9cae46488b7990b4b9632c6b7045b3c45d9e72b921658d6e853cd07291e6a083e6730d948f90f9a5bcc949f33992850841d2d524354e2a3490c1a8c35466f086d2d7252c4e573497993971ade3b3b15154d6612585acc41953669ccb8aa64651a54e16a34381cd8aa925a1cd8a24541062dc672a98cae446480c7526a718a464928bed4e32691839cc2d72217454b42f6e22f58a58ea65c56f85ce63aa3378a9a3ab33d4968f34d8a9ce44e6e34b8c85ce93451173985ae59f37)
(block 8 8 13 0x5cd9c4186386722c7a98a2a5727337d9e831d2c63f6ae2dc7ed5d072504350b5cce45c819d8d6f8739807f630753343f775b9cd072b1360abcee4a875189cc741bd8a51572f313ba888cd052b166cda293bc3dcc3d51d9cd4c2e3418e91da9d5ce73719a1da8394876842e4b39b9d8c18f7718f6d92d2e562324ae8ab93d42853e272b98e90b7ac9452e3227dead19bb3c5c83cd0eeb1a3630eb5984caccd15ba5e5211ab9163868b9282eb85ca45268a31476acc62a9dd7192960a337b15d656c62945526c66fa0c766f6f)))
(branch 140
(branch 155
(block 8 7 12 0x1490b796fb2bb69b314754f0e58590b548a9d8d9a2170d2c753988f31cb0b18a728688e576a5d672f75d44ad95b08ed3616efc28e52da8ed969250ca0a9a18a50d3d5b8ebcca787310e75acee63b43969ea326343b7c2ee253c75e0433466d34cdcf69f8713d166bdbe825d66bdc3d8ea739092db53153e16524eb10d98d365e5945961b7111a92b34a69cb31888eb4945a6f61836b173c38911f70765a48f3106a7b8d3e3b4b29ebd8cfa194b58e3a4345e94f67c7433d66e550e165ade745)
(branch 151
(block 8 6 11 0x4348e94366cb40a15cd3e922e6a73929253d51948e358c750a3a9af4a4bcd1a5045199aa7039d8dde2f58b09649bc8e949798474e34923a5950a34509a6c3429d4d1a52463bcc29d5a9321a1e691259d6b30b3a4a820b3a6d4e127364d2c96a9a94879bac79c245ad43a8ca69204dd948ea134d59d2c58d9a32613438693915a62a524b18aeb1d62c48125447502c51096499a18a95489d44aca496b3166167096498a949cea697)
(block 8 7 14 0x1738e9670d1a683461aebb8dce735b2621074f23b73a2d4c86886e0d6618a72cc6a629c41acd538ed2ca58ed29a4dd9e6242468a82506173122284872c442a739888cf8590b50696b99890d4c5634b54594a0c94818ec729538eb0d175a12b32b931345095ba5ede041a2c2ca9141ae6cf1125aa2886a5aa2a0d732911659a962cd2e19aed19a76ab5064a49ca977127353538f33948d52ca5838a168b1f94114c571ca8597ca6dc55314b2788748c36e6835ccc69e172a317154e9e848b8d84bb929b0e1dd6830ebb8d2e3f43)))
(branch 100
(block 8 7 11 0x2a4e652c1be3a731527aa0d5ac72864443f90e4757b0da58b2b3452df31d9bacc0eb88c7e9633444566eb1015689540566f5968f507eab59ac711f7aace9e992524a672889634e63a3d459c7c86c44b1a7633449cee9f1da5a9c97a86166ef66862cec86cbc958eba1acd2e08759875ace5f1f0bd9e84bd672d62c443f566166bd62c7697090a312d3eacdea1ca0dabd62cb6220a7848a714eb3a58eb4265ac51d6e50b32e75194bd63e52d2b4dcb7a6eb19c63f13152840a9c3facdeb2903e94ea5808a9d9ce362af45387e9def5153548a353b14de3d454b145298a24d123f4fcee3b41)
(branch 150
(block 8 8 12 0x3d4286f54588ebd53951b3c265165488d51b1423b3b66847696932868b67946b914a08d379174b256cd7a8cd0de3ce4a8b073528c566a655a3150b18a1d6177310d45d0d7218a929bd52c70e61cc758e6f337856e562cf4f9d9cd0631d1d42d3b12f8fd0ca789d8ebce96b714a203091019d8c5404fb1d5e92b143b78c57588eaf44262343a795c3cced668eb688296573ea6d7b2f5982947141cec4ddbc86873718a5c46874f202149a7d2d4359cbd6e97)
(block 8 7 11 0x4e4f93b4569fa0edc2885ac74fb2d442e5eb3986ca4a585cc2d464bd0b2520e68718e9385ce427ce67583f58e733ad272bb9867cec67ca4a5929bd85cb1c1fb29639ce572fb194b296f90e675d45e7250a7b1e5219a3d439b15536959676314798833cd4f4f0f930731b4839bcd0bacc96963f42c616548fd53d3c54deb410efc290b1de19f7385d661b259c8ef3147798b3b13b77b3c7799e3b54118b019dd8e8b1d))))))
(branch 117
(branch 150
(branch 75
(branch 93
(block 8 6 11 0x1c47eb10c50ea1dd9caeb31095996e29620467ab92ca315a838bbbc20e7620d2bc7841ceeaeff212276f57698620d3bbd91730c34563291055052b8a8c31074b8bd8672157888b6d060a41468c468a19a4258b7194d0c769298acec2c4ef41966425ff2bb2d7c344f6292bd858deec35b2927b6185862f63040b14b1a9329488fc4097b6292d662c6a195c4688d6294b22a8bd8cae3b2b61dea1d8c628ef316c35bc792d472f)
(block 8 7 12 0x12ac32fc334d11a32f5893745c6694b2f618ad0ea3b52ab15fc642fd16b71ca22eb37785c68645ddf57948c519262987177f95c4455a77884d0c73629651cc0e67158a0d7e6b29245ebe08d196bed16692f0751d8c5344c625e574aa0433432b46beb1598b122e1ce12c50e562cbd6e07683256314b19dacc0c6b31ce76b70832232bb98632cc8d09d4187318d2ab19dd7c1ccb39dcbd7e7f22e2528bbd4b58f58bcbd6628cb38ab92e2e5049cc5e5eb36280fe6eb12e220c4b4c88ecdddab35f967106abac432433ac57f370ed315222c65ae52f5648f53785292aed2c625652f558cbd870b))
(branch 93
(branch 95
(block 7 6 11 0x1fe937b21a2ae6108db299c4a53b2b949979fd2a1092ea1a5511a55ddab950d0c73009cfa4f0fe33a553209e7d10d46a655a830439f55a223094a83b65e67315321ca7d04164a3162a644c8ed46676256c910e14c4b4ca0ac592a56c231429a1276a56520d188d0d5710b94c7e1ab3)
(branch 65
(block 7 6 10 0x464ad07f45d432b22e15b178ccec235423d59245ca31a2a12c8a5aeef584bbca0899346224645849327a362e3b43451a2350ea30498dd1aa12c8951a28d0ba4681ba35daa184888ce48b87a9d5427f009ce71750a344a6860ad689da3f9dc65635f1ca0fcfe1ec8580f46b0c8087b1fea2476863717330eae0be264e6753f8c91323d586734689d42056c7697170cd50b0e331f)
(block 8 7 11 0x17b0f61734d77ddc6496623546192b311ad139d7c4c8c50e697899afa559250450e5e530ca1951a57de673509fc2cd320d13cc767314d1a06ea31cc8b97b9794d4247c284c228c4aa84a67764e1c0a149d36ee212c9a1a763bd670b2a56133b7f94d2eec92b65de8612ad11777ab0eaea18f81cc5c90d689c70e82a343988eb145452629c5dfe282a38fa86960c362a545689dae5da172ed45e2228e0a8d16218b0930d2ac90619d41551a7f498c312a7f2584a8dac33d82368317117499864f22e30dff2b39a86be47)))
(branch 102
(block 7 7 13 0x4ecc6d1588bbd265e107434f88e906b161c6456adc5184f39e560b1a6a0ce79d95c26d624dc409a37712b68ac5861e62b5ce4f5b9ac4eca4cbc5cc5c738830e241b9ebed15889921a0c72b5cb9d6e25e8bb25667f1063cce63242b62e50c509cf5b68ac4588e776a02b9518adb4473901468a139d8aa56191d3b43ce5e94b25671f)
(branch 138
(block 8 8 11 0x5853b0b0acdcf1f0875f90b30cea9dd5c27c5997f199d89930cbf3a90b09952d8ae721661afd6e4f172276e727683598a5618316133b1d57e670e75b858d8c588992c4c62c507435f8b71ce14ac59bb0c978c594876dc66ebf1868289f15a3b563190c358add7e2fad873adc9ba0ac30967695a4dc9ebf85a2c2ba164ed0b73897c648d6189cc158a2129512af531456bfc92898b150b8bcdd92a309cd06be1134cb15ce2beb3648244ae810b921a94d0e1276ac48686312a4a4622361a8358a64a18e659a6d7e7f)
(branch 156
(branch 63
(block 6 7 9 0x73942b9085d2e2e29516235a232464a344a9054351a8314a29572e730b0425482c5d92b314224a4cb15ceb7)
(branch 81
(block 8 7 13 0x27647c3b6323b6763b63f5f1a292cdeb63b4ff2173710b47e2e23b3768a0c30e864966f0515a7fa82c917246861ae48bb454a56b9c7a14ac30e99bb142c55a8310b5c58224d73050ada4b242e4d17689bb447fae54a4955ae73099c45dfead8475a292cdc29ced26282a59cf4318692cde162e4729448e91ac11297ab263f57286738888a59d94997c66b625f4b26e9793773d6d265dc76d7c76a0c8691d8cb9c50929af9063445cb0dcf430a53146294e2e314e721a8d68d2e3e0d1abd0c5c852b4686e72873723e2ae538b8a511ac568d2e164f)
(block 8 6 11 0x5146a9472acc2354a59984172614187698c73a6f135b85cb9c52c7d86265664f020d3f730e7a594b85acc57c8fa0eb6c3278afa3f730e785acc57e564de16c3ab9cc11ab9528979ce11ab937a4c4151a234dec34f8ad0af9bd270512a56b245c899728269bd8a56b9d666708b9cf0b5989bc2d861cc18a7526e517390b12a6141acc628e720d4ac33391728450cdc2e4ad288c32164363eb332b9c85a7661a0c9e9118643542738950deb73882958ac39b8a1a0c4dd2f8cb0cb717841582830e6b7137419431ff5750b0e168b)))
(branch 39
(block 7 7 10 0x2642b53e8311a931323e89962886c7d5ab313256cc627d0642d2621a9921aad599b41329f24ee6394395628ec7d6673063a191145cae2fc8313268ace160e5284835fd0c868eab38fa4431852b25664748eb157e7f0b95288fc5dca2b42b62f1d3091f42c4762e8d0b97295ae73e88e9d421b1772a358a5246285d56c5c7a98b09648a523a4dd8a8d0ad62a8456b9da2a3)
(block 8 8 12 0x5987762c5ca08e78b9bc52a82d113e47cde1931f928ef2c286c2ca0b14c98b89139da35717e20cb38f92620c8e932b3ab892d950d24ac934414d261925d4363f87518dc3457209152b2566212a14356e21a9921a4763e630d10d188c35628312525622b35f9fc598a506373ab486ae30560856a3486c158a0c5848f58bdc43a89b56d25920ad8ca4c56a3a2358a64c7c235056297164d5c6e52459c045cc14648c95f8bf238c91325c63ebf2ebd4648ff8e897d8468c76ca11aa32cc8ec51662ce570d3f984465835192f04cb1682e75985988ec5c46b15471f1b88597f7309bb2616b31263fe161828d2c63ea3ab84157218c1964a7508ea348e7392c8b95f13a0d82a30a50ba1fa0d92b306359afcfe73)))))))
(branch 156
(branch 96
(block 8 8 12 0x101434296521cb0b58e2e49442e2e8db4c741d31772892a2f1d52888b950d1173a88bba54a23f3b068d2edf1756c75064341d4c58eb4452e1a26f4b1ff518ec5c8b84de3b1772d051b191060a39bc6450d1786ae5fe2828bc74948ed476e24648ec2e2f37b791721ac321b290b9768469873d8b9171265cbb61b2bafc1430c4764ae55995ac920a2571722f6f22ee520ac59e9253442868259b163a42c51c5c51a3ad12164fa2d5a1579296e42ca332a241bcea47c915188fc954ab911f59892b954628d1aad23a3f88723f1d4691d23f2585b45dae7)
(branch 114
(block 7 6 11 0x22c9780b9d5a137a2c651b410a7468634088109b92e8153a345e54e10a3cd4e8120a8632204751271773c7428a8d8b9250a7a5c5e3a0f340c7447d4e8da08afa0d2f768e92842e4692cebf2b82aec52c14e2ea09bc8ca4abb62862cdc8ec9566c9)
(branch 69
(block 8 7 12 0x6293714ac34184754ac314e61b154230c4d8dec5738c304e6b03bcdd870b0ad0964db154230d064f009545b82866f5b05ca866f0b61839b141654ac34b9b410dad8b153cdd421434badc284ff168b10ff3aa0c9717d6c5892e41a9e3214eb71460f76f142a7beb160acd12f618de57caf8a75cced063145698ab725e4be16c34b857d7262cec28297b7a3b438289db344ee1a4ee0ac542dcf7516261880b14d62c54e066ac5476f0ce42c9bdbc9f0a542a9d7257d3761a0c418a18d6ad98d6e25f0b61a5e3213e20cfeb91e651b1442d0d18b1da18b70b97fd6e6ec382850a8c8c8a79ba0c9bb0dcf63)
(branch 51
(branch 177
(block 7 7 11 0x14650d775f13e5383459ab1519bc29d86141afa9c18d8a9351cdcaf95f9d8ff57ca8c5e6e832a245ece54ebe08adcebea79b859bb44deb6d197a5c26f190a38cae5fe1879b26e50ee32918a10a935c842a4d664a5772bafc1426f15b88ef4de4a2b462aec94a6eb38b89314a24d02c561b2422eed454649a2ad14a4648bc159ab9518238c515a4d661196694a5cd6c15a4d86e7)
(block 8 7 13 0xa98edaf9bc50c76ceebe8319a8e861cbdda972ce2868325f1e3b6bf0509d941a9accde54cafd0c97b1586c9047ddb43bb876d6d4345ebee722e4bd8657d5323e45cedb38edafcecad851ac4c93796154d2f2f8c8a9ddc4bd8654da35f73decaf8ed15fb3d0c53ced064bced0c397bfd2e1ff670769871595d7e0a149a1b0d9223e30e5f5b0c395d7dcf9f18602cb454ac326ec5518a5314afaecb0a6f9f0f89dd7c76a4b37418a53151d2769b9532b44aace5eed4b889091a49641539ba86c35384ba4566cd22ec58282954624d0b59bb4769255cb344bb144168614a5c8beb62e526c3738952b48b88bd7d670506f928c561bd59351))
(block 8 7 12 0x24b010cd94bd430e530d12258a3a0a36690d5ddbc869da172ed3354a4f4688e9da928c314eb95293c5299a26eed3357229c86a3b4b5ddbd071923a22f6f15f6191c6296f1225961cdd4229c43652bb122c3418c30c5a590d18b199bdbcdf0518a54d9a30c5694ecd518c5162cd14a2358627657162a766a8eae31461c7c598a5618c32958a91059c65da3160aa91255c8b1435a219a7161a8c9e172cd14ec542cfee721a53886ca47fc76ae21ac311d86b146e16214ec52ee3a28cbb46815e2ea311da5aed076f8c812685a8d72216b9216a361895d7c4698611d0a835dd5c5d8ed12659846aed072baf9fc2cee2085768bb2158683a18c318649a8e6f6f82858b44c342c334dea72be15ca76688ed0d87570ed45d725b8b914a83539fdcf63)))))
(branch 162
(branch 95
(branch 97
(block 6 6 9 0x9b9cc2c5320fab94fc546292f47ede9d0b14191d062c74f2755088fc34508ff86c7462cad3a25f0b216b34fa1413a62c766e2deb64a48cadf374be1697)
(branch 89
(block 7 7 11 0x4748eca42c5524f0e58e88ecdc84a3b2fa68b2c76529723a425412b8a903a9f4ae1cc7d34a756e25295dcc97ced627f14323b3b2a815d2ab13f88307d58d4458b9552029aa63a812658abb0ed4a6862025363b699b95524a94d265f0b111282e523ac516792c2e9642d3b0e5b395f9d90195d04546569dc77260e67f08739aa462a54282c59d96742e9725b9854aaaed23a76a0ca6a56871f)
(block 8 8 13 0x5363eed04ec249bc349b1d0a184a0a869293b472aa5724bc7ab443d85d3d563094aaec2ee52177291ca4265365b783b6df0b9b84ec045dca65f132327288d8e83963a524e5adc2443497a26921531f4aec223a892ebb49a344222b172c252a47c8fb952b5c92f12f4dd12ed2867f2575b8998c4ad524752556d2b09f92cbcd60a6b95db2f4acfe73125a5843ab66e11f9da5652e16b13f89bc74a588ac25519dc7d2b4689d2343946b27a7c21cd20dca2735495509f54c951d0ad5886746953370a9282bba8caec6076dbe17378984a51d3f87f2751ab12b447d5a4643e9314646e8d5882770f1f078554964693b31ac6c30d07d1ac3e91b6127a7c9489d0e73f83d4fe4b46ac6124c42ec3e8d13a7f769768683)))
(branch 115
(block 8 6 13 0x26e2ca2220c8ba8e1ab126e14e8322e53a8ec645c92bb50595ae47693a42ce608c87da0a94e6e5518ed23f4b4f88ba4a23984769169f5687d0b130ab4b714b8f86123a729cedf0b59b048292e4ad724dca747c9b94eb759b0c289da5c96214629506b9538b1a5eed13e4ad870d09bd2d5160c751a15ab321a24a855699a8723e4a686167879d83c8f89bc762e949dc8f91d9b894d7c475671f9ddee3214e8322a9f11176ae48e873768834451d4eacd52d10ad15b25809254548aa96829489b8adc4d048f8d1306e3010938bb949ba762b49da9d25a8c363ac5)
(branch 130
(block 6 5 10 0x2cf410c3a4a2e1638cb0c598a12034342d8610bb8ba5836f8ecdca48b88526d697b2dbc30d775fa1ca422b6dc39063a5ff2b)
(branch 140
(block 8 8 12 0x2771d0a78ea4b4d23a1adff372624c529378a0c2c3461a58e2f1d9bdbc5296f8e892ddc94a9b5f23822e7560c766e4f0f3222a0a1c7786f53c76762bf4319a88a834b9890d1e74d1cb410c186866d8dde1633c9caa7b7c766e8d2be2b4335163f538b3cec9d986b38f93b2768b28621abb9dd8c336524363eb319a77cdc6e282336535f0445cb5f5d95f2836160d2c9ba3e4dc8fcef1e4a50d222cdafdec9e455114a48e8955d92566cec2b4ada963a58e2a66cdc335462e821d46475673b398669678eceef71f3385ae2294d0c1cb4123ab36094b435771f141b988bae54e39479ac466c756737b7a0c16763b394b10da68e52be2eedf6b88d0e62293430cd5dcee521e74d1cb411636294d619872b763778cd22ec522f6318a22ec55ba2ce5b7c766e97)
(block 6 7 7 0xb7d8ca0c04b18b195c3430e5f2508d608a0a358a126c55387314345edec15b8c50e93adbcaba874d45d871d)))))
(branch 138
(branch 177
(branch 95
(block 7 7 11 0x11d628b15c155166b21a5c9fc3e899469412c55a2533bbd846a54264fe911761499bd0562ad2e8ed2521173b769294ac12a575dcee12b186835ced3e831299d894a6e0d11dd4e5e97b782b8750ea571d827154c73b3f8872528695c3b11d62a5e12938d26864b5dacc4193e48842d729f1194aac51612a1032962acc26eb72b92f85ac52ec3)
(block 8 7 13 0x5042a667afceca594d09b49d4cdf2f1da5c683370c8d7c2e4aa162b3162b9b7c36523fc5045dac6535f9d8c30a561dc4505ff3b14657ccf299ba0ca09539d8cd1170d2822cd4e335633b948518a761d0431b5fa0bb46698a3345d33ca66e534314bba6d9c1a36d4a5675397a5c54c49d245c98b412822ccc5b7c766e57cb78b0a0d73430b366a3a4745ca45873794867088ae5da2dc62a6f0161d7e57051065189796eb36189b825a2e768313e8ca8c9bb0cab9411272f0a74bcee32b3688931375054a53b0c2b89333acd8ae721212f0907961aec8e8a32eaa58a1252ca8c928a32c932675687f07f2395f4bc56930fe335361751d62943186cd04749cbcce47613291868b84bc8e6749cdd66c9))
(branch 165
(block 7 6 13 0x11f0b373cc482de420d5a23b317384469ba35fb4447e7697c5c57e3e31415751dc5677fab66297d0464c9424acdb0886a64a7276f318a5da4d1a1e74d50453541a1afc52657055c829a9c7f1cc1b8fe93a9e1c23b41738b0c157624a504ba5db14a093d92acd922be4748ccc4931f4bca085d54e23255fb9412ea5a6872a3f755368273814d764aece5bd0c4ca76b35f943146c504669b2f59d4d9309)
(branch 171
(block 8 7 13 0x15f3bc92d042c305a48c943653431064751a29cb3099325666f62cec30d623bd2653cdc9d8bfa188353a2c3456234529288ed4682ee86eda0845e773124b53276a1ca59227729053ae4e32b828a4cac2cd8b3b739494ec94d0ca1894d0ddb4112b61a4a2b5254ee82c90c52e6522775f95c1485a82166c59db9cf217262ca49db9c4a6861538ed0cd6bf45dd450e92316e2264959134d94943686b1aa894bd44f52ac56485fcec9b73c245058a4244944c4bb4154b149590b9bacd922a6adcdc3b505b6abf2b0ed2831faf92b82d0d7ee5)
(branch 183
(block 7 7 12 0x11f0b9212c9217199888ed4c799058e8f323b53ba8c984d941a36d5fc3653432a629b671da94901a6d4d2e27b53109a9d7ca08c316709a9a5d925342822ed3687670e598888a26aa9e8404e7551db19a6d4d7e54d17505cf2f119a4886a5e8644cbdcc489ae2ad20a16251ca505aa943a6c7498a3a2e31d82c045ae924368787458a0b9c8b94159b2450cae16343a0afdcb37)
(branch 195
(block 7 6 12 0x177430bfa9a3a50e533b0535eb29af82c2cda4a7a29353066d24f361a6d7e0a2935f738689863d14d346ce57276689fc4ec59d36ce20e86426bebb5fcac30e9a04b59aed2e1fc8992959aed7e4f4b37395518b291098094d92d4d932f0a9afee62cd2654d4f37)
(block 8 7 13 0x54f1e2835b54e5ee7286bf276a185fd0c25284e16e33b988a0d6c98d4e5f5f2be5f88342dce106e70b19dafca08c94197e2fc9b1a2b1739e6ea45c64a0cbf12fa0b9dca7f143b3850e62ed4a505286a9a5e94b26be2838f2a62a7714bebf3b5f92b25f412b73b7399c23a64d6ca9d365e08339ebea715397879bfece54ebf752be2e5da0c5648ed8caecce59c41d7cff099d84c817f538cdc562ad474808ad738b1162ad5f99c8096d42d7e9723a2cd9224b535f84cb24bf4bb966f7b292504a0a5230e575f5ce863fc3fe623b6535f9d873cae5e524a0d0c7f88ca9cedafcec95cbcce1775f24b2b2f72f23a92a82265922835b5fcddca141afa564ae53431fe252edafcec6492e73cbe139f))))))
(branch 165
(block 7 8 10 0x14d1e672d043054a2843b8c69712e2f2cd8b1d0b323b0d68b9c265624745dceec64c52f29a86a228ea0c436564ac9772872d363a63a18994743d53361092d34abcee3b0d59afc1deb30fa4967a9562897c9497c5d537a8bb11a50b14b189b0a28318e86bf0979c53e18b2fa9acdcac9)
(branch 171
(block 7 7 10 0x1252771d1259dab62bf2b23a88a163f81086ca6876f11d9491d9d8a4d0e3f4111d94925476764ec95ca449a3f5f9e91f23f43a0872a3b5b4b94125495a62e50a0ca63ef51deaac770222f31061a852a3163a47d437aca6dec911d9d8ed05fd561b2910d94c7686e7)
(branch 177
(block 8 8 12 0x7290d94d0c5f941111a9cf512b2cbc5b9925f94e18ac94989da947a93b8eb2476b9c35afcce12f5991c4bc764195f31afc436523b51d97b9cfe2fca718a1ff3b2a72f8ca4c3163a9286b5f91d73876cf4a9c749dc963267c9839e1b43073b0cbf2e88ccf54144cbede8515f9d876ced063fc316535f03eca5ea836492921b2b12b3b2761d9294ed2f25acd7ebb14123a25457d86e786ca6864345fbb5170bf86ca40835fc36cf1d9d89dc355f1ea9e9178eb2656146e53d48bd0439566e72cea9c665e97)
(block 8 7 13 0x2bf2f2e71f13b4bd9254dce7f2be2cd7e738a52a6ad9caa38c95317f5b106295cea327e4c5f9ce08ec939d2657c2fd8b3b8f8b3146a9b9c4eee6bf3fe1c8f85fd6c57e32395cf5397dbc95851ca476a1b2baf91d23b192bf2b978a1afc9d8afafe5654ca3978afb24e7cb9fc95a9c9d8bf9595328e5e53e970e2fc23b2f6192f4757f5b13bafa9f260b8c7473c3653431ea3d5e6295198e8536a6c92dcafafdcb2fb7a5c59c89d7e562ce764451d18a3b52b29a192911ae53168223494a549eb144aebe146c57fb959245ca6cec2c32f4abb464a3ac511da189797b9632bb))))))))
(branch 99
(branch 150
(branch 165
(branch 121
(block 7 8 10 0x25c2858a7f15acf08d6287d9463ece6cf56a94444808630c91c9ec7367aa55a47495c158acd062ded42544fa0fb6fa084ad4351929491bd2f1761bc531cd274f195a088db0a6e23a2b2fb58ba6936f8b91732467bee2af5)
(branch 161
(block 5 5 7 0x11d3d43d63a19ead7cd3c7ca3a7a829aec3d506cfa7a2c335f2990cd8889b28e16fb)
(branch 177
(block 8 8 11 0x2858b1d24a42df6b925645c8326c40976405367d8e84ae831d028d060b1709516e62c751739a2c4ae22fb5cba48e826e1cac4e7518b85897229e555488c11ab11da5673498a32825c692979ce160bb176b18b82faee3a8322e13705678528ad58bed2f859cd161628baec5262f710838e82df134117641927518bd3c3241465facac62f0d12f42e4a5bc97d3e3a504588b1a0ba4a4c2c589494bd5a2c5d3518b9ccfaf5)
(block 8 8 11 0x4049b8abcde931d23e37d044dcb97485895a831fa6f29247e9e537ac5c14f5ca7e3efb09d276f58e89dc741d27aa03498ed3cfa3e4a54c89d872d44e6e90549bc53a78a505da36a2b12566f39bd62e9325e2e4979f5763e4e91faf56787ca7cfb1ea3ecbc0a6f525c5e3e2234f2228bae41f63e4943ec7e0a5bc2847d46839b2562cf162a0c7e2ef5418454fa20a72d3e2eb90e522e5ccec958aa172a111ab1729ccde45ca8cec52864a3562733ebd52773))))
(branch 177
(branch 102
(block 7 7 10 0x22230d1d4bd0c29b17a7bec45d197d89b162fb3c8751522a52a734682fd0c67cec2593eafcad06ed0588b14598743948978b19dde497d464a1cca8cbc152b148bec3e9872b8bbd4a18993166e50d378e943a49113b4444d76f15b5b6a32f1f615f46952730de6b118b12347a9f639162a12fd3e2ef3)
(branch 93
(block 7 7 11 0x2b4bf1e6749f441bb47697a3a4f3628e33249d9d283146971da41afcfa15f71bf44abb44ec8e5fb14e7091092132b74850d3b2392b0a99d91ce68d1178ca0c1cd521cd3ebf76ae420a9f46906286fd7192b74b0c45d2933c94a4a7d15257d62ed9d8c307b17eb13e9870d17e808c32fecf1da182b4fa8357e56f5)
(branch 84
(block 7 6 10 0x3daf5f71110120297276fb71a94314d62b4fa1fccf748e976c74203058e9057d92525449683051050e6958882aa4d028d0e6bf08da88552552608d8bc1446a54fe8376ae41cd1a0675ca3502244469542548d2a97c2e6762565539a4c4bce70b3787d98c2ca3412f2f39c2cfaf5)
(block 8 7 15 0x2469a14950e2682fb10b12b17434de5fcbc7a83a6a31145df7370f5748935c8f52be8cae5063b476cc5322529584b85bd4e92be41b8d86314c315af50e576895a16f53b60ab9378252f59bb3c45dfa2930b252a0e3e876f2864a4615d2a0a53738bd3df63b52b1ea95a853729eaf85e6be9333e6e172ed8c8f5648b9116f525e4bd27370c34990171d7d42471da6182dd0b82bb57219e85dcc46cadea6f25609576ae467bd676831519da6e0b92469aa0929c7c5e9efb39ce4858399ae2e06f7ac5c95b067f2229db8ebe0b7398b130c61c65f71720343a78f31da748a8a131779d6c283177ac2e5e45d2b276e30c38ba874f1865ee3a3d6172f9c85f232fb14112b177a835db484d6de72f1863d48bbecd7370146a5b8c75c6222e37d884c75e624461c2ca790b459871d7ad0ede97))))
(branch 189
(block 8 8 14 0x1e75b079d642e4c3a6871acce6e6fb1d22c5ea23a7aa5ed63d4749bc1d2298e874db474b8cb089774dbe2f591d27aca6720faf51eac307aa0d76404e93d5862ec5ba5d171da4c4c0e645e9efb51894bedc71f04bbd58619a12ebf4f0c923a1223276c752e737987aa2e9711637872aed2f4f10b3797e3943a587671774f4bd14929297a86f18697748cd1d2618d630e16974583eba4c32fd774989cbc56d863ec495ea272fb2724e542f55cb0e162a20e937d44748a74f35c5c2861674b0c7a88bc65d245c4ba2ef585a2e27370afbcd833f87328c1dab94a8ed7a8f92e489bd59a1db198aa0d9e2123e4f5a78b93d6be331f22729e768b91064b9f6e6a32be12f57c464bb9bcc419e60cf0da0c12b4f58a2deb135d83364b5f27266d3c8e9f225d4657c7c8e9898f9326a34f469f5c73b)
(branch 183
(branch 57
(block 7 9 10 0x14d5245cb9472862857d62f58b8c58ecdde76b061dce5e3d47dae41daf561e0c3b4f59c87ace587739bc2c4b9f63ec1db0b7db0e3e42471b243a61b7308ca831779a5cbf9782e616c31711d3178ebce6f5b)
(block 8 7 12 0x22ea52267d913ad9bc898c310b82c4ee60c6a518a4dcfb52a0686a10c31caa4c4e6e11356a0c20536bfa1c54769130f362cde0a2944096216329a1bd458bcd424dc328f3a6d0df6cd089b14b78b879858c5e266b1ea5cd870b9b8c310b2e8e9317179cc4e5e0ba372263318c186233197c3cdc61eac3858fe8697066b8e2e1f7378592f0e9325870d1da23efb6184bcbd378ece48f91d0e32f8de1bd9a4b83e2f4fad87d99f7712e7690b7da6cbbd3c5c840b2463139948974365e757ab0e86a32b612ec30bed24748d7674bc4e5e2e4ed03ab0c61c7542f523a898b707e750953db8d86972fe860f5bb8f58bc4c9485cb96cf432021eb138ba5e9ebb))
(block 8 7 12 0xb9c2d3ab917389a7657d37a1a8489a760ff1327613e9b76d0d7f1514a44d7210258bd542cd0d61ac6fa7861b8ebe97061cde1619f67141729417a9da9b094c2deac3a1856be4ed1393b4de20c549bd9f8312ee39da8c1db8333d1f8581db714566e5fa4c335064bb8e76424f50bf76a4c45dea8589cbd6bec3959cc415869d889ddd1f1864a68638e775f2387aaa4899133f62e205164c8fd06d7aa3586a10ea1cd8645d5f71b25061c73b061bd4971322ea18e39dd7d2e3b53b1274322e7ac4d7ebb)))))
(branch 138
(branch 165
(block 6 7 9 0xb9829317da8c7d88353d4c2c59e11d56885ab4a2b15fbd45066219e839da0a277197dbcc4762ec114197925888829179bba63a2b445ce6b10a0a362e85bec4bce617d4e4db25eae5)
(branch 183
(block 7 6 12 0x23aa0afc182c385bec618ed8c8b0d955f7da8c8c9f68b98884bec41982a31e67d89b5fa2e534305f9f661a245f8aac45f673a9864d0cfb9cc7ca99531e70944cde54d4344ca08f3a6c252e13161979aa9174247ed4e9a56d67a09bc849ca97649432aaed287415fcbc618a4c4dd22875547480a3a657a874c4c86d0f0e28650df73147461a26e96083d616a31413ed474317bb5c4dcb37)
(block 8 8 12 0x8ccbc1bd17131afa9c2b2cd7ac259229b5529212f2fa6bce333b2628090b5f9557d92f1f6cfc387da8c519363d51d39d4c97a3b1372cdc1db2fa992f898f34940b941e1cceed9d82bea79dbd4c11eae56491f2522175398cddf7392262775344eaa4ece9162f38c8a9c7d377dd143a65657e763149bca51612a4dc8bced46e96091372845e62e319e2534314f3baf89b728a784bd592424a18524e72b2a5435c839a3ab9093a988ba1a7d36ed1da4ec28aee8250d3b1fc2e686bb45913129aad0e12f52564762620a50e82b94db957f57)))
(branch 132
(block 8 7 12 0x2332f2333b2762629da9ebe4eced8c9f6cd1139d92f1fa2bea77aced9217f2f12b3b8caec44e7623a4769b3b8cd142a6f58f80fd2e8b17ebba183969b532534398953097a1d04768c5798c972c665e1118fd4c8cd0ca191f7dca52fa2dbc898f51073b458e604da5d1743129aaa3b3ba092b2534311d495f24a5eb3b1170c37aca6863e450e5292bd6775f0f5252fd1caa34b87e9eb3b39d059357129958f511d58bb6762ef2b1d33b1063d5761ea7eac4e717a0886d0cf324a49602e3058cec30d2b4394861d0c30a91a6cc450e9a5bd1a50dfb418b84acbc98cee4af56482caeda08ed8bd0c768e9076afe3b5bc785556538bb525afcec5f941808950e64f9cabf7694d11d62cedd214d8ec5c0e6b93792f6779cbe320c32c49786ca47e8b2c959b3b0949fccdafcadf763)
(branch 126
(branch 165
(block 7 6 10 0x4642fdf32526e127373e9010bee5a08bf26eadbe64b1d2863264a475caa53342fca48679cdcac91930b928c921612f64c2cb1ac90b54683258b88bd3c53cbc202a8ded5a2844bd4150ac5cac924a2c6738bafe3af5)
(branch 171
(block 7 6 10 0x4749493b1cb498ed044ee274f29e3e6bf251257c850e3b4145dea4ac8e91d76cdca9913a1d0536bf14f4eeaa4dd3b92826e4b1d72841ced370a7a0a2f2913b3fc9421aa75888e9a55a7924a4962e2c48bd063ae57ab249482769bc4e9ec52822fd3661ba63a05fc4d8af913b41b8e4b05)
(branch 156
(block 8 10 12 0x4c464bd5131ea8e95323b436688ed0d77870a7318a198d8609bd0e3a45ca1c749f8751a748ca3a097c4d4e973ec8ea8c8e9cd4a143a0c75eae50c338c9e18638d9a44e6f1922efb45892bd430c9da9deac92025cd138b8e93249ba768333c64948c38bbeea20a31d45c8ccbc85ae63d47489b5ec76a64bc8ec5c45d4e8b89cddcb7b11d23b297a94122f1d7289ba949bba452b948e9c626f1d72a848b8ed66a0e3238c4ad86e98285063a4ee4a29dcaf5648ed129af90b98a944164a8b919234cecd0a50a5a0942ad94bd48b8afbd54a45d2b4eb0df763)
(block 8 9 14 0x14d4bc7467c4e332f23a45c56bb6333b15312ea598917495ea45e262b43e562675550166cdc29472508588e4a124895dc4ce29495dc4529862c5eaa12a84197f1d2be2865ec30b15f94324a5fd044968337509412831d64bd44197e50c37cbd86257430cac5e4a0bafb94d05ea2944a5f6f59de4d0a1c646a0c4ed4e5fbd57624b2b2527d897c9592f527612a6f97b8d9b6314153c668fb85d8c8cc7686072c763343988588b18bca498a27199b91345c9ba3ac9282bf2aa3b52a3b66245c56bb63a23b1789c665f6f22623b43949419783ee86a39b84ee9b193ec4648ba9f1d89cdef622f412771d129a195f9d89dc766f1923a26f1d74c1454850a1476aa63a283174a5eabf1ea619195093122f29b78419fc94a564a67667549052571766beec745))))
(block 7 7 10 0x9bab43ed5a3b623311d250a4a76c747da2e5941455aed8c880cdc14e975ec6445c16262834353e3aa523a42e824764a29d9224af97dbd45be160859bc64476df0b8287f4141f7411a62e29e6e14ebd214e319419051058bd3485853cfe85bed630d15b409178291918aa72830b9bc7542b9)))))
(branch 93
(branch 165
(branch 150
(branch 127
(block 8 8 13 0x1192fc28484a3466ef076e50a93e83be1245d32a1239fc8e895848238731fb962e59e76162990cf7ac5caf8efb3cecfe464ef142465635f53d2e23456d947ad3c8aa561eb0b1ea568f5468a793d5772d063e990fd7487e9d51f50c26e683106315099584ccac62873b0c5dca132a1142e93f83d5070d09e0b129d45eb17c18874154f111a0a642f4a174c26e6930872fa764b8388be97a78465062863ee93be1250430bd47a94c5c9411f44694dea50413a35de838ba8ca79510a6a18b827dcd2ef3)
(branch 92
(block 6 7 9 0x11112b055488162ba40a1849cd1aef0ad8e88b42c39b3d6222e8d22ea19258590b3089545ac5420753f8a943a5421d467906149a8468a360af5)
(block 8 9 12 0x4444f8bd2ceb39d8c539bbc08d2687d2a0ef4bacd7af32f64bc97c544eebf1179b3457e8259cb1928506e27315982c2e3e3cc4baaea313214d438920a07e83b1c2c9d8ac9ce92b111a438e52c443a34ba2cc5096e2849746dbe9e0954c8ba0cd1aa10b14aacce7418bbd40e763073595932f7789da55f22cc59843acce34320ab7051af65e8bbbd9a47c68c2d3b1422a36347e0a0599d523712928fc1616524524fa08e751425139d6563177ac342b240b45d225de61de43be477843c95f24742c6a139bbd1afd1de475060ef328eab34baf42cd2e798732cddec58488296e4451ad115f6892f09db46bf1145d2ef322e7cbbd9a0a34bc5c4948fc061610f0b22e4aa3422e7350b96829911f8588d4ec2cd7e738bac417350a564af922e42cb7d048b8859e6831f3991f86c15eb45)))
(branch 132
(block 8 6 11 0xa1b1bf462b94979de6692f22e97bbdfab11464192f4b8749d69a43821a5797a5d66bd12f21b3b7483aae446966c529a14e6528a694b966bd79c74978af8e58b9ce56314e514609ea39d931a7bd63e3e52b13e24df33b1e619a7395cbe4a14d39cbc3a8714a93b21d8af923e0b18fcf62ef522e07392d965eef8682547325c4abe54679b144f87ecad0679bbdfec91ea1f473469fa4ec97bf44693b39a852608b8ed62370767f08ba54ae83095c5d1a4f87f0fd728dd6273b1843be498bd6864644c87358bf44f51d34892be532c50fe3e9fb610e997879315f23147cbf4ca2c49f39c3566bf)
(block 7 8 11 0x1c6deb91fe45e3b051fe23ea7495eac90979e5e612f3cbcdfe3cc42e82ff335621e6ff5e847d52ff282f3172e98284c9313cc2a4bee553bfd922be8bbfce91411673b8f857ce7419890b92bd57f151a27c88b23af96685068b2524a8eb25ea394649a27f256728869de57dcb2b2567fb1a0c418878292b345175fa4c25f19a0872cbd4e8ba8dfefd)))
(branch 171
(branch 150
(branch 143
(block 7 6 12 0x30c186f5a194327c3d4b9688f559e828d1ea71b247a97238ce63a4298b950ee295bd47abe586a1b991c439c656d431ea7f8991c68d39aa60a50c8591a3d532733fc0c2f5858f546b0d42831f21417adde86bf)
(branch 88
(block 7 7 11 0x3352b03a985ea395c62923d652476874f12b50cfe44d1b5f5091c3a8a93e90d3e5c6030a55fa12a617ab0c748750ea7f116237aae402746bd4a27350a0c556be277131fb17a787acec7ec5dfe3f43b6263b5667f488f51a2768777a9fc68a359a1fb134ac335f24a5eb4361a5c5c85cbb62612aed0fa1c4751752af50b97681f4ae8344dea8d0730ae7d7aaa6763d42550d7ab440fab39dbb686bf)
(branch 44
(block 8 6 12 0x94941548a0aa48ba52a14192928317117a0bf52f130bf498e5419170a2d36ee41561afdcc7aac22fc4fc168b633995f0a1b2bb49c885bb68aafc5e272b1f23d4f9948cd0f52a506252f55fa1da257c89a84438a67a8286cb7189afdda4454f0878abd47e8b38a9397a81f4b9b8afddb13a0d0c235da7c871b248d3e88d7f92b226a11987aaa4335c6a32be3d51a1ff4154c14688812362e504f992a85063e47c88314d1af508754bb57e07692ddeb30e319846bd496a34b8ef1de972a43fce98884bbd62ea32ceb284fcaebf25b08b9146f51ea7d2c2ff0d1958b944d42330f551917505521ea8d22ea982875235428308d45dea2845caa5dabf0fa166ef5e8e31eaa346a5f1b3b)
(block 7 7 10 0x2846708edc6861ce564aebe4721aa28f91318e8b988bb541a1afcb88a1959430a0c4ee244e86334c395d7c8e20a57ddb1351476862d05eb3b1417a81fd26b944ddb435f8cd19b1322e3f50b89b0ca183315e2607d9dd050b25acc04ab0e52f5a18953b4f59da8d2f61))))
(block 8 8 11 0x3fc89a1c95c1419f3b7aa4a11358cec4365295d0dda262315eb3b0875c929a48b0a7deb43a0819a59afcc44ca3eff3949d91d13261d0e524eca18cd4aca453c34f23fdcaf564874a14768bfa1ca43442163b0b748a90b9468bf549650b76cac3a6571f82c542647f24aa71dec123a4952b7ab95061eb290eac1256e54b889cac7f8e350872a1d4e1430b42a0c6690b618396575f53a5e0a1417aca427b1722f4589cad7efd))
(branch 177
(branch 95
(block 7 7 11 0x2b4af0d41842d5ab9499412845892d568548ddca837f8ff10946884a8526371fa68a12e90fe1faa115f45cff5184bb4e72b01cd520cf1958ae5da1cc8eb1494a4b5f7a8b131420c54962735cbb4316ce2bf15283172c9170574192e8d0e6a958bd65a18a4b62ef512a506a2434a12ce32ed84cec4f82330d5889f43c2412a473f8371622341ae5da24c2b4d6830a94188c4a92deb43)
(branch 75
(block 8 7 14 0x105256f50f39784cd0cff0c3a1b8ebe28630e575f82828dff3b1da3cdfe50d872f8cc549da56256e51ca45deb431ea71a347abbc308b33e986c5a093d115394b2e3020cfe957aca6be56c48d9c38e861da86bbe773114db383ed354386cbe330915f2ccc79fe212efafa0e564740b185b0dea3d471c247ab0f1e0f561c74424efb8d945898630e16334f579ce56e212ef212f318630c38ac61a5263af52bdbc2556b475eb4f0426cb7188941414426e31171a535fa195b0370ccb256cb71225995e13671c620cb0b8f1eff096668ed22af3147093493d4ae823fc68bd4799eb6d58d7e762b6ed216ef04f71eef9dacc74b0c8e8cd7686b2c2176b64b8bbce5f2d)
(branch 65
(block 8 8 12 0x1199cc2c3b6323d60a465623bc84a2af516f1155cd85db19989150cd5990b052123f9094aa0af594850bb42a4a176ae485a2af50255731976886a85eab121a292a17687d77c265b431fe1db2d1295063222a7ed044662e2c494bf6132d71bfc4942f4ff1d84a325045156611b7950c265aefb3884c644a6337125a21476c26328d2324692942a121fef51097e8e38ac66e3410779eb251de4ac25923b44b5fe371720ff2c88d1a48ebd2127694466678cac6bf3b0f5778ed0957fc246e2648ba340e761769643d4ea0ea5f4aac4fe0fd2e8426bf2913253bfcfef509edde122ab09109bb9fdfeef648fd1177faa406e8d3fa843a4e59c8a98aa160b2b)
(block 8 8 11 0x46461c148a94f8ccc4768f5a7ca4395724547a91176b3e0a22a6711d76b3c4263aefb383d65367a7cb4a29411deed969430f55883fa85732d949093b43cd722e5a3051414cb262b3b19242e0a9283fce76512a212ff399fc84a1a0ef39cb5fec918639c16ef2b01b87f8dce3358849cced33c651a4b429dc61a2849cc6f195085262a285ff059593916671cb4928e317b258c90526242532c98a8c9141719119ea337196cec153018a879ae63230c8abd652444172cd828b98cdc468d265b431862c44ac259245c394e7090ef39a2f2d7fcac8f5f))))
(branch 161
(block 8 8 13 0x464474f594d447a8ed8cc248c9ea1da82ae5cb39172227190c358b445962621713508a18489558ae5da20a8eb0c4163e87162b0929afc4c8fabe17ec33920a9cd240fe5be0d622c427a85870d7a84a6131377cb44a6321eb291cb2fa887aca52f25f19848e59c8cd1661c6b123b67c1d3c508efb282bca69f1309544dea2e6a18483f52af90714a90d68bd562c396a5c8e898c4dda21cb2c4ea223e9925f1326225652872528cd161223af5106870930873dd25db13050ae428526167830dc4dda255f365212216f543c365abf)
(block 7 8 11 0x1ea1dab98cce6164e494c643b6521ea575891dbb8729eb7b2ef9b8bcb6262728cc2c9c9298c8ed149186f59495c315ea4241a5eab1acc5e5b134bd3c0898b8b3a4c662623af31d2c31fa30e72425398c872ded490e58b8e5a490b2ce8a5d0b161ce65b134b81935f7286727a2e6925d76c4d7f2f)))))
(branch 81
(branch 165
(branch 150
(branch 139
(branch 121
(block 6 8 8 0xc9316e2ff18a1bcc57a89bdcd9b6f29e399fe23a7ad3c9796f7ad847a98abba9effb99fc7a8a55e9390474f109a7d6d8a93)
(branch 177
(block 6 7 9 0x7f8ff74a4c74966cf0477a87c172e7258be162f5678ef20b4f0a174c746f6f276a78cd1921666f62bd6de3d616970ff2e4c242ccd7d87fced062e47fadee90beb46a23fe92f58e8a0a9241bd5927f)
(branch 185
(block 7 6 12 0x414a118a2b6fd17ac582c7458858d441fdfe55e3e84dc59253c5cd04569fb490c57f973518ebd49cbbc2e43258aff1b90e1d2ff3d59e11d629bc3e93c38a3a7f8dd26e50a142433e6e5cc75d21fc308c959bf43f8b911a878fb15ea4e5de4b1724ec67bfdd204f6f162cf11a1fd662826156b25ea0bd46b3dde83)
(block 8 7 12 0x738c97adbc67cec47ece6347a8f53fd06df4f23a64874d247ac963e3f4588ff729c439572f57d8a7cec64b3c73c7d6639c8e9c473b2405c9d54a4f73a1eb633c43c2c1fe9f5bcd864d3cc38e9abc7c4b864c2eaeb323e23ae939e9f5b2585470ecf19f570ff10ef5b88ff145608f564a3464aa6831f41e4c738f558897528379410ba52ac4a6f564905284ff17215c9d9fd9ae79c8e7504162c929bd45c562ff7296f4ecabd3c3fc1cf41a7dbcae1d3498f94c73a6f5b8e833e6e28572e93bc504c25c88ea84a625c85a1ac959bd4961eb6f14f7a8b93fcde5733c3fdd257ca499f0b7a8ff77d5c8e8c97a95757dff1f1fe32409d934f3f91d0589fea2f567ced0783))))
(branch 143
(block 7 6 10 0x5c47cd34586da3e5ea53c7adc57341105a08e7688b68f5b8d04415ced15cc743450d7c87adc45269ee582d7c3459e4e43d707254d94139cfb1f3311a25c846acf4162bd50f0b1927c8c923ae521af9bd89b394fb21af9a4cbc8e8c519218a5cdc4256cf73ab9be8204f52b9c3163ae98485ed345ecbdf6ff)
(block 8 8 13 0x505eb0b1f659c7da4e82ff46458df660e9e39c7cb46be3fc849a2f93bc24c7fafb9ece12ae71f2cd17a334b9b7bec586b709b8c4442dfe0e7082e1dcf77b792da239e125bcbbb3e9f1d0c1983b2c362217718955d9e7db7d263a1eb0b0f3a6c647389766c443790b0e6e7d1850ee2594a18deef87678abdbe9f1d6887fd345450b19a305ff65868cd0a2b90ea5e972ffb8c45f633477d641430b77d364b372a2334bd565114e69e434798fbc1a2aff1e69290d424f3cbd7cfe4548cc2479bec6881a36d4691c775f1fe9c9eab3d3d264044dde6d1142475eb671378e93792be59f3b192233559d8c95e85c9fc326129313958d273b1ce212efb1af7463ed0b33c6787f0d1ac97b0dade4c67884d86b6f31a23f839beede3ec436b34faddcef61778585cd3d09adc9419f7da8ab68495b1437768c76932f)))
(branch 132
(block 8 7 12 0x39d0d0c3d1632cf167a98315f35309b64d344d9195e8428bac962d05ca18b61dfea9db43fe2e1f6a7678e8c514ef51ea2f6befb11d2aa8ec36a2e71678ec66771f0c9a987cb147cbf43cebefb080abea77eb9c8e8cfb3c6677250325ff418a94d27a79c648caae1279307f73d8c62972f3afc5676464275625e9e43e6a617b157fb24394c52e8e54e87fb957a5118a276fb39eaa17b5f1cf53729f473c063f310bd29acf8085eb142dabda0c05ca29a5ed84a4bfde6167490e58cbcdf629c3f54a2b3250ff155ec04599fee52a214380b04b98b90d10dad8acdb63e9d23eb35ec75ce40462a03610a7c7deb17058a765ec96b298853bd4bd1253a8734aace9b0d0a518a734991d1ca3d551c3c96b23f492af425566f580d4d932f)
(branch 138
(block 8 7 13 0x29c5ea0c68c142fbec738fb19f1737887216e7688335ce4b1f65f538a0cc4283398ec14fb1bdbcb782e6bf317d812d4e68af5ce7f192179505eac923ae79792f0c97a87ab26f63258a7f24b579d88d11d5eb9cac8a7a0a4ac90b8c35923fd7afb989251e74126f05324afbec293178e8f50f58b8e65e44473b44438e74110b3abee636f0c9928fb07ab26bf3b98853bd45eb9e5e7f1622b479d047a923176488d62897a6eff5ea5ec67917a3bcf3b78315d31d82879a0c2c59ab914ebd7d83c95f136344ff6328af5ce8b11d828aca731d8b88ba949dc15f63fd417794117b2f07f7ecec4062e5049bc2d231d09dd24fb56bfdcec1171505925046485cc5df7394bdfe1733918a9cd063a2e31119288c9414eff64a334109ed7d43a0bee62e5)
(branch 126
(block 8 7 13 0xa2b34244b1326b27ac34669533bdfe3fce59794d504a0cbe631919e33c26e758b99ec97a88ba0b3722e82a2d9a0cf4e98b3b20acd1920e58bb2562f52e867ac473af40febd7390164a94589011cf5945b347d951202a8d4d92f597c943fc7296d5253b6f9c8a7bfc39d4e3fe2e688d118b453fcbb39a18c953e7622e2f64ac924a24abda49458bb9e5e2772f293051264159f8710b2c60e560db61783216344609f43070701488bb65163166d114a3ab07136fa4d3c13ef633ea7252d233ec6159c1d3e16534678c55ce9f59ad95915960d3c3443f63b7c5e6f1d)
(block 7 7 11 0x20b1917aa70c98cbec529055e9ff1723239e5e2df1d17ba8cbc978b98ec7d4e4bc464f9b7c7df64650521aff038dbd0539d731d8be548c8ff21a88d7c7a9f74d8fde48c8809178cd14f58f90529cb6862aa572b3840ae54f1f1fe5b5195cc5e3b410bd085b9d7b415c8c97a850ae464bd63b25)))))
(branch 150
(branch 161
(block 8 8 13 0xf507cb3482bd5a2326130d177b89062e305293392130dafc7c4b84a95f33d0539a492986c549d9da404c1849511521415495dceb91ce84c069e5956d1ce5f5362e476b4563671ea39d36395623b49bcc4f5c18f582dc468852bd4ed346e3499cc749d8971054fd26821ea3d507718f94f29e0b166c25075505cc369ead0b150847deb71619db39949010c13ed047685c5eac33b6725b69e9b0f55c9071f23f098ee243d68212e7d1ea3d4e361058a0dead117a66c261a1930912f671a23b6523fc64a7e83498a882ae43460ae71163e5a2591730915a3e4f5508c34bac63a11dbbdc43d612831a21ff05a4854c16e35f8f9748487f9d466a1dce1d4b6ced2e0faff1f2d1868c511d338b2d104d90f6598bb45499a186ff4be44668145ceb97698705b88830a9336e27288eb0472ce47fb36cae71012ba5ecf11)
(block 7 7 14 0xe90ef30cac987259bc2c192496730da7858b2438e2238ce768a4b6719f711627a88d748e373c5c8b88ed3da27c94f738833fcfe2034f1158bbfdc62547ccdd9f7b548cd22ced0add15a228b55b8c7466a7268c341fe6f608a519ef5588e711d7a9fe973f9611ea83106ff33d5317a88931d33708d0ff809fdea97628e30e364c94b6a6e38e23711ea418939b97227ab9848f992c36bf3b))
(block 8 8 14 0xa75043d5932520a539db43041ae63a0715cb9c216e75cc76871721629e871f0afd4e3e252ff23af924a56652f59d87aca51d0f98e8f594e04869ea4f54172a3a434f594a5c8ea523d6becda187299a3b4aac344363b810206eb0d5ea5c64842ac6aacd94d0c948a78e91d19a7138cffa183259b75496bf3b73c244b825e874121b097f8a0c5c50e629bb15ca1874312529ebf3b0cf0a994a9e7630e869bd8c28329a1931256764349294e7f28295b19e48b9411259bc2cde53b942bf3b50e53097a9410c59ba76e90315a31d7494376ca4396a71f8286084b538a0c761737109718d1084a0e6292b8c45a12a7afcedcf15)))
(branch 89
(block 8 8 14 0x2768bd5c4451796d3c4762e3347ea7b1da7cdc8b91718a7990972c75223d4fb10d97c24ca8a097b2d77c5c960f99bc749b88312c588f5648ae5b17a788cd04a7a131d0f98ecdc406123ec86c247e0e7a9c24fb5ecbd376f07d1d89510219a3f348bd48b44c60ca9533413b2bbbe1203295e5b3b669a418a3144ee5a9584a444b676cd2b8ec6e0fc45cea4a8953440ca8368bd47eb10c5849f20fc27430ac4ea3b0d11fa0deab7398349f44297a212c97a8fc5e92b7d877af43e8eac91621f4ea5e8ac5e9624bc314c32d3a8ee12574d9fc8481f58ae52de3343259aef132c597c249604cb952266bf43948b92e5f09a791d1f7510ae830de3d65f15274474f5a78629bc778ef37d8c434d2315226310d7e8c9778c96292e5f099da9c7a83966efd1398ebd69e4dc2f4964b50237d049bbed370b)
(block 8 9 13 0xff0e57da6c425d21fdea4742a4fef59d86942dfe8322e22f63849090f6a90754e92a22e45da3637aac4fe731091ce18aa51e6992689ebd4b7b44be7f31823b1774896c5d1d7ad8c54d63afcac4745be5a4b5d317b195f95d248b85bda32d79d6c23ae9316c70b39845c8bdbe3a45e1245c22f2d68dbc23ab12e8e6bf7a896c2ddf630e5475f203e92e5ad17ad3c14f0a568db65af53fced06b712f12b1f91597bfcafa5ebd3d9154248a81761272c654abd17a25e4bdce2f47f093f8204c952b94be1ca57e12c514d8488eb9d3a39ebe3966ebd7fd0cc63d47a869528f54555ac908b1f88532445517372b8325df093e809b9a47eff31a2c77ced4a66af506a7))))))))))))))

def redC : Nat := 0x2000000000000002000000800003000000000000000000000000000
def blueC : Nat := 0x8000000000000000000000000000000000000000

lemma redBitsC : ∀ x : Fin 218, Bit redC x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131, 157] : List Nat) := by
  unfold Bit
  decide +kernel

lemma blueBitsC : ∀ x : Fin 218, Bit blueC x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([159] : List Nat) := by
  unfold Bit
  decide +kernel

set_option maxHeartbeats 80000000 in
lemma closedC : ClosedState 218 (redC, blueC) :=
(branch 111
(branch 184
(branch 94
(branch 81
(block 8 7 13 0x1192544aacc9691ac525ab909540873c54fd4788a9ee15d1e97282fb62876b9d7247c15dfa7912a9759a4475875ca4ff5a8b31fe3fd0ea773aec738c77e87f8ffb2bec7eb9e2a49c3f6969ca2c3b64e3fdfa3fe2b630e722ab17fcb632ad21224f1517d2a3f498c555a0e1479bc4789ea5b19263157f9a44451e8d62b2453a6e31c7bcde463dc3dcd12323de6ead2f94e574b81bd02d15a8811223354f290eb53cdc1d4429e51eb90e9408910652d4d23ad02a79488aa9e6e2322a54a8f5ce25cf1d)
(branch 89
(block 8 7 12 0x42428b095d8bb2056a95074ad54a488d51da66ad48891b759dabf4a9fc454e93f6be37832a94ce245f63a48eb8429dd67d0ca8e915474aea55a8ad1da44cef2782bbbcfe7d08d95dde915fa4c3f4fe24cde21e792442b93714f5f33d8df63a43f9c2ed5f853d2c8aa3e6773a3c409532e91d03b2cca4de4b47791e3b2b8910ef4dcd66f25a4ac8ebbdaa0ad96bbe52454ef9b95f0619c3866e2b58a570de0ba91182ad2b9f5260fb15424428d1466131d0476c7159b83850339af99d4e97)
(branch 93
(block 7 6 9 0x14b1b10e6309543d7c14a53628ad4387f15f8498d4ee72362131b4a8e706562a1c45b1cbe3b40f28121a1c458c6a553c8c1d2c552891ab43f90f47bbd1a15f47bbd931304652b6529abe16ae90c752b161e93)
(branch 73
(block 6 7 10 0x52b14344ad8eb3c8e88db8458c8acc5c30f0e177a4562244475c2385225523a70a2d5abf16a4652e2d484884c650a9716a70afc4b99e3a3843ea5c22e2afb2363848745afd5a15f70a3592a7)
(branch 69
(block 7 6 10 0x2352a235723ec4b9f6c55289190d5ac7157898a92995f48c43d5253adafc4dcae4b97e14d13738570fd9192f3933873ce41cf1b25d7c43c0c738570e24b8990331e463307d4b88e9fa8d91875a343ca1dce4308dcf48dbb6321ce9cba63a28b1d14b297e8a517e55447d7c97138a98d5aa7)
(block 8 7 13 0x10315a748ad15afb8189bc0d7e8f098c4d5a26f035fa5c424abc75d653e3624f3719a43129958426568ed14868111a43876b3464a1c871b918ab90c315922bee78d92e2653c3ed9e18a8d19caf7f1ce4390c586469b8ce3381a9c5285f115489ad5a0a915ab1379ad1f478a91c28f2129715215a671d2a9478475c2b122aad4b95c738d14b867549fc516871f5f9232329715791894a8a2c4ba9bc8c9199ec72b1371fa9712ebf2b88923684a34970e94691b9c915355125973c745f8f23848719c21dcf1b5488a88abed4a794bab4889191fe39e52c57e8fd10e205cf038ab254e63))))))
(branch 104
(branch 142
(block 8 7 12 0xad52c0493a9eef3d4809de545eb7d0499bdea3d4b9a591555422d526f5f8bf29eb333c59c7e1f531f2545fa3f46295739cb52e3e4779f3555a853bac748a74682aa9d02c55f856c045291a2ccb51d2c540a9dcf4514e2fc294c5bcd5ccf0bfc3aae52eab83968cf1f3270a780d1424ddea18a57ccb6ca5543a5675714a51502a722244712930eba0c9e2b371522fd378a89197f8f1ea1cf830adcfdceab7f123468731fcf55ad3ea31b0c19b854b14b55f8b516aa3738a7126f50c1528cd424668ad38a8d622d41fd6ab10a758982a5c695ce7038acc7f5a856acd622d47cab4464fab3196a3499bd2f29)
(block 8 7 13 0x101046ae4b57bc447c84ac45722943888d65be562142a50811fd4b835986b127b0d6c2b52e51846cdc4a8e71b4f83e9649ba369f52be56a2530919b1162cb45f9295a9d224c28c8756ca5f6282b51cead1317589699b293feaaa6ac63227c968fb39d5a4dd1f52d04aa8b56692da08a714e56a65cf29084acdf61f442ad53f1162c54b687b9538dcc462c542556249df62364709a69291154fad459662162a1212596729794c8c4c6468abed9a23c9ba5d01129508a110eb57c9130fe951672f84a8e2733eafc2367f4aad562544a8a47412460e647d7e36f946aec2d63655c5a9ac7dd6e469f96bd4a9889acb2d0aaa5c8d8488d50c46cb6cb23a296525dfefd))
(branch 124
(branch 122
(block 8 6 11 0xc715f2c576bf09498efb9c8bb3ee131f2522c58e32c4a65b375a831d5b5118f4b13749c9c1c55a4051a24e93097949439b95d632d5fc7496839d7d7629c59858a526f49b2c3bebe16693a5aed6a13739a4c2b52223b7f4997f43d544b6be24e6e8f14d98a3a0b139d7e5abb0938e94396ca57f1b1279b877b2ca292dc1aec4c56a2ab1d5fd96362cc58a9c2c54eb50ca77b2c5385f29d42bb1325d891122870de8b56afe5323)
(block 8 6 13 0x77c8c6aa354b2d23631c11aa76387117f5194c0c588e7528468debf11ae748c6e3a334528cd67d7c2367166c8c16a9b60c765aad17e2945fb544894a43d96fd5095f0afa955b290cb4dd4a165374ac3e5a33622334a525249e6ead8ecf417e99588b32c59a3f48fd2d1b2cb2d569751db1f137969c2162b312d38a06ad66d94ea0e2b325b3d10f9ebf49c939a992d9b8a18dbb52a43c2b5ef2d04cbbc3be36bb508bb73bb49c95b1d10f9e95707932eaf0f94bf54a46c4e636ef2729b1ee2b6521f452a26371d15a3beca7f979137659bcb56a04facd5f96cf44f9764f5092c72949c3c2bf4b96a5225b5f3becb1b2db1f6acc439d2d3a8c139d4a3243f87794a7987acd9a0a8a967b0f47c8fc6dab01))
(branch 84
(branch 150
(block 8 7 10 0x2ec8eb142e566d51720eac54f8b36abec0c947a8d8a16aa35cbdc1754a1469f0b34bc759a12f1d23af72264fb9d8b0106aa867a19ab50b3668fb838c9571aa354e5111ab190bb4690f30e5aaec9f3d5cbb43a98a514c7252ff3e846aec7fb150e58cad93e4a63a89d9c196978e8cb89d5d36166bb0971f67b3128b010b3145ce23d0164849d2c4095b30a2c30875288aea34bb154afd2460812e6474d4f8c7136cb1969f0951165f5faed622849744cf727daa25298dd41aa2d4e355948d5a8ac63af5)
(branch 141
(block 7 7 10 0x11aaa94aa2c04d51765a8e7141599bd422b458acccf1754696abb1aa2ed6b4d1d62c4fa14295488b366d5632ed17e3545dad409195d773d58afe621d4b117e66c8e52f5172295d222c3d54ebb176a8d56461d2bb7388f1768b2a21fc8f22cfa2ab51408aad451af55f81c29356972ed0a714a9ba4d96263231274b5dbd56b1d)
(branch 123
(block 5 5 7 0x1010a37dbd44a5ea192a77ec8c48c91d2e7b1117224cc51276b09b5c9317aa949bca56b1d)
(branch 69
(block 7 6 9 0x354898d581cf47e9631fe6ad2e7b312229b9190ed46c4573232da2e4fda5937a2870d147aa8b3928217eeba2c06f22fc538a74d8bf17f01a2c0c216d23a6c70f9e887c4c43eae8f1ce2fdd745053b152ed51ea294b9d0d1ab9a8c74668c5335aa247031f7397a8a12e439cea2050abf76828a32b1142bb040b2d19378409326f3288150b15fb29)
(branch 168
(block 8 7 11 0x8ea6eb523a80b9c3154e18a6918a5f49891a9c3d58e97359290c573c7537031da2e63a3a4aabb6323d476c654244593270b95a9ea1736d314f58ece48c9ea464f58e888ba4252bf3f99eed232232ed9ea3b63878ed0a776c64c923214eed9e8b98ed8c3d5663b64610eb95faee4e0febf23a62a9caf89f53a6c4b8fbbf929af84653ea79b9ac9490f8ea4e06670e7aa856bedea43e022d4cd27a2d5d2ed0b92d67ad5888172bb5a9271cf29aabb46281bdda8d5c9fe40c428b538bb5ab3d8c8659f487a3c48d4e7ab1c3894e11aad769eab51534d89b63880b851ebf15a80b9e3a55)
(block 7 8 11 0x59e328088cc9d39add347496d5e55a9ca021029339e531d12626f194d86296b1130f81878f510a34e064f3d22211a73c045a8b3a36033d8e8b91f7113d653450fb9491d14e26d732981858c64f5253452a71d9c8b3c74b3ca439e52fd2c2119b3c76f2ad96d1f76794ce42cd3625c8f1fcc61fb2929b1d49c3c4995ba69411aa2c4d564bf4f54747eaf2ad8ff3569b199ec9ec667))))))
(branch 74
(branch 138
(block 8 7 14 0x27c8ccb457e631b12d25acf2636dab8a0d5eb7372574521e5f8fb7fa363a55555c9eb047acb4aac6e6e3849ba73311378787fd547f909a6c670f2d1012b331709552735f8cc6ee60c537bfc57e631b28a517124b4c8cc6af37b1a4c2ee122ee5a47e8a28284bec9e95f1cf57aacb4aa8e7abcc5fe24e316af2d28a31498a6d5b15b41abd8e6ea31f63ecacb9e56534e128273d9e3e554a084059e734fd34ab926c10b123373a692720383abcb4a2896c04bdcc41d79198db6af639b866bb41e53ee110170afe36b31fa25b5525b572ab1b7692d14ec97f9191923b57f6508b9b8a78da25cf1303f840b14a60cf40c3c86b3139ad9ce560fb18ae7a2dfe3e39c10d4f85192326fa07da3ccea7c2d8c7dce44dadac6d5e62282f521257ef61666756f2614e671fc3f9cc7587f5289f3e876b2ce693c3d564f53)
(branch 126
(block 7 6 11 0x2034113ea122631e46a511950b547f8add047163ab47392b49ea6246c514b2d1c33da292b4044da5c87a32cd6aacc2051a14a8125aff50845a359e21e9325c969234588d0be6f10937a3c9692d56a5ce61d30f49d6c1d30f398a714e2f90c9c9ce463fc7fc648bbd65b5163ac45154a768b36a891a94a2bbc9192363ab51a2941ac359ce469f18e48deab13b4918408533fcb54a4b5519cd0542bb)
(branch 122
(block 7 7 9 0x17f1b123469230bf8f92791d3683092a65a93946e3e29e57e86287699bc6eca0b591c6e7b3109cc9d42286262272b11b509135faedda2da95acc6a8abd6e82ef8b93d1462ecb1769619e943282506c339adae432c6e472d)
(block 8 8 14 0x11a7d9ef11080cde220a170993012464aea7119eb342fe367b8598b97fd361211b1f1ee2ec4face1f3d88b545c88cacc3adce9887faed5b8cae5aa0efa0d6c7d9197fd958a2e452899a09137fb160228c7587343ad411e734696625c23d722e5768d628b3cf46695726d72466a22e45dbfe7bad5aa7c2ec934f8eb13f3d59b56232d2ca43c294f2bb176b17481aa065a47cb18e74891b1aa29c6abf5dd96620e72b08d5c88124d6a570b35cb562210eb529e33e6e8f0b54095a20450ae49c91b56b84428d0bf21e56d7dc22d487a728f88f5dae5022e45da1c8797e8f2b909142b90bf8782aa255ae146d045f843ae576e71762346f5c98e24c1cc5a9952667126234cea72fc39926c70c62349333aeebe43cad926c71262fcae8baed1eb117e24d662e55a50d2d25b735db5632ed))))
(branch 64
(branch 122
(block 8 6 12 0xcf53ac43151622d3eb90b194996244b362859ac65a97055246759489f33c136c795a02117234fae4638599cea248d3eb196a844a63e4a44ae53450b0acdfb392b72d91862d04123635898e272a762ca62afb13e8e9151731da088ed46aa14659cb4958f729e3acb528a0bb41747134d7c538b34bcac2ccb29398b1d94ad411f412ab15a684569b1f4b60225ab92aa9692da8ac42e65a2c6c51aaa6cb68244c89cb46ad56a37917250d5158a3e3abf)
(branch 98
(block 8 7 15 0x23e8d33623450b36a87dd445a9235cd6d3e192e708d4fc46032d23e27c70a4e4e5547396b452221cf459ca36da17ea7127a08a56a8e12e90129d1a2a6a7ba9e48b10195d8e9a1f6b3668b32522ccdeb520256c46aecb2a596c54b68a7aa8a74e49cdb5d626ef78884dd195989ba325753bacf7708851cea51765287bd1473c554e27cde8d80848972608b1d14fae714ebf28226ea78aa35d31d202528ff6484591327ca6a55091307f19cca24d2e13729264f29108f1fcca1fcf2a55989b0aa9106935522295f656cfb06a48d4a8b739941a8b2464aa36894bed4a4a494b9d32790791ee4b1458e965221e49198d4a970a62188b2465352a854efd)
(branch 116
(block 6 6 9 0x1ce7d1828d172172e75dc744a4f22a68d5883ea358e294a700bf2394a2d4aa15dbf45057229cb914a4551d4db051a0fd53894a1d72bb7385dca54214558a6c29c77d1563090a714275a2ae57eed)
(block 8 7 13 0xbfdd452d0466b9c1d626fd28a15b4fad4d596849e9a2ec9b96b5612176650ca4dafc2965a1968a8d12d6ac445a9cf297685296a29451996b59c8b516a3233973d1652ed1da514598b32353f2d6ac46dab911563884ac4a1428bf0eabb0534fabf8a8a11950ab12e5da176a70bf3ea84458c95396629c4b936bf1d85d99432d0432439afcfb4d09b5f94228424ca776afcfb512aac426e3a47496d6d1653459bb44687d73a7d76b96a83869b1516617e7d15b4fae6232d04a52ebf75c7429c8eafdd62fdc229c2ed0ea35cbb56b1917639e3a142a533c2cca1a2aedfa0a57388ea1259b9d4ebb1428e9debf2da4669a0fe47d4554612e78eae5aa28487ae59b01))))
(branch 54
(branch 126
(block 8 6 11 0xe725c1272724f4b0d30948b244b8917d9ce122570c6c791a94192a562846b1c31916e7538ad8cc2958e8b1cea5a522336514a31683296395542bb1aa18e793e853a9542066214dea108d8c88cd548cd9542c76588d0557faec1f542c774ac48ea2623c89a2c5289cb34a558d6c50a82324b18cd958e4e44b97698cf464c549c92d25ab18cd95fe53c7392791d6c4c89b2156271063d04294f2b17d84c994629e5ce1573c91663192934ba9e52ad13e528c533ea621f015044bcc44662a5351d80e0c4b5cf656a819e1e58dd462c244ddb45d8e716252922790aea1b1a9e52b3)
(branch 122
(block 8 6 12 0xbb0a54f91d53ae414ac594831d361aa6162ab65a97262949314a71a1771b14a50e832991848e9a9f11a1fc6382e955728d5d814c479bd728d62d065aa122a4f65212993d8ccb598296472d4a57224e9938494a2a9712938a855afb09b5c89689147e52d5568e10aea11aa5d87318ad545ab52609184a3a62a9c05d5dd065aa146848e5a8d11ead2524a6ca23ead23b5532bf262454ffa094113331aa846cb4ff0a19ca631b5d86711d4db2c5392d5c91abb5286914a2b4d35318a4acbb3f8ad2ed0f41136137371ee6149c7652b5)
(branch 118
(block 8 7 12 0x9cc540ff533991126315b1cac50887c4d115ccb4508595285fa65ce454b96aca4968e927ab988a2a8d1ce193afad31baa829576b99685cb9c2e57f2b8485a92d5fcc42fd62236e752ba4468e74d84db9c8d52ae63b430b91728eca67a2e4871095fa4c2e51a5a91d5fa9dd32705fc545a87d58c76624767ae10d511aa75c893234439c44996696a5c3984f19c659bd2643a6d6a16a38682931765ca354211bc3d2c89d6c53824696938d90a43c53c6d6a12e4d92dab79063c548548893878935dd7d6319)
(branch 138
(block 8 7 12 0x31494880b557e17f01080b557e9baf85dab45fd6c2c4589d55b558c8ff23447c4dcdcff56a72a50b1db66247e822965ad562b9c4642c632d50895a84bac632cd5991b1cd7e2fc8d9aa24dff195688d2b452aec6a89352acc4e54a234e76aa9d8aeb2c62b32d2a76356894ab424ce224d4f31af93d939394a42cc59d8e4f4113e27cd512631a354e5ac458a0b149bfc1623aab6ab298cbec7d84da35625d8e7053ac57f2714d58c655a46c4d89b98afd6a26e94a945a8a746c458ae9)
(block 7 6 10 0x93941988b10f227cfab98cc244685ae96b5889550c956a960204fbfe4ee113e7d85cba4468934fc0cf7a5c458b3d0655889b5c84fae413eb96a875a3582a56287ba3418b370b33cae53eb504fae51ad5888b915a52bfd1180cb45c850d72a504fae68229460d5612d58086a8b5608894059ab32fc8c88cafc49ad5c2ad75865a5c2e5c2b57b8488eb5513626cb93051a1395ca374373a95d31d)))))
(branch 106
(branch 185
(block 7 7 11 0x23aadd548cd3423b014669a0f549cdd55c1c6c4c6a619b19a6c5446d15a0895e1d5ba6d8c23c4f9fd6628217e57c1c7443a031949d2c11b014466e1cf1d08b2360337bc8b3213438fd148c9117b8b929a235da93222f7bc89bc6555031d0d72aae1c24e6f4bc1839d8eb72d)
(branch 68
(block 6 6 10 0x4f4a53d457cafc9e7b15059a85ea55c58dda1dabf53d7e2b3111d4c55a3354213d98d062b190e7528a553c243ec3cb05664f54f1114229576136a15f8b32858301)
(branch 42
(block 8 7 13 0x12d22b5323f4b0fd948645ce650fec98ad5c244195faa13f8629fcf211e730fe1fa569e45a9f25829479af9ccc614aed073a9d76fd122ad4385697e8722a5ac5d1b4107eb145091af5a08234f2ad09f23cf226c9327d173eac4a18c8c94b48cc7e624748acdd0f21f6305994cf22ccfe0feb33a8f731d2e034d08d88848d04a162823573091f7297a8b90a746afca180d1453860a3c87295ce5a8809fc405194f92c53982875081ce32630e69315a60a1d7e0ad2fd0e1eabf8bd043d57e28b2b5cc0427c9b5cc451b3d)
(block 8 7 15 0x9b11e245361ee6353a342888b011cfa8b19a798cab51e2b47d97f294888a8bf7aca453c6536b1059a14c610aa74d8a73ed16a515a5397e4651d11b9eaaf29a79ee07d58c656a930e75c887bbc5a9927da9d26214b510f809e5669f15a13e79049a6cf2a51a85a9c4284931729f0fd8088b24d8aa5a09e4ba23c16196bbd01398fd404fea116196850a4c4052643a96827932823e32b11ea8cab47aa32a13a87abb4509725ab34628439948eb16822d452a867a5d42850c64464a52e5db4105f9733d73c041f7455385393f4514e4fcf57311468847e92d948b13a90e2c6e716ab34f810e269b25227e4e1274fbec43afec673ad8b32a6738b3a5a6e3e18c27d0ab3538598b3629e429e52c91dab51222b4e65aafd263b))))
(branch 142
(branch 70
(block 7 6 10 0x39cbf115a0ab48c8a374ac480853926ad6790124680de4768f5a8a035565853ad415d4e3842bd4526ad5fc6c678e912ef512e49ab57e8f17e0499974d5fbd4489eae9588539e43ca24769ea610f5464fa1e54ab1139455d21bdda9156b1c4d8c626c73d0e0622c73916a71ce67a6c420cf29a268b17e294459cec55398ee622c3ca7c89a6cdeb9)
(block 8 7 13 0x2d44b83bc25ec69132acc5fa9d8a0e6752524a58b191c246ce1488ed244e19e839a464ebf568850cb196734dbb42633744885948c2f5033a14429e41e6c61823cd0706739b837afe36e15aa4c6686698ab30c577ab432d5ac74b8cd172c515a2e4fe75738c51192e5c2795aa7c2ccb96688a8fd63ab43287b9d51556b352e1fc2aa4c1bd361cc1ccab3d49bb40c65747a3e22a9722d4e1167d02abbe8a9149ab57e1e43d57e608c14d9f56ab1073598b349817d9e9b1368b13e933a87eab43eb1428e5af7065a8d5a9307e31a9d2e28c6089b5cc7c22d8aa77384994d98bbc4984fa4ce65ca6d6aa5))
(branch 88
(block 8 8 13 0x12d7692d065a4e36ed5ac645093d4692907fcb6a3553a8792529ea84949233991398ab446ba54afd26e25e5676889a844b8b95d8c70552fab4de8da0865c6c77a5b7905fc6ddf3d47e6227a7d1faa51ee25dfb2b16a1f57ebb24e9692d31d2e23c37a2d7e1de7550ab652f510f70876b85823ec39b9dfa2443f522731fa17e912364e3ed2794d54aa8e7ab84989328d4efb3b6be54c5db9dfb31568aab8438897568ad0bf56a4e4e7eca4569fa08b39ab522122bf17e569bd1b417a8ed17e3f5cf3115a7eca5d23b49891329d22ad26e2cf63a0d6cbd95b29eea236ed1c28d47856bfc668399f55b293ad543851b0b99f6d33747d363315)
(branch 115
(block 7 7 9 0x59ab62ac50e63fd76fd1424548a9c4a156ca414b019683feaaad12d7fb15fa404bf1fac5051a968257cb1c6662ad8ab245f8a7818e615abf46c4dae47e1171317643056a3d7e6697221468bb26c5dbf54aed)
(branch 160
(branch 70
(block 7 6 12 0x10901767f50cb572f53f496a2a18ead7e9152470912e28d760c26f56cb5eb171ea7e8bf2d62ae126e4798e11917e554299c2d4ad709ac660918cab4b9318bf40c2b5221e54a9311956856972795298cae2ecbf0c6b94385cad42462aad1ea42a84ba0bf359432192c2b4d63c8cc4798e0794999d4a1e572511ea5c98c2e4c715abf709bc42ed)
(block 8 8 12 0xb5232c518b3d3f47a9faad11956a7c5d80dea139a455a14428d7d0a07f42870a84e6b50e13790a1c2cb214e62ed22ad2b8a112e4557ead43bb41c2a162828dd7155a8bebf460c555ac91822b456bf5921eb155a88aab464bf4d20a142856b2d235f17625cb528526ff0fd508b31929342a7c4492e1fa42dcc80a25425718a1765a19265c555a1924bab5fa693989717263a9c538ce931159684994ec514ec77e86715a970ce31a9ddb5f15a20293968a77ebfc2b62a31dfa9f26e569014565a0ad2ee52ef22ae1768ad31c139012e92d30e94db47ac57e95cf2a5))
(block 8 7 15 0x1f48c8c58492d11eeb3f62ec911b80a1246e322fcb58ab8429c2ab1553b1c9e936b962c444b96a5093124f0918efd918b516a672627d2128da32304b58aa4c3ee4e2b632a316a7d9158cacdc22e41750a24cb92ed1ac5888ab9772d0f2404e6510c77e84693e13230c58488c9cc80a8c8a8ad2965a877fb244264e404f58d8ff4dc9bc3e2a314aa88da6c5632e11721728d11abb62c47129f14228ca1708a12b45187dae59b11439290ad488b53e87eab46296a568ad22ab5a69f45a1159bc9c5696b312eb843856a2fd5a2b4fa166c148bb52622b3719f0f2527e91f70bed4a2b47e96a7116aa516a2b4b549b8414ebf9e8b966c448a91514b0118b119eb24d22d4fb27a405318ab244264e404f58d898ad44069ac98ab842e4c966c453e237014249c8bf80c54849398abb4226c5539453b4c55cc451b53)))))))))))))
(branch 124
(branch 169
(branch 89
(block 7 6 12 0x24a10166a048619a43338cca597e572363be1e20249d7ef517e9b2528eb35026f1cea58c7d461e63cbf9fe362976793c7c2959a3352719a4b0a56695cce19a938ccfea70fb2fc93a127d17e911f611d92ad5825fb84ae237513bc8e9a32711d9390f849f45b5829b37a4c47449cde474333fd2d6a08e9e5366f129476aa9e9fe1e47cf513a84c95f6cf)
(block 8 7 12 0xbf109c9a6c33d4e09ea75f83393739c86a74dc0c1f73923b0f56856b3c2d4de7f15a97658a11fa65ac49293943d3624f25ad90f8fab58e1432746c93d6c43a3693c7d7e7315a2fe7a1fad13d64e29cbf1295fbd45fada2ab39a6c14528ef87bb6361924f15c2aafd49f0f3712741456ad5ea324a5a6ecb4d9bc539364e5c2fb076278e18d8c993afe4a21e1de735f83beab0fc790f21ebf7095c2b5052364dad5962a29b2ab1b14d494fb275f9bc1fa6f568659bd6a87b3e3a930f5a889339c26ecf1366f8e87ea948fa729b92b255a40ce71257e867c94669034d9bd5ac95892524ac924e26d3949e4aad0d13fa6e544f76587f53c756aa3))
(branch 179
(block 8 7 14 0x4b4a0965a692b96bd4958a16485faee527fcf49ca4e5144068acd1feb504fcf566d596c447a8cf56851e0d96344b4905bcc068a41454a5a97040d375512dab8e140eaa9337afce794c742fd0e0e1ad9ad3e2d529094ab59efb192bf4d849d0ebf28a18f65a59df730be2742d68a949cc41596c73784dbbc70c2456d8e43c9d7f634992d3842ed617ed94515295a9616486586f63d6df7631ce7d85db9e5383519091cefd10914b2795a023b6729d1da0bb49afcfb0935f9f7639ed1414abbaf89b16abb4fb54738e73ee121366f0ce810fd829457d9fc73a3e73295987aab421cd6bf0c951bf4638c95fa6e0725094db6729387095594ce43fc9d671f)
(branch 199
(branch 145
(block 8 7 14 0x1166712e076ca4d548846b559a1f539ac63850aed7e5192e730bb17f8b53870c14cd081274864f08d4ea5cd62fc97398bf25c0ee526388625d66a73392c2fd2224a514750258d1a518bb0bb508a298ea346a9d1627a638779ccb36a8778734088465a8e5383070ca470a7b45b1834bf69e3348d22eaea74b95c5697e4b91f0b1488b1ca55b5b519bc5565a4b4d62cd761ad9628a515aa6b2626753860c9c53d141cd664b4d63254e5db567a14c56961544f228ab5689adee14c32cc7519bc668b190d3a304bb6a9ac55482a5b7950c4e98f5f46896b55de4b0b53585699dde73ada7c608c19c87ecf4779fb2564866a7c4fb047aafc7e8bf17e9539aee8a2b4a715151b2c4b6aa84afc2fce2286a353aee520d6f72fc56aee3687)
(branch 89
(block 7 8 11 0x4a9f7091f68fce424b2b848829f7259c9050a7b1bee4e9d1275389ec9cd62855116a5312e5da544db053e1fb0949c2ca132d2bb549684b97693bc9272aa80c76a24744b96339cb5059ed141cdf62db570709f6aa5b65abf2c6fb2b90f1c29310f4d95706f251945a896ab4fa5749d8cde0ce47ce467c3ebf2911f5f8828e15ad453e5ccbf43d271b)
(block 8 8 13 0xa55dc6cfb23abf30a5ce4a17f25b086b17f259e8b0dd52d43c2ee7a4f4a0db4ed94d7e62252cf21e1de6b4b88e8a1849acbb5fd5c344d61926b2524a55a9b67d7eaa25213729afb3df6732aa4257e879552da6b3ee9e3ec94c3eb631c2bd5c96afcfba195512d948bfd568a9711d84931bfafc47432c9b0351ddfd5b29aa91b13da88d5ab9a6630fb191d46c1c35b92951262bf8ddfc6aa370fb9a4c4e545928f7141b0ce63e1764f8bb479cc1971109b5ac950e0ad64b3cbb3991ebe494cb11daad8c18ecb92d7c4057956e4a8fdccde145aa9054b6af1d4b894d6c8f845ca49d92ce52d2be29ec7277da8c9e8edaa867ab4bf2aa9bb6876d063609394856a4c49a9eaebf1264a5370f8e8931ea6b15afb3f47da9eafa6e4b03)))
(branch 189
(branch 89
(branch 177
(block 7 6 11 0x48c92d5d272a2b290f9ea4a15950923b0cf64ed517faaa4a27b25097359615543e96540dfcaea791d1458551428426aaf517f2540819d4f5515f40c968a21f572becb0aad5ebf25398e72ca3b6aa0ff5792852a445da054f232bca418d4f1b24e27d272b82388eb856a736786b04b5a99d4f37)
(block 8 7 14 0xcc29452bb4febb13a18e36a70c64d8a77eb9c5d93939ca6afd2233425c7d328531a265489d4244fe358e651408a11023fad54a57092ca6ae334aaa063e6f10f7684ab356acf2629395149c8ea4e5723acf9b898d5c19f0f8ed442db574e8b50cf87d56a2ed23ac194839b3e36ad1559c98233d4223b5146c8db344f52ac18284ec7427e3b1b1523392940ce56a4048dab57ee112346cfd9885ddfc8d9fb5512756c7d01928c1155b290f53ea31b8e8b093749492afc8ea1e7db2d5c569eb5117e15b1d87853ed2ef8dd565279))
(branch 129
(block 7 6 11 0x73a4aa704bab58e48c9ba4a8e9371523384c7093e36ad4f89e8f5aad7c496aa9be0d7e53c2d5ce5fd7f550bf2b88711a57abc8c19a9dc6a362fe4b37539ac0e753dfd4f8e93715f5f9fcf71ce5fa9e4a9b)
(block 8 7 13 0x12724f4d24abb24e28b3d8e93724ebb08793a8a6592de44f47ec3ebe0d7579bcc48da5246d25af8bf1255f95ccf24a4b97e6bab88d9ac4f811d5b0f4db3e6f55056a2d4e398bb145af898a8b5f33a9c5691f5f873ac47e8bfa2984a28a2d7eaa8fa354e6323e73b98970febb26e4dd9a345229f15548884b5493ca4ae122bbaf8c92fe6ea715a21c4ec257e15c2363665236c915abf212586aebb5398c3552a2a337125b0a6f57c19314f4c924ead5f8abc95767335892a6ed11166496aa71921da8787afca72303454f3708f5d85f15c8753c9463c7ee608fa5aec58a46a72465d88e9f56ad12982d672f519e7b93133d1f9cab5364148e9ee7fb2423e6f548c926f1d7bad596a3)))
(branch 149
(block 8 8 13 0x142ff39c42542bf052cb66e7b8ababf095fa5c1be6eafa6c9b8fe5695757c5092556cdcd657c92a1e3072d359ef374da7c29eae39c354ffb1b24b1afc39cfebb31d0c398af9cd7e0634ac24cb4b815eaf9319a57c663f4848bf94a6f5f0bf4b95cc76301aa8d31a44d6bb5385e47ecdc5cd9ad5b18f50fdbf937afb34866b0d535aec5a9fa3f47e8fdc9d5c4dec75f358b557dde734fc8c25d0f16a3352e7395f260a794a444a4fea55d82feaa96e1c6aa6f2711fc3dcc9192394839dfb935dd5c4e65214ad54a5775f3989b136ed099429250b59cbd503291362ec6b4fb540d6a7bfd14a29259489524ae18485d39dfa39ca883fb86121fdfb2312e294ff2dab8d59395caba5225387c18e70afa864615d7e7f5d9cc9698215193a7cae16a9f1bd9e284284d72753cdec6b3)
(branch 194
(branch 175
(block 8 6 11 0x202cd1a2b543c4da0629567291fe9b87da9d465844acf5672708d15a65b3eaa3b66215abb29e8617f298184fbd44b4fea51da96b3c66a9d671b2122128f5d945bf8ad4b439850d052aa5093a36a55ddfc5682054b4196c05661eacf819452caa29949e8a13ee8aa7b1c944f592879760fe1dabf84aec2124f6c6955d8bb87e64ca0e70f3dca28b338831acc3193e439ad2abb488d546c598b36a98ebb13d5164e28a56ca6377f1317e87ec268a544285db29253458dd5428b25c38a8cc428afd8484698e3755c984a637551552ee5345bfd8d4f23)
(branch 167
(block 8 7 13 0x11d0f55dc6c8e9f626f2d2a329878888b51ea8d8dd4492a3afd19263853a591d4b8730e12bb2e1e2b21e346364951b50bbee60ad96c76869308b63877a84a586b2b463b2ea38327b5b4f84c6aafd23a2355a324a71b5387f21c969515fe366b21250e36a75dc8c3598e1ad4e29e3a049e2c9ba5bf64a24c5453f3714f238dc0c1ad2e3451e1fc3fad4398fefb6794b0fa43ce72d21ed51fa21f371de70c6ed21256aa367fa5d941cc0f2956a9fe4625b050feb58dd453e253092ab2d4e4739fa96e4caa91f9c9096a84bc766f4b24610d09778f57089f1cc930662ee467f5ac6caeb3)
(branch 191
(block 8 8 11 0x15549d1b0bb938a2cde36b3129aa88dd568b031f61277de4d462ed2791d6ca88a2a8e129c9314de1e2d36547c9c880da63b550ed9888f8dea959d46377324a49e7a4969a514516525164b03145918a73264aa37d876c6d4d23648ca8c6d4f59988e10ad94929a2c745f887bb5264c45fc75df1b07ea1ca3c18cb2fcada6efd3bd22042d9636ef2129b9aafd53c8eaa16a9d11ba89e44f4de679aa46cae7d27a9493747529c1892ca68a652aa919450ed2b997559495117e11db28d5df558d8971266727aaa8e1a29275895e6e910ce4b86716a6b1daa29421458ea052e57918a91fc4898df673a9d6763)
(block 8 7 13 0x2c22473943eb78314b5983791d59d2d59b18a1da716060a7d263191d16596a8c49d6624a9f65a4caf4b24a25b6bd08acdac4f8fdacc972363c1831b6154487a3b6d1558e84fa6e4b69a5e0c7a92d4f92da592746d676b12d2ce361ef4b8e896a629387dcf4e48d2d21e9189f51da44f89323ab32bd2c928599c3251823857e59c6e02297658e896a629387dcc1fb255395b2872919ad111da2a5b79c49251df791fa969558e8fd92da6ca21f552ab1d088a57132d2b24fc970763cfcdc48dc22cc4e63f59b692507ec960737b292d46c24aa8c06b24951d15992bf6cb372722728da9eaa29c39b5470939a1c6eb31fb99291293f6ca46d2948d54538335f6a79e8acc6e4b2724a04fc9cfd92a9eb337b193d47cb1a6c94843ed3558e91b8fb84949558ebf4ac859d8e7b272c6556528fd0ed787))))
(block 7 7 11 0x12925212729aad8c26e4a4970614324a9b4992516a5f95d4f8727a9293d496f24a525aae0ec73711d2471bb488ea4b871318eb869614f23246246a763c76a34f1467b99e4757e1ce635392324a8f10fb5cc47397e0b131b9d4f8b1d9012f239cbfc58c7c3a9e861fb251fb23053b9c2a58e37afeaa556471d35d5c4f6465550f4de535f)))))))
(branch 169
(branch 73
(branch 142
(block 8 8 12 0x98d5c3dca767282202101a0bf53f8764cdc32d312b5da4c44c55165aa41cc3ea74b2d17a8ad16256e14628cb80aa4628ad3689126d522b57b4d648b30c5389a2a90cb54937599445a8314d29d598915497446da22756623c9113a9b54d360a6f0a5658ef1deeb598294eb3395d4e2c6cb0b52b5966f6486704499d669f062bad666f82a5c12e3b26ce64543686d8aa6c8dd44c9a82ef1de4941ced3377ac9cde3843f97f555c3631eb0305155ae17785eb26efaac6caebf0ed5983571f41445de152ed0b33bec61c254bb65355568c10c1379c42a341b6bf494888d8e7a55c59dfcfeef6297f49c5997e3b1629393d4a6da712ca181bf9e4bfd06db131665e8575fbbdd30f)
(branch 148
(block 8 7 12 0x4ddeabf1661d89b2ceda19c6f9bc141cc75a5cd530ea78e633828bd17f65d15f64145fe36f51f6236f54edb48dcf470af57f5517a3a5da19ca124a2457a17b131eb25c39bc62a5e0a49492bf5f7390b4bf64a3b43392e5922a2cc8aa6cdf375a8f50737ab1476b847488b30f1b7a9b47084f45af57e166fd1fb39103a098214f4345c55f6ad09b8a8e11394eaa64a41515b6862d8c5fc6e7a4545e86f588b138443257eb24829fa187b48e13beeaed22a456dac5038952a117eef76ab6aa3b4c38ed18abdba862dd6fe1fa88b16db571fa0deeb38d8e7a274b1151b6c4c16b81b681a6db8fba96d2365aa7375c29b42cdda7ea048286099dd652af5d30f)
(block 8 7 12 0x13d3f47e95576c0c7d9012bf09b485966e1db7fa0b06ae32415dc2bf31b37b1c541bcc98a8638bd598ed65d7c23c54d56be6f202091295675faac3e0a22b5f115af9bcc91eabf98c6cad95526f0f161658de56e1f3982951848b521e2b70f829e4d112227593add562258ca0ab70f032ce76958f0e8486f1da8dafe8a59c7e99763a0d562b271822ce02404505fa9f1fa808a59cd7c13f411fb01c3cdd4213982bd47ad2d6a1fc0cefdc3cdd920734ea6c759ea8087eb1476acc2f6cb591daf59cc14de46c779c2ed32415ae17ac057e1375515f456ab451fa426ab4b14b4e9157ece5f725)))
(branch 57
(branch 74
(block 7 6 10 0x13d105b0acb270e74f86f2fd671b1ce828e741592212c99e8b3236bf80c948d9271927dcc62a272fb3264acf13728e4e41636f722a31f5f0df7f878506bf4592892a1eaa8bfc5d7c5fd9e4f5b10f708808a0c55cec517e7db868a59e4e444fb13d88a0b0f1f68d93d1670587dfea31f)
(branch 104
(block 6 7 10 0x11b2a2fd59c1492b9c1ea9d9395f8dafc456521fb5f929298793713729a7c4eafe4f5b1f682bdc599251cf7ba291d31443df651dfea213ac0afe4f1f13e47459bf61e4a5f6cf)
(branch 64
(block 8 6 13 0xb6d5d1b2bf271094d90559dec39c73bf6ae23abf93e2c173278a887ba6522d4c992b3c518b93f45ca8ca6172a365bdc57f2657c316d329878554aadf7275f17f6793d6c49d2b17f1d1370fc78beb0327b3c7c28c9b11d4b90137ace0a495ce49cafc6d7e2521dae9aac3c8a89b0f2b37e93992bed9e414fb7b91517fba98fa8c3c9585feeb551736d87ca4506bf252aa2ff162fecf27ad89d0a137acc73a8cb697fbd90fa8a6e3fad2aa4a69e0bf93e1ece2d42353eb91297d96ab31922e61e3264a9b6787d314a11f6b97b91517e1fd364553f0f1da0c94dd7e2a5a4fd0b5629736d87ca457e8b2510f30287e4ebe17f55b3c9eb628414ca11f657bfacc73a8cb6af64050fa8a6e3f85)
(block 8 8 13 0x14f24e49f0f670b1155afc56521f7459295f1377f0de5fca61e2aa557275f17f6793d6c475920ad70a3d3e23ac941456a5d96f71c23d6a217e9193833a6c73a3d4a28c405ea56afd0f1f0b98e874d565213e855a82b5fa13a569bd360f2fd52ca48f93992b85f61fa9b22a545faad64b3c43e9e1febe1735f2b68b101afc6c406aa2ab29adc3ed224a326523244dd2594becfa32602cf1967da36f7b1859a74629cf0926e1d32987b3c1fb1d4fbdeae2b45561eb3125508535d30f5c9669f9395553c9384fc9f0f67252172aaca61e5fe721729f93d6c5f9662fe4f1f08f4fbdc2e4b58783851ead6489cc9484a2a456da3d5c2136ad2cdfb297db3f0a6d))))
(branch 81
(block 8 6 11 0x7eac50115a4469625c59a7c4f8a93b63b4b3f92949467c547a8f79b87a8f729a0572152f765c74deb508fd2d8a5e84fbdc5e91a57c96a74591f13e472b697438ff18a4fd7c808b318a9d4f91c62a3a973f861e732522a93d6c2833762bdcbfc7cdf050f714f4b6286947c3debe4725d0e1fec511d7b8ebaf91c316528ea5cfe3ac7f8ff3888ebdd1ebd0aa23deea92b67b9394dab42a2ad6791d7bb2cdec91d26884a84bafa9e62203152b6fd928a8c263ee7)
(branch 89
(block 8 7 14 0x10f1bc63e368f1f63ed6a0ed1bc3cfb3796347b3c22a97738e729813b2770a7c475d6971024aa6e38475a052eb522a5152938496fb33a9c8e91f8795f1f6cf1729f10f5c90f2af7b4083b5730f679bec64744b8c3c9f570524e49f0f0f04053a493782e5f64e56b2516b1d4f92747e1f4b17f8e84952a3327c2f53a2f4fa6f828529155cbb4272813393ef55a90121e809eb8747d7f1b1f62fc94c3c4a6ea30327aa85cc3edb5fd5d8c763b437c14bf8debf037dfddb0f0ae13d82c3cdeeb0809058e92a552c4de87850bf4a74fd2ca6095d7d72811157aa7c8e8a8aa6734b09d3796723a97067198cd80d7c7589d23a97669bd0249c8dc0440a9d3f0507ecf6ae1fb29af84fd3c508cd4093efd13d2293d57cdeedc5893d54a8cf494aa2ed25694bf70e8f95512a4a542ed67c3c867f)
(block 7 7 12 0x8da9c062b9d0f3fe1c648b98795f39d0f04cfe29c4566e1d2b987b3ca77b89892d7c87ace496bf8b092becce12509913dfdce7f19c86a781a6c5f93994a362fe3a2fcc7876dd6ff5b202404808cd372524051db4e1c2fe3b578a8b0a9e4970ee79c8a2a0221d7e36a7898bf3ec61d4f1313e73862a9d364319e53d870fb4fdfc43af427efe675388e068b)))))
(branch 179
(branch 177
(branch 57
(branch 74
(block 7 7 11 0xbf141b0cb46b046cb69b2b20af71415a97e7d9411f69f04f9774dc3a5b557f8e7a2c54849454b9457d9193ed111f6ff588f72fc11f255fd847dbfe82222f704face229724ebf6a84fa56bb73cf43d6822826abbe5a4b470a4e415590ad77d065af55f88cc4433d161bd46424e14fc944f474df4fe454ffbfc9df75b)
(branch 104
(block 6 6 10 0xadcb43eeb71904b57f4139e024b6f3611fa3ee4eff256474ef23a4757719bc91913eef13efb25a58afeb74524a8e9ce3d5115045fc764e25a3feb62c4e292d54589265dd163329)
(branch 64
(block 8 7 12 0x94c543f62b250b38c9114b4ffadd34598ffad89f8a88c9cf2d1971d94d54ac91d9c892d644962b7dbc8bf11992b56b63f47ec645cb9c5f9cf1d94d144b527b092d197277f8bf125c7d6e8a39ce117eadc9c17ef54d91562db65217f2528b1d24a3ee4f5b139b68e76693918ae78eca44b8875f867db4a6c9df62525db15cf15bf91539c4b99c4e92e39c73965372b17e3be5a14ac592c0426c5185fca4e74d9bcfe7bc748e1365080b26f949fd66fb0b35db9dfbad2064752b848977b849e3b41073c063a23b25bed16f2444505f72529a535f727ad87dc44ff125ac941a6b544ae9a1f6b52fe4b458a893d547ec645db9c7ed04455254aeaa17f25a2c765399)
(block 8 7 14 0x8892d94ac47db54889152531d659053551d808fb13a3ee72b117ed5add548e8f7162971c2bf9484ba528ec6494bf72a0bb58a3b29253392322b68aa7df725bed14356029e8fb142d516d8ca72b1add3412594da562212d558432b819eab6ff10e17e931d85fa32b1adca6aa0b38cc053d25a49f129cd6e9a2232724a5cc5482af36108aab456992fd7d9aa73ca6b21367f16612535a7df61ea9313a875fc9c8089ea7d723d4a6ae4b31a84fcf4a0aab1d08ea357e354b23ed3e18acb23b01649fc5057e49d257dd6d3a23acb39c4a67b591635b34c2467ab65348c91ab15d8ff1ced50b19487dc96b2385111eb41a6e1cfe2ec2c652a6c643557e2ee535b4584ba7cc93ec598d492ab66984c57326d))))
(branch 73
(block 7 7 11 0xf7233454793d7f97c3d6521c24d99d1e284ed6386258b2d49c63996e17f88a8ef968a0c948cb468b79b99171db19105598f74798f25131beb2a3ff0f3da59bc599964549117c8eb2dea23309031a068a2cdab2d778c51dacb63a5c4f64a9393d0b1ada7b55a289109d42ab47aac42f8274fef537c765207a97d2e3f1da876a8871c23713a3f98c70884b846e6f47824562769bd8ebf)
(block 8 8 12 0xbf0e70b976afd52870faec1417ac7536355294390106aab62b254783318c3b3f89b09b16d379ae53836399f030ce5d8212671fafc37a7c968ed949aa9735894e4452e7c762ec18d2e18d7e7f47acc1952e2e5ce13ee105ca7df75b0c917ae7138bb324668f2388f2ecf73184b6b24768b790bba088731dda222cf0ff67e8e7b4b0c59690e97045592ff3f9eefb2f87d8ac39d723305ebecbf7f12d2f9ce431fc2c47fad65a019a3d5afd64b3c26e3a4789f7dbdcdea3)))
(branch 129
(block 8 6 11 0x44c39e728f1ce5fae45062a464bfb2b1c516321635955d9228a73c5428dce4269765aa8349cea307595357514d6bf8087b941a28f7c4a8cc79cc9444d26ab8c555d924241eabf6a8848d77b73d5c28d5a0bebf6a9cf45aa856ad4565f6b11f61932551d04e79cca4136c9ab8c9638a30649fd4617cc5498ec37a6e960f74dca460855d5a6f89b1d2e136b973894d5480d5cabb567f0892ca8616b551374b7aa4d7f1d)
(branch 137
(block 7 6 10 0x25e2a38437cb4598e74d9c33994d5425cff1ea3d4d6c749a2c21255b29093f895d045ac94ce0c796bfc7f9171911e1058a8b1968ccff5f23aec282b5599054581f4df2d0989f5fac723a24e5a8b4b9cf5711d82a8a39c73d1612494c2ca4465627f86f1eab139e5355092d7d7745062ca60a73d5e2a23abb0aab3c8bc39bc0df054e8fe9739e737b)
(branch 161
(block 7 7 10 0x1150abbfe2b2d12d12996d5caf868972b194e1e2a56c5ce1d278cce49387f0a68f5dcac406fa40473ae6f20e7cadb65205db9edb299c9872e646425f0f01bcd169a404931720bb5cd062ebf07f11f01c1b9eaf1d)
(branch 89
(block 8 8 12 0x11f39bec5f855e4a9f73aec514b29cf571cf15929458f882a7ce796c0411e9f24b65a581ce5a7f13eb539d7611537bec5f51ee78fce449e8aab95773939173452328086f938bf84cf42fcfe212bf39d1f1fa5c74a69f63851d296589ce52cbecb5533912b6a94da2c54968e75c9156a9191cf252f71da2c06f2084a73257dd2c96880c768a203455184fad4e75caec3edc2203451dab98cb3eca39c6323a7f2026f0ce28325b0ce4172e7478732967f7086f15218d1ee7bdd163f731ce4ae9a1cf25aa8aab5529968fb39c92d3c96d3439eda1f6b139eb21f673c96ab299c94d5546a9cf0923a8891f7395925c1ac4758a731fb9d8339bd8fb17e730bfb48d5c3d364e2d44a6720fc949bc9f96a5c0de7f399275d892b0437c26aa0fe7322ebb96afc27ce623b01212fd35b9eaf83)
(block 8 8 12 0x12a659cc31cd655d969703f969013beae11db4dfe4e55d275dafcfb0969f725474e625dd65548498f2d111aabfc1f74592b84425f6758bb31c670e45cc4c9496a8a6a88ccb5ff01063b864a3fc56c04679f7258cd9697730b19c96a3fd922c423b2daaad454b24a623a465fe534f855e5ac72824b496d6d7f37ca52e56c153395c84364a6c1fe5aab94dce03f9ef699cc9c3f8e70feff27e73877d915084d96963b4fb63a8b251fe494fda58e71cf1fa29190b962c465b0106f96a967392511984acb4b0f75a880d951f8cd368b1d1d231d260b98ce84b2d170e24b6522f1f0fd92a3e4951fa2e1d3a3124745cc66cb4b61e5a2856123f4525a8f28b877bce6e6a3))))))
(branch 149
(branch 89
(branch 177
(block 8 8 13 0x2fd2324e570737391ebb0813592349cae39d1ea72462129749cae23d760d75f53e9cc182e4fd6acb6a229e4e3b4a0de493cf54d14d7dd46fe24a73d5444712101bce27265d71f2d0edc7c8eaf612aa45443c29eead576829df68f34e3c7691e2826b06725a3d4f87af829edb1519f0f0d57690f34e3c5f91e0c6e753e1eae25c7397a851ce4945cdb682811fa3b52e25c433f95c2b9760fad12a23d5a2b10a108e5937959212bf2ba04fe73bfca4678a897e5e6827fc3818d4ee717e67cb4c78971fc732cb87bcc8eae1ac1fb2335a9c7d87f5d82c4fa3f462a5d020f5395c738bf0577ec8cfe73bfd14b6911aa92704bc465b513489712e631d27e9cd2a25aed3f4d613e6b1366f678514971114fad4966712e63040bad6a3b4fd509ad4f37)
(block 8 6 11 0x4be2c76c3cff570ed3856a2af2d4b89773896a5c5c87f67c3f17930e7ababe1ce8f1cea71aa9b88aa5a971558fd1537c39aee6eb0a19184558aeb73843086afb9c628739f5aa6b4f8319730f2fc2995cfe47aec9692daaaa22fc7ecde4e3ecc5ada21294c7eab87c98ed1ea7eaeebe4b43f529bfc8c25b0f39d8a39dfa3f4bf9fe46bbab89cb8496d4427daa8f8ff0f1116a8f54469a4e545709014247dc448fb8447e8a7fa8e1ee673))
(branch 137
(block 6 9 9 0x56850ac5ea65863cfb570ed2cafd919cf9353863d4e3fd5cbf8c7abe4d36430af8ce46094d5e1e53479570ffc3d7c0af298794cfebb)
(branch 145
(block 8 7 13 0x5fcbe6314a7a85cbb6be4b45f89517d72eda88a117dfa731570fd7397f1ea7eac6bf633197611af5424848d54698c5e5da7e83fac42fc8d84b56be30efd9b8708bf2a38f57e123707aac6be7f31d8cb18c9c78e7187afd45577e82c6cd2bee14e9fc70a06723f4a115fc5a36124335a9c848f515c426be1295ed7c9643538ab8335da7ace48eaa23b6bf09b1a9cc63f4fb0256a2ed84afce69707e8a8bf66e18af518afd6ad8c3f5622c53713762a74d57a8a8cdc7aa742856256b559a433583d5aa6b5d888d6cc3aa261cfe545ee3f4629faf7ab8e91d2445de62916b65318a0ad58bf59a4c4a0ac5ea28afd28abb849ace69f)
(block 8 8 13 0x24aa104cca4ffaf91ce71720dc76a4e102ed848cd42bf1d2358bcd7cfe21317162e10d1259ac0ed84a354212aed589fd7e57c3f542c904252a8d76afd768f15a2b58a3dc7a8f52b9eead06f3f854652f52bad5960a8bb563095fa5c4dc7e0fc26ebf1fd6cd62523b476cb57e73d5c1cebf2521257e4737dfc426535f3f9ee9b05cc46b63d49bc3c968fb63a8a7f1f6f74d8f72ed1e3543dcfd569421eab50fcdc26ef53be3a88a5c316227bbecd69f0a725ac392dc59fd7611e73aeee63ac75c7c7390917e1627f7dc5463df727b1a9c738b915c2e6ae2e716e73faecc743))))
(branch 139
(branch 191
(block 8 6 12 0x22b690934c492925bae0e36324e7237831471f9cd641fca64e5664dc8fe170e23a9ba3ea3bd85060a8ea4e37510819671b9ea9a44d1da291b1270311d89deea36b054636bf4983bd2e4c48a9315891b5163a355fa4c760ed4bb1c8492523b51c1afc91aec638ef236e15fa4cd639c4e64b01070afe371522b4d20a46e821c337bc8bf127378ad149b8e798d456763073d164a2fc5194d17e10ec55dd161323b1d6c9e88acc52e47470c557e3f4d506b899464954549c760a151c1cf484a3a6acc489976598b37ec95ce2c3393841673992e0c708bb7ed6e4757)
(branch 171
(block 8 8 14 0x4e440e96d50c9bc8c9406963bd7f41176598b37eb9c8aab21019ec24325c315a0cc42b4c55186590e262cc5991c5c85cd45da01cd624747acdeabf166e75d93129a0f55fdf6835b262b0873adb243b446839a3d66f55faeec61ce92de4888e78adb47e905a8d86732d12d25a92ce6c224b393849cd0ef21fa9cd0c3f65a3b4fd5d92d25ab9b18417072d9cd86a20bbb0b143f5778f25a25a7e9ccd6177413f443ba71f63adc8c2d31598905262a0dd45fda67a0c754c14778cb50e0a44cef96a5c2b503a08f53be5abf1462cca1a8c50d467f15a544ed59b57061fd76e7bc89cd2d2d25a202bb73df48a88125b99a8b1c2fe264b56625b31153515db56db1d)
(branch 199
(block 8 7 12 0x11f798c91d2724765b6da8ab228c28ea31fbd831a3c47b3c23b051dec94791d5fa4e363bd19082c6e036111b58a3e0b38dd0603591961cd662cc8f358b38f941474315968d4992d0fd9cac51d67d44cf73044e5abb227015fd6c59976516325b42fe3773a0941282b3c18bf2e6c54c4a0d0e2a04bb563ab318f73119a68bf6a876db63b3125a29a7ec8c3fd763a6e6b6cb5622fcb316691aedab61082bd52e18c8da4d7f43a88a307aa5d4674cb410ebbbe863a2ca374c8eb763)
(branch 195
(block 8 7 11 0x64ac51d23623b19bc9438aa4ee647d2d2868cda48fc043f6d240d2d27b698cc76d74d101476e62724e52dc1dcc8e91d8ca6e8fd2eda4f4b9913b6cb43f686b990312d7a972c710354b56db1db5d448d89bdae7a23f6d4f5435d892c7d4324a8f8a1c5637739c89cc6c3f64a2376db9d040ff4b529458fb9e035906ad44d63a46aace5a3fee62836d28250602b32838328250420576bf6268a0e1bed06b3799292d3f45b52da89ac4794659b3cc694545551c8951b682fe4a96d64da939b915046563452fb4149cdc5062a5f48ab1379a296d1fb99a8c768763)
(block 7 8 11 0xa8a3b6d0b380a3b692077b29a296b380dac599694767a24b01ac8b0c06a246d6312d2cec751358589cca3ad973096dcd1e25af55fd8cc1915b58bf12e5f925c49254b6b2ad14ac9b1ac527a711d58c96aa21eb51b19ad2e262b09698094d8edcc638f525aa31c222a6175acd2e614475c38314177915709844b5ea5063a8d5fd8d279f)))))
(branch 129
(branch 194
(branch 175
(block 6 6 9 0x11191a4a4da7ca08fd8c8fb3b64a0a1324d64db1c2daf5b19923d4355eac556afe52931c212918e9f569ac4a5f68fb2831d3e6b12992a3d62cf)
(block 8 8 17 0x8b2522529bb1a4c40480c9519a58594d6a71254fe0c4a6aaa8925ac8acc96cb8713631848a4c2328d358e148a9cae2cb31464444d6a728b154fe7ec73711b9886a8e14272214f1dd2ca48c87329dce22c8ca4c739cd7f1baa8476aa73c6e8a0be9314e17e570b299cae3f484c55cea73189127c4fb3ce6fb1f64998324d7e0b13c8973891d12e17e7d21522b1111919558e88a8d118bf38526575382bc8c244c753bed9e26e1329191bf4e9232629c2fb4f9ac379374f8e72a2476aa730bf23ae739e0cfe27c182735f9bd260be31b9c7d8e721a7d4e9bb1dfc2127e9174b062d5622555fb51919014e64a18a934e445884acb8b21e931d98b272c939d374b8e8932ca92a03371165448eaa2a735c8e374f))
(branch 204
(branch 171
(block 8 6 12 0x1fb41044e2dcea719202b5ceedb48bf2b67b558996d1aaed33e1f290bf29c5f8cf2fc234aec553d8c3d66e516c2426aa9f1fac935c8c64a222fae780911246d55486aa02bf32432602e7b69412025a682c913d53b9dfb251290a7a8c4eda29c43ce7a8ae42e4a7a8b169e101bcd068616ac51eabf0b52357e2358aa7aa94344415d4ee11252d36d94bf57a28c4fa6c39d364311e29d2644d16571ce5f824eaab6ca5366f1ce3dd3625c7f5f80fe9dbdb9c738bf39d37635398c808895f8638809bd2ead17975afe822fcaaa9e466b548a1d045186353b9ca185fc06ab450e7aa9417aca5a31d)
(block 8 7 16 0x2269312633d6994d546aa9a1369333e7a12729aad8c4049ec64aa864a9d1180c96964942d64b11125be892d944a6d3552cb6d24aa10bf358bf4dcf70e930e7319651eab288125e8ba7358b2d5415d1627cd6a1cf858d444091945562631656297e24c2358a5f9ac4f58a970668b4895c24c9b339251635924a8a9445a8ce5655231cf226d024335a7f0ea71294954e4947aacb512024553e13f25c3d54d65547ec64a093f254de0ec73714e3d53e29c9f1161e4a735c8c4d8c71fa3163b8749c3ed2232cf22c4748e95d19c593161c8ce2d263b3ec3b4e79296507be2ed2a98ea6e961fb191558cc8c768e7aacc45382aa9d8a0e68d14ee75c91b44c3d54e31626690e75388d498a735dac63943468d564db5523d51b68c76a34f2824063219e9f2fc3f53e9b9ae4621f6922a356ab6315a67c4c8a963a1cde535f))
(branch 199
(block 8 8 12 0x4a494db426e53551260766f29d361aa2a2ed8eafc6a8eb5fc64385db233589f54414efdac9ab297ddfc2335114e09bb6aa5ab698e9517d829eab510a7a8da6474f2524a43594f1d4b892b54404d649826e526b09b31a254f1d5f85d6ab2920215d4e97053d563a44c8ea9e86bfa089326e1e13e4b85fbd43e14ef76288e95576a9ea26b91d5c9292318b253584e5f7254d87a9ad251f616b397aa263d4a1c55130bf5699325588f52fdab29498e107aa7cd60ad1ce52fb47ac59f5f)
(block 8 9 13 0xc9097aba9c43d7e2fcfe02891a2b0bd5f51e7f73d5d4f132c2496964a45fc96aa23b4ba78e715f738bf39d2a73d58404b592cddee08c9e90e25dce6353a6c48d01496be1ce91a7d4f1635f398bf25c9b27c8d91194a3351125b0892d86462c7790c99489f92d866e4dc9491192afc496468ea7eab5709ec9473c753f4fc18586af23262808c92d623377b82372356a7d9e48c2b93e1299bbd57e17e579188d4baa44385f99caebd08d5fa4608d4895e6e2044b9227104e19a488acaee7bf98c11abf27eaa0af2991a9e0ac6703c9449758846d5eca2f4a29848ca3713639b8cd4e6b))))
(branch 194
(branch 175
(block 7 7 11 0x94c8cc9d1487913c9cb4325234fbdc46e2619c58e8a8dc656606498daafd27a949ef45098de442ca5aa4c52929725b2c6e46a724a96896ae44257e671728da9c5e846c4c7319a3dda4b47685fa2c64a3e27411fa5151eb194aec1da3b6eab394925b19292ea326d2504203415fdb4c3252ea2ed0fb49410bb33f41b4d94c246bb6362c7190b588a7b251763557f29a284a6d3652528da0287d065a93)
(branch 167
(block 7 10 12 0x84d0427a7f8ec3c4f54f232829b91d2cc11af52e516474faa79184facc27e475b094ac4ae4faec16662ca626596e69387da48d89f25ec264c43c9759856d3e4391e2d73b4cb425b294b91d46c89ca61f3913992a362cc59a9c59e0e474b)
(block 8 8 13 0xb3a5e0c59dec9eaaa1273d87e3c48c48d8d3e46d63498315269724e52e5ab31362b363499272972d599bc52e324651d48a829fc1828ab149dcc263650a2c757e9111d4baf5276307324d2e4b4566c6935f92723b2d59e0c2cb6398911a29558e839a3773a0a7f3e2331b306b314591d6c9690156e8b73d3cdc8d8aaafd6622caaa4c3b6ab0f51626169aac6cac91baac048d8406ab1bb4d96e607698b6987c4d27127948b1bac8eb646c8d8598b337c6cc7d163abf0bf6a9552fe361bc9f25c355425aafce71923a599312cdaa05f9667f8ed56370f0bf398d559955085aac6ca29318d89759cf54e5849ec3c8cab31bc1919222c52323b05cc453e73adc8ec77f)))
(block 8 8 11 0x24ebf10fab85563a972b92723693afcd7832be2fcd6bb139538f729c87afca61fce629d37127c19275f9cc3854f5f35c8c55cabc3cfe08d8495f8ca468b539392135f2bebf1578e85294cafa3c76a3a8b94c3d77132ae0e65743c1ab2739c8eaa24e44494d554f879cc8489ba7d1d939acab8bf8493729b1d9395f0609c99c6614533d7d2f192c212e2444b95cd763bf89c8cd8d9aebf235389f145afa96b51da1e63a1fe530f25258afd76b3)))))))))
(branch 106
(branch 99
(branch 122
(branch 95
(block 7 8 10 0xb129b1716289929496c6bb039bec5222f6324d161067f24e9622c44e2ead143b4ac5772d058aed1614f4b10d58aed271b15a5891b496ca46c5262e2b4a4ac5db1da88fb12550a4c3e88ed044e8fb86d7cfeb194c0c2be97212928fb426a29f358539fc76a5a274ad34a5cc62124243bb1a5c4b455928add8df640e129f3989521223aed24418d02869f46ab124aa109e31a9d2727)
(block 8 7 12 0xb1197270ffb1c5c8e9738ba2c20d96ed1163cd03a891d3dd0314f5f4790d2b71d28298c953e4c541544a8c0c24b03358c6f79785cea25ba0c282fd258b192c8d56a2e5aa118a4b41852d50a0c8dc4d6e083a8c5d522971d093a8c6c4a5517989f46d272753c144b47e8a196d452e8488e9fb410cd92aa449e82ad3083f88191ca8a0d3eb12364a54123b513de0625e4ead3e91304b98e4ef312e23a8154a4c868475535152dee434cd22ebb84a0d4ec91e62c72d129a8a4f1f25223cc925a9fb0a6325549314a498a527314192c0c4b90324a734fc9c7f9250e7274fcb55a079afa4496c5c7bc7c4a6a23365a8bd0c92a062c71796aa46492d8bbf41ff633592e24aa8bcc8f92d254be734fc9d62fb))
(branch 116
(block 8 7 13 0x41841a4d7eb12b47d90624c835fa9c7d87dc64868b1177734a85fac4a9b6d465a11a4ca7c43c23e32954189f5fac6127320a2a227df7194364e3fc5d94187c142d34187c7453c562629c5384a8bd47ac507191515d8b703d58aed070f16229d7afb0994f841a4c8ca937b5890d1345e9278e98c123b1944834caed4ebf849f44784eadc4796ead3c84b43584ac4a91522dc8b9f6a996c14448ed33854a3d6f0f4181ac5f45ab48d90d9391527df649d0991a9d1a15154cb493c3449caa2de531d50896c2421ab12888181aac4ae8317e867f25a84a348488b5688a8aa454ae9353b141f69f3583888d4b5f69f39827a9c3894f0949c9d7e910bd3f8bd4992b3b4b3bed528491117148d341f676a0d52718a85bc26069b)
(branch 95
(block 8 7 13 0x49c14f634d98c56e464d927849cc8488dcc62a116509cc5686753a0c5094e93086d8d2e4c51b8ad0c244bb84d451a28489a96a74d897084d8d3e73292436129393bfc8487148891857e1b23b1848e1a915dc24498c93fcc72753886886c9ce6ff103a187dc364e9114b96a6d4212d38839c9d1a9110d9388b96bfd5af904180ab633f98d76995390d22b190bb31923465077b588389b438a5c8c927728711071936a54e61068ac2536ed)
(branch 86
(block 8 8 10 0x5c4b8976992325c4c231519a688ca5c8d0ff53a0ce28b21e3ed36184fb6687da6c21a83648b17db3622f721e2969643c25b4f52c65e643496a6c968614c4a18ca95f645445662fb7fb9423f0f98841d2d1ba68c943d1b14e7dc9e1a26c3152750a964a25c66a968309fb19ac4fd6c1e466a7d3625c7faed1a8b24e3ec48a0d9a3348626ca9335ee25c8f1fe835da665af9086a0d6e21e302a8c3e1a97938a58e58acc53611e7304c4c7378a97b282618ca343093148919262613e90f45a5c4bcd643c8ea3297179e54aed)
(block 8 8 13 0x7ccb425eb67bbf43361a12a8ca95fab12a2969257b8cd7e892cb5f2a92be27d16149bfc9de6125938cfc9dff4b0ba12732c352211148b35524251e4650d7fd8cc63344c6be1fdfa0ff5f3fe8a27c1fc675f84d8c13ebe0ff5f668637fd2d06a71e624ccd1271904fbee1a7d3c89f13e498ff4a8fb86bf47f9264fc650610f6694f8ebf54246427d42cd1f61c65b1514a3354e28536f71f692896a449b50be55229426cfaa1025ce6a58cbb443ce62a41fcfaa141bdd6ecb0a750886a8450c75363ec3193139a854a3ec27df70384824e4ea712352a5c4d94aa113152c3c7f8fd52aedf24b48aa9c2ed4a790849f4914f915171be97196c254a23327424535417dc554e8d09182a85e6c5)))))
(branch 93
(branch 95
(branch 147
(block 8 7 11 0x50526b92824645cd06a3092122825f109439cec6ff126222935c89f2b69908731a9ed620aff02a9f526b9a083f9723510e4b4e2990e6436a28fa7c31a46a784ba4234954f859c7d0e21a96c24504be424e7637f94d14f3d21248d4f0d48be496859d86125844b4e32929c9489556e5b09c695125b0914e42693412a84c9636110e24c515669539d064af50be2c6e93992e50c7312a1cc969fd26b99795512673af82cf65a198c931cd0eed)
(branch 98
(block 6 6 8 0x246a7073aba7cff11b7f91d84ba47f863030acd2a7384be4246e243532296ad8b917819010a6a726229ea3178d92d43612f5)
(branch 140
(block 7 6 9 0x424b9212568b923b094fc0c43941848837f8319070946d4e2c6730b9af93c2cec62126b8199d3ee713e0712aa4d62236ff56ba44984aae65a2e45a87d255638d08d539561212696ae45c8a72ac2696226b12cca5c361eed)
(block 8 8 13 0x14e40ced1311673d4ac5d62f512d769ea25aed4994eb91f24c871255661ca1aba44346a7d1ea265d2712623cae4989222e68295588afc8d4f091721d31d848ed8a91145458ebe4f6b3292ab1d818f522c24d09af8dc539164f8d8aabb4aac75150b976849bb4ab2d16649c6eae2d416a57b3c7420d225c92f8b8b93a63b0921a5c9d3150b97287adc41eb71589565b571ca4c8e71d29ed7c5cc74898e9488715ccbd63032be598a615c74a5b5f49c6cff4310e3fd2e0f535c0c930f93d4ce1eb23279cd3e44cb1c251b53891a0c1db15a0a622db154b569889648dc7d5a25424df31b0b529e1a25b4b76ae4968a78dbd4498714c8f539491a3f4d11fa4c353e10d95d8c7c95f76c8d4f09a888a95743bb48dbe48690d05718d4eedb190d81c248291506384a9ddab9126299414c51f56bd6868d))))
(branch 75
(branch 113
(block 6 7 10 0x3fc8ea147f898a64b535bcc4f90d94a3b0915118b617f971426bf2d052d3e4643453cc62a1514abfc52ad65b5721218a425cf4f8ec0ca492a212953190905f18d4e5aa25ff27)
(block 8 7 12 0x14ae523229516f3116465cafd15f7990625e7fb9c48e92f3b1c243f4f36487f91bd450e5e8787ad0c7ac0f1649c46d8dfe5cc479fe23d6e83a587697c1fe837587921e3ca95db1911e2f90f23d06b709941822a0cd21ea793b48b2f9c5621ac5064e5f0b3bacbe2ceeb3595c8cc3c9384c5798adc632ff11612d1a8f79ab44b6122f94e3e42fbae5e13e6b06b3fa94a797c5390f529097c87f2029f7a95e4643ca797c073db63b4f2fd0c52891bd448deb614253e6b818c11ea8b12d56a6526c505712d1e1fdea1fc3586b3fc24388b53f838ad53e571ea2b8255d6c525a3cfa45435d3c4a8714262a2565a096eb93a7d0f438b512aed0b176bf43b63207f098798c1f92d318465278498e1e3b51e710b5388ed4a8eb1e67d3c80ae83a5bf4538a7a5d4429c40a54c727849fd9ab3))
(branch 115
(branch 67
(block 7 6 13 0xb318b252c63f6360e6b338e2a38c8cace5a1c7033164a0b9288cbc254e631cc4a899628a52381fb098da9cc6132a535b8cff5f125278bf4f1c642441b8e5aff10940d062552d1094acc48a90920c95949933475796dc5670f0b9878516bf1ba1813ea30d28a12b0d8790f2a6961f5984ca1a7f13284dc45cc15c71f)
(block 8 7 13 0x8f8b187ab41f84f56a2c8d8afc6cc647e463ad66458b1bfd06a728648d062a4e222acd10d38c24a911d2291564a9442484b254a957181c5320a6918baa4969177ea9638ca894e3ea56288d2124251aa51620667d418c508ba554a7d17d8c715c91b4bc112a4c24426bf1f8d98d2323e8310db188b92e2a84864c2636e3539fc4b4e20be513fc08199cfac9168a2a56290314f878b5b19cc535c8bfa3723538bf9fc538b93f8a4ae6ff1b0f21731b398d75725a544bfabf498d919476064523a172236b2436a37f0e75f8d9312e6ae711314b62a8d8a53351d81b243384cd5c5f39d8dc614b1557c8a9fb573acb8919759ac144fa4292510a0a25520c24e21c484945fa0fa51629cd669f))
(branch 65
(block 8 8 11 0xad22b5715a8cd2ca5c7c57ca7ae6962ce5c6bf633385adc54babcb416a7f5291f14a5a90d76c3d5ab722e64a1218c599322cc66246851eb093acd61faf8f511a0fc0e24f43ace32eb8f915233870a8c7cff4b10964d8dfea707fcb5523f44084f4883546c254e4b50906d54861848589fdfaf503ea54fe54bad662832d1fa22d5222d4e1274122b2b42d7d1f828549cc84bfd030be10eb32b4e6ed25a8f85f169b891ebee92121d437c38b92988bcb45ce971f868ad15a870273a8952a50eb339bae320af0912d46562ed1322a48b7c9daad193af919849097c89697b84a1c6088c972b196d7ddab317116e59ca6822e46d2cc968b15cd7dda0ae28ac4b384ba61e8f)
(branch 100
(block 8 7 12 0x24e45512a5718399fee6470ff4ca061f3411ac35a33230cd35d7e3614357e37234a82561b09103af846e026b91bd4849fee362941132fd0a25a9fc1ce122d4879cdd6712823d5322835984a547a9323d613011d6212f96291f08f5f93c95669f2124b5097a8991eaf32be6754896d7dc60f92665b5f0a6424afbd4afbace63d4674b18a608eb4c82a2957cd3c43dce130f59a3c21c478633fbd43f87f9fca6f3a591b24e3f48d7c884b8c8607cd7c871b35a7ca595f938afd8e1227c61d51a792c638d9fe46a7)
(branch 90
(block 7 6 12 0x17302fa1d5ab70fe24e3f9f64a1253e9d3091194388135843c3ce6eb3887123224ef32a8f30f34685463af3b9944e2531023f81999c931fcfa3cc339e68138acc19d261e68b24c4587d49dcc8e3cc8da2e462a2933a4a8bce1e5f5ca7c718759ad66294eda582aa7c1ac0a2f33899d3e2cce33fc24b48c3aa2e33f8f94fc6e46a7)
(block 8 7 13 0x4b433a641fe5a2dc3e8feb3a5823a5d289f493a648e4652d0a0d7d1f59c9e4a9f0715c88c92c7c899389cc7f5996e1e76b08cac5737313240d5b790b94f95a8713e62879a7d72711d63ad3210ec51d227ee31984acd1f0f11f8d83592671a7c89a9c2e5523d43eae53e47af8b947c7f9722ddea5329e964244fdfc4393e84c7c5b8e34fc6c38cd60ad39bb51e38d4e08b4f9c43fd5a4789f425c68723d7c5c83cd725393ee609fb38a7bcbcc539c4a74b8c814a6b719fc0665bd3cb186b07ac263663a4d7cfea714a2950979871505017a899132141c3d3ca4d7e131b7185fd4d8db8c7c957718b909a0c2953ebd4866715b2186711a2c425e61c49387d1b122406367d7a9ad4e9f918425e69f2e44f8730f284bcc96aa5721da21dd67356a3e1e8d)))))))
(branch 83
(branch 117
(block 8 7 12 0x39c2d68a4b8ff25cd6f315121a79c65fe455275a90d314316ab05071548714592762a841ac4acce10a671aea645afad46624e570be2326762bfd2e9310a3f87fa5a6e52c4143e99b1933a969f296ef5a89f13e6b1528f738e523c464ceef4bacc738ef8c838a1cef5a87f13aa90cf155992929673c7c8a91f74bfc88bbd7a1261b4818f88f1b53e4f11e10aa58f99c849058a88514b98c5632710b5529ce22a677f8279b53e1c46747a34ab8a63fc9f218328544da3f40c7c464da9f27aa458d09739fd7283)
(branch 123
(block 8 6 13 0x11f5ca0c5b8b7529051070d5ca849189e9fde626ea8cf49bc363ab52522a30541841d45f657d1b91e4c4f8f54c63a28282a0c5cc8c5ac442459247e471da889f06bafc8e36a90fe8f92523e8ea8a475168382816a9f33b8c23b794953e839b88b58df654498d5c5a833d8e92202b1d24ff5f24aa2bbc5eea31f91b3421a7faf8324fe40466b256391d7c8ecbea216391d7ca99638ecbe8a9702866ef318a27b49212f3af862d8ddf233593715f91c6cc658c218ce3ed935f02fb252e7dcbcef49c9c27d3610d348dc91bf48fd4d061e68b0b54769e123a8e1e3e832588b3cc4fa4c23f533f89289b8ead461e3e8f5ca0c9e08f41c7c43926315e74f17279cbca61e73723e2e4fb97a3cc74b)
(branch 141
(block 8 7 14 0x932322ce4e11acdbc89354b24335f2b50b559d7c51457bf8c9af83e8a66b2cc35a34668a63bc8559ad53f2306b29afc5f83f69e9f9187aa3a3152232458bd55224448a864f2310e14a4b1ca87455ce5cc6497f4924ea59194cd60877ab2419d9209f939f41429f93a94d629452a7ca723599270b7938b71728db1a023f449ecb0d64d7c57ce38a8b947c8fbfd52e7319fc44c49a7e6e2d2ef2aa9f13e27d526690c5c8b915e3a1fc5c98d4a3bd6219a4f1fc3f94d3ea10c54f94f13e77a1477b360213e2f602fd10a2fe13e7fa7d65ea27d9b55218b940466bbcc68d918299df2311d66c4dce0afc65cb151439bafe531fe3950a22a37ab8ef13e8d27a4d7e8b)
(branch 147
(block 8 9 13 0xbf297231e613d525235f091af848b153e16e9d5090e466b2be102b54f827d6b233589f218871a46490f610a521d92798c90ef19ad53e530ca2aa38a1c4f8cd9243a5accaf827542326135f91884909a4bcc2546764972505ff637d95f2be3b5f98c3e8f38c8a091966d8dde3255f3f82fd220fabd798799f47f59d8c1fd662590cd63fca49fe5f1fe278a53fcae3fca088cd570f632fb94123635f89e58c316c6ff2bc242b6ff6283bd22c52187aa14b30be8cb16c6674983fcd2bf1fe1a57e3cd7a8117e17ee51ea1223b2124d868e350b245997af3af9fe7f05697a50d92ff349222ccbd66a24c697)
(block 7 7 9 0x779cb1917b1d1fe8ea4c4e87166acc4062eaf880a75df23126418ff798434c69b3fc8c96d5ee632f72c54b8975af841975b19e75f8a88cbb4a4ae2c1d3e3a545172935f080bd4c6bf918204961a4feb31e658c8cd24ae93179b19018b8f3a498e5f09)))))
(branch 95
(branch 129
(branch 73
(block 8 9 15 0x8e86e7d23287058c246e6b1228797c588aac9dda1cab95a81b91e2d4b2ad2c74642492a3b570a110948b045fa48b14264b273590f1824f838ac39f438606829e8ad9491c4ea1ece27486a4472a1265afc9df6394b511972c740b36d76d5d3673086a6e911b84f9acf21252e58b7dd7cc6089a863ae58c9192122b5da172794fc9d1a13e27592157bfdb4275db5f72c943050664ca4496827696d2d4a8bb6ff1d4d93c9296a20449dca4244db961a20dd2b136888b944d84db95db2504f48ca41cab1319012a2e5238370b2406ce6309d3a91ef218c72ad2a891eff2f04e9ca9bb685cd068642417341a1b957a0cab1284c6571a84dad4394922d4728a8c7536731aa84be7f2227ca3a3b441a3349406121f7512132712776c75ea97)
(branch 63
(block 8 8 12 0x4383b92d7c11d58d44972f064c95365fc9625293a850e6b09948858c252e59d5f458cc84886a5d625544a914b54e872a5c1c52eb110257c48c9d0ea135843a74c914993a4a283272ff5184b95f64bc495f77f4d9cc494425622c63b511da7aadefe3b4556a30d0b97697f2f67384c8c4353725afa0c438874d85bac45b848adc8a1c56a9d0a1439ac163092d6fe9b398256fe93ac45fea293a844ea26b731e0c4b8a122eafac51612ab116a9d10d2dd622dcb54ee8c4b91725892a850e6b21eaf95315d2e275251254ec9d0efb06e1c5629b39821d1244cfa9d0ca4a9133e88b325ea5cac423b25405ea395615c88789a84c60bda0ac4849cc74ad4af96f251625fd6e3d5514e8574dc74a88ed2ab091ac2c46673afc8d0797)
(block 8 8 12 0x92d2d571721ceb13edfc4e9362748710a7d87d58a6cce3d43153709246fb4b98c8e9093d49fbf8950f53953b250f5ab8aaa751d0e513d6e7dbfc2452dca55d3eb54d9cc3e6827d94118ae7125a0892d5dce282b176a6e3a25226e4aa12824889b3387945893cf48ed0493925515372923a86d44a21171d0754dc352eb17a81cf1941963286e513f27a48c949d1992ac47681c693657282ad241ce7139c953e50c25ec71941ad6123d449c7aa128d11a7c9ba6c4d90e3e426e4a84d5d3e59c48876ac5377f1199c27e4e42a120ae4253ef5629292ae1cb093eefe574d884887939c42648ea7deac52529b0992710a5f1f69b15a8731a5c62aa239427e32b18489f212c514908c95dcb63b3901316ae9b8e849682870869e6ca494ea9f939cf066b)))
(branch 147
(branch 63
(block 7 6 13 0x5a9622d4eaa99cc5fc2b3292ab5b24a7539d9ec60f5bec9494a2aeda9a4c8682f3987da1259682c97aacc212f52b6e5398c62843ea556607674d8c4b8555092521566c92aa1f6a148849542715cb95275f16a293094e86309d286c673768849cc928a1163398c69d76c75eab70c62ab250ed04b44ad53a0591ba4543633985c83ec25cab50e6318598283714ea6a14987da4aa129221a654ac256687)
(block 8 7 13 0xf58f91b4aacc0f58dc7d669f0fb50876a853aa98b516b63059a148c9da5972a8476ab4d6142e50daad1cb2507118b414aace3e4244ebed530811f5ea0e29d1e4146128d244ce274594244e9350e6b2be256ce928a6a1af924af559c7d3e545290b13cc943c9558d9114e82aab50f43ad43d6be0d48eed0ed6085abfc6e122ad1da16af93b582a143d8c3a6924b6560e558c25fe4f8b50c960a750f83499cc2c44a50548c8df60e2fb8489f23aa18ad1fe6921ec66308714177bd6c6b313e5a82450e2e35b4fd8df63d4ed2456227d5f0e25896e2dc4ea1c8a314b74fd8c3d692b3849ccd60ec244ba2c476a125d178659c47c887769746e21287318b11dac10c618c8ae52fd8c0ed9ba1cc74b2963bd6a15af5768b5848ef1feb53b6a61feb510eed29309c19cd2697))
(branch 135
(block 7 8 10 0x22c54dda3bc50a5254e32ed42c4c10eb34a8adad53e43486a32ed0b14a9194fb94629558ce4d0a544aac044a95b8cbb411b0d9898af94b95510d98cbc6289586c7e9709076c65061de93126a13f8509fc21e961f7538aa4d16424a8bec978a13f88b23f095bba4a58a15b89309350ad632ed2824285aa7c8babbbce6b9)
(block 8 7 12 0x45cfb1f6b30f94d8837f9f6106ff2a2f58bcb4a4880aceaf090fb3b51d1da8e89ed462ef59681222452ab11eab7b19cc21a7aac6a21f448bd56e831016292fa8ace127f041bb45261b2f8c88cbb63a18aff2a31d1db19968ad15a87232769e62a93042a3e99598afacd3e23a8a94c589d21d4e542874c56ae26ee90b9749f284a34ef27a4d1616a8ba83050f5a88f5a4c3424eff1d0bfa84a61de50a1d660cae9282ef49e041ea9510e53598f957d274b080ba533153f88b57cb1862d043587763bfc74414b5a9c7c3fcf2465d247dcf151de1fc3be52935c91d18a13dde9345873ae64a16e3bd426b0a15c9fe2e0e559a541ad268fa7c5b9ca9d84e04ab821d675701bbe50f5f3f95f4987f57c4258ab38fd2ce71b))))
(branch 91
(branch 123
(block 8 9 12 0x20c54d163bec6cb09d3ea12e314f47c1fe3f5341d2c5495a03aaa5da735090d0f58ea845aab52e11e45aa445a0c8481371156a2d0697a18b549c6289b5aa5dc72d2be9288b57c97a18e5474a7a5dc607e7325258e4b5f0e35a941a28a0ae6971f1ca20452ce6a116ae38ed3d07052962b505106294a13f88b26d7b2513e4960309af856ad48ec247297266d144d906314833f92524b6772d2e3f2304c52f0929a0de5e8f08eda69e0791fa03870b98ed3d1e47c5ccbc790ed5ca84a753398c394e461698ed3c4c452c24e623aa14c6c6cb07336916222cd5a886c75daad1414f850bb48631e4770f532a2a9d3c98af24c54b0908faa6da114a9a8bb4e609f39c342a69f3148c86a535345ae5070f)
(branch 63
(block 8 8 12 0x9fa0acc599d7051c68329613138c2506718a5c745ac9e0a1c6cb19632cb311da7a0deb4b0e659bae5a971094769e18a6b22ec3acce32020fa73285ea24b0172d7e362cf4108d7ac241cae384d7e4e2d4212b9afa0e0723097c7439ae5d6394b18735c8632122e4769f71d7e3623a4564a8314254c5c8b976a13634890110638ae442602e392d7c14ab9398a92c61453a7d18c8b479510b58ea745098dc72f81b9c13b133189d13a8d25c74d6ce640454c4c8489d424e62a71545b148a9523c8e54255339ae4a6152a522623ae552a848194a0e763425ce0733edc421b1fa5c25d21533d2a71f0ea1d5427176ae50613a7d42427613016595312e529742ebac8ed3c1cdd261ce94f8eb29e93ba4f2404eb4bc242c61a1f51d087132e54225c4b4a2372128e89edc65a8f8fc86942432c66341bb5670f)
(block 8 7 14 0xe771a3c1425acddc69b08f31827a3c4798c13d3eb335bac39cd61ce6b5982791c234761c65c5ce7d27a7e36022a9fc3c650624a2753f5f07d47cbdcee38191f2c6adc8e4e2e6e90a252891d2e9e1d2a55a84527e128319a75850a0ddb5b101738a10849c51a50a7c2d509a8a0ca795384a3dd227a47d4c0b1285063fa5acddb1f879cc25aad279638d83a5061d2835488308339a7c54d3f1521c3eb68b24e52d0a3bd3614991d2e9e3ac75bbd6a2cc81bd414a8365c3e124243be8a7305253b094f92d77acc3aeff27358731db27050a4476b34870fad884884c74734fc0dc697)))
(branch 79
(branch 90
(branch 92
(block 8 7 12 0xa210f11549cc8c8a9464ae17cce27a869142f9065d43a044388315a1ccba872b850944fe7110d5366224b6129b1940824f0d8cd352db89251d345889d443c43071288ecfe1822897c28857869c4598b32b70f29a1ce621c919fc19d0e0a67521a549c4fef74d839c3c4d90f299fc3964640cbe142cd25aa929bdd164d0714d884a348ec0c17e361677187c7c2a50f3890f298714d9fce6e708a95251399250e68d4091511a731caa1119729841de51398ce0b0d14cf1930a04fa4550923a5062b7304d84954a08409fe132536a9487871718be1fc39821d7dee5f4582e88b3e91d2615c7591505738bac9e52d1f0a893cae7114bb8a8224ea24787c64109fd0615788b3411156d14aa3ed0d92c0d3611c21e470558f93e328311f389366710605d8fa1ce24d9cca89158d867174496ce58ec23b939fd6679)
(block 8 8 11 0x1ccfab109eb09c424e7f0fe8726c438873391935bace2232eb0fe9b88e9fddf0f0779fe971b0713392610e711f7253fc9cfab30719cdfe1521ace246cc43e893a5a3f1175936ad21a10e4d8939ac13c939ce3b1f759c56621b271ee9b25aa513620c43c9c13ce621cd67175acc9293186bbd42c10ef58858bdc98bbc3f9020fe1fe62510673f9849a1d7113caccfa232eb1eee3232237491ee837194925aa4d6ddf0d508b89f24da333106b2a2513e8f2a10549d506262752687ba6c20d0f193cc455acd))
(branch 92
(branch 60
(block 8 7 10 0x3d449c148e99b191113893612b191ee9b66873c64739fcc30920a2a2f71ee738690f9688d2069b0931ce1a45489031679690d4b527273fbec1d88d0ae713983ac9e830eb279de29b4f469cd9a05d1a9c42e90323a86d44e28320a3be1e3be4e24b0575accfe7d2064d84b4aa23b0336d450640c40e46430713e82189cda83cb84b4fe831198ac3eb60ea4680fd62613e91d262469b1064dd2c48e4acd24a24b5f918e57dc0dee8b)
(branch 65
(block 7 6 9 0x3edee4f07dbdc9ea91d63ec9b7b8eb39c1f6128d0e784a6d9a0553dd1e6121e7bbed52730c2142394a27d0a2299b54a2a2afc0c2591d3ed8c84a1e1f60671739fc10dd6234753f819a5554bdd1e0ae731ee2c487a06513f9b54a8b)
(block 8 7 15 0x911fcb324a8483ec76060bf1b23284c3e3e1f49b0e28794cfe7310f498e71cf232fa96893ba498bce9b0f398939458199c258ae3cc5e39d2223f1124e7b97d527321e9387fa587f1e72705c65a868c184e5c9a2a51ef73994df61267f0a239d9a4c545489ccfa2cf4b26c8a87f33840646f739d043f90f7bbec0e267499033cc299312f8861f6b079c544dc0cce0f362c54da3dc530f77997ce6a545a341cecd398394c2a53f872a3a24f052a9051278fb94c27fa087516639d1e49c91bdca63e9cc629ee938fa404e7309fe4a40c24e5aa912721f4b2984349b2d0f786d2c2ce1a7d388b324cc27f2321cb27a692343cb594152c9e5a43c7d4acad8e7a8a461a737d84304304f8cb94fa6111a47852ca6819fcf7269c487852c3d261f447646439eb4112396a1afb7b9cd16a1)))
(branch 96
(block 7 7 12 0x9126c9681cd2593cb5f25944b8613f8a5d7cc939cf5fa25a7ea84508f780c95de10e6b2024a8359fc938be4a9cdf604d819ad168d035984fe12afb1f222ec68f8bc73a1ce6a10be02d399844a9f30935a5d8aa51924b9ce2546492f0d1cefd43936093a5c6464c9c7388e91f41d2e330921a77a65d6b3)
(branch 98
(block 8 7 12 0x40cce11e5139b249690e398f93e873a5a5c7a94a09b3584dc8ce7575082854b4b4ba2c3988711f3ec6c732120a673529151f2a9d063624a4345414cba1844743d064e7f6484ac24a8889a087128a8e934388891c6a280bf6127d212874bacc7d898bf4fb3988d8c2f92c617c6b26e0624c6b26cfe21e9399c88bdc939194467a466a25139bec3d4d64d8ad0f598944e699648a5a6c7e9719684d3f4e6fb0449ad412463a247577aa2d4217c7aa2d191ea09a3a9ad324312639d2d2ea9)
(branch 100
(branch 89
(block 8 6 11 0x3bc405de43e12671d63bdc6731062131927893c7c8fbac24e82556131b3384f39a14878214ceefa092f4c83ebf449919359c6129724e46c779f23e6bf27308759c430a9496a1a25b4129a5612434a50a658d4a13c254762739c9df624a430a625cba10c419747e46cfd24a05f06a10da475caa5288e47e8358614393472a3649df6fd5091b425255293c278c240458bf51d2284299c971e4ba20ca117187887c763685236425d74b0ba30a5c7e1e40f48214cc20a661508b51143d04fa7f)
(block 8 9 14 0x495090a60ec5f39bec92a1202e737de3c284c20be95524fa1426102efb1030b9f6d614c509843f6d27dc7d048490f0eb27886473ec7412a7f1f4d6254428faa1399743f8c22547ab2e121ac52ca67f1193f542737d88499d271426b0ce9b1c6733e92c868fd0ff0d7d8790fa4554a7f9287eb2e124f4fd26c3ea849692d84a56824523638e061b53d232fd0558ebd68207d7aa4c3f9cf1b07d71c0e4a119929eee31eacb8488340c508f7719cc0c2a1529fdf63f1c638ce646c8dbd4fe5253192841c0c0aa71509967f08ad25514d885509cdf62a29b1ea3fb2e12510ef3c9522969722246ce63bd3b2513a136791271b43ce64bd3cfa10e6709a234ce7b9cc9d7d9414b496cc4758971d6a94be631512e25e630d14b4bc0532ad))
(block 8 7 12 0x39c495ce9b09b8a84f8684dc3441883399f48ba7846606e792ab47e8739f461868fd0c30d232878738d9f4ada2e9e0feef3d64aa10f23bd1f87919286362328323e1deeb399273fa864a1fd011fa8307f2692d0ae339e52a20493a1e7f3ea5e12b31264361e42519116ef419253f4465fa8b508939c6790a55084551a9387a2c49d9a24c7d8f5a08fb49c9de60c293a5a5d5a04749c3c02d1f6f593a74fa0938ee130f6690624acd509fc4a81d9fc3fd2d0e24c2868a1ad2a424e2fd088d064e87bbc0e2ab810ca26ba0c9d3a335427f3ea5d66cb))))))
(branch 89
(branch 75
(block 8 7 13 0xb52d6498319cc05765d8cfa933fcbc27b635a896bd682ef23a45e5a40445d5b2d16b2777838871a49f52648c7990e55e2f2d0b543c9c60e4603f7ec8c5aa2f2d6492d1491f96da894924d06ed8ed3c91a4e49cf35a91576d7c54ce6212c9199e624e202fd849f5272f3fd2c96811764cb706ef358a893c7113212d88d556aef49893d7d1712aaf9df2d10e1df2d8b84acbe12c93fbaca58ed16a4f5dacdaf8a09da325fa629cc4f5dacd0edaf8ed18b09bfbac7e2f5092625d13127884b145fdde4f328ec27b294c4762ab69b8931256ae07384ca69f83439091de1d64f3f9f498a32808ef119a09db3775a1d270f)
(block 8 8 12 0x45c8bb24bf8c922e8527ab4d3e46326971b19214ab591c9c445daa7c3c18b45338b8dcca5dac3962b5f278afd0498aa453c86dcc9e54e83518787f4dc7195f0f564a967f23c6c648b515f8d95f4465ac9238932972d41bac939315a9da1e42db7b96e0e9e58c79aa449ec658d298da15270f77a1c3142e34162b9c265cf51398769735f153208831ba1d26155a9a3f872a74f1f23e68214b6347d2914af97d8296520b15cdc65a8376d7c424e72f3f94b21e6484741825f1984a14ce212b90833eb04ef2a49e9308bd14ce13e1a2135528a45e971d398424a927d2d92454516325493c57cc5a299dce2a484d2e1f1f09342401fcf57286bb6be8387897c943bd060e627a5c5c5292b09649fdd68f))
(block 8 10 14 0x58bcd051e617ca5a525741ad44194f0f29495e1e0f5a090d4c612c9129af8f54365efb041c26630f12593879d7c2ba0d36b508331925131b8c3ec657cfb7a8a110650ca4938938fc6a7938ae5ee930b57c85aa15de0569cc8e52df6ff93823ad43fd3c809273255a2156aef7b91f04f41a6ecd2c74b4da1c498e61327324d220e74b528f74d92d1ee3dec656cf7798f316779c9c52849eaa712a6a939848aa49f4b49cbc52c88cb5ee09ed8d27410f349bb64eef07311d39bdc3ee1a93a58e5126f979c3d5a14a548a927a4c3348ea865a21b51849fc425e61fd630a576a4cb394949bce5e44488a748c8a1a0cb5df2709393a524a44b4949fcaf1da7850a94292a18ebce5e44452c75def708179838c34fe24f0d3e8ef142f31113bd02836687d1dea152c3d6a97))))))))
(branch 112
(branch 124
(branch 95
(block 8 7 12 0x27a86c741c54223a9762b1c4de6223e9f828b9856a0ec729041926adc0cdc62a53098e8a1534c52b41636384a5e4a5269723a8fd2e1b0f1424961a24ac17289f126a1628a0917255682c4a6b308e9c553aba6e9306e13749dae3aa091d0c146c3612116ad2931d1534754256c0472c7e4a73a58f54147287556c948fa6209f39c064b4d1164a64b1d54c6c928fb495ea46c949254f9258ebd4499250e7498e84bbfe7ae5508e52530927b2523a2844fe364b4d6288dc1463a57252123fcf46281eb6346ac487a84fe1e52f0d4c83e9494fc9414582a5424e6e94b15673d24a4684b8913fa55670d6091b0b194a1a9713d435f613e03b9b9bd2646e9b1d5a8869bc9f0de141b2e058293929cd5b27)
(branch 99
(block 7 6 11 0x10313f27093a590d4c945928970858ed15031cb2753ac414e858e925555faa910346c29536459fcae22cde11a5395e3e0aaa9d06fd21a38c549fca77eb2c8694ec5afc8c3f4555faa12130d5887ed555262c3c496724764e43427e825b54ac5608bc943250a3539258dbd55305)
(branch 96
(block 7 8 10 0x3f47e827e4eb382cf43f449dfab382859d2c59c756b251434a9c612a1950b0f658244934ab2d4604fbee4f0524e257278287d4ba55670d21e23c3f849d3e3a4351d93a5d66105a0d7c72a3a9723d46434a311d49d470521a8ea5c1f70552a34496da8ead53ec521a504de4a446d268b1fb4187893c945449f93c35f6137499374fc9453ca79bd2620c1ce6e4ea4d9e4fc756aad)
(branch 98
(block 8 7 12 0x21e1fefb51a5c49e4a4b93222c7323b371270d8784364f257da7c276be23b372552e1cb3149481a1e0ea92ab4435508fd542651b4d98a0a46c4299c8ba1925214fa4d4fad424ec2073afc051e09da0c9c3fc143eec23987f26e678d946b54f891c248487f91d2c4a4fa27d2a27e6e212b577c9d2eb306f236be23e47ea70512f8ecdc9e95fa29259bc8dee04ea7e6e7dbcc476f225c7fafc8c395320de8120a5aa7cfeb30ad7fa4c7991d46926a3939513ec9bc8e06a7)
(block 8 7 12 0x49413c20c9e8592a8c86c3c39a06fb02b636729be4a7dacc10fb58518e68da6ab66224f297a89b8b34de36ad1379387b9ca374082cdcb4b8dd364a09d3eacc4f87514d9ba7546a12362aa46ef2938791b3dc4ea1e28c34a4def819bab63ab510d87886bed4e1330f12786bed5a2544fab56a4244f4ff230fb2d612a314e678b54f429e0b0d3f94507dcf48ec34fe8116a9f4bc9c12a9f5ac6d66cd21215e4648c9793e67d2d4613e27c91a54fea18d87dc244fa471b1317e97f33c3ecae49a7e1b0f58848e96fd09f50c6c3ed2653c7dc353e4752923a86a52934bc3d5acb)))))
(branch 88
(branch 95
(branch 117
(block 8 7 11 0x574690aa711dab827d6cd653a2c2b9163b48ec244addb154798c4548ede4d60a8c3e3a3962b5ba094549c435ca1c4c1aa82a92d1e7f0bb5b769cc7fa1a4dc8cd868a10d72a565d212918a872bfe4e424a59450ff4b8fc342b945569374261b1d0993b66247d314261b15b990d08584ca45393776c6425e1a214538b52ba5cba4dc84c35231d2624a531bd8a0cc4535da4c5330d10986916339f4ba2330948c56c6830bd39682296c1264bd0e2e58483292a0ae6b4ba0c8fa3c2551e28495869fddab3)
(branch 141
(block 6 6 8 0x4f44f93d2833172c5456842a4c45ab43f8a945ad63a33c932468ea1e7f86bbc0ad479ccd649c8bb1d262527f9191f08ba3e3a7f0fe474e522e3563a4e96f5)
(branch 135
(block 7 7 9 0x2d4b922c2527f24e9384c34163679cc49dca9386bec8a8ad08556d263a2ab1322a2b89b97527632ea8f88ada44dcf25749d4e3222a18257b19fc4a95a73175a49492a6b1c669a5d1493f8ba983498fdee1aed)
(branch 147
(block 8 7 14 0xad15abd05f1153946e2f8b526ff04c92c635387787aadd064b15a8e8ed5b98cd617c2f9eb5f2125ebfd266523a23b637a84991a5923a215caa10ed076de64659d56f62dc84982912131da586318249d4ec6658685b98c3952a830e5afa4d727f21a21b6337884b9429c429aec70d4190d1633961a9309342a3b7908eb9418e3a5542d0447d06b1c95ea12e25dca6318224b4172a4c24c9e12ec60676337a0c3184b13c24b55b19bd077b76b1c9e93d8a84ad8e1a39427ec62444a90ae53f9270d7d91d23b2903fd8ea294bec56825571a6a162a2b54911f42b963a1749bc74ab410790f3537289f0e54998e93257a8728ad4b89360c3417d0657c7f2d66b4b87db94b4ab626f2bb19bc435ca1ca3756d7d265d0454e26b4b8950fe9741dedda73)
(block 6 6 9 0xed3fc72923474ca48d2b0d2323961a20ca726e937f9411db317ac54129b1a5e1a25472a5dda21b55262aa9c492a3247c304af5310631b96f6ed051ab82363b412835545892a828572bd62ac7)))))
(branch 125
(block 8 8 12 0x12f670a4c354f5f0f39e8ad29a978c898a336587da429cfe2930d7f9193f494949c0c361e50cb2a7afd24f4d1c693c961363282989371ca496930dc0876c66d247d253fc14f27496cb0d84d2c1cb237e84abf652394fd8487e9fccf07f3e93a9515a33dfaf511ae586d442062c7255ea8d1e2846688360ab48ca4eb34b83fde72711e7f8f73cc8f8b992b96961e642a8c8693d7fa5e4ebd1ee1f43f70b394190d56b354e09e833dd0f6797419ef5949498494b072d56a2554e5acc9c25d7a2f4b3290a74690f03eb2d3217b7160c9eab49868ed0a6c9c08553de64f4baa865c3eeb0d8ca448f8fd94865142fd9c9173947ece60624afd2330315f2c76792bde961669713a3f42cec70d2b64942bc34f2a365a7c21affb19ca3f471973257ba9e4f61)
(branch 135
(block 7 8 10 0x9510d41b34868f766adc20d162659a2656e0fd39c359ead040e62e58e8ef86829a7972c745ea6315a0812a731e51e12b1f095a4aa21e48aa3e9b0d41b1ddab909f569318a8a115b45ab424e130d7785052ac7115a0cc412ac7adc35facb)
(branch 140
(block 8 8 13 0x236ad2374529629232cc110acdaac264f0d27213d5564f090a7a0a35971529629c526c653a7e4e183272d440ca731e9e8f84bc9e5ebd8e859a069518f712d429c45a0d72bd8abcc5e435ad45550a2aae333c248490d21b0953af4c1938cf24c5aa4a678dbbc555398a91f1e659d7c65c269629c37ae46395553837a9e5e77d8c29d9663c264e0b2b2c4aa3d1b3916ead8dbb423d5a24eb32b61a24ebca9c11e8b41828e8a978bab423e8a25c8fa3dda106672e2057419961a7953acd9aeb)
(branch 145
(block 8 6 15 0xef3d56e9b127949c6a723a2b6fd6593621a7e893bd59ecb10d21afd8bab54604ab1e62fd4248f9de28c1c4a297259338bd3e8d4b18a9a790cde3d45a964a967c746384f6befda588e9e50993a070d53a345982ca871d1c622ca32ba0d4e28c86886c9f0a15f15eab2724b1b3e9fd9622c86a9c418fd259f47b883494495067d7e9bc1fde622c92aaa71a0dfb4f0b78ec7d8e236ef0b3c94496927d8ebdc26e9610d98a52830d78b81a4ef567a84769ea21b79031dcb317e8c786bb5093785c4435667f27a63a9e96fd14e3fc0e9e3d4a2c74608cd1ac47682b337c9dde97)
(block 7 7 11 0x12728c24b1d4184552c92c9d46cf24a42a1a4a52524b4d10b1d10a40d4e8bc35ea1068553c49d269f2aae310d255268b9290854fa54fa1293e85d28ea30d2a2e553bd5fac712514a929b5fa2d3310ca46d0b498e83e92547994275060fa1ac8a9d568a2a0cba25ca7103418e69f21a161acd0495074b84833d43378e85e91b49e6f1d7183985c506a151c9c53845a9dca0faa11fea741d2deab5))))))
(branch 79
(branch 98
(branch 82
(block 7 6 11 0x2734f0da29d2b410a6c55e64243394e1ce13537fc648ac3c93a1214593cf632fb0d6368fe3ec8cb348cc0ca6a062071b569b51610f5b94c2366d56a2ce6a113a518a32b4e63fb244aa624544f5830993884bfc28b279ebee3297)
(branch 71
(block 7 6 12 0x14ba6c14172b3d36831517e54d432511643c8cb247b8f3879bc8aa368ba093d84e143de7a3248d8adc44c92629cd619246a9c7b8bf8dc94ce2fc8194ea145a04274d62343794e932ccce0c28d325460ff11f37bde0a2640fa67a69bc5c9828d8ad04669190968d9ec24369925097f2539a54aba06878a1a84bf458425935751881a9d8f0d)
(branch 38
(branch 170
(block 7 5 11 0x7a87d53484a362a202a1037c9d0939afe3a454ad05582d342860acd24e84850bcd8e71c770a5910a274d611b2722251206414fb93d6459c04fe18325398a708d5390cc145a0482a2a06f8a90e9a0ff5aa1260c551a2726f4e8b566a542d53a3fc2454e9d202206a7889798adb51a24b0117e5a81c56b27496a71117953c569ae5)
(branch 192
(block 7 6 10 0x10d14122c644e5c6598f72ce561f72786c141cc7d8814a9fc3fa8d6620433a4486a067f53b2420b41a6866c1492c36b23dc489ac7da2e861cc45ab4b980a8488a2a272cd828950ff2831f21e58e4f2b3fc169a28c8ba19412c32504abde0a5062b4d3ead445966237413ec49c63a4f8335ab76311f93acce6bf)
(block 8 8 12 0x5069b272823ed5b93e348ea4b092822838dac8ff2fd0fa6c5481a9a49ca0c3f1a495418493743c82d64c38a39ba1f4d08edc6fa17f672f371a6d062b5723a476da2a6f7a69032a71f2061cea6f7c690d8488d1930316af38ad2c82a1a10d39c7c2965c56b7988c9e9a15b87c247b927b8d063b510f7a590d2ce4e24f4114f090f7a5919818399470d93bed1a2154349c2b4e63fbec214860ad7b9bce7375090911ae50730fea3938ec54e4e6719a19d0b435a8910b3b3c7cc75fd1443cfe13a27453a5992435f67f5987f137799c6f731d36236b50fe63c54af9f70318e2d44651afb2fcce21afb3fc9cd618e4561ef323287c0d16284c92d4938495ef3750842ab5921663fc9d6a6f11da88ada08f31e6b5a6c3c43c56bdc2e2cccefb03ee3f2759afce76b)))
(block 8 7 12 0xe31c66b0bf379272fcd6c71260c128a44d63dd0324cbe97236136855a8b5668b32153a21e9b13a63a9c465268185aa4e2ab94699c358fb1ac4e9921930d7dacc7d8fb5989d5aa4e4e0fb71bdc86c3d367f206878f3638938da2c2d48cab4818a763a344295a1fcb51375a88ab1d4e6722d1b852c86097c7f05f939c629d8e670a15386f0698a99d6acd2221f72782a752a1155187f0fe93938bf0e21c4a2a70bf53d358e8d0b54690f8f838ad416b619ec264e9d728204863f95c7f85923a712b91d3fcbe930ff06f3e96417d6a81498ef19a212fb07d38ad53ab33fc9c4987da982547d5aa4d3b0f22a9384da9cde0a735c9d3a465c703081a5ca15b84294503142f353b1c1755))))
(branch 189
(branch 146
(block 7 7 10 0x3dd011662cd4e28c5cbace318ea741c648d898cddee1ac8304f8facdd6106eb1034b11b3dddf3766ad4ab88ed2d391663ae72a7a48c72371f24ea7a9c148d8fe31c4795f8dace3e2aeef7183f4fac753b24938678d859bacae22cc753882bd4514514e74b59bae3ebf)
(branch 132
(block 6 6 9 0x3344759aa107307159a85cabf11d8091d0fe39b943bcb36688dbae2a959eb24394b58ec3c515d638cfa1074d30454d55388eb33c7fafe9ab58a8a2c741f4ce17f1b38cf5ca1de6706777acd9b19)
(branch 167
(block 5 5 9 0x11923f5529631ea2fd02a6a2a5b263a1cb018cc0c3f8f38fc3c478ad8190319247e0ae32f9ff1b)
(block 8 7 12 0x545391eb1523e2e5d64f48ad34fb191ea2fc8f966eb23a2e41c5d6b38ad36327923e3d62a22b453fc3fee31f8c90f3ac719bc7a9e63b551153962211f39afc1fe3eb98291f4545c63f191c638d92b9c76aa26e3063f0517230663150c93ec654a1ea85444668e38ea8a2fccfa6c647a90f3363a5b5850fb718acc4f21ef011ef052aa325059e8f59c91f808b50cd63b2663150c782885668528e35ac56e208b3ead4939d7054087d16b3d31dcb19103aa8a2c66c63aee649c56c0c75ae7052069398f1941821506f79bc754f790c9598fd0bf8dbd662192ad15ae58883d49559b262a106c72fc2ce2a18e8352c63cde3ac90b92cdd610a8381c654e46c4f55a0e6ad72c449e945053b2db43054a19f8326ea7b2cf5cb1911f5c8e33cc38eaaa69f41c566eb8c86858dabd96631526e7185c9bc20d66eb2627d3cc756b6b))))
(branch 33
(branch 60
(block 8 6 11 0x21a951124abf46684eb360214ecd0a786a75120f365b9542b7086c9d2e3046589560b945bb363224e972365064e9d0fd4ab043ad4e92b360a334338f524e974c9f443532455410519bc8f251a840d34cd33a5592b316e19629f0d1b47d41b963240c1831d1974d72d061e10d51c9c5b44687d1ad368249e4acb12a22d1ac182ae43be3a729ea22a3ae4a9523646e2a21606f564817e2a3dd258eae58224a850b24ca844953246475a232542a559ab5)
(branch 126
(block 7 6 11 0x494cb16ec7032d274f26212b9ba4d974156c3c07db2d263a13acb0b360a543f9c623b5563a8682525670e666acc60ace1832759a0c6388d9fd66a192c140faa73388960851b3443425c674087f12e9986d964e1ccaf9fe367d598a72aa7ad0460946435412bf498dc955ac9)
(branch 38
(branch 181
(block 7 7 9 0x72b0445ae41cd5a2b5828322a236e5568cd2b5070f1725b886d548686d5c95ae5878c70ad8ebde6ea12065c8b92f8e611a5cc643ad672508d5cc558211988d14889318adf456945889d59ab522a49515938f54567a11b98bd50d152236f55ac551a1c6992b44e9c63f22a538f55687f599be9a2ccc114e92ab63ac9)
(branch 192
(block 7 6 10 0xb34ac942cd822547d5cd046695a12ac10e6ad8c866acc59b060a831722161a2dc2e4c779b2dca0e725568ad1d6b366a845995a0a172c7515a087292ab384b244668a4445cc65ca21f2b0e37bc7e0a305190c14aae62a38e4ab5)
(block 8 7 13 0x4545691f5cc44b1a8b19115af88aaa31128aad9b91522b37163a2c64afc170e32482c4464c5440c6696414a694b5467b110a2ab4e7191667f860cc573155ade40e74b18f8d938c1182c91c6b58a856d9c53a6ea11c6b5a2c945c8b328e4e2e61e2cc4ea0c8a8e58c8b982a34818b982846ae62ab56088ed34928ff72e343963b51166719277fc5593410c75098287843696b36492511fa5acc92b8d6b090a74e893b35662cd823348eab4255823fd5b1916e60c150643cc711d0e68b56b051a0e675accb70e579b1d4231c56c0c7aa3a1fee58ad04758ad609cb250cd14639a55670964859bac4561f372227aa74232ad75bfc81b8d6b55)))
(branch 170
(block 8 7 14 0x182851d620d82950677a8956088aa556a8d14e14e424d612cde510c9539ca6944859c14a72d52a9d065a256e3ac19d2b2513b095981a4ce8aa556acd2322d51981839c34888a31ce1ac91256088353c664e1cd191330d87ab4234b238cd229c8325c8b1c667428950ad8ca2c82a64b53a8ad43c5685f19d4193a12c90ff56ad4fa1644ea145688d2c9ac2c8e315a3d4189d1eb0d429a4435054c8a1849155a9d44243d09087ab4fa5f0eb49e0a47c4ac55926b14e2b4b34b84ac549bc9d9267ac856a4c25d3219b198483ae3aad5a9d420d4e20e1e0b33fa0dd6691364dc975999c76142c73ae4a2cc3a8e3434cd4291aa116a4ea1a3a89708519d9ab534a542164e4361e23a9d38e06ad0ad598eb1672715b036491543d9645527639f4de0b)
(block 7 7 11 0x4ac86c9c1ad8e39c6c8a911115b8c6e6e46c609724f52556c445cc5696b522a40c454be733793d888299671b3fc40d5a40d4f0da589295986c9ca487386c6c5961b159b8f524f2508fd9e9a4c471d9d1b15a0b248d927568338c146a562a2b41ad5a732e5ca1d640dca4f0952154f27868ad26e3ad677116e9ed8c5b8cf0166c648f8b944662262b98a85ca0c49bbc41c0e1b0f)))))
(branch 72
(block 8 6 11 0x4142848e9f440cce49a354ef507e84364e937da8d96c114e718e31970f3c8cb4b8e30fa849cc46dc6cb50adc6683390d60c9df61f67f1cd42095204fe254cf39d2c1ce3651cdc4364efb64818273a5cbc64884b24fb1d0956082b9f43fa5502182fb0c93882b9c52b0986c9d2eb31161ea5711a3e9ac72c240e2869ae4efb1155642ba14fa435f7533983d41ce7a8eb94e2a14987346c304ae0e214309269b4389f4e6e5093c7cc1338fb23f0939a5566bf)
(branch 176
(branch 146
(block 7 7 12 0x2031b256414fb24f5bb187dc2567a592b20a7dab7630739396316a47cf2e5a9acf4b36d349591e18305116a1152b5528f50a33247a3256aa53e9374142968aa928a515028dc9c8fabe506ce16b09a9d2c9b3d1827d85f9cc47d7eeb4ac343c875295821e42cd2ac1828599fcb2b1d42394a921454982a564bf464865c156e204339e4338f28907328d9295285664648d9eee307d51acd6acd)
(block 8 8 13 0x3f484bac514aaadae54365f110649e40693face0a9d0c14c872cf5936b0fe4e8524fae5648975f84eacd82fb86850d34b2bf41fccd5a8e516a954ecf417ee57d83f8735fd545f83facd92e59ec36132705157f5528b411094347f59d2dd61c7450f57d81cdf75382a7393105509671017290182d4d074b7b85321aeb1ee434759fd674b082ae4a0afea64345fbd482bed667393c7c2e60a5a5010efa5c34b5b583f66e5350d64cc482ce69e0fe4f64f4b848990cb14a7d9ea8454c0407f52acd92fd23e1e4bf80a7a1674ba4c16831b1272b6b5b58b1c9c4491f26db5ca4e43fe9e536831b1f6a08a7506a72782853d094ab24388cb5b839bec2cdcb09093d0e131f5fa8424efb728ff4ab061b19))
(branch 168
(block 7 6 10 0x13d10d758734361f2b21e8496a2734f82905426a6416831b1c621ab3758eb1ea5060b1b3390d54ceb38c75accfe1ef4121a50636b338c5fa1f5339c7c3f4fe3252e3d4648975bbf4ad256b89be8238c5fbad0353886b96121e56b1d)
(branch 156
(block 6 7 9 0x8dc948d90741125b3bdcaba9a2af25be9418d872c6446e9a2cd9b058091d2a72571de47e8e58c8b58e94b08ca3d5ab91eee392d94af892925af9cc7a9fd4a43eab1f)
(block 8 7 12 0x2db419e9bc23a9bb2c3c869492b3659b84de7b4118392979082d266f3da09be3781149556f221b2b14d8c853dfeab1d10d95c96ca302888cd92ad486b044bafe7b092d6496da476ca5049ecac86a021cb3da0c7446e6e46cdf25c090d282aac74aac9613570ae4ddee283259e830f373ed26ca3f453b348ea748fbfc92925a68535e67b1b1d64767a1d71d1834ac96cb0d8491f4948fbfc92a3216b1db88b5c76933708fd06da5067a2fd3da49253fcafd070b1b23a1ca3ee4b090934a95556c66ca2ce3f0dc0d2c43c82c6e8239612105a0c6c2d737a488fa6c75ee534f5414878e381941426368895556c76f233482c6416b4db8931728fd14e8f183a5cde931db289bd2c7191f1d105126bf378ab9cca314653a5c6e7b69))))))))
(branch 142
(branch 70
(branch 103
(block 7 6 10 0x7eb0424ce63b4fd519171365549b91bb58253c40deb1764ab491891a1491bd69e4662e514609e44563681c4c8ca3ddab911b779ea5247927a5c68a3c97486913a4aab0f76afc06b54a4ca35693a2e4819caa73c820d730317256c6e26b5)
(branch 55
(block 8 7 12 0xa9060a1b0f56a5c38e9e45cad1ee9b32c6589b86862bddc74f4b871c5471a12bd0f738ef640cf762d3d1ea312612685479170e66587347a4d4211e2734f2fb146591923d8ac151846ea3171317e9eacb21e1268547ae552c707322c3f91b918f549d2d275088b2962970d39a4c1830d49c9d5a44c1ae368b0857589193a0d52bf1195e97e32d8a3bcc5478bd17991b153a53d2722ea78a7bf51ea30b199d7eeb2962624c6934ba7bde6e3241f5ee66ad45160658c8c9f64ebd718eb0bf75d2ca894d15577c2458d7f51bc919314bfa2c9c29f1962993038688f89c98d8af75c849ec6bf29a2971726ea92fd432f20622e85418a34dcc1d2c564e482d443160620e967d2aa3de0aa9bdd3d8ea7)
(branch 43
(block 7 6 12 0x1273bc86c3d5a972461c65f1ef2f4b852e9f1947a8c97a3e2a4459fd1f918a90f7459dab987b1c2f444502c512f9b9e56a0eb47e1c93cdc153bcc9e5e2f5de3151e972064790197875a0e3f4b8c862c0d1f2c6ef91a9c2d4e61e4b5498a2a9e1252c54bb58e424a890da4a262971954472d24baed87856a4e3612e16a76d2d06ad11e5a8ad76aa4b995541a9dd6bf)
(block 8 6 15 0x296458bf5a847a8cbf848c72fd4e0a3a59f432d5a31d721425308b509cd7e196ad18eb90a129845a84e6bfd3865ab48cae4a5a26bfb2bb41cd7f0912e1cc7f5fad452dee18ef30ce7e8c547a8d2e14d7ea7258a914254b1c7588f8baed2b7633995389afc6388697cf721a7f4b9093b51ea318e49d7e12f278c81fea68698e1e50947a8e964554b28af79ba9c6649d1922b370c754a325fdac49e32878a2bad0f5f853c650f1432ea26bfb585cc650f21a89afecaed1491df0d8ca1f0931cbc2965f0ff2f1c6314e3258e397a3d46284628e34bc62a3d82a3172415eaa9638eb40d7307ab1d9207fabd3e0a18a8f4e477d16329712fa2cdc17d422a2fd47963317035ae5e8fd2d4e21aa2a4c55e2ac708f1fce62a2f5296ad49c6d7f17))))
(branch 91
(branch 52
(block 7 7 10 0xcf1724db1c67c0c0ad48946ed67c9c47827a75360ad39a6c22d367d2a5070f29e166bd2b6320fe54b2c219eead87a5c06f39916a98d85c95a55552ed878a725c0ca1fce7534bbb64e2a4ad98c569cc39480a5cfeb375afc8c9ea62889aa4628bf20ea62fe52a74583594b2ba0c1fc6b2e9cc7bab52e2f4ad06b4587140b153a1ee22d8a38c87cdd7a7d05787afd36b5)
(branch 43
(block 8 6 13 0x1c64db1c67c0c244a376a3f2711e26c458c1116ad4d9f4988adaaaa5070f0fda7875d14e38c8a0b2c3b55a62bde1e9718a4ddda40d4e5444dd0b1b12353a8303808569cacb063d2ece1fec624f639bc9451a9c87bb55223f2746c2e285396830f13621a831070f3fb3cb187aa0d09488a9394729147a97682c73ea845095a3dc75ab45d1dea1b168a25c8c9f5c629c4dd0aa91c626d8a7d0ad2f53a1decf9b89728c7d719d4508f53e903284861164b9f58a81aa842a8c3154645a9c518faa13c84bc9c67c0c2758a43dee315ea7d21eeb08b33d5aa994ad421b0976a362961cea625349b189712e732ea26ed878a91457691984a5c395527f29dd6bf)
(branch 34
(branch 55
(branch 181
(block 6 5 10 0x1271df450f5a5845ab4a1548c575ad429dd68191f93c647b8f71674b0b33fc6e9f0523e3ce8226ec57584ba6c1fd0a8311bb19e7090f740f0a46e93413e9512b48fcc48dd25530f1661fe362ce4ebf)
(branch 178
(block 6 6 10 0x91274650ed4bc64a7c142ce6e8784bacddeeb24e38c40d9f4b1da3b59f278c91b14e7bd2e0a2b4aa8a1a4c244b8f3a5d3e1e7d12e40e3246e0b0114e8d839d8e4ebf)
(block 8 7 12 0x79554ad879293555ade4ad945b3c94a487bd26c62d2526f323466cf09101b4aab4f2aa58d7e4ad5b59c6297e791eeada9ef256d6730363928bfda443ef638e936323e5fd9e1246e9fa728a87a962aa43eff5126f4b089cf6f61fb4b0ff1b8bd3ed225e5269ef726ea4a1b0f0a8dfef327ad95512e5061f9714db9887d2497d16f243ccf25633e92a1426ab872aa3bcb315a40d42912a37ba28ef71dfec64e5271192b755504fa50552c72130d1058a9179c8a09f64ee3b3e248791b2363caab7917e87d44a8871c15ee1c6a38dd3ed21c653e0af7173a8949506d30fad871c148c8cfaac0c4b84bc64fa4155327b39512ea56c639aed25989baad1451c6c77b8ec78f)))
(branch 49
(block 6 6 9 0x13651893d6d2f191374b9ee8dbbc545017b8a5b1c1c6f7919fd4252ca5b1d071f2360ff1b31cfa46c8fc36122b5db0f12e25c739b9725150f1428f94f4b2ca14f6b2ec9e1abf)
(branch 46
(branch 181
(block 6 5 9 0x39afc43cfe9d2845f8d62fd161fd06a707f1ac6e0c71b9acfa20cbe17d0f212bf39a5c43cbf3f865c3c29afd16284a74189c1970f3f887ad453afd161cc3fa9ca14194b2fc3990d41c3d2e3f)
(branch 169
(block 8 6 12 0x1492fc115bd915c3da69b3714620c8b53c6428506315170f0835f8bf9b87314e838c8831fe1fa70e614e56ad4bf4585191d060d6bf17f0f3feb4938bfd4454ce61e1daa7c3eea21e7f0bf8c8c79b9ac5f8ad2cd222d53a1e52e73b18ad292bf0832a8359cd7f411424bc66ce116553f425ce6262a7285067906b20d0a63c4ed23f1272a29cc3ef22730fba83dd064bbbc53afc1ce82879fec617f850716290f3e97ee516650850a16267ed26d24b)
(block 8 7 11 0x5cccbd6c8dd8c8c90620d424d3f429d8a0f4539645aa0c508a1928fd02262bf729e443ec646483106a1268a7a5dfa2fc86a9c245025c98e8310f7ba3e731662cca7628b55f9fcf3a72f225679a88f71171ba788191c71a5ece1ac779cec60bfa2a6eeb20af7163a0c3eb65e43cd4431dee28e374f28a5050fa88a2d049cc3ef220af743ed35b10614683239454bd8c9646c4e61e1e513b4d6c285062fd2f670bf0dcd620c5fa5ce7631fe3c1eea89e6f243517ba949604a691771ce44e48fd058f4bb38928a1a4c6c399422b4a141850d24286374dc0934fd2a217250d064a282a2d6e3279b184653d8b8fda7d2c50a32c70fa6288350c26d389)))
(branch 64
(block 7 6 11 0x3f94c25ca16397c4f43ed55650e635dac7a2ab153a93c2d454b34ca43d1f8a94e4313a22c5f4d85a97c2f9952e22c10d165953b148aa061fe1e1fe37131223f8e31fd2e16a14d427f142830fa4e84190d4e8b2a8a106b50a74a8b151208345a9c9b136419233fa864a3f)
(branch 31
(block 6 5 9 0x1f61e4b9cc2d61e4ba0c38d2e142cb142b34e9fc4d8831067f50cac5a9360bf399728b54c544d90f2464baccfe2fc2fa5ce61e51691)
(branch 37
(block 8 7 10 0x4349752c43517ba9552730f16b27bcd6c4d83dddf454b82cd54c5122a13fd8c514a7d557a72da419f5108b8d9ef4fb48a8b147ba5ec65144352351272a2a1f7926ea7a2f691458bd8eb78f2965448c89153e1f7517e939511d73987de6b6116c51de7ba5c106bfa5883879fec6232284b5a4cbc3e89b62c3c44ddabfb4d4c2f97e3943295b49bc90f07f0fa8387a5c524fb4ba789ca6c95a864a0cf869c71907348c3e1365)
(block 8 7 11 0x16955489caca2aab1516a8c872c64b5a488fc657ba290f1275fc94b5aaaf459c81a4f55bc8a4c3dee26e3e26e4bbacf71db0fade3c514ca4e87ba6cbe1669d0a641a84fe127526b6bd263154bdac939497b8e58a8a11ee9b958ef25c568834dc3cbf1c6b55ed944189b3991621e44d7e8b278bf17f0f3f89b10645c4c21f5b4593c2d5361467bded065f122518599953a1224320d427fc4865c3c89afc4d97c4587d4e883509fed620c3f9067d1394d92b50c94418a187c244589b5fad6ca27)))))))
(branch 46
(branch 55
(branch 181
(block 6 6 10 0x56a4423d3b0509121682971ea5266e3f4545fb49829038cc5c50882b3693010b36684b8e54e98c4eacd8aeb14e1fe362ce4ebf141568358a0ab45f79b19054e95b29e6e12e890b9829fd66a9)
(block 8 7 12 0x514f520a87db4153058d91b3ded34f14549e93672822a6d25fd3111ba0cf6a243ca2c147194f19a4d8c58dd629f057b8a4bb4a4d061f5b07ed2696464b59c89bd2c4f62e2d55272d3ed23dc92a73491ee63d2ece45462d442a4bfb96f34516da0a4ab3882a7450c0c82d16f349b18ad2d2a108b56964b38ad17a6e4153aa924a415c65e68b4921e4964f0dade242e6721833da881caf37bd3ed222e6517f411ef4f0f78fd2ece17f9ed443ad7e2a5df45b18a1141a296458e2e45417f8fb1d06cea90eba8c345e64ea0d26b77d11fb98e346e723d4b5a894552c5c901328f5a882d5531b9ed3ed217e5a5eaa2d241ef899e8f78fd2ece26f1519f3d27b51139b3a6f4515a4ddca1daa1a2d26c626eeb16791bdc5a93776c9c508b954c3eb771))
(branch 49
(block 7 6 10 0x4948fce482d1497a7a4f4639ef1fb3d2c5f91e3134921e1caa95fd04fe18b093b5ee11ea12fd4f6303dd4f1f828a9878eb2932914e50c357f5111e11762a5c11eeda1afdd623f237b8bf5ac2fec7251ca9bbb64e15a525375fbb61f5b)
(branch 37
(block 8 7 12 0x43d3b3922f4b14272da4878509c487a4fa32c9438f91763d6c17ea1a285a9ea973687aa748ca45ca274ef28693630b58d860c1541a88cd2367bd3ed2394315cb4517e2152e1ee97398ad1428541d26c617e1cd174bbac47e0af7113a0c3eb78f05aa76720c582a245a98a79a8853d3ed214f4509d3f9b45fb96c658c3968a284e5b4e1443ea30d17ea0d26b77d24e3bc77d0d6a25d43404778c547bae3218aeb878b507f87a5c29ec72721f1f23e53d2d7f531060e6bf478b50893f916bf5383cad54653c1cd7f45043e8363adcdcc74b81ad0aa70f542bb41cd0a41ad54371)
(branch 19
(block 6 5 9 0xa5aa34f0e71f43c7b8e61cd1ea104ea9cfe31516b5053478fe1c516bf0b52f99e334b5538b5508479cc47a2d5a83)
(block 8 8 14 0x8cce447ee74b08dc5ca93969e152a1a5da47b939a491f31e97670cf2c8fe20c50954d61fc3b0e34b8ad478dce7631794373e2c77f38c50c3420d121cd1e1c517a32c90f11ef78f8a913a8b63d6c31672224a3a88798f753d3ed20ff0f2feefb190f2c658d69c28fda4dfeb613a275165a9945a95247e97152123bd2e1cac58c96a49d4b5fd06cf7d236237051cea24150f2367bd3ed224e5160aa0d26ce1064b9ac3bc1ba3d2e73b185f8734bbac47e0af7097419170fade3c5f9412d552116bf2d54e2d54631c2d5065f15223d5a734b83a88f7a8f542bb44b906b511e41a9d437107350850a3e6e0b9479cc47a2e1e1168dc4c47acd7e116a718ea14193120cb349c1b5065f1ea2fd5a17f41509cd2f6b)))))
(branch 58
(block 8 7 13 0xb5285062729d479cc3ad27508730b91d94d3a7f1fa18c82444f766a5c7594b8b8ad292a8a3f050b954c3eda2d4a31125caa62a2130f2d57b7b22a0ff7b1523fa2e1e1530f818c70c67f22e371316a5c442c345ab96da0633fa849b9588b25c519e57ac513a2a5ee40d2e878eb17256c645c9530515a62ad4722a4792d4972789716aa98a828e328313a972d57a430f24dc436a23f461a4c14a28e39cc662e18a970efbaa861246417eea65a85da91)
(branch 55
(branch 28
(block 8 7 14 0x6d3d495a0a87db4116cf87d541c7057b854c145a8c182da6374f145828cf818aaaa64f670b9c15ee5442b6ab695061f5b1422db5136862d15ca2b6a2c14219234108594d55522444b86545ab45060a9d0c65b6ce22ca2aa6aa85a4d8ca0a9e3d6a2166c52071723ea8afdca20b1b0a159afc59bae1a6643d55b6d09d7293db4e069206aad19a85048c667a9494b98c345250a4f51f4eb94509644893a17f41569b70a15a912a2569b4218da8554dac1feaa216322760a08556d26022d4b3304728b386b15d62cd1b123275fd947a832a2ce21344b8fe6550838ad4f215a551b522142bad9c17e54a86eaf5165bf8a2d8d5bb5cdc426aaa49c50b71)
(block 8 8 12 0x6517e47d4f8bb9456e7a426aa21eeba8c3456877a16da2b49d1128553859cc6a110a45ab4cb490fe449372da3dd4f4f1ef1f219372ab0f1ef1f14659d3ef6a916660892c358a286021fc3facd135fd9429d664dc50c358a286021cc46c71d15433715b75a071923e54471c6e9f058b87f29c3fc6c59c9d7e5444ebf4225ea5aab4478e52d42698d428554dac3d6a24654f20b517291b2b6eb2fe1a3dc4959aeb0eb8c8a13349d82c5c8dafe9229eadcdc5096b0f1fa9c848d6d4542c15538f0c515b1715aa94b8c53b452dca1c71b9bc5d422b45090c42b156a18ab30ff1b1493fc9d7f71))
(block 8 9 13 0x29d0f1d648e4a07f7298a42a46127683fb154ea10efa1887aa5da22b6338e2e9715a89872d8c1430d3fd2d8abf09dc0ad22e74110b0517e87da6a220647e4f675ceaa424c714987bdc5fa9ec617e4bbacf7149435db0fad8ad145b3a2c779398c97f1703cb15230909ca14e58ca1e1430d44d7eedb885fab453a84315223153b090a12b6322b4eb878a5c35135fbb6ca181a2cbcef18a4290624f5b38d2f190838fc145687f4b8ad285d62b5530f09bbb62652d8abfb58e422c54c3d0643c598ef62c252e3bc4bbad7ebd)))))))
(branch 73
(branch 43
(block 7 7 9 0xef24ec517240c7bca52e26f4b0e3aac0d4e24ea7040c9d8b5577ad418e40cf247d2e9e02154ebd4bc9ddf1918a129778a4ca682ad4b8a92623c8e5508bcc4e9e76ae58f0f1daa29119b850c36123d58e2d5092922b4a12ea26ed878e508f7ad2c94ab636bf)
(branch 25
(block 8 6 11 0x58c23deb1b14b4b8e331cfe1fc5cb1ca347d3c9b8bf17f378dbbc398b19ce361531b59c25cbfa086072f639bd5c3152e197b1a9d0b27778ad172c78784baccc71463f96762d8e29681e2d2e2f29631dee0c2c781a0c2e58f0fa79bc17ea116642b25ea43c49d72bf24a4647bc94eaa1768b331c81c650f7283de6ea12fc5488dc0e261378dc9486c943d5a2b47a8f756887ab4e7290a4ab61f1b11921f13a490f54ae56acf)
(branch 16
(block 8 7 12 0x25c8f26eef2121dab963c3c76a361cc89bb61ebf071a5c31d2e7f0c7508f564a3e9e29c3fa6f1b7793708553b1c2a2f5a594b56c6d7f17054d5c7b8c77ed2c4b9033958ab50b34de971927a18f03898c14884bd2c71c0d8ac9a7937097b18b52b566c932dde14956856d8e6e9709d1caa15cb1e1e214a107fa58779cd5b1b10a568569cc398a12b7065d768569cddf275f9bc18f873789d31c538b556c0d065f9530b324aad8d9bc172792e856c94b92383fd4d06b50ed39a36bfa5892ab4bf2d47696b270ad6496aa3142c70ed50820d5aa15abde6e212ed40c778b92d4ad76c9e32262f716b0915a2b61a16aad50bb61ecf)
(branch 103
(block 7 6 11 0x52cc7257372070d172868b521a19363c2d54539665c9e48629e277d17e2a5ca2e45c8f79b90d6b7121e27452e4aad648a30faad5a91b14e2e55b038990f13a2972556b2451854ca55ab50a70dead818b58dc4c3693a14e6556a444e43c4e8a5c955ac914e5c8a956ad48d8a70dead81c4c7aa324e8bf56a44a38915a2e4ad878ad5f8569b456aa459b956a5d)
(block 8 7 15 0xa5a5c4b9fc546964dd4b64854b1d068fa78c90b364c6dde434c746d7f1715a62877b156a15a97152c7878ad16641c1465c3c4e8f22b596ef1525a90356c4c84a06146c77288907a7d2cb1453854c158e31e1e32dde2a4b5206ad898ad15a6b4890916b7121281c3428d8ee56289c4b897658cb2e58e778cb878a92d481ab6262b40ed5a59488ad2277121281c345fb958a1519628d8e2ccad1b856c361e24f5532dde1f4b5206ad898ad065569652240c63b941e95a454fa59629471218e46c53c0ea24dc4c5fa97ab8599fc9ba5d3c5a8b346c15b0d59c9d92ef086ab52e2a58f0f2361ccef93afed6232ef08fa5897206c55a94b2376929618f8f8dd048da1b510f7b3ce60b4f09d5c8ad65c3c56afcba6f)))))
(branch 64
(branch 43
(block 8 6 12 0x97334b914ec508dacdde3154e0c581d451f638ed2aa7e8fda58c781d3d2f23053b957211ea307a47dca22caaa75e8c71ca2068b62a9d4230429ee553b145984799449c8226cb284a154ebd4bc644b8a9136b963c3c51862877c2433a1327aa94f94acd2e22c25cfa40c871912e19cd640ca5cbcef45b154eb514e1caa910994ad52e1cc84a5d4243d1b89839ad49b236a10634b9d6a7628a94247a8eb62a9d22bf)
(branch 25
(block 8 7 14 0x22c31e4a8f0fe5145fc2656a10fe4958e9b0bf5a8b3a78a11674f44a5c50e3e10703a7a9c4b863a5c29d4659d2cfe38ca8aae3f69681a9d1e31ca78f8a746dde58c2ccff1b5fc5c26cfe3ad4e1ee8dcdc3de6f57166214895385aa12b34bc9dde26c47aa61e2ccbf1ee9b246a78f8972064ba9c4594e850b34b89c8c5a8a9c2e506a963a3c2cd2e29d8ecb0b21a95511fa14f410153b257a5a966394b54be26f62ccbda0217a973e92c86a3a79bc14e9781828d4e9793825ca7a9923275f8a4c3492d4c2cd2e09e3fd4d4eb5a58eb58c758f7525434509780a2a54def4b9b85ad342935353d2c75ce42d4a34b8b32861aea6ed53c9e3226c5aaa61f2f)
(branch 34
(block 8 6 11 0x1632363057f6916917f63a494f0bf86d46ea227759e974182bfb18ef18ebfb48a725d1f12eef236bf2ee3cad8bfb18c79b8519fc53afd1fa5e245a850ae58e538b52cc49d8a3156aa74b853936531cc4bacd7f2f1660732963b3facd2e24a9b1254daa58e284509366b10f4dc7d7e2465311f3397e8318a639063ad7e8b0bf759233f8674b8ec25cbf2f93a89065d2c41c9d522fd0a4e58b25538fc50846e46b37784d87d65a8c1f88bb147619486425c6b34b8a91421527d08321a843eae69ea363891116a126d7e146a12e429e435189733aa45087594d7e5ca1463a747a97eb519638b154e6f)
(block 8 7 12 0x14b63c7c8cbbcbf29e56ca5da67a53c5fa9f05a89692734f2c75b1ea758bf8dd471e2d49d11ea32c67591f53e96a7be8b31669d0b947a8c54539639d6184fd0fda7a3e96a72e8a747cb514ebf2d33726e53e7258c75d6e8b19c492c14f194b853b157e1829714e23c9759b2425d6618b2753afc518bf538a7252f54bad4972f1254296a3ac309c697598bf27220bd49297f010bf92ae5521257aaa45ca144b9929d1ee494f2c506b6292e3ac40e46c545ad54e3f03f599ee08564a8d1e32cb33dc5996ae34b851ae58e2e45ca1464a7438ad410a978c93d1472510380d559212f195aaf54e22c5cdec5cc3c4654f0311e2cd3b1b89859a741f58ea30a96584b59a5c4482d65e7d0e2b34b85aaf451b253aa721880aa45e965222cc3fa4a9b0f749e4a2d5059ca9d8a6f))))
(branch 94
(branch 55
(block 8 6 13 0x23c47a5c3e8718857bb251e1ee8f4b87ba3c2fa5e5ea314f71952c71de112851ca1e50a978c84db8d6a1e44b897479f44795a24f254545a8964a9c46dde29dd6bf14622423d0aa35398e2cc77e0c2cd12a74b8b98783ea5c214e23ea9c25d6610a7112e7d53ded6a1671b14eeb5f95c4d92e40c7bb251e27438d468f1de3be6e2b4d628cfe97599193144e946b963886a143bd09428854bc644e8a3928898a89d62b24214e24a44db8cfab55388dbbc54966eb5f9a46289d5987bab44a6322b4d628cfeb34b8c5146b9638b1c9c7ed3c518429e442b952f1910ab5071a24e225d5a1fa831e44eb1438d653fcbd46c95388dbbc53bad7e45)
(branch 49
(block 5 6 8 0x8910d8cc252e29c7589759b15135fcbc6388b538435670906544a9d2e878ef3ad7e57)
(branch 52
(branch 43
(block 6 5 9 0x28c40d1e77a9c8fb1c5995a2b477a6e8553a5c22d730f03ea5d662e2f317c4bbbd4eb510946dde12eb312e48a0dd6bf)
(block 8 6 14 0x40456bf475c7c5392eef236bf08dd3ed246459d2e7a20719a2dacb491f466724654b11f699e8b1a9c1fd4e4dd2e831d6b314b55e9ea3a094f2d247e734bd391b207192b6106a718e971de8f2d4bfa09038c8871e52c47da5191038cd148f8ef8cce4ad8efb1863a9c4bacc3c8fe3151ea3648a75a8975fd07124b072c652e24f255f8bf29ce35a8f714e27a2c53a4e5f8a32ccb5a5a1e7f14e49d7e49e329b9af4e2976d46449eb73d137b1d143be5249e3355c48bf29c81a5c548aa99d4e8b22671a6c939d6b3b583be329708f25d66425461f48953b24899094ba4ebf13671ad6cb2f18e23e061dea75a8c71468f26e31d06a729e47e97a718e1fc83538c718aa347e25921671b5f89e919aab247193753ad41fd6689afc29d6a44c3facd7f6b047acc84a8c52e6ea76487d26ea75a889a15275fd965e27))
(block 6 5 9 0xb384a5c25d66b524e5aafc4ba322c7495a7061df1915abfc4937207190975997f6b19c5c2cd6a24f255f8a32d42ce36bf8b89c51894e0d2e2e61e07d4bacd6a46c2ce37172d57e57))))
(branch 100
(branch 34
(block 7 6 10 0x713facc67a069b18a6389d1424ea0c15aa950a149167a8c43d5a6388b97ccb18e71d3d460fa869cca4b8d6697020d5af73f53a13703122f707d569529d948a3638818b57bd25c61552ab49bcc9e1aa7)
(branch 52
(block 6 7 9 0x1f42155a2d4babd456d47326d0c55a91b59b9429dea455550fd5691580d048acc66e166a308a95792b3e2e8f8daa4aa9558c8c12747add6630d)
(branch 16
(block 7 6 10 0xfecd2b4598a0a3c7ba5d5a2cc25c60a3d0aadc29b42a8ca4293a154c2a143d5125956d245393a166cf39867a8e362fd8ee511b49dde40d177ac3413a83115809ea8f368cd4888f4044788f51ab433d1e2937d15b4151a850aa9)
(branch 46
(block 7 7 11 0x14fb4dcc5fb1c478f726ecf51c6c40692e31225f8f53ec348d88f92a1225d6a28cc71c65f53e9c5683fa9d1228c63a9d221df4131c628b577b8c849279e87da4c352e166cd1eead3151f8903994642a0d420fea74493d167271970f0f714f033583c97d474f4b833ce633d475b2131947df4598f71ef3d47871b2c479c6b34b8c73dc1ca83a7c0c38c9d4f6b)
(block 8 8 11 0xa129ea92a28c91fa4e6449eb70d1c649e4a1c6b58490346e9fa714938e5e0c553a4472ad61249c93bbc5269693cbe4a2b456c042ccfe1c69b2cd2e7da7d9429cfa42838cfaa7489361cb0d1eee331d2e14c19e367bcf51f6b0b57b94f58e360cf51c6cc7728c72d428d1f4f5487a9f61a0a7b4dcc51c6c5fb1c3d4fb0d202e3d3856a9c67a6c6589ba7a5c25e7a1cd9e8f2aa4248dd2493d55de2d61e3ace38f9030972cb148da0713a7e9efa31c38d969721e9b0f77194f81a9c758a726cfe23ce34baced62d)))))
(block 6 7 9 0x2e4ad05cbb5370f0852364f5683ddda9b5c8532367104f3789bd5c912ba8d66a10729fd3a1cc832cd46b50a13f8a110a9b87845bbe36bf)))))))
(branch 151
(branch 70
(branch 81
(block 7 6 11 0x86d143961239453ab62231453bce2ab513d8496d4f4b6a7a6f21ab6a7b8921a436da9ed662e53d0d0f7a8cf622314a5ac6a713dc4ab317071e353d8b8c72eab1b8ecf410436bf3d62c262ac90fd818f714e5453db6c0e224f4bfc364efb14e534eb58e2a45ceb9c8ed22a45438a036521b4d84a9e9638c60a129715acf06fb18c584a9e4f19)
(block 8 7 11 0x19ea543c46454c547f7595333ca99fe1ebf0549fce618c73758c517ea90dea1052c65e63de1e630c9368f75487ed0499425427363a3c15a5856a49cb38975bb19ccb388fad95b5698d7e2a72752c43ca9c9ce75b65a5c1155c9ccf767822a7367c3d7e3d47198aa521e4e50f76ae58e9b109455e63f47ea8444d7f0963818f5f799aca1ac650d4ba4979bd98e4e20254e131f1c7117b83ee7a5f12e33a266f18ba58a98cdf68b18e212c94b95115b3d11762a866e5aca9dfcb58cdf66b18e5fc5455a315cb6b7d98e06a7))
(branch 52
(branch 100
(branch 178
(block 7 5 11 0x66acc92ab44eb9492a630d0fda091524b7b1ea8adb449e4acd0c0d9e4f3d4a8b3232a372881ab425e4eb30b393afe1a6f0c533486893b3d9a955989709d4aa8d6a27493cf4fd13d84c354e810f740d4e3ad6607f53c0d3619c53a3c23c8e7f518ad2c6a721e63a6c12e7f9391575acc23cbe1c4fe139b3d54102a74b8a79bd4ccea3198971ee45606a721e456069b21a25e4e75acc928b37596780a8cdebd)
(block 8 6 12 0x13914b9cdb48a9ee4664f3d14e5453d95ace4548aa4f6721e9ecaebe24a8ae347a8fd54db493cf71e50421b27b0c94494fda0aa3750a99c92524a95a0db4599ee16751d6e4f3dc49bc8a8ad9292786909544ba8e3b6ce49293912b2554892c9e1b55c49d458e56b38b1cad673789ecac51a07670a322b03b38eb43e562d13995881b8ece27af8718b1c5d475b0a39c8a393d571e1ee81a9c75acc29d1e11cfea318e81a6c638bf4b9635390f212c74d825cff2712eeb5985393c4b97c7b849515a999d4e8f11e6294b389fd46331199c838e2b8d24b6da09279e96352c8696751c9c8aa3339aa9bf12bd))
(block 8 7 12 0x76a6c4358a23d3a1bd36b721a21a7badd5a0e6ad0adad886a1419ec75527b1553af632972565982a6ab4b2074532839a5c4354ec512ec112e29e4eb34c8a718b190cd938b360a5c54845b154e21297599944a97230472adaa2ae68654481d162e79408819e6a312a59a5c7ba5679a9d7afb1da0e5549fe4a0feb38f825d66eb09759d2e1254c466aaed129b1c361e0b1c352e6303fadd2e731de0e2973face4ebf1162cd4616697166cf12e7fafd3243c39ab41cd7e25c7356aa426438a758a0e2975fb956e3d5151153ed943153a3dc4bbcc8cb94ba232e5b2cf4628974ab3429d7e29cbf7a819d46cf0e6bf4a85193953a2d72ed40817612f30e38acc4798a5ace132512e1c653a8e4e87c657ab5))
(branch 43
(branch 64
(block 8 6 12 0x1554545195329b94bd92545712f304044bd562a25ec6730fe4bace96bf1d614f03146f7509251cb114556b3714d8aa7247dd60edb2b94b2a4a3cd01a6c242f34d8687f8bf76d54556f225e034da9c569629c53d2c79963a1a5e4f1912e2e51643486d948cd361226c174e626e26bf76c3c93919514729e73db490343eda166972fc938e581a9d8a149a5d1487d54a2a4f672923b54d4f633691fa28ca781a1f6d4882f62272a73032cf272aa4e45392ee5a98f7b9d2ec2fb)
(block 8 6 13 0x52c519e426d7259a8451ad4bf0a32ccf224aad4354222d6a5fe2443d421ee9b2b4b37d97f5915a598b92ccf23d4ad24f0d5097e22c56a8d6b650b3296a33c8b35a887a6c1f72752d67971f6f74b89b09775acd7e116a71665192740d4e790fb599ee0ce7953a5c6389775a1ebf31823d66394f2a743c12a97598670ce850ce7d53ad428ee62cd2e52d4efb1d6bf37af452c67c9c81cdd422076318b0919e45572ed87851a141ccbe35a5c5395a8b1162b4a15484dc0ce33e9bc3bd7a508cd5698a755a81fc679cddb0f09bb952e2ccfeeb5fadc26e0650c53c0d162ccfe33c45a9c1dab931d170f3c829e07171ef0f06353c652e2628cd3494a3365101a5a4f2510f2ce122e5174912e458b947a5422c97658fd63b954210f5b8c14b9f45992e28d367f0a75b8b951a2c338f7958b987a156aa5))
(branch 25
(branch 64
(block 8 8 12 0xa5acc40d392847bb25468f0cb51822b4b64accfe7ba5c4ae4a3b6328789b38d92c71161da734b8eb49cd63ac3b4add8ce659c9c39a1215589bb5370f3f8eb8fafc8090d1472572876b9422aff6290126ee55ea5e325347d0e58caf56a31462ce52b14b5191781b95f644c18dcb275f8b1c353d0a89aec76b21a52539b69279ee249ca2a2ab27b589cdb4778a7550a393cf7122241552a4d9c435a3c2aa8eb2bd1279e8e50a393cf57a24a25cfb4b0fe2f5460df63bcc9e1a0fe2aaf5fb650c74d89bc0cd6213150de1c4ff27599270feb5136bd51d3592a7)
(branch 76
(block 7 6 13 0x628c57ba9c678cf7d86290f65a5e6e731ee878c12fc2842cea6c97e8c97a8c69240d2a1eec92fd528f14e29e062a4a77bb8c314a9879925fb1c8795924ebf0a73964efba2927065456b2c90629ae073743ec647c395f65e5171667d64a9e970d)
(branch 82
(block 7 5 10 0x7fa5b3c59a3c40d16166673fa9c8c881a9dca958b187fa9a6e1e790c7b1a729388f206a711e3e9fdf63dca72067ba3e6ea11462cd9e4ad4eb5032ce6cf1124a9fd4643c879fc7ea12c74d83c9ac7f53854e4a7f1eac743c39946f747b2424ecb398c735862a8cfe7b91306b63c0d4e97)
(branch 94
(block 7 6 12 0x136a9226bf17e2fdd623d2eb318e14b299f6c94788f3dc0bec5649fd2ea312e1930353913458e34d8a70c94a92f2717e4bbad6629c71ad43954efb15221315808489154a9e4255c67f0f238cf73aa3f1222a953ac7194b47c06ca09553b8cc72967ba3eb2c9519bc56c338f2a743d2e28c65081a2dca95a9df60ce4b966eb43c59c9d7e63)
(branch 58
(block 6 6 8 0x4947287bbd55b6d16a3ad66cd09b5488f5694b59bf412e7f14b2c7553fc9d6656c34489161eead2851e0ada99cc76bdc43d72c74d8b518e52c565fb179bb2546cf)
(branch 178
(block 7 7 10 0x4b9cc284feb30b34b8b37eb945a87f5990f5684054f7b66a542559a24b4b5455b4904aa8d66569275fc342cd2e14eff17ec77287e99aa10fab512e4286747ab69249c49d42569f61a2ccad0b393afc59946eb16a11e975387f25d667d4a8e43fdea4a451c9e7a063a9d2b7b5259a2cc1cca7a4ab5fa12e3f89728e4eb32b425d6640d27539f493afe1a45)
(block 8 8 12 0x1ee819ac638cb4b9cc93acc29cb37e94bb68f749e7b412825244364f6192892b347fbf50dba84ace49292b4121a4e5eb49b68f716671c9e7b8911554925467323d6c249c939f61a3dc518a347cdc5fb1c8aa92e324e49cfb0d2e85fc2453c0c4d94953b8c8694b929254262aa31278696371acc5a1b44892a759e438c71acce22544ac55467f20249d7e8915a3d4b3368794aa3c1ac71acd4e24546166fd166794b8549ccb312a54a8d1e5dc494b24b370a353b1c5184aa9d1fa5987b1c348aa9286b8ca59259b851a9d8e28c2554e8fd2cc3d8e1a5250d718b6b2152c714b8a909b1a8c2551f49e1ab314653c0c58caa7bb8f4f4d)))))))
(branch 34
(branch 55
(branch 91
(block 5 5 8 0x53c0c638ed5188aa4f5b4bc643b6267b8ff0f1158191554825e6ec575ad43b4fe2ce4ebf)
(block 8 7 12 0xa32cc394cd51b1c608a321ecb2190f18259becfe7ba5c2327d12e4ecf481c358a232a163a9c3fa2624e7f59afc2cd170678a8858ca9d6a40c8199c49cfa42a8df60fe3dcbea31d63facc435f60799f64e798ca9d2e0feb35faf4599257e95f52e1a31ca588ac964f0daa8a8dec546f6546935f1363dd2f8f24a455c65554986e243f50d489178ad671a5044364f61283152a245459bf68249492b3459bf50dc4dd45a4afd264e59d491275392759dac59e4f8fa08a33dc1fd465456727c4cf4ba1ee81a9c0e30ee4e7f4a853c9d2eb321e81a6c549d62a4ebaf821d9c93d244a90b8fa08c5095a09e421a952a8a94d9ff1225c388f2a731eb2a35e875a5481a6c0ce9563a8c28c518b3c9d0d59e5cfe292f315a731d6a3ad9ee970f33dc3e92b0335886c0d3643425cfa25ccf27598869e414c5e6751a9ecac9))
(branch 49
(block 7 6 10 0x21a9731c63c3c146cb1ee43606c5538c121ac54bbec63a7a24eff569272ce1abf081a2d4e24e45e96a709b63c3cf21fc2068b7da9d420fec118a53b1d2ea511252d161164f43cf20a3ad819e4e7953c647b87953bed2e26c53a2c22d52850854b90f45ab57ebd1ee3f99627293d6d0f4b94b18e9721b0f0a781a1f375091f12f3724eb921e93c357eb7)
(branch 37
(branch 64
(block 6 5 9 0x1431666713628ccec714231d36bf1462556a2857e7f10d6597e2d4867b8bf16a7316aa33fa5c31c28d6a5f99c5f9fc7a1ac6717e8b3287f1e65f0a39399d2ea7)
(branch 82
(block 7 5 10 0x58cbad64b28b3b1cac5c9ee1c6c725c9e1c6a13fd4c538cf1fcf222c7f5081fe4acd0ce398ff3d6483fb1c569cd2e9520233c979b8894053a284a75c8a72e4a163b948794e07351966cf29d921ac8b1fd4219a76a147f5a8c10c13ea745686b659cd2f49)
(block 8 7 12 0x43c9caa37517f45161928b3436ea22b3715abfa2d7c9587321e5fa2c8aa069772927a489ecac5fa7b49afd04398b52fcfe13ab514ebf459410cb63a1b75202465cb3d1ee32cff454be24518b50914bafce62444293ab52849a7e8c712e731965f9fcf34d17e2d4a33f8fd1470d0b38b96b154b89507f509f481d0cbf087d55da275ca49e1b1113a15b45668ad2cdfa5155517f6186e2484892a6e56514cd3f692166c92854324ebf86d959e262a28a192bb4fd09bbb6aa928eb0e70f958cd3f5234917e1dabf0e70f9390f47e970d5b9d45864a4545f8c750c96ca43c92a2b2ba683f9cc3ed4ee319a7eb1d2a1819ea5c6596a33c979b9cc88911b08cb9ea029d14d62b1dca12efd22e2d68a7320229c64a5dfa9d1fae3a48bf43c5f9037dd14818ad398a743cbf3fd8c4d9225e62a1fd4e8fd2e1a99)))
(branch 31
(block 8 6 10 0x17e2a58e9b0309fd3621a56e2b171670939a5c2fd160ada987f89c3d36cf0a145889b3cc74d89b116465cafb5387f1ee17d4e8b0fe734b88b06b22df6a70cb39a5cbaa5029afd1610d67c3c869fac74d8f74f47906b81becbf5387ba2c21b6365966734ba6428443ca643d6339afd161130e63b67c3c7686b278fec74d835c0c7b88b1cb3d81bec29afd4e43d3d14e1cd66fd03ecca7f4d91517ea74585497c2feb71539d643f87f5982cca27f398ed2e81)
(branch 19
(block 8 7 11 0x7321e5f9fc314ad5a97e8b0d61cd660fe6b53863879338951ccfec9172b5518539e463a8450ad51628c5999c1ad3626ccec7085508a15aadc4588b35a9c59831592a323a1e1acc57d9fca2a50cf2f8cf338b71cc5a97c5f99d360eb29afc7b8535f8b527adc5f8cb27b3d162d4c71ca7ea745fc345f90d87adc5a8955faf45f83eceb1d99d2a38d034d8fb51b24fe7509d7b863b2467ad46799d4617c17d4f0316a4adf6f70bf33b1d360ad27ad4c721e7db3c43ca6bf458c143c5ba84638c15194ec908aa8e2e0e351a5552b52fcfe99)
(block 8 8 16 0x12517e5a9013cd153d0bf4594e166792d486aff5b6b1f633501509155a90d5f852ec32526f3d17e9b8a77dd14bb890c7508675a97e18ea12fc8aad74222ab518ea121a8a9e7134d0a32cce615afd4e98e58c4c6c67d24ebf86d942fd160e70f16617d7259166c94d8a1142c916715518fb2fd4e810d6314ad5a90d5f886a2c4d9ce1e2c3252a29cdd41e5cb452c2a8aea39537a2dac25cd615a3ca5ce631c73459151168082f9cc5f9fdcb6727b2b2969ed26be21e5f9fc29d6a5fa2c568c70767372a5ed7410e60fa733dd2e31486afd0f3f90d21ec717e7345e245096a28c3156a5f9cc6e7e831caa31cfa7f09e733cd34ba21a730e643cfe10f299fc6b0d68b17c044d839a6e5653964818b525cb92fce629d46e54088fd5443def6519a28a8b548a92e5ca2e61b150e643cff2b16a26d7e17c6b1667f4baf4eab7))))))
(branch 76
(branch 178
(block 7 6 10 0x49deb1526e93880d4e972521e648cb1faa15b845ab57e324752847a86497f4b929c46349059c566e13d62c253a3158ee5113809010c753c9e4a2ccb53345f96aed8aa547d93721e9b92c5994e6f17953d2d9219363a188b31d7f0d)
(branch 166
(block 8 7 13 0x8b06b8ac0c539f6e315a5a9cc75acc45525a989b9587f03fb254ee317ec70c90aaa1388b33ca3d2a166cf1969721280a74c7729390bf928e584c9e920b9e26c6c914264d0c59afe1a4b21a5990f4b8e52ccad5089715b435f98c3256609d72b145ed814ab26022d4809798a96392b25525f8b50e562847a559301166eb16a22a8f21592a92ff1e272f508f59bac2858a1469564c045a836a3c2692a7f64aa4bfc491518e5f8fb14d542fd4e2fd667916658e5618ee553a845684da9e0629dc62a546434891d68f59b26b26f)
(block 8 7 13 0x32a5c609e46299a22c659cd5aa110308d361fca63ec9ecdcd615a9724a9b2cce6c9059915494e6c9a590924ea5c95f60f739a8b254566e4561f891ea4955a4248ad8c1ad4f279e8b3304c77ed04bc9251fb39958b6d2e9213db0963b9e3471e04a4de47ba1f6dc7915143250f2494a0c55927da546393ae524a4f60349c49550e62546d328b33cbec669279ea848a892d2e92224a1728cd4f52ac9ac92c515257dad24550d21abf23e60beeaa2570d50852e932516b6d1255a90d4566e4250d21286d847aa45f74524a334ad5487dbf5154a90f5861b55c49d4495f64c6d221ab0bec89afeaa28b0924e3968b250bfc6c3542ed)))
(branch 82
(branch 37
(block 7 6 11 0x18e2d4fe9b18e8b2261fd4256a5c4588f3983098e7f182734b87f07347a2d4211e7d9cc609fd9231ca5a2b4d2ccc13ca5429dea448671fd7222c45bcca36385a966cf116c716a50adc5686b65a5ce6e508f3983b6326b15a23cd67312a7f4b8819ac6588b639cd4213935a146792e43d1e731fd9349)
(branch 31
(block 7 7 10 0x25c63a3cb30b33586113a59994fe1826509d1da7f328fd488c4e749116166fb538c7142734bb943d4b98a8c992aa4aa892d55f62123de4aed5088b19e63a6c669428f0f745830b2ce697c489722acd0a17eb946687f4b8fd50d26ca75)
(block 8 8 12 0x8b879e47e88b9ea843f916b52f240d27b38b321e73958b6d2e935f1ca29ceb508b329d6a1467f1428f29f4f4d0479cc3ecd6194e67f6488b5a88b11e735088b1fc45d0cf3891459b8734de1e23ca77d94314e879e44de7a7ea841cc8b2ead6be3944798e23c7d9fce636a84b514e31c1ce12c94785b5934b3ed0f3fe9e9a18afb073728c711f3736a8424b4ba48b37288f54b26b243c4599222df6890b5678a114264a3cba14309489cc64830b26968785d7d9fc224b97285cc550911245c657a79c494419e797d94222c7f21e8f0cf7d9e47ea8475ad6ca52c81a3c33df6791faa10b93fad71275)))
(branch 58
(block 8 7 12 0x59946792d48987f59afc2cca33c9191664671eed1eefb4b88aa4f4312eb35f98c3dcc7478a9458a98ed89c3d362b4929f76d28acd17f0d13a454e5b69456692786dac2cc54d85f64248fc35421170d5fd64b4ac2166fb3c893c354222cad5f96b6521e2e4b33c8ad21a535090f5f88b5ae244ecf1d63f4de5557976876a4445527ada5e321daa1116ad26d6a01cd2eed35854942ed3fbac48854ce6ed4bc9d7e45486c24679155c87f0fe635fbb61eb7)
(branch 55
(branch 100
(block 8 8 12 0x424489e42a546851ea7b92575a3c22aa9358cb17e8f3992759dac8a8b30fe735f91554d7c3dc53c0cd632c8f398254fe735988aa938d1ea2cdfb6d2cea4cf6be4a48a9297ee347a8b37edb493cf71f4128252493d864a49492b347fbf50dba892d054914e71ce6da2ccf707f518a0a5567279ee242b48aa3ce612e7f5989d07bbd55b6d0b38ab34b3cf52a49c59bf453a75ca24aad334a5a02fda4893acc9b859d564e49696a7166bf86d94152c715a81a5cb1a06a7358bf196973990f40d3618b0d24e86c644a9522556b155190d26eeb0953f8254fe8971c9d674d)
(block 8 8 11 0xb315abf1519ba1ea91275f893afd5207f39a26bf1135faa4a3411665f8a8cdd0f548bf17ea917e2fd5251a0e3c22cad5f88aae61f590ad8794918a5cb95d628456b9602123275f856c3c598cda48c52e5caeb0ad50c043f8b393afc5b6525649e3256e1e24f192930fb594924ebf22a87aa6be58471a076716613a7f39cac9ea4b492c249ece3dd0f95872d2e936b24aba927a484ea2c9113a276ea85728c72fd538fa081ce8ab524e5684e9fc56a2d6b4115a3ae5680cdc8095b75c648695b8ac3f125d))
(branch 49
(block 8 8 11 0x56e329743cada1ebf26e2b57e2aabf87856a5ca10b97295abf14231d2e44d7e51a0dac87821aa142b943992e43d16ad5fd64435362b43b6b7194b8a73b542072a85da8512e45ab57e2323adda97202758fd9b90d3b61ea110f3f92721e93bb6b653afc5b6525649e3217eed8785166e87a8458d0fad9ee9721ebfa09274dca4c3c09e39a3d422b4e543d2e49c2e5caed11245ab57f41b5815b5b8ca5c7a95a62a842858a25c8b56aff125d11620640e4f4343cf2394ad1093b6b61e54f191ee1e54efb4b85692eeb12f2744c3facd7ebd)
(block 8 8 13 0x4542b64f1910345886dd51539c3c4c4e649c72a5ece52e923dd0f95875cdc8ac3c5988b29afc4e14ea10e645ad459afc509010bf398bf3fb96ce2cc4951e739593d29725a486c2cc75a1e739593d496924baf88f22c2a8be7917e4b9ac878e52b52e5f9cc4971a0b339a447ea144ea2dca49e924bc7d0422439a3d4222d6a1fc29a2d7e39454829c3d3a7f0531ac8214cbe890d62b4e68f11222439ab4e22d53a8b0d91516af54942b64a7ad2495a1f0d0794b8ad275162b51948b949789)))))))))))
(branch 160
(branch 70
(branch 95
(block 7 5 11 0x236ad72a7b01236ba927769375542a71f58e9654e4f4572c6487806f39c051ea98d9532564aec66f2ce24ec6556a64ae7aff93c1429d92958a6a85ca2845a88f50d8ddb0921e08fd4caf0f5a872b1c44d8f712628f9631335f93d4d4e19275cf41cb4b8fc044ccc55315)
(block 8 7 13 0x2a477a1e5483f61f3738d5a97139b991baf862a33371fc8c9153f64ea7b8c7188ab8d8226c52cbf1762bfd2e12a60c5457e2a207459bc646485d56880af58b1b47a8c28dfa1cb1993847a8c7fbf429a598a91549deab56488287fd4e2a2e6e25914654d2b9380ce611e62aa33dd1e950de45c31c7d3a25c84a2aeb2fa8ac9dfee562834c248c9014eb94898aac8e9e44d1efd0fd71a3e18aa347d1f155ea9c8aae24acf34a919728fd0fa15c7f9852acb0917fb144a8fa3f5c61e695232e562a8d822331502f9bc8f8cb148a82725f8cbcd8aa75e9152ab0520a455facb5489cc64a69e63b61f1511e41927958a1086498deed87c1572c7))
(branch 52
(branch 94
(branch 91
(block 6 6 9 0x1735f37a8c21936c705ca6cad41c3c8c8778d7195986b56a5c4d887a6cfab51d63ae4a10f46ec701728eb09741c9c948ad8cc3ddabf)
(branch 55
(block 7 5 10 0xad8c95580b9446c51c9e332508f809d7150ad3ee9e87bf45487589172a0d7e40c7ba6c24a5c62b6333a0d4e1fc77a5ceb59dac4d92e4955f4788f0fe97599031ee75cac38e2b715383b547192be879931563bcc5488b2b57e2b4404ca8507d218c54e9fc19c179fd12835384e9fc4ebac3ea023acd69759831442c951e2ccff4f1c6172a90979e9667db391b46438e628c98b15b8d7d465d)
(branch 43
(block 6 5 11 0x5f98a9123608b53974ca2fd8a851de5fa2416341aa57e45447a2c7797f63538bc55d1e23d4e43d1b5fcdc3ed7223d4e9d0a3538fb4788f3bd2e3ac84a5d7eb3)
(branch 175
(block 8 8 13 0x831fd468f14620e1e64b1c1fb150a38ac6431e2b1fb893995a9c49c48bad061fd2759afc22d4e08e7f0a74187f5199c08683538bec607297cf2a317e5852e6b181b1a0e6e19c9708f339e45c91e8316a7f59895a9ce331c22d4e2f10a17e10d4e833392b0bcd763097358c73ad073712e23cfe49c3fc6cceb3b5822d4e51c9471c5429d062f07f518519fc1fcc723ccea74187f2fc2f35d8c5390158d2e14523ccea74188f51cdc29c973588f11f1f338b53faccba3313a106ad5f8e313742a0d4e29c53bad6623c29d8a7f5191920785063c65ca31c6387d51b8e2b71084a9e4f2b79820d5abf043798f3458429930918e47a2d06a714e29d2eb31398c81550664a9d1e11ec93fa8cba4b)
(block 8 6 13 0x18e58d4e31d065987ed3d4620246e133d2372523f152591f12eef2fc92a2a8fc788dab5252b6fd1d71f1979ebbc40636bf0a3478fd638ad0a3478fec90854788f214fe8353880c6d7e27232405099e8b329e4a47e2a29dfa4bbe8c718ea718e832cc1fc7ea3e9ea3101237099e91b11ea39291f8a92c8f9de5f85197f571465fc6d0347e3c72aea929fa3ae3e32f3d77880c6d7e07f51a3c7eb1c5a8611fd0631c3f69ea364a9c40636bf1391920284cf475a372523f1508f80bf4977d2e83f4a5c95468f192c708f9b9f60f28f16a7f41a9c8dafc7e94b929257791b5f8eb8f8cc8c901237099e8599474b928fb7e91f8a92f1317)))))
(branch 91
(block 7 6 9 0x51b94ad18a23d3a1f4a5a74315ee6f4d8fd172ed1caad41c3c718ef24f191fa72c3d96454e5225829722a7787289b3ecf44dab4728939b5ea9d62ad446cf50734bb955a3945698a0ad39a45cb1b1ca395eb279e892bac1fd2f272522d4ad8cc3ddabf)
(branch 76
(block 6 6 8 0xe53eacc396be4784abed4ec50848913ca8d4e0fa4eacc275eaad4bb2c7e90562b1c1ff272031b9e9253d55abf)
(branch 73
(branch 46
(block 6 5 8 0x15a395669711e5188524e3fd6a9553b140ad37a8d4e27444b047a94572ab52ecb18a13ac511eb688da3ddab982876ae632c710a25d663144bc9d4e1ea9112772a5d5abf)
(branch 118
(block 8 6 14 0x5e58d9cd3cef43cbf2aa87898d3cb4bbf0a1259cd3cef43cbfa98729299cd3cef2fecf7d172127aa88f9ca545fb96ce3bd0f21ebf9588dda55121f4bc2d945691e3bd966390f5fe3c4b9156090f63bcc6093939472e5c72e66ce3bc93afd0f958b91646d2c25692792a570a2634f131a7887da5df851391cb99a79de49d7f67be90f29e77e1477939a79275fd9c779275fa1f2bc188f236cb21ec72ff1e12ec1172c7799bc236efc282a68b551273fb96ce43c92aab2795859a5c93b2c8cb1de612eb312e7db2c87b1c0e6ad93afc435f)
(block 8 8 13 0x2d4aac3c2d4da40d2b131fa2fe036122a4e8e556b146394f0adb4bbf0a15b5517f0124ee5b39191ea7e90f8acc47e95b27b8dac5a8c17e8e51cab51fb0f4e8fb0aaa721e60a5c3d52ebf56884a785fc9c93afec924b010bf92b96ce4647a9fa43e2b311fa56c9ee2254a9152fd1522e5ca3d52a9d09544872c9472c650aad108b4a782cd928090356a5493b96ce1ee87e04276132795840e9f6924b4bc2889254b51ea9d1ca929250735fb963249deaad12929d5afd108e5274929257adb481919938c1396133d79d94939270a963c3e5649c93caebe49d1721f2b24b6d14b9289d60cf460bf71305)))
(block 7 8 13 0x40d4e6b0e3479cc87a069b08f75a36b30a9a7897202a912556847c6e7a9511b1e48aa3d2a3f480c5553a323292e662e10a4eb943c9ee4551e951fa2562aa9b388424f571674bb3860cf47aab4fdb8dac9293a46c939fef5568b8c6c8cc9c72c267a2e2ad7ed9428e368a877c6d15be8f5b68a77e854afc9391f7ba9c758e39388f8dacc418fe2a457ce69547a8e7a5d)))))
(branch 43
(branch 82
(block 7 6 10 0x116a71fc19d4e126c70f745ade1e7914e28d03478a3116a720693ade320b1cc51639ade1e830369fd6e0fab7658e53d487bf58ea10b33e87badd820e53ea9cc12ead448d3925228e47570c791d2e9e2b45687953b14c77f84664e4a612ed3d5de15abd3143f652cb13165b1e1e97)
(branch 73
(block 7 5 11 0x25c4bbf493b14116a76298e3ac7fb1d0652cef048a9cad62bfd2f190b3c9dfe29719a7bec799de1deb34b94b40cef2967787d1e4957fb154eb507eab52e2a48aae58f0f0ed0a5b954f1563880cad152562ab6394bb61e39439a8494ab636bf)
(branch 91
(branch 46
(block 6 6 9 0x28cad1fa7794f3be32970fd4b8f56393d0b30162a843e9820a32ca1477a5c3ca2d8ab50bad4e32425ca262e57e8c58ac3c1fe36232ed11fa9c561e1ccc1acdd6bf)
(branch 55
(branch 94
(block 4 5 6 0x28c8b0efc1a5c4d89b2b5070f0fab51d6bf)
(branch 34
(block 7 6 11 0x1192332527452e9e46d7f3d26efd20211725569010bf72c242a4a5a85ca62c9446e32ad9e82b6eb0f7eeb48d8ad87865c3d8e3ad7e38c92a02276567f12779c658b4d10a3f9d646456c3cfa5f82b6ab0f2feb246c7ba377317e87d8c3dd7263d9f1eed)
(block 8 7 12 0x2128ac3cbf2363dd03b38f746ee620c93a9c87bdec78f0fa608b96397f710f243cfa43c7a07d50b2c8dafcfe18b855263281871c6c928fd4e6377324e127b0d26ff6318a1f56a5fd9f1e46d0f0a1428a93eb1c23e36bf2024062a22e32c5b8d3493885508c214265188910c5489f4b22b43bd8ab526262c3c4dafcda46c46c41cdec70f0b38dd3dcb652da53ed2819550f53f69f69a492709d2b70a5a90d1328a2029d72b16ce524b1d9c6169eb194f47ece4323687c4caa91ba79033dece2fc8790c87a46c78f1094561e5fd65da46cbf13a1b446d42856590c3d54246d7e9123245519369451273fa8b6772b169a51)))
(block 6 7 8 0x31c465de9711b3ddde31c4f5ef238fa84939293dcaa88f0ad48a0cfb83b1c3c26f63878ad25dd6bf)))
(block 6 6 10 0x29cc712777a5c8fbed0f18e44e1e75afc518a35398e2974f24eef4b846d2a2527d4bacc0ce794a9373ea9d6a29ca7a3df622e1e08f59c6c53bad7e6f))))
(branch 34
(branch 76
(block 7 7 12 0x8dc9462872adcc582a7453887a5d9643d8e31d7e0a33fc6c18f055389b1d6835fc7c47d7e17e62de45fc046296a24e835f89ea7157f91b12e9d21e7304bc04ba4eb14315eec72fd6f4d12e56838cff2746d6e3dc8aab6971ea7f648649154b9f484a2a7f08a9fd4e9562893bfc3fc6d7f3d04acc4f24b883638ad2cc638ad7fa9d92fd)
(branch 82
(block 8 5 12 0x6096a31592a30629c67faf8c5192629fdfe2c70f1ac77b8d969714257ca11fac94d8e35191721e3d4ff5f18aff4bb1c8f8b1c9dde4f4b0aeafd1de8fe3c7d9154f463bf4964553d23e631fd662e106852b44295a3315a49d963f0d61fd6652c22ce32e466bd41974719661950638cb30655ea0cba4baf9493943587f298a5a5d065d29652c56d8e4e637fa9c81a4e3bc77c8d2e12e3fb147ab1d422f56a22c8318a98bdc083a98fce71f1fe1eb7)
(branch 91
(branch 55
(block 8 7 13 0x5d6be47e9af345c92884a850a2844e9fe4f2b27a1da795a89156839a4463954fa122c50fa1c6c548a6c829ea3167a46cb976a8411348b160a9d172ad36e143f55a45439c9c80c6d7e1dab963aa451482a74fd161a5cf62e24e274fe43dee730a7afbac7b94e31c53a74ff639585693b451057bae4c7b3b948787f8d892bb4fd6089bc9c166e53fc6d7f491de172a331c4498e978c89722c56a0c9ba6e1e5a845ae445c6d7ebd)
(branch 49
(block 5 6 9 0x52c6384f5ef233fa843958e830f75093738d2eef1498d92b9bc3c5495a25c739b853c9d72bf)
(block 8 6 12 0x1cc28cbf448b54e9fc518c750a0c4e98e31cfa39a2c3587f639c6142832f8610fa56aa47939a5c3985990c62ad4bf3f8b51970f2fd160fea318ea10fea74189c076734b89d2d439a5cfe0d6569ccc716a9d458a12b43992ebf418fc8f8832329777862a74a1878459154b994b907f4b9cd7e15187de4b9973a5d843f887d4e4e166eb13a7395da425d0624e97398c52861e495df63c4887d4453c41c7e9653e736126e2e51b5f95b87da425dde20c735f8bf3fd8f0612e6b0ef17e1f4b9cc7b94e8b0bf18e2f4b8b9142c72384b946e52fa0f1e5d44f6561f42797e7321e25d7e8314e419fea6e50fe2fc539fc538b34b9ac5187f538c74ba0ea64f656bd11b5f893da492de67b4914e2864a12543e977928a23725bce049a275031171b8981f62abd2322864aed3ce16be4b)))
(block 7 7 13 0x11b45492925babf459856a0d7e1fb49122a33dd4e2747f2a2599f417d2a2b5962527f599cd2f3d08dd255a11bbad8525236ad9e8b33944a52e2b54f497ed9431493936b31123f8891fd3a970fa0895492f5f9b84abf43f593014e87bbed720fdafc9d0371a9c4594e46d5abf0bf5495f19c35a154e324539935f51b1cdebd))))
(branch 55
(branch 94
(branch 46
(block 6 6 10 0x11e56afc25d5a3ec24ebe3ecce225073742863a06670c69747a9c6291912b3d27325478fe4645c91917925a4d8c8ccdebea312a28d7215a9325cfab3)
(block 8 9 13 0x115464878910cd8c5164a43dfa43e2b371fa3ee3e16b257787f5faccb9aeaab90f12219b18a2c9487bf487c566e3f47dc7c2d64aef0febf598540ff6324e9344d7e2b45f86141833630c0d7ec7371035691ec9538609fceb25d6615aa70bcadb8daf92706793a0f2e2fc4324433631271271b5f8454c5afd8d4f370bf3f9d64bacc2a24e89afc568430bf498bec6062a4ebf639b881ab48aa3d92a71d6304fe4bacc5b6b17e28ca7a9dc628c519e57212aa343d8e3f5250974a824b250b611fa91202c547871ab492a36a324a22a591552225d1562a3c52d87c296956d73a48bf38c5fa3cc7b3df417ea9172a7428bf4655a237254551f6b16629ea7718e5465724558e2969cc6487bf487a3f1547dc42b4d))
(branch 100
(block 8 7 11 0x4947b8b1c9d2a17e46d667d72859a658b3d0ef929eaad10a29c60a3d5afd1ca2ccb0a4a7d9e9253d55a2cc4bab5fa1fcb52cc42bf44ba06878fd8dab4423d4939ca7a9f47aab44969efd4cd94496da24ae57e8ff26e1fe36b344cadacee39e87adb453966fd07f44d7e49cf75387f14e3faa477a5d673db596d2dababf48091b8c9fa1637fd2e2b3db8828e4aad11e4b83fa8cbf398629eb750f54bad45f91b59b94fb3d10afdbe9745187f8d8add9c63893dc63614f277fe5c8786b146a77fe1ec62374f81823f67a5a37a311b51e5ee64947fc55c74d)
(branch 76
(block 5 6 7 0x11eb30e638c8f4ab1438d2ecb11e2b456c0636bf0c57b9fac7)
(branch 46
(block 6 6 9 0x5f23c4bacc0f259518794ba9c17cb34bb04ab94b43d2ecb1154669a2445cb969e2a447ae4fdafa1ec710a50901394ad8d860d8e4ebf)
(block 8 9 14 0x2d4b91c6959253ecf46390f95bf45a8e549472a4b193d55a3044b982ad7e8852972516a32cfb3d17e81a1ead15a87bf6d76505a97349127508c53c8b2953e8b53688dc052524b19568c52374f2070f23693afed62d4a922a7a9f48cab463bf6e34d17246d4f9e8c17e8b524a60cf49e8a1a4bf6be173052328db949396632c939cac13ecf481a1ead10f56892ab582fdb28e5202167870f393729f442bf481a1eadbe8c717f130a7638c75fd8c75a36b376927112b317e494e58c9eaad18225cc156bf4728857e88b08b2ca547e9ea8521e2fe368956df45aa1e25d9643d8e49d7eed108e512a6291b72cf47a8f54a8b946dcaad15a87bf49290a57c95c944ab067a31c87cadfb050ad778a5b948da06ada791515afd87df6d623297172c71192c8fa2ccdac508adc63693afe9a2d)))))
(branch 175
(branch 76
(block 5 6 7 0x17e31696b4c142fe4a7aab48198522b9762e6e22ac1315c73d1662858efd)
(branch 73
(branch 46
(block 6 6 11 0x2fd05296396c211b92ab436ed12e15b1b5f9f41e546a711e20d8e1ac5ea0cb5538a75f833a3c3992ebf106a717d8c2fe2a2fc5fb1e4af50bf2b6c61d6a78092795cdc7592e25c80a3cfeb3)
(block 8 8 12 0x2d4428f541ab46089756bf46588524a8356893a9c4bb04c77ea9446e4a32c25d967d9e8a725d5a25cc131dfa56c9588f3ecf4638c795bf60b6b196608a70e58ca5d5a2dacb31dfa2245f9826d1de2e4a13f90c8da1f1318263a45da0f2590653f853a0cce17e8b29c5f632c67d91b5fcdc4b925bca7ab35e9250cb929833d14e4652ead19663bf4428c19e863d25fb0529646d5a17e7d6090346e263bc599fc86304c748bb47184199c5f8bec65252b9b87f49c9759af6d65110a2a4c19e8b37e8609f4ad1966390c8da1f131822a58e917692517221327629cb3d17e494e58c8897aab425d5a2b582fd11b6590a494c19e8c7305fb0512e25d962e4a963860c9d7eed16887ab4c110f4bb2c9b89776b1d4a3f))
(block 8 8 12 0x10660a3c609fc9711ba88a720379abc4c2b54e2b5822b57a1eaed63a440fe6b369255eb144b98214ecb1eac7488cb8984792e6d628fc56996608c10e34bb2c7ab1d220fe538ceb9898972b423d8225d5a6d09756af58b6b047c65461fd4e2f428d7ac50fe20d4e2fb184794eb931dea3bc3594e8f9b88f5992c23c72a5d465388f1fcc706741a9c3ecfe538bec618e8f18a65a5c41a9e6e28c4bb2cc77a875a9c41a3d665d)))
(block 8 8 12 0x23625c639fc3f85f518c963a3e9e24b1b77a4c46e7a7e8bf2373d3f7122376d3f4a5a063bcbf8dcf47e8fdb691b2374b9edc4ba1cb3d3f48fab446d013967a7e94b5687aa0272cf4fd23ead258b4237019288d98a8f9e8c77e8eb8f88dcf5de46d7e5dbea6425d8246e26236ad62825d5ac131c8dc4c3e88f25cdac5c48cb226c7b5864a8c5c9fac729693a9cc60614b8c919262a5cfea3116c711fa59d61d7875856b10631d8e4ea72e893d84fd16a6291e25cb5528b508f50afcda7ed341ca5d9e91956893a9ccb14ec723693afe9a45463c14458ad39afec62f29658cb593bd429dd622b5317e19d4f6393cdd26ff)))))))
(branch 169
(branch 43
(block 8 7 14 0x12729c4e6ae212a793bbc59893acce64596724e1ce4a7d41b3c1fcf741c7c3ae2a1cc396ae55dda0e6eb928cba0e3f150fe2035792c6e96bf10353867c35da49e4a14eeb5f877a067bc445197e61dfe3ae57155acdc3bec68f89e94ba6c566e3fc28eaa77d8c8fb964e47cbd15b3d0ff9cc544ba06e514e6793d273157fe1d6a46e9e29a08353c56aaff155b2bbc63a031f8485fc6c53bac1ce3629cbf75bbe4a3bc8f893bbd2e0c747e97150b577c9d075514e19f4b8dab407d41b1e9646c2b50727083598b33ed2d9e31cb95fb9446dde1074367ce5db19129b487eca5162aac5465155a886b16121061cc9b67ab4868c18a845a94a1119728a52a62a835b84563e8363ae4a69114565661c41936cf1424542861a5db1a4e528fafddb0f1ee33c67ca6064a4fd2444351f21b2939afe1efb)
(branch 70
(branch 103
(branch 73
(block 6 5 8 0x5362b4b1da173198ac6c1cb4b8c8b4d3c52e32ed8d87aad4729199c8b52ebb62b311927b90d1db1587cac3d58e4556a22b4b22a8ca442b61e2b63243149c2a8a5d76a1327)
(branch 25
(block 6 5 7 0x2e45ca6c3f92715b1933a8c8c8ed8aa3693afc28e36848bf1398dc65da40df68f08ca0d8e2d4a5c6433c9d4653c8cc9e06a7)
(block 8 7 15 0xa5ac73d4648d8a393dec3f87f648ce43087cacc3c9c4068a436627915afd21e81a371313650c67518831ac8c9f66753839c9c399e5135f886ca26c84927ab8cb8aa8c8a9f6bf10618e8193cd645449ef3193eccea7c489b15a5aa8c7a9f6bf1162064f359193eccea7a691421aed5f84d9155fbb61e7d8424ce2f09b3993c4d9093994c519365390c95a3713c49444d96a23d5a2b4b5518ed454218a69524e81c354e17ea74247aac2fb08cafeaab5b8856becb526249e1abf4c8398bc1ace64f0e629d465311f46e7b611464d867102835390c95a3713c49a42fd16172c747841b1c3587d99d0703538b522a32e971b15a4351564c9c8a94e2b5db195197422aff8c841afc8a87ac558ea7bc851c6e9e16aef8490f47c81c65f627)))
(branch 127
(block 7 6 11 0x23c8da12c709b22ca641afc2983fa8dd61066b63a9c1fd738d893b8cbf5a871a8e127d8af99d630a74b062c6546eb07f22a67aa83390d41b24a495faac66121ac8305e9e4ce17a83152c93fa8ef327538cc1546e14727299270812f62a314bd93c64ce29c1ce4e8dafc5384f2b57f795a847a78a68a7436ab19849f693)
(block 8 6 13 0x4251e2631b4e47ec258e20d7e05cde4b5324d2830ad4588ab1cf74193c3dd066b53849e0a424ed47a8c1fd164661232c3f87f47ae5dac7063a0ca38288b0fb5e9054658e832787b91963a0c4651ea33385e98e8335a9c939553ec555318aa4eed39a26bf198971064b9093b51ea3047ae5da09b0e68f5cbb4ce2ab191db313eb1c49d0623c49e3ead12eb539afc718e30cf270eb8ca3d462d51917e455eac73dc3f89cde45fbb6ab2741a9c960eb53bbc84909339090731064f2328d99d72ed63819e2ac73ad4e8f064a3d2a6585cbb484b258e7f0a763a362d4514baed93afd275f)))
(branch 52
(branch 91
(block 8 5 10 0xcd2b44c8ad41c3c07f59c6d2792afc358bf4187320c8e3ac4d9cc2fdca8b27862bdc5fbd4feb524e2b52e2744590139a6c97054bb5723b55a83878779f445a9c7b8e63dccf41ab49b91587b156a236f527a5b6327a8eb53de4a58a98d87393c94538831ce4e0a9aaca61eed5f8fc638c7479de1df6324f5b4b87693ab91324db161e1364652eef07ba2c7f62c3d6a46c4a61e97106538419fe3f4b16625ce6245ea0654ba0c7376c9d7e4b)
(branch 103
(branch 73
(block 8 7 11 0x56c347dbf47da1e21efb2feaa2b6321b45caa42388533a556aed18e8788cc0c5cd85f624eb9122ad5f84aacc7dab456a9d9218242847172674abb44aa7439ab56b651257d88b5f8e50ed33a5492ab56a9913a29d5a2d487c0e2612564a1a951929d1517aad6c22b50f1662b64a2b54ec912a28cfa3d53a0ce8356ad4865445a91948d14569fb3916a52e360adaab247ed864f253ae24638b98787f1ee87994879e5f62b50f2a23b68a92c9d7e2b44721e5393c2397e599fc7a91b5999d6a5d)
(block 8 8 12 0x10f2aafb0c186afc3899ab514e28c9d598955c8951ea9d166a35ad942cd3a22c1672564a3d5211523acd4622c459ac5199c5aa0d4e5d09b878868a7585dab92cdf614eb91daa95f8b3106a75a8fc4d8b55188f56859c2487a3e8cbec2b546b5b890d5447da13451f65ace44794b8d8a393c971243c5995a2e6c2fb15abf15a4ead42ce122b5617d856a8d6b7121aa89193ec86c268a3ec8cad6722971b1472792e244e1370f13659becb510d8da1ebf1f9d4304b37d90f46d7e2cc92afd6a99))
(branch 127
(block 8 7 15 0xbf31c3fa8c8d8c7539f65a85394c835fa647da125a9153f4aaa330d14bb3cf45a88f16a7f5193d24f0d53d94a2945868b53167a28b0d16acd22b3d2728a8b593eb60b110fd9c8a929cb5a285faa475a9ca39e975022b42d5462324341853c645f631155397e7d853c656a7111553cdc5c8fb5f8315927f51884cf493c34baa731553df41ad7e16a7f5190926315139c3a132753d943ed7e115a594593a0c45a6e649ad4e38c939154f632a75187dafc3588ad2c9cc9d06a71c649c4bc654ea3be97430ea7938fb2c719a295723f4b46e7a2d48ac6673895e8cc20c8f54822ca641c354e23c9b1d6a71d84ea9d1218aa73ec939f6bf2d5323f15a628c553e0a7d8a75a84650dbcc9d7e93)
(branch 175
(branch 73
(block 6 5 12 0x1963254eef0274ed5c966751826284abb572673c854b1d06212a31d6b3146a764a3c32432636b34787696ab34b89cae58e7f15a58480d2e4a4a4a89452ebb64ebf)
(branch 76
(block 7 6 11 0x5994e2cc59b05070511e53becb506b59906bf08f29df60673ca9ca911b47ace0a25d6a107272031b5f8cc23ca77d862a9c3ad1e4bace0a5a9271171b5f8fc23ca77d8c529c3ad1eb382841ab475acd7e25c8dafd6a4b)
(branch 94
(branch 37
(block 8 6 13 0x8f2fc5f9fc7bbbd0917e38c2151ea741856afc81a3cd643c315463dd4ec92fcff6517e31c8f1d67ba9ca79192fdda973590f3f893a8d4321e939f4bf41ca4988a73eeaa5b5554f6321c620d4f195a83dc9753bbc9389756afc359c64944b9931553a3c20d7e5a8b50aaa7649feca43c8f831d2b192154e6718e4788cbb52e2154e6b0850bd4e22ca3478c714e8f4ba0c20d7e13aa76496a7fbe96122b3122a3ecbf76d542fd2ab5145aaa1eb1c66522128a5b6622d5199c9155b48ace484d14a28b58acf6e215abf11631c8b25d06a70a74bacc1d6c93fa8efa43cb0a8a791fa8ada43f97eb5093afec687c66525d)
(block 7 6 12 0x41a9c11cfe08953a0ca333841a9c5f630a306722e32a7419275f8a738d6a710674192735cdc25cd611ea7338bf3facc25d1e43c43d365191cfe2fd0f17e8b278971fc53a3c93a36bf3587da3c879fc878bf4593c8ca9e929f66b94e9c538fe1fd462fca74590f0c728d1e1fd2e4714e29c92ae64e67418fb18e2fcef4bc64d65d))
(branch 64
(block 8 6 14 0x4b8fb3facca318a3161aa704f3892b3967a25d9ab524a25c4bad480aa59a7e9555461a465519ec14878bf8090d72886c9c389671f24f250a95524f0d0975a952cd28a8acf60a25451b04a90ce11d0623c674aae42fd2a20c4a99d72b576c4419c3fa5d6623c5fc04b9548729fd46203052564f17e5a9066b095314b59e841cad397699d4e5d0bf3f9430f93977945848b51de2e51e5fa0c60a329143e5231c7f2d44792eb305ab24fea314b9e9251d72b7685fbae1aa7b286b16a23d4e1f19a46ca2c34aabb632a89819c8e425d666d22a616973d8284e93d19a9ede56a4e69e929f70511e4e88facd824656a43d395cbb6222d44792eb308f3fa8c215721958a1d72b5a909545392125c62b3d64a9cba4b0bf869da5a8c709135906bf548eb17f1b598e31d6b320d4e3f)
(block 6 7 8 0x2d4fb11f2516a6d06b5f8e31ad1e2cc75a8cff6517e27463a6ca33f8b328d1f1108f25d6625d6a0d6bf2122b56a970d671a3c5a9feca0a3929f6b324aad0ad4bad6224b)))))
(block 7 7 12 0x12e2a58e2366b2371f5f91f18a8f2fd4e17f0d3b4b518e2373d0e641bb57ea90b53f92eb31298194b23ccb9e862a445fcae1a18e9120ddaa7d384792e47d4efb0eb35a3e53afc0d6655fad4116835f96a23c97598f73ad4f051f6879254357e12efb24abf17eb53a95124a8fbec9cc3cba17f37206fb2ab0f8885fcdc7bbec9cc3efa14f1f14e3ad668f21e47e36bf82e3d323f)))))
(branch 76
(branch 31
(block 7 6 10 0x1271ee830ef47d6e20cb367893c45159bad48a85320c56ad6f226c8b20e4abf1494e6ca1fb39aa84556a73086ab56e5fa0e9b0f17e2fc7b8b3758839394b8fa9ef246e9e29c93afe4b0509b87a4a43c87d2e3efb)
(branch 19
(block 8 7 12 0x19ac712786afc8a909928bf3ee8a24a8ab24b544e7a5d09e3dd4e31c28d8aa73f893c357f0514e1066b1d6a75f8c7226a7106bf3fd94273056388b20d7e1ac4184197592359fd4eff0b37d8f22ccc7508f52ab0d5f9094556a166fb1e45998ea1106bf0f58aad75a40431e2b2b213270ce31d063ece71f0459957e194c75091b26e31eab630e6454ff4b64c97120a36496a7f15a3ed66670fb1f49e35a9c8d88b86afecacf0c74188b15a8309f375a91b166eb5f88b15a3fa0e1eb7)
(block 8 8 12 0x10f106fb212b527a49e1abf2a258ef61cb0919b25b0a9452e4a4547eac325c291f2fefba29034dcab87fb3d2e7a5d0bf2786b538b521abf3f8ad29c56afccf650b37d8f22cd423d4ad5f9091eb155ad345159a2aabf869451f622d7e6528a3167ab519a792e8971f67f43c49eaa89afeca29d0f18262881538a9639fc24f5586afe0a43c50c345a9ccc721e15a7d15abf868b53998fad0fe43c284f30d2488b19cca26ce663e243f91b3285aa8ce663851a9cbf86d959e331ca5159a25c93afe1a45484c94495f74511540ef289cf4ba29d0f13613aa3538675a9fc49e1abf82853bbc26cd620d4ebf22612e64a8d8219d6a20d7e7fb284addeb52361d72586afc2034d72a9217f4986c3d6e4b)))
(branch 64
(branch 31
(block 7 5 11 0x4e867143373ed4a1095097ec74d9ac5b8869db0f5f85fc9c5fc3cf74b9cc404ff16618a3353d7c97828b726e1e26c62a9cb37d9fc5087da9c5f90d87d665228454850c6dcabf92a2c13653ae45092eb53885fc9d9647c8b25c0918ca96125a9cd6e83)
(branch 37
(block 7 7 9 0x20c3889b27afc272714184f35a9c3de4e0cb2c9cc51a0e529718a539d68097e7f292a89514e6ea24afba28a743c5a8b5539fc3ef0214ee576a7abf829394f45f8eb95a1e2cd0d4f59385051c245193d4ac959287dd6525d16a25c62a9c93afe1a18b192d47ba2b059e8c716a59a5c5c96aa7127958b572afddb11)
(block 8 9 12 0x149544a8a73751ca4adf7450f7958285dabf878b34348488da735f92dd428ce73d64ca4454e5119424aab538894ad5462d4b36688b1663ed7e7f11651a9e1a304b37ee247d833a96323ec29d0ab93c881a9c549fd42232a70f58aa32a35a895a5472c6c509370f5fd346590f6690f7e94512e5fc3487bf4ea25ca71069eafc388c12fe1a28cb3668b37e9fe0a14eef0a786afc304bf868b37e901669feca525512a29cdd4728b59cd1453a1e28cb318aa73f87de04515caed4f57f0517e9c8eb95a1f292e89724ebf18aa718e21b294bb346296a2a38522b7982cf45c8cb3dd2e3bd4e182b33f893cac5a952e55fbb6220b593a5c84b1c7dafc49cce106509345a98a792e88cde495b0eeb9e8eb18b2786a9dfe33)))
(branch 58
(block 8 7 12 0x21abf094c24e635a5c5196a7f15a16b156692786c448aa1aff09e20d7e31cbf11566a1b113f8c72fdfe2706b5f86b31d2e2fcb53f83ad16bf10635a5c879fe5225caab1c31e2a93afe2213656afc418bf35a5c1d6c9519fc2cd2e3258e26cad5fc44962631521b55514638835fd7dfebd050a0c8b2787ea2cce166fd17e50c34fe17e4f2025f9fc2cd3a5199c2fc9e24a8b33884c9c2ce1b2b142192a97ec94ff89138b31528b0b33fa6c59925458599fd37891165987f4dd947ecf13a33c45c3e1a21e2b57e8b278bf17f0f3f8a117e9b0bf939ee46449ddabf35a5c898e64593c2857e142bf879fc9646cb512747eaaed4943ad7e09cde6aaed87cac5f96a3b4b54d8a92d52f150fe25c4652eed39a447eb7)
(branch 82
(branch 37
(block 7 7 10 0xf71ad2e20c6b538fb3f84184f35a9c77a5c29d0a185467f1163bd2e3bd4e0f2c529cfe5d9485152eef035a9d0a185467f07ba9dde16aa70bd31592a33f886cb5f0f55a81cdd68dbbe323f480c54458738fc661eb7)
(block 8 8 12 0x8d887dcc15b5533d8ef78910f4b86b538c143cfe2d4fb22b1907f4b9096388cab54f897f91b2e655537b1dec4249e164516e66533a459e331361ad4e14e8528cfe31c35a9c19b19638ad53e25fe2362537321e9bd8ef61670929d23896792512741c6441a130f1eab55b89c35884b956a0d68b2068325e3255433d36555076305ba0e3e42463bb65375879792f34b13dc2925bcd8c87b141fc59a0cca25ce6917d8fc5991915a4a85699d06c9519271f70353887b3459bf43ddf68c94987d7c6645487b3459bf4212c95188b63841a8cb33f83f9ad4f5f1383facc7d9638ca9c87a5c7e43d150fb678fb2eb19a4841b3464bf4326978db0c94495f6116b1b3633451458c8a8d866e24a8fd848fd9e973dc492543c2988b25d064dcd6a122a455eab501ad438566884c064a24a4061389203798ac669a5d))
(block 7 8 9 0xef09772afca4aa337139bac644e9430f22a5aa1e45450c970a54539ba892afe8a3f24e4957e455252a33d9b90d4561e43466c943bc9a17ae53cd14b3cf6338921a2d61e22c8310a4ead41068535a849a7e8c721e7f18e284a35ca0c518914b9ccf34d))))))))
(branch 178
(branch 43
(block 8 7 15 0xf3779677fcf6132719e5263725142235d61292cc915ebae2a43480d9e96bf07bca51ba7833e4f0d7694f19e4352b819288a85ed7a56a0d4eeb2031b5f92512598a57155acdc5554e056d56c6a7bc862a5c126a3a588329b87b1a9e1221276a5dde0fb4b67879d342b68b631d667b948a8cf728f33970eb50cf93a2aed23675c966e1da3ae4b3917263d2c779032cc56a8d9f27b393940c77c9c7f9498ddcc49c5570b098681830d4bc9dde46d7f63bf9031ca9e91b92d2e9f1922a2d3192323be1b3115186ca69e21b190939faa186ca61221a33e32ad29a45656bf76c3c929ee4351905ed8e1b29878ad10615abd1ea86a8d4eff9384e63303067d9e4b4b14252d4f27b083fe4e40d0f94a5c08d86a8e4ea712987afd8afb)
(branch 70
(branch 103
(block 7 6 11 0x3b4a6c548a8a1c65da1cc8ca2a9316aa39bc6c818e54363639446ddb398c8e54349917246e7217e834cbb4306aa18f3743eaf6b8acc4649ee037a6ec68326e4561a9387cac4355a11941c0d4e2d45a91976ab54631c63dac8aad48c9392aa9cc64488b9218cc9b98b233938690f15b19218a1489bc42ed0a15fc252727)
(branch 55
(block 8 7 13 0x1cb4f81da4819035ad14808a7a6c545097e465462e4bf28d1e2beed22647de6731b1ca53c23e9e66cdc86c3e36434878bfda69f030c776a9b398c8538bf4dddb5514617eb54995f4353753d5e2b310fba290f9c8b50862fdd6a78acac5c8ad0ed3947dc355a935f8ad90971a5c71926c718eff5183f8c71ad8c0954367b558485ec2632ef2325ac1fe5646549bcd8f2e424958a4c25f62b48c916f36311979daefe2aaa3292f30ce4354638d2e2127d2f31921d8c8cdaf0eff22a0d6978c8c50ce21a7f5f9d6830e258cca9316a62a8c42544465e7453c8bd7ed7d4f27)
(branch 127
(block 8 6 12 0x8d9c68f20ac70d6bf11e23d5a4d88d9fd462c6eb22b311d72b539a44258e22c419ad7e2c6eb2323ae2b311d72b539142fe1222c49d8aa33f84bc9eb612f277191511575cc475cac3587585c8ecfe852d62f6c667419632134951c9d4e3318e1df19939150bf8688ad8e3327bc85194e25ca78c8a75fc9e1227225ca714ea3b0c9df66322a464abc5662213498d90d5242feceb51825541cd7ee586bec306aa31cbfb383ed4ebd1cabfa4c264e3ac17f3d84c9e5693)
(branch 37
(block 6 6 9 0x11511e1467f23e731b1398c93913951b1e361c64344cdc54f572323957eed8acc432c7ba8c28499418c93f546a73f8434fe835fc9c5a6b658c93afcfe5fcf308f2fec679b1c17f0d22b3741bad4f2b)
(branch 25
(block 8 8 11 0x1312333911962aaa22aa7236bfbcad48d91b98d3c2fe4e23c479ce32fb0a33f97e58e570914e112a36095a50e72232ef0b9249fc5398a8f1f63b51e2b57e17267538bec649c93afc9c9275fbb48d97eb505fd864efb7a82d43e5f19c6388ca9dde31cb529cbe4311e23d8e1ac56a4d7e471c6226a73388f1eea714ec7a1863a9d7e4f3891553cfb0b95385c94e8f6391549d7eed9b88421b5717eed8a86b17e8b0fea38d8a743c53b1e5618a38d82a329c53afe4e99)
(block 8 8 12 0x58c44e931b07dbf6932710da88b5426c72b10995863cadca2e47dab61a53c2fdf6a118309a491516ae5798f516b150d85ec244797efb22ab5109d429e2a3ae564548a9e64e31c456e2a78c9554ac45662396336d047c658b3d16876c5475cac4f6132716a23d5a22b7153c643623254456aab19ccc3567151938a79ccac464a89558ce661a4f5192a331c2ace2a3274e65615d384351976a6c13d12a311e32c8f2fddaad0fe3d57eb522a454fdb885510d2a52d1549e1aa7109a48d9093ed1e4c487c258e22ab93ed7e0bd8ca3c84b1c56afc45662106eb95a9c8488f2fdf611b49afd6a1578acc4b188375cad4e210fe568bf5a9151072b53a64d246c87919a7b1c42506bf1392af15988455d68395a9c8a27))))))
(branch 91
(block 7 7 12 0xe518e5383e9bd46bd2b449c939ad7a9709d3e84e9f50d628ed21a7bab4398fecb4b8cb2023eab5070f043ce69b28d0a26ca34189e9eac53f82754ec52b5d64a51519f19a1853a04e30e59ea2b371ca9d15a4a58af53ead4989630a78cd144cc6c94c3f0228b1921325a592921abdbb43192559bae4ebf)
(branch 103
(block 7 7 10 0xed24ead1db0f09cca6068785cc0ec2fb0e649892ab63629c418ed39ab64ebf13a538cd125398cd51a556611951a9c8cbec4364e436372556b2446d322647f46d66117035387d11b4a9157aacc3aab546604abc5492a334b24b0914e5992b5c9294945c63672c655a430f73e9397a91976d848d899252ad81c4d26b5)
(branch 55
(branch 73
(block 7 7 10 0x48ab429d46182b53f9f41833d3f4fa3f493c655b71092a36bf5684e9fc0dd1eeb19697599b45c9663fc2d55a670adb8a8d4e13982ae58e2e31b0e7275fa543fd2e1cc56c6d7e232a363b9465905629051313cb95722e46484ab2546c553847c144e9fc64a5d662073113a43c7dd46ab29127768ed8d8bf72c655b0d)
(block 8 6 13 0x2d45aab44b98ee506299d055398e29d7e9507f53a0a5850f414fa29cb3758a72cd7f0d0fa206c5538c519a9511b82a756626c3b52a3ea8c3e90aa75c89712ea313aa712abf5aa040aa154cea3538e310aa7638a31666b07fa8a67b1a12a74ba1e15f53a8a670b34b8aac9c24ea3afd2d4e7d7d81fd2eb3212989099285999c495e67d8ca9d6a2124969629e4e830feb35faf4236bf5689b23c9887f27b0993a5d661c6ff1ef5f08f62bac92c05462322aebd8acc42f5067bcad252729287120cfa5fc9d4ec9))
(branch 127
(block 7 7 12 0x7dab4b516a23c5a9727f51828e4f3d3f45c98b0d5385ca8ca58952764ea7318b50fd6389bd0dd61d6b584be5ec743192e393a9c7e8107f418c96386b5f820d7eeb1925fb1d4e2b463a6c649c6a319245632a58bf4ddd60434296b119aad8cce831922fa8e4ea719919056a5e33270c98a856c664f6b23309056a9ca393becc6bd18a21b195691ba78bf848a8a96b08bf62c9df60cea71297aafd6a93)
(branch 175
(branch 73
(block 8 7 14 0x4647dca45ac249490352eea252929fec6464554426ab81c9c9c7d8aad8e1329ccc34478b963892d2c42653518690f77e1450f024e68aa5d9c29dd62b61e1fe4f2b1255688acc472c647bc96da49d131928f9e8971154bb045cb1ddaf3047b04c57d886a9cb3828c55a9250c72a30db1c9c8695b1b5fa642d5da2153d5688cab6e218e9716a599727f16a2367356afdca2d42f8854797ead18e5fbb52a236bf09e25c8aa3cceb30fe12a569cd7eb5368c743c53bec7da1228d4ec91258d83b7276393afe1a21)
(branch 76
(block 5 6 7 0x478cb3154efb18a1e54e59c142b50659afc2cd2e46d7eb5)
(branch 94
(block 8 7 13 0x43c26cd6bf0ef358e328cbea709e29cbe40cd68f21e18aa32cc49506a7648a72cd7e7f08b20640ec2fb47909638458b2830feb35f851b244593c519165f17e7da326b5388424a8ca8d1e0e38ca8d8e1ef250649fd071553bcc31d1e43c4d946473f8a32cc5fa2c9e44c9ca4e9ba0c7da32a32f875a02bf1df193ecd60aa45a9c08941a9cce2d4fe04341a9c5f6310f11e1554f1941871a9d6a49d7e7113651819d7f6353cdc4b9c623d4e2fcfeb3108cc8c9439494b129538a3324ff6328a2136394e661a2629eda492d2f0a17e8340c51bdc46506648f777a9ef64e42529cd55076395897062b24fe47a8c768c933b1c2ccd60e2833fafc23c80a2ce20c564a74fe1da97256b542856a245aa328541a9c421279ec24808ed98c5495c9428d1e38d8e454ef53c65e64b)
(block 7 7 10 0x31c6695a8f06b5f89b28cfe2cc8ca8d1fa70ad9587f18f2b7292522b318694b5470a23cad13ae523298a4b857992c2fd5a3ad1b598fc8696a25c489fd661fd464acfd18b0d538a324a2a36394c3449696a893d77e14818a37b8ed1d70d53dec4d96610aeb53cac963b4b51d61fe36b31c612eb5418eb59a9c7e81))))
(block 6 6 8 0x10d5fab44b8913facc8797e2fc97598c708392a570d538bf5aa646396a25c7592e7f5985fdfc81d3d4e81))))))))
(branch 103
(block 6 6 10 0xa2ab45c87ba97231fb1b9ec049ec2449d4e515cb1928a28c56a9ea218e51a9c5f9cb0993c348085fc0464ce449ecf197f9017e8bf2d5eb15)
(branch 139
(block 6 8 9 0x28a436461fe19d273747a8c29f2326e7fa8e9647c519e428d8a8f75891d3e06a724624c3fc8e36bf10da48ff296e522b2ba2882a32ff3f672c7)
(branch 55
(block 7 7 10 0x21f2356a5c49c40d0d91d3d2e0e3a7c6d1ea30c52f6122933948d19a7b1c4063627b0911f72c6696256b58a91942435886a64ff6310d56a4e4ebf145b19633dc2fe2aeb958ef21231c80b16074f9192b524a8ad621379b1c34868b584bbc3f92621b6391afe4e20a4168af70bf41bae3ea7)
(branch 43
(block 7 7 10 0x14b1d72b8aafd230eb49c61e4f4baa893d549bd16c71912b53919233155f93d0a79cc543bd4e4557f19bcad49c90d8f8b921e29e070d446464348dcf6334f12b0c1b0c9e1a43481cf62229c93cf487c7e32fb1233f91e464919458cb158e1f658e32bd23e91b154e25c63a9c72a857f09)
(block 8 7 14 0x22a8d8aaa7b672c30d938eb1f684c9e564551b084d553db38ad424fb86c9c7590d14f373ee4f2b1091546c25eb6436c617f675a8e58485fd85677dc9c75853cdcfb93cacba4551b18e5690d17f6772963424864545fc24b3bed23272124ddd658cb5424fb93caca22368f0a3a58a92e506c712744ca622c549ac2a46b75c7d06bf0a323e95a0dd647d8ea71391f23f1514ba887fad91943515b1c9c56886c9d7e31c868ef8c882c36a32753daca6a7a306aa49c8f89793a9d7e2fca717e2fe9a2feab278cc248f81fec658d46a710d2b52ebf93becc64551b0a7758bf106a763c7c5197e7d8bf5a8e32d2b5d0c524318e355bc8aac34bcd270f6353c9c272a77596b17e19d4f6393cac66ff)))))))))))))
(branch 113
(branch 129
(branch 151
(block 7 7 10 0x9b24a8ad7c8aa4e0ad4da7c93936a7aa866b1c9f0cd639154f9bebec90a727e2a3944fd8c88d45923f4a293d1750cdc0cebe57d1e0ce24a4f24a674dd4c3957a446a2545276b538c54953efb0a5258632f8a535824a9d529cc86a6ca893a434e612d767f5b8868afc94526cf1d4ed14475824753b39037d3e3b51518319764f08aa6efeb588ea829bb19fd4ee7)
(branch 167
(block 6 6 9 0x141282a8cf49b96d2db37648c518a5dbf4328fd80a3dce3247eb9e7325192a19fa7383044f94ead7cd54b287ea949e3042faec46936a522ec54bb9ea31d09f24ac9af9011fa92be66f1b)
(block 8 8 12 0x92897496821932503954f51a9866c96af119b8cd2d49b8a4c5439ce5cf1b1014dd92315f61528ca0c3162afb889093e42b5930119a2a7195e4ce19afdabac5cf25136629062d52e202910ce49a9c5a94e830398d69184a5e320c58d901a2d545c94f510a71f542a8d8dcf1dbfa7c6898fa0884a7cfd14943672e78d909212889fe4e5e45683cae53efb08ac253ec90c54f83154a9f13ead0ad4fdb59224ead2f36d18b3d7dbe452873279464e4c927227602b71413ea02bb3f9411f2426ae5147cd5ec232555a09f4a090daba7a8ad645da13014fb9e4a2f4a08c984a5c2c61266b1c488569f56a2b4b558adc5d886b1df64e44193938adc2367d9288ab3612bb738fb50426cbb84b9d927f24a3f682304418e2c77d85e9c43050ea373a3e535f)))
(branch 141
(branch 115
(block 8 8 15 0x13d235f0258be2729d31a46be7f1725e992a722a62856ac477ad59a0a5afadcfe2d4b92e25c417d8f47571726289daac7c6683ea12d10c977b356a4358a414e95cdfc62862aa5f252418a8f52be70f5f39a7c099a8dacb5dfc1cd4a56d7d0e58c3f54eb192c25af952d5c254a184915142284e6fdb88595fb09a4d7c5a9055c971151b58bdafd254b1f3f90d1ad6b193551fa86d5c3989521210aa558d4e4b0a89fb09b59ac2827d9294cfe3f4648a8dacd6cd1d282ae4ce5c6af7f050c25f241429c35c254afd336924b51514253bf6e35f4faec2e4fe1727f1d9712985cde45e8c139a3c429055c8c90a77eaee127faf8465098690d495f373232434495778b3f860a3c5e89c92c5ca7c767fc3d7e3ea3)
(branch 145
(branch 79
(block 8 6 13 0x8d172a79fc9c87e94d9a23a4b6bf393facc668b72788d152c92ae424fdc3b34ce294a93f9acbf9570a74684fafdfd0e08d5393c31e9e18a285fb09bf88eba4406878712596d7c8e2a31d3f4869fb871437f0a17ed7d4e7f0cd3f6fe6725901149b2aaf7f0cda4d7c25b01ab86893c50ac6e611afd1417eda492d5efe434a116ae9122ab87184c070f4f35aec489715a71e2848eda45a44f928fd1df39a0d96fe31462977611527edc43f61b7fab8cd0b768a44bc866a1a91a4e1ebe314415a2b90e5545871a49eab9612ea4070f0911a508bc5081f5aaccfebb15127971abb369e73)
(block 7 6 10 0x2dc5dd3c3e4489f2c91f26759bbc24b5f778b353c4889e08d86a0a9163d7cdea717f5e88691d504e77f598fd29c5090e0a1809ad6ebf8a104f35adf0ebba78b8ad44054a4354ec91fa14f015da3414a5f5d9250a118d76fd1930d53be6be7f))
(branch 155
(block 7 7 9 0xa0d2493be429e027e8a31936925a2960b5154d3c19c24ac959be50eef18e465615c8731a24f31c3a53db1ae4808d18cb36921417ea8482b246496aa97c92518a34542649cc3f6ff152e23be623bc779fb45a4b363a9f)
(block 8 8 12 0x4360a0c92a64aa57cc7c4f8b931cfe27c3a572424e9a09fd6a202bd0bb7c93f550877c8a55487ca1d774164851a7c28d1e24c8f63887172c74f9a45468216aa54f85a682b90d69f549fe0b4f0fe1fca4916820d1a483fad572e92924064a1fc9f5ad9429576236db41828bb09f5ac242032564a0a27c5491b05b6892a1c8f152c796a95f211e27c4793ed196a8425a59a953eb51ca0fe99638296834914af9479492cc5d98e1762f39b3433692b94fc14675f2328f8415fb7fb18e52d45eed3053f69e21a82a325bc7c232b9232415facd4f8b30cd4f86498d4e23ac95999c475927f77dfc5a91d828e52d427d1d3fc156e254b523ac9778ef04f9cddf2d0fd34c159b4fb988c992b115a5a8ef64d044256a24f254b449e130d64be44056e25a9f08db6d2572234fd1fb6566c16be6f))))
(branch 147
(branch 127
(block 8 7 13 0x556124f496d56c6bb0e611556b04b90b8dfe6ec51925ca0c5c9070922a8697253537282b962840d957afb51831952c912a848a31fb418ca0d76870ce1ccad648fd1930d0ce244ae952b5821cc7f6288aa1ab521a52486ad55a076fb14a46d052ac1282436c63ec4ad046ac52f884d4c594e2b12124356ac94182c61319058c66121de835a99c35821d04256825f519f4848b59e8a08ccb088695c0e2335ad8f228351cb576970c61f60fa6f265936341883058d8d06cd22a3948631b252e19c0d2ad283098ab242c6aa0f31922315bc817ebe1f455b1c35f6bd0afc36f207fa1b261254421a6f58d55f6cd518338e522ab5a0881234454a22f486a3486578cd8c0c68d8c88d0fb4114a2f8cd33c66c69703312e432f850a0d1931d7d76a7)
(branch 119
(block 7 6 12 0x1fc731fa928fd4b646123413facc07150cb4aebb1633f81fe4a5ad8e8210ebd3de46a72ae3354e294a70712365abb688608c15dbf488b14182bb7ea968213da6c741776717769312102b51d69b638ec645d85296673ab88ead45a94abb0b533502b3b1cb6123f47e8fd68ab4628629cc6692d62d8e12b34385aa4c6688e862b26d27325a554cd798a6879669c48ca163b6384accde97)
(branch 143
(block 6 7 8 0x21b5f3ec86967125c3d7e827d9fc648fe1f2831925f5188aa0c2fd7df6c70849150608d79a8c519415d94179a0e32b7)
(block 8 9 13 0x48c8309124664a0c86a70cd538d61acb321848b246b2cec6970f3849412f3255fd06179728c91631984a9c6b1222449d192326330953a0ef642421a92be54e8310979a4ec6c70ad42458a4d8e4b4918917eac4315fa26e8379d056e7321a7e98b7d9094e6a63f4609637ec547eac309a08fd1230d1fb09589555242361296b241724f5837f8a89edfe134179863becc9096ad5e625a7964c25f2a310d109b8bcd92434fd272fb9488693d4b612c94685aa4ea64b49ebf47ec542569252612f325b11a086490d24b2d5aa8ca727a2d65abb27a30491aedfa0fb42ace1a9124a1925db167a7e93d2f32596a95f27f0b3cb47ea8d6e1f2a3192498f92330d51d8d4e0fec7232a70c9518b3bcca36391c598fd519150c7a0c657228c8cadc868f351992a7489bebe434489f21bccd86a9df72f))))
(branch 123
(branch 177
(block 6 8 10 0xfb4d9310a727b09a99f30d3f90d97ca49b8a4ce60a066ac6b25049fa4d7df725062a5e824e45aa5c2d52f3777a5f1d)
(branch 57
(branch 171
(block 5 6 8 0x10d3145cc141dead4143fd7e1b2921b2513119ac3b449692d79ace1fa9918ad1b8e3d3f23)
(branch 195
(block 7 6 11 0xfa396b2c51f76b1053163f67246141518fb4fc7d25293234ed7c316ce2de9e18b09af90d0ad88b143f92e136ad4fd7d9a57cb884fdc59b11495532d23eb397159c4760ab7a781be9ec90cd88beeda29486becc920296949828b186a444b6cf41afce420aa32e23eeda9f8f8445f71fb590d084be52f4891fa0cf482882c7d2348d26be4e43365a436531120b1f07d8294964c769f51)
(block 8 8 10 0x28cafb147995fb8aa48e91e2bf094fb34889055c97123ca6a7d9b6918f8e891d7d821df8f5ac20a9f7dd9c94a4a4444ec15735fc088ea6c1bda29f66d14af9232ceafbec4752e2e5f74f488c6d3f073925a92a3e23b2d26e21a7d96d469e1723bd9b6924a262f3bad6447f02594fbb398d24b5fa7b073915b57dca202fd4a8e54051d2c8971f6c766d14ca43423d9a2b4b74bcb447e0a41447e0b51a7a648f8ef20a5b9729f91b443251e4398e524fd0c596a1b114fbed239f)))
(block 8 8 12 0x8f125538a74bd7cc60d14b91d24aa94fa9453d2e494b5222629faad4fb34d6125af83fa4b5f96837d7e46f32463166e1f2b55486f29b230b5568cf3766a7d3648c58a3b3723e426bf5124a29dde1fb234fd5c9689ba5aef53e3a9707cb96a224afd96911041c453f2d5caa423b05a78c921323af888a3a2d60a9f8f91d0d1469371f24b232bf37a288d23a475de9b068c455a9f96b34877b11d2848f8b58ec14fba2886ca51d1f63ed231fa890907f648529fe9f290a4c141fecf2da7c752e111222e50bf058fd447d8fb5c85abe64b2d5491d1a29714ac92524364a54c5a4df1da7c14435824954a20b115cbee72a3)))
(branch 171
(branch 93
(block 8 7 12 0x15f193250c54fc8c94860b9e4a14a5989743d3c33880b954a9f91bf4aa91e504a0b9dfe1414b8b6dc6bec90b8b05fee7988c913ee792c5479a222022d4ce38956460b53f83fc95f37b08f899155a9013e447b05a371af88345c869f22945286e6b60946971fa668fd3352e8f0fd738f31c6469fa78a10cd50a3c3991147d7c4954a2953ee722245d4a53c88b4486c5eb297778974443beaa25e230d22ab08e7b3d044ba263149ed042f4e3318aad4588ad1de2950562d04b11624a906a34bc5dff2d)
(block 8 7 12 0x499f49709739c8d17064dc4e60cc0e2c54caa52e505364942124341b2484c8d4f5f22e1097c9cc969057ed8ebe8f0a09f65a3f4c99285c95f4d90c53ea23f47cc943361ab3d3e5a55479ae6127391a7c3264a21b2949492925af9cecd84829ee2f31823067264b9c0fa330fa4b096a773a3c729414ba6e39cf3afa4a9f060d561aa08c1101a0883af9419bb2454c5edc6bee798bfe2a1097c9710cd5ec35cf5f20227266c3454c5dce3a484be6be8f19a202cd68a121f2a9928219e6692e33716679a5c19534de6f63cf1e5c4799cf475f8aa7c20c4fa5e222cf15a08970e7608b8d96625c683155a8c518b11182b89ce2e6bf1584886b2423d6214ac50668f4a8b6aa506978bbfe5aa3))
(branch 177
(branch 99
(block 7 8 10 0x1f72d05c8fd418a57dce48c9f709928a50de9bbf44199a14b194bc263b7f18a4254121296de437a5a82d963209b7ccb48cc24336125065b659287dc2450858c959a84bf6535f14a4659224b197e886c945cc5e5b2f)
(block 8 8 13 0x8a87396bfc2828f96bbc1ad3e1ac35c251e0e68f1b81ac8f96c24fe27c2c59a8f10e4251e370c911e8d969410b54259331101b8cb62a12d7ca7e4a7f23d7c3f51e23a5bbbc466e21097ea3d627cd7c2325048bac50996a3dff871b84ca9c426feef117b38849171630996d9dfe8f3388ba132d052c263aef1937f1415e91a1f96e3e47cc950a08e1fb247ccb6135f3fa0c4f87ea3a7fa0c871b89f33882c5c4162e3f4418b539bfe2a59025a9d2914f1d8aa142395f198132a11f8d496a3aaf91ce65fca4d7c9616e509cc4c94a399144694a0e650a66529541c24fee723a5fc192a0bce635f21a5058aff8a877d9c9e8469fc9f8ad7c4781f52ac57fca456c3585a95c6f6777c76122a2b1058d85ff8f0529ac5a91d4886b528dddf6709ed06e21df758c8d11df0988d7e5a97))
(block 7 8 10 0x11920b170e582c548e88f1ce2f2d023a7f72aee461771d8cc2421319bf87324b05125968e54b6a2b128a4965b65af8476a3391772da7bcc4953610d5dc8e12137254265af90828b2c96337f4f92525292b348c87307341a7e4709af85a63b2d11d8289796d469efd)))))))
(branch 104
(branch 123
(branch 79
(branch 65
(block 7 7 11 0x163591f2f312a2e687ae60a50c389459bd7ca194379d5c77973415ac442d65a8290d1639bc161f2b05acb4b3abf058892d25ab516b112570586c9c3d5622c66e262869f36314bb3bcd6a13754cb5272ce86d7e0b251ea57d6e49492c44f519a96c1552334c10e2b524e9685716b115496eb9b08c11fafb50c50eae5724e8295f7d9ce8a33482d447e99b4510588c9e6f23)
(branch 53
(block 6 6 8 0x15f08d45c8c8288f5092ea9097918f952ab44154ac120a25a734b88b23eaf9ccafc6e46b71162b52619ab727421c6e463344954593a75e6b5)
(block 8 7 11 0x5adc44e572fb03357c9e1735b2f85b8715ca344c5ea172719692d87ad4a7230be48e86314629055ca34669255cad4a6f3082a95820f53fc349385fafc157208d5c9bc4a8f33e9050fec15c94c889254291b3070d468b95497d6a930ae164fb3786f082aa572b52da9706f08754ad57247d6c3d5055c85ca461afb2f8869eb390b954c1421a9cc9d8248d6e8d0817a972b529a8c589de468b920ac13782864b3723f0f11afb4386f08d38c3d6e20ac52e450a94508a2c8dea15a795cdcc879059390592888a5c9bbce5a24ec51f23d693451ea82ae6475b20a2471f5b886a35055ccac588a5608f5257055cbecbe24ef526efd182101669017a9f56e3130f5cc144258221f0d23c86a4643471879f56e25a86c4491838c3eda93c15728d24a48d6e1facd58a84a673)))
(branch 91
(block 8 7 13 0x41bd479d2c95851c25e621a835e486a828725e95bd54212f66c447a8222cd3d56283b98519c43356283a1c352f2d2b65270e3d4969eb29b39392e5de424b91eb290cd3d4ca18c419bd4eb1af89cc94afd163f231462571fa2a3612339c0448e8af31e74f21a29745a0c7d1b050530ed41652f3458ed52482a37233192d12982895c16c6cb20a4342e51b05c394c438b11328d38a3ce64b55325a98ca44e6524165a25729a9c35070f)
(branch 83
(block 7 8 10 0xf312279b144190d49892c447c91b0d9b8f5153379590918af979ad43ccc64194518d2e494c5ce47e942835196363c172714588d318b541d7dde17b3590c11b3908d9cd14dea38fc8c938234c6a512547b344959abd11b47ea6b98087ca9449e8223f4146ae5e705)
(block 8 8 13 0x27295a22fb086cdd0a4455a1532579ad4a78b577852ab4399119cbec444f992a5a4351a54ad59e1f67aac411a9d868afa360ab907d2e4de33d064b5e6b53f9050ef2659a52ab48892f358ef12d87a9477a1d064b51112b97c3526b54bb2c93860a0e4632d2e9783f507236792919f27093c34de47d1efb2528f99e7ec8c7c9720f948c9d9f2d06586858c34f9508f9094c9d06cf919f7635687cab4b10f586a5c5c8f94188d8f87aa359f230de2e51e21b290b937886ca4ff5f418515727a9fb410be2951f2f48bee7213767c8c9286f8d9458fc16020b9afc9cafa6e5cd6c2c55224b3725eb68f0b99282d53a7faf8ed25ab567a0de6a3))))
(branch 117
(branch 95
(branch 89
(block 8 7 13 0x97629535708ac9d191d82f653154744ea7ce249c769274c90b4521245527a4ca5063b44262a93ca493896c9d070dc19ac8795240487e1ea65fc88d7f264449392741c3487893a74a0a1eff29c18a10a4c9e3a40437c74e648a743a90a3b4e20e69705739a7506b125a80a1c215272453abdcb9fc4751b8a89d185da16793c764a1cc6113b1180c7c7698a18a9913e5713e73039aa5da4748ec058a8fa284cbb5091622d5072d948c510a4ca0e1abb)
(branch 129
(block 7 7 10 0x2757f57c57cfe3182b90e2c52e635dd0c4688526552475622344751aa923ab1cb842aa484ac57615c1f8de2bc34b588d1c6ae37885424ae3312786837c9d3211a1bd3355748ed4e830a8a363a4a44968a94aec8aa4b0113a1ea8d47c768229c53a34948718ead6324349d21a4ec44274a941bb44e81a50a8353af48c91110b0d93837a74276028f1c63a8d1164e901112868ed0a11f83106a737a66aa6b)
(branch 65
(block 8 6 12 0x13b0d21a9904ccad1da891da5a3417b2d476aa1fc5aaecfa2d51d74bbc8e876c54bdd151611f254742bc3d3aa91523584b539150854684650a8d53c344e952274d645446a154eb51b89913a711623bd0a2c4e2611324b4b88703e3316a2c4c216a868dd1a6b0875498c1de975895211b411632dab95d762a42a4af6722a5250daa90d73dfc94a2b5f3fd8c9685dcb527869291531d2ab6111e5dcb43091d3889f60c9c5397a2d53e27c71c6c54b2465291ff2725249d67a0c550a58c4ecac3f92c4a51d4589bc364e12abb13238a5e5a6910d93845c54ba0fe27d17152ec6d969f56223b1922b2d11596a1a435ff5f08e9c52e8ad5e1343)
(block 7 8 9 0x11543449d4e0888fd62a945c74388ae25a5495cfe30e7aa551ebb04353ab93f92e11aa908d54a3c58a5e3a1338712a5721c58a5d7663093ac53e28b198e880a575f2022c54b8ee5cfe0873fabf452ff0f0edc991d4dc4748eb070355cbc9eb673))))
(branch 83
(block 8 7 13 0x23a8d21ab311e4ad1d86b142a71d8888fb148ea34ef7a95f10b1b102c58a8629bca31154364e77a0c77d4c49d2622a86c9d06ffa5893a0cf30ad49834ac5062b62aff9bad48191612a8d09f458a8c75e6b538858a0c29906bb47820c968f043799bd4610d107159bbfc1aebf1f1b91f1468d8b9252ef41dfd3722a5445c89ba0d6246d1b7176876d9410ab94188346ac61b5f2786b1622b53e831221acb34f833519bc7684695ac510e4758ab586d4427cdf1b938b118b6508d15ab1478837fc3423d0662847d7ee68b05abbe3b094bc642e4fe5984654386a2a837f8cd2862f6aa0cda89fefea306f152a30df0eb38f82792c2449e4f9ac3f88710ead25a8c769292ab395161a19ab1154a98aa0ebee7)
(branch 79
(block 8 7 12 0x929098ed151b434599114768a86a5c668869ad1a14a932cc5c95f52e1a8d182499155150dafa0c9e434a299a86a34a19e6335fe2cc476cb8311d2ab361a83938a321a7fa0c4355ab321abb4bc6488859d4e2a167538e883106b386c3c10b2b3fa2a039a754b1d608479cc278b12190d3fa0d7247c8688ec7d4b1959b9c3d5de4b6321df091472d22a1cd4646cff2ec641aea65188cd15e6b1a6892bd42969a2955315a0859c24464d61c5668110660a2b451465cd271b24e23420d1aa88418e632ad16656d06711494b20c4695a43c8327c64870d8e87faeca90931169743cbe07338a5cd610cbf9ad075b023d16be2ce9611c59d2e4e87c7e22b5)
(branch 93
(block 7 8 10 0x2650f08d5689311156a0d6a870a60fc1ea734689d0657c8e0a68d4343bd622bf4314d1a470cd1f85965b5f1b87683f58d7c9e838c9150b110e8ebb50729157818b159c361e8f28a21a8f519190875698b518788321b0f10d8ec6612434598404c6b397838a0dde8116a979628695a0bd40acd465704baf96605faf92d464444a9625741a3e5a97)
(block 8 8 12 0x4f07113e3e6f17a2e496af6020cab12f515419fc5e9e60655ea0cfe26f5b97a5c4b85cc05ce4991522e62a5caaace474fee7ad8e716243c6458e7c94a5a799fc93af8b125480ab679a3428b1d1439cbb58213b4549572e78fa3c879198f90f1da2bf49a292586c7d0e4b43890d1e49d9ba4c389fc08ed44e353378fe4649d0de59e5a710c61e49e2d4389f4df3749cbc4353a524589cc127aadfd630d2535338c3d2e065589fc238792792f1918a4bc294d220c6358d7cff0f04ec34ed21a5cc3c80a8c569da4f8fb9d1eb3)))))
(branch 93
(branch 122
(branch 95
(block 8 8 13 0x58d5d270a59f56249ddb7125a868a4c9e371d1622d4509564e629741632da191d8f9fe25a9f1271d08b4f87f49849d0c96d44aeb18d8a72a446e3a22c9796ac6527111a9388d4544a5db27a094d0ed93c545c9db254a449c93a5d065cc356285115b293e28450a4caf9033a89567812a53ab95c2992e86b13f91b0e6b900d4f2b92792e2373122f2d4aac4a14682353f016281460a9f12d3492d2bac414c738d83596a35528f131869fe24b1521b27125a29318a85062aff93d8cf248c436534313e58c55161b441c34236823e6961f5628f968f90b347a7c29a9c06929a3d3e4b445a965f7c91e3699)
(block 8 8 14 0x5cc74a7c0c589298ec9c46c8da363a1fe1ff2767a4df220c298e67f1161fd06b71277fa5d634b2528d87cca424c7f948b7399254791ebe2dc5b9cc47d469619e5bca41fc57cfe8d5b9cc8488d5869a2342fa55628f4192917227cb98ea342548689594b3d46f91061fe9e57d3e20c0d2a34195c4a827a0d467367ac56a1c54f3bc7795c2527f56e9f0d03f4d2955887d22b694c82ba8d1a8f4bcb45ba5a3f6968f849cbeb11728d11a4a50616294a0d4624f65041add63295095c2c54610e990995568a13c9986a0d1a736794546c1c51ab924e49d421f49524e929274aa84ab899a29578da34d6314a1599cd3f23123ab90125741252f9af8436a31f161919729f16386bfe4e47416646d7d1ef9027a8e3e0e6f9af95791a7e3705))
(branch 124
(block 8 6 13 0x8f2154224c8791f5b46bf446a1e16346a8446a1a9f5fb1413f0d428b320c59a7d46b5127a59faff027e5b2724e0a74fd461a1014fafca78da360a2a2830eaa110211e7fa5ea295086d0d4e29ea28d7e9452552307f4688559c3dda26446cffaaa355a9116a11aa3106389670f47891a354e21a7f43c538a73492335847d2c53c8c5e8d0a73f8d629d66b54f827e4f0521b2312984c3c599324451e11e812665207158a0e1b2d4bb345f856ebecd17f250977e8fd166736692d2657f231da7e89f668bf39c9e8a25a972fc25cbf3fd0c66b14a285fd0e5b279492d0bf91a5b452b3050a2c152393a1e20cad52e5acd19a28a8d6286514e855ac261a44c9318a93afdfe87)
(branch 118
(block 8 7 11 0x2fd2308b5f8970ff2fbd89312e8e9c45faccaf290879fe9f1b099b282dcca10aa92bda65287091da4a29154bcbe520b33fc3e362a30d1de50c56d56523be37411552aa979484bd8d0f86cbe4e12eef2321834591b3c48e8af30a78d92f43e1b4b8ea4425450c965a414a8cb68a4b4a108f4090f1672d4bcbe5229c43d628f8db345384790ead8784755acf28212b1958a3d0612a8f10e2550547aa44650e43d1ead08f82a9d1a1d44151a8f29c1c62a469194aac57eb9)
(branch 119
(block 8 6 12 0x3fe320b592bce970919a1cccda28b55ccb51b11d11f2d849094757e11d8cd1449e32ffb291d14596a5c8eafe036323628497798bd0ff848f380b16f22b48146c20d6e9710620d4e939094bc648489980afec62f08ecb6ae8792d43eb62131d17e475062b52f2d9483fe32125b2bce970919a5cce72d17f1ba68516128dc74568b52b51a2d5028dcb6f212cff23abf04665b1da2853907197fd9423a7fa0c7fa5e322657f01b19144659a2370912993c648d8ad316530f8e825c49d27657fc65fa0734fae51b17a2129762ca65a71)
(block 8 7 13 0x12d272a2c7492c0c8ea462bf4596c042365a4bd298e847a464b52f453fd7a43c94cb59a544af9cc27ca78eae4ff23a2565b295ac24948ff0ff359828fa7ecf0525a27c9525a1c61ab558a3a4745ea3b450733f8c54fd6c5f89f5a9c43494219e7317a8f16e2f59f0d58a0ca691e9525212a8310f3fc6d9f133e8830af2922309438968bf97ca40794a9cd3f0510651429e4ebf62c7522163a5c9c29d7a2a22f69a2f6ab6393c644792741bf45063629abf29b4193c15fee9)))))
(branch 129
(branch 83
(block 8 7 12 0xbebf06795d160fee72fcc743122978555eb0110d7487f0ae977aa457e6b17e0bec52b52e1633fb9c80afcc648cbf26e2457f430ed26e715fc4d161bce70a7b9f163b26e09f4f73d0d462f122568e73f891122bf0f2974986312e5f1fd461fc31a94275ce5fa44d77f12e476960c53792f1d8c88cd3ca5cbe6e1ac4585aca4d6cf91bcc0a8c263a92b9c21b512791d79c64233655449e6f1fe9e05ad5cae4582c5eb5727c8c4a498ae63b19678266ab0d10d42a5c35a2c870fe27ae47487f11d468cf9393c977aa457e83)
(branch 103
(block 8 7 12 0x8f11e5a8ec8b109b2845a94bfacf454a63a4342ab51524fb1d155388556c67d8eca5da21245c8dea8304a5069d8e8525730f02a34b3aa75731d768509fc554e24c93113b553fa0c55447c753a731558e841d568609e6520d6e8b7aafc6090647498850bd63a8d05f24543555f84a4de41c76321fc8aa4427ab44e84693c8b5c876a3583397da4c8d8b7419092531d8c8f31098c8aa9f63a474bd7691d24eb5212b77aa0e46a3)
(branch 95
(block 8 7 12 0x475ea970e9ab9cc4e92954846a76122a5220e28d11a2d6aa11aa173c248c8f547ac63a09ef513a80a1c4c5ea3d47ac765297c19ac89901152912023d4a1488ccd60f549eab5f1225fc48d7c963d501439ac9390d94bece60b992a4f6723a476a24348ed261e132a91522661a42652b7aadfc426aa1da2ff297ad564e5564b5f4188f1529117221e1e630ed1d276d4563bf90f2c3a3ab82750e91359cf0657c2beb13a91c2c6be4b2aa478a114233489ac226f549602172ed116f508d7a8a1a75728f8e98c10a87ababe1ce5bb1492c374613a8722f1d3587ca529d43df6731d216223ab94eaf5ce1521d436a3d3ab97695752d5524b5f7aa0f2e7f1f27a860a8522252b52a34b04eac54b5cbb4282b9296b13f8b138bd63a4760293)
(block 7 8 10 0x17c9c87ec5c73c76a28f0ed29efb2f8f32845cbed1e930afce5f60bd80abe8f0b12f525afa0dce7f11e52c31b9c318389cd43afa1e8f07ac947aca4545da556c64349992b9ebe434555db2911d869551db4915576d8e537f26219a7495576d8e539787a0cfeb7))))
(branch 135
(branch 63
(branch 89
(block 7 7 12 0x9d4894b291224f89141c34888a52ab098e905a4bcc1bd720c6a54e8a58d84a6938709760dfc2363f3991d23a96a5c874f14a4752f6d1131d90d46cc61731b4b4e75f5b91d4551b7e88d953132e48988ed4c42ca506a5a8bb45088710e434b867bf4314e31d4e87347852cb4668a58eb1527948fd1624753e7d0f27ea4447a96361551da5c66db44e8429f44bb35623353e830cd7eb2e1af9)
(block 8 8 13 0xf302a4e3292e4a63b5155f8b703ead56ea979a2c32c875b8454edbfafc5fa751b8998c4b52e23a2d692715b876adcbf17f77d6c5b8ed5fb3ea60f338a5c0e2b52e6ae9f0e267896d6c938ed94dfd0ebf2fe172ed5f876d252b0eda4896c545cbb412dce7195e1d1eb7b19cc86876adea62bee93b4a88f993a3b5322884afc2c53e2c57f0d07eaab1d20a8acaea625c7cafc4296a5ca7e1a17ef914ae9948645f8669da74ca476ae56e2fb18b7474769f6b90cd5b8b74b8b54fc345b8b744d32122b70e6b54bca4e232c476a623b552147cad4b986a7c434ed3a64e172a92bafd3a83))
(branch 69
(block 7 9 9 0x8e906a98b991a7c14c43ca6265cadc919053b45cc5443962a95f88f10dbfd4c14f17131133ebbc54a26106a558ba56e2f038a0d62107637c89bc75e6475190b976aa57e20cbd11541a94164a6074c566ea541bb49b9da297370a6a98ebcd6ecf)
(block 8 9 14 0x2c6ef18a8aafc476c614b2724f1d162fd7c884a3aef24e55d278ebe652830964dc3883361a655ba0c875b21a1f2a5968f92343bd7e5bca6aa3bc7cce69e14ae911af9a8820dd357097434e2b70b8d5636474f986a7e461f3371f21f30d2fa7c11b377cb2c7784b5f286ad4b94f8ef23ae95f9374a56e83b18f312e2750943afc798234def35a8489425318a0cd9bbcd9697042a45425461a285e611556a45d2835b88d15ac524e62cdc2d58a5bba44744b63b719bbcc5c98f28296cdcb98ebbd3e43ad85cc348690da9966b710dc7afc172f311b549c56e57c669da711cf0110d415ceb959a3ca09538a8adbcc56e93538e89c905a8ba4f986a7e3e1fa9d13abf076a154a3b436ab43a47ea548adc4b5520435694a91418ed2757e1da69132f959a1c3887109d38a0d665f91d7991d0b37ec6c56e130d7ca7d9e73)))
(branch 141
(branch 63
(block 8 6 12 0x44c52b3cef27c2345996eeda58b737a44748a57c94b296f53be3a4545c5eb1d25a2ce961674b8fbe53eb50ff3d53e2cc8f9669f0f915193bd53e47af8b327c292b38f8f94fd544689f7cc0431373a8c769623af5046aa63a16647552f580a9c5a9667c8531721f692a912da8c9dea9f37c147a881358b3196a1498e91534a60af5166f9398e904eca6a6f50f5a5be6aa296314a4aa2c193be40df2948ba416ea908d549bea258c8bd5e5a235152dc5fe2a54c38d8e4e6faa824e4f4954696f58e854c74f9046aa60a7c8234dea922f4b8ebd602bf08f5c8898e75714eef14e51dfe3a116531cc1132f98ebeb702f1c4a60ca46932c52dcc6a74883e9722e4e2a316d3bca10ef314a2712991f359cd3ee7)
(branch 69
(block 8 7 11 0xff16eed2be13e67c8c860f54697d463e448deb7f29a9cb18a7a78bf24c28df2cf0a54286366a9ebe33c6794ef911519eed3589311ecf0c6a74e9492147ea2aff334e35f07ca4d7e45446a959f37c38dc5b97ebf824542a3129749db23678bf122509cea31de5fc4c588bf2b6525cc46ae74f0c75fa8c8d4e33cafafc679378c877c757f7f17e05fa35f220aa97adcd43a8a7d264f0a907e73152915f8ff1533894b7c9debf498ed11a27d62a11deb51de4548d3bc6ebf6785fc542bb3433cbf8ad8c569233188d679231de63b188c5fc4d4f57)
(block 8 8 14 0x2ae2c4f5b1afc0df011eabf59c7c3e57ecf1713e45fc06ae15cab8f980c8cd623b231f2b50f93be12bf2325c8f95a89d9e15f7a89297ef959c9e3e9f02e4deed02f9de6f7cad59e05fa8a342fad4139bc6b4f83158265a84779823bd725454258c750108ad5cd69f5fa4c304e20ed2fa031f5b8b9ab206694eaa4649f73bf82315255cb3bf90c9c9392792e9e2e44650511a46be6f538a12d491a021daa11dacb489bc5690d3b6465a9cd9e14e234f98086f296938ec143354e56922a11220ca1f55a4f8fb9d1e294c52d46088d52a3f050455271d5a85ac9c24e6f29c7e0af50a506f29c7e0a19e2833749c9ca0c7d6af92861bc38a3eaaafb9d3ea3)))
(branch 147
(branch 81
(branch 79
(block 8 7 12 0x12e665f74d115b3d042d59e4249690d84d36b72316e283374b8811f4869725f5a891a6eb567c74474628bfd5d6b0da8c14414a5608b73c882a3a474a5a2b045b926969e66e11a14b5b41adc52acc4a94ac14092d474adbec96ad53a48cb304314e475b0b5b8891bccdc8e937bf9196787f0f56798491dfeb68386ba44666ea4857d417da4c4dd57418834eb3eca08f5f20afb8fbcc7ea9a24e4a1f4a4acc505ea60a54ada0c4a8912ba74526a2476b673a28ac9634991d67d9460d6a25b7143d6e6e0f596dc48291a52cbf89b9f483b8d6d6b8311a5a8b5598cfb062341d5c23e7159a461af9)
(block 8 8 12 0x9125a60a0c5e9829321a2cefe3cec62ccf210d7cd653a20c5692ea6274f32a479a1293c5a9c9696554eaa12c5c8ed4e2cb45799fc1658ed2c7a98b79848a84f38c9bd4e1969329c8cd4c5554e0a1a8d24c385f2bd9efebdca417d823e65a3345b9f2915091d84c352f2f0f9212875645caa4de1671d2a62cde75f5bc7c96a6e4b4305db1da2842562f52b484c761a4351d21aed26ef32724547ea1b5baa8b3d6e3a434a8d4dda59cafcdd2979a0e3220c871f20655bca5da910ae102833e8a74b5664dc4766e7d13746cb56ef5508a5c244deca424f9968a58ebcc4365a5942c6cb29aa86f2134d041dc6532d7994b1295271b3726f2d8ebd56acf))
(branch 57
(branch 79
(block 8 7 14 0x54d6b1d23afd22209784ad4ad8ed6c4b60a17eb31ff6320b53a6820d4ac119e33d06b31824b6124254ab5109419095fadc294b220ab52cdf633c968b586d6e462ff1110d60c157e871d8fd28b0d4449694b05ac92d2fc60a46b72b64363b0904cd34adc16a6ff37ba41fb418a8b18689ccb486c2486a13659192d25b4116386d460a25a20d3a6f13a5325a4de9221b054b6a27126e50505a893796ade3af50d62f97e4947dce492d14596c22136592c342d59f37598abd9c8692d59caf8316a43496ce50f5b9194921b6125b370c2cb66e869377f8ff126436128513d6c92ab6435fe3bc96d6c77a4c5ab3e6f65b1be482937968b5d163a4952d3fc4751a5ab3c25cc12f8ff15a97359051bc56a5c629324a96949a29fe7fb285a94c82bee3ef3)
(block 8 8 13 0x1e6569672b5f677a1c569821da60ab4de0cb1d2b4569378ee0c658f93a823be55b6304dd4b7c9f4760cb0923bcd6acf0a0bd56a126ad14196ad45a8b53f8ad4995dde970e214a7cad59eb3058cb496c144a6c6ed3ccfe3b4799666f8f87692d52a44295061e6569ac245ea4750d74a0e468d21279ad59eb710d748b17f85a8ed58a5c768429fc9758a75ea282276a7294140eaf5948e93060a21ac17cd8d223b43896e6b1da2c5d254c869ff8335a0c96909609da21a8513ab12ccde244ed5b9fc5161a5c89d0b9609bc5161aff2c886a0aa148a4e562747aa5c41883077a4542932e876a6e9310652526595da59dd29d609bc498164ca38a4c8ecf18a768a12524dee32d7aade3abf))
(branch 75
(branch 177
(block 8 6 12 0x889eb2d1058e9de2fc93768f93b53b530f5418aa8f93ce931d499150be3d4de93af91d3b424cbe29cc6f55f91d56c8c86f15b838e8c52cb79179abe0e5a9377cdc3b4f553854ddb553f876c64bdcb65e3d47ac741332d7aa457f290fb2a3055984fabf7f0995fa4d06182bf9b85fcdd4e14e91768b5132b312624d4e599bc2457e27c40a0c3f90a935a89f1f2a72644892fb0b2d663b7ac348286b069388ad0e23b2bad5062b44e8ad5ad350d49879c642f506b55384198c274990c685419ac7c89d7aa4d7eff)
(block 8 7 13 0xf317e1ade62fe866312d388715f85fa454e3cd969312335860a0cb31678309deca9b06256a8d1491c355bbf8f32b72d9792954d2313e19693adcb5de2a2a71e7197f89f2ccac9234ea9ef62d69d20aff15b0fb614353f230ff5e96e5546b304215eab74fa0c569820ef48b154e930871da929b90d416feb3d590c474445df551057fbcd0621b5f32c8aaa607db2c753b495996115a3b3cc4e8f397acc798637fa0d4e3fc7fa7c38a5f1d14997837cbea75508cb2e8a9b9057fbcd274b))
(branch 165
(block 7 7 11 0x10d7ca4c7cacc27c9da2882bd61a2fced20ab3212778bf76a0ea75507cd1474c35665245f8f5a4dc4c383e5265fd959e3e63f67a9c7416abf11d5f8a9afddacb4983185fa44afa7c770d1718e8917cd4d661f27a87ac757f53292b08bf76ae4769f2afc345394959d3eff41d8c2864a4b6f65968a445fef3)
(block 8 9 12 0x3ed3ef317e632e279848cad7e931e654c5b85bca5592fd8305106659d2495f24a5e72d09dec9289d0b317d9e5741827d671f0f353bfc838290c498f5598bdaf91d2f50613eb309386d7c949de0b0bd6525d67a0c57c32d6616e832bb3e521ea830997ca7e1aa19684fbfc21a9f4192525286d55660f586a7d275f8287aacc2e5ea1325f21a4b13b5567a0c928b0dc48e91daad26520f995cb429dd232ca704ca0cdf7f7ad561a3b122245257a8b916621c914e8ec2aa718e91d2620af910d19ae4bca0a596aaf541d4d7e07c91541c36fe0a52e69a2d4b986a0dfe9f03b59afdf763)))))
(branch 165
(branch 75
(block 7 7 10 0x434ff2220b3aad4e2b2f1ea84854d679797a9f1d0ed6694f8b91122f61a287cacc65a7c8386cb4918cd7691d13b237a8cd39cf50ff41a2e2a223152022c6be5fc8c2f60279cbc79c7612a72324c4286cab5d248ccbe3a1ea7991980cbc7e90da89e71d84917119b291146603451eb0d2a243517a787aa3b1797cde5a25ea50ff459414758a7ebd62a93)
(block 8 9 13 0x26ea71458cb3c474fb3fb3458a3a30f4f162cf919f6f521a8b917978f3af8f357c7e88ccdd1a476a24f4f9174348b9012a31d3b5723d53986d3c173412cf3992d7cfe3b458bd441a024651db2d145c6ca529517acdd9f2d1ce9b94a33e5a2ab2f10f5f2be4be323d59f2d25e16ea5aa8935c6bec127867cb47ab16ae2bf1f05cc75eab513efb16a13e535bb9cff150a6494cd1e75f3787a9cd9e12239c968f1f2739be3e33c21b19258a68f0e70f359b3cde0cf47e3a2cf6579c648fbed1f871b84788e9bd4ec5ab9151f30d10afd041c369e4663f5511f29f65748fd7cc74968b55b9458c91da8bcc9e3cd1d13e7a91d28a20e1a9f7c94579ad47991f4553efb2a2808b92a2534fb9cff09))
(block 8 9 13 0x94c3480c745c63b430fe92d7c8e91da8883af85a966c510d7ca1ca18875b4f99f230cf26e9f425ea23ae982847acc1febe8b73c548e8b321dea10d46d45f214d263147ca1ca18a911a2f29c8c54a5eb609f20c8e3d4af835b43d43d7068f2b90116d94c74ff4310573ac31719a3d6730da7879accb897b2c2b6e4e1a83073b18f51f29f3cee3970f3b8a4ebe09f0a59ca0dea79ad491a1a8d16a48d378eaa59f2d)))))))))
(branch 114
(branch 99
(branch 138
(branch 147
(block 7 6 11 0x8489f5ca0c848b97693ebf05f9ad3e56c14aadbc8bf2b6aaed4b853e2ca5a945057e2fdd225cbf76e05260e9588ed2655a7329653448d27024d1da2b486a5884a4b5fbdd5507532aaac967a085f9fc97048d54b3d057e930b95da0f03430bfd36d63eece59c84a9271326be14f551417aa5eae29ccb109aa87ad56fa83bd829c88dad57b8d544f90620d8b49d9cb3883bdd2696f3)
(block 8 8 13 0x24c2b59e4652b499cc62a2644d3644d73692923b632476e22dd6224b4d556222dd5f21f592da2fddb55092cbe2753989051253b4cf199c92524a2fddb5515a4d8c53cd135d967c1d665b7b0b98c8ad1d3054699215a53a2c5d837d7d625fc37d7cbfabf6953a4d7f1b037863539798cdcd260edc2985a485cc652514afbb6d7c7f91f7d8ed1f6a58cdcc9be0d460cb768e4b989fb682b63f3136a0c648fb4663e730b3c7dda7a9877fd54232574988fb2c98af69b39a96a6232566632f11967d9c568975d9315383177146cc5f6172931da8ca9d075f79d2c678ff899591929bcc6a62b482a9cbf19e4c498a96a69baf8c925a29c76cdd2d9887aa7e82bfa18a0a3426622a0bfc4348ec4cc61769f49afd8b57))
(branch 168
(branch 75
(block 8 6 12 0xfd84ac4a71360fc508bc3989f35cdd4a1f4a50de274fa23a7f1335b79a856ecb14224c8ce0c1fd23274284894d84a9c46a7439ac45361227e0aa13883fc341d60a64a8582bf212424b691940c75fa4b484d042154e2665b117f91d2ec89a3a4da9df2c50f9155888ed28276a363221eed86c9d221fa87a35361f487cb41db319bbf4245db1952ab414da0c264e42445cb626424978abd6cb9aaf4fa083f4eab71c4bf0e6978695069ead58cb62e53c53cbc9597f4117e4be2e2dc51a84cba7cb63af5)
(branch 93
(block 7 8 11 0xad0a58ca9c234e2c909f4587f84858d7c48d174b11d48d164651d11d5cc8cfa1327395d04be1174b53a840fa99a09095895a0e28d2c4214fa53b25ea03fa2cdab1465728303d5431738846a2d5a214ad126ed08d41a9e4e2c42884aac5daa69c612bf)
(branch 147
(block 8 7 13 0x2bf231637d91f1428fbec10550d8df66b0718485fcd7637d87117f2fe6bb1bec9abf39a7c466c65fdf63ec7f1726f1f65f8fb3fd0cc6a71722642e91938a9d2229c2454e4d279615ad83a591d2e4950b12e6127d94e3fc6e6d1415b91d17f1953a4453886a3a7d0a291268a1264bf318a70ae2fd4e911ba16c62b437adc5683fa856e2b4ff0955897f094f934e68314207d2327148886a45326f5383712d74aaa2753229c829fd0b63418a11223fd72831193786310daf9bd224655536a9e962e44cb2e1e4b50d1626332c3b632969c455463588b1c25427f25a4a94e1cc378715094f971b88ca826f212ff31e0d7e93)
(branch 156
(block 8 6 14 0x12311f53d7c8897191d5c538ed232a7af8ed91dec5e593af9730b937a4c2f8de14f7b14f7345a8e9f4b2be53c49d7c1fb5f1890cfe246a52be433692324643ab852a34919069b5184d98c4da4c5ca0c26cc629d2615a9b136b9419b4234be47c93318cb102b9378b925a9b41a8e964f08fbedea017d4ec54087aab4e22b5828d067ab4e22b582830993ee86a14d88ca0c45d0243562a15c88cab4c90539b51648e8622c4598e2ea152a14af9235292b5073e1f77f11149d7c5c92352c5ec64ad833077b1fe979552838fafd8e5a173811eaa50f5aa96d3fd4b7b024e32b93ff0211996a854a44519286ab63c382865e2647dc5e3f872835f19ec291d3fcf57e8c92337315a3d5424752d3e9673)
(branch 66
(block 7 5 10 0x4351120a3244369e93a594991c7415d1615cfa769f65ccaaa57634df06445320ed8ca94cba924656b10db5a4e9f1da5c3c868504a750a96323163a4342965f1910691c772643449c643d69e62c7696fd)
(block 8 8 11 0xb924618cd29b10649bf426cc62fc5fa9d2615a50bd4b92463f6a69b419b42bf234d8b5a6d060cbc1c752f4989311f53a0cb72469b7b89b0bf65a4c20d9e32c8332526c196a441be9e17c83679260df4f2328bb3c9323a4da9dfaa31d248d32c192f2475f11d95a8223b2b504aa414c921a8ea85239f7b9551630d2231d1266789333caaa3222868c58ebdf0e2845f87141a2c2e45c9c5069f23a24e569be0c1237ed561299878830ed56b3c7d91920a713ec7c8e8cb97a4c48caaa0e9e0b146ba448d1aad6787160cb1a6c2e4de2857ecb49cb43e9ea131b6ab420d62e9678cb49bf448c7da7cbe4bc8e91d87bcc5ca4d961ea4d3f506173231235b92356a348e87d26582a14dbde9673))))))
(branch 178
(branch 160
(block 7 6 11 0x1fa4ca84b3864dc6c3572936325a9392d4c54915584a6f2bb18a4c25e70f07faf862a9c32d4249e12285fb7126349498ff3245cc15471b12d4f94349e12525278790946cfda7c8c7e8ad21eafd8d37769274dc93a369bd8e92296c1c9ecf19)
(block 8 6 14 0x7ac342569309272123a2c36b22b65ab712daca723b44882450b59b1c349193309a4c9c7a9d22b32d2ab395692d4e542fd2920fb190649f6971d185a5cb69e20ab9435da1ff274e4aca732d0a5adc65f624f2d2364dd7b93893bb63b49d8b040a186c263a57d2f14a488ed8dc9c7dd16324151920a8cbb49585c94a9f8cbee738118a3d5422865a0b17d9db27050ac5732314ba7850e6ec176c769225aed3ee724e452eab4f0a564bec32d4a5c92d48bb63258caac645dd14a2949b1858c3474c3e9b1d1faa68bf58e932784dc43ed050fb93d261a0ed8dc167253d4b1db399694f0e248a34a7cbc3e9f6a7c144bc40a354a272368fa715cbb4106a77db26336121a2b4bfd361e2c54d22691d5c49c3c7d8c12fddb2d4b8919c43e838ae5db2d093a787691ebe53e462bf095fc6d7646457e4611aa52e632ed0f7afbee7331))
(branch 143
(block 7 7 10 0x33dcd76a31f62f3413e91948c20b7351c6d7745051a9483768a7649f65355b57caf89baadee4739053a3546125afc8cc62645c8767d2fc2fc7d2bf0f91a6c3d54d7d829633618ba8ce62dc4d827d73055b9f45b84f8512badd7257d534dc3c7a8a723291a6c765862f3941d2c24abf4f9191ea4ca7ca723a5691d4656e13f5f539f427ece0fe1fef64b13ebebf4187f20e8727)
(branch 173
(branch 147
(block 7 6 10 0x17e3ecafc8cfe3fcb5cbc5697f234b98c0a1239f4afc257e25d0f23a466862c5764bcffb1afcc627cff232aa98329ec6bf35a4c91882bfc516fb5f0e30fc986319f430cf84c8d7621220b7d556fe9f23a475227ab3c3ee72ffb1a0c4757e2f34519e4b94d8495f7de064620c8cd1408f8baf91984e06a61eabf2fe246aa4be1aed1495361e09f74d364617eb1aac24162ff4b97f20ae9272ff4fbeec673)
(block 8 6 11 0x12333c5064b5f4b43ee4a8ea463ef27390ff48d7663d6125f1917e506ce31ebf97aee5a27cb109f8cafc8ca4618b1d0ed8c9c57ebb155a0a3a4768647486a3a9f4be3297848fb504cf3fc8e8fb9291d8cdfc8c9414bcbe736327213f2313e7fa5c2ee464b526bf6290d1239cc7410723176bfa0cb6865052d48c42646cf3fdfb572323b427cfb418e87dc36c60ed8c9498e9192931dc9da4aa9193ed4a2831d4bf27634b9051db191d2136e926ec5a0c74434e69b91dbfd8f030f))
(block 8 8 14 0xb71725b9fc14f4b8c9fa6f43ccf13a588939bc4ec742b64eb15c92d25b1d4dafc244839385b9fcafa334f6589d2c49b5f90f434a1c649b1278ca955a494939fca0c145060b4f09b49c3c49953102734d841a74524e260a4e4ebf5cde43f506196fd499254d8b90a09da9b219312936d23a2e6db412ad8caf8c59bd1448c2458a7da7cbe172c521eb725f5317293658fd29e98add0621e7d19f252bf234dd2ce653462d048ed2450c52492d06bf81b1c6c4968226ccf24b5fc0d5ca491da091b48eb24944761b4923b413e882c35274b42859ce7231fa83106fb1dacf0be2e5070f2724e44c5fa938ed3f0657c76d8cb399f452825263a53c415723163b818da14419234da1e2232da789348c7dc9491cb6bf4b21a47424aed416beb9c090548d1d52ce6f2f7))))))
(branch 127
(branch 147
(branch 83
(block 6 6 9 0x20a932fc6297e4140cccebf419112230549bac2f4bf31840afc3eaf5062b45ab143e8a0a1b632fafd269718a20abd3191103e9c6c6c9419fc424bf1e831d04fe0c635a5de6bb)
(block 8 7 12 0xf94455ab5055e5a59474d8696b541825d5b49ad46b2122b56a2e4ad4385aab52e83b1843d2c2b4d69779aec3985ac144b5f61bd2d29a842356aad12e2984348a5f5a8737da4c2b6820ad58915799cdf66b608f303fad6227ea4c58e7a3ec4b5f6a92b652cf329ad49a73628b50b97994c16ac549a5d769f0849a4bd3191113e2cf498fd042123ecbe9f4b85dad456cd6fb1415a95b2553b0943d8ce6115b3c7d6313a568c488976504a0d4e3eb50872ec38a5ec7094184552b4112a25695a088501bcf5627184d8c4aa138322a828a0ab56a0dc630589c4e647848b1222ad10f09c1aec43692222b556850c24e22c47d96aad13d849c4ca314fb29709c1a5d26bf))
(branch 141
(block 7 6 10 0x2d42d52639cfe0f9afc4c649ce6b43aec5c8de1315aab59e1426f39ca6a3286bf83f6e74ba78498a38fdccce18a933585dba473d0c5a957a595373b14a69f10e1055491fc38a2c1451b26be6709cc051a57d927f379132261bd47870a31395198ebe7f73a9c5384559f5745853a2e2657c45e1c98843c7e83533984548f570c7d5e2a28353afa342aef95db1526bf)
(branch 117
(block 7 6 10 0xad0c98fa0cbb22a8f85199d76a70e61776341afc8f89f74895aa7112971f5f91f20a23ea15dba414ebb73ae4ff5104bab4a712d18d2ebf888afce63e29cc9141568a6c24e2bf8ad0ca2a0a2b45f8a0ba4a0afe3f4588898b9c4c506bb17aad2e4b894310e4c51aada0afe2aa914113d64853a8e831f84a1a39c4cd3498b244c8bf5685351d062ac5)
(block 8 7 13 0x26d8a73c54282976286293297808a8a0e2e59d178acb453862a1c4db3e5a39c53b251150459df72d14f2f8a831572930a158906cf8b8cf0aea72ce33c2ba9f0e3717233c50571c9a1ebe15b5f45cc3e144469f832bf15b693e3e17e831f644488c5e5aa31171fac15684bc7ecb497a7eda5f6292f57c4b4be17b0980b157e93139256be5444358b1597a9d2f4b22e7e8afd062a18abf1fa83056c442c6db171738341a8c4bbcc45d2e45d7e11ab5b2835ab44462ebf58c4e5a117aba9f2d0e74f89747d57098cb51fb8d7d060a616a5725d072dc1a8c25ea714e2af30bdb16a2979414c4bdcbe2a17c4f94ca8a0e3f73a5862a5c4254162c540d64ba658a5060212e830c54cd062a163618bcb429dfaa8853ce44bcb6221632d1095f92f418bcaec6bb))))
(branch 92
(branch 95
(branch 88
(block 8 6 12 0xed0bb23a2c27d0629d164f0a745896a2d3e671174e884d04a6a8246cbef542893126262798195f8dd9422e37233882764703142bb09ec251d81836a8576710be40e3a4346d84a16a27f2962a22f42ba766229c2b9fcda7181a6c0a27310a39aed26176933f824a9d768de8311f39a7cce40c4899c319fd4f27103318245370343c7688393c7ce60632149ea74588b05f31a8407128b9ce624e6f246532064964e6531a74feb7)
(branch 94
(block 7 7 9 0x1522a522830630714ea0d4e2828510a9d49c0c53893bac31c0d0615cab88953c0d366710a18d4e4c450607012060de7193a4c48a0d3a3b476a1c14ee74293138c0d367f15242481a6c1bd1247646a93f825e898cab52652d0323b7f2872f1262872f31a254e8b)
(block 8 7 12 0x9b274818714ea4c988bb3056a30454946829f2064c64a0fea126c22ce21964f5091d26263254f9d41426f3f8b50de7fa889ec6492d042154e1831944d46065144f8c65d8bb96854a7cbb4174a049e94546e9210b3d8c89f236e74892d11f868b59ec658249c47ce65da7c9688c9ce36e7b089d45e0211b4588b5da045da7c4098c8d91f9391b7385b851439fc4388742aeec6731d67389521d76830c127d7693a0c146083795f52ec33d2eab8827cb6c3190b55387f29d420fe754dd44e22ec4d89b1b4c11c9a481a322e85493a5d349232ed032bd044352581b9d0e47551464183413192d54c8e21c174a29d3fc9c23a9b6092722c8a951879fce30306515ce207393d2d5abb49849e3e730939418198c928e2299cd3a7f21e18d4e274a93fa2d6eed)))
(branch 79
(block 8 10 14 0x3ec4f647011f7150fb3fa323056a5852d5082867b091031f2892d2c296a848c91525b273f9e45a23345182418b52ecf44d9eb2d9188493d8caedcf4111622cfb3c94212384ad5774d0929b4e21fdceb105fa0836a2c60852e1f4f40e32a5418e91d3411437485346cf7a0a2c5da9c458730e2a9408b310245bced63c9bc2043ec8d77255087116da0a6c4dd36a51237a845d2c2fc8de6bb5a8a72edcf1d20222c8a9153c8a90a949a2d4b01a091f2c3277d826a94968b34b4ba1354b4121afb16d1033d8c84dd2c584ff272968ed4e8223a86d6e72b56087f284206c2b5028552e98d83f94c476328fac27323e8ca4f8bb3d057705)
(branch 91
(block 8 7 12 0x13d1ee28af78f98c3e8a34293a4d13622cb318c43cf7799676ba0c740faa7af8a2bde3e0f7a587bd2e9f418e80ae299f516a50b33fa742023f3b4e68f8f309e379cdee9b879e42964e3dc47e831d8285708e23e431fa6c3f83fc8d3145a961e83117489064760a20c8ed04278ff17528299bc14e4e7f0fa8710e9b075294ae837688514645cc69114e29cfe8162815d064310f21f1f106f78e88514a832b9cc43cea8282bc9dda7f65a84538738786f29c9e20641a445385320d4200b5024353a1546710de47c9631a74fee7)
(block 8 8 13 0x1bc9289d8290f18e3a9305488396c74ae086a917a3c91c919f6578f9053d44145ec8eca414f5a09a4b1af97b25a81ad45264a86bee5ea324e47d3624b4123626cf26914176941829fc819058dd3c4154554539a0c7d468729628aa8c7dd6043ce4df190839c9fca59572361529ba5c7cde4e492d7c5323e9b3faf54620b1f0a5448a528ec614c3b542b13890e7f5db9c26e5f42838a2d6a7384c56b4139c47dcf0507fa0a1a4be320fea373841d2c41c6447cfee78e8e71ce176831f82a04418ad106558c88ec14e73fa957647c8ca028e843c7c7f0598ccfe8329e49c85102a31994f2725190a184bb5f229be83051ee0a382bde3e49d1920693c265efb1060a927a0dd620c4d9c4fe1064f01c63f3923f7b54a326f20621482aa4ba50c8dc7e727f51b9d7aa7))))
(branch 134
(branch 117
(block 8 8 12 0x11b0512a9f0a5ad53ead21e4948290538ad53eb316625ce7bf84f8a78ec64e78faec1fc52d4640a9c425670f8eb1414c5a84842a34b7426b216283233090a75361224eb1a4a144953ec1116429454b89d43cfe53ade3a20c5b982b08c12dc29e4e6fa8ad60a1769510335a9c53a4a09f92ace4f1f88893c448490e46a844694993ac443b048c9ce20d620835391410a8353cdc9b98c399068746ab412f4560cd617c5564a9d15593a4aa13f92753adddabf)
(branch 122
(block 7 7 11 0x3149ca84ab909a2a7c979277dd8420d42284b34f8a116ea5d3cbe49d2d0735d8738190993c8d9e40cb0c9c4de37170b59ec8c14f49938a49495bc2647651099188517646cbe8d236b78bd657eb1127a481c56349b88b51f617e40cf25ddd613659885d9574b9fab18b94914b8f9395acafc264f612eaa6909b2cc65ec91514e52f0bba8c7d6a4c493d457e1275fac5319b85aac4a7cc6471d)
(branch 132
(block 8 7 14 0x10f246b3039ace4ecb0e991aec0e24fa864639d66136149acded67236789b0599fc5d93892d7c91c9c91d4606235228513a4884694467a6c9388513a26d1acf2a251919ce922aa9153ba57eb1091d96625f848cff03097a8d4f4b0933989e9c5633fc9df62c3251225dd940fb2fb287158927b0cf5fac914e92891296a72e22f2a7526a2855f852d4d2fd02a1073a48cf127a4afe462fe1eb174c7446636143818783fd0c24d43195d897c64a9adc40853c7e961fccf49a3a52e5eb565853d2cb124e10f0353a8449a4ecb0a8dec465036150895142545674958a157eed)
(block 8 7 13 0xa5a9e988a4ba4ed878b71119bb15ee29e8ca9c4188309f1942afe062b44f92eb332c5557e414c97b88ccbcbf4b820c41c0d7f5517f053f881d5440d7f4d17e40e331dbca9c3060a0fe9f060d24febf588327035997bec14e24d2ead232b765bb64e910fb182bf33e4643c518fb232a7b2c0d921632d8892314ea797f4b162f7027a4d234dc29e96b75fc0dda39c8fd2c525d2304bf76c3c5a937518b549bdc9294f539493249291153a14b75fc0e3a9b))))
(branch 141
(branch 95
(branch 57
(block 7 6 10 0x3e4819318bc7416b3fd263a4752517f929fea6eb1317c9494c63a2c51d23e93be64a10e3f934bb0feb78bbd45890116325be87cc9e9a165b1d263a24ab111dbfb142e2714fa97192aa52555b18f961e9727bc9192028fade8a515250a158df6bf09)
(branch 73
(block 7 7 11 0x11d4648eaca8d22ab288a94eae109246af1557d1a8c8a0c7445eaf150408dcd70362a2c0e3032158a2bef552513a18b11418ecf4a48cba095532e1365939fc238b1329172b87f494be5050524e2932750c74fa0ae93ab50ebb)
(block 8 7 12 0xab9ac5da7c488f55da2c57d42438871522062b5f056be50ebb2be3345c4c284fe27d0e2842127d5d8849f419e129109a7c204204ba8d3e8174ae6748a9c548a93391924b2709a1cd62a48e9f42a522cf1524e8a92c47e4388d1ea55d0ea95d85bc259e10e6b19c2ca8d3e957439244296e815388d170315233c939ad3e2a5273f9571fc54b3d1629c7f2aebb10e55d761969121d4e8b898f508d3e9fc2127121291292bb4f81fcba0ad3e91539ac22f15b984fe1ca0a2e8ae3eae8ba194c5d87583b0a6244771f4ec9cce0b527e3e123271f2a905aa572eafc7c7603b5aa7cd6672ed0e24e2dcfa3e50ea10a0c964e3e925424349f56e9d12a15c64a4e6f3e8b1488f924e951f2a08aea94394c2447ca1d2a2825ad4c914e8ecfeb3)))
(branch 83
(block 7 8 11 0x10511f3d5460ec5759a1c22e0632432522b34f99e28c40d1621d46c52062249159a7c28d16cf0fcdc2ce0a23ab52020e28d40c14fa0b3a0c142270182a350e07f438b35ba8443c141f289aa4fa1fd0eb56587c90eb507d1468db88a315556a46a719678a90fe870e23f8fd43acc8f859d3dfaafbd5926f0a38f97618c9f47d8ae7)
(branch 79
(block 8 8 12 0x2b59e2be6751873498ec1f43c8fab551828576143615a91d2619e57c872319f3745d0c468bb5a822d4ac10a523aec5dbd5421922027faac8c325fa73d4c7a8f549be58a5314f466ca2d4bb8280953895e46bb03f613235d92323a5760ba54214ac15690339c246fe2ee9f231377ad845da0309629ac2028cb3c26583053c8910e6eb14a3a4aecf09312739c8caebb5086099f27296bb1d607d7cd558a679091c577650304fe62be6831f5a87ebe44aa94eb12a5264610938922fd6784ca1c928fda0c8d767364acc2a4a622d0908b52c059e324506bf1f1426490f8f9fd6643c2ccce913d42b4a145a95260faa523e429520faa5a0a3447d8259b2546cb)
(block 8 7 11 0x6f16a7f0a9b9865d7cde2b4c51975f8f8af94f29b147ab2cfea30fe51b9c07e6b3f82faec8b568505320fea38e97d8a21e51c7c21c8ec8d42143490bda0c061e7f59854e3e731ee8b0b3a7905af90923ab38790108ebd5524754371919fd96b72465882bc74b114a14b498eaed42162a321e8c9137ca4c48d761bd266b5690f262878a550ab42ab272a719769f2b503ea354a45ced5691914b392a56aa30b51095ad4ce6b765880bf51927a1fd09495f2c90b72328751843c9448e4f092a64c63a43df2ed3fa840e2bd8c833a2509a99318e87f0ca87153317cad566cf))))
(branch 155
(branch 57
(block 8 6 14 0x26c39cde81862d848e9bd2f4b1468185aba448ace4e53c8eacc92a6d8a9f09765c3c8ba1e282928a6c96969b81afc8191958c07da470b63bf85ad237f62c9d3e4951554c8c9151c4f5b1c0c122b14f8b1dfd0f275f91958c7aafc598b5589616296b5fc9f066b0bf96854dd6bf0c54f92d5b9d643878b7153afa7cb1887768ed35afe4f5b0f99285723b2f09b8e9bc3163a2a4de13152ab61ecb4b83ed5ac11f67a8f32b4d6234a14d89b54dfac54fbdc4054a2cc3e3a42a69b64c948c95a59ad49e325ee4bc52ad45f9512231d59bb61e122a514a3b522ad2fc48acc358832226b568549ace95f9533e5668715a598f55a8f592a7e4ecf)
(branch 78
(block 8 6 13 0x475511ee196316c6f71068ed6e1e4744f8f397bdf029725e3a5255f841c744fc8dee2272f0a0a5dd72b262a08678f733d169b1eeebb48a9d06c71d87aa4149b2c7492a3a494a8c5c9ea37e867c761e2f725149508cb9886362c75ef4b14e45d7e29e2252ca0aca04da9ddabf89d5c5f88bafcd62fca6c5d4f519882c6aebf3d429d7eeb92c0c5450f9e8be9d74192876d8c25ec7418e83169a5043154f4db0827d4f03aaa462327)
(branch 64
(block 8 7 12 0x9f24abf4dc0c8197e162bf318c121ecb0b52c955a5afd06971d27a8cb4fa8c4d8c124ebf24a674f892982284b562892bd57f030418c418d0345a857eebcb9ac25d4214697116b76588b0c641bad7e08b11642aa57eeb35843d969724e12ef354e1eb71963ce1e4964e9f21d6c1f3255191d062c765e1e73d87b2d2e304508a11bcd6285365ab153ef70f54d88cb2cf5459193a45465a3f64a8abd546cf17e18e5e33cc38a8bd65e4959f4b51841c545163250c1763ae941afdd61eb251417e8f362c75ee3148317ef5151a79533ad7f1917e53d8a545453e89ec95157a90152cbe060cf79846a4433866bf819ac7b8975f98c5e88193d3e6789119c97286eb5fa0e4ea7)
(block 8 7 12 0xf992a8c97125a28eb8a8971928322ab393a9c4b85852ea33dc8191d51a9e9625c7b92317b4dc9607570e75191d4b88ea8c4dc0d4e26c79c75ef4b37d3c0cb27a2d6e3b50325b5b0cb8ebdd2e51440e8a24b5947696f50c9818a9a2b1da5a454f2f020d22226ad46b2d2e19654c875b5bc3c0ce9b819032971723ab54b8a0a1c49d2e55d370308aacc93a2b497589b24f3d141b1c5607973588b3ac54dd66bad8831072722a0dea94c4475536350d06eb0ce458444fa3aeab250f98097b8acc50610e44a2c4da5cc70353afc2b4494beb121826e3b0f4584daa41365723a6f54a2b571198093d7e8c98ad2d46cf))))
(branch 78
(branch 169
(block 8 7 13 0xe7539455f90987939076bad7f4588cbc8891116d5a682fd1f22c77fa0a224f541c9a5c5f85e57fb1d067a88aa61f2b13daf832ebe2dce74b7b84267b4b87c7c73a7247ccf3d47c8fd648a773c26963141bd5345758cf1d62af134dafc136a75e862baca2a969b5fc045f6ae3e696142bf80873afe833d81c9447e4a2dc98aca526a32f1ef1f5a83cc0d7e31452e3ecb0539bc7ea7d8ac9157544b69e606bfa0824cfacb2fc7bcf45fba60a2fc2fea33d0fd848bfa0ba4544e289b161f1d17e496c219739d2e822c2a4d448e817e9776d56b7672ab65c0961292496c31f0b3a4ac365bd91d4448891da4bb4889678ed0421f498e8b3c7e83091eaadc96fa1db250c517f4b43d222127992892bb55baac449291f1818fafece5261f1d029dd6bf74c16f327)
(branch 162
(block 8 6 13 0x12eb31364151153ba40a353be64a9183edf273c9455df3233f96512a2054f4112e2049153bec122a7818b375b9e5e212370b373baca5a72f70fb59c9e3e5048d12749682205f2fb0749a6223d502b539d3ec524e49e8249c13d2f4b040a9e4afb978538b759c9cf78f86291a4752f4b2f6264fb4bc9d3ecb0cb5b858a22b52122c492c74de207091662a5361d4fb1d2ba8646cf16e20c2ce3a970c62b50605d3fadd66a911a14d524742992523b935b9fc4fc7d667375884d4452613230ed9288744e22ad17f538a702bbf9cc29cc7433fade063a4eb0f97a93d81c94539435ed0375c44a588fd9e8252d4148c764ebf)
(block 8 7 13 0x39c26e4b390f59287ac9445c9f1f9c95723e29c8bade5e4f84832d27174bd2c74a561ce7f24b57429174b92512f2f47e96eb14b8f84f1eafb92bdc899012829ec24554915fa73132a311979551ea57d37392aa57e822f657d12bf315cf5718a5f8bf3f50e28cbf4d85fbd4af95f5fa6c9e3d5ef4b92c0c282919e85aa7ca48bd818c9a897bafcbc5f8bfa5be459c5fc0cc1d2c5f84b9f4bfbf967bed8e7a17f673069785fa4ce74bb2d061255433d0614184a0ca75f8bf62d36220bf388afcf65e2fc0e2b34f93d5fd2df30914b5f8bfa0bd4888f5a094b17ef57ca1c52e2214f7d16a5fc465e3f57d116821fa3de96757c9f64b27)))
(branch 162
(branch 57
(branch 95
(block 7 6 12 0x3d458c247a8c5848f54252f4b0f99292310667ade1233e3b0312a2131f52d1a2b55223a4393ebb282506be13c62b06971f23a21c9f5d8c52a63f7330e23b49b587f4bd191daa0c7ebf935991d494475255b9fc8e91d58d6ea65fd6716e7f81bac16e7f149494feadd4c5688fc449f5a84fd9cb3c464ab3758f92cd5911f4a9bc7c8b382bed2256ca0c95eb27)
(block 8 7 13 0x93a948cd8c21d4207f50bac474ea2d54a4ac9d3ee912e2320878cd051aeb1197da953ead04c847d2a9f7da464e27c1be0a7f2323fc7dd6b31257b92321311244928b393d04fe23a972cc3dcbe2ccfeb79787da8c495ee4964eb78f83de82a112a1eb412fa5ca5a4e24a93d05f242484a5c84ad62225d258e934e74fb1415262cbd2e0599f63e83096c765e979382de83251f72f16e7dc7deecb10e5988308d8fbd417d321fd42c51278fab56e2d424a24f412fa664612735c8dd2a114239ca624f2335b1450850c9484841132a1a0a564614a950fa50bf4c573acd3ebb15a127659671d8c9093d44659659a064f12d7adb56acf))
(branch 122
(block 6 7 8 0x4065a4e542c516a5d07d468590f32d2857e3f456e472d62d049692352d966297ef921220709918a324b2796847d4e2825d92893d6d2596add7eb1)
(branch 67
(block 7 6 12 0xcb93a5caaab693c8c75862aee460979ebce4f7f24a28d275391349c7c8f95a8c57d95340dcf250cb27ac57cc8cfe30453aecc54fd7c889422334b49d6acf1554661240cab883bfbae4a3ae5a152fb29ca9bae4ebf24659c2c24670b09af93d46405ee2a42f54ea33cdd654e4f1f)
(block 8 8 12 0x26c295425d85d5fc04888bf8e9362869747c4592ebf75b1440d7e32c45996a76285bc0c5faec32cb72b8de9717e51891afd2e9b848a70a365a7c91b3d4a16ec5097318bb60afdd76320a22c50ba57e1432f414929d2bf2f85fba4506228eb152232cbb23a4a90541891aed42e9528e91034bc6452d2e14eb7818bf2ec2ec9753af4fb0909f418bb5088cadd4e2dd96a507f7484b84ba856f2f628b71253f98c60a0d7eebb18f7196316475712f270a75d879c9d964758b7f0a50feb765c7c8c8bb08d45a9542cf11912ea184820e3b031418e874c76332748883116530a631adcc175afef22f1822c4424919f4aebb5091901f7588fa330152aed4e12f27142f70a58cb0412f2d50ad5964051d2028d2069b1165388b1ae0641bac32c975084767b030a674baca886b20dd76305375996504a0c75d379549f57e45))))
(block 8 9 14 0x53ce45fc3d11212109a88bf679cc768bd84a4e1e1da84cf5d71909ea9e13150a72fc5397f1575841adc5fdd6bf87cac13d65c154a14d2ff3dc09ce1e3147a8b739bdc5385067b5f27a5e9f612a3a5c7c32e960f27eb25ea0e7abafc4654f09161a585fcf5f2f5818a709962cbc54854a1462d5e06bf75c941429f29e8220aa710f5bb05d20929cca24b934388972830f26adc7b853cdf038c92547e96a7628b6a3f4b14123f519e9417abdd960eb62d04929518c92513d92d9e83031d6284a88a18ccf5da1d283a0c3d7f1d0a0df46496b4d4f8ed1eb4d5f95f32f5117a628eb3b57f81ad8c90eb5093ec52b652e3e504f58aafe4a0aa8ce06bf0bdaf92e25d7e9319e2444899d7e7b92e835382d6ab5f1da5f89795d2f630574bd2c2fd2e8319e4248ccbd2e295195b8f55f9cd9727)))))))))
(branch 115
(branch 93
(branch 127
(block 6 7 9 0xad544a2853c662b8713e1fe5629c7eca45494156a531522a59c677e8b899e5b1941d8c25a4b61a7e9fc86a32b911fc3949b9a9ca62b50907f29abea722b570b9848398cefd4550994d8d06a3)
(branch 141
(block 7 7 10 0x8745c0c10ebf21f230e2a311dcc3f4c5399575f87f0ce4355cbfaaebf12519a494f8bf18aa53fd7e066b086dc63e530fe20a86882a9eab1fc382d4feb90b93f9792f29f1fc5559a3f98f06efab83fca47e8a2b26ef668a0c150e25476a9c7694eb93f98c5160a3b4b91da3b5724b3fa8ebf43)
(branch 92
(block 8 6 11 0x58a5484a3a19dda8d5fa0c18d7e1da632f90628c5194c424ed50ac4e27f0a198c2b4ce835f852a0e1e8710918b2512559d7d3e14aa30c651d8c818b5518eb50ca6713f8b325b6307698a4b59c3c10f47034387c3f88713e5323a53d0eb30fe27ce20e233a7d66a39692d4661e29e8728caf98c4f8bf252929650e2381e2c4b5520a560c8c41a8c2c52a57c86c25063048311b0917d8c29962713f90916a84d8c1c61eb197c828712894c3bcb505acb4a2c5409053bcc54aacd3e2a42354a3b5528305ab153e16a851da7187acd0e73)
(branch 134
(block 8 7 13 0x53ea28511652cfb0f0995390f2b881a7c531323e64681a9d8a50c8b91796d8ddecd07f878a19fe3e286bfb387f2924668a792563b54e28c8facd0351bf87910e2c506ad15b0f2b8bf1da2d49962acce6eb28629c50afe83b187111d4b4e27d07f508a593d4e2c5222f50e5716210763509cdd2284b50fa398a1018c6a950fe83b1ac48a43a1424431a1c3e995f9631d26497a43c97d8ddb190d625cae25c1c52ea7984b1dfd2227ce6ef073a7a5e13f87b1897171bdafe8787bf56709)
(branch 148
(block 8 8 13 0x10f2d053a1d9b570b34a8a13f43156f1d48821d4ec56681ff0f43206c512e29c973c876d7d0eb37587c428819f6123bd9a14ec5059a550f0906b62b340ff87a1903628a725c6284ac3ebe8759bac3e811d6102975386321248a0d7e3bc8482855243d4fb8c75da5ea440a6955fbace20bf84a4425e5eeb599151434ac2441aaf0f08387d3d0e570c5a08b7768b1b159a2cc5fd8e122a4c512a12aed0a8d7ddb4943acdd673)
(block 8 7 12 0x28c5ee5f0314619a2f6132f818a340d3e2f0a352a1c3189f476aeb31da143098e8edbf94311d4e5076306714b574191d4bacdde28c2a54e1fd7f0314628d2e2f2560a7a88a784c76876308ebbd2eb39795c23b015394317f03508818a3425425fd9c1ae077f178319fc4be3aa10be57ca33fa9c75afec63f491b1431afd0e12e4047ea56129110e12a9f33a945295223e8725d8aeb5987c52ee62fcc591884c8c8a31491afd0e2544b52a8fa1c3e84254b01125aba85fa55dde2958a9f5989f13ea1212bf23a45dde5f8bf4fcac11d3fa85de2a57e83077c257e2329518b874facec673))))))
(branch 83
(branch 117
(block 7 7 9 0x5bc745bac42dd630d037c356211aed2730541ae48aa8628c5568b438f91f07143c54b306e4e5153f8ad4e63e83afaf48188f06f1f59b14358a622a13a42a361a3715255ce251503207519b93c58ebe2a30d4c9fd06bf)
(branch 129
(block 8 9 12 0x9b1f8c60330ed066f132633f886a0c474834327d5c13e6e18eaf9f03f628be07f25062a64d6314b94d90cfe136204c75709b1d85bae4c67f5fdfc2e46f0ae3b5ed460de6b0849be2b530455554d90ea67fbf98722c5f85717a632f85f1c41e4be274dead4b89918a3f3fa6ec72f03bc59164d8496029d9c89295c92a3a25c3c92e4595c8e9fa4f5ea0c0fd8a192fd27a7c4188ec349b4b85ea6d466fab90d23ab913ac914a4d88697c234d69f45b16a34f)
(block 8 7 10 0x66d7c1930d3369e234649febf09021afd4dd3e463bc62a456609bafa2c9781fe1b31afd8c7f92f3fd36524ff6492f09758ab59afd03f6824b4057a18c8ed4492bf5930951d2cbf95f89847b244351564a44abafe87298ef21a5fe2e9118a23ec547b24c60a62451d5f8a92fddf231556697e31438b34768cd10e46c56aaadafc4d16037a1c215528f5c9fead0ed10f054882888f37ac55acd06f6688f9c4ff43b25471b)))
(branch 143
(block 8 7 12 0x5bb045c8cda887f5bc2419260a3ca0ae5062a486d4457c212834ee1e8b435f90d3fc11b45609928f1da66892ce45493b4541ae54618b4b18a436a23b52960ce4a09824f552173a0a2a6762d1566eb10d10538ae5064144c87f4eb14e6474a5c345461a53ea67321aa8a0d3e2a77f27a54e827323a2a67382aa42aaed948eb86ce48695321b4f39d2d670f17e105628ff7f4f8bf17263a189cb0476a4aad1da494ed9cae49c94d471b)
(branch 173
(block 7 7 10 0x86a125c45f4f1935f92f11e4263abf318c13248ca4ab923a1fece1fe8a5488cd8e2abf4188f13e49433c645e45d253fae546eb15186882abeb9418546af0d136609415ca0c8620c1177f2985cdfd067f11618a8b8989b1d286972831d84d8ed41886ca6a37fa990d6f0f)
(branch 63
(branch 203
(block 8 6 11 0x3ac55e46c585c8f94756a9b172545575ac8e1b0f0b94d9251925c90910d36324b5314d673bf8c52e6bf0302957a8f878ed28447d8c9d11b76853669cc496be2a27120b6387a0d7227a99103809cc494c60ea6d39a3c54e5e434a8a96718794c8d9ad8ab7125a588f22a830ff80af5d24942972524b2d5ec0572a311d318a2c94e62c48aaa5062268b192495421531d4594c8a8f986886c25920c0c253b638e9ce362f410b293992309612df7294dc34455522f4426530d48d54848bd8aa1ac929626d8a0ec45aa62b010ed41a361f48d45846a3c31add422d41dab739d2c5b8715aa4b090eb228fa854e8b916a75116814dc7606bf)
(block 8 8 13 0x87a0c8795f8dd4c628918eabf03083ab88355eff2310d418838181444ed7d1e3b14c9297f57e1e835c827ce2531d66b12b2071d4365e0be3b2026baf9cd8ab7152496a617fab8c9a99ce3624b452c624b69bd901b3cbc8d8424e7550b0daeaa9d09b39884c8d1d41d8e8a20d17474475076ba8dfc084d56a30d94880c264b5f81afc66857e4b4b6488dce48b8a74b11b7f91bafaf5d214c8e9db510b52c3051f654bb6722a32f8eb34299633b50620d6e2032547536bd5ca8c1515ca0c2e4e61cca6434a8ae506b78787310d1ba0c84bfcb1c0ece236bd2e4aa89eae5060b9b8c6dfe20d4377a7c4396339a06bfab9512e4545728328c495d60e29b24a15150ac61a6b8187e946530c5819ae369f08a8ed061ce3601dca4de1bce69b81afeff83))
(block 8 8 14 0x8dbbd4f12e398711cd070f21221c7321a316fe1f76333a6e062b450cfa8f1cc2b61a2a543aba0dd6bf29e21b5775acc26c598535ed2c336a3571fa24b01ab8fb81a3e9e2e49b17a46573093edfea315a4f8a9d14a19192a673a2e04a9c557e1074512f37a5cab9173b68b810915f8975b8bf62c55662b423a8b919812a62dd53c0a74e6bf8d855eab250b0a758a3251da88c54dc3164b53abdfcb591924b09af8ad1623ad5b4511d56d44ce11b1d136418c516aa8db63a0811f8b133a6e4b8721a8eabe27c4f91c0e69f5a8fd360c6471258e8fd8a8babafe0621cab85f94e469f17f2ff574f9cc0998d99ea2ab80ad9bbf50d91a3b510c586a3a50460b164b57a789f0ce4653f090b5546ae33a6d7f031fe25b67045532b362a87575fbaf066b))))))
(branch 124
(branch 147
(branch 98
(block 8 6 12 0x4142135b14391a9ea215140ad69b1d1ee4e54d8282736552d043be83097ed844a59aa2941a694d5c4add442d34d4e54252ea2b58ebd421f659482cd3f37a287f9a4cd082d463a48e8b79539435148fd34c68a7c2889b8d44a687ad36a22e337a2dac2971123b51a693748e8b795a860a721ce57450f5a887ad46cb297d85470a1f6879e443d2643a86cb2984c340bb7ac357e25ca58291d10d206a2bb0b33de6e1675f82dad4e146a74dc6692e39c34a2ca5f64dc5854ab4ca682305512d23eea229cb4a6682ff15bc2957a08bf21c2cd06d32918d9583d5d85fd2c2fce651bfc9d648b1af2a77dd86133d051a9c2d53e2c2735faaf4b12b9e850d661afb849051fac909f3993763a854b25)
(branch 86
(block 8 7 11 0x43e82fd12352963595da5ac743ec4fb054a3bd2db29fe3dc3b5224b4a4b054b851f6306836594cf4182fb33476a442a2839683fd9b2d7d9d4768ed3ecf231c43bb54285b28654aa29711a6bfc54506cd5ac345a85fcdf1a1f6a15245c5f7391da5a853b1c9f2fdf751868768933b543690c74a6d231ca4afe37711db518e943504a1da4a68b53eee35b16a2fdf75196bd43243c83cafddb6923623693b2a840bfccd966e23e9f63d05ea13ec712627cc760b240fa734f87363a854b25)
(branch 95
(block 8 7 14 0x13d4944e9f692c145463a5467a2533d4b5f64b53d848ff2371d0c7ad8fba8cb69a0c97d89d84cf6c24f47d8410bb4a93aa1b4ac4b1831c73649f71a9e882cf53b6192bd42561a237250fe2eccb0d5a961254ed3e82d52e20d770d7f80cb65a4a752220c7f93408e9d3583b4b8b1212a72cc94a0c1da5c4093a7f48d8c2c49246cafc248d89ecb5ff630ff4190f7132aedea990b58e83ece63ed3a06f3fbed2b059e88dc264a055b283252b3f90e06364d5c9e9766525b2b39d952a495495ac241f673212bb4a84f9cd6aff0fb1f7054e8b325221d77094aa461ac1)
(branch 89
(branch 103
(block 6 6 10 0xbb213297acb44367a436930f1ea43496bd612162fd3d64ac9007f50d96972514987c36120fe155470d6690d286a8cb4476a6a2d2deab5)
(block 8 7 11 0x4143cbd452deb1d24afd1639e8b54b89f53cdc8e8a4c752d7a877a4c9babea747e4b1b0f24b9654889f122a72d5470d1254b49293d4abf4496c29e84b93e9d10f7793e95b2c36125944e84fc152b3d12e12a9f7d821c9f4ad96130d48b044888ed4492cb54a13d526469f398fd21252cf453a5a14e84cf5fa9504b6827f3bcbaf5948ef23a12da0d2e4a48dea9f8d90925448d0f4ae129f12e50a0a09fb2c252a9109687164c252a109429fd6a8786aec4a68a424c91f658612959e8973ec9e8fba28b59499c8494541652850913254e27d7625b0994a8dea29c9f0a78296a7f08329d3a3ecf2254594cab184a5c4a8438ec4b4b8c3ecb094b887192952a305539c42c3093f87ec253e16a87192b153a8e1acd))
(block 8 8 12 0x13727a3d492b25621cd650e6b3c941ceb70d5aa7c3267a92894a5e8643c8496b2d86aec20c9312596a1a9f6082b9630d638831fa86b041fd061fd26cf21e43c6a0b1a14712b9fc294ae9741aedde1fc4a65aa30933f8ff4dc26f698e9e546b50a54f946c90a33192d7d8a6cb420d3f2524aa689f96bed62c710d9e8c7a086795dda4e463a244ca4c6387f4ccb54a1de7f2469f3987fa1a992525361ab530e7918e48d3f1b252252ed388ff0835a8753fcfecf5184b9944f9cd332d2faedeaa10ff1fa975d93d23686b264616ab10a386892a1aa35ab242964a4961ac77d8276c32510624e36850fa8da8c46d256390d91857cfb6315f3ec2484b35f623a5867a4743ec371a3d21acd64ac412941946b166849a8d92b51499186147cce20b5f1432354aedeaa7)))))
(branch 135
(branch 134
(block 8 8 11 0x3899f5f2be49d3d2311a11ab5b584c9fdf76315a2edde2ccef768c12a27d0c12a2adaa8c719eb342bb4a89555d53932813a932c8bf25cfac1b6ad5371d15a13a969fd662aab1165569df2d4c8b695f67accc57d832d36b11de94cc56acd126073abd958a315231de1276562841bbd22a15d8cb252ef066a0dde26d967517613efd65a144a5de1cd232aec1a4c20e969f6592911b515fa5562176ef3146781a6a3555f97196a6477a92c118a25d7f77825d07634db2d6a254cf12a4e9312156a7f12d17693ba895cf6aa19a752561e4a194a16cafd27a58cabd966232c71a8b14abac652c8ddfc4f4e64f53f573f89f5dbbd6709)
(branch 148
(block 8 7 14 0x3343046a678c152bb42d5821dacfa8c7433dda96845bb51d548ad0992a57e42576ed77a847e941414828cf2eb5556db459bf6c613238bb4fd0cf8e9faada8d24166ef5d97e15260896ad2bfacebf418299a0bb2d30933506334bb4bacdfa25cfb0b33eed2c10efba8977ed055a12d294cac1183052d28eaa42cd7614a9765bf5433d2aaa78ad53e3a4242ccbb84dd45d8bb19697a0884dd4f258c5dd5c7d50a95fb3104ba64cdb69410c10f351a78a5a0db5fa2849312e7d152499bc2589b5fad452c263a50459c2484afc2ab31286125945297775a0d5c2fe121834fb881bd4309a0da67ac5)
(branch 141
(block 7 7 10 0x2ecfd1fa14c4fb2c7eaceda2daa989c1453480b360b3928214f56a36a33119619731308ad11624d3ecb46853d3f2319eb366cb4778bb21424d2232c4faccfafdb28ef122ed19f51568a7d445a94f3f82969384d95faa1a49232ca529f4536ae56ad662049b1cfa5a829543558495ca8adaaa82870b651ca7d8b1d)
(block 8 7 13 0x41484bf42a2a98e97b11d3f51648d378f229234b4e2ad1239c941828a8c256d8eb1414f5696b81adb517e86996cc47e8f32d276c755a163658ada8a966247d310a6da551a7c758b991099e8aacf62226cbf043af8c7c243152f63499093b59eb395859db420a8f59cf4528b382d463e0cd8497576acc4e9fa2fddea10aa9bed226d6a23c15d26bf136cf0e641b1ddaad0b6d462653539a7877ace12c58ed4c5449ec465e20b3d27b119586387ea4d82a51635a8cb1fb314054aa91664c55a4c44c4eaad171add8c32eaa3dd0659ded52262b52cddecd9695b262f70b5d253d498932626f7bd2c79862dcd2624c24d3ecb54a2ca4a6244426e9222379aad8c989317784fb358b57c08ad15b3196ad46085898260ca92ada55a33d6da48859ebb63b37))))
(branch 141
(branch 95
(block 8 6 12 0x10915f8492556bbc7f90d47612c508711d48a74308de55d0e5359821cfec54991f0ad5a8f5278f508f7ad7cff5115a55eaa0ff2580bbc7a91d8488e8dc84a827fc29571ea7fa9b14e74b0c98484ca4492c045558aad24b6d2aa4966f4d7a856d5456ae34314e39873498426aa6b4fb14569571264fd558b7f8ec0c7a8f52130d10d84d0cb53f92d2af0d2d42c4734588b21a58d5d26ad77849bd429deb5f039cb6be14c53ad4b1a3a556636b20b41abd451f4690d3fc1c4389cca7468849c5420b534a355a262ad0fea597d32f51097a90928305c793123f0986a1d8abb2022b43ed564a7f830dacb09694160325151b582b6d30192d342ec37ab56a1be4b2d7a88b15a9116a26325196a7a983ed44ad46bd63aa9)
(branch 100
(branch 83
(block 7 7 11 0xb32aa59aa50313e2ab1d0f54890f4d548712268f11ea311e33acd9a1f1ea19dde3d50daf8fd81819ca6f54dc34d7c16667afbbc48a0afd66832cc4fd1316689bd45eb4d09bd3555bc955a8c75526f06b14cfe53dde0cd33bbc7ea1a7faf8197052123f64a5daf8cd18a43d96fe6b07f6594c298671dacd3f23)
(block 8 8 13 0x3f4778cd15b55a8cc46783facd1e1de829bc56b3d261033998e9307eda6461676ba59fd3f1d095918fd49833e967f59cb47ed042bec1da459976ef7a89d23cb0a82ef2ab2d528478b343c4c5689f24657e967f59a945d87daf8a54fb142cd1d2950a3d449a94e627c27d4b4b3f84fa9576efb2886ce63f250ad166cd518f5051a565aff3f852bbccf2ec56a8c5494177acd0e0cdaa9776523a51b143150e256a2a0acc3fe623fd82ad4fad41decd13eafc36621de3bd9f558e886a7caf8599770da5bbc167235d8a9d5e96fd928a6cc51da88868c5aad2e3f09))
(branch 90
(block 8 7 14 0x9f2ec2635147cce8eb2c29cbb2267fb3e624351d60ab45997617c51a4c1467d379fe67051a34de56b34bb538a72b53e28cbb12a6723acb23a2971d1ee544df2d98ab59ea90bb7f8ad48cff5394b4dc608a3067989f6f626e67c2d5424d23ab8ff57ccebb4fb14336ae439235389321f0621ca71136689319a498a152a7ce64b54b5dd5c2ec4c59b23bf898b3c91a9c76a5abbafa6e67b2848d9a9f2471d7bbbc47d962ccc38ed65966670c53ea7c3596623aeebe146c51de27c1ff6d8fa8d8a5321255d0e18a9f3eacc474eacba58bb1318e9827d0ef8eb2e467f)
(branch 80
(block 8 7 12 0x31450c9e9f0b3a78fd4fd2c638a4c75fa6f0a746939868a54a5fb5f2aa4c451e0e962ca67d2c2ed6614b5d98e4723a09ecb779bd2773a79550bb1767346a9414b4c88f7691d76f5afcb4b0880b1543bc84963ac53f42ec7f629fa57bf843982659667f778c51826b0a6b315255c4050e7f6298ea7116539432862cdfb654faee9e0fea714ebb1662645d93e73358fd0fd53996fe25b4f3b51aa50a74f852a9d7709afc8c6599e2628d0a4e154548c75ee1faa50ef3ec745a5de730937e8b377d2eca25a8eb041cc475ee8b4f8a529a8753b160337)
(block 7 7 11 0x31c18cad19d962b58ea719631cc5176a327250d7663539fc4591d1525dde4988b9cc6aa869715ce3b5153d3c2ab31768f762bbc3168219656cb45d95518b69a7c7602213570a784d7c5d97518e62e2c5353d3ea29f14a538295767f0c192bf56616d929255da1c6364a5dd7d8a14ac109f52852d0576c518a57c2e7518ed3e46a74681477f53bd4c10673e982152a766accdf05)))))
(branch 129
(branch 145
(block 7 6 11 0x31c2ecc7508809958a7f1faa88c51924f58b519b87f1075715f1bd5a1371d62d458f4f0fd628bb24a136abdfd4ec5a29253f492b044f5ea1fb311432552b1413cb2d5e9ecd9b8539259bab4ab89b53b158e9f2a23145a976ed8481db29ab857b199c76a529d09d988bb9eb142af2927a4053a993f9775f7a9575163abf)
(block 8 7 13 0x4245fa12ed0fba2b347a95514ec50a780bd67a3f59217ebb0f55fc068a2ab519c8a8bb4c75042aaeda8cde6211f551ea9bad45d8b6941a8ab4264c59e8b556d55ea27aa92ec21c568fe6fbd8ad1256b5576afe531304c96abf3f9ee0f29f13ec12d45689d9cb246496aa2afeda3d4b509dc6b247a9311db55339571eb6352d3abf0a5a085dafca50fe5dbd6af5f0ad0f541ca58e33d6a27592063d56af1309d388c9b094b80bd57f6d548c707d6389f52b25fa31cc91f63ee7b090675f9374f94b1922fe6239b68bf4dcfb53a6c29c80cdd4227592a562c942b4538c10a2a756d458e63c56957c7d4415b65abaa39954c18a9333c24d8a6fab8a909337ab6a32914262d157e33c26c83568ad92b1c67a8ab50ad7680e29b12f4de2edaed2db25a9925a2afe971d))
(branch 123
(block 8 6 12 0x19e21b092a686a9d9243466b3c4764a49449c761a855a84356a16b2552a7d82ef0fd508ed424a592e808439fb0592a95821defd23b4b2724e55f7ecb47e90986b25621da969519ba6c96aa48e85163b3792994a8a3a2a64a812c6a899252c9b951a5937949f63b0d5ab2c15f96c344b62252e4b376592563863c8c25cb59689f918b519e33ec74b9ba6e3a24a94c8c12eef9bb2c7693749542c723a3f54ec952854a9f2d08353b249493643622b566ab42964a514a2a963a14ba284fc766ef311d9ba8d6a52c9e93186c24a9a6f1d648a594325282a5c7c30ea713779d3cde4e55147d3f1d8293915f9caaea724a325fa25d4a9f13927c4e9e6a7afd14929de5149e897a2a9492bf53f37136494334de14546a2d3ea7af91d273258fb1e46c5)
(branch 150
(branch 99
(block 7 6 11 0x12516317654ca5eaa110d4689cc954a3f47aaa2296723d59a8d5893149492bd552cb04d84cd8e970d4e925768b12ed1d098aa6c7257aafc8e9710cd25ce2698691d1336522219ecd222ffa78cd7d9d6aa2b69f1771d528b128654c75ea28c9b0fdb1d6e4aad)
(block 8 7 13 0x19b0912a588f51070d5a8cb04ab356acf598b508367ace867f123658869feb556a342d56627c24d1f253fd923fd9649465a4a6f11daaa4b3767aa45a91e08765bfd2627b5f0b310965a7ebf0d19a5abfcfe5e492a845abfc548fd92cdd9e2d45a8b2d3e3b3720219b119e9fe15166accafaa3631de2bf09cbc8e1a7f2a21fb378ea4d2f4b0a592877accbf978a52fc494b249602952843e07f4fa841deb533895282a33facc76afce62bebf286569eb1d948ef162f5494778871cca1a657f0909184cbe1a1df55544868b556c45fe40488cf41673fbbd4a405eb2517e2d55aff15a595de6356da8c369613e4baccbf19e24ab325dde5f95c2469f5089f15277ad5665f9cc2ce4a8ea3c5f8bf7a8ef16aad14a1c562f58eca4918ef4c9511de735a8a7d0cef66c3455506a796a2d4bf16aad88bfeaebb))
(branch 132
(block 8 6 13 0x4a52319a64847dea62aed7f510cb528bf628555f72902954f55af8658913154f5f86c8c3157e91c752e48c474a53d54eb1669294943058b1d11d9e90dbf8ffafb2462d04399063f4679498e2cc7e98e694f95121ac55fc8d776311d648cb1962aacd539fc92a8a1967986a7e462fcfd23ac512918b1d5f865bf45f9fc3b57e5298aa791a5c13ec591b358f571926084961a9eb2536192cb07f9fd96b523a11d64d4d0d8facea248c64ac497acdfa23e8f11f435f6435925aa7d8a0526bf45149b2aa30d3fc8c8689ed14a8c35963f6931d4b862c7c86c8c3161a11f86ace475921a21b257e92562a4c86886c95de3bd6a3fc4cc3476d7cef469254748f92511a50b04e70d62afd774b)
(block 8 7 10 0x47491ca45892345ce48e91d82a475111d495054192914286a7e4620a9bc749b93752c940a8cc54aa7afc8d8f6314a14b258287f1378ed3c52a7e4629c18c9352a842a59a57c9f52c158a2945387d56e4ac90a7a7841a9d3f235691d0a541c9489c142ccae31ebe0e66b14239acd3f235dd5c049a8583499b8cb76863a4c2ee7b050c1678639fcbb528931f49d9eb264a18f4f13116725af90d196c7a79fc1329f59aee474b))))))))
(branch 119
(branch 123
(branch 145
(block 7 7 9 0x237311365ec44a4a2209d98bd6bea71675891d9891d888b128b1d13e515625163a612b228b297ab3d432511b2938fb191d1faa2dcc7ed8e6e0f53988b0f54f9cd1ab74a6cf4123a2e51a56d6363c989439c84c4c71b222b958d7d4eed)
(block 8 8 13 0x1173704458b094b8975398c4b8305fb414f92b1094f8ed9bc761e08ebf5529f425924749f052d05094b847553414fb244aeae2e4a623a29d3d6f0fa99cc49e5232c5164a28b2586b3d624a44054aa093f2560857f26101b3a1acb0ae21ce6a1b9ade5a25243486d4e9eb704394b04bca1a2131db1b2e1e4acb194f2724a4349b94b86c94162954ee5c9a21a42c944fc9cf31121a96a6e2dc2a7095ba959610d2d67c756a3d4425630d21b1129e868cfa992913ab53fc75928323a1da459c4475162228521ad42a56b2d6792714956bf45c94524f2956c344e6e659d2556cb48690d2e4ff0f26e23aa1a090f49cf22c6f523676cc44292e45c254ab5658b529e5aab47e9ea3d44ac36122b56a9f21a7a81f4e74f5690d21a7a9e446deaa55ab2c23ec68d884ca51bafa9d9293))
(branch 135
(branch 93
(block 7 8 12 0x6290993cf42cd6a3048f76cb415c74a7e9e27b1112dbcdc6af1d08f27d6653c4fd6e3b8b08b2b659c263b0d2820b34f91313eb33fd969e16644c89a84ae7f1132cebe8f76c6c3b6d217549bb6ae2e6574b94f09350c24aaa120932ba8450a5c2b5162b506b7a7c742e69e142fd84ac4e242425c7f84ac43167a7ed0592109a78fca08ed1db414bd7d6729)
(branch 73
(block 8 7 13 0x46c528815ac74424a7c6e52fd16a2d52f0d037a14b1941a9a1cce504a08fa4d91476af2b1236436a6873f88121a4a50d379f494a1a874baf420484941969a41536337a128f3384456a2131ba7a1c84a82476a66f3f90d038c265221329439fd2ec50a0ab44f612a515ab58e8426c62128f96c445a8b8d56120e68f212a59e8424e68f212a5adc758a9f23646e1214a8517252aa5164448dc742e6222532784b148486f262b12ce52fd2d60af63042d57035784860eaf0994c34fe58c45a948490914a59d05fa0ad399bd098eca407f3eace130d4bb2c476824d871848768e71d23a476361415a9e494c24e64749f0ada0a1d17814291308e95e1b094b8871fc4388ed050a55d63849ce4ebf)
(branch 63
(block 8 10 14 0x2d74b0b527ce6181aac2567630b52b85ac747eca5361098e9db6910d418e76321248e1a43439c9d2976a1d7e2c486a931d54ca98389375554cd2870b4d563a5ed497682131da4c6c15542a74a18491d76c36c6a99bd677f236869e64743f65246eaaa9d04a09624342859b1d19a33652b1aa85892b8354c58ef22c52a4ddee7b0912d4a4a0ad67a25a9733496a52bdaabb56627b092130d3cc26e3a4690941aa63b626bf2b859aa6c50b94d906a9893c242950d3ecf5671d3cd3f570734d81494ea1539a98c98dcb98d8b8e2c4e70a8ddfc2e2475624389dee526f25a62d532a623769bfd948a8721abd8b8a1b1d19a12b09b8ca6ae43697835988e965c9acc59c8c5984c6972386e0c3ce3a4456991d6d3f4f)
(block 7 6 13 0x5691e25e1263196444b1d04436974f919cc283638e81cd3e073abc257f1d868a52dcab9fb4116e4357f0994a0c212735f90d2a4568aac4d52bf4585fc4c334de5f9cd2e141399bc2470d37ad4284b513acd39866ad53623ac5076398631cd36ed246434669ce5ab54b88ecdc315732318a316531345adc2d48b29f0d9181731115a5044de838130c758a282ad649345055a2b484a6d9a7939a7c875b))))
(branch 147
(branch 75
(block 8 7 12 0x4b49c85edc65a60c34aa9829692d8ec44445fe5fe1a435114ea9c3261a5ee6e26e556530d888c121aa78cdac7a859632fd6093d44455e52f596d045e99621d7e0f350ca424de6cb10ebf968cb295820adaac7419755bcc6444461496de72e5765cdc4e5ea23355272c148c36c6ed14b9e8316b33d0f3a5d965a23ac923a47692163a6873adc7465bb63281a98aa849a86cb192ae464c2d56c72d0b55e6325f8a717a606c7434a9652c74162cf5fe50c244c11dd8c254e28eb24556a6302b2d24b09653ad34b098233485304df55b1c645645dbfc316c22cd82bdb1cb423365a9839e5ec74b868f54740e6b337d5cbf23a0e6c527a9564d04508b32eece155434fa10d60a04bd2bacc5f86095d6673abcb65309)
(branch 95
(block 8 7 13 0x8730691a7cd6530912128767acc27c23a37c1a0cd620d4eeb04ec74fa4884cc342444e9d41894c6cb1d55262446321a2744ec3522155b1bd6a6831532990904758a1486972edb1a4c4e835a74d2212c91422c53b1d3eaccde18ca9a4c3d652868eb8e849c2522b39785392659d544989d31858e1a6346b250e7f292a08ffb485c6d2ab94e360b923d5e5a1fc489093d458c35fe83b18831097a91d5a9fd2f1021d68133a7d6621b9f12babe2c14d1b4fd040cf8bab909b3cb686bb2568c92d888314df1d4444f65af5a09411ea4663b659288ea82476d36713f5709592dada859227c1bd429d8ed8c4453e09d27d6b1d1eb29408c52844f86f3fa5592b38490d28284a0c2ee120ad37c74b4c453a504b1cb42755a6f23a4c5494156a1dda73)
(branch 145
(block 7 7 9 0x1412829f0a4c74d623ab3bfa9c748609ae8244423a7e8fd6095f07414f9ccb28a51ea52ad4649115aa1c509be82444515fa4751b9ed053e56c18c8e966858691d0deb38dd8c223611670d111b0979868ec282c5218a08ed671bb1dfd4e7f)
(block 8 9 14 0x11101c4ff6353c3486c94348436c6a706fbd8669c61ab33f87fd8d77091fe32e1fb6353bfc256132964d042d59e434aa8a1ab95519f5739957a0ca5662c6ff11d5095c469661c542284284aadee5258dff67849fd772d07f20d7602d5ff09435067f16a0a1315832d528a1282ad7e9cc67814a7d14b2d84ad48da1ac93facc07fa0cfb0918a524a0c94fac93fa9c27c4f9093f94de61cc25b095a8eb649fd6658d06bbb28a70424ff957faec504fe4f9ccb30b365cfe1fc5aa7c3facd76f39ed2c398c9222b56792510db29253f68287598a0a4c4b4c186a224464a54c3f4649815acf72f63a09cd3f37))))
(branch 141
(branch 63
(block 8 8 11 0x9f2cabb05da84e32d09f499091ea8559880b3cff5db24506d25565a5543d6d2c9948aade464ca6726f05dd94b576d2c49529b4894da5521cc2e341b2ace9625369b9c8c8485d95dea2e355084dc6aa2d553a095c5557a44d53549be3a23a2f36380d062e080c5f16b3a5d5c475da4048eca44063b410fd24a80c75662a47aca6aa6f649093d44253a24a84e050a2cc929cd531d24a10285112bd10a1cdd2a98ed057e29c8e862bd4314c6b953ce40c6a5b28a12e7021ac2d4bf4594c5cacd521daf59ca1c7a85aae46b0c9488fda094d3e244c910b1d2522fc8bb26c7811da5963b39599ce477f)
(branch 51
(block 8 8 12 0x3f6cb5f058977552725dd96beed0a618c2c59a31d8c18c98ac5db5f53c8c476fe19a9f9b8969eb5f26f1d1ea3354b23b28273538ca4ca09392734159a1c89966554b30cd8cd7e46a776ad41269f1d653880a529319a4a49354a9eaa6fbf8122cf4f88c9ad4f7f919411765389f0a4b364aa791d942964a5054e12af51ea50632fd58ca6be2cc91a7c8e95758e7a27cabac73d54a4e6ec906b6288e9cc496ab5324b5f109928cf0e667a7c5fca6a78ee050a2831d1162ae5353bd406f48c76aa23a1ae82732cc9b01548474e6162f589a2c474e659a7d76bf)
(block 8 7 11 0x1232358c5fe0c2cc5997f5fb2b3c2359e8f2c60c75f5385f9cc5fc8d9e8b14ba7846adcbf0d6a72261cd1a3f5928fafaec2ed1e4f8a7177655a8bb27c59893399bd9211e19f8b39ace96065ae4de23c35a7ec616acf599cc678cf32ecb49876b3e868b9b8434fa4889f2ccd6bb1415d98f23a470d7632ed26176f589a2c5d86b8e8c916654c5daccaf1d4f91d31492ab4bb499cd7f570c629d6608f64acd262cc8f172142c9658a128294ab57e9339856adc2441f562cd91a9c5699e33cb953a844a5ea155bfd2429d52f58e808d0a9356afd1653c2851e17a76a3c295da64847bb45cdda8d50d948f5f52c22e8d4588d162694c889a2ca088b90d2b9f5629356afd764f)))
(branch 117
(branch 150
(block 7 6 11 0x2962fcfe52d5f5d82b59ab530406b5ac252ebf12e5961a504abd95fe234ad47aeec68300cf0947d7c5088d2b51e832e62237355c8e2b50621aad2ba5d769305cd862217711a08b72ae832be21a972be83b1aee13430e98e91da09572cf2f929251550fabbabad429789b0812f618bd5f07412ce49488d16f72f9e8c92cf2505eba6131db284744758a57abc2652b3)
(block 8 7 14 0x46424af564866c76326711d496ca12697add8c4661ac10e624d664748ec342aeb39ec456a444106a74e90162a6e54c166812b60363a0c748881d50a2f28540c760255653255f8b9abe4a48b4b8bf23b1133dd456a1ac10a0c063a47453b35162232529220cb540c74cf638cd148c919599254742fe3b19c98af92513b1d5f99c4be4a8e91d23abf3fe042335f1fe2348ea963247a0c4f8ff41afcce1fe8325ebf3faec7aa1a1ac5e98ab3101a08bb29633450718cc363a97b184f91d4b92521b1d10d8ea5d7f5523a0694bc75921fe4761b5523b415fe06ae4bc2a70197c969709))
(branch 93
(branch 150
(branch 165
(block 7 7 11 0xa0892d053d28b97b390d141bc8ffb2d9ee6830ad4b839d7d1e53ee653cabdeca6f30a90c539a643c94c348dd9245c5e95c5e92d2e3045d04a95d7e304fe4453e73084af52e8fa287f0feb55c8a7d961ab3)
(block 8 7 11 0x47450552516128fb3a0c8c9114668a505ff5f13e0954fc24e611d39a2d727fafc474a09412f31d84a0c434b9b090d1427384afece7f16645ece3365e19a33acc50adc63e5e11984b06ce57109419092be4b1092b85d25a05668fa2884cbd178684f71f2f17584a835f7fa5c11af52b85095c4a4ae7f0f55492950a3cb224aa0a3c88a7ebe1db650d23d5663b583411162b9fe226ed27d7213f632cce61713e504a0c455a16a8bbfc27e1a7a9cc3d62e5a88d24ddab910876d942355b412a9657e44c4890d1695c505668f1da88bcc568ed436ca4a6821174aa9466acec23fde6bd22e59480d04868d630493898b5fe5048ebb47a8b5889418bbfc4fc34ae2cc3e9062f5665947e352f57))
(block 7 8 10 0x145165a289296514b0153d14ce831663fec74b24a4965249452ca459d2d8210d3feae8310d92d2ec6c924a5250d8e88ed9d5f6483fd6b3d17eadc5c2b767a2c768257c8b1668f2f23febe831251aebe2cced5f82963b453fd066721a3fca6c365e14aa6d9c418cd244e225eb327a8342c363a978c90d2c73d21a79945808ed436cb2f097c05924f68a86c969709))
(block 6 7 8 0x1378ca46fd2224469e53dfe53d1145e6f2d0b360ca0d9e4622f2f848ed43486d3c20e124f567170b3cf6127fc465a7f0b3326322629d21a4ed7e4627b5f2ca45e0279cbe12a7)))))))
(branch 116
(branch 95
(branch 129
(block 8 7 13 0x3ac20652a74442aa9d53c249489ec26222d3112536d0e65ca133d26f4d5a8a2c442a62294ae55b15129758aacbc49eaa49e32852aa2c51156911222ad5ede54e0b13ed3450d725553b114545c8b726f0f295a8aa9552f6cb2384c348a853c56fe11a33a0c8b1162d4589ce4e93111a0aec60843e067a5262b0f5c85ac8d4124648d0a4be862d64ebb84bb458863cc4b131898917a8cdd0646c2d75194c9d265d8c721ca08b176e5c1ad1a46c9e0c66f33848a34b145a9c46d27279169327c2bf1b91aeee22128aa0497a3c4f48d84d0421a4d22a8698cbb1a8a6c5c4c6473d26e5665f1528ac493a2a48c9bc566248d76ed18e3ecfeac8588e6fb04c99d4e49ab47729b1886c8d1512791d04a8a12506461fe2aed13a508b514e9118a48ab4761029d18aad2ca545f69137ca6aaf5)
(branch 147
(branch 57
(block 8 7 12 0x167a0a12b70b550894a844ac6e12cd6292ed0c7091da756f630910b1869098ea7692b320a22247e1e9da086f3ed0915b4106ba0d8c5691fa0d4d1a870aa843e0c9a21d5533a35524748e9fccf1623d61211a87358ff7f4ea0c59cde20a416c75b47df604eadd62f512d474e2c58488d3d488c251f2ed6a9f15a4f8969ea5f5884ae5b1118b1d848adbd49589d09d31ab4deb17687adc4bfae20b30595ae47aa3b49a094920b2b062a763a3d5630913e155629485913f0d82ad41a860ab46b868cf10e67a769245656edb19374a4a68f55247615a475cad45095a0aa154de5d5cbb6a693)
(block 8 7 13 0x29c56d6ba1a0c2cc59c3d0e29ca1ad5063714e4f8b8a1ca79191f29cc613e8733d6619f6310e16aa0bfe86eb4199c58c37ab4c60ed27cd653d8c1db5f278ff15fa993d4f4b4181b9bc8e98c29eaa31d0cab90904f4fa9cd71b11d5c94e1d90f318c993c37e0d074b04354e373583e8dcc76349b1c5385b91b469563a414b111b29c764616f1d056d3ab78ec8cc65049ec742e56f6305547a92d6363afb1d06037cad3ab92445263b4b2931b2374302cae4838691b2f8b11425a9d48f63498fb16b1b09da0a0c4263a11d48a747749599fc8488314997a4dda1265f1730d5a8ed18b0918b1bac91514f1d10938b1488905a0ad51218a204b15092f0c6c74c9fc7f966870997fa3a831222b458ae4c62362c5727f2396347452636415ff411fe4b48eb12fa4caabb))
(branch 135
(block 7 8 10 0x4548aca4829161428509d4289d2a4536d76c7486a0a4a4b354e8213eb323254a0d6aeb21a111148b123e58a0ef6ed8a8730a9a9db4548a9a0bb60a1fc15cfe9322a94d4c4b60a4c41fe9b11bdaa44f49b4a5da3b61b515aae4256ed0aac761b194292f46c29673a69630653987341ac5db0d5a8bb46d8b09)
(branch 141
(block 8 7 13 0xaf9ac5da7c3d4a9358a967896d7d768b15223aa9ab880aa4fe1533719e2aaa9bdd5d16086dc6af5504f99cabbad4f1d0b8d5eaa5555322e678a95ed5e3a8b07adc6aebba194c3149bd46e63144357351ab854b3c3b2922c458a7d6a21c828f558d462e292b1476126bb191f1018fd06a6731fe8ea2a18b1522a314a75311d62a2b43ab8ad173a5829c6548d562a8d2794b282c526f1939838c64c55d845ce227c4758a915395c4f885a8a326f062a9d22244b18a9ad8e5fc22e71bf858c56bf732ae530beaa85cd5e3a2e496d7d77433fa4c314fe23abb11d8b9fdea1fdd6314a1d2462c0612b3)
(block 8 8 14 0x43440ae444572b5098ac5ea52d72ed141b394121b2fb0886bfc4645b5eaa9b399c7696a7f588b917295ac4a08ff256b958956ae475190ed58a822e63aa92330da5cb476a1a2c458ad6325c58a14319049ac632b5132c5058ad6322658a6724620441c342e63aa1a1899629fec7090febd8505727f07e3fe0c0b17aa0e2f511190319f63b41b38838bd6ec60fa95d045c88f54bb5765cd233071d00ad4687f589cdeb518bacf63a58c5093589ea1c4a762aee1225aa915fb88e75304dce6eda992d2ab0da1d5c5cd2624c26ddac1a9d2e2ac725230f1d0fe47c2ac7552835390d1531120a47e1b195a88cc14ad8b3628b32b7538cc76822827f09f8e90d4c89f2656abb9688fa3a83020d332915311c3ad62a10da8919476c68308ed5d4e3191515586c750629cb2c35ff432225244e9fc5a98abba297f86ace12eb)))))
(branch 99
(branch 80
(block 8 7 13 0x4697c87a0c42a443aa6c7f84e63a5fa7a2e1722e56f1d2728d26e4250616584a0c855cac53a2470913329094cb4fa0b29c6b243127ac94d369ce124b447a3572b14ac342cf41a288311a08f87d6cadaee9a9584884d3458a5375095a0a3a424a0a1ab1a894194d148e8812c4aa2524263b49058a0e130d3a8b142d94fa53494883408b746a74549c536fd23a28327949094a5f622e8ed8c8ec9c8b893cad0d58d44506728e93986ca65af524e4669a5548f85d969fa204995da545464e2269d0fa95969168249c3784b8ba1493851c5c7d5b893aa43f9b5029d8e8bb1522a5fa850f55d972954f82462f0d23e45e725064eb725a9c93908b9ccb6be4b64eb925a0fdb1a5b5ba09272732da8aa51b05)
(branch 70
(branch 145
(block 7 6 10 0x162830ed5952a4b58a20e267d11d4b5461db1d22c8e95586a0d5a21a76a0c42b1493c154e9103e875414de794f887a15394590f4187f20aa747cc6b91058f8a740d0f0f25cc7cbe15c17d8aa7039a561a2e60a7915a53bf53e25a23aed7ed2c7d95576ce59e9b)
(branch 125
(block 7 6 12 0x43c95bcc93a8cb2919a8c0c595da8a8b2cb5fe1cc1fd0626ce76b1051532d12da5c55064550539a3d724c42a6c72d47c22d63157a8e4b1a5681853c1453a6cf50c5969eab9a088a9ac9c8a727c538b94fd64968315273a98b922a4e516a7589b48a89cbb5154d97223f31117157adc45464e5d62b09)
(block 8 7 12 0x1034542547d45e5a15b65263417ebfc428da455520ed26ea7428ed8adc55a4758a9111da09da1db2d456be1c424dfb413b457d46498712b506a7a5a6c1235593823eaaed8ac248da4ea594f15193a5623ca79cd7c23aa35384f9cd274b199111272714d93a5af30ff1fea734853c6d137ace49c91fa0c747213e4791323e834dadc47aa427d221225f12293378a941a9cda1ac1f5fb4127351167b29ff4b14f3794153d3f3725a4e6a6047ae526ed95d7eaf0503c9f5723cc56c4d162a458a5e8f9cc8486713c5489f3e9457293479412448ea0a13c4462a1b52a8f76ae509418898e60ed2f4aecf41adc5348991472ad07944d1676ae5370f)))
(branch 65
(block 8 6 12 0xa745ac42450a21442a3d62ed15233c8488f7691c76aa5629522276a2a14f114f88f1657ebfc8aa2e22a6d0ed93c34c69158ab442562425462154e0d22156295162a08a0aee13453e8ff0eda5b3d36bd05cbb6be7f939163137391526dafbb6a6272c18e85ca753e26c54bfc8babeab917a5cb454847d52ff4a929153a2c7d7327a0c143d5097e8b1233671fea996919172af8b960c5433ec6b3cb6965fc9493e2c47ec8cff5f818ff2ce3b6731f23e415324249d408f558a9c8a884a5af53f5621736782a7e4efb115588829fb65a08bb0fd589763f4e695848a927454a5486a4e2a53223aed5bab52220a9d13a4f9c44fadc2a75b829157d941475daa95c8456a75f0274ceed5c9094fa4cadabe52ea71f05e95d6e1da951db155c8a9bec306a647646ed56b3d370f)
(block 8 7 12 0x58bd42e49956a2c4aa8240c735688f98d729b115163398f8ff22a2c6731f2ba8c5189f8789f07d4faa454a54d6073a7c3c2a5ea6b1ea182c55ca4d1e4543e87f953af90e4e9d1225fc5cd7ca9a4449a7e7253e3b1b24e50449a7d53515382c51e7325279a2c0a9d7ddb159891796d2c18de61cd3e13e5f56c2c6bea751c9c8491749d297ac0df66f11da58b0ae4f31722e4e6930c57f8f5afaee5a4744f8ffaaa3b4b2a2a4aee3628c4aa7c4f9ac49a3a24c6ba9a9e4e2645ca7c47ce60e6ad13e715d89f2e5268f09d388ed56867a2c33a0aed5ca6e1e14653a0453946bd12d67a062b632879a4538a74d84cab4e7530fd568a718a43e5a76ae50208b28d8ab95ed047e81ce4eb982a7df679))))
(branch 103
(branch 135
(block 8 7 12 0x16594bf4568a515ab70e6b194c550d08dd9458a362b7495ca963a4740e68db28bfd554956e3b537e89d0b34e8bbb29d4594b2af6928ea161b0908ca962a236362eca4a161a1725314a8b14a5ca4c869721cd6e9b1722b49b60a3424d164348695594e2cfea1979655544db04b1ad2ba937a5939ab854adc549427523639a6ea5aadc423526455720ed364dd43498e88ea451909d59827506915291d4e572931512a2574d85ca442b486114ae1b47e835b92947566731264185656eb902bd8efe1bebe1f63a834da2ea6ed22a16315060c548aac5363f672a594853129b199c4882bbf562732cb09a9896bb446929a99491db53afc5572fb)
(block 8 7 13 0x86cb4a486953d2c868555070d2e612305db2721210952c75722628eac4428b110ab929a2d4e10ebd14eb151c6c4dde63fc53cdc9e2b421b2345946a714e9caf4ed8d8ed24645546a7938afe147f8fd2f4fb7145cbb17a8a8a505748aa353768a784c9d07190ed419fe2ab0d474ed9190d14a3b4a523a5893e5359c8e364742963a234a1c75dab913eb14585f45c4b67293c349c858a3b2da5886c264ef521296927a989b09d93b0493a5ab78ebb54629484c348da4eed0f5102ed16576c361224ea52130d14a8ebb637231625c8995691d07d9487f4aac5ea2052f0a93ac75db2d5da84fb))
(branch 93
(branch 65
(block 7 8 10 0xb515a918687f49c43838a861b0f39adc848a514aa4c1482ae2b5a092921b190fdb8d054eff1417eabe3f489a3f414760a3f47e97b091266710e11d51c248a8ffa58c6e71f131212a35e8768a35e9a6823fc7ec24ed58d7e32102a908fa1e821668576ca4232b12e6e6abc361e8f)
(branch 90
(block 7 8 10 0x44c239232f8969b456a2c56a1e522c61ab71fe22c5c9fd4a1fc5791a9c4b5721fc3fd8e961e61fd674b238b6c34a694d88ae61e0e2532cc1265f5cd7c868618d91c10e36ad8b912c86895969cd6723519050674a9fe45511095628459f553055cd347f8535c8ff22ab9b3cb439962172a18284a9732d88c36e69f)
(block 8 7 12 0x29249d4eff14e1672d29e824fd7c13e255732d13f2715f96a4f2b23b49a091c869db230710fe52acd3e1da5698ab49851118ab947c3c2467d2f82b655399f4529ac86c3cfe0953e8ff82a041ae32a52be204a52bc8d4e1329323a53a8c465da26440ae68258d7c09576a4c99a083aceab78e886a54758ed4ac656247103a686107384bf448972ed38c3d1e2cd731520ae7d2382f9cc5385f399f646f525a48e1a425417e8398b33fcb410cea545274c8a89fd2784c340ae7db9bf5621332d3f60a9507f2c22046d9ed060a205738e90943c46c9773116897ea953ea1)))
(branch 94
(block 8 8 13 0x1272369cd949c93641d4c7685ca16361db0f3f8a5cb49cd047fc5c4ac242ba3e832724748bcb69618b01476370525a4b496bcd268f8b92335581bed468f084c8c599734f3fa3e504b57585a9fe063ac20e3ea3166918b9419fe4e3ac4e88354848f169b21a2c47859bad3a528b32661a0a62026f59a742983492c5741a95727f87adc93a063ac0ff34a064e23b2775a74506020a93fd3e3b1b8295353cf324e7e92779becf249c47bf4348ff16309428435fe8593a07191fe4e51d759534764f05418b1272710fd34a3b551fa9510942a3ac51657ebec4254621b093f884d2c7ec0c7ea3a9ec6e9e8fc8c758a0a229d9391d11d91a73018dc151a13b2707f93bfc528ff8290d1fe5727507392227fbcd6aa7)
(branch 98
(branch 90
(block 7 6 8 0x282a91275683fd5b11499050b2ad111b8bcd1aa712908d4ec14b221e9b21e11b05c2a74dab72823fc4aae62226c1651ab945931212424f546d047f893bfc4311aa8ff1ea4b51b4114d5c893d6c93cae5b110d24e87314d8890f47e82b94ac149a9f)
(branch 70
(block 8 7 11 0x45e0a8f1094a86d2544de2a4dc819ebec40cd68b5287f9655a40c4251e9314a7f1023052a3ec7db04be4244091560bed4a43d1e7320640ed621e2b21e670dac10fe8152a2d729f096a2c2027f8ba829d08b5cdc4b24f43991711116464e74111e212a512d84c3d72073684ebac9b03789d87d053e7321e1acfe8b40adc594a0c9ca9927378a59b99e7a4de3a2031523b390de13f010df39339394764f538293911197c0c4268281c9df60ff1b1472726246d190ff119ec0e46a7)
(block 7 8 11 0x5c412b93a1e9f9692743d09a0881a9e523fc7f11e45e2b57115af9feeb137137ad8b3afae6822824e419d1f415ca7ea70f0c0d9df68e89f1661e69f2cce767a088fa7caf93951a9ea727829bc49c94c0d4e2147f1324052da0826bf5159488b20445937718eade1e52c479274054f5321e25b0143e9611f5b9ce4f4112752887d0493ca56e0379ce828badc8aa4ea740c760a79)))
(branch 91
(block 7 7 10 0x59839c3506528ed0a58ec15727f0a593946c1427e0ab537bad0309d3b60a598829cc4f8a376d6c5990691abe979fc39853518730e66d41c7d432708f2cdd62268f0ed4d891a6f164309b89937b1c5516274a5906a51678b1023b44190ea5b88b5106ed16315a4ca4938714190559c34ff0f)
(block 8 9 12 0x283291415c9370508321a56bad263b4fb0f22835f076a46beb141c3cfe414eb2944b60a8690922aad1da7dce6be8d20a7da6c49ac68eab6504fb56f2623aa5282959cc6422a8cce60623a4762f4b1398fa0c9e414589058ed2cffa70ad49965416960a54752645d1d2bd2e9e46c8ed2e3f8951a3c7d88493d455f68d7e8244eafd21a3f50d8c8294eafd7da0c1ce5a4dad562234464585379ebec9ec254afda091b1265cecaadc3c4d94b4114a214a5878a5508fd05cc8c76a546c263a4e40f30d49d2ca989d14a2e6968dc289d0455ca3408ab946e144d895cb5729537d0458c7314a4b5727f91f23e6739d9e4efb12a11a6b7588d12a255667f5c8951724acb45868a28a5113669a8c34f21366d52ad60a9f))))))))
(branch 122
(branch 160
(branch 164
(block 7 8 13 0xa195f8188eafc9ea2b5f046a7cbf5caec64bf40bf5fefb1db385fbb417f25be8bfa9c76f224b5fb289b82fecf4d7fe1e2a7993da4a6a4607f59adc26f432535f5fc0c57cb73f652bb8a971254ca923599559bdfcb8a4a2cb29bfd7c64bfccc93d8e961848a6a54534baed23a476527f8aafe4f63079c951523b6d5b8c2a2b25af892a3ac97e9252c2f3060c56de64aedb188ad9e3abf4bcb1bfe4f4b)
(branch 74
(branch 147
(block 7 7 13 0x27b5f287392fa4f5f661e8613f7dc7d8c586c75328a9185fc953a161a6aed578482369a9f0c69d25e594b4cf53f09798ed3dcc1cb6722fc7f84bcf45fe0ec227abb25258706bfb480aa9f96cf5290fb1877f9fd3e5fc56fa413dec76714e3f9654f8b4d9426f699e95fb2a7e4a5ae3f2b13d9685dcb57e4f63e0bf59dff3d1332d8a92d15f969532e69b8511f58e9a17f2996d861371)
(block 8 7 13 0xb3c542eb3d8a8cada480df45fa3c91dc65b5718ef727a8a915978beaeb1594c0c96a06424b19455995ba6cb62e54c9487363bde3f5122a4552d1758a8bb1ff1596a3eae22ac70bf8a8bf97a3e0647dee40c84847aeca5bee5b172a6405397bc7ea240c519397bc7c98b0a47eea5c44c5fe262ff2edd67a2637196c56be8d03fd7c7da9d462535f8194b1ee3debf674c59648c91a144887f25d023253280c0d7e324295da28c8540876a0522b90c2ad63a6c5289712e8d569620c297234236e24ad422b411e7356907177dac58e29f1724a11aa8bfe2ea117194c8d76fd))
(branch 64
(branch 184
(block 8 7 12 0x1732713e971ee4b44fc264efb12d468f75b9553fe4eb50fa5887d24ecb12d46ae5f64a51d2be5282f9744fadcfb2d50b1c27e4e4b88f1a49f429611bc1faa76392d47c5c05d96d85227d1615994285588a740c164ff295ab240aa9b489610aa5d588b75087f08b25d0610993d553eb75a84b89f93cb4819151730928adc5c881a84fe2c52e8f4691d07f93c540a750c0e3b5122a29c319fe0629c2e63b519399c23a5581a2a8b13e5169a76c250abf0ff9692da282fd171515f5b81b4df395ccb58e25b5f14f1f22a253158eafdd61cc6714e454ce7f1534a4bf8ed44508ff65cb64e294fd47ca993791c75eec5)
(branch 194
(block 7 7 9 0x4b4b330ea2915a9afc1ccfe22f93a292d8a91f9cb144752b4b88ed3c5bc7e72f70a357e3e4251d8b92d5b416f258fc742fc4bacd8b0124af3b3d2c546be516d627361a98f323e79d2c23a9c8735f9fd724956565e1ecf27)
(branch 204
(block 8 6 12 0x11f179b1c748fa3b4b15fa58ebb1c54aa91d2c292d8ef32717da5a3a28709286a6a3b1518efdb1c5c80a468e85faa6a2bae2a0bf5cc74f3080bde3e4b479a3ab9115bec0712c523f5fa58b323abf1e628b2f082bfbe92dbcb2c2c33d0bf8a9ef4d4f87da4de648d1f13ebf8eae64f67179a88bccbec657c97bdc515ee4f6136307ed44c797e4d2e594a8aca23f55c4dac5463a92de64f2b24a27d557d94d26c5e4faa72d592234b50fa991da8e89ed7e2a4951da6a149e89b1628d23a9d1947d90447562106b75a96476971612c325a688f252919e8abc8d152ea76ca6aa8096b2a379287758e8d57f03)
(block 8 8 12 0x4a6c6fb16db1858e5293afafc17d2e23afd09f3e88fa34beb750837ce47691f49d1b0529649ec6fb5c91d172ab8afae5ef391e691a3b4b13e2c72d3f9ee30ef30b54bd8d272765840e035f23a1253facdd60fe9181adc4b6f2aa83995549d8d3e4b63b275f91d1ee8f92d1737d8ed2c8e88ecb573271321d7015f893d8df63cc9f5ac558b6723a7b9799384e7263f6c6fb11b056391d23b4b23b2711d5ac558a4a42ab2981a4f4518a5564e23ac54591dba85e6bf0308ede4ff27b1c557f530eba287fcb491d152e1fa284a5b1b1e7258d553263fec76515f968ffb1de64f2b))))
(branch 54
(branch 184
(branch 80
(block 7 5 9 0x17663bf48ebdcaf88ed8d7645e972d1763de621768d8ea245b88b4c9274f42dd732d0fd8b95f96b1c6390345afd1a31cf72272d649bc27d5a2ec9bafc479fe9f4c84f5275fcdca892796ae47e91796853a3c2f906b78eb1d1a55)
(block 8 7 13 0x20696ae42ed4a2ed329708ea5ab946932bf096d851a1769752853cdc96bfd923107faecc54b88d2657e211963e85aa7d5a3151a25a62e1cc4d8c62894638fd848ed4a2123b2d45a95f969394b43b08f2aa6c2de3e47a9c922ec8f0bb9c88f2aa7c2988f3ed06a72ea3572454ff16a2d5febb09ed8e2a84afd32511fa40c8ab1df64557e4e45c9398fc8c5ac75ee2942965214b64a96eafd17247d1f4d8491716ab91922657f2909b116ad4c9272ed4aff9698423ea727d723dd2908ab1c528a5b0ca6be7fcb52e3dc7fc9c56b1c658734b896b2d1ac57d853adc4250a2ed728d11e995f86297ca518e31447bf4d2454c746a9c316c294acd9291))
(block 8 7 13 0x52c544fdb4c745362a2edfb630c79692307fac301abcb5760ff5dd8e2a27b250f350ae48f879ae501c4b1479d7e962f2c718e61c8ede522cb30660e9a235e62fe3ab993d9cbcaea47d1da58af8bad7ec6eb8a8aa8c947cbf8ede64f5325e11741aec8ebdea231cbb9695123f8315f2be7fb488fc76a3791729b9ff8793cacb3abec392da8929153bfe4e724a55105bd3e52a9ce5ee4548fc748f96e4045fae64624b651ff1579d9c57e4a8fa3b53a58b4dac5955179d7caf91d23b29b4d4ca694d9687fbce961e492aed8310f29b4d9e4e2a25451b4f17524af376d7ca88afd2d5180969297758eafe0785))
(branch 44
(branch 184
(branch 88
(block 7 5 9 0xc72fc2dd2e22d7e7348ab41fa8b3489748865a442e87db2dfa6941a941465f6383b5f8a3478bf2842fa3cba85f57e5ab93f9034b496d4447bf4226352a863a2cbe1b12e2fd1e49d7217c456622fe3a356398cde8d19257d150ff276585dcb5150ce6f5f828c8b63a34c90bb96a2a378318e65f2aafd5a045b2d8efb11e23d7663b25fa7d)
(block 8 7 11 0xc71721f55abf1ee5f93eb515a508bf1427f18e5fa6ca228493ab50e116ad142631425d16a1bd422b442a845a95a6f2885fa84ba575bbb42b45fa4c56856e650a455129f308ad15a6f15a42a7d42c90c52ddee1eeb70e632546c78f82b43eb1576971924588b1f65ac77f856a5c45a847f8d2c9478969fa58e4f150b95096b1d0835cc8d3ea524e116a15f89ba8c50aec4fafd1e176294c1ab59653c8eafe2775022cdead4888b11613d226f509758e16abb22c7f0bf2146f4d8939bd5a910de1fc8f96a848192d22d764248b42c05728d))
(block 8 7 13 0x57e5b61167adabf6922f5122ea9953bfabf9329a57e2a968b716eed22a8da2e1c47462cad2e23b4f47c2a71da7ae672f72daaf96d0c584c062e47ccfa3e1671fcbb14b2a3f6d12579d7ecf4b047f0f4db584965af3af89cd844963a4765369a981fd42c717e798f3a589f11d589fd46cb08724d3ec18bf63c27e4a7b9e463e5abb60c57f3f29b48b325b391f72b17f1d3fae6cf271512a28da78275e7250b59492579bb6be60c76c4c48d1b0124ea5c757f03))
(block 0 2 0 0x0))))))
(branch 88
(branch 168
(block 8 7 13 0x1174a43f6525152b8b9db0d2365361a49e5246c3fd770d1773119e53e1a29e371da5ad40f30d769038b824ebb9ec34b1cc45265e8d9711db4993c76964a45c6fe44c5d93e67126a7b5c6c5a8c72b453923498e8b5d861b27042c365309aaafc8d90945c526fa8bc6e6208dd3c7ec26cb5f040a159a56d56522a52918e8dd244f69a18eada48a7c6c1f54ec754d2e3ac90f7137a6c5e6224f1f9487bcac60cf22fddb270517e92b25dee08bb88bf33d42ad818a7085aaa445557ead93ca61afb0c78e8ff2374d3ecedb881f425ceb575569e31c28ec62b57f277dca61a2a4256c24dcc754d343f4228bf86ab6b22fe9abb1d72b25e56d571772bac93117697d85574ae9b63236a589eaed6626f4d07345ab52e0a35095ac7063a3e6f4b29aa28569d61abb679797fdc42b6f22974f8dc762f2d)
(branch 152
(block 8 7 14 0x7b845d25a7bb65a4dc5566f1b26f2db8964678bb3ac20d9626cb27d5a94b13776c551b5fd2429f7127b1da597196c344963a17f2312f7bd2e061295fc8c193258e9239eda6364bd1717e994962a564992b32522e2aebf8dcf4a7bde5aa909bc6c92cb4b2594236b5b2c24425db15a4896dd54b8693d0adb1c54454b8cb61a0798a8ff0d10d84a5b71a5a8c4a6465254bb1bdd3647c86c545d8fb424c647c53c55e77122a46d2d91d64918cd8d8c93ee2b6504bc8e5a0bb5fc555a22b0d17e23d76954cbb51a11a66c6c7d9323fe7a0a7bacbd9b15071b8891a6525accb5535f1098a831ebf637d84fc6e4618ea910d46e7abb163bec565a115afda430b65afd8e924b51508bdcc67dc71a4570b631835fd5e6f431619493d9689515794c24a59595c63655e534f918b1c8c91a2b59081b3cc7b1ca5f6fd)
(branch 148
(branch 184
(block 8 8 12 0x33c7f07f5d88328d9f2703f9959eb7099419929b0a141833c9d9e46d92a710d106174e32d5d92d8eafc7b893a37555f87e9743f4ba7ba5c2047dbeaa59219a2dd76142cd4bcb440d168d84b9770d03297d769596afd3225c41a9c8aa4e2fe37551433de4f371927f841942b76791d03f38aed7f2d5adac6795f0bb29ed3238dd3c8692d325fa215725941d6ab2d056576bf96a549696a59543176fd64c34e30925a2bf092b24369315b184b6b617f2daada4155fe56d095fd8e4efb)
(block 8 7 12 0x4b486bdc929f70310d7b87f192bf81d7c5a89d5f85ad551b0e85ac542864b4516b2d408424eb5586adc648c93892d5088abed2d12d5da852a4f42b5935910964d5cb1cb61afd28a4de9217e519075faa8b2d5c4b44bd3231ce36386d56d64f49ed949187517e8525a2457e99aac361225a18e9697f6386d542757f497dc9c46d9249d2b4e87524a65668bf324fb25a7e8fd428b366914335e65d89564df4928fd4b5f6a520822d7e7312741992b54b4648974abf46597e9d38aa419ac95492308f64c95fa50c2fc71b1d5413abfb1bee4e29f23246669037eb263649cabc4d6329e53d7616b93b2eaa12f270bf93beec633caac9caabed4fc2c365b61))
(branch 164
(block 8 7 14 0xaf8eda2c8c53caf95fa7d96471b079918bf2ecb8ab5da0e37d2aab0d941f57e5d84eafd5aedc6c9ca5864d4c64d8491d16062d4c907f5fade3646cb4d94c69635f8c6d95934b18358ec2b4bee4f2526e3b44354db1c8e4e58c93c969653c5a92354c6d6d24a5a853ad525678aac6c7d11ba6ad4126552755aed4957f27b4c742ee1ab89275c44cd557e13a66c9492963a6c9df646c57efa57ddb4524e2fc25c995faedda19ebb1761f59e2ec5da374299536cb0d91c2476849d6b8716a92d7d924742d6d65362e3917e9388bafe36539b884c9c3fd0993d8df649419f559b9635ed7eb71639591b92d7c598495e765af8b33cece496363b6124dd0d24ac90d60b5aa9ace65996e3fcb32130d41afc548735fbeec727c88649454dec72b0cf9b88dd2d7f1d26e3ecaa8d95f2fcfb84c9ee315)
(block 7 8 10 0x10db2a5b4521a48d2779d345368a5364b6925a4b61a4ac50e1abb19b2524a4a95b86cb5435925a4f495c9eca3b53d176fdac82ca8dba90b3d2cb4517648c95cb71258c5564745af95b4f4aa9764dcb5fb5986e44938bb2aabf1fa2874dbc88523ea1a357323a28fd0d2715142fe9ab90ad9369a25ce20adc9d3f4d5ca0457c58eb6fdacc365b71)))))
(branch 142
(branch 168
(block 8 7 15 0x6b56b1c81856c0c40bf58e8da9c8dad429c86a469250ee22e357126a7053aa6e36b8d88515b0d13e13e7108324e4e27d9246ab4de24c8342dac11b5731d5aed81afc2e7498d92f0a316b37a0e0662cb9d26374f53831c4991ea7b5c6e2e524a92da2aaad93bb4a4a37175f8b890da49532a54f2729e678b943526f7029ee67fa7c6d6b4b18e2974f22698b1ca5a0431d4631cbf5caa62e19eb5172568815aafc252a1678add343895b8bab57e5db8cb45fcb386847d1ea92374917e62c36f246c14a9f2fd02294bfc3d4c204792ef0e3dc93afed70d5a89cb146399616644d97738dd269e534296a7a78bb286a95f8626974f2febf3fc6e2f05)
(block 8 7 13 0x93d94968a793d54baa5a814345a5fa5a64a2b6a75d50286ce41db15458b58d8f72fc3b57f159b88133c33eaaed9691b53cbc8b4c6c8d91b8ad2e2ebf0556964a56abf8aa06922851b2ec46ccf5acb416b498dc8e737124618b1b326aa968a787dc4d2ca588de36462aeb194f8de35434d14fa58a12fe37554b6e24dc14eb75fc6c45d4f5488dc5d4f7ed2e924954f24a40d0a4569a96ae453d8a45467d2ef614247b24a7b15fb3714910b552a7254f955314bf847aa64a166a952e2f6d5f8c52ecaabf448dfa2a58aa11235b98b0518d7e8a762b269f1bb4c049691b2e32da6846c345085dad4d2272c512965ad54a18f754689c8b52892447c9414b53b1eea8d23624a7d29d1e494a763a7d92a909bb3c31cd34f96925918bb2aa5da348da952925aa98549c6aa4dd0da59a56ab7bd9574b4abcde864b42e31ba7c8dfb31))
(branch 151
(block 8 7 12 0x9ed448baa23cc79e65432d27281879d848fcc696fb131263519b88aa5c5452317969032732722e496a74b7d91f25aaad849c91fa5cc49691511f59baca584dd2ef7035fc05334d0a8a1b0349ed654d555466e49cbdac761139ac927aa85b8b74b9275fa46c30d96843573392a218b619cc0c4e61b277dca43ce5a40d272fe5225b6320684a5af30fb8fce6c22a6aacdd39079df6bf4b988aac4c9ba122f36196c5ea2ed2aa3de7224eacca44ba4f3d848f716394c9c86ce45ec3def74f94cb4b19271795ee4e9196893c969709b08acc54b1a1233c42453a06a67f92d2d2d808f71ee5ee9a2131f21a84c56fb4b084b2353af92513dbe95594c555250c454b2c27235f86d8e6254c7594b146f7a9c7c4dcd62132981c4c58e964c4b1cb66e2272d63c5ea2c9)
(branch 169
(branch 130
(block 7 8 10 0x325531b2ab2711e49eb62b2cd94ce48d8cd49e521ef0d494a18ed50c868c776a4ebf1b086de6bf279cd8419b5f8d831ac59cc6e9e2731b92c047b9294063e58d39938c91433920257e72a71660489bd4f5f9cbb63751)
(block 8 7 11 0x22ab53ec5a8b593849afe369923e4558e28d15272b593810cdea30a798ad498a724e6bf4f8db2498884c9d1f11567ab43aebe455275b8a8a2b2767cdd6a22b312a2067b1c5662ad5f88fbdc2735f92c0df6ed10315b157694f24ecf0f715b2767ad424606bf9b85cbdc2aa755f9433f59f037d9031d620d6eed53c7b8a32b64ecf041a9cb6d455a5464e24eedaaafc2db512a5397b81beaac716a1fd72cf0ad86afe06fb3489395249d5aed11b9e927868556374f236989571fb1bb0c9467c26bec9093a4d4e30b3192a9e3f5151db27678ed24a2b5db031db275fcdc7e853ce51f7b819d263f9facf22a2b6a2bf81bec8b29))
(branch 178
(branch 70
(block 7 6 11 0x4dc9bd0c7dac68482fe6f6376d7caf8b72a2ad20abb868eb1f6ed8acac0c6a7648989394c6beb5768bcce50d82c6c9590927284bb6e22731b17309b0909048d15db0da8c9cba975b08911422e2285322eec35f76c268a17e49d770d050cfd3fda637019e8bb236a1d7cfd237019c857c5fd5e1b094e484884c36fea78cd0cd2ed4eedafc6e6323)
(branch 79
(block 7 8 12 0x7910116ea17e8b5334f221280a857673139629094e6aa404b0c24f2811f6272971fa7915aa1918b522a3fe4efb24e49d395c84070ebb8dc8e9aa524e2fe3649c98a4e12a849c4496125aa1c5a92584a66362af1b3ec62c261a73212434f22727f11bb0a56b37ea0646c924e49e460b566ce4a7c36360cd9cd84204a19cc064b05)
(block 8 8 14 0x48c28e4e81bec7dafc9197eb7067d5d51959611420facd5adc64622b631fb397d8b524ea10cd2d4bfab85fc36a3611f739aaa0412ea724ecf0cf95ad66e2c22637fb1a4f297d95752c5a9029b9390f75ba86b21fb571427ece484c9e52cf91a941774326eb7a78f7287232462254a49d1540ad4a8903a1bed9e2748aab498aa249526bb5fbb4989317d8cb2ec7ed3c254e222b2b4092b1392cb344e93940d84254e33191ad44c82653a91aa951568991259bab42653a1c56a2636b56d5606212995dafc4e486d44e2137b1d0d51988b51fb391ef2b40bee522d53921b510adaa8715a82fe6f63544da176b519e5fa6d2a22a67ab61b317692512792cdc4c55ac72621fc98a9c7e93917731b8a1e362073186c8c9e8fd9c94346e62ff6497530a48ddb3913995c0414e9194d460a69)))
(branch 79
(block 8 8 13 0x92cb4fb1ee9b9394b572424a7286372309763822b6340c9df69b88acb425a8193bedfe55c42539bd92d93ae48193da7c6e463ec40a0c4058aa34cd34556be4945e64f0d24a4f63749b092d24af72bf1b80c142865a7d92d2129694361273019184bb1c31e4efb4dc49df62031596bfcab884aec2ae8d80d3e362132d10993d845ba849c91b22e5b015cc8c8a85ad8e7225b1b808628b33152251509508285771b809cc969094b6aa2c7613c93d18b017ea064699a68a8c9c5fc6c8d893bece629cfb0fe2b5f727419440fb93d8e2a25b719c88dcb6029912527a55e031b18a50c34e62130d12db0a131b40c8d9217286d6d6129e53c8f16e5a9c61b5111ba78a7cb51b92c060b89)
(block 8 8 13 0x1095ba849ec04202cf8aa3e1f7394b5157f92d2731f12d212a108b96c0572cf9184b51ebb0ad15a62c8c84d84e69111b91886aee12a11179b8ab8bb5fc8e364552d7fc05334d08689547cf6120ff5a8bb1fe978bcb6a216b0925a848b5258b567853d3446e2b498bdc484832e2ea90cb4b99eb596d45021c496d84969231324554ebf8d8bf02ed25398aa9d8f714888da1b0917e11e13cc79b847aee2717a8cb45d90d5390d7dce54246c9b9178dd347fa3648d7f3d1fe2fc3fce6bb1ff4f4ca132d80b2453eb6b093d0b59c9392ed430d0bf9b8106a1b0cb57717a880bbb4c8e2f1b29f392c2a7cb60305))))))))
(branch 118
(branch 151
(branch 95
(branch 117
(block 7 7 11 0x8a9275b63a0b74ed552b43cfe1630f2ab27add4c479534596723d7656c2571533a3c8e91da48c3d56567f31d0c11da491ebba18586ab9712e47aecd70302599d7645494aed2e59d2b2a6a5a1f971424a94558aecfeb3)
(block 8 7 11 0x4a537067aaa3a57d77451555695594a3b5122a506da8ca5a25440954b123a948a9c66ca85a8c3c525194b63a46486a1486d961e263151455894550974a289563d94a58858cc35764354945424e655088cacd2abb21b0f13d87cace70912d292a9d2c60a4a28b538982172a38db697038e91513a524536d21a2c70d59c249695556e525251925751a9c4e1e9b05399e06086d8e7a9393a5622b4b13162edb0325a40d4e1e48a9cc92a928a9fd27278e810db198d1a7f296434ad9cec62356381a2c4b467b1a068f0e650496aa2570e2b13f87f23d8e935d849c64a68bb8ca3c4f656546da1772b46486db6eab52dabc95986c561eb9))
(branch 125
(block 6 6 9 0x1177ea5c88853ae6a217a52ab6aa08d5cb3e730321a498a89cc6094214d72932967982e6527fa9a6d9f0f1538894f08d5cd7e1a0b9a9a4e1e1ce56f70ad32d2e172f340c48c354f27)
(branch 90
(block 7 6 11 0x199fca5aec14c7312b513fc3c2047f5da9c5d8e60733fa059a52d36970464a5499d4f34b82927f4b8a752a4e4e14b4da4deecb1962ddd6ad2969594622c5287f46aed4e054c3d667f0e22994e8b23214e4f1765fa59190ff4b23859d4e1e152f79ba4d9eb9)
(block 8 6 12 0x63a2c3dd8e67a6c1ccb747aec8694a24cb71368ca3cacc362ab90c752893a9c244dec758893b2cbb04ad459e4542952aa31c8a55db1d5a4b4b1863d8d2b7519e29c632054a2ed1f652825a5635055a54c869c45dd8e73155c83059e0e58e9b039bdd8e5da3c27486a56ea2736d273791830d8aae61e8d0b19cd6e252bb10d84848af5267585eca4388fb0d5dc645ea1a2247d21a1fcfac14990d5dc3d6614a318f74d966bd10d1cb1c5550d2f91ebb24e09ba5a2c49eb649e7b635e88b0939aca33e8e58e0bd28cfac7435771956a5c14a2de1a9710d87a3d764dc49c3d9e25a9726e436124765b4b0fe102bb4bbac24d825d96e474526f7294359f0f598a311ebb14b5d93c4a8a792c9c4a88f5da3b2d1032789322ca77bcdca693d52447a56eb0f5c90d2931d3cd2d2a296bdc5392e96c9d96a1))))
(branch 142
(branch 95
(branch 137
(block 5 6 7 0x2e45ccb49b9374d9724dd51a48930feb7a9c3c5c68655c4a6ae9baa8a0ab49b16542d461f03)
(branch 150
(block 4 6 5 0x129b8b04a8cc42d70719)
(branch 46
(block 7 7 11 0x1455242849d42c3486c6410b0d58885509f450d76127198790f0f2525314ed2d5150e06256274cb450831828d0c1a4a4d9e2b4deb50a124cf24445bd053b2593ae44955216b0f8c90d4945ac6425e4e436a229e3245d38b50e29d11e4eaa4ae13747d0c4291f1910d466ea21b75319bc399435395b9b884c654986820d3b27a28fd6240c5746937152283254e9fc4588f318e75b29d6eeb)
(block 8 9 11 0x127544526130d2da21f0d5b6a20bb46ae44448b0d9e840d82b9b2ad458e922b652183315cc545055206da0ae64f2524e40d274689d08d98c5484c9c5264f51a5894cf4455834908da4a236d0b59e8ada4d461e23442ac45a99e5549ca8c26320c68d1122c55a8f0fe1788f21eb921f2938886c3c50bad66c129630525aa90d8785aa4b035c8a2a4eb728ab11512b8735bd2c5694986c3dd69d22a455821953a1c45cc4481a4ec15a887cf51942c241f95))))
(branch 89
(block 7 7 11 0x5bc7ccf19ebb3ac5d9631b89337848c642e4ff516781f522cf0b9529fd6f0f13a102852ee120de7f8d8eb8f88f8429fe1ec15b8216e32314942c3c9691b09e54d54eaa31061d4933faed9ea11768d8eb8f81ccfe9d15566a8c548fe9326242a959eb510d4b47eaec5461b4ba783790aa10854d8fa26cde4341d4767d5b822b493ebf526c12ae86aee1e97)
(branch 101
(block 7 7 11 0x25af714e91c6c9485aa06362d5ee25af75b8a324c14ecdaaa358e4b415afd63d5c3ad2c9ba52f74b9bca891b18efd91898bf65a7f29649e3291c7c28e4e2aa86c6c98bf451c9c1729193c651a4dc464a22a2f746ee34b1262dcfe24547275088ca1aa307f94ae48c8a118337b8860a7327a4a956acf)
(block 8 7 12 0x4348f21a2de36478a543486adc86a3e1ebb23637a3e2a34f49e32155418aaa0d1aa9046a0d6542c3406a7d5ba6ca4a961ec720620c8d9c5760e64996446442d451aa9488538e6499640b36318f373c831e6e08b6318f3728a35834952891bdc86c3c111399f61eb70e6222754190d2333746b1d36cf14a272a59685394acf9389c963baa943fa3e29cde1834506715d82a567c8d1a16ea50b8cc4a2d245b87f5ddcd4ac10f79ba4e8cc95421521bd1a8ca3ea70534587141838a2d4e17198a1ac127aa9127a5d9c4de4f1949b3d6a29250716c113a4e63f7511fa4c542843061a9367ad61eb9))))
(branch 88
(branch 95
(branch 117
(block 7 7 11 0x9ba551914b8fa4f0d0539acafa0e4e153aac9e22041a9d17310e641c9e2a1cc22e1a21a9bd8d1e2630d2a69ba3ee3158cab44a88cc362a2c31908aa3e33679689757e4ebb232435768f97313796a3e832b95b24e7f5bc3cb391f47893a2b5b3988523e47cc647ce68f2a6434a89cd2a7f599371558ad142c3553f9370e69d46c35072b)
(block 8 7 14 0x12503face5b4511e33977032330f08c8fe8f0e26d4aa8a194951662152abb13a2aac14687f4aa0e1a2862ee3315232107191aa5445439c9eaa093d942bdfd0a83232214ae958794b464418854a95d770d2562045fe470d5dd14fb092129591911fbdc261e9b0738a81c4fe930de4b4fe83028a750614526739388b24a0de8363c9c4584f22d27035691924e11623ce7418c8fc49e920e649a2e33158782be144e7153ea4c2362a22a92c646a8f0338d50605d3e9cc8b4988a94419e2b1947ab576b9))
(branch 135
(block 7 7 10 0x834891b47841c356e2470d22a8c8a89f55986a0c11b498a847d2632a563ab4508838c88d1762ec5d97d1f196393d11f4d14d63c654a464524e29389321abb15b37abe8f8cb1ca4a1ab78aae41cebe47d190678c89347ea63061b5f4185c99c46433d7e731f3795f1830d05919522932ed2e182a89fd6eb3)
(branch 143
(block 6 6 12 0x9b2854b18e31c516bea77bc8c5546f56955038d7e92aaa9e4e45453c6c20c8490946f0e6f5191b28d6e20d8f55a58eb04355aa346c6e7319054a935f928c7272f7a585f64a15ac163a8e4efb)
(branch 167
(block 7 5 10 0x1371762e62f2d24af716e24d4f1b0a3232c7658a70cd65b1d06054c659b559c8fd4652544c9cae55a6f12d63a3624a848c796d2d0611796bec929251731796a0e721f6c7798b95d9fc2e65a09541ae44e55a2aa8d5dc6e3240df68f)
(block 8 8 13 0x4d893598eb0b993d6c96bdd6e12541946cd1464650635ab44188d7b88349ae58e155b1a366508d9cae46696a43466c6d461f7257bb2c408eb9582e4cea34184ba6c7dae55abd08321242484c368a6346851c549706d5ca0e3224acd12786a2a917db1d4e16e2ed723dd96a1079a861286ad40f3a589193e141d9114348a509f54e176a15c84e89596a5d67231e64950d9390d21a2957243523397b838ae4434c610d48d8c8a1168338a9d8efb3f844d762ed732d0c7539761d753b486f8d8bb1791b58e6e04ace58e932728aa9c23502234834a846a04e2bb5c8585766712d5da5d671924a1733981bed1f5f)))))
(branch 160
(branch 43
(block 8 7 12 0x2075112f574888dc648ca4ab99c94b0de11ea5b8c6d5a52c84b1c92c0c5a9255cbdde64a44391f1b09747acc9692381ae5774f1729ca367d846d6b39a196b0ad2e5476716751bee4e139a5a8c54d6b9394b54e36cb052a8d5a2eab3d548a29683a6b1e331f04db1c94a56bb56887454c592dba8a9c7e2ab71f65b519ba94a5262ac75cc3c8882b53aa9929258192b155b1ca61e58c2d5722e2b9456aebb23e94a5a172bb26ead8abac22b5710f295dc0e8627b2b25a16da9c3e57112ab29a88758b95dd8c21577092c6a98a9ab50918c3e32bf)
(branch 70
(branch 67
(block 7 7 11 0x11e5caec849099395798afc106eb05699d06bb5f82a6aaa14e90318247aed736717e4c42fec7199b8c108aab5d6878a95dafd1e2ec28d5a1cd6ecb8d860d8423f1bba891b2c6573710c18488fd2ec24542fe4e87d8e6f49)
(branch 91
(block 7 6 10 0xc724e968a13eb2c4662ab913620d4a43c54a0d7e18ea518e8d914b891522b63a4cdd5a4652d5141b6ce4de93155c88f136c72363f94b8fb2c47c5263f0f8aae4358a623e73568b908a7341afc1e16b092c69bc544e8ad638c4428b9888a52eb0914afda483f8a517d8d37b8964214a55092d0cb155c9b496511425f81bd06a95c89b89daaa840fe7354ae6562e5614de9305)
(branch 55
(block 6 6 9 0xb90ad51b04232ad4888ad7d72c718249e5656afc2b58e284ad609272b57e255725d12b758a148854a049cb2c8fb05723ac9115248982b92ec14568f7658ad424939378c91949cf247ae58ef3)
(branch 49
(block 6 6 8 0x274a70cb5192e2b51ec114ebb19659d37569151378ac6479a93055cb1c5496349e56284c15d89bbac5162258d378aae55abf)
(block 8 7 12 0xbf22b1b0838aae432d42142735c91b424a510341ae45f630bf509455ca744792b0b2ad5fcdc285825f90f4e57258d392c7279588ad8d4ba4c142e57624ea716a97659091762ed1eb963bcca494e1fc152bb39a3d72524bb2fc5d94541ae45f8cb8d887907155cde45e31d1b056d5656a4d8c8ca8a464ad639452fca75cc448a18e8f28a262ad8aafe6e2e45dafc5f8bf5c860a94478a95f94eb9bc8bc63a8a4889b176bf29d7245127aaa5737828ccaa90f95895d8c95cdc665554921f2b2292d46453a6e60ae44e8aac9ea626eb99583c5c88fb19634ae6e3325a8c8c15c91622123133ac608bb31d1eb92e95511f6724f2b1275c945b1847ae53a23e6e5d21e32cfe457989718f0f13d5082ca74276f2c75c9fc6397630b15152968a91522c8bd76475ca3c39aa628a7d176818b55164eb92e90389afca293)))))
(branch 34
(branch 175
(block 8 6 13 0x2525e529aa8fb92ab487ae49eaaa126ad92afc5564e5d414391bad5653991552f3119390f0a1226adbad56523ce4b851393f94b8f91f0bb50c968a40cf7948465063dc939ee6f79add721e74b172206bf92d142fd3981ca47612ef327292c0c496aa47de727c582fe0755119568811167ba0c6f5cce44247b92649cf2b937bcd8f672625d67a4f4fe49421d8c52c9c46d6646c8cc9d9691aa8a1107270a94b9195e92512746d53195b9bc2e64a9391975afd5a18ea51d60fb92ca5726f9c889a4c47cad22ab95eadcaa972c787d4c25b256382fea711758888c794ab49496f3d87892b1d37014abce364b7f9bd8c2964b5393caca99252a727b48aae0487a2b7f17993c948acdcc6810d7715c0ca6c63ccbc98587d4e9749)
(block 8 7 12 0x25c53c7c5558f0f12e2ecc78788317658e1f195fa4c4b865a9e3e176b331e1e43c832a44250fb1c657e811034e4ad7e91b172c78c8c787842a0c93ab57e2e47eb2c53853c64a95cb1c3ad2795afd022e4a715abf0954dbf4a590926c526c631eceb92885195ac748c657a6f1558891ba18fb7ea1e425290ad94d0c496c6424b1c94bb275f919091aee4e24eadb1aaabfb391924b27119a5d84172bb49c12693afeff0fb1ca48a9270bfbfc3ec737a4a1c928f323349a589c9be360a78ddcd4b8f88caf42c7558895b52632ad27a47e322931f8aa0ab9878971cca884b9cc4ba0e4f2b26e47d730f17224f252e90389ab57eb7))
(branch 52
(branch 149
(block 7 6 10 0x9723c4b91e172a95fa04213275f89b31e1e2d4951275fc94a88a793ae50243cfd0a741c9d7a6f07f499295d92d17abf20ab9172a97592905d51f2959ab419854c14de63ae61e18e9d4dc31b7f9bd8c2fe4b5393d7c1d6ad5a892acca89cc25d062b43fa74e7275f93709d39976ad2e61eb7)
(branch 169
(branch 91
(block 6 6 8 0x28a93d54a891fbaaab0f21e22b0f5c9b49e8bf5caa4516aa5448fdd55587848d545f9155cc3c14ab987e14da15a5cafd523f24e598b99c9222373d56859c648fab48aae61ebd)
(block 8 8 13 0x29c63c3c63a3c2fd2712a91aaa7231c8fafe1e8121e608b348887a6c6d2a4a21b459a5413d36369449632c4dce6c71f91912a49e0a25523551665c8b93fce41727f59c3c4a85aae672166b9878938c148d54598b93fce45cc3e0a4b23249c4aa46aa20c5c9fe720b93face1e3f408bf1fc20d4e2f115b1cdc43d1b2a936454b93facc1fd662ce1e054a3d4e6717e6b106599fec65d0ad4e48f8d6478c9fa40c8fc3d3621eb93f825ca34096d2ac64fd1727f2e92d7a31c4d88363a3c43d662a50f5c9fc49d5abf49d7c172950bf4aab4c2608b52a495168ad1b4a9288b9172ad1670f12a548b43ac4aae6722ce1f052e895173391730f172255222ce1e2d1d6488b3272955cc148c92718291aa8eb0a759ae6722ce1e3f408b91670f0a35cab42aa457a6f))
(block 8 8 13 0x3eeaafd0244b355949730f252494496f25d93afc949290c8dd65355569155cd7caf892d3c5c9255fd7d0e17e9529e45444eeb29afab6aa57de649d1505d93d5ca1ebf2987e143dc7bb1df62a35524b39a787dca431d775527ab987892d542eb291615490311aa95587d5c43e52152ad92d8d7f8f17e05ba0e720c782bcc415073954ae449945478b92958ead0b924e465d6ad5fd8c5e07f23cdeb924423cb75cbcc4797e18ca95bab53a17eeb03fd7cf3a5e2c57d76109b0c64a289c99d735f75a3d6624eb52dc2a576bf17eb90ad5a875ab57e3b0f3a589cd7cbf81851b2c5fae64f8b2c62ee0a15aeb232bb5fa3d0f67)))
(branch 55
(block 7 7 10 0x4e44b8fd658b963d7c63c3c9395abf14218e49d7eb94a8bf172b35a85cb1cbf0675f8b94a8bc508bf5492530573371524b8974d87f5c8c175acc7e4e51f172c70eb49e56bfa6a04304fa152615c823ec6a322a45632ad4886392b49d726111518e955ca443ad664ad7e4e44e6328f5ca069abd)
(branch 175
(branch 64
(block 6 7 10 0x2842847d943813f91eb924e4a576bf2068d895afea617e53c9ca5aa57229c2ed1e2128f53ae430612bfb18bc2fe0693853a3d22546573705aaecfe1f43ed4c489fd2e0bb87a0c974784bbad7eb3)
(block 8 8 12 0xa725cbf08f24ea715abf5c8bf29c8f0fe5f88f53ae6c62f14e2aead14f635fcdc29cca26d1e23d72b31722445d9722fb18c79b88f5990f1426d08f1fd72950da58d2b2b2c749829032e4478fe29cb917d8c2451f3706747acd7a11e44d4eb90a73f8a747847a9c5f632373711eb30bb5088f176a7178c79b88f598fcc628426cfe47ae48188f1465d9fd722ec29d7a8f02aa0cfe96ae6c62f0a747cdc20d1eb328a941654223ca717863a3e6e23d662ec488913f82c9ccfab90f22e6722fd1217e548bf3fae51bbc8bc31d1e5fcdc4b97e2e4329fc5c99d1eb32885dafc488bf2a454c157217653ae430612bfb18bc2a55a49e573708d9fcfa1fdd623c7f5caccba93))
(block 6 8 7 0x4baec63c3c87afc4b91e31e1e42456c3c2161e9b5f9444b8a78f83eec6c7878c747a9423d7629c7db1e3e2ecc78785cc3c5caa44250fb1c657e81)))))))
(branch 169
(branch 43
(block 8 7 14 0x15b5593a631513615259e4e83aac7ca78f767cdc0c71229337c6e9e0a5a96e31b18e938a7106c7a5d563e1471b115638a310624547519381cca337a4459a963771056891c39be36212839385198739ab449d4663a0e975517222d1b5b9270a752c6d6a49d4341ce59f190b0a6d1fa58cf4451f7b94f14ecf81bec12b5cb1c9b87356bae2a24a22b6d98a6e06bf083106c718e398734db3d5a129a8ab452b045288fa6d11136c18ab1c8c894b0460a867a2b446c444db062ab75c88524c9b3ac8ca5240c73ba9514448fc644089b49ca56a292c18aae57f0f)
(branch 34
(branch 103
(branch 148
(block 8 6 11 0x19a7f1f65f99c2387333a0c4e942215370f16649d0f398a719ab314eb9338a12e5522e57e6f084c3d362d33110f4db044e51992d857243c5cbeca148a4c5c96998982172951068b244662e48ccc4c1232913787bcac4e9430f409034244662aa2a4443e323888154ae5265d155879257d845ae56a106671064da9f1e3ec551637dd9c54dd420cce26d4f8f2893926f2b23293d545270aaa955b48bf232a8aceeb0f166294d617e73458244e6304df0f4d893b2c5a9c5078f2a2b0925a285461b0fba9192d327aae850255d510fdbfd8c8c927aad9c49460d570f692ce43cfd466fe46555c3dd4baa8a3edfa43d5593893d542ab87b4c3e33ad15581a362a227b49c0c3ec63ed19b388cc9460d54a2e0449eaa5561f85b485c9eefb1497ec3d19bae3d263f)
(branch 64
(block 8 7 12 0x1367f0fb9c99c2391914eb924ebf33a0c2e53625751455195f821b51959fd670f084a330f4d8278cf2b5c92210d4661e9b10f89ae491d088ad25512a29cdd49c9f745212488959e573652e909232b9a6a4c2cce629c4959ab314eb93392b5f8b31667324a8c8a75c99c8a8b98caa45caff4249c8492381079868914e633512aa95d869a6f1270cb8ca46aa2a3371eefb958928b941bec8a8a58cad6722324251950e04848599c479868a5246335109b5cb061e3f)
(branch 52
(block 7 5 10 0x24b3116b391834511b43e2640c795c8b584a4c2d4a94584e9fd661527f4d8466ab0f0fd98a32fb152b5528fc93886d448cd561e2b56a49d0f5fadc9c91b98931246324243e972793f443e3681c4d261f44c5191d91992e147d8418ca547e31c48c9c56c3ca1ad492a4e4661ebf5bd9440c7da566226d820feb31528b0a93fa6cea15ab524a93afca8c3d6f7d)
(block 8 8 12 0x21e9b2a2b92190343e261fc81a1f130a8c3ec77b529492373124b57153153a8b50c7286aa8321a4f66213d42ad0b960c3d6e13619d734921aa2d448aaab31155c283fc6e2645545bda944d9155157249e1a1727119a489fc87a6f0a45519549bc2f2a5aa887a6cb921887c6c5cc0e264c52293086aab0f598b92a51647c8ac64c74d9552a419ece49d15b1d254a4941fc7352d5443d361f5724323643e071326291498fc18e87a6ce62fcfe0e6471427f418b5107192c70f2929889b8a9371070f95922751f92722a246ab0f19ab52fc899365c922a137adf4251))))
(branch 55
(block 8 6 13 0xcb4b90f639274557e15a9721ec724e8aafc42584c1544b090da88860b590b34b88cc6c3dd4e16b094bd7d96256879194c652b9638a8937030ad39c9d7e9304656acb0cd8790f95acd2e538a714628d4eb963875a4f2b5fa0495882ae67223256b1d2218efd12e8d893236a763c666226c1fd36b360af4465251962d49a466ab0d22a54632a908b388f75685cb061f7d119448fa1827d2322756a929670a43c53afe1b6512221e7d15abf8691511648c65522d23248982123152d4bf98af4d22062ab2593afc84a1a23eb98ac3eb249456ad42ab3128449d0649d1b56df6be8fc64106a7818eb93afc555224d89b5c91b2ab1f59c3ca2b7)
(branch 91
(block 8 7 12 0xad0b38789b5f9cc5f8a8ace1e7f0bf2b48797e8321a5f9fcd2bd1198f893a0c4eab57e47c970868fa0c2ab0d599fe1e2331f09b5cc3c298ad3987341afd1a5113d143498795524a43e232b136495426d093a965562abf43eb34923e257110fea15fc34ea2d4419670f1159889b1729d88afd7a4b063c663e11641ae4b3878ba47caaa272b11f4d9831513987a448f84dcc62b7d163959191730f48d341d66b47d7e43460c561f590aac3d36464ad4b893c7c8fafe1a233811d75554c44ea15ab50835c90d47d670f11649cd649e3e22c8353afcd23f)
(block 8 7 11 0x31e327dc7c1cd8f0f0c7296a78f9490ff63879448d8c71f72b8f8c78781cdd620e4f2b43d7e810c7879031132a88b1cce2b92064ac42c661e9b5fa4c20d4e08f927194db1e1e26f2b23f0f20621f195c8732a3034da4d7f8f296555055185199c939ee83538c12caaa972c78783991a26d26b508182895c1430526334bd1829394c3d2eb314e29d8efb3f881a6c09eb9498939391975ab41cdd6292b993cad7f5f))))
(branch 70
(branch 103
(block 7 6 11 0x10f0a587c2443d36145939e48d8fe8f5cc348683eafe9221b390adb88569f4b9389279bd25821c537172bf296b1bee631516e5f9152955a0c7a58b98d95193dc466841c7e962b64f55142a8c3c4899a46d733938849ea2c743e6f19)
(branch 91
(block 8 7 11 0x4dc63ab42988b41afc9b8a5c7e3211f39ab43fa0d7e15a47d7e730fe83879370b252e3f1909b8ac3c4362227511a28539370d5a8a747c87a6e2abf259444888cd7d0f32e2fb195b9b87d142ad0b1cc62abf4c96d0bf98c545f95286e84868b98c9d62e552465155fdc42e61e09998c557f59108ad43c8aafc16398c557e5461f59131afa1e4545e42515434e256e6f711c826e2ab911b8cb2ca2a322567f24f1f86931172c18aafc9675)
(branch 55
(block 7 5 12 0x3f5f62e61e40d27263155fd6422a8fbec5cc3c81a4e4c62abfac89122a10c91afa1e2e50f2fc5f6321a2a4ad8acdc2d4bf4d9225c9c6e221093af30d6091b0a7a9c5cd7e3739b091b49ea3051825691b435156589b3ad7e99)
(block 8 6 11 0x47ae4c108328cfecb15a12b7d9fc2750639a3d72056a551e7328cce28c53a3d373eb1c81903296eb398b940d2741afc29d1e29c4794eb93f92740d7e14eb91035cafc5e26c41a9c56c3c29d728f1492c7318aa4ebf38853b1c0734bbacd658d2753afe6e3310f9393d95887979aac9c556732b19887aab271559ccac759221e454a3d725d4088d847c358339127868bf8cd442ab39959452f35593c44d2172cb31c43572bf11e3f8bf36a1217e71304364e551304aaa2b3121a8c898c56ae84e84426908f639962d4ad5f8c7172cb1364ad72bf0d8c7172cb1455cafc43113a85c8b509cc153ab9659fc11c549758e8f0b963a0693afca293))))
(branch 135
(block 7 7 10 0x23d06bd0838cb1c8d9054365216f1f0cecf8cacc24e75c36722b416eb3869c44f5022735f5b61ab994b045b67a5548f91f5fcf5021828312697172c7af856d54419726d22a3aeaaa95bc444acba833e57755a8bf82ca61a2232b9e8bf17e93137b68b348b3e3351)
(block 8 7 14 0x263152fc40e53512a2fb237192622da456cb315e919236a747841a9d7e5447dcc59e4a53133c93afeae24b7d0b994ad48dc667a08acc6524f60a18ea70ad498b716ead539be335f33d23630cf818a52dc4464eb56591349d7e33c47e3309598a512eb31154bc1447e9681bed221d70d3043ad7f1117e4b92a2368f5ecc49491fa5a373d56d5422b31af89390d081598c741d554e32d275f12e8f081aa8b9388c749d06cf8c87b849d84df4f0a5498929268f2362f5d6a7598494df575cd7e0a2c6afc54aa8f786ca42e59f257dce493894927a8ad66e23ef77d893afc93c7c4797f8f1ee7ea726f24e456522aa2e6f327166eb9cd7e0b2b)))))
(branch 52
(block 8 8 11 0x3ac306aa98af45aae448e6292afc84e648aa4a1f6456aaa8dfca8d3e638523217292ce582273230f7af9f7250bfcc8eb9c8b9a5c66c246481d5475ab218f5596deca1d5e636728a1455c8ad5eb042bf0592d8672426a215f96d5c57ea218163c8eaf6198cac958b3878b0c8e8a43c93ac3558c85fe6e127bfcdd1aad13756856a151b2b0b91d69156c66a2233510c1af91b123a8c0c8cc555b632128acae630d)
(branch 43
(branch 64
(block 7 6 11 0x17f4b6123ae564b55712386a5b5116696909bfc6576bf0a7a58a5a5d2212e8f21296ae5774f10d4960663a4e4652210938a84388b94a94219d06b310950afd76455090bb86d4656494b0bec8a9678cd0c659615ccb672cf086d449bc657f0f)
(block 8 9 13 0x11e7e8fe29cad2a850c6450bf45c895245667f16847c64599fde643c50c6450bf421a97598892e5467f4384899423d5a538a320c399475717d8c4794f3716a2e52228c86ab582122852554287145b1856d1491a32b9438ad2e66ef34688cd3d0f1d62b522232b55c8b4a7a1e43c75ab57e2334f43de633450ae49167adc5f99a5c856a0c56a5d2243c4acad98afcc618240e629b0e2b91064ba4526bd13129719a7a1e425190b33f9fa8c99c2e71b8cd0cb0841acd2a465722ed432d67a944215a15a875d9152a30995afc8c9198d9ef4f09b2857f0f1cdc449e1a24a4ab3e5a53c4c62a52c52bf64acf7d860c552d0ad5bc945fec64b6af2b5f8a8a5abf1498a95186ab61f59))
(branch 103
(branch 64
(block 7 6 9 0x1427d24427c244dec64de56b90389ce124889cc64c15c884284738492216aa75c97440ec22fd76212bf879272ff5195909136b9086c257f512062e672958bf5dd84420a13ec24cd0670ce8353ae4ba1b16a5c8a72e4ce2d44dae65a2c3094ad7e6f)
(block 8 8 13 0xa2d8ca287d5ca1cb0cdc4548fb19619b86c22aad328ad172c1086910a72b62a4a8bec623ca724e44e2aad9b8a7122ad11ea14397448927b194b2d4e21ce6e33423d0653942b90d89121a5a92ab94985c8a536b04910fb4794e0a721d5c868b98dd7c5f632c2284a560863c555b372124899a5c9c466142b9244969fa4b45ca36a2d7c5461a98d5c5f63056cc62a586333712a669225c9c4de2104db04a14190d568a1127849318ad24951365cc34425250d05691d2a21f5717d8c455f6879c486cdc675907d18a1a3681c576849f4cd0d895123a2887c566f4917641c350e22a311426d0c746ebe9515584c34de183150ce568a11b49517d8c53831e631556cdc98a124a85fcc62a5a9c46699))
(branch 175
(block 8 8 15 0x14f150c29514e19b18a123231c98afe2aad9b9091831505da9d226690d2557208699542c12464aae43363142305721235146448c555b370bf50863a455a5c9c4422e448e8b631722e45cab443c5ca3c962545ca3cde39639c537798b515a5ca445188ac355ac112a2450aa114e21425cdead658835f8ad2e57642498a2ca28ad9b8c4a18ad81c34608bf389726d176818b9218bb419656e3943dc46088dc648c88f5cce6c246460c36a2294bb14e29c60d8cfe31d1eb905cc9e560e2a15dafcc681145328a1828ad27456b1c620bf8acc484a62a13685fc54a4909b085fc566271176a14a8569f42629156b1c24596c114e56afe1a99)
(block 8 7 12 0x4669e8788cd3d0f2588cd3d0f1cdc4143490bfa1c34509764361e43c60906bf07914868f743e924bacc149ca122fc6243c5f93e1a369394245f8c46d056cddd70d0d90515a3121e2fc9f0d1b4828ad188da0ad75cdc849c61a1b1c887c145f8c498931509b4a7a1e40c835fc349699161172ad039a4e4f2b18e10960c9ef20c193ae55a0c6eb1056096321b373cc9e577f5f91940c91262ad24631e32f3a7860ab61e6f119236466f323232ab949436a3314b69e047c3576ad878264d6c10853594ead0b938842c3582bb24e9bc3d7e87))))))))))
(branch 121
(branch 130
(block 8 7 14 0x27d2514b1298e9be9e8f88f24692a7c27e4a153398eb1d8a0a98e925afb1c2734f8e894a974f47e82b711fa08a5d064a9f5cbdc282c77f8a0a7e3a8fc54638c3a4e722e45ccf6820e6b78f893176877f8ff18a4e5737916327ac18cbed2518aa28bb0bbbcda57247e3a14b5dae45d93aff9ed053f27115af84324b390e71f7b8ff55c04ed054effb589cd7d2512e1ff87091629725ee06bf41d590c14162d7d8e32d2e0b941c7d6e304928f7b4ae457cfe52b153e73938a0d7c506beb326e555fe1feaf9bd8aa724a3dd722e45cd05829f75cac8794b233639e8a59375bae57a3fd411728fbdc9b9730f468958f78f90f4551b6d0ff8a8ff9cd348791543d773d172a793992b353e2f4bfa1e516a2b318e282a1878b516a4056ecd7bb2c25315a0ae63b49)
(branch 138
(branch 127
(block 8 7 12 0x4fd34c50a5aed3e2554618e2ed528d56d042a428cc737ab6820bb47b1612c92ca47c2ee9727a0860ab45dae59e30488a82b922208ebb0bba5c9e82c54fad463831682a31416281837fa0b15469f31e4efb2525361224e8da084c6ca2b562a7263416494b12624d722c4bd53c9df7492921f6ad8c898a5ac9262262fb56af4d21314b55a16362cf46392743828cde53cc592ad2e9a68218ead2f25ab1452e325a8c5245f6a5127296c55a8c7315f7114f864cf431c8b38af42833d25b1993b2c283555264e22c97193411559389333e96fb8cab56371)
(branch 148
(block 7 5 10 0xc9b182e51d60ad4de15a96b2449eaa40d27b2c65067db3c0a0d570ec9379412833115b194bcbc55d41989631828edad412d6c5aa8a0d5c14b2daac6415559c7682c5b88cf162cb4c4fb0b756d045b87da6cb367e1c0ad8ed05667dc9e930f)
(block 8 8 13 0x1414645056b0f093c459e176c5236822034d0df4129a49d7a838c8a0c9df767127a692740e8250444696cf5a9277d8b587e2c62897d36822ec65a2e1e43d192824b4c1bc8b138ab52e14bafcc453c9d2b19f677d8a318266ab59246487ae4a0941212835c99249df76702eac54a1c5196589f08ca7d0fbc8e28d62dc6fa109aadac568cf7dd9c98a82282ad4bcbcbd96b8497b978b942467beecf4d033d065058b678c8b987893d9df6450b95ea1e19b4b213271114fb15f6062c3cfb668c584dc65a710c13355ac9ccb1c5ca4a167493064e52525afa5e59c4748ed9d8b552be57ca6a7ecf25a08b1304213674f815a5cb3ed367056a964b9158d3418b270df5f13e3054d93c7ecf418c8a0d2c27d2247c4f972b360c9df745)))
(branch 132
(branch 142
(block 7 7 11 0x49cb721e4652ea51038c8539bc40d4f4f91a1ec50c5918bd3146299f7f8c8a5bdca89368caccc55ad1487887d4585aaa4a2d50f62ca44f53e2a34913e2959f3d1679e98a93a5852551939bc81a4e830b891ebba78459b4b8ad4bd67a8b4b8c95731ca8895b34f25d8f74ac33a9d4a9f14924ea8e2c464fb453c9760e616e73419745c69aa8858d96937b52b3e4629a18b8ba8c64bed261eb9)
(block 8 6 13 0x1fe4bd2964828dff277da1e464514b98c828cbba0a1c25499a0a7e4f670499ce4e29df72b62cf4af8f7668ff095b29415aa844f996c5938b12d4a2a52b321e49c94c3c0a3b0a3d935f348bd0b35ea668231c0c9b0c66ca8f14b0f46888ad4ad887a0a353ec5b8cb4173015e871064d9e968f4a4d2096b1d422d450a9e9aa5053d142558a93ae56b114f893cac94ad4599272cb195caf5624648c85cd9696b516a31481a9cc74a85985da3d8b615eb2429d6793bee5f25))
(block 8 9 13 0xa89f76116a173234690f17303588a0c8c9192346c0c26d3e27d6a1725aa7ee30f62cf426ec5939412b5d63143ed8a2542d6c566cdc5358aff5aa7ee32d081c64cd418a71d40c59eae54e49e57ad5a9270f7a282bf455ac7e4f6716a56c0e820c98fc9d2b192116cf5cc0d63250adaa856d54514fa5157224f251035ed155b19419551516387f5b8bb4fb149b9f427d721ee9fb382cead8cd14b3b14fb4111f9385ea0e0618aa7dc418b51a7c0e46a74689ba8aad29d2e152ad102c519acf03ae3283b3c7c13ec51ee464c587a6ee33720649e3e1514955293678b8c9d03494bc97387a06bb4fae56b1d05394956c74c5a291d28252e4b23325ee246cd29655ccf2a2546af4f9197fa2c7429d395e88ebdc62cdd4229d932581892b3c92bac8895fa0dc65b01))))
(branch 123
(branch 130
(branch 92
(block 8 7 13 0x14124ea094131941283254365339246a9c0452682495492367dd4c2f6c225a9db3d06722dc53d4e027f2362de5a2d31b253412be37af294d4e7204792917a8fa0aa6da28d8a6f11652ce620c436526f51ade3b4f054e8273a2829e83532834580814f53a0d2c93941b3d163b1f25a4b5260e6b724e3a1426fa9894a4d6a11dbc8b6a9a73042aa6db3795d8c62847aa50753a0c3c16b4b14ba4a2e46518cd1f67309187f93ce5f613ac123ea3a09bca4946b5c085f20ca308d7d8815ab054a2dc468835bd2c3ee8a4364a2db1da0b0414f2305d3fa0e4acd3c88312d3984ad0492a8cdec5256107256694159c504df1b54db426f2bb1aa70f0b73368a16e83a5c7d1e9f)
(block 8 7 11 0x234b5058e7a9f52b0449e1a9ca561238e91b46d24a9892d7e7247c37d4e36bd80a9c08380a345ad4d9a4048f91f95d0453a0353528b726e101548b550a0d9a6f07ed054224e1b0f2a2a9c7e3acb073a089719a534f839a7d1e49457e73236392321f370de296468fd865613eb2d0c49ec69c9518ea8e1a11e7d8cb11b1971d2373da0bf4379014fa3d52730a5af856e735f938532734f8e88ed45278fa8ea6c5))
(branch 136
(branch 98
(block 8 7 16 0x21b2f10e27443c354ec9053cbe061d48e9fd46b521a2a70f4b9250fba1c356a051a74849cd3f1d648649039784ec8c515259b892a8a9d919f7034f9ac4dcb1d9e4625e7f0b95aa7e069b08d439414bcbe25cc93f8b8bec5c97d3ea309f4b992a9a4a13eb911ab784897a5c3fa8c14d729f7d9cf2e4d11d1f70d3988eb2497bee076b0c7a189ca8ca73ecc98f89b4de1e1f70d9798c2dd1da98425472d4b8a712e52d1d53c25928f)
(block 8 6 11 0x92af48695347c9ccbd9afb1f6928fb136b14a92524ab121eb76690f1521f61a4950db5c756acb23e6689b08f46c744259a958790f2e24e68a92b34496c64b44bd1e8d9cc35f61e421c34cd013d1ac18699b711362a65b0f14e28b0d544f31d5aae4a894f2c65a4742a5293284da5c954e849aa443a526907db5a35733d2d64b6e219f1d27e9a2c78513e1d50694ae6a30d5a89516e16e833cc342969b14b11a4dcdd270d5adac4be1a25a4be1ab94dbee8a2be9b0a79b8a2ae4574f85caa4a589be068b0d8ead64aad))
(branch 134
(block 8 6 14 0x3ec9ca13311397d9398787dcac96c3eca5152d272fb12db2c3eb2b112b1270f8490f9caf4acaca669270589fd2a5ab2c969274b6b239b1612c914e0b0d964f096583259afd09b5ad44146b567c9e6e2d416b7158b25399684a8b2d3d06cd12a5aae449895ac49ed5c09395a15635184b2e1e0cf58d44029d6285acbf458d0ec632c3ea5467ad6a3091625a8850eab516395828562959c9fe86162914b536b90a3137b1a9d625956b97c9df72921226c2dece53cf275a0ca7a4d6a3062c6b593d243ad8b319b89305cacb51569f45b8a15c9635458b0916e3c8b116e97949d632c4d9735149ad61f1d)
(branch 126
(block 7 8 11 0x9b863cad26426a70f12ba09f7250bd9284ab045261ec7508cd272649fc64d3c64b3ca49631422852ab198c3d96292c9153a79537dc3c515f72556ca454ed24965e5269e32c9bb14a78c580a865a15a2f58552c04a88a9a0839d2d0980b15924c4a4ab415b54d06a6c587c74586ae4a61e18ec543c31d8b0913d0a758ca498b1ebefbb8839906c70c96292956892ab5624fd7c2c69b7db3ecf23)
(block 8 7 13 0x12b257250cf94892ac59aa124e9284f56f0f668b516e29416e811029341a856b3d4963acb2522572796849df72b43d7a494495f687af44f61f296691f14b0f4b45a8b5a4d449194b4957114ba9d256b278eae454e7aa092d5057a13f250c916ea54f95787cb646182a0e24a2dc492af63ac512d878c55064a0bd5c85195b87b16832d0c516e814f967a0c96460e651b142dd4a6295a18a56d152f2d18226c25cd6a5628a8a9525679518fc8c568a72a54a13e51827cfaa9a6d050910318d4aa762b263b01)))))
(branch 95
(branch 89
(block 8 8 12 0x25a2565252e1b57080a5cd216193a7c42c2462a4f2586892d5c8aa4f7f9484f9bc568818e8dc4186f4fe1c6291941919a4c272e6b08ec053a27b0522a833e820341a2a4f7f0958a88ec364f83928a8ac421eb7bfa740b285202975baf42447a2559212e9d11b8092a855eb16127f27a49e1a49c3fa13150ff0d8882068a6705ec258a212958a9fe5e24e2d797a5c3449ecf458ec7c12f4ac95096284a93e6713e8715c414b14a8b54f9cc4944caa55a24b1d62a3e8a2124252a27a952664ac50834b8712550e4cad65218cc50994fad4418b14ac248e89f93c961abb)
(branch 129
(block 8 9 11 0x12508eadd3b092be08ea7eae27ccea7458a4d544a9324350e1154ac252ebb31d0c57d3a59d2757c2be5d7a162ad046c35322344b9c4aeb55d89d5442b9f49b8de2bc3415c86833af4af55ab90d9b8cc468ad9892710927a347f868ed4e8302f58b01929554dc80a83458a92728a98c54276aa938ad8cc962213a8ca132516a49453b157b1517627553aac365211ab51015ec945e8c55a89d17ac5929bca188d62c249292529d8a14e60c9c5fd4f455ac64b38b8d5e5231ea7a9d063a6b)
(branch 65
(block 8 8 12 0x84ac61a9d25a283758a91d23f0d2aa8ea0a2b435a661abba8a348291d11192a3b45129bd894dee8b1545888a3a82d153aa917625d3a1ff1523a47577514691d07f87c144486e2c55f24453ded1715548505530521a9690d8eab486915b381baa486a5cd61622b88d33a548ea5d76204454e2b121d4eb58cd8c8285dcb45da3f278688ea4f05131a4c54c38274a70d93dad4e07f9c5632d177052c696c54afa5a23b711764b4c30d93dac1c48c87d86c4562465118ee1d6a2cf050bb46a0b2d1fe5a494a6f63a4c56820995dad4a2c742b94e177671fe715ac5457d624ad1d469299691d8cc361343)
(block 7 9 10 0x4348a91584b242751e22a4b53c744362a2851b29d1516aa98ea2c4091a234ae152573f86292a9918b0947aec58a0a2ee1a2570511d1732b82cb42b5722e4265feada4c568223c9718a8a8b14ab24a2a931d18abb8498c8888b08b4b8de3a1378e9940e2b1a488b9bc570e043d568a8592895c14bf92723b1b50819697974ec94fe4552711da28414c5bfd461f4122223a43c668a93c96b673))))
(branch 89
(branch 79
(block 7 8 12 0x236c921f0d029ef30da889eb06830519a24a93a98a523c107678fd145ce1e29e4f0d8e86f14e0a7bcce64f5f8291b0ce8f06b5ab345c8c947aec8f1912510a3cad63a0f2b582811e6749d4c84a3f1b648338790e6206331d86ad576712364e89ccad4e32612334710c98a8c1102b982d04445928288acbe97259390529c86c26a27f2821bc37a9d9ab7)
(block 8 9 13 0x1ac82853284293054e9bc50c261e7f2a61c45a915a0cdd262f496c54fe1bc96c24969fc5e9090c6991015e9f58a930633f87152652bb978832ecaf905a98466a620b51bf833b146fb1cdd265dd045b91d2558a18a93a98a89777f86c261e9720249c93caea61015ed4c9ccae82272b51630d256808a8a024092b2329cc04d379a99014ac4e50240636bda0c14de1522058b4118a18a818e8434e28358c663ea71011394ae0b535384b993152369e85cb165b05a08cd25b0d041a9e3264c45620ad8699ab118266c7420e7a455628eb263e2ec18a67378975d86299d2652c973fb265e15356c542a4d305033a4cde10537ae425a6f82c04d2c5095868b910d3252a6962c261e8f))
(branch 98
(block 8 8 12 0x12647049d05322b6935a92f25f0335a5c358a6399092a44ca130f49a3c5a94b8b8de0ff73298465fe592a3870664999c22affb8d041fdff174b9052351d22c4565e47c64cbe2e14b2925a3fd1ac984a545091764824cdf4145e0aa947a8c12ba0c16be0e6912a681c0451af65e18c84884a34da7323aa094e1eb709795a3a476020ad7fc5486ca451c756a2d51702ea4dfea5040a5d7729086a8e3f1d8c81224317267a99014adfe47a4c05057a679cd4ebe2ed017fa8e0aa7)
(branch 92
(block 8 8 11 0x572831f2be49c1458a84126b18788b99ab1508ad0cd2ba044b4cd3f88ba54718cac50610609ce6389f51abb022ad62224e0a4643a8478287338ad57624c1c632790a549887c14e6a10de436121bc86c24e68d478754148c88f82c949289d5a8929fc4585e0ac141a7c87827e4aa32be8790eb60df050e70f3fadc588435fe8311acd5a83323e47d4a4351a83024a5541a7c20e8a8d889030e28323f1758b36321068d27c2874141901434de2f339273017faf4a18a30fe833caee0aa7)
(block 8 7 12 0x1bc51c147f91d23a8d3fd9a5460abb23646dfebd23666945176a78e84fb24b713e97c664a1929f43c29e3a92a3c506be2565e5051f08d5d8cd4aa3e324f45d90f552831f2756b4508fc668a45c23283a5ad4a2c065aff88853a0c29d1758a5c5b8ff88ad487af48c92708da09272a622b508d4396a2954f197faec45d1e25d6a2651b054d05061cc8fa0d6aff4fb262a034a0c419e53eb50458c89f43d6f1d16e4dcb78b87fa0d4eb108d478388794688d88ad53ec1016221d1a8347c663e4b4a2963197f89787aec4451a87af61aad)))))))))))))))))))

end EndpointCertificate

open EndpointCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro r h108 h109 gap h131 h159 hor h3 h15
  rcases hor with hp | hp
  · apply closed_to 109 (by decide) [131, 71] [159] (by decide) redBitsB blueBitsB closedB
      r h108 h109 gap ?_ ?_ h3 h15
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact h131
      · exact hp
    · simpa using h159
  · apply closed_to 109 (by decide) [131, 157] [159] (by decide) redBitsC blueBitsC closedC
      r h108 h109 gap ?_ ?_ h3 h15
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact h131
      · exact hp
    · simpa using h159
