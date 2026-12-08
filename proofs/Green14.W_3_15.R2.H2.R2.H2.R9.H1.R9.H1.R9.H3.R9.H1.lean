import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier2fec72d8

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
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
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
def two15At (M u b d : Nat) : Nat :=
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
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
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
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
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
lemma tiles_one_shl218_lt (n : Nat) :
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
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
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
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g r0 r1 r2 r3 h c s = true) : ClosedState 216 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 216 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 216 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 216 s :=
  branch p h1 h2

lemma k (g r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g 3 2 2 r3 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 216 s :=
  reject3_sound (by decide) hk


def rootR : Nat := 0x100008000000000000000000000
def rootB : Nat := 0x2282aa248200000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 87 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 123 ∨ x.val = 99 ∨ x.val = 129 ∨ x.val = 109 ∨ x.val = 125 ∨ x.val = 115 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 119
(br 97
(br 120
(br 133
(br 81
(br 82
(k 8 5 13 0x224fe1fc8eba68ee525222444a3e1e0fa1f45d479fc9d05f8ea25ca1128f48c5c3e4d707074c5e3a2ac8eba448c5e6a41e562742448e476ca244558918bc75137d9087d21433a243bb565a204773a501a591708e339f61ebf048c5d354ad7e9186907a4e8628f46296e9134d651996884ca4248672d16f37ab923101a68e95e93a9189d1165b9ae333517aa6923311d2489431174d8089f07ac556ca40ce7f608916a8c507762a456f2da58bd27c4489913281304d6672de1e65)
(br 94
(k 8 5 13 0x48cd49e93d5f8792653d98d1c28f3d6ac8c29ca6c5daa83caca8d0c1f48195865a389f429198ecb49aa323a495cb442a473d989ea13b4748e3b391ea2ae5a0fa990fa3d51e816084292962c25f250c53cac5b1f24d4be1f47750cb73712b40922ab8ad5c245aa51ca18fa9925a56a058225b477c83e442b144b6727da3a7c91988568812b69ea718a3e496b16634791d2c988879b9299c821e6a9b93d18335abb5460a6a5f9239ece65628f312b416d4f232464d53da393520a9acac9a933153fb06870f)
(br 86
(k 7 5 9 0x14e4fc8c42a4c12757306125d2463c8a71fc9382849d5c3ec4e2af923223296d65f210e7d0598a99526d52b21f58229c488a5d5e2684ca62a4b54d10e22ca2286271525a29e564650e28626f96a884c563a81)
(k 8 5 13 0x4b42966740a849ca4622619e5b3944833cb60e0c63f97cf20b2a692d9aa242c90f9a9fd829910227c7f4ca144486b9693524c49c8c2d90e4d4930659a9265f7491d05b33d6e72893e88710e474a40cf434a5123fa6582e505f0a32d0a78785196a1415114479a3c54fe499f532204a11743f9f582d50abcadf221e5a253070fad54884d5d27d21e135aba7e0e5d131a682ea6b393ebe512c50f583884b94389239cbd51222450d12e5456520f533a2448d311caa744ce63a4d491c751522a4e5130f1231319bbd6724c4b1a7c55bd60e5f4c819c989749195995cd672c57c8991331712b4cc3c8c8263192cd1c98a061e10e49ca410e5950a6207240d3cfb192183ea644cc5c49cdcbf151329b94f230ab3e9290fa3fcc4abcacce4dc40cac51cb331878479e4409ac1332333898cdc8e7d48be5aa9d))))
(br 171
(br 158
(k 8 5 13 0x474eaa90853e9224eb2c8e88ea0526525194e91d5487d1acab48b544ac48b5552e920a23cbd4151d2888e9d43fd26824ad4105b3fc7502ad28e5b84869b5529b1907f4085b5b9277923a49ba4be9917a0849fd97151261f4993fc155a2644cd5415a55b68adac82adb456a335987a3c4e89d2aa932d8994dc49ca4fe7d252156431e51e16f29aa89acac2d8ee4335a45aa06b4eb54ad1ab2b62be4879560993fa14214fa20cd6e5bc88ea6a2ac425355595cd6e51294253535bd505a182eb156e24464a0c35935242775584856b4ccd4b67d2422433b3eb15d2890ea2f42f53b3fba53e20496a2445496bd4e53f9027d0f2215120f2673ed0d3210b351393ca047d102ad15a359193cc3d1ec1)
(br 142
(k 7 5 11 0x84cdcb71095692b72a4c4a5aa5bc4ca3a6b2126a24d611374ccd5aa24c4c9267f56ba429b05132e972833b953a89276414415126b56c84d356e11f5b15640593350912767fb0c4daa4249f84491e0d68923e2e7f5593f16e9fcd506e514226aab44889a245f27f3b3f9ddd2a5)
(br 150
(k 8 5 13 0x15b091ab1916f050c12dcd61aa6b3fc4c5b9ea0c1acb563215aa5286b71122dd824d54a3d693298289310a832966712652d06b78987ab0456af31525629452974ad478ad245424ec5696c64b2cfb0514220cfa294609f4ff131556ac872a6117a7a8d57c912524cb14a62c1c4ee0f0118aa486acfc9d93b4fc1e52c914e4ec8f50cfead11226ef96a83ea849bcee0e918288c979192569ce86a527e5b8ad8c8a13160f59908a1ab4508f59ca9c648fa52a2626772864fcfa12b3fb06b21325f2dc3ea873b1063ea264214b432964ed4b528a5a9686d508333889a18993eb0626e5)
(br 144
(k 8 5 12 0x1592b2c50ea185562dc77419772ddcaa526a264e98a81d51eab13b2966ae9628a3cd487a571502669f559aa95aa06183c542966a13b64cd5d2c509d9321568952d0e6a26596e5b68ab0ea2acc274c54479d2c51265088352b569a7d156508a5264cb8a82c9f491132175430718a264faa5192528d4648835583ad64a5a6985aa26ac945452d34ac8cecb72a748a8a54142d85d1d5063fe53153b81f526d50fe9913b8ca95caad)
(k 8 5 12 0x3562a295ca45526e91aa5e8e51cb19bd8355cb1929b15748afa947c8fe935360b2b0b79c8bd2b52b8a88514ad52ddea15d8a9f44cb04ad728cb41d4b13252839a4ca542db419cd64788583841a150749af42de2a6087f142635283fa95ca214751327f0fa72a4c66ad8289309316e818a8b724e0aad126bd0ad5294315a192a542cfe0a0fe5ba26ad8a9dc4c94b448559fd4a24c5bd3c1f502c10fea556b95d3291122f5822f44e982d58c80f56e60c5c8a915285967d22a07f39a3d82bd828959ca27c8953e2a7f14ac52d24fd174acfe8a864a948a8c2936a91503baad4b191394489929452a4e336d7283bca45b2728a89344a458a7d0558b67d9c89f6089f0e28352af5d335)))))
(br 135
(br 161
(k 7 5 13 0x15634d24569476a916a91562054e27a90d1c4868ecb3fa6421d3227499474569649ca155907d6a8439655721a3856aa4995bc8c9e88aa15ea485ca274729d4ce4166e264c55ba245696926337a5853a64a0ab60a0bd98d8c9a90511e9991adc91d1e7ac103e9fe2a8e899106474e531916ad06b45982b78287d08535a3c4ea9c2a6fa2a63b17192ad2de42a5)
(k 8 5 13 0x2748e89d98cf42d7314cc843489d3188f2c66b2fcea671ca56adc45505958bf8ecdc23b191eb2b9f85bca4a3a645faf446542564bd60a1e6a17b192965f90eacca48ac766e1a4aea3a7513aa3a649b8832668e4dd96bf16e2f69614ebd42c1426505b28bd60a1e62065cad7f351353fc848b8a39fcd620c9b86a7f5f8993e50f31242ad26e244a90750ea7f25a66631d10e1d92310e1fd3248d1cd64fd23bf9554c537659152456e26e65be44c90eab15a4289116f212e8b713598898c86bf4735b24305599ba4219cb7919158e9e51f3db0b54264913f843be53a53cb7628c15e8c1564a58cba38464cb4e865c650b470d613a6bafc8ecb31055cc5aa4a4915bb167a0c1accf44e931a584aeb3319ec8dea13d1421853b616a913312424fc265aa32d57479ec8e3b39))
(br 165
(br 144
(k 7 5 10 0x56a9c4fc2654b476a99c728e514ac51ca2958a7d0e552ab5d215b4ed1c4668e98c542b69a4c4a1338692854e5362ea56aa3c0d26baf8a53a43fa7452ab4e6284e914aad13a5696c56a1eee1caa6a245094d7487356a962f430d553632245125358a324a522a528a58c9d55ab7)
(k 8 5 13 0x252893d453af44dd8a2657ae908acdd8a21d4e2043e4a2831f2874eb54b720a14752cb4529749c9fe529f5ea1ea4099d310833ca3c7a8f59888b9e51f390d6439358b87926673435e88b9f49a8fb1508c871aaa95062953e45c8ba7e0abd7483cd352d2f73117a3ec04428791f53339098ce4ce4e83cd1d290c941c5d1ef92631525223e2e23e8e4b44b62f2964a02a56a847a872d1296a947252ff8a9f422715749138294344e5aa5052b551f7b569fc8b88b18c5d8284b07925a256e316720d6a90b79491e35dac9ba2e4a4ce2622de531516e8bcb626a5252253373396e0b7a7ca42de7b319cbe5aa2b45bb1408e8f13f4199c6594a9494819d3ec93ea25d291))
(br 159
(br 144
(k 7 5 12 0x3a43a832d57473ea6426441cc450c999e9d49a11d1fceea9284ba05b3aa64a13eb542dcd5498b73a8d51123e889a3a3c1d69a96c1d56c513224ca10cb438832327333d1c48ceaa76a85fb540baab508ea6183a748c8b623a5b97d0620e0e27aa6b5646ad0ab0838c9564f1061dd56e94789d284e92463a506ad538ad26aab0e93b834d357e4d557478391914d8ca0d6ea5)
(k 8 5 12 0xa9274bd0e96287d6a8d55e8cb05f6ac653a4d449b5494b144caf44de7a9d33ce4629293e853b553ac907d4c83fcfb29448873553ae50e5608a77487a91d6a9e49b8a553ba51e1ca890ad394b64ea1d9620b3127a29a2d73d2c93b9aa0daa4d44d5d2a572c648287d7283ea1c4cbd59607d52a72bf1ca876aca6d27f1378290510552a256e2b6720f99eab4156899eb95962528989aafc5b841cf50b05b5be49b9293382de5b6189a95aa3548a91518a355194e9395e9850ebf1aa42844a0cee4ae2b1326a454752e85bb147d44c160e10556c1c6498a89055a77358ea95d291))
(k 8 5 14 0x4d42de77191779ec8c13a9f98862add0591c5422686232bf27691c160e18abf22e890bf4f5aaf99c8a399c4666307132262756ab2c4c69253e0e2dc1a60e5ba944296e89a1c14a3855aa4f96a8b7a1cf458549a7883a2e5641c51d06b798ba62a9113232c23cea32cfa991929d729072dc1f51eab6293b133234655a13a4c99c4cba474c5cb714d16e2ad8b3d1522accb9e8ab8ecc68e29e5623a0ba9d22c759ed1c56ade87151222aec24569a245961192b4ea8f5384555b4d5bc8c0fa69a484c9f4a6c666215a629de5b076a84ca6b472461a51926462aae8e4744cc54a6a853b8b8489073b03ecd6320ee7d98d1dd28f089a6834d36460eb1941adc275314b6c20ee95d3495c54418fb0542c1c838d509132482a0d125d1ca6a85fa250a7d3487323c4ca2a48c5c5347705d9ab9512e955d0d4b21))))))
(br 145
(br 98
(br 81
(k 7 5 10 0x4b60e1a5fb5920f2920256479959573906ba1a0e2532555a9445c28c9dfa1e4690f6910a59e69315809652aca787b5441cca494e2494914487ea7c96a44d24a4495129f13e3d8a112794924d2913587910e6922a225353ccaca88d634c9d261c4489a44895aa69e54f052b2a5898a7421d3aab4f821e8b3910a43a9e1e21c45a4c41d275b07ed6cfa71284539e55af9)
(br 126
(k 7 5 12 0x28f6122d2714393c5c2b68b93845d1c45c9c276a22ddf3250b76a8adc9d257c9533dce4b21945f0a15390ca99ec51cf91a83593a2d0b1315210a6b51c933c848942755a44e54d3ac9eb61e4a3906a95594351ca39274eaac47922b493b277652774d93d6d93212564ad0a2ac45956f993845aa455be62a17d3b2aca787cf42d8f648891538a119291b0856526712841176b1ee7aa90acaa4c99ea448705)
(k 8 5 13 0x3e50f21f3d0bb0522a11553d2e0229e1e257150c99ea523d0b63dd2e0a43c87be67220a9122651e1f4592ab4939457c88f29e1e3fc9110b0f0f61232714248c5d0f35d2cf2131a6c5c9a83ea969a1e62b010c9b08a0aae862754f0f90849c9c244853589393dac29d0652d0c90922429538b84e9ad4e7b89893a2c1e51e4a4a955c842851ea707d9392790a4c3e9373da460ad5064d6d059090f9e84949382a44808649ec7924e0a3d9690f12305122add2c20a655291543df28b0918989092243122938295b25282a46967b56adc64a0a51427e5a1932da6d6e422630520b350d589d140bdadcb62629f291a53b82a44a289d558a2ab4359429db2c864e1ea56a2c55c8443a9e1f07)))
(br 128
(br 165
(k 7 5 11 0x2424e4478a69d51c5c479393e89c9f4b664a1c3e97a24a9d2c29c8f523e4aa38b9ac594b2d864e5042f49d35d0c6a844bd5474d8bd6c9c851a764a495922b4569e41ed465347b3ca74494f511cc090f7a99d3a13aa35e93d1474d3e9adab4707ac9429632485921ea752d8a33db553a021e869982c3c4389d25a8132a8d7a244ac9825b21e7b132408ea3da3d5aa7)
(br 147
(k 8 5 12 0x10229d1756bf4558ab5ecd4e51924753513a60b54f2264e5304fd13a2ac60a65fa13a58532512d922d535cf439483865d6d1f354e91d3951556828a6414e9924cb623cf2ad1610a3674ecd627d960d67d55a75aa4750723b4311d6a9ad4b210609f57a133218a93522c83aad4a2435b14f26b5b3592653d9c539260ef1d1fa9e9a44e92679b08991029d304b3436aa8c6a835d846aa4e764f50f28ea232ca75e69e28c8e9222657a3255a4551d1472d52d868705)
(k 8 5 14 0x13b35051cd453b553a21d7b391322ac4c90ecb4ec849097a2967613ac9969212447a8a724449965aa9d276bd1464ee42a5b0917272910b7528cb4ec845e982fd9a883ced41122122995e9591964e53b6ac853a28c9dc854b61bc9ac4b54a25aa54889ea65fa1d43aa9c277213ad6c829216490d5a28cab26a182a55188720d226b5e87eb2428d26485925913bb38a32b7218bcd44c91943b2d3a8f16722b17518d52ac4f5376ab26421fb154391519215c83a4daa12612532d5a6c84b227ad541422a43a75fa3d4d59caac6aa2a82b2eee22e0a38bb56434d1175195b90ce4b3856ecea38bbf66a7d1ea28daa22b21106356773d27a3253a6bb083da1c518a513d64a74d76121899146fd0c97a9aa7d0a365892b95153d5569d146bd2c834d3c5189ad645e964416be8f3d89d35cad4f0f)))
(br 138
(k 8 5 13 0x5ba4465c846e9e47c98239596870cb488cb908b71f3254382969b053e546431968b92537451c756e6b090d34c123acb7f9f35b0dd09965c761e7cd1c7c921a689ebe5fa21c7b508f9478495f2910ab93bf5130f2142fd55c84ae495211437e83acf59727358fd1fa8f1f23f4a31aa7b0d551aae2690a84658519692cc3d5743a3913072d2e867ca4424f4d7fc840ab50c9df2a326a9e93511e7ccf64efdada743563a2b56e0d6b70eaad14317d5a7d4582de9a4f5fb2108ebf4d727ad81f60a92cdd1720a3564251dfb3f95a4c7ea428e94987890a84f927b1d1197ea7b63ad84ca844784751e50cfce70524287a8c0f27acf5fa1faa1908871aa7328b17879ec39a2e3f47ea0a909ce7e5e46ac86c66b9585ea8c3762f0f4949e875828dd2f61ed50f61467b0488561e5ba1ab696a7)
(br 148
(k 8 5 12 0x92937116b70fad54950b050c94b441676bd8390520a8b56905193076ac9c0f699215aa4e49ca0b4b968ff41c2a8a1264b649442d94d6215464952b10b65146216ca992cc3dba3e5070a389a0f3927a248814390551cac28e724ae0f0f5e8a314b47c148296c8390f479ed5aa7107438929aa355eb4b89883a1c24e51e4af9a5c4d2241c55c94929074950e494d535a9e1e5ac509ec65bfc0ab35b56730f0d51bb3593c1e4224b170a4c9626f9089ce455c1df32720e2ae4a20f350f6d50e32553c3d469d)
(k 7 5 12 0x10f0a25689141c147f8f5106d5878bd0a2ad8296c305324887e8914ae1e996e86ec942c6754b5f2fd1221fa8f2442c8a2c93a8519451940b553a2643d532dd30443d82834283fc816ad144760aa35e9ac56a420ad64d0dfa41489c845148f82bf6560ad8cbfc5199223d5b05a594315241545a1a1c98d7c98d2e1e7b)))))
(br 137
(br 98
(br 124
(k 8 5 13 0x52c56ca43c828e8e9f8a8a9a8251541b58568b681a6c564e142b70d238a945ba16522dc64a1c7f10e3e8813fa7c535424fd0f1fd068598b54948ad82c1c22ca3a7e2a282515411074d2c88b1168342c564e2770f09d2861e1169ec9d6741a1662fd2560899ecad7e2e32b0a344d7c224d28313aab2c819d06ad093518ab2b4fe9d8493b27b7b4292b2a74715795cf67e10ea30cebf20c5fa8e8b19284aae4e27c8745c3494a2dd926b14a19d0614b17959fca2885518a34583da74a68a54ea8c3cab4ff47a5c944aee62243acad7e11773116bf939314f61e14651e4efd11654e5694cf451ee2a2957252c8174fe9d02e9fd3a5b816e527117a7956cf612131a3bf4326573d14e9d88916e539eef62dd1683428bd2534d1294f851ca68e4a56f3d05b28d5a28c4c5027f4ec969739)
(k 8 5 13 0x45c1c4f5930f16e0fa1f53b5d528a3ce496a95eb4b02f6a32b5f8499134d09124d7e1ad57072c8909ea7b1ea44a62834282f652f52b72d849393f64e4b46a8a52dd2da6bd6971709895c1ab314a57f5b3d87b3a5562ac41a167e1ab3107ba381fcba7bab8ab7486b5bc84225d21ad6f29a5bfc9d82267abf9589e93d5fcae4e22c89878a513b96adc95ba49493d9f92b8aab61229464a2ad52524a592e92dc3d9177489f45d461ff291293fdd28945c649aa8721dbc2b50e4c6b245dfe4a44fc9d17529fc528873da9e9705))
(br 138
(k 8 5 12 0x24c4fd1c15a8b49c9c5753a14b98a754a5bc3c16eb651d563942dc845351672aae7e28ed50ab8a1a6933476ac841ba56d5c376ae896096f29a5bfc22d0a16f4f15a8b94852d3e4e55d2d11252c9c52c255624e52b941d5cb6f14a7f8ff3b8a6a964e7f0a69ed4aa7a594d1828920e1d27fa6a945193f45a4e570521e43c49bf64e116839594d13aa392660d5c41a8f2b14a04fd353a937ec9cfa24e21d0aa70fd28d023fe7e28c488437e9466b10e7ba3a7542f9156539ba51c5b921a3cc47eaae1e484486534f30aab1fa5183b8bf6abfcb61467755d6c3397e51c6b2fca751caeaf1d)
(k 8 5 13 0x41d34c10d520e56f91fe359253fcadc74f74323a6087ca72857e864905b291d9c91d879ec95864a76c242be5ab310b614a8917a40a1414a855fd6c988d5508bd42c3cf6354a12be879ac448bf43d02a3958d51fe851ca648c152cb42658252af41edd2ada58b71aabf0e21ed7e4320e849ba29c41e632b5fa8cad86eb56765b0ad1ab731ab4745c9d26374495216e947272ff7ac1c2844f3d85093d3b2dab44ee0e0c2a541e4207d49be672d50a157cf6284224d75f126bf959090a58ba8f0755a8c4963a067519ec98b2455a7620f3b98a95ab0f0a30a56eb5557270f94087fb955a146a514252be64a1ecc90a79887299c87a9cd6534faa56ad2d3b29)))
(br 149
(br 98
(br 124
(k 8 5 13 0x27a7f0638490945e969d03cc243cc143ca0c20cce49e2f4b3f89492987cf672ad22a2488f17e93dac4f433d5c866b13a8289d9ea9e1ed511282959a2843a740e29d9a93582ca61f0720e339474587d4c53a5260a1034d514ab83f9f49d64c3e7afd0ab438a6a84d22741453aab3888785d24c55d4b9292510f359c99e129d2b22725d84ab4f24dc35c3c879092ea850a4e498d3422a19e4a5d0cf35848ab0bb2552a75121e42fcab1274d39c9c2fcab93bf43597e55c5c9e9fa19d0735c3cfaa3)
(k 8 5 12 0x2421cea69fc1c4e853c7d5fdb62a4d5920fabf28d4b0f2a25464e282ab15b5f93f55d35299093d20f3526a4a4e99fc9612ff20e15a1530f6ac549c9122f487b562a79a5841a94808a741d5c3fd227b22afd0489eef6ac93924c35a1ec7075f92d17b0929614a96af6127f20e4ed5a91272273075ebf5d229c6b15635a7c9c9ec2fe0e2ac849319c9eea287af45f94f224a7afc34aaea241e4a11515b29929fe1ea551c5c54856953255288b093649525dd5a7310f9d89ba4eae9f838a30a583c3c52af44dd4b287095290f83ab6521767a4d456a943c89f2a4d227c3fab4ba28c1a69b271570752a2c9493555909174fd34a862a21e5d28d2908b534ba4d6530713134a520d27d24e5d8aba51305))
(br 138
(br 124
(k 8 5 11 0x13a9113a6b1475355a4e9fc23d22448cb3fa1c4253a2f48494eadaa87ed355508343ce651e968f43851cfebd1474ebf4a2af2d535cf43f8a120e6a4dd4a0fa22e8541bf52705155528514b26b2644d4ce9d7e88310241a9ca79ec53a8a20448a75421226b0ae933ed5daa65afc7e87322556294206968eab456842af4ad39a9eaa12648af43fab44dd269d08952aad1e29c35a128ea754222eab9cc529fc8926eabc744d54d10273509262ad822fc569fcc88bf2ae7a9d7ec9cfaa3)
(br 130
(k 7 5 10 0x750ae5364e8b21e5349f93f8eab5167f05fda5322142e86b3e8939f5569972847b044ca9c3f97d7b350653f90f538939ac87a9c8ba6e2a69a7f609355349685fa14fa8921ea7839171225706b49d43572962247d548a315c328aaa9a472bc9d167f74a949b8892a62e9f8991fa83be87d15210d22d51064cbf43f906ad3a8748fa44cdc34d7d1693)
(k 8 5 14 0x6b0d6a52d64892152a9c90883122bf498733a6630726a4994f14a531821129d2f66aa715a4a54a17b353c9fe1e06aca53e7d0f652a2414d2e93a891b9ac5285d2f51e18c4490cfd3e9fd562acb4cd42252229e1e8f26a3057a09d35c05aa790d54e84ea9535286bd3f8d52b4bd17b3553899205470ab4ecd4bd07d4c93e5a5134d808ab26b4384a8e964a448848a94bd518bdb1c1c3cbf414b0f94828e9e9d3cb544a64a809357e90141d12995f9090999abf5d317049e4343127558a39bde53232d5222c93a8ccb0fe073409fca2a254ae9848bf17f350ab15a2b5165193893b2c995faa449ba5fb1d)))
(br 128
(k 8 5 11 0x23abd20c9ba3c419f44394e5144c94eff8c85e9244155a7f13a3e89da1a8e2f4b1173949da6a242ad465f87ac85fe514a2afca2a8ea68f551653216a82451ead06b488931ad32bd1224490f2aebd9a9f60b071598c86b878ad0bd9a8bd2b6b2870875e95a0feab3ea8e2e355fe10e3517a569fc5e87956a3c3a97a6b82b0420c9d147535067d7f94d8e94d13a41e9aff0871d3588b1823255a4719234a3ca5a0e7d0ad49883538ad20c73478833e93c55e9a608bd10f45cd60e6b8290523ad55f892d2d0f24aa68939feef0511220e7d2fef22ae87170fa47961a6c7546a5)
(k 8 5 13 0xdda1c941fce66b0736aafc49ec3051357c8569d60a3763a13f8ea0b4392c2426256b26be15ac913a4e612274bd989ec4e6ab537cc3c5f8dd494e90ada2c848ba8e0e2fc47423afce24766ea38482b64b0920f218288715a82a0c6a88783afe7e0e2a312272c1490a0a41482c84e6830dd928a56a92182a12264bd83afc908accf6122860a06b829fc285aa6e95b21398d51bb075fcfc8c83d57a3755b17848ad4860b4b1316a8590e632483d250e51a3d5a1c4a31594c532bf102875e89928452c85bb0f53841c243554f0f0e58484264af9a5865c24fe41d25192d587a1c848d57c925839093f90732c35907558731ad4ed587afc2aaa5878d51ba7a9860f2123a15b1d0bf7cc944e62f4b8483d5571783829e62d50a76abe47ca043551741cd6a587a8d3b29))))
(br 157
(k 8 5 13 0xa1c8452c245fa3215ad53093115a619f83a55ad54164f071f2659314e419673a38cb3f87b1fcc943893a94d6d58790f21f270a56ea4a1265b4c8c92443989135c3daabf83a741d256a944955af98482465282c960e20ea51495ea8e4d4fd9ebe5211058393551d051f252cdc82cc53d6aca61e1d23561f310bfabc1c988bf928773dbe46a935425d250e9a3245ec242f60b0f98824d7f5783835663057c9fb5125a3e5aa17b093f5d290d6e2ec510516982c942fe3ad552887415820d6bf13d35b041ac9ac9d83058794f12705132bf07f4c87940d2c72a241a4838297e11ea1a9b211214ec95560739a9278e848c74418f74d90b54b4c94d6a515a17b3513359438ad15a8f82b062e274a2c9d1717a49c93af5aabf12d489278785865b2749c160f01)
(k 6 5 9 0x245455f8ab9fe0b150c1808519fc3f6b71d074bf63b4729a5054d9e855bf4895f8891fe0aff8ac9c4f42425da3aad521fca312114735c4d1d322b49b9353fc560b0f))))))
(br 126
(br 85
(br 147
(br 98
(k 8 5 12 0x58c449ec14534ff3260a206233f10f88a0a2a53f150870e6c98e9fe3fcd70722e52539a993d82a82f920a8387f09f3f96c8b7c90522b531fdaa13a9f51c4c4b447b262211e7511ec98291d10f2d212828439d5da6b838b0a3d3d1430512a2067b417ccec4093d7c88f28d6223c506024f44eca27947ac4ae1c451a2a6b20432501388d6872ce475f264a768f219154849ed842a4d64867628cdab1a390708783ce53122b3d2029c8ed326420819cc1d1521ddc1e60e486021e490a84ea21c50a2c8f64d848091db1916117015193923af93241d67a14e767947ac6b723)
(br 78
(k 8 5 13 0x1931121f311115491d4461f15087a8d018a9553767a20c2c5bb1f7f8a99071508364a862225b1f41c88c563a13ea3146a28a32866a8cc54244c9206aeb58a692d48a05473d7ccac1d4ae3e431b74fe46535233110fe54d4d172d94745c87119768f98aa7d47130fa96881192b110e46448b54d6ed8384652aed12a438d5256331f7c87119227e231f6ecec5081398e9d5623695d960e24394c454a65728625419515bb9f4a7470f215cfa5fd6ce611d0620c28c9e5ed1c43848c868eed1ca23a4923a75aaa6a28f554d6c21229a95dab01142898a9658cb10e91adc54d723)
(br 88
(k 8 5 10 0x23a2daa45082591d106a913d8d2a6d0409d52a1d41ddbae54c947130464ea455028f5e8a31ca996e82a9148891921caa10ecb36d8c474e2a29fe8b4acac1ca9929941658c90d6ed83887bb44c91f1f7c89cd0c556c3110992425d8ba333d08f64c7dbb3b1461c51e32c9909565a1c729018ea3cae2048311ee523b150da23d7a2f49dd042f623554ac04d626ac93948c88f6488f72cf4396da4e57a256c301045d0e0315ad88b0e23a84793eb68711621ca6659010d2e51ca406431d4795c478872190f519ae8f23)
(k 8 5 12 0x4083ea65bb2b13250519488999a9357cc4c608a4c451941c88b065628a810bd478799aa22c19d84752a4e57a4303490d2a4e57b3513b125025657b610f29c82390c9dcd52a13e7d27ac11466d4d532d519227c4a935aa2b2bd0696a8a98ea56c223c4e4c9219836f9a9d6470108f518419d47d11f20cea174fa8b5489f20c3259657192458649f6421e489a1cd6d51061e4cb28e3e4a992b050e23b21479d54230410d0ea110e8ea3c182304f2d545898a42d550836c84326435b2327ca3b3b4795c32d130971f60841c4df27f1053e8ae4ec6d2d83ca82d5908a91527cb550e6b48921055278918ac644f6b6f920ea90e61ab192b6f92a4ea21d4735e343e8a9369f20f947a448a10e7506b46522f9c6cec54cd64c4f2079a99aa57057a99adf33527227e2621ef99dc7d2aed))))
(br 138
(k 7 5 11 0x14120d631704ecc6d24e67a8e93d8bc3c4c93e3fc2a4f71d4591d21e10f539f9466b8390f4f4132f55896b0f5589763a24aa946487da5da8b23221e1e10e4cc3e3aa3a3c4c3e91e1e66a28e3a0fe871d20f2b143cd60a20a8ecd4b1a062e0f24c8996ed1c6ec5e232b27a4660a7a90512290d6c90a3d0f8b88fa2ca31470f09ca06222746290f4ee15ab3d2329e8a32ab1d9fc868f23)
(br 84
(br 145
(k 7 5 10 0x4fc1ed0e4356c6a93d23b21b0d1c438c9bb86b242c5306c22459687c043aaee4fd0721ab62333d484484c536921474eb6120e0ae7d1acf643a3bb4506024e93265838a1e7e32eb62829523a4e93218a4cd74f665cfc839960e222cfa573dc3e8eb10c143ad6658459eccb0f60f67d254a6878787b0f6770f61de3213a7b649220d67bb4a1e7f1f)
(k 8 5 12 0x9d8eac460c5c8ea2f1f12a4fe4a43e62075174f7319e91751d8a27e5d4b5da3949545c222879f9179eb142446d969219f87b58bb4608953ba7e1ee1f1f2d83e9ed0714128f3f3d94783b143a8fa1dc751f4f651e0eed45c4c4447d4e9778c872c761e21f319e851cf6872630f13b1723a13964c76b7076290f808cb414c10ee488918287d1ac05e8b629dd933f03dac53d8883dc443dddd0f0f8f890cfc0fa8b3dac4113a3a1cf660c3c43d8235488a1c459dc2ee7d43c3cf71f1628791d25a8cd1c244758c925a3cfc862444950f3f10eb135c1ddb3b2620e6e59f82c5ca7b0e73f8889fcf4628dac90c125a5388d1d0e444c18b91d504a099223a7322e8ec54060f2b))
(br 156
(br 143
(k 7 5 13 0x6a8d53767e87cec88c4c446b29e9226591127777878b11ecaca264756288cee7f231ba0d51d4db011bab1202a34f646354dd44c9e8b1acc8e7eab9dc1427b91876b563232d3d19651a84ed488c51965b2462b6488c9bb3b4ac80ad240447b14bd8889aa744fb154627501ac92b4667b23b185344c284b13dd1c4a943359ce1e8704cd64256b2c518a2aac64651888ac68644c9ecaeaf17)
(k 8 5 12 0x9584f9190f88a1ca192387c5c2d31743e760576ea2c23b419f8e53fdbb5d1470f8981d47d1e6335d1112264ee4b1daecfc4952a23c795ec3e474720e21c0eab15dd1f172c25647d58d1cb083cd65630f91c0447458d1c232e9a39ac2c5d22c63292cfd0f9d80f2b188a1d0713547d6c9e97a28d214e8a987d51a429ea444aa1e2567a81218bd1069d1f4a086b72a55634791bb451dda4fc51dd32d8e880d0483cb62e878326232d20e28c51d4d119f851c761eb18990f07364c1d1110f7ca0f1795823e77670b180aef1713d44d0f3f56c408815088f275922423da843e87b50b2443cbe11e5f508d67958d1e46c5))
(k 8 5 12 0x6ea7e444c5bdcac76917132223b4c53d8b1163594853d2035bb1c8c89a3e5656344c47d629d9214f45888fa6602a3b1c8e8e77082bb46e8dd64ac67631656254659013abb44f6ce28464a3eb64f4c95163e1e4a3a3ac4509018fb164609182cec48c4c4a8f950ceb2303ab26764751195888cf41d5931f0ea566234791ac48f8a1958b147e46c59fa1c4a91132464a1e7b4e851e3a28e47325da1931d3b67f0719238a02285daaec3c2750e3768623280a1d962a6879f9314f47c942286ba8787c7e7626af91323ab746e91712b574fe0487c044e921888f90a188d1d0e0f2871f29d1fe952060ec59581a54620e7987a5447d175193d23e9587a644642f9e52a30436a55327508720f0503d9f475a3c85424fc83be4839e52aed03ca1c83509072cf1f4a88f9e41ec860f6f98fa86bac50875185fa1e7e10ea3c0a764673)))))
(br 145
(br 78
(br 61
(k 7 5 10 0xcaa72324f54ea3caca2a32a9854c7c64ddc64a9c32d1e22a11c44c50a11910f3923321ada8d4211e790f2852aa2c5ca23ce541eb64f6e88cb948c91953cf593330a7958c94c4356624f68af919220df25514e4f66628a812b847e26c920cab394287cd14a3b2c50a8f138a8c923e98c4c1acce6a835b550628b1f64cf46487141ac5530f)
(br 101
(k 8 5 12 0x1629eccc4a962a9127484b22142a515a9ac667192662a7173a895ac47689fbb6c6590289acb31943afc21d6219c99a0d022c499a0443d14b22c4589ae3254a8447933418512b933159035ce4a2956ac3d3e1ac33a8c2564e83409072725f8a9acd4c566c60a9accce2f3d0d5288ed1da8f36c9cea1465646d93ac424e535fa8aed1ea2862b11439e449d3d0652cd8e8e27a752c4428755f88cd4d6193946661ac3c8d7214f8267179c9ac9987fc5cd6b14788cccc8093976dbc58a3e0ea5b279192722a93332d542cb964e42944194b628b331ca404ea5b939b50ec9)
(br 53
(br 173
(k 8 5 12 0x27a7521c9699c968931da42a1e725144c8f943ce6d307126a30b1162594788151a8421e3e21c751199ea650a20eff13249d1c39622879c9192662add0a94389e93d9cd9cce0aa62ce429d61969619cda60e5bc48cf441e735947b243548ed963259e2e10e54c045fdff3983840a8d4222ef927222f3d7c9d48aac41ff39838d58c8e2996e8a713d53a2e672728f2ce45c87a9c1d93330d51453244553438264cb551152188728c649c88a90c4394633653a89311533a1c917c88cccc43887204b31d2443e71a2431d5491911e3ebe4aa75509331aa58c643abe4428e2992727c962233594cbfdbb27)
(k 7 5 10 0x12103ca9dba21f4564a427319247a2f6315216319418f913d8bac5ba7111545e7a45d3f8cafc265524286abb5455082dc7d3312614d32731aa1d5f219532856e89f0a28ca0c8ba0e48b74e228f5916ba28b18ca0c4666646642a1139466663e5199eb764f3b))
(k 6 5 11 0x20c20d52a7119ad96f27a7141c9c1ccdd43841a9ce20d55beb30102ca9e32b5cf64e5303e9432109924e4243964b10f241944dd93d0c398dd388acd8eb656443c3ed24cc4f94543d664f07))))
(br 88
(br 71
(k 8 5 12 0x1f4358be8b07513b99c1412705a29c5f228a5f126518ca140ee511a52a0ee4b04b1d672c52a82f9ad190cef942a847fa8e07ca84aa75396b63e54528e9eaa21ee1e559db74829055e88b3e87a8d451dbb3d3a86ecd45161ebd135ada765e9d45162e14595cf61ec59c841c96a120a670752f8a2830ce289eaa98a714e29df305a2c3d0a4743ab745150a21e7d51b2c8e843a3305a2cae2a374514a226511ada2c376da1c68a515173b10acb939e43c8276dd1ecf2a73a8fa144f507ac1c83a2e4ae0a5f35a4d0ac9)
(k 8 5 12 0x4aa0c9592b8bb24192cba08f632c7b4c67222f3356e4e4e52b1ee26a112b53895465064ad1508aa1df2146879cc3c9c91727508c51f433c9c2fa2e8506745cbe9ca4ea10ce3da9d934522a4ad4e416660f5538c9999ec326663e4c9369ac5390599a0d0a37472875508939d5967716e1459699a0d2a41c7b1cadd0a9839174156e20ab79fcad261ba751bb1f26610736a55431d0eee510a27b6349cac508712151d396667b4c84924ea90dd2a412b393b8c9b49456f5f098aa66639527050f641c93d0dba2de562863a4e52772a6516ff))
(br 98
(br 100
(k 8 5 12 0x8727c889023cab209e17c933989d14ff2a24164a20482c7c99827cce3e793d840c754545a3c1dc8722d0a4ccf644443dbc3d85b97c7b6ace527899118291d1277fa3b5b90a849e93d8892127c2f8d2214f61ad3e8311f8292741490c1cea0f6a741e76930773da2daa48490a0c9f7faa42d843d05391056acb46acec2b12d54a422428f9c8d4d645c45c35c4daa45c2b9da873291725ce41ac8f7f95505793a4dab213691f20a40d3c4160ea7cccf691)
(k 8 5 11 0xd51eaa988b6ac4c12ec23a95a4edda4ad3b6acf43d9fe22b1d2452610f3b35495953318fc1414ed58992b111a295d2a5ab3b9ea0a831f221e221d43aa544aaf6b695890a4435cac489edfe28a3cce4398864147525a3b877939a5169520e4151622e4e1d43ba2e7b9ca45aabf0d2438696a841656242a723b333dbfc889313a8832630728e889ee262631182850c967513b9f9ee42d5549450779dcc447a762fe4aa2da482844d031722ad52d94522f1f439e5f222e3e4ea90a3ca98adc9c56cd63dd4e268104248488c4e765152b8b93b0b6f927e7b3ab5672a1))
(br 83
(br 61
(k 7 5 10 0x791463cab42fdba28c4f4b2bf6aa646a8bf3aa8424c43cf28f5689e9e451b553213240b55331ba79509cc20c479e55a484dd106d55080eb2147ab40d6d55fa64ab151260794cab5fe0d64ec6b64a4c359134663e996aaa4889da2a67a1945e9e4a92860a285022642fd333d1061daa950cfdfe22a34afc0b33d0ce114b2555fa6435aa47aa665162a4851154a85aa85)
(k 8 5 14 0x285ab1511d9f9454fe2b050509222663ad58ac84398735f8206867323d92122591f28f41cf48f90750e0a445439e83a8809b4509ba3752a75489dc2448f9b49eb74ea9313d4887550a0daa5b0754a91d121304eb3b8285eb05063e43e67b3b6e875273214154213d9db74a164820e0aa106d257055e94285069878ea950dd4a9514ccafc3d1d142c90f98acae0a3b4489053aa5436b267a8f0ce648a1518bdac8833267a81a28910bd42a641d52216c7aa7a3d473394cb749397e898c190a8447891265bac904358e7b2b7f93922a9922a22a16e7a990e6953a842a64909d522dd1024753244c7ac8490b74eaa12422667a1533d99b248a850a66420aa759e8899261f2b1523b622245821223e4249a4ea9520a11e7a996e963242555081dcda9927a44e72911da3b60ea964cedaa6b))
(br 118
(k 8 5 12 0x1aa8b09116993b567b3b0cb4f89523d1f56849bfe3305116438c14f92a48465a7c95a385ea4442a54242912c89542d1cd624f3b49a0c49823269a6b54107333a83c9d5fecb4aafc9392121e8e28f1515a44e8f272386acecd610e6b2772728c3a90ebf20e9388543c4df249c93c4c82a3c93a3eff22a075908759fd1d0a27c90cee4ed58ca8482905458414ee8b1ec5152141516574790520a8b11683a1526102ad121939f4354e66b20a484ea6d03295e4e485271acfa855087fc6450a4f134848986b4851e4843a8d7136acec9e842c4e8a870ae4590710a6b47c1522c90751ed164467a277278291f10a6924c50c3595e4e16e0e8b105839edfe0ee8b09550842a84f607b9e87b326426945d342454219319484d6284772674f3a9074992141c773dcedaaa9)
(k 8 5 13 0x7595c5c45c6acecf2415ca16eff354ea44445dfef956844d2b5bbfcd54cb7444d5a58c82addaa4149ca651ec90836a8d50d647a26991278e8d548afeb60d59088f82adc17b4582c5c5f8a31f33d11f21a38831aadd5bcfe57152761027988827679ac9d5920695ea441167a0fa9e9cd9256c7b1333d916590773dcd57e9913213e99ac90695025693dde42c907b2cafd321162724335afd2224f592b31f20cbf4a9d4338955b921132738384aadd079988b242c993a4dab01))))))
(br 157
(br 135
(br 78
(k 7 5 11 0x1171f3454c47c91f3b4e53dc4c419ba0f2573dcf41ecdd2b87107553a3e204d6659e52a14e6b23ea99ee27391350796aa1cb176843a0c21c8f9a9931f23eb12c25150aab86b47cf5f2354465aaa285b4ac7c3268a465ab3d2c5bb27059284ae0a176c4c43ac4f60b193bb60e16250c4662a9)
(k 8 5 15 0x27c76aa46ecf447ca4c1d422154f0523a4f5f2545019a89ebe622951f23b464be476b064e3b431626f99c8f91f31318b3d429394f493bb449c41cf68550ac6a681162254c51bab1359171bb490b193d66c21a4dd292851826e91f526a727228dd1ba910ed2b9e4051df2c52aa84a2962dd35c9c5692a1d4a3c9d1112b3da2a0228450d15da1426b12a3ccf58a7318a5894220aa135a150e10b3d404c50d63d8b2b116242901315228322e18e4edd3886b1227518a1ed0e21ea6215224d5456ecf483942768a11434553883c764e42c1422e4e5150ab164a3c244c98fa0219327106a97682d9d50112747cf2ed4a92d4c4c947c325423e64e2631f54b160a23f6527223f397c91f98b147c896a86321ac5f4744fe831954bb62629c911235d12262993271da1da8354b042a48553cc44a92242b767ad5))
(br 65
(k 8 5 14 0x4f622828852056230602b722223d62829054467aa7119588c9628c11ec2a6633d0c942b14395525b8458a09ed52c911654c667eed6a84265a1432d10b193da9d3b130a78c88f3160a1caa2c16661dc354b18ca0a23ccb38911495630ef33c0a14505470ef3364ce5f2284a91ab01609112744e89d429633d1ca35442a3e7a1d43544e714e89d58ccdbb1716226274c66c6404215636353842a4a2162f33a993312b012c41ed42285aaa73bc1c4066a2859220aa1769194d482bb47c9bac9b98ed1f2c920258c6483a3224c9576d4d0232442bb4a2864ac60220b4576c1c8889ebb65a4f60a1928bb98eda993d1d305b0be49ea022430576b0482a7a28a8b58b751e1623b60e3b53d96b242c5da214b1267537cc642ca66588a2a333328b3d7c91988b753b27)
(k 8 5 13 0x1d31d1929319327116648b13560b33075398c518a58a2e4e07799d3458a754227465ccc4f4e618a58a3d172764be427d263e4b7122c56a89d089a063ac524eed1f249daa2de3e49c89b55db190b76ac154220f3920f270b749d034523a45e923b890c05322dc8387f3bbb41dd0720b152220a41e26c5508750da990777c89a9de0e9153b5489a2e4cc99aa60e162f941e4e9d64847d2a93095132c911f3ba454ed52921cb339c8b14989ed0d920e7274f4538f71f7ca75ba5b20a6e840cf5397c86491d1f2c97688562b54292c93b5529d89921304f91da3056f0513a6ab242de0add2a68285b6494e41482b04dd5bcce3f5f)))
(br 149
(br 95
(br 78
(k 8 5 13 0x14537449922a3145a886362c1c499070ca6d438929450620e870e29339c74438733566210f0f62be42154624c42a8c2850a73ad9018cc44244fe839071628a8bda195d264e49cd0d0764884d144ccb51922a4242ca652d3fa325d20ec98e86e99c486ab0716222edd1395ec1eab45465fe4644b64e43e633d21ec523215ca349c55f229c671261f4854ca8c338e629d467f20319889ac9399220f274563a8884563a7f22a146623191118d0e8358887c54ff1528cc74eacb)
(k 8 5 13 0x671ed525ec7432d094abe41e5014acd4828bd1ba7920a694aa4c23ac550b24489051f3194c891545312844c8996e927839ac4e532509ca7b06b3a87b2626ea15322452b3d07526a88a141d5f2915087ca4c6ecd533155388ac74a0a46021a4339ac790f63c92734a2c82a4e8aa721ec93c1d92911f227b271f33921a546485ecfd1588a158ad51ba4c60e132bd1215554106d489326793c1c4cb74d63d86b2a43d9bab1a6439a567a32c4c99c7cac73d2825048b93939496a61ac82c86622268bce5bb3358883a44931ec3d8691ed220ca9105183a1527650c942511508a0a13074a9cd8aff))
(br 65
(br 130
(k 7 5 9 0x23c72b5449d42174eaff27e3e6a6c51ca3e4324cb7ca16a63743a50a6ed95feb112257d530b79fbfe122146722e27ea95bbfd6211e3764aff10a54b547353cf45396e4f49aa3a3a549b18f9a2c5c3f86b88874a1527534788b142dd0a949a15ab15)
(k 8 5 12 0x3550b191d244519479fc0c93db966632511222d515239612ff908f944545152d51fe6ab746a87b548888793fdf28f56b267aa7111272d53267b0123a88854cdb111022668754c6aa2240a567af98788eccc84a22475113dcfc7487944e123a4ff4286aa1542f964b1410ec93d96b5851711d8c87fcfd926eb966624e24e7da6b24395931d22b119083dbe449d317ccd43e62f1109cd0c9c965aa25b277cb747f9274467e44492c5ca8d55ba117a2c9df2c99ea740fa5bd4df24e488be62e24ef922e751f27d14549df2856491711742d4e3254c9cc5c8b92af91458b8a29b64ec9465022668127a4cc439e4fb3503e9e66a7cc5c45cff11088cfd07aab243267a4f5277c88722a7ca726788b743e66649c93c7493c5e8b194e83696e7506999c1c938b742be51911793888a2f3d9cb75feb1))
(br 135
(k 8 5 14 0x3549ea9c1575bcf5aa23cb107d4eb55459a8b150c546a853b268632562dd13599862d4c4394554d62b79e862b5462a2e47ea68127a163538fcd64e1499388f43a043588f58adca298a478b11ad6f1714528a874783f93a47d0f693ecd62a10ed50d64f4e61498fc9cf29d6e8c50814d51f4e98b2709ad4e931522a2a715408af8872562b354ec4c98847c9c8716140c5e8a042d9667451452766647cfb354e6a6b15089d1539cb14ab8abb141029d62d4e733d13922f45509392151e28b3d49d3ab164be49faa65264e808992a64a982a129223cfe49c3d9fc4fa2e6b4e94e798a8a947c8f0d3171279a9398ad4d6227e8745c4fd0e8bb544553a3e562649bb539ec44454c9538b1162a9cf443c5454e2b112851e2a5414444f622c911f549413c93d64b15ab05)
(k 8 5 11 0x162a6bfc535f31f145939833d01d4e7534988f9ac54275f2474899620cf4d4ebe6321cc3ab543aac49081e63a8f22e9ac582a844e890a3a82b144eac51e20a34942c5274e6535054989310512e668f28a6aa2c44e8244e9b3920a3a4a9c14a16293a737cb242ddf260aba3055216f1d16e49b562a3e4519627f8999136ac55f31918a58862aa42dd8a738f93516ed58ac154213b3d4e5921927327255ca782b54bbbfdbb5f))))
(br 137
(br 69
(k 8 5 13 0x14376ab43896e8ca0c3e92d62927042c561e8776a841edda1428508f277cb243747d20ed62fd260a96489e966322dc51a328787ccc5f915232874d61e64c9cab8e5262b799854b2454dee7f5f14207b4391d20d52598c8549278ca1e1e24ef9648bfadd1dda20e87ccc41d0e2bc9c488a96491d4e493be61e5921e1ed9207b64c868e27a98a8f0f7c88388a158ad517e0836a97f2117e1ed92ed0c9464953a8bf4cac68e1ba37454b267b5f8f82c5ba830a976a8e4e60ebf28e152c95bd7c2f75f1bac95ba0f05999210ee5b20e7eff)
(k 8 5 12 0x54c64354ff4cce47f8ff9cb747f862c5e0e2a67fa6672c9099aa63a6e91d64d7c7f8c9414a3c8448c7e7a09d3768e5d9889edcca6898ac5158c877535ba83132315aabf9c8773941949da6b24395523b9748c8776ece4588a17f82dd0ac94e67a1a5193746ac15ca83139989221bab14f5323b49e9ca8526262ce5aabf998bd2a6989f339085262e52629cc7c10aa350c554e28c28d0f3576b543c83b546798e82b4f250ce5f215a79285079a88accca2cd414f1f9c91f9aa62f94289c9cb1d54a761e0d554c74889ff392229ccb45889d27a2add0dd1ff1f4c95754ee608753c744385d0ba878ea22d5132ff54b24132b19c94151e623249ca64912733d1bae599899314375321434148c54768993a899988fa2458a1352ecfc62ce48887d76b2542856aafeb67b))
(br 153
(br 101
(k 7 5 13 0x3245896e2de3f3f0b11627587cc4a38a987c54326be3543aaa6bf304a3d364e13a9c8ac9cd354b64abf13ac9042a55ab1983bb464a324656223211eb164d7e3e14747ac61ef91524551923c5fa44ea2731520e8a92d22b399ab544660e811598cb253a32442a2b0f10f428834aa042fc20ea7198389cc3e2a9d58c5c21c8fa85da0f942ac45b99317098c9d0753479ab05)
(br 69
(k 7 5 10 0x11d87d7c1cca99f8bf8a883afcc92724e50b0f76919232b5c1c18ab7afc3df25ae0b4503d90b6b14747438c54745663298dad6e2fe0e43c43a8c48450a1d4617e24e0a8783dae4ed51257c87d2147558827c2da45329ac548aac5ba2d75510945547589ec9ca4a2464f075f8830955f8b78f8c9152285925d42bb48aa0e2148aaa6cab117e20ebf428989ad0720f2758dee0aff)
(k 8 5 12 0x11722f1928247e9a24ce51626a9762edd20e37483d3672c91178e87cc748ec5e3222aff6e92111f9cbe5935f20e8e8c9107439072e90764a744893227483a1592d58b89323a8a917123156ea9c8e9ba2845c54e912662a67132484ea4859222e8a975222448ad4e83077fafc2f63223264a148eaa61e394bf10554a2b0f6a8dd28a5150a106ed48c15fe0ed54c3c2a51d87b5457c98c857effbd85ec3c85131475524560e4c47c9ea8513182aa61ed5041c15da414a919249482c549641d7e8550bfc4851da6abe4763220c7ca143963aa987a74ba29c2331d53b547c8f9b38a71f2a110a9d1f247662266b2d551c3c47ebe4851fa688acf5ba29b1d5fbfe7218aad1daa913a16317a289cc75ab190997fa7a09990bfceec91fe4562e3bb748b85162b176a92132472a4c62a4414f1d0aa50c5672997fafeb67b)))
(k 6 5 12 0x1fe76851d531d3fc6ad062abf1dac90c1768b11d47f8ac1441464a0b7743882b06bf1f04a93ab126b058a88896355414c193c5c15288d1e626090526a2729d13ad5a3c5e2b0f)))))))
(br 114
(br 110
(br 127
(k 8 5 11 0x49c1492893c165252e3f45093d262a4564a9110992911222a716e29e0a50cb74acfe522dc93c142147b538a6c9e865bd2e3e1571d24a458f62ad3f13745ce4ff111394a84aa0d3936add632b0a3947aeca6ae4567e2648b0b194afc6088b49532ab25655cfc5347aab28fa74b188894d5e2b4b9cc4c9188b5881fe3ab128f134c88aa2d130f624d17055693112b131298a894c56269925205ba1a3e995388ad0d13056090920a992b208a96d331dad91d95a5412a838e9292662a2641252a48c8fa2d331d9c91592ac56f33)
(br 130
(k 8 5 11 0x4dc22d23351158ba4c0e66152932242a526652a70ada28429c4ad2764563a999491f22e516468f08aa2c4aa0e5221f2347d0d62b70995589111e999a88f0d294d0c9a89aa8b4394c7d121122666a8f1430ca999aca54ec1123090d2676899b87d07d9b8950fa8926516ab293238a83ed3d1f0f649e62b124ca594b2c64f1317e1ec58912a343887539315b8b11327d9bcaca48879eeba21e990f6a558848646b755d261ec9396c425126521e2664e49cda7353cee5311)
(k 8 5 13 0x58c9498c5c92c745591d9c848e8e43ce5151dc9ca8e53130c93090f4869622e44d2d3727221f3526f394ca763e1562ad2a58a24559394ea6443d17117a1aad124e5552744592a3eaad332b8a8a6ce429b599c853946275635590cac273594dc5ba0e573f14d45c29b394ca1e3e2ee318ab2ca6b2104e6475b438a3cd626994e92b1471503d9c53a4ac85624954f4b94c443256e28cb78e86b23c48656899ec4394d5552a69053c3eaa17e851463dd2e2652c20ca7a5d541ceab5d95a9409552ca54e4dc5188f2530f4dca2a54488f08f224a1c3cd63da953b1f055a2d2a34c562309)))
(br 85
(br 133
(br 71
(br 165
(k 7 5 12 0x18a29512a30894ddc2287257a8929d26ad1ec6122e949443e7e124945883d44a8c1093bac4752790530c869a969746a8e922b116287750d127d28e8b8696294130452917a092382d34ea1dd43252314333b91120b75439ad126d)
(br 156
(k 7 5 10 0x8148c609254f4da4b4969b6d22c496a2458a1d4627b15246c924b41466434725a465438ec5cb2a5a16337a692d11990a648c9327491990a5451875a0ac62a3b49ecb4466429960d5c649d23a6321b43592b7d24635632759e86d3a66e246b11233acf5190fe3a4920cceb57119a3866a33b8b112a448c13ac841d58a4a9b50f3f)
(k 8 5 13 0x26f4d11d5294d8293591c844ae0a2ab2ba388710e6f3f147649aa225c23860a26f11304c914a60cd6b32d035d1c3bd5e5a0d28714a77087489d67e222a507d218773f8a548cfc355222333d0c145c16af2d091b2c7d4a858c450f0f30d74246122c88723a474fa444db3744842512a5147b1a6455e9a2335770c9426682c11c2d59e84ca3b4711d28c3c12aff349351d5334112b19908ed252a51aa9112a529a49aa649a82e9854a60a260a3b44751243d2b115887f26e8b0313f888a933f3285d82c75d315)))
(br 81
(k 8 5 12 0x3049aabe1628b13e4d4fa7fa1c54409153e86d1cd134b14a3f81e82ea54c5969ad1212a3a4734497c4f1718a22411d2d608650cb114ec54fa870da09aa265f3e84736c54fe4854b4546d09f42622c54a811e863fc54815884cd1c27e8a8f66a425167f5283ece428769a3c54495d24d47ad2e2a1293843ece62a5b14a6288e7328cdc26e4d687578a8a574c144de969a81aeaf433144c9378884cce537a18ed62d2c2f9115298b351ecb51277)
(br 101
(k 8 5 12 0x13f2451710f91a5a246a0c75199e87390d1c8c93b828959091d122d51638a92d54974b0a667b57252456824d496a1e73a390f8b81b532771230e72d35a264226452873848b1c54abc5cd689829392422662a29490c5487c5c486722d35d845a66e0e6a582c252b430369fd32528912944564222b7543a75060872310e91a23151470ef578cbb52b5525a26b394389fa2b35060cb51d5489ad062b5722ab1929abce67a2d252cd494894a666b5782859095a0a2e7320b1526b39909f448905304fa0b67701f4a25b3b8950921263a779fcdc2a335ab8a584c1512e9)
(k 8 5 11 0x489f49ba5445d06a527e828839ba243a87f4481d3159a9fcfa9904d5331522a8b3e81fd4b1741b543a52b45816dd27d1d89cba42243f9f5321d27d6ac5474b048e3f12a4854a8a91312a1cd1321a394b11547512b19b88a8da9524243e464449bd352d8aa264a4743e922a52724969626a52e13178292526aad8779fc766e8905d4847d52822d4b052533f48512997489b8fa9d2649bc8c20d2a6d1320ff1508795d32733e88b9ad2a13b1725415c923a4c93f9f456a56a92d0474487d74cdc1122741c5d8343))))
(br 138
(br 145
(k 7 5 11 0x32c58c5c4aa9a32cd54e89d0cb4e9667232ca694d88983054491714daac043e9630527aa79431d64e6b4cc848285711737a18e13fe4a9127220282a1e6e0be94bd62e4f54f35a8c9087f94658cde723147d283178887a8f5a6a2317a58d50c145a332193d6c0ee6b21d962c546355119388f52ca5c3c9e89cd3696a37082eb2c8b11d9ca23211825264a88c3deb47)
(k 8 5 13 0x10509d226224d6134b24244452a2355849211fe0b2724e8b823a9d909649094701a3c3c20443a2e5904ed54b3210fa629254ed2c8e93ab11628b90f0f888c52329d2722a539328b1356d3171372929ac3d3a4dc9ca8f4b3e96996c460227535135139a5a8d3b170cb0599ba8c3d8bf51c953b11149888a322dd31d8491724e8b1d2b11966a9d41b5620dacb12d36c4432d1e74890a3e4f834495c398d53a844a8c751d251e5e2e1aa75439ac4c8990bac13a888a3c152892bba44488b4c9832711e8888f55dd31752845d4ae91467484745c88c9d33353e9fe0b2b2127f931252ff828d543d19a3852eae6ac164f13))
(br 118
(k 7 5 11 0xd50a943b04294123552c8598cb5487848a1e5ac19dc9c4dc51d1d4b9c947296e1051d1e972d888d54441ed53250a992a1e1e2c490b2c87a42c12424593a1952a48b564f2307d0431ad4a89152873d858a251e23247a94a5a42890a59494b0cb2744c8d9611f370ae7511e910eea914d938489ae9623c913aa2583050a3c4d82ff)
(br 128
(k 8 5 13 0x5a45a61f1722e908bbb060b272723146b0bfa388114d90a94d6cba59111ab3728688c5c4393d41552c1878141b0a0a994459645c88d6c3e93b1926f416aa944f4d62227d8ca5a5dc8894a6b82b064f3b14324f0521e49e2ed522e9393751e5b115291714788a2f4ba6893a232d1220d6990c28b92d93a951e0d3110d743449b44451751854c450e7d60cac45e722b34d2ab39908658a388a1c5291e276aa554659b44ea8e7317a595527aa1a4482c864e4d52d10e4f4a39bce409da6a5b11438c13d4aad362f4b16d4b62250d221ab1990c9eb617e5721c3847d9c8a987ddc9d9199c84ea8d2d1294e92943c3e4a43c7087d4b5124e53aa388d2c3d8a343e4a18a650ca9d88ac68f23)
(k 7 5 13 0x9ccac40a2f2311791c4c45c32a24d64dc98c3c9090e224d7170831ad4b276588711235a731751c2444c93a2532ff10f11d51c248e91348d32ff9292121ea0c74408f69d1461edfe6d0a322e7b4eca6221fe5068f1d74ac4848871394492b43cdc8ba8f234e844c9c9ea9709109212694a84fe3a2c69b3743d2d448a3d2cb191c451e1621dc2e995131122e051439ce57095189fc7422f2b44bfdd2c5)))))
(br 100
(br 133
(k 8 5 12 0x41adc096b74184197490a52d50d2e9a58ed20a34a0d0a9107523b136a9969d20a23f1d538ea2143b87739cdcfe990d221e992e89d89929589294859657d4b2449da9c3f86d474e648cddd22bf2126e25a6d08f96c869711039cde3a4de7211f4b90ba6b6892224ce4a4844e94487a2690a65aa26449922d521e96905484fa4fd212f9590999ccf4db295b8914cd4304ec9666b19bc8c21e674de524b5214c896ca4b14795b24623e1f290e64ccabc251e4a513052525bd3b216590f13311f0fabc641f49da0e7e29e5b132765f53a48c8ba0cd648c53c3c4793b9f93ce628647aae4725a8ba0ede51c47907170e68ca9e97216a845e7a831fe28717419cc23c369cc39a267b4b243330a7908572862867f449ce6e5740fe8939cdc24632a741cfdd2a5)
(br 127
(k 8 5 13 0x8911d6aafc4893d4491f03d2c5d2a527a8935d2c4754a13156e6e4760ae944a2c988d590862ade1211f6ad6c415520fea9988bf3a4b717e5bcdeb6458e9ec8fa7e0a953b5442ba66647ca3ccd163548b82931016cfa4199d3a2449953c841124cc869ae9089112c51326da68449ec5b6fb4d4ec46971311d4893a23c3554e5ba0e7e08f9fcdc58adc212834e932a73d929121a892117e90d454ed523a49d16e95284164e8b07d90933110d249d3f9bc95132b16223c35a648bc848ebb5aa47c58a273f1165bcce4b23)
(k 8 5 12 0xb10a9918b142c94cb14e1f4a69b51207b62c8d7e12b9ba1f1d58c44948a5a66231314d444ba4ac0b26b42c453a244cb0cb4ec444884e50f1d65887906a59969d88cfcda0a995a6b3d2744ed34958b13156e23e876593313b37a6c741625d5493710f4b2964766f2b24250d1e2c6630f24b134ec44f623c49e668310f4851e0b235ccd071711e2c49ba969d8f836885257212ca76531152c2422d225889132dda3a4ed3992b4c42566b49c8c3d9322dc91c9d2624e899f65b1106b528ca76b2c4766249c58cae7ee9948489ec98a4ee916243c45ca623231620da5891744ba6674b246589234a62245c9391c49d4a932c5d32b04b9385722e43e4e851854a76b2d1e474a90b795cfc4789149d0b230da48c93a44fb1f24e24f2b9f91f4c847c3fc3e7e993da9dab05)))
(br 95
(br 101
(k 8 5 13 0x42488ca43aaa4888a3528952663ea944a9960a12a5dc4cc959b95d4b0594a243544452996a254b0113343842c5652267299190117782c9d4aed0a98e88714a2064729888811028a8a320c9152c6421c1454a598ba1e09194a72811da83129289128708111132a1eb65991d9c45d46488938718bccd068a833899965068109140a1e475580835a2444cd4a18899990620c8a95cd6a52b68c91952c744ad1249d2b528a58ac46129d)
(k 8 5 13 0x4b487921ada741fe8949839ca41dcfa7fa254a4ad4b1fc1132984c3c44995194e9ac3287721e527f86910f0f549268b22e07a3b50a93588ed1fe43a2d523fc48e5244d4f3f1da3ea5a26eed1fe6b26e7d82a254a7b2223b4694a80d28995a5422b293591743e56a5398476132b1153b4fe3b52d44a950222f3322e10140c5e466b1358b8a751c6514a55e2a32c5e222228180cad3aa30c52c4a6ccd110650ca89958a5588589958b1d9b827e89252a59dc9c528529fd125884566ea594cae0a22429aa584a0a929ac1b5628b20a4163a29aa541521a89162c51d929ec204a1a4d8a11698c748b94a6d58cadfee9252474a70d2ff988ed117019188eba422a93a4cb21b49135c054a0b659051c6451906732c9198a88314681246466b045e46564b26b9cbfd3ad5))
(br 130
(br 68
(k 6 5 8 0x5d338a53d88710e73658870ea439cd826b0933386d438670bb3323a3390f0b9b842cda6926e5147f22f1d26a94e62532b08eac49245ccdfee9)
(br 88
(k 5 5 8 0x52c744aa966d14a295527127a76a1447d3423ddb110478ca958e89511cdae9)
(k 8 5 13 0x65927111261d49391b546aa23190a2349110fe4994632852228583fa3c24d1eb74462b091261cc918a89f0698a9fc439fe3fd0a933e88524442cba48c2421693919248592b22f0b49836c2cfe6947ab40cf0b24e93248174fe8f126859c61211747c2c4ad0b47a4cd22026b5b88b22e6b1fe931261a602718885d1cc2126947c2c808d21a4e66b65a944994e444753e8a532cad848659f4296523e87faddda6b42aa4768a76a84a9527514b3515253b548e24434c2c93842bb46d8889f15233ade8612511464954d68a7312229cb742b54d60fea5262750a3190ad438ed989331ac8793891ac9a51ec126a22e8f848912967e42c9aa4485a7c1a423a2e5645e1611747c2ce6a58a88522f0b02556f2b2670b478856ac55261cc6aa530b1263307b6aced4ee9)))
(br 140
(k 7 5 12 0x9daba94e10a599c7414e252a745cd74b6a8a988a2a196a54444a8953eb5582087b3a6f25296d5152939aa9391c049f89d44e2a25489c454a4b48f0b73a9021fe227d608abc545294f3f748b7182871095654bbc8c143a3c3488f52ba66e29ca911e9d16f2316e24ca91029ba762a5f12a478fac11d20d321196e94285b8698b9ac4fe7ae95495753c89ca62a12d94a2e6b12945eaa9da5a95ab0b)
(br 133
(k 7 5 12 0xb129c8aab4243158bb2c1174aa96128f109478894248e31454a12755b9413042755227489a5c450e0a98a9154754ab708943c45633716e2b4e18a85b89d54cf48a9122b54a956589d13a2a48934a1c27e9ba3d0e3146d5ba5423d3ab115d3e8ad1635daa95996a9622454409f48f60ca45292121e6a52c276a5a5cf41a62a60a1c13b55a586942a5652052a76969e9ad52d5)
(k 8 5 14 0x32c60a1c4453aa9034c562e22ab738423d2b11356560d539adcc19dc0480901409114ec2409595a7622658b72232b1aa95b06032922e898cb19c0db2b9498ab784e5c2948f9392b338ad4044791135cae2e7f0aca03678b91d45d154a860bb44252a5bc7444a8a23d6e2b51515ae122b1d4a91d58c5e864545bc8c43a46ed24e5b893a55971d929230734aca5ab3315258a261831735494c4e962b4569831714ad522e25ac143c4656444398d560c0676a7))))))))
(br 132
(br 110
(br 78
(br 136
(k 7 5 13 0x21f3d10f9490fa1a3eadc8421e732d73142afc8f9157092952a8c528e10a143b244486341a950a06794a9422b2944a7d466b106294455129f51aac28d569b83d4de9614b5526253cf51f879ec10b4b9285368e711932d09f518f74b52864aac1ee2e24ac943d2e3f1313d1ee1e11e790f687a142157ea5aa84294b291924f8ab90c7e4b3b)
(k 8 5 12 0x93043c7d26f91267f9f222e4ae3e937082162e7922e4ad0e286274564895a4cff27a23f452d9fec909528475516561ed450eaa292b2b8b8959db8686ad09f3243a94a56a463e19251cdc35c9e661649306752a8e26959374acbf7fc94a9955648c97f9252d34528c24cd6957c84862f5511749d15c28a84aa4c7f8f5a3e0c2fdfe185264515628c216426149b84928439ec21d7e879ad0ac910f35a4249c49cd6855f8ab4ad46a5127878613d87b5584786bb3a5513329d65307))
(br 138
(k 7 5 11 0x23abf20a8eadc1d48e4452a4454337088a866e11139a1451a557e12a50cdcb70a3254a711689889969729105125519834705d608953042c9b5471144aac5ba871311e1d416d834b7f8732ddc22dcff16e555454debf43828708e12ea5495ab43fe7a28eb7398e823e973708f3a95a1374feaec18297eff11e4dd0a1c2854a91356a4c4150a1a55a15c95a5b3744ade5333)
(br 83
(k 8 5 11 0x24c3fd7f073044e512193075f9ec608c147860c5c8bd34398c99290f45cf68f82864c952709556c5e520ad82b05ff4b24a3060a2b63a064cf61ead3062e245fe295214445092aa303aa5642ad0952f5462555a6d10ec12be444ae1d435a95ea2fd0e8594cac428afa4c4aa955a60841483b2460c8666830c90c98fb864a4f6234b1824f6230f1920ad30ccd060cb474443a9051d55a4154ac90ea52c861e7b47852afd110a5256222843aa54da8f12a2948f91f051269530ab41949588b040bd4e61f11438c1052c3ce71190a16533b)
(k 8 5 12 0x7c885828f737272a5d7c82bfc508854888ea454b3b1562454a2ac55a5672a328e7f8439574b12ba58ab9cd6435bfd7a4f493927959272ed6495bfe0ac11398791d183050959ea0aff9990f105879cc9cbfe961333a9398791d43d4a7b9d842a84a5095a1a73293fe56b71214f93d14a4f66f7515d9e8654fc161e21449ccaab8989ec3cff20a294f61428751aae571120a51a764ec8e96e4ac9591d5b453992b7f85b9848bd6c2de673b4785f9464ae22a508f3a88f888752dc7f28e729504591e0a1d49e11c2396d2a20f3b44eba1d44592b0e7075183ac7cb6959cab416416ce675569110b6ad11e20e235d08f2771d708eb394a9b4418a341d7e16f052fc96c86762fc8ba72389926520f3b0af2bab8832dc192718396e494b70f905a9dbc5f8fea99472dd473999a165293))))
(br 130
(br 86
(br 138
(k 7 5 11 0xa33dd54a198b3515595c4422d8aa29cc458489ee66ff0f6287372de1621688a8ce68f1222953e21d2627d8a1fc5b94a7522252d54544fee913321e561a616c53983dccdfe21c49d0f2b27a2dcc245c2c16f3321e56294349b434917529fe167347a0ca1a521cc830da8fab88710b30a3c858a54190e7327c51c458aa1)
(br 133
(k 7 5 12 0xc109dbe49eb06ae4b474cae7eb79cc0f33d3a9c2851824b496cf62e3e5c34b1065e8aac94bd106324fe324ea49d5df20ea8360885256c90ea62a0d4a23a9318a314e628c9532cc2a50eac13282974352982611161fc797c8239a409665a19854a1d5827312620c793a8f970a151f37142b78484a3a19ce961fca17c8932dc3fb24508c9a587512a6941a967e2949a94b4b0c21d4928f0a530a858329)
(k 8 5 13 0x13b23c3e48e49d3f64ca4608872863ca3cf630423ca449a522970f479ee7613f7fd0c1ecea8f05291e8613f3ad0dfe0f2c947cf4889931f10e29777238614fd932995a9c2e8a19851626e8b122a10e69489153a0e561a47fa429112d4792952c43d1e4ac9ec9d0619d0cdac9b4861057959cc4dd164888fcdcf23d1fe22ca130a9421e1e0e68343d3310f2934873296833d834ca4b6459b67e0ba4990e6911ea11460ea73479e5f2c5)))
(br 66
(br 94
(k 6 5 11 0x74aae19d27370e99b8a74dc1ccd60e70b29d1ec111e9bc4499833cde16e941833c44498cee95fcac2173722329988224e7118f8c12c4a7162449e51f0f)
(k 8 5 14 0x2fc4564e1f33713752ca6168322a4566e12737073538b124d6f290c29fc2d0632c8aa52a55fcac26f3fa293785842ce6a507352c46530f02ec44cb8f8cb85b24858b78a91526f0b658c10b732e67152422866f0b2e885a4c2862b55266ff4f849c7d934d21e16f0f8f887b2c0d249995130b08b28657159b8489931f0cb9bc2c2866e2961e890934194b154785ba2220d4b0f0cb52b26532d15255453c3d2a29c5b94f290ce29eaae90a53f99614e3a9cc52b2cda2445ba54ba1fc4ce16cb0fe488b74a976aa2548b9173aa94b116252a9e1e8f0b10e6e9998b70e99fcde56ff418529ac44a6e4aa1e256a724eaa732664c656ff5f93f1ccb11372e81ccda93888690dab165a95933d))
(br 94
(k 7 5 11 0x39c2c62cac890a51b58a2970b55a442b30f12ba5a67274485f085cce3a87a24e6790938f94fa54f218b2748a8c23e891374f4f28f87853c3ca31126d16210eab27e3e8a9e657112164ed0b8e8a9a5485a942aea597e6249c43a0c679fa2656e912252c55e1623f4b95a7c8b88f93c3d12117529cc4f92223d2b1510f34a9c1ae2a296abcd61626f4b1ce664a412c559766b0b09b15ba91593a2506c1)
(br 82
(br 54
(k 8 5 12 0x652ac3f8c11dcb745926611d2518e949c9c1dc9122cca122a35591524e53cec8894f2b146304c24762b0b478831468b1223fd6e3fdd2c509e74a9c51a5255c2ef64719226f2713c49e663a6171541841a3a649ec49a2d2b7f8349463fc38c967ac5296519830b55974629154f492c3cc9a59170e953c748bb244f4a788c3e7644423ca315e6e5bb145fa4c88982a795853a0c22e699eba49bb04a313d41ade167303b892ab4a86326645473abcf4774783ba0c4a8c9475161173d95bfd62cb)
(k 8 5 12 0x3fc540c30b10715aa85bccdfe9f32474895398891d2915f99232c8883d48a3c4a8917fafc454a716e64a56ff48a0c44592112a9306565188fb2d2715785c5e1e4dc74c5452dd211e579bc2d22ab2ecf4285962dd2222a1cd4e83608ab2446099630522651254781ce168f609a44dd0f23e225b83997f2b0a985c3d96891e841a54931468f92b8a9946492548a3c32c92c2e6e2a51f87854a24c111260c7c45c54feab2ecb44483ba54ba08bd5d568f1161eac40f556896582168932ba442d5615944ba4cb4d17e112cb328bf7f8893a5565d5490b20c85953250ba1468b0425d8aba5231d))
(br 98
(k 8 5 12 0xa12444187fcad2db0a244b5291e8ff4a9b4648952e93796cc48e88ea2423d06952ec543a9121c4a12e8448f5222544f08395d6420c8995a4c1cd2795bfcda257270893999c9121e489b5462573f2561ed2c1b512735bc941524952a3fd226daa87111e1574faac8f3fa244a89bcd447adc7b2d08f348ce4fcff5f8734fc4b52a8f0b79ebfd066d958254f30b16b499943f9222aaa9cccf28f2ac4a84795689ac9495b8832ac2aa79999edff3f8eba422d0f4482ad132b1927b5494b4fc22d4b1171507a5b9173f9594b4fe1e83324da2a4950ab26f3f455062dca7878a1649b65b11)
(k 8 5 13 0x5bcf41d32b49cb46587f9e64a20cab53424556a6d74ba32c911564dc88aae7f2b2226596f0f9688fcec106e99bc2c748a3ac851a4ce67fccc0ba835b92b16f1f42c1230b55d65d33f8ea243a92d4894652d6e21759106b716e859e596f907f3a94e7f8834988388927126a714f11245464fc3fcd291049a3e168374843aac7fac4418f9acc2d960a5d56664fe56ff0833088349a3d6e6d0da29a755387516f2921e43e7b3741b04749561cc5bc2c32b2c88aae5a2ac444fe489828315630409d1e609fd074d0ff3f8b716e39ba66610e8f2de164a4e9489b6aa4a49b91108b223372ea0d1e1751155cf44991155851a4cb72224996f579bcb65620cab0a1d348799aaf37044976aeff16223cf21222451e832eadc4195622d2632d2b26f0b5bba63b15))))))
(br 100
(br 98
(br 131
(k 7 5 9 0x949219b9372266992ab44dd0e1ad1e485373d839afc879ac7b42887cad3b2ae4a9d04e95a799092215d3dc8428642739b887244489ec23e1eb19dc74898a3cdd1d45e5644c8e86d216524eafe761b452a3d572d)
(k 8 5 13 0xa5474216ab2790a5d01450ef94287324c3dcec4cdf2873ca749a9fe2a44e9c25d0e6798e8e13fd293691d528e1242ff2944ecd2276968988f26e8526652cfe9d43be64a44c959fc85a5a6d0e2898998ada2f339e885c5e968f0fe9d8959750e9d3cbe672ad2529592b8e894ccdfe3fc8592b9eca5393685d0e645e726d988ad0a2cf6668501762ead3c8ad428da06d95a1ce7397cadc2b52d3e5424844eedf3d2429f95a1ae5b4b12d34a2d4a0875693721cba7b548498730e737549370773da2c3093f35a3d4b3d15212b54cf42ae4244d53659f92b2cb13077398f66b52cb4da1fea9137499b48987b11ef943ab43684ac69b29b4899ee7f2d428873e430811cc2a59090f0db2b43a3c28843c4c3fa6e1ae1f3d7ca1443925028cfcdb3d10620cab9fc86562af390ce4950f4b899ed3b11))
(k 8 5 12 0x24eb1039a9e762ad0f10f2ae1721093cdd0f9dac51f1125222e8f5892945c94c84e62447b13a4991eb19dc1c22cda11e6d99826f5b1ee428f1179da1624aa949e66834e8464d69d03b994c256e4e8f22d62cb0f6554399ec87c1cca29c4993d4a44ca70eb4d14e2435549c1c8987b0f73b8fa1685085a3cea0ea7b539e44f5fe1e62204f43b2c99bfd13a68ff8391311f439fdf29d92ab424e5a41c65a2c2233d2ea3cc20e28f44c24e270711780b2cda20d1315b83ccc65845e669ea3c50cdcbab127a126bf11eb19b83596e6d14b2d94c2d0af5))
(br 85
(br 98
(br 150
(k 7 5 10 0x4e50b4748eba68e0f61e547390958bba66abd11d42d4608fa38aba7ccb2b74b84168a3369421ed3a1ec21e8e51a54a3843d1d2a3d91e895e8518951ed066d34c44ac94651d17838479470f08e113173da0e22a5)
(k 8 5 13 0x273170a9459072b13a28e1621c4450f0795cfc4e9218e91d51c9c5e88a835a75131712792c054622cbd74d2c7087f8a3709e64a2c4a5748a52aa1fcf6a9888ff0baa50a585a8c7fa76a3c1c14752a0ca3928a5224528f68388cf4da095ba512202a34ada4479466d216748a39c893a968f28e56795e8871123dc1c1c53e21c496227f4043f8e69f95a8d3a117212af3b2a69d92117f574ee227b0a1908878887f8bb253ca3c3b89ed6ce23c8254bb1512aa5aa877045a94b32b9fba421e7e24a7f938a514a8b0778aa7c5288943cfe16a38ecdc13e9d4491d4389d087c1c768e14b0b28f070658e8224951ecf4db114787f04fa253aa3c1c2f483a4a9d9a9070bcba17a651b49d88a1d470f))
(br 94
(k 8 5 12 0x4750f2032d21e8990148ce42dc5427235a0d3b112564e6020ca19622593f88b8ba9d42d2227cee45d2708cc1d220d69f3c89f39a752aa3102294454fe9141847e1e4c525a5a26651578590b35cb423f1796a4512c1089809622c4809634b1e83694a7f2c49aa4a7ca2e2c6234b8a94b23292860c9e7a306970114b26e83889274f47c9d64ab19d92d1470f2320ea910752f9e49693e7246441cb48ca5b3f8acf4489154d452c050f10618c8735d1e4a45c2466a2327540a1d821fd0f88d2e168f11d9688f29451c8f09eb064a8ed5e6e898588ea5562e9)
(br 82
(k 8 5 11 0x7f19689075459744192513ccb3a8a1cf40d725479470b809b420c85c3e221070b2561ae1e50e97176584b4d72983a744952225a7f8a31d34785a443a8e9489fcba32d0114628d1e7f3691322280885a0d7ecb2023f9220a2730f69140512a34ec548791711327ad8e94b50f28e3e051a565a244a311e245d27f9bc5445a4b0115590820596bf2ab213988922a914fd2751a765649d0721e74c7c5fa43019d887a6f1125a4650f8b9151dc8fa24bf9bb2c3f91548ba42253a1deba123578aa8e171d)
(k 8 5 11 0x44d11041ac57e1558ebfc8ea9b354467a4d493bfc9393e9cc448fc5c9c892cde232ba5b2c7c89bcf5024acafcde3a2325fa04359ed2245d134f9192328712d2850e919f825b11a3cac4fc2c65a2244442cba7ca4542870509f2bf9c84aa7e2317a5892c4492be5011022866f1d06b284ba92a44328fe223259684091d2a9f93a8c659022e8713e47c99675369312974325b072522266a4c515143352c5470b13e21e724e60ef92960a350cac5087b41d2e6e06598aa51f10f0b87c453af5))))
(br 95
(br 78
(k 8 5 13 0x5ac338671ed5c12524b5541d2cce9084499e1f0b044c5c53c2d0649521087319fe5619c892961e6b1018b91921e7312224526c59d84487349b165612162d6caa8bd41c5c253152b68bcb50f959333142f58b119d9ad0b07133408455033927291474d61cc1cd7b3918a126c59c8a192be439a5a45eaa081339cd2792c74339370a14099eb7112723147cc55393f892af48ac742ab159cc5e8a296f9273171fe526b9587f56c6b031c540d62a489ac7a99d02a707f4c57a52df31715f4089322a818bca48a91914a225031533cde16a324e24f334193d49d2b1279da8628e4b2909e95d1215d1740ccce621e20c8092998a048790a41a966717099a1f839888ba0d4b0b7a92b216889114391142c7f8ba6b41ac49690a224e645d0b27b3341a962acb)
(br 94
(k 8 5 12 0x8925a225c26121e528654cd261ad22810ca96832a9c45527371072d13194c3d121159ba4cf31107b28a8c9ac9b892cb6726540843c4a6632b408c542cf24b4a89348a8c29442cca814991d4d5454b4a729512e90ff8390f889d21cc32a1c3992251cdd8a43c8c90f2b20f3b20f170a39ca1f1112562a76272a6ccd0f8b90f024964a362cae2337095a4e2241c24ce65a1079ba4ca332ca4f620f293fc21e0e9129a7f9178c90720f299dce48c8a34b48a1b46543cacd652ca1cdc4494b94c3c99895a966ee906594a8e1685)
(k 8 5 13 0x22287a84284bab1196204a72c61e80a54658659961652d550cb85c06523e442e4b291d23a5118bcf4508cb446532d0e985874c2ccbaa8ff80d362a1461dd96951460b27374a4c35a0e1fdd21ae5a32d2aa91338a885c9652918ea9483a6a4adf243e220ca512963a49483cec83be455656294e108587cee5b110a125452aa65614ae924f079dc74224508368969174b841fe22a596845a770708b54922e914aa38e9966e44c498a934a14112a5968718e93b4b51d39c1c8e87c9b6560daa532a8e524a426aa52571774cf48392249d339bc75fec5)))
(br 80
(br 78
(k 8 5 14 0x9c99c4ae730f20e879ec329332d85b87887a1c95a3287a8cf6e12164961eb1032d0651a6b378a9353d62e41d0f10651828e6acba5c55c220ef5095bd60e28e959464b3715a20d074a88ad6cf72d7c8951339aa2b2d0654d51520e0f68f56b143dad9154acdcacc663a5d20e49c7b51885c664a4b5172264a6160b3379590b45e1ea37a9130b68595b7c85b43896ce626ad10b44e72297459ba32464b244d5aa38aa049098a1f2ad10b32d063dac62a475158cbfc6290b8e91310f0b5690b256a3256c51f210f152e8859471540ab69642cc512b154190b1cc9514533a8c18d1e06d4ac2d06b111d858b641c2ec555a4a93ba2a1c4ad620e123a5d628872062aadad858c5456cee8a7b9b831677450e651c6590f0b41a561f11)
(k 8 5 12 0x4a4588a4cce8f4d46489cb4222a79090b2c4918c874a24125334791620d111972736ac66e29c85c84888cb93ac61f1d162095a3ac5f22c460d1c28d12acce6163e50b0b723d2a28d13373685d10794a04949079aa949492956d4a8996bd454a32609218e8f921d138aab49d9477c85bca547095a964b59858e14445150e22327519a48ba4e21ca38583cd2c7ca8e573512b22e21e225d29697155690b44420f21ae9111ed6c484a3a2aa3958b10733da2a5ba8e674527e4ae0e4ee2212c83d75394556e51a563a47c38452ca617250a5948698884ad432530bae9a48894b459aab421e8a486764a6171d8784ad46899b4548a39aab41156e256ad439375642b4d30b0da1686d2b4d27351b8444441ca4da4ac95d2cd643e2645d2522e20cdb1108ea3ceeb74aa965ac5))
(br 135
(br 60
(k 8 5 10 0x814ec44458957c92127aa79da171d22e4a87f45d621962168196a5417485cd50e4ae0e9d7c89514e8fa162972b51e2e9d88bd48b9251b44ec1dc2216a30bab741e3a19c4acce8723a4ae6a22e8f3aab41762eb715a4eca751d334792b4ec1df2c514e3e55a56462a0ef926256c5c53a3f1195888cf51f18a5b9d883a3c4451eb103d13a650f995bd51e20f331ea8127b11a2a9c7c93b8e93b88c7cf6089a592c7cab426b25989477ca8ca18571eaf9abc4616bd)
(k 8 5 14 0x121152b11295ba230b0ea4388cc2ca74084450ea70ea29c7560c2c4a6171d47ab44de16254a521625442ac62e2c47ca540e66d2162ea528a3c1ceaa819e90b047d6616a527a2555785be65af50f6898569cca590b928a742e5a81a194b2c410289609633712a444c106785c94cb29988369d41447585a549b91185ac51ebd14e21d5a0d2a55b852ab4ca2f45692d4ac443696e8b85ea161aca5c2cda9588cc456858a148ba5622f912a49cd64946b48a951ec51622c4bba32466bb3d52a3a0f71d3e55a25495bd447b851d838295359b81ae7aa58bbd449d4b1d658a5b147b2624c58a162296972595ca410e3162e6b22ea7958f923a1ae5aa59dcf432d120cf4b058d2e6e3d9892d7c8cb05ed2d1e7f52c2e229d))
(k 7 5 10 0x65c2c83a16e11fe1d3573fe2a20307708329d27b8eab455616137a6c2e2a3fc32ac4950ca4fcff85ba454a4445d276592742c5555293c95629d8ea949587493342a4f079d8a520f33083cce8b358b8569274f51e74cec74cae3a7f892922306d29ea3c6088524d4ae90e952bfe16bd))))))))
(br 135
(br 118
(br 85
(k 7 5 12 0xd60a635a25520fa489e42947d88c541647544aa6428987d20a89044aa60b0b9b91314c6b07da28d628675829699ca468f9395c4547d48875449771b8949298ac4e8f0711f55435c2e72419520c279252655088f2028f88abd545a189c8db1f4886d47a257a282a9106478a2a25533d11e45529509842b8a935847cca4fa2a8920aa929c9cea14593a2a3a94689106a107550aa4fa87)
(br 148
(k 7 5 11 0x35447c143087d9d87da5a1c88893c8c83907a4c4d1614f11a589116e5396c9c9ab2112254a1e766b22a13b93d64329466b13b93a3d1211e6742882c8c99a8f1306b53cee0edd20a243230d553a9228c89abc4e2a105522b22164e8714993c8c9089f4393329327bdc4d165e4a321c88a6e65a58a78ec83057a7a43130939d454a160a909ac5d4ea0faa92162223e5660e6b93a1e76a1)
(k 8 5 13 0x7b4ec564a192a3f0b17745a4e1426120f27aca1c8f843cee4f050912d832a466e4ee8a244428f7455390b49ca9a4f1326e3d853a44a533d2d068110a244489e4fa3e54b42c1528b1166b5b94f5f1ea3d48e3585bcf45bd2d3e7510a20e6b54896a1490ce5233b122874190b14b93a5af910a5052d7c94b14f0b31d7ca0893d2d41898a59e64a49e427508589896aa6433b24e4b4c211727ac8456426914e35a14909d55244c99d2c96c2c42a4f3b7ca1d42d5121919219c8a30579bc14af92782c8d16272439373ccf5050ea9b8872b50759858828452a9ac484ea891371ab212860ea899bc14ae2460eaa144a1c524932154c48646d535c9c6ea5a2264e10a8328a7990ce6768f)))
(br 110
(k 7 5 10 0x4444791194c149b89485bd651f4b28a4ec9499488a3eb327829114140d6a12bca48288b20b33a5a3e2a8912321e0a48c9881ec8e97053d898893cf50e90c16762649c90a4e5154cc8c24f59829392be7aa66474b20a3d89cc8ebe2562e45d3522a9ec450f2b1272660b3b6a9274848a9332221d64f3b2b8572772743c1652a7)
(br 130
(k 8 5 12 0x49c6905d56aa4939527523e23f595ea2435887216a5106ad50ca4a59273587f1ae1629c455226b0a714e9693d48974d6854184190b231597c8855497542d50b73aa4e16e6b29c6114b271f253a15064a49514a42a9c4a90a791326a94a32c89429b65a52c34a14429fc3d853a2a7b449e57a0439432b93be44b4d365252858484f27b53c8d5a8f22a1767a23c244e3270da8a88323e17170719385d3fcb54a106910fe053a1a7e3e0962bc9d1547a257aab)
(br 106
(k 7 5 12 0x6b07953e9683093dac1e52252d5cfb131524886b047be62e954185ecb423ebd20d2a610ba47e5aa9122244fb153c823d063ccf41e57a28662f53ac2c909354388a9557a23c0ecd611f2b8a9679cbe49c952f59e821df31f227151f33b10e90c2d42a71460fe913c8a31350473fd2d2a835e83ec5435a443a919308750d62d9ca545e85721cfaab0a5d0d2a4446b3e9e67b01)
(k 8 5 12 0x8ca3c45d46ab0859d43aa1d1e27ca2a3cf2ad11e0ea8f9484a4fe8f4a893c948acb493a2a9128d56bd106558214f28f538488918f852a9d0681087296795e891d2c888a1b2cae4e8f1462957aab8abe4808bd888296b32d09512a83a5af6161017c90a2154a8307521df2264f27d1154c865c550726f397ccb41fd2a24a7507ccad4e1131185ce4a5a1614e4ce8f3914f237cc54f2bd4788b91795a54368a30ea959bc2c23d7a45caba2f531e84e5f26b3aa9c2f62209544cde1622623c3cd1696bd53a0d02202132579e88f93d85a257b390529f622a905d3f8f9968297174cd0c3f90e54d5726f632bc442b95752be43f9577ccb4fa21c791027f0fe42d232c6a5c44f2895ec5556f5)))))
(br 110
(k 8 5 13 0x1174495626e9f518a3284399fc1f4bd1421f5165d44aae5711156768d5055a26232b9081128b28eab94bb6270712328aad99919252ad12394d551624e731173f84a9fc8fa24ca6aa7c1fc22e874594ab491a3291a5858d1323558a70ce6ac64ab957a188b50a2610e8ba288b98ca657050f64652255844a7c4e62e0ea3b96d4e911326aa869889f17a6adc456cd6924c4ad05b4acde520752daf4448753fa64244ea6a93126e917689950e6a799ccce9627c5e6ae338a5d5e52a383ea66992961f4eebd9ca24506725cc0b67533d2cabab9fe26ff)
(br 85
(k 8 5 11 0x1210ff3f90151d3422d21405120b2993fc4421cea3fcfef90919e90507d9087d23d460cb2d489ae0220c20a91419744d50628e027d3fa942e88c8939ae467d8087d4144891e28d31464fb0b3fb5423d221233fd2735a460207995a3c82acaa5089bfdf23e60a913f8ab9e5130fe8f40455c22d153e1ad2b94c1512bd0790ba875093114b3ca0b45089c96867f5e92344c89905939fc5290b49cfb214188710e7f2ae8392324e1ee967fa3c4c2245068aa94fc1452c45bfd393b94793c84ea41c8291383d4c2264b6169f9ae0ea31217f86b0d6a151c1ae9755949637cc9d22ed)
(br 80
(k 8 5 14 0x1337abfc16cc27d0b6899292ae47dfe0aad1fe3fcfa1327d88a244e6662942169152ca49892395882ccd0620af948b565aa713125313998e944d063a4d513344e0f29488242ad7faa49990b47ba4196afa1e660aead89ca60a1d31f12982bfc8290521e0ead93120aff3d83d8912dbfe963fc94c14e9a98485295692948c1494be482a96ff0a9ca60acb93ccc88c2e6e29ca31fe949945391fa3b5493828e16d5a3c4cbc8aad0c99cde53051119b893bfe92075a4b54f5a3c8646ed)
(k 8 5 12 0x4a54b0b10b4a8953f854d2952a9d02296bd0d6294ff274793342c2d8ff4b2ae3ec4daaf9047be57a354ea28a958087f1accb098d04bd7fa249b9fe954f896a547caf423df2d5488a726665bb42169f768889fc48c64244ba76ba4cb3712a1db4524516ff12b42d4e3a8f991a3d5a2b456c2c7684f9274aa2442dda216ed0ee5d9a9fdd33715a4cc3ac2c8920e22f4b9993185a54b60d6a507ccae4e952244ad0b45dd2853f9cc1e52b53845cacfe1fd7a41dda32c1fce63b596859887f1222f6674b07f458a717a7f7ccac76b2e4e8f07ca9d224ac91a3c1a54e3e5226b42b550705)))))))))
(br 101
(br 133
(br 120
(br 106
(k 8 5 13 0x1070a39192383a6455a0e911425690e15a2fcff4ccdc878a8ab12a5b1571ba98870aba390f150c62655615a95838ab43d4ce613b18cfa4d54307418991f24caac87519fc9895a7c84acfc8343891ca43dcc44dd3255e521336398c560a22b0f07d4aa0d7e4549dbe43dcdc2dd364c52a4545ba6caba569e730fa4790f156435d52a830f623d6e0d6434884d9456b239e9d44566e2fd21838399ff1526f232b843e2a91923066175462666b313bd1c2fe760aac6d06bfa992191c1d5648c41d5c48e1e47cce7928e8382d9de8641e472117b4191525247531879538ca0e6ee93d8750f7532423da0c25a20e631983d8d0e9d)
(br 100
(k 8 5 12 0x1fc18cfebf0d6264911fe621fc83448630f2244d62d3052ec3e473d1073f8ea23b0f21e7f4c90f122835f84a4ea7b099244eb23035ce61e9b82bc3ce6899e9f4838911065d2427acb49c9ea43c660e92ba0e99399f51241c16f299f89191cf4eae50898e9473e8f916e829d2894d8893a4359073d48ad48e827cfa7c9fe0aad09c85d90ad63a2249f93991d1c9f894c3c4dcf73f8eba44181d31d558f67348e8e83c85ca9d)
(k 8 5 13 0x1fcfb3d26eb1a0e1f42865a214fa83ab92948c7f56c14ab89e9d53212a20d0f1d5a844cf4b1a375112a9920e438a3d0d7e1075721e7a757a9f221e992124768e9193b83b94a190e8386b0d639a648aba68e951071366911e813f883a8e43e466921241cfa8144ad4a389ac54770a4c5686918893bd861e22b4322aa69748390794a3e7d22b1dab9d60aab056a42d92d84a96e1e2548ead4ad8d90f1560b70f3a8428ab4ac3c4747547ad4d73d09555c845a82ea264227a952b4254aec75134387c14862d5371ca7c8e94863a1318e9d60aa10757295a990757288ea2420a898ea856a4f50510ed956d3ce62d44095ad90283612e90a54c1498ba52a12a34c756a8916a568958e891a2a456ae9522aad112b59e82566222646095aec8c255519ecc6870f011295a1c762b57829d506b7)))
(br 138
(br 85
(br 81
(k 8 5 14 0x1ca7f182444da8351c0e29d418f93ea7c255ca3960a87a361f472c2496c744163a41496cfdca53e1ea5105a1bb6ee50ca7a86ed4f8e52126ca549d9b88298c295dad909d112597093d2ae5259387d0c9ba0ae98eb968e77048931969f5da1058ed1d2b23b3f72c1c3567a19352c7472a6b09828f554e82554ed0a18ea82aad0e362624753152d6c0e98ee4c52d6cef4387c5c14a4c64a5091e8e294a105ab666b3107d276e23e49d296ef091b26a93a591f24e9aa9125a2aa514653a1f48cb56a22832150b967e87)
(br 145
(k 6 5 8 0x449ed370d625491728e590844c760ab71c23b84d9f48f1ea479dec64f66e631b2142d9414955b83850f4724a2a5ca2d436a95b2b7b18474bf6ccde3683)
(br 65
(k 8 5 11 0x13e4751c72a7e08291cda5d1093aa556f430b51d2d95b8a53e4359a4e21430541c274d9749dc50adcba2d52d12d1fc84ad67b539f8770e550ade1e7311d9a9d25567a1c33d3a66e4f4eda788bbb48396f3917e96c746cd56a6444a12dc968e9abb648b9419bce4a69175f8475db372ddb355a1c6c6c94326a50e425921e70ba5472e9551b3311212c898836c86829691db34743877174d50a93a9eae523a0bab50d2728431566aa590b656f63)
(k 8 5 11 0x1574c41d3058790c3c8754783abb49d5fd8c4c8bf11d9aa64fa1f52a1f48f23cdc26b0914b1d8291d263051caa7cd447a961e3b48f8dc5c5882db95323b52a13a6ca64f61ac950ea6c8e54a9554a7709f465d22952d4667a4260a39458c7460bb4b625b1d14b1741e3618212ad95fd1ec7531d2444e93e9aa6c96120b35a186cc744ec64a3899276870f0e1878d921f47b1c84b22aa8cc241f43e97612b505ad1e62112a514a4d85d4acae123561f053a92125451c7b4c8a54a8a5385136104c93b21a7cd40eab7a1cfc224b71219a91c9ea1e8e20a891dc50a1c879362850eb7a7d8dca73))))
(br 130
(k 7 5 12 0x3545b94a548e94dc748c8e92829b8ea843589f98b045c80cb4db5869284509943489f419d6aaa59b84792a2e34da7883256ab375bc24919236a85bb55061ac2fd733160d8c5b8ed26f1970854adc52b85063b58216a7c8f64fac42d4c61b4b59b8479ec9f41a9411ea11ca83232b88a5449ce6e2e49b85d41a5686b784d5c7c95a2d4fa26454a0c3a542d51125cad63a2a436a85c21625c8b96aad6630f)
(br 95
(k 6 5 10 0x1fc3a9fed976a6426c3ea55b2284ff2e47f90695768872128da5443bfd6a099a0d0f094eac44466250b547c95b3e5aa1fef91feed6088da0ca325213a8758cce12a5)
(br 90
(k 7 5 12 0x748e9849a4919d2d907d34a327535448c43a0db23d447a6e7fc267a113370899b9ab3174a94445098ea7a23a8f354364eb231aa0f28f2e8d510921dc43e51e951aa698b847b65091ab3d3aa0d6e23b1b11bb899c4ed1c169368fe3623a2eb06a387cdc4754a15747c76824e4d587c5cc608ca0d1d9ba8c2966f331113ea3a12b3726f1d4787c8da837fb650eb1)
(k 8 5 12 0x2b4c116214b1d748b138652294e627b173849b8a58eac41f51d528948eb1d72add1e2869ba7d3a27474aa490b85aa424708a97f884b853a9f1f2255dab711e26f4d3fd354eac4b19313a65213faac269a4ac9e8e64dd1ee570a9452b56328308336851c4488cac88c753a10e6523a8f0a527d1d9bbb5b23550f2526a84c96ed591c7420ec69f8a591bfe4214d5293b090d54a63b0f0394e644d3511099d36aa257114eac4aaa221b48952b861210e7d2dc222b14e8b152c241cc94d6d4a23c734fddad98ecddd2a1)))))
(br 114
(br 85
(br 159
(k 8 5 11 0x94a3ab70a98c82246f1d465d2153099edec4392d2726d5b8e91d2d52329ca1c3a8a121c3aa54dab78ed8c2733d242d95b9391392a5372733d4863ab721c8c27489112694390909d2250f353b86d1fc274839ad022846b0fe3d36b841ac96a826d7088121d358ebb672a313d969439093d486124ad3d256d54dc111acde4e99b8e99ed4cac8995bd0e3a1dc949d228425299359f642b72a61d490bb6822944d5ab538ca1e9e73)
(k 8 5 10 0x1215749092d82b045285b96860cf4e99cd4c2de722de864f460ba49ea0b2d105a6c24969099c8b79bdcef6830a1a94ee2867796890a74d51078e9538b8c1a1bb672a318224b4728f3d919234f4958c19e87754d5caba4a21e9253452d0e0a28c54a449cde5439ed1e5a0e92850e4b513472464b496d34e648d6f6f18251e473990d8c528b79184464245dd2c90d920a754c89928c58e3ae9449354dc4ddd277132b7aea94e628e1d24ac752da1a941ad6ea19828348d530f))
(br 100
(k 7 5 10 0x4250a22e859989d224b739c3c1a62e2de7e832c66a8995bc8c47a1e26669448a12ba851733509fb1cb60e0d5a1c3c3860f3391c1420c9e424d61129fd0c51e0e5bd8ce618c52a0e7327e4ce0e8310770c8ede1dc839ec48d32ed1073da2426707418e1919ae73210399dd122ba7348452a7c4ce327b4e89babb0f04dd135d4853339a94a995f21e4e9de6e5bcfe3ae9)
(br 80
(k 8 5 11 0x9ca4a9bc749288ca96122941cd4b378eba52111e0da8f418612829b9cd0e42454a122663337829d4496c24dd0e4ce0a909214fc4ca6f5d8ebb413936953110e71914b094a89d2669688ccfc8ccccb226737849cc84ce50e4cc96a148787f10e216aeed96a3c2a65a87836d350920e91a16673782b849090f21e7e464874160e4644665b215289d10e4ce0f1925b057090720f2143c56e4274cfca489fd26b2275d35d20a13ae93daa49b93374a422552191ce63ad5)
(k 8 5 13 0xa94aa943a55236a464a41cdd2d911e4a9d54ab71d248ca5ae89514ae954b54ac9399e93d3865221ca9246956a89514a6b0d952ca420e9f21c4393b4ce0e6b70a74548549ae7a1334ec1c2153aa570b56aa1ed2312ab711721a6aa51538e94b0909bc44428eb5752b851e036a1ce6a507b4e854cf54ad574c649ba0e1d29f4488541c4fa26ba4847f569821d484a14426661d4ed5b9cd4a23cd504a9f4eab754c14529d21f48f0479b63291cf4ea08739ba411e7352883c660a759b828e3e870a39c96f23123072323a410643cece7194ea95aab5))))
(br 132
(br 130
(k 8 5 11 0x44ba66ea50a54aadca796b9ba8c3257254854cc56e3066f4308f5284fa54ad2d89ba950a252431d4c1a1854cf487a3a893044aa3a2ac8ead41263a89528a111ea564d4ce62842de3b370b6475135308f92abaf9156c110a1dd5208955cf442d4ef60ea3bc5c44adce6a5418b12baab14a2050a9f51d5c2156210ab1748a53243e562834781d50ab132572129509cc5094ac90fa2859208f54a0d4a7b1464a5069fab850a144751209542a85f2e112a1b50ab10859292d98b24428854184a95c509c2873993d24a8ed356227a852b30f47512a59b8c911e64aa44a61e224649ee6e8512a2a442885b58c33747a0c9e8528f69a29571449cd6f33)
(br 90
(k 8 5 12 0x2247d51be4879374fdfea50f91218ea95b24f51d02ca95572d0e99bc3d124fc529533588fa964b3d3aadc274d623ca590b247c896c4456be56e11992d3422656226432d528b7092a765aa564dbc80a9a7c92d14d52cf56e17436d3416f17a6bd562294b1046c21d5cc6b12366b52cf59285044d4c3e87d44a8df210e4dc9512b3d40a24035aad131d9e9d56e2a66b15735a75923e4a19460caab10620c55a8c9f3744c756339)
(k 8 5 12 0x1d47493f43c649088774a844b51243aac9ba7eff2222748f35b248d8649deae46ea626f1b1378dd0d062ac43887418e92428921d56b7324e651d742527b5f90f25445e42c9398e919c2add233cdc589d24669b1705987895968734ce32b741aa4485420ea4a92150adcc99f89528c508876c9cd4a1d4519830f0a52dd0e29642a11f2c992ab4ae93e0ea955b865024cd6af3d14a9d13d45d0a4951154cdd622049a8633e88b9ed3ab13c943058aa4fa4eca43e6721f252a8eab1b12a146a5272957ccb42a54a4a9621127351c3d56254a526a9b84f62f0fa188799ac57e2a4ad9d44a47745d2211731a450a56cab11e4189155c5d4a6b0febf11e27d0a20c850fe558c62de575d3eac592f5)))
(br 108
(br 118
(k 8 5 12 0x52ac447d565fcb45295b2117e24556a31111622dcdb559b9553a63211e5fc942cc666625523908a11569596a0c295064dd1999888a6f2d17f338e91d1318ca3c559234ac8458c41ced56146ab52cb4c35d11b528aaa3b3314a8ecb44754a47666e923a2963321508b74742aaaed65072d14a21d1d41c855673074a053a4a96e47498a55620cb211d3371061228951cb5231d4418da8b88ba0e4211221d22184309124541d665a955587521c0cb351d53a1d52b3f1194cd3a1f47f99d2ab111d3aa657f39)
(k 8 5 12 0x28c9b852a0e62ab22244642b70e613a6d5895d4b6224cd2d51ca3ce5f225aab08dcdc4daace613374a942065b1141adc99899d74c227672b19d873242b756c942850e2a3211423686990adc20c319f53683ac56a1572116355a4299ba4ff1fe143332569983baae1e7374d747489bc456204eac53799ba63223c8896490a820f65941ba556a952c7410e5bad428e6e87829436ce5f28396aaeb20f998a557e16b4d0ff5f82ad3a8391aa45f8b54accc9b89914b2504ec95071d54c3d62f5))
(k 8 5 12 0x2dc558eb3115a96be41d51ea5146749724f479222a33a556891313e60a4f5ea4965a26d7210152cf52d6a8911f2d523231a94808d582adf26851aa8284dd127306982874b553a63528f93544c68614b0551cdc7a9f26a94328e6e855882e8ea32a0c415d23a9cc3ac6c2468f14a82a0d621b4ead55b8f906941adc3a4ee20c915bb5451cdc3f9313189b5b80e92ba256f630b79fd0e9e7355d7422ea33689128df21d5924f4359d56e3553d474495d2919f263589172023d6624fcf53a51343101518ae2549e8f94a9ad6f2355ce47a8a51d24054a2955b2507f5592d2727d5fbd5f21d2a50e9429069f25a4e62e1ea74ce66eab768830ab7a8813d420e0a4f5eaa542be61ec1))))))
(br 145
(br 88
(br 126
(br 85
(br 147
(k 8 5 12 0x11e0ea9d06d4a8ed233154ebfd064722e255b20ba4ea336321d06112a910ed9287154fa026b07d41425512ed0fa1e5db412e212b05aac553e0f28f0b39f5aaed8087910e6d2827d2aab3a87010ea58cacd9d43b684d9d6833d6495c9ca328aa1e5a8388f28f6a84789c3e8634795c7a0f46d2744790c479198ab54ea136479436d0fa1f4754790d935b0d64f6c656498a3246593051c8f53541314ab56c66d1aaa3a09015548ca8490a33050756acf62b47)
(k 8 5 15 0xa38f91fb38a39fa1c4165611f3d649191931bad88cb263f37092c7c8f85a92a7fc7c9f5d2037743931444325db5b0811b4716488f3ac7c888f66e4741b63b41a39673fc5644ac74a343c7c3d9198ed1e7e28b171930720e28e8e2b87ce476a7e4f51b8b93920c4181a9f4ae8da7e6e1067d172d52328fcf49ba3305a393d2869f11735a0dfe2ce2cf354e63e1b31f9fa1c1f6aaa0a365056130ab2ce42bc6eb61f3614e53f8fcdc5447a2e6726cd1e3a26f417ac5444851d053a9dd2a23d374fc8641d1706988a7f47147839ad06a9))
(br 67
(k 8 5 13 0x831128f1074e8574a8649feb51da95ae9111f23feba649435b2023fdf31f27ce44a85a4745aa251e0dabf5c91d1255f9b41dcb2ff4ec548f93e2843e9e5da2849f7c847a5635cec8c8db45648b907d8fa7c7f85164a74a6405468512a4288ead442a849d8a89da14419425c93b15a39452722762b1d09d8ea8c7cad4c98fcfc3e9195a9194a8951644656a3e52a8f10764a76722631913f051423dbe41453a0f69d3cb250a272a120c5ac74f517eb91064e5192ca762b3316a4e93e58506142d92731dad85c9674eafca3a85da1fe4662a455129f09f5ca6254c8e9735d8cccc449192251e1e572464b98ad1e0a3d44095428a1428e6342a84998c61f49d9e4279d4a21067536a759327)
(br 61
(k 7 5 10 0x147284285aa4ec544e88b20daaa9192508c94e83e942d52e516850d54856e4545086d54b548f94285274a223c22d5210d42d51b29d3acfc284a9173153e8a12e50a41454cb3390b92cc544c67a28a798a87d42a7cac835a0c8521e5d9eaa4a16a91921e7954c50bb45cb253b33)
(br 79
(k 8 5 13 0x28af90d6c5828361998a3a38758f97e8ad507f9c47f9dd0a454a2b54ff3ec14205f24544f62e5068f3902f9d4d6a96a895354152d51fe90a74b3550a96aabb318c83a96c939ac3ea32812322625f2327554b560a832761c5521472fb543192b145aa551aa22cae414a2a72d53fcab27222a93e93349c45e4e814e83895c5068f27283330e241913430a2d1cf907a7c8ff2891253051959fe8b2b86720a690f5958697f944867d07d2268a7fc7d0ac91fe255216a8449e4364aa951161f4f2d58a8d941445d05408a39e4fad5266204ce204aa959385f0ea3e8d52fa0c3e62a24e8adbd1f6a98d0aa1)
(k 8 5 12 0x9c9ea8f1417ab5456d41429392b6f98ad145c81ad3d47b249e326824062b1b13d9c88cad6020fa9b23c436488cad50f0fa5151e26c3e93d564868fb6b26b62744e94164847c15424316a41542a3a3c9c4756a20e6b4192750882a242d53bad9dd3607593b24939ad1f478327060eeb5274a7370549373d8bc6c5089b6491d272a11218bb26b7272bbfc64841992ff42834b2413121cf4ea836a81a4829ad9241a142d9067d478c927208f3ace59211f4ce0b1505f64ce4f2d506acccf220b333e91d0ea8f1123fc837c9f62a1e49d9473e4c67d11d1e6226a9fe759cad5361ac479448a88fa3c449c85154b54988d6408f922a8d9451f1911918d33ae88f224a987c147ca361ac811f28f418279249ca04ceb54a83aa145b1aa3562a21f15b4a6c649069ca2b530a0d1e72106d50839ba3a8f8ac4542b7)))))
(k 8 5 12 0x1011ea14647d160a2a2a2a3d396acf43e4c68d8a56a9053687cce482c563a4e45d1113e92b40840a25eb451217ac6cd59eadc5167a3260e11f95c14f9309013e6723546ad064e4753922ef98aaac4756a41c59e0f2113a4fc6c0fb274cc744f855a7d359e899272b52963b157f88d9f44091d50a947f8ff454559ff398ead5f211b4e62e2ae2af913a119409850e2853e2829f8d9114749f93821d3a20d2abf9cc1c3d5562428a94a9fb089f4c94b087b18ce555bc4f8614aaac839cbfddad9))
(br 118
(br 126
(br 85
(k 8 5 13 0x2743ca548ec54479454184aa0ca22e5393e8325367d0953a9393e8f28f2bcdc7c8ae0a71f08e9452b5d135ad8a34f63e4f9c88fcdc20d7f450553e9065563f1d8aa1c56e6e4de2a09f2466a6b04ee6a6b3e89f4acf4988c98ec852f1b0d612a878f8909218ed1c4750e9ec7e7226a8710628e28e3f1d43d9c3ba3b218a89ec7c9e90d2f3f12e3242567a756a8c91d4974f93d22b350ea23cba534a0cf4394fa3acc4a6892869d26221e323943eb2642a122e9e8971129b7283aa241e4759aa5d3e952b89719212b3d3ab549c9011ff3910ebf4863a4e44f63246673771315ca73356a9ac988899c8465934d9084492a255376d9e95eb620ca6a627d13f0505fc660b7726e8f27)
(k 8 5 13 0x12a6b12b3d05cd766649e2e54c9b88adbe6b270d641c6cea3048bae41ad722e633270ae4d49535842c64eb1b9e91d1f51b099a1cb29d90a5c8f9174091525db22143c90a577c9172244766b1b29aff90a844c64e2b68a2b5fe24e813fd12142a6c9c98cdc4f6c6ff8c91126a4dc9c4d64e1ed113e912975cc145093d7f85cafd3d17e4e9544b93b3f3d842a543ca424a88fa7a953aa5c215f246642a14fb5447d3625d5a1d4b9448d52821ed2ead2b89112e571354ce2e8943844a5c10aff8c8978da44d60f69707b6a9277fa8458dfe24e49ec71d43a757e0aa851cb4113a72c744b9fe1aa356665b93a7c51e7625d199f9ee4207b3fcda691424b90aad2e413f279b9377f8ff56c860ac9))
(br 108
(k 8 5 11 0x11522aa146cae4cc9dce44bc450246c4ed2b391464a91d13e9596c444b8a1438a123a995f88323a474c2a35284cd3d2b1555be43192e2847b24a20df225d3a87a58949f28ea1c276967b4c821c9c13a1848196ccec29703cd143da74b94b8a09ac4968a8150d2d3f070aac5422ec71d5f88ca2f4b031d2c28b4b4f9aeb72715a4a91d4c8bf2bc548e91d4c89498444c9d3f21509170a59650e531023d90c3b917273634387521c3190f1d9388aa1f066b087a5c7d56ff)
(br 114
(k 8 5 12 0x9f27a47ccc4f9224b4914384f8d59dce6429713328c9d6a8a315c9d24e3db554abf27e273632329cd2c5050e9114a3e8358fb4b6ac867627b3f14b41708a89398cc864eab1729ca4e998ab5192d2734549ca08d55748ca94f7335f93901d522971196aa852a9f192528a1232a5369ec988529428911292a768a225728728a28331172a4d14146b980a465a09d3d9b498a8c1ed3a2764b459caae9707090a5c4d86da6d1cae51444d344de2a694392d4c44b4cb454f856d1494854d4b293268a8128a64ae44b90725cf641cd60eb4529a4522a5147a7ba3aae96136ab0992227d55a529f2a622c5593e43b694da3d164e10ac91324c68e4c498d4e6e7b0c9409729f04c861a99ec514ca324aa9f409315cc1e6705)
(k 7 5 12 0x40490a0c4854a6b14a18c6b4853ea112e0fa9702293e791844c65a4bdfe970709f938245f24fd2e0e27d2f5b35901203212baac264fa2654a07d10e910c220cfaa355d2c2ad46bf7c8a12fc21d2755a442853e569399bc85fe4cc349568314628cd2ad15a1ad1f5187fa66424ccb3845a8e4f4394a7e0b15))))
(br 108
(br 124
(k 8 5 14 0x25c2052e1fea114315117a2a5c12f3b21e6a21d0220c2198c2da1cba51c9ad649a9dceaf17ea547891b3c64a146f18e83e9e4a5a85fead2961422bc54455fe87568ff28447d0220542875aadc8b84c9029c9ae1e43c27d329290f9c9ae5a21ca110c988a14c4ea21f065722e8a89710f6798878c3c87cd67a6b0ae4550e9f92d87c7dfa21c3c8614a887254db2d08710e8151c756aab102041d2e5a7fa1d6a1034b255424550f4f450867305064aa052e2965e51f1327f9b62b3d10e51c741dd324564a4742dec64750e5588cb556a5)
(k 7 5 12 0x5c96a5848ec6d4b3d16a2642e6972d4391d2e6430715a15e7afd01f5429912150a3f1d568485431d5a81ed3a07b4eca5020f69d13e0f19aa7d3a6b4cbd43c67a3d8834abf4938a910f275f87721c43887939adea23e875ac755649c265572123a8d91b9088ec856af508ed342263e875a9550d621e034d1333d2924ca431d5587b2ac184ae9523a56855d364f2150c554aff))
(br 78
(br 106
(br 126
(k 7 5 12 0x8f9e4bf3fc8f8c94651f9e9fe811024aa3e2541ae3271419152ce8ca552e1453e9ad9221f3912f1f1468884897c97acd143feb3193ca7c8c87d648972233922220e6315eb33b123270ee4b87d93b24f20d6a909b888752464e798a8c927a649f44b9e63eab192192979985709138c7c9ba2e43eb245e764e5eb333c85490c649ea72cce427b)
(k 8 5 13 0x1390accf448c9e02ab21e2671716a8c9ae4252c48aad7e24533156a3708b52335916a1f55721156bf939274848c9924c4f73383b941e51f408774c84c899938954d944ae0832561f311461e44ac84ae7d0773e890b249129a320fb0f10f64a46522648ec3c93bfe2a6b1460d65712a9787c7d3e2648db243b816cfa99324d72101f66a5f25cc9909e40998a9f64ea307d938454f27d3b8c92548f9e52f0f13524495c84f24b53524f2194c1d56033d2e8f0f20e20f4b879e423ac9879372d93b1ea9893d9cc3d07a5c84f6f1))
(k 8 5 13 0x10709e94993d6e5224e998aa7c43a4f1d11f8ebf4a5087c9443c1dcd624eab43c063ab5789254840c3594f89aa7e43077295b4ec9aa764d64e9f24e49c56ecef115b9a92755ad449d57559088913593a1d7f1d0f1b19592221534787d167b1f0972d8971192cc9ca613b29c9c25e4a90ab63a2ce5325c33ac63c8d73d24e8cc853e25c8c89787cf48c942394a91fc84f7337eb248389ea72ab41e3a2ac97048c0507a58a5959649430799a1c9f96794a1e83c84f6e1))
(br 128
(br 53
(br 106
(k 7 5 12 0x1921594baaeba7d116429062aece2725cd54fb3d16a55885294b5a182774b55a644b89dc8556b93690f48415d576b2521c5339e8b590cec2453e2525c96a530da9924557273eb940c93eaad6a21448a428d8911564f1d13e2bb298286359e7a05531cf52210a9728e77077aede45596e4213f27519f532f119219335157214b8a3408a3428b724e4baad6a0639caac25cb51c8b540ae522fd)
(k 8 5 11 0x32422af97fb044c907488a5a660a52ca091b9ea6592f11410999eb25e22a5fa8502da64fa264da1561f55227c42d3573055b82ad524d0f6156991324b9ed726d70b944b9272063a115251472d0fb151ea25cf53e90596c3df2414f51e31d0fa8e91d829f2975b92d3e47e9e2f510578c743c50e1fa4f1f5569764ad45b890ade3612e57222f95581dc96a5e1e7b12d82a3612d4b826cf62aab028e96ab96c6deaf90873ebfd822a447a5c5065ae107d10f486967b8289121e9faee6d09ea64db4170aadcaa5))
(k 8 5 13 0x10f1f10c568a53c4fa14a8f1e27da3872d763e5443c5062648f64d1c648e14bc7c661b46a8ae26b058fab4f20b26d5fc3c5693d528d52fdcb3319223d561f31522a7c8a4c55ab053e8788f13ec143250e975682baacc90a1bc4b96a8c915d0e7d9e9058ead45a94323d922d5aa12eb512e56b250e122d55fbf420a571ec3c60a4328c909465916e8f16e21c4328d56649f5ea28c8f1467d08f9e84d3db85ca11f78a1c4760a4087894d0eb71923d44394cae1dc8328df224243b240fb2164bf63aab5a8ab17e1f57721ee155b954a89))
(br 143
(k 8 5 13 0x8e8331ac95a068b050d64b8a4c5435adc9782aad6b0f1518a96123a32c3d6e2dc9721d562ac82b24559f44150e25ca31f5561ff3d21f055bc756af124a4f88ea230f4dc998a6871724454d474ca9f26e4cc9994d0ee182b9421c4ee7a1ad72246b2971fe794a84b50e2ce9787c141598796d2e0e2552453f43be43eab2454978791d7f9510d6951054b8914394ca37cad5562a29cc7433887a8be455855c767f1112e0914bbe41d49f474cb114ad640ab7fa55f22ac9dad6233d16a1d42e63a0ba289553e6b11d3fd36674a8b928e78a8b0f19897256f9474338eab529c156e14c2de765162e728873fd6b3d12e2e50a516221ec439fe4ae1eb578c1592fd)
(k 8 5 12 0x12a12a5acf4eafd029a7d2e10c3e91d9b89b9f4a7632b84a4eb450fd35a7c5194d93b96de1f46b07787a8c2951e50d145185721a7b272c243e924cc768e264fd1115a9117e94b452671d5bc142853e2d63a415fa13e9910c27c54891a1c744394382bf4d6950438ead55652bfc2571107da5d6d5643d4524a5bad5e221e43cf4b1aa305078d3c928b9a7d9d2a9f1fe9291d5aaadfaf912e0f65363b115589917236a228726e0f74ba1835d364225b5388aae0ae1)))))))
(br 118
(br 141
(br 96
(k 6 5 10 0x20ca50ff52883a153720d3ea10837e88324441c7f7aa8ce97c8a2be54a20c4194ae91069f9b87f146f910735a0c1ad22a512e24a899e9d682ab)
(br 108
(k 7 5 10 0x588b17eadc4f84e9456335bfc14b2d8e8572c5fe2c48f242731155894b464d6835b81f54b531fe22f4b8392740a0d3ea109f13d49ec614b1d27258c5687417f9374742c4911073f3691d44c9c091a0d0d174ac55fa22ea50831073b9b937263398ba55f2ab)
(k 8 5 13 0x12ab11072fa7c2c6be2c676254d6b71f27f91d3fd622c48e9cc58885464d6835b9071d25f1278c88544a0d3ea115a908751193aa544752a6b41859085a983e6672d8ba0d3e9705164a857c88920e7f0c68bd7c8390735a0dfe4f45086b2b67a7314d9e890a84d6835b83e90a49d071720e634fb244e92720f411d24e97e6a589274ec5087d58bfcfe2547d24f4312b5912ee908125ca1c9d2a45d0749d072d089a1844d0cae3fcde3a3543eac41633b8ca76022af074653711928d172f898a2f2d0fe476a74144c9c974f80db215082bba53a7306320d63271d2976488f8e98aa866324e1176a9133535a0c8b9414651793a8d22ab)))
(br 153
(br 139
(k 8 5 14 0x7a9d48297e28af943a94989319693182a7c9e8a15f8b9244bf284a314655438a11154dafc6a90a83142454b226e82c5506875882e63a23ae950cb4355214b84a8ea978ec645697258c156e13d1f35512b1d4bcb483c64428b98a91993c153e2144486b4b89ed150a690e66a9d4245aa25c73448b1a68d5838a29d4d513da2a15f28724e428594ba0e354857ca7d92fd1f251d6216307988fd8e8a54c4a2a634747421d4a3e6621d2fd8ea5e5a09541ac57e263078cb642fc4e59289a6982020d0ea56aafe0213a594c4989319693113b598ca844654a0f6a12944c632d543afc214a5a62d543b260e514428b95b9074cd94a69194cd4c83a8a41c64d148cc9c938c942cc5025ca7e0ae5)
(k 8 5 12 0x1051aa2fc3252efd80897182a0b960b2712e162bf6c82857e0e74964d2dca1aa971270ad3997141d2daae5162d98cc1c3f63222b298288536421592e520a4c44166ea1729b3191372e60a1c3371cad550c560e13d45632751fa0779b9944bae62a12f2724ea38fc143f59226281828a493794860963315cc162a2846aa0c2160afd252d98cc1ea69f04c9cc98b260a6c841542730f98e93182cdc57d2d808af8eb1d4ee3215b6527e0a977e8509cc39a5ad91aa1ce6e122d564b944a8b9588b9828d54dc5c931295ab4b0856a89db5542952625cc15ca4ecb16cc644c6322c472b54a39cd421cc4fae432972e582c560eb7))
(br 157
(br 126
(k 8 5 11 0x26e851572703fb24b79b92755d8c9892760d0c4b88fd8d422bee516e976a86b07d72a6c415ca47d36b91218e91924f2172a8444893a32e5909d29d11790892ce51d3a84bc5d0772a55561f22dd37a9c64a192f170b1a860b07107107adcddfe4847f558a126f4343c9d927323213958c94828854a88cb5569a3adc398d61cdca878389cac458c74acc642dcaaaa73908574aa6778cbfe7e07544a0eff23a8704a9b5fe2246d43ac43589ba09218e8952250758aae4e83)
(k 8 5 13 0x222bf48490906872871710f1f157a9a4250e3e0af531419b906872864646b1fea65345cb0682ab93c143f92702045aa58fcda5b9ac829fc355421949717e6b369370a1142656aafcfe20a6d5bd8ce65148cb542868ab713f3d94155505a2923530b7a992596e0c829fd070723a2ad064844fc52d8d060d3550e655836da54d41a964f197f87f24e0d65088ea85328711d96adec6732960e649464d607396d2d6e58a0e0ed9))
(k 8 5 13 0x1cc589574a843cfd920ef5b10e589fd573920a5a4b9559050feabab949162ab9f90558c3fd2c736096352cb10f227d474a962ab16247532bf6cc545162a297157f8a0962d928e1d27d15c739bbf556648a9d1415715a489bbfc5262b57a2bf4a28c95156ee582c7c60894c162a2426cca50610664bf4418837e8a310a8360c16a62422d249643418abf4609cb012521123aaee1926d58dbdfa27c5cd057772c14282b1282506cf157e91f22a41844d64ea64bf4e582d4d5610a1d53255a8b05156911562ad122c45a682ab16255afe2a2631582bf4505122ad4a20c47e96ab2fe2ad97fc9c7e8fd6487f9ca172e598c560a1ff1f1fed913547e0ae5a58728792c4c17ed547eb24418b9b29151cb311faff4291558c164f17))))
(br 127
(br 161
(br 138
(k 8 5 13 0xb1b647f2d427db2ab0a3ac63caadb341156f114a7893513a4ac745a8b53f89514ab76cd05573d1b23663e3f89d09f6ca54202a56cd05560f64e96e99093a1c8fa4e9980b55e21d4b7294d55ad2c2946aa1d3abf1326088f96c3c63b372acff0513a16a47d5b4b5b9051322655a5f916f16a84ab64bf02257e55e0b1d8494b6cad54a0f2828d94cadca390524e872649d809411493668f2702fd12d9a0a0b578ec5d567314a3656241537162a134858b6439c5d561faab24e4f8f1054ac5fb053487506f1708f2755d1c8624ea51174abf43d8b1296aa21d56bf1278e96e6abc4474fdab8f108958bf64f0535854c144f9279e87982aac2866e9484b0cb27828a92d42e85d4266e9d55ac4fe83)
(k 8 5 14 0x4042d49ea9682162b529a558e99ba964e504a08a6d067b1d0b15fc6dead929a64a024f56223e3f94ac9568b5035a3f254e962a524e0a54ec9e7a58858a957f5509152844849d42e91564352d6db22243a54b278fcde3a57452c749e89dcf41246d9e9ad4ab182c24349ea4060a27e8713a5aa0c4e9ee3a1b2ad2368f8ba23eb58ea256e132ad2743e96a4e89d41a259247daaf1024f4d8ea1d121ec4fc442048f97e6d9b8871d5e31d28226b4188a55b246d27157370ab9393d8d9479b91d27b2782cc562fd))
(br 65
(k 8 5 11 0x13f0b55590758aa67f1256490535421e8e7b23e02f10ce8b87c8cf373f89893144c9e8efd24e2ac55ac4fe4752114a588ab90ad4f17a8938e649ec6ab2dc4a8ea12abf3e6e612b19127b1aae7eb17eb64509015a898cf60a15a41e0a0fb4713a0d69d8cc1dab017892724241e4a21e33630857ccf5fa49cb1a4e5bd17a0aacf1036a5563196ccec9ea323551524efd16e0ce515894ad98388cbf413e9d162fd8c82556e8978c545b84ec65625354ad9a99073e480854bc62a7c84eb25129f15241c890e978c753a1e4893e56aab0ab9a823c96ab5a855ad4f56c8938a18392c3bcec838eeab7eac4ff1b)
(k 8 5 11 0x23b2b82aadfa10eab78a244854a0d6992421ad0e9d3044e96e2369d55a25e30105abc6963c4bf2585ba830127a3f64f1d55c5411d8fa6443a855a0878ea856a2544a9a421d2af913a226571d558a6c8474c6d3b04de4ee98ea848a8474ae3aab52b6427e7a3c44f5e29fa589bc9442bf4a5bc43c67a0913cbc697154e821c8a90ef156874a6c4763e8f5aadc9ba2a21d6aa56c8529fb053c48e91d52ad44754a7e88778a742d67a2d43fab6965fc5413243c7d5a26c8ec7d6a4dd151d2b552b64e753)))
(br 139
(br 153
(br 100
(k 7 5 11 0x3e4b10a93e838a9aa58e91d136b529a52883428a529a7d43bd56207d5a8875354b1d4ec244f88e87d1ac834fa948c91910b214fc1d3ae505c9ad2e2153e2982e53e2e50e9710e21e766aa9a839d4428a0d6d6a8980935153202978ea2439a3a4052f4d41ca29454ba0e9f4e85310b5b042d553e3589f1dd070709f42be562fd)
(br 106
(k 7 5 10 0x4653b80cf49093b17e3b8c82760f191078ca0b450529ae333b13a11f3d52ad4488a50d69d43afe02e513d8797e21d6a21cea4649acf4455061e52e9f0b22ea1c1474596a7241e32814e854c149aafc107458c97307242878795c8a11433750450a6b1d9cc5562fd)
(k 8 5 13 0x95a7c2d52f1d23afd2429888f8487723aa0a968a3f573150536834572c04748b73a43a48f4185ccc41d4f643958b72961f3d054ba6aa28c43a0d1e4dcb95bc749ba860da3da0432cdc5c9029faa85083da0d1e2e56f158ed36124845cadc2fd733516e2e64315173077eac44e89f2c60a1cc5f8a14f65aa514a21d429d8a86b0a543afc4f881829054b414a4ad862a875f90525b1550a244f84fc1e322330750a75cae10a5828b711d50a962a1eb0f08342a3a2551d2de9b0558823e7a11f3d41a95824b54512e2c5431d142284a38eab452a3a2624ba951b87bd5b20d34523e953645c8b98a84ec9ea5d02956ca7c4550628aa3146a111e8342ac5fa474528d93f502294475b27ea0506b10ba364879ad022c454d621f5b28f0c28091d6ca05060a69d31525874c56a68922a15b2d4750ed939add6af9)))
(br 161
(k 8 5 13 0xe51926cc3c9ea3e10f4eb95c209127b5735a7d1f2ae56d4a8fc744f51d23a8352ac59309127728e52b4728e52b6b6e109790ad2d5878ad17252b556a4853d3d410eb58e894ac41633baac754b0964c0416e295533d1653967b4b848c12d25364293b96022a33d256a5aa65c8a514aa38fc2563050b90aeab5881735b48602976a84e8d69090e21d07010713590e51d068964bf43591f16af5a59452c43ebd61e1069d2fd012368e8872c57f097088314193aac48572b50a90a955c9e821aca313588a7254a749c89f519410799ad144e66b1d47854c7506b187bf5aa4d55724e5aaaf4711dabc7c5c8265aa6924eab729ac4f9474a8a513ee59e94523c8ec256e27b312a31d27a909218ed5c15c87270a59593e426971f55a248e8b914a295471f84957242a0c9ca2cd4a2a4f117eac60b15)
(br 81
(k 7 5 11 0xb56a9b2a51aa1aa673e90a07187a3c16cfa43d02675aac49f13e4749fa3a0211eb55888aa3d6f7c8b108e94506589f5aa23ca140423d6ab10fad508ac2696b7be6e6ab1624553e22b0513e2d56309a59571f0b17e847557396c8b527f071b)
(k 8 5 14 0x425011aa27dc2414d552c5441612b11fa2c458a0a7d80cec6a96210a93ac5fa12da5cddb249c1628f8ab6493bf657470bf83847eb29eb261247cc97e94b13d8289ebd4b57c84e93d5ac44b78a96c49c9ba0b152dbf5620ab15aa1a584b63f4b47be5b216327096be5b34b4185fa1c3f68eab294395562ae225295c3a4957c8205fa84aae0a3945596a1f2b52965b09a5c7c8382ba8aa13261247cc97ea742b455a54bf12d8fd2df2d93994b474fd1923848972c7c3961214b2d25b4b7cb667625b2b2943aa3ab71fa831927ea742de725144294b3d14b1d64844683157eac45a858ad42c56ab708f2b92d9ca3aab7cb663753))))
(br 91
(br 108
(k 8 5 12 0x112792632b087569fa15b5acf44b4d70715afda092123e873a63b3b0a58d8b0843cb60f471fa4061e839ae76830e95a89fc65fa56e0e162fd2134b9592b2b4fd8dd4c26b0f23643a944b91b21d4ab59e84f5571521ee521ead25a4ae2a43d2e4aede454a9a3a738fad6134308323f535a81f51eb520d6221e7322a832b422ab541ac636162a110e970874b843ac543150a143ab415b0928b15a68a2a3a20e2a206974d5882b6a71f43ad666f9)
(br 88
(k 8 5 12 0x41482c547ca0c829b43aa761d2a5a18e912ba2cc51582cf4328f99c882cce2b1d0369198ea84214838dbd495a3e47c52e3695cf6224563ab5a988ea84c921e2963f0511521ea59e91f4560a4563ab50879931b35a0e864648ea844548ac75f2b50b90c247a0e564ed1d87c16670923e23f63959158d88eb5423e3b0f4ac4467623315a9c6d0613b54c6443e72a122ab50da4ed6ac92724284551da9ad442b269a19d192850ef90ce13b9ea0d1e10f35c1c47a33152628acf5aa214795cc1666fd)
(k 8 5 12 0x39a844762243c10f2b84d4c23b5384ccdf2b514599895a3a4ee67313e4e65dd0f16b1d1f23e6564ed3e16b9b93b5aa5e3b338494378c148290f41482aad6a4ad11a989b873af84aa5d0ef9032ae52a57c4fcc68b0599bf4a186d25a4ae96b526efda9896aadc20fd1d2b595d4c24a9535a0c43dfa52c3a51fa991e875accdf205ac761e2d55611d78874ad557474ad07431d24b90625c830b99bc7e3a4745cbf61e1d28f10a4c68a5cbf68f3382c544763e8d8fd07d12e6b8d8529ae1f3d2372124241de22ba95d044851f4bb561f059d9631e3051213c8709a490b54d70f4ac2d4a59ec6d0647c8ebc4848891aa2956a6b8d87d1e61f3d15b5a91d6ac8412f451458abc63e2a48fa948928a569213868f1587c1686474fd1aa5ab94569ca3263a7ccf45a91d6ac84205f24ec8f6a8852a46b20eb572c166701)))
(br 85
(br 130
(br 157
(k 7 5 9 0x1525283ead48ec242550e534a6d4e4efd3a92b1529bba44456a9750e1e731314f50643c891b487a4eb58491f10f21e83d1d06a927a29a0f277eac4a18f924e8350d6a0fe249f48e9073ead5e225a0d2c1939ac4b61e93d0c51ca3caed2839f5cb01)
(k 8 5 13 0x3ea622227d94c241d5fa49e221fb371fa72dbce62a45f893a64fb3504c9b64f1113626e621063ac9d1eb53fc5412a75bb8a527c204a5448fd454ea73438b5146a1087399d64f1f1fa2d23c4e99e9c34b10f278a8f11622d45a8fef141c544a9277e8b51572b91f2850e898a9cea622ab523e41c36a862a8924a21daab151d1c4263e1ca55562444ff15115295471f93839c9cf121e5705ddcac1938938a596b061f0105485748441cc513277eac43a89eaa21d693633863e254528e5296c6990d64a969594e11ca5a8e952c74b0a6b4f449cc47a4252461e6369146223694aa7e6a20c138aaa3589de1e2d45089f0d2a15490c9ea3e14aa9a8c045c8a38f886890549b52a5aac42d44c9cd7210e527593c568f43))
(br 124
(k 7 5 10 0x5f9113cb643652a3f50f1f20c16a7eac50ea31fa809b24183f48ead4a56c9dd471b096ad61255dfa2d4fd588792973714b9bc45b247d3735474a96b5043bd41f4af639bc449ba5a1072d28db2a58a8fd074ad52f151075a9fab122a52b6637531b243c8d91b43e5a8eb648e884c76a71f5a9aa3a443eb295272b125a88a368792b123538fb65fb3b)
(br 106
(k 8 5 11 0x1fe76236bf0e6958958dcd6a70743c50d2e1528ca54a32861e4c9257479f8a998c45fb1f14325628e3e6d036a8e3e50c93cae8f3109254a4e13987a0e762a6562729398c95a8e3f1d7eac4958a91733511d939274ae6f117e8a3132e90a139aa44c9529d09d3ba4e122b9162a98ebf439888d2e624448cac5fb2ba3c543c8a54390623e872561ae1e61e3e97a188ebc48f962a3093c3d4a27b27146f1093ac53d88c3e2b43a388710e1e4d6444793ea5c1f5caa510e13a2fd227f83a0c49c1f4f246d270874135cf493c852e242e552d0e7701)
(k 8 5 11 0x25a2c5eb432863c8a1c7d6b0921e54e4ee51539b8a1c9c2264f2ba3841a244fe568d92758d0e0250e3efd20e1f493d0c2373da991b49e86a5848e90a574d0e3e2a454a4e50e3e9d08341dfa41e12b55883fc9c58cac58c6c20d1224a9d0d610f2b9fad5e3632364fc2968f2724e8343844c9d634380c7450a52257399a82fa7e220a396894a453b2b5281ac35d0e4f0943c8482ca261e0e65727a9d27a7f039d2c4c5124dcfea383d1e571514625aa3a19410a543ec6bf9dc05cae1))))
(br 79
(br 157
(k 8 5 14 0x3a4ad032ac612a5049e12a513746e127ed4cc63f48da4f0923701418a6c24fd99a748d83dc7c43e3f1d4e8939218fa75ca0e54ed35fb1115a1930912725d3b2110713341c3d3a9572b840fad95688513940887a369578b65fa1b29711b6cab44b90a364b18d972fd99be404ba761e838084ac1c3f8714ec05e24c425e63332230107714788c6443e72a1988a983ac5fad509712eb99988911d24893a1f3d47e8643d2999a944660e504a96a87b0fa83b2487a050afd58835506e51073ebc60305)
(k 8 5 13 0x20a275aa7cbc478b64fd2027e841bf60a36482cc4255b283355e2a308aa0ce187849e22fd64880b9449c54a5693cc562fd1c2948e15c854a0dab1582d0c43c8ca2aa17e9c20d93ece4613547ec647e92d3561e7916223ad9409aaa17c8f920ee5648e515243c92a333720e46662d542ac438529328955c82a4b142bf456975ab1582ccc47c41d3ab17e8a54cc1ad2e4ad1b52cf449c8352ac61246ca523e4f63a9d39458bf62209578c1c4cc8ca54455e2a34e8a9232a120ec9588a125d1588bf5aa1068ac1c28e3a1933319244c7dca46496a9499a329d8ac25c2324a30a59997210afd14743445ab150a34cd4a28d1d958a5224a319277051cdd4b1d938419118ac9c354c635546355072b0854088323281325ab337eac60b53))
(k 8 5 12 0x4cc750da29666831275a8ea20f2741bf45a8b547444506444e72d11d5ac7db20b59993341c2499a6e4e506fd58be41851d0da65528612b49392eb58088fad44ace647c3fdec404fe7393839a9b2799c753a07f2d6031d03fab603057888f91f2a72724f3341e3a9d72824f338ea7493a230120e7c836c9c3dc453ab17eb2428283a3e971075fccc4ce0e838087f49c8f839c9d1f4b84e8d68383c05e226e1cd2f114cc41d06445334bc043da562c6639b93941ac5fad5)))))))))
(br 133
(br 91
(br 85
(br 114
(br 81
(k 7 5 10 0x17c730749363a690d277102b5082c54694a884944fa1119f8595c89923b07257239c92d10548cd482c262a7d2fa4c8e88e9a4474d2835084563a694ab148e8fa3b4da2728aae41b6725ca05264245d0aa2949e6911534a0ca5884944698a9f4424a241c96bc602814a8811b40c6723b62a7d06d4094b454faf50a51b50243c76a2b2d22b353ec75326b)
(br 73
(k 8 5 12 0x11112a9ec9436862c745aa6d2a06b36d1e7b3916f3c5325be220fa36a645263b479cc841a4a93d62e102951f69e123a6a0a99369b225688a541ce3a1f4a214382c74da999081f5332104197687050fae948c544881447a9540919287412443b63226e823c6872127a958351525da1c14ea2440fc48672b9266565b2827489990944fa23a253058488cc84d29512d4163a9936d5c96a3248a0a4764253c912860fa41d0d23051194a873145324884ac1687218a93d1212ed344e52916b3d0993ea9b2128bfc9e8959093d0c590d3490c44bf1d9181a63a8ca12b50864248ea6672951094a922244478fa9922c849c923273534a69e464ff4ccf44a63a2936f84c14db3f)
(br 57
(k 7 5 11 0x163aa964135b2811022e8d9206aa74a0c3a9b23a4829210bb4309ae96c9dc3a48e8352a2c6c9da2f8ed1f875829d207b90921629b2294830a6a96b2d926c741528c915929d6c6ed43a843a87540875182b53ea6c364829b68620b153e86d2727fa0a908a520a50e5a7f8ef21809f4d643c7d21f050472945f3ec84ea99)
(br 65
(k 8 5 13 0x95069509114e4888438ec552ac5021a84a514ab54394332450aa60a0faa127aa5909d49ca42295d222af514254d6521969152a5dad9029642f10a1a967a13d90a966b4b2e8950eaa53ba2c8e9824d88b54843d21208d98e9d4485da7d5092111d87c543a52929723878d52127d3b642511093b6425f4a9844662a232e96ca449492a4a60a256722444267e0d2432ea54839193667e36647211162544acfc8cbb48612b4d84c144f6a63664229b3d91883c8509929111ec5d35e5a29a9594d2c4d9421443b51d8c9d4476c65d4ace4c210e6a8752ea948ca0aa1075169a99461211cd23147e4151d244692ea562a6d)
(k 8 5 11 0x1a50ea108b34a5428642d908f5089e9928f368590b34d065a1a44ba22ca5a9a2e63a8f26e0a059ac9ea22b5b36856cb3598ea3d0e11630ce422e864fdaa92a449292988c3c8e95b43c852a750598e8b91ff391924f173153682c9d48e83d4554a6d3d8295e228552750ea22b4d4b4f52e8a93163a950a5309b50e1b436cb43fca5309393c4879852b5929b0522a609154a91512952cfe9a3d5159287f8db6923ab59ccf5026b)))))
(br 138
(br 72
(k 8 5 13 0x2a42e60ad520a51c5ca2c5ca3de34327a7ca4a2934b2530528e5063af1a1a24d905f0fa354f3573d8750ea951ed171302f97484b5c1c450e7a690e2614393d28696a0b0923a3492af12e91c1a54a25694a7aa58e9dae9448e906d898aa9a4653b5d3530a1de4c217cf22875389af5b2830849ec9508338834d0e121a50974a95123a45f069bc90c4b4d226e6974a242f8435544e52522cc506bd6ca8c4da3224b135e89b2d423aaaaf4e2224ea4716ae9788419136b889ce4fa2267d0fa41d0e7e28e36bd1363a51215c5b3ead61293)
(br 58
(k 8 5 11 0x9ed4c76a648ca0a78a4c2f95324d2a51c52af6324ad2929aa5829b41f5aa768043a1d5d4a285ab1d78c8452dea4643c9ad06142d51ea6a8b95e81ba0c5c90e3b4378c3c5097a1426b398206226d09a4491ebd22218542ed419312e4832f4f244488c8c888619ad0c4d8a141a22505265f42863b41a1bb6422831d04754335a195754e4a8cbb450489a19364244e66b6349af626d911d3c852c648ea25e2294928733ccc414b113691722293127230ee5b66b438ec8450d2524c9b5e93114b438ec4db20e23ba249ec660a54d190f25549b398431ce874b077a1c1455e0a11677b2c4e12b5)
(br 107
(k 7 5 10 0x4e488a72445d21ce6e8903caf40bca29549862a274b11d2543ec168625494b162757368951068944d6b091da5e888ad444a220ba8391a964223a0bb4345a95d24d4505534b12d84844a9519a5d5e26d9)
(br 65
(k 8 5 13 0x4c48905d2963b790a5aa8952963b2103caf662254748a952c75130f1021c5160fa6b02967a5d1f4d731878ed27b3190b041e52a23a508289752a3e9842f4a21442247f572e9e58a1052ea542f636932720895184a944fb538893928e522d35307328a732996a0ac536c242249309aba656692686d1098e91d5348e87984d5e0ac52e896cac7d3fc6aa2218335095348bd4490f1f310d5829e31d30ad45063a2e8889b52644c7a93589a05420da2686d3c9a41b51d30a044248ec4d025d5a95521223c8998d2c498a312743315021749b44c4d7a15436c44268ca1db251da90c44aa1fe3fd5290c44da870d63b41ecac156231d4494d2231d22cd2a30ca4d4aa1cca34d49a1319ba25dae91215088f3485063a55449754ad9)
(k 6 5 9 0x12a6b1f41b4529cd124a881089359dd46f5052a24d682939748fa2245abc4a1c16460aa2e9111a45d1f85d4a9ad471d)))))
(br 120
(br 142
(k 8 5 13 0x24d1b08f4aada2367548b544fd1f4f672a6af424448c6dea254489d5aa1b34f4b46ccfd7b311b222675488106908b75d50913489d5aa7b0ea4b6821d48348854cfdd21231f2bb4346c3a90f28cd75b0ea28c912ecc5ea2b7132263fc75a1d3447e7e2b66b3a88f0952a8ea34d0ce22b713091aae4f35cf67227a9323c51a7e84d0e9a3d5aa241856a1a546184478f444ce950a44748811a5460a3489749fba66a836c81a45f51a4434a625093543dd283094d0cc2358358c24926428e874d8291f8988fca434c24ada530f748f451921236a348851a137941975121acb19743667f4d1069516a1dc21a7f63a1c144a686107434ac848fc4ceaa5)
(k 8 5 14 0x894148294ab514a1851e2049cca5ea24698d2d2182b14909212425ad1e0a55dea751320a5a731f91a627510626539919adea22474853662893ac156a126a9083499573aa55aa26447e472921e48c1460ad4828a308351d0c3aa4d121d47f89cd96624e646834ab1424d522a427c8d2a26d1324d22d52ecf449880a8d124c850ce29127e83c060a09a448bad928701146364ba23e4d38a4409a714891f2433b80c154a255aa4ec3d4a53644a94aa3bca0cc9146448d54a8690d301528f58b2d03acf47906b8283a9567a3147941c8c6c9133aa6c5aa2641430ad60e3d45d0ea61364be93106a3408389846286c95502830839a9d41c5068f528919dc2e53d919091a4424d68151c041ac8497cf2139919397cb14ff30a0c0b723879d52a44c30a1c79017d0623d4b4b9ab6494847d0e6a355439e92623ef5899d522bd))
(br 132
(br 82
(k 8 5 16 0x8788ee911d8788ed865a6b11daa94d4765a870e94587d1aceb4925a15e1e474474d70f7491d0748ccd70f17a2d54b239d50f530d21a4929d4ba174950a6974b59e84743e866b36869365220bd18ae90b2124ea3a5439f90fae94351ca69ff55a5cf42cc4486871b24b4da1b2c516a897492136444449439b4a24723a95a0aa99125f39851254399ac0d65996a25528324a4c67e535578c8c51125f0f5112a45a94d54e6a7527a91a59052a45860a96cfe571304b48e716288ead4444fb2d44889418890da6c8614588e8c32d4496450d1d44a46ba225550d70f10544a4696a3)
(br 90
(k 8 5 10 0x8950cf923a46427cad8220b374d5f35718a2263cc4526304ea4ac9a9118ec3c534b32d44cfc20a75448c91d3111d353358c160ce94ddbc518a38d91d23b1b9f8c51119ea2675608a34b4c57c883444398a99ce4a510e61ac9e9f273a985151c3c5e8da54edf2d44ce44786d3c81a636f9414828838884f989833d0c988a6260cb58a22629abd34b5c0e6bd6b94496834a0c48c4d7a147397c9651207a831cceb4b)
(br 98
(k 7 5 11 0xe9b491d2569d8db3d3c88e9cd2113fae9b60a0da44d7a41cfe5a93095d760a4e4da0da790db2d2ca8c98a4a44e0a2735d8e905106c996a84348ea2baa35e82e86945a0c5ecc5124d50527a82af5f2146bd23a43d7a8927224b535ebe4f24944185f24d313ac441ae595074b9ebe44c5293ac14da95)
(k 8 5 11 0x908da8312923a948af3f369d4a68772862a69a5dae893204358e2928d7a69765a20d2514b6bd3427a4aa69d4da891f22e841d34989d4933688312a0eaa16087cc4c49a8d2339035a2582730831cceaa93ebd4478f949847b643d49fc14da930da4d8879b67255e260be7906d89a6e967540889a97250496366d98939137257ca4c9894b899d522147929e4494f33d11d4ae4ae90f2748e70f14344d4b92cb44fd263994335c4fd2624c86611ae3e9ceba1231312283a5c151228c9110625b393cbe43b8933ca1e0d28348a252abd))))
(br 108
(br 150
(k 8 5 10 0x244f71d2aa989ae465234b11d8891192c4c6ba964441b5eb4b139a9a231340913226894057ac51359c8f5a591d51836a9683898608db112961a54b41be4f21b490c04a592b4194b28deaf90d74fe3a44d362f6971144ad4929318889dc46aa20d22223230da88d36b2474834049d961958a6c7441ac287a1c46420ed44a0c47dda8ca4480941958911063dcaeba10691a5bd44c8ed4841ed35124dc76d0d4d26b11308995341ec46bb1d518aba3a6b10e2663a22c54c95aeed0694ac94a2cb2a592b152839fc4626a5)
(k 8 5 10 0x4945282a64aa57ac744449cc9450cd506ed1257a9255e94314a7523292a0dda17b251f24452541bb4f34b1439882463292a95da224c504487a6b0868339a963ae918a2457a0be751425ea0dda09198af45292514b1948bb45a94a50e6a2966e2d4529db35acc75471b14d368529b58a1d4a106d0da7588ad42ca1e05732964daa58e8419dc2098298c943994b28c73328d7929250ca83106d78c82ba24830e74387a95db21))
(k 8 5 13 0xa30e649492bb491222b541841bb48fbd67a3b6423b42858a3b440c4512f5245473902a6ef4f4b6863149eb54ed90891044cdd2d3dbd547010891adea1237a9aa6b1f8d520a6a86b52cf444af441bb4c2484e9111509ac969da1adeb530f921deb231124c41f512f535a8e72052bb46a8f576964d6835485d2544a86592a926b02ea54d68311d0d28935a8c1f3530a33ea2448e7a48e0a414f99a9233d4449b64a3d35d2c3a662608e91eac10d6f9a98950da354c26b098a3a611e48894b7ca54d683918408f57c87a8658ea05126b51ce410e75528754d81a63a13440925063f0e9418593b8e90ea6b2ba944067a8292554dd20d7391f274d4c7e9b449cd6b0f))))))
(br 81
(br 120
(br 94
(k 7 5 12 0x8e947bc885a1a0c9ca372305f9b91310a6b46e461ac8391533a0416c3e51b8499ca2794aa4c50e2a4a448cb626079246334b048a0d4b2d048a0cba4d49b4cc566250c1dc799bd6c4e507133a63ad90d24390911484974830d2794a8711232c891d0c4a49298d6cf6439dc1aa692f9e45c4f608a7b3c8e21a498b570283488910d283028c3cf213e4134cc422b4312b7941c250ac5)
(k 8 5 13 0x9f0816cad44194344a94224854f8f51127c94ac11a506c518ae5132224aba4c1066b408d32906b879ea994a844a4cd55a81ad025aa544152a8910a0ee424ab9246941ca52a2634d13741c1512c52ecf44f9022853224dca22424835a0d13291124fa0299132e508347d1228f3183872a4c4897941a2687054a8e56a84fa543d5319c84890a7b273131eb558a21c34a2c566269f404a19556c87162871102d931489844cd6494aa26f28352cb42641d281828be9313145d060ba8305d41cdc4c5378aba60a894a8a6937abb64829394144deef4d1e89ed34d2895a81e8ba74b643490f94a24535b253512b503d74874c5db21d289287170818288994d5c4a51309bca0d4b1d))
(br 90
(br 106
(k 4 5 8 0x1d22b67d8a86dae9058e93972ac493)
(br 141
(k 7 5 10 0x14f4c420ce6f912d4c4fa1f46d0da4fc5613550ca3e5ea2971584ce42c9153491584c741ce1226f094f9444b5f2224aa93752eb2a526213e5b96be5ea4d4aacf5392725289f1392da0d0315848a543c3696e3b172122634b26db24f526bd)
(k 8 5 12 0x8a9a425ad93e92d5e98424c4b54ba6a248e7322e8490f449132274b4252d6c9dc728a5c54e558884b041eb2d30e1c4465a4e49ccb62f5922e7ad2db25b14b4b51d6c93f1139fc649ca7f4b8488ea126d728d93943069709288425ca8a8a1d35b2411158e9ca4554f8496c8e92b44c3e2e3657a6b10627cfa1f54a0d2830ee873093510960c14418ee1dd42872158a1652614a455113d65a45c698eb6456d4a1b51d34c3c4ac8534c25122f487c548897a2232d26abd41b642028bb654a1f5625ebd472852c65b22248bb64e5acc74ca2246094ad91254b5b2e514d1432b4494d1834b6cc5415b3ea261f312727292d4e48fc648b92d44d65b24162b1d0b8a0e2a1066d07d8aa2e5d10a0ee9f0b6838a9a5621a433a552619c5144c250337)))
(k 8 5 17 0x26a10e7d8abb5310e61cd7b091da24462c8e2618a5ecde623b4629733187819d2a810894aae61305252294bd74862be476a24409aa5ece440c55ea0a4ba462ca62b1d728f93d40d3299e9ea8517a2f672811120da8b97aa5349ce1213596843d4e12d9040a1c2c657296cc5407d89c545342066ae94ac6b529cc656caf41cd7aed25222a3a49bc24e6a56cb9472b563218b3729eab9aa2f529356631539412b1544871224e625460c5462844b15827394c260a8321e20a224e71562832a1ec59483e4ba4cbd6361ea26cb448a1eed6a8a5c54a5a5210248d2e6e4e51d12925315a6c8e362963dbb44da641ee7241a065af5315b20e64abd48e85d1a4e6c58488bc744e4e98eb6414d39c758a10f1d034c563a8158cdc58b55caa1)))
(br 73
(br 120
(br 90
(k 7 5 11 0x3d42455b2123290cfc989b2749093a5224c50511e9895528647d5e133d4083a506d512b1d34c54a6915898812626182be4455210f547c14237310b28f91cf50a10982835c8e7a8f11b9e8f9acab5021f28110940af4848d33d4a9441d54d3a60a0d73d13b44c84c147a2366b4a848cd73d3a9263a89)
(k 8 5 12 0x99143b1c142248e415073d13d488b9909150b68ac1491099a19192ec84eae523a11d72975212421ae5282a0d52d51b22433d2e8828f244d0526cb522c50f241482be66e4144f63b1507a9890584da43c9d2829053a4be992d84563a4cc4db220cf9119419e42f89b2aa62a0ee30544d22bd2264247523ae92d8e906141c4db20f6e921c8298a74a0c4191f3a5132f9952241c2ec8c4edab1990ab44158a27c7f90584a0df222a8fc6c72cfc405023886141af450e124f63a9b89cc25f3572d8d53944c4a2355073d08f1cb23ac82dc5572ad2461554c4b67515230a0cbe44c764295))
(br 90
(k 8 5 14 0x3fca6873a989cd36b250e0b372323d50542a0c3a5059b8ff2331b41cc441a0a4fc1034d33ac47f85ea3b3f09674d367223aff36a54958e9399a66e89043a4b399b8950e75396a0af91fe0ce43226828f5065ad572aa2af4d2ab6b8eccca1c14449111631947ba66f152321f291c6c9acb6b2495d23fe4247456a27350e99b937abc2413698d363b21092c26664cdd22471190dbce64dc48dff354748ec849bcb6ba44c589d37123696890c6e464b66f5b08f409133a4db199c88cd3418506232bd7fc4c106b19bba62ad92a64648ed367247519119232d943985061ff332323fe428296c23b194152d30846458b650e6136a0e0e5c44e69b3d0ea27f1982b545367e256721628ece67a12b4d90bfe46e5)
(k 8 5 12 0x43c54a90fa8991574ab40fa818a9d2bd0918a84acfe3a44ce95ec24455d24cc3a63b394552a10aa9212954793f4f4e9948429239ca549f915ab92356666a96ab940d77c915a1d5c5e91911e959ecce6e2244767e8aaf57227f2910e9e84a95a6194c549083d2d8aebe543ab8ad29a256d73d15ab4ca6668f4184867f090d78a91d9f9d32901ea54864a5621d295ae919428d78a92354b55cb051191c5062f50520a919b8358f538a0458a0b3720cda1227d1b4245331a4fa20d13252d736b148ca26266854960abd988f510a56c1423cf28993382af5f21292c6726d1da2c67212942ac4da8324a9688cc167e0e6152d541cee6620a4cc7643071334c86d9486d58929908854f4465ab1d82c8dcac9)))
(br 120
(k 7 5 12 0x6a8f223e794a97a5ac8c44d3220d155e8695ab64266265360a20d2a29b1d5aa245aa4221f1f4c52a0b69cd2c82ad498a3a464a156c85aa4fd0514321a6872c3c44ad44f62a16daa7922a16e3a4755a284728d52d67a5d22a8e91d50ab6472116a0895ad347b053984497a48d214acc46a91d2b6422d60aa14186c9cc1434fb18a6ad51f29a829216aa867e142d53644fe9ab539c8c6a844ad4d950a0e2675)
(br 90
(k 7 5 10 0x48c1f97a04d39906791ca8e8f941915486367d34b6417a27a451f9cc958d909324849095ec75fe891161b5f2449052247f9850635626416462468f3562ab1236495b221285119988e591a3c7f9aa830d9c1884a14ae733688f11ea6c246b20a20e1285088c8e362231d3c9cd121119088f58a26d910552d1e2234b4151339c262a75)
(k 8 5 15 0x996c856ae47ca65da731da87839c4e130520a48489a450f76894c4c9b9059f90544e2aad8482532d9cc4c44d3244dea132225314564a4948dc3e427344ceaed091a2a753984cc55d20eaff24b2389ab5b22c49c9d49f8b122f094762a8110a20aa5c54ead50756a83dcec6acb66629a3ea05d206d4269a75829cc4e5321f5aa3560a23cd5105409b5632372a84215055e815e1e2f662753987589887ccc244929ce7a1391e9d5632372b244152a25474af42f4c22562a39c15123d5190e7050fa102f550cfc7a90f5ecc458840af6321ce0b153a82061e1ae878958aa060a89608ff018503154a8d7102a12470536ac44260a1098ab5d2a35436ac542757283981fc94eaed0fa1427558b940eaa13c88cca5d2ad22a9890f74af5b283))))))
(br 107
(br 85
(br 141
(k 7 5 12 0x20c808a520cc35d0809597adde4644ce44e491918489ad4ad5112e9087922bd14d479b66223ce98a88ccc6a64842257ae93988f2d45a87a324e9048cd4c95e937629ee87311179e8b59a8b5446871541c2423d6a1159ca3dda22a26b531118aac5068f13a26e88907354484f52ba57ad9)
(br 138
(k 7 5 11 0xe1212425c3430e1b1a4c58c8c0933cac5b2bd0c29e8185629ea04a5a1a46b509ea2e860b24d6ae9e95f58d0e1e48c95dd43669a5c8e15ac853db1887c84a08a187ac49e8a11f563233dc444e822ee68344c898fcba21e9d0ee41ac44a9163e8a54e9c686364a547ba424474a7686444233631dcfa3cac51e1da2c6468f06b3ea4c7688f2467b35a45cad5)
(k 8 5 13 0x123230d6a5112e90c2528d5444a541864c94a5901af8a50db4b9289e8f2d588984588c5369530865757e220f2b16ace6468f0a516a3e6972d1db21478ed08f50d7a5aac447822c9952d5e272d1db218888e84ac966252af5d2d91d23554a3a43b9060754a9cc83a587752b56864149092dae874d2d06a5242137210ca194bab19c9114952127a1ab3d5a8a190ce68e49511162a9878750ea830ea354753698b25a5c8d1e25a76a641f439a642ea4697231215880db4d58ce622c53db944e4b59889ccdd4b7c82d69731a19311077b1134301b58a72ce56227a899f59222489b165a39426d62bd879ee22414102d909b40a74f616b0511d9b8a1c5e973544af5d309)))
(k 8 5 14 0x20a8511941662e911974b642b6663d8d946c8d9b2089a5c14f6815e822b57828fe830faa16ab0407d27e471b14ba9c24113098d84265a31d5c40509398890c7099ec6d829511e11f09929ab0521e4e820c8c9766b1b60912e95e8d506a9d43aa1e7d48e2a8f27d62b5058ce51e2f6363a4889d5121071b07317a56cce4a17a7388be612c91d210ae9848f93a47c9d2833960a096af62213a9ca0d139285686b44d7b2599be59293))
(br 81
(br 85
(br 139
(k 8 5 12 0x4050f1254b52231602d92363a57b091016a9da2627caf4103251953a4abb5b212d989f2bd84ce42870f828419f69a14baa9630ff0f98bd42870f98c148d86ca0d2a2625f48cd57a2366ccc4891122261e57e36a58e830a949894346d216acd45291b41e6a54c912870f98bd42e8879457a4486ac3cafc6d4b1d4e8d52251b18a6acac44e961eb35b1a0c4e532263538da465af111d11d6c92739af8a5a990907ca04d62f420612373ea469614a891da8304ecc5aa20d827f09998931749de1e1dc4c9743ba247a87f2f6622f4d98e8bd17a7f1f2448bd3f8de56591126c889366620e9449824f4084493d554c47d0d9a69dcba831121f4be0fa5f498204ba6b1ba46c715)
(k 7 5 11 0x9d0be8ea2abd0c5988bd17b1d74896c7487827482839a8990ba9d2ccc5aaf1286224a52f4b30913a4fe3a2548927686275390a54ec749ca97472c89d1067c9094052abd6ccdc14aed8a943131a3d2de307))
(br 73
(k 6 5 9 0x26246df20959cae62b1722a4891522a91899390fb1546e3b073b44e51b8b83c90a0da812028594a36bd53c243e43e673172569c8911233196c1d7a6a8425f2808a58eaf49bb5636f1)
(br 61
(k 8 5 12 0x6c8a399e2a42972ed032c560a9ba2e1128108aa5b1740b86122248dcb5e2a504551b30a9d023152210cc5065629dc2029a901a5ca51b1fa9d0a2228d99432a2a47483c6c1e9964a8111741d22b96c8f528f313a44a5ea4c4c59684253140cb53542ce451cce19485538194fe8123aa574c3c8b88511da8c544c54e3fbd5023147f52887c5c83ce66b1b78af43f8c58d876cc62a0fea120ac503fa662b310c58acdcce43c87815c3e721db318aa64879393b532a15381f522c50fe25b31a5d1c4e547629dc8989ca46362969b3f91d09ccd636c53bc5c474ca25a259953245d1b474475319caf5021a4265ea8142a9de2d5)
(k 8 5 11 0x2672b0e18a885368a5cc5f229c4c47da5a55830f10f4e896cac538fb0f6088bcacc0c3c95c4df2f111729e721f62a3548bc3dda4749d6c8c10fe9b89d4543fb062f3509d4761e4b47d608256594ecc5f28178a64384a78a8771966e6a898a049b4e83f88ac1e573122a13a671373799c75b22529529643d1536a0422b335cd1c3f8954090f50cef37849392733710f4091d9bc544c496d1e72f92ee4c68e406970778af43f888c648b9d2d50bd2327cc55029d07f8a9434552ac187832cdc2ca144548ca14b243d257ca761247496c046ad2c2527f13b1d748a184ec74ef176ac3de2a5))))
(br 73
(br 120
(k 8 5 12 0x62c8448c54438908c28516aa71328752b5423248932465ab318a905354b90756aa76420b2994ec24677951135e99217a91429aa610fa6c8f52152164ae65b0711646496b6521388909648b4c896c845aaf50a254b912262932f9119b18f52193210c6b42af50e4a44754e3251d9ba948c9139088ccec8297b315a931252910a52392d25b313d486611ea132bd9892d0f071699ba0e1328ec854e7b6acfc96a3a224ea16af516b1d9f82635d4e6a654ca1bd6de3f139a98d5b7bfe0e58c98cb51d07ab2573432622d51d4e6862948ea25935f8b9013246a8d5648c93558a3249ec75d24e51d112c9a195e6f1b)
(k 8 5 13 0xc5202bd1355eb2464cf4aaa02245015297aa717a8089ea9d01aa8f52f47aa9593170c945a360ff3717a90a9cf71113d27a2caf66214a9d22ab4cde8611952cdcf64748ed3d170914563b378dba45ca7e8da263e64a8e895494c20758ea044b4793eae62a3d492ce43e91d4957b155888aae40eab97689d91562ccc96915989158ec6d7b073d896af53726676c1c88a0246dea07a41eaa7576ce44a845e3641e26915e883aaa7576c553241c8cda442443c957a76984589251378dc757a15541e666576ce41333776c55d2d9))
(br 85
(br 131
(k 7 5 10 0x1db13226418999c911908d548d2c355071b121648989fea624296a848a890d1daa59098992d5908c99689cc84c931d2e2613b50d7a91063389434c4ba9d131464714e8890ba38a7523531395e838a453a4a98506f1)
(k 8 5 13 0x3552313226485e21d218d33476c9dc51d82246263c46aa4506871e26c8ee0bd3163ad9918570c584c442b87f07752cb32178b56273f1ea1e2774c86a8f152a1c774187abb48884d90c76a1d834791c3c5e94a20e6e14b0f1224590f17b17a5a0dd222a0665bcf6757683b8759bbb6229921e8a8bd21e424ed92a7506e96c94b2742661f4711258d0e4d51d13a2754a219754b8ba0c4887e21c388a562c842462a528ef0fa393552c2449943c4cc766b15242264c920e1e12264ca696a58bb55e226e8710658cea4842a54a2a65b0f62c148b92d27a4d65af59c8b92642e663118a841da49ec3de2d504cce62a2950622a632242a506871397aa4b371153d9071787bb5834302253ad9418bd0893c5152ea748a89d84a948a83bd8e624c6721f291252a5a7b54528916ab062f1b))
(k 7 5 13 0x5ea9c5ea463b40d95e97e62e90fac19995c4184e9e279319090bd1da5eb65d260ccc2143eac5d29d3568e15c22ad521e6cb04fa3c484ccc4ec3d0a21f113546cb06d6639b99c41c6c07f2bcdd92222b13e83ec3c1fe574cb65da444e9172d91221b28374bc57a29c899fc911071b0a7418a789bc5aa7b))))))
(br 85
(br 141
(br 107
(br 143
(k 6 5 10 0x1faed1db1309d8790970898bf5da10f7ac240e33f27aa925e1e2646acf49eb6632fd88d4c898ed2c44854aa698e02534988c54b98d130631192b94ea612e472625d6abb5fb3b)
(br 53
(k 8 5 14 0x424255ab290abbf6271d212425622ab093f58a18a94c3cfd6a88ca524fd292b70f62c25c20f564c2408f9fcf4476b656e7b0f848a312b090f56490f84cf5fac500e35b39af5fad988d4c26ac56a8d5386023646cc4c549134f5b280c45fb3b1415e9418087eaf4d58a8fd1fb151411aaf1809157edbd061cd110b76497b09012a735eb64a69933d44bf6a64549c8fd6cd4c13ac514b01788a0c55fad551c5c528928999ed4c96a8c87898a7757a083993162cb557ad89113e974545b610971254c5d2112c99e9cea69b0398b6bda0893d6d3b9695d1414fa5d93357ebb418a24a25e7ac56abc61e4f44ba42b114b9eb54929ea4fe3a59c5ac9daaf113d5eb66023551d1aa474b15a9b22c622f525a4f5626a92d16b3d09d53672264b7122b59eb55e24742256ebd6cc06b723)
(k 8 5 13 0x3b44d5fb1321211d87c25620329cd12bd6c8274a09361dc734aa265a0e6979abf5db530f150cf612ab58a8d5213530e95e9ec4c874a659206cd64d27128684ba57a8939c5c3646abc61e2c44bb545a89125464a75aaf117ad980c8c788fd479097082c51ea94a6221e252c041edaafd9d83a5dafd1da7490958c445883cc4462bb5fb3bb782554b010b588bf478895528629b3113b5fb6f09123d6b1716212a5897b091dafd988f13a54b533185ea5464874af6828912a1d24052abd0ed74b25134311213a5e9ec2f66a5aa25d21b31121ee10bd7ebb52b5339862b542562254d6f768399ec9393bb7a245053f5eb65159abf5098984c95231462b55e30f095398909e4488913c85126d2ad5789b30106ac04e60b1709ab019c823e7ac518a314f30118a2448ea7a4da5602d578d6e4657)))
(br 91
(br 73
(br 126
(k 8 5 12 0x9ed051718aa98b554dab111198a848c5d1f946aa1133d0ddaaaa4da830d526b131419aa8e2a1f2d90ea6aa2aed988830ca3ea8d21aa8485aaed07d0fa5f51be63e91076d14789179ea6e8212f3b12f112429e937236ac04368d5316461066d44892a3e9f94144bb476c5d233586ab151f4264227f353147c952788a97ac7e26c9131449375c8839ac6ccc66a8486b0978126e35d74f11372a5da3c60295ac896d5d3f12e8a9f425e5a28cf18a8bd6ccc4c58984db544b851cd67e28e62ed05d28d1144b16431d)
(k 8 5 13 0x5aa430117a2b2bda0a031709eb145ab7682ff1134556a628494abe45484a642834052a2f45d1f29b48b54a9abe44df2122bd1ba957f84896aff3e62a112952f444ad6031d115256c5192dd7091518a6eb2447e324a5bae116a256b536a2644ca30ea956ec46a60dd9c8bd48a8c2551f6ec4df23c41c5554a854a5642dd1e2112975ac04788896e93715388d567b15115449921e49ea2b375ab163b09088c26a644c95b14ed12b89b7428d7b01a0941044e2b417fb142128188ad45aa8289af42056a7697ca09095e88ac244551eff5a9b47f822c8f133a8695a94144d7a06917626ff54889bfd32dd8e8164114d6dd44ad4a08f148879272dd13f78c756a133392722462b4136c4df2d9))
(br 143
(k 8 5 13 0x7ebb4629da2d4e19e9e43855b8785d76a5427ac58482136f9ed4e2214d848b578cf429491bb9ec6e848cf5b3417f93926491769090f1a0a546c91d17431aa17cea2f4ed8782fcac2f51276c3c16b113fe563d4d513b7ebb61e6b9e8b5384202794bb54375c276876c3c76c067743909cc506226a87e8fd9abe47c9fa152c12e85e9cc9b0c129459199ad12ed8783dbb47c88a975da63488a903ead52ec511126af97e9e28964c4c80880922d914a4052ac50a6c26b229b093e86cbd65a245fa6ea25f20b544c3c87d4e22112f5112fd404448fa1fa7d2fa45daa3)
(br 53
(br 128
(k 7 5 13 0x112a56cbfc4744756b3b47a0c849da3657a6a88bc3c3081ed052d264e6d9528e13551d45d6b43136504d95e9aa3540ae5920d12d952852914e1136d5089649b31d5ac8c3b46494b233d8b53b452878a5a73add8c9e8b564c8e3a07d5aa6dab2120e476123c48ec25063c4a08d54764222a4bbf6aa9b1e28391a5476a1228296b64f152896be56a182a54c8788f1349f3614252aa3)
(br 118
(k 7 5 11 0x99132630a33d60e52df228e72831392268244e524e49ccd5ea25b4f4e5f30f03ace51e0a9899461ce823e65b1d0f939c3d1244c5e88952be489913a786d262295f289a5bd4295f27f839a961f8341b649a8a10fa892a489ab72d8e841a84990c522a2439896a26269727aa987957157398bcd0512972a5211524c94144cf592fd)
(br 108
(k 8 5 12 0x1ba8ec24106dd9586eca422656a53d89ea56c50a99592b9eb76822941854b23132788c52968220c99282a5b189b0ba8391cf45282ca96821124c88926682a96ec4e3aff0756e97a5290f08995b74315124c93d8a952fda9844b145293d89b743150f449328a952fda09092d48107525a895e96a9b0b52a5068f226990892c93d6e8aab7612a58ec441072d5a97a3744ac4c69a929a56a564b3b754a4cc747e8dd5a892cb4dd52942835190f1428314a41d6626f9)
(k 7 5 11 0x11116b391c23f47b8892d7c84a5116ec26728302ebf5063c67a282fd898fd1e23c6b64b51c74444205121f52f1d7a87d23b5b7c82247b888976abd4478faf960890bfc6a9f33943c448449749eaf51ec978848d9321097398790ac9a63a895188892d8ea242b71d44c8454d933d16d85fa12b70cf43e672f11c2153899f5297cc3c478fd50b242d6aa87c7612c5))))
(k 8 5 13 0x122a30b2a182c8f93ea8d1301096a530f89887a82895181f6ae6319251a25faed0bd2d44cc84c62a54323a265ba2457a5acc62603bbe512b52f546d91322a43aa64be1f47731870a3b013547eb1646444e11e44d91195911c1a76212224d956e1e3b60277a19cc1eb5b87844d6cc97e9b22d44b9224db5603239084da223c43c61f3521e21ee1a1c258a7698d2a21e3f4a164b148792288b6425a94c3c9692d9a89ea46622a70f50bf5da62d6e2657))))
(br 138
(k 8 5 15 0x29496c442463b2723a70c1c364299d4356866b8e83f52a3d8c1385113991d1b27ec4526579bd7c1226c8aa84dd56231d1418eb55fa579b9013066b93c8c4c899286122539191c48a6a0b280be4366471d4ca4e4e1ec7323b1306e6b1578e962928488b97ec748e475329383bfc2963a418294af1d20ec62046aa4546254911fa4a86b0bd809ed232307d14a38a24ae3f47e9c474a1236a8a7ea74d98e8891aa6b809cc80844c743e503010a5205f26aa446ea3ad852be452b54888a58ed4c245aa0919a94a2960e4b388b11fad52ea0c354f94e88896602a314a5d6a613afd5e8fd405aa3e49a8bdb9c74888f94093244c05475b3f82e4c51129295dfa1fd46bd18a4244e65659518594c9d22449bba49c9ea992bbe52717)
(br 128
(k 8 5 11 0x4e532f5064c263aa50a5788a0c8e0ed51f21f2d9102f55e8f952828cc17abe478b56961279ec8d622f4919e24b49160bd45289cc8c0fea34cd34da2770778b54b3670fd1ff1d4e8ff3e43fe131d5288389b123412c646fd0fd8b883c8d227b11d3f62ea35e89b26e5706b9194b4d2be49e3a2962ef124e49d36fd6ad5449daa6088b9fd061fa6aa543f63a6aa76461ac444fe4ac5d460e71d3c4193238e962fd1fa246f98ba8c49e4678b5526c5)
(br 108
(k 8 5 12 0x26a51c24919e23c4b3c9eb6fd0a38e9173d88ea247b49c8e91d93d6dfb110e61cc50e3a2646e6b24e2e264608fd1331d9191c8e94144a4e4eff04cc9d223c4713a83995caaa4d2a21f2d1178ea7249c52e5b790799acc5329d7a84892724e917aa6422e93c8c8ba4d327507512251ce6ce3d49128e629d0f50c2a398a55ba4949bd54889ec9288b9ac38a5325488934aa8d7a49493c247b3049b88b9fd06284919269d8ea8d8af9)
(br 98
(k 8 5 12 0x43c39c1c9aab628c948abd4d929383c5c4189313d3ec8682ff1314ea4a1ff5b08983d748782ca4d2b2630f6a90f51a766af910f509fe285f2c10c9458419ec49ba562192930a3ad8a520f39306ba7a9f425546bd21e45d469d7c89b88bd6dd21ff2783d0c93a6e052a74b35b74a4c9b9278ba8e3b091f257d1648c731093ca4d2a12a41c2fc9d26710795366ea34491d15311263230a9888a99192e1e444932630f116498ff22cf71d24e22ca6b13a84ea248b22e88a3a4ea1222f2758a4d9224c8eaf455d3798be44e9450e71d44b2445df21fe839ce3b091239bac6a255449a56b124ed512648e4e24c898bb267afd)
(k 7 5 10 0x22ba449dfe2a683143a0c9e2e4dc45d92a90d664c9e46fd00fedd4cbe62e354f517a325ab350ea3f9464e53b3fcc2dd83852d546ec7417b178ea8e122f5622f44dc74254a56e895b753249438a5498a1e8ea9546f924e49d177c917878831cc9889ab2676612631783b548e9f222ef951c253b29)))))))
(br 137
(br 91
(br 108
(br 124
(k 6 5 8 0x43c35cad291bb111ba35c4da82938a8dd475e32508fa6ca0a564ae4a895e88788750c7d8afd14149478a457a0aa54cda78a2452d1f8ba858a3745122a62d3c47de287a056b39)
(k 8 5 16 0x12d39caca392b6ed2c3998205f47ce723306c6fd0fd9a85ebf6561bb29294f60a94fdfb2b0996ece6821156ed043594145c7c6e8a5438ee0fd4e6828c8a1ce5ba0ea9714b212cd6cd62732322a9712e91964505239cb75263f53d0ea91ce63f630fd3a8f12c817275adce5ba0b2272616e91c172756ea2d273f8ebfc2963a16aa99af2d14a52cea95b76120d747cca13110f3f32d066abd23e40b149c9322a6c612662c750e757ec444a5414863a50c50696750a96ec7449852ceaa9d068e116dd52e531512954e3b2d7a839a5ad70a398a3296a44446c62ba899fa32757e91f1ae1355cd263e8913f9289fd666a7523e47439d4e5a47d154748ad1e4a54d1d12e224a12c2bed4e2b4112f353abd61eed))
(br 118
(k 8 5 13 0x415211ea4154690a0c15d1f5c91fa990723f05a3a447484a4c315a38831321dcf22527d30c5428506a9021df34b948c4d63a435937632b9214a482aa44c9ea2643ca0cfa0af5348c54ba4d422e434707592a5247c3a95c3e8ea1d6966b4b925415521f43aae4358baa38ad0425b1525b497ad4d130f152414305532d8f90508398c6498912ae9698a95d0e60eb493cc545a512aed6e6b41a393b4142a6772d26241499132573989512a894663a58d220e91f4e69764a6c4c5658291d1aaa996c7eae193251532d0d711291b294182a5a0ea22cfa7364cd44eeca2a65b1f9f8e93246bc944acb403f649ce769b12d4ecd60fa58549509ce8f3509fcb4fa25d2a2771db092d23b5d19221ce6970751423a8754cd4e6b1513b9fa2a22b53474eaa9a496912f3f2553d7cc7e1efd)
(br 98
(k 8 5 12 0xb5a5be46ac143560b4711d7a91582898ba42055b47cfb397c8969ab051578a9394a66a9ebe5830f192354ff9e97a113179693d21e7ccc428e0b2d25a9e8950ba8951ca42fa5a1f2d74ad6c0ea41506955e9051ab3db4d1e9620a51a245060a6aa54519261d52abd08964cb63ef112d3692d399174b6b6414828d59ebc491ce4ea4e59235498c149e93d82a5ad7014d129745b26ae454255f2f14b4356727889e9e49dd260a75023a2516c99f88b0e68723a7c8e69787bf464826abda3c1e96276a3cc432663572569dcfc4a6ae3263e35c3267ea1b29ee0a25c25cf7052732d20a14296d7eca1932da9cfc9e97a8f8257655acf464cb4d34b88849822cf5af051314e4fa50b24142c9afcfc4c5fa057399f49acc455d4f3eca4d64a49ed4e3f0f1ae45e7a28b4f5e887b05110c943ce4fa4e4d7142c98fd2df309)
(br 73
(k 8 5 14 0x12d122d545c4e5231d0b55163aff25b053e46ea3a4c60a255f3571aa3552223a895a891125a9ad5f33f1aa968d5828a913936bd5924846ea646a8ddadd74414ff9ebc4475234aaa5393a9234148ea46f54887ccf44e5f2376ba8b272376b64b43eb55ae73ab82ba24a3089788d5548947886d23a8b3a88748d7482882ad4fa35488c74be4b43eb55ae739fbf4648dd888c9828789933d4e5f2277051aef99fc245e9aa2d705518f91057caf47c92a3ab7613291fe255460eb051f31d5a86aa3ab52f52226a232d53ec8c9193148e0b4709cc8c1e5316aa3b05a3c7dfa5040d56ba3b3d8f88b426564742b9b45e8ea0ea7328cd65fa3c148e91d11db1a463eff1e2488f184be6ae504375e31d1222e4ffa08b5131b1bf63b0520a1229b122b90f2348915c9f5fad526a26d090f17ec7d226bbe67f15)
(br 138
(k 7 5 11 0x10f55c95a96256a4d3e1e10fa5ca4519532bab9ac1af41a588ebc46ba3b3dabc7c1fa57b2963123678fc8c2457a4ac5ca64ae524651e2994a63a27a6ed0c6eaa4a585ea4573671fa7da0d1c3ea3e3746e86b7ed0672287631faab9211239abf6c66b07e94c91b1c7e3aff0918f91f5a89a89cc3e3efd23e35ad49c9066baf4a24e4fd14ad70a32f8792ba44faf9)
(k 8 5 13 0x2732308125a45358978e89ea5c1227ba5af58305272f90918e8a0d0c27f0f4cc74519232d8296343d3f27e2a61ee913f87a652d529051931d5a81ce3a5a9d5baf11ba272dd888dd122bd0ea1d4e657828d743df3091925e8d73c4d232464c46a64b45e9233148c8887f9f672445524e5e245e5b5b8e8f1247397c8829318ebc43c91d9c95277097649113e488c84a68b1ba828f9415ae73ab8871e2548778ec14788f182b5c518f17ca44c99f939276532a73f48c3d854dacb5cee3b0526226a690971e9ad6a3c5394abe61efd))))))
(br 107
(br 106
(k 7 5 9 0x254a49271d1b562e50fa7c891129474fb0f4e91f4756a48c24d3af928e2944e9ec9535d2c28cf9398f949c7d8af123a2e52612a48cb49086d96b25da4b43d8ca93b241ae1f159a898cb43e522c90a339b14174bd4a8a3488a3264f69d0fa2d946414a307d2995cda7ca4e3efd)
(br 126
(k 8 5 12 0x14118b4d0475b32d448893dc440813dc753a4ed352d48b28717445121268909e88a5c4ba2f0911f889ed8ac91315e88b9cca314338911205468bad488a760e693a387b98af5120ea116a340ad454686bd0b95ea4e2a4b5254444492e2f6764553f4904c64e6988a8c22cc9508a313f57449ec5bc51d4e621b4494e251d4e7f0962c141059ac7c935189a9ed92282d909ca24a6414e71f5e89fa8d0f073494f6c9139272abd249d2982267b5f4fcf624d471f62be45052d5e854cb5721ec3da248295b96af49697ab90b8299ccc91124587325c8e9f2955ca648aa1e7c92d43d2a0f2a10e648496cc4ca8962a8c4c515a391515e7e1324e9cd1796915879ee3e1ed153e47c88ec54f951a5450449448892e422572733daf41d34309f2713a974c89fa8e733db266aed)
(k 7 5 11 0x8f9419a9413c526588508695286d84c141c54a24db224e128ebe41b4d258ad64aa30bda09ca2246ca5ce51422a636d5e0a2865ac5039d342c4da23f4d44c9c314b138cfe0aa384c444fe3e23a938288b87b47e0b095e911109213178f90f22a7d58c156ae9)))
(br 131
(br 73
(k 6 5 10 0x5c9cd92ed20a8e89888b48c168e2e5ff15314589397cc246e9463550906a984eadd238d59394728f053fe2a0f93553a449658af128e45dda27e4b4caabbb45c9192e4e62e519a3c55aae5)
(br 63
(k 7 5 9 0x7352c82909396b6395db3f105789fa7286ebc6521cca526a39c162b531e29c9da4e49cbc44eb14ed1e2629da174c637abc5c589e22c6221cd41374c5116549cab1828911320e45d45858b94664714208e594e9cdaa4a42e9eb1510611341112a4c3e6afd26a4d61e4c45093b358cb95db47)
(k 8 5 12 0x44cb455dfb412727fc54849292aeff8a81cd12e5769643d6125892d152fd25a4fe324b6960f74b9ab95da1cc94bb4948e5a5bfe2a7d21e394fd2525254252663051296aa762a0bf0f030692a128e6a52ca398b941d68250450c3e6afd76847064b5642356961849d1ca7387a1d8a43c4c696253432933182894b553b1517a22c7b72838a1c56e2a415528b7eac422492aa494b561e2973109ac64fb0f0a5a933544a8dca4d427f419a9f422d1239cc5faed04acd61e43e963d86aa5460a248e9fa4144e94ad587a1ce63f478b541eddaa94583963a4751b145f47)))
(br 106
(k 8 5 14 0xf9252a128e4392121e4eed0be3f8550fa7912a4e88364974376876308e2e87a8b9c92345c6e87598c9e7a07b8ea47472471708b3a836a4d932762891d1c648a11929b21e64cd68e4b5578b9cc3a843a4d932776bf426c64cd496c5ce61233ecd64e0f74709391c9d62247270da2526d93ac60ae509b938a3b749394af92970f4e821e1e7f13d13a7194d1c2e93a5962bc4af88748e4e14b15eaf290a153632305322447d30573051314c84ea1d06116991424c9ecea3743fa2c5ca1c4d9725748bf68f15)
(br 126
(k 8 5 12 0x54c7f1265e8a350943286a97698a50c316575b2723b4fa62a4eaf1722250c50b6458b14ed8b9530e62c48a9f464b1646872821f2ed3e8b162c5d27272624d6c648c3a9ff315e91d1ba771ba2325ca4526265121eceb058a9112df056292324a48e3aa106092354d043aa843acc4ae9b020d46770e657a985262b0f8e83ab06821434122b0f3dcd5da0e2870e23241ed9251454aa324f2570714e8713e917232ed2e9fc238a615c1b5265362823a2431b748286491dba53a183b9d533630c93883e87d6e94c879ed0e3ba2d6347)
(k 8 5 11 0xbd22e1934543843b2552c514b3a8dd94821e3aa16284d95c58cfddae5136d914b4e8ff8a9153748aa841232798be46ec45b2990ed1db05a387690982d1e4e0b217a593fbe43150592bc47c8f96287c9fd063e6730920ae58ba8c728dd6c872a1d8a364262756c8909d58b47a087b374ab89889aa5286dda39fc9492787a12c58287d36492942c57c94149c22e8221c43a2c43d2cf7151ea1eb153da0c08990d1e964fe0a1373103acc512a1a9b9450a4e13650e2a54d0491850d064252e6a14c549ed0e26caef5a3c3ddac1))))))
(br 91
(br 108
(k 8 5 14 0x4e44f61e4549ec3e83010c5244489a50facbf44849ed2e2e47cdd0bb210c511367122fdb1cf62a3c4729015067b152324fe7a0e52ea96423942cf638acf4555ca2ec86834d0999ebf4d21434d3743167a8113d8a8f1a6a9427b15a5cfcf623f3d1422854a5058b210b98fbf450872a4d0e4844ccf4d73914d528e54c90650c396929cc8490cad273f8ebfc28d4a2e496a2aa55e94114b3d2b72d8e88fc7498931628c54ba24a918a23f1d11f8ecfccaa308362cf5fb111110c236a4d0623f25295220dd88cb45ebf449511968b52f6723d4506224d4bd9cd6e2b671391276b8e85a94b11accfd4610f2627936b140d683272d78a9398791522e35e2b2548af42026b096d8cd72b8a83765a2062b631454762aa311d87915ada1e22a59e8b516add021e3f1548af42f5224b5ae1af1f8bc9420d0f98c4696f9)
(br 138
(br 165
(k 6 5 9 0x41488be42f60a3fc5e9edeac114d829f2f10a1af5e2708e113d35be5ea4e4496ee3d4f1b79ac7089ea25eb47419410d59ea5af16b87f9a5cac5)
(br 135
(k 7 5 10 0x222d51ea6bbe4889f2571aa6bc7c506226a9413e44bb54d61faf92fa8e8f5a18f56bc4512445614e4349aa224957c8f58b5b1fa44488a86719f8732865c9de9e5147ecfd432220f23ea5dab4f358d51457e8fd446c650ca1d4549b5cfe3e5945ca52d5a3c141aac53686acd4faa393913662c4480b56b721)
(k 8 5 13 0x12d4e46e9e2112f57ed04a09eaf91c27c9aa355ae44488a05ca354f938506a329a88817c6b44ae45349b8ec45fa1ab1d25aa0c446aa8222e6b4d1fa40445923896a935376833951d6ca08fd0fdad8932b74934d049cc75fe504a0bf6220fa912d4a3146184795a9acfd6a8d518ac1122fd7ccf43e9324ae9a7e92b3f63a515f21f43c92275106c51ba1e56a4646b3c5523e47eae522936ac14a686b8ea9b888fd444d2139536b6ff0393e9fb11a085c8ff415329327af1126a08b90a121c46b695bf63a4ac95bf4c51ae5263b016ac846e86e97b05a29217f812ad749c144f4499af05a1849c15aa910ff9e8f982ad4809434f482a4e3b21788d514382a4c12a69709aa1aa9382a8c3fcd66286a93305498b92650195c85ca444a3a5615248b54f949c149cbfc49835a8d058f8445372195c75fb3f)))
(br 98
(br 126
(k 8 5 11 0x25d390973e63a9e8f982a04789219ca845660a151829cc1ce0b636495120a7ccf61e8912e3e53d9c8f124339509475644f68b111054f5e29cd8c8e8f12227cd167b0f449594e434a2301126969394089344942c90951aa6b2226492f5b9ec3c2f6110178890b24325394388eb26435b5083e5928f101a0a0c7c8f9aca547cc14648d21a4f94acf5024449289cc46b71d121ad9059289cc467ac9105929119ecfc06964cec0d6c94bd6e7b0f4490c8e92b9e87ace44a8f359808891e40be953cbc425e228ecfc12b111e6b21ee7b393a84b5e3630f22727944cf48892d78c15931f)
(k 7 5 10 0xe123b053e4349117cd2c41692649117ca5c1c35d2c2a38fb1d90a7b391f235488be67a3e5211f33d2423560b2d4b8f94852d1aa7ccf672c10c983864d960a2d46ad2c505926ac3e7a07982a8c1ab05518f65a20a810f9a5a0f45082a0d2aa31472531f6a8f94f6730f5ebc44e59288820f1d64a1d020ff64907212428796588cb48386951883ce6431d509292221ff4b949a52ae5))
(br 128
(br 135
(k 7 5 10 0x4a952770f25912aadb5c7289b4a935137472d60a7d16a2d67a27ad54aaf49a9118f9ea2b711354f54a8f13d4255ab559ebf42b8577a8b24e5ae0f982ad65a1f2b53e86512ec10ca955e87d2231f10f3d7ea245960a255aa1ab396b91112e2651172a9425cae7cad65a3e41d6224b5f2b510588b94172e52551f4bb54fa25c4b9aa95147a0a72f516a788897a8951ead5aacf5fa6b)
(k 8 5 11 0xd51aa122d55ece4529395ecb40ae2544a935358a2d76ace4fa2831196b94326ca22f55111b0d9e820fa23c6bb3c843492247c419acf24e45e9e26b28a55aa48488d0424672d57a9110f220cd2a3048d6e6b590f25c86b64c8490a22898ebf4488914963a23b2d5284f44ac7d231d6a89511d6a90549a457a3546aaf424daa0d6c992c756a3546a8eab91c224dab19165a1a232d14612a4db560a20a9b2832d889f5ca354a09418895523e1e69a49b552b591ab210bd8886b518970974ac7c2e63f6bac828d26d590c75fb3f))
(k 8 5 13 0x7c9ab0506e9f424536d582b9492856e3b397f81e68ad524a25c4a985ab3f828b921c2e49ac91e23e9534452a752a22a6ba54522444eb05111348b52a5aa4ad923e51948cf48888cb560a3542a5926ac642a59311a28648eb6b2a23ac163b3f7e8bd4144a840c744bb24d64d46b52c7ac45f20e66b1231d3e60ab51ba27b1d7f8f516b1d878ff131a594b9da44255223d8914fe3b4382bc4ac8698b8bd23aa90acaf63b398883bc760a1f3170ea54c15224f482bc592474953e42a68a2563a20a9764c467e0bd8ea544752a750915a8534e52af912ec913b5a895d4d65889f33d0fa3e52e789530587bf5131f)))))
(br 107
(br 106
(k 8 5 12 0x8f06b3687d3c87d0fb39139324fb3dad86b0d67d4b8791ad222448f9e4418fca34ec045052a0f6a3244518c239a544889ec3d2a757690f21e511394fe2aa324e3182da8c309eed66b3e825295a5962466caed09523e968ad34da1b441a741399e94ca3359f56a0d67d24c3a895121309d63ab10889acfa58ad60ae509fc7cfa23e7d4c83d93d0f31f3ec3d3a0d67d0793ec84a521e21e7b90a76023248e81acea834e8b59ac1c8b2a33ec056a2743c80bf6349cfa9d51c545192a13ba18f7211263ca8d3b0124224ea39e92996841cb5430514327b5b2831f06151a86a53e8831063f106a34ec3d8af1)
(k 7 5 10 0x1ec62a030f0b1c5e02ed22a4f5e2f90c50978eac59212a76c05ca3151d08796ac582975e224c9d4c876c0445de2f925a5081ecb54b050b1808f182ad54725044a0ac50c936a83012b8185925727b5b5890123f0523eb1518a3146592c441602588b151ad5ca14a45d6214aa362be5b311))
(br 126
(br 147
(k 8 5 11 0xd50e6750fa62a1ea310622501116c508b6297e0e1aa0da454e34358a2c8e2c43a8d9456864712a7d10f144754ab14414d27cb050e43080a8d121f28948827a24ee45422b050e6b146122a32f87d141649e4991f2648c96ab1445c043151622ce21397e0e1f458a2412289b597c09248b54fa3246aa44e28b13d04edae7a7d6491548be43988cdaca626501839d48e2ab0112ab10b14a8c962a2c7518a83be50e93)
(k 8 5 12 0x13920262c76b767082aa454bb476cc66f6b0ee354a38918ad162ea3232465524ae2a45472c446a8488fae52991522b651cb113d95c298532ba4e6e20aa92322849b8888ccae2a7b0dd72a8e8e0a1ddd52870a94387b0fa5314331672932bcdc446aa8291118a739b8809118a90c54ac50e51cae3b3f0ed19361a185167e7bbb83b50f4383864aa56b1ec9e87b4e5152187b58d9c456823552d9e9431533d13d8adde8b170c51db45bb8ed18b1d43952515010bd28c4aa1e3ac518a3b68ab19cc1eb6153071330123a648314ef3d6ace44e88b649391da356724da2876e0e3b610f63b47b2b8870a1439ec7695c1ecaed59c88e8a13da1c5091da195e2a431924f51d76a6c3b8ae2f4a9838a92b7450ee8b3dac68f0f))
(br 108
(k 6 5 9 0x4e48abe49389bc5440c5c4dcf58ac95f2a306d3169a07b8aa65ba28445cf6ff7686b284c57cb043a8a349e3a2f44dcdd4c9173d9d443e624c480c9d469524a45d2751a75f311)
(br 114
(k 8 5 13 0x31443bb452c84285da439b4911da0a176d1e4b0f043bb60e51e7e314f50fb3f9089fd9c14a5151287768a596287b3a2f5b20220f45475da58d1e1f1120224a918a8571ec122a50f66d35c060a26c83d045049fd34a143839d0d125722e1b6024149ad167e50c3ad161e7b76b0451cee12a43d12c58381421ad127ba5c1dda4dc304dd44907499cc88c560aa30fa2564e49c0eb4745c744a9b5621cc5048b28e8e7714a4884992253123274e964528834e89d489ae0252ca285cd164e2e61eed0b9878ed1229d93c060ed5)
(k 7 5 12 0x12d24f0535428f2d349522728b6a93d7cb143b90749c0fcf6a91f2a143877129a2984908459ee5aa08872aaa43b90e0eed532c9c838779390f39ad8839452e4f68727280a867707b4c9363d49b9c95e8eed0495db45045935daf5878439ac894892b27251d2b82c84910a0d2cf24592182c3e8649c14b453dc1480b5420dda62be54715))))))))
(br 81
(br 141
(br 91
(br 120
(k 7 5 11 0x9abf4429094ab149c8f591c0438880c8cd648d2a932522728543e2e2042d495a7a6c295ea85918a121498ce42848b254809013da14d7232024f61f296281e5ba9549b542951d3584d61e4cbf44d61edd8f90921337109475234aca4899378ec5526474226622729ba049aa6e8aa263ab51224491d0d28335a95b24e4554d3310692470f041a14d34d98bf420d0a23e79227154aaf58af9)
(br 110
(k 7 5 11 0x226f90937cc24112f93548e38442672f9b59111f25cc24212f98fa24b111616b4d4485894a8b10952a2622d92ccac709624244a5ea29473a2be5b21ec398899cb65da354ed212227396cbe666830f6424994a5f247ca29c339106613f5624a4948f4224997ace5db0f0514958aa4e12294bd2b62583ea0e931ea649b9da22c8926a9b9ce236f08920ca11124cbb60e2d6233920e88c55b31d)
(br 90
(br 142
(k 7 5 12 0x1232243e69ac522226c8922e9aa4df217b110d2204932d89305b3ea05679b89391be4c2d926617b017ed74998f962a1244456e6e24d7af96cce420234b664648e7a48d13247511f23e66e102f94f646d9ad84e5137cb64224e709999132b6225099ecdc204891a4d69ec8d2715)
(br 124
(k 8 5 11 0xfd17a848fd1fb4d5887ecac96c3d131f29a4494d3e81ad3ea69f66a22487931505fb3338499834cc5fb4d39b1427c8b93e619687d0fa2265673988418833c92d40888984fa9f1311f69a2228b9865a20d7b2ba592d22456cf5969f672d922e7aa5a049ce4faf55ec040d23e94544e66836c8e11c3330d28562848d3e7d4988bcad01448936a824e7e4716ca2a2684ce4969621ad2a2135545ca292349944fa9f404a48f5aa9238b9c251484c5ce199a0d0315)
(k 7 5 12 0x84a5480b641ad3e48d2a932468a92621e6b0d72380b5448d8a4b6020935ec54628932f62b3584b8433a02535626c8fd2127ec5c48dfa424709ce7ac50afcc5237e8bd1a42dac49f84c5427e2a5eb6452a1e2f470b54b191c04d60fd4497b0f139849fa27db211534bf58a630b14f89fa5a1f538f88aa5489213391157e88f9b29b9378aa467d2fa7c2f912224354d65f91c052711)))
(k 8 5 12 0x305ab011236aac43f5aa11273708851127327242b55f2c5112224631ac6a8bd0a4d5251126109fa2ce582ed1fa5ad8a45cc1768fd1fa708709aa95aec040fe2e7088530652c527e22582edc18bd3547eac43f5aa7091d3042f4e6fd7cb1417a737c982ed9989ab64329aab11f229485918a56c8f93f4d5588bd2c452b65da6b8ca0c848993e63e1f5622648325a58a8a41a05b2264b12544290f8f88558c45fa3f44544ac7dfa69109349290da304bb334185d42be48eb858a4b4216922548544c43d0b317cbf48a9238cac5aa0f441d8a9120e1173d9f2f5a58d720caf9962ad91316ba3a1ae419b702106d742bf458857e662460f156cc6450512314b644d0a4d492bd49aa526160c3ddaa1))))
(k 8 5 13 0x7098b3717b0708ebf6be2023f1011f9424048ec5532fd6aa9c78896a24fe708c51b2611223d6026b10a3d498a3a3c4d29921280a147ea71e222b4f4448a9e223a719c89d321ad0a7f5e8fd1fb551fa1fa9135b14429014d9fc789423f448dfb1510232bc5324053529efd12b24701285fa3f42a9dab17093a6e3f7c89b922f910193b55fa23b0921222afda885d273450967f7c8788fda0939425f227488272aa629fc3f98b4124af9808a083d965e3011358aa4afd115245e30912a38937246120fa3fad498a6f392cbe63abd15b8eb862e930c56083554e838089929c2169a9bb15e206d80ad443d4ec1020646a760a6462880b556aa514223a8f3556ab10d5304f20fd6ab1411560bf5aaa7508969fc53e464e9fac5789ee2e1c2b51faf104de2afd6a83cc5452c05e3170b509d16a3153b4b35bc4ed80c8d3ed7))
(br 91
(br 120
(k 8 5 11 0x29494dac4f91d458536aea53dd1cf9087cc63a26c45a7e463d48789f96a94f6294fd252dd052d05ba997cc7c17d7a3562a27cf909191c5516aba4c418a53d841c6b41a94496724e63ab57cb644f90a21442be61e3e43e47cc5ea63e53d14abda3a0c247052ea243e4ba2f441d34d285a58449743c86343e5220c7991b544c54ba687920c48dab0f7ebe5160f9416d34724621494a85f245c27daf1f27b478289128e835ed2cf6c5)
(br 135
(k 8 5 10 0x2e44fc8c215422e460ca5ba7b0b58e97227e461aeb9304f71516a949722e440a54990fd40ad62af90857e88b43a525c93d3f5291bab98287d1728c8b9283234283da1e72fd6aac4359233e47ca86522463ca2c4d52914305419053c9ac0d6a114298a15f248c2850ef99cbf5aac50bd286b60459f693155c87ca1443a2c3c8a11e485439edaa24ad51bb2924a949843da4210e6e9f57206b9abe5296ac5582ed)
(k 8 5 14 0x27c7b1292472b4189f82841923056ab1412944b7491a59051ccd541bb46a9ba354d651c2c4dd5c9336ad7d160455aab1316a72b2a73f062a2c8296281b592b9fd1c3d8dd10562882d75627b6accd062650523a2e4914d86eae5171f0dd5c9aa5e4d62d48b8fa4c2d62a4288ab75724652b28e8f91f8bce4a0abb156aac42b6a10f28b6ab14162b995862a2a39cad26414b122e3f3f91bf48f8f6498b53e58a14b5ac4418d62f907b8a92610715085368613ed2d6305095ac52d888b17cd4d022969f2c427d113e512dd5c91522b470b18adac3d60aa109f829f249b7653090655e888d15095283d43e6971594bb48eb15420d2499371117a8ebe442622475f224c475f24b62e5e9aea6815a849a46afbe47c899be65622b538e8f532ca488ae5bad9)))
(k 8 5 12 0x10229dfad514ae51b22947e9b2997687ea96ed0fd5eb64ee03cae5fabd20a2861e43c42a8442a65fad55384a5da39697478382968976a9420506628c57e85ca45b236448b15e2bd10a78885285ca395da4e43e696f162b562e7b1e23d9113e5072b63e54e7b5e8828f92ccac7c8e53684cbf440b94f6a76a81226d53b547b9187eccc788f92727cc2483bc44ebf44c4be915ecae2e9304098ad51ca84ac656062b55e2f921205d6ab15e30502c5434b43c252c56abc5f229c6ac54a3b94315aaf182c8cf62e50912b12782c8daaf14984ead43162e20cb90899188b1ec3dc5d2341b15f2f1093129848c5788f124e2b5f16c8ac8e562c4849e23c4be6b0c5788848a578b15067b0c56aa4a18af13d82458af14563f23a5c153ed7)))
(br 91
(br 120
(k 7 5 11 0x5088da54d71d0879fa952d4d7050fd4a96a50be45159217448d3f059693b48d1722ef913b64c15fa1f2fd4743a9e52a1177eb2458e2f1d23a755ac7c2f498ba50617a838d80895ac76c7233a62a15a44ad4928919c9454e62e282b515c929fb3b9fc8e3e932420a16eca4bd9c89c9ea9712617a97adcfc569071b8e828c7d2511f8aaf444ad5f2d9)
(br 108
(k 8 5 12 0x4c972ed0f53e8ad768ff17a2c4fa758ca0c43c757691f494929d2484f928a53152524447f9e63e75568b907d91a5a3fcea4558d7a971fa09991abb397c88ac844948af95683998c87a652911b96bd4929218aab44561e7576a84948b9444973a892c8c7ca5e3a2643fd33152f42c5fe8790f3c8b14b9d6f2139115fe750733aa666212ebd0ea47441ce5feb10f2993e92910f2bc6c4e4fa569351393ebd4e6f926a4e63a4e62a0773a9adeaff50b7426347a591d222bd7c8568733191d2b62a23a8a9f57af98d9112363e66624e7f2b2223e57b392365ec75feb5)
(br 138
(k 8 5 11 0xa13743fc993385d2f63e0f2b996c144b50a414f210a79a586ad1d0641522484b987bb420456ba4568ad5cd360b090ea51c6aa66b12f2a69d2938c83a526810a1b5b54ff8287f9db1911d4cd727fc152e2b7530f9b5aa67aa043b57a04a99d136b82ae61e1676ab74a28b16a9f51f20a1eaa99f502272556aa8450cfc5e8f51f31f4084bc7d730f91bf44765619c937c85ece44ba4682c74c17f93f0f21ea0c348f291ac5aab5)
(k 8 5 12 0x44425d2a5e91b5ac3c7c90f5092d5e9111f31b5a89716a4fda60b090818b91d82821592bd17a12ebd40848a5c9d97ac95ccfe462e42f5732311b5ebe42144ba55730587bf45a8f23257a16b399f8dd2d4ad1028384a4c7c836a5c1931153464a1ef93ebd488ad6121416ad1c9594747e7f231730f0a3cfe324cc99a8499bfdba8785a9ab3f1721edab471ff1f918f482a421424d672ff3a87525687a2488a1f311fe3fc87cc67a43d733320a3a61f1f4a8830eaff5aa5dfab112d3e6c6252a111248652972e61e4cc98926d513d999cc9aaa650874b24bd135a9be4e70f0b1509531f4665c8751fe5925b1d05ec7d730f4490f2b47d142284f27539a5dfaed))))
(br 80
(k 6 5 9 0x58b54399253f61e570c12b8ed424c1ab8d5394849cab13dc5c1fac9264ce3551707eb24364fb573398e660f6e506498cce3246a9ccf74704cddafd64962262ed304464e699a37156ad5caeff)
(k 8 5 13 0xb107ece6665755c264ce3f4608e57ed1c6c9aa3b4b10c6997e876a658246e2b572bbfc6c8fd87887ca458b54ce093291aa58ccc58a0c6c84cb6499bf47a48490bf46ccccaf4725dfe474e50d52a5fab18b9ec78876b94226ae7cbf46c9056a84eb2439be5fb472ba4c878f1213331622654e998fc608b16a9e22c613571e22c612426667b8b8531326717a64c6c3c482822bf4fab11622d3394c94cce3048eaf4c939d5c354f1648fd3557a28efd102a7272d94c98c3f63a395923b482a42fd1fae5588991ca51dfa5704cce68e0da8172ac4648b1265fa7886d3c4991aa9daa7b7f8648b172c4472a2a232595ebf417a4cc647a4888cccd0572b541ec768f6e588c5c3643db96221f291ae4ff7e8489d43db95aa424ff8d85ec44d517a3abf47f8d93b6222d4ed7e91b3f478be5ab3d2ca9d2731))))))))
(br 107
(br 133
(br 85
(br 126
(br 57
(br 74
(k 8 5 12 0x1e4424f2bd096bb5731b04b532ed5c9b424c409a57a1ddea485c22568785582b840fcca1950f4b4da44c96cc4aaed4ca243d45ab84e243c9ec5c43c74c1657570795e97ccf151aa103252866f3388fa05ea414a9a1e990de524d22731f38ad5c274b3c2229a9c4224aa991aa20a9312725709d23f1421bcf23b5055e99eaef91020f26f708898deed629351da9a8893a657570eda085ad0535a9c9e0a105349326ab9499844a66ae62bb65b07)
(br 116
(k 7 5 12 0x40a244de2aa926a4ae0a1132b9b93789a64205126789323acf3c89ba2542c911241a6e33e664f52b2573721e33cce2a3e440b3e4a9d055988791ecf94e93928222d2b257539c937a68b798bd498c1421298b64cb3544af43d8bd388829927107d64a7512b5)
(br 130
(k 6 5 11 0x1310c93e95398a841ecfab920e1dc9088b3eb14b9a69371176398862a3f3122e9b3da245c889cb60e13c8b324ea99038a056ae1256a388b9ed12678b95060ee5)
(k 8 5 12 0x26467b545a82fa659e44b244e841a756ae10894c444b24ea3e5aa1165f49493a5b3162bb495864a76363e4454ea930e18a9f29d33844ad44cc678ba4d6e4043abb493b946a9ca394d596ae44e99ec94c9ac7ca2a4c437d5c8a9479accc40a62102b6a864a142b79ac9e821528e93d16f31938a947433c9cdec51535bcd44f87b45c566e13e1329d2a95735c1c6293a23ed54ccc4a983da745b9ae6a89968b90f6cf152509121ec839bd332d72c4c4962a13a328aa47c899ed8a8929a22499a989907b449336fa3cc65a49d354968222c36a641ee2abd1123565a4cc3dc55929d071458714ead5c224b4714224c3eadd3228e7b44dbc3482f9d4cf4cd05cb21))))
(br 138
(k 8 5 13 0x116754a92667c44499110e293b084ae229b44af4928b54e46b0ce1dd114e4ba9b41845c452624c4767222c6d50b157e137379b4448891bcf233c81244bab59eb245a92a2d488a56424f49f09512acf38a2c1dd6a26f114a98e6608b48ad434a543248a4aa24a3a1e4359248464cf4909c53e9d41820a95a3c843cafc3267a1227135450cf20b67947a557e1125ca560b2b0d517e82a54e28b49b8493895274a1172709e64a24e8b9889391e49e8325909270f211f435ca4f31828989333bd04267495ccdc2e66248424683254deae5042e6923396f37939bc9992782a6f3589bb40eeb776937549311379988345b3c44e0a774a877126f9041cf537338930cf5f23737c08831367727a3b99e66c94e94708348b244d6264f477418419a53182a256ae9)
(br 84
(k 7 5 12 0x3aadce913ae112f6a8d58689d709b43a5da314869d427e4f2f3b441b859209362b24d525e6ab9499a2644d22ed9684992f3ab9420d3ae112746d2a314ee31433a54f227c2fe4e316375323a8dd0cfa26713122673abb683072823e86f31a261aa4a98dc244dd2cf1ca12737396220da314fa1ace98386d49a3c41c1ca3f3d44c20cda9111341cbb1d4a824f078ed750f09320e7a4d627373aaddda23dc289)
(br 147
(br 73
(k 8 5 11 0x11f1716e8b12ae126a62b9432488a2e5ef52a623eb789905728bd23dc22dca09172f7ad343688f2dea61226aa273708b44d06ba23dc22822deb73d2832f7acc4898a08b982b949093b82b865625b5b05cc14df574589889c995da6f242c918f1f88997d6e3b4df4111222682728b922dc305a9c1c5f8812fc45c4ca22fd921bc3398c37a2cf22dcbf0d648cf65a1e46b27a8f113a999e824143693ad513db4879828bda0a55c2f9)
(br 137
(k 6 5 9 0x9f1121dd6e8b0a9cdc5bd05f20d72d5060e2e50708ba9add126f048be43ba6e22ea6895b95b54e0f3519e122d5264224b63f968a9b3e0ae5)
(k 8 5 16 0x20a7d2436520e729d472b6423d7e2fc8297e758389b20441d7f5d98bb49a9c24c507768671eacf648f94c495d4e1e41ced17f6102fcbd0220f2f4849f09f768bf7aaa64d3a8ed19ef53ed2445c0445e5e709c47a8f51da81226624c59e3152b27c385123d83931385f295a0895a054108bb9d64bf9b93d136ed1da4d99c1733d76be49792a45936cf19217eed0eac9095acd846792f1ecd6830731ccc2268226289282cf8882dd13415e911091a4949adb3c99c1d9222279193075f88907967b267a1d4889024e92224441cb523b4934a556ecf05cd4e6aa0c15ca03584f1acde915a92acf2b2143076490f38a744ea25c21d49516e9989aa3cb7a985f913411125b98b37aecc4a4a7639444c16a61125cd4cbf1ec1dda0f25f26f3d0d61ac759aa3c5f85fd4e6e6713a40b85f283)))
(br 156
(br 39
(k 7 5 9 0xcf74cdc74c843a43a66e8b67d0c92864ad51272c4c5059e4d444a86e58987acb447a87170de18a89d06ba33c43513417acbd07632dea18c513b353e65e4448988150e2ecf22ef9a0836a3c74adc74a263857288cc489870d95599ea22f9125ac88bd6511a188b5bb3e6f33)
(br 21
(k 8 5 13 0xa0a5a89287311d236687170e5ae90d4c5ea12af51eb559acbc4892a898791da6f45caebe5271f242b992112247c6cc44d54d52acfa186aa44484724d49a950f272b147c9d2d917a19ee964921192e98e8c93e64a9d12f889ca3245b9931d74a250605d4aa2ca09c22749539642474a9b25d30724a8fa5e494d94a92574be52622492be5611f33739627570709d2956789e9d21d26f44a2d06494d924b3d0cf8eba6a70f)
(k 8 5 15 0x4ab3cc50da33825683073e4d6811da315f217c673a59e7d18a22d9e3a5f2711474b64a3e66e0ed7cc952d9e8f933dd21d317b18e90b5488674ab3e1e18b0f41c8ea8287916b18d52a6709e67a74b3e8618a70937769b4928955e98af90bda089562c1c5c8b53552222c9b4d52acf9998c5a8f94041bd6e390512056e4d4a8bf19e7ca55b20baa11da796285e96a810e22f4f29f1c245d022dc3e667093ca544f46c9db5392a2e9135a0c99a6e2f5b233c6a9332d72c4c245064bc8fcb42451144e6f33368ed25e89d0489d5e0e0d548cf49eb85f2930bf12a8b36880862afcda8f12a749c4b617e728bf88cacbe17272a7a8f0f941e2f2b27cd63148fcf4102aaa624cd1711978c99ebd4e5498ed1da7495387933a1c5c5f83caf5d31d17e314e596845d8d333965f114188ea6e950d664ad496b962689)))
(k 7 5 11 0x50462c6c3a66f3103ca556acf0a6c6cad8e941643634485eba472c4470c6c33e4b051f24d48dcf486d06b62d4f5b9b265e1d2cf46c16b594959f439ba0ca389aba65e4be8231490bb416a728969a891daf9abc4c26acf978628999ab3c62be547a08e122674cc4f923ae54f44d874d0d161931d2b27541b3e6f33))))))
(br 114
(br 116
(k 7 5 13 0x26414188ccc2a8e682c3e3a950a1ccd061367387857d06f53790f454731750740a740c31d0c28aa731720a4551122b053e85d1a63a9521e23a4ce0e499c90520a550de8b1052ea462aa5418993983d66e8303d415071d6c840c144a922266421f43ed06670749adc4351252844c3e0a2c444c844491158cce0eb5)
(br 118
(k 8 5 12 0x54c8cb10a99e8c19862a9510f06d9ece43d8ef4b91a649c8b61751548836cb53916296896ac48cc4e667323a5265a5660b274c91d28f2d0553bac44b62a93c151f0725a22c4c84c9b6932d8393343c93c4c49cd649e261b435a5562630733691e4e46d5252a7791849d24b18ab549694190858ce6ae11344cb60e484408f644ac42c43baa6472507da092d089acccd630747b140da83528912331520241a9642133212430125a2664f0720e122b98a94b438294120c283495cc54928919689193848d644464e49e2b4199c1d2ab7)
(br 122
(k 7 5 11 0x139919391254a1d55243c932724b64a87c8d32b713a47844c444a5028f5a8a52a41654a54c8c990996ca4d6e1b247a248891eb51221223aa0d4a07d93a4d32b72ecbc1274082d67a8194b3c369d40ce75a98752523a9dd07230da935ba5444a2a43c8ec562222454c7493c3480c1c839095350740912b5479230f62260e2250f889cd32b1)
(k 8 5 12 0x5a9ac4eac43e98b2116252cb49792f968b187c447084892a6d2c6462c47d20a6d838529b4950b586ac6228f21e4443bc8cda20e9199448c342460e7d14d48cd64b44b69a6f0e631c8d626d5ca64296660a991c34930fa9914a29491a64fb2116a23c92ad4a93a8919f53229b3307d99a654b3d3592329a97cb439c3c9192d0fa9983c9e0a27224b2748b3ca52825a927828cf48e7a7d07d4c86148cd2069a09ad4b2d4aadc3a887c152a23c990ca1d4f69116aa58690509ca5507230730e67791ae42942956b21a58b90ee6705a9d6468f93847a96730d368cf24e6789920c1482861ae8b948a54308732e4ee26c99b6899328993d883ad48387b31985226b3e82949e1d4613da0c8ba453ad5))))
(br 108
(br 116
(k 7 5 11 0x10611d21e5da5a0c176664c5254761e7367a748aad44dc4e4a950e1f1d5ba945a99e10244af448c3d4a0f2b519e1a52f3ba9455e271d8ac142253a224256664649ac6ee3315e8459224cc3bc55131308ca67534891743c37cdd12830408e4639987ba588311fa0a2457632819caf54aed)
(br 118
(k 8 5 12 0x2421d440c9536bd11248d2d89a944a89521b055c89524210593c54ba2c672bd418bf4548aa4245572752943087758a562218c7c88a974da9521a828ac9b52ab91218a89bc561a205212c672244909d536bd92a3c0f44cd1e4f3684f7c87750e4643cf624ef95641e55d93cc454a1e17c21a3e4e7588a6489a420e7250b939a4f0508321a694d0db2512593c4d219887aa3a8320a286431721a829358989bc4d528b8a90524e8ac4c49e2636cc42fa0a4c51511749d072589a457a22e4488945492c9e0a8325a22e661dc83a5a2a119459dc83b292d1613b8f64f26693a6e49e5b1144c4d4ab7)
(k 7 5 11 0x8aac449cb5528b558a0c7c85d3688da0493a942929484acbcc7152eac56b2505d968f6978770919dcbf2d1251276f939b424df29d5fa6449d2609167926136833b89f4b1063e496d35125a9cc2d69a22e95d35121412834fa6d8c968a553e9a77418a6a24aa9de462834d49c9e0ab7)))
(br 132
(br 116
(k 6 5 9 0x952d433e226a88a89ed2e9ab5589f43d88310f4191e7944af424b373987324a839993d093339123dcc57a244590facf6aa74398936a91512b8ea252a43d7a03796e2a7d0695ea256b05)
(br 122
(br 106
(k 7 5 10 0x257275ba4c49893a967591893be57e790ba3e827c8d1e49ac4196464bc9698a25a8f256939792b2336aa45e92f2522dea74b07d5b90522e5f274986d50c1f5932711620a9348e4f2f0f9ae8a9c8c64cccdb4b3a99e912a62fe6a4dd2f498bf17f3526a256a621e833bd2d2f98841cbc4d49accc39c3d06b16789507567a0c58d4c4a897b1454aaa6d0be5554b24c3d06771629789587cae469d)
(k 8 5 12 0x315426d102315168d81cd627d17a894dad448c2557a7525e82b14254678a952b1319231424567a2860a5eb143c97a2622d69a129e4bab105f2e8c52f4da75418b10c93a891368751026d4daf41e48aa049389ecae2a5d58ad64a05d589f41d66e0eaf9879374990f0ee95cbe46bd05b91992a91234f57a2a4455533d649b44556224ea9ac69a53499c567ab588a3c9899e12298c9e2e456861dd2b918914992d112548774ad6a4dc8c96a4c2a454d4d0611254d2d273d3582e9315ea243992393a8491893126839384964e935ea440ba836783893d12b5828368a249c912ea2441531454da750ea19ea60da890ea7741c8c4148887cd2e2b6936a4d2ab7))
(k 5 5 7 0x126c507949af433824a7949af52a4b497cad3ad5)))
(k 7 5 10 0x8318a44ce4528524f31558c94095678d73912a35a25061926b20a8939adcae8cf1ce7a23c1acfb2f2c5921628f3c91d0de3586b3d91f3d0959e84acf4a3151621cc79254ae2043dac4ab5d44c449593952820d13390b7449ce624c53d2ba4aea24f66343223378a91507d8a95d454bd41a260ae9)))))
(br 73
(br 130
(br 126
(br 147
(k 7 5 12 0x384f939a5433d7c83b242184890e0e58cce830e15f8538e14a9922557f2b2822557e12ae114ee99ec5ee61832524a3066241c60cc6c683092ba50abfa9a3c44c832b56e27aad45592504f94c57a2a741454a98db317689895347afcb370cdc26e9111f53768f91ac838f29526220e8b4488f243578aa15c2b91319b93d4a86f41d661318aa14599e572257474f5cad5)
(k 8 5 12 0x2a6286e15cc7c928e190d74969f2c90fa3952a1da7c9f4a3a863555930476cc6bf6f07d26895225c3215c9bc2f4709315eafd1e03dcc5074cb85aa41c831ab210de4c46b3da5a44b85728527a8b8bf959aa4c44a89dcad3142b85731507b1726f4863e4b60e17a648df53064d4df21bd8337748652244a9e4c97091339444845a25c2b91252048f6492520dc2f91925c89a8a6b849ab9378b941c1d0a1c32b1d22de92324e19ecdcd505550b2170ae62b57))
(br 114
(k 7 5 9 0x10b0d1214cb54242996ac9c869290fe48cf64ec1085839c225f0d2520eac12ce7b276a8398acc1e4e99091a08612462aad76ae4b18b9588d5a58b714b55d7307968428eac1058cb573079384552747ae48692745572b776859cbc4f65e949ab1512941d0d5bc9dd283)
(br 108
(k 7 5 11 0x107304b721b5d1622c4de731625bd2c4b56f090956088f528839f562434505029f5bc9c528734852724f2f4c91711747ae41751747c540bfa0d4d1f27839131138acdc5265a45e2ab90b9a5a4293a2a0fa8aa4eb94fa0d6eed083c745ea5411e18652bd839f43391e4a4dea5ae8a9cdc52d651d18220f3ba9967293689524a4788159af6125249525247a962ae9)
(k 8 5 14 0x9511ea5047d5e3ab70174f3574782b58a8acdd2d6a858af49292341adc23d6e4949123d7ac102ccdb2506d629632da3894d3d2317f7b9b8a9a54b10ea91a6b545356e20c5bb044190a22d2ad53695324b2924a94b56d20fa41adc3d865138c10de32d3c3e97516d548d2dea2b54d166d50e65367a19cb1386a6117312cdaa6d1534793117a59cbdab6908aadd026aa44979156a85bb041e56f132ccfe26f310e7132cc29e7aaea5613731a9895c55316ada44183799ca6ade6e2c5ab7b36856adcd548c9c23c838a8a991ebd60d5dd309))))
(br 100
(br 126
(br 116
(k 7 5 10 0x2249e87d44c3492a744789d928bd2ab0715ab332d5c3d51224444bd4fa41d5a3e53a2ccad20e1b5128f24a9d0cc9c7c8813e4bd17af50f938d56e649c7a9b42764af99b9cc2931d11ee115a9f1274191e5253799c5d3b1513d95867af90720d1e484aba43553e441903154e89a9172724a40922b31224e9254797a8bbe44ee923e54999889cecaeb848babc566e85)
(k 8 5 13 0x830ca4ec543aab4409538383aa4433a062a4707d506e6526be0ea2a517159b9cc9e831a0daa226f915123b4989c548a88f93ae41f51589b547e21483ce4a0c548fcf48e907938858ac4d027911f44c6acbdf23555383889ae62a4846a8f99ec7c1533d8fc4c8a9134f56626b155ccbeae1aa8520c89be489c5444daaa9c1e666b0a0c1c8f95383ce45cc54d60cad515342c1c5cc56663541e62e3f93afc1d53a4548acccd611f44af43a9338aa7420d3a4ac83d1d728517228e8f1ee2a2830d54e0e28e4eaa707999ae4211e1d46d8a922bd08f8390722ab990a157ee121a35442a056650462ccd0d8a817b15a08b388c3425a9959b565e2ccd522a2be85456673d35883c9c1ecd58390d8aa4420f276a8d548a157ef5))
(k 5 5 8 0x1155e8bf2c45888acf50b338892f5a44287f3eac56e2fd4b162af9f45886d94cb5aaf5))
(br 95
(br 126
(br 147
(k 8 5 12 0x41c5064a8f13986cbc86836c95b24d512107a08a0cc4bef516647cf3254e892d044266a8942ba4318f924a4d52a0db252247a1d483c950b534782660e22e7f4790742d4d3a2547f2741126b1e57a8aa3d72ed16595879215722e60e0651d4f236af47ca12454da9510728315928ea8547b842461217ab33c880acc98a02654c88f9b8631662467a999682e42f8da99989951576847693070f226e797ca3dc2d5)
(k 8 5 12 0x8fbd48b93a264929eca1d5572ed0955cb84a389ec7e5647c20cb32d7cb54264b9355da27ad57088b9aa22572ed1aa9eb86aa3d0892766254daa225070a9b563f312a64ed05da24a4c50790d4c34a54838e95ec340f72da9b543d889989311168996ae5c28509d24a3dae5da43442a2eb97087913aed22e51e1ae1a0c54314d576859d0dc21078bbb48ba7ae1aa8928a0cc6a6e92225e907a091704c98c7eb32a635623319bbb4a1845d0e623d55583b850a444d51123551688972ed1aa5c8b983b862b33))
(k 8 5 12 0x8f22e913542451f09547c9daa74845ca425a9192d99db52a630f9479aa06542d3666454a6cce2eb113a0db43166369944bdf21ac35c8d66796a83fb54f645d1ebd7ac244757a23c4c9171860e5d04362f15748479e447a1a61839f4246711bc979f31793a75ea1378bc5492af44964e9d1158688ac3562194755c9ec1d85e9b64a2f4fe20f2d455278b9274543e4fab10ea1d62ab90da308b09862a0fe30c1c1860f711b6729531a3c076659689b93b2d0f624a6d328f6720fe8f07f37c1c3686d0da8f9b9071d2329b49a8329b64a3da998c47a1b1793a65dad9))
(k 7 5 10 0x4245ea2a4554a09d90ce44dd175bd2c898b7909d417ae94e91ea509dcce0e2dc52ba66e2dc8f5cc55dad912d5c9c24f460ce410a7597acdaa2cd3916e6ac850720f171aa22ad50a96ad2d662962f2f11523ad54e93316e2465b4b0b60f65b97ce5725d768a9043666b39db55d2e5))))
(br 89
(br 118
(br 126
(br 95
(k 5 5 6 0x1d4444f6992744e885137809ed32d513a6a89d1f53207d4cb54c733)
(br 100
(k 8 5 12 0x9ec948e8831564a899cc24489cce2a26a9295ae922a45667133993523b5d15b1509174ce4cb370ca4486f4f92f4552244c32a0a7d13597ce532b91214c9592467a2b33549496a6b0520292c849b8ea5769e414db3d3992f3a5418a8419d4384ea6f10137cbc92c85531b07554949103130fb215081bce71327a3995221f5b9c9ad32d51d20f70f488e944c4c913592267d0e9ab87548a04998e93f9966e2848a93c1ecde459526b6a89ea4a914844864b412022a4fa4f47b48cec3793e1ac893e89f48d663685)
(k 7 5 11 0x274495d2bd17223f490cb3726a9295d9b9727314e2b4a1925a9a7a75398414850b1b4c84493e2e522bd41c145448eba61e414e911647472c4ce75d0653ea62859b9051d21f4369d492c860a730fa4de62858d8214ba4bc365074f82c6c3d898a153229f3d8286c9f4911221ec6544a14ba2048574cdd3e1250f263211153ea3a2666696c4daaa1)))
(k 8 5 11 0x13ead0a79092f87a643d8854161a8889993a854f86b0d63da75aa83115569334c887ab60a4e91f48c3d875494a74cc6415e6622a91d1e4225a7f0fe20cc733123a3c8483136aa841bd0613740c554222ae922b1b568e90ea9d22e44642276e95088945c44ba51582c6cf6294e9052d2e0a275d2831258d95a22b1b2b5d2a14f9054443d8894f88143d3ae90817493abf5e81ee1f250cb2d03ec3d025521a4de364f26e0eb1b2f9cc3a61e0df4b24a749ce6e26a96c1498a4b2109b3689285f829d4e74b8da844ea6e5481d4ce9b09b3e98e662432f21a7ba5afd32d9))
(br 116
(br 106
(k 6 5 10 0xfea104749d50c4c4548a9b59e509330f73b4ea0e3211d50c3c42a660ae516a5484c4ff054d87b26281125409e437afd3b09)
(br 78
(k 6 5 10 0x8e820a0dcb191322642145232aa6a57ac3c8a93ef90389bd6a0cab584b8486a1242419a624c64afd5a8fd1fb1b5f8830f23dbd47ca961ebd)
(br 82
(k 6 5 8 0x1114142257a6513320e1fd070586b9422b29419ea23b2946cac90f1072794937526365d8281ed061ee1e0ce8393c157ad9)
(br 94
(k 8 5 13 0x1eab513e16a57539130513e435322fc22cbf4ccdc408992c2792166e27d6b57b28852644d532708a78db26a241422ce16497f0d2865387b5fc6c4083dafd323253f3744bf41168326e0a2d5191129a88322444a6d03058d82148340c1434ad482a241fd0a44a7e6f09049e6a22e0e995f96a20c4ccdc4c93e204992088926e134b083448814d852ce6794cc9e0ad910a4242f9927b40820dfa81111398f5409ed122d41fa85225931b1b264a05362149294e50512c920a88b65330f)
(k 8 5 11 0x414d2ad0a12250afd040c15fa236fd5ab844c8728997ec3c72c150a048d9502fd2527ca8424f4f8487939484bf53e14b40c3d361fa46e2a8148c155acf1228b83d9122254e73828137059ea2a810f6454da3c882cf44e63b15409fc26ca73c88d9748d9ed222367b44ad44884cd230f45e7a0f6991063da449aa2a264e64322a9989aa64e6891020be81489fe6e0e28909ba7d2f8a848d6444bd66b798da15fac9)))))
(br 122
(br 106
(k 7 5 10 0x990bb2d1421b43d9d532bf133051521d52d0fe855083ecf427a8582a9c989d5330f10a548bd2a53617a1ecbd9286f979e453cbd40afd3b090a912b9c83aa8622274991335dac9e61e1d4990e63a9391bc8b42853906a49d5526b648508854e8a9274d6445594b495ce4f30f1274cabe22c9ca84218ee1d4f29937b265e10a1eceaa11393686f4285f1011932737a14ea9911b37a757efd)
(k 8 5 14 0x1e48690d97ad42fd4217c8148844a6c48a056ac921a8789126d1b6488aa449d5faf45284ed2d9e435ca45491c245f8b564c6c2fd7a2d45385fd4c4dd756abd8dc3e222d446d6ae10e647e1a244e18db245e992456372f045522bd8dafdfa7b0fd16b0d1423ca759e033a44d6fd28e20d22115284919e8489265efd3a853cb520d226b0bf509bc3ca7e2e26c91035a44eb0982c6d92850496372322a2bb1b91cbc1026b8a85d1ae374b075489390c6798dc3c29c8384840913098dc157ac110524e25b2950a9497b3db272855d0a49e1a40480835a165a6f8d95f0de7d27a5249ecb4df1b97b243a8809d4bd1932d8d93abf7e839b644291f1e59efd25e5e97e9d06b3981ccf6750f689428735ec6e1e99))
(k 8 5 15 0x9d142ad07b0f69d24e88c7c4ecb5aa274d5102356220ead58dcde5e4b4409534e84fae4811378ac6cf613920d3a4dcddaa79056662798d892c9e5a19e91204ae9e51b9bcbc8dab21e41bd3f596065b215a846cd646cf69f0e69b0389ad3e81067cbe6e4bd158da444d8a09d51b488833d84da24939378da4433a041ad129f09b2e875249158d9ee5ebd0e61be36ad6484195da18a1574ad9b9cd1508148840a7c91388a10acc7d0226e4de7a7537a65aa46d3756c9e0a22a22b1b1927b48af41d5420de939d532d55fbf4265c226c14b97c9e420d67d87a65aa20e82b840d26b52838964484e2879ed3ad54190709d83b84528389ad3616490875359ed3ad55a844d3721b113aad44495b0505d4e8b91726b4f942564b982b8443d3a5489d09bce626a120b0f3d885242879d4428eaa14cb55fae5))))
(br 126
(br 65
(k 8 5 13 0xf67cb143dad4ab8c1408ed8dc14869024a876cbc9a6c842a7cb51d33b0730e70fbcc5d124bcb51da3c88aa052b0f3a91b82adc8d8c14a93a27442c6dd20f6e113a1ed12e95a874a149d5f8ed22a4953174a060abd06f748e93847b4e9414e4e9408e94143d67a2dd16891ea74a0445dc2205eb370751de5e4be72709d30d0f63a62e9d8a897ccc869254eba5f2c90950e18acbc74a6b5340874af53a2743d85ec365ef521a4946f1ed3ae9648e11c243c39c9ea68182b3c3e43a9ed7e33c609153dc6c27a798dcbc950f670a66bf9b867adc9c9ec5499e7cc345b8ed3d83dafe6f3196a0ad5)
(br 57
(k 8 5 13 0xa723e93b3cb71055ba844056eb514e3a5f22a72767b24908d50d56097472a82b75a81829f33dd31b12772b560a1c48907174be426ae98d8f53a666cf6496c4493a354c5396422247538470b556a4ac868ad96d8c958cf1da899691b5388924f2d80dcc8a844d1dc321236a9ba59235531236a70cf938e10cf9aba636395aa95829bc47cf65a98267917132cf1f2ed13a5ab86662f52a19ee11c267d5c33dc2262ed93d4e0b370cf22a1ed9e33cd6c919ee50b77cbb67a24b532f42dd7ab51ea0852764acf8d8cf03dce5127110a4ec96a6c974892adc9ea6b1b1378a8791d2c967d0c5e9921e44f5d2c967d4e0b0f)
(k 8 5 12 0x4944c5db2116ee912f8aa1e4f8e95bad48692524b0daaa1e9b9372725e96ee97c92110f9290d38ba59ec922e4448b8a3a5a6d98d4d7a384ed0e195cc4c14cafc12a8a98acf40850d9e811c2d51c212a70b3d026a9e60a097cdc97bd5aac55091523646e42255ea74af43d9cad55a83abb488c3407b768f6a64550a1d28586af4222853a8c122e7b7a8f923e1331f969eddad55f845afc828a774c6cd50e26a8a99b9254dca4b14a33307b354f21e50a5f842a3ca774be499842c95373d87b8684b53782a145e8bd53a1ee98db3d9263)))
(br 114
(k 7 5 11 0xc13a4127aaa75d2b122a48c49d2b0140adc2ddda74c642056e09943eb220d256c9d49d5886aadc5b89d0d95b9b64ab176a847084e96e21b5988c8d622c41c24f3d9dc1ecd6c16a8e113a1ec3dc4512b17aad487a9a1cc4aa0d9e10acf6084ee1b4b0de679572d647276a915768b1142cf26a8aa4e286cf878d55091f49cc15a9cc9aac607d67ca61e33c6796f0d93a0dd305)
(br 118
(k 7 5 9 0x1ec8f11e444f75324649c99cdc9ca3c9987b92c34c69912120a87ba4f60b1a0532223370db254798c8692552c40986a67b5faf43a84c875829e44c88aa0b373e83da7ceaa13988284564a75509055e9cd06b7)
(br 122
(br 108
(k 7 5 9 0x12ac112db188dc3523a987128e1cce2929ec37a1a2744a62a7d3dba56ab10e60e69d0830733d9bcfb0574881095c8d32409f582cf07312791a84284ee838280ed324de5673162a1105748510f6611d35358a0cfa2374d13e95c8c29b2b24f231061c4e67b3eac56ab7)
(br 132
(br 106
(k 6 5 11 0x60c9c3692b15393a963d48c8c4a9cc42917b49374a63633c918e642d4eae830b1629e445ed245c63a1a4622e6399afc1d5f21225d07b62a165ac9)
(k 8 5 14 0x266c118a4954208dd3513055a8752d48d92716a734f894d5e570591845c14732040da919741f4ba7382b14205420259b60a494a9d506b710210ac1828b7106815093acf1122d48916f4d2e88287b5f9f5020389756a7d07d5aba42848b9430f3e82a74d9191522ea9d34f67d22e5366e1348a895aadce60795a974246635f9232367b101918718a98d6a7d479293a53ab115322b1b4287928454cf61ed22b508fa988bccc4be1e20d22f90e6cf9b882aa67b8da14ba2d45a88f42ade5a4d494cb420e5e23e22f9091418e64a622cf3eb244e8b71d281274a2137a5aaecf19e224dae92361b62e186a6c111233c6d74982738286313ae922e7b5f923106919238ad5c2572f409534187f47a45922241f4ba2445398e36c1080ac4c68f112b721e445538d841a471b8a87d224e64bc5b907172461f494c5ce753a59ed6abd))
(k 7 5 10 0x112bd2dcb147c8c45e621cd6e17b312571588cdc8b8224e6c91173c912b108f31895224e6bd988a725eb11929caf41ed624e57a7791c6c5a8998283fa0c1227b62a8422d33056a84a912e906b9c9057491744ad57a1d25aadccf112bd8a822462c15028313310b539eb3c74831ce63622444a36e941af61ec1)))
(k 8 5 12 0x41542ad1235fb548ca1e4f45ec2460c6c8787184a14236cf60846d9f350f25acc61217a9ab3db32723643c60c6eba53d571921831740c6cd58ad0c4ae2a16c4a9bc16cbabd12a33cfe5ac55823048aa62d51821bd9e1626f368798784aaf49aa62b12625ea256b5384806f949f62ab12f4369095e8f21f4de956c9cc8a84953da9af5151023f9131b6089e87b36af42d5621033d225831b0b133e5e51e62d58488aac467a541ce3687840c964e4a486c9d9ebd6ca0e0ae9))))))))
(br 137
(br 85
(br 118
(br 126
(br 68
(br 154
(k 8 5 12 0x3a44556e910e655122bd0731dd469d1164c5220ea915e8e95485497a4aba4e607d48c9c1932748adc54ba48b5319243d2d0651218aa8d3ac92989d3945b9d428c8aa2e422de626550c745260a9697a06b484aa990652fa8d929f13a3a89d0fa3aa4592f90bf50a0a46d0f1425ed74518a18b92d2fc5093a2a93e7f6f3989d122b913f051499dc3e2a7b024d757a2636317b5d0bf5091b3bc54f611d2aa541ce7e3ba74a189f1cb254628422aa4548d619f2723a50d74509cc9e7511649d22bd25a0ea91c58910aa771ad339ea556f41)
(br 143
(k 8 5 12 0x2422ba745d28a20a5398af42484f27d3a1cd1727c98a74aa23abf3a85511674d4c3a8752aa7e0a1e24de3b5746d2a9918a0fb15a49474ee423c490cee7e4c4f143c749cc39916a61dcada2c9b8c90c9a4c55170f0a98bccc78a6e3c5933f8e89bd34c511d35a55f2b708a27e4e7890f49d3a27e0a11d879f27311622d224f9f32723a9d922f14a87309f90873989958a2631d3e43ea7e2aa313b3a88dd1d8a18b3d828a9cb42f46f828bd8bdbc5097a1950562d74e6475474eca39922dc149d2624f42fea731a29d428cfaa282ad4d5d98b15e24c417abf9895d2e66f4709b87db2d251b4590f9fcee2a7b)
(k 8 5 13 0x4b9944990f24c7528315999153e4326670faf89721ef19da2c1ee6eafa7c55c96c3dca1e32d2af3182d4c54e5a50c50e3a7c9ce671713714188c6c284ea32c744b8ab2da28cf27d411e227ede25d7b2d82836ae49bc8432a83338a8b433d22575159b85bc54a1bc4a39434fcde624c4a98d7179694327c4abe4ae84f39ade4e1b32d2a677878c512a912422cf41b1cc4a39154c5f24c6a62a6b73e5332724e49ea61ce2f2dad8265169306b264ee45a5b0f9d835a4219f37ae957486833b08e95e6e2832722a9dcdeba23ab790d1c43cd633c6b3283599f2d8289925a4b5e243d52b74ad4e366f)))
(br 154
(k 8 5 14 0x20c23a73419941ccf67d23a6a93e13f270ca730ee194e7072e825cd61ecc97c9548292725cca0d6973d924fab912a6c8f93253a32441b64eaa109f024b56032725cfa41c974584b8d5398f93aa2c6790f398c94f839a3a4fc04ca7dc187d7488da5c33c633e85719572733da64328659b8d98284e9ed7a1d4bd0993a9544762a4fca1a09320ee4524b415187313e24a771f683712aa75928114227e0a3e68236464c1c6c92d4c57248592cf05b6483e8fc3ea04b7a0be64e282f917ad90ea09a32d9506c920a64ae62a1f422d4c3e87d358ea9f4ba4420e39a551622a0a31da0a54ee1429127c28c744897e284508931d5bd04ea12e4fb244fa429116f1525ae911b5b86b07335d4c116b739d1e0e4b897122b767d04faa9)
(br 143
(k 8 5 13 0x33c9713b7ca041f43166e3167a31537c5d7d3b7ca2c9387cc9d9e33d2f53099678354918d92593b3c9991690c56862a48ec561e24e31448b5552cf11d45c57225d18a24cda1ec54c75421dd2d19532315023e44b59e65093a4943151329708b8aaa4fa2844b82ac95027724e3e5155f9f53a27b5d1943293aa11f2406864b5013e61e7d48d9409fc55262047b4b9f57226f1d24c0fa3a99e3a975488e9f2c55083baf53a20a4759e7c9f49ba1e1ee0a47432cb5aab94c8bd0b96786f4b9144b4da4b59ed51479f95750d3f9693a2644b99e6f1d132454afd5cce4753d27af151be52a7304b916629f43e4fa91298c50fa2e5329712d6a8734b532cf8d8c50f24888192b3c2a9e2f951850d0cbd25a3e878d74d6b908150b14f69f)
(br 55
(k 8 5 13 0x39b3c5059e19f413c4509024a8f14c9ce6347153399f212a578a88ad1c4ad4c255531767cdc4a81cea6cf9bc3c2dcd6498912544892ad503e96ecb67678a1b3e2e25c78d0c8a8d567ade8e106912541ab410d5a0e0c4ac3d9e5b9cea727092d8e8e4553d15c488fad5938f11161f4ce1169321e916a8d54cc9c623c478c94879253dcf450e8f3124e49ea68bcb44988b2bb63a3d04ba0f29519ed524e1d45b8f72115e8e8b03978a5a2652549e1f5325a2dc5bbe64f1739d6c282956a88acdc1dd9f2112114257459cc4ba0e4949bd762a9fa382f6625726249d318392e6b0912768249e5a3b848b557225aa921e269cd2acfa9c6c33c5499f078d84ca4c2648b8ec3eca1169319e4de2b0f0992444c9dcd667c6cbb3b)
(k 8 5 12 0x8b9e21963a26725455029d17a7490764a444549136aa441952bf04985d6aa0c359ed222f502b922e1231727cea08b3686c974f6912ba846a90220e0d69f4bb2522275152de7ca2a575085724c41e5af119e35a5c4993e99c55722dc4bb9433e8315549f48a92e27ce52487d4e85ba0c499b419d3a4592e7d54836b24144e62a6669d22d4212f250eaa109d3daf48284999d2e41449cde2ab9408810f6a11aa3253a1526d49a0c679e22e4e94b8b98a9f413e976481ed2f2d1e325267155c9ad222d)))))
(br 120
(br 106
(k 6 5 9 0x2640faf9a9a4c4c9544068e4c52719090a64839f2913e88354b248392652942174790f675126834887c8f3654aadc8394222c45a84f23e84c4c2f914a1d60ea91f23e9e52ac5)
(k 8 5 14 0x2e49188b50898a7e4b53f5751512c512a528b92964a3e48aae6322843c9f29515328e7b0fa9f8da24529312e83ca564b1f62a8c41c6b7c8973e490a54a51931b8f8b946c41cfa1131b5ca7c2764af92a815696a511d156972507b92a9a3eae6321d47d20ebf54a6444898d3448c948a0534490149aa411f4595d1291a088914213d2ed0d12913d87b4543da2b218e82a9312e8491769a896288e899869d43a906910c24c6c61ec3dd1c8d9ac0bea33d8d71f09e6f25a4c49dc86db612494b0d637d8ca18558ec85320925f0ae6f10d28c9e6ba6a254a4550720e7c8f22644c9761e1f22bd8c5d48a43650ae8790f8d8a9d041be8343b1851984969438f9240aa771226f8d9748a474489411ac489763eb09330f90a252ab7))
(k 7 5 10 0x162a327e7b24e2749fae632d524f0513222b2d99896ae44ea664e4b51126552019f6f3dcb62289628a93144f8f614a54a4daa5b1aa9d8cc1c33d15748a3917158d892914a52664e46ca317ae98c89126a891354492548914a48919fd942252224acf4fd422444ed133f5e9151169684551665a1a254b415b8a09332712a28b374cc444894124f2552addf2d9)))
(br 120
(br 106
(br 98
(k 7 5 11 0x1467ea849e9637e9529d0e2424185472343c0614fa8e132f1463f603174e9ac1746f2b87105d3f438d04bf2f5486f1f54a8b0359d47e916715488309271092454d27d52a4c12723549057c89d0b77ccf52d16835c3c4a51707073959a41f4d6415012f92305f91d660e7913a528d2f9378f91f21465195d144bf029d4b6123f4f90e64b428a76467913931a7a24679a09f63e95)
(k 8 5 11 0x1c4fd0f69ea64319fa9124623a79a0a549e9fa4587b1231fa733eb253211d91add2a49c2926f2fa2efd489d48387720d4a4241bdf31f93848507478c91f23e5d132454ae262f98f9bdfa0df273f4529fa1bc6116413c309ece3593f4d6835a87d23a1ec20d2315378911f27d8fbf47eaa5929d0fa24e8f9f5322dd1f4a83ea64969324ad3a71146988494cc641c62afd10649c8f8b639bf4ea0cc8fbf4fac915247ca34aadcbe50c5364e7d23222af93eafd4a93))
(br 124
(k 8 5 11 0x12f4ccf4928938eadc1c438a65b21cc9311749ae443d12b78fbf44550d22b194991f6490d3656ea522a127158c92f2b71f0e20e2d937a3e937e8358ce2764ee1f150ef258fbf5929d25224e811ed3a14b0d5b88914a86931a68c90616491f52c367224c20ce2a592a7414b5d978590b289a6a727d5184e96e8916e38a544a95714c7b4e84acac29a2f272d9ac4a88b2c75312a4487f2738a4c454fa13e1ed3a815090f2a6734a8a32dc3e8b798a738344c7dfac5)
(br 130
(br 98
(k 7 5 11 0x2d42d9f52d0d67b16a1e5153ea5a2bb473dd2c529424b52a0a538c3498a7aa697512b703e9748aa46694a89f45c83dbd121f42253f4d4968e224a094749656694981c65e1c6467d84844a469f45e3ea308125cd625c790be694a8575085b5347d0f73144864a7c879433108aa2cfa1025b509ec3e83a9c52a9713d3e93f54c5b98a263efd)
(k 8 5 11 0x4ca3a8920e4fcba27f1511751c7d1223a91a4c838e92aa2592a5091c763eb529a0769125a954991f12d38a4cb91b244ad44363e23e2ba2464a2e92a4ce2a55189691f5fa54245264363e25b1f2032f64a95332710d22e30a051221a8fa25220713c8a34c861129b1924a34997c506864fd3247c8095728e3e999696743d1b2ce9f851a6646718ea252a1468e95d2d1169f89fc762e2369596c7c06f48d343787b309c5121bc7524533011122469925a8917b654ab717e2e5261414f65f156c89709fcc53212698a657e27f5d5ba263e257470fa1c47d359bc9da5e4fe3a2c72f54c5bcfe7a98c7d6afd))
(k 7 5 11 0x4fd2e7d1d42de1a47c8fbf62e40447d174056e7ea8e3a890a347e1a286718a849e030d8b93f47d01126a98ea941f49192f4761f0d5494147c9f9174fe3e4851f8ac75fa9d13a4865a5b84954d4ea0c4349ea1b69a589f8fa25462dc4e4b744bf412328a74a54192f4e4fd44a8e2ec5))))
(br 116
(k 8 5 13 0x1338ca745a9175e8cf0fa4992ab11524fe324648ccb62e9d6ac24112a967b943e837ade3e58822a5d44a54254fa1f512b516a9f89fa263ebd848b5465ca0812262aa527e4496e113352dc5d8f88925e1ab5044d2d4a4baf5b3053e44492b25c9f95b4952f1f21e28c51d263f154e89fd0c27f53449cc2d63ec98b8972621bd6a2d45857a2dcfeba4fd1b11baecbc4c57a1a56b534ba2423e51d46695a9271512f25d7ad98289889cadd2b1f2624552a9323e47c498678795f2770f8fc55929d7c9151528913726f0f7cce4378399f4658e8409de4a204838ab259efd)
(k 7 5 11 0xfa1f496ac52f112322558aa3264888914c85ac444bd151230f9aa8c93a64c70511622a7d9e9292fd3a0d643c879ad6a7d0c222a22d6a7d9ec64458cf4a8da122b58688b033b3d22b53ec9cc6d50f628ca984a3a12e4a93942519408409ed131109734c756a24e5ccfc4b92a4641dd2f094084b9ed2210f40a8d12cf8289aa84b511127424e126d9f839c660f0112748b3daafd))))
(br 89
(br 118
(br 126
(br 79
(k 6 5 8 0x11709e42cbc678fe3249eb3c9e524c954eaf37078c7c4467e83090954ad35a5ea647c42b242f6668325a6795d8fcdc1326b998428ec3a90a638fa5e5f1b)
(k 8 5 12 0x829bc4090f14f375097e85088a9d065faf429c75459121d51f4885d0d665091ab9550ac911510ad50eaa96489d04155d73153d8408bf6a91c9b9aa5cc541d440a148e97192a9458a941c54cfc2265e42a32970db050d65695f0913591d0a5a445cdcd52e62a0eb2f54b240b98a8a96acdcb622c3dae67ef19da4c0a98ee06661ce5a4fde2192215268325f3f9d8bf0bd142d541873132555fa14132bf9692d9bbc45f8aca932d78d6c5f899132d5788f19dcfcf7170354ba518912161f3b1222e487cee2a27505429ed0613224502852a424d02147152e4d73b10f4dd3226a2e676918a90f21e8109e9dcdd0a7b11f4c848a5e14699244f685122a9878398853da6440a2a919bc6d92cf))
(br 120
(k 8 5 12 0x4b4a5c940b75745e0e931054b42dc9696415295e4abd1e369f0449ee961293dd2daa41c1ee971749d0c41cd614a4cd2c4fdaaa73d86b07b2ac944fc538a73dd2e46a527629c6b242274fe7ba5b562e1226b1fc3fa14a3840b54355029924a2449983954d6262164f74724b290f60f65b56c5cff4b12913a52c068f1b4f89d8536af3b8ab544093b9fc04a188b4292325b17a582467c96f1f574fe770749c646a8d54c8a506f839ae2e085abc348b82ec9442d04d59dc1d26a9)
(k 8 5 12 0x25a2e6326b13aa31324349954c449a9210f6b92763224c9d5fb54126d59d91d0b99dcb4fe1aa6b33c935489927c7b0f649932b928e96947264284a541b3e9624d1613a52a0c52d9e7b1333589d5fa4e76d58cc1c4ca7619f6b4ecfe1233741c49cbc24d2f5ccfe3305025b0f3db3d4224d7e22f251cea212f0d72d37a64cf24693548a59ec3d87f509bc2b4de2449d3daf42e69624ab93d94b25a7b4e92946c8d89da59ed42cf22a99856aa4ab973159d83da74b9a5a4e320a12b65f357c91b03dc8d32bd0489ed7a29452a8c509ed9e1d315499fc5c8a33a62a296cf8dc660ad9)))
(br 120
(br 106
(br 73
(k 7 5 11 0x24f291194c890cf63a14b569fe0a22c3e95a59d3a459c445aa4459fe534703c9c49220e0927d94847125334b8c9075484913a24c64f627f2511f82a534b07ca5305a5c9c49d014f69a0c67d0493eab452eae9d94c643caa4b72325203c9c53a5b8092904e9ee9609d3082d9fe7b578abe42d945948a58e82d9ed3b018c9295482747ef94fdfb3b)
(k 8 5 11 0x7c929839074c9ac0f3252764c87f0f4e8991322056a5349dad4e29d0a5882714ea9e327b23a7e899948a1d2c4b5394fdfa7b20e4c94b14da5c64f7294e87e94a7b0a3474fd1fb2735a64409073589dc847f2769fc749c89bce502fd3da7603172361453eca632056974c7a0456a96aef910a4fc47e373740bf6763f4389fa49c939c5021854a1934b20e253072a9bc93c8d327d22e428416366f294fa7f8085366e4f6af3b1464ecf72311d8ba4621442a94214f68aa06770128e46ede4c89d87ba58778d9c4ff29246948fe48e0e8dc9c8a93b8f9f2276810f71f8bbf53a9f))
(k 7 5 11 0xde8a9ec07e2b8b63b4092920a1273896cbb150fe8549ab4155fa13b7ec7e4a1069da8c9d9265d0932ebf62a9d22e93a3a49c3fb660e28d1729c2ba93a593b07149ab62b1992a940ae7b5287b23aa5539070c27b252277238aab52625a86a7c3791752a9c41d2b388455292d9c55a939390720e9310aad5491d0fa449151f28549cec9fa7627c8580c5dfac9))
(br 114
(k 8 5 14 0x1ee1e9d0a507b3e87b44c456b0109d21a44c456afd0912866e1cd159489f07b508e6e9a5844a9444a86570508ccec4ea862a4648ca744190f4d4a5c64f6a1678a708550b3c4ca4e0a1fc49a14a292387a649189d9a8b98284e4d6a5035a7c35a4d72214919ad4b3d12f94897a7c97a4e769d8ca0c414d2232935293abf14b55c9acbc388c27b3e82bb2938a7c26aaeca4e27b4e916b58080e2b516a9d9da7c4f4979ae762757e2771f82a4c4183dc449d5ab3dfad5)
(k 8 5 11 0x509fc95840c6676fd03e53b194990f949052321b497c9e0a931024953a5a8a52644c9cc49c9e0b176caf424c102ad498b529c9395a9397c55fac9024d5a1270597c5612d511915227632a58e88ca3aa58a87b46c44a4c8e881358449be5623a898da960a21ebd13a87b54236852257a1e44f9cc4987fa4d455b058489da7425e6b42915566761152f53a4c9be3b0f15a27ca8ab6370507b49d322370520a6d448a8a6440a4d5a22a811024de0a7b1124be2b1b42b25facf))))
(br 120
(br 91
(br 118
(k 8 5 13 0x830f63e506a11473d87b12f51cf6835088305124d2c8ba764c63efd27a948c23f6625d44b1421e47e369108795d22993b828a1e8b2024061e6b1ed1208b9ac8a17c673da243f83d90f9d914866941a9441e9627d121fc898793b1ab79485063e507454a588987c7cf208e791724c857448879331f3c8bc43ebe22b0f8ec851645487a248388987d2ca5a1f1f8da54648839a479a590729441c89104a59d9dca0a0e4494b5387917034c5d2a5d4186324e9894b82d0c8a869294c64c8a582c3d164bc98c7c4163e2434720b1f23d2ca387f28a0a51d2f9da0c8394b0f8d88dd1ca3d0c92a0a22a90a84c99dc3cf685)
(br 106
(k 7 5 10 0x22e1f3b0a5216768310aa10a5458632467b2950a07b40ad434a9506194792948ec8d2a4844294a830ca52a54ff0111f3e4f293084984691e52a1e50a1fc850a53fa0c424794a90a6b8d8910c23c834bf5f29506941a951610a21543232b610a5fa3a0cf6c5)
(k 8 5 14 0x8b9fa48e3a428a6c3486c5c80a2e4592147cd23dc7512b5086a7d124f480cb50d3d8868fd32a262ec52c220d23868c511243602778790d2e43890d45c5d5a8835354b1d18291a5248e2a5a896c554a12541a54868ba8962a7e960836c820ef73b5acfe47c41d1c8e9158fa0f3b13b4490a41cbcd7798d85722a449065d314318d92ead48a8d914b8ac7e3a47c8396a948fa6e4ee1e0ba89a08a510afd14a5a94b949753e46e5f49262498c5608c529b0118d4b0d45849c5421602285b21fa476ba869dc8b11d23ad9a5c5d12b508aa965d4251220d4248b146c90d4488b0ae4b53e50e2e89328670bf4741a94f70521e488509fc44a4e2a0e31d106fd05d8e81fe6f157ea2d2a1fc4de96d9528a525464a144284aa7e7a29492a731786d2c5094a2850a7b19213d4ac16b2414c949a2d8af9)))
(br 79
(br 118
(k 7 5 11 0x11b1328bd2c8f879086833fc9c49517266971907d4594747e36fd0ad4581ca2c5365e51d071b7eb2449929968b6082a2e3d92d2d0616d2a20aa521441a54c21ec229f5220d2850a6c6c34a36fdc2c149787f1711b8fca512c5)
(k 8 5 12 0x2b445d235690d449c48384ed5a9309da6c762afd21225a4922c86a5a83528949c5224349e974fd5351223e10d9cd2cd689092d2cd6838b88920c4348ba75064b53925a9cd2d126b20a4a6c64e66e27442ab54b406d67b91b1460a0229482b04fe53449c8c8aa46276814ec063230425583010c98289d24e5e11f4e96e77157e917244424176126141a5422c309ed0685061212918a94a244429ee4606b91985067d62b541172726e2148945a4efd8f84a820a3d38ab442bf59224cc94eda41749512a83609fe2a20a276767114a8b13a890e2424a54589893128ab50a0d2fd44b24a59162e74b22e52978a59ae2e4948b9ae4615b978a52529da3da4f645c355258a8f747272978850b24c4c29d6a94b049529ecfb579da0d8af9))
(br 73
(br 106
(k 7 5 11 0xfd1fb2b1f24a5328b1f23e532454fd95cbc13a598ccec22a8b116a77eb245281e67b271028fbf52a1013cc9c7c9014cc6447e5e4552f93bf4fac12561a4425167d324a6996520f74b0f9176968b1f256cae0a0ca304f226ef942cac428c90829f4bebf93a2e5e3e48a93a0b69d7c9648a9317ca141a6527c8272ba9ba2e0b4b9d83e62a3c8793598c496524a5f21ec4a9e47d82cae46c5)
(k 8 5 11 0x828c652d1f9d844ce5258bb141c4fe2331d3d83191f9788fc162e5b3eafc3f87f3f63e12f4591c31c8cca297192ba9dbf4b641c8c87b7ecbc7e8fd3dc5d7e1ed190f614b5f3287d1173da94912d9a441c42c8ca2489e4296949962e4bd168962bb4a983dc163a07b91c1452a0e1ee472911648e93155691515a8b25686894a2a3e5165b569c64e20b1527a8122a9d22a47df21377ca2c415132b9792b8ba148a8f922a40cbc428858aab517277e8f91ec0d63b3d88aa2cca910869a4249c4f6a50f610995a4648e2e6b3ca74869393b4415163b54d8bbf4ca8908ba694b9d93b41c892567b918958d34d0d33b7c94b4e4769126b8ba158ac9))
(k 8 5 12 0x6c98b2b2572713a41490a5e855f81fe2b190892d91752d06c505f3f822f4b41a4497845e9649a6a258aed5294916a274b58f89d14d768ed82cf48089176c3d0afd212215f22449588b32a257e414416135341b142b54e294ada49050a39ad0a634ac42835a14c6a98854b6575714e2794795d2d8b23649011024e93756e0276bf4808ba14b019cb147c8435f87cbb434a941969a3e54b3920a3f9758b4b10509e9d10929701a39018fa4431a2e26e4f6bf697c86314ba6c5e028562c8daa7b))))
(br 118
(br 126
(k 8 5 13 0x633cadca984c88167c3d0a24e2ac915f042d7e7f1564832572b74185b8cf42b261e106081225933f49c54b73b19243c45522c96a88aae42045b9382148f2f15a449722e5ab5f8ab248a9aabf498428b98a932c905ccbc20e4f5344c153e8b05696c42c3c87a659254c22d932f20b5d0731926ba98c9456761923fd4c208c98aced052ea0c22499a9897d4ca985f5d42c3d6e54c455164bcb6c91922828982a0d3f1b18a50867cec5066b2f1cd9218b0526a8c89f82c544641f89d90e7ec96a8cf2253a85418c90933eae411950a162ed55f953414215933b048c5444a1592cf19e08964c6c9d42cbe1e7b)
(k 7 5 9 0xc504ec057222e0a9f0f6cf18aa10f6091b56327b528c51cc8cc548388cc565e8b172629ed26bf07b4e83dadd421ec4549d8c8fe935f845526bf7c8b0a4c9922a4be363dadc264835bac467845afd26952960ad9))
(br 114
(k 7 5 12 0x4f87b27ce6b513e10f3dad42757e27c4098d6b35091a047f5a8811728506b4f8a52047f5a9f67a07b9da04bf4ec66021424e93780841cee7e7b13f8c93a9f20245a4dfad50356473f808817e9012444eb16321c5352c41f66a246334b8289f18c8c838a7e6a1f48ccecb6810389f5022c43ea05127b2722733b4088ca049ba244dd3f2d91d879cc44a329bce4f6fd5a8810b19588510a7f3dc1542cf)
(k 8 5 14 0x16ad90a16ca1e43c58a848da1f1d8ab3cc90ad8c90d12acf87be443e3a2dc5b89d8ca0ca17c89c88b24e6f1513b49881106449ed9e850939d8931158f883929ed9e9d1266788b24e2a33c27e7667ce433e732523f154ec742256a4dd0a2d467c953b1764bf40e231ac6126c8c914a295123f4529fe77150fab14f80658aa155ac94987e81ed176b21aaecec40c245ae4efd44c7c1ed121ec1ee8f45106d584ac43d94ad90f64ac7ba384f99427c8335a052a27c6ca04b5528459fc116795ac25ab155b8d90c916d5afd0857ec3c0f69f8a858b561223aa56cd2c15a9f8a8ad848956ccac54d4128295408b15084dd0aad64c6d9f05))))))
(br 131
(br 89
(br 145
(k 8 5 13 0x1aa56a4c38a6a4d5aa9d1463846793249e0aae9f45a93e52682132a69c64224d7e9d6ab943259e808d510a80b3d1b9387b434378998e91f3da75c232423f4b49b5552f524a26546415255691f20c4986ca4e4f055290d14651d4a0c6549acfb012421234b2532782a4d921055aa7c9923e4961e4a480d1e429d1454c880c9e0a26b0190a4daa26429683528e5236a531852a749a8c91a54b0d232466964cb94e2a30b58d92d4349d4f8b296b0d132e534c848d93e1018da164e1ac94a4e692a24a63646d4593a7ce3051458c8a9968a182824d532d07924ce2465069d90b559ef11069c93970893126832fd5227c24e4aad09354b54b620c49afc24d73059d85fc7c5cc645fb84f6126b904fd2d473319e2774b82c6c126993597ea96c8cf10a034a0d4acfa5c648dc15e2ed)
(br 141
(br 103
(k 8 5 12 0x48456b24244ad9a8df0524a4654224525051a334b92b660aed037c148ab24d621ea122ac90a56cc149a14b0509142b24e2e913b2653a2774b1fa52d46c95a8a0886ba6a227e6a5b21a909bd4a2744eba490ad652214a987fa5c95da07b48ae45c935285da850713d87b1fcd2509530fb4b0d2854f9532a69f1352d9ed22b50e91bd124a442cb4aca020ec6338d0c54525a9c9cd20b6710ed1dc6ba9d2d3ea5828a4a522843fa765ae912d274de8092d4d6532112550c15aaf1)
(k 8 5 13 0x20a7eb642fe2af52023a41fa6b41bc53ad51418aa12e1041bf60a1aa7f78bb464a023c476b246a9b254c6aba5daa14198c4e9d276952708ed1d2d9074b54d9a48792fe4aa10f53a4bf5e88a9e2792fce96aa74fe2a4a9a6a76bc47887eafd7a1d2b516a4d4a992bc5aa9d2026c86c9db25405e299359bc518fd808a38b521676809fc1f48fcd4a9c9d4a8982851cf30524e414a53f9fb012429d6a84d5e2d522ec9041d1e026cc15ea20a6a86abc62f2923229335252424fed58a9196cd1dd2464455921131f82bf5c212542b24e91258fc1499c5c998e9a39421064c925509cd17096d2ea2496334782b648fa2e46494a3283a389abf452d35a39294d6a67f82bc5da9f))
(br 92
(k 5 5 8 0xb516b151aae509f8287b05b27d9e8bad59211349275f2f1)
(br 146
(k 6 5 10 0x9da5efd39484882c9cb56c8f928287a068a4165233daa11d3fb3c2d62f2d43d3af52966a8a56c8f920aad1aa9d9490522a49d51968f94ed2d9ef1)
(k 8 5 13 0x13b398ab847ebe48294a096d2c49a53054fc55922fd2902160b3b8aa4daa22ad50b67c89f94a8d211154a493a7d4a22ac921f292523d93ed95ac159ef10d94f884882a95b2324a58aba48282f6a6cf87bd4364e18285eb66a6fd40874ad48790f7ab3c42696e11d25f874b3e1ef94e85aa7c5a9ec708e5978fd3247ec16a69304b50aa172b3daa1f2c9276d50890f94295a936487b6ac5c1025b14b0f9a94b43c348b537a528b49ca08a12d49d3d9f3353f929116d554b3de206aafd058fbf44984b5058fa4daae51b22526caf4a5408cf6a8cf3842671784b553a10a9f17a52a043e57e33e1e3856a9d1054999e2d52d84b549ae920a4a54a1fb170b544c1487ca44ed3f156492917e4d6971720a8a890d4e52936a845ad4294e55189122c94cd60a7d09f8a8e9485aa9d67bc4e349)))))
(br 85
(br 145
(br 120
(br 118
(k 6 5 10 0x4996c0ee7c96e824d43cd043ca4daac52c21f66a3e416d2a50cee891127d1e58aa30753c92a12d6aaa59224c24ecf44a8c9562d2c3d89946d3e12a4ca7e4e1f49f14a449ed8b05)
(br 98
(k 8 5 13 0x5049587d274870f2022d53e276574b1256489ca835b879744487d0fa49648309267d0f649a75aa1596489d6a8c9b697c4f84549854d75aa712ec8423cba1c49723d210d3293e92f51c21e718f8184e26335a5c7ca4d4a23d423e49f0fa5d12627e5a4d54d2e9c5130507d7c882974e20ba8f08f9264d96b55521ab2d5092b0e292be49092149b553a79071495f24a4f918d4a0e2a525624ca134c1456cfaf94783993ecf12d6486982d1c678b254d058d90551d3e6b282175927cd6c3e53a3d4a0c6c1ea4e1a3265a7144a8c4ae0a257091a4796a89f071adbe438a8e43d4795c144a66a51e8ad5b6828895944e21034b28e4af90ba3e85d12b849e64ad54e83ea8c34a53050711349ac6c388d2733b82da4295d644aeb3093cb565a95)
(k 8 5 13 0x20ad507d35593271aa2e60a2548c9f696135868a5a965ac91262965a09552cb50f5bc15131f0f22652714a1929f5a9c60a242792944d4d6b56a81ed4ab71270f69098d4ac996c0494887cbd321330d7285b106911a41bc77448690ef4b41cb487a424c8b70d0779790d24a97c14e220d46c9528b70e2a3117418fa911194342e886c9e5e3252912327829f4e29f5a8349c4f512f0997ad056f2d4a849883489214acb452ce21067d48ad5aacf092a529f388a09c4419744d52794a33216a92d0f28f8836aaa5929d)))
(br 114
(k 8 5 12 0x5084b9ed021dd1211f39132b1a38b113b391cc9999b841cd39159418e631ccdc21621cd39ada258a14797c24628a5476ca2849593ce56e2c49f08eb852a1d56e734cb3c48449cb60a2a5053847084eb84264fab73582c4e699678cf1b41ad524c9f4c70f1529789d70ccefa4cc2d9278284a8a0a54c65bae9f42c5c29d6ac0454927a686ad369638470d2d4651e0a11114badce48ea5512a36287b1530f49ca49196accc9c8d599c5c9c893ae4a9229391ab331ab27a698d7e10280b14548899c889519aa2e49ca24da4526612b397091108932ce58a0de444e649063379b64e22470a55534d27562ed)
(k 8 5 13 0xaea3f411633318a67ce45b880ce59e26701192976291d101978f2e14e8953248fc44408a21e4de4e63e714484eb3c9726727589dc25ce2678b12563f2b0892858a4a8910b120c8a7913347cf2955e899b543c8ee272a34a849cac7738b153a25cc782f52ad58099f270cf6493a27449b26863545fca464c042249f5ab3e4e711122d441a459e2d4d6284808b567c9e422d54607ca26971f1ab014aadc4bd9224329275aaa90974e899b55521ab2d276aa1f2892227b12e54b56b625ac92f5390f2d58091113e4ae5e23c499e5aaa912d25b2f25d92b52564ac794b87926625cf25f945f29d38b148794d4b59233e6a2028f202931267303b97c713ca5d8a46c2f692a68f4a6cb45344fb3ce2b509f6789f1ddaa9d938969c4479f412e758693ad554ac5eb09)))
(br 118
(k 8 5 13 0x1326b19e35c9c2864a5c9cc8cd0c2f4d6830999a92e107154e97ae913249d7223c96a4e98a258a494accd41966b8111f4fc9c8b90692c553aa326a8e92724e9f828d51d24ba4e9f9687527c4b92554d4ca68632dea66f05b548e95ecd68295013325a99244ec3ce624506294418fa4d42653b48a4e755c88914b2562d4c314478fab9a08a53148311f4ee6a07344bf414cc647974fab93dd0e0a3549d2824a42ed05ab432b2153356a8cf129489fb5b2ae6ba988fb54b6630d64ea0d2a2744e9314a5123911231d5c1f42066afd33a443193a2254a284359354a6b689629ec8f8a50f2c550e8e122255479ae3cc616e8905d3cb151612b3524afd14ab707d448953cb16a7410c22453a2252a12a4a4fa8962a7d46f1)
(br 120
(br 130
(k 8 5 11 0x16d254a089f95a8c3f62e53d3b09f9de0d466b0e25dc5f8b93ed4ce64b4204fafd14ab751c7c5aa4e2543d92ab71466b96c044fa5216b6d16b0d2b2fda3889494958f88b2847ea54c640496a545a92b3512d4b8fd0fdac98d2b1fa19530a5948d3470a5a0a3c3c8a50d66994a5427cd645c9f12b4a4d34717e96dfce21a52a8951b141727d458a54a5221c4fd4a8a0a52810e21d4ba95398348e28912b4484a4ba8b12938a04fab5017d16c534a9408e359c52d95a55462845ba02a52e4314809f546116519a54a890a11f4c69126a5b4de205464d493a527d4b4e6354acbf6420c27324efd38a5686cf)
(k 7 5 11 0x14b21494629d2242c516a734ad0c529215a8249121a516a562a8c3e81cd2a7d628e91d25f9f490a553a19f2d0714eba439afc3165a242cf39a56861d2b50b54e9ad06d5141519415284856afd8085194180bf53a50c5286b44a8d8a2750d276fd2422462a1d2a0cd5fb430389fa895a98a2652a3a52950c86d4ca98c5339a54aa36793b2742dcfd678fd62d4c39895276b62447e8e69567d0dab17))
(k 7 5 11 0x51a774117e2dc419be0247e1e50c4cc7e0a22b415ea24828519028b2456a1c49aab22a643411533588949e87054ab3c5485085fc0a4e8aa8c1dd812a59f21a0a744963e56e3a2fc1528aac49ac35921cca30a362cd697178489d22a54cd64d464cb68f1d22a355355f8c596c5dfaf50de8289d9ea9d708912f40cf9ab54a9a5c5c2762a67c76120a34ac141a49582c5411d8ab262e4754170a748ab3dfae9))))
(br 118
(k 8 5 14 0x2dc96a7c2e63e5b0955ba844489f5c8910f65f113012e4b6c913232464d4d0a26a3cd4c496a63ca159f0f07312b3514164a156e2e51922e42b253e8313e163150b6a55b85056e22d3eb92541fd3e2c493a4aa55ba0e0a08bd2c833dadd42d90449222254ac51124cc5cf621443516448a0a24b622492a84488a5d6d125b3db159e1479487f20e775d0ff35112225255089107741a254a20d0a7b0771ed2252d1256d2508b3586b22a0d4a1930f1a41ad4a509150a26a2e64a454ad4c8f8a9d2d1223e912ea895295316c3c8b62e48b714a8a6d4c690894894b7142d056e53c4a9722e4fb5326a1fc4e8e62e15b44b150125a8aae6f222e7f12ab73c8a8ae493904b712244b15934b056b24c656c48c0448912c962c8c3083492495324d6224fe83048912c53594f8b88ba02896796d3ef1)
(br 112
(k 6 5 9 0x13923ab733c4f99f0909f13e9513ba89fc3253e1cd6f418a84c82253ac94f8b55bd06022b416e6a56a744ead4205439ac14606a622c4d6b2326ff5342c3d9efd)
(br 120
(k 8 5 11 0x224912d48aa1aa528e4edfa112851b244a965b7713b3fa3e18a1068952cb529a3a7c8a9011126ca0c3596e5a3161a47d2222573411062952b4048692d4acfe25b154050a8912548b153e098ad41cb1682b7041d1c7e98b4f359014254f0fd4e94a13aa520a0cfe9f8b827d4a4ec040be8e112b704298d53bc9ec1c5129f35b1646c913a9d85a98a896488118a895283ea942127d9aa4ab512d4489d4b592c5a58275d3152a654e3e54d09648c912a349932dacb140f75392c3e5212ba0d0c0bf2ba99ac96827ce3779a8a7a44489f49a838b154a89a096c21b414aeae566864d4c55e49ad44628459aca6a70f0792258a3664a49d350a5a0a6ac53e839c5c50d254587b95ddc4a98a9f96d2e0a414411a44d61a25a6911744a958b410895282da5335828829f56a2144496c4344acb512414fa6b62a7e46cf)
(k 6 5 9 0x38a7c09113a838aa7dfac9141408b150887a149d88587ab592cf091a7db2404588b15469614a58a0cd6d948d6e20c7eadc404c54a613231623161a2150113ec57ec5d92f5))))))
(br 89
(br 103
(br 141
(k 8 5 13 0x4290528ca089a9d65ea91225187b4bc97a8e028564bf44949bd445289b39b660a23a4de0ac904cab63b5d2a437849505a9a5f4510291648829e4928552460ac93da15fae91322644ccd54602d9ed22fd82892ba4246a6122b93dc14409251fa51a644153692a84f64949906f35aa4d2ed428fd23a9a9254d4545471d7ea643d8991fb1f4652551bb53a112284de214a1252912ec141a41963a8951894a7b0548b243f5223f53548c34ca5461a47d17486a1444bf60a815a92521b353a4565234161a21446676a3769a4224858281dea2e92432326b05868549aca376d0416d4622c45aa52974c754a3f43f9fa7b29482a845092b28450a0474a948ce06a6284811d29ba02a59da2c7491f0e33b1193fa465b4083cbf41e6327f11d749c4f69d27a2a63a3f54624a4748c3e9163b4fd429bcd6475233ca65aaf1)
(k 8 5 12 0x97c344cb5424a214d240a6e0aed2226a8993569624a1f49d97a8c40a1a994dbd427452bb6823d49d0e2a58e8e508ed2ce227536a39288ea7a54a640e29d4083b50a1c4fa9935d2c3b9073b6abc4928d5a1925939f210536a14e924ab513d1f492ad5462f45ec9dd35305ed4cf64bce97ca7426e5e49cf974c34d57a84d5f30d13d358a521a4ed045a941869a48b9170fe94cf56a16a4cca53a7b51c9407b50cf60a282a34154a21b411153dca53ae91325496a24ea12a4ba1ec38a2c1c4d6993e86f1d2204e27b4eb55e32b))
(br 145
(k 8 5 11 0x9953b244189980b546a9b22954ef1092a6aa3358a5538996cbb48d810b1b789ad5247d363c49924e569e2f952893a9c53a644dbb57a1529d414132f182a9c2023c552832053a47d57202405cb2f20210aa978c6d326b6a9bc05f0151939495018f8d51b248482a95e299538990a716a89648a703cc06429d6abc4e22fc72925a2bc43b57ebd1e23c6024052576b243c4738283b622892fd7a3c4225e35f64c7d367b)
(k 8 5 13 0x1197e8fdadbb47e8fd7a91922228532fd76a9c6487ebd54f2b1922d4a54483da65b2204f94e89792f8a813a7f3cc54f6bd25e28d4ec903f5020d6549bd0b3d53b55ea22ac906b3da522754ed5788d5277430a53fb643d90a64bf4474c6809011121fc73809ed7a1322a454bf67aa7405aaf5028dfb418084c66a9d07f2946f4e9fb016abc45e88914e6abf54228c6b05d3fb54518a3a1a95e214a832e43a55210b3d7ed6c7489d5e854a735107b82bc54a1d29d6a9fc528d5788264aa853c53b7e89954a9cde0ba3a50aa10e9428fd48b24428f154a94998354b2fd1ab355385486b42bf49bbc6b69931bb63717)))
(br 85
(br 145
(br 118
(k 7 5 11 0xa12f51f3845f9622e4a9929411124d4c52ec3412aa9af8282c531cf6b72578a3c2942e4d735869b212ad9888e5384788f282a445f9c2192754d9ee4a9909952e4a0891e6821e51f9c8a29e64ac578a8c4c81e4fa495226327a8faa45289712a2726b3cd5e4a2ba958fb15e2d5)
(br 120
(br 106
(k 7 5 11 0x992542126b4883ca65920f29910935ad4e27d131ac8bc87926d052a4ec18d069107794877548d247cf2959e81acc625297a7a633ea456acf0f5ae92e1292433b95894cee3f5d4a93b256952868f9f67ac503bc24e22a59207a84a53379e4519093c86b4f4fa95131678790f2f53ea0d8a9d)
(br 103
(k 7 5 11 0x2d454a545ace44fd22494325ea72a46a6287050eec997974419370d03aa954204654a9512224134ef310869cc7c38c952b1d07d4a88e87d34a5486886c5ce68920c21a735ab24e22948ea55175b92f256691e48683ece6560a2c939a244962e8362a8c3e8555b92572851a95250fa2e89b3c8359f48651cbe1a13a7328c3e8f53c87d518430777a934b94ad063a99)
(k 8 5 13 0x12f202a30e2b91124049fcf65eb70959f65ec50448a952c34979f6021f53a28cb706152912692020f2a992cbd8ac913a959b21f58a31672f90990895a8611326352c344c9f602244996c9432867d62838d0c3889946d4a1eb430797aa64fb0107d3890db2912c50ee9d648d918b397c95c5a96e25e6b09dc356e22546b50a986a96022a4a34e93d0d24be1b25112b714a4e47144a8d8a13a4ace3150fac518b397cd6c2759227241686711054ab15464e49cad4628a1d960a5d13f82c344c84fe0b4344c756f1f)))
(br 122
(br 106
(k 6 5 9 0x3697a9533c9784ace26b4bb141c49697ac54b80f4e29712b2d54ac44cc775f8790ee979393cd2c998ee7312b3ca5d8a20d529d)
(k 8 5 12 0x1ad2ab712d2f593010915bb3c479053e5461f2a33c88320b2d5087154b14478324baa36288f5e952b1162315f29d1124c8b1929154944890992adc3ba4a45c929cd6e9967822b2f679f4629622a4a0b144cb3ca7cccee152c5a9c7622e507d4d89b44826ce13689b44c0464a024f6221c666c5478951cc6486494536c51054191d4ab3c82a3a15cda1cc409b62225b2b9c9390db114aa256e38415cf2c508111d709e59e9508152899a028111d9c9e5c29d14a25b0147e0a2dd9229496b26722573942495c7e22895188e8fa2257a283018fa6c92a021e4ae0c69b09731b26668f102939c22232707964c551e4aca1c6ca185f3ec4512a358ad44a83bc9d055f85aa6c39912991120919ea966a2263a5d1179e93d50e4e284b539c156ed9))
(k 7 5 11 0x484434d633c5bc14a33b8a931cbc8684cae65a25a951294aa8c58a659f2512a53cda28caea5eb7137053e85b9ec3dcb6531104f6427547922244fa0d67d9a897c349d7087d0a33ea44243279ea556ed518a958c547e7218a8fa75aaf9))))
(br 118
(k 8 5 13 0x17ae913d74c5c28d121254dc5d354c82231f6aae52acf20228c9a93564d4e7e18a8926a6aa649a88fcf535b1a6e9567d741167a504953a512354a0c944946b0734a99e82173196acf4e967aa48f88c8e91ac9592b3c4b64b5b2224ec7ce607da09127927a6a8a931a544aa3ae999a5c74a7a255527a8fd266b91fa839f84b444cf50682add4a2547492aa912a256970567b641f46aa559e2835b45a2e2950631447eb65f18a4f63b2520a264eab90b9678d5132b98fa544e462cf6b63145093d4e522cf2429ca964a364584979aab225e9f1f4a98c9f8a5436b683a985720b1f243172824ee3e8910512b3b8fa9413ab1cd64a2e4628916ac04f20b992db480d660a50499354475395b9572b31f6a98d2acfa19413144e8fa2258a1398f9e43eb152acf12a4491921a8962a9546f1)
(br 120
(k 8 5 12 0x1472920214a44a8d8b5b24b1d07344886b1495ca4a1c054a3144ad8a4061aa54fcd6254c518a21289a1cfc628a386a963f050a354cd61ae7628e3e2869713aa58091f23ea31392528fcd4faa513935a3e9762b541ee6a4d5419e89b22e968b84ac14c5948abd0494cf4a5cd5aa244509057eb14488d674a946291623e7d48b547e9299a88eadc54b567a474fd5a91d9ca541731f829254a58a4a44dc753a0715aa5c9d265aa1364a51dadc949a89bac935566531f4a9cea606a9ce4a9d26afd09a9f45e6af3db69353f42dd2a64cf6b3051aa5c89ad5c634a88b2724ea564a295d31da1856d8b0d14392bf486cd42942db2b4954b5362ca422c7d4487d28695a256a224459f54a47d3d27aac921a0d0c4f58b2b4ac141059e9e54216e794a84a4a54d52ac53eb54458b7ad97fa1c7546cf)
(k 8 5 11 0x2b9329506acbd2e17a9544c044a9529d06b4b8a92643c87945932b96a8a34e88fa02a90f21ab055c9cd2acf04aa6d6a2f497286384d628e3eb558943295b23659e12f0511d4ba742257ad933dfae9051c7e6a8e89e962c905199851b167a23aa39c8b754c444e9b2a5a98a314627aa3988d90a554a0c7088940672a3ad9ac3567a32462a9452aa4358d52f58a3a56297adcce5e31451d6c648b15e91d2f6963666273044d0c6acce6252aa62ef5))))
(br 103
(k 8 5 15 0xc92d58112a1a4795a92564a146084093a45c4fc92d4cf70542b25fae915a9a888c7c9ab26ba254c5112268e680901aeb250aed09ec36464f6521229abf5324947ea74274fd40912b527a448fd48b1592245410fd434448fa648ba8b1291c4fb2b5a9ec45cc14a8fd1f4ac9fa292522847d9e9756a818294125226519b6cd48c84286945a84952e845c647f314fb3d13716e7a12b3d3ca324cbf4232a11f50262a75aa0254c595db5ab292561165b62c148ca4a9d1162a31718a5b4488fcd5193ec354a12550a14a51323f9121fd4226c7ec7cf29524a2448942b2425489349392144291269488435125b52b15da1929d04e45a643256a3253a28434a556e2549d4c81f5165b52d842875b8b8a52d516274a5868a1929794a9763af1)
(k 8 5 13 0x3f592851db391aa60923202c14c90d2521fd92c53b54af11aa48c9fd44608fd80a46d52023f47ec065ec97a895a6cfd0a731c8c4ae6a3f60291b55e21254e52d9192d9786aa15fb0170880b2408514f3531c8d92f1769ec448954146492344454e9317449058f90507f8bcf427b0542a2612b11211933d2e8449750a304a5123a492f84cf51f82897a5b5b70b143d88964923ae8e19cc05ea1235a941244b52142654b0d828fd6ac041fa95213056088b4a4c94494ac578864c5d1f0226028564cfc94917868256ba1146b419041a52a4a43bc7d225b52bc5dab7)))))))
(br 103
(br 133
(br 120
(br 116
(br 65
(br 82
(br 155
(k 8 5 14 0x43438c7424b548ee0c728e50ff154e9055ea1a17a7f1cb190a1abc76f3432324566222ca488b489b359938d50739dc549cc641a64f0dabc1c9584fd173fa5715394d236472934c5ac84f91cfa3653b0ee8b5e8979fe1a0915082ab6517438eb0c4a5020e6811827122e69828650ca81276939c66a0ff0908172ca5150e240c653a3949f05b7ace42d91c9589f8ca1cfa4646086940c9e1a55c9506548b6443cac228a211cd21a487c196e3aa3)
(br 149
(k 7 5 13 0x8e963a69424549c939acc261f7f21e5f1462ceae872769ca1e30d2f0891ca8c072abb18103352748e9555763ab8448e546672fc5c19cc3ab88b0cebd0891c8ce5f212bb886dbea220abd8791d4727091429217f86921d4620a9aaf434867416ef4d29a9d87f9a9355deb70d938a48bd534a6ab30d9cbd48690d50c9c2ad51868b1d462a146abaaceeaf07)
(k 8 5 11 0xe66ca8c9f85f8b8a10a31997e4e670bcd2cce244246335721b2f61a9c3d51d23b0f21c77ab88ec3ca121e28696778b85ecfc82c3c87bfc38c74448a19084493522c353d0c868918a92f9093108598d0c94ced460ff13a9cbd6523fca19ad0ca8a3210a7d9495d287358aceeae17b554bc9787d98c544e97a9c9cb1922a275aa7fc86960ce914e4a4a0ae50698ab0c30e0a3962a4569a7d2528293916e719aaf4389159da749d89d0814ed667205199d133914621513559ac364f07)))
(br 94
(k 7 5 11 0xfd1aa184fa3294b2533714f0f0cb2745a8c21f314bc6cca49887e9de7717a182fc5e569b0fd20a4f662c922e31cd44a66ac34f87b0ff5389acee2f4322f2b4d90712c7b27a414d2c951a148ba4e49d3626c877f86122e3da8d92262f50d5988979ff317ad548b9aa2631749d374ad665f1317e90f21ea3425ab3b40a744085b9846ca06f245e5645c6294469137bc84de1e4795a054695)
(br 78
(k 8 5 12 0x13b72b2c72dcc8784ee6e27b7393b95964b0678785f7a887a77198aacc95843ce2cb3ba0e4acde28c176327fc3c5661ecb1965b20f2b3d92b4dc9baeacb4391510995915b197c4552211d1751cec1192b71720cc433a2f2b598772323bcdd970f40b5407d4f5cb1dab8e52092741c83a2f2b26e4566256e4f532f87d3f44ac5b0caa31567998c56a22e640b2c51cdca1a6e770774092b5590a51c5c4a6ae43455e871522ae551c1e76c9)
(k 8 5 14 0x9b93b9eca4ab847a19279ea6f1d2a645efa45bd4ac9fe829274d5021378ed5c94a05eaa10929784fd6441d0f4f9fd820779d8777acf449ef2fd64a143d89093f65adc2523dbf8c3296b72523da185999eb63d48795d5c23929aa9159dcdc30e6e4f52955e7e4f45759737878b0cdc5849b430ab9fa6ecb8ac74ba2535d1299c9544e66e5b22e838de912564388121e6ecb3eb5425282d348b92145e869b2421472782bf51229a204ce14737239f49b921243434dd92fd48b146a883c9e0a2a705bc8d904de772b62cd5052620879acee52d5ae88945497a1e41d3793c15fa1745bd5c272774ee1e93b2c0df572de6e21e9d95d9fb2c43caecfd97376ade4378ba55c9fcdcac8ff4d50f2765cae3a95))))
(br 89
(br 155
(br 82
(k 7 5 11 0x7f224438fe07f45c1e0a910893fb94519ca464a69fcca9d2ba4f842cc59210a3fb266abd0d28ca4e1fd4212442a853e22c4ed127f64c3432522354a9878771fd4221c3fd2c3b91236409a772ec54d28b12252c5d0872ea45b22447321ca9878691fd422ba18879cc87a2c3491227ce27f13218ce2918d8870691ea2c9119243ce615c7334a243f9221fcd25f1228d9c5471d)
(k 8 5 11 0xc913220b596497482a4f0d21e4d487d6d3256cad8333fa4592fd082c3c259336d20b5907b2b23d509767a1ecac8f25d026a1cbb0f1463b8ba4ec4b43a846587b1e546998eb5427e7a0de1be630556dfac50853f48eb96b223ae57f8ff3c88ac3c8ac744663ae53791510f2862b294082a9bc4545667b193ba0413d40c64964c48ebfc47543591e9ec0c3593d837c3d02a306f7288a9e5027f6aa7428cff87845bfc9d8e84250b354f851c142663aff1199a9190f69d28cff8792c4f50f40898a56814e9644c4859aa7cf229c9aa644f4d24c54630a1592bd))
(br 135
(k 8 5 12 0x324439fe56d5732e4e5d1024c92724f052ebd49389ec9d924c532fd15224ec97eb140f5323fc94d654249c9390ea12e8a19c443a8426329aca663ad527a5647a3f849eb69597c38929429bc1bd4e464eeff4c84c4ce45e2b2915d9c9159e873117a1d9662d540a7456d3227442a64f20fd4154f3116545e6293d6c264bf2b2b6519950220a4c5eb1749c53a2c991fa9586938a1592bd22a7286346496224ca13240cc445e9214f31a1c157a17c33a9c2462e53c649ca2e1bc438ef57388691221dd134b1126f53d0e3aa5)
(br 55
(k 7 5 10 0x43a8422d46990e524f1d459425d256648a17284cd5c33c9cba12782b961a2b6c97ea1445a0a44b140d3497295b11339256277219f9211fe4ee511648512c986851a2c2ea1c2a6428d8a9174ce898ea942b35b6a8891c54a1c4519aa4c966564247aa643f83fa96535d7283885d0e33b44a949da663a9d)
(k 8 5 11 0x50c8ec6c658e5236cb3b88ea2d4e47472a3b2123a79adcfc6a898d3c2763a1760a2161aa1ac88529c42d3d4b270649ab3b0854f9394e89d48d260e1e44e91d48a844d69226b496c91b0d59ed25434f0d517a7ed260e4f4fd0e69d355973b9387ea442369153a573f06b4290d8d864949a888150a8ca4a1b1ba79150c651b2e5727af91c4e850a963a09164cc4286a534c764250cc52529d14364af4a1891274a1ad8892454f1d2728e84cc744caf66a132bd648ce2e192bd1ca19d7a8ebd44fa3a524408d2a7509933d27a4763605d7aa9433b949ec749aa3a18b1b9eb24675b9391949c1cb194c9aa9d1ea13b38cd53e2149964af60f4b))))
(br 97
(k 7 5 12 0x5097a22e895286a9bc3eaac9b8225467d5597e561c40ee93cd4e25b2560fa8962aac8aa0a86aae0493e9355ed5cef374f9150716a9f462bf46a8857e9dd23071322a4910774de6a4ed370b6879f85b93a65ca26450a0a6f094b967a28c991bca186cdd0a13f43a8428c817283f9fe7d8ea6421d420de3d1425d8e83fc9c9399c773ea45aacb11206f52c35ca2b6898e8fd1057ea143888950a9522a7)
(br 81
(br 83
(k 6 5 9 0xf64ca74428d2a10852560a09a43d3a876a9326f11d6a9324757b350598b9422131f72909bd87948a042057a0b2e54553ac9)
(k 8 5 13 0xb743485284339f43391d355424d0bd17a4d3ed248690a2f4fa71052c764e4d440b557a2ac2661e8b5ba544dd3e55c9c8852961b271925652786a52f523735ad9152830d13e325597a8869415ec164f3720aab95855a9424490b258afd044a05ca2444fa958a7d0851354f9f696bd17a3f529558ab2f6569535c1c5e8c92f62e2de690fd64a645e8bd87c5d0a17b1717a85274e22041a63ab724e4e8691330f7e86aade3a6f4aa6c4fa56354379931d8f9591aa0c13e9be3b574384150a3f51d4a8a120a86850c149eb563e47408fd10a9d64d7c325214f88a9aa9d95c3e4e2850f10a21d4227d2a2849113d95a64df590f5395324ac7f262876acd44a93a0a14ecac862547ea563989f8dcec4893e07daedae570f20a4f5caa12386a8d58cc243f4d59d9432743a042744ecac7344b266ecb))
(br 57
(k 8 5 11 0x52495116a4adc6a8895292a6b2b614ac93b8252713ea6438a24d61029f3952a19c26592276923952a77a1c1c2f61e43e364849cc345b84ac85573f2365256f27a79270bd84c3c43d4e7b17a3161e72ade3e53c938ab8ba7c29e3f0f18a27298c5e9ec910f27ec9539ec8b8e58f8878f54caf4e2b7b185baac4ea9c4c60a5e8bd8e8a917aa72cc3c2544ea9cdee522e4e84761ebd388993149d53b26869b10a21e8523ad55490f13f879f43ba1a22b0f0ff273eb944390f0b7273eb55323fc50c8ecfdeb0f06526e5dacb9455893b94b61dc3bcfc53d0e1ed505b729290f2d587a049088aa663a204ce2870f4554e1ca7d27681939153f43b9066ec94e8fd242d5131828a76a8991313ca06c70f10221e6f3eb9443cee4ed0e2729a85d3e99d56053a661f3f1fb5337c752acb)
(k 8 5 12 0x149abc7c4892a4d6961224a9ac276924ad2e630714b1fb27409275e82fd26ae1dc87a04a73d8d521ebd4348797a21aa764c7c5e9274f8d54893149c4ea9d934f8da6c244fd40a5629ca08a113b199ed5cab8f84ab54729aa64d442450e0fb1d4fa866e2548104d4a9fa2549da884f90d0d31dac87fa45ab370d540ce48e9833550a1e4ecb20e4a84c593491ca9ca54ee47446e6221442b24e221e814ac5c43d2a354c94e89d5ea9d361aa7ebfc1dd222853a26b1f4ac74430952850e1dd57631aa1de3a1bd4e4766f1b23e4e4ee4748ec6e6e0d54c5029d53c3d9743))))))
(br 106
(br 65
(br 131
(k 7 5 10 0x95cb496896a85227ac1452894cd6aa0d32bac8a17fc845365e25e7d12f9dcb54248494cbd3a2469dcb498c852a094d0c509a5230512dac8a594cbc274a506996a9aa1269431225094a690a1295172faac85876325a45416b19aacd429491aacb67609d5ac66622049692d8ca4272a84534aacb632a524272a75674b)
(br 149
(k 8 5 14 0x13a528b3628e33f0d22726296753566ff0f05b4167e564ad9ac4e5eaa38783a90243cfeeea70b529b399793131505272272a5a6cbd564147a8a797a742f85f9aa0a46546bd87c5c9789dd744d6773d1591e67a9113d16cf29d255964ec2a73937bd546037ce5eaa3538b314a7aa8d0e0d24ab2c3da9c30d96879fcdc9d90551935536721024260aa3a790f0b62aec6095accd4849ea90ce47acf61f7f0f59c824a44a12067a2f42193d1eb2f9aa848484bedea127b559a83da8d669d1c97c05aa44958294d90aaec603f55cbcc551d3cce25e48cf4276b28ec84509370510a2756a2757a13b0926d02a35396329ec50359757a4a8f94e8bd0fa9d2a84a8ea9dcdc9bd3d8b7506b2e8359765e710a359a950f57)
(br 140
(br 171
(k 7 5 12 0x490fa43e3a7159a942871751a6c29eb30ab371371550f5925e4beab4d3e8554ba2ccaa9a54b3b968a1d6443d6e54c2aaccc33bcec9b937a5bfe7a29435a8c61875158c31d4f34b2b6438ea10e553c85a9d4d33d8ea8456542628a521f5990890d3c4869e205236599c16709409dcf219c7921e9da054627e33b0cbd8aacb43a742966a8b8cb1cb37a98b727acb7f8b72b32322e50dcc3a9ae3a95)
(k 8 5 11 0x29eef431213b94f2f25a978b38e8b528e861869d1662853a5557a28587351469cc769f1710e0ea30d3a790de953f91d1ed6a50c5989cace128123b3151cdc32d0e17b43186509e4a187fb2d4398a54fe13a19ca6a8566875a8395424acf4618c372cb44aaf49894da794e45c3aa9ca20ea72a9eb29d90cfc599962634b13b594bc4c69697c54a9c74ac8a9bfe733d9b8a70399f48b8b5ad4fb315192abd0814bca59d9214d451cf66229eb29d0b79e853cf54b29773aa8a714f3d2ff4bad8950879fcdca7acc76870f))
(k 8 5 13 0x21d2f117518a365d6c4bd8a4bc459239fb156e0815e9f4848953ab162e21ca3658a69fb2f2729f89197d54409fac553d3c147399a8a72aeff918bd2945bab252cee424ee520953ccfc5667f298ed0ca682057b099a9590b384cd482a7b3f9189d88584af41a57a2950e7d9485ad0c5aa8c28cb5488fa59d5c1a52a59cfe3b372720cb4ad5e460254a2772de873927a5b812b393bd0eaf2387850d8232c4d9e52b2310e2dc8783aa767a519cc74509222dcfe32ca54a8cb2550f299f8509462448153d2c4d529519314a51d59d3c3c851d2e53438b848ca5171463f48b90ea3a7a9c9181ae5ab7948f221d3acb97891cbc3ba2e810e2b703c96c4ac06461e63a750fa9790e4fc4888121cfb7b1e52acb0a13b8a18284090faca84f22750ec324629d161762e48c5b8b740a1f1720a8e6ef5))))
(br 89
(br 135
(k 8 5 12 0x4ac3f47f9b91c0f6597e8811ed7aa70f20ee539ec6587ca9c9a819ea8482a4e1a4409ac428a134902a353a2c9e8fe1ca6f1427f06745dfa0fe438482588ea77c9158ca05461bc18cbe7b056613359b9376195b45d277a9fc28e3249dea4de1232c6599c95c9c84cdeb2813ca740966f0ce939f67a1fa409352c2194d67d204ce39131378d24c44ae63194091d464e52109d6591d9b91c1acfa4853732c962331d196abcf47a771397a891d6e3a0fb010df1f102a39399cf29923e958552045ecacd20ca4caf63214e3fd332b0bd538bda1c64e220426884ad4faa312b485fe1f63299296022f4a512b3d82eb96b26914b8a9575e85094a618e851965399ec666e87)
(br 128
(k 6 5 10 0x21c3e9171d1fa49c95a8cbe992121ad0221c1ecb2850b2ac86b9d859848873ea05461171d52ad41e83d7e89dc649daf74b09187393d667afd28cfa79)
(k 8 5 13 0x1230de0fe811bd239ec9ca58a9cf54b0f35b9fc6453896a96be10a3d0b5296a38493d93e4cde28c852b35791c7c1bc93ad67a4249dcdc5386909d84a066f5926f3d08a98d0214e811164f6b7313787d1599e9a66f27518a727e93d6c24f3d2e9a64210c658639186b93a8ccf2b0ff49d593c89ba8e322a43fa84bd4d882cfca7a5727146284a38ccdd160fd9baa4185461bd3f2572765898a8c5192e6ea10accdc678ca950e04d472a732927458673e85f4e86746c3397cf2a30ff37a47214cc74274fe52cc343957132c328e6e0d27b0de25b598ca1c378fa4dcf61bca10bb1943cfc117210de45ad4d327958a11463486928d4a8524214e6b51a645493b11dab9ae3224e1c6fa6f242ff34a1e3e464b50529764f591530525a4ec860ee5)))
(br 81
(br 83
(k 8 5 11 0x4d49ccac1a49a0df2b232464de594e8938d32b4ca1c8ea362d61e4750f9a84d4392a8b12b1a50e9106945893cde5645d0f22e7321c7a9ec279a88093795af41ae569991880aa6275279591c7ea024ab14de8522e425ca425313e61e49c9122e425230f7a835a2c9cc5cbcdeca79279ba86fd808fd1f2911ca195226313a728bd11e1f531392129d2132da5c5e3e4e5231eb5715950a9210b39378599bc9c938e59693445923969091656abd2463e4319eaa1ab863143371f25a9be4e08ef987a765681)
(k 8 5 12 0x4ccac2452b80895a64cf27101a58cf1710a3e89ccc51d26891a4a842be632a65ecae4e8b8ab5ba548f91947c2046e5b13123a8cd2e9e2449556c474af570954756f4b8f9be2e1f43f4df1747c2b837a5498ab659afcae4e26424f2b0fb015e87d34a043e88562817e2e7b5ba842e8fa135320d3013952a4e8950d23eb15226f11b9a840cac8e123012022563b175b9e66e9b0a12aa7d9584acfa912063e23f570fe0ff57ba9f50e2048720217c43a3aa1bd98c4e502828ab4763f530c32549b3c82542e8631ccd556673e8164d247438164d28719c165425b13b0f40cae4e21c508f93950f1097295d0224ea14398c508a1938591423ec3cde0b3270c67d43cae6ecb))
(br 97
(k 8 5 11 0x4bc3cc85321164b44597d4321958949fa0df293e9c47e8a4ca4fb0106f4588e26a50c9aa5ec590c06467748c1c839213b83590f1d091968658e9dc2af2f3b9231cc3ba44f2439f53211d909cd430fe1025b439f53a41c96a329f89158e568750b2c3f65e1bd0520a731fa4b5426b4289d10916c699184b58a3d37c14919639582132b3a8f63a48d017e9ad221074896c731c4244d610a4ec3d4281042cf66a1d49a4e9bd0ea7)
(br 101
(k 8 5 12 0x2435598c1c4854e83aaf2b1fe9888ed5e7a41d571f1593a840a9cd60794ed4494a0a06941cb773aca850f272560eb1d8f91d5089484885d2da86b28793cdc4a9ea4649a8df3d7f8812330f46d0554e6e23a47cd6910fd4a9632570f98a054e12baca444ad8d0f4313d488b7257074a88e8954098c4bca9cf43f52281319ad4e26e6f0ea3e96c4310220a5b46e6e273314064e634d84090f3ca7427a7535a444091d3f424ce4ea87a544e92f488839ac2a4df1b4a81e8d291034c6cd6955b9190b626b0f35bd483a1f314c8cc13d1e9ad224e89e9ad322a4549ac1523d359952a433bc8c729190e58c9dc3f48cc3cf33d0fe5593b43c853a0ee9d0753e90149cf22750f3d07743d3b214c86f0928cd4c3f8790f3277e9d43793b90b948f91947c8e48535558691fd2137c7493853cfe3e4648e8dea7a1c3d2a73)
(k 8 5 12 0x476ae4c92725411cc69135c7c72a5652d2d4a531a18a50829f64ee539935045cd64e7d1163eb952b91c1c5383727a90ce6560ff489567729cf624e53c7e360ba4f672f50f31d22e4163a45d1d80bf44dc37cc6725ea448ba3b21a19212434f29e2de3f1d1219fa3ee505eadc94af31da78fd484a746c42ade3f6322e5b87ea548ec84de12b1d0df0122efd16f213cd0ce625f391fa4a90b012f4075629beaea725e07945b169f271ea20a8b0404d25b82d5c7e5e65e27a1f495ae89923a9518a9119c06373710a39490a154222c22cd2794a88b069509dc0f495378850f24ac04d23348ade469b))))))
(br 114
(br 81
(br 131
(k 8 5 12 0x892461752dac92da5a641c4899c89109a2ea265ac91354488905d488a5975132d649014b44b6472f12a167013ed2d326b23e8092f8a9413244aea359968a1ab864c544a9064e5355658264cb6968126aac8abc342cd3315529431599cc34244892cd4b2d6488ad350d14b9a9f48f8349132d115ae9f696455194344f9572d09108a4a9fcde22495558deaea5099226721228307a893142c8e68596b24d623e9791cacc0497c5464839accb464880cac659791ccb6b35709cd565a8a9358c8254c9aacb49a9827d35d2d033b)
(br 155
(k 8 5 12 0x2554b2535911f2e91547ca18e895c3c4e63ab34e84fb2c65a1cfa9907a975125a839a64419093dcbd394eb244352b23966a510d1f52b4c8854ad4ec3196434891798f8b7a1ca465b263a14357142694bc3e84fcf65f1f84c143492a1ea9560886bd5091364b50d37cec84a84448fa9d87d4b542870ba27c634e87d50c8f0f6582761f5921e25b2f25b398f9424b61af514d4ec254e4bca1c650d0fa86b04295134d15516f43949921bca1d2e72f512f3e901a683e943579cc250681)
(k 8 5 13 0x9a9059ecac8084a9f49ea065621440a754ecb09acadea2ce3a3d51d5b92b4754f4329e43c91d5d0e05b3e83ecad43576584d6569909d95932c912a10687cad3a2aaf5968f586a054f2f2c64e4ce4149cb24be19339232414244de8141919a5d3d36224c92b24bdea2563a9921e4e632a19424ae5a20e1a8153c5c275321c48914f2d648894a4808e28b94e21a8b5ba642165a53b24d61c4a5c5c4aadc25b4b8ba6c9a94b9790112b2d9ca9d0232c40536b729635c5e762732919687040ce5929d25e08153cbd9221429ebf2f82cf612141ab9a44a864a82cbab85296f290d2c9a1c14658c90a2a5264e28b8955388b5b9ae3b1f)))
(br 101
(br 74
(k 7 5 10 0x3a9f44dc8e1ae32564e69381f46b9e925ea49c3793fa19cd33291410a1959fe5a2b32b9ec142667a09937d5e3224699123549332b3e8692644c8999ec6542265190ab378990d7193b94e0d61acd357132f55bcfc1330f378737acde862a4732dc9c93d82c8e3f1d)
(br 130
(k 6 5 10 0x434434fe87aa425a8511d16d0f9b89bc8e4e7d54a6c09f87c7e3a55cabcac59ad61212da9c7c5aacc4ad563a96a7d93a243ea3a2471d44842cae1210a3ec250223b5921a3f909213275ad34d2a1)
(k 8 5 15 0x2748ca8563276276aa274fb29060cde3230ca12c891137a6a84d31d0f5a6a1a0ff0d4e9633ea6421ef5428990833ac754243c9108187a154e23b1913224427e6a758ccec30cea9682ccba9110f409013b9f47aa16522444c9226f43420ceb198ecfc2456694829e1eb38ec7eae47c5091f4491f489d430e1207d48ad65281086b0c48c8cea43c30d3e8f91cfa99938b30b67d0a1418e613e831ccd624489619d45a93a274fa16f272841bd861431941d5e6a811424e87f2465b3ea650f3d1424e8f513ac3448a1a763248c8ca86122f6aaac6a1a0c3e93ac3948869dc55d0d3b90c43c9c9388aa33573b87d439190ee21c7726b2d809f43fc34d6c34c8879074893e6b12d2574326e4de527d4891550d0d4e89135a0d932f1424f44f522b52869d648379a559136448d66197441cba2327361a753321)))
(k 8 5 11 0x871ad4ec3127067acc154226ea512b9688ec3e8686a9d86205272b21cd329521e2052b054db0409945c3c4061e73042a661a0429ceb6992ec8464a12284eb050d24c90f4e5160be815582e8ea47632474d343122c541a5536b70c109948bd4fa4342653f2393896a443254948bd44890d41c9cba264969542644cc364e6b908a1434b7829212652a464389013eab29913a22cc92826993c841a52210e549ccfe122a92a2c938c156707)))
(br 101
(k 8 5 11 0x4fa8c16cea5192d1374d91cbc3e8fe519230eb1d0a1408a13f821e3a995192726498a4e7597cd61a4d43e9fc93855ca502a303c9d61a25b2321e388753bcd532071bea06532f7aa748685d3e434a0cfa0d31d4487d10e9783ad6443a5f397cc344d69b0509bc14eb1d508a34bc43a5e1c4879dc344347f8ea5e754ead47a85566f2724f2b5760a0fb294e84bc924cbd47a8a195c165a0913a9559d92787d6487bd428cde2aca99cc9ba8e3ef9043e6b1f93c15fa95)
(br 81
(br 65
(k 7 5 11 0x5a94a4354ba1ce45e85ead61b2b1fa0b53d672b3a78b5486572716a3d51da591d2950e2f4877e87a91d50c5d6f3722a58c957a89525a6fac8b57c82566f93ad4958294b49c4c50548adc4b6ae0ca4acb6962de4e815e8249a48b92745dea45c818a8512749c89508e7d968ca81092690bd2c488949f60a2565d8a88c8d247122b7969bd4b07)
(k 8 5 12 0x5b48cfa255fa868449f45065e5ba65eb5b0f54e87d5284f9f5235ecac26a711f33986a3a45d27246955e88922d6e09f91a029929624646bd115a589f2851643512b50b64f8205ea8b2660220a096f596c0512a51423d6461ea96c8e5695839ac3f53213e9c93749dfb3527240bd53a12b11692165352334b9bc544d5228ec149184cc8e3a655e8712472b12782c041033538905809354063b1b0f926abd869ea48e3b395a84492795cdc7a88b1327d96c044b5224b60245e3b1b1017aa3a03d1327d80bd4ad8bf1d37ce54ab313a22c8ecdd2b12249cfb055e92a9b))
(k 7 5 14 0x121082ad5424e9bc828815ed2c2757a829ea4842457b1524e252915ec15667113a1869d1224daf65e2822ce4e5248ed563e918289b4abf49081dc7a84f916f596a2b6149e5e21b2390c1d8617a1e4f50f24fc560f4b24641d4b2159a64203054754a10282a6f2320d36b7))))))
(br 114
(br 85
(br 131
(br 147
(k 7 5 11 0x9909f91a26524a4c4c897e9740cc7344ac41232d8087d08133b15fa951123e87d80c143192d414a189850c4d3e2249512a6339b2c488a5829252424a89582b2c1852a649212cadeaa2dcff5089c9fb2f2c50586a0c829413f5061826931882a0d139589ad4c409539aa96c10fa990fa548991fa813999d3e6b)
(br 153
(k 8 5 12 0x954b444b8462c4c2267b448890fa44b06722843e962998a89508962c4ce6f50fe455ea535595065645439a048b93b192930589ba4868a3273133e840a8c8925428e224ac544492a2562e737ab2c2d6ba29474a260a0899627b1422fba5029d02eac5d295318952dc1753a4ab2c08e8150e264a84e91d629913208ba493495a1844b26262648aac6e2e9399dc4b41b54311448a6d2d374950d9c87725aaa9643265a7d1630d39840a8c488889b542c98a82759313086ce4774eac45283ec452ab77f8a1a1ab10a2274ee163398684eb24fa737e91141482a942249dc554b0d3f4508d5416a2254e62850d21a5762719414c22de2a7d222446b243511a092b143130619ca233b64a75d283)
(br 165
(k 8 5 12 0x44427c993586293e319ad47011ea74925bea74aaa2e0c64a8baf55c6234d0a126426516891ad462652a1628b7f88b20c22626418d6a374c7435937898649134cbd4da274528d689cd43e86b9cc749b89d92892d062e1d28345bd5463a4a316f7493f130fa495926b232232899ff35bca0d23150a1505fe2aa55672ff2e94944c4ab14b28c59ca82e98e8e94ec844c87d4dd3e3044fc4c1cd3ea39d8518a32544a9ad4b3927248b242e8c10be8ba8c7a304a339a249c8a339a65eb2d)
(k 7 5 11 0x1023a4fd4a9dc828cba087d256720d67d749c23a41927d205d3397ad4ca1a5a1ff2113b117437eac452840a744e985924ac4ac7562e99c8e927c6a88ca0ae960a2e2a830116b1a0bf55226462bf42846b7fc844cac6732310618a4e964324f6892f865a048915840a0c64895107378e8f5d24dc24593750951f6562327d0fb49254d64dc2330d9bcec4de0b1d41ba62aa3))))
(br 101
(br 147
(k 7 5 10 0x12112a25a64d244895f9e8c99c8c9a49d4fb131362053b0d0b7949324a5410925b8e76314f4fc8cd611c324fa4466a8bd549c89d41c365e4b4325030d25288a465456a123299692b245927d89bd426c86cb6262269124627e5a4b44893213363aacf6825f2224f6834f3589b1122a4b53ed3e0b01)
(br 155
(k 8 5 12 0x4ac742254a2a5153ec240c94fd0e3b0f11d4a845ce6952187d22613331d25265a0de950fa449252dd0264ba6724347d254a310650cee264fae98a84762f4307d618e9a1c561e1ec3a64a7721a751d23a4b228c95369133a88690d959b489a1a7527ce41326d3f8e93d8a50b29d254ee4450f3e864c4ceb1516f8b8991336f0fa9522a9e90f2c89d84ba4ee7399bd40de83488b53a5121131d1c3255542263ae94a828e2e3ba241dd1226b1740a748e905446de95398449250c6749dd029d11338502959c90d10d6c8889927599c4c4aba552fd)
(k 8 5 12 0x3d49f1eb231eb2b12b3f0a514b0997874c95232421931d74cfdfa3a430d239c84cc569f2f7a9dc8a83d4e69911541a54ee434264a590c067e12301023cad06f597adc9987492a25aa0a0d22a52522547da096e990a1a668348b262a1ab43286a914689cfe02092a742b3bdbc275021123a51340a75933909543e4a899136a889a4592a97e8112a98488326a1a67a7d8aba4a1c3c4549b1528944dd25bc44edee93bcce0b17)))
(br 137
(k 8 5 14 0x9d245332023f666d52661fb3f15b04399156a88360a6d2f1121a49127cfa18c73998444d29f13f3311514d809fb6fa89433f41a8c398f6193331923f505399ed36572329993f4cee22034b6a8d906cbf467330ad32978ae96c368d55ad2c7a8811527d435fa284576a2b7a75d3333d9dc97850d645beb3338e8891f66a26a4192a26e895293758ce48ca6420d4ac10489394c9f66a2973b52b560224b2d12d6096119329425d34b7a92127e0ef3f39ce4998ee4f553050e92a6a6132810ee51dbe67377ec5c1b2732f8fd143050637ea7c5a84f97e5a354fd829ac20a4cd8b3560a0e5f27)
(br 77
(k 7 5 11 0x4143e9eb27043dd25d418398733f8ee405aab124660c166e3d427a7226efd0409ddd2f52ea0e2f431fa7f90d3d4d513afd41881414455ea3a474a728aac5067721e2fa672b8b87accc274d54187ac4454bf666771fb059b9ec185063a5ea8281cdea6d3a4749f5321fa552030505d3eba52222e8105f40c8c3d652415d20be414bb1548915349010eb0520a5d30a0d2ab7)
(k 8 5 14 0x13924a82ccca5a6639101a58fd99b548e834a847d74b043d58274cbc22a694f8fd202164529a5d3099fa8c0952758a0aaf58a8ec2058a4f1025287aa058a2ba188ad5d0f4149cbf65e3f47493a50925aa3d5051d2610daa11fa3d4446670d5889f3f430abab7ccdd29d3d9dc166723e837a8d0521a3e87f34ba54a5352711574de5221023485f3fcfae90fa30c154220475222510c301088c9c3e9860212d45503437aca4ac9fa1fa62c9e02694647f8fd4ee3a88ba52ab71058a840a0b155181a41b4baf599a8d272383ec251d18287bd49992d23b058aa731749cce146b18474cdfea10e937a5450642584809a52a82c9c2e8a18e89126e48e9e8143c4a8e91da2c6493d11cdf637ac5482933748369d2ff509014a9856f2b)))))
(br 65
(br 131
(br 81
(k 8 5 12 0x3d4465d2732267ace43a66644c50d6ac99cbf4244ad8c8a1899eb1512a6490542888bd427e267acb69615a8eaaee98a91d23b191d2ad2263263a7ac544f9664667645deb2d19221dd23244ad65c250cc97accce64b4c913996a23430894b4daa107da59ea27e2645d4f44c44e87199cc0458a86fd2669c93995836992f54ee2a55c2866b138cba50337039d0e423241b682f596836b262a14a58ad44091550840ac512c99c8c9232e9384529622c497a0542504a164bd6662049cad48aa72c910a908b1162c99c8589bcc9328c91199c9198aced02e9abc3488a4a475259c8b11b28aa728150889026b1797965033910d9cb25fa102b10da1c4df19115959158e91940b25d29d)
(k 8 5 13 0x1191429513a3261a80cbc6a90d64a0321081255fb050895a92f648917481748756a7c3890e1a48eb2456c6456c45d2a53990510a5aa7c938c93a5eaa10899793b414535593fcdc9399222b3b8cd5c5090542ccdd2a586874913222e95692191ccc1a642b503a9cd4a5087eccd22c97f811d45ba632a508a9a66648452ccc82a15d2a16a92f1966c9d45a493d747f88a4249c2ebd65eb513b2b3336a84910d999b33b52c653ab3))
(br 155
(br 116
(k 8 5 12 0x14322aa509d4fa042750222b2f25e770953b9cc88a054acb06d40a841dca33fb241a4f650d4a24ead5092712250d4b5d64986ff15d928cb12a589ce3a28c40ac4978ff42840b2e4e910fe4bd029d64bf4a58d955ea214a85998b30fad90fa2cd4ea329a52542284a25250b332324ccf64cd864643e8e6872564d4a22566f42a85473f898d50a321d4a73095949925256152c5429436a55874b14b4a99210e7352a7c5087335546244a11427b30cee2933f14a565aaa1439151cd435bdbe3a24487146b112258b5428d0a1a55a28d190a3239a54a730e68c88c9cca165a061255c205422052a1f41f492a143b2c4aade4f05)
(br 126
(k 7 5 12 0xa325aad146b126a2ceb20eab110e958ed7458869568b1aea142dc3eb2d2a2dd632702e9fe264e65e2cc9d06937a559610289179a88868694d51281b7858a248e93e69ae9cc212815b8b199ce546b52921a4fa27c914bd67050753994624aa3414fe32cb70756293e28247519cc518ea3fe268534a5ec9)
(br 127
(k 6 5 7 0x2267b0ee1a461d0d2a1426943ab44a8b1848491dc89acd424e56ad502ea058a22c3661b3b3a95921ad9369112b34112599ca52ab7)
(k 8 5 13 0x102c10a1364ea4aadc50d82c321a5b891204a1a761e12f52c3555438d94bc94a224bcb7a19f52acb10dac90d5b8449cd4370839a928914309588732dc32cbd920b2449cc38ac5b24a4d9111948b7adce43262a2dc5bc5e9652e732f21a0bb2d505b22827394943494868fa870b24fc86b79c8449b54211d936f21a43c8e9f40a8c708ad4b6860e6b7588c1354b70c12b58b138c81be1ac12de0a10f5707d43c3c86889a1f4ba1c1443873a1a1ac107d4f42555b5d879439cb55863643494a21ce6ad056a1d4ad55986938421d0534844bd50d4156265044a1dc2215055888710e4f273415284fcb44f96e6527f41349cc9c90f828b343448d6e439f6bad516e4253f1439f9ceba4f50510e24b2daa92d3d44fc4e86b5a586d15a44e5b4308e5762644e5a3172f219f50d22644e87199ca054701))))
(br 127
(k 7 5 12 0x2cc2c50d3bb5436adc55d6607498562599dc1dc8b92a9c9ea3a565014a873475d2b7a18a72dc5ba143a6825bc9e570f14e95a261ed0eb50fd086e93b827f5b74d0c7b53886ccc489293eba42d861214d32b5b8295d277127ada9d66c9)
(br 126
(k 7 5 11 0x21e9b12d496df17157919133262f392261d32565c9c2c8408ea5992927918e92a75b87862c5c65c9c28d0297c4c8ea5e4e4379024963b418b91312540b2e4ee964a741a48949cde112a75892f1332272db79cc26d1220426e76899689d1fe2e44e5f390cb4f8b72253609cd6d02cb4ec9d930d1224d61e2450520b1789834a8e1ad5)
(br 128
(k 8 5 11 0x6909f308a793ab42dcd21eb2d58a8c7089156893c14facb1962b4c114152b2e4e32d1943e2e16a9fd0c8293f43a8d4e0d29b5b9cc878b12b458d2a82add3627c1a64e9116f2f27e1f56a8727a27e9f056590f12b5b91c9da12506734f21255496d0d6aa751a044b54627cea2262d58832e5e810cb28d434467e731972752844d0b2d4fc97894b2eae9fc9e0b0d0ada59199d85696ab38483b94e8b03ea94ad5987daac667204f6af394ac65058b9132b6b324452859a1d5a2567b19137059f8a721c9ea142b484a95674b084a05464a884cac848955b90f293ed761ed5)
(br 122
(k 8 5 13 0x174ea4aadc1f592e9050cb62a2de464ac95a9e1e44d2b53e2ea325a45ce964b2c658b732e4e4fd391972716e65cb5022c4529ccfe49c65cb65e22e2c43790e4f14e50e2e730a7d554e81a59432dcaacbe72a312f968b70fb2f9c92d4f64ecb5aca42048751840850a062215744d0287296a7979258ba8c4252549e46cb5a88111d52892d7622b31153ba2e5249514152902e993b2c32e2f432864250212795ac459a95d35387a744089ccad6e6089fa4f11366462249cca44eb2c608409bce650e2e16f2944e4e4a49ca525997a94978a745ce6b15a92d2732712b4b46592b7489b9ca067e2cb3d2d64f5b092124ee5b83bba62e07d4f4bee9939fc112a57499629d1514b3951cbd930d)
(k 6 5 10 0x129a8cfc3566650e1e4cc245aaa730c5746aa850e3556f2b9fc7445e560a321c51ade7f2b6ac243567e15999c75358bc4c1434d65a2625f13949510a19ea265f29e1b27)))))))
(br 100
(br 81
(k 8 5 12 0x1221cd12454890ca9136c74245398e8992669c9399ba261a4e444902a74ec1c1feb2a1896a144d9fc3da2424b433fd7ce632ca709ba18858fcb429c226971739826673871121ceb74b8e885139448f52f14e8b9ce5a6b948659367f07b538a79ba2c53a6e3285f39833c7e72898693f10f4a537430734d93765c5c23f2545c1fc8e55657374dcb46588685d96a2d4eb510d38907898992259626f151172922a9cc344486b56435ca4bb2d539b502f52724e60e225176593614e4f672b52643988b1ccda4e490c8e0e8ba261a29e9b29c1cc6f4d88f94337ce54e814e82c44d9a512731122f61a58a8914191a14e626462a92890de9132d7421e734495d27f3953845cfe9d4da066efd)
(br 101
(k 7 5 9 0x89a444f951136698f89b136205226989cdc4dc3489a741ce2e9187f247399483fa661a136a1a04528f62616644cb396ca41f4b7115a087d9c9d5330d97bd40c65e0da733f894a144dce6895283fcdc94a052249c8e93d40cdc0fb3d93c34399272664de1e7344a960a4d48909398e7a810fe3d83ec9c939fc4e4449764e5b40a75fae9)
(br 89
(k 8 5 11 0x4892d97a6497a0e22648eae4cd1549cdb2f4cc3414e7b264a0a47079093741e26ff14e48c839fe4229e262260f72f45aa437936242554fa2448e2649c7a11d1f97a661a22265385130fe548e7059bbf4489273f89f9ae7a22c9149e0a4e4a4ca44cc94908a5ae837a2672a712137c1c1faa09be0f277f87b0f58a88b93a640e66f4486f45a961a454731130d23a9990d93bfc47444a15321fc1fd3e6548bf4398898690d12222c22e734352c75fe244246fa41e4e857ed744883b9a4912241cd1271528fd27a7342c166ee9)
(k 8 5 13 0x11720b37132435fa4166f2304c9be2e3f66f131ea48453c4c89bd53220b3726f231622c4919630d549213d50a26e4ce831739d0c9b98a3164e29d37a1c4dfa1f421a6931cac2762e4164f1314ba7837a754f43748fc275fa9991107f8291322620aa934ccceefd9b81053ae926e2773f39bf519539ec21f25075589a5fe1d43abf5059b87707722d62ff23a82c7c1a50282cdc242ff429053e8ce46434f50d25069efd1fa4ddea17e1a752321c5d290a64e6b7))))
(br 90
(br 89
(k 7 5 13 0x10e7b2b452888a9512a313b9c8ad12338a8dc24253b9f8a5122ad93851b844493751a94e72909f8888952c34147297083990735a2449d2343eb62bf294365ecb52bd48990770891b86a62261a3841468756a0b09116590849fe4e9107b444913aa266efd22643891c860e48513242e124307113aec44f6244839094e5428756bfc399137f852942491a50e10ea124280a9516d5)
(br 101
(k 8 5 12 0x24f291aa86c4c46626731239c8d52269da0438902739fa8c10f3ea05462232d52a2424ead40923246899f5aa9121a9b88ecde924484dc9ba2502a30ea28d13408870a340d6c9e9d226959c90d0ea1a50e12d6aa449535c4c4dcfe2a71f4950e63938692128110ead88f9114254e43cdd468910e3a9132243fa1f0940a749b8de13b1140a54e6fd14d949651bc89a245553b0913f35917504e60fa1f50ea30fa95276724f489d44b793ca5024bc9c90f3992f38a8c4ce5e364de48d2f84a1c3b90291146534e6247293586b38a254af5)
(k 8 5 10 0x48d0d9cbd44a5ea4f06aa13019c849652f5a5c5c08140673294aadc37939354f5a5c4c247397e84e4e2f586c1c2c5162843860271438369372035d3287ecfc9bcd486c44e6b14488bc3c4fe12f50564fd2d379190df3f1eb339b91124b291119fc64e75d12525b4394884c4e6e44488c24445558f97922cd7297ad2c4a8d5a5896b85099b89fd0c9f9bc4aa7f377e844c3496b84257558f86f868d7297ace502a7)))
(br 80
(br 127
(k 7 5 10 0x2dd2116eb126e1dcf6630631de9615c2662a8599c4c49c49e1a3564a8eccdd20f7330d51a6661fc4a870f61a66621e4ee956848c1c99cf5132ae44e0f21918d5257210ad9292b24aad3da1c49e2249d2b90889929278eba61eb3)
(k 8 5 12 0x99274810b14462611c9d4e63a21a8153cdca5a3a4e8d52754e1ec88ccc35516356973b13a1fdaa21c7f888695651186c9c4e86955d2732c766eb3042ac6262dc3d95737c743e9a596224489a566146429b49986ca6a6393b2c4cc1fe7a852261f47f31c9d9737409494642cea20facb2b234ace7b270cb030c9d964b10f659eeb226c4da8d6f1d6a854acd1313652a27330b3ac8538aca1596b39ec9e1b0516e868992dd62275d249c3f91160cde260daa541c24e9997a27231d29d599150fad923ab122a2dc9cb666e44c854564610a8970874844d34ca8558c3442912215629d212445174e86d254368359b64a9b5ba0546f5))
(k 8 5 13 0x52c32c60cdc48895244d2d587d64166d59f848aa4cb96b849b844ace0e3567f1306b619571160e6b74d967296a8ad3560f271276c91f848734244b692a92931314996c1daa28ca1c4c7089b08b9e9a6122a42a4b78ea56931f11641cfe1fd5ab39bbf4959164a4538a751851a5597378e9377e93535424429d22d5618cb51cde124a4898770eea761854a2d673726a07789b0c45912b39bc269614639cdc15351c7e521cc89196a307f22552b39bc761e2149544c2128558a9c3b891224489842961a425aa4de3212236a94b2d66535153b0c6aa3a47c54c74e61b6269b11210e8556851a1c8952ace7e4ad132ae55d4ec314e112a921aa583ace4ee9))))))
(br 116
(br 126
(br 100
(br 66
(k 8 5 12 0x24b2724e24293a74c6832364e9bc49cde4f5071be37050ff1235b5989f2369122a9d65c3c8996613b49658918389d0b393a8cde1220ee918bab6b314649d1b4887d266774eb2e1f9322a32c599be4f79077275fe3fd2541835c944ca42ff24a675988322646cceb304ea7cc62744e9fd4605592a7506cb93d7c93a261a46541848d643da5f135989f1514d4ca916588314624a9f3f8ae3bb2c11e5e08e913facebf37)
(br 78
(k 8 5 12 0x99aac8da3b370f6cb1121bd0620d972720e9b87b4fc2f9e5564ec41d12ab9086f11328cde9b9389fa4f5b4bc9391d2b6b6a323a0ba41cf6554491f22e9bc4d02ab9cb14276cb8b8419b84dc9bc5c9e5511f11765aacaa890abb2e2e628f945caa5f441266c5157a99532e956b228c7720cad93d22819c94f43c5390f4d84fcdc8141a8c39906083a4a06b627cfecb93c9453933103135587f6588ba449387f0fe6f8bd3c8b88170a3b43153a1c3d3645d2741c979c28390449e275f07f518b120cdd0715)
(k 8 5 14 0x2865654108e45d57392aa6c41c49f035b23e8b93983aac4e5564948ea73793981e6c31d3286936cdd461179caac8fa2e23e5f20e4e20c41adeae554da2443e4e415398a8b3167277f89f28c93c7c87a6e361ec3491532a8e6e91139272554d94126f355949ad45321335b13e264daf526d12bd24e3c84be6f152053210232a0d4613962a045064e3feda2b6738e9e536ad26a62817cf29939826b37278a4cd64e916591f0ff8e889b162e3161f391135b844ceef58b9cc47c89d05ea20d1362c9d367d)))
(br 85
(k 8 5 12 0x674561eb10f216f378aa64033cc4e649409130ee8b5489b1072d9469f13f45e2623aa39ba0d12c50816588324a50c62c4e72818b91d06740b160e0ba40b2c1ce3e45473a19dc2059717878652268a8e6811c2910f23e64a2aa818a84085d92ac482839ba7423aff12550dfe6765837aa42c4818986f07d9aa0687398b883033a0673135b89aa7c16335abc74589c2a91863fc81339210a1cd5631dabce60e32d07226838e1aba7c419158391f44d6e9127e24469ac9335b8a1854d663f25abc760a1531b0de1bd531722e2defe4cc0e7398e91b1cc37d264a49437c762f433bb2c1c239d65520a3599c96f1f878a950c518ee1dce6cb1969113922b353187739a7c8b9138a82a974b78e88a9157088b5563a5d22a47afa0e6e95)
(br 130
(k 8 5 12 0x41c51ae72714627ce65b23f0f12787884acc4d62a26b1593a6d5a6f20e4962e4d445cc62a05ec9547131170793a0c48865a7d099a92724e7332c4f922b32835f17a26d5a5b1c30f40853a8c45aa491058c963a2c44d95765d061e952822ce6a2cd0f9eab4df1b16e10fa1a054e102950814aa7d9617a146bd56cd428d7a2129f26293a455a8159851a543f98a544a34a8a922445d4e112b354a142047328d96951ec3c2054e910918987f59ab4de0ad6086f34a8c348ba9f06921d969524e244cb3b82b582a318a912550e4748e916a35b9944c62a24ebd32d2f14695aa85e982a31224187a050737)
(k 8 5 11 0x274ff23e70a048d96e730734a9394c44e92a7370b2c32ce64e96e26c4e5175ea9c4a88bce53acb40a8c22a93819eb6c598be449d379c91b98af50218a54a9d2713a5689d4cc75feb30bd5983cc7428e8715085adc9c939151628ec9687534e84388b3bd5d3314e4a89bc08568774a946731d14e2cd97277f8bd0855e9042153e1627f4e9152b31d4ab2c4a829d0ab1378895b83e92ab72f4ca2c46f4e93924e496735b0f26913a3ea2e5b40a8e6e83))))
(br 108
(br 130
(k 8 5 15 0x1069b30c21d062529390f1ea0d02106a112741a6cdeb10fa26f074589f19cee4a46d21e476325d598810fa0fb298ea1d961663b86d438cb46d122cca0a24cf1d0cb26e4dce71d59c3c3b9469137844cac1ad2232c35a45131d5592712593b2c659f4476869985bcae7e87851d4d3344e4f29115959154cd0f2573f8eaac30c43b2c32e574d368911748925265a83190ee6911219484a247a244c61971534889112472864556f6f2eaac248c36088b16cd243d09449ce3a474239a422d467f3ecdd06a513e14b1d14b0f117958b727c27ce640a8e6f0905bcdd1241d3e4340d2a59b9cc8151886c4d372741af412541c9d021072b1231555839a0c3d61ecb07120d8729534da21e1853ecb13f1b196811e445502879bc61a6e13793b2d02833e93509ba941f66e731368193a0d7a95)
(k 8 5 12 0x2670d12a555210ca4e5675352c544d57a4ac4e92b0a33752c7612ff15a575022c61a8e8a5435fe18624e6552c740ff1d52837a94a35685ba95031508308393b2d4a2b61aff016cba774f840a54c1418b10fa1bd028351bd66ea1023a7e4e4ee835284deb2a50ff5892709f13ea541cdd967d0835b9969b865122ff2cd4b1d24e1748108e8f54b3909ba963b271e5960ce19e82a52b71d59a75eb0f11211344adcd61973712b1e88b4acbab74191f4dc44caacdc7aa116e1099ba25968fd5cee4de1a22a8322b2b22e18e6e20c2ea72a18a81dce71f1221cd12cb87c742c43ba862a950ff8ea120ce3b9ce1e45c1028323a7399cdc9b831a96730f65a75eaab))
(br 132
(br 130
(br 155
(k 8 5 13 0x51a7c2943fa1546ad0c54f856a445c55b2f619dc5686f15a31a36d548837a6b1351a9c2254a14a8928e1e1f442a953ecb0a35e91528c43cfe9f0ad51af50209136a1434842c6d4a0db1522e0c73daca5e8540ab54229452a8c294e6428a9196a51ec3c0ca7f1a50aad37acc3085b9fd6216e1ccdaa30da0c3ab9753e8910f43a458a2048b0fa0da6f70a45aa4d455cfe9f102a35e848cbc52c8aa4f51489435710250870a0522b30fa27e965462a13e7d93a8d5a08e7305d399c46513e5e95a8115622b17aa91510e40ab45bc76de9115a658e10facb438a325ee10aacf64ecb40851c748eb048b399b54a2f49119628d4e0d2a3239cc1fd465eb550a83)
(k 8 5 11 0x1833d07a7d2564ae7a2cc93a26835192727b2b65a9449d064f61ebd0a1898e144d06539271ccaba0cbd4d8851314ce93170a18ac9d66ad0d62f452437a9e7aad4d92713d5694b4b15a6f5991d27b0f6593f0429bd4e1bca50c151d661f3d8fc6c8e83ea444d8c31474f48ab66219628d37491373f9584095aa308116e3f2667356a6c5b8b716f138aa44f22669b1319fa5f13115aba5e28c8714626c8eb79fcad06d508fc3c65899c55072b15220d12c59e8a91068909997513592dc22d5248b544489152d3f8f8cb0b79fa0e56a58e8c52671d43c99cac2a7498f90f2671d658294bf15196285066795d5c32e6647e1e1028aa8c9faae284c28395adcfaab))
(k 8 5 13 0x9d08965b0c2669d41b144d43ea963aa118a0911666d52c7542051aea733726a15babc754a0b79bd5d8a14e73187396acfc2aec39bd2d07192aa29c5bcaeca2ac22e6e257394eb5442936bd928c524e1ed4eb3093a7ea559b2c65848942ad0fccb041a75aa7b59cde3b0f13e3552232c8327c913e892aaa8312541ac44f88195c444887722f5541b553a1869f12218c88c54fa1f502146470bb554ea0d421426d06d598aa942819b9573d2564bd96495569d0a11f5465589fa945666f330a1ad94ab34ec449881e9035954e7a4dc5749ec7ea60e6ab106cb9bd653ab124a276569b9373caf45e85bcaeba57453a6ea9d2e4a27672125257551ea75563cb561ef5))
(br 135
(k 7 5 12 0x1271062064f15062a6ccb31865a94bd92bfc528bd32dfe2f45ea8c5ea2a2f51509f9ca2a5b9ba0d021968e9f441826e839ea828e8f67232e2aa555bd45593765855a4e236a7a1a6c2054a8eb2cc62dc5ba6c98a9c4dd5a4dcab8ec548f95194865d666f27518cb13e5ecdc4c66e32d379393d13f318aa0423b1552aad0705)
(k 8 5 14 0x2b426f0761a9448845c1c83a7d8aab137658a117b71939072c73d48826cfe48a8c214429bd4ec3569290cb3798b5906b29d1641cdea58ec147c98a13b4e51d83a0c9152821441aadea28c8356be41065b61818d06ab83a954212a2b523394a4ab89f51942434a121aab9ca946289b1029589ba06268356be632102952c22ae246c32b55a940ab98cad4b3d1222aecb2dd2a0a39b9a422c55a0cd33d0d21066955cc4a985199753b093305b9cd0654e0e95d5c9bb2ebb2952c743f887418871fce64ad3525614f3f4aeaea5948850dea78d8954d418d222a28334a9495a2681518a72564ad137ca048ba4e4aeaf354dab60b15)))))
(br 112
(br 126
(br 100
(k 8 5 11 0x1ac3fcdd0920e8f8671ad6610938cdc9d8aa8351a042064e20490bfd4e8b25e27a0e45441cf48f88390bfc38a2b1b23e3a89fc7cf73759a4441d024bd321cca90e6754d8a9237071529b8288324e83a6e36a0546ad23a456a69088ac84418a78aa8e864849d883106a31463da6e8315121242548e6794d9d61a2ad21137238fa7447d7247e421731f8290520e2e20c1d441d46861ed1b8fc166e2e48dd0d0747c50e362a66320e6e0ee23d0c2a2699bc7d370565841d3c4ec9c4f8d29792d2127f4bcb22a65748c92b2c83a1cdc2253aa1937bcc1d4685)
(br 90
(k 8 5 11 0x9791c40833a544fa06722549135c7c399233582c666471ad0707081524e234909a98694392304137a044c50222e466b838166b28515a21f05429a4950e29d27e1ecb227f0f4b662525174fe86810b242b554ea31fe4147f92f425ab234086a8d5439e44247cc9d0649d0145a05464249b9e41e66f1112d9387125b5341851901849fc3ca2b2f9ba053e1e5070f21d4909be0e7f1060f993a0d4626f1f213274565e814e84164f2520b2320eafa0c48e0e8fa7441cb223f5991bfc4f90147ebe91a2b1b07f82909439594051b97cdd22b3)
(br 85
(k 8 5 11 0x1069b116a913651a46991969121a4090d47c287419cc1cee038a8e6ecb12765a053e1130726e83d0c4d8c393c7d2241c4860f430a32389eb2e4e205151f32783cc47c8f98a93716244d564f0d41a74054c6e1e7710592c9d96404acaa68089909f92b2caea0c8f431321cc7965a4b319b8a0d4c33a7c8083358d0c208894e8a0ce51ba18832b36122a20ce6b113e106b1a9c9eaa47123405520a9a99539dd564e6b83835996731961e60ac31123b923808cb488770ee7333aa430eb24fe6e5653791ce63e95)
(k 8 5 12 0x4dc399629b0355464fa156228d5d3f89fcc4989ad2acb1220916ab2d37aa89bcb412b3facce6870112712330e7f394a83193e8526c4eb0d631f0d62e64a0b9a4c9c2e6021dc4aae64b5529227eb331658b117235602a714e10ab92cc5e8645d2f25e4aac44948e09fae91d62cb04ea04874fa8e6e8312226c30e7f311029f4284fb2c32e4e91b0d2a244102cb9ba143a8a340861c7646958384d89b3aac445aa447d4e9114e51922850a94d89baa4ab9575c854d766f0f659314dc5cc8c6aa460e2446ac9c43d964fc87c6d86a98fa54549662cd4383891196958f93d1529b5c8a910e4a88ba8d0a54b2c26cfeb39bab4de49c950d224eb3568f94acdc49d2a2c50ab90f924e42ab4938cb39a566e23a45a55aa27cb35cc1d0705))))
(k 8 5 13 0x770f337106d52724e9275588a840aab5396ce44b5559cb55f2204555032b256870de13b394f93925f5943be66e2573925e64895a15019ccdc25b599b8aaa532b12f9692d2b657379c83790b3713a04e986b26f2165b2b6abe54ea313f157375084e8ab35cb56a4f58a22a82cf65e6588349d2d24f0556905056a8cab9c84093ab559cb5aa32c4be5a49c732b32d82ab441459ad69a2ac2d6b35596b563e3145d29648b5459a042258a18aa32455a6f06d5190512228d0a6f0d69392942a055aa11aaab03490227ceaad598a7059cb64f2b0ad53858cb5073751ad64a2971110a2156a46459862c6453b25372116a50850cdcf6122a165a1d5b25021ca9a46333d2a633a759715090887568c52cd3b1941856a57215ab55ff09))
(br 130
(br 147
(k 7 5 11 0x8340819cd641a854a4ad1f4db04294d62c72b419374bd36b7080a051225a81284a688137c350622492a056608135aac2055535a0c47652b35292512b5092b13f372d63f2d4a82832b41cdca6a1a9485296e6f0721b2f3ea8c408e2448949c45892b40ad4fa25e8726e895294f282949f52acb)
(k 8 5 13 0x10d1434360e534be1942e892d0d2a2c4fa8141a8c294953190d4190d50d4629b2fb1b2c65c244358244c58a0d461469f07d4aa0d97330c18fa1a21aa31498ed0e6e16e1f432a0d47379f92b2aa3ecde1228d0d011d06cb9baae6632c1371f609975741c6087d12a3ea0d4650d5565820e5ac116241a8c5292acb32cdd0d30d744de0226f014764a26c4fe86831071714235a1d8244c48a8c9b07f3e9431ac4d9f47a835b9432e53383d2c4489b3e844aac4a68737528b741c2963b378088fa6e8126f071065291f4ab053e1f460a7e124342963b550898ec5caac1e662249b1364ab2e1e73))
(br 90
(br 101
(k 7 5 12 0x1f48eac43e81c9067d9ca028107d40a249b9622dd399fa4e204419f5829788e91d55c4d2f44a949598d9c8338e65047324b3996881aca8c4e5571321f2f5293723a7111d24a4b2d092cce3a4de1e7324b2758a744e68645498ce4206730f7c87f123988fa832623893792c3d6295)
(k 8 5 15 0x892268308ec4d12b710d5ba2e13b2593917093a75432512d246a09be4f3989923155a59f403fcad4b2da08ad96493ac63a494950a0a96625563b27a9a7450e5a1f5439ca27290819492d58c360e4344e53a304fa5661a494acd34566735f13a534fb2b94a041cc81a68710ff2b8391d92ac42dcc12d87d3781cb052532a947c90e1025ba865650ca526220439c54faf99c8989649288b5bac63a5d9b92310744e2a7d04741cb44a89cc4c4ac7e5a2263aab1394ae464bc2563e733e9272948b8e82dc1c8989f4ac7e5b290834096244c96a26b191c34d6a32963792f52d0213a5d1394968207f9295d12116319f46194a945667252496cae4a2b683a9893a572515b41d4d0d7c895c4c4e88e8394a0546b3))
(br 80
(k 7 5 12 0x77979360aa36a543ea260cf3911cef2f12a4365a44c4fa6f2f8ac1d8624611c9f94cbd66991fe20d2f8682668bd0d0713558994db0495848d325f329270ba1567283408a5c1d3724a4a65624b274e5068111d2568ec9e0e4dc4d54140c9d1d92ac53a2ac992052aa31412572d22a1dc8ba0e971d898831071304897cca0ba8340a8cfab7)
(k 8 5 12 0x2cc2e430d02988fb376087ecdc9bd75969505bcddfa2e439a6c3f682939274deba9526e93a7596b126e26f2f04c9f536b17e84aa0c97a4e9b608990264fec39b93b2f099398997f93749d3ab1659e44192d43d2f12da1a8c47cee47e2e28e6e2268393bf5624bc4d559968476b28399cdc55c9accd2d8e877879cc1033751ce425a4748e5f2765892a02b732c274496572d8b8379649591e6e8322e658b7112cb3bcbc12b5065b279c82dcef2d9789d1532734b49d6e898f89bc744766f3309aa0c8e9b66f2da1c4d4a1b419e3e536872d0da1398fa7e5b2f12d35a8c45cd622ec38f91f4c93724f1f26e49e3f0f58bf4ae92729b2f1fb35113a0ce43b88e246272d0399de1e8bd0cd643c8ac5d2798b2d2aab))))))))
(br 127
(br 101
(br 120
(br 74
(br 142
(br 145
(k 7 5 11 0x1394545167a5148fc55528c9a4ae832a1caa26c93936b924e23f353ace5194893f5449f8cf392731f7ea42ed0a258cd255e325449bcc4a12326b1371f54875464374eea91162a2653b919419a56ed50d51d5161bc7708a9ab0f3aa2c8699)
(k 8 5 12 0x4c43b8e213b253adcc06fbfd5e622742add363929ccb194b28f274880f953c6d22a29bcea21d6349c8cb549a90ee941cac3b4ce2aee9236b3ae30f3b8b50e9879dc3561e9b9fd6e08b9bc9c5a922378fd2e4492466f631da8f8228baed272d548d2d0e2568793147e6e2447135aa41964a2e89d30ae48f94b2ad722ae7247cb9464abb89245c85c916c6232dd38845994a19b9a4ea2244c4ed3b9743b9a41c5aa2e8691bcce870ab0de7f0de3751222a653bc3c9699232928a9264de3f44c9fdda1361a4c70f0474c9fdba75398a59fc98c3cfd1444955308a7f10efd93bb47e8920ba911ba4386b464ba615bb545c9122e51907a9ad6e8b249d4748b916ee916b2bb1831cf451cc72b4383a6ab459b9a50743))
(br 65
(k 8 5 11 0x1b25264a4e45c9b34b83bb41447f9a840bb64e50dfb0520e9090f21e0a20efd24b053a88796e8110f3e8abba5fa2da7d95c1492a0a2c72324698d2e0eed22d041367d15192a46fd82894c9d1510f1924e17632d92c6919439289fcdc9186b92d8ea6fd485da6922a928871377ed6632232dd95be47ea4a3f64248d218292b1fa770f27ea044e66292a42b78790f4c4e91d243cfc9f9319cd4c2761e3b43cbf66f431219ac8c908876ecae32d5)
(br 145
(k 7 5 10 0x4093d4cbd41d6570523e82bf422ad943d32dd0fd349531fa693189e8ce2970722d4c0797ecd4c6a5a43419cbb4909258d9212183f502514a2d2ceb199c89fcdc45c1e560dc811526e8697e9bc54879494c63f52513931d2ece770e23754e3d64e49d324c4775ba2e1ed5)
(k 8 5 13 0x3b50727a0f247285da3e483d8c9d40a4426d0720ed9a586acc5354f6e652c45296194ee9d198a93f4aaa7a9c9c4de7511b1216acf4de232f91f227a4ec6daa814888cb7446e7a46d196e9bceb2b0ea5961e3d65207da0c3c2563f50341878fd3ab660a3651903fae64a3663e9c93723339a99d43f53a0fe2a2a71b2a71f229274dc4dea755125b3d8cd291769192332b27a47dfa9112b98853cad390df31466b20fd549bc1d60a79a09190f255e333d9ac3dab430d94088dcd48cbb6861aaa91274646ca769626ad906f11cfa2acd2fd1ab79b1c6c9a8fd8288b0de9bd4dda2366f22dab430fa262d51fa52e63538c9071bad98dce4ea14174c943b9d33b20a49c326811f60ae9a08429197e92c4d63249cc6792329906b939194954e756ad0e1e73))))
(br 78
(k 8 5 12 0xf643ce6dd2621fc50e3e63ab86520c29d471073931b0e32ed0ee3f92721f2b9a818d230706348c7e2a4e420cc67f0c626a635089acdd0650cef0f8cb5448c997a8398f5244e23bcd5ba2cc3bc8d1b1220c6918fc542068e107471439fc3eb3196acf447c61c95da041b5566770a9465ab2b3d8649cc2a64a770853991d3b9740eef56a9922cd22794cc840e67f4c87f103196c8c91064fc8ca3f4ba19ec3d8988ff4b8ad05da1238f87a976967527e9aa3e47e964652191bb63a5c5191cc5a8ee1278c83fa86965931d0c14e562433b7e93f2ab5328f2b26e4ddfb438ca0daa870a0c9454d3992c753b1031b64892d0c0f75b2ae871d7a843cf6b30a7a583fd0d0e43d026310f8c891909e4aba4a2cd021ec8ca1cb39596c8790f8c84648ccde76773d92143a0daae9)
(br 106
(br 76
(k 7 5 9 0x1ac485d249c549dcd70f1223f9013c90edd0d626b1f27b2316691c8602ed07787891618714381de4721245da1374593c2a916e91222ce56878e9943785b548a3aaf538c88b9387312b9391f09f1950cf4f27524e30d221cd3d0772985739c3c35a44f214d0e0919ec75d27d)
(k 8 5 12 0x1ba3aa1c9c93d0d34311da1a0d0e912a20d674a167a4747ed9447643152c9311e44967a27b254c68e2129ec963a6b3a855e4a750793acad360bb250a731c7c195fa18c8fcf49b2ec842eba522a9123454871279599c416361a62b4d3e84d6931524a20e2a876e8a3c5441c644650610719a1a1c928419fe8f217691b0f643cac619199c89396b05959d44d4a735893c9586a3848e4e1fd6e63116c38da447c9217487b9583ccd5230c63db0d2215c215026b0ae5d1869145c3c5ba8e48e0a24b3512b9a99c48e7eb787845cec45dfc1170f9dcde32839e83a9ac749f43a522246861f6469b0a73da2c3a92b3393f26b235ba0c1fcb2455221656628f194184f64ee90ea1be7e20e971995a1e3aa1))
(br 118
(k 8 5 14 0xa2c74404e74b0aacd60e8f91f5153580883262912662a08351e9aa12663208f010a74c8a3d5d43190911fa11b2398d23538cc7c1065b50839d5c2de3b454c8c31926324e2af193b90d226b9e88ea4448e3aa14387e8d94da2418e8ea1829d447e8a20f1b9a87c932918a891a651b1fa50e4e3cc7e7a20c47c8331a471d0f92a848cab1d64a650e0c641a860a7d13650c419fd422dc4f4f264a034510e7f1231eea7214c854cd31b0c98a8fd22b435987ed06468711f8a831c7c8fd04c38dc852285)
(k 8 5 11 0x1d421c71448f92561767a1ecfb05020e86873a94322c3ea0cbb1d50ad426e93d0c35a0d224fd274c89913d488594cc7482cae1e01f682999ec3c9393d8d952fd42ba42d912489f2116b724e1dc7161a45323e421eb3238a991dea2ccf91bd2299428b70c38dcd49aa3f3d07f6188b55ce63e50a0f7350f70109e750ee0ca3d38845d0c758cb0e96993c87ea248c8ea4652b1074b7ca44246672b3430fe419f42a87f2b9d63a52ca5c74b77ca84097438e8f24883668701a58fa22a7f42a650edd)))))
(br 126
(br 145
(k 8 5 12 0x794a835a562739112b11130ce8748a72c90874e91343c89ce5024542562b0f0fb1d10f93cc562d9122938952b6422541e632236794dab60a4f46ca4483a433913a24e9120e3bce52ac311fb18226825066f3f89a431d5582367956a6c9286789913a99393ea448f90e90a7489a728d93f4853a47c8da3e89d0d228564bb458d2a26d5a12aad13a4e52a750894a8ad2b29ccd53a876e8851d48295a23e8dc14ea9b242484d2911029093d14d0e9d64855a7f392c64962aa92c62ae3643c79a892713b0d43d64aa90d15583a5557211125489d15224a9534a455624a24952752b48aa75933da082a4549be62950116753ca55bb3906b2733d6ea442144c61f394a8792053a836a87521498a74a2854a2e62554aed049888b86d14f21dd068a8834349d13a92c56a30f12a1e4492a43ca6c98a74956e89d0ee9555ce562e1)
(br 137
(k 8 5 12 0x1398eaac0b19e6a6734a837c6c9b5681cd2a4553b4113a0da894ac7458e6e12ad92c7374662a9155847455c96869d11f11ba08a1d04ce7548c540ef5f13f8acdd3a46d228564bb44e52a0ce3c93626f5d5443199c989e52b0f82826cee951da414fa1634707758aa61e2048cac458d8e72145495178cac53a671f23e66e25632915589ba449b8819290f055448a0aad0f40c96729d014d0f3bc94089a89dc19e834792d153a2b3434845964b0f2433748a1592e921e1359b9d4e62155a0f27526f0f27a850de0eb37398a3cde1f394a92516aad24a4f5aa28f252633727b0f3ace48b9aa854881434fe829164c95eadd)
(br 141
(k 7 5 12 0x98992730a1a264a25461a463208f9e47d1a4e695090c7ebe2427937936ad828ad0ad246333d1672164bb46481bd2a56c7c4f5ba64d4ce61bd252826eab42acb192c3c82b24649ba1932587848d055663a1848b741d522c959b842cd1d82847c9fd1ce6135a1d1c24b47a1c3cee24a41553438ba542c487c74e69d558494aacf4b348a14214c6224b124a8139a7592e9)
(br 157
(k 8 5 13 0x4643c9d55a9512a5688992d8c8c843a464a83042cf522b30714293a22e9d418730a23ba0c48884c35069d5594750c9bc5c1633c9d4e71f0afce4ea49d3141d9c568754893141cf457c45e6e98c3ce64c471254434f29d41ac5ba3748aa4f1f22a929ac8f95a57d1f42c8592e113990887087aa9a64e50c93907a0893d55438ca0d5609159c9459c64122758ccf447d3aafc8592ed0f658824f55349ccf9272b14a82c42ace53a4e53713f39c652a835582c52b1908b58c9e1e08690e58c9d062c5191941ec5d408872c88bce5632539a748ba1592e9)
(br 116
(k 8 5 14 0x8192bb4b11399fa2e3ca5412b39418698e82053f92c5c1da8ece62e958c82c6328e858ce53a832ae919baac93892aae3e2c68b96f22f4793a55070516224b0524e812721cd131d0ce0cf1702a64b7154496775583b9748b9ac3586728ce425c9d06b14a893b84aa92741ac53a24a7b14724b3d54c148b8239a41a48e490ba9d41ac50b0f0f549d222b68ba450a23e6310e514588634dc572541c9c87a3221e898e8593291d0f643a24058904ce4510fb29567281929cca288131a4e106b18ba153ac9)
(br 118
(k 6 5 8 0x27222515a0a5424f1d43b2493c144e53d6480c945d5e2b4982c7c9392741893a4421e4aad9e893ab60a49c9b9a426f273cab4939862463aab1373789b93a0d2b19)
(k 8 5 12 0x4aa4f1711d22e8358cdc40835a544e9e445a2e2562a93a0d630f083106874e893a24c34a89ec3c4ac5daa49c7b648d9113252ae8ac5cb2941649414f5072758b7426ab14a855d2a93c568227220e4e9d1398a9274e62e24e9cc5eb29528255d538f89ca553f24e838bcf49ba2e4342564f1741ac5ba26c4dd0aa90f24dd522aea924e339e4e6951254aa0c09554c7eae1d48393ab60a49c57cab117638f86910f4193cf455c54cf5278f8ab113495464b05648399ad5908e56a0c93826a6b3bd9e4aab09cb764ed524e2a662163a4aa4448ab54d064b0512a448893d86eaa539988449e421aa73ca2e4e224ab1bb399289d0b94ac948b12a2e53b1741ac61ee1)))))))
(br 108
(br 118
(br 147
(k 8 5 13 0x25426522244735689114a8915a799ea0a14a910fe52ab4aca722b22b4f224682634d81cea66191cfe754a84555a232ad3493916e8aab6822963a12a2dd5a6339d0c4f49c9567e2828ed448ea7245448c755b6731c8d0edd0c1489594867225586225218eaac475050af1926e15b37a98b3982912328aab68214ae926e1ba45a5a1e3b4331881019d23410fb1d31a1c414ea40a6e4620586a108ed2d5a22aa5a0b5514a3a8d2ada686ecf5219c88cd3437519a6a73530ad4a60e54e33419d89bc348ba7a86aac21b594f48e436cedd12a7491d3a66f192a654dd221c47a3c168683)
(k 8 5 13 0xa0c7e473513f58dbb4326a4dc156919badc4a941489414de8735318b70fe91a33439fc4c1e4a19a92341c1444e6224423b1398db56e2824753220d4a4aaac21d2229c439fd2a22e7b0b743c7532dd25247eaa1ed5a58ca70ff370633fa1e3aa1a191d4a4476873105b9ed5a282dd2fea18ec4e6a246a1d34187434ace4286694a9221365126f43418911227b50ab6334b13a5087f568a59564e632839d89d254a110513b3528a6cab84a94a839cc66472128e51d138a8ae1169161856c66461434ad5c7f28650e267709189add23063339221dd87195591526b190f956cc48a90745e720612acc7391318a9752226c83a2e5298c8388cd4d4e8b9cd5a952764fcad5b93f1de8f130ba8c8488c6771fd5a2944652aad39844a948ca56733d6e80ef1322d060b1b))
(br 116
(k 8 5 11 0x13aaac9cb26315516f5d9388bd2d2795c64489194854341841add199c8872568393a841cc77045e1e3d39add1245c45cb7a5cad06ab13220c439071912b84850a1e4e43d335532c342763a9594322622662a50aa87d276868398ac4266860e6895289d048aad6ea541c761ef5127418a0c4c5b9cc379274399c187170ab5318e4e464b743c3e9022dd132795a0d4a0a9d54a6cad0727162959410388f6524a6575d3ec3d2b05)
(br 122
(br 147
(k 7 5 11 0x12add137052428294da09055363a4356283087a54f220a752053607d8ea02b5272506022957307da4a735b8eb750e242a541490a7b4109d3a86352c74879362e8950fa9bb0ac507232469490f4568221c38a3a735888a9136725243e2ab11631da58b12aca0aa2dd063a0a2f0f14187839ad443d2a2254add12aab338991bb1d48d9e7a304890949c4fa9b060c3e8294a560b43)
(k 8 5 12 0x4753908358a544a8895ba9422c832256eb50a55ba6a95c146e8b51534a532dd0488854a37533235b89113238a5452ad41c438a6d62137234a42c48e45d571d4cb76871512a4c8a5132a5c7672272ab9dc586829c93fafadc1ba6b25673359190d0995b9f43ea565612b0509539a943129d9a9ec14b3d829311066ece427495389ce6ac3272275313986d1f4a58ad04544e207d256bb31308714c4e609b256af31133418aac4a881399ea256ea507f6ea64d630444a960a1361c53b7508b399569958c76870f))
(k 7 5 9 0x26ca5ad44191726ac326a4d52b399584c92a2b4a5a5499989cc5a8992243aa466a4d52b3989c3c16f31aa931a292b9a90726d354a83a8cf3527254d7398a3e735882868e284b55bd149c8895bcd6271b))))
(br 132
(br 116
(k 7 5 10 0x232708a142a0c558b113c3861e8541cac0873386906993a15073d95c148c95221c48a0e4e116c327a48a0e96105449233d8dc74558384f6b310e5667e2963222eb187a0c2845556252c65062ce1f3b86a7421c9ca57515294b24b3926ea5cad3a1029d12245d3a24452d5d9ba76768387841a6c45aa60ad5)
(k 8 5 14 0x8da449591ba9a6c4d85bc3d0a1ce773d0835ba1c28458c3c6ea7a918b8b11628514227563271ba0f285b0d2e564144d5211ba50d450f3709cd549cd14529424f55a876ea0b4b12b9e88ca446e957bfa844dc7e971b0a520a43ab5ba1259e84e94b0d90ced9273048a94a5ab29d0d6ad8c93d2430d24325649194f5ba4646e96482a842c492c861a21dba82c9e5683a98870a5489214ea5611548cf5431923643a4221d5ac91424884889d244ea7909122d0f2b091b9c6e7add26a1a67a8dc15661454e6aedd2b4aaa8a8ad2c64c844dc9bd3592515ba52d5b0524a4648510aa18682d95d2161f57273154eac44588b6e90d4ac58a6c910813ba74f21627710d58a6c90a44879669d41b5646e1))
(k 7 5 12 0x29444512b105153595a850620d62052eaa42ade56834a8532142e80f4fa775ba541dcc64e4f69189be461a421f2872876326c1f263a58ad1967e7f898694a49b9187c9218ea6491a3e83a420ea0ba7d9b9fc9b89a45560428693fa8652ad8292124241c28f3583c4d21a0aac458fe26c44b0e0226d5b058d83ebb505045a961a2544a8a152d963a4744da14950eea589c3dd2c1)))))
(br 89
(br 141
(br 120
(k 8 5 13 0xa717a9913280901a38a153a1448d22122991daa706f4cd050add0fe9587d0de852660226480957add1c54d5ba3a9e1ed5091215322157a4acaec043887180c3daa79048c953243c9ec050a4041ec8ea64ef0fab864925348a742d7e3e18a85232991072851642841cbaa926c538b534a84f6404a74983bc7c80c1c8f8a1429ad32596ac84838914063e22491628295429109b1ed22c906b48a9c4d88faa4df01428a713d215365ac05ab050fdad89c9c45487ed06ae5067a2949d20a85a3c94ee1fa7b0f629512a49bc5297a0de9ccf5aa1126f8ed6d4e17b3527a710d54ec944f58a3f57a2049294753cf5ab0f1325e887b5424d33254ec74b24944a4854d91d4caf449536c5037a248b8ea95924f43ba942963a9d27a3246944b1522e9)
(k 7 5 10 0xdead064c1e472128e1533564f7395c15c211748c14314a153a570f74c2411749aa55a2270711248532a76487cad44996aad1279281ed6a9183b25c218aa70a798a144ea3aa917a5492220491568a927a44d26ad37c1420e9913249512a7398a724b3d93823c9d0742b25d224e324f249d1f82b85bafd))
(br 120
(br 149
(k 8 5 11 0xde6e93b0f48482a4229a6993c1c9083d3964e2a67e2948ba4289628c91298797421e1ef521ec59e90f22ef51073d9ea990de1ca6fa0a953a26d3d143878c91167353106c35e851653430fe26e8745af420c7b1fe4a9d8eba413b092731713a41c65d24f4a98288b2729e94b01034a849390e993eb949c9239fa0e8a47493c244189380c6434cf44264f055a88705e9ad4e29d162c6259bc8ccdd0f6b18a13aa79f9ec5158a93c1e4227a8710ec523222e83495d224e9ca6505808b50c5438d6a7283279ed0c7484d438f5539ee1ed5)
(k 7 5 12 0x72aa516414e215290d0448672c3375fa3943490fa09864e9633244550487b0dfb3d20f214c8374a94cc3c4c90a1334387a9c14e8ba1c9c1328b8790f4fe4e3f480a4f0f299e42660253a6e1325287914e6b42c06d6041a848ca0299ad9ac4050a9bab89ac060f21080a154e4256a50907548e526f01203274dc15ab23))
(br 114
(br 145
(k 7 5 11 0x9dd5c9f9438790e9bcf443c4c2d50e9baae26c4389b9ba4f6b243579c87726e93c145aa6e37505939ce86ad16a708a98289b13657122876488724e385226b26d5a187050d6a0b250a485130d64512186d0489a431d26e61a82dd4cbf42850a2851610545c3e860ab5bab84da844dc4c10aa14d94345c166e1530555c5ac064ed50c9a0a26224854e6561aa4754321085384713491d0e2d554c151707)
(br 137
(k 8 5 13 0x1471d2438748de99538e998963a39ec439631333dd7e8edd25224483998839ec9faa6560de7b51d3705080a0b0795949143394a45a943210a2aa6732b23b3f1aa4a47ece494d76fa122c91faae9aab51fadd3a89c90488a0aa950842b14649baa995cccf61aa850909dd424842b9dd927b09910a4c91c7e22aa13dccd373728e2644890b314ed4e474748e92663a774d87526447552e90dd21aa154a572526efd16a3a53a4d93b8a9314d44cd1cd51254d9faed4292550c749314ce862935b92d1c7e85b9dcdd52770d610aa1265aa11d50aa5d24c454c753b7ea9cf70f)
(k 8 5 12 0x45c1445b743853221e695693343c34ad5aa4453f23a2d623331aa34a0c1fcd59a8d554c3cf615b2712756ccc1ecfe424d2c983856c94868695aa1ed51091530f9290d272b51530f6a9ec2b5ba0a949d332524e54b561e6b9e81aa3560f2756a1ea11411a49c9ee0e1a4839393db855a4e45351683c9daab521a888244f67f10a6983b26424d43f8d55460f2728aa910e1528749d430f24e49e8607b8ea458a2844354b391498391da1c9cda2b2a1cf50ac97488913574a9474a44285096a8a174848ab4e9a18ad3a4244e2c904938a260f271d21be0e30cca6a850c44618f6e91333dc1c284f6653f844a0c9b13144448c3e862960f2734a14434ad0e26f83871748756a92713f9b927a1850a1cf71102e9ee6ee90a0c466e4064f073f92710943e521f52743e0311354506030734aa60b2b)))
(br 126
(k 8 5 13 0x83a2dd30504ca9cf682b7443c87cec2c691828a710b3b879ed0609192aa4878b73b26e45d37a1a6c2654e9b88793b9ba64918a899cdc9926e26e1e9154887267070758a8a990cdd0a7b6493b1324d89d1f285132264a9539e4f70f0854890f45d37051174d937474ad4c89b2b6721ec484f69926d0ac97483da1c32683170859b90f1328727299c5c26477326d6b193b87cdcf6f96ec4c1d6822e5aa0d6619ab3d137131ab3122a4389b89d05322b44289d20a8ba193b83a0c40848c9513227212431d4c84de268390210735a869143d050ac97684f5ba8b24256848c15ba9b0ad3742a55b054d914244939b436a1dba09143b7448916b53889b10e6e9ad5b411ba41441d6a9320e9d41b55c323)
(k 7 5 13 0x9387713ad589be493810f2593ab67a3249082a67b3705a93b3d9bcfe227b05abe4489ec284f73d4390707b21e6f25908a907554c960aad0a96e8791ed6a2d6422b41acad3aaa60ad524220e26ce66b56856ad495899a6d5b056ac8dc22a43dc1409d56b84a5868a58e83da0e322a41c33d9bcfc9b94c314ad9b93d4288723a15ae19ecde7e7b8283550e7b87cadd309)))))
(br 97
(br 149
(br 120
(k 7 5 12 0xe924693b644e8852848962c84354a2b16461bcab939ac5e8a92041bb0f3a8aa90a646ea0e375aa9106f5e9ba8535883af4364f6365359ea0edd3ca9c20b27b18a3c644ec3c62a869127e244809e61f3d27a2458b05233216a8a594b465aaa108ba0f392a249519b8905242e5349769a364a5ca49492992a2450e8a22e337f8ea944baf5d283)
(k 8 5 12 0x20c93cf42361553b358894528a9583b64272a741db2f515629649e0a6b18a295422672713799dfe0a1234b8ca0e122845590749d426b0b10a193c152a1fc45a9a49d130511907727509171d528975ea0db2e90a0a468655843e6a93c444e66a93ab5ba21ab108929a5452e222a5aa10d54a1488a261e2a41226b54b54ea4f50d0a96a9d52f0512249444c444493942d0e4edd5389707d9aa74c512a4844922e0a1f4588974a8954ed94255ba2553a8987a14a181acd295888694241a52b116e93512734d0e0aad10f9ab5414e6e2673549c8b82ba506e5))
(br 141
(k 8 5 12 0x8e92712b199cd4c4c9269c9db231051324aba62eab1fa2ba8982895568c1056cf52a255b31915a50e03057684cb64fd6e8dd242f11fa6c880b5448c15e3230fd4163a3a495768b16eaae0e364fd054a2642ed1b22b4769b29174c644c9fadd0fd6e8ed12afd55c1e267712e4a80c67b9ac4c50c14465134bbf42b55225dfb1f20a1ba87a74f643c48c1582d97684992301123071fa554a1316322330f11987891a5b744e9014cb668648e0e797887e9398fa4476a8444c8389554a863a56c143666a3f5220d944922a58ebc5d2a7)
(br 137
(k 8 5 12 0xe953c641ddda3a4112e982a9c829ba549ddca67048a850f3a445e86d90a722e838288307756cd5bae5a59ac3960a28e776e83389d538e53747e9e52e638784bbb476b648b8e51074892efd3bb76b6091508a787bb476a2274b644b8ad1064ba44890774b913350ee1dd2ea98288313212623356eb96967b08eaa4a5a450f7683f8449fddac12664ce3a4aba5b213a8304c9de7e5b22e45e0e3b499255051159cb74ef337e9330cf17117a59ac6e969414f65bc7e87ba3b741d4f73799891a720ea7b9ba2aa9a59ddcaab)
(k 8 5 13 0x3a4748ed10974c755612256ba49b95aed3960a3943949758bf5ba7b0d97698a22e0a0957ebb55608aa5556fd6ec1c394ce1cb0f0ad749cb050594143a932b17eb74f6a7058bf44360a364fd74d0cf63640e28b9398a17a716c8ab29dca3f091828893958a7b9b8dd1ba93b647483d92a45ac5ba0ba48a2c74aae0afd83a0c1ddaa1b2768fdb194c3741cca69509a8ab9ca55fa552a6ae2867eb962e6b8f95b20ad509106aaa5e267a594b8b9ad4e4e47eb642adfa08345bf60aed28a4d6023d4a09273f51626602d590bc60f23))))
(br 85
(br 137
(br 114
(br 88
(k 7 5 11 0x20d426713f4da5c1b46eb66969989d549dc628a94ec1c5087b284ee50c3b9cc8b87745ce69b6e8770f686aa49c85b36a6c45e8b23143434ef0f9281fdbb3383a64298ba18b374cc3d4cf0f4aa1a1dd332043bc3c474eea908eaa4ee41c839b9fd3ae90831060de6f338b89759c418973dcde7e1332305d4a8957489f86786b7532730ce264670e9434b67b9fa5c4152a4e498cf42e8a2233aaa4eefd)
(k 8 5 13 0x1234843144b9f592e9192184324eea94b8c51527d0fb0d10764ce5424144b94b83b2483ad52209e152fd52cd6c94c80faa93aa5c18a835a8a912e9b64a74242549dd92a118a1fcc599c1c1f50d4e830a752e1334853ac962ba45a9ba82a6a2d43993925e6ec990bf6ca7b27e8287787935ad8a93141dc9709b4e975921dd3312f3f12f2b9b826d3aa92d44192135b1697110489766e1ae1e10691b083bb25361370fadbf4f626e4a9a4276964d8972944ba6e87a74a61843ba7542c97489714b1526c9d51224537050225fa973bad409e7720e6b3a94b3486cc55221dc7b07d3b9a536a16087f21e7d03ec54d6a10979ba721741f6466b548731526b4db25331d))
(br 116
(k 8 5 13 0x1a63ac523aa514a9121a2731d7a84ba258a25ca49dd4b0f0810ee898787710f44848ce41e8552e8ed4886b50d2d0647c8293220d434b3bade3a4a84d91d87bd53ad91324fc4c9dd2e24448c15522c4990993ba5c9bce5ea20c27e735ba6c4de7e9762841be42042045d92c64ee1ea7341ac48d94745d3799899206de18c409127713b51c33c5d03259c9170449564a774bb253a1370f069418974da3f1d04ba263a26b419c8a0aa4a0ce6c6b701dcd2474ba73418989524ce3a0df171e83bc6e0a8c8690d31d299cc20451a0a333933ac52afd)
(br 118
(k 8 5 13 0xa09378cc3c49889106a12b2752e83bcdc39c541d4ef0f4cc7411c8e9dc121afa1e893bcfd6f1b0f58798a236770778da243e8fe4da445b92e12e634d89748c40819aa4ea893bc3e824050f7c88926c4d84ccee5d50963a08b3add37a587783c545b936454a4cdcee112a992c3c4867f1b8eb045489b398a94484d912c96289d43c3ea444563e2764a8c844b1642c9b288312a67112c112a07d4ba258216e9b62c3c25cfa1367d5ba442453609d419bcce067b38a9224ee6f07d3bace9b3db26820d74107327e973e98b0f13a23e35c952e2762ac97c87726e1dd361de3e991320d67944b044c849ae4998a846cee6b26f174b91927eb393fa4d05527d054c96861dd364ce3e9d22e45d3645d2e0f69b54b14a48999ba468c814ceab7a0a563afd)
(k 7 5 11 0x28367252132778ed8c132266931d3bc3c4991208935a971d52ce4a081fd42a58e88ea9672c108ea1e973b835ac52afd11d4c8b516e2de6b1116b1b7c8910fa991374c84e6466b22e41a45934101f683153bac44c96223e779a8c90fb418bccc1d433a7486a4a4fc99a7f253aa5d920eb3707558e6f330b52556f3f9cbe5fadd))))
(br 145
(br 88
(k 6 5 9 0xdd39a2e3ba6c3b8aa2a41dce68935c1dca991726490f1071d26f416c89541d0f13a33a0dc2135125028327254a542873745d12116890e6771126b83a65cafd)
(k 8 5 12 0x52b7464921838d922a952926493f95c869a20ea50a1a6cda1dc93a6e6f0560883c844de0f057eb9416add789b213920e2b370739cc1dfa1e2b70b580c1c7a9c223f15769e69643d1b06d6c9e224e87a652b72adc6e83b9ad324550d2aa8ba566efd9e8c118afd4344356f2b21a35850a0dcb07908fd1fa2dd2add0b50839ba0e957eb840fa994ad6e4ac7ec1e4222a9b9214569a43c6d92adc37536fd0f192839bf643074ab94d34104ab956e0ee991da3960ac11056c8a2a55e20fa9912305125348774ca55cab71ca3960a182ed39642121ab9dc6c92172adeb7374d89bb0412a6125c7d019e7f4d494c28372ade5615712e9376a0ac11b22940d7394ab75e2b70674abf63e1faed11626464a24ee06148add0624495a0cd622445a4441d443ba566b8286e9212a43095339a5adc486a2994ab960f1d))
(k 8 5 13 0x1da3f56219ce61fa990f976b0526064b85fa9708eb7318e91e2951e23c526dd958a0bb42ddda3745b895a1bb4eb391c22ddba384a0bb687013bc7c3a52e1d25b91cc61c2b7499052dc6083bbb56e1c30595cce3e2544ab7447ce22c4eee10ee20ac110520ad922891306bab7a088bcf48093a958ebb443c449e2c91922448ed25fa9d9281de3b0f21eb14aba6869b20a24452c75d237474894bb60a7b20a4046b1014492305255da6ed05e21633524431b242553174c75fa1bb3920a19305768fd414c9748c9415ba53998f1283211c278a3b0520a9c8618eba49c8e1348951d233b146e9fb438b8315831d384dd959ad2707)))
(br 114
(br 100
(k 8 5 12 0x3a4215fa752422862225dd269040a75d2b11fa2748512e7d748fd11741ac4999994c34a8e2442ace4a91227d1224091134939a9a15fa0c2409741023db888929a744b88939a961cd027d1fa8574853a6e8795c35a471d4cd0c2161e061a290a1234b3e8992149da39dc10287d0d3aa71221f43ea761e97748a29459f8a92534b48437d1c484d22747da2cdcee2649d53926222934326f1d27b3f0a787890dae6e1dd374cccdfa7b)
(k 7 5 11 0xed2c43a5622530d1db5326274ac52f0f21e42842c3d021b4358831b4f6fd06f388717e89994c7b36ba49591d1b69641b556305087c9521768ad266a59ed1d8891d24299bb43b8693eb5436877105db0f1519f8a999913052461b66e99609330db4b41491a6499a1e4eba48e90d8a89b966724e440c8d3ad558a84919153689bccc9bce42dd2c999ee221ac88c34889374ce7299262999edfadd))
(br 108
(k 8 5 15 0x3f49aa6e1edfa8d9d488a36bd0a1418799aadc2863a4c5470a160886a855b379988ea64508434733ccdd6e5385b9e4a13bab482891d262a4144cd413ec5542c18787d0f3432dc2ba799ac74266a3230773c91f82ccdfa41456af2115213c915485428fadc43cf2264733bd1e36ed27e16271265238784a435c7696a1075508754cb7672102970f61ed22a112e95608409322667b2dd5158c3c9189c9d532dd7ebd4aeab29ca564e8971e52a3f45ecd4418bd7e8569a5da958c9470c248962b725244895a243b9c4b741af49492241a560ae9)
(br 126
(br 110
(k 6 5 11 0x262ad24ac9051cf6771d492b261a0ef471ab3715ab798ccc0f64d56e730539aa5c8598c3c64897a3c6c999234cd92193338893727e454fab70f65b8b71ed3225e872526e3ecce72f5)
(k 8 5 12 0x16ec9062a3f5320a89a3a5c8aa7a4dd43a095922f473260b3328e0af43286950735bb1462c766e29242a0c0f6918a8244ae7b549372dd0ac928e51d372a58a9710a22b432a54e3152e22a7d5b9e4c651c2f67b9b91ba39f42676ba38791f4419ee6f430832188548c561757b3dd9cef0f0c62c53b1ec428f66d3b8894ec9f8ee735b8589ecb70892764a4c6d3474b81dc7d7ccc44c8455bc74f2132a94e4254ee162959c83da9c5bcee7e830b128e9fb16d28da5e32153434c45ba2f33266568a8cc61f7b03b92271a3c6e0a1058b917a3ccc4858a92dbc244890aa44a764a4751b99a5c5066621e0aa53448b49ed029d928bd7ace44ca0a2725064a970732764a77a2a1592e9))
(k 7 5 10 0x98ab456a5c5b87aa44c6a120b3314156a031b18a21a7b3584ba1a1dc822e82ea14349f56e635087711d5b9026323a5e66a90c6cf30f15a5e93f0e347828631ea81272b703b3b8f55ba847a90d768950d27d5b892a0a695e8bd1eaed1da3940a5e1ee9))))))))
(br 120
(br 101
(br 145
(br 106
(k 8 5 12 0x26b2b2324c924142839ac3c8c875549194cd144b64e28443cc69d9aa445152d25a8b549692845a9db311ba153511e53b0f9a93129a4ead6322620fa50a0450a44d69f0995149176a5a8b93cbc1949487ecc4ea8b548b725b2750c142564fa2d5227c9aa328325209f94b764e855084064edd202fd489321861e50a712624c61e770f27e898d5e32834ec8487a4243cf20fa4cca4e2102459a44861e79087ca4fa71939452441dd2329129908ea87b756e0cf2916394cb49d549454844eb963220c3acdd2113a3a9e416737a3f313aaa490c65fa95)
(br 118
(k 8 5 14 0x141087a5842d2d2214648b25cb310854f8b94e697450a1244ea41472a84176961765e913e93952c72a732f4e957142a307d64a450a394a4898a0a9f94a140fd299aa5f394a9652733513a9c896a7d3221c30485829014c52da5a7c93571399492da5a5e912cad910aa589972a73452ac9c3966249c9a92b3124f014f89a93528cc44a9cb2797c644ed3a27485939354e49ad044c6c693a7d2a0b69f0ca458d244ae49887d4c5274fa560afd)
(k 8 5 13 0xf5027cfa5354b43c9dea990a6c9d6a49c47c4f4fbf52b0528a518a12742329d38a8d3e1ea7d2732d1423b8e28ca765e25f010fa4b52aa9464908a2cbe5a86adc8c84acb50d4594d4342d9f49d43c9d324c42a6635112210b3190c9c549330d14625e9128deb2d25a4b498a5b3535893a650e7d10e28c8f8fa9f9a9529d648b7044a7eae10b0d87aa45b895c341d5166954d14535424a9924b4714487511221b0f42a029f54c9e0ae511b514b3a970f12a15147cfa9f13e7925295a2aa44d43592b45a5c6412a7913580a1a7d4f8488f27143894d9d0d12aa945c9c4bcea22e1e12ae5a2add32dd)))
(br 157
(k 8 5 12 0x10d23e4950611facd4ca337bf43a844a8d2a1f48d848cd63e957e8b525632dd07d5a919153ac92f6184a865a2893ab3353e9c546996eca446e6a25aa18c91926a26496a86334b439254644650658e1e734a8911233720c21e7f10fb1add0695948286a2b709d5a89d87915a9c64ae84b4d72748843cd72740b0e5ed528a6c89d3646aa441d5423553b1941850967191fb631061fa832849161c9c0f69d24e1de329141848c541fd431959d2d0e0ea7f23293a7422d7b10353939538ca44023d4d228393b0e5e274428ab22a1f64e834ebf4648e55983f662454e883394fa7f5187f0697e8ff593941acb19bdfa465caa30d51fd6e4d4b78a8d513b558c9151677c87d8abf6c61023a93c2290e6b2b2a11726c8d27d93a0d2aed)
(k 8 5 14 0x3746ea8c0defd2a6d598a541ceb2356432926a2749a8eaa10859ad5e62324d939844850d4c50cd502225860fe894fa7452e4e2647ea462a15931a443c8632f9329f9a9f414327a98de4d4488c99ac9e96855189d24e504a0cc53b4b098d4c9cd64ea732a61feae4e48227c2ad22079318fe414fd4e4ea34abb49692d3e89f598a12247693787a158630c4fc345989523e7d12b5576a6a64d4e4f051ea6e8b528add7c93112b41192acc346c8d912b6ba0cb464d364e10a45974516424aca43e90d1f662263593264e10f44a8a0ba8b6a9ed6617496a2d87055492d1421453dacd527d153a298630eb225286d15f2dd11f52d0e4544c62a830a9a889d116c33cc3e5e2748dca44a61e834ab566b2b)))
(br 97
(br 149
(k 8 5 14 0xa2b748782254a5ebd445b56472115691c348d92310e10e9137af68a20d577a8b6bd497a435522eabd15bb2906caf6020de23a46bd94c143c951212799787c89cd66530f6e8546b3370811227d558879b9075774848e52bd20a7490c021aaecf236ea8c7495bac86ad65571b0f2275019781f4a5a88a9d9e52a31452a35980cbdbb0f38cd44e81166add518a1038b6522bd13728db2a582c9c1560fb1582ba54a242238859193e48cb421e5e2ad2f48e429d6aaa41519ac3e5e2528b2460a4bc7a97b29909370bd97c3c96a84ab4f92114e2e893116b33c88b2460a6f21e4b60a0f2bd14f2d909ae460d637d6c244d2a2cddd2c5)
(br 141
(k 8 5 12 0x3f53710add0a73184497d561167d3761eed14a31431916529bc14e7987cd487a15db59282ac8a934848b5556232dd119244f2534a4cb6b225b590489e58b63ada02d5918c50a19a5ab5994c841c4a9314ee1ab2d48848b5448a95561aa91048b549cb14faab94ba49a9011c8ea314e92cc775289f5087126aa9498b30ed54c0419c19eaf354fc9d124d4598ef372524d42a66b3776c3d0a10b37287230f642bb4202693b66e35647591237e8a3215daa726a4292731438af48534842cdc3d90b4f76acd2305)
(br 157
(k 8 5 13 0x143a2c8dfa194a29c64ebd10a2441f6a3352153206b42c9ca293b197c84ea6438a1652dd1471424ec3e321430f21f519390f12220e329394b54405278c8a110a284918cace1eed15627cd6122ed25276d649f87887a75424d443cbe9d13591893cd5154e91dfa494bd0529aece4d51909f52935b3c8c4289f5284fa96b3293eb74e20d3010a6c04de11c769162a8c3f43591ee61ba454ed2750afd41852848cb5aa76aa4808a53b8f6c59b8ed1f44fa1cc38dd24aaa8c51bb5538b546ea1d3e6b09ca15da83938dd119099bfdf5020d6dd52854cdcdd4a6bad506b418fd2a4f621450964a49ac6a9fa8345bb61f2f18a29a7122a919386a922ab17a2f4e208549af5fa830812d94d18b2d3f52210afd41d8e2e05b41af45e89162cb496c9c4883bd758a2444dd8a9f3ec5652e9)
(k 8 5 13 0x6e9f4e26722e628c5544a127e4f5910a25a91628dd139489ddfa244a159c9f93cbc2657a13513c4d4929f38a9438af5ba5144c92748c044c8a94889906e9d5fa4058a913b848b15274fd8dab211aa4bdda59838a45216289121c5e92283122b37e84faf49ca629110d38966991da27c4b4ee916aaa4809664b496c149b82526b48af6b7216ab16f652490d046acd43f4d617a48bf5072f0d24c94237899263514387141d0c908ed3f44889138a0c5e97e5e20ab31aa29305328c5489ac6e1c44cb7438acd0f7b8790f18a879c44a642dd292b589ab14a5304990fc04808a16ea1c428fd828fd1c5ba831053f602b393a2c3f4fa6a8c52b735565211164051305938275213cb546ea4327a088931421ed54e89d5287144c8427d1305ab8265ba24e751f5aa9f0e228b0f08b87cd4fd6aa0d22ab))))
(br 89
(br 145
(k 8 5 12 0x3d49393e3d53a991eaa524e2649f908555165a27dfabd0869c56a4a5455e8a2a4e515275e9c4d225b4b3f53f051193886913a434d271908a29459a9c420c7da58d3195182127134d2c95c84434e221496a2438a1d8aa3648548809a454a2e4e85152544fa1f48b939c60a484276972505b3ec043e88cd2d455189d909c532e513e18a1926b548a920d049f4280dec5a0cec6493b27e320d28b202850ca358fa910e68962d2d4609f25ac5a5cc42a6974582bb48086929b19359192da1e232711264654283a284fb151b12b24f014c9ac80a568d89d4ad013ca4c9a8bd2763295a0c6289312780a657a1ea93286997e854cb4bd2ea2e4206993ca449a0413e7194ad453a8472aa60ad5)
(br 149
(k 8 5 13 0x2f452dea0fe83a1a8c2869ac354a5e89d1513fbd49aaf6921ec4354a5ec266ee91ea22a83a18f5908f53144ecf53fa744191b9aaf5d329125939270bd93b64fe2d4869f424af47496e8a3145ead43165a3150289a08a921e5c9fc6290143cfef522e87840ad487922bd3891543e6a54d14f646d2726ec51d22d4e2d94f9532de5beeea99c41f5caa9152315d3310b58a91f8681268ad95e8968915eb6501ac8d91132d14a5aaf682a6c9cd30516a494b50915ec164ef92424d494a657a4e820eae87ba441bd44ec9cba2a4a1127509514c93af9135878e9484692c93541ca6f621e7b404748a5849514064e0faa562dc45464e6288313538a657a20a493ed153e2741f6524a4a5349c56ad5)
(k 8 5 13 0x14b8a9fabd14351a944891f232919dab290ca44956af9122125a9a7c9b94a9193c140accdd3f0d52896d1d7a4552d1fb4909bb165b3164862a454114a9b947424e29f9a84fa7496b145393b04c90b3b38a7e6abd948969a434a449aa969ba7e0ae91d23a6625b5513a67609d46696810b24141f53a790b9192335114cdc90c94848e91d3099a85d3a505a89378a90524b0f94935265298c9c53e4850580b54488de5753512262864cd4c592d4e9607b62a448c95d62ab3019d892a460aed)))
(br 85
(br 145
(k 8 5 14 0x2a5266b0a54b4694897490a54929355288382b043e834a9632244a10d2955b85d1cd8aa3089909013e89116f21494ba2dd464aa641463b9c4448e51a6da07590946890e2a29272734390a5682b75292f03a925ea95122b94cb7472872a8d8a4e5fa12b051465f1ae4e3047d52e8a26a4d59327254518c96292b05125a28c9306634bb6841c1441a8d2224e1e4c6a3079319834ba08418fa1f58b2707d5193a950fa1f58a04c9f50193a6335514f24ad2c44889256ae28d23054fbb40b67d498a521ea14189f4889aa92831060fb099a8f592cac3e8fd0beb741a44ba142832449692b498f54184a5ea834897642116a124448891574fb292564ad1648aa60a0fa10f62aa68214e568b13a404fa0fb2b35a4c911192dd424ea0cf225a790fd41a44484ea4ec7d8784c4eb0f21eac9e6824ec4b4f26b95b152ad5)
(k 8 5 12 0x62bb498c84205353264f050c9528c9455053f58a4a53ae906ecaca6a425345921252e94e8ed1da7d20a6eae46b4898c3590f414a4ba498a02d50dd8b898c5d326b398a4a62e91170529d0c8b9aa908c9203410b53eb560a21a44a949695b9593b64b14d574a4c41464a0b0d5289d0ce4ea958a494a50a544b1421e04724a7d12c52fa027d768ed07d5abe5baa326a4d65221f299d94b25694c9dba1ac4064f05275da3f52b0949c53e1ae1e732561fa90a2cba31898a027739d0c80a569312249addaa95))
(br 118
(k 8 5 12 0x1531537cce41ad22649257cd042753e64cd4112c59483164a9f24af9a081ad129f9a96c648f99c953a09413e6b26f24a496822ee9f9a8c9494aacd6a74b26a3249f82c8c314762ddba14c5298a5f459418089aa2e21e894e6a6c51fa22c7b629ad22244315228964cec2723b18a29cc66b488629ac2466a62a9d922dc92a469cb151631455ea63b0174b6c59292a6b4f821672c5122428912a74b62a9c1f2414894b4f8f94ea56b331)
(k 7 5 12 0x32427c6f13f3752c344266abd12264bf49a85b4ed7a4dd3b64b144f82389d9c58a9f5e891276bd968c904fb14fa16d3b738aca42a269648fd1fa694893507d2fd2ca5a54436a3374fc141f252a751516f0d14d5065626e7d4fc156a4ec949f327253192768c94c80919454fd9892735a543f48b98a9d7ad915348682948952445a87142c24425265b93526a45cec4e4ff0935d2df2dd))))))
(br 85
(br 114
(br 137
(br 147
(k 7 5 11 0x2327d40448932534ba58890899354ca737e89d2922da442dc046085b7ed4cc6162992444853226491b2bd426e7d6ac053f23162267374f85763218a5b96d144f8d595ad603111122d92d3568627c8cb54fa06fa2c65fb050a18299224aa1262c9a487d4dc25b353fb2daa54c5169f23048cb6462d1321ad122975932662324358fe990d689a4cd53eed)
(br 165
(k 8 5 12 0x11551c74d53ea94768921ed02a108158851b25da9d1d2424c910264ba62a910996a9754f86ab04c6244489267d1398ea748eb05d222aa112a48a944183ea053a4cca9c5522476b6c976c6444895225624d43a8fa9f1124aac60223a7d08ec3c733e87d489ec828938ab05daa90d224c39bb5122048e896cc5da8960822f3788a544f887dc63a324558ba242c49f88a05d21cc3d6229d13e8b899a5a9ac5dea49451c45da893d884cd4226434d2427acb458983231923d43d9b69a2549f2cae996c44536e21392d50f1ea25eb1d2022243d9534596bb4d6c5)
(k 8 5 12 0x6a9d33718a5b10226a82a0441462cb502b14f86a9bc628adc75d2b14a891cb435cd41f66a1f53e5503d3b9fd324ec9bc144147fa4a32b51da464e98eb16ba7319220c48bb6321db1914a828a8a7562e90fa3b94a993f89562c54448fe294953b8e923b311da48ccb3ea443f8cb48cfa9914a4060a405da892d88ca3b532548912a670a523a7d4c9122c52a7739aa47494d12a3b8e93f44ab544e7329a2c45666e3d7ece43563253429b399ba33477eaa62e0e73507a62cdc6294d5495d27632254930ee735744c562a996ba622374b11624c512a90a5978545fa9558ba60a2931918b5d1cc48c54244baae8998a85d54e2488a2a2247d5492d515199aa7c20e5a1fc839b87ecb4455431965b55db33)))
(br 145
(br 88
(k 7 5 10 0x810d689102449cc4752a1cc17caa8b93a6412b39708a949dba3149996c0498895a88c9266824c4418994ad04c5b789d93220682629cc4192a4cd5e720c683121339419c93295073238d689939570ce4cceb410773a8ab9d42fa0a97a566e8b22552fd)
(br 74
(k 7 5 10 0xf50d58c8d580984709197e889629cc6e98a486024de921ad1214cd50d57ec84474817ea763222ccb4cc9c385ea3f47ed15276e8ed24e4cb753e2663b3928a1313abf5aa8e9010ee39bf4322b68b1cc8e9316ac152f9b865bf53aa9)
(k 8 5 12 0x35484d349a8629134d93bf4809090fa994f862a7c2d696930c51033560a247af513a3151227c5a949999946eab698a1291938999dc9f4ae7211241a7c29b09ad8896e87718a7d2255265109ad9196e88954a45fa5d13a4489127caa9ba899384c994e6132732ca4c53a4c513277e834a44a127c62a24449aa6113213277449ccd7211c27e85b9f47ea7c60926a528423ab726ec193a46321260dd2ea0d22fd6487d23a6a9dc93076bf4fa91548a515754a4e6b26213737c9dfa3f42a53ecb404d6c144c146486d111adb15121128eb842225f44b15da1c26980850a0c4f94281202628b23f5327d06d6e8649da5f0ed35cd58a890275066f408ae720591fa4fa053a83132264ca1eb390dd7ea66821ba9918e3a2653e7d0be8ba24e6a3)))
(k 7 5 10 0x3849bc65011fb2722a9391949ce649c737ed4c2568207d4e9fe2a1cc3b08139c6696536027ea8c13a3262b2f418834a8e109570ce420dc315518384d2a380cac9789f0fb2f28cfe24433a0439a243d87797974957084a9f427489519254ab8422e939f5120fa7524edd4ac15fa4e531119a9d0444939454fa9f060836c64c28350893c451305023a06320494f9850606170a7cee132d539a55db33)))
(br 126
(br 116
(k 8 5 11 0xc51224748ed049ccb69a1631d38a544884166a58a55073312d4c96212252553371532d768a98a94fa258a2c462be462aa432458d163b154e87cce448aa47c93933b1456c9ba5b05137a8be4e6b14a8a0a549d09582c5482a4442441ac4c61f295274ef0f11912a835893726b417cce4628993149d3989d8ab2667131322662a122c35488aa2c45a1e2c5928908e9761e4dc8e9c43b626894faa58a5143251d7cb1462aa4769228caaa648a4cde3b154e85d25b471f28290596c7c829059ad74a283ba6ef958c3c485862af1726f5b13a9bdbd631d0ed4e922293378ec541c5623b499ac61e48aa52b1b)
(br 118
(br 74
(k 8 5 14 0xb922432a0a491313c95541dbc878b9226619f4f3150c53e68250491c3eae19c988670c69f3e9e6924ec9d9974919689aac9c3a8c51d4a09f4ce1ccc50e67d2faa44893b49d960de790631fb2c989559399e4739067918a0a7c96c048b92d30e8e44c8f9e53e9cccc4f89f272751b6b35739848c4c1d440a8cf2c38a8d5384505c31b122c326a99c4d521e4f91d40ba6b6193e13b59e92792a48b552664cd864652d2a6619bd3591ce64f4d0de27cbe07537c9c3c9cdaa227314b48fc641e6b3554749891f8cc54339124ec8fd66322263b2726696819e6a3f919254b6b33965a744f88b50e4e26b1d24552107271f23aa3a736589883a9e6aacb828d524f3131480949a192798cd62737)
(br 137
(k 8 5 13 0x54ca1a7515115a191b35aa492a621f27d3183aa64ee132266bb530fa0e7539dc5422a7d4c8919ad224146b31512a9878d550c48eb63253b671f2a08f9a4892d0462a4af964d4e4e6f064c55324188b9cc93cc44f8a987a4e6b448262b932a443ba65aa4cc40926b92665261e991261dd336f0795c90f4cc540d5ac8bb37488b9326ce2442f93251a6ea4c3ea62925d1e4990673cb253f2701ecd741488649d5014caa4fa0813bc3c0f31532d04194f24743cb259623a798a89f52461c3e4e30c3dd05527d28293cc53b35)
(k 7 5 14 0x12548c39b2c102734c5968304fa6465a7427d32449354cede65033b2d3b7539832d3b532761be47671593984cc756732d1409f1c9129d13e99328aaced2343d22112cb11b65a768335938a4b0c273354eb2e2a7d09f939279290f49d2591b1449c0fa9f93a241dd52c399827cfa3a926a901d5530f0fa4d64e9fa0a2427cfa1f4d6918d844a4f310a948b0c26b2798a7e4705)))
(br 112
(br 145
(k 7 5 13 0xb19cc948092248512f508964c144c9019386b4048954994498589dd322a522d508149922b509a9742d672b14188921a835181633393a0cc642423b032108e40ce4a93ba7435959aa81ad62a8cd435d0444d761e2e63a1415466b0f80811247acd5435d6c246aa9b9722e63b019381e65e1dd3301202504ee6711691548c34bc30cde0e7678f9529d24e53535978715349161c043744cd04ee45ac67295)
(k 8 5 12 0x27c588714a9dc4a87cd053a24e7ca761a830b14e8730e68fa74404d6714a8809c49da08246731f455571162c507276ecec448a3488916a8a905f41c9c939530d10244c7d3a0eea93e4408a9589f33109d408e71f4a8398d541a7444838a1b270e3154ea8c8a873938a0c940f2c32895315989151c4d6122dd8fa5676cb0990da89648499168948843d16a908b2f8ee26f1d90a64916a943484775a87921f1f0e62864549d4628d3e8915322b0d3f82a6871d909dd3a26e4566a632244155226b41ac9dc1129dcd4ee472924d52113e89589ac808652a61e43c38a2a4d64e9f82c7c4de3a266a987cc52b1b))
(k 7 5 11 0x112b1162c99984c993338ac5c518895883eac59242490d54c9ab89555c51aaec99c8b92425cac4488aed060222c9f9ca64418c61627d4fb264f2304accc9faa8b114689a2489a759249492b0c47d1247d2a325455888fcd5860c6b14de2625456458ab31f9ab0d1339cce7223e710724a963351633315b9a96e1c499891adcd4b73ec4c589464153589b264ef9))))
(br 132
(k 8 5 12 0x99a272903dc45424456ab71378989d6a84e6a713948a9c4e5e28427e5eaa97450848b26baa31222d53e6b91c9c489275081cd129311336a4ea12262d64e91358b50da0e6895aadc106c94e8c97a85ba256b2751be4519aa1130f628775a8b10a111218ce2c55190d58c6d3ae1162888c321e1f516b16a830ce23e91d49aa48884fac65a13f370a324d572f8a387c6e3a8962830d2315115549f48a844b0d530d08b9da322b6c512255c899a8ace047762cde371d5284f94c6ac5c49a1e58c74a89178c899a2ed52571162c4d3ae9)
(br 96
(br 116
(k 7 5 10 0x4b4919ac6c2466e43c9a848d4e6f1d898a12448d9532d61c549c825b1d89bb62af51359b9199d9051224e53541c66663b476848a85058ed2e262971d1398ea461e26b1d505191053b61e152152599b9f63a8b089c74fe918da943393b8e93e23a4748ed2d3e898785494641494bb5130f04a47f89bb5129f105ac926282590d28b5293726e829741cce26944c7636c5)
(br 138
(k 6 5 8 0x6b091a0831d04eacb04197465a44993ea8c5050f5c8c32a54b050fa7a85c9d41cd727d4990f26e87c75324b41f506b921e30cd59aca5221e4990ff490915c932672a4418b948b553f13)
(k 8 5 12 0x277271070512224ef541844b14359069ac9c4f9074b519452a41ac8b2782c8c3566a505352ce4cd463a22444bd549929373088949424691b3891d44949ea62a8ea614c5099c358fed5112c54fcd64e0ee1ac92a0251692754fa2553130b92b6c50c5add063a4b602356f20c7439b8c502fa027d5b89f13f2d6296c1f56e28492aba89628879f52d13f01bcd2d4624448cd494a3a18a8987d4c23b2d3995243d1d9a925141879413acd512772622a64a224a91f2791530f1f3379a84de4e916a823b8143d2d35a258a9f8983aa7c12732a7d8b2911605568a7544aa61e49d222b2890a13c92744893a249aabab9a186b22d52754fd060b1b)))
(k 4 5 5 0x58c742a71d9ca742553a2766611d9ca5546f9)))))
(br 101
(br 118
(br 126
(k 8 5 12 0x2741cd5528c5999d6450419e4e9f3a94924679246418f2850d24083ecdcbba148c92389c9cf29f5688f841cc64e791313488b20e4e7d5c8755348515a215274fc8c1a555568754fcdc4c6a6216465049b90aad8d9bc4291993885204b9172429f666834ac1493a2615993c15132066e44c818d88501e66b7942c6d4623e792929c9f57210ab32e442a36a310a10b1b358fb134884fa6f330f24087910273419238fa8c8aa669395123a42cb44289bc6c4fc9e6b413ec4d3ac9)
(br 114
(br 100
(k 7 5 11 0xa341428507192261260b2724b39141978918988cd650544e660c74b10b0507d43c4e4e18c4e5072f07f99c14244c713409594748cc4ce73703ab843ecc6665343ea1e4e46446677394cc34a5a4e9188cd648ca1ae19988310d4c5c24c43e91d372623ea0d3f332724353f23438870e1464da20e4739083233313f898943151021b47341c35c333518a10859a89f9398e269d)
(k 8 5 13 0x153accec2a69d9c83da74a989d14a8759cdc4a93ad59dd2c4890d2446a8913087baad653a244ac966869aaa51316a90d125c29d4389d4354613e9d26e4e9ab4b1ab554accc6ca5a918608a2d2db3271661143b895aa8a5599a4e63642b55398c6502294d986ccd07051664a84e9ab4b8c9374d44893a6ac662610a229fcae9196cc4c9a84fc4e32811320feb344e32d59684ca14929498acd43388182882acd17092a14cb599bb848b905868ac9a5aab704ea054621c9ba7c21cd24353f5d2dc9e13e6a8d534a1c48a0c21daab7075439fcc226489a449887f89b543da762b1999843a748c9b28126e4889d14b88cdd2a116432a2a987d6cc3413f37219b28182ccc3553e12b5321c28a2dc22a6950876ccbc4dd196cc14c72310227d0e465372324d66f533f8650879bd2424696274d5c6c644ea5ed931c4e4ea1))
(br 108
(br 140
(k 7 5 11 0x2949b922244246371f5290d4eb7434893a960a4ec4889f4154b370a9ab662b914645d3e4c4f69da5a0c5282b66e4b63a8723a23aad23a8bc962645d3797a44ca13f4b0674fc9d021ec8e933979d43aa2e8ec953aa124e52d3b2526b4192d9892727249d0e2453add8f8652a71513a0cf5392d5440a7d4295)
(k 8 5 13 0xdd8ec4c2969904a9cceaf96e89f82c6c44c3f9cd5a1518ec4c86cbcea20d130e73346d4a20e0a46c12548cb51b898ad1ee666550adc4088648c18c831067d5c95126f114a9e53e23a4391321d32b710e20d3a5bd9c518ad39834a64fe12a752248314615b41899fc4f5314a0fa8715a794e89b89b9d62a092419a652ad4e52a4dc8dc7420d2f92a7522630ce10e591467d2a655918792661a9f6e91320c418675193e7f26e54d3a0eb254dd5a3741d68282d2e3650452a444be1aad0953ca7c3e9064dd0f1d9198d4327))
(k 6 5 8 0xd3290f227e261a6527f0d2284854d66610e755cc14aa8ad10a9f9a83aa7cfe80856cd4de091a9d2c85155aca5224cd427e4e0c69f329fd431b))))
(br 114
(br 126
(k 8 5 13 0x11f4eb24275069c842b2481518834ac5c2a56645d273e8a9c845bd0459b845492a1a50b311bb4539931215450859b90753408852d5ab050dd1c3594a839c74e11122cc814888ba1420507394eb25473b0d5324fa51d2d0eb0f21e599194eb263a2a4549f422498a54de4c442aa6a323a959b9cc4c52ad523254c226a66f98a060b130896489f829351931d414fa0a364d051d1929f59854b261a1922d672a32263253321546107054a9a4212ad9a93764a7d0228c70a1c3850e90d04424439f4408ef1964a7c8ca725a8874dd931d4e931119a8834d4516951194aa0c4ead5ab23)
(k 8 5 11 0x1d4810e686a9440a5428e6a708679589aa7e469d021e1a474e6a5084cbe2281938a52228121a1b32f40c8d6eb5117555453982269ba7e23270633b8899f53e297133dcd53add11724f2f988da27cfa4d55d2b222f515188197d54225461d503319b825f332672743a94518752731597a661ac90993d82d50f4b26a70d948c86951d0676414414d2a314643c49e5eb51467341cec2449ca4f2f5ac4d02061919224249d93b59c654a8307d45927040cd6267d48ad5ab01))
(br 112
(br 126
(br 145
(k 7 5 10 0x262d53ac1480b745888144a9c30ea2a3102325461a51b356429103c9d66e07535875ac9e422c6737898c14eaa96a83cb54349ab05408548e445c7d72950b13b885418832122c6727524e47e72876e921475929d)
(k 8 5 13 0x6a9154e89f13a815192b350356ab6b1aa86c544e87322d2b1f9a9e42053e27c2053f0f14647428a0aa2acc3c20439c7e1f550ee28d3e1fc733a91d2a21458b542055aa31623547342867204d5aaa5507050754a871162830754ac9daa4853a2242b28b58b54b23543566b0f8f84faa49aa761add04ea0e4204499d3a9f12543d3e8151834a7c4e93740a8e2e28c2a53e59cdcb982b244295912b5d26630d62a99a840a7c8789f8fa149513551cea2b5464a9be0a4dc4aadc87a6f4711f569572a61f356e8850b39bc84429224ea8d931b07539838a7d860e28b274c35889527d46038a753ea312a6a93ab124f0d1aa2e49d3562b314184fc9c87a731f23e0ea9d8ad9c388de1ac8b077879cd2a071879cd1225493a1a9d41ac413b0d4f88537a8dba10aad10d40a75933b))
(k 5 5 6 0x2524a61a850a3428a18e9ab0f0429cc48b555add))
(k 8 5 14 0x22439cdc89d4448a6f1928a4aadc9ca1a4dca9c6ce62656ed91461ccd55688da15925bc2448848c4d0a0a30ea9f9dac61a12a856a83aac458a3e891379d8c94293744a8c4d63610f2d237353584188dd5e1eb11d4fa276d58fa54e6fd0957c89509f93ac64613aa0c9cf93c953202811024ad1d2b2464188123a19c4f38c8d6252c9c84849e47554c66e20c8aa2e52b75a887a54486aa94adc408812c4fa26e8352838ccc5394b4b448a54f89f106399f52b27828889cc88a74ac9923240fa9ba7d3b112461f48886b21e5e7152b544e93e48490a5e7152ca64e11643d0ad55bc24254e6274ea12a732e939959291127322a39a656e063a0aa68e9cc2c6829d09f20e6620c1f6ce9f91ca64ed90429f422563550e6c99989d09d428a2a7e12d591bf5baf5))))
(br 97
(br 110
(k 8 5 14 0x48a7475095a1d5ad5106284d6850d5358a34e9c445839a6e6d0e61450d4ea1546e13d40df2b4e93b3984ea56224c89d0de9b84ec3507252670507310d95a76b34523e953885893b2113a24e672923b397a8a9c8d3b2471b12a274f246d2224a9d3dc65dad913a2c4d521e42a76661323b89110a9d41ccc1014cb544ca725164ee1919aeb60d54ac3c771628316209980a55aa21ab1071588996aa55c3234588c9b29506f87ac41f44c9d5630d10e0a79aa8e4e24a7523e92a4c1154689cd67221496858a0e1a8fce4f69d0ea10b3389847ea26b4ab5456843d321becf014552a0e2955892f132b186849cf2a8a55aa21aa323e1631f9c8838a9ed3ae19d92744c9d8950953ed166a44d0b0f0a49d43521f1f4a9233bb8636fd)
(br 118
(k 8 5 13 0xd50eb3b107050458a79aba66e0ef13548891bc214ab8ad245d3359b98c44942126ad37aa60b1b115419398d93b938890df1b0f22260a284d535a2d530f09f8284884fcdd431b3182946f106a19dc9c45ccc2744964f1d50a8c41913488811d5420eb5d4e53a7b06f8289113f2750893a62a186c6e3221f1b13e4a84761f254ea8552d905f1cd5a244950fa3da76761ad162544e92d89a1418d5a2a69d89aa63605f54a2c9aa3212aa908a858788cab41e52a12a539e50a22c4aaf34154c3cdf1b828d527443e2a6a9262153b332666ad6c5e8d548a0a4652a1d2811194ab56668b0f94e47cb55221ed3a2551610a4bcba9d0d98a90a915989d1664e9bcd58cced06fd)
(k 8 5 12 0x41ccc4e89d3cc3c25516fd051d6c49e1a9dac811ba2d650aa1146ad08dc749d3cb1495b561e13e26ad54588f89d98d66369512a4544aa2c4ac8ed61ac4e90940cbc4a93ab19da0c255162921e52a8b6a88523e952928f9666f8dc15fae11fa3f47ed16724b4ad3862a29427cca42515568d91628abf52a0cad91231552cee4e3f51522a9112749af43f516951159a9151830d45a945694ad59988b117190a9568f98c8f94766f1b26e4348ea2b190878895170845e6b1540cdd5a45c8ec9c8ec654b0912a0cb1d13e49e3b1952b654215b2b0a512b1506f3c92642ab41a4a53ba466f1b12223e914588321aa921b27958528a14f91d48cde36d91068dbf60ae9)))
(br 89
(br 141
(k 8 5 11 0x51a7411da8a8e96b50de2766e22e4248490ab59224c4553e8122a911262053ed524e47cf949922ad82bf422d5224d5a1f44dcf613f2556b844c9124952242a8c4490a2829dcde6a0919aa4b0fa9c4d9243c28e4a44e8629c8aa4b138c824a9d899ed52a16cbb462933428a93163a2045ed8449ee224e8a8517a27c9156cd45e9450ca93569bc939274484499d4ad9828ed1224cab4227197689dc9e3aa50a59a84fa2b37708ad24ea58ec254222a4fa047691d8a8ed2f66a9926644c8e873bccdd8a89127b0a443d8ed4c82649f39cb4a8cd6b226b372770f48a1592e9)
(br 149
(k 8 5 12 0xa521e7b10f3d9299cd442d60a4154a2851d4cc9c2755a092b555a1e53b4b5ab84a89658888e9c23861a26f1540ab415a8124f1d0fe42c366ea522a385029d509154a45694349d4aa11278e90210f9bc9d7b056cba418a69968a1568a2cd42b4aca450f27828c9264c58e8e143c4bc7b24a0c548649055685364e6952e4506222a9a3b2714a50aa66ee9868b502eb856a7b0f650ba53a14a830ad84ad42a60a2148990ea9115269172750ba5aae5)
(br 145
(k 8 5 10 0xa512280a048ea64fd0a91724bc936aad437a3b3b7eb8452e629d843a855244c4e4859788582a2dfaed14a5a91916a932648c854c3d42ed6a851a24991468e88c89f51a0dda9d1194187116a9326602d52d8192fd4fd6462ab29b89986a8c405aa87886a6e8313a28283239cd465b13e5296a27e1a4045090a4cc3daa6b9d90526482bb4828908a982cdcd2731fa1fa85418e29dc345aa8224c7ecb49e14ab53b8a52e8990997ec0642284a982b5516e5)
(br 157
(k 8 5 11 0xad324648f94a4a3b56328309d6a9424551d09d8ea85b34b2324565232464c542a46b52b663a6ac3c455921aa85112232814e88548d4c429522145453248c54a9a9b261e23aa9d2c27487569153dc3c3daa24dc3d87f4887b40c563224a7b54a85b2ed222265da4542dbb44563a315db4b3d8b51da5a9ec3d9191525a9ee3b0f1da4b48ec654a5ad14e62d4444b54fc64289424bc51c75db0f08ec6420bb6963a48a85d8e94b2a632ed879ed3a21296a9428a743894b498a2a1e474932dd2d4a54d59126ad0e27b4ec649795d7ead49a92d5255214b6510fa59acb29ee324b45693b1914a294b65574a85aae5)
(br 165
(k 8 5 11 0x2044b45ba883ac753a7b1f32712d275aa50a223d5111192329d878a5275431d1158e840a0d7b056cba43a92d43c4b63a3594728e9d263533dc65062a42763b191ac4961e4765a24b0f409ed42ed0ee4c8997682849a44c142668f1d02aa7c82224baed3d82260a265db531322d50e7b16a14b053b6a620a76d4cb611d444a744ad4f745398879194fbb42a5da26498d9e331d16a8c84cc663a088cdc338835341c6444aa5da7b4e856a0c42a842d60a9ac042963203ed4e6b0f50bb45095a8283ea866a1f52647535049a0e6aeda996c82842a845a9c66a274a10ad9bc4450c148e89bc3ddb530b538d1e321daa1549edaae5)
(k 7 5 9 0x9112f9bb242e5221728325b3764bb41ea76a865a20c6f82b642931576a22143374be5a0a16a8e73125e9bcb60ae516a6c8e9568e964864aa5ca20ae50c9749c41ab09748ed22ad572c648c9056a8c9465058a8c9193411ab0542bf506325090f964bb4888d582b966f33))))))
(br 141
(br 118
(k 7 5 12 0xc521416e464bf274884d5225b569199184acd61e05b40af4df0510a1e424735bca144090a6b568990f993a448a8918ec5d4e4d42a6859ac3d230e647d8a5b44b249a853a067212748b1448ab404593a455a6f8290f2449950b044a8bd0fa329bd222dd420794aab49114a50addbad9)
(k 8 5 12 0x54c4e917470ba5151d3dcd44e917192561bd16b7226476969383da244c8932c9f444844d06021cd538e9ad6ed924e112c912a6313b0f73587d4ce643cc909164c9c854ebf47e8895b824d5a735a8489f456992731fa9d42c244292a47535358a123a6ba28851024753ead286ba1ba2853b3513a51d3e45c7672162c5062a766ea10690c5a59ad5a27542b50a15ab76123242b70d9aa7492893214e61ed3add06998880a04545025e50ac935ab435a9221eb598a55fae110d3145ebf5f204aa757a4e58b478e88fa4cbd11d45b643092b4f89512a9f245261229512287a9d0217a56d1440a466ac108158852c74916c88786b48a549b92626e4748ab5826f8291d23b1530542204bd12728e4750fa99cd124151d48b1417e3a1263fc74475f327628a4c5d1d8aa743888bc547ca2f2d0714ddc2244cb35bca1592e9))
(br 114
(k 8 5 13 0x54c4398c3e915349532233b4f9325b1323a44cdeac54487f31441b250a23a9da7e2a7b123878dd1db0f3d8b548c48cb5246dd38cd459427e6b4780c6458b1696374b29d3193145a9bb331193a63a4fc3e760c51bb158ea0b5305ac5d4e7b18a325d25749f87cee6e731424ad9219d2b5a8e91150e42b5d29f8c90f7e96c5a889389397e9ed06105608b1318a13b6334b2323b64a4666b0f2469584ed6a284c73512d9aa0a2d4e319a59354644156a7387d14d68118a325d23f498bb47e8fd64cbc8b9da1cc88ba6769f2563b6966cc74b6264b13b4628c543d42c9088a056a195113b4814ad92a71d2474857ea0cf69d)
(k 8 5 13 0x96ca43ebe47cc044dcb1a089d7c89d94cac9689bade5650e971d1274092d80a3a49e570525a2dd22455378e883252106b748e572d409274ea842da8649c2de56d99481fa992293e6b21e10745a5d4ce624f2b0a120cf6b14e81ee6a6c92584d2c8c9377ecec4991227d0649c4fbf46c87aa0cf6b13e8378c72750a75f2dd11d4569611d6ca2b4b3d89ac25151f294cce760b196a522763a25ab184bd49aa7652c9d8ec55421428ed4c49ea620522d913e2f452a45276ccae0a23a9d4ed924a413afdad9ec82a3a13b1d4a6b64a462c165753098a7df20de4e84e6fe73b29398abf43d8c13c94a455929f8ecee1ee90a1a9a764ec18cd68187853d4d19143a58466a74b8a881252ad939ac10733456322456e7b6c86290ac910b0f10f325026b1921cd5d2ff1587cedfaed))))))))))
(br 101
(br 127
(br 120
(br 118
(br 74
(br 79
(k 8 5 12 0x125232555392af318dd74dd28e3f9120863ec1e168309fc74219471ddf3159b8dd07ec74b6f9439215591d10b8e96c374558e9fd214c8b727f794841e66e7e9bb1f1323c821cce898ecc6ba065b9889264b60fb3705b21cc4c35716f2128e2dd131b0fe90ab2263158c91f1fc898dd2e53131ba376622ac3b98c37a736f2fead95c93c2c318dd2ba8413d489d6160c287224aa6b3389ebf410a6398a42996a8431f2fd4a42b8910af378ea26dd0aa0919aca4d685c1cfa132b90b92da6c475724765f3942c4a507a59ab191351ab39abbf63f23)
(br 91
(k 8 5 11 0x16cdd0ff071f228d7cb395d2463e83d2c52c3fcde0e6ecec474fe174b399494d2c8eaad2226e79233390a12489496cc31d6ed0c8f9433e5161ac5c94b264dd8f9941fc98c7e6e2631fa59e55a4a49923e1fd42f911fa5a7e1d5568923e224a13fb763b1323a9da161126ed0c4749dcc48aacd4e3611d31a86961fc43c2c7c8d243225222326aa2a1acb1c54a244cec1ac3f87ccd4d7552886b44c6dfa0f2512264283)
(br 85
(k 7 5 10 0xd90ee9b1b21d41ad06513c92741d221ba63e0f1b1998c58c83c6dfa21c8f8fd43d8d221b24d9fb239cbe4a19219191950d231139f90731d1cea4843ba470741841cfc9ea4e8390ca1a25230b1ba1f2811358f98eae42c3762747216a390bad9567e59ca39357e89a9d6173f1ba7c97e554390b274858c64910242c926726a3e5022fd1344bf5213b9192376327f4348e4f1d)
(k 8 5 10 0xcf3912457672fd0837e87e8ad3fcee33072a22a6637e8fd236732ea5d5fb1311b9c8ad8994452d5a46e7263af85698c1ad06910e6899fc3c92246506fd9dbe47e906244c61fcad20e322263fc65ba47c7ea0c22dfa07ecfe7b473fc4df28721637515a1a420ee1dc3bdd439c1cc6491193e4a1ce4b63c9fc98a4e0fb373f935263158595d9cb64ea1536e9cc328aa87055838f26328650cde1f2553c9fc0de559485d1bcaa9e662d92261e6622633b8ac855a99))))
(br 72
(br 137
(br 91
(k 6 5 9 0x891aa792ac52ca6a1050c5450cfe6e55c2c55929356962151213e27cca430891ee8b63132a1d2cab8a9151e4284fe1850ed514b2973d50a15f31f)
(k 8 5 12 0x908fda09210f94da420f66f286334d06e9f26f2a9370f66f286333dbaa1416729808ad1949ea1e3a1fd3729c6e83ba6498b2687574d89b856a1e7e770852b68f317ed144284fa242ae62b927e4de9a77338b91d43bb0ca6aacfa29a7d04c9f4ea29d43612c2a9abb31858b32ac5694d4c50a3b0ad9899e32224a3d35291367e8219953a4a49fa973142b249f8ddb3aac5987d1bc32a1d7252c4fe166f21631acc378b67b3ba6687150b38c87ec1c508a17ed1c0c75f1bc4db250a1bd5b851d8c90ee285419e87747d9227572fd464ce10ac313242a9c9fa1c4cb7461a2423a99136c9abc8c4483fd9e7eaba1c944c54e47d317e9318590b0ef3f0de1be16992624c5fb0722a7ebe48630c8709f3fa6dba1dc9d93d3fbf4264de4754d3e8f926f3f9e93123a1049e8e67e771ec2cf6d5))
(br 89
(k 6 5 8 0x5b29c6489953a148c91d32686232858588589b94319b1a167a8706961865237294f9250ba5b13e2dc650b4c84cc2ca0a47632b50f21)
(br 161
(k 7 5 11 0x64a149390b619d48c9560ea9398d32dd14b19eae7b29627e990a598d32dd53844b0c8c8b608e636ea664e0c6431bb4b091a65bb27296419350ea94d2d3f3d87544adcbb2f11f26f4b3a831ab4319d56e1ec55a0c3aa3680b0d12296938a78da2a6311622aa1319d493b549394e996e9e47e89d23ed513a3c86b10b3d50cd49390a3d91d2d31523b276ab74c60c66b0d54dc899fc2d0687)
(k 8 5 15 0xb726e47c648b716ed53ccde767b26e4d49ac544d6b3194c8651f43e9741f5aa329e636dd0434c4839f44c66ad58a87b214ab8c8dd16e2de02898d85b93b21e4e770ab16f1906ad550f079fd8c9ed4e16830b79087f07d3f8695398c5091e750ab3f96e893c827f19232324eb15978779090c3aa028985b0c809014c66a4c64e1d4991329f02acd60e7b8c9272631943835ae49aa7f0b0404ee6b4f9014da4e26b018589f8cd346e8fa202654e9798c8ab90e1641d1916ca6b764e4e51949c7b0ee4e51949cc63d94cf21bc585699a9f4ba990c68f84e9aca5c7c22e9a9980a1e5e09dcd6ae7749c478ad132853dc66421fa1ad332515b2863246dfa535633f66aa29d41549f1fac93389980a148fa8a7d07b3c83dc2cc25386ea9d2735b567b23))))
(br 76
(br 144
(k 7 5 11 0x46c47d12454c64667f0b23a2d9370b70b3d882a3b790b68914e7b39d4c2de1623a5b3b851d3f1916f0b13a42c9f428fa7721885c550116e85b245b8b785a7d12214a3a0256c6429b1550c2cf7130ae538a7859311316aab63210b5729d272767b4144591d27263b3cd60323042d8e4627e362143548f95d0e5643dd5c9d9bab44390a9f8c85722a6f11537d5c42a8616b3)
(br 137
(k 8 5 13 0xef47166570552167e15e8e6b07b6ac2c7ca0ab721624a9ba7a55b8814f4bb3a6d92404b8a3a6b07b9ea3a4bd375362b0b22a0fb158e8ee9bab96c8a915378b94f4948949f62b374f8ab22a7d06b6aa0a64d192531b8aa7c4554337ab45590b3e8f241d5a0f34b129aeaad3f57a3842ca49fcf6022a33f2969fb544393d13aaba193f07add6a9373e45b8439f6a2b913a1d4a5d0cba778ad5e3a7f10b8aa3a0f242cdf3156b6427d01428a9d1d0110f1d202988878ecfcfa4a45690f1d27e474893bc06864743f9dc1ecf2a727a364793bd5d361fc3cc7c52cd6475073a85732497c050a472ad6f45)
(br 145
(k 7 5 13 0x1f435516550556aa7c829158fa4ac91353c86f174439272a94c438ba428753c98e5e40498a6b27829350ee0ca75319e48ca3e27c3e9e5aa2328fc7427e3f392ce8fc066a26d1992cbc50d922e60254c0f66b013ec14b7570b0a732f4153e47e3a47482c1e4e14e794dd1449d3e454454fa9f3c8a8c7447e3b451358fc565e4d67a1f60ad9)
(k 8 5 13 0x12717f1905d458f2232f937ab41fe2a26cf6c924e4547b475b29ec2c4d60e4740ff553bc651f20f054f4ba20e6f20e2b5f2acc7c24ac14f9a49e869a5ab3310dd8f8c9839f4f31b2326a9b24f482a7a5b1f283b66364653f053c667f3d8593120e1ee63154644643dcc55b1f192354eaa29b22173f35cf41ed921ed5b05a99cc8c82b6335798849d7f1d2161d63b016083567b1b26a10b0134c642e927438939d5b21f421e4e65a2c75ba1e48fa62d909bb66c68292f59e96ad127a981ed7f538fb24a99538fc762a23b4523a9ccd43d9278e91985cfc2c9276a88ca9d1f3d849dbad51ecf34b05b3a90a43842a1cf6174ab9d480a15bb3d101574f626e56c7ea70539d0c9ba3a4648cc2d45216408c94283eab48537a8a2d9ae7a27e0ab3))))
(br 78
(br 144
(k 7 5 11 0x464afd948ca3e325199fa971513f44d311f4f607b9fc4d0ed5059c7e3627e8713e55a249b8983b67056d34f64a58645556a10795688315a793d8fd1fad523e224ee7b6487d1931555cec9d851324f632459087186ab28a24aa0633ca72510f693b266325)
(br 137
(k 8 5 12 0x751953e27dfa8523e3269a153a38ba3c9d43ba3aab1560f2759b8899488542cfa9f3f891a148eaac54541918a727f434766e4ee3ec90850b6870f27d2ca7dfb1511d29a98c65024743ac650e262c926319b4843cdca0a3e27e325063a51ca396663572631b0e6438871f50b3f7e88e8ee51d1d13e43cfcb3191478c8ee3e9e4fed523a2251d4d83c9ec8eaac55a4648cee9d91da08859fb244fcab33a7dfa1dd1d0869f1311731b4fe3a5b02ca7d1d3baacff25)
(k 8 5 12 0x3bc8c6b0f6204c64653f1f0836193ed91aa8f89f0eac31bab6b5632232a3a866330e2a7f1021d4aa354449aa2e4634fd54a69439489b92b24ba1022629f3269b230f6c3ab883b543b8449753e830816ad0c46cf250d299394b9bb0cfe26b2326a46539233353ab0db32f093c2d0641dfa1478cb7410cc70b618891ba24efd4198c449dd561252aa2483b6502bf0d547dfa41d3f858fd112233639ac2d062967726e6e87fa5cfc8586ec65b2225357ea0c8a9ba474dd2c91d1faa5c559263a1892c04c926ad91198a89f9a91fab829e33356cd2e4687)))
(br 80
(br 58
(k 8 5 11 0x1191ab4b13f41cf66b1fc4565e4fc6c9ee330b073216872392f1fa7b4188320a4f616fd618830f27f6aab492a4e42c4387921d06d5216c30d5438ab35617139f82fd1ed917e85bf417a16ab31d1c205866087d4482245b61cbc8ccf6160ce691053eb646c87d1a67afd24e47d054d8d94f5fb4591840a16516e25b13752e8a4a4fa4a5192331ba39fca8937a2937a6931a388c94c8dcc6fe0ff2528f3113f98cdea626ea38967afd89a7c4395910e9f569511f2bf7e892d14354ba3fcbc2249e1125da993f3e49f9f3459ec4c6c91e7c8c344afc7a2165b11343bf4899fd82365131312d9b23e53e05b1cc9f899fd0b9fa1cc31d)
(k 8 5 14 0x7e9ac8a8d93f44565f0b1fe0e7d24218e2a0c3075583c8d663428790f73b14b23a1dab4706b3f50e1fa873281ee5249119598b72ce532113682a24318c38d86f063b1cde261fb455c646570812268741422814e971343a0b71209fd0a06b8995c41c2c4186b899562ce0b47021e16b32164f5fb238f87c8f997c552189e443390709b8fc8e0b7727a10ab30d3133f889cdd361bb2393ca4fa9f08710eb38c84391359c64ca30c7caac43a0c9194789aee176529f3ec742168ea33139ba7a12f8aa430b4643f9ba60c9e9a26f1311d32c6448647279483f50279828855143da5321085af87b41d2735a0afd6181e4fe909ec3ca044d8fe0e67f40cec20c59a04921ac3e9e4fe26e7b9098daa0c6484f6831f2855b8a48fefd28a8c919938a299cd72312715d0a4bc9b8f25d8ac2c3d87f3c8f942adc2ce323747f3cb550ead))
(br 86
(k 8 5 12 0x3e47e9ec93891d0dfa750fe20b437ea043f889a1c920d64940b54414ca1b261a684c626d59b8fd1fc9390b0b2fd32c8d0e414d921661419050650af234396448e0f2713d3a84920d0f0b3e8227292cc9249c5b8fb0564984326261fa11e46571d50e594283ac2c3590b5988ccdc859be267f06b1962648c4dccb1343891d160afd4088cd2c3fb0c7eb043a8359d58641c2c1058fade964841fc8b2ccc47e8fd18cb31f2167d9bc4c909b2374458d9b89713ad6e4e48515858870ca67145829ac4191f339d5fb233ca7c165aa0f6c98284f9847c9927d204ba20d133c8f92364fc8c3a96e48d1b64c4c27cf228b1f2aea9c8d93057e83d90b3a9e420c33c8cea9f6c82891f3db241653e2767b649f45b8b70ff4b3d9e6429b)
(k 7 5 10 0x751053a936ab24e0774de26fd42c85c04ea9f1393f826e961669bc94ca414de7f4fa1442c85c4d3e47d0b03c99d3e9b2d889aac9aa7db221d0510531c7c166878592320c8ac2db220c82acc21d6641d070b217133f83fa47050875993d91c7c5590e4c445cf60b137ea7cfab9)))))))
(br 106
(br 78
(br 67
(k 8 5 11 0x2b45f88fab6a6731318c9fa8327f0b1fa3f8fd4192f474c74311d31a161646b7e898d2e3313256a5a2a26ead85890c2c8ad2c95afc7e82fe77192ad8ce60fefd03fd36b298c64a6d2e264ac455fa8c879466167521232480c4cfe20dfb3b28c1c47e2a20cfd298830f2ad0a24ccc632193151fa5311d20f1f5a933192a81e5425b075538d650d2cfe7b23247c1e63f27488790aca3327a9c7dfa4044648cbf6a71f959192d48abf49a87f84dec4668e83084cdd5a10193c244cac7154898e8618c272533cbf4358999892b80c6626dd)
(br 61
(k 8 5 12 0x1dd2319248dfa494538a24ccd61f630ee43d4f4b10f167639b92b10a1fd233724648c7cce4ad372471f2468a848cee3f07a59e441e4a43d1d9b97126307b789f21eb316a77a3826632770711de334741e0224707286509661ea859fcdc8c9de1632443d15a5a84a594b509ad4e1fa59cdc5a9533f99ca9966a78fc4c91a3e1c54e47e6e44d0f1366710a35a9ca229c4c6330b233130f255d5baca8448a5725a681fd5b370acc65064dd92779d85b1ac7aa0e794cc8416d321327705b9f89987a9c9591d4242da667f37858a72663ee9)
(br 76
(k 8 5 12 0x464731dc398ee2dc84e90e243c9ea4f153195d0fa1f4c713226dd3bafc1dc7d2d87d47cc60fe631cc89a470f20ef52884f85315cee712860ee5b899fc0d535938ee6301dcc70f26e9fa89231509f3e84f8726348c7dba0fa92c8431a8e1de170f599e44794e27ca70fb23071538633b82d9dd3e438a8bf13e5b0a7a1c3c3b93b9a90c6193e29c50d5197d9c3e92f3bcd61e16523236e83ec8c3e8f51147ac9cf30f0a727e1e5b5992727c97901899fc8f9698a931858a5c8c92b0e6a9123e26a9192c860e6b)
(br 79
(k 8 5 12 0x12b44cdd07f929239a846523ab9ba7712f9292fa8c1cc74d1558ca4e7516620c813741067759d1c92c1e32484374ee839e66a43c879221e66b2393cec496ce5992f233378983e90c9093789acc0fe6b51c1fdfb13b39469a122839ac6e9374f5fa48e4f6713d7ecc4ea324b316f7e931878434898c1f4b33c9fc44e96192fd49d226b21e2cc779e90f10f98c665e2627790a0e77152266e937599074dc272dd7ec4cabc8cea167371199b92afd0fd49dba91122919ac44cb39b9fe771f)
(k 8 5 12 0x1662a2d90c898833c9193f49e106fd9594424441e5e9398c48cae023f423e327edc62add0fd8fa7a4069a23c6b0bf44d2228e6bae9dc89cfc8f94d8493b989462a49c85a0c3f506bf2167e8fda6b0c1dc7f2198e0ec926e11f3cbf5362d54e3f5251318c835c249a9f43590c85a447f80d342fce646448c0506404912628fbf4c73b8381fe8e43d1f318214ef0f7a9e4858770b66b24a8f9e4fe4fd010b64310131a1633130424c70f85ba56681)))))
(br 83
(br 86
(k 7 5 9 0x3fa043186340a443890221ea9205164cc140c66f3f83298c7f2a85120e9ea051618c858c68110b154de4bc21c54ca99489ac0e26f3f90b27af91f30f24483995029527a1f24949e162029eb743aa03191f24ac2ce60e73f13d37c66260fe1c56a7b1014c88ea649131b768687)
(br 110
(k 7 5 9 0x808ea42a642476787922232993acf40ca692444da1532bf11d3a80de735495948d0b0f0f52487f1192498e1e759ea5493899133015986149c594048a86f52c4e91318732cc8cbf41fb1f50954a89279e8348aa918098e5687)
(k 8 5 12 0x1427b0509ed163e52a204598218a95992cde854cc3cc915212b0f2d64623e35a643f8c6a13d84952350d14466261326f1428587cc5f27515222c99358a94d50b4852a1d499063489514c90e2a17e8ac3c0c3131ea2aa10d6a905b22b0f5f86b5486b10e612a5427511e454438b542b53d91510f210993592143a84264d6a911643ad5671d09b3487b4381173d64c143aa1d0207b87a1449d16359d5522149e8633290a7b033cf62682a048c9152ca1c58d0e21c6a4144290f2b08789cfcf6755088f9d44c49cc7cea43c98c4c31c7c859ebe48983191b9ec4e9a4f54343c552223e75037d8e7a1bcea1231343be52afd)))
(br 128
(k 8 5 13 0x6e9053e9d49d949486462368324323b3a3e10e21ce240acd1f8c8dd1024ee1eb321e40c8e4e2ae8fc146e9e49387b3c9fd36ad1ba848873f83d9021ecc679286870c60ef0b3d8772170740909439ad5a912161ed1920f0b3b82dc9e0a20e7b11e4db74f21158e895c9dbac35f90b073abdfc619ba3d8b39bd673d063a589ea431306f2a8ad1be7b5759a1c3e9221f50a1227dab93b1ba42cd44288559d1e3210a7b0a89f4f242acc4f52143d6747859dc5363255c246b2122633b9f66b0715a273612a8568fa550c64f8913b90e2a282a2ab60e21e7d15990a3ead16d660ef0f0fa910c3489c448d22244fb356ec9cd60793b87d43c5449d0edd1ba0aaad439cc4d62a49c9389c9f4ef1b6e86e9dcd6c309fa1e863742dc1c26d07374fa793bc4cfe99)
(br 133
(k 8 5 13 0x1075311eb320e9389b1863d9e4e99f88f59d342ccf623a7b0f6b54d8834a94441c9e93989be4839ed221ad0f11e815093744c56c1d2a6308fbe6262ce3a23e5713759c9d5a15af94a8ad49d228723a25eada691da8843ab4123139fa1ef99e84f4aaad41c1bd5a8ec4e2a9912a4c8998a84dcc55a44c2271f7c89591ce43491b7c85092b7d898871227b2a454a56b3317e91317e286273924f31136184989a542245154c9f4424f2438875aab69a2449909589944285064e4a6a2a53673571321dd373f8993943d7e7b8e81f4b6938798da6c9fa567ea54226774d93f23a1f46bb189b9fa449fa642648f9fc64871512b48e7248e2a4748e9198ad4eae4ae1e14337091264fa771375091e7926242a1e7e7b077a3898843c4d2afd050cde26919f92b8789113f8792a56c651fabbe67a75)
(k 8 5 13 0x464c323e8e98c324b39e859cf69a6b25e2b4a1246961f4ada68c3142833a9e427cb38fc1454843648513c8a4a3347097ab64a6ba689b11eb382d0c4781ad52434f8834bc8fd741ae9a1ee6ead2961fa51418e6c9a987320aa490c55e6e87adc879ee8643c415429f59cec208a91fa35be5421e5190693c86913d1dceb1d2eaa43493e35a85162844666ead07b3ac753647c22cde474b64fe6e1740fe8f493e67a18ceefd08643e7651e9b4348c4c5988991345966320ad8c9648e9a40eb19568569fb13a3be5420f99ebf449d435698d228713623c916e88cc4c89c7c6ed0d5a1139baee632b456d1c89c3cfa3741e49a2e293c1caaad1133b8ad2a29f839f4d61f4730918e8ad39d0c4f63a01a954dead8cc4d0e99)))))
(br 110
(br 76
(br 138
(k 8 5 13 0x3f9dc4ad15432864064648e7f270a1c4c22e866b3fb0c49435c7e461fe260e65d5683a8695490a6b10a8780adc3f9860ff2f30d5a2972309d2d9450bb3751c5bd2cff134f93f2623fade1f2910149e46a186cc8ca18eb01246a1c3d6e2331b50c269b21693ad0cd73d13148880ade4610f2e9fc5b9ae872f1434c4ea43cc6bf61cd49193fa18b3c4c358fe753b85383ad0db335127a18a9d0e2622d13359fd861531321f4315248c194634791743116a93592b5b06ba28872867322db31f1860ea9506931a84aba18ab899fd6f1d)
(k 8 5 12 0x13e3f927879acbf0d63d84d4eef5928f53faac8e8635f87f4d45666b0f10b190c6bf23a21632919ae7aa70fe50c4ec1d5651491c756f1f1ea0fef54e88ca4e913a8a0c6c3f9412b443cd6759e843c744291da2a1f3d31d0c2165e0f33587c8c1ad0f1567f7a83c9fc55894cbf066b47e8b135b82fc77abc6c5b8b73ba564bca749e874521e2467728b2f5bbd44665e43e465f849c9a9cc3d193ccd5870107ace6361f46517e7a9d53da089b1374d9d41d636f5988a188db0d433ad5449e4689d144e9274fbd65216e4b49c8fa627a8c348c6c4bc28701979d56e2861fd51809e43d91629d4331afc919ad870f9a8f52862a7435f85fa3e6a1e9d4359435f835d164e51c5728a50e6a97a3ce243ca9d0c47d6c44825d4d0e12fa1a1e6b1f5b9963ad9))
(k 8 5 12 0x2d9c420d0e4dad45564e26e9a25e599283bafc3fc4ce29d0f626d1212b89a1cfe4e5b2a111f44c69124e24ac7ace5b29513644c124d69186589a7d5a031d0e5e89c5497a2650d5553662d95091321e894aadc6c8a143e7a2148cab43fa74a1898bd9c4bd98c41cad7ec30a9808a924ea18a889112915a91f4a91307f50ad41c63e955b94304f5a9c484913438c126c488ee7144c54077a3a1d6b0110e26c872572750b643884064e9f568d90d72750b0c438898b29f5687f253431131f08f11e6ba182790743438890c28789b65422864a513154aadceb1d07f226fd438fd0917ec4d3e0674ac7448d2a9f5b84d61e5f88cbf6473d5391d07527a957e83ba566b230fd438875a91f272770451d5fb134aaac1d5fac3047d0e895aaddb2f9))
(br 108
(k 8 5 13 0x1053f427d3247c9595323828e921c8f86991c15fa89095a243da067a1068f8ead44c826b0f3ba66624e421e7259e528107b3ba664607ba1c8c43e7b2b2471f7e93f21e3a506899dc50835cd4ee7b16a50c3b9adeb2307b3ba649390e099359dcf6758ea74224819e91f17434a6caa90244d1f2e889a0512a18e90744c8988739cc426e8648c9b8986510ea120cf71d039d2c39d340ba574590c989462a9956adc415293b838c153e0e66510b8396c32847492a92d9dc9f4c891c4c9aa0451cf617f399492f14f3f1372e8a735c8c0d70f3dcd43d8bf4f4e3294093521652e3a1ac3c9ee6b0f10b839d532f54eb0c9e8ee2cf1f4392b0ee47eb221c2190e5d9ec8d3e21c0ff138eadd6a23b2b115255fb230a105d48a3b1f8aadd5af9)
(k 7 5 13 0x13105baad2afd11364ad412a810b35ab25fa2544d84a50ab348b24997a81dd562dd0e2ac5ba1c2627755cd50215d0df390e69b9d8691dd56b564bf45582aec644dfab74a87d07d9487755ad5920b38ec3d32f544c2c7e887d0c7a9c50b24427b0508f9a6868744bf592a71fa3f4993b87a8ee4cd1cf621c27cab85a3efd136242958ab9fc2d1f7e9ed929d)))))
(br 108
(br 118
(br 147
(br 65
(k 8 5 12 0x23a9ed0ca5d3490ce413b4d2873936c342169d868b3c1c956195313a4abf49b58afc1d69a225d2254a5cde0ea10e9143569d6aa09ba193e90ab62a27c485562e53f150d60fd43ae49d9d269589b52b1920e2ac83ac4fe16295b787486b3aa253e3a443a9b15a3c1412b1928f3d8d89f284a8a3295a186b09d0c29531b0c82a7c9aa0a4a9769a0ab61afc8c9196193e9509d3292ab19c88ea848b91527b19a1a7d5add09f82a4285894b748c9bb3d0b18cc867216e244a122f47a5c6446448c7498d1e96091359a67add5690b13faa831adeba10f4745d4db48319ae362975316eb19dc64b7843a3c15d2a5)
(br 145
(k 8 5 11 0x13291052a863a48a043e95642c4895a25f0b20a573aa64c69b09512ac32a218cea995f8910ea95272b10759c8ad224ae0c29531a943a9494e456a732f1231d31a65ba42c44a171d559dc50a722725b5282854f3f09d58bf416d17358b122e5f8654e5529860cd4569395463add1452c92f122ad265baa531a1c44844a5446696829d5560aa9521c9ca244ea721dd32750872967735aac0ab31544ee5453d179e4544534ee9c96caf6f6e90d1fa5d0c635d6c90c2d429f)
(br 97
(k 7 5 11 0x4153120b19050c7e0a22448a627d6ed2c8c87f27e3eab21a475d221b37485561d44a9dd7f0b11552827e3eb722a4552a1228ca95d2639b89d2543f90d4fa6f4d6e831a75192531d036bf51e3753a47c774a9d57e04a9d5ba4f54b190c1409230d12b1f27a23d627f558a6b7414ab7a0a260b43)
(k 8 5 13 0x2b33b2fc29e978f0c14f8754dc4766e9907560a7c47d1e3e874c7502a550823e6d478ee755f8a50f2ad17e8cce49c8954e6624bd6e232954154b1b6e88bc74568e92b542b712156a0a2b51d6ea64828b13a63a5691d415baa539d4c2ac86233659c82b696a127c4896727d2aab0a1a5854cea94c757e82a662a0eaa120a1d57e9923aab608a74dc2cdcc3a8ee8eaad4a2954117e52cbc16683390475fc748aa5e91047a64912e8b735850a7d2a7f1055286917f2f0b65fc74914c93713a474f9f4a38ae5b93714798e4d3e792821a52222a994dc4e62f934f82de322dc9f8ad2c29ece27e33375687d142b715aa50a5a29498a89136a663a876e8bf0a5408dd4aaac2ae0a5f85f9bb599c9d4564b114ae99b97e233175583aa84b12949e8ea996ec74a5a6e26f1d4f411543d048bc74c74b6eab4e743))))
(br 138
(br 140
(k 7 5 10 0xf64f88798a8442cf22868720d4210edd28410d7221ca1979d53ead1430db050ee4fdfa874194d4e4a3a0d862273f14329b3fa3a0c50d3b1d4c339558670b991830a0c3cb7686752853e952764a5422ac5b8ec2ad2a10e83568ad0b79495a612ed0e963f43fadc5b8b99faae269124222c951169f25e9104f9a60a90a0c8e48443a864ee426504a9de7e1de42ab9c88727e912862450e90a0d5aa5)
(br 161
(k 8 5 14 0x149227291298e88eac6b75723e538633fd2c9495389cfc94885a655a226995063a26c44a2d1b2bc8c5056e1cc7f43835d0450a629489991877a0c741de83478984cc4d4a47d23083328f20b18fce6464dc9f07931d9e82b92369ca2652d133a9dd2aab1364754218c7742d2a1577ec744c4893aa558626c41a55622ae58d5751e2611dab95d171dc52e3a4f319d532bf282157134bed2132a709f4c89f56923699b9138d84cab445ca74c92a35a584f99c58891a2d32276b18d95c4ca9d3623c9527c2553f2914e1628b27d539ba642e8a158aac588962b456932631ced2873f89f1e4474baa114954c9792e3a52d3e99089a66c62850e41875262791427f142879bab56edd26e2c67ba4831d05565290651d53075b194b172a3d8e6ea0c7d3f05)
(k 8 5 13 0x5682da66375306f2acee2663a2855b1320a157398f82655add122ab8983fc4c89aac56cc39893709bab663539d93107f9bab626dd13f05b6adc449322ac8fa65224bc912640aea191cdc6e8995f86729a97a7e470d2722a7058d89117e9920a559329b91c7c30ca9c754251c506c68d99d2251c0ef37a3afd33133a9570515bc4c3c9174cc8c8da6e48e5e4dd2927ea5ade26dd568912373120a2ac4fc16360b943d8c3ca6e471f067559314c9533992256c4d2b351059d9494151b1539a8951624aafe73238f858afc55cb19b821ca2adb48b1276b7a9a843b8914aaae26fd10e89852626732273f9b89f921abc4c2263ad5cef2322644e7f37558991074cd4d7f0b)))
(br 144
(k 7 5 9 0x4fc9ea3e4fe260ff139baac4e9134da16bf0a53053f0508593158a55062845689e9d3d8ad1639ca0d3f1562b516479390e74741c6d4b190a58c89b0bfabd763a2c44a8a556c650b309350ab528a598c667323)
(br 126
(k 7 5 11 0x9123250d234fa54ad2268e92328691a56333f15a8c889afc55cde3a45c8cb0c588226629d5585f8bfa99d5431d27aadab851e2735083d566319107058d9cc255d245ca1c7c9fa77191552329558a7b235593113a4a87a0673e9129d15c8c47e162749591d8d7f39)
(br 156
(k 6 5 11 0xb70b14d93a510ce5b8e985a8e0a2774f67ea50b78fa46294b78caac266462b444a32a59e8570fa26a8c98d2250ceac306133a2eab15a994a89b2469514598a0c3e94b1d0959ac6562dd)
(k 8 5 12 0x42d2909b899554a82c556162835bd5662dd0dd106b794c1451eaa48c5b9e95716f2f0ee4f94e9a1d33141852a5f4d0589d26d41d567f191f244c56cc49ea26264898ad9ed5e631d6e850cd4838293d0b756cc5358c9170f989cd445874cc6a64d68e8327a106a58cab6de7311d27b4723ab7035cc63a8bc8d562dd47135a695a5344d4e6ad5b83b9d497d45eb3122622e954192f29420c8bb1add5b291512629928e97cd4ba2648baac4c841cf6b6b735883265631d6e8ab26d3516e8393541e8e8326a8ba7a8fa0e9f82841883319a4b12dc3a54a5693e3b147418a55694483852a7d5a29aa5a39071d5470a283a0c5baaeab3f14e2b5476ecd6334b))))))
(br 122
(br 110
(br 147
(k 8 5 11 0xa90873689fcbcfa1b4a225e7508797d6cca9922e23d2a2463a112950949c52a7582835c741ae3a0d68f3a8fe4543fc74e74304f9127735c8d32ab13d4492f43857399060d74311d44cf44395d298872fad84e5126b086771128292a7310528a0d522968ea0b5320a23b4b43c8c5a8611d448976c208f2b9d533730954152fa987325e7da18ecc6a50ea949551f4989fa254bb539591d58c8ea0b531fa98cad0612b651659887f9ecac4a5418ac7445eb64ac35c5c8ea533f9e9172527182a0e860b2cc4d70f13215d361ac288f2994f9f42da3a870abaa85d2cb3113f29ada0e46b1)
(br 141
(k 8 5 12 0x4d5f20779abe438ca4ea9527454adc978774a8918e88f2a4a3a560a07735a55f2ab09ec74f98093544cea4762e4544a4e7170bf9c8eb35618a288f978289ac893692c4bc9889497ca62a4bd05369d56e9913a2de6144c47cbc266ea29a9ca247a6b5b91d04f557758e86f18c4491eb7979ac8289ea3c7a2248f978674a95d52a52a2266621c489aa44788f297939e9ce6a0a7988b27f22c27499aa822d8767989f656094aa27d4d873479c41ce92998e8154ee1dd561325b5bd2c2dc9673117a18a4923a1a663b153a83b96e4a60e7f11d8b83aa3d6e4a60e6b05d33833b0c6f3fd1d06b1)
(k 8 5 12 0x2749e83acd5f295152b70953a9529f0e6576724bc4752f479844f52f9ca256e0de256bf3954a944a8e22a2712a4959ce6a545758e92b45c5494b45e476198ac42866b8e89a9dcbf1479ac4eba1f43e8da6b122a55493d0b1adc751312a3f8959ccace69912b89a2e5452398bf448830d0e5213e1d626b71173a89f1d56e15c6b2ac97898cbc25a1eb61f4ab3fade3a27e4b94d0d324748eca426c2ba7cfa4c89f7ec8c2e82acfe5d9889911e1fcfa2a4cb498e8952c67523a3ba08bf45c8ba0c4be7e4b94d0d6315)))
(br 130
(k 8 5 11 0x2873d95da44be3ac112f15d3ea7e7a1533553c8c3e8b55b89b2021f5527726eb0d7d3591c8428e918749bd5152aa497959a3a524bea34b8e94712b54cbd35a684c9f4b512a0de7d548b70da953594f230834088911e475566b5b889099379066d54a967b1b16a22f430b5a1d45560e67f6088313225506b18390127a20cfa9f12aa79189590fa194e4050e63143a392312397a3b4335aac2473d41c21f2f43358a9a3a0d4b27)
(br 90
(k 8 5 12 0x10e9cc8c43a3c2ce9d91ca40fe773c91e4abe421d1220cf940adc2865d8a91b7c89b484f613b65aa89ecc45b8a5abe512ace32149e5648c91c8449e561cc2ec54eeab1439e92a49d3b178789d0814790710739c2d3a5d08387a2a14ba8a760e919c63ab11024bc95ba4304e6a7479011074b4388b18c8323a8927e3a5124303b2c859478e94495d6e1ec7706324f2974a0c74a241b5297490f97a3c20e7e93a1e16a5)
(br 85
(k 8 5 13 0x874d48b91787d04358749ce1e991273a83da0c896191b22f0f16222f371630f28da4589e40ce359ce1e45e4f41a1cc421c319de9621d0f9c93917f57143a5c5c13f1d2c4cf272189c99c3b95723b1b278871de73353f445d621dd32a906340962204b1b784ca72772c61e08e8121c8e9b4eb273589b0c73726e87da48da1e43c992ae369d672770869367597c9e172301ce4e4c9747e9d6820552ea65121153ad04da06b39a2b3d7ca548b9131bc3b9ae1e2753d9088eba52102e9ec734490c1122247b1d11e4c9b4ee11d8da04899e9ad6e07787ba47511d0de256466b3b9943a51243cf769549131d23a6363523a5765e5363648c4c5498eba61e778584192f4ae8e4313d0893bcbc2a5131d918a0c551d59c8ec5e866b42e4ea5)
(k 8 5 11 0x255868122e4fbe44ad3a1dc93a6249e1b61159288f6fd3a88f1529d1fa958bac45b927958e93b93d0ee9d06ba0a543a68e08f2735dc4c649cb13a839d04a0c9c338de4846b5b9748e93d27a18e831da1ba62ea512a1ccc113d4abe41f5f242e2a996189922e4c9441ccf69d589e43d81ed52654c9171b48f4a447a6422e8391a053a217152833907ec5539a09b42730b7ca0c455324f5f30f4a8859ec8b0ab9ecce13cae9b0ca991174190e22e8321e0e9d2420fd3ad062a7c885d04f987a5562bf)))))
(br 116
(br 82
(k 8 5 13 0x6b12794c2c16f5b12735dc4c62833d49e2f4325244421c9eb643e8e1ae6a49e564d53f27294c3e171928690a322873d879372c48cd4c43e873d9c92110f9ea3eb72bec093d87c669626a478d6c309a99d1e213434389f3e98c31853a5629ac3858bb372170f339cca9a1e4d6564d68e464d626b3785a0e4ea11221cd1209d418a923ccf370e68709fd0e1eb7888a0aa48d91f5b91b54caca0833cfc152831ad3b1787d0e7a0cf572dc2de262249fcf6870f1528d89d28650e7aa987d1c4267e13754cfeae287095b884d0e1f0b3baac27d1da188b9ac5b81ad07432da7e96156419cc1ad06a923245d525b8d92912b9e9cc25e6b9e92f4de8ea987895d3423b1f31987630811f68a9f0fa4488987ad44ed3ea990eb794358ca1d3458a8687a3a0e4f05)
(k 6 5 7 0x20c1fd3f0924ec11415591f26ac1829192322ecfd62fd10e1626543cf605d418f6b17ea74959562529a9ed622ac87b060ab5))
(br 126
(k 7 5 10 0x1232b444e6a28424841cac1de1f23aa847eaa559aac4ea0716187155914124fa9a9d422e7791a2648d359f93d2b390fa26cea4d419d6275508795692b43c41a1c4d4821424de3e41259d48790f9a86345c9ca2e7595b0c0eb139c91795aad2a73)
(k 8 5 12 0x25eb7186296bb3f20e27d3647c1cc9b3ccac2b50e95a956f4b1863b84f9de6a4f49e8fa5b16223cfeb50513fcd56e2544ac3ecc47fa5844d6c89d754ab7308830ff371c4bf26a9503eadc95cd4b6264bf2ab2b38c8c3b8b54d8a52ce3bd1e6a14a38ca452a656f139c89a8633fcdc4d83fac56e4e61a30ca59e9514e45b9fcb4a229ca9e6b2b0a74d94b3b39c3c0ea774a86b5594b4c5450fb1d58820e621cc29cb6b58e88324667a2ac5362c458a9a2632311e7f15b1fa58b19cad444c97d6cd648cb1aa939083a595b1325b9c9ae8aa55b87f187570fea3c4c3fa262b49eb70c35383fd2c6716ea18983897ec38fce48e88e97ea5d4ee630c2fe3b53b38b117e58a9e56142b7898588c6a7226b78f9ce6b1b)))))
(br 126
(br 118
(br 145
(br 156
(k 8 5 10 0xb112a21d635b1ac49eb72120e1dd073584f8f895908b1a3230d1faaa567a13f1f1064089b3c93b3ea7433a324ee4e0ce20d12514649e9558aac8ba3e1d448a150e1aaa72333f3589d10a91908a2986107553691d3544de0d029d1aa7d28a3e9174fa1562c913a2ac4e98d922e49b1561dcea9d0c63aa54862551612a8b1d46d116256cf079388fd9c43a9c30cea55aa621cab15541d25b39acc69d08fd9d5619d6241c8e9171fae883a0c7561a56c6bf)
(br 147
(k 6 5 8 0x153325670a782cc49d84fc14bf3a89f09d3ab2436a84ae26e9dc8464a2e2b4aa32464ac4db3dad88110abf1624842864315649b54f19)
(k 8 5 15 0x27c64a4490962d524221c9b64ab48e93d4fa3e23aab0dab113e58dbd1f8ca5429e6e474b92843ba6e53b267e15164cfd3b06b50835a85661f491256a2f9186112abb0d06ae2b4b909f5097e0ab48d043c8ab48d552a56be44895aa88a1c4c4eafe82c99285c8955a557550b915d5caaeab574d53b8f81b4d2a108b23e9f3cab44155a107431e53e950b1cdc53cfeda4fd729d14e55c53cde42918cc5435519508b11ec21a3f1928a42e7ef90873ea0a515f227b1f8cd8d3e1ec82b0c4fa7af90aa4f49ec149ec7d3f195685095c7713abf1430509f8f94c3ba6c4d9434f9252428cdfc6a2772559c5064a24633433b90c5891956cae2c4a1439193ba2c8c967928d51c32583925439050f98fa1e76141b3a32aed6ca2c7e6f6316250e325060f1b3068c83dc2c3b90e6b89cfc35a6e22c8e8d88fd74a2a7e87b1cf59285)))
(br 130
(k 8 5 13 0xa0c948c88fc5593370c14f86f2b2c1cdd5b3115a24ab164841d421ccfec9a9cec5689f2b51942839a24ad608aaa7c10cd261ab44666ec98ad0c60a6a1538a8b39ed263e04a87d254f2b98ad240d3538a8a159c666e10b250b9524b38ccdc26e85182ad4f68a1864dd3f358ac7e86233150ea51ede153a4c7c1b4d3198a9191928cc543ec1d0aa123e1cc39c651f83856c7c58aa7198aa56776309dc1d2a22e2df538382556307a3a0c36962c910645d6660ab4e60a3c4e83358a859a7c83b24325675f09a9fd3e4f4a164864acebe6f0e944917598b31433b28e2b6b33583a0d0b1b09f839d213f251532a759aac1e8227c27ca1a9c1e32142ad10a22d62c90ac8fe6364d4c53458d4e2a2ac8c9ae0e839d82e458992324db538cc5455992262e941a249893756b068727)
(br 140
(br 157
(k 8 5 11 0x13f4f489ab489a4458875b78b7908b10db3f41e4e5542268742be43550e53acebe0ff5709d28e8f908adabc5454e4283c9e6e284ac8a1245f27511548a14dec922a1b5623d9134893f0e6f93aaac509151ed3a27450cf4ea1ec35cf4508f6e94286b0ea7b12a8abe55626c4892a4312a98a145690a7b5b842a548dcf44293a4c52b216a83d8814e93126cdad5115144ba22b312aa692724f36a541d2a1906b24e66234a156283)
(k 8 5 13 0xd50acc75563a46aa7442ac5921571d3542e89e45daa45d0ab141cfcab853ce44284341cde7e7b15629ab910a51d2b5d54d7f1512224a91428852844f8852b4a1abc5e7a2be27e2e8574acc41d2a2b421cea4c5aaa11669ba629d10223aab3a95a95399372862ae63478a88acc49ea4498942bf1662453d22b4392a6ec94289e915a1c948a90a57464acebe28f1555cdec654c4e86f48c541dd3a1ad228527aa9853a4427b4798b550a24448cc49bd362aa122a48858e2a6b4a8952831558aae7f1327a4f46313d988b748d4ee620e9fa689096ead16e91af88a8e993885a6dcc2b2857c9675f649312c4254fe1427f36abe13d42dcc3a915289ae7eb70955b87f6196227ab70eeb136c9c3e6bf474193d08f36a440d641c556290a744891513eb1358a1a7e3e41d15a3a55571b))
(br 100
(br 137
(k 6 5 11 0x59c845989d4493f112b390dbc9d855d9c3ba86919292109da4845d255b1f1495045263e52573474382e6931f55d8c48a433f9bc545f92242e7630e424fc48acc245f23e49159c96be1498fc566e85)
(k 8 5 15 0x27e7d46c2ab279c844a448594593a766e6513b90a1417f555264e16243c9e3a0bfaac9d3b9cc1c408908ca7b3c848c1ca19430b3489ad2785a373d2fcea08ec5c7709f21dd33f0ca1dcaa35ce446d0b9393d06164474a254c55c5c8a9b10e90953087acc5dd2550591fc43955d33f39a244fe8246cb3cec9dd264e2fd3b0b19d9ae73070c31a848cee422a7270ee506cea99278bd0d7f154e88da441cd123b907938e98d91b45686e128a49d39ac92724e83a1cec17ea13990b145b3c6c5b89cd0e2f3f4181de8f0b09174c6df2244871227cc5d675f22e55e2a9388728e386a6bf45e863a4584e7390e931966f91d32785cdd0b2513daf893cee6e3069396560e6e45e7315a193908b939f250e73556195b2153b26e13e6b42e733d0a1378d59bc85671f))
(br 95
(k 7 5 9 0x2a747042a74839d41d52a776195341c9c5598222b379288ea2e3e54c9cc7c9cc5c74a3e21cab156639bc76ae524a49493c9535ca0c55915419d317149aaa2a505831d93d0c4589d428ab928d5b187cc7ca9a8454e628ad048a9622c6a616353a0d8e3b13)
(k 8 5 13 0xf951c92d8c10e27e931d98889a1c2a67389add5a22644df3539f8b107d9093b7c88b27e93470878986944d6eadb1c5418c44a0dd221681292ad9d84fac51da1c9c58e765a5590abd9d2a0f29d58ce48b91758c7c8f83ba741dd6341a2672e9a188fa6a8923e1e4e6951722e67e1f29f13e47d2ab9b1c56260ee8941c1832792d8c8381de4a793a68e20e7993b0c1630793831a2b25b1cec9e8ac8f94fd6e830c33ba2b5b928891132727e61ac60f1b13946c2c683b3c54f246d270953b9cd12254304609deaf1d1831b74d0c8e844cd4448d627f1d39a56ba0b13e8894ea7c1833f3c89f8e83aa268e778ac4e82ab))))))
(br 112
(br 88
(br 145
(k 7 5 10 0x8b13a4342c9b85ca762a3d50b42d8c868951729d9e84a8dd2e53b3dad89eab27585c9c2149d14e35aa450be61a2e64a5053f85c3c449378589ba0ca2c7d0a24a2fceb3d10785a0d532b02ac56fa26daa21c95c3c41cd6834e85cc951f23ed50dd35a1e714a92b08f92d8c53a8485a570f12b58e168342821d5335c94554869f8a9c96b30b26225c7c509ba374a9ac8dd7ccf4eb39)
(br 65
(k 8 5 13 0x12b4541ec87c15533122a5097419d054d9b43a90514734cc60e1d5050d6ab4488ad8c51e728ac3cb192b9388ac9e1ea1055c2d0f9892b1430b839398ad0487a0e8ac14da952c64ae4e49d1b24e25553071ea2555221aa985c5458e4242e4e42c1dcdaa98acdd564ac85a572713135a7685c561e9d147398951ed7e0964d53b98a248dbe43e5d21a53e2632795c2c5ca162e41aecf39a1c561e2a41be43311531582a140ef313c84ee1f315483ac953150e722d33b12b2b74393c5c355431b9e9170954f845d661a26369436a68bc9c938714e83b824a7ceb25b1cec54a4e3e64b1b11b10f0593cae8edd)
(k 8 5 13 0x10a0f6bf274958a879255ba2ae160de54d7e26e4b10e8593d42851ba10a7950a74558899e8bfa98f91ba891ea541b5ba5995893cf5470b3390959388922a8722b278b84dd5245e3f159c9078d88f2369528f272627c9ab3d95afc226d241ca9cc5524c657052364c63e4f5f20df3b22b530b212a6b8bd0e72dd3a886a1727217254ac9f93f929251399fc554ea388ba24a087aa2ed3159389512a8909525c54449e42252aab3bd0e1e73)))
(br 138
(k 8 5 13 0x1a45a750a1a9e4e0ea6b8d8f6bf16e6484893c9f11bb4a73613a89f1b40f62247ba99b6a2c982a84489124de0a324a396e8936aa447e0a2e90526cda53845a3f053a85d21c7f10626e875f93b13f4726e47e47399e9d54248d1f035c8e7b39242a948b549c9720ee1bc7b9b8509bc919ee82896489ca9d0e21c47847a825d47c478d683c2cfec9909532468baa63fcdc9095350e62a916e20cfeb982a146e847aa46ed4d1b4190f47e46122f9091aaa24aa8914e683430895fc2d0e1aca09f20d74193aaa50e7e9127e246829acef0f559053742990a8ba0c44d0d3e951ba47e4621e6b1432a4d7275594343c4e686dd4f848e3e870f2224aaa73234389ca54226d33b4fb74a0a161453e27f554494127d5242c9fa17239caac21e46869238fb267a09f54a833b21b2309d9761a8fb26429d)
(br 133
(k 8 5 11 0x2fc21cc624447d279b93f27ea949e46759ea8413ec99e8399d50ead09120e6b25639a46899088911243a8448512c97487524626d2390850c1c3bc8c93a0f393ab2431a1d7e852121671f48daa74842a0e1e41c426427b0f649e467507390a1592272e90e649e472120e49c8dd0e624f646f555a747c8f99e893a0ca1a7450d361dc98c9c7344d05561d4438ea835f8559cc1dc49ebb31449f2838783e6733d10a24f3d50a1c93a1e1ad062132721ea94eaae4695)
(k 8 5 12 0x17737464cdd0d0f24893a284a96aacc64888b26c73b1119586949422e228bb767e089374eac90954384aa1d12bf93d0c4a9413564e1d44e87b3ab25532327a5f8b315adda18bf918b327b230914ad0edd2729eafdaa2a491ab59215add02b4c669256d543d0c3a89ca85aab393873082adf5164c8c045d4ea2c92a646156a939b741d4e61536391a55121ec59b54a1aac568c626e44d4cab127a1a7d2a1e4b1a868726e9f09fa1aae7add1551d337a1b243552a0ad54d1486d4539b1c8d3b1f))))
(br 116
(br 88
(br 124
(k 7 5 10 0x12521e42d2b1433743ce65523644e6e87cc49890f28f639c9f4aba328790b16b1343e729512b4391713933c4e6e14513878470fe8cc4c89c3d6a5548f9f443d1492887a2a7d9227c772364951b8590f12a779d94415c5d0685)
(k 8 5 13 0x16a26e9545cce2563a04d92ad48ba15922573b23a5967b17879cc9a8b7a4f17228a39354221e2d64f2b11b959278bd1d2a4ec508f71742a0c03e9cd92553d53a125a9855d8e7a732ca3ece56a284a394f3b21c4f9071742820d4755a5446cee9d93d8b9654dd420ef3b45d9285236236839a88ba57659e8ab43c8d91b92a56832a64d443ce4ef13a3ad51221c439cc4aa144a89542c3c51cba254a3c9e3aa117d42b24db3f03ba4e47a8e9511e1de7685288439cc858c847a0c1cd3a875f91b43c8d88795a1f4110e57c8795cd44ae261de1e7b5a84a96a106a3a5441ad4ee89558a924e871571f21e1533994741cae4eb513e51d138793741a160b31))
(k 8 5 13 0x2049d9ec21e8650cf649c93ced1b59ad45fa0ac31054a8f96485aadc898f9474b7b1aac27d0e13f135bc1451c92a1626c94491911344b253b1f03baad1243c1cc418e6774a89c9dd3aab408790f2770ee89077898e62733720c989cd12b708793e1dd56899ca544ac3ba261e61a15f22243e5363e4b34888f2454e0834d85b93c733d839a9cdf3b0d2398eeab44ad43b819d224d4e5f20faa12887b0ef3b44a145589f1ec3b912ab9fa75930b))
(k 8 5 12 0x152d51aa48d52c915630e3629c53ce43f88744d233d8bf0ff4344e829164c5451e4e4ad1351c95ad51245443e362867595cf6220ff0f28f1112b88a1c91d644a956a998ac412a9f9caa69e8850574ea919ece6264dc899394aaace632461a441933bacce43a97f1b075918ad1433b39898a84916a88b9d43a8284e6754ace48ba14254b1a44ea42c8d873d5384f9d53b13d1f53f1f10f21ea12623d89895c94950920f323ac92b989d67a22cb293e4ac4c27c958989561d8e3f3922214f119d89cd549c9f43a9571b9588f91443e62112a18988b21e5114e2850f6f9d9d4a88ce1d672959e9cd62f9))))
(br 132
(br 116
(k 8 5 12 0x1358c86d508459b48c94387c5c878e8712aa1c61e8510620cee6d82a9446c2285da9cac4fcfe496b70f3992b15682d0c8b93538d6c829127f41ad443d6a29ab513b1d186386728ea4441676276b1474829232fa1c3d4aa716a4143553a59306560a550cdc6a94b191566a94b058e88ea7470a3a4ea94c60a5938a58cc741cd122253e354a5a4e225522253ea58ec143553a0de7358ad6a614b49e3a9f162122a12ac93cae3a2a60aa517ed561c7c5091943c89418bf2869a1033949cbf23249d7e9d318bf1220e6af19438b72223bd748d95743e869d558b727a449114ea941749d339390a5a9a7506b15a85b8b725443ac6af1d08ea72775293f9b939081529cd0e9d27221d2b29a3cce53a2734d0b393a766eb524ebf2a25880e6773cacc2a66e7b15da1a953a166638ec3dab0b)
(br 112
(br 110
(br 78
(k 7 5 12 0x3da444fb550d514435661d545a1ca49194f1f0489d59249c77558912253f151564448a1c5450e23da454a2968da44eb3d27a2b841d965e47c4893c8f90ab9cac83a3e4aee6d53d927454246960ea48a1f27a19ad3e7912b418a5c7c19d228788541d0d3e950a5c7ea6324ae8d67508a254513a8956a9b4939171232735a0c6495a9b830d16524898e862b34b15a2734b8ad4c47eae15b1fa2cbe4687)
(k 8 5 12 0x3ad4c2ce5e24447942b7a9b242154221d2250d3e4f5050ce8dd0c95c8e3e8909caac4f8911a9943f923116c935a15522453d12287569230eaa290a435228705ba190e51512548a5cbc1ed124365f0f42852c9c8ded591afc9face86a8b2f0cf3d489ad4b0115222a8b116ad2841ac59cbcea916490f23c2ca024961e8915a87a54809f24f4953b83b9012dc8cde910ae489054a66e8552882d254528b3d14a48acc5293d256d514ab32526a8493d8951e4c74ba29234311511242a523262b4ba2c8d0ea7))
(br 78
(k 8 5 13 0x20cb312964c1ca6a0e0daa114b8fb26a623f1959cec588875bc87a9c14f3794a3e9fd34f624e6b4645a67a49d3ba6b2447e7a43e5eab5288fc65674310e157574acadc3d622aeb10f21c5573580843ab410a81142ad20f55acd2e3f231664f6aa0eaa9d5e162165d286912c448963395088fa724d49fa72a18cd0c47e9624e7725e918089baaf3f9cc8d5624f73063a193e8721627d0ba189bc651fa9cf42867742d0614f5310e53cfc1d4b67791cbd9315101918b126a4d65e77454478909dd662ce370b13580c3d06d5)
(k 8 5 14 0x11f48c4fc5432442cd648d0b53a449192f64a7e6da6840523191921ac8fb2522711194889110b48a9d925d137508b311b85943538c9922c4a6c66026d9e827e3f4d14564853da656a995236cf60a12208748c94ca10e61087389b5926b21e43d224bc6b22c484ba8722a37a459212b97d2c43d0a48d0d7ea710a1166d50842c64a1919ae8429dc42c64875b24293a1e6b41ac61aa502ce4b0b404246bf80d34da10a1b64a1ad4b0f12f91848d0d4e1ac8ad0c4d92145c8d62bf86b5491a7a4948fc14828a521f25414f68b10545aa59255421f433ac6497893a150ea114a35b243a83a9cc618cb561606d25eb335c64a58a54590e2473f1173d14a8792b2602ad)))
(k 4 5 6 0x14b16b51918c38dadc6486ab0e3632536a7)))
(br 96
(br 118
(br 141
(k 7 5 11 0x1070ee4c6424849f12590d1c51cab9fe270723f27a0aac15f1313bd2cc71d898b30919f4a6a7327989278098e5e29c6904898e972f1221d4ff13618a09fc4c9dd56dd1139788f2968216626e8b292949094b2f055c9d12c38088b2955a41c48cae850d631c9c5095a9b132508b31bc838c32864f4b568e90c74b20e6f429fd3f05)
(k 8 5 11 0x750898e9329b1125063a2944dc752f50c2c8295345848e5f0d13229299a9c4ec61d43ec743e8329e5053aa644ca6cb74509f4c84f8ad86c8e4e15a82a7cab4d8ab15789c8e17210793a8939493c9674305b194ea2b41a69241a9c4d3e2845c929a1929194b94f9d4898379d57261ab60a112a727e416a6524a2ca64e9f20a54c8ec9cc699044ca53e23b3703b4f8758e9dd33136e8438a1339f41cc790c7275090511e794c9d5567f10b7c8c324329939291868f9181ae260c743163a08fe4d617133aae418e821fcea48d0e23b2329643275594b22c1f4ef1310e4da637903a98d3e1d5864393b97ce5ba91))
(k 6 5 8 0x26448d279789961c6c15725f119ba668624e8907f939278ea645ac45571514a3e8a542e3a0a58ec2e1ee9))
(br 116
(k 8 5 13 0x225133db24a5a4ea510a4647a2744ec96862269d1bc48898a4b4344837acc274894e64a41663433dcf59224f0d0639d88ba152746d661126f0a2829cc648d224ad54898e873d52a9c244890deb36484e98c95aad4a2944d94a63256ab8889d2dc9889159b249ea52252774484898c479127349d3aa59283b9373da743993a20c9d9ccf610aa7275673d6ac2c8b89287755cf67e4948b9569d13a0eeab7a95182cf66249ca1c9492c2c829573d27a3e4c3291562746d3e4c345086ca5055290d7cd46c61f252c347c9fc9891206752a4b292ad17adcf42322acff3b2a3433b81ed3a7709ca961a718bd1c3b894cc41575baecae4a24f311572b1eb3f9ec2d064fc214f64c5567724a0fe7d7cca626b1)
(k 6 5 9 0x2fc244f224459c654a11e795bc041ecee4e4fe2624a5175b1453094e9b9193922e0bd6e3f93122319a3985060a79ad8c15c5d112513bca4e6b120227301529254c4acc5d62f5)))))))
(br 118
(br 120
(br 133
(br 74
(k 8 5 10 0x24e7525ae50791fa7c9a855cb6c2911ca3c89a9d5331526a13f2d0d236533153e8729134fcb4969579dc66b236442c6522a127e969592c72f8c8d90ab3985141d64a38d834d244e50614677a4915a9ddc8289dc15fa56450c16a610648aac9f51cd64f552824fe6a3f6721567313ea393855a8c559ce771f0bf9d927438751aa1de5e82a0d6e0fea71b3151152d8436cab53220c870758aa6448cb64d51b318872a705418fc9fab220d0e455335d4f8a9c9ca351c82a8f1523628c8689a455731)
(br 72
(k 7 5 10 0x850e53da0c20ef6b303ececde20d0e4ec4e481bb9f5561e47d1429d87d9a994e514e41a16b2a321ab289faa8286777b9689927c6a93f5d8a8872f641b0e7e10e61cfc5b932264a3428aace441a474d21c34919552b74d618a151cd64f2f27e9383ec9e820b697c563221d27099b2963aea4ed51564ec518b6990b2aba98a0d8ebb159894d1ab5d10e1bc72cdcca1ca991caab1ca3f3ecfe5b13)
(br 76
(k 8 5 12 0x44c4555ad9262263151ca8c2c27d9695d829312fc9ba627313142872c540bf5772cb4fb133f90525ead6c84fcc44f9391135ee772d729f5477926a4e497c54fa2fc4d60a731699a90d3665f230faa3938b4937a8cbc1a543191421599fb94fb2d89897a74828fe7d0aa9f22644db2ad9896c27e4e0b67d8a84294f279886ccc5275f87d45531262a72624f399273645a64e98c16460d34d07d9ba5e1f4fe4dd571273e9fe9b1519251cfe6ccc62675)
(br 81
(k 6 5 10 0x9f439e432662811ca4f8e514272d642863644e2b31558ab0e5185573b43a744e89d808875684e64e8310650c151525ae55588715613d0eb90ca2fa753e7d0c64c469648612753e85)
(br 78
(k 7 5 10 0x1725d0fa5cd347f186d90fe205860859f842cfca2c324e6ca047e8fd93aad06bf10a16c793d898a04989ed922058616c9b9862dd44989d53e2628911227cfe5955c4c49e724c42db0c3c9067b4f8ee1aa8302c96c7245442c64a2c311598c4e7e49ce51ec4f0c397842a06265548cb9451cb2729fcd9accfd4244c39906d51064fc756cb0e7687)
(k 8 5 13 0x751053386508982a0d0a1133f80eb271fc15061e4828833adec18e4641d8d0e7d5c8d90ea0ea7942c4c428d9979f20b6c320cea8708544c8fd4e4e2821d66279525fa1f50d2b25cd06af0556a7c41825f693564f550876ab945264e2fe6afd105419fcea0854164e3665f1520a49e5f351b2939ca2c3134fcb4fa07f8a8751567d4f8d54555b1303e9aa83aa8a3c4cfe455b32f13e4ed53a4c16623941d4ad8ca1a13f2d93d5c9392743a0c26eb31565fc4e7e8d8692273f15663113aba7e4e7f0fa25b05262ad43b66b2a1))))))
(br 145
(k 8 5 13 0xadd2c29c43dbe96324324eb6f72cc48d887abab68fcec2e4997295b29e97451163b9562929f1320b89ad3f2d55d2c9aa1a35cbeb620b0d0ad61916875384b53e28c9aa72a6a465f5b1013486964a9cc72708753843a1a29c913569b279785b2cc8724a0b66b729448f86959c04988f62767babb5449ea6ab28e2555612a2552255359318f91349e0223e5b6aa7e971913b3588fa1c9dc6d3a13e8915b93a766a24443ddd0a27693a8eab29e10e3ad8e8e4b5398fa7d2a262771ac3b8f62b47cb54de1d53e430d63254e5b12a274f64b496a1d9213a1ad0e54ceb474fd8c53c9e260f6ab157988a9d1454e622e4d9a2d5e3e0f6206af314b68e9f26a56b260afd)
(br 157
(br 91
(k 7 5 11 0x8286aa2d06087989ad1b89ab4898466b2e52270134a648f84ca16520f61ee52ad0f6836c9530ab9f9ec42994fe27e7b3965a24b4b44ca8c54fd15a3950a1e5067f6aa843550630d0e4fd270ca3c9067f47e5e0dead1aaa11aa356362cb319fd1e269111fb18509fe6e22c4fdaa9128e21cd6ad898d5021ca5191fd22a1069354877e9ad0695)
(br 97
(k 7 5 10 0xa124ea327e9388cd5cab5190c5fa360d58da7f1315a27f5548d663215b3108b2d35798c4c928de2ae36a37ed1c2fc48b262a28f31079569224fe8f151424ea03257e84bd065655aa10d941863438874c5029d0814ea0255c558ef3faca46321f47ea7424a7e9d53b390fd41ab455912910bf97d6e4e6b)
(k 8 5 11 0x5fc4cb1a27190f67c851c7e4e22656513489ae323947ca027284aa2e33133f8b313a1f2a33fcd48fc9c2750192a4e8fbf59217f1310689bf4488918a859d2e329388ca0dfa6b1fa3f5671f17f45872a8414c39b9542bf9f9fa26ee5599fdaa870d54e88ca1c4e89548a8e633589113f5fb54fe1bc5dd067f47c49e8a13a7320cfebf0fe4c9275f87f24ee5132c93ec143589cbf53a95a989113f6ad1c2033f46c649bcd6fd1faa384ec048cb94e67f8984e9fc3fc9c8f8c98dbf41fd1f9387f49dfb411224abe546ab)))
(br 137
(br 151
(k 7 5 11 0x1015f9ec9f0a306b1da45324f872a9e5a29cd91fc1594f9fc61a45434d0a72a83c9ecfe4c522999fc642d29115aac8874dea345a387b5cc12e593a88b1dd324310e21d5a4c89921db26b09921b0e7f9fadc13172a1d4e2fca8945aca1d4d3f9011ac04cd153e5b4fe027f6e8729ac61a9c4e90e5f9fd0b27)
(k 8 5 12 0x14f1949c1932da5a4e050a634d2633756d2cfeb7092cfcde538fd64893b95563753f4645fcd598a4a49d3182bf49892716725b89272637f829272377f949fd3e3f49fa524a47e92f31c1ab4c924a4de520916a9bc50cdd5a7f5bd4c989259f859ae43da2a8288722a7d45cc69646e6e52c8dca41553b251259f82c9d525a59ed5618c6186b4b956275432526e37897ab92521e7e13e5269a4308b43cfd861cd57317e94d52461acc8d922618488915651b3fa7d433706193e6748848aae9f5989712e9f142ab8dca48a929ab94da58fd2667e5353f6185952c5b62b3f55cc632091acc64a0895245aa245432512210e97a28d98dca436448ca62a12950b568a58cb1c943785955a594ba1c378ad324b21fce6990b21d4e6ab9f89120b6d1324f8ea488f28b132264ead9a5cc56f47))
(k 8 5 15 0x1f441a8c8cacc8c83e8c651d6ca092f1f93824469a0946fd296112830c69515194a8f067f26a25d3228e531f98d4c11fa081fd3a4f84fa8c4f9ad233520a416b341aa89a9f4a313e7f64892a7427d22959cc9c144750c9b798cfe18d27ab85b454aaa4a24b1f3f44891f4a53e495933522a75461231f1f3414e52b31a9aac8291f15a0ea9136543310a19386b9884e66a47e83272523568248cc4c695a9adc5690a2247d558892160ac3)))))
(br 126
(br 85
(br 74
(k 8 5 14 0x2331b1dc2b285d06629dcfd170618fb3b386aa283199891f1f44cea618edf313ad1c8b88622ed542c859be7ee51192a741ab9370bf44d06bb1d11d3a9192ba82c8c48e8e10e6741988489d4fa1448b8ea730ea7909a8ca44d647448c64489238ed6e3e970aaaae9f988a23a96d0d63acc6924c55513e20c9f989578ed25121623cc151d5c8b1131359631310648cee33152aa395559292341448d64e51cab92168f9152671f4f9e66242c99a17552162a70b474d689a089bcec4fddc42e822a7332a70b4f90b8ecd496c7e9213e831037713e8eac48e91d9dc7e33270bf9891f8e88fd74106f9378793a9ceb24748fd66ae54cab96e504ea9b858d56a7599392549c30cac9ce7e93cb5199d88ad4d1716fac93b8ad04a9a4e8b9175f85158cdd199988f97f5d0c30ea9faea5c2ab5356c1f8eb6fb3c9e4739)
(br 72
(k 6 5 10 0xb94bccc4e89dce4bba4a224fa4cccb414662a2848f943770ba2e4ce225827d93a8c448fa10ec1358b91921f547414662a26e9faa70b13f85aa67f101449ae4f13)
(br 78
(br 156
(k 6 5 9 0x13511f3ccec8ba829bccc0a292c751207335cd496c7cf249c93ddecea32a618e462a67f20c41a1c7518e16bf0451b64a21c14725456ee771a861a465f039b0cec1ce4e9d9145153b8a9e4fab1)
(k 8 5 12 0x226812aa4ed179a92d2ab358d94122ea12323ba2f5599b244c63644c89a4a873b92d55d018ba243e91f3c864c6dc223e79a2877079aca3347396622032d26a8ca84465cb3189dbc998449ac9987b48d4135cd6269708dcc48fd26aa4dd5526eaaa7c46e822aebf18c75125563227e146333b26ae12ae1626d14265a0865a8c759315092a6a6580881081082d5589f41fc51a06a62ce3f31a868221c8311d5f93b439f43ba26810bfa98898fcc6a1a493513335c04c90d65dd9255dcb5303ba8cbf6491372c2c48d7e0c48751c7423f53519254543e996269f448832b23f903772771f2762b355476a6b18c915087a0cd4918630ce3ac2cca5dc18cce7da0c040ee8718e6a21e3ec9167998249f4aba7e6b9a8631f485a665f5892d2a70b8fa7cf327))
(k 8 5 13 0x4064e2630520247663134b9d41ae26395467d1053e843a723c9f53e4b4898e58282172d39b954614c4560a1fc5325a5fa2ccc5164f2311b918fd3e7d44ae422a67438415124d42fa264e28a93c8c326663f9c899d144dcaa2fc548fa4620cbf273c9f53eb1192225ca226989e4ea1633f1ca1d4b19fa2e89368c61627908dc4c1f68a05d1f9f663533ca7c3c9921d5126d8a83e8bf36a245891322658d05033f16263018cff3719355113414f331524fa464793aa7e4ea1))))
(br 145
(br 156
(k 6 5 8 0x4744d53a13e439389fae9172e4a692722f53bba74b792754eeeb164d9c12e7d162955c88518675127476ce8ba1d3abf)
(k 8 5 13 0x4ac148288720a9f9b9944a89f8991982a04194bf5092ad51c25c89f0ead5ae81d5174713a53b0c4ddca2e49d92b26261ec2e516875f89f1920fa8b11998c7d3e81262b982813a6a9d6629f1aa275b2c32a6348b9438f6bf08ca7cc9409195cc166627c7cb0c6193b8cc163697069618f6274ea495055689d356024c43ea0b0b2a64ea031f4f8a720a8090b274569f4484f95d3c89fa28954ba0444d2ad57c84f86b14f372a69d142d5abc4c588a12c66e4ee37058c82b2829b9414dc8654c92d052db1c4c439053a95d0ad873b137a884384ecccf6414bf61d466a2fe82e164a14828c91f91b10213b3341d4c99aee77099d4e328b619311063191644d1932cdc1934f89ace9d13151a16b9438b91558cc1426337508b982c2d3f27))
(br 130
(k 8 5 12 0xad4dcb9142598955cc2c3988b9cd0a22e45d0e734a839b6495aaac413742a864a172a312d9ba86920589cd0aa11721430b8d9be2e1633307fb1a4e25d733b43b24b98e12b449e266345c3d88bccdc2659b9418d92708b568f7334b8a115a464a0995071b24e58ae52ab707d508509a48fced5a24e42953398588733ed552a8304f64a5e36c3060c55172191742844acca3a862621496d5c8ab841f6b327858a4c5c8bc4c8c8e18b87b58d17898852632785cdc1d5664ce2e167334b858b653111333c664f534095749c1e66225eaf47153988a995341cc64f0b0698a84bc7d2a2ef453eccd72042ab59223e9508549cca89acb84a3823e69aca5ea69bc64216c3ab8975a68e1c285a5559ae88c89544a5c1e52e42d64aaa6642e4e7da9d06369f)
(br 95
(k 7 5 8 0x2151d10a45d1c950ea0c74743a7425b5750c5c395424e43e91939ae50e2841f5924652ad52624c4ea0eb53a6a7587330856484188343a557249c64a1449e3a41a55aa1634198c9389fa4e83619d424ec39c835b0c839f9338ba1d3b0b)
(br 100
(k 8 5 12 0x23e93922d509739acc0d69d418aea466f632769692d8b8d50d596ae52e2334745e6f332722257222e439e55a28493a669f0d685a2e1dc892053e4396c1ad3e834e9010918dcb4418c3283358dd650aa310250830e7681139619398b9aa5048eb562a83143374e84e441b0e769d26e4cd3e551279a93e26f27a0b54fa11b41827cfb1bacc9c5083ea7506c342ac4399864f8358fd221cc48adca3a7d0a2a67530d170d52262a9f07b1f81fa45868be1cb654d492cc46d433b26a6a92514f3b8dd04508a142cb4de45c59cec8709f8d9ac4396e14ec39d8a72669f8bcb43b85996f3b8d83a9aea7414b88dd1c48c2c7cb0a96e2c4b887568871ec43a2e7510ea748acc14f518c8fa8e92724ea748a866f13)
(k 8 5 13 0x4eb0ca3ccc4f85cadc45cb69f998d523f3309f4e9f31b61a54808955b887267174fc4c3e5aa396663649896940be63627493c75460f94aa0c4cc41c6d3e8524a98c9d622dc4bc74e50fa5166246d1245cd5a4a7e264d49dd4c8ad44428d98a91b4553e8ee0c8b872a14de3954745cf61273a9cb49122f94396245d532c693a44576624fea71d07398ab56e1f440cc4428219948ad84fa2066289131428856abe4474ca4742da043cb54ea354852634d3fd253f139ba841026fa99174f91d11d4edaa4752a83588aad1ca3a2f3309d122b72cd0a46e4f3b0d6aa86a9d66622f334f86a93b31079244eb1f61834b0c9d9733343a5eb2116c31aa9f13354d868b96c4293151c59cee3609f3f8875368f316a9bca3a9a2a7159d8858bcdca3aa646c4dceb33095a69ad6e0b98bccc4c53a4dc35c6ceb474fa5e2719))))))
(br 114
(br 85
(br 153
(k 8 5 13 0x96c4c9296b285395062b3522a50424b559cd644d5418ac16764b51525a27e92a189c2c4e5458b8a124a2e50b8b986b22843ba660a1330b1315c9852ab71422fe6e1430b4a84ea0c254bf41984164c277918438ec414f7110911429d64972671424a8a51ed12bf8ab84858e65f8a79d43ea242293585a0caa9fe0a1d93744c9ac1442d3a2e52b413b94126aa7c1454e6b0b088d2c3ec14ab234fc9c061ac89fa5b853a1ab4b4a93b0c22cb554a2949d2fc529054c87b4ecec48d3f278689f07b454b2a513e4e62a9522611143696614f883455aa9d9884fa044c6d3152961b5461fe0a1aa2ab475f8d542e26591c3359f843ade2e7324e3f8238d4531feae0ff133d8955288345662615089f0ba0f63aa7e9642c9f89c544f842d065dac83ad2d2a24aa1899852319)
(k 8 5 13 0x10b16d2325c4ee0a475170c198843922c9a09538cced462e49914296c2c245429894754cb31989c544a90d13542e5a3850ba0a333b5183dafe473917e0e6bfa988ecd41226fa0b849ac654623a73272a087d9a8c106f9691d23a9d9a9ceb2a3858734b4292a18e84a946894041854239d265b0b1351646b0bf4e9fe6213e6b0e6a48abcb448cd4730b0918a8474d4ba89ce67f50c66273f1229c8bf132a317f394e82ca7448c54d61b49ca949554d6e4e464c74518c99286f8ee0c64d1c31c8dc256c294a1254da495222264767244e2a6d1138aa44ea4c4519dc8ab547b4ed1c89a2a28d23868b2a7e51aaf3b1324e50347a98614544cc35226b8cd2c25b45358fe1fe820a13fc16160e63f56c7f13582c2ea6149a5a7c5f8254aa9fa59ad0b919191fc9ba5a2e4919ac2e2727))
(br 91
(k 8 5 11 0x1aa95324514d63544dd427fac8529427b829cc438a14a9194144fdaa953f905105529270d27350c3422e5a25545a5b54d68320a2442467ea10aecfd42950b9b1cbc26e9f93c15070b10b868492450e141a58856acc52a254184fa4547d4aae60a0fe950fe3dc141a50e364279b4858288709e42c14cb0d24a456922972d13f31127106859dd6632d522e26f1726e4fac842a1717829cd420836a9171950d829371ab1713192a5a4f43a8413f059b88b9ccea1f4d6990fa1fd061dc6d43a459333)
(br 133
(br 100
(k 7 5 11 0x1ec3dc8c8b8594e88bab29d13f37a461a8309f99acc379634ccea2665062b0d709ac4cce6266a14085c93b154884c9ec264da734283aa843ac547d0a12d93e4b4de8908e50a1693130065a4ccd279ba15424dc5ccb43e90a1f47a868854fccd274cc143f939408911327f37840ce49991722e819ca2a9f4e891a750aa3)
(k 8 5 13 0x8ba7c9da1c2549b8d54e4b2a59d9392aa86ccdc32f2765744ab54398b248a967e10ee15755599d642827d5c8a493eb99689525a10ae19983ecdd0d93a7c9392d49d022152786a95070501fdab158ca6e22e8515586cfc9b9194ec55c213f2393842d2493c8c49d2d888939f42548e6aa9493c449fc76933713a2b4850811032daea7c8b9575391d3fa666e294b4a67352662962a42d25ab198985561a6acbc2b5ab350856accc8e91d4a91d07f4c95b1989925042a450e57627199989f44c44d3e8793cdc42a4e49d3e4ccd91b3491b2a53984a90b19265ab2dac8852832714927e5a0731fe32852ba8a94942b866610e631b2a09411132da675932a7e4f3723210aaac65c293c360aa1))
(br 145
(k 8 5 11 0x132d511d64ce4828ea9d8690d33120a9f2391d23a27d469d19226463439314aae48ecbc8ea6e4e8a327592bf9cc6421a55a5897c34d62aaa4cbc4661a264d255998954bc4bc8ca452e21d92550854060a1727d07d82b24ab334fc9c4e9192fd4a1230d0f68ba741a5024ed7420d72325222949d14a4ee24f64355d1558cdbe5e611422fe1a3253a854385fc742d9069789da0ccc8c92222e8a6b938a510a9d0f613ab397899275920f6a55f90425c5cafe5e2fca38ea5672e1)
(br 157
(br 67
(k 8 5 12 0x96a3a4566ea126e4557ed50abcdcd5598bf8eb244dd92244a49925fa9daa1931d06ac5592b3ab9374149bb244e84eccdaabf3fcd46a8c9538356b282decfe285b221a6b4184ca1b05122c9192354735f9fe67271668f825d3b1f4c8b194ea514922ec623aa714f5789a84192a71fe5ab39b9551464753b390d60ed669989720c633da946492e416a22675112f398b927aca661a14f2d296b317e294aa14ebf898454d6975984aa2a6b419b41ce7e6482c71559a866e49c28cfc8a839a867f135f9fc5262a49d920c28b0e6214ad358eab3326962949f839cfcfea10e61ccfe955f852acca5c545541ccdab19)
(k 7 5 11 0xa13249b9394ce1a4e84566ea125d322669907e91091599fd93192a6488216a6c914abf9c89109d648a55fce6960eac99f88c91964a0c52afe66e11459c8a1326ae0a32153248b247b14e5c9aa356ae1069d324a9d5e72638c83252251d445f91d64ce557042b25466f13782886a0c9c89faaf1936a66bf26f05529edc317))
(br 137
(k 7 5 10 0xa126e2060a9f0b9a3a2e2849b8855fb549ba0a9f3fcd45c8b9292d5968b90ff2d018d0b373fd4d3f2714a172c913740a853249c6acfc3266e4bacc5765a4e85253f3fe55aaa1438355427f4cc265721223f6492e0819999cd550d1c2067e4fe6a0ce91122284974ccfe8e2e41a481aea84ff534f86aa6a2b33f968c999cc43554252cb9ab98e2f19)
(k 8 5 11 0x21b05125709495048393b24166b9828868cdc3192322cc13cd2aca8459b25c34b1c22e70641afc173051515c94ba28cc98931265722fc98a868a5445fcc7066970c5c2744ea1aa5414a109d4185097319acb24649024354abf708a50489850e2260a2624e9735666e871318c873acc1542214868509cd0ea55fb862e7b21a435720fe7da989ba24b98b8e10c26ad4c86a63178c8914bc43ab22060b3126a416324148ccbe4e7f0216f70510d8c844c54859bd1cce564830f5152162ee15083e9fc45d058ccc43f9060fed51f65f2708343939309472329cc5c92147531464de0b9342b85929f)))))))
(br 108
(br 91
(k 8 5 12 0x11513e9910620ce6a51553688ba441ae36a5a58ad079a3a0c8b886ced1743ccc2e6672f15b134bc6445537117439cc9f0693993e79568874cc2b52f134dc4a676938978f913999cc0d27341947899131b5283a9631b12f3a92f2b4cb3311b8e893a1d5b1309bc74ea0d643d2d13569cd32dd1061e499a2686a1c5962e9112548cb443a261e489a1e2e24ea99fcc7373284de17171158ba0c93863145a3c5c93a1e9624e8746427cde26ad117a5925132655892d2a71b89c74e6a11161167d52e2644e3622c85cdca0a5e6629431a8450929217270ef3324f1b52d5506107270fa248a161c6c264fa8d82c5067d5cccd3f05)
(br 133
(k 8 5 13 0x45c8da9413b36d554a2de694aac4aa84650e6530913464e6232731c93127d1d24b598d8aad64912b28992a2553b5d9690d2ee4949f4756289cdc8ecb64e4342c31345c97acd0f3723a087a4c744cab626738aa841d50e20d2a474338594190f390a6dbd379c82ca1e7f274e8ac8878e8870ce43507259ca74939272ab2d41a556221d2d0c63d9d532bf0f62373739860c54de4cd154c895119504a0cb4de4662aa506f4a83ea55624651b2a71549d4b554192d0fb1512d58841a3f53a0c9d3f05)
(br 140
(k 8 5 13 0x22682889cb4c67b12724f1d1ec93c8c968a75262699cbe5228f134bc9da4f1d9ba1c8984c5067b99c5c5f850a945193991c9e3a4fc8698c4cd0e4c52731c8d1741ac44cc8d90599acc5f98cea4bc9dccc2465e828b389ca482845a85633720a44d22415071b528206a623aaaa7353318bf2ccab2512e41a9451e2626f2509f335f9d53a45498ce4899134fe5a9117e98a0d2ac308f94b0512a48d026725b3110d6e8a5cb5065599896d2c26f2733c16369f)
(k 7 5 13 0x1963b3b0ea82a731b1ba25d5a2fe662b40fadd51c744bdba23a73284ada0cc6a521a5195b41ac67616277129358ad086b7522195398e4628b230ea1d61a3992343537438a2a1b5941cec28a874e834d9d2b2912307343906494eb3b4e92abf06b52c148d849542871d49b9376ea444a50eada0e7663619515648308394b7447c8fd06a62835350c6c489295090d2865e1067d1114a53add2ac8d3f27))))
(br 141
(k 7 5 11 0x12d54c319155688142929a9c14968f98689f15389a4682ab06e957131564fc168e08b56a7c3d522264918aaacd645c6eb0d4e23a7cd2c48889a4444d225ba9d0410b05a9a7cff3527256539a0a3a2ad1308980c145398d8641412ea0c7e0b5314b80c8d3f2714a1ea2454aab9692d0a556852cb447e4e1fd0b594fd060b0b)
(k 8 5 11 0xd2a1949729f14ba38991ba989d63aab0fa55cec415869c8910bf8ec5c5ca7c488a9a44eaaba591d1722e67e43494ae6669f0a244cea22489a448a224999d53eab3fcd45694110b299991d17e28cc6a59d886b752d21a44e52264b98281fd125cc14cf534f94921aaaa2729044d5653051464de2663618791290a34f9fea621c94a4677551291fd0f1d55c9c2663fd244c8ad439cd2f9b8488c67d08918cfb2d0489f572245122854727e6e27e5b13559334b42661aa51062249fcb546282751539bce666ab5f8b9266264a55589f0eaad5ccc60b0b))))))
(br 120
(br 106
(br 133
(br 78
(k 7 5 12 0x22abf192263192329a92279a68e50c996a4489bf676810bf4851b1f92d0793bc8e5e9910a24502398911232f1fb3b1fa9793f3f52f289d506c324251e2648472a267f2569539897cec2a73b8d8acb0e7f5505d9fcc50644d2f226731ea3e85d9897ceeab132558ab509312c747899ec07f2ae4e4be43593c8bf8c8633d883131a3c4c3c9ec41891b1afc4b6b3279d91513129aaacfe325907f8c9e4ea87)
(k 8 5 12 0x811ec0827fac8fae507ccc5fa752562d6529893127eb5978a3c5482cecfe831351cb2dac87ea0ec61873f1fa30ceb2b5f856a5b5922a538793ad245687f9bace4e872769aa424140f4df1348447eb290ab54e4fd572634d232ad3a8c907d82a42ad087569cc202729bcfa26e4c67e6f56c4cfe9906f2b65225e7d9a835afc3b93f37c4c284c622a6943bf411396a04d63e50ead538fd263210ee2fea6832621f66e17e7b12172a025b9f837a64862846f10e40c9cc7133f898a2a2472926299a69f4938a3cae9a3257e0fb1309e61afe62fd3aa44508d69186f398acb94913f48f8909be62ad318ad242e51ca7315a3947330a53130de833f9292b42c7557cbf4ea95))
(br 78
(k 8 5 12 0x464c32a62a66293b242063224587011231f21e8f898c550f9acaca093164843e63478c91980c4c9aa8e4d64226a51d7e4d5474ad4d56119a3afd862fc2555625523531095592a7107b2e895486a6a99587f1061fd0e54d56950c9968c30ba649ad1fb1cbc3f8c61fc46cff535586b24586bf9d854cff190872129f122ab358465274fc3cfe4ecf5ac892c668e5d14e0f68554b26272924e8c92129c9e3f4a4c646485b4c82da64c94f887a7c93d9e5f35358485fb471218c9217e80e2994f9565b25e1dcb3d6d3f4b9a9acf2157274647a835a7c1acfaab93c844d47dada324ad1921e95aa55695949190fd1fb194fa545acbe3f23)
(k 8 5 14 0x51d0513e0a97ecc68e116a3aa56e27c989562369f8cd1c27cd654d2750ade52504b7098ab6a6a78ada6c665f1312f9f9424bca594b64c153e0ad97adc7e89956b26a610e8b15a9f0fd9891994d1c4895a27cd62b4fd50ade2603cb260a0732950a7d673b1fa0f643cec3d957233e87d1059d8b797a0c414fb233a91f12f9da3e8d887cbd298c92347e4e6b27620b3b5982d8df2924e3ecbe267f0b31ec49cc938a1e7647d052327b1be4620b3b2328329a82c8cea975686ec249aca41026b4396ead488ad23e48dbb2723e6e897ab502283294864625f2125e4be4255376322fc618599c4b66ec8e6a6b24e7f4cc0432456c66260a948ab47cbf42fd0f42856ca5231b142a993597a022453594cad8646482bf42a50a244ea40b0c4152e7b20327135488ad12afd0fd48c05020d6993d98e46a7)))
(k 8 5 15 0x54a749682d975520ba2265b485327d3f889ac21d41bd23549ac899fd327d80855d2b3fcb49190d9dc7d9225a1ad061326b91c056e1ac50addb3051235b89114628d56fd9d94e20a952cc1d55a2632b1052591f46d473b20a0929d505b190e8e43e3f234a89c9d586fd25e1fe26204a15aaddb2f912f8688fa63590949f52d41c152a048cb6773aa649592f3a8bf07597bd5329d618f92460ef138aa64b55b89d9f52112b44d324acb44c8ea40a465b5550faa19ac9c48e5e2327f0ff2110d3ac8d321d413ea94189f91c9e0ab72424bc913a882acc489ac7aa8c8287f4ca265a48448905a8a7c9910d4c9d424626089d5d332d829055f642893e82ea4651c3444d57214eb25cb0b))
(br 114
(br 128
(br 106
(k 8 5 14 0x84cbd066b07ea1d6624210e858739d9ad66ad13b4553eaaa4243a7507190975b8a596f33909170918b9ee26204a2a748982b4d735a588109aacce34b97c243fae50eb506ba58aaa748a861456da7d09d8cc841194e9644f9ad06173413ea1e661114e8529b5326b035cd61e7d89aac1734170850523177e885135a5a045561203f964aa9ce773344e328722e18c8c96506ab4eafc4cd2725d721274083eae4fe9f0e621d6695a5d5a42c454d6e116644d2b37ab48590b3a86f3f9f533051194188b9a420cd24653e484f6714b9095a84bab49095584d354a2b5490ca0de55bf56b09488ab1274bab44ba160c6ab939f5322fc9f2123f522b50fa993a843d2e9f0ee184c6ab0b599828cd54d12eab358ab93c842167d1226b55c4c1acfd55afd3b23)
(k 8 5 15 0x1b42244d52844a644c9d4318999a552a56e88914a99369ac3f88952893893a7cfe495c86f07544c45521ac3981a54b332d831a474f14a37a465b3aaa41132f9cede2bb334864f0b0b6999212c30ba89fd327d12307d52a1d5616b3307d48d32ab12f4ba66266a555a1e2211f3d9cc47ce72b038a943ea66823646ca0d033312e374145a0a4628a5b6ea2e6b2167f999f532ab15a0fe8325a90c8c27d07333eae60ab709936897a0a45e324667683568990a55f9ec256ad82d945b95210f0522e6d4c8264e2ad52d04e643c7527685a6626a8991c7c264dab35c8a5a46267152132313382a4699359b556084cbd3e6b085205465550f192464f8a0c5d0e9710610649438456672f1522a44c94b3393d04979461846341c6428c51df4ef2335aad3ae1))
(br 122
(k 8 5 11 0x254991235ac2c43886a7c909211353bc8cf6505554365eab4e92f0a94e9554c512ab05ca1d7e27ca6939aaa832f55cce2a2644c89927323358a986a74456aa8985b841c28786886cbe2e10e989312a62f0d222266ab9785ccbca8a62ab0aba6a633370a242ac872a2a39784fa8eab042d05c32f999fe2a2944b5729bdc44884ce5a6b44aac3e8b91124ceaaab9683a87545523411398a9230de913a9ae1b2f1222148aa64fe2144d6aaab44a8e16c9)
(br 133
(k 8 5 10 0x50c743e8a16c91f365730506f112b9204142699b8895ca1e0ae10ea24e4ed256a26e828631139b9d4d34950b543e93e4886d49c70ce5425489544ca48a152553053a83ea26a94e89aa3aa9050cd64f2115291942e144aac93891708a926693a860a284708389bd72855186f53913244ea147390a134896d460a51cdc8b9464e53eb906d518909764e0ea0fc379fcdaa139aad120fc9f070ccce6ab0e65246b50c4c919239c8854f82866a56490b86667355a8d3ac9)
(k 8 5 12 0xf66a8d5648255c3395fa1c4653e4ec54aac8a2a454a7e2e142ab21446626a90854853e3dc8daa27c48d0ea100d64f90c8cf61126b2427f4fb244252a49c44c853b39952ab70a744cc5fc3c4cc99a7d130513b2370845c21e0b3b0bf9cc8d72890a38e91d27e2e27c8eafe469d649170c94f884afc2fe67198b8bf91a75ab1f04b8979b9d55258c4b9ec8b9613ea0451e3a474ca2c699d047f22f1940cdd42d9))))
(br 112
(br 126
(br 78
(br 145
(k 7 5 10 0xc33ad4c25e3f170ce273353b84722e6b618ab8fd9c8591719d860aad0501b3c9d56a3117358c929a161923baa495c2d572104ce1212e727b50887aad2a214b907b1d66685aa51708e98c755483baa454c361f4741ac4375ea47c8fb744cecea1279390f3472124ce73670f2dd1421acc329b250a0b71f06b8bccd2e25d45097aacd5210d65642799c6baad9c50c2c0c66bb3c064e87)
(br 100
(k 7 5 10 0xab61c7d1724e9588106793a7c13d3e10d879cd56459984393f3342d0a0514fb748b8319554286cd4a093b257478e90e54d0d0a66b4fd9e2aa323606b618891526555d544fc5e662a247c833d91f55d561721)
(k 8 5 13 0x11b2362637521b2185d1c2a48ec563613e449ad0d24249152a199cd420ca24ed3342e4e142832ab150a199a1642e57273c8955497426b2b0ba36d1d094e56226a8d955262a928e77154cc448a95891bacc2d573709747d3e2664cd3f271571f9d814c794353f33267372667aa0c47e72266835891b14f1551cee8e07741ac449d0651883106b128e5645d7315235a1a8323e3c838a3e5390a5e669f2422555227c28a3e9513ea344aac58946870ea9091f2ce47eab39047eb2754a92795a364b3cb0e6add21a2a4978d9270a71f099cd46b257311530d41ac4436664c52b42931434b4cd62aa39d9150d547e4e49c419dd633b23a13f3393a2a26715a3a8d5622ab11450d684b553f2722aa30738f9462ab092a51f58cac5663e162a9a3c6d1d093a7e3e0834a975621cc8506b17d3e7951ced870f)))
(br 88
(k 8 5 14 0x21d12a31457c88b9ccab448ab9ca844f93713993a84e67511550885a850e0829d552b7043ceaa95bcec28e7554c8d16d51477a8c3538c3518a34f8f528c8688dd1c98a1b3b6aa7d0621c3553e4b07a4fadc539464f9bc99831ade8e2e5460f2d54fa0e0a4346b06f8dc8c44a9d7e4dc9aa131b0ba84a2e5155528a45d06f98291b26a46e8e2f8780f982ccc1fe5747b7adc27e6f3fc2c418a3a2c5e6e7321e8a90f3db5542851414cc54c14dd11f9592799c3d86284bf8b90f1acb4a12a18d90b09cbe61627f538ba866e08fc8d7f0921e10f34a66b74192307591a167737aa5aa14448ed2bf0de1a50b052461cd0f0639cc8d7f1f5c86e9a43b8de10fa0d1cba670d2173153b8aca472721e73449545ca3e4e68e49e460ee718792321cce51c82905958533994735cc48a909938cea1419b55695)
(br 68
(k 7 5 10 0x284415430b105509ec2459228450832aa683330a1a2c7e0ab720a85850a0ca38da7c23e90ade361ec4387b21f1f5b946a13993b121a3aa44f8db0112b82a8413f0599a471f55b7421c3c96982a7c7312ba3a66ab8a8399bcbf2ae161cc9d88354aac4f89f09f218df5555c2cd62ac5b9562ad3f050f95b893ced3f0f17e414da43d56730875c89755c8e3e95)
(br 83
(k 7 5 11 0x1d542850ad348791a62a1bcea9504b4cd2a8712212a50ccc4a9430b07b509666543cdc2b5221270de9154afc91c850a1bc26741619d456a5d9217ec348c5fa84ad43c344a897326b20ea952b4c982a044b81bd2e758293342d370eaf923a10f337c88524e7554c15420811a5870f24484848cb697549d52ad5)
(k 8 5 12 0x48d5642aa44946ed1546ad2462a57e0a96a8d521cd221456a053f0510e35522bf0349cc4f8619bce6791aaa98288724ed55fa56167520a0a932cadba24485648b94844aa8c4ac7464921548a96a8955cc168e49ca10a182aa45092220d272e666d555899c8453656284951925cd1e67055b827d530509f54942d51069b97220ab94fa567617e2b54747042b255b3b80851b24378a94f86f43c1418c2ccea41c1542d51412ab216489121c2e4f628cdec95f887204b91024dc7b64843cde56a11469f82a1447439972871027c9729f828855fa56167f)))))
(k 6 5 9 0x2765363625448a9556dd0bf618dd12a52afe56294959189543c61b745fa1f3b27287c8e3e2b443e5f0d03a9ab5961b7666a7036a854ab1))
(br 110
(br 124
(k 8 5 12 0x3f9ec5162644d62b714e157331561868795d456f0912354c91a8c9fa0a326373b5592323699cec21475488850c63aa46362443aa5666c322e9d831b0efe99b554e2674510e27c933b2761ec9187e7d26b132474599aaca9a8a2dc3e942ab44953458752ad2a5642561f3b8f9cd62fd13e07558c344e52a25441a1e7628c4147d1d4dea123695619cdfa1a482a24568a9c4e729916a13e7d4c8b52a6a2a64770d10e3e85a9a55a4cc44cac4dd4595dac89a365a66717044cacaa2245126e6d5ad4d4220c82a24a988bd4e3622489ca425c16666b20a20b2b94c7d4a2950f11b28b338292c07f35c9626ad4c9cd6ed9)
(k 8 5 13 0x109147242247293d84ac85513793ea925e13f2991c9c3590f4ace6294990fa3a9454cac636b76cc14808a511ba388b35873588919ac3e9171b0d6734cb656e45439a55fac300d6ab4faa6020f6a9538a714e9113eb11018d8a0952b155c8dfac91274ad565562e48d3715249d3e5fcccaacae5215333538898ab91c9c91ade022549aa570115258ccc4a83aa4e27c7b54a7412aa990ac6662445050a9d80c8dfad5))
(k 8 5 12 0x94a472f07d4bd4a24a874e9294a92d0ff2721c0c67f3aa6498a557eb128e2965644e3a3f646246b125e1e1cc8a89d8eac412ab120299a39235563aa913228292a044a6b68321d3a09d3acc52b0b5fb0c4f89504be724be6f2d43a944a9620834ab0e36bf8581846b52a5c3592f2065220c73439230fb134bad56ef908d8ae8b3399be5aa58590d1373ed5c94a1b3312a4dc4a9bce71b12a5289521e8dd444492a256370b37aa58613e2a4830e2b58e9ac21d470d09fa384c9eca50e3515490d11d9ba531b151869332d858990998ea1c9f939f5621066d29625e93c76526b2524352eb50879ad2e0fe990734cc3c35a4e973a8a9246974f8a92c4549626116327419f56f05)))))))
(br 114
(br 149
(br 91
(k 8 5 13 0x1b24e6c7233242c474c170652ca58954064f058f9371332324a25c4bd95d2c52427e90ab164a3c14b94a04a90d98b8472bb1194a94629223654a5d06d152a53a9238084ba472962a5426a3f52886d64da14a7faf89748d318b8548a52386d92cf49ba5f0d94ac61e1b430b144bac5922a49194414cfe1edfa3a6c214a95296499b4878ec254d6435273f94a66b114a4b89125c358aaa554c043a8b093f7e9d5621ac3e94d3a9cd231754ad9828691741a4d6415b2a50ea348751a6029508b528ac91cf54aac5ba83)
(br 75
(br 126
(k 7 5 10 0x11711ea0b244190add1212ac14ab1926e9419e94162c94095399c48324284a3d628b1d23a592415b2286c948d055881ece6b107558b750553cfc3991e22ec914136917a8b64166dd13a4a9335539cf54f0f)
(k 8 5 13 0x43db2b120c2b9b25a4d943d62bf14a43d7e43c8790f889b562a71622551f478ec8881fafd26a3a2c43dba4240ea996ec3c6aafd4e264418dda8853b761ea5182756c90f1aabf4e88bca47485fb75b3391b2304ea0c13ab65174b1622754f0f38cd4418832cede9093d182752fc8e91e9553840b549523e1649947c84ab4e8c113a4c9830f1d5b21328b1d44c8ea264d59ea9c889aa25444c15820eb054cc043761e414e936ac4aa2fc88a0a49c0487b64908dd8088f375628b38c9c5f8d541874a0c5717f1f12aa7a18a73d8a73a44354ed54883ec445fba5b20991ed3a2c61aa787aa443d62474812c5122428798c8ed2592157210812ad3b0f8885ee2ec90bdcdc918e8b136c95d2c5))
(br 83
(br 110
(k 7 5 9 0x7320c41a4460905418892544aab48288988a14ab270735893a4143790587d0d0a1d444c142e89cca4ea9560895122a55690512527b438794421f43399e23591d327f1054a8ea648955890d13da4935a8c3d32fd)
(br 130
(k 7 5 11 0x30426b11529826b22260d2c4863e295b244499324d91b2a9a5d34849451e27f10d3faa65220db33f1224c86f608b30d93da022b67b435293d305114493309978cf4978609ad5a2532f86aa4598b136459cf552fd9f8ad162fd15b291522a5aa2a5fb3d98c3c244ca2cc4aa7e59c9c41a1e43d453daa5aa12a175521b5126f608a9264549331f11e369061224cd14a69b4c13589913285126a93dccdfa75)
(k 8 5 12 0x44454b54a185d6a8a5ca622a524a425aa3f454b54ea1032514b11222b194cfc3f4d52e8d528941152d53a8b18b858c4653311393d85349fa872952ab41ed5224f4da4b54206528eb044e65e9935bc444886ca44ad350a12b310a8c9e7212a6345e12a56a81d522d52c47b7eafc1ce4243cd61cc89588a92872909d94a2450d3a484aec3d4a45d628f8886110f309b425f0b368f69d10642c5fc9cda916a84886b479d40d6a948acc08354d353a7b7e8fd07a47c54cbcfe23ce65d07f52a962446a87f28a944a65e13b292b294cf4a33f879ad32c9)))
(br 95
(k 8 5 11 0x932a4a6d14202756aa3c112a6c74e26aa220eb410ea4447b69155a4cc46a8eabeaab4d376666711118a913d90f0893a6c6c5478731626aa2218b1d446b74b21a225d244474a234d62ccccf3710f889250dd99a0d22272d52ad3a4cc3724ac53f54549893354ab4a84061ea514d888b19284ea24405e2a59a9c487884a24a6ba6962128978b1491a1e48e72fd47c5c2944e98d1e4cc255baa6852d35d22929d6ad0c828ab5286d15682a5662524fd2672513ad51b2a4949a3a3e6da6a3c8e41458d244453add2224156235602a520a31525a691d53511a4a24cf27)
(br 65
(k 8 5 11 0x1668f16656c3c58c2c9c9525693920a9cacd1f33088c3e16a5888ac41628f8886ca95d2ab0e944c16666710547858ccc82ab441516e9528c9222444feab13d74c1662294242e985bc4748e999b24528eb05a689d10580ab5ba374859bb4d14a162dd7eaac6c86ec460214a44c446ebf61f0533c9c82939748e91d339999634e4559fc4e4e5830968782589ec67f1ba78a22748f1b1a4ece3f4629fa931d2414ce9c8e652c93919b424cc55693a275627b0ce2c4d520a3b202f13887513d35b64aa3a4c943cf11e2ab3fa951f17)
(k 8 5 13 0x2ae96f11569a8b17eb75172fe5de8645d922963ac5c5356b2974323c9dbb1f078a24de0e964c2c64b143747b99dfc4bcfe1932f4591e6e112990b9bc4dd239ac6e90182dfc8290587d0e4eb30c59b8c511d3891dd207f56c060a21e4e616444e96294d1f474925349495a6722c61f0b0da4eb148f370c5748a5588d54c61e264c5076a54c462a3e3166f4d23c9c1635191874b166e27293a1e8992c5d9252cf1089629090c69fc2e72273111d2c1105529826730cdc53444ba58a315e21627f07fa69fa3f4eb339cc5c4c94a202752a29ba4a5d0d909ec14c9015299e420ff114060a222471b2a54a91158c9d568f))))))
(br 133
(br 100
(br 89
(k 7 5 10 0x1fa18a49e6f2574a445484e512e911f47c854a47c3fba47e899d0dd29131d7c4782166e911121fcde28693cf50a0539b4a35b47a95d3290ac9752227a7711e5383ec864e917e8776a9d444e461dc3b9233aa2c398251b512e91e86b21ea704712c89918759b9de5e99)
(k 8 5 13 0x7d24a892974716f1f1214c8992c47e922225332f9185b1371c6524ccbd4a116a911245a94948e91ad2933a445667a48dfa24a55c743692f2ecf5129915f0cc4caaccf4722a2243aa655645cde26770d5246fd0899fba4ee0ee48a234b07527e9d6ac4c5bac41299fa45121cc8b2c4559299f84745a254ae99ba0c22b334583fa656e3f45bc349187744c943b86d5bcbcd6454a516f0d117255884b1578a91592a1a8b1118e9118689d92ac44c8a8cfd1223b3d11622eb69fca494ac4a89168952ba66e29457d4b6310938d2c10d14cdd4a424fd1fa1ad227191a2e3e8f10d488914786b23a594c820e260fe917499c20d1f908bdd6dd28f52836a64339aa1d532a5024a3d2d97532893b9510754cbd44a54a296fa23c4ccbceb0d2221ae52474264915294b36ca5d343091132730e6892a26d74cdc122d53a86b4cc4e7ea7))
(k 8 5 13 0x202a72dc13b253a88b16e4a64b154fd2a5553f58cdc246953b8919de4a30458ce497a4a254b145c550fa389f9dc27f1d2ea9443532528c221a3bd2c43d328b8a91522a752031108b18e2a4558b254a9250ce1db2528c543ba256230489182611822243eca54b3974a3e6e054ac5327727e08b88da49f93f22d4ae93bcde26ab0ab95794d0cd616e9b94f2f7a9270899ea9cab94e13f48a9e53431aa2934d5284c820cde7f52ab4419f6521822736508b37ca54a7f09145a263b3774890d1c4a5233725e2463a90cfc2529199c8e14d94d4474a96839b8a514a0ab52c752944ba43b49124ab4599124bcea993bd5e26f1))
(br 137
(br 85
(k 8 5 13 0x1dc3ea2c970c65f6963753726f1741a743d8fe2a41feaf258b86eccc6b05b3590d1adb24745d58aa4548a9456ae9f915829372a292c55ba1f4376ae5d789fcee9903ea0a991213645d1ad334b13f9b8a5309433b46e9db3f22de27f1e24166602cd5cfef12af058a83588ba19d44a5e27d76aa4eec10951824747f9fc15b206b8ba249762ba44c848d0d6ea64ee266163058b8b110599a2cee7b305524bc4cac41adb3239c92efd)
(br 69
(k 7 5 10 0x1fadd43c649ec9986ac3d47099b5ccd6637452953332bcdc6e9e23246c93cf148905246997e828cdcfd1624cd7f051fa3f52976b244c68ef1549dc1d5625f8d9158bf498a3a427128f0f9a8c12648f899ad83ec8e72456965f9ed5220a4e6467ab6420a7d5492aed2460ee41da4ea1dc838291f4cac4a3c3dfa97)
(br 61
(br 165
(k 8 5 12 0x17e910911e29d418dc3c5324ccc93c5227722e49a5c5f84bc5e3e14d8899474951649e2998ea9c2fcee17edd8b8bf10d3b886a9ecec911d1b9174bb76721dc4e9262b54f1778ca4888bf3a4ca30424c443eba60a4e49ca5c776e8bf101879950507735891265b24453add31cd43b4a764882c5c91a889ba0cbf0933c5065fc5c6a93277020a65923b5e2a7248264a72dbc43c54e45c3b93d06d53a84ca9c25d4ec10d64c54ed587aa425c8ea449088994bc5d224c4e8a724b2622c5)
(k 8 5 12 0xdd244991225d123471061faa3a457e6710a2c53224476b24a4a62262fd3ac1552770fd588fd5fa8e246fd2b84e4ea778fa5c4ba8e2644e94313b31bd8ba6353c3c538a7829454147ea457e0a959cdc41af6670fd489327727247d3a4549caa532a764937115489374eacc4c9ddbb3309722a292a94564a90a9cb63a44caa515998d92c4195fabf07ebb4eec90ed23a7eac4ee2cc3b5522c5fa776496e4625c7f0993253a6c89758bf43b87ea162f336e8b306b0752dc5552772fc2a62a7689742cfde35b))
(k 8 5 13 0xf109d94c5c6497e1dc9f5266f330891d5493bc7c2fe2e930a249a3e19487a663a092e91e2c194a9c5f85fc5eb641452876c152343538a72c49f1ba3e9d37f22e2fe6617f1749844982650cb0553d0ce3350e949844992326667747c1d5128ba9c3a506930d54987122425d8275538ae86162c9112f10e978a0cbf0c93b8e941ccc9322a2253a1122eb04eaa733aa4539e2c509f33899132fd3b87f0993f6af7310a59d1733a0c4c4264ef397ec8dba1dcc5024d52c12664630453a667e5b7888124648e5264a7c9ca3f17041a962ea7067a386ec5e8735129324789935729c528e944c5e86294879448aa7a456620ee2649f32b0652f110a3b6f64a622c933aa4252f15684f94ec974b16966b))))
(br 145
(br 143
(k 8 5 12 0x1331aabf056a4499548ad628dd272997e9dc2c4c947adc8297e3ba5c2fc2b60a2b4c92fcf67720a2cd3297548c913358a3c2c505ab901999926b5b91d27b0512aed17e50c4cd57b89d44ac149ca64eeb17ea2c16e027e81deaeb7272fd5885bce43bbf5923f46c8d94e69a21532b71397e848aa4c5a69322c56ec90ee1fa8f4aa5e5e267352c699b1484b544a854a73673a92e4262efd5fd6c4589cc74ad3b880ce62e2fc4e6b6808d54bea21926b29256a027b0d53ac5e86775498a2c422d320b69526562dd20a5881bac5ba28b4345a3c8e9b21c48b8953bce56225e4551d9c939a18d9a888532649ad6f4b)
(k 8 5 13 0x325172dc2b62e4356e6b0fd5887eac4ae558c527af11290e299369227eb74d7271162034b11d494927eac4d7572ae1ec5bb14628dd2cef51627b5bc5e969322eab9254e5171926ed5d6231556354324dd58adc434c928add589c5162dd390b15bc9d062c492b14b2892ac45bb26b68b18aab12558a0a55a0e6737092cccee40480a6f2109bc065e3b493c068705041a460299dad160fd6ec9c4793243462d3499374d64bcbc6a92e314fd64c86b6b31099489c89d84d6e6a45c48897456ae999ec1b62aab6290108ba745361349809c5aa3649712749a2c3b84a9dc47c5e66ab131ab827593579282ad8b25849210abaa58b258bd6dfabf))
(br 85
(k 8 5 13 0x9507b250dd7a86eac64a671254565e1bb39455634714a4550f1160243e4a29b411123e8ff5507f82af6676ec9c4aa1e0ff0d375822c5397ec5c9c9110c18ac16860c250cea6311592836466c18299c50d5b0f466258c11826120a7f31858c44446b3252a9de4e454951630f0b1448b1212958ac94a5ba58a06d62a54b11091b58a5894a162c53dc441ed522258ae941cdc454dd588c6293274558a1dc8b0a50779b9564e24a9524a8962a3e2224448891478549dcf73122245c8ba556218d3add7e8c52945886162a25d2bf)
(br 95
(k 8 5 12 0x24c0ee5d1f4a289093529290a91c47f1744d4425493939015ed17154e2d51ba87838a24948c620d1f0d253d0e2ea574829d3a6311e2454f176a83ba3c3562a504dd8e9d418a8f3b8c52a4aa9bb355383898b5593d3488967291fa6a9d21ba85ac8e9448931d28915eae27480b54a08aac267ae93f51f17ad9ac11259d0e4e1d34b02a9a47e9d52a8f3ba2c374498dd3a512a509e911ba418a5222dd58cd4e210ab17e893224a09251d46764a458a1748787d82a9445d0d496d25460ae90fa1c5257ea8e2142c60ae99ba2c649056c8d974a45527b)
(br 110
(k 8 5 12 0x3fa9c672dc8aa4e1c64a22b356084cc9dfa49d6f730b79f82ac562e5992514a3f4eb3d1fab153a0c5b85ba0c2263e5d9784caccb71671f16f37829370c2775891516f1d16f1707ea9d072f0990754cbf54e29d06444b79bac6b67b115364b111d6e254b123a8a9741d5058092941563274188aac44762ab72f7278790559859ab75f8f880adc43cea6cd6408e910849fe2a5da1c14928a523e8289ca562a515bac45ad6e56480adc1451e5648a9456eb1ad9dc454feb39ba2c0609d4d663938224b145c9c6c88b5886b24c45ac61ab712a878349555a5b858adc589831d3dc5c16d4a3a8304ea6b22e455233531a9e863640ba5bb6489a1c14145435bac42dd627b29e6e11f1702a8892c48e8b47c9c588f64142ea6428a2eb13b91d1ec4c9632720a07d6cdc63a5364f5135ade3f4b)
(br 100
(k 8 5 12 0x2dc9788f5888974a9c416861d29141874c956737092c8566264a1a254e20ab39bc7c20d498a96249c0d72554bb5664148aa0aed1d22a506b19b8588b392d7c29288c16861494460a215d3433b967378fa2c195661949924a50ce289538b704eb14c254a9d06495390e65b90d88ac49c91d0a594ce6c6e99b937058a2a7f9ba3c3a4b19b858c5506b70832949ba664247c4362a7529562774585996f1f1323f46ac5522a71172de3e2648aa454f5522e5b8076a5479cc3daa4596128a9158bd554e8335d6c45d0625e717a8b7314589c4589123a49d2dc489dcf6839b8549ec4f9d24d1622c4892d9c45b98a1128b38a3c8b8b15b9ae3e1aa295d2911d21cce2891d2265528f89922a6322247d4b17a19ac1cd32264ee2758a0d699549ed4f4b)
(k 7 5 9 0x4fd2729c16e8b58cdc4064e8b858c5d4e3542396e8b11788ac66f4b14e222b1808ad1b30d14a3b844aa456a22a51124461b458ba9e96162e90e9549ec5286d6a8897488a95474a25162b23a6ca2c486a2623173dd2e6f05)))))))))
(br 120
(br 149
(br 108
(br 126
(k 7 5 11 0x970f635a9c25d4229c3da845f951899d53b1d075315421e45591d2631b10638aad7f354ebe41c6ee29d1d10f53d544f44bafce2246489e4bf53cd53a46cf914f4d2aa44d4d7ace432845194d60f71b43d395fcd5ba9910712e835f91d3291711e3589cdc57e911d248ce281a282469a971233162843d7e9d9aaf412f0f2867a2457b05)
(k 8 5 14 0x45cf626a3b448913eb148b9f29d2f4476420fb4d4a60aa50919aea64dca78282029d4766a4de168f04c61e9d9aa9dea54443d4f0510f4bcd57a17e3ca9c53c744748ecd57e710790f53cc3d4e7f6e90517b3517a3d439cd5baa717a2ad556eafe369929a27502252549bd4a175210fa4fe16434c85fca5276e826ec590a7e1bc8bb692146e9a7d106a2a5245af60b07037a0d422853242c8bd34a6c1414b8ca6a83a9828a7d41a864f1d52844aac49e9b516288caa2971073591e41a957ae9))
(br 110
(k 8 5 12 0x11b07c9e532264e70f0794e4c63553587c9c5e9322648d8f987a74f62f43983ccd61e99359fc7c87ca747ca666a292bf8dbf4488915e893a869114d8c8b389ab54a49c712945389d22cd70f0c243d39b38bf2e66b939232733d10679a1a45aa35445e97350bf29e968dc648ea7b270bfb395a2fc93a0e6b45a7244cbf8cd144bd4e2cd7e27a9ac9c31a9cd70f08a1ea26b0f22a9cd67f4cc0460a32264a713252a6a8c8dc4654f0f2968b823a654e7f35838a644cc3d7f29)
(br 106
(br 98
(k 8 5 13 0x45c1d48bd24d645ca14187549ab42fc379713cacd261f52ebd0b34bd175692f17e8f25c4650a9f0b223cd7235e8dc504a0941599aed21174e9ae462625ecbc4d5174e9350852052ea75eafea214b2f85823e4e2754eb33e45f8bf53a5e7b0f12e4944ed753dafa0a4644e90f598754b9e57a2b70710a2974724dcc4ea8a3cc943ca8419373838bf20f233d87d106bd4b9d69b21054a9cde324f61314f5f27b508b34f81be26f911b4ea8e97c65022cc3daa265166539217a9bc4eafd260714e90c938a7878a791a151e16617b6391a9c8cc5d060758c91939afd05083549432105fa9e1e216373d4bbf42054a46d014b8e906f839ad3e25d3f27a2169a8ba0b630834baf48b91717a973c829e971735d264691)
(k 8 5 12 0x324a9142fd2449191b7ec4c8d9f22149d0f94090aa1399499cafc7c8fd43cf9399139c897a424892f87aa4b1bf49295a7e8bdb1a9767919ac83a4e1cd513d5325449110759c857a4c441d1c478715f943270479c4837ca4441d672112f9bc3d3a0bf33848c9d0f1fa87afd1ef911ec124e488691522a4d34d90c1cea24e11ea1c3c87c84e64e5192469c927a4c847ccf6c66b20e8787cce6c6bf53c2c53835c9cfa49c89acd5a2948cab46e294608b34e8a55fc2c8297ea71434e9823d54a27a132714ea9e466b879252962cc8f4b8ad14a9d53d345294983a1f0b14a5160e28b4947c9e424d45fa5c87907b393d43e1628b0793883ded23a1dcc5687912ebd3a8a50ea49cd70745d252301))
(k 7 5 12 0x15a52d14529074857a7110617b1717a52bd6367f03064ebd0a193a963a2a2651668508f939fdfa11d9b9fdeb0b04bc657a648a2af66a8588c8b35166abd3268e2b6522444791337157132264c5ea4de6a262c912138af44793544aaeb62f65249b39172948da7a46d4abd2329e84dd3e972957b453f6a227ea515684a433d13e82bf64ac5))))
(br 137
(br 165
(br 59
(k 8 5 13 0x121a3bb4294fa5e8a98a8d91153fc65ba991328d9158c91b0898ed0c22a7522cb69b8516034994aa5dac106b32a72194ba4a431883216a13ac7448b25da272d90a5359fdbab70a114267132b7858891943293126a45b23660a5bc7d26e4fd4b0b0fb297a89f3057ae90a98e931a38bd0b64891950cf54e116a50339acf29906b29c296727f4c8a548d0e022a46b0d24746b2927554a2c20e3a1473dc649eaa4eaa126e9883dadca93aa45da264538ea1f4549317c9d5221394f6ae5b2ae6b4c99c45491284eab785b54294fe3b515908751332354899246863b56e05d54a842dc48542a39adda913d85d2863dc04908912a4f62447f5bbb5160a1489060ea50e47573599c4595735ade16ad)
(k 8 5 15 0x59c29ac1b39811d291bf80fed5a69da94c64c527a22b311233d1d3298c8ed45616574e94a58b7faba7c48c3fca6864e5ab172be0756ece44c55ac50c998bb46e89f529423b55b29b38d913e6cc5449876ab51608976d5d3f310a2b75b3390a14288b27d4a1035756ca6fe57c365164fdfe7ab7082d9c9b8b3c65baad26e2036751d37a6893262c582b5431462a24c2e9338748dd356726105358ad524cf7378b845dfc85cdc18b1749d4c7690b06e74a4d5a18a891267b488318dc4fc2d4261045da6fe0ff0b9bcf56e830314f651ea6670f7176aafc4c939a38ed2d853663678d96923a9e8ed295131b20a15a794c9ee7e47441a428e9d220d538a9825b0d526521189ec74ca48e8d587cc4274f73d14a1d2a56c90b7a9191378ccf50b6ace4c6272b4d0c6a8d523b39529ac4069a569438e9ee2ea7))
(br 141
(br 83
(k 6 5 10 0x1ed0a3cbb5290ed4bb243165f011061e43090283599671224f58b5325e2f7221e6cf612d91c528e93f89d10aed54a24748d9a185fb563339)
(br 59
(k 7 5 13 0x5b2dc6e892bb60eab1ba2be852be91768a56c852bb48917e3b512910f52cb6552242a127c6eb65fa17a910ba112916ed7c5e87a9f5521b2dd4caac5f470e23b5aa1c47ba380b3929438145922ed142528dd4c922d910a4056e07aa518242bb55289af90104cb646ea24f7475f95c488d5528911024c964809b21749128e476ea2ebe2247697a590d94cb75567f)
(k 8 5 11 0x1ec0c27d4f8bc315121c4c293125252611d289af8fd4a60e20479099489174718a908a93f63a1c4850e25b4f8c517a990dd3896d22934bacc366a61b3534885ece51654d261014e9129723a93ab89306eb65327b062c848ca452625290922573dacc488fd1bb191bc8e4ba2e8ebf06e3f474d847eb748e3142760f3f2329cd4cce4a47ace4e92dc768d924a916e889089488dd0a364893146293f6ea74cf4717823c645688ea9042ca4ad8c984838f6670c5748edb08713f5ba13e713150a9708e4fadd261b218a9130d9c5348b18a61b3adcfe83)))
(br 135
(k 6 5 10 0x1194bca489729e5f7b14e29e5e1ac4ca72a7bdda40ad82a726353d4c286ed099a1b7491ab56e0c24dcfeb725d06132975f880b54bf25c50dda133436e8ed56adef68b0833f8c1a392eab)
(br 159
(k 8 5 13 0x7f9bc6483c9416e773ac743f45bc74eed90ee1dc24643075e87698b251dac91d2232c16ec7441db3392d89ca5c3251d0756cce52e431da1fad99c89d474de5b3d90720e5d20e5bb745b9072dc54a0c4b9dc7e943b8d24ea242ad28efd5ebb42dc41cea973b85baa483af506d945d6c9c98a186ce0d651e62ed1da1bd8a61838bd4746e83fa9672d90c1929923f63aed1da83a2ceeab09d214f5262ed8393724307598448fd9c96d4e0de55c1c55e6e1be0eb31425e93917b5b2dd168323a20daa2da9cc210aa726e53ab4b709d289375985b53b567a0ea5b97a16e8b56c547492316d324757af51ea2b62a23ae9122ad37a9414ab74590720e8b0fa430febd4888b26e4e647614cb542466b218b716efd45a14ef0b)
(k 8 5 13 0x1223396e1b2fd0ad4890a4caa4375124cadcef231fa1857f1064062e4fc1c7e850cea19d22ed549de465b0fe4c431afede4c491a389722ebf1ba48491050ca522577688e9d4a52445fa62996c85bab464966f91b25bce543bfdec2fc3fce6524a5178083bc8ca1c05aa093a1afc448919052277768d510791b258a5bad9ec112e93f89ca7427d82ed13ec50ed3b9fcb6ab20e48c27e737fbd883a7d062470708e9fdaa1826a9fe2b37598631222248ea95d21f252a449e9239ca65aa5b115978850c98aa446aa3ae99b84489cb5522575326b9190cef0b)))))
(br 133
(br 131
(k 8 5 12 0xa130480955456ba1d67e911069f95515baacd5499393591bf464927359474d464c55fa14ea4a0298c9c20cbb1548b5445512295163d49bc5532264bd3c937479314546f35b6420d160e2d98c92f9489aa2c292919ad1e364c452ce421442a2dda4c5ab490fd24444a2eb73593afc27e5eca5ea24ec52526a9292458a7d1320854f926aebd9a8a0cfd350bd9fa729ac9dfae9094a148b5e885315fa099a38993ea944caf5b24bcaaa620634788314e80c8cee1f5176397d34284ee45a622fc45af66b4703b9d4de262aaa741a4e74d0ea22c4e9d4babd41cfdab21)
(br 155
(k 7 5 10 0x45431871459431921e274a56aa0c43c4991eb72888911ec180862addb20f93f9dc48899404fe8b11e18d3a830f917b353f916b36a9e48a901455272444796645c3daabf0ad6a93d4d57a27c5bb1429b399fb56320ce9f13e4f56ec507d3f87d44bd6521dc3badc4f8bf20d162246acc4ef4b18229452c9d3218293a2d7b3507759852adc52a26ae354a5488464eea56ccfe3ae9)
(k 8 5 12 0x4848f2ae1fe3655c419423b46ac05171b909dc458d69088f74c9c2964209952c843bd2daa0ee513c92f7a893a9447542107491068f93acc23af54485698b3d9493249c52a0c995ecfdd2a70b308332662e99387ea3a17a7e9a642e920267a38418e9a489980a949e94a17a99809de5e05e9db39529132f132233390bd8cc85aa0ef210e990a2515478d511301052c85aa67a59011133d0a56aa0274d246cbd6374714e2ce7a26459b560327adafc9e915224449673d3a4ee46420e5f1508914b395fc6c2267a132d92257e8b1d24d63a5245fcd63617f1b3bace8e55c265170f0d9052d34a24cc64bb2f13260844bb4ad809e56e58d0f0eebf0ad98a462fd4a59bb41dcf3010911de721357ed2636a588917b6923afd9fba54f43)))
(br 141
(br 131
(k 8 5 12 0xd93a4448949d4990e6d54e9154a5412a67ace5b2bf0913166a4e4890ea7ea75ba2f44ebd420d3add4e5b215648cd47eb65d24045584966a976ab14d90c56a9b22f90d1c6c87d4c9016a95727293c047ab64e22f499099464ba91262d97e901202bd1d480b658a4d498a6abd04ccc5fad9030a7d7a7aca5d256cd918a6c871405aa4b0b77a9aa61908496ab3f0836ca4b41127809b2106ed24248ab552244ad1068a9b3277e9bc48a2a286fd1672576a143a6ae31444906edaacd60a930ad4d43f4bdd54e73f1b3430bd6c9e60a3147aaf4ad7489caf46e8dd9c89c1c4963f4f626afd39c5d7ea7)
(br 95
(br 173
(k 7 5 12 0x4c88948c542cdab011155e93274b644c91e21440566d54e8909cd49539151bb356cc64908ee14af511d59af424eaedd94852a4448a6424d3a1669d39b560226add03eb7532f56c9c4132f56caa40ae931ba738a91522a6ecbc1dca78ecc44889d13b5539cd5b2fd09725849b560223d921d35359c294ce2052e1023b538eb4713a74b244968301398338674e9263d4eb4713ac92e83eba512c5)
(k 8 5 12 0x1221265d41b144994d4193980b5414ae941a249aa4af914a20d7a12293123476288324c51e73016aacc6c926265fa1dc6aa9c19db2499c4fd419472329359b74988a51fabd538aca6b691fb47112c92458a1dc92893a389d29464cc4ba193314944994f3d24a166bd536334739b14175228cc55aa0751768ef50bd3154f311062f633156c84c8997e8bd3548c9748948c5415d7a1ed31272714cb6412757132d938ca5bb43))
(br 89
(k 8 5 10 0x9a891498912154e990ad3f842c3d4ebd0fd2b85719297628fd4982b53e6309f27632bd3fb54495062634d29e7a0992768f3d80845a8e7707792975da2b49d12692b1420e6a57e4a5d0d21dd0a53447a5eae24a772ebb6b7210c514242a9e7a10b25768f5133013b6870520a20d7a294214fe27c4fa3b5738af482ab4528835ea9e523247e935a3893c167a15b3d949314d5294f4b68325224489418bd4bd0c9aa524a64a324adaf8fd13ebd4bd6d8ae9)
(k 8 5 12 0x2245364edd1271eb176ca4c49887adcf632501448c52744cbd5b24043669aed1b23666a404ad8ea643f9da6caf5bb3d25264a02126a522452c05b30515a27ac5050912a9a3c96421233d17b496e832c74275da3f57a48c65b2264fd1234cb65ea3546cc742650afd27a4f692ad0833048ea5ce6204529c4799caf5d21b30107b8c844a470f9e844c9c76c3c18e4e911121a491a65225e61f3d6e89d0ed3dc6449c914c8bd9eb75b2790e62647ea5c899e825d7a7317b29a48bd10652e3aa56cba686a7))))
(k 8 5 13 0x4046e9fb3d55c0ee8ba442464e5b8b745848c062edd35d2c93a2e22f45a5a4c58c8b2c68b8405ab210ed2e901c0d8d168fadcdc24e3b60b43076a4f4382a4d161ec5ea3c202d51fa0b6996a94cd7271fa28aa6ab4a6ce4f52ae264ee23c9d116993cc05ab21adacc18a8fad85b9fb394992518b45076c64535ea76bf6b7393583151f5b24c1c57a4d58a0a58cd35b218a4e5fb5b052ce54d292b4cd6b6bd769ae4e45ca2917a09ac1ae9ac912fa6c043153ad9908c507b488eeed286629016c9ac9382c1c225824c8dd1dac13c84de4b3f22f4b27283917ad9634fe5e0d98bd0e96793d862891266424f4604d997c66ce1ed66075a0c1d198b88aa4436552990d99ca0f210dd488a94c8d559cf64f5b0d5488d52b53216c5693301a191909156a33438bd2cd6a7)))))
(br 116
(br 108
(br 130
(k 8 5 10 0x86c9c8b8bf9a9370958baae3e21b27aaa445fa3e538b729c8b14a62aae6e26ec54249b8ab58cfd071d13fa48a54fe67130a5a192908949c9e0e47c2563ec11db071823b60e20eed44d55222671314289b042868231453c9e53078e9490b65d0bd4ab041bd07074fc6c41e3624489a2444c9744add8a41d13112ab0fd8393e8b5e8b72a7070e68f0730fe9147cdc2ae67135288cd3483a2c9387ea860e9f4a852aac93a9a9312e266fd83a2c84a0e13533a964e0ba9505d4264ea599a84084a7cba896289bcf426b6328b3d35c9c3988b448a6cd4ba44e8b3352add072b)
(br 95
(k 7 5 11 0x152831520ef373384baa506f51320932708ecae4f3712e8e929474a8c9e6e24e83c74e212e812250755328791328b08b28b1138a266abd24e4b9524845e9c48d85d9aa0c52e224085d0ba33418ab42d7d59e6f1d4488da0522c5)
(k 8 5 13 0x20d1322c9aa4f2b0ee2535b4d64f0b43414b39948c18e952296b712b5ba9642f50a511d5b9de662a51623b2785bb44ae7a08989a0dda0549dd1313256142778999c0a91fe7e7789844cf656838e84491b4fbb4fd4a812f1d8991d8f8cd8a25290bb423d821944aa6671084a54ef0b44af4858fe0e7094cc8b899a263b11418338a6831424fe164fca999c74eea51338e811e965d0511ccbaa541917117a8cac4cd122054b1d47b166eab04e5828f12620d134b9957a25ca907ea5d02916284ad2ebd12b20d7afd1064bbb52a19c95a5c859138d89720516830a1d2c20cd290d757a2ae7ac511341a4e20c50a9c53956122a742d07558dbb49f85366e77858516b6a10a29aeb68393c754b19)))
(br 126
(br 130
(k 8 5 12 0xa1c744bc7c58a0e2b4c9192b18fa2c5f8b1838910c54bb263eab1062e84f84ba1592ed09764ac5160ff3f3241ee6664ac44a92ec555c4c598b33267e25e5e0733b993512822ce12c5226214c983ac66626b2550c4d4fe2b6af130c95888328245c9c428f2abcd5270725ea77693f0a92458a5392f29e92b39e89f0ad9ac1c2553e3b453cd55ac18fc6c2657a132bd1d8bd16383a2ce24a8418e3074c44b9314ac7c4fd2e4c4e73d58837a54b7098c7d2a24c835b9cca691f83aa42dd0606fa6c7d2a122b392c9c13348b256e2446d27f3392a5d8b2b)
(br 100
(k 7 5 11 0x46d13162f511d2323fa0dda226b329e8aad05545d2e22e830a723839cad068f56833a7a63018ecb33959178da5c37895a7e2f2748b14489250d68dc65da257196287707789a0c42ceeb323662a5c1457c8aab1509394b946be4c895a7c4ad3e910d64bac62e85)
(k 8 5 13 0x2c41dd1b8389789bb427f1d83838c1c54a0d629512e41c83107399e52a12b0712f2554b1458854a0dda24c0dab192aa58a038c6e2eb111758ce424a9912e25e2e8358cad0a045cad6299122c527a06992c6c5964b0b24a4bcad7a1c50b0e32b2364e66225c42e4a9c9457a46d078ba0d6285aaafc55827d0a4ba2ca3aadda09fb4aad8a1573928ea9b142f6b627d56ed9f8569562a6732b425c954fd447ca43475eb14071a3af50ab10854b850acc97146be51c51102b313ea3a5d7a2267f2434755bb412e55bb522156498ab286ed3ba553f1f8d87ca14950f910a97388852c6958fac423d6210b6314d29b5b41c9df210727598bd107212b6b34bb165719)))
(br 132
(br 130
(k 7 5 11 0x24e49d268323a48a9d6625c8eafcb129e873d0a756c7cac93f49414b2792da4fe1a5222f4315064c42dd8a83449b5625a4a2a549e852cf6d2718fcac22e8da9e7a26e5b93724d4b3d4189312549a2493839a0c939a4da29447889419b56ec50938631b52ec592af6562acbd29447922932569bac429542a71592aa1eeb23d9fb163a29c244795bb155b33)
(k 8 5 12 0x26a29cb11624d4c70b8ea94ad08e87785a254a2c45296220c9a9dd130b5e81dd5b88a24a526a4a823d132b3caf45e9074a90b548953cc758aab13d49cda318b154859d34630eeab85858aa61a0639986385a9daa1359c88b8e88eccc639bc2d7a267371170e6d536d54910636a95915933c948b9b67a1267327a1cc224f26792ccc294899b9074b5ecac2965b448195079ba24f248c758abf14a14ac55682167aa72c425c25c318d28342ace8ec55e8bf1aa7125441ac46a93752c55cfe3a2429722e0ce9f4ba157ac5958c50d5a6ab422d5a27c34a9d0abd17ac11aa27f57256638e91d1aa1dd3f8e9369a28e692fd7a474c555a961719))
(k 6 5 8 0x14aed14e3b92992c640ef451567f5e89711f1f49825d0b35152a5ab425d0a25c54c7cb34fc95da4a476a3e912b54f05))))
(br 118
(br 126
(br 137
(br 75
(k 6 5 9 0x1dc6493c3ba3e7910f9990f9a893abdec43d828b0673baac98a3e878649d6b60b33eb0447d0ac943d1655c8c4652a127195e919828770a982b04b64590547d569f)
(br 66
(k 7 5 12 0x8342c8b2361166b11609d3da17573ac8d422364fc91aa60eb382ab49984597f5710620d3f1b8cd1c3d8319ed3a59c3c28e35d348cc14fa0c61f69a6b4e87d1ac35cf5224cca9adc2456f3d418b741c41c2d3e06b41add1648c910bfa4ccc2aa2c5087545964eec9)
(br 84
(k 8 5 12 0x3f906670c945906b70ad458ad4a9dc1b49d22d934d23a4f54909192853c86360ef4999d05920f7472864be9b5b0b337c6e322dc7b304b38798ca39250913688b24567211610da6f488af9dc8345d0592304b310659a2c609539f9258adc4192b745d261e4fc49a36324bf36516534f65904fe0f5b2187d2b71d599be3214f3f10b192489dd675753424b43536b69fc64abc86467511f488b715f999dc4cd9287dad1629d072c4ab95f539bc92963198dc1451e7a22c2467d45da60e23a1ec4663a64974fa8b254eeab)
(k 7 5 12 0xad20a2b431633479ea4413e791de0e2b646950c946d3e284bf142c945829c55c3d060f6d545a846493e2ae1e9d09d3da3648516ad12f21eb34e8a119255a753e20ea119259ab51635b490756c9194787ab68b20e41c6ea624a5687d0c982ab46091d16a1142284ab40a7c4f90548d5a9528a4fc8d8eaa18c86f3660a0ce50e467564a44ef15))))
(br 143
(k 7 5 11 0x1422b68b4a9d44751e256730b1279e93da4892cce424842c51e59c2e724cc9382ad3b2599d244be9225f4985ce6aac90973b8bd57c58a5d4e27c512ac488bd0694294d3e974ac64908ad4a845a84972b692364c927d5650c4bcf42ae0e4f52e950a7a6c8637051193257e58d319789ebe49aa7a17f57b3ce64a4e53d5389ebe413f3150eaf1908b3a8754b8794f56755ce52b23)
(br 131
(k 8 5 13 0x4bc0eb63478b1d2458ce51727139a98a4a7353929492ac589252c4cf3993ccc4fe4a4cc92cbe92162ab25e24b5955c2e72c90999495ae4f0b5f8b595342e2abfa6893ccc8e8c942e4a41ac43a8abc2e4e9555d0449897107674295528eab58c644a93964aa642d6628a99a4e8324f1d4583d8851254ece6c62851623c8b272bd5880b677abd047ccd45481a9557aa68d655ce52b5bb389ca6a49d8b5b1399ac2caa95b2b74d8c82ceab0b0b2d9c8b117532ad6e72bd97c8c9888b12e45a16924c49ad25560b35488b11664a16d6324a955d264a2633329c989268b266ab918366ab4111e2a5661bd2a13e693641b52225e332741a4c9fa9e3705)
(k 8 5 11 0x4c43990598d6449d0b87a0b492162544aac55739021563239c88a9dcf6c924e8d9679184fd7a304c70f236c923705a1a9caba1e324bd97899a375f908a124490aa60ab321e43ece2ac930a90eeab8ed6eae20a4ba843daac4150a9ad0c9c9524e545649278ed6e663e43bc5414275162c93bc9c27515115aac9d1e67064a73218aa4659a1616bf09512b570775a6ae1dc2551eab04d24d2e8b93afc4beaeb3ad85eacc97a7a23a4ed0e7e7b5390512a9e88349c8c3b9ec3d848a5d2aa19b2a714210a7f4192e0ee4167a5d53ace3719))))
(br 108
(k 8 5 12 0x90c6443d2a29452c9c3d8b152a9c1d52258a5632232a711d414bb150c253853c6563390759ca9a2c53a55c9dbb4320a415ba3746ec15222c448a729555c7c455398d85d24682ccc29d422c50541c6d520839cb74588b1829398cc6c1622c64f375092f0c60ea8b30cccaac9d7f0b47c1c26f056e848cc54e08db74ee9111b3aa86264148f922dd0916ec6c07a893b92147aac1adba8389141e36639384bd0548c7c24505a1a9c6e8891ba913b89330c4cfe44d0721e9ba3e16c112e25e0e47d0f08f50c2e9222c1e4910ea8f50c2e6e22a9f2962bea545c7c8e8a12949bc1d1277058cde3a2873787a3c839052329cc3d1f1b6e89ba843b8a18d8b12862a4bb742a5170f8986b0c67507382a947a92782ac417493a671b82c1c2c4da415162c6173714a2966b5084d5426146e1e0fa46e2aa12ec4d06b7)
(br 135
(k 7 5 9 0x49d0b17a26f4182d0c18cf240442d7b2f23705a1a9c2f54e3593725e4225ca18895492f1b82acc4b8a590aa9156548af471521533aa7d1252c8550adcd61fc3587b4491b4baa44b8fe0ae7b0f6890f69754d4d4f13)
(k 8 5 14 0x598a73caa447a4e5392f2971f29c5684fc7c8b356af13548910b399c849a933908a7a59e48f80b65d3b9ee6651c6512254a9e9622e17139ba8414cee49c4d6731f9086b1079a9525e83fa4b21242a5cde8e14a7f14947c7da082e9f542a98e9de26ab16e2dcee5384d57b392e659ca65e4d49aaaf2989b7416f13a5899cdd07297130ab83a27579481ae971311345913a5ab553051259089087f4863a2a53e77898f52032f20321918b723e18e6249e02a71660eeb78fcbc8095f9485b9dd13136e8077352830724f4347967250a794d542a9274b85b126538387f59824cea891e4a58226f277abca6269f28689a9629c238a737ca4909e4fe0d27754ab4548a9a88aed2c2cc9124f6719d1411fa2a865b3b91f579483b96f1f90c060b1b))))
(br 110
(br 122
(br 126
(k 8 5 14 0x2544aa4c10a4ad06a13ca9c9c94e09f889e4319133d87929e57394eb544788a88f4cd2b9c9d65ec922246d175991e43c55ce57e0853a9dc87c4445eb645e4648c7311164d6e361b4850ea9510a5d29a4c54d21f1133911649e6573d538a709f3c89f4ec44538ea44c27d57354ad3b398f90f0ea44c9f4b89f43c1e4cf3d39cd49585d12f3b96739d36464ae1e26a770ab0fa8fa5cee7589ce5b224642ce42e85d5393f1563993f3d3a93d4594313f3d9192354d330973bcfe2741116878a78dc462a9922a89a623c8974c44fc9fcbe83156c8aca8e7526b110ea1d63613a752ae4603ac566765a3b650648d1b22e458970ce4bc6d1f4344e1e25c45c547d6488316e49499c5e8220c3aa9e6210717192ab889cc4192a254833aa5e56b1)
(k 8 5 12 0x4bc7f25e24a2de9a9ace4eb1f2722728f273513f9391119ca6497a3d6f012b20f66a52c29e5613345a5cd43a8bd448b70db114cce6030f0992551e979418980ab3bc4d12bda887526e4763e09f8f9ad1b9787f1539cc7626995bc544fa268e83dce61e29c8f474272a13bc4c4a8952ac3d82254991174aa3e8f8d84e92b87ce43a8abd6447c3d2ac112baa89c9de3e47d1f1b0254ea8f6082c4c3298381d51ec18789947411eb18ed4430893a5ca48e8bf23b074cce637433891522a132a795b044a839a9d3257d15272670b13991317286274aa1f33980c7d1f1b3f804ca2e739735c4c9c83f9744f54b3941cac2c44592f4f4d6998f94128494ac4a58752027745a6627150ea1751244c338973950880c7c45c4d322031f23a0e70f58d0d1e2842e8fe17526b141c6d6ed9))
(br 126
(br 88
(k 8 5 13 0x51443d7f310991328b9cc1c45d0f5fcf43ba2e1173964c7c88a2e18b558abad917aace491cd43a94509d9cd655725838839c5170fa2b339aaa4ac98fccc87a8a2ae6a157351569d156459d4561d441cea8b1923263eab4bc4c5566221f31a29073251f0bb47929130faab0ee19d1e43e6241d1f3e9d66b1b03b3e87d5596312e7110650a764a22c50a5caa27a991539ae04988992c28dd1e6a4c67b272a6538a7b589aaaa9933ce43254e1c506973a8a74f42de735107db18276727d389d48ba0d2b2b)
(k 8 5 11 0x1ab5125625e36750eb1316f3d0de46e26ad13e48c11e0e733aa5449eb622e6b0ce3d9279887b59cae7a56c59a5c889172af7f41cd685898b18f72b1569191749e566b1398b92f13139122ab919352ae564d4738dafc399239c89ac1c93a0e6b9587541d564249115a738da563e9d1393a93a0ee9148c6a91b3acad3224f0713991893c1e5606f959d41cd7e2dd9e371f4a892d6c49d17adc8c888989acce506d72b9ea9c44c9ca6a9d2a9394ac8d87155cd446d23989239c9239aa64156a19c89cd1c34956979ac4cea4453d2465ac5fc1e5643e273930b271278d825e1f39899672ab398389192795cf439a373511791895d560f398f9c449e0e2ac9c9d63e43d278da3d2ad9))
(k 8 5 11 0x49a5452c2974d4ac6e3ed50d6214a5478a53888312a6a91f83cac48c6c536367f5391f137ac94b8da543552538afc2ac564eb2b92cf53b2713352895a7d2a22e20ca69a6529549adc0f6aa516262c54e2961c6ab1f47813a7b23cc73313a2731323ebf23e2c4e6a74c8bf17f1f47c6e6a52c47cd68f26b2b26a2c54e5f90126b1f47c6c95871a28a509995ab345588b3d04b3d152b079389ca85350894f883111b1ce65623c9bca56241c4c9060fe999c92e451173789a956ed9)))
(br 130
(k 8 5 11 0x8eaa57f2f041add17070a7548a15b852984a0b140de7da289541aa4524c33f83cac1aca75484f91e299ac4fe567f13f47cbd6e23ca714e9760c3c25e6a0ea8f9b491a967d5490112a405528b12a284835498b2b83886cd5833312a62858a0d6e60899c74918995351f52cf44a9074d53220d6e4cd3560dbce62568f058a4d06b720289a3e7711e106a59a8a562a9e961f54d0fa8e9c41f506b707b3ea65531b)
(br 95
(k 8 5 10 0x18b3118a4063ef918b151064748ea858a4048d901978614ac2d1e255210fa1171b13b3925ca4919558dc74e30714248c8bc1c974e89712e710ee43c9ea46838b9f41c61e9508b4b91322655a0883989d562fd065278fd25cf223a7120e6b4090b2168d9c51e115a0bf42862a52ca9bd88f1fa3f49f419c9b442cdb0110b47c3d2a42c284f6fd07b2ac543daa4389171fa772da5c21e7ec4cf60f6b18d8430db2f8599cfa99)
(br 135
(k 7 5 11 0xb71974e65685852cac5490b4f54a58cdcfe0ab58cf41ec9758cadfa830e24bcd62044ea64f22ac7113a25d158ed25621631525c558738dc5d2a25e264fa2c63b0b9b880a943ea1ab121ac12624d4b7a5c6c5b8a13092f2f0a15b89ea0cd642c974ace412e959a84aa5d62fd95a3c529359e83fa958245458c5dfa03ca752f2f09d39c6ca909acad2e4abf532a7)
(k 8 5 12 0x2dc2de3ac11528b15257c994f6432b14d4a8956088912a97a6458a0c58a5e4aa3e2b0b28623e6529d5216290aa490b160e25582162835b8899dc8ea9c29e2658a0c8e9068b4adfa106274d6a9113254868e4ee9920ec108f9ec2652ba59ae262424920e6b22a89c2d06b712e9fa562569f4a89fc4d064749fcad4e25695132a798841c4c8989516f133aa044aa6672fd50c8c44e6a1138a9de164552107f3bc4d821398aa5423e2f2b2728e8c11631599c4dfa22a899dcc122e0da4fa55133b88b45d06fd9182a4a5c2cef1507f3bb066eab)))))))))))))

end OMA.CellHier2fec72d8

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9.H1 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 lit12 lit13 noRed noBlue
  have hn : ¬ OMA.CellHier2fec72d8.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier2fec72d8.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier2fec72d8.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier2fec72d8.AtBit] using hbx) with hq0 | hq1
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit10
  · intro x hx hbx
    rcases OMA.CellHier2fec72d8.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier2fec72d8.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9 | hq10 | hq11
    · dsimp only at hq0
      subst hq0
      exact lit0
    · dsimp only at hq1
      subst hq1
      exact lit1
    · dsimp only at hq2
      subst hq2
      exact lit3
    · dsimp only at hq3
      subst hq3
      exact lit4
    · dsimp only at hq4
      subst hq4
      exact lit5
    · dsimp only at hq5
      subst hq5
      exact lit6
    · dsimp only at hq6
      subst hq6
      exact lit7
    · dsimp only at hq7
      subst hq7
      exact lit8
    · dsimp only at hq8
      subst hq8
      exact lit9
    · dsimp only at hq9
      subst hq9
      exact lit11
    · dsimp only at hq10
      subst hq10
      exact lit12
    · dsimp only at hq11
      subst hq11
      exact lit13
