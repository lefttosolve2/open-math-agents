import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier3a68e362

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


def rootR : Nat := 0x8000100000000000000000000000000
def rootB : Nat := 0x222a262220200000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 123 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 97 ∨ x.val = 109 ∨ x.val = 101 ∨ x.val = 89 ∨ x.val = 121 ∨ x.val = 81 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 77
(br 129
(br 91
(br 114
(br 115
(br 152
(k 8 5 14 0x28a7896b291fe630bae11da1fe6cbb676465c3391e24b5478cd0c2b65256e1b1117e0af2e95d46ca42eb86322462a15ead82856d0e2212eb90be3188d24646bf28e5167288abc5f6307958848d0cc5215da5045fc4423cb9a0bb4464adc96822fe2222319b1dc4ea46c4e5db1558e764fc95c55117084fd2f1927e8cc460a452224460a50d2b9488290d94d0ca721a436565f9f8434da768adc97067510d2b7413ac4427279869157694b3b23246623050b53b4be2d45ac6c7690d5ca145a9db2536ca57e12988a34a1a2aed2b641424f1729a1c34a188db3a0a4a4acce61b2b7f96c1414894392bfc16b4394bc636141a1c9e222526ca34a508d94ad41b2b53a86cafd1ab11e24a45fb651a2b22fd6c7f88d5fc956a691b22d6529114b2db73495fe1b3250758d84995a9c2356a5f5f9e61b4d)
(br 146
(k 7 5 11 0x754a456c8c23e529709946656af282287414bc9c123235f84bacf4d15a4b94d1225aca67f0d9585aca51102548f56a44314f257ad69a7b11e97a1bfc2c8b13fc95c54378be2052953cfe1a2be162b20d26d1aa91a485f22d32ff0a1d24d250d32af21a50cda1b4d26cafe9b3b)
(k 8 5 13 0x50d67177a0a525294907b556ef41a697e49e170527e949292441e4e28f2533f70c544b8bf828d58abec50dc22d4a514b439387d03cb5656e18ac045f8975c93f105a6abc5c8b50979cae67f3b27e2369a0a5bbd0c295334da093d1d45654dbbd14266b2a6b6672ff9588dae4a18bf8da733b9693920abf272272759f9f62b2ff28e0b2acbfeb74d47a5c1d48f22e8a5aa964e09795cfc12f6911a2649153d365629c539ec97a1bfca18fb4bc9e530d2524fd2e253238d9051232948ca1a5c8d87d3aa95b22fc47a9494a36912864a4489436cc16aa9724620a8f4bae44e65644646afa2828b3995abc4e49cd5e46a188b2be568f1294892b2fcfdc319)))
(br 95
(br 130
(k 8 5 12 0x12e4348546897588a2c8d1f14f0d93852983432935727a23f69a1cac528a1a954f0d7f923434a1d04b1236632923608f30c44a2a471b1418dd8d1a22345436631912a4cd022c51b102954b8750ead54582fa1a7501c67a1ce524b6465d49b55224548dc3446515a195c389299990d489153ab550ab92561d57224f1924e2e54d305ff1fa087521a6d589110a1c461b4d27691c6cb6a46305238f8206234d86bfd1ad9)
(br 136
(k 7 5 11 0x25b010a796a870d0b55291b12a408b552ac48b8b59489dcfe1a69bc8b512a6c831a3d6a9708ccb56aa5388469414091f2516a46c369b272aa9489752838a5e4a49c9287d94b0411aa794a961aff2825b452ac4295632d505439d9414a517769290a51d6765b1825a9b2304a525494bbcb66911b77914fa16b1716a6ccec42879075299a56a282754ec94a37236cd351b31)
(br 118
(k 8 5 12 0xa28ffb4d7d2e142973a84abfe9b2514d938972152b1724952e52982bb9a48d7fca42364e4c452d3425e3e95d044ad2ea69d45c8a5a091b297f8958d516892b648ac12ce949314ae4a970a5aaa8293898d5e5379141988d224a975894b4d9dc3422c2e682750793aa9a6d7f87922c45da41e41d6cea6ded2e6d9dc544688d92846c94aa2528d989292522c64a692624c62a252ff4c63e07931ac48d929b52f17)
(k 8 5 13 0x2444bba64a5352525e1a751e2468a70eb0d748631d25a9d682a501e517a0c951a2b224a8a92e827586ac45a9e22e51b294ab9230e73bb38975245cc56861730d959d68213148cea5282d62f69b2cf45a64a4a8b53a91f2832352d345288114a295eb435c8989d64b0d3484b8755ac35624ad3b12c958e29316a1d21d35f92c8d2e20d4a2374b0614a8be1d52e4b0ae5ce36496d323a6bd45381d657252589da9deb0d46ca413d3ac9e024b4a58a8af942750973ac7ca69251032b3194d3ac34091a4972758f86d0ea910dab992c55fe1d26d06d74ad42832774a5c4bc045cc549283a4db259692d5aac62e12d8a897868b552cec534ea16b1b1233acf6024fd4d86c9e52d5))))
(br 145
(k 8 5 12 0x534994544cc94a48b38fa8b2451b2908d98a8b0503ea5ca594812a7d4196a2827d50abe8a57446d342369a236e34b0f25096a364459b51b470b5309b2234935894d3a95d1b25a98c751b25ad36df1b05b468a3a369b2998c442c60a06d58a5e5225c4556299ca45089750633459c8ad09598943451694b8ad1d456abe8a7b8885acc54515a3a94b51589489ec20ca1488aec656b4106d4b96ab18db8494a728282cc96225c83ead4b909756897534dab10b54e4fa50972759d94d0b54f4fb1b0f30527a47cda48c545a8b50eaa1a4c45c2d5)
(k 7 5 10 0xed4148296b4d4cc76a0ab93d44cc525ab1f8283567f2d888504fb1b14afb11f4fcc20eb1b8ca5e52e120a1aa60c14768d5709e4959aaa18a93188d1c7889725a80ad5c209495cd5386ce97768ad2824688da6c6c16e630505aa5cfa25e4a07936a5c3cad6632d88cec1e3290f194cf525a58c11059ea950650427e8f94bc492ad5eb0b))))
(br 90
(br 119
(br 106
(k 7 5 10 0x44428622575210ea56c44f22cc8c13d2e1f501202b107d164eb3d1262b4ea13cd31191892ba49587d80a254b3b12d56c4c3a62a524a4cae4210a44490ac4db23095a0dd31549891c149e8bd0f35d91c447495d1d33d91c849ec54eae1)
(k 8 5 13 0x2243aa94245eb1b122f105d36816d272f849474c5093a909277414bd2224d5a2ca6128289126b10af3e9d4ad246113234987d3a8854b52224d5b2fa294946446922215073110620e2a0b33191a4c98931a489591b3145612756382e90946c942351f84ab5e305246184b12b69a2b4b122a75978b14c47a8a4cbe0b230e9918849d65f15b0923454918c215c3d4d26141d3429642ac923454eb2f639011418a95a50603231497a858c062b2f8db848ca7ab0a2a4b4e108d9686ca365f458083ab850b2355a38438444cee032d8d9414245152f4c4db152823852f8a91904d3486946cc65a0c28d0d31522b2daaa0c469153aab470c058f11))
(br 115
(br 128
(k 7 5 12 0x50e5e88cb495c9470c5488ab621325529f24bcad8ad14226f931889c44ea4f4a3cb5c2c724af11212931504bcbd3fa1c96121c24ee4b2327a1f6ba56c54f21f45ec949392b89cf512d50e228b25ac8aac9458543afc85aa287274549da12d51aa2254a4ae7f5997896c4c4555e79a091349e230d12f9d8711628fa3a264351395831dfc234d5909628fa19114b484c96467c853d0c5f8bf2bc367f29)
(br 86
(k 8 5 14 0x455d2456923ed130a69ec97a1c961275079479257f8c724a2fbfcd235492bfc4b97ebe08f368de2fc248988f92b646a9fe3fd4e23c4b9bc49e265f20ba4869433685b459e4eb11053a8f0d2890d4947d86da1cc62250c63cc69227e1e4f64b9d447bee1305048daa96ba6224f52d48e12e112b8a8c796849c1423cf218a7b3494323678b148db66623160b4d92be48587112e6f06f1ec8e950a7849093e6aa5d928d98687b255f64348697c456928f3844150d36bfc4c48a9760a11e929ec385754350a5f498459c4eaaf95822b3b1ecea1b45d22a49ce94369a5f49abca58b3c365650d2b38bfe2729)
(br 72
(k 8 5 12 0x1130948fb4d74a272124225c5f293237d94789c244a512112d54a43e653458d8c52bc234bf310b29717a89908590f6bd044cae434d0be478c790cc5f7050af70a26415f612970cac5fc4c25daafb1f2315c2213297d89706f31c6e274d3e86aabc84bec3e636424896ac4d7b152620c7354e321a38e11130945438aaa286710bb4947d1df638470c54628d5448c51aa89ac915224acc86930509524ebf8dbe656456272d11b7c8f99692904bd0e5309286f9468ff5e81134d90bfc4851327112234ea23652e915e1fe93c6cae1751e3fcb6f995c94379aa4c4a1d343fcbd44d06d23146a837abd7a89ac8977491524217c89c86d2af94849d094b89744b5444af41d4572d24ae9a5f2d3254bca6aa256af10912f2757a3ca283a98b2f7d97c49dd2236635b12757c4e8f0d)
(br 58
(k 8 5 14 0x1499194d5252ed514d9098e534bda2853642ff52c94978499432f49e823fe5235498ca6160fa891b2a52933129224e8f3fdb25240e36d7fb66cb4d90c14525299d8a79881f43eaf65e4c4719fca5c21aa3ea5dd315226a1a5e49db25366214b4d44c89d85d24c4bd1b4514da6a9e4ad89789ba68224a1f69a17c6d9fbfc25e9a5f89757c4c8595da6cc6530d04bdab49090b54be3551b4496146db21c65238494cc693050d52f8d522438ca55e4c693159584b909a6b544be12a4831c242128adb4865720a8ad24e28f7d831e12af8992917aafbec4a676939431157dca612712764464e444d998d6c2524a6236713d2123cd35aa5f57c4e1b47)
(k 7 5 13 0x12d1ff130896a86aa25621b436ced4a184895e94594c9494931858535fe53c858a12fa0a4c9394d98c2c25ed246c226ceff1aa7fc969a29aff98c84db0514d8985f86d2fa244b862b1ac83da9493a7a448bf588a72c58a12eb157d36422bd4d27a2260a2f55f69a090514e31a14ac9b34d988974c4575fe44d7e6d17a58abe530d2d22fe8a514a1879a2bfca2c4c2b67912662d15fe5b928929275fc6e5af9)))))
(br 99
(k 8 5 12 0x245011f6293093ed01919d448a028912b9284490e494eb2b2564ae1a4ac9729468af25a8a9f7551fe8d1fe23e8e751153090d3aab6224a51511541a274706d7f8fb24a8d256ff9182f9b4478db478a9d42969292591cacaa3ec41cbe8e896a894abc1748d92d54454fa4693196a44ad7cba42273123893294b69188aa335d0635562a3dabd130c21855e1643c9ec9d91c3090eff368bf2b4188ccac95c6c256c53d8fb152361f4c2f91d22f8a3a56af05f959ff8d8a889a0a617ca0c978be4163f23488a0c544662a91cf447ebe23e8e48d8b2d8090911f1522a2d88acacdb5d1059888fba62a22ad54bd1f91cf4eae1)
(k 8 5 13 0x755ea4444c48cee7a8bc04169a1be4929f25d0f549a35fe2350b12e22c9744c461a4ec44a5daa21aa5086bfcd24345752a5c85a2a528ba3d51b319490d1130b12e96a34434ea0973a91327b1b547f88d4c652f94882f613233e4989236a92586c2c12f213881d642d512f0d4192914a2f8a54a52e830a0a325f4b9d64aff95ba42350b94925436227c84c6b250e5214ebd10a539068da6c344961b0b3e4498937f95784884a248d378fa12e8d16263388b12350621a972861168d2b644d069aff3ac165623d0d3e602d9))))
(br 108
(br 130
(br 149
(k 8 5 11 0x536c20fa97a2c9c5294d9dcbc939292e45c8f20ce9125d7b0d2fcfc1c67e9093f27ea0c6686504a58d88912144922c505f12e7b8c96790a969aff28e39e4aa694152d670acc34be4669628b59b3d35fe08d1ecf34d14d46c8e3e49446c8c6294213d8499d1ac10ce23e4aa597b1c4c8b94594d4b90b6091b10a971324b9232650a6712e224f9388f98d88da1b2721642d1f0992a457a2166d2170d46d0912273bfd8a099949073b094c2e7e515f21c413ce27320d83431f2305ff1b2328d97b4661a22cc1182c523230682917fd351abf)
(k 8 5 13 0x1190a5a1885304c518a215ea0aac186a357ea3a0c4a45ea9b1925e225720e3278c9272d32f92a3e8642c4ba352929a9ec8c3fd1a3fcbd42e8642cc18d88dc9e9b1910a23582a6c3485846cdb275ec9411b3b9e90b25e524f64648d0925248e37278c823e166d216c51432650a46c1f285d0e530936af64b635f83c86746b04f925e2134d46c8ca688d609f22f4f90e28da9a8d2594d3e646234a69f323b1afe3e91))
(br 118
(k 8 5 14 0x4865f2525e295217f856cbe631f042a4f0d127ad8895c8754e4428f2ad92a3e864c4b0a4b0b1722e415a42d16536d05f3ac844c8b9b98b9b2c36632f29a5353251442be4989313a8a1429065229a236964e493d36aa75286a6848a369685868a0d9e42ff958949670ea52ba656ff89b9c468f5608f9494c109746bd4468c650616020cc5fe9941a144c90b449411e3314292e759c8f9113250b91e512504a14b9d4a68a19888f94d2361affa594d51489a8b2924f25a0a1656bf)
(br 122
(k 7 5 10 0x529212268746ce4909230b93aa465229b231d499282988a0d36468d9cafc1634d085a6ca51a1228d052d349ca3662ef78862a3446a14246a142898d350d4c8919299f9b47f92394a828546ce410a8d14d219d26d94846a14a4a62929319c9b50d4ca457f0b)
(k 8 5 12 0x78a334d084cad7abf052932e9a6848d5abd8cb9ca3891a663e84be48c87fd6cad13248d1356905ce10a8d227395fc4412ba6b9c41931a6be5113689191f11222226f17cb1c4457297913379290793dd342169af91f32b47b9d5a48c478a2a5c990da917c84668648e57092224ae832785afc24f2b9f838a052f379274bc8585bb7880c265f434790908f80a148486d7ca457ee75ec9411e8d889e242c8c8991d51a80c4453a2217c24525a6d56162e4216574d0ea80c452ebd5f87924a6d095ced1329b254bac49394e2164aaf9254c8972e436a9a8f1ff133ac44898710595c9d4284ea414292b44e4b2917e4484b9d49908d44afe22c51134892524b550ea8b24e9fa151213b2fcfc2b67544cbeff12524a2dda51e214b4ae6572f4baf5cf0d))))
(br 99
(br 70
(br 119
(k 7 5 10 0x1110a0a84b6f50a13ece90c17dc462622422672f17ab54429216092d25b2151e62ed085568a548c4be47455c8a57a828506c105b568c141d36122650905b24e5e10b2130499a6cac608c1b4878a14c14ca0c2e4991824ca0e5e25b2392a466305)
(k 8 5 12 0x2471f0a244d1f3985b3c848da503391223e491c25133c8fb0f3233aab41ec308f6ad07b3abec3d81e643310f72f82cad1e1225724a671aa869c43e452c34a6b56731315a29b3148898931a6d9e42098d36cf2182cadfee721a4b4910db11232f96284b02a87548c8e4210290ce5e2ff1261e5121fe3acaca6c7e47096a83c4da89262ff7aba41ed5a3045b24e560b6ad10a3d815b253dcc4eae70c1978908b997cc5cf2b07511236ae662fb4791b42c57e72f114a488b3cc64214b210cec182cadfe22f5b1f2296ad9cbfc25f4556a722c69ccbe97310855692b6092f05b24e5f4b98c1498bee3eed))
(br 115
(br 71
(k 7 5 10 0x52c943b522444b956cc45ca4b3b0a59282b5db2598dfc1ed5a089aac9452ae61a15b4d3e6032f14a2b60a245da0a5849ab23063b7cecea0f2ed212d544bec5694a203478a890c14968f2ed98826491a6c15c22b42b49679145868809aa769e6424062a530a53096e5f2b)
(k 8 5 13 0x833e92f9892d276837d895404909d44c68ef91194452196852e2b2f95b841234d12d989e65705628690a6919e4950918aa85aa14790a8b4d10696a7206336ae523310f6272a6c54a69319cc8676fb768958259c62a7513195886c14a6c56764ae46472564ac11525309043a8c2429442574d929e6ce7b0356cf4d9d9050a18a9d6565f56abc848ed4352229a7b03ac2616675687cc9446d313a90b2b50aed354868cea59c89dc540c25f9da943550d079a593124b679dd34bead898b38a55cc345295aed1aa4950d24a79768ed434710ed414c2096671ec5f3cd368a910d50a598c344494aed1aa225236294a5914d355d214b31868954c60a4148912b31295da45b3c8656ff))
(br 80
(k 7 5 11 0x212ad07d2dbd425f1556c44608849323e9d54a109888a530cbd5b0508a9d55ae90758a848891215132d7a92f233691393688322a8fc8e5f3d11f97cb58ae12722965a0f281568428f32d7083ca443847fa45f260cf477882be5227d4990d0fb43915708ef3fc3ebd672670f1435fe2228577a0c9c9e2246f19291b42e2a22f133d65a44cef1de7dc54fa86a45121e2445c2858ef90c8c48d0b48c54ead5)
(br 60
(k 8 5 11 0xad1f22bd2d70b14569f2184214c2f94845cc3430448be5fe5ec5696c18d4197d2e631f768779f2ad0ad3063e49456be6261d49c88389c5efe4b246247219d9217f87cbfe273d6abc41ec2b4f64ac62c85833b276b28ef434f62543bcc6451e275a0cc5da404ef056a5aa6c7e47096abec9e923568fb12195bfc51d22141acbfd0ac11217f841c865e2bdf610ac129a979f67b8fcc5da48c1b49e93d3ab56461ecd5accadc2214950853dab420e6219cd591a4c4a94d1e23d91826642ed989d5df05)
(k 8 5 13 0x9511f3ee6277a144bdda3564621d4a7527b010da3be161d4a56a8817cab422ec122f130694a88aa3261568ad7c9aae912a2632f82b848b84e5133b9088ba66691ec2e4ea104448c54897cf644456c848b898c548b5534cedf6ed5792b15a4244ca458ae910a17d22424da264266632176c146a8ed2e62e8c8d51aaad89bc5fe212fb38448dd251d117db544b4a4c86762cb2122b4798bb497a2a4552242484c555a10a616087a851988911ec98cbe12535311ee32950faadb4842860cbddb314cc15de83)))))
(br 96
(k 8 5 13 0x4a6128922604b36cee4a46cb2830226773d94c04628ff10d252673e506a752ba4282894cc62c864e0da9092c3551290c9c56cc7337f94b49e161e5292631706f529f27490da09b456e4a42e4e216f198ccc21c848b93b1f274c5cda4ed1799d55060c6670c62e5052cccc9494d82c84264988b96a9b61a1d27d9a4d59082361a6aa0b2141cec9988f2e60b0b95bb48488cc262a2731b122bf246f17a921202bd88842ae485a62235726702dd5c2bbee7a102fb469e28312a2e442e1242652bd44a460a414496231306d9294182bd5aa0859da0c8aa4498c6c455228f14ab913322a9189b542ab3b121227333eb55061ab2142e56bf089488aa95c910833687d907472fd0a16d1b31948488b68d5cc15daef)
(br 87
(br 119
(k 8 5 11 0x13b4ba4711246848849b4d285c544069a08f48c8e2a061569b622bd04a9b424682bd91942122a185bd45049cced220d28350915096d16222628f90cedf6ed0792b52e2b64623d3194825e761ee4691788ad10731106484e10f34556c8e2209784ab420cfa20d2a56d1456bc69b05162514a18a8792c44ae0b1541894a0b1f0aad360b331e24b6222c5253c53990856c85251f6bf3b4b8f12523c49217b2948cf436c44b112e2ca0c5c87897d5a13d260fb450b23ec8562791253a8752b52588a8646d5)
(br 72
(br 106
(k 7 5 10 0x1bc1b58a1b4ea7924a3521a384319d34d9083ec84849095ec9434921808e30d3aa5c628de0dac51d4f218a3a9e46a484e91bc632428085f4a47f94d93ce61a754ba4641474d1c5eb844989374a532f8acac1d4f215c3a8962b13)
(br 130
(k 7 5 9 0x929b53107d62d342e61a17af98da9b450a64bd4d30927152b2a691ba39495342e8c71bbbcb49894b4bc56927158d8c5254a49164a924a8c3456a3e9afb23218cad3892525a9512a92af64223c23cf2c52368c87fa54ea9725a494da3fd2a89a68831032507d3aa5c23d2d7686f4aa24184c5409250c6952b9b66343)
(k 8 5 13 0x10270915384c2ad08dbee5ac506342919628634a831b1404a5718c5fa6919909d61a514fb0c246df7138a81ec3404b0d2f896a1b2bb393b212352132747d348491b8cc864a50d1308986a2a0fb1b28a84cb52a3ee2625a4b5f32b2064b670e196a46a390d3ee5e5f37af4419d2252ad929290aee93090d4943a65a12b4790d35121333912a495425706320cdab99882e663450eaa6d549894d0ea629e6730d0f2988839cc8457d4d9dc55f605f1b49cff2520c5a6bc52993850ca450c9e8e5713244831d163692ae626ed)))
(br 144
(k 8 5 13 0x38491b54466821fe6d0977f9f6561b4937d90d0e61ee37134e5da08898cdab121a4351b899439cbb486aaa7d8284b136c349dbfe570507b4ac82976361b5fee1628e92c458d348ac4c508b94989721a8a9726d58cadaa8306abc6762d2d557c13d3cbb43dc369b1ba38c52e4265db397d8c53547d18b0d24abd0d54a846626bda3d3421aeda3cc6861ab1517a2e48aa85ab0d26235485868fa21b4323624dfe950419e562d536c1656750b16a8c510a2c4973cb54fa2549195448de2425aa1d45ca1a690ea634ba144a97229b43789857b01)
(br 162
(k 8 5 12 0x98a46389541ed5a1f3135e83dab53b14343789292226297a3a55a3a4bd2b6f2818a9840c6bd2c88098d321647cae5060c659212919327c915428515a15b250e32b6a8f1356461bcf17c8611aa752b4f625476902ad15a4c5da788f1a69d43b4f9898d5a6b14be79097308fb2f8f13a92322695cb4919427d6a87d1016ade44052b4d62929414184de0bc6f3aa5c6ac8d5a0de3c50991ab40ada6c4de22274d849d57a490d558893428888bd9c9ab1527227319849624ad344ad13132436734d8a8bd84914ea1056a8d53858b2b0c54a8b99ca1429b2544dab090e6628c50c56acad624ac55064345c92a3ccb45e88a3a929416629188f0bd929679dd0c4a5ab13a6c2489ab6bc824a796ac4c4951e45a1b2ba685f2646138c555a6d)
(k 7 5 14 0xd512a20a4962a1a5c92b254b96aa0c4c60aad0ed356262f458b565607d74b5439a84414e12e9fe8692b6a8d51c289a6b14954192b3a4ff0ff7c8e96a90d94c4c4a6c73156c545e894b56260754ba26d54185ec545ec94888bd24affa1c142fa4c23c6ac4c41929434f743a69d55b0907b5687dc150d35430ae506434869478d858b14b32b20aad3c848daa8324617c7f9841e4f675a6ab6137b)))))
(k 7 5 12 0x695297aff0f94364a2ceafc8492a1b331ff1f3e672ed24a14a4b74863112226b6ff22e74a0c90a9aac850c85fe285297a9d6720d3270eaf522efb0d24b11f0fb47e8b293aaf52210a4887a9d62ebd80b54465fe3fc868751730d568ad21a90af41227584d36032f4782fbfe26e714911f80c8c8faab292469492450a25ea0f6610bd23f3d9788d928bdaaa448f9093788fc251a424f60f7093aab60aef)))))))
(br 95
(br 106
(br 73
(br 72
(k 8 5 13 0xc1060c35157f9f2b914f0da485ba8ad7c4e0b9868da89375ce49495c35157fc148286b1159ba67057f8ef20a94bd4a58dd99c96160fa92d8c5cbbc809de1256b8f93e9147a8928fb29bd9b60aaf1de1e4d23964e375fe0fb05285ea4f918ff1fec1172f91fe84884ad61642e2a2130b90b7472a046e86d1bb372428a9bb5f9d8a124ab585933544a8b75157fc16865322a0a1d7d5edd1bb553960a1f4e911c9bd445795df221b1324a1cb5f89c544c97244e2a82b75ce252f51eaa48ef286dd9286ec861b3b1828a86f6ecf42e5ba2e5f35522a3a5f21f327509155cce6161bc6e8da4f04fa78ec728575a90c5c96a4c97d211822e5bb0509d6e8a124a5cd05cb157f8b51216e84b2e692f52721cb6d9d894ce5eb2509e03ace6aaa2d7c1f69367578deef2aa27672abbec779ea3744f642f53e8f550cde471b)
(br 141
(k 8 5 13 0x1e282d35150c182bfca092731eafa68f120add13a173410de495abe5fe1ea3be2a7c87aa64b96eabc7aa2a7c9ba22a7c97d429d9c9d478923779ea20aff9590514a78bbc29676276467fbd6aa222ef14a7fbd4829057fcac2be423fdea306222bedd8ace4829baf93e8f508db385ac8eab3b0de75265d24142d5d30b15ee786a0ca78dd15e5a86d2d57a57aaa1a15c6f1214e96a6b3ecdd91c042cf2791923287150fab52228aa022d45ad0ca192a1ac19d891ad4ea48c16d122354220d295cb060ae5)
(br 71
(k 7 5 10 0x274af20ad740435e0a456a33f0da2e56a4e86d3049d6b8d737c2c4256a5292b4262a405bae71f21b49e219211b41b4dd57a743c4f921ad4ea1b4a10e69d6b9694548fd2c2d64b4d22a750c195c15caff08d1c46f6086ba146b9caaf1ba14a71374d69d12909638e90f2e524e49cd7015a93749435d2b4cda480c9c4eb946b85920235e4ac135a943a4ea494dd8090572ad4db23)
(br 161
(k 8 5 14 0x729fc2969a4142958f2d8a9ba850b629e63408e535a7435829168d713ae5579b45c86d415ae4442e65b05728495cb6f29e4c5a889da46b85ca05cb251af21608814149ca42756e85ccb43755e7535c96a4ae58ad7c3755e15e7513af91f260c443e4b63e4fe6094d0377084c156a1cab54494a4844296b0d257056eb9c3192b15ee93896f1489d265022d4305730d8285aae46ebd4ea20ac12f44cd554eba5ae2d47c98e60ce43e53a60b5ca70b0ea2d47d24a4957279318e61746d64c9e21ae547c27e4cde29b1f444388ea2bc6f1ca4f3c85713cda1d4bd1bb591ae72d34872512572c545213a37ddcd61ca570da6394c7ca2a609155786b96c4e93ca777409151e272a2ab50692e5ca6bb060aff)
(k 8 5 13 0x305eb3935c1f5138ab9c5ec35ebe60c866e3964e35cdd99bfc265425a892d7d4b1ae991ba7557835d7a0eb3935e8a3d4124eb0149c7f97b7b90abc80ad50a3945a9eb010efa28795aa2a17e42af4e8ff1ca495feb5075133057a86b808d73945ec86f635d01a5abcdb230e748cae48e026b9421fe375de3593c7287d2c846965d257092cfc35c8d4b292f53a41472bfc22b110da72c17273b23e0b32b404e5b6c8d6b57)))))
(br 55
(br 145
(k 7 5 12 0x4dc82bfca124418b21399253d447b14da0d73e91b211ca9150b043e84d2c50612535dca83ab872b5c80c9c80a4f0911a306361651e09b1b2783e9245133a94da1ae3751f27256628be2532b1c5d22368324a94748797a87d24a86421743045f8d94c8d98abd48a744889ca449cdb66e939ce4dc4ccf48090540523276eabc459064246d47892bfc3e5016eabe36b5)
(br 133
(k 7 5 9 0x3a9e44c9b4264da3a5f31b0ce528ed46c4958aa5368dd90b043e4a59c828a95ae1bab108d9292911ae99e92b35e86a590a748d8ff4f4750b63aa3e5608322b2952975aeb5182304750be3ea5a868c19ea655e3e56a91)
(k 8 5 14 0x44ce5244a8a535713a24f392d54a05ac4efab13a913287775ea2211284ad448a12af82847ad436cfc76c56524b22a509293748aa853a57893892c9cb68f20a6ed0d6a630e59296a42404d929b502c115b929dadd026a0d3aa51224a52572ad450dba40480982a59398f0e94ea95eb1b1012956a8f258182e539d0c409ca40444b04e68f31c5c22272c94a8ce6ae0c1408754c9b4608750eabd6ea44418f9282dd3a878be4c102764a9cd36cedd48c6c1b4dd579413753ab10c17286ec365622e5511305928891ba92ac42aa2d1e0b690cac116f9a68f9ac9212aaf9a288da0c946e91246cf636b5258339397c8e58aa743e91ac1242958d63948f0b22482cce4aa674ea94264daaf1ca958e54788f2a8dd256f93a88f44ad4c6ff)))
(br 49
(br 127
(k 8 5 11 0x2d44ea5d4b250b54694c18a975299c4e90d5a886ad4ea304b52744e9737d0af789214e92112f7d5a9d51e2944694d5289924aa144b045152192890d354a9d33cac1e244cf48d6388d6084499c90a1a7cb041c4d697528909434bba49587147a256ad717a1ad4a1ea751ac33a958e21a21a894c99c46a84496b62e4d6a5608126961b4ae214595e9d40dd4c89922a815c9b4ea8f5788f0c717c47a5cea2349733a84418dd44c44c944b90b4f33a953b3912e0db2525d72045d0e4a15e1ab9299111422826d5cc551e1114e91eb54685c94d95d043592f3923e275699cc54112e993c454ae5)
(k 8 5 13 0x5aa735f13a5556a571727518274b5c5a8f53be72305ae2d48a98e60ce45a982d7a194c7a939528ed1ae8d0ed1f58aa560892ce4525392ac249cbd53a671ea0db236b860ccc2e4ea6d5792d0b284c853a10c75246d75aa3c13a27627257689d3a5052871316b09ac9572744051eb588847ad4eda6883106ed2028f31c19d0158a749dad5ba31c404da8f1424e84c9ca8f57bb447a13118a8e524e5b696af090b755e3753a2be56214409214c9b436a74c721222e4eb58086d72a3c638c70da5ea74aa6791b9c2c53a1022229d9c95d063b48a8ed60a0494a95ca13c8092772a5c5c8c70dd579d6723049772d0ca60da2852e9d1326eabc374dab924e48444a7646234d62bd020894ea95e248d2724f4f6ec04368444eae940474c964e2bcb5096c95026d5cb951f17))
(br 43
(br 133
(k 8 5 11 0x11b13d95892d7e72671ea3bc9194d0aa11ae0a26d1fc48cdad78d8f11394862a851154c88aa42755c9b51eaf0f524a7a9e2a53390527b23103256bb041af1b4081d636810fe3389199dae535086b8ce5125642833b1d122d2420e3218d88dca4ce8352a7424aff8d9290435217f90cea8f95894c6c8929257e7b236bad49c9257c8b5348712471b182b94c8b508610d6b1b182674688f0da1b51e2910560ae50291)
(br 127
(br 145
(k 7 5 11 0x99c943a6428299c7aa4a5ac6c5ca0446d3a24b1b5aa0c5293a2451f2b15f4e91b5a8b58495f90890a943a6429d7ab5c509170db155289d588b1454ea2657715e5358f6711560d5ea225c2864b5b55c455324e915487264949dad99c23446ba450bd64b1bafce4172753682da754ea8446ad5d224a9d2826d2462a2c60ae5)
(k 8 5 12 0x13355c4e9114b98e31d0a2e522670c79c91322e8f0e2395631b06bc6d6b3d236a8ce69e13ab128227441682b5a7c6c204349d69e2443aad512425f28f958971624893a671223e8912d4e20977aa448aad4ea8f9b84e95f45072ae4d66d0a6c365611e750833893c6d92ad47ca6e46d091730d958b51026e8755ad1484a921d5495cd464a1ba7aa1a75089368f53aae672504e58aa46864b05392a3621a90abc47a5ca1a2246a744b888c6c88ac53a839c90d121a7a3e562946d10a50b04748a590a2a9d1d22368941ad5ae1124b85b1b5022d51b2508392d5c8989d2344bac44bad64b1b72807a6d929aca1a6e97172830f9788f9469cd233b))
(k 8 5 12 0x4143ec4410b4133a945a93a408ea8882e5224de12dd12284a260a2269fa2652172496130511e20a89a1ca736122434fc2d5123b5ba2d54b438b92c15f1b15e6d8a89d6e8ad91e8da242d61a96889274839294390b76b231c8f10a4eb7447c55da214908409660272839c950917995c8686478398b4e58da742c8e53e8feb552cec9591b23e6e2228f2d4e55c84053a7310a36a3c4e4e592a6f1b9d828a74b51015aa3457d461323)))
(k 8 5 14 0x2d424e8f80abc47a125a9a4849ba22478a456b590ea1238d9b64e1d47683a9073b6e9e492a0220e8648e366d5791b089729fc404f2225233aa3d6a48c8d87f339b4404ce889d53ab1089048c8e365f0a644a3d6a8d20a17a6e9fd3a1b57223c16522a291f1557a0445e022126736893ce5091678d83fc051f3b1061071b3f8809c51f174e88911b729fc8b85935a3d6aa506b488f10dd48be43e523393a8479ac6292e2549ca7636834092123c1e3250eadd9c9ad321029103d4a66d489214586ea451e7506d4086d3b51a24512c10ea2446da1b9572484484f22768336ce4a288b1d50536b948aa1228288a468a9d68a3d6429d588304e21ca5f369063a48344a348a8419b4729e64a4444590725484d2b10be44d6752c5d1ae7c9d2970e25f8d81b64a5325e86479d56aff)))))
(br 115
(br 116
(k 8 5 14 0xeb3f23684891ced2b58c5433952234a904ec951533ac6720ce75246d90f992a2a495b2b11154caa656ed028cad522049d46829a0c8d88da0e56a958b142c4e23fc2764af9036a764a86ac41257f90d1e8d3a8451151d6361d4a6f925a25a537ca3522b524a589256c86d3e492b64ea19c2bcb5969c446523a28368c745939b208f36a74a1ad446d6a693ac9656bd2368488110d88c6cea494849095164b432b31b9d91b28a90d0c45637171252d8add052110a731f249e767f8d82b84b939fd1e750e20f64a2c4ea679c92128623cb25b24a1bce2434b2bd22a456b623ca2a7aff23649c9e4a759588ac6c8dc348a91538cac3391b8a8ff768994ec9dc6e1a83548712b610a1ad2743929d56aa5)
(br 76
(k 8 5 13 0x12311f0b08f9dc84988e2dd1ba47cac86c044551ea182b9059dd0c8f6ea4415c4c66e755788f286ff2e5da6288f19d4a1074329e670a50918ca1adda191e93958b980b1c33836c34565daa193886b7448af44194eed9ca02d91ba214753fd8e3fc7fa82dd6c8d90af9266d869274ed52a51b214b0d54b1498a4e364a9418919b49da2ac7364eadd9c812337be55ebd0eac51022c7238c9412464ee1a57cd97cce64a2bc9328b2b8289315282a9e2add48c6c232755494311252c35da3649385394b0d98aa58a10d54a946c92754b160311)
(br 71
(br 136
(k 6 5 10 0x274c51da62a34a518a2e5da314a52e61a750f24988b8ea5a8a12d52646c951213b1952b948a8b55c9410c57cd3c46d6e4f01)
(br 146
(k 8 5 12 0x374a11f2516469d1235c8f91db234e9454144ebe56b2b1f229ef95ac045c96a28491a75dae506322a919453a11586ad448ca29d3a838a529d121365ba1f2ff1bb234e9d6720bab5276021fe7522e3a96a8905c9d6828ab75cab11ca5c87ca466d3387ca8491cad8e414f910d949f2ff21301252e531d6a8d246908a2be64e3e5235c9b24548c9235ca74b5364ea4545068b5b0df230ed5cb64465ba759c8578d92d5f35922a8115e5a93984c8e02086ff1fe40cec35902b916a939bc808815c8530a72320469578751a58a4b48af41b43c4e63b3a896464a0a16919230de6d9caf491a32455f215cf118e5c9b672750ae234962126d9191718b3b48c499b4d7014e836ae4f924e46c056aa5)
(k 7 5 11 0x2e410df3371415360aff1f2948529c4b98287f90da092c5296a433aa4c3e486ac62a152b162846962756e81baff3a95c7ca2a8ca1a9d172d95e87caf46e8963750d1d9d42e61a5913b4e86d49b1c9d9baa952ce441515388f95c919435151a5ba5146ebfcae1ba45ad4de911298c8869d47fc143fd6a8d22a282b58287f0fe9d3aa94964548ac5c6e8f1a08b9949d46e8b95ac1526e5)))
(k 7 5 11 0x37448cec829055aa34419fe232e59188d1122c80edca7f54a0e76a51314544c572e59488ba0c164b63f8591fcc79c8dd1f64c5730da09d445cfee552848ad41d6ce92bfc2c98e72a947fc54495fedd82a4c809ca539154e9055c8755a85c8b963ce4e516a418d96294f23469010fe6399c9091554843043869d6730b11b41c8c394924064a18f393968620ce58da4d4b11))))
(br 127
(br 76
(k 7 5 12 0x20a859051e2486167cc9e9aed0a291f2376a1ae90b1828f920a4148ccc527416ec6c5e86d528f90ae674342a54a58d0dba2468299c123339b4c7a8a42a92422248d82b05db2506f2468f85852d0d0b2473163847c2c8fc8d523e48a8be2164a295f24699d8213146a8b0d3d5b22a429dda8d11b549b2b129a262c72464af96ece4588a68c57ab042174d7a9250ce8386aa54ad7)
(br 88
(k 8 5 11 0xae27497a49c4d91458ab74949298a8dd8289d0e2935cb94415ae435cb1120a9c84e9d5ba1e4a90f2a09411272338a75ae25c388de2d52349c5c5a8de2744b5c9d5cb2521a24650519a2a743aaa446e5246ceab592812f496cc8c4ec8d41cc50d2828c9238490d54848ce23aa3c5063616c6d9da0d6b256b8466469d1530d0832a54a0514baa64aed9c83891b2925223663114342775bb692e1c4444ba57106236834ea4d4b410972928d948972d4bd92e9d92c8dcae9)
(br 94
(k 7 5 12 0x1e26ec2c37616930574bc444e8f96c87cce5ba1eb0b242217559ca74276913e672dd10b11b234eb5e4a0ea973e6228f052c2c48dea8d3e53a6c823633a9616564971551a7ca74d93a87112e24f195289712e8f2531b5a837c648c94591a84cf2595890ad44b9f224c815290b21446a5c57d2f235ac95aee9)
(br 82
(br 116
(k 8 5 12 0x1e228a90c458a9d12615c1c64a5d3e4494e369a187113a4a51b258dad43e64e0ce634684695cf960921549430fa3a8671a8a91530b9e95c36a35ea054da6870b0a24e8c641a361b390c6549454a447a472176893868a91bc1c53a274df290854b8852298c7c8a92d6d229aa9274ce8da0c2053a0de670da575494312f275a9d64b2b13a5aa4246c3c53a5aca5214186f19e1a46c469c44a4da930835484bcf56a751021d47141881234de49a764ad70d2468a7a088d257418693d46c12e85a1a1a8da0c8d91b46a9e5221ab51268d11a11a9d98834ad653550834ceae1f4573ad0622e5)
(k 8 5 13 0xae5049f5711255e525b1ca4a4d2414e524ad71cb23a08dd85875252e549c6c858f5549ca28b396e82a672dd37882915172b5a0b95262427ca744152936aa4a089d7ca53390499b53a6e9d44a53a5355212e6d1f249a75e2d79288d436228f11a545312b8637c86f0c637a3c2364249c38a34bfa7225325a6ccc94a9b213199e561f2611267ca75051419cbd5ae0a195d033122a4286d4092321a6310a93aba374106f3e86707a5799aa47888a96c6da091b3911f7687d2061a23d3b1ac6f1ae933485f11349867319a51a2265446b21431a36ae672ae21b57a8a3ca0c6c3c4d7498ed25e77432bca5cac1))
(k 5 5 10 0x6d57a744eb9429942e920a2e40b331428a13ed044942991f4d36972495051f54269235cac1)))))
(br 133
(br 94
(k 7 5 12 0x35c35e2209d2064a1f74d0c1b2be89ec2656e94e99c8f1b23646b93aa51ea2e44ccd7394e9b2ed4786babc1ae854ea96361b28da247abb44951e13d479298dc95ae204ef07519e7a634ea95d23bc77a74d92122256a6cb5e22570471d23bd723a5ea7f11eaf246d911f2b3a8810e936a3c14a90c95d29d0fed96b86c9196e8af4cc6d2293)
(k 8 5 15 0x47a36dd13a4ac95c556ae924a24b434e8b91554e982a518e304a7988c15ca643789d74860cc532670d95c93174833a8452a744caa419e4a54b64de8f958495eac108653a14749d46089d5c94c1d5728f18e548c15c8a72e48a8538c6c73c9e27506d10ac1988c72a62a53a187aaa4ce0f3250f533aa43c4eab947a64748a94c92142836952990c610cae853a88d2625713393bc435aa47ca7492a62c733899274b9bd4a693a54d3c929523c527909bc4ec5d1ea59cbb4374a91aeb520a3b64a6eb64de3d4ed1de6e88abb4dd47aa46e8dd47b653218a6d4241bd1e86aa47ab644345b4790d0449263649549479bdaeb516a16a426462d5f3251af153681bd06424e2b52731b2668f2666752a75d2b1))
(br 139
(k 7 5 11 0x31d3a80a3c2d42d49d92c6d06e9202404a94c89d7491b72ac423d22202f90f948a643e522808f95aa4e360ae9d74af42949da18dd12e3753aa5478b946899316931ea304a5749151e231d8b2514aa5ba673434182353a93165a18b9286495292e6ae694991ac111a888ada46b192a3dcaed)
(k 8 5 13 0x428856cc046cb5c374235bb1b488d96b86cb5c6ca6563050ea305ca23452b946c86cac672990d911a9d3a858a2458c54554e2a541ba453890a943e94a959a41b54a8d41840ddc94a4b690d29c88d899b45349e284aed972b06863047547bb4769ba17b116c8d714b15748e90a541bb58235c809b27306d52b0480ad437602455ae574784891ebd414297155297ae92022026d1e4914cb7636f9236374a4a22e54788f3645aba4749825aa95f237448b64514b57cba41ae6d748dd5aa3d7a2735f3045895219d6d4ad3a2a5321029960d5c92a622f67224e6d72a3dda3a458b644451b4288f2d563051b2608c122a9d2d4dd479152632524ad90ea1e4914cb7636f911a728d94c87d172e5608750b960b96ae2523689da2b94395826f47bb52723))))))
(br 107
(br 127
(br 90
(br 106
(k 7 5 10 0x46c7b0f77f90cf411271a094d386468493d4de432b0bcc268a4ce4245505a088ad048d9233dafe75389154841fe0b592aa46c266f1f15712e7ba087b4194107ba0c7dcb0d12e1e48707f3d92e75888550f68da949712e0ef3b27aafa5eb220e83237484269a4d0f73d0f64387b21e129d1414b83da5ebe1ec9708d3692e25c8d3dd7e12549d5e325)
(br 94
(k 6 5 9 0xf522a91ac48d20a29e328527621c9da3652234a688721d5e1a225eac12464f6420479be967186ba442c85ca61a29c38838b650b378cc4411a6f22a71216469b65211e4f5458dc8dd325)
(br 88
(k 7 5 9 0x4a64a4ba3434a6e4de530d2324a51986b641f60a8c92b7a81d6b2adc3456e1a718882eca49493125eb28d10e4dc9794b964a8f1414fc8fc8c0f73b4191b317a8b094f2927f1911e57c833dd061a5142dc6c41a5c1065b46c8c4e84ed151b52a3246c5a6828d918ae4ae9)
(k 8 5 12 0x53c6413b318fa422af3128646e90ae0da4b3a9315ecf64561711097848978c84789791cc4a0c140ea8582c6636185d24dc0f28582c66228d20a484a6ca5ea4563212e8311e5d0fe7b12338882b64709fd06574291f29b3120b2120aa09431911fbf87d1cb4d20a8ad0e6e21d4f296088da0c9e83e9ec41d5e83212aa9094b237433d87b5394d38ca4a1825e874d0f68da0ca1a9e52e52964ec4b9d4485067d3d894a0eaf0d749314642a5377293182d343660b3d11a378309c51e0ea94ba41bc832792e7d3dc362242c4166f43534a92860ee7b4395746d1e2876523691ca4c78c88f54bc49593191850e36f19485927e8f50ca2cc44693b1ba088d2621be374107f9484f419eca69459493b2315ba64aa5))))
(br 94
(k 7 5 11 0x29458a2214a6960b641b63248c44c460a3a5092722ae6d425d3251d22126d92c653a365828d1219b9231f21266d91ba64a09d9090592bd582a106f6a8896086a98c608c18a837a75aa671ea8f46c356be9493f2d2a28a75f74c96460b188b660a21a608b188b6423646304c6a728a908f936c963297)
(k 8 5 13 0x2944f5e2d504699c7b9187b04869a7b2387b91bc5aaad11a2355a20ad92644b932a91b23e4d94b8f9364dead528709ec92c8c8caa5624244b89d409090f321276918514e90908d269e52f253d88fcdd21274def12c427b239094d485e2a96ab1418cd20c57ab64f6495f23663249492c651a1ea2b62b3715b255095129b1b07b29e9af51426391a4a49b9299fc65f2a087b26e316568d08d20c6e9b257886ca149ba424846126e509230db43bb99cde3652e7b0de1512ca4c9786d04aba3626e6d31cd28c9412528fa5419d27376ca360a23425deb2313a4e636f11255088d8a49b53b2578aa5aac1)))
(br 133
(br 90
(br 106
(k 8 5 12 0x1dc9192358abc8f1378488925244cde220753048988c6c2da3d1a3a448e7a9b89bb84ff1b044c4470ca66e0ef9ec44a12532591a3d4a5703ad949294b22244cddde5b47a1c9289bc96464943c84b24a8a93d3a1e4869dcea8328e4de4b235792526e4dc88c96be473f9ec1df2122b49157a4c8e561118ad266e48c74d0c5789186cde5221b2944448dd34921a4d1232bdd28308b4791148636ef9e83dabc88c348891523636ef9693d4444266e15e7b9ec8c2534b74a9482847a944e9ee7a7727a4e86b15f23414f6910f62968f77cb64a6f)
(k 8 5 13 0x12d2bc6c2ba3c8d9d21bc849d263479b41bd1e7b0e93f9de4dcf616c94ba451e2a9188a9d66f1147a1c535414b4a0aa4ae454fe0de283159baa43a885508521bdde16c7538c651e2520f6479265b1925a07d9bc551ea98891b4a4909431fc8f9484ecc491cf6371574a9446c8dd6cd92822965a4986816e3645525298710b71b5290e2be7f1c2455312b325025d664b3b41abcf69d22a506364a5192364aebb413dc35d2284af1128ac448dc8c3d5113a4c5222af919ec9183a88d2da95239288d48c3c8ef3e96e22871b245489a490d0fb49748364c2a58892311a30a964a6f47ac4294fe4e88708695e227f2989b88591abc4666e0e2a51b3373f95e364dc436235f2223d49d91abcf61c436d2c1c6322db198d8d929aa78ea4950e1d4c71924b2952933063849b35b1ee23370c6888af8d88943c8d1ebd))
(k 8 5 14 0x1822450d4c95ec50f624aa5608b10e23e4aec1478355822b58f111ca7515a58874a757b25778d9274c11620a6c253b255ebbc24ac15e862be54a58a3e328d18e056b664a8f608a50aef509113a489bd5ac57088f588c14a4f90e592c44384c7958f94e54faf9259d9114ee53150e63d5822a47ab051e4544eb05de13a570df1b07ab15227b57c8c8a90e5695e2362be72f562cb5aa4552d3a40f723455aaef26e49436c55261b48791a3c84834a1e4a0f648c544393b2577b057aa10b101a6d34945496a2b093da443cc85aa6c8d95e8e123648c1d646993d91b5091522a7f56b558e13737c94185de2ae55e52ef46af4779212841ed268326e49472a4521a1a366f57b558305))
(br 145
(br 106
(br 55
(k 8 5 13 0x2c52e7b1521c248a74f71f0f253484b84921c33725b053682ccdc9bc15224dc9bdec4187acf60a91c9abc2c4da489011ea3aa463649490c6e0a23c84bec40abc8aa421ed1f62a853abd04ec86be57515275de274af96c4f543210f1949f213339272510d28d929b54a27450c84a6937929b5521052acf42eb95210e59b9b4485ea92c6d5ec12be2f444c4496a7a5ec6dde2c4226d2bd2bc8fd5c9ba3e278e54444f6528d93488c055e2bd067b2488f93c792f4418f21a43be2a88ddc74ca4fab123e46dde895083ca964f55f1b1128f3a91b1cb3747ca49599b8a4c1454cdd1eef094a74830d64dd62973dd7e4ab5)
(br 73
(k 6 5 8 0xa11213c942c716231d1a18e79021bbcba735088d13aa12ba3c14d1e6089e9ec57e7ac178836c14589ed06af)
(k 8 5 13 0x3ba7439af41b54ac10a5608c13b92e18f631824bddc5895c9f1f0ad48862a94da1826d202c5bf836b04ae8f09099cf24e88d0929d608244ce36a757aef0ef4943be8f2bb4818ebf37182ef0ea62c947a2c4e25dc24937a69837f04d18a5dafcf5e22748491142502bd0bd5881c5eb1b4ec843d57a3a90117a6362a44348e18484e94c962c6222a24e69b012121c29d3cbd58a6d4b87a93d10d22c50ba4dcdab10ee18e2727a75061e492a224909ba0deb210c62b4d22b4b29130542af0513886914a6d5887d95cee12e4e9b4577084bb8494a92525424f8f82ea76710ea299b47490913aa19b83e8b23690e7e57036c167ee1478e524a0b294cdd625142ccf54d0a5ca4bb2578d7c94894db482cde9a164569c44a6bf4d8f9150b257cf33d80b855eb5)))
(br 94
(k 8 5 15 0x3a447be4416361198da1622af096b855f21060a04bba0b1b57a444792d3e64a384b18d939514b128ae18887cba53a6d0afc95058f87377b641d2f92453a4448fc15b28d0da19d123a474922f94ea84465c213d3a46d1147ad44e8c14784ea3d429311f0ef3dcb46c836ba63ef94e8a10f950a748c911709050db1177ad51e8708f93bafc943a6bf453d922040a9cdb250ce8dddc24a6c9ec92a35df112b6af91ef96087d925a29b470a04588ad70c6d5e1b460abc224da8f5a84b56236ba49294574be53a6f)
(k 7 5 12 0x2328d8939f43ca5a4642da34fb1123694c951eb511e3d878a5c9d23d8a1271f23e6f04f5424f20b598f89d2b31f379ec14b9fdb64a74a3d8258be424ca550a0a4b49ba5c46a4457c6c4795f110fa968af889bd8a11e23c1853d24ca54a7b18e2123c9ed1e8d2428a8b12351e48458c542367e8f4386113b3f13a63c7c25aa29b47ad267e8f3dba42755e13a3eace74ac4244e94ba34af37c6d6ae1)))
(k 8 5 13 0x22b192b44ae2a45437b05f6d517a31cc1508c17dc44888e98a89d1d3158cbe4295b21f241b558e2b44654a234e28f01be4e4dc6f20e42f56aabd830507c9e5aa788479e2d55488aa3c788a1548f157b55823846095f11091445b22bd823051b051258a8929b4929bd82a15e8d903dd7cfe1ec609be1a3bc77bed1eb50fe252a507d77c451e4444787b4fe5212e7b2642146d5aa3e4ad908f242999b89386886cfcef94b057b0525a8abe427eb53f8b5478b516a60ca60a1423a56aa53041e52e2d583059084796ae98a8c712d928e241ad426e7b3fb946390560896bed1eef88b550f3b))))
(br 99
(br 106
(br 86
(br 67
(k 7 5 9 0x1f65b0f12d9b43f9438b90d14ae71fd439dc4c8a9f607f2da95e20fb38c543f91aa57383ecf2a79fc3487940a3c2968645d1f2f6ec24455ba7890d50c4e61b2b13222aa1a490d1ba4ed0e124ac4e8da1b4793dcee7325738434f6790ee1cf43869b4455ce6ea7506ff)
(k 8 5 14 0x4251f3b212dd2a24e4e99da2623d5184c540ea48c25ba8d05136a12a510b789ba22ae714592bc484c2d0248462a44488dd3bcbc2126b6ea46315226746bfc92a8615194c54812524a64aed26f117389d22241904888829d5e227462bc511929e646286830dd1d2314e941c540f27541c368e4a4525393ca7b2576b9c39eaa6e8830be79275de24b0518af195c8ca59d89d11a4783cbc55e7508aa3dbb0b20223446c8e3f1720a0691e66e0f28f579d646247110ea9dc164a16a55e23375343a88f57c8e52e7849212430d29a275ba4344ede2c54184558a912727973c943c666424f11e283023d9cfe274eee792d0c828f978878ce6471f01ae77256e8f11e3252730d4869a24a4f212a6a748f8e27591cadfe7b))
(br 90
(br 128
(k 7 5 9 0x4f23cfb24a44b9ca18fb4787f11784a3dce12c248f93cb865e8728684883708591e494c2495b85ce7b1de4a48abe5c20b3150f2a39fc94a564452992a3dce374f90dd3a8dd22a37686e735c265e932924568e4543bcfa1225a4f27547cf5c323)
(br 149
(k 8 5 14 0x21c424eadd0849832f43847890b855ee70af73c2cf64b1ce22a90915a2a16af3d92f3ec77a5e8343d1c3d87b23d2f385cea5035a0b09978a7a6f3b42c4a64a70b9cc10b3ca50b738a3a0dc31521a0d684cbcea22b3b70b755e3c48ab8473c942c836c362a754784553b7096c9da5e8377a4c0eb2f738416132f0da2246d3aa3d261e23867a424fa24ae747abc70c7cf723109a292542492c16ca24b23294dd9e925046d1647094e91b3c41ed0e1443a50e83aec342350f094490d21aa93c490ba41ee82ae88da8ae93c64a84a243d88fd74bf2321a84b74eaff)
(br 72
(k 8 5 10 0x1c29d26f291749bc2c929f64163eaac8c8a92986894b9dd23a494c3415e5291bee13472424861a484859d290c6eaaff24a778c123e4b5d2f98d8a3b9c386471f27a869091d6aaff3da3447ce18292f21b371214e8d4609ba4151f91cf55e374f91f3053f91f182739256eabc748757c83a9d3257fc6eaa284a18e13f9740fe83a1ba41d5ba0eb099bc344a4a62428ab84af8dc4e8e4bd25107150af8dc8dde93)
(k 8 5 11 0x42444a1315057a4e6e15e374fe9373c4c212892271573a46e912125f159b83ba4e46ef1154381ee9b2948e12fb15e9791590857c4e520f60962b2948612252ad92989b9dd25043ca13216ec342583fc5490b7490a5e22a7d29bbc4f65a2248ad25de4a54189ba44862a212909d5bb0d49890d5c848e90eb0d25cbc778ef2594d0e3ec8b9fee93d9112232f2ba74c6c6e9f3451379490d3c4ea3a53a374e9a29ec918fb22e91ba68f090f97491177b8446dba869114343c5f26e8dd4e874c6d1325a1bfeaa83))))
(br 84
(br 110
(k 7 5 11 0x3db8424693509f6ef105508a8d061aff053dc34173890bd509979133ee2e5dc47c264657c8a8f543a849795f35c35ff391124790545cfe21495bd5fe1fc6d4c8414fe20a7f90975261de7350a4490a563ee2e579de435fe1fd321a44edeb5513d42c1429a8418d0536c35263b47dbbc8a94386bfd0e83)
(k 8 5 13 0x290e12750a21d125f0af0f68f416760e13d9ccbe224112e1a790d7f97ccf2b2427d8af29a82bfe564841a656ff868ed10543656ff439d486932439237d87d9ac2fa2448d5e1c30523a4c7888917dce7da1c1c289274f609a89439093fd2306d49c164a6795890bc43fe5684b9c2570d738e7a6a242c8ef8d84bd252aa0b2b7f9057094d84c8cea791fe6089cc4473bfe2a4b4c1069338894893a26e4eb8434d24eb1549a848488490d828e9164be795791b1da5461b2b3c443657057f8439d33b778ed1fc4367aff21a3bde34d4487b1db170f149abc2850eef609053bced1ce3be2276ce415f093d90d20a6d25682abc27542ef498285c2ef43d1c9791b89a0aff8a88d8f60be7b95abc3d8a146caa9edc2ef25e264aa82bfe4683))
(br 87
(br 61
(k 7 5 11 0x1231d42c82052384c053ae720210b789d5324e8434f96ed1ca39e30b9b8298966d2023c48f1230d3aa642f9093a91780a741d64a46cacc8484c953add7388f4143c63e990e63c63e750ed1db3d1d522c505f9e88f73a7646790da2f891bc49e45c3693c8643505105279ea851e2c5608792b2e93753a83)
(k 8 5 12 0x20c8fbc4859f246e465712280a36418f124b2313b150514e89d24a0d426312246cc6958514a24edd22125197a740b3394ea862ae70fe4342464af131878878cf6461e4c6755083f89cd34713abfdba4e4a10916e9e48094291850a14916e95dce990e63481a50a993a9130d3432572f2564965f050ea174757c818a7a851d4d31b4888f41478be42470178b0451e424953b51e8610d92c146b9785d246176a3258d86d226f98084ea3c23e4644de24ed231cf2b928f50d3ab74f208534b741e47d6ea744be36436764bde24bd0d82b050693))
(k 5 5 6 0x1ac4992f43cac1ae9b0121212669426568d1253bccea1)))))
(br 115
(br 86
(k 8 5 13 0x10d444ea1d4a6790be1b442db2ed3f95d418368bed9289111fc414752fabc8c9025146776896cdc4ac2c42db32588d0c628f99190d76825b6f85d0e235d3ccc48595246525a183aaa506314a23c443616c541478c94f2ff0455da88cc65e142ff2f8ed1ba95263256ca1c4284c5b3111da3a62228f31c992cce4451728e8bd448ba5719222969118bc24f625a3162e3a4d97c9ba4b08897c96446127b0793dad448de2445b2374313a420a5f98cac961848cb7492a0b093d8f9105a49ec7cc8c3d98b115a90d1e2232f097be69a212dd8299c3384350b33cacbe7b0f124a4468b393c90a877fa343650e1724eca28747887216465b24ec5ccc4a23da3c3ba224149dc54d998bfc864292f1f70526ea1a5e8709bc96be97a84fea5)
(br 82
(k 7 5 11 0x3fc3f9524941d483414343f83ac3672ff4989ba02b53dc44243257f87f9784c61a8513b4be1af19ca024944be1b39404a217c2f9f72b54a64499213e486c456a11ba0a4c4bce13c6824b1251e30da09d48aa1a2faa6720b6b9126096e1a3871096b997c6c2472f0969d86dadd3d7325958b921a25b4f16a7570c444c8932891750d095ac96028f)
(br 90
(k 7 5 13 0x22b01035b86023fc8ab8486a2620b299588e384b920b293e4fe750e1414f9578273fa442e61a3f86b4347f80c450a24a44c989c32b3f9d4868f992a45d24542e6230d3a48a8b9989258290570cac0db457c891ae4e188c051e9301e6228507b86ba5fe4144451298c351e20a48e4a8f062cb5c2e99587ca1a25a7b2fba5228d)
(k 8 5 13 0x1d41e61a48ca5a473992bb42127547b740b30188913748859194264a5147c54385052392522622808ed74a5428642d373fe4b39245da1da709310c68da72e10c69ca162a7502ecde4a2f82bc948e48df6916ea646ea0a262e13b47fc14375c28f22a4152a76c4415e8370a1a2572176ba5263ec3fe372b0f6488e92472b7fbb44bc4bd071504851942d34f72b7f90d41446d071198b143fd0a959222e6ff4185460a8a89486d0e5edd4caa47c87f88348be4b39455766f056e87ca0aff46846c16221b2224f23e53a38438672756ea4c4284b888879c84b2472595a351e24a7cc143fe4a48c91c9656033ce5057fa3522ed0839587524a1fd07199c897a5af91d48691b1d438bb6732525f0548b7532b9))))
(br 112
(br 116
(k 7 5 9 0xc52463fc42c8cf68d15e2bdeaa128650e8e106f94892111f239582432b41cc5ea24477a0e2a4a4989de1ec51e2aef97a0d0e4848f123489ec0613da0e62f50f9978efa387ccbc7cd1d225352395cb51ab5)
(k 8 5 16 0x2e4a1152106a9a38b91f445506a995c142c6a982850e7b018b83da244ad393a94728f3142ae441aa62add1054189bbe4404d2956e92320c22a82bfd0bbfb75524141acba41485c54eadd5c87915c9d9fc94bfc4a5ea51e2a0d62b8fe613dddc3a8755cd040fedd48c2c26eaf1373e9fe8e247154b602f95a92f4aca92846e8ff958dd1f32d80ad54a3bc20dff470f649cac4e8ff50c7ace4c6414ef20a20dba4f49ae51a2723e4dd80c5c5a9179ca3445d238091a7b105172dd234ce374af216455f2b53aa96202b53764653e2e934789c98c2360a46449c55436ea144a94212624d0b1507547c043a87523a45baaf2563fd154189341441c55baa94cc6c629420a94ea84468a943c14ab88f8aad5133a84b6aa690b9278ef91a345c9529915e4b56a41454965de7b41825a8797896c55233dad60311))
(br 118
(br 82
(k 7 5 10 0x4bd32b910b35892a6662c125e7501d66236cbd323ed832b09b9728f989257cab44c5322149295d2f9c9393a8875692f2642a90aad2db744bd1713b235c9173ed3124a91bfd8248c2160b1b10e21c97c166248dfec19587791f8b8c12160a7b0d642a1d5a8d)
(br 76
(k 8 5 12 0x2443da1b4707ca464af10eafb0f19b9f624c7d9ee467cd149c915568751398d91d22091c6d273722aada2b7421e7225682a358215cf920c3ece24be168d4883ac3460c149589c98e2e21c97c8c56c5e8a43456d0e772578ae48286922e779ed0a4144be726362848a344892a930954acda872560918a9d5ba25f2b25e9146c2d7218c4de5e4f5e27d9453ee724be8e7522aa38a8a0a750578da4650c694e65e4748b755e24a910a1d2ccef137482875545f7170fb5792b97846a458b2312a8288f46892b65156ec2c2fa4a216f124a829e4fe8756cc41ed1f9292f4965650c9192f0f275a2ab4a1a432b15e48e629588d29af921ca19ed5b257891529a419ed47091c849091ac162cae0a4142b50e2b6171510a4e65f0d0b921e622173156c945ce4a2a441582b986cadbaff)
(k 7 5 11 0xf5122ff23e415ea7fa141f29d6e834b043758279488453a49d05d1a50a82882cbe6e4bd057ab0506af1fe60a4621a8530506123253fde228628bd49ccec7a882cadfec123dbaa90756e9252346e9e28a9d64645497c8e560ef2520c479c48b88f919311a8339fe91262495ff2b82a3582b9)))
(k 6 5 9 0x2b4a13d424c97c8e5705272319ea829053a85cc8c2e683391e2754c9174148ca468756b74508ad16d56a864a82880ad41c4f61379796c358b68543ab5baf9)))))
(br 94
(br 72
(br 55
(k 7 5 10 0x1f44b9f2f10c51ba7f299244662a1fe6e8124a3fe2a3e52512f50dbb059390520482a36577da64919c228650e1b47849050bf390dd45e870925645529252750eb378d83d121a7a5c809093ab76876925818cdda7cbc6e9239bc6e4ed5)
(k 8 5 16 0x49489a56d50a69d52512a3c929f63fc95cec958754798c4b2f26e23c34b54964541f32b48ced42cb4309f48a8b93ab54c71b1253a947298d623cd52725c91e24b091c3216a9d4962426b172610c27d2424948d9751e425aa7531d0c2e8ff1f294d1441652286aaca4ba42cff3ada4963e4ff9384492c7f1e23c4527b25225add7c98caca4621b473fe423ed25948dd7ca3e362864561a8992580c24386568a9554942f93b3791a4f296aad47fa0a1a4eda787b28aa88921e88cc544a229a48ba8675232848d4544d27f9db27a68ed1bb439086ea4615dda7b18c318ff3edba3fcc7d34a1c864a8f8d850d1ba69ac8f2262021646da69ad1e7b568869247fc8494a2a869152a321809294064e691f4348948551b64301a3a467b246c51439094748612097012772b11f23949d5aa97))
(br 86
(k 7 5 12 0x7b07d37c243fcfa14d3aa5c3e9026f84da43484b4712abe40c3436e8f7090fa3092f84c54de7f11924a4269a48cc2971b50a3f878c651508fa68be973a8f1233154086ac8c74892a04da513d9291199b9b44093726f3d3ee5e0fa53a184530c243092e91bc4df45)
(k 8 5 13 0x3e49d0f962bc44e9c3151e28a9bc3a455636f996837ba53a3862a6d03ea7a99368e9314d5788d50c68f4e82472d359ec46ce99698c349b4465e25142d148a9123882e9ec949f23098d0a0be89c35d248d156a8b4ca42152e0bf5944ba47f88f93be64ab509dd0e420ff38633211557c8f98cd14a238470be56a0f90f7131fedd2b944e62e4b50b9384ed2d5bb4331870c5429c642256a712e4909c21c321a1838642859cb745a890b748cc2673254788ac241ec3dd0e1313025d064212f218496d11390a4e5a653095ac3444e1a3c6465ccac9ea124851378a1a484b16ece5aa7510a13b42d3642214715a8b59188a923849b5023c521243254c892c241f492a061369127454812883dcdcde7f11e1621a48edd212510374d2854bd649616249ca3379187b24e4a509a19d4df21059496464a448ceb2584ad5ab01)))
(br 90
(br 88
(k 7 5 10 0x46c44c948a9c43ca264550986894ad3151431f6924347d949d6564548a91586cbc435bb43808a150dcad522a1e5aa0a27992857094c54fa6338925114591113e98e02252449c5ca1aa1127cc9656ff1096a901889014ae4b23125288974e8a3c261a224f96e92c4261a6e8dd2e98cea8f)
(br 73
(k 8 5 14 0x1e6270d13a434f3010894c686e525a455c222a3e4c7050f9969f66eb85223848aa0b2924ef93a85cc345ca1b0188a1431a2a455c2224f94351510d24913473a8b9394709f28ac06220f29d404949ca5d04ebe69ea1945445ca28b2913af9959d64a8f24a7084ae5b2713a8ab8522e921236817c6d35cc61a42e2a1732524b271724342ec2e4a690b9869d622123092167f9228487f1d57221a59d639bd0d0b1736d34cc42fc560a46c84b7488cc488c8dc2414a7c943a87f384d37526e45e9e82847d3e4b277cab44889110d958919285f89964d613a9121a849d4f2384406aa1b47947c94386432b91842ca43eda470cf44295a1f484c34ea690e112584c34ea791c21ed0b109a694594a172525a462a4ac8ac6d0109bc8cbee110d3c891485724bc92a4343849d5bad5)
(k 8 5 13 0x9115fac9292528f080cec7590c268e4350149622434566770115a4561b2d2023790188c969e4f48aca429729a39bd1189859414e1070d36536721a8a90b90915a292125282d6447c2c73470d221b292c9bc4569a22ae1b3c8e566b13b4264a22644e8e9124a4a4ff89ab48592370cae2a25a2b64b096e974ac9d2455c202c9762a7f0969d4892d2467492b50e0b4924a91c44928b30956882c943fe564350ba3c844955b1120a44e234921a22325a1c24ea4ed1124a48d1170a3c90a4a88c342b33b90d0e0279)))
(br 98
(k 8 5 13 0x1bc4b50d48a3c8b89d31c6c488f121a9124da44ee4a95c8c3e86d25f013f8ad20256cbc56a3e8a2148290b2f0ad25a3d23152a241456c465a4147494d928699da0b151394b6220f283ac88f34aa6d240492a6e6f21a2764a969e489a03153f82cbc44962a919390da69a691b48d159b9e4928858aa848091574870c548bc04f29da293940420eb2a924648eb2a19085941482ab44adc24960b2d2270d1157092582dfc908455c21b60a83958384f31513b2180939484ff8682c9b4a1c5c1b4d2750349b69b059292d227b236929150fe5d41870883549b44ad523fca2cacf32120295c8c9d87d1454ec97c868e38470cbe466d959210e1444da832ec55aa07f92b94868633ec051eb1)
(k 7 5 11 0x10520a1d48328ae128a38643056ec6c4e8893c81149da0c84e56ea3c4ae5e4ae3628891918917c8850d2929fc82a45baad1216e86e8eb453947c9214b8a0b95bb254eac4143929d4928ea6d488a0c95ca2b4a29908698cf221ab1245024f4aa8a2bb5225542ba3cdb252032b91836a442566386831c34bab110d4295a2140de36829752293018e6e9186891848419b4504851e52293909d5bad5))))))))
(br 137
(br 91
(br 120
(br 106
(br 72
(k 7 5 11 0x318235d2754f8bd17a6914d929299e9d4be4f4e71299e97449ab4ce0f6932249f631155e91573c041b68222485c541b58a44ce6764c51f3bc53df60c6a19ea26524c44c50a6d1317da262e58c48525919259897c5a92327d424e434cc51b3d3a8349fe3c834cc51ac52b69ac706f1ee521db6949c8a95ac7628176628fcf42fc9d264c4491e49e8debd0a194bb4eaaf)
(br 99
(k 8 5 14 0x48c7c842cfe474d0849d4896e81d4e6a10ea8546c5cab850a4c896e8a5a4c2965550891a4d827346850a2445df74142ca49ea6624c9da84e79282151250b743052642a36524ec215131706ed5deb2996dc4234d62246088b9753e8d398a10a2c12542e82ecf6b64a845d1a4d1ea5d60a24ce1299e9cc508c52c8f94a46e9296091741bed126711a39d266b42822582dd1f6738ef49a347d85d428ef49842d3d8a833691721c42e5b5922e28267438dd90d1457846c5d2b093c86d0852f9e427d1a42a24499297a8ff4590224323217093ca544292926244bfe7a4c4f51eaff6ea84eb3906b3edba39d234a491bee7b010e640840b9cda14d92be42f92128c8cf228494abc1e542fb11a1e4519d89f23652e73588abec218e3232024f4718f88120e2a1066d42e62e70aa5a9060d6dd3cabc22b2922ae92a9213ca84eaad)
(k 8 5 11 0x853e45093142c5c508a6c5d0b2905d3c87950894ccd0b711ba4a494a7d179993f12c94a7e6736ce49c94d8b89ea151f94c049285ec7e464962e45529b895b11b3b24a3ec43a8653331292634d429ea05d44a15066d9cbbc748591c45ea04aa42891cf4f20968d6af2327222d5b312484f9daa110191a56421299e9d44a883499313a88fcf46ecb49ccc6ae491396e9391e4834a93d24d5b2177abc07573a34ce4247cc54a2ca494cf50a21c749d43a8da9303899d3e2ce7545b9d5a4f51747c2c88d44b9e02b5)))
(br 118
(k 7 5 12 0x9f02cca55b4d0c5a6a4f210a194a430f28259c4298b4d989430ea42d36521f2618788524c3ccb53e45a444a4929f30f318a514187c9516d912213b45c7e1e43d21928c52b69a9722e224a52525046e859992110a6c97b410a192ca422d21a1cee1ebf)
(br 124
(k 8 5 12 0x8f8c7435cf0f10d8f90d73ab4488e79490f86c6c859094c457a544c6962f4c7358a508563a1d43456e818ea573d0452c5e1b3906ca95ba45c578d9b6b1d5a11777ab5224c452a2f1f15a4c5baaf132488994a55ad9178dd14a31d1786ce431cd94c8c72965918e0dee72cd0d1f948c78bab4e214a47e46c71171b32363ab50f250590b56ecc493b1442886a157a49d8b714f8638bda2b7493a62c59c8853bc3797a4891521498b158e2635b5ab9d5b4d)
(br 115
(k 8 5 13 0x10f21e4d4a8455162cf2324b3163ab69a9913d4c897469154f4c7202974a8a6c544fa0292a356a08b52ece59d2e50cb3d2e9b25262749420a28b28485ba485b1d0249d331556ca463a4631c404d32110f98c3453e732d9d88b4548093e31d332d20222c4e5d2754b834a2c85112b563c36822827fa2c98ad49c8ad9d84591aad405fe2d40d66939912459194350a514fb1e9aa509c86ca048522b0f28abc4350142ad44090aa686f87ace971397a84bae48fcb6468a8a1ad43150da7894abc42ae6ce97a6a44c610d3aa444a6368510d4292d4a6be4b46b1222b4a2c5918852451b8aabd3e14b0f12187893a961a96ba4409213654a56448cb41ad2ef591ce47a9218a84369f010daad4b96a15b1548d3516bd)
(k 8 5 13 0x10d10d3aa5ca6919b18972544b89750b7672ef29a5a91527d5a29b310f54a8d34327243a85ba534ad21e4052a50d5a21d42dd408a68a14f9014c682dd4c89caba34842943254f87a8d7394068252c173232b93e8520269a6b754a364a51b250b743d525a0850c96530f14d0a2d9e524ee1e6b22ea16e8dd14b210956ea43297ace51a3d4ac8d93d67253662dd5fbfc17f297a8ef8a9233a448cf57786f1defb4c5bb4d24628652266bd0f52158edda69d3714f88aca4af2534d053e2aaf2d5f674bbd5a1b221cbd62cb46cc34295292fdb20df5717aa177bd6730b)))))
(br 90
(br 106
(br 138
(k 8 5 11 0x202891270914284836a4df2e12461fe834491f28f237489fcac7489f49a0dc2c712d7487095f6952415a91b0926e99193110e4995ee98589f2b43e85d48d045e925a092c57848d0527697cbbc808848b124dd3354f8674044268e9f4589128280d749d8ad9a931434a6cd44b091262b51648ba55e26290a2c57b1c2bdd22fe632b13b98ab4da29c9894d9a8ad2775d9587531c4fd8e8ee92761bc3ed74f247d1301a4b9c7d93e5792b117471122252642b757e2bc37a2c98a9257cac45ab41be9249c3ea4d5e9110a214b686d749d68e2bc15f7f3eba6560fa7d9c55a2f4af15ae948d1495889638de2b43aa4527579a5cf29)
(br 66
(k 7 5 12 0x7c964c11094f5292ca9c1e509a29d422e897783ecc6123bdf2910e1a494b11b317c931849170bd27a69ac92194b9e1b2b262164a29e69621eca21e7a1214f4ba9128a5917e579a6522bc91bbcd620c8492b5fb9c4c4d27c87ec5e22ef4495d1cf3d262708894c498bee92fd024a4269948499a5cf0d09f8689f49c24eb4713fae9237e891cf4fb2fdba3749ac255b06b6ed15cf01)
(k 8 5 13 0x948d2fb12b7790ea710e468909a45f95b29369231829f05d70c04f293266a49298692d748bd80a2492895bf69243414369928a1869d5d21474ad6251cea3b848bd5747485f8df5d2c674d164660c440f6e71dc24738e7374c19a8af2d2dd306570d948f92570d4c457ca48d29c488f26e83348d8e930f93f5de535231d27ea929ea8474a4e568927d2c21a895e8bf0da0d284b74c6469263d0f21e46b1bcfa1d522af17e449318da2dcf27)))
(br 99
(br 112
(k 8 5 13 0x47d110d63753f190fa126693a8dd45bf421f8d3e8691ea7d25a796289f4993ca6a7a13cf96e834ca5ea14d9abe452a4af5a89495949f08fcc4faf97e984878be14a9f458749114a4d23163249338a10d2c518a3a50f3e4da7d0698789f48d262858a79278a50faf9033a58f9464779ea1fb2b9db75064ee1e444f9919a43c9011d23a4c70f14a9f3eb9cc35d2321a4dd4b44fd76521a4969fa59358694b58a25262c647fbe47a93fb387fd2e62358f962d34fd1297a931968419a4a3cc46b1eac5a69477ee54962547f9ba4a5ea525fa6929a6e93513f25aec64c24643f68e6988a1448ce79587492c75125318fa47d0e6187850a1c2889aa8e51cc6e70f5259a5d20a29f2469a7d09fab94d7ca158a4ec74bbc948d29f1f24ee1e09374d1dde1a4851853e3b0a18c8714f8a17cc950715)
(k 8 5 12 0x3d4505fa468a0bf4ea48d5b1121e569152b69af903f61f3b15a45894bd5074b12333a4d1a1f7470d6ad21a20d268d2465744fecf0d1268da3896cc52356d2e2243462c94629274d0af359267d21e89056d2e9a496535d15e8787ec9446ca4468fa4891105d92abe8f4da598423f4ba68a395b2343c55f2e9043c54d24ac42a7e162033308cd748599c2d4a3f4891233ca4c4488957879405275d1424a61e80984498692590125280bfcc2857cb74529d2868e9226221d43aabd232d2dd94846d3494bd49e95a1d3254d69b111ba1f491a6be43d47ac443ebe69a3d6763e47cb76535d3091114a314ff88a77590f50d30d368934051157ca4a08dd51cc63690d0d235d1652f9428ff42c8488918cfa42d26af21f4929431452e5347a6be62ae7))
(br 127
(k 8 5 14 0x10ac50755e9ea4b1fa4958a49535a184ee4285989849ec049a8c5a68aeb164a3e5fb2b10d4292507d38a2d7a7a93b17b0d95a02dd1293d87cd0cc61eb3b46d1644446622630f546a1a8b808bd52e56d914d9a93588892c468a126f98a826abd4f4a5d148e1294557a7c91d5e4541f4c2f91314d58a1ecdd30b84ce4b98c8a8449b5ea53cce8b878a2cd5291ea42a7c94c460215f670ada6c34a6a9e3d6961f2e10f9a5a9f4d6283e98c47579842cf293e4c607acf49247458e13e453df2c521a9333a14a68c61c475085a59b4be0da5f0ea63a7a5e56e7)
(br 134
(k 8 5 12 0x49c4597a22e570b12744be4404bd2288b2f52b8584598c859d50188b64516224f61e43d3e17f4d95885049abc572b1014b86d23e972027d90188a1486630f815f4743eb68926288b644f8c65e9272fc2464e17f2b36d1e9af98d8428d94ba3453d2e2fc6f45944988a7a2297115339f5622251113f1b10a53e574d7c98c4592b5788b25c4ba4edd24af96caf422c31a5d7a46842af495a35b215f4ba35624544fd2c17c33afcda4f55f2b22a92c3cd32921e2125f2528898d0a28f110bf2031131d7c5f8bf4f8a7ba6574d13e52e1e17e6d95ca4ce1155f94d1621e53e56634b9d476e7)
(k 7 5 12 0xef1295892922a9ea6288c653e2c43f6629fa49159591f1eb4929224ebe88c65dee112b5f92b1bc27ebf297090f17a2bc8ad268e24e57297a83ad1e22e722a6c8d96e812662afd1f93c549488fab62a6d7388fd3447dc33523e88d7ddef9)))))
(br 108
(br 110
(br 66
(br 148
(k 7 5 11 0x5c8a26312e2e57f332ca436ba99052bd5fe12e3fd33457cce4459de738509de5fc96562650d9c9d42864a2fe3617e633bcf6294ff0cf1c68af94367233c8dcc4468f542dde3d5fe3d463c959ea10cf92c36568316524345a193325c495434bb3cd61cf453e47788727bb542ad0994391b1cf259881ed2b67c961b0f)
(k 8 5 13 0x31c27cac31e1ee71eb0b1fa0fac70e6f54187d808f50fd95b1e162fdce46410e5752b7aa65fb39405ff4128648e8a2fd2342c2b646ff8c89fbfe020eabf2430f2b2ff24b0b86af42b676055c699ec3e4298cec3bccf95d06360ad98c65fe2fc5f8ec1d57e4ed9e51e972b05088d3dcee430f86bb418e23a13439e8568ff73d0d1b9887ed2d411ff239c96114233ec74112b67c34a0b1e4a3bc7fa647790e246ff4cce418d2b0c6282c7679154211aa10e6cf19f2b142ff4ca0c468faa094352c068af9))
(br 58
(k 8 5 11 0x282a12c42866a20c9392b9c232869eb397f88c92786a37350b986c95cf2b28ea0bbc33e1639c42e4b0d046ce5fef594880b9c67c2c30880984f214b7ec2c43d42f539bfe6a094bfdea6d09cbd4da3d1fe5790642c7fa16997ea0273a0b1c7a9197388d11aed1322651a76bd47f9de3bd5b0b399294e4405291eb397fd0c85856bf4877fcc4c28b17a9a898a85da2b443a849c8ad92b9e5215a713d48ca1a285eb392627abf5fe97)
(br 82
(k 7 5 8 0x91ab43d6770f10f44c944d6027c87cab51a1eaff33cfb3915a1866243e861f483030a34d6ada58224d63e48d3ebfc8cb9e728b21e809ce33c9dbfd292527c8f94a4c27d9c89d8f5949cc4a506b91ce87a064a97)
(k 8 5 13 0x19df2a12c480894cadda3fc41be5fa1728b9ca34bd17a948730e745a4f2976ab41332b8d8c125e72434679fe404d7450791cd3241cc5fa10eff0e241abc061988ffa2a34e6c7568a14e476939405fe1ce76c105746d1a0e68da188b1e410e693f58e8d3588d0f2f950ab4458a1a1a8b4690140af4ab35097948990c7adbe6723b458b3d310ed5c95719f2b58c346790263822be4aaa14184ae1a73ca48692e28652ed8789ac6c22c357a21c4587b7c9544b8e62658ea156c944a5321ac99097338ff41a85da48c3fe1e9cd0c338ffa1a5c1ff399492942c7fa0d42c74684adfe9921690ac43991b96bb4958999cca4faf5))))
(br 118
(k 8 5 12 0x25c5cb3c5054a21e52262a55c91b0a598ae452dfe4957226a9177ab4928ff4952f2b67c64428ef1de4c9eb293e846a2e1a19ea112950d049492998bbc42e1a4c5728b3a896858cc68e264a10eb41465fe5cbf486c9656bf02e697290a18d8e73517e0bf3ad2e620973a8975cabecf47318ff296f942c4855e4c439c357f47459290e70d0737c8a517a39c952e6f12e8c8a5cd545586622354a1174b59e36ff21abf95b9c6788d2c2a17c867cf477cd72650490cec4688b52b9ccf398a533ca0a7a2348da84296bae99dc847e95f52cfd50919a1cd5fe14b2d14b47e8295c95724aca13e4f507519ea112e8d7a8c127631a56cf42c8445c946092b6783c9541ccaa8d0c62875967a15f3358682859e10e754bc949287352d1633c39c952ea528255d1a3e4e64948d8685666b1b1fe8750a16530f)
(br 94
(k 8 5 12 0x1351fa3a839d0e6a9101cd329591e1a4243fecefd91a1447c3e93d224448794591bf50aef0e9909f2436523f4a19fa8d17294d0646294b2a234508d9abfd298c834a943a55b45283112cf299687ca22451d288a0488ae47c87574ca5de97172778ff282f921b350f91aa1b25216c52783f6467ccace64450b4fc3a8fd7fa17230e65151a494a2f945811af98692b7fb14809257cd8c869fe2b74788c852e50c86ca4869353f50d46862c8e32ff23e62a1a3150da3862d051980c447f8c5929fa86c2d0abf0ff4b9162bc4b9d44bbfc273357fc04429160c5b8ce52f0dad8528e9a2cb4ad88498e863fc56a2dd3351164a5d3259181234511639a151b0d091a0c95f2e7)
(br 82
(k 7 5 9 0x42c21e52445729727e9588542dce6b10b9498e7ca84959fe458889cc1b4ad7ca84889231ff0f43a358ec50929b52b4b91a0ef4ad0a839492b0ef94c8e16405392562366a25c31d5b9ea8474a728d90c3dfef5)
(br 98
(k 8 5 11 0x18e80b9c9e833c3cbf7ebfc202f57fa344061e408a1c3d234691b5f89ca5b0d23291b1e1621f3150c3ace4a1c04485fee909ca36020c69786a05cf3510a52c42a3f234689c98c31d5f10a4bab66a12e512be8d869d47f87f98d0a45a65ce46c4c8973a88b46c348d8991332d13222cea8d86ce46089722c057f11097223015f88504b915125128443d1f10afd6391bafd8cc61317ed049891f46cd33521e7fa3f2309ebfce6458594c62f42b9c869023fcce45afd323fc7f856a848d8fc8d0ef9)
(br 122
(k 7 5 10 0xb121448a34732724ad62b917e50a1a122992c4fa10a8324631d4259cc7a192d74a451b29087a0542142949b426542fda08a1272bf10d4ad432924295ac4fa2028b1490ea99405164049fce59f232424fc80cacad8a174c868252d3f30eafcee6b0f46bfc429673be527f92918e4a52b3ecb54212d86cfc91a2d7f0b)
(k 8 5 15 0x4e5fe244ff67afc9387324532272ff33c6399f6321d072313b99819dff0f06787c35820f2cf2652243c3c8e699638938d23795c45b1c3fe1e7321e3fe471f10f63a1c3fc43c3d8f3b122398a5cc61e4c5239db3cab3518e46d0d24699888911422861e877f90d1357fc8e16750c62364621e3223ec71069ea56ff11b26b0d7c90d7fc3ca390b8689acac86c2dfebf4c88d1357f90d5fc2c2358e3be8a87be54285047d8f119183fe474507ba2851ecf458cc44ea51443c6450be50a46c4686943942ff2172d13f59dfe47c21df2a11d23fe3e8d63c8e6a07925d9f3516b215f20f68531d9f0f0c78890f9a8997c89a94394a144aca22350a234ea9738863d2caf85b9e1a256b121b290c71628cca5430b0a19490b1629786b9c13ca29ed2d25235875a1c652e21a8b132c773c445098e2644b8f27173be64aad)))))))
(br 99
(br 110
(br 66
(br 124
(k 6 5 9 0x9f868e110f4550c943094757cc427d4a2bc2634b9eb9dfe117b9943b2d2c9e112a0a0ca0b9d23ad9311130d06d679f4a514141835d06c643a868b39)
(br 148
(k 7 5 11 0x9f85d9e4b5707fa3457b56bb0d0abd75ab0115a464b2c06bb2d27a7a84aa7ca3b3e824366643caf1ab01aec848d8d64868645c6a93df6354c114a33daa3051a6b86846bfc509de750e7284eaaf28e092a177a0deb3921e4a8ad2887515b0b508ad1eaff3555e21c95c2d3233c3b224b9284991c23ece2285ea7508960b550715)
(k 8 5 13 0x4640aecf4190b3fc90bd4eab9042dfe4719e83498fb49485c54172e742e8f0d4489892308f0bb2bf4a3c54ea1f63ec8c43bfc7db9e0219f3910685bec7fcc430475989733fca2b9e730d13d7f90719246435fe3edcf01a6a644f9ea8c885c3519ae9171123ab9c8ca2f3390846c5c8c88d86a4646523a0bfc4c8750ff9ea64e6e79ca9451d3e40448e02c1123809e4868c180a26b219f5b1fe3a9018b92313f177d8751428367a24508a157899bed6524759808fb1f6c1869e672d51325c85cb9cc24fc6b80823ae5ea2e450c8c50c944f9ab317e86b46443841ae5eb511435ca25019684fa25191de4f8e7225069529a20e8273ae64211c8928644a0c44a849da4643a643aa1e4c50f41ae62ae1)))
(br 138
(k 7 5 12 0x10b39c739831910e2e4569a4c21276748441ab41855e9573877942ad858752b45ca2c5c895bd4e6830d23fc95a0d0b5088713150c2d5a6d40ca49d93911220cfac150834a7233d066d56b5420cd2738930a24a5ea252f59d9a4e7368830d289067a1f437a8c2755c89c93b50441ce41a4837786967ca5ea6d50b84399421ce3ace4348876787173850ab617291ce19d42e13687309333c2d8299)
(br 156
(k 7 5 11 0xe711a73ca473b84f917250895224399f44c9d55e234f930bf43e839c351a112a13d44251a736ab042851a112af425f2285c23f446a4d2a142e10e1a0870a66cafd3a833e528d172e17a87fbd420cf544b05aa6d1263a873a366a106950eaa126a284eae770886a4ca17c90d14b50ca69539c2f8752987556abc1d67a7c9332b27586a85aa79)
(k 8 5 13 0x7906150880abd327d099919ce8787a9cf2b418e7182934fa3498a124d4d596884b5498be55e3549950ab4849092b498a65fa7510b7d8939187c9f55e1ff2313b4a923509eb0f1aa43ab4da3e491a3480856a85f25506b3484cc2d269525a4b4d64854248d261272357b54f20d267a0c4c99e7d01adaa6967ab494a161cf3bbaa9456823b5506424fd87894b04f92470b5092327d260554fc25ce8d21a42c7fab467849c8e16997e8a51aa48e172b849d4e62b440512306333512a1d421f697ea54d221f0973b8420caf1ce55e6242d43258490142d832924a528a17ebe4c35d11742e325049a9ab311722253e56cb43ec83a0972f507abfe564fa4c4d5c21177a87ab84db41448ff4c8d52172524b657ca85fa3d47a91b0f2529a8934aa7c1ce4a4ac2c24e1a20dea988af94b55834b))))
(br 115
(br 138
(k 8 5 12 0x21a3698daa1d325708d51f26a89f2065a6306d9eb85124b4a6be44fbed32c51320ce8923219cba6d7095715f471d2e17aa543a84cc652da6ab4a68d53e50a101a6bed322648c841d34dae104ad5f69a69021b436d05c2f54a8349328513e8b09f4590c27c8913e7da69cd4a3e48515e3150a3a4c23e64b4d42d5a511c23e4e1338579f43e8ff9eb85ea4943090a671024f9f54a20d29216891293ee1a916a88152d5aa1)
(k 8 5 13 0x246990fae16289ca02ff6a887a02c518a8908d404af629ce5a7929a2aea57a8d513e27eaea5398d50d51ab233aab40eb1f36aaea59cc241d5aa47c752326d6291231496a269608da6b1492ab4c2086cc4616286a90d989d43a9351a5f39a4498846c34da7c8534be88a02535f2c514a0eaa148c79a28a580b54ad887a9a3352bd4314f22894b264b9ad8ab8ffa2c444ed42d5988c57c8990a246875a29cd4b0d9c86ac34288ff1019a9458b231ea1a61a891aa28532a590888b14315c22649f43e1b3129427311629ea27daa222d518ae13c880bec8095e55d3f1128a265a85))
(br 112
(k 7 5 12 0x7323e9523e928439a65ac50993a62a21e5a49467a73154b50a096b3cb92829598a15fa50444cd4349778a93e77cedea45d110da48e4227e2a96a16328310a4392308da44833691591cf44441e66b1b9c90f2d6293d1231508588888a150f2d6a8aec5420e7620d0fa0867a0c6d13e7d4889c90f3586b6ab3d0b2d7a883089879b47a9233cb547c92388a15faa1)
(br 116
(k 8 5 11 0x969a55b290ad94bfcf922a2465a4a55e4a5ea314ad889152448abbdaafb057c555a444889f2af62c641d5323e47ca1a6956887be433e6248e5a9a82b662fd7c9a58a13daa790e633e5233c4d59f2d0c27cbf421e527cc555a1132d08aab59e455f6242ef22a3cab65a916aa84629aa31494bec62c3eba33cc519e913044a93b9a9eafda589106d3a9399a9257cbf43ab5436887cec7f9b67e0a5ca5069167bd5421f24ac642726d4a86d1fe577ec8d268d)
(k 7 5 12 0x4b4f503490b414183990a24ceb4146c8c2bdeb0b12a33c246857da26825644cc8cea28b4125451676a0a36727a811a50c8c9efd56c44568928fa8aa0c1850ea12b421e20ce689a0a35faf915e7e8ad88856c45064e45694b4e6524c4eb1109e20d82fd0854b4ad8883ac85faa1918ad20c256728511a2343c96342a0e7ac104aa0d0a575159188d10a8310ea19cbf5f6d5)))))
(br 96
(br 110
(k 8 5 12 0xf29f07998bb44f8dad52028b90f4f917113296a82b86915e622661a9f07b94c3dda850da2629f398730e7310f24b92b234e70d12e7d3489f1f41cc834984ba0d730d42cec8789f09976a146a19c76c3c4cce4faf504951539cacb98593b0284fb99a153e1353ea4a974561f292521eaa141879257294f9cc8a9eab976891a847ace4409292f62a1fa409ace61f68942a7c3488aa1492a2a456523d672a144a0daaef)
(br 118
(k 8 5 13 0x44662ef18c7f842d5e5245c22542c511f8ba35fa9f08d3687f8cf46cc52635436915432b12922331778c51cc509e426693b550d1ba145291a234ce1a50b294f8cf2529f24a33dfe4c5210fd98a4c4a4cea16a97349121a7cee574112e26214194a14dad577818d0a8aca4b91428bb548aa525c850ca450a53156abbd222143563e671214291f33afd3efb0a11ee4247df224a4d53b908fd0c721449f2ef4b87c9ec331335f98c42a7c9aa760e297678ee1a277352664cc09e8948cd5421f3353c98c1e50a52c92a6b7f4bcac3d433a14aa256cf4ed2ebf7f91f4944b90e256f541a95721422e4ce8d11f4695421dde2f4a12791f33a944691f15e7d2f4aa20cbd4ed1f52a5c2bcfa0d2a51f6822942ba827d0fa8750c5423443a85fe2a2a2bbc8fa2b2511a4ed7f572ba16530f)
(k 8 5 13 0x4652921e4998af90e621a977a886a0d42a503e5fe3e61a496529787af45e8bd7e8c548a522961a8d1428f8a2c647ca450f222125455230b949158da845095d1232343e528d90f3a66a8d5e8970614fc444f9f2af1110838884f25cd28119e48caa229ce8a185118da345089f4694d235022848d44636bd7e811f40d0452ae64697236bf1115ea36a17a89c95c88a242162331122124fd44a84134e64451298813f1fa288336c440d3319d8918fbf51a05e92521a2c442f622f545446846a0d12fd50c8c57662576721e4418693c9267a13188d2d157ebedaaef)))
(br 115
(br 72
(k 8 5 13 0x6118a430f53a51b4358a631d452d157a86f5687d8fa4b87d50bd4eb291ea9915af9056e1a899c9013e64e24e818a87dc54c58c8b91132711631a026112786a37159692105cd36032d173672329692a3144e184b929cad2ebd22a4549731897308749f48ca5a9722cae1d44b9e52d5cbb43a92d42646203232e672429092843b54331939090ea4acda1a8554ac3a8d72228653691d21e4a48c6a1c88a194c9e2ad5)
(br 138
(k 8 5 13 0x85080a650a15a8dcacc25703e67a994290d2b4f21ea7d2b4bd30a048c9191f3399e8b11c456a0438bfc4c8ad38c34f21d47d2843d4fa5697a81116ff0adb18e938ca4c30f132629ba2642f9429f768851327d1d57a1327d2f42f6033b7f8a10b113eed399e61a17b391ba7d942751ba376ae50a165321102254ea17af512a11b38b74950fb86a36c558a0c948b1908957a9d4409298586f0e99493257a6ab5160dd58a0c7517a7ca051b1622b5f30d21e24d5a15ae90f542d06569f4c329959b4428a1256ad1d2bc87d037946d2ada6d74f23150d02aac53e504eaa1142859081a46a40ac4830790df27459494e493ba52995ab4dad5)
(br 144
(k 8 5 13 0x1d52a17311142428a0c9d2b290ea1b4176527f9450a9991bd4808a1262798683ea1a7588b1494a76444e9a38288734183dc650a22c9f3cd1e9a49c2142f9e61b4798bb44a5194284250a514f8202854bc648d9fe513a9094a44065ab9232ff91af41622e9e49685f3c9422f4c528a14214ea0b2b9419b6460ea5ca4e6d25a50a1662d50b186879215aa184951414ec9536ac408e635c962d54180ed509f4e679112854f86328658942432567308b51dda2f4b18cc6c7692724e4b0d1273c83ec9ca1398472850ad508caf50a4f92608e73256856aae4eadd)
(br 132
(k 7 5 11 0x1ec94c34eaad0ea2c44a8ea81222b90952c65b2991888ae41f68ab1a6bd45c8e62b4f615a7b7cb744f87ab76524a61e0ada6cb456b768a1d4510a2246450b9309193ad349345096c348b0f42842cb4969f222e47451ea42e5b2936af44e4ad968b942856a8f230d6dd17285a284a97a8b1721e458a2ceb3907545ab4dad5)
(k 8 5 13 0x14d4ae02d51aa958b98cb746e8a19893162c3417323a6923509296ebd47fa22494d506b95ca5ea22298a841d572dd869b4142f591886c46622f5f213257354958c6b96e8f51eb230d5809ea17b4186d3486cc41457af915a2f4c2dd248751722e4eb6715a7aa2c0dd422390d3e4832b36d1431494b76022f4c57c9594a439ae61a265eb0f0d21ba6a91962a7c94ab4a23144c62262b5506354265ea41cac86ab4da2648692486ab4a69bb010bd5c8514ca332ba284c9cc7a8dd76c6c5ec3486a472917ab987874b14589da629cc76c6c314c6375330d0ad8890f76ae49193b6eb54f32d)))))
(br 119
(k 8 5 12 0x2e41addb1b0b1265fa22ab976c3c748f52b48abe5020fb85c54f51d273948f93b53b8da0c9e9093d5022574d948695c8b92525cbd491af45e8fd3aab6225045cc5d4d2b4878fd246828caf5f243c5e95a331d29092156ca44ed19569cc7e95a48ae5da970991d622123889d55a4b47e9394a4fb117a8ad12226af98798c8a9eb2928288a7622b0f0f6f5a29153d6527376a845c83aa5e1226b0f0878c36b8a94127d0b290a1a291b4a53b8783ca5321569cc8aae5da4f4508ad2844ba56525cc248d8855cbf5f2dd1da8a8fd1d4428757ec464620c3e9393a8a141bf45ca144a8b13e83590769509e5bad5)
(br 110
(k 8 5 11 0x2f494a56b10733c8229e532425215e8fd1f2794ac047c9213fd424844a65715588794e47a92b8aac4fa0d27cbf52a830797684a657153f6ca07998bf5f2ad050c85da505fe4c4ff959091fa0997ed34e70d3fe2e750ad76839c5d295e8751721ce2e4e5febd15aed0809ad5a15d3329b28b910d8bce490cac76a0c45dfb01a087e8511fa6b98942ad17218cb90e65f8b8632b4b995a0df2850fa1f4aa2542527d12b8ad1d624aa0c35ab4da4e486c24b92841ae460c6474ac041254204950cac8e834281f4957ec0456c244a9170e7233a92b45473418a11ad5b210550fd919d44fb3886d0c5c95a738b92395ce4f2d5)
(k 7 5 11 0x2f52d1025887ca04ff629153f47ebfd2a831f2948ff4a6570f1323f4f94a98a9111594a1e121629faff095a462b298c9111232996ab456856ca522d50fd5c894d9c98ae446e4319568506ce5cbec90a8f19488792961cc3ca16821e49752c3c9f285bd91e1eed)))))))))
(br 103
(br 141
(br 115
(br 114
(k 7 5 12 0x13929b15040a862b3511b29102274613c89d50c441e58e709197689cc549ba2a2352213a7f26e913dc666a1f47b8889944552c510a948a94fafc509328693e574a91524b824d0c568da4cc34f215a9d509de222652115a4c8993c831a754311b6929958c52524e9b4948c5a689aa8531a49fe2ab1)
(br 86
(k 7 5 11 0x3d95d4725a4e97c5462a2c66a29af91f33586857030c64599a89d7c9fd8b3702897d0a1844097c7f1023c96e2a0d2a143d529f0ba3e87f9d90d5c8b91f288a32122bd9ace4498b9489849a94351c865ca15b243491549dc8690d9d8911fc8893a3e58a1ab35748959e48d1d3358697c3c95221492a64a5199de8e2570d21a152d5b6c4442be66e14b3b0f9b5cd4428d6152433b9353e49d50d1e2ac7)
(br 72
(k 6 5 8 0xdd08d5c97af9063579212a58aed18a3b552e9026ae5f23657a2bcb9768a962a6431d2b4ea42549212a4b9768bd17aa4947639474a656af14262aa62ad5)
(br 79
(k 7 5 10 0x102c52547687d2430d1da86a56b96a9e4908d5968288ed9094c4449263509253e57a8509688894c6350a158a16d1996d3c97c2850a216228acddaa5cb1c5897e31cbf8a87f18e85141444a2993a58a2630d1c44b6223c97443572770429d4869e4be454969318685d2862a7f9bb1c3a8529c450d64ff216a8216423fa85daa9)
(br 135
(k 7 5 12 0xc50a55153ab10a52564aabdb2286ed51c96d1492d64accaca29421c54a774eaf48692d76aa41e58e1625ec94a56c8869dac554a646e89ac35524843a4f931a044addaa9628529dc86cad723144bddd2921b3508151dd27c93928edd2398c528f93a4468b996c353d4e9dd7a85)
(br 58
(k 8 5 12 0x2f4a942abc6c8d536474a1a21a516aaa5624f46cc9449c3572770c21f285a086aa862a10b0d5c8485ab111351a4a52f86aa84ef0d1d22a8d550c5552c70bd6a8d55486a97a9d2a4ae1739ba6b0d0fa6295d435ab1157899172851aa2957a5ca745c8b16aaa4ee1c25f1aa7721ab90a9125b6b54beaf054b56223746a963888d52752608536a95721f4a554c36821aa592a62b3763ce44993a17792d2c8c8c707f90aa58a2bc9d06aa4d5e4ea142658a2e5aaa986cde821daa90e9514d9a58d93e66e859a8bd35486c84aea2ac721a2f5d22fd0ad92922fd0a5b541868b174a747685cbb632354e98a9515a4354b6b16ba5b6a34186aa68f2b)
(k 6 5 9 0x4942f55e31553351622762a1264a62a9d5787f1527b56d8b4718e3b43db15529917a5ca6a274bd31e2a0c6af132a962a1426b37243472824868ee9579473b53a17c49abc4c926c715da3c8552d5)))))))
(br 80
(br 114
(k 7 5 9 0x2055b1915231e733b0dd8a85fd1c58d6642ff2324f952287594ec90cdd82ed0b64e856a8a4e9ec56a8a304b69f8c854cec63876a94768fa7b60b541dcf61fc2cab43b9ed3ab19b83bac40693fa7d8aa931e5b11)
(br 106
(k 8 5 14 0x96b144fa143fdba242dd0ff90ab4f2c71da1fd2131c92a2a90cac375fe2f4bf7c8fb4f623393a8814ec959ec778de3a420b1cea454fa3324d5a9d1da4441dc790f24850b119bbb53ec1135968935694b18e2b4fe31c779fc8afb09997990d65db374f92127a4566ec73aaa4949f62fcc117a5f983250b6a6e2bc9da59ec9e42d15f25041ec5d9acec74d24a4a5606fa39fe165267f1baaf4e85fb866f4f052682a3afdf252653631417c8e11262f682efb893b3bc60a4c96a7cbd9a8e9a4d7e2a1ec0631d66ea990b15da91)
(k 8 5 12 0xf909cca452a7d351593fc7592a75d2bd07c9ed3ac5058a768a8888515950e6a9bab5b30d0b12149112250d3a1bc936c93b1e4910f2489432ab666aad7cb745684d55b194e8a51629d1474ebe5d2162ad13a4ed63296e8a91629d70c5408a7b1d5d22b43e50a630f942a7c48522958634f82b90a9f5696d4acff1224ac56a466e573daa58a3bc62a2a912869f1318aa749a9154e8d9568851632b90af928315489734d5110489dcc6574fcdc1e49a9dd3e1de761f43ed142ea744b82b9dc87252564f886853d885244a3a42c52524ac3650b432a6832510a2153e6c97b3531c3d82ed)))
(br 110
(k 8 5 12 0x17e15afb58cd4878d55f972286c73555a29e771f563290d54e877a1480d05523546aab4a510aa0925123457ca757239454856a5cd2202a93ea1a77588910999890f869dc48aa4102d50d2f998ab58f3b26a9483f91b292764ee62f9569354a57e24aed1252355b295c89a8fafd1358cca48795a10d50e6a752b4fef958b648695a1f6ad48876c84630ad94bed0d42af4a390194863a14ff1da91262769d682077989d49584c9d66a7d203295889aa44097a3bf449972853ac3418ed94c895a4d0a10a935690f48cc5f24e52927657dfe2f18e27662ad18e3f4ed868fd1faff5049ccee62750fa56e6218f35a1a45aaaf)
(br 70
(k 7 5 10 0x3e4879359494a26afd4355ae914a2e4a53bbb43a57a3a486ae4ea24aed488fd0609dd72ed05ec9562e987a743bd7213b348913b8ff42ba55ac706d42929159349d30f60894894ceeef0f26a31e5319568ad0f6a492921a7b969dc74a7562e50ed4ec95609294290f3fce958887b94909ca8552894c64729bc7f87dbbd825726a50d2d94b1cb121a14c638ef432570d9abe55ad9)
(br 95
(k 6 5 9 0x1fa5489d9cc4498be421488a7dfae11f212a9aa64f93bdfa10d3fac57ad92761d5b2444f210ae110a464f617c249edfb114f90f11988b043e8814ea5ad5529310d2c51b227e22792226acb562e5)
(br 75
(k 8 5 12 0x3b4c518a43c87a451176abc77888b04d37721e205d23a5524a42061eed09dc3ddaa90ee88a95823b443dda3bd0aa55cd043b5825c90d26e3bbb55e18b112e43155a15ac51228174abe32f912d2b4ee15afb778ad0953161eaf15b1121e56cb5d24ec21a775681b61a773dcb5cab1147a0810d31abd0a252a560c3c7ca32adbd8c1958ad778ad28e24aed1fb49a0c3c60a42494a2c3c754ec64908526530f4ecb5d2bd)
(k 8 5 11 0xaf15a58b64568989dd62e521a2150d5786395e27442ab61b356cbe4163357e84eac5ca162e53165ae10ee1ecd956890a143e88142cd55e12d34aa43e502af629455cbb4a089aab40ed489de82af07b3644b61ee9a0a757a4543bd3a3855221aa94a5b3355892d1df112f424cea1fd62a96a84eac43f4ad9a8b118e5897daa2a4b118f0d1624e8e90fead63b54eb1113e56a2a6a8af6294112a56a7cd55cbb4f2fb)))))))
(br 61
(br 106
(k 8 5 12 0x45450879738749d57a374728e93aa84569ba7358a740e510b213c83eb942e9ea4348876a14febf50b041e642131428909e4ba9f121aca62916089d0992c8693eb05ca1cab19682ccac4ae2a791159084861b3942a849083b3d4e93782065ae956a749a9ea3d65a4044d65af59c8a14289f2561bdd2598aa442730115b2d4088495b174ac9137af5ce06d568a1c0515489bc8086f398a1a0c419be723f43bc5420d154e8774ae6f397f851d066d94ac5baaf1fa2b4d2498c53792d0851d4a1a466f2104a66690d653e1fdca266ed7db05421ddba1313fce498836ab65b1113b51e5627cfe48c54285da51d313a80bb5942a853e142ed48c85cea9)
(br 96
(k 8 5 14 0xc508d94af415b215e8ad94bec2770d455f21425861aad08192af6530f15a1d27dab502444fb1424b9f6bd948bd284142ad7c9dc88a2afb4ebbc5e8f55081dd1142c34155f23e446cd4fd7fc3c12f295ec655ad90509f4498d97f92150a348c9194b90f56a066a2fc4cc6474849a86d98ca365242c1a4f21f542bf083948a14c8368faad40c6622e513e3fcf9569ca1f2ad3967628f217a8a29ca5715a9d88872cec27e828513e2233772a857e22a1298ba055e910f220d029f252236620452754246ca450db29dc845093b468813cd150a0e7216293b8aab5f628a8acaca0a76153414e88a9524e8a97fcedd3212a25244bdb68a0573ea76a18aca452e6a9488328851d5e972fe82468a92864d66626b332bc345de66ff0c21866a504ee9d50c961eed)
(br 94
(k 8 5 12 0x4a50f0615688148bb48c921888817e92d23296ab4435da1028594c3dd29712228836ac69706137c34815684088128a1410335969130974b9c35a1a3ec3b490ca4997d9cd5add0b111988ce491077a5e22ad3989122255074c961eb11214b859184494b230a5c46a14a6069909bc6e8e94692eef39ab652256e725cdd097444eab10ed3ed2e25d1a4847f24a9796ab61ad923250831b65392349109776c3dfa2349c8ed4ba8439a5a1bca18692b9d9250c29724228b47928973aa85da4adf249499cb44648592d64a592d4b9f34594c3dd29d)
(br 88
(br 108
(k 7 5 10 0x1b473069394db0d0ea43d2d7a9314a44bcb5cae91354e9ca21a25506dd0959ac3df213b4667e2549d21cef317fbf443c50b744366a94cb4879297dcecfe1f23ed2d86ce47fbf494a5b2509d948869c5217f9dd2ead25a131107398c9d4398fb263394b81b6763ee8e9741a55fa25a86bec20e8a92c655a10295102949b42432d4aafdcb11)
(k 8 5 12 0x22e7311786a846284852d8bd64d2fd26e4fc86c5e5b111ba376b63f5021ba56984169b61a771ba13e43c98b961a1cadd7fcedfa1373f92d4bb96220da4abf4395fa6e86d86a5ceea91ca2a91738429b944a4ef8a9154ddcb391ba72c954215470cb42050684bd5fa1064b8eef50299d4fea1748f52b43f632ef0973fb96229d0aa4a4834e8464da83106ff62836ba47484461a749b65a970da25a6d749214e46d27440cb622a1728379b4728e5868e5398ba04d66e7539975f21ca41c5c2a95d1f4da777fbf5baaf))
(br 95
(k 7 5 11 0x1d49b886dee4311036b761a21eed0ed86b64ae434315da86870cc5fe851317fb65fa3b49db94999fb311da9683f964d2c504b6774372ca46c8988e68b93b2849f8f4ddcaff0fe6c89f22e4fccdda1477e89f9a4ff3772c3622a9)
(k 8 5 14 0xa124ae70e1968ed73a5c446327488cbec40a1442622245379ca85c23e4488ba7f73a743f9438084c66f3910d929b5f2102988819684fc364285090d8e723e55a9d888509071914b8b92d0814ec65062052e0e71b68b39106368b3190899b9d4a28409b6966950c45ca4b5211318cbe45683792e4649da7506818884ea0df34514b41bfdd21ca43642e71374861aa10204d27f738509fd118c8971e49bbedfa1e43cbec4ddff1990ab4748fd9b890c65fe9176abc435ce3fc0ff07586cdcfe6950b94728729ce6e4c434cb44fc861ae78889f26e49542ff13750a4a2b427dce5512f3388c35daa9))))))
(br 41
(br 161
(br 86
(br 155
(k 7 5 12 0x791266f1b2bd0970ed4a573656ca346e834a85824d4bd6cbe43c93a276dd54b543c92e3657a25d1a274e126a5eb65f22f5ab671ca1be1613add1357c8fed9246fb49cfc3b5fa39d7a4555228511395829f050a1dba246d50695087f6ea7d5e4e5454b43c9527cdb5cec7)
(k 8 5 16 0x10f08d90a7c7d9ba54c5c19841b753e20daaaf22e10ee963b9c18edd438694b84c9aac70adc8d069f5789f0c2548873cb1c6caf5cf7f1faa2a664d463c444ebb4e12229a9dad9908d52771538427642454feed0bd8688d76b6652395251424edd31522a38446b94e62c53a5c827a85ab210e59ca422c53a274e557bf4c718e2349ed9918ff3e457cd44fc8e1e1d276bec9712e4850b41a84bd115918e91b271348a14fabc5484fa0d5e3f93a938c8d54a50f16225297a68c785b94548859bc4f4eb845893a2f47f85b665a39494a72a90bd429529f0ae4b49ca5a7cdb4fe15c2a69a7f74b1dcf67))
(br 114
(k 7 5 12 0x7f0ff46b043493b48d3ad51323a4a1142993488cb049d91163a548889bc461aa14f9ce0d21f64639c1d6233715b41c8d8ea16aabc4f98239c4dd4227d7e73c4439e22ed8690b4e8c113315949aaa904b95f232c87322e7f3646eaa53212a54b9c49d21455234ea85aa2a42bd42444206f7294bcb5d2b1)
(br 106
(k 8 5 12 0x17a24f1717a17b179dce5629d22e2153ec10ea2153e74820e2e7322e1bce6969e48b95b6389f96850a7d3b9089f749015ea15ce2428ab1c73a4648eb68bce48b9179ca0c156462650a9f0d24a9321153e9a43a8d29511791a2a993689927224e42bd428752648bac4f3016eabc998de45c74b1d4231dce3f4e91c2a10c726f113a45cd061ae79c88521a9683acdc98c44fe90b9c154d6434ed090b9e1ac73aa853ea9)
(k 8 5 14 0x9f86c84106b93164296b1c5c98ae1364868e75489f5fbb46caf48b85eb9c4fb750a10f20d0add08aa15baaf6390d18e246c787b75524fc2bdbac76c827e42f513eed18ac70a0a5a90c358a27ddaa91da5eb6622991fe3c89f4c82aae53a274b954811a8541a74b118e31cbf42aa5c224c11a8510af941a74b112613eb19daa43a896c0682247414f81527d39a7d173fd62af6e8af09fac6722bcb18cbfc3f91abd1522bc9e0756ed0487aa58e9917e20cbd5ca15b2fd0931153aa844d58ae76384aa7c7ea64968c741b155e2747e9b24553a1fceb6722a09d9dc5d5e27efd6c8a10fe46a1ad93ace47e9529f58839e1a7fc3c3fd5ed911a508a09bc3aa861e9d5eba4578733f4a12467cc3d7a09e7da350f12a57bf42bd32f52f5b22bc7cc5c4690a21442a855e9f2de578afb38834fc3ddac1))))
(br 181
(br 106
(k 8 5 13 0xa26d0da96b74a1123508a10be991235093e723ece679147495217297a2563ed7a45474a673922e7f509d421c7f50b9562144934b44ee2279126dd2924dd0e24f173f9396287928a3ea0415e2a7563a855a9d09f2fc4f877cee52fb5c83c8fee550b0422e31475289b42665ae53f895cec56c24e53e8e92652d428b11394ecfa1f58b012b484a8a31e72af84ac858a753c8b122f4728e6b05535a7dba22a2a9d4728c193875394c19c89f26ec70de5b8a9f42c87d4f8739119b91145646c73aa1542af12d3f8ea18afd31c3692d34ab4f221b2b12d4fa2e7f0e18a90da0a5a21c849d4f2c710a4ed0e1c2c718a748b986ce45c9c32b3a886d1d3f217387f22486a149dab5ba18f3739c0d33763ab4e51ca3858e9305535a7c3f9334940d32173c34349c315639d542a9)
(br 86
(br 70
(k 7 5 12 0x21c731ce9b9fe5721a7eae47c92b8687caf4ff7e834a15d23a473c347f93986b15ca9710a388f22043a4e7292e4b626b496c8e97e8a12564396c6ca5e3221a5c8ae850ae978790d13b90bb5297d9451f29abf47dbb450b966ec1)
(br 80
(k 8 5 12 0x4cc9489799d1490d1c3a9023b4c73fc94a389743e6739087bb55239db210e4fc3d8243cc5127438feb14e81d281949337cc3c74ab7232221e4750f2819ab9d8e5f28e48499c2ea22c496ba4849153e90a5720652215397f8e130449cfe4b94795ac53a4cc3e9023a6535124347638c718f11266456728895c88840c45ca1f4fb76a7c6ca5ab139e8b671f231e1a515b24a458c54f949dba48d59729c2384a2bb431e8e60b962337)
(k 8 5 12 0x7093785aa4588c570947455de9d12a51dded912d10d95cdcfe10ea92bc1f66a96b1ca21d41332d2141bc753fae656d926a39474cd6563e5119bb1cb6e70a99a8752c427e5258c5672dd0d93e8dd4b48a9f4d21b27128e868ef5e8efbb9a4e7438951f6869c42572d6c92b7395c3ecd2434e28758a5c1f6b93a5da28e3abee22081878fb1f6b94392eed1f711bb9373761618e1d285408df0f375f21a4396229d0ef88b65623642a476c5204b91327c90d88888cb4439033574b1dce79)))
(br 96
(k 7 5 12 0x3147c97b191725e9022f42a4fa5ed04d2205f30f3947e9da4a4ed868ed1da9954afc43cf53b5320e534c3474b1d523b572791320bda0c3c76b64b22f44288917a7f2161aed4f90d2150b72a84749da3b57280894ba421ae95ea153e4d5ca8d)
(br 116
(k 7 5 11 0x22a7550896a22c573b1c0faa14f8e54c8a3b1d8aaf0976c98a454f51ea8d4e8a907aa1ad94691712743cac8a9fd429d3a87d4a4a94f84d5296ca3421c40a5d3aa103f9b5425256f4bcb5cab1042d1d3e4adfe09698d0a9794897256751fe12b2987abdb221c3b6325365a9713312591ce51a10b7aa3339509d4112593787f0fe7550c3d3abd)
(k 8 5 12 0x10ab91caa11153954237572c721a1b4bf1cac750b643b61a31c5f9a5baa90da1e5da3158e3b5016c8ed07f31dcec55486cac4a90c757a85ca18e0ab0d31d42c5123728a11fe31dce7562abc4f9371db0da089d27c7393ee550afc7da023661ab91b24baf50b1106ebe53a2fc4ebb55224a495c2455f30f5c87fa34a8ace7d1b30d21a15e9f3866e15e9f3be2afb588af22a4367211ad987a757a31c0eb233b5f61f248d47639f48bbedbaaf0ef28e43cfadd638dd3961aa94c84b9ca3ecf96eabc638639a61e24741385ba27c9ba1b415faa44edc23e58e22ae180ae50afd)))))
(br 106
(k 8 5 12 0x1156ecb49b94726e6ece4f2a10f2959471b62ae71fa07341bb47dbd5722b2adb9542c107d2d92b2f62a0af2342c51e2efb399090b72d24c1d622791f649b755a3947d17e791ca8517e7c9479492992c54958bf908dd638574dcfe16283314b62c490b9458b76673950a741e66a428790752d92351cc5368c53cc54485ea1f66e4dc86859587c9f435a1413f2335d6c3e90a1ccae9fe85ad89d21657316e8485067393510b7b9b86e8dd3ece43aa166663042a7c8890b7b0799ca2b2ba2915256446f68590c8d42af133888939c83ac455a12d56e2276d0439d1c3ecbe4552b18b213a9e5ce1fc8921498ab5ba0ed449ac769ca568e5499e411163ab4e5439a4485da22ae1639d542a9)
(br 126
(k 8 5 12 0x25cc512e59ec33329a236ce53666ff0a09627d3153a2cf4d1b2bd5c8a6d9ca6a83319bc8c7c93fc18d93741627d6eccdfe09792846a5cd662c64568d99fcb57a1bb470af3e8ff4cac44466263aa68223416d7215eedb2962ff09758875132d946af457887abdfe2c50f131429d53b4191d6c2c5ca17a756c84c67ed95f8a9162e515a6ccc5bb0b085374e1808c70f23750a62d955a366162e4c1172bf3842169963b753e13ab94682be6add15eed8a87aa743b66e27e46af09f42c9d9b8a3b758ea9a089f27411934ab52eed0ada29453b4a2c8e322565a25b6113a1cd2f379ab657afb)
(br 96
(k 7 5 9 0x349253ecf946af43ebd47c891c948d5e850a65ead92225f91150911132a1859292851ae517e1e45fd05f62cf41145a0c8c153418789ad06475b9292315fa28f9a6cdc0a14fd16475b15a50442afca14fbee22ed)
(k 8 5 14 0x22a75050a164631c91a8656af0753b6620db2931d42d91baa903cbb431d42e5578e71cab16c8c5395520ff9cb944e93e7298e31d8aa91ca31c639fe7562abc385f6b91b24baf50b111b28a873ac5ca12672c5cff109b1c8e6218f353fc9306d4b97b2350870a744d5cec762863b9c6e8dd63be44c5016e8dd8cbfc9a8b95eace17ab910e9d2d8ff18abd39c8eb64a40fe3c89e9963c0470b14163236e8a3b1dcf157d863b9ce118e484c750b942c5cad98583f96c58a5c8d18e48cb64688d4b9ac7f8b248e17310dd4ea468589d24ca3c8c7fa475b1b239d8f0bb3a84578b1969c239491d15da1327cb1dcec59281ca814eb14274d9768f2fb0a39fc79728c73087954b9c494bd3150e24ad925a91b9562971c25144ec85da56d4713a42d8f5d72a8622ad))))))
(br 21
(br 86
(br 115
(k 7 5 12 0x4e488a1b2d4e82ba75b221b2d222d91aaa95c9dc49e8b172325487f10311a290d9c94d0a31196b1c5bc92be53a2a49d6283a9ca20cda1d53b390a188aa58f6d0773f90d4e917628a9152d513994c343591a10a7741cb58ee904b9ddb2bd)
(br 108
(k 8 5 12 0x2140b3295ea5c2965221e46a1052a4a9788a521db1926294b75fe4a48c8e994a0d8e10d9493791a5d7a6924216f1ddd2c79a82a9dc3b82c9dd2eb95e880a32bd232435196385ec6713357f87287dcc61a1ce4248712c17689ba144bd9c749374b61ac705e9a49a1cb234b8919650a165427794a349f89ac64368699686117230c65063cc441b4d246506468e950ca47f8a55c921348734ec8ceeb10ed9a863cee1e4fc4a4d6bd10f0e7379db1dbaf9)
(k 8 5 13 0x949d20ee7f8a8a172911085419373cbb5faaf0ff7692d3b476b7572a91198a9d23a4774e84b50ae117a57ba52e10b3b0feaf1153b50abd6e89fbfcbd5095c3f52143c90d2443dfe3f490a533709a9e4ef0f9db948ca1a2472194ba5828d0e6419179d8e90daff25b0d3b89fa845088cbfdc22850d749dd3ab10e9173158c93b27ea16e88a9a53343c8cba582f91ba2843f9427714274b153a1e49d926dd0d248542c554b548c9aa07f889a43589b9fcd2d5508919dc13cd2854691921c8cbe44b4eed510a4e88cc55f24a4408d32d0754ec8daaa102432372ca4ee21c408b27742a35d215c4cabc7e9292846904093cd251672d58a89d26e857ccedbac7)))
(br 106
(k 8 5 12 0x738af2fc9e748bf216b72115e3ed823758f151151ce735886ec54215ce565bb2157879115246e963a8413d3ba858ee7549d48b8e71643b8e73f975626385c9e43f4f28124c13d174e9bd5e6087386e9ce413fac47e9d25088bc35cea913d434155fadd8babc4c442b85422747a8a986d044cb755ec73ace42f50a27235c5dba10a0ea854cb758e60c041521fd0d3cac5ce22f3b12146a743c9ceb15f84c4b29d1239fafc2949d91a699b87903b768779ec8646c10779b84ea044466e276467557b1d42e5)
(br 96
(k 7 5 10 0x13b14ad93b45788145d4a690bd7e85ec8dd24353759c3a542295067776c3c3648350be4434e924a42bb4ee2e42949e2061f3b27221b3990a1ee90b9879fa4d427a161ad9418a580876a5243c94c67124049498f212526ccdc6c9d30f9da95ca8d)
(br 116
(k 7 5 11 0x18ee71fa6c91545d3ab110d10d3bb649988c9de2a9d588469cf210973bb657a21ae7639d4315ce1dc7f13a465faaf08d9d9ce579b271588e7314869ce524a139d3a3fd0d6cac4369658c886c5dce234e76caf4eb391ea8691924b0d5e90d3155217a769dd5e254869c2a963c3c18a4ec644ea855e4948b89d284ef231429189794cb562e5)
(k 8 5 13 0x1cf2117ad91c218ef52b70d73ce4a09b243486873bd5727510da097ea59ca0c2f5b24b51727296b1dcf010bf968813fd4273b94878e10eadd1ba73c3c6eabd8e15edd54858a8458a0c1dd3586c3db22a445e1a4a62a1baaf7fac5ca434ed062a15cec71da3b41e6430d73862b9e02a91da5eb64508a973836c34a158b96229917e20d5e12546c3d723d41d4837f94791abce11ba43e4a0dd57ce646e501e91a599ca32d958846b657a1dc468836eb1c3c8c707f639d5baaf072c461a6386e90eff588c73649db7682a94c841bb4dd10613791c05bb411ba17e791c2dd348dd2fe82a91c25e870c3dfe24670c06ca7cae50afd)))))
(br 106
(k 8 5 13 0x11506372893276e55297a1d4389caa52f47287741ac4fe9d31c8b8ee3d5221427f22a509e452a153e17f3b26e3b6220f23f9a57ea172b0427ce50e5379069d0de93a5a0baf540672911e8832026b429170772e8ed3a44313d1535a7c4ea8227c35b1dea2161a1bc6b4b5d3391238a8753792d07d4cc8cd61f4d2e5508c713c2791557cd6244851e6e29f085908939fd622c431e2a99ae821642bd35c044a47aa634b3f84724c3aa625d41917379630f2b3a2f4b35ce5baaf0fe31522133499e4ea1bc48b1c638a0ce61a244ed909d5ce2147f07f8a9e41752663a4418e36a4c8aabd23256e8c10f2358c71ac772ea7c86848c85da48c6b10dad98c496e25d639d542a9)
(br 96
(k 7 5 11 0x94abc4350648e1e0db232b30f9da94868f90ef2387af413d1a8788d7e857a65ea5e9412468090b41bd54ad90fe2e4ee0f545572fb17aa1488216823c91afb08149afc8a8d60fefb86a853e2df3b15f67083408a5a0d4a7c92513c6ca151a7713386a6a0ee81a3852ae6469f87bb427852c647911952afc4461aa14f8af06b4c94aa18581866a0da1866e5be1e439da951ae5)
(br 116
(k 7 5 9 0x3fc3a93e22a75508c573b1c2853e3d49d40819b953217441a058aaf08c9c5064355243c87b94c55783ba3491b952e0de831067f129a091a2be66714eac4388fb4e873a944ba76724f87727c8c8972361ad927e1fc973b84f31a761ebd)
(k 8 5 13 0x39c7689f73b14102a1728430908e5639d5426b09e8362abc7687f27d5248449ccc50bfdca6cafc6c8e77aae42fd016caf41b47293ee713e216622442462e4fae4d6dd578f9058b9cef291625ec35b215edd0436e95d521ce15d0a36b741fdbaaf06d3faa58e2143cbb462b1c6398a709daa91da5eb641b436a85622ca7763b9622990e53b5523648aa744e9223fdea8d5c8f507f21abce11333c90f86b941f646d9588910fe13d1ad95e83bb643c87f9fcb96eabc6e926374e586aa4125a0a2a7f6e836b757209f3fb7552c74c84b883769baaf1da1dc6298e1e24ce16e97ea910196a1e7f846906c73488321abd6c80f46941b8441a76f96eae50afd))))))))
(br 99
(br 106
(br 115
(br 84
(k 8 5 11 0x2599c4d6b626b1556c7c2866226b15569fc9886dab9151a506297312432b262a58ff3933bfc4887f419122bd1b2868da0dba0d22eb7421dba7f50a4c24d23788af282ff0ee17c9136b761a10a104fe510fe48d3b46dfe838aa64438473f8512f90d08717cceff95a946e8a5b8898a84264a6736286714cdd0f21e46a22a630f25f4ee7b5b448224dd299c41c3151c245527375099c426ce296765d3fa7c4e44190f418690d4269a4843bc243164227e233d91856c249592356bc49095d88cf42851124d3e50488a855e4e49cd0c677fc36621fc9eabc4c5c2273319ebfc3fd0e3984fcac3fa93475a843bfd426728213e1feef4b49870a7cafa389f2be4653276384afa39fe256a4ad4a149c6e2a75)
(br 86
(k 8 5 11 0x8108135a7c295fe771ba529fc6e8c54c880a2e7f4094c94a7613edd1aca613aff14a7f858dd2966a4344f94b17202996288113d3fd4a204a53fb9417e2e444a26ea7457392121de860819c8f2a6c9428cb58a22c7719c7f9233fcce3fc9db16ae5f17f8f93b7f9b6621fd09202990fea18cd4af1132a687f1ff311cb3913aa6c6e7613e75918dd1495aa7c4fc8e5207f3fd0e8dcec4cc8c7887d918991a5061fe6d0da831d25a6927d28d358a272ff098a6448ce5fe53858a514a274a33b07d1fce32916a4191f4dc7f8ff4b29a1e6b15)
(br 87
(k 7 5 12 0x1ac284a21c5ba51d292842d49117b74d628491628a12728513991b1442939425bb433a94c4289128e0d66ae98ac6c14ba194c2156b3112272a1715368244f32524b2922a9e890ca53942686756ea4c276221e28094588946864b47897c6d0a21b622859882466b1b8aa0424275869e285878cc4dd0dd42a17159e86d2843e83ec8ca129c55ca99)
(k 8 5 11 0x6293224448911429d51a2151116386b94f144cc44843cce43a90a4eb9623231c24c8a3ca490a64fa2147522451e7a99338e528e918ff48d3267ab89d13b3b24e3715121868991093990d1997e0203fb84db397283693d224e63fb96864349f06d10a8970b96362244cbc42650b3f9b442895709cccea51ba27e922343abfc49afc4a6027f36895ca4e922480a5a4ad014b4926d428bf0d27f1315fcaca0c040fe5be6a9fa389aa1e03498a89340434b944687f4f8a2cad0e3fcc6256ff1fd26670fe4a5261134b0ff374394c448675f8ff0b094a4c7f9dc499fdca5753d80d0de2b5))))
(br 145
(br 51
(k 7 5 11 0x11f1521e280c7d4e990dd15a8d0ea2a4c139a85de0ea70a857e2a4729e24e4ad46c7c709322b456b963e3857ea17f95c92a3e384a79c9211822791f78ad5ca3845fa9ca94c860bfc6eafc3c512e523f015298c42846a15d228ae5142c10f13c93750aa5121d211ae9889151524555ae916ae550db4548a94cbf4ea9f15d5a8ae1e31f2853e7785a852d6ae598bfc608a93a88882cad51b6d94a7eae93)
(k 8 5 14 0x404ad1ca988e5508691fe775a8dd5792b51d529304f728910b6830429436f278b53ab942d6af017f854bfc244e550afc3aa0272850b94dd4cabcae1baaf07372afcb798214292d9c837297b55e02ff09f474984c4c6398eb391f701152a3ba4528a1226b61c424cf2631427360b953e374a92b4529bb0114a5f8ad469394fd42e527e2bd02808753042bd0241b945a903017f8bfa3a4c5743048b854e1175095d5a22c549421392867a729d55e6317e15f2b5095d320a140c7d3717f7715e574985d0ea40ab4bf1d23e8e515ae93aad47db74398893e890b149bb742a55ae9112e53aa853e0dd57a64375013955e630bf101bbbfe96a3a4c7da8e2fc3abedba0af3aa8438b048972a7e8653))
(br 73
(br 110
(k 8 5 12 0x92afc34aa41ac359346954bd43fa4a2971550844ad45a974a1a1b2513e77a86ae10aaf142a97aca42156a5ad1b57be43be8e0ba4f708af3a947262a3afc21a7e861152bafc5f94757ce6373b1155a87799e560d61fe9ab50fe215c2285525f94d230b0bf4ee4a122f99888a8af7cc6c70a83250bf9986755e9731a38a5a8531262531eb1b9592b1f3358084cafc09d9d4b69921abc869158d92b27636cc51ba5aa672ff)
(k 8 5 14 0x1152ea164fc05d9da7b47bac566ea91310da45602e17f93311570c6e8e14ae51c2295cb0b9690b1421fa674fd1e6e0773695e691824fca49da1620eee4f1f23fd29a387739676e9262244a3d04fa469471a87d1fd4a12b4c49eff27e809fcdae1a5ad429888ce6764450b968852447ea8425b1142a940fa3fad49113279278e6f92023e52b40498a027f5a9b42b8a5d1cfe4d547a19393fc50d1e3628e48ad43f922a129c55c223f1b2eeff51c16a8927e86535158dcb5cabf0e58a8873966226296b96867c87a8f5a593352ca62772529a1a6769ccc6af6d2764c4a6c95ca47e03437f8a5b943694227b591fe9bd347f9d6562d42d69b690b54487d7ccf522242b57294c7f9de358ff4b48d509654e45496b4d9899e16f1))
(br 79
(br 157
(k 6 5 7 0x2d5baff3ec4b557459414b4e6bf072c54873715914b4bb397115ae59b937182e55a88a8eb710ea0fb3741b957f1b)
(k 8 5 14 0x751157eb840ea857c87f0bea1708579ac15e91358ea530ea60a0e9615f2922216542e19bad4529ea1fb114287aa149ead51508988bf5422242f9113acddcabf1d2509ea4c622fb22a2a5ea2bc57a15f220cb59157085faba84b5abc428711f68554bd652dd1c210a7502f9d542e1418e90e2144ea0fb013fb86963d49c87d8aa84851f23e56a225fa2851f8a8750c11fa99a84c68972d2d7e4c457a0c7aafc16d422fdea6705b2f87c8993e4eb7f579ea536e8a5a1c42d344ad4b2d85d1427d5fdb4988dd15e7da084ad5e7da687d2629ed642bcfb4d6294de2ff1822bdba15b42a73415f93fa58a9305f63748527e2344b62bc453d2c374549d4e6fb33841a244b552fb1223050a3e4e550afc568ad7f852d5a3ebe43ea26d6f11ea2d65d14b78ab54210996ab4b61f47e9d416ed73d57b74a717))
(br 67
(k 8 5 14 0x7d07aa3e5b1153ea84cef1139528525cb0b8a8a4c2e6e3a44f0ef85c55f61b4508772853a4f0849425385834cc4a17fc55ba1fc3f94b4305b3fbe4198a505350d0252c7cb60e9409fd43170be1fd422043fa84a70b1f20f31f298a141bfde2ad1173a8a63bd06174ff2b44adfe83789373ec3bab4929f63ed5a7926a50e767fa0dba3ec8327674ab415add4546927e537d974748fe4dcef989831115a2b44ea0dbaff50aa41a5fe47c47d12ff80878b947f0fb1fe9e8fc5c2d86e8f172ced06ffab8f11e24c4c6fb0be831373f82b62a5b77c2c21485bc4b622a44a8506ff3387f0e54c4b615b157dbbc4fcb652e22404e51ca5b8fbfca6b5)
(k 8 5 13 0xf19894e7527220696535e2e51129884e8f950afd02531315a931262fb2799c578af03ca84a630444a94cebf9c9293ec52ad4af7283396c2dbc409fa84fead2db743bcce4ecdd0ea3c5154ca84ab93394a224b62aef56beca389129878ce41c33f968a578a84cebf2bc2c29e722845094c50a3428512a5728f51448d258f91d238663111d2294277114c51a89278e18098d6a10a8d10aa5085244aea12562568d70ad6822944892b454eaaf22aad0834caa46089d2a5062bd7e1d4770855fa9452a3683391524c55a7a92c5491b5791a3d54a272af8098dba4ac296025b0e5a1853264409f54229a673954abf0a15693b54a0c5a97e47cad264a64b0a59088d50e4a234595595fa97439893d80835c9452ccf312630b2023d442cc57e264a7439c98de2ff))))))
(br 115
(br 86
(br 82
(k 7 5 9 0x10eff137132e59c9191cb4d3e62b1b0518f82fa84459442d974ae22a43c8a98b4d789450e6d0c525b1f8a9e20eb153c44d62b1f509fc30830d650a88888a32517f843848ef65742bfc7fa187510f9da649d899aca8427d1643515222d9429463633)
(br 76
(k 7 5 9 0x88c94fe628cc868f9628f9929113143fcfedd728369196eb94c51ece44b6224b646222c5869196eaa42864a4ee621434c64a75a6848c95f2f10696e8e978871142ff3f841d1d230a19c850c8e7a530fa48c6df21f43e98b2307f2a6329190d315fe831469b15)
(k 8 5 13 0x42474a87233748dc54868f1918f110b7f8ff2976991d5c524f1288a1184866746e2a0698aa15ba3c478b947290aa1c8cdd10642e4a2972342eae8dc550329129102c5a58ff85854b141464a3a83a94d8b573a647110629a4a61027f9c939435d24349ca964e54b33c95e24d492d1c4296b4b050cf6469a8b50fa4d50a51a6dac4dd4234869288b52199c3f9373e8536324b42c6e2af918a72862c8c7a0a8cee375910b12cea671d21d2672fc8c424aedd309250e57fd5d4324b311fe2461a1fe48ce64af97890f11b9dbfc3fc9f428672fc8c84b7412325788a1ce51b244e942be5068d)))
(br 116
(k 8 5 12 0x1f440a5496a22215f2c51064ea4c991ea25ac54f89324246e5a8abd5c210f91a2ac54caa496915a78f948e864c49ac565612d88c8c536920519a9f5c3151228a857a161a2ba61434a3c54faf94f8f921a91145296456367fb388dca4e14894909d208eeff0857ca2a7f3ad1c2464a8687f9b5c32b499230f94f895434e22ba31cd49514b7c9ea869a42252a93339844a9eaf128e2bb5b0a3354b6624344d58b5d7c8f949a151ab5)
(br 76
(k 8 5 13 0x429d48a91a670cea50a6a3253282246334310b3d6e8a1a1a5b1452dd35caaf0ea10f789d686144871e2933387521e474c487a8f0d2a27c87586a45ba1fe3fc8e3c63e1e34d86a2451e1add72ae47c820d0a54552495229324a24426ae50af96e892d047c9512a291929742e57e93152c501bb4d5f9d413d2d9d57e934283aa1e3324c87ced52a58690d29b2d1fea5252dd7289d9f629a7524d0aa5129245baaf052d061a3fc86a4dba2aaa62b1b12d0a13a87549afd0a0ea809fd522628509ccc61a27d4b53c4fd9e5aa962836a8650c8dcb11)
(k 8 5 13 0x2a48aabce50af8aa045a91218ab596b84289420b0cde2a7d1230d5abe415e4eb75ea2d5318a915375022566d13ea90756eae42e56a2e48e2d53f77708245bab90af4881b4ff674de8eb57ca4c0da49922f95a83d5fe2fc46672ff70b74879257fbe5728d26a8a86ed0df2454a6bd4a22829d21edd13f2d17319708f50aee521e5116a0771fd7254c36827516a9683faa62a45632e124a1d61af93684553e465cae10dd7c89ed062a751ca7f97e6d49a94728b58697e2a4c54f840cb4a3ad42849357b964611b3915ee59892d1cb311523f9b54a3d42baf980ad43147aa245abe4ba4c45a9394c58b4d86a7c404ba0adea2d480c7cdaa5a083699c629529f16a08da5d1d8a15f4b72cc45798a4d5015abe4504a5ce5ea729252824c61b39404e536a95ff11))))
(br 112
(br 126
(br 90
(k 7 5 9 0x3e47ca0c3fd097c85f9198ca090143dba43df221ef9a490f22a7487550bfd06870504fe698a9010ff17e3fa14d2836e8bf137a49fc2197e2762cc6cfe837ca4c9d84987d2799c46a15f23e43f85f30d1c888c21862a6e83fc6c1868e537ca143f9c5069f)
(k 8 5 12 0x13e4a8da9906748d0e2153e830513f8890ea43d2326f0b33a743aa150e4544c622854fa8415c3e9a5ea274f55090a1a4f50bb251069da152608e8513b98a4d3226422b3125a153edd1254adfe24a4ec679885948c7a99cae8d085112f54692d91a1c9d91a9f87843c3c9f08d7fa1e4710e24aff4992521e1e4f9ac468c24ee2a2346117d9dc550b316eae4428429d41f5525095e1623e2a4ae95222857f86306944ae43e4ce395124e473132852ba851a2246e90b509f411a75508f93ed245c9c44692a990a122b1b286549350a70b50cc5fe1844aa2622854f842a64728b251e362166ea1662b928526bf))
(k 8 5 13 0x17edd3943e8575057f470bf448a117e93529f23e51a142e514a7ca36769f22a499352ce9aa03155a849c549294d8aad6821ca891f28d1ea2d4c6a5878a508d5ab14528bf4f943158c8a90f99998c4a5ea9307ace5728d6ebfc42d2614ae546947202f55a8a6bd42957ee59b89f3145394ae58c852b96464c444a84b514e29e72439174e4539a4894fb165b1110fa18ce276a39f2938d895ced4211a1129f88cb4969e4a527a3e51a23622a762844ae5ca4b44fd5c8a89149d0c9690b2b93949885c5662472843e6760698aae48aaa5ff1b6ea644b49f418673e47fc8d1a03ea7e1ef55491f0e23ba1e444967abfc41898a332b1eb0f7f833a524b51b2b09d8aa5b0f24a3e62a7591a1c48e560baf923277a34f54568e93085418f50868321f3b8a885232f93d51a4451596a7d6ae9))
(k 8 5 13 0x2351b0a14f83190d49ca51ac107d0b68729c3eaee9394ad49887acd6370f15a50d33230d255eba4c44290e469ae9a116772855af1072ab54212372b048892372891a22e543ab51ad92ba464e5a69194a4e54686340682286f121ea9152406831b4c821d0b43143789436cc6421d0a21db26b216a156b7457842bf487abc8d62862ce5151fa8d1fa2862b192720699a9d4c57e8a18ac8d5a2528304a6374741a1450d1b41c6419ec64ec4a4fe534ea5313b8da0e8f4b11f43c3c56947a1821d5b1533c8d6a2e442abc57972142552d49e1239ba8441ad50afd0cea18af3592513c85a6e7324a4956a1033d4294c1a56a4f50a9dd0d42ad6e850891a855b2546c7883687f21d5aa113587833a1d5a8d62b649d8d91d5fe3c4d94c83c50b43085d0cd2d91e21cd1b0ff3f9d5b22363327292bfd0aa156b754af9))))
(br 95
(br 106
(br 114
(br 148
(k 8 5 11 0x15750c4c5df1b23677d1c6083056a914990a22c46a5a730736094c9888d3c63e294fb1b9da7c2f8f1222891e325a18f11e246b04a71715712cce8d8954ac58a2c8d28693ad44984fa56935abc66226296ac62ae710652836a4d822c46945838a549d22ab157839ced1a47d5d3be5a4b4aea562ba891129d4049f4b28622c9e48523275ac8c21a6d0d2468ed789cc7f9d8f1538b1579221fc12b73cc61a0d2753392506986a768927d2c0eb319e86da6917a1bc56a7b)
(br 139
(k 7 5 11 0x20c868c188d2c23622284913d90d143998839282764b439ac4696142811db3178896c4450a143047b50a5b4b3c6f2891579e8a3d0e4221496c9e62b927a1f74d436764f5358f90d88899c344f8f73d5092d48c1e2c148e868114d4b5621fb21509ed5e2048d14b37a0c589022848d448909e33b52d0c50caf3694d3b39)
(br 112
(k 6 5 9 0x1233499c6d1314985296ca71feba4f0b23f89558896ac47e962ff3683ea7c73cb442a851225aa196c7fae4a18a8a116a751313793173942b191a2c5a9354554291)
(br 58
(k 7 5 12 0x3c55f3b07b9f8b54fc442862a22e620a134d26422243694c51cbe4c5171b0fe4ad5e7b9d85a93e45cc622e70f15a87b14285286f11e227e3e2161b4d4493717222e867e8af3dd2c4e91a13e91275427308950a1433af645a86f19894927c5c9433c9e28b8abfc50d5e22cd2115a1abd72468693ec9d08545ae4f20fa672e56a2241e4be530693983997d5e7b11222b37276922745ae4273af99d4323)
(k 8 5 13 0x2349595c1a453a3516e71233682c9de1a44e9649e6daba863be369308b5c91b2c4f29f0ae5387d4883c8da1f5223c41b48b4b5aa4c9e122b52c450d245894339579ec42844a2c44ad6620cf1513a5aa245a9ee6a4d49a972a51e260c9411aa72ac8490c549988d45886a8444a2e9622c7b13a8a8a14299ef73114a4e8f27882944944a1440a754371078c944e49292c7d0dae91f4e492bc50210a9d13a27434a249eb509d92bc6634d7f94b055448a5da4db310b915eb136c549aa7b010f213d122242964fa2a74922244984f3c84f44d2d6b111161373ed242acf5429888ba1c844d672a493d4e455e2b497d921a184296222c851ed5f2d15e90ad6634d919211cebbdeca2a2c10d9293d8210a2e5028ba194c2d5121425729ce629cb1579ee7663)))))
(br 90
(br 128
(k 6 5 7 0x252a29353c4aa8d9345766a2949193e7a0b69f45de245c9ec8c2f66aabc55cefb22a1fe94a4ed245e4e10a4d64e4262a53067459fdcf0d)
(br 149
(k 8 5 13 0x1238abe49d93b3e4d258b84e70e74491b49bc48b8677c9ce4f5337083dced5923685ca5e2a10de3c473a4c386466f2c88514242c8ca68df0b1c2ff2921d5e2e733849de2e78d9150d2508a6a7af14891539c9da16f12cca44a67aa721215e6d8aac473a249e885217153c48e3fc78a8478b9cce1fa4a67a5f579d4f7312525890924eb12622e50a7529642ebb293489d87b94a4d821353dca433a4e9489a929469728523727989a5cf0d)
(k 8 5 11 0xbd2bf3127e378ceef262708bd0de98a4ddf2339c3ec92bc478cc4f7170853395f10b316e85ecd494cc44c66b0d0a54d68aa4c5452e52f17384289e7b8ba7c454de39d1a45c429ce893d8e11f28abbd262764b1729487b8bc3445e62ef0de55d26e14185f05e975223c86f7093c1c48dc9c41a9315458709f4ceb14f87090c2f8ce9f0ceef0535e8670ce5373a2c4fe6219e1a778fda491722b3122afb1cf0d5c94b4c44585ec9dbb0d09f21a5250d24b9d1715948f42e66270890cc470d25fa2f4fd1cf3d88927116e786a14eb47)))
(br 96
(k 8 5 15 0x20495ae413e2e1027f284a64a4992669ca94ce2723c603177f95c2950a29c57c5c3c90a46c04a6252a114a2952150ce43c54243602294dd9cbfcce6312b2728fbc44ed17789a58a202f13f91110aed1eab487f9ebc54e1fc80a64948dd9ea455e27678cf452dfaab87f9c99c469fa91509ec1fef1809572166ea667e404c60914d4e62af3151e52524578911222493cd33d4c9ec3c5ff1b95a4c4187c87a8d9177e924714a85b14e2dc5d023f462c851f2763e52976a369346826a5438a3488a24ce126dd4885b0ba8da4cf20b2930eda093d78a9d0a0fb2ca6418d32c503731a244882899d21469cc429e24989109a3c66e67449ec3d85521a8531863499e5429f)
(br 78
(k 8 5 12 0xbd40bc49ca56b1101214f110a5b5e3398b8a10752f5e31b958830b26299c3a8ce538595c376ae3bc8f9444addaa13385e93c7d9ea5ebbca622c8319c2d8a13a8b17794e163749c89150a2c3c5425ecadfe14d78be4dd1da788fb1bb7d808dd41d5c409ba48439c9e8e284a537673438b9bc6286f80850ac4ce445152228a9bb398d84e58b011239cd0e2e484f110252852a346780b148a92945491c85daa195b9c8b9453a857ac42be2f4317a45d69579d46ec04a61f6ef0ed4e692a126242890a354253cf19cc2c50901222f923e8ace54aff1122844e4fa5558b9cce630ed91a0205927cec16653314193fa1901202631bb3f04f91a8e3eed6ef298ef1de39e572912b509d63693)
(br 72
(k 7 5 10 0x22c2b84e4de756ec5c22dce45c3aae4de116e7091b74a3dae2e6f4c9311f29da62ef4994c4acea2b8628756e8cd2b738e73bc7392b8697d271b1e23be2a50c95b157a1eaef3a875256c51de3c52b3a92b628d6d20f448dfb311398ba62dd1f27f92b85bc67a7b)
(k 8 5 12 0x1e2732466f24c264be3fdf31b212788989424cbf450b9c50bc6d22647c94d0fa50cc5e2493f67a7b06ececf93c83e5e2c5408ed4a4630f20fa799cc45624e51510b310da3e5020c6dd42c35728322a45636434de1113da143d8856ebf62e1fa8a9621e5427b7783fdfadd0da132551e26ecc4ae7b1e248d1b378994347ab144544cb74671b73a2c48cf61e30b0993dc8e62ef24621abd4c5ba48ca5b747e8a6bc5f23f5bb6b2993110a48dfb3d444f7179c8739273fe629306d8a849788a11fa4cb7450bc6d23fc2142abc5324921650bf67a7b959d4264958f71524edd8681ecf3210f3153c58b01))))))
(br 96
(br 118
(k 8 5 11 0x1292e4468214c6af4084b11a7b11a4a42acd5f2637fc3c172ff3393d204f72b06711b170cf0b2b88ba0c8bb94428b9469ea4461667318571424688d45eaf2b1521a48d0fa8fa76f194b9492a3e47d0226446ca4a1132f52864bcedff0f3da940e65928498aaea53d8ab9fe535e240c5c4a6560fef10fe818b9ec21b213986d52a35ca9310614267449020e2832054a49492929508fd49850c5ca6731f206f575c6221847194932674685b29345087d1d530d2b20b6a1a48e5a6bfc143254c5fef10f15247921873152531b8692dc5c22f1f21e89788f11e23c42ccc542672b9029922243e3e4949ba5751102a5d0c2da1f1f1ba46c36ae1043ec82990f6890f66150ca50a9f)
(k 6 5 11 0x4ac7898c909313d498bc4f77721a9f23454cd454c44a686d43424cd27d5a8bbd5d4d788aec7c19cd30d13f7321a3892123639d2cd29346ca44549f509b2f9))
(br 126
(br 127
(br 76
(k 6 5 9 0x31c3cdd03c9f51f2864e63f3d0673a83c9d4f7117088f9d491b144b15e15f478c95ddaa91522f57b124c61524b03aaa4965e925163e476cc450a6262c8d411425e90d10aa12bcd656d9)
(k 8 5 12 0x1421eca49e43ea848fa3246515a3a15522741d64695b6526ed050a7dca105472ca48e6b2b6c8af27c72c7ce207b95abc2853e1429f9cb943390d254f62666745b66e247c3a8af1d4fadd1268884bc8cb24e44bc8e3ee50f554873578f50e59cabcaa20cdd11a52cf2e54b9ee2eb126a23eb1458989069f07b4bac4f2116b146845cc44591b2312e7b11a8550844cc4286627b1126e83a9a4f67d1153768645636395152826998a14484fa50cf64e4e58fac5520b934a349310f4b854a1442b753e172dd499314dd0f14d98962a93dccc919f29aa624851121479042a7d52693e488926493ea0d6ae11da4d5196c8911b28d2c822db3398f815f438cbb4464c591b650abd))
(k 8 5 13 0x2361528988b845c9152e552ed1423dbe48c8756c85cad5c22e4dd13211b0d5eb64b52869d7ca4c2bc3d9d5b24f8a108d3d8e20dae5a6ac5da1f2ed0ea1bd8ad95e8e11c2e522c548e562a7c708e15083dbb58b2b9b88adc457a9a13d2b49bb4286d9a38f937af53a15e2bdf2274afa69c2b11da99132bd1c2395da13a83245f293152419329f5cc8c3b5623b57a1427b728958f949bb4244a64addabd4e8bd15eb1264930e1428af25ea2531ba395da1c2851da7c90b61a392f435c857b761b170b5589351353a9ea7b08d7caf5b216a9f0f927dc2548bd6c94d721ea67037aa4ced928642af48a8535e8d995bb53b0b))
(br 136
(br 61
(k 8 5 13 0xbd03ea153262b9c2f4eaed12d3d49c91b0ff31629214f87f52c35ce285c2050ca44fc36434776aa421aa92358a2050d13275252ef768971deaf21b3921b015eb64434434f8b10ea5ecfdb20d962bfc4d43fa95cf0d80ad49b88d8b87528a98931a694d4c54586942b50ea179869a56b375281fe6730ad44a54d2189490d6a9f1522be9652ce7177387f1373e842cb54a10b2d3faa4308ce0f5262493ed744991b4d7fad5c225c778b12769714a4b4e6a98b9fc4988d58b65dae5)
(k 8 5 14 0x15d7f92d80ad46c96a1ca5ab145729e46e7040c8d318b875405c229c9d76a4c8c87a9cc739fd215490d5a8e73b476a32a91c2b5418e19c92d39e023849311aff0a186b9dcaa51c26c8e11267f1c2b5172d9a3848d26d980af4205424c498ca50d12d4858a3fc86cdc5312d70c6c4b5c33372925524c452c348d88b86924295cf015aa7c808ed21b014283fb1476c8c0eb211c339248e70ef859ce573fa9552434ed1dab121a2a5da7508b6297b390f9628851f2af5ec05b299))
(br 76
(k 8 5 12 0x2727b252a173bd47387cce66222ae786b747c8f64c51543642ed1022c458bb5ff0f08bcc4a1c35ba22edd47c455bb0d5ea44708dd7f8ff1bae109f9490f2389f8f98a13b789561aed2baa43e64e1deaf40828656e7788bd1f3271cef10579ed0b768bd13d45d1dce81b7878b9c279e2f927a77a1e21454c3656ed2bb6451c4357ad97c858bd45892b54b747a8dd3e57ad97f8a91ea10d6e9bc921eaaf40823b1493b7457a068e3310d6e9253c50d6c88ab74c513d62c35532b10d62a7dcf1b)
(k 7 5 11 0x2a48d29a9f256dd1ba4faf45492b3d87f9deb5499154ec26283949152f632ff25a7daa44693111a9124246c3dfe18b2d4c4548a148c5676e54fb841cb31948b5708b516a285cb313751a24af126b0d2829a9422e535869d445552e152878d3515172a39159ac357a4ad160a598c3452bc495ca47a8f57092116a7aa1a7552aa44694a08d48cd4ea2324948462a45c21fe1d522a994b953ee7))))))
(br 106
(br 61
(k 8 5 13 0xf59c9d44c5393aa844f8ad749444ec1fcd275508f10dae913ea92888a92320672275218098c7a8a23acacf21e29f05528a04434ea911ada492a2a01d4d2a998c344c552f12482eaa4751529cc5cfe4e41fced288f54c4eaa9272516567990cf42a450ce62e45c18d1796aa6631110227cfe9084e6028510248646f113e9193a6f9eaf40eb1134829e630d034cc61ae528a9e86312663119491174856a744a55b1184894cc43cc044c53e80c450a5144fdbc92a52a122f432121cb17a184e8d5d34d095ca55a2b46a1a43ea9b297281fd3e4ee57299ecc5e22521c4753f8513ca7c3c8a21bb359d86946e532b0e928a794f963858d434879a4cf62ab5)
(br 110
(k 7 5 10 0x12113315424123251472461222e919c9d68727121a1cf426b152424d53bacc04f22b53d12128f0da1a37279492915a3521a51c90a7e872784ad4488b54e64a244929d6121e49112275908632384fde48b87f4fd0cd651d270ea21475ab824e867548c2662256831179c88bce5061527116a751e53e4b424c7a4c517299d4ed48d0c126919ba569d92ba3c6e1ab9)
(k 8 5 13 0x88db490a5a88b146288bb16225f06b17b454f85636d0cb385e85b3a8f35bbf84f8eb2124449ceab550856cb4f118a0f2c5788bd42d14548a94f8a1a157b21111b394213f2709f35bc4fa1427542ad4a22d5271013c94da397ac50f548a2f433694c445522a5720a6751e2849627d2156a1e35d2469dd5c27c3a50a4898ec64ee731b0ad49d221118dc9cea2571b2369f42ad4be45c7f93222c5a98e969596345e86531113a842a45021119c98d2b5c886cad6b1b36cc431498a033d3951624c2188191b16560a24a5429f2529318a4056a57448d9cda6318a98a4e3fcc621327918c50b531ac484af66b5b093a392917b351525897ac591cac1a4fa40424e7f3e90a9f288a13a901074a14a29f6289ac2462cf57b6b2989f2562a49dba53e5110a4887958883245026329286af448a92162514edd228e17d3f2794ad63715)))
(br 94
(br 116
(k 6 5 10 0x851ea7b25a789da7f829c954730c3c9a89a9eec6ad084df64a4d65a2569aad48b9099acb4c246e4e890a63c4f61e25a9ed3e3c55b4d0a24653a4a5270854fc956af9)
(k 8 5 13 0x28ce4488f92cae47f93e17323375234310a93c342452e2d61a4f4ed2d476a5de212d4bc6496bc4172634bc36b61e27dca44f922245e3198a8ed43450e321467248572751191feb931a45ba16a31d1c2d522878514f929566a26115931ae4318ea4945153f1528b141bb2776c35f243486b74564b90f70d959644548a8d70d78a7c1f5f23d48c9da856e927116fb8aa45331b08524e4d44d503099cc8cf92364e47cc6ec64245c87b95a469a978c94528b7146c309195cce43d90c9a9b28491735d0c80a12fb6e93517250cb984d345c9298488ccd686425f6dd0fb5c85b102b984c8e5a244512c61d47b0f691a6a5c8692943636f903e8f640cb58aa1c8de23fc6e984c5434968b262a1b250fe22c9f4f6761e29f0f94a4fb2b3d8264fea28513ea7ca694d4d66e8b19c6e2aad))
(br 76
(k 6 5 8 0x7890af510f928894a91b236f148bb43e64a21a277258dbe5e2ad11922f439292d2b6afc348bd0d12e50448ff4321b2b9287548848c6d0add)
(br 88
(k 5 5 7 0x4d43687d31a771b13b3e89d9f5358dc54498ff29a3618c0ba633e9861e22c7f9f53eb5)
(br 79
(k 8 5 13 0x7528421aed908868b2490fe732eaa49d8a22247b08998a85da3c5271155169a5107f9ba85f222e5d092751f207b86c5d02484baa124296946228525a4b4a9888289f4857c9450f6ff45ddae90e92887b455ca22a5f0e92f9450a205230753f9edda2727b1441450a81888a143c2490a10a3e9667245cf61d49294636f17cab43b5ba0959fe4af17cae442484a62f10bf0d1e27b1ba3dd0d1b56895d3486a147b0531f4c286ba458cc28aa1a4a40feb92564af124e24cd226e8b1fcfb15568514540ea9393ab422a7d2981d58a5f93d341267593c350b1b7c9250c2f924a52e63290793d91b7cc3414df205d12921c2cfa613d9293e47cc6c1d4f61d5f30d4292493ae622b5)
(k 7 5 11 0x242dd1baf91eb1112b0b6599288bbb5ba0fe7521422a4495c6df2ad1e20b2869158dcad5a29686cac7b13a7f83194d2213b1556ba4288b994925374c1c3449e1a5cd1cea075114474298d220fb492cf471e28a92798d344c64e49d727556c6df246c3e50b0122ee503e6970d8bab622b5))))))))))
(br 125
(br 91
(br 99
(br 145
(k 8 5 13 0x4ca2ae74443d8f2535ca13e79265bb051fa3c4a0c548aab5ba7388d8888d394a489f57b760ab9046a82fd6e9aa1e227283a0b74a49ba2cf294194ae7252d58a84ac545355e5263e610fd418d5afb74484fd30bbe0a2b4909d43a88941972fd354e988cec6e9ca3547eb94c11fa449b46ea22445aa4f9c8a3c14a3bf48286956b74829fa4444cbf4d23f47ec441ab11415df45419d44e5de28f117ea250a28729374858236734788bf47e8236ab5f51cce15960d34fd728b9254c16ec14c22c61135796b551942de33114d404d24044e51a96d263e1428d04fcb4ad8ac4447d6a0f2cf568789d52a23456a8f1534b55d211e8fb544784a4eaad578d58fc55ce2b450863349d43c8d531882a848ab9cea9f28650ece1ec8a9d60aaf22a2860a1a54a0f2ad13b1e55a696ab3dbb09)
(br 153
(k 8 5 11 0x484d28586a12dd05767650860cc50add86b5486a62242e59c92119e535cb2d094b761298a85e23750913e98bc42d4d56ea12a129c2c9d93b729421734d2324869a535ca1edba615785655e4c4c2c1072c7d5f4da59312434d11998886cc4f2e5236dd29a8c82e4bac10eb317292915f1b173216ea0d0b05046cc60a9d83c90b78cb485a3f311218592986cecd241496d1443d822b53990b74a69294667246d1920b2130a0d5e43c46d82435bb312524369a20b4d9d8ef1296793957c3496c66628342bb443d821aa4c86146a42c11821a69a1ed2d9d94111662854184acb433e5ab9041a158296cc4f22b498ad498a421ab315ad75d311)
(br 65
(k 8 5 12 0x276909faed2521eae9242ed30890bb50b112520aca169b05908acc17062142be6319739050fd76c3e772b1ba768dd7387ebb4445dac127233b75721131109caf68588bb4abb9e6207d5791c272e735531af97deb1b149292b2d3dda292ed6e882cac416565f9d8751bb411fa72894bb4c2789a4415ba855c82259f3519f290a3ca5352fd246794157867ca4c241467d350b2b7a84492174bb476c4429e59445db3906a9a5ea1d5ca2bdda8525252565769aa3b42451a535aaf59dbc663171658a84ec8e4ec5ef57683cce4112e988889305da61117bf88bdfdea85089988ad88889215db154f81eceb290ad2393b45dd3110e715a429a4a28b844c5cf62b4484c27b11e76ed5782ac544289d9562add10a15c85131969470f7297a9562a8cbb4a3a764852d2764ee5aed88c3c42a762e57f7ac5d9f43)
(k 8 5 11 0xed075988e57ab7480972285bb4f0b99885b215ea1bb3952cf69f262508989ea756eb3c76876bd53e2e4a4a02dd67c6c52a22374226421ed4af576c3c7a91e4c5ce2328aa3dda22add1eaed67856b755f26af528e76c461e2e51510f4388b67cb42d5ba1126edbd3e67ca47388f252d56ec2424692255ce4549f7682662a9f1da485e24b62aad045a3ccf3090f789d5bb318588f1bab90f6889116a83695edd8a87b10b355baa178cc4508af0753c4e5948953c6626d6ebd62e53))))
(br 120
(br 103
(k 8 5 14 0x3b43d51b231353554248dea632363749dbb6670f1721aabd486470118a45d2a1ea959492d3746e8f538a465725a7a8f5259439d93b50e2e919a54a2ca9dc5c879398cccdda1b515034a77636e86ececb6286f536c5daa831de3bcda4bd233bc43663172d9294bc94894b54b717aa92917b17172ed87848e12d580b043150650ca1a2c22e0323080a1e954c8852650f5ec5dba12145c3c3da4c509724a9168376abc235ea2472f5e91b24715021a5f294b5eb176a81c63333768c510a2e62e2548b41bb55e91)
(k 7 5 12 0x25c529335ac2c8f92d093b6d34a688949cd498c7e122631b0e5a1cee2a22e16122712f62ed512a2562a4cc87926b926221527151318ba1f2960894c3d2eed12d9d84b676af49894ab42166687b74535294b42bcea831ba939db944cd31015cd32141ced4ab51824a45a9230949a46bd8591f203232244ee462d61645c938acc5aaef))
(br 90
(br 106
(k 8 5 12 0x1150852dc9c94c6c8689892ee18dccc4266245495c268a45c95c24d323246415ca49c4c5c31b23627e233324e8a8911d5c272c8cbf49031c8cd22469f8890b8a9ca12f1714c25e0a14b4788ccc8887d4b9051d50b23709c424e4e294aec8dc30113e1ba8508f6e96c4051288a129731884b7498c9c46c86cae628090d425ba8524e4ad13154994728f5525c4bcb4aa85738cd40a29f4688b4bd244fa93112222ae286bd97cd61301014d1628e8b5f8bd4fd264e84c5646e7074a0e2212d214f32313d3cc0452815a973ad152d09e1d4d35d91c45c248c0c64b542970a28544c144192d13d1225dd3111119e9118591b49c5662ef)
(br 71
(k 8 5 12 0x87c44529175ec8c58b944457a2f5298c8bd17b1991b844984591b8cc8dc30121a4f86d4342d90d24286cad2f4d10d5ec041b4898689f10a4b9d612dd3186d25685112534613ad25010ea396364fb75261eb151c294c04388589c6929f0ba2d9151123ac04ae8b1013e87516c8b6e8dd394da40484c9c848bd80a5c1f4ea4a56222d123d52946d7b15a498e46e70ad4065e85848583050a7112c642a233112d97b8470c6c214af4be0a7091522a74a7c234a614ceaad88d16464c41134d8290188d14a29119891b7087ec441d68ae1b7984515095e9092622269b4582901202bd8888495c4fc65c285212425312bc5526ef)
(k 8 5 13 0x2c424d233d9492032958b8424731888a4c8ca4c4448e7a106a54f891af65f1970bbc2fc4fc464620a8520a88a5427e223d62b4949b9c4a64e1ba93a7c3753e6310a80a4dcf0d08acc62214982a4c47c972f98dce2be97a463f57a6913e14b3510196cbd2377c65c20c6375050852f98d26e78688abd43a8f538c44aeb941ed2644501918a6a472d428712462f491cb50a634b9312329d91988aca535ca2d31996ccc8da2323aeb842fd1f9185b0b68528aa3a9f1549895d9d162ce4542f52248e02852197c80901ae92b12b3122280c8d0a4ae2abf31b9e5257)))
(br 96
(br 119
(k 8 5 11 0x12b0508d8bc4422f3188c6c46c889398ab3c828fd8a86d256228998b54129a6a145ca3229b4f94b961610a8dc844ed4538ca5da4bc8128f191014688d26879578dd2434d1ba6342ae44f8b93388580ca60a2031b20209744cc60b1f6acccaf91511aa6a53058f88d22a9f888dd08310a9fa6c15115792906ace60290c5c20e8a107456ac4490911c0895c7d674b84fca4a512b94a42b9aec167608da0d2b11374e51725f88f28ab9c0847d1146d8d2f051455c9122668d4b89da5dfa1134525c9f0a3d8e8b3988b566323)
(k 8 5 11 0x8acec8f886ccd0b2913d80a2a11a850695cc351594a4c40a1a46e3e2566247c90a629394886a04a0818eaf3308135a4e1a855cc1494ba427294a166616c445294290d3cccdaa23c2d8da446664a47ec54f526b56920a090d0a16d2641487ca6668f09f16e2ad538894ccc790ce890d227e6649a3572ed1062451e949331ea710f2b90c64cd730f0d5958d5388f50e28d5ca444ccb61a4349b48d5c899cac97c451525210c5b98a87176aa0ddacf))
(br 114
(br 115
(k 8 5 12 0x3793f270d54b95f2b13f1b02d8b98f97f2b14d2971f1733aa971b2fa7e6227e2a52c10b0dacae616e732b57a4c85a362fd0a11e5f9b49f9892b094c650d1ee57310855c92b86b755e1298ca3c8311b2321b69f2b4798d2f430b68a85b47cc618c3551a5b4f82e4da631019486d2034d31c7d2e46456d148aca451672375729f5787123d4716f2ab27a390b456732907ab751e2544884aca5eb155fc6c293278ab551723)
(k 8 5 11 0x11912e29aaf30c5c25dc31b27648b549c834a354a1730b6e88294550cc4dd5785c9da614888591aa512982b74465c225319768d54a60b3142ccc8a85f418852571548a4c90a6217297a2857c64428b14bae5fa859331630511e283294ce02173418cce416349afc6dc222a690953694a8526228a59e9b05172fd9da5c8a83f67697454ea916ac8c7a8d5918d50ed3491942ae4588b182842ae5ab1527649cd2141465c2b942ccc1a6322160a12a856ac8cda173312544a972124b923647272525cc54828938d834c0449c641a519a0a528591b845090a05cc9e0b3109f231df1549b55224b438c5c25a6d86b54a48db0522a1c5c22860a2c4c523e2e5325223f192c8855c86924446672a6919172b1299b48d972fd70834905319b422e692868efd6ac8d2ebf))
(br 119
(k 7 5 11 0x3746ebb41edfa4a6430542c9c8ed242dd5c8dd2e46ebb45ca53059d94c1735d237117e8454eab97689483cae6570545456842bf5731711e3855b1b6ea4c70929222089b1d162efd22aad40a0c0f35d5c890ca44553f458885ca1490c442bc555a10a82a232d4557a10ab920b156e856ddc8892182ae45c8a8a160b3102ba9fb1c660a27a4f5136388d15fb23)
(k 8 5 12 0x1016295a49c6c4255a4051920d8a24c4ca52917a93348c8b25f1746dfa8108356a5a0750eb2f41a15ea116418279a4f29509327a15fab92568c8ad20e2210b48bd428aad24d031594ba412a8b998969e41a52d3cccc3aa4c378ea0bf2f8ba0d72ed075116790eb330754c562838688b21e2b6524250d29cccaf8ad94c8cae08594ccc22a6942ab40baf54491520b2f568829746942a0c8688298420c41c5e5e8590882cbe122570508515a6d419271717a4e5624e6822734190c8e2a755cb7424327236434b9449bb43418245128a8bf1b12a46d0b2749862943245ea81049d7a917a9bab991822b399d88308f1b0bd8088aab44c8eb016ea3eaf23459270f62da5c949055cc644ba430d28a1ea8f8ac8c8a92f919054be36830da1215ca24a5cc60a25491129264a2857a88510542ae5ba52c226534f8aa4e56e7)))))))
(br 103
(br 106
(br 84
(br 145
(k 7 5 10 0x1829f03abb4978889325c3993edd8aae4414ea25b053f572e10c113d9ba843165a4910b969b6221626d2462ad712b639334b6220b16e95b51286abcb60a27c4edde639d5fb3107535e2a314c718f354e8489bc739e55a13e13e7326d24b9969fa27d2f29252b1dbb09)
(k 8 5 13 0xb91bc5689137ca4708e19a8b915add0ea48a5c569226f98c5c6ba1a3862224652162d79a8fd244609ee631b2561c53e1fcea3b5ae25b05172fd7085c9ac6b9bc379d46e888ab4d239c525cf113ab1c5c9bafd988911d4829053f572e10a118e854f8fd3c4ea1ceb948cc44d6363b62a18afd0ea25ece6d88b5cc61bc9d9ae4ecc588cb4568ad244df291c23865220a4895a952e4739159db7663171e26e93e7086d26a8bbf43b5729131c6ce7431221d48ad2c48cac3bce64c4ef3fc6cde2363a9fcf24ec1ae7f8abc582931054d54235c50ca49894242656dd869054bd2917235ce13ca1410d3aae4f29321aa18d8871d4305ae569a4608b92989f1628b478e1162d78d8e12b4d7969e4768e19b8e12fa862333))
(br 96
(k 8 5 12 0x8510591a128d11b252889e3332f91b48dde222445ead75ea848084ba862245d0d27b014c845d070d22f011421b41b623234193726645d3397a0dda599c9110fe44506a114288b5c5153397a164e61b3b9490103fd0d07310fe4ed3e1f4419fdaf29106a0ce62a2171526e15795cbd06536032384a9480931247014284553efd8884be2e8303f93c7386a2a932664ce72f50f224c454fe48deb430da9c8bb2f41c45dab9)
(k 8 5 15 0x117202a52f4849da05b49ca5ae0ea1d449bc6625f088a4e36ef508f12233735d7a5252915741c5c556624c67311111419110a1a0e2ee19cbf47486e8e67507f5081262f390ff3fab87f3a68683989af152664e44bcbe464cc25dea0a6730f297268aba52f538c8dae2223dca52b223331316b871298a3bd4278971dcda35d2b2dd765f2341c25622768312d252dd98c5414e4639ce24b4969dc96b8497b9d07092220f28384b155a9d094c1441c5441841c54ea9d9884550147a632322291ba48a899a3c1cebb3191b7612c7)))
(br 86
(br 145
(br 99
(k 7 5 11 0x3741d5196c9ba691ba445b29f2aee71054450a374da23ce63f5191656ec56a21cd15414eab908d7688f7e8e9889551d2690aee71ba3a49f2ad0c52a3e2b3b095908216db390753c8e728d76225463255c51c88cdd3eed10b6ccd5fa484abbf5ba544abb760b3110e3647495d1a1d28126e8710e21d3573d5ca62a5013a436b751f09)
(k 8 5 12 0xe735c25d2a27dba731ce8113e46502808e11068113e709ce6ec5165456764e6860831e68aed075418f2dd4f89484cca62a4560add10ae195ae40e625eb2d782840c45fa3f42524aced4b157485725288aa2b92424849089bd54af15b2cec34aba2844089139d0d2f419114ad175ccc5dac120a7684ee6e736288f0e66f0f29f06d6e8ed414f21da979a4e74ba1c3860a769d572a910b3f5024bdda0b6e71da454b6871ba25e5b769d572384465c23866e8162812f9c8e94b9deaa1c3554a8425c3579abf46b823cb6e784c55629d1ba3f4b1139a28fd98926361317eac53a1de8714add1620de97222855ebf40b63a93f551e6224ae32ed5c846c648c85ec452ae916357095379de234a2ba53e5317a58c6ce6d9))
(br 73
(k 8 5 12 0x84b748da448091b6eabc277298a829653154a8bd12a41c45b220c4188f52cec284d2205073176b0497897bf6363f45494a13a549d65eed8c88d0a59588d94b9c3988c9849d276a93abb61a2366f264831c2768694293ca5897d2c97c6e9eaf2a2248fd2651e2347eb847eb7686738b81cddac125a0d2839da54233552330d549d43f52d41a162208173a5a84d2c3495941a1445d67a5b04485676e92d0af96b9cdea98288b8a9959bcef13b54b746ea7e2ab9)
(br 65
(br 161
(k 8 5 12 0x1da691db3709e810819692176c344465a13f2d828486b3056e8853f5c21e49113f1576ae44b5d211774bf5c208174c441032d485d24b437d1632e1628e71cf4714573c444e5ceed5ca744ee5222e5c81a5427f98d944e61a1a44ea8662204695cc442b885469150d257408431ccef3b76b049490f25296cee224a44ea5b1198857cd44ec57cd62b296e9354649488d9ac344c65a4362f11738739d4869213b9ec3a87526783889454e5ceb90534f91a0e49b94cd245c34a148690d73d4415e22753dcc4988854684ec35ce2428a917434c24f137b1cc4f73b76b1ca3a6a8c895c34a513a39cd61626b0d9481ee4203f984eab995c341732b98c65da4843a82a8eac73dccc1ed8e52cec4d4aa4293731e764d61e434eb3113e1da75288aa1b49e12a9f0d2b110a1c9da7529ae622d9)
(k 8 5 12 0x1b3211ce6ccc48aa2220a6ca2321c1cdc6c9da42476c56732b2568b9ce435110de3a62b174e9116c91142c88a14859111c30b908dd0e19abf50d8bce45888bba6225791160c54a7571d21db2925db21232b1dac14086e9da79256d90709db2927862a05353b6567d10f3c87eb8476cc5d3174e89dca4416568b8e93b6764f2768790d3e890bb5510ed46ce62f310d99492980c258e7b0af11976b64fa96843a6b092168cb8460c16ae4a5052428cbb44e8e963cc44eb843b61a2764e61aed4165230476abc76b66327d1022752974cb4f60ed60ca484a5242dc276a74a789f7091976ae49d9730d9783bcbc4084f4658e989ec5c93ae13a44d4fdab84c51976b1cf6d91b2364408e14eb149e3653e7d0e62157210e8cb153a20440a74214d2c77487326b0d6ccb62333))
(br 153
(br 57
(k 7 5 10 0xc51d26ecd46eca46eb844851b6e8af70c148d929748e963886c65053c8c76ea04425ba55ce9608dd1bb0b6ca945e846c66ae4342f573194786ecc49f51cf643676ed0ee3a43aa76464f62627b4fbb4f311)
(k 8 5 13 0xc73dc242a5ba638fd5cc845cc650d17254b8425d2a4d61228b2f6e93586ca44865e25e4dce13dca61e079a1952b986897314c71b246e52b98cbb45c855e33593b5822f45ebbc4acf6af4b8dd2e490a5277b050a3bc8db1c4bce1968ef50a1c639727554c149d91e46c9d9c572304e1508c110b4aa12c708776ae4f3110bd3090a2c6b2435099a89ac249ac342050add9485ca3640bf4c57086397a25c8142c245787b4b89f54b7427d721a47554b860a4bd3508f90c144e46ccc5730d17a4c5b3190d2485ba1a4f24b13763a5212a6eb1e62709ec86cedda12a7b2764f13e70a8412a7b4b8348439a5dab92783aae4e9262514d2ed639e62253))
(br 57
(k 8 5 13 0x79182ed26add0954f622294315c23a4f3112f61612b1121a254dd3d898ae4dd47c2e7622a7ebb4768e1b5cd41eebe1c3357ec14709da364e13a83c9d6be13e510d94f962799dc466f211b24fc978884f84fcdeab6b27e4b9ece98786090d6ca34dd85ca4445c222237485abe9b39a78dd1bb45386521d253dbaaf3866a1e4e13b44788f9d90570ae48ab7663171c28b9113a44a5b28d4f8e14c4b1182579b29f3dc6c45c859e4a59d9110f33b42cfd9883f8d2b90af638b9434d21d45ca1aaf4f9e443d179d88bced828d768a91a41029d88a2eaf0b13b8b1223058ba5c8d7088a887bb64245652c72527094b2d14a454a511798bb58e85098a52698b93e0bb351358aca41e6421ee1e1462aed63abc4c90abd6e90d08d2bc2c85a941d49aa64348f70d3cc4486a423d886a42691d2754f9ba2430f1730d1731946bb5b343)
(k 8 5 13 0x7d18474834d1652853142157a3f8bd379247389f6e8e73c86ea227542ae44dc25b217092b76dd49f20a7087f769d572a92520af311c43c91ab976b045789ca52b1162fd6e8b97683a87542ae4c570a74375324b4e9888909e430894a14d23cb75da214dd1156e9113cbb5720eb113a41d4f2ed0408ea57cd62a0eb1576b7662c7236404bdae61a21b3121b29a38752f4d712a6ecc66a13b90c3c2341e48d959d5730d17319768428b9989d42f61e970439a572274b99f8750eb31639e622d9))))))
(br 96
(br 118
(k 8 5 13 0x90c351521a27217d0b6d24225f3986a2b3752bd44793a1a499bbd4b3113b868939c90224d151fd3ab926e0c285508b3ce4f2222bf2468ba36237053ca357224223e66a513999a1423e6623e6ea10931cd5e797a87b05fa8942af0d223c2fa157e1fd42a521a8290d3654a50a36629f18a08549c8c4bc860a3bc829eab98b846c939babcb98aa444ee6e18e4ec85ea235720f297cdc1bd4a713193709788ae49798f3b0792e622f599c3c26691a153e02b409a41a512408734c4879a50a9fa191722e4f4548ba244c49e45c8b93ec61319cc86668522a8ba1ef122e62a04f64348b9223ea065e25ef50ae6c8a1b660a8d5c82ba144ecae595e27f07f3793e13b6d0e66909d2c943313b88b9fc39931a084d469de762b10d8895d21f397a93b22e1b622b9ac90f0ef99cecaa2770d78cbd4a83)
(br 130
(k 8 5 11 0x8549c252b0bd9b897af4a1a2c8ca2a6e1cd7a2261b21101469524cc835280e69f5ca544792f9192f41a962235c47a5e8d5085165f2311999c257aef1723d45768a5c8b949bf52a12b49a4624448c0418502954babd7a1414bd02972367325e91a368506b9252ebd10b6b90b52c7337873419b54a24c2ba9441a8497883528c74bd430924248519959fa24e5e244245272b10a48c2726049a1506530e61cd0648a9f43b3ae51ad9)
(k 8 5 15 0x14ae911a48d1127d7a123579cc5491b4112324640a5d5ebd04ba1e419f48790b4188349ae50225d7a13e790794fc8c8377c452a62bf42f440a225ea15b30d23213fa19424ae76a59488f2bf1b26317052cc51f0b20c88852c05af237783c67650c2436da1cee52a574c544ae1629b236c8998434bd072b13e95898d3612505218ac8c2749598a43175288a8204a250cde132310f90ba57a07d21e8340abc4bc734aaf42065e0c59ccbd4b0d1321cd0210a4a9cc814f94125c9f2857a4bc4ca048f52cde22f5)))
(br 126
(br 92
(k 7 5 9 0x38422a8358a74488914e89137af44e64625e42464c708b8ca0c53e329182a345e88d808ed1056caf5228f1224a9c2454916e91508376a558e991222048d0d246a0e0a29a2a6230177923107051238088349880a364f4090f5ec45b225b0121697a0c5f8af41d5c4e92d0798babe021269d4193dc285)
(br 88
(k 8 5 11 0x9598c6c7089f6e9cc456768f048c29a5ce71b7090513f2343407b70cd61f1b6eabc12d4c52b112724e55e4b9394d4e63d5354cc8e6e4461a1bd238db646c8da2a47ac54a612f119984ab64e1398e1119aac2531919113641e4e18babe720ba2bcc44be124bdea25a4b70ccc3885d3d9ce1e263154b415e8615e5f6f1ea4b62e4c62a42477cc48bbd6de531b251ce97087d146128a874d044ba126ccd5ea712226c82f9dd5e384749b2879c24f4a92f1d31511145e96977a9ed069d)
(k 8 5 14 0x11913388c6c49a3423d224290d46c24299ba2041747694e869f4181e4f6750a7230ed4290204f8bd8cf6834e8e94e41edda7313e6cc8c4d6864548ad153191b753208197a0ce90ba087a0d8f41244348e69f26e3ca050a4cd3722e13d028311741a44f6ed6290109321e9976c54749160d2956ba02730d214d233a50a2747321f333da5d7aaf10a48cd70e13d9cc9983f924991ee821c26b91e531ae734fa1636869314e831827d32d79bbb58a48c91bbced24648e621752382b758ea9)))
(br 116
(br 94
(k 6 5 9 0x3bc4aa2c484e277a743c53e3c61e16c4f837c468699c3e8aaf021e9590abde222f2b07b05538d0e430f4ebd44e8852bd3e2233387885102af088cce1e9da4897c45df09)
(k 8 5 12 0xaf0835790f5fc443987d418730f696a0e1243c3a95f4328e3e9114a487abe868398ac427e3628b231e23c5533b3891b7791b10620e621063d9da7562a5143418954f94322e50e227b4082227529a740ea7f4e9c57e08d94b6448e1248e2a50d2995873879232972907d98c243d9298b96f12b0f2527fa1c548b917949470a71770cb5069d58bd48789d998299e52a13f4309e4666622e4fa19ed061ed522a43bd4a51431a3c5094cea14e1e9d5fbb448846d753e8d857a132113b1109d70c6e6631c9d1533d9190b46c8da5a2a4ea2a5233309d54c8e923844f8819989f39abd2a1da58844c444651776b1cf13d8f145426b458c92d88a2a7b40abd06c5))
(br 136
(br 66
(k 8 5 13 0x105778869cc9573cc473b14808691c29d418a1142531cc549430d3a876c8450c341da7094d431b4f9150d345273331cd023143abd48687a94e6e3144abd6867348c90a2e51486cc517a1a46830f515f2f8e69f0f61ee661ece70f3c896ccc1653a2553f430894e9ed06ed63abc3b477a867214b43879b23b46ba543b5ae710e24e884a7c8db5e42415b3231056c84593e7323ddb3354afc25e022bc28677a56032d8286d12e42cf29d15e51d3a31c639d49d1473a8a54ed0506e77a92f1e497d1c96c046393a8311ba38a98090b4bc31e4242e5b4341d043cb661ab91da5549548c3894739c6d0920ab96c8953bc919011de8098e5e25f015cb652ebd)
(k 8 5 12 0x2362557ab131c58835e72a11cf154258a121a1cdc50e1eed126d9202975eabc708c7768ed62aa4425b22bc7aaf5da0ed3caa41e5b2b11b2bd3a9173643ca321b28a9ea4fa1bb427317b18466728170b144c5b2b141a748d8ed9c850e1eed8a8f23b4255da796381ccf24a97eed15e22ce6bd6c84357ea518eed25e6bb1552990bf0736cae5da1331b44bbbdda35d62d92021b61a35ddaa913b27c5fb5d5315528ed2126c9deb1099bd48da1ad9398f521a50deb479ca2ab94e8ef0ef0ea288de8b398ef13b52c0439a66754bb657a8f))
(br 141
(br 66
(k 7 5 11 0x14a9ac34285dac512639e1a415ae4049570afc515ba26f394c5da37427e721e61e1d53aed1ba13f3976cc4a639c1ce6e12d0d6bbb43ca02e162abc1c4994a5ce24c94c3dba2749192346b65aebd1e2505ba2629c9d44e4275274114aa0cc4eae78692925a5e92322e916ed062a2448b08d739d4a19418a88148873266936cd3c8092d54b860ab9)
(k 8 5 12 0x2960a152a580afc52839e830d245ba4e50d21a2a48b4fa941b5ce4e49ccbdb239c4094d98b663275768529a445d3a938a8d906ea4ce75492d1bb216ca946ca360ab90691ba70b9d4a262dd1cf0d4e90d2566bc15b2b11da4e8f122db21227322a435153aa768a0ef948718cbb40e3053b4e6d96baf46e8a5bb57a1e2bd9a87917af14a8435ba48495768915cce58e374ed4045f8bd9ac35b20eae721a70b74ed3155224c12348b744f89f39e72ed57d1413eaf768e6122af49cc62a99))
(k 6 5 8 0x80c5c45d272d1ba375733910d6e972850856e887943434d6dd5ebc43c478cce1e2161a43562d910d6e98aa9))))))))
(br 99
(br 106
(br 145
(k 8 5 12 0x4fc444ea7a1ca9d388e70a962a7e6f1517e07588ad5de0a127311af99c88afcae0da42afc399113cab478ad4f6414448bf2d428aa50a50c54548a93ac453ed70889cc85222ef5f888a7d5a1522a52a2452d85bc45493e85bf43beba8b9060f6ef6b8c11faa94fc451219c4e62224616630a97e88da0caeab6227b4e88ddb4ef15d889fa5350b78ad439850c5de2ad12a1fa4e9ddde2b4fd4faa4eb311522b65a2a423d4b2d6e85a95b1f0b53a8432b8ad11f5693c5693f2b4eaf113a254eaa9b19dc295e226228ad51207ab523cea693d88f234419445498c54841aa4a28908f23f1556952757383c8d728aa4234b6c51ce829e22d47922add5684d549d53f09)
(br 153
(k 7 5 9 0x94a8407b41aa652f51057ac6c948a9116871d5db110a56ea3e8889c88942b751f4451e2d42d60b1f27e15a8fbb4f629f6d47c450f3b17e25b093d42d4a99f92c3d67f350f1508bf7a8874785a95b3b17ef53da96522a45fbb6230b)
(br 161
(k 8 5 11 0x57c4c50d5088daa5ea4553107954bd5da14d1b8885494760b746e90620e6f15446769f1395688f2729f9fd524fcbf958f527f2d21296cc6221ec9f2fc9c9ca3d8888b531cdd3e5fcc636e703b4eb4928edd0ddac8739ee221ec3dab472a94e72910e0f6ad949297a86ea44455ba3dab6633f3f896a1c2a662e70a97398c39d5239c73dbcc6710ea849474255a4d652dd478d71ae712842d44554a716b98d7f0b22a455113c66a1e2a526a5451e3f5514f9359faa5ea2d45aa7c3f873dfd3e830c14f8f1568419fd529502452b51d43155696a27c15a7f34cd4a554b766317)
(k 7 5 11 0x1ce8f0ad2b856a34f73f14a39d1e0af0b2020d33f4c4dd54b9e1b2b2923047547880a949a85198aa5cf1f0ed3767288860a94286522449fa7e6aa97a83d89f4aafc468916eab43a886ce4a2a998c5c1526709fb9cb52f89ca153e7b8893f14f27d52e7958f504fcc552e78d929094cfcf68da7c43672788e93c56a55d4f1127a9e3351d31154cc62e83))))
(br 115
(br 145
(k 7 5 11 0x5cb94e92122122dabe2aad0b9729d21098a98480a6284cd55a8115a5c8b93a43c9baad98bb415b098a8b91b20eaad42cc5da0a33762c44729114256a3b476c457223c46cb68356a342af315f821662ed4541ee3e4045c9d51e6d316220ea8f08f8f9113153e3356a9447ce98a8888e53aae48c8758a8ed1db158d8568792b4aaed88abe8a2bc888d952ce42af392549cc855e853766299)
(k 8 5 14 0x4049ba7c7aa624caa42153208f3ad5d1ab913e50436a3d72a515e46911628a976ba49587f13e7b8b8424f69f9f931056cc5da2a5eb17748f52e44f95b290ad84cc49895a5c8b92be9f17889312bc579121da9bd86629f8da0c8d8f53a45aab66a26294ab50216af5109568611ea85212635ad344a95a134755acc6221e4f508356cc5da1022e5db311ea4c5da84ba454820ce954bd50a3d52a2a58b1144854a03176e8dd2224457256a3c1d6221ece931afd1a3b4851116c9cc8db743f8ed39512435bab91726e85c9cc9b8b9369d457a549c89b9eca68576cc5323b43aae46ca5b370f650c5d4b43))
(br 79
(br 145
(k 7 5 11 0x2646eab4889111a50a608c156a0c0f675a193715a838d9e48d94188a0a4ad511b2dd5691f3051b11711528ad0f3113aae40ea835783db655a2b4a90bf10aa5b6d9c0b6795797e295527588b5c0ea1e21ece6753ca655e0fd399e20f2892da3c489e2995c89520c2867346a946cb755a2b5052946c91b46d4582304608e630506af07b3c92a26ec1418d96eab50b31)
(k 8 5 11 0xf52632b172878c118c54a627b88ccc6088b182915c888a949893388b04e68d11b7a9331831b5c81d6627b132c1399e43742163682b05ea465115691112a4de2a7ad0c7ac6d72831824c4c1998752d81d573310f27b13123c988f27b88cccc64ad4326e8f1722b41d55b313d9ba15b21609e42d905529ba2650560a34e70b23e1ed5e235351832b7a85f9ec5f91f479882bcbf1b0c5579ed064a46eabc4548522a758895f311d2608a5428b9172833762a2423d08560a0c79242dd54bd68717))
(k 8 5 12 0x832a44ccdab90f13c862c455211a7888f5162a6d5c83cce48fcc4a91ae1d4f21aebf2babcf7231e24551147cf60bf3ac8c50e1f493755e20a48a34234da875cc5c1ece618c1d4c68f5c87b11948686ad1522727b07b39a355b236b8d71ae0e6753c9ec488eab91b21ecdd3f87b57ab6630b056c4666172bf08590b041de5f95cce1de8d1eabf3d84e67abf1cac131ccc6083a9fc7799cae20a8d3d9ce161d43aa3c376430f0c13188d2fcf643c2357e631115f9ee86738b846c5c7b182464c112a1ed5b1146c7c15a7b46d1aef2621293d95e764c4858909cd313d9d44292ad788afe46a5))))
(br 107
(br 106
(br 145
(k 8 5 12 0x25ab1369e22f4de970a11426f24d7e405150f64b4134e65137c257a9d22a3984c9cd1a145145a4c45debd50895c2cae8670fa5b1b672515df1112b94c554ac10ef27e6623c249bcda2be6f276849229f62aa44544450a8aa24979ddde2157e12758a672f4782265a5b4241135d27c448aa94ae5dcbb95c17a9d388432b9099a97713a6d15dc3630a1097708a178d8e7e8f1c24451521288a5ce210a21436af4873f80afcf617a6b0f224452a5e444594251a712028a9e4d63c4853a96d3eb5)
(k 8 5 12 0x3943fb044ae2b7315260ccc548bd1425eca499c45827322a1d63620b114a58246cc11ed6a831154e9155e850c151160a4c2d6528090614ac12a5263045aaa49989f315532d8895f17e9f1434fa0c23c829fd821822532b1634938a025b5fa4e2b3b27e4fcda1d4ef5a85acce1a29488a1ab526622506c14f82941e656a98688513b36aa62278b05272f0a54c42957e2f6132917e5ec553a1068a9bd5225731394889ca630d2778ef9891152ccc3f91577a0d6a0499bca5284c72725f2b139938a4cae2a11a54a4e52e513120e2a1071588bbd830b))
(br 94
(br 145
(k 8 5 12 0xaf04f92a733788f978ed6cab42429f3787ac5509948ef27e8a0da7b0854ac25024bd1e1c4972149e8ef4b88525e6e12a28a7c4f8f6efa29cdb23d422a8744bbd6b11149293097a81cd2a29a23e9315112979bbd62225c77909a19bc49d1226427cb7111279ea25de8f1de2bc50a24d93d8af498ad1dea128a6cddcde1844cb6490a8a235b3114f9ce0ac116a5f9771dd5e1014ba3c7aaba576ae274b518ed67797836632ed2028acddde1cc38522492027712f7a92f82b04465de232ef76a745f9de162991374cbb64ed937842a24544d6b51b230431a160a4906f10a516c8f5143485b305609cd3f1b)
(k 8 5 13 0x11126e8da22c12224e8ef27d821dec150c2c47a2a275da43cd98888522ab52364de22c1236530a56ca2c768d91b311609cc8291523e233b4f8d908b9b888ad476a7512870acca6321c53f219ec2d311478a2a4311047c452f69535b20b69f05b4fc4582639788aca45a9374294ad911e4dcfd6cb04214b52749e11eb54492908fa4a762a23c2da7d825318213ed920ac1469ce174307e8d942a3e223f42b52eed13b4b90d10a8f5ac465e10b112bc3850aa50ee428e6c14f88695e5abf42156a2153f1113a4dd6aa50a3ad61a43511285eac185ccc3d95a2233f2160e72188afd0a1da85bf442c441ccde7b217155784fce67b217154e8233053890b0a28f39a7c2be1a19e4e11b0d308e643537889bc9ba1a1ce424be2250bd58293))
(k 8 5 12 0x10d549b22a58a0431b2454b663389de8f5ac44ad0c521a07d77c8d1eb50a54349ba3d6ad9888b54bc25d6a6c89793eb547933238d95b0515a25cb10419ed3eafa68a95289713e2b5e2a90789227b4fabe4608aa468f549c46c9529511e27616fd5fbb42650a2652a23d522168f7e8a51ca1529937c8e3648cad0489067b4fabc56a758a23cb12942b53a2951e4448f29616870858da7c7ea3609d2e95a13130a3e230b08094d1e1199a94d3b2fa19ec4e91e3bc8ca765e1de8f468579ec468a913d0e2024f25cf68f88897057dae5e778dc8d6ae1)))
(br 95
(br 106
(br 145
(k 8 5 14 0x9f4041b562508894fc14589579dc545891e0d33b04d96ac4f6262509edfa971fa4147e9a5de39ca2a4d729108098d0a262fd8888aa041cdfa93728672048b8ce8d272859b5da42484cec1118da7ce618cce25c6712ccc729247aa122774d809b54a454a49050ed8590b3e9ec7ec6e62ef50b047e9da7a872a4e6227245e3695a62126913b531a497c8d87ec6e62ef5091522ae50de124c6674054a5144ab9e129d172216b93487b27d0b9883a8cf3107b4b93d14249cc64ee50e5349511d50a1ed2ee18294517b5d25c1d33142a7e221d327304889ce49dd3458a94905f3d926e10e74684f498526be4f1ce713da44a288ad25ce9f84842693150ef384f3351c33d13b4289372b0602b5)
(br 73
(k 8 5 13 0x8d22aef23644a2ab92168a8e74c6361f5091cb3136896c550928e9db949da3684c054a9d20236880a3cb6404748ff27216f1b48690ea89212859ec709ce21272c165a8690521a5f10d2ca6701949b67e2e494c2c5c87b4fc24949730d12782870a147fa3c6e9a21288d541ee1a8ddb42450a3f91b224eab9236ef988751e4478778f616525cf2b236858ef278b93bc779d4ff47047c9dce9dc062ab522a46d151432722b318283d9435cc351520224e535c87b8f85d8ac144ea128abc48a8224792eae43fc55caed9d931276f124616c1)
(k 8 5 13 0x236a10f73b0a17ea3620447ca676c1082c35722944048f9593b93c5431c253ae711a7783cc34855c83854b1f28450bc43691e634b87f1da75204f51ea5711e1cf394a494bd6d66f0978098d3a3b4ef2d6318ed4693eb90fe285279c8a149e52a560c5c9486f1ea82cfc8b17315488e57386d172911ce508e75cb962e10a3dad476b053e0954e8952e5836b0ea2958212b3b729ec5c9114253ae714a22eed60a7ce616c8b1827b182b90954e85c9756a276727514a3d87b60a7c73a2a39c8acec4b94a951ce434aba950ab98bb94c743085608b53d92746c478f6c1398609cc8f9d85319c8f13a212892743d4a54ece4ce222b53a89aca522570a399e5625667528e1212445c22f5e2715a9ee1733)))
(br 115
(br 141
(k 8 5 12 0x27c7a8957293f310de8b9411734d45c5c93e74aa54a4c472857d360ae1075548a572c5c9890d26321549b29f052d34e2364a94ad0cf6731724d474c5d3a1730d15e225723653225425512b942c14869053d522215cab9c5c2e5b22156a9fa68f505cc3656435434fad42e50ae59884aabc428ea4a88f12b3144ad449e2e47a749493e4c4f58b8f512b3127ebf738aa4c2a58a4549a88d988b516a8d2f6aaf5488244e6b90a92e4d2244e685728bd26270b945885ac45c22f4991525ac45eb47458c505f4c492b50c588b648c8755c9193653142b943152213291548b95abd53f23)
(k 7 5 10 0x8aad48b93e8f09d22b018be0c1b33f3a85a96d3e2a49d14a5aa7e2f4313e2768a314628479f5eaa91169d248b913f45315b211e8b1165ca7c4fe5b015ac8c919630afb19ce5219d3a243294244fc5422329988b52762a9316a2d65219d3b23a489317a2f55e3d48aabd3a52d274fc8a8d3235aca413315578bd5a92b086b552d14e2e9))
(br 118
(br 96
(k 7 5 11 0x15cb90f61ec50d0dca732425c87b0b9478ef3398e670b1ea253059d85719dde4cc94a166d5cc8c4088d2570b5c8673bc338f72b9988f2e4408675ccae46990479c54a22a9d5c8215b30d45490d24b91728ac8c1fd731772a4c1c51e16d0208193d258a23e671fa4366690850c5c62734694348c4a60a86ccc8b91f210e6d91274ce1a4154538a92f51e24ce8ea48812672977cc50a9f)
(k 8 5 11 0x4a5330b991b64528a53664624c6ca34478b977844a65170b09957917549eceb3912d8aa662a49d8bc3c1d4859892148c4154b330b999b85529f13e13ed9948127173a94c674e9231b329024e2e75298ce9da4891c2c52a4c43c8b92191a354b29091d054b453893b48c91a2a81093143236cca48585299e4649a75dee90931b29f50896abd7a3851e42c72a173110b5164ebd0ef9192322f459391108f95c2e62934e88d2a44e92e21eb127e2b1712b9893113a938ac2c4c849a751e2644ea34ce45c4ea4dca234a94fc8d72fd))
(br 112
(k 8 5 11 0x21e5d10f42d0abd04a9f5eaa92861c57a404f620263202935c84bd243aae480a4c4b6032347ad443d7a629521eca192d919c42f68a8f5aba45283fad5262c450cf6a913d256869704fa55ea1ea8572cc62e31455e5b0118a214c5a0a449e9622c5eaa9202404f6b51164044b9c62e2949342b96471b0eaa485ec8d5e24c499fc0933ac8d5f4512624e2e4d449a144fcf6b591c051e24c72c5c2567a16a4acf5222845aa4c4b89598ac5ca394b580c8e361131124c13e7324e7f17085448952d42361e8598c2c4c9621326f0af72a4eae2543cad41265742a644aac48d959015ec8d72fd)
(k 8 5 13 0x1ee1a13a71132531ec8f7eb646c8d91eab54792914c31a3c2fbf487bd53ae90b54c6467e85cbf41ed2b919d4548e611699152399ee469f6c9171262d62e91c9c8d972fd72c1493893788b902768a49d73154994115f4591c5dfa4ec4ee029d2d427e8b23888b11274989f24f1b13e42a5a27c10a8b38d1632b99190907547c9c849732385bf44ee022143a90a894f843e53090b907b4ac265a898585cc045ca7e47116c8f543c42852d0c47c8d6a9f2424b5e224c499d491a7e4e1ec9313b2316a43d3a717ac5c919165792319d3a24c6c8a515d6a7aca44ed4a7abc4e214af177c2dd2bd)))))
(k 8 5 15 0x1054e48f13a12325a894e6368342c44415baad1ca24c574eac4375ca414dd23723488a29912621a4860a891c2252a982b750a236dd5688539456a1b311eb2310a4b41ccdf0d36b75332b1ca20a41612dd56a7c39883448e91059bc448894540a0e2a22eed1013b502ad10a0f62b4a337a2c464622f1558b1474898c6c1c637113753e46c5cc4488ac6460f70d212e10952e6630507b86a0b2f0f27086d435153a84560a415c32b4291522b0556c6c4f84a89542cc5c2e91724560214d232e53f1149ad43642e9d4f6365154f89f74837cbd171358d91b4481ee1b2f958ed4644bc862f4d086cbe56435218bb742e8d94f89f749ce8611e23eaa45516514f5454854fc6c8089724ed98c86ed162a26e8b84ab646bd))))))
(br 91
(br 119
(br 120
(k 8 5 14 0x22f211ca2f4b3332421aae941926415724b472c8449894ba506af9ecec5285b5e894c152d1424166a235191429ecbd6b63419292732f22e17b1997d8d260e616d3e5254f8794d255ba82b04608a510add8cad6670911b9a9390b54fcbc6c96a235cb679190f46c72a4c4f905878d5488915ac8d1e46d2f20c418838dd8c979639f8e51cab51824896a59b389f2b30f0ba6a8de9108d44ad51f239ebd4609ea11ad945d3e15ef53a61e11b46bd4d5488951d28d1b47a9d30f1ba45dea9d87ac5c356cf3b8d9d20d52194142cec2362ef5a6ad43a90a4145ad34baaf13b2654d6eb650607513d6a4e67ebf1ea5794d45d1b4fc438ae1d48715cb633cbd6a83498a70d92d69add4147aa0a2bc8dbd67a911b2565ea74c3c1ea1d6decf6ace646041a94b5aa83e50a3aad54fa6b7460a9f050ea9e8c19c88d11ab548b566731)
(br 90
(k 7 5 10 0x14249c4445447a2abda48aacbc4997b3d88bd47a86ca35f24b6223e41d54b41a9c7ca44c245c3d62e938acc492a960f96e9494954d8298442a22759186ecac7cdcc7c88d59e0b2349b1c10a835281be0a91093448898892325a9125a4be0a837ca141d6968290549c5662d5)
(br 114
(k 7 5 12 0x2661cc93829e4dd24a14288a9407d0e6e994a96e6834ce1e20c4a582d52434d829174a420d0a23669398855cc85bb3b0fa2951a14230533256e8b992924ad942b7526149182dd3e9431b4193d52446a7a22367a5a6446e5ab9296428a5a2c9146ca646f5)
(br 108
(k 8 5 14 0x21e1f28cb3d430926a42449612855faf48c820d4b2117f259d8aac6c8890e508a5111529d507192fe62ed0830de419ce4a465724bc106a58cd3456933528815e8a56389da4c43c60a84e65651f3394c96124944990f6399c9284694b2346c60ca4ce46d0643ca5bb495a2cea61099a7c83528c72e4993a899c3e361d43aa64308d2a5929cc5c90f3396513ef99189914f2661e6729a2e63252dda7539929246994992b1f3252ab1b41a1662dd24a46c3691b4cc95ba1422650add1324c522bf49895dcc52448cc6de08d5097c912630fa58c1526af1b4196910a8d0b1469d4a68989cd1a9914ab90914e69629b2b9fca646f5)
(br 99
(k 7 5 10 0x50882c255a19f21242dd3a96c9090992c3c15f7f4642464b6798898c14ed07cce50a8d10add24a212dd41486a187ccc37656092c2542ddb9a4c1d62225b11508af29a3ec844952224d0aa5cb60a242a125a931d5bb23)
(k 8 5 12 0x2f45e909244da215722243d4de916ac142e53edd0dd989690a121c3c98b75ea1f531262dd13b98c15aa214730a5c1543092364e51b50bd6e6831aa8790f425ba10f37653095e8051a5c9653091ba4e4419b6521db318d98412984c95ba4aca5c960a415aa73509051ba4ee0ab90bf29729828b9257296ec24354996e9417682e68f4d82cc50b3314782a92888a11421f4893387d46d066d059368852f6362148f375730f1aa4ca0a264fa5ea45eb230ad3980e6750c2ada6ae430676d58287d20a74ab4f50ad768a5c5deb1b0fad5419152466121e4c6664c419a0e36ed0ea8d94b4a5064b4949f646f50e614b98cce5a41511122f591b5542af))))))
(br 99
(br 149
(br 57
(br 110
(k 7 5 11 0x464e514323262266de21499c38a1ae637b389f8fa8d132265fb31918a1cc44c9053ccfdce9f27e3f53327f3b2888d29533046a1632c10a192c245694a0db96522848d4cc8692550b9491bf4494a52d8a123647093a89ac349aa4ac108d91bf4546463661ae54cbfc4c8997284c509b7d0d330894094a4c93c8f0f)
(k 8 5 11 0x4c53f132829ca76c3c2b6627f84ca7d433fcb63f41a50aa58790f2924ec9987bfc52bd5ca2df493fc94a0a5b1fa29ae53f5ff231319d93229498bd672524b97ec3db28d25a82a4a4b5052d84ccc492a961e24af53f6d23d4569eaa50fa7ec14c259d232fe8f1fa8cbfc4489b0f468fd1822fa649f86923a1f3b22e87bd5caa12623d4e59fa4613928bfc8c9b47691208d2bb95fe993882f9daff20a3fddb3125a9ca2af5a484554287bd49094a91bfe4a11e8d20a39498bb4ea3b50546872a654b8110f769ca4a50f2533f7ace572e7))
(k 8 5 12 0x1b2fd0bee50e72b88e8b06156867ab45697db3090fd6c92933c23985bb3116a2d436632c13744fe1cb63d4d91b245b74729ba990225826cbd5baed878254eaed1ea6aa63397387d3949c89ca65b2fd1ca3f423b75b28b1b23f50530cc433c1867f055080eadd94a0a616cc264633cff262286730f9994c1cb1925e42c158213edd09f6ec264627c82cfc9fa72f5738ff998d91db150e58c89facee5918852465d82b044fcff728768e72d6baffb38992472527ee5479b42147e8d5848d55a8854c894a129521a99b0d75fe10598943234fb74b693))
(br 110
(k 8 5 14 0x432425308b84c8c366321e4849314cc8c16b29498b50d928a4e634b2785cc84469191d57215d4b090edb892392b04989fe2e3672d876cc452bd6fe3d490a9572132e72132346b64e648ce716c989ea265ce3b43e6523fe32d926321468999e9cd0a27676d562a9f22a455fe252e78488a9cce70e6528a59ab6439ab3098c8cf07b3587b3a9fef10ed3c812ca473bb4a6678e70ed6ca13717f9844f5234f99e3649f33cf624709266a5b65fe732971598ab46c9099193149478c851939814ad98cbfc295b245c7578840a862b3108d525b278bd66a0d99a88592bfc1155cc952da4bd5da0f113256b666a594732165b317cc3c33c67d9ce611a998a5d6533292b210a75126995cc95fe494525b3350e61f43091c9f4a8ff2b28f255025289546ca5eae5)
(k 8 5 14 0xb524619e235154cc461eff13215af91f24a55b0950b642bcf2ed06ccc6221333911e7fcec244da4e50a14da89228f14a9f3fce7317683a8c25b1ce12e70ad21db239c8714a8aa65da3641ce962649f7389312256bc43c532e74a84fa95155cbb6621b28d125439cea584c647f8d95c92d49496a4ae550894bfd6a33ca51725b173317885c9cb2113ea50ed15e2953e739287315aaf27d729fcc44c87290ab99487314a294e73992bfdcf0d1ca6a917046cf693a5ca56a254a4a2e1428bb56969125a2d54911a454a52da5652e5788e5030c94b513939a153e510931429139457ad309929d4255fe10a9f448af2929f98836b949f9fca5ce24439cdb113b45293b738e545d424c4729db251ca3959f2d469ce1ef5)))
(br 95
(br 108
(br 66
(k 8 5 13 0xfd3b51675099938f194a7c4c6523b51e2ce695cc94828756ea123b66319131262a3dcd3e49e4a1fe5564e9f6e828f71459d5730d21e7f9478d8b9459253752727224bd4989ea1bb313d4af291fa3763204fb7533314a5397abfc3d67e45ae4872307b17a5b9f8812e4465235ec94286b9828997a8b986cfd22494dd125869da374938f5a3c34a21c60ac10f66e923426324264abd4f89920ab92527ea1a3f4ed988ed17305608989335c9d5ba5b95a4c8288ccc5ba2473f7a87ea7c132dd989ea498d8f51da3d5ba27cfa990ea264ce7e823487317ab15fe26476c649f9baf5788fd1fa7a9657226409f10cd2992497c4c99c4c9196095592c4410d312c852d83731d86908a996ea346091622c86cf045bfc919491982ae61a83)
(br 69
(k 7 5 13 0x2132533c4c88d408cedd0693fdba1a47f8ffae9e4235727121ccc265ea11af58d8dd7fc8c3751e1ea6eca5fe049521ba91dba7507a9da75239b57246c3aae46718a33d0d062e4dd0ed374ea4346c3757a3f4ed1fadd3abfe66494f518a18a697ac6c1d66a7e8dd7a92b5ebfc1bcea11d7ab99198498899908999c9313e5221c46e9d46750d0609186a0ab913276cc666f1)
(k 8 5 12 0xbe431bb0f49420d32c50c53d5321f44d50593ccc4164e838688d9499c43493c1441a46f59f92926441b149490d93c16566d2520cf49918994a4e2205064ad1b43495a36869d45c8a1ae59e4c92309391d9c5c8c220dd34394bd495849c6e1b054681ea8da1a8d9a9d41ff277e88386886a04be9923686841bd5e3056287ca4c7fa13191730d126436764b4479034b8489393c957a911331313a61ef115541c367e252ff25a52652f517a26b436ea13190ea3fc7d419290673e8eb4d6ecc494a66464998fb31a187941c34a5a4e2865249e1b254f8bd119308f9a6b749aa4a4c4e9aeca49288318b3393c3656b5)))
(br 90
(br 120
(k 6 5 9 0x2548b1193d486cc67e1d4f945a4417b19848dd988952629129ccc3a8dd0f71b428751ed22930ea3750d2b86f458a5434d54290d3a4828e94f90d26295ea83)
(br 110
(k 7 5 12 0x3e51923c8a9f33109d9564a0af234ce6222a7541d549e8b7a4abd4ed170f10616d272b08acc487a3e2e27b0f0ea8345c6c455161e47549915418bd4c6d2294f917b3393c3434a622770d22b3141834a4c4c62a8395b548ba1a212691158b98662425312631513d98a1493a6221533b1d3420d4a4f50b254f91921298c961e2aa929845250da6d746083aa4e6292c565729)
(k 8 5 12 0x27f2909f7a9844883da7e4a2521f5eb632da4c27ca3a2e125245ea45eb230c53d6464952624e564cc92a4c52a0e7629495a96550498673dcc53e16e56613a849d749193348d170f1272b5e911213251174893c1d6460f992cad2727093a39ce49e47156a8488da8aa4d33266a724e22e767aa0e1a0a6cc6a3253d44984892c9891e8d29a3d4d63d1eaa6986a34b1821eb314890d41c9c939ea98c543e92595898c3e660869314b4c4871141d7652e9)))
(k 7 5 11 0x49526628f10cea152811778a0cdaa57aba42e62e4f90510542a7d263d41328582c843d62ed50f536ae4f1418e923c3c8ae22331419721e47fa145cc164a9f10549cae66ed13e3550622b2b11a76a7d2617233cac19c3c894864f4b69f1da27e2e9488d05195a0e7721131929da20b319dc3d0a45c7ea7c928ce4147d4190591c3deadd)))
(br 115
(br 149
(br 90
(k 5 5 9 0x1157a9aa215ff2305757893abdaa1eaff131479237fa4e6d06aa15fedd11e23daa91c54b693)
(br 108
(k 7 5 11 0x395ff230e57f8ad49abc314413694d3fc1b5ca93578931dab91da22e32ff17a72ca4c3392c620a415736349c9c728464ed7f8ff869055c96c7fa2d061fe3b6629190d20ab910d4cbfdba5b49a147f882c9ca1c341d5da2348582ae4132753161aff448e59190d0b94d4ea50c479437fdb50aed988106e5107197f9055ca154a4c47fc8c4c6c64c61e21b3149d3e21a29633510bd8ca4f4d7fa15ba73)
(k 8 5 11 0xea414d59386ad2494bd62a5b1293fc349053564e6d9f92911a40bfe4652494bd62a7309c94d90bfe468b1639d9214541d4dae55883db94868857a87d72ce42aee940c565245442c344b662b98292321a22cea85263156a8f5098a560b21246e514f948796ac547aa0a414c23d6462b47aca482a62d548e2a5b498a6a1ef51aa142d58690d246bd8cc8498a1a2e4997acb43a8bd94a1a0f2349d5ab151293fe461a46aa841f6524b4be998ab94e6af)))
(k 8 5 15 0x10f0b6ff1168327e21a7290510556c34d521a8957a2c03397e32d99fd8d06172988b948cfd274f10d252f51ca3c8794481c476a0cdd26a798cbfc5356792c2420dda222838690d0e641932ed9292912c5291a8321a996ecc50ad91fe1cc6c8b6418bc5ea42b917a3d512425190b6f5918f598ca6feaf21a4a6123d47aa4c5466257ca40f7314a5ea14a5b92bfcc21eac50ce3d9ba9342ad53e0a77fc341726d94bd439494c35fe4345c9853e0dd868869ba5b8cbfc20c848dd9896ece9f42b64215aa2161a21f21788309e2e50244b6f1299bc9f94ad67f43))
(br 149
(k 8 5 11 0x5c8dd99c3c4ce1ee521e20a613950f99b043fd152d88b11a37652f5728376e28522c1bb6745bfc17d0ab96c84e51af509927b646a8629eb390fa591eae50e56c9e4b6c129c8c1f5fe6a8ad1e47a8dda68929a6524c57208aa6dcc5cc161a856c874b64b926282c34d5608851ea7514a4c8c23146ac54aa14b15409a4939ea6f0b93790ad9458929eaff12a62c647a9337f9194161a4b5056ab9460850a0434ac4829f48694275728f956b655e83)
(k 8 5 13 0x45c122f10bd78c3d16e90a14fc8ca448a91517af59fc3dd2c11062390f4589086e9a4de8bb38496466d24a9122286cfc749e2434f243c86a151a43c86a15ba8b7f8af24620e528b246578ff132dd4584fe46c1083948996e85546a2ed26d08d459e30f12d7884b51a45d0699a089910674a066a2544ca0c2aa3652917ab944191e11d0a042bd5ca4891c9e262831ea4c63291091a34dd7a8a49bb237f93ece4651b2fef11359890d729e4829ea3fdca3d48284f7aa440ddacca5eae59189892d7adfe1e8d1ca525ea21b3bb3a0d16d90435e248925465ca5b458434e545b642f63272c146c905489331170d2140bf174cabdcaf108506f45b65cadd398dd12741482abc90a2a429212bde282a2e1a8cb9443482c6486a325b9f8869ca929e2690e552c646f45b65074f))))))
(br 95
(br 73
(br 72
(br 141
(k 8 5 11 0x1d50514b0867574ad4415ba4c4dd8b88d1128ac156a246f513b1508d5acd5d231d32e715e4549f0fd7c87f22e778eb3d8aba4b393e9183f91794a32618a9ba855ab843e6867a9276c877abd3221a3da7c8cb848c9c277c8cb3a3216ae177c54779195ab750abd0829757217d3a3044cc347093c828b546a14285c3391fe3e5c238673156389d09998bd43f8def92462e5ea851ea57c4f6776398bc4b8a6215f5fa7c55ded5)
(k 8 5 12 0x3045aba4638b574b9c1fee95ab8438492b65fabd16a107257086d3d5e24143ac553713af522a262dd5ac367e0ea374ff868791d64ab50f23a87514a858e2d478bd44556a1f5ea087231ea57d2978cce637f77b543c56a16ae9738af1d2b5708d74346cbf57a494713046092339c7a428291c24f1ce3e47d82d8e2a58de32b09ccc666ef284948694264a3a474ca42e9091d331b3c949e20a5d1d46ecf50a28e1e5ba5d52c38506174e192827cadbb638a890b7413b82a0cddb19092f6672b78ad5aa7b))
(br 96
(k 7 5 11 0x21b2942a7c1b4267254796cc77ab5c4a8790c28d10d46b656a13d49d060b51b64a8f31ba54af908114af18b90513352cdc4553ab91422644158f3b529ec2754a20b0d5c878a94f683959170f616e4a4164231d393a54a854fbb49c8f65364626e3dcede246d3f27f392d2a38b9378f10f198a0ab520a432bcf72b418369ec214c72349daed5)
(br 66
(br 107
(k 6 5 7 0x4247b48c6a83695d8e13d95af51e4ac8a8febd3dabc435159b898d0ca0cce221b496a23190f6999291935495ba53aa5)
(br 79
(k 7 5 11 0xe11fa16ddb31232384ed88845632e18da948c8f20dd349152933118b85fa0fd4b6628ab842db9e223fc8f0e1279ec92a4252dff2324a70c55d24a48a8692bb847882f64ae97f8e77a87b2e33103aa0cc3157090c446321cf3134878964145c2798a96e36b50f66e8dd10d8d9f43dc257ad9)
(br 58
(k 8 5 12 0x2bc1df1b4e91b6c97c45e8607aa762ee78d9fc434d5988c60b31914d1e282dd13136ad44948dc3492c4572bd6c8f50b929b845cc558e31c08e6347b84ef578ef31c1cf215c8e78ca74a48e18c8dd0b3155cad42d6625eb6414b0d1ded55aba4ff47047bb486bf62e2f4354bf1b7786ac6c779448d8768e99ec5cfea54e83183696d4e992e47a90d0daf5384fe5051176a958e24abd6cce45786ab75193641aadd1aa895a94a5b238b918eed3f85a9fcaf0b53f95f330dd34a62469b23c4fe433d874c6498b648c8daaf08cc5c6e6b0a59285a964b9219fd1f2b)
(k 7 5 13 0x1c2bd18ea50863b6663b45ab84717ecdc295aab91b226413d32c720ab509e63a35aa1db3729dfa7b13a3556a44488b54fa45c709aa5c93c0d32b6a8e90fd7f9f494c5dc2b51ba0e32152a7476b646c86d18c27b856a53a1870ba4d525682984112e9415aa4447f9847e9ab2b415c24f3644adc2af3d8d53640f53fa953a22ab90b98aad5c31713a16b319d93270bbe3683))))
(br 78
(k 8 5 12 0x374d907f5894c6ec6c3b62a14b156b85b13c4109ea5418a525278c54455e317388ef0ef3a9fc7c87f5288a9fcea718d91522a5f117928b58a9f34335c454da6b942ed1f2bd29ba4738f13a4ba3b478ba4e29f91522b2b6b838bc41025b3e8a198c54ea0da4f22263074964da3a4dd31ad41fcbe0ff475a9d463b5ca61d2b1222749e21b672ef017d5f397782867315639d636d522a3644c62aed7e831bb5aa354530a59c86199bb48a86d8b8379586d31abc2e874c5d2b789fcea22a22abd7e85b6a884c55230fea592cac769156ab1dae8f)
(br 90
(br 106
(k 7 5 11 0x7790c29853709b4348da3d0fe50d051baa1b8470d2c9e2c620a7b259b43a8da50d1b2e9fe2a0fedd0949fe7d50ca60a6e9384f64f07b988759089dbbe36f1aaa0c8a869789153c4ba0d2f13a86d479151ce9dca5710e92c87d1d2598aac413de269069708e78a9e4f72b)
(k 8 5 15 0xff27925309259ba7c57861a48617fcac45d620757c9844f9067970b746c8e14183e9b24f18e6c8929fb33709e53f1117210c8ab8431e4a6d22a4c47fb84446623e5c315218b917325444bd1edc42964a6c8104535264a88985c245d5f190b973844662e724a3f5110db258ab84c27f0bd6c9210432f63315709fb2b3a85c88a8f67592984384524d9989c2433a8f37112d455c2386221c2611336e9c27992c653e8f07f9f2468f13e98416e36524f6479e53e4543693e8c89eff3c40fa611fc871b0da51c51cfb1570828e7d4fb846da194c2356203e8db0d27ac45a1f44ce5649533266a5cc49eff46dc27b41820e8e36b844fa1a5b13e3e61a10dfe1fa7f1c227ae18c8e13fc951e610a7738a55ebc4eae9))
(k 8 5 14 0x2f46e9ea7d102951fa7c8faa11bab9076c946e8f1769d4a1478b912ae103da55db497e81edda78a9d3235c6bbe5aa1153ab54454993aae48da22789116ba94fe07b95a6439d1aa10ed0f9a3b5d1e1fc8f8d88d0b2d76aa94dac711b1ecd7588409ec8f264449178a87903dc95b2286e11de798a8f4f10c6d74c9d5da45d2b35c4558e6b831dc31538bf422f474cc6d2a454448f63c478c5c36489929b51e750e906d939258aa3c3f62a309ee56d75e84cb843e447cad323e52a3bcfef112b918c74ae120ef96a643e91b4aa0c9e2364b43bc7a379ee56b10e1414ea998a82cb9cbd939b41d63646d624ad211d5323bc8dac62a1e23f9d44f096b8656b13d90d35c957c9e5aaaf))))))
(br 65
(br 141
(br 79
(k 6 5 9 0xfb0f1d222dcec504d3887142869222446428521a941ec8aa15c2fd1d24c87493245b15524350ad93043a4b61b27b0ea3d94ae958860b6445a22e97c9113e4711ea889ec1d622444f652a15c2b5)
(br 82
(k 7 5 10 0x1ec2153b2d22a549c311060ba4fe5548d1ed0a152e12aad51bc1ee1b339686ec84748e9909fc74a4e43493ba4fe9d738378429fdc2b50988b192d65d2356529d1c21c24f1c31521a3867ae93f83ab84435d35521aa5eb171191ba1f65aa91e2f92b85ac44789520fee942cec6abd6aaef)
(k 8 5 11 0x1729d04a9bd16991fa4462a6e822d157acf445bf4ea314348ef339843d4673da151ae10a1bd4990d97e8aac8deae9458d90fa389526c9154eba5ce3646c88a9ea754e87535c2be2f475aba41f5ea49cf56e892c8db248dd23d44ea0a1f4e2d908b116d93aba6aafd378ef1de4307ecc52ad91def50d92798aaf0af8bad4f6b11e2455720daa7488fd0da7e9df230da3a4ef1de792ec55622b73d1de3bcf2b13d87b1ea1ea6f9ca9cb96086f0df1522242a344c52d13d37abe2e7b5a8911bc4c48acf62eaf0e71faf5458ef3a622b109e13cde5aa353ad5)))
(br 161
(br 106
(k 7 5 15 0x7136ae45a52d9ca4612c379c62ab10b6378792bc1e46d14bd49e4b62a22c570369fb155792945dea4f0fe412e87c9253c52b749ae5b256af3888d0e990a950a9d04294a578b867a14af95b046b86ba965a1bd5e1bc3fbc4d22344525a3a98d0ab510a4082145b9d9eb0d5c85b2143749e2dac53a13c31a1488ac56a530855a8b5219470eab52973d09e0c19ca2a78d8c961bcc10eab59ecad5e7b)
(br 96
(k 6 5 10 0xd9222a5102468368fe3489fa746d0da431318b9fdeae952b3c789525c89ea149ea565b21f1124a98bd54a2142961a5cbd53eed)
(k 8 5 14 0x2761dad77abfc429db0d25215e1ad908cbfc768ed6cc355210d58b6452dfe10d3ee15a87a8e187bfd0d0869ed52d94c8b510d90b9c909ea5787513e7b0c615d3ea55ab842953aed07b8699e76b650b1107b13eb17a81ed3e24692b8562f51c3115484c656e15784f0ce8b13e1d5632b6c8678ff58b661a2146cc346c8d98694d720dd1ead93e8889ea445b26333ac53afd08b7a8fd15191a6499a95114287ecad5e116f50b191bf499902ed6c86d21421892c45f29f0f57e8f513e1135d27c945ab12227aa956a046ac5b2f507ad443ec55c23d54b7fad6522d43e56aa5152265b2495fa51cb15a834ad54aff0b5998cf94bd61a33c1fdce5aa95e2031b6492b9cdab10388d929bd49e495150eaf53fb3c4a4e27387898d21071679fd0a22ef5a5841224850f5949e21f2578a9c4b643cf51e32933a953ae9)))
(br 61
(k 8 5 14 0x7a8b16c8f57ebfc7a892cb56a57b545287aa956a2bd021ce24b3119db3670d93f6632b869192772b1ea2965667ba5e2494a7117adabc16491a533d4291757ad5ab6318216af5365fe14ef51d288ad5aa09177b555e2a474ad457a04768a54d4d90a562caccf74bc4494917a9355a863e6273cad5ed5b18f135478aa4789113d42c4d24adc2b56a99c376523a5e244488ad4444445d278ad4ce696a9111d2d97f8e912d27e63111d24b622a970857552e13b46a8f1354ceef7ae3c7fa2213c989d32b162ef6aabe677f)
(k 7 5 10 0xa93147385abfd3e67862b6533110b17a9b2385720fab14ebf43c4b918a9f7699ec117218c3be220ba3193deab14e84f1de8506931ac56ad506d5a8a94c899c4422622b5528a39d2b11da3b58216cf574a953a31496a22b112d909daa50d70538f6d2f552b041a444b5e2242ad5aa10ad51c24ccf176a641ab2b2d89d1de3550f9fbd6c61294eb5496a6a3547d7789d9fbd44e8ed5492d2d5c31199a94ae67))))
(br 145
(br 106
(br 72
(k 7 5 11 0x31c4c93c1324f2bccc1664e34a2c3798e292a387cabe7215f398a9bc5a9a5171b05ea249e0be75579ec15dae07a75182b94c8c715cb92d63608546ad4ce4141d46ecf50a1aea139c2f613498aad409e6b4ddc229ae13886bc558e1d5deaf3d90c235275a8b91ba279ed0a22c4c8c1339bcb97a87093c1d53a8d5088b09e7b5e88aa2c50b1dce53)
(k 8 5 13 0x15c145626f14e214a1988a12f450cc5de631421433177b1c7a8a109950cc5dec10b518e3bd5e45d6dc215d88ad498bf445c9c22cc72bdc3151e8e91378a8b57495c578c75a9ea7b42890ae4429ec42a9292a2c3b4f6ef131778f9319331ce590e91eac5163bd5e9d0e18a87d2844e91142cc5dec79c9d431dda3048aad4509e47c8bd1f29936abc4c67a853d8af45457a14ea28450b041d275428a160ad4ce42457ae41a50a17267a166275053931a69b56a6395e2bd15215313a9ec509824544c4ea9ea156a52450b04286629d3199ec62f4af10b310454c6b1579323a4ed4546785cabcb531a14ea8f0da10a6d5a99d172b2729087b58d2195898a9533609211428f11a6794d2b4e81c4792968d27d9ca590b3126ea3925b1cac95842cace24564ae95a88d03da6369579b41d64a792228510a888630ae7b57bb58ed7))
(br 126
(k 8 5 14 0x2645aa4ee924ad911e9396a0b94fd343ea65ea0ea9d29a1d47d5493af57488b09f98a54338af9c9339a83d9ea95b88f54d532ff11ab906f18ce20ea6f152459359998cce9d6cac44c858bd53a7488b0754e972532624fc6db2cf07510a99b653e2a2af0953a66ad94ca4e2743653b2b18e9c8d931cb995a6442a22445824dcc72e5b29f98bb423cf5588acc94aca7e22c91a68eaf544532564b944424a9fba4c22e53f99bd43fe66b15a895ae51107515e4a42a84112b942a222344450a5750a658e23c1d51e8b11e4acac25682ae50a237434aa655ee10d627295bfd3a4cc23cb9459ea18c7b95abdc24ac7fccc9c925678f92576131a75d226a19dff2b0854ec95b2bd)
(br 116
(k 8 5 11 0xc510aed1ce48490b9ca1768a57abfc39d321c2997a84fb9c9abd54b1b1da1f4495feed50842bb431a9a678679aa7ea57ab04588b1a698a0b18c9c490d25da1099abfc216329a89f84a2d7ad91ea3d47aa2d4e10a5ed441b6a28b4ce4a23439e2a1cf254688d9e9d44951a23c77a967ae126a4f46bcd50a1ac778f54f99cc293af636524f50e12634ba8c94738e7a6c5652b50b5338f51ae7ac547a8f58aca47a8f58a8f51eb159498d623d428e677a98d4a234d746c244b17a909162f58aa2d9e1ac43d171b0c23e47cd0e7221e8b6794c8789e4e5ea8484f4786cbfc84c941c4daf53398d7a9d)
(br 96
(k 7 5 11 0x20ad928213341aea6a77a943bca6366360a536a3c7abbc4651a265ead921b3c929ea5393302589f497f972f587829e4331958505eb0f2227f9677a9113fc3da72f5c784ccc4b3bd4c721eff2199d4a4847ab147f8f28d21e6387a8d950dc5fe850799298a31c8a9337a846cce4aff42a6490831d328598c153eed)
(br 136
(k 7 5 11 0x3b4d74844591b77c3c0f67d7084fa3dda3b6423bc1edeae11337a972ed87aa47aa4217aed87a7435d4a22a23492cb50ae1628792433304a9ecf21de7b548a515c43e967b42b84429ae27413365a4933aea16733176b1c2164a17a275f3256284c8f73176b642b86b18d4a45418d8a9f7397a267290e2bd062bd53ee711a1d57ae14787aa7c49652d908d2bb8426227deb5d8db5cf6b5)
(br 141
(k 8 5 11 0xb54dc5ac14578c773c5632244a911573b1c39d8e2f516b592b8416ae1245ce1157fa4e8b5eb743d8d7528dd4e90f09d2d496bd458524a6b522a16ab154b5d3ef50bd48818e7b6b8c59cc95c21febd1195a8ef31d4a67b862a09f5eb5c2a48d33c639ee4a234579ee32e18287b16ae710f549dea51ce9f7aa14879226b8e75e8a13e4dd10b052be4b4123672bb9e8e57dff156392d0e78ab742b32570c14878b16b9151233d12ab17086f27a6e95cb17783792487b751643c4890d3ef554898cb52524f0512d24bd5b299)
(k 8 5 11 0x13316a27e6657ac4cf14a22a9f5a88b13e9113eb57ab9c122cf428cf16a1a666b17a85894ab522a468dac773b740dadd29552284e71cec510a73a358e1c4751294b5aea51724265a7a9ce8d5ab842bc4cd4a8563899ac499a953a2746bccc7aa9443dfe4cdea82a7d52ed1298787ac54768f70f256d7368e70f72b48824612e727251e1e99bb53a266dd35c8abd48a8917c838c5632e10f615f293588936c256abd13d428f55e887bfdda122b99690f1da8f1db438a8e73e446bb4429f21ec5390b3176cb42bca1458e72843aa1462a45c31563835ea2ff33c63cb418ed776abc1af330ed9c9336b90dfe244349daa547bd5523d4dd0ed578cf7aa0476850cf6ed98b1db299)))))))
(br 153
(br 49
(br 106
(k 7 5 12 0x13131c23d9e9d18e3d4284f73157a14678a163bc4509da14258cc4a54e8f54943d5dea16099c3c56a2628557860bb49bbc51e16a76a3c4c46e9756a12182cc55e8511e4c4ff5abc4ea1c26ea628529af11fe284dd2e8f44293d788e12165a6917a4b5ba52885286629d077cc478bfd42c133cac4858e11138a94895a8c718e60cde721826733e4e242712545e99e43657370b54496d2d54a67cb50ad7)
(br 96
(k 7 5 10 0xb63d4cee92222351e0f29f11a0e2d752a3ee60f52828552b5c9f2db3c18b257f8ef314638a6852c8ff0c57fcac889257aaa4ce117639251c51f0f2be59d277a90f8899d4a1ea1faa1339ec38a943ca3450a420b6a19281c51e44543257a8508ff2699e4e4e42664a19cb6a198a153eed)
(br 136
(k 7 5 12 0x1093850a86a7cd713e3858a748589a61a670e96b85489f4290dda8f1c257d374f9ec4a5d2125869edb22a496b14fd0794293eb57087b08596b1c2164a4ab649d76cc47485494d3a12a4b61afd1d24790f4e94142af5b2cf1c2534465333d7687fba5390ff638a233d2547b5d09548968c7aeb844287131d1ed75a8a6bb53aa5)
(k 8 5 12 0x76cc4284f2232e11313a86bcf54aed42b1c12934b75fe14d3d1c2435da7b2b876876b84f67f86ba967a8563aa42057a4c47aa04988989d6d2c776b642d436aa54a6793113acf2125888567a05b22c42e5b2bd1621099ead57b0f1b21c56a0ff84af463a950a06734a947fa15529f6e89d13ed913a55663390af5e8c752a143d8b11ea7fa7dba27a853d54aa976a3c6286ccac86ac5520ff70cad6a3644e9353fd6abd448a90f57fad44a5eab11627fbb662494b12f43a90d3d5629d18aa967892cac7a8852364b2926af114f0d1257aaa4388b0bb4f533a754ae909399dba5e9272f435ca6cf868b12e43756219caf5ec342d5ba70cdc868856e8cf6ba3cba17250898b75ea4c4dd2356a57b849393a5a99ebd7f847b649d1ec4e8bd7fba4928751ed5e1b2674ecc5dafd))))
(br 41
(br 103
(k 7 5 11 0xef1ae4fa84408d73c8ff1d28111a23d3e6107aa34e211e9f30ce44d53274bc5161c4a0c44458ef495113aae41d25f495eaa142b6447886a323f692e98b8d53d5de07592ba41750a444eab9878e920413a2dae9d212708415fb09969053854231462a844c8dd3d9d285ac9090e22750d3ab5e6a1af0d31622a9)
(k 8 5 12 0xf11b4a12a419d0a1ba50a143a8fd3b4da0fd2ea45baa94cb84305420ff4cb0460886b507f60ae50a182a178b540ea435a9020d577ad5babd14221476aa47fad5c21297495d889bab55e8354e19fad4a916215dc23856a7f111708b56ab1cea1fe8d1e24dcdd4289bcfcc150b540d59f9756abd489ec548549d5322a4ed428ed262b5222a6888ad4ed98b6454876aa67a216220ef548ff2a5c276cc71e4312d7a9319285acb62276b1cf61daa92621d481b490d93b644898e1d56a548ff3b50a8f16a0fb27549c2fd6e8812349387fa647b50a15829f))
(br 61
(br 87
(k 6 5 9 0x4c64a829d58eed11e2d4b223cea4dcc51de75a6ac49587acd51194a1abd142534949299cda44c5dea5898976733d489253bc76d34778eda6a14ead5)
(k 8 5 14 0x31c74877bd5521baff6cac47f9d2e118e272f5548f5365d21b4f122e6160bb449478ba56abd1de142c19c895af47aa85e2d526a1eaa922e98b047a89cbd55299092bd55222ef560a95da2731b1feb531dc23048ba84709313c656b56a8611eaf15ecf4428245aa5d6081450a509746cbfd52cf0709b30f9f870c3d8e212d91c33f1c33717a256624c5da70d9d3f110c53d59e4dd17768a53fc5ab8428ea95897a252dd18e376c73170bd636182f50cf42854ac4cf7a8f55eb743d66ad90f51b30d3fcc74c97aed1524c4c74cb864a0a97aac48d92b7fb646e9523d5fee10d998bb5fa18f310256624c66f0f5a93954b8476a1a2f4869db3192b66223d44a4ce3bcf113977bd542c117a428dd4adc217b2b78ad5ab8f))
(br 79
(k 7 5 11 0x2a47f952890a9365fedd0c71baa93390521a7a8bd78b6467aa63699075678d917b256e9113763233c3a8754b64af56b81d5b2c714a6eaa5da8f057152386626ea1afd0ff7096a435316cc44ce374d7262ed26f1119e2f5196e9b20a13ab65db25478e12524dd52a509baa5c3311c20e1b9cc66e263116cb3e3685050974ce29426e573c44c4f5869e3057699d0a17c4288f8bbb4f2c1)
(k 8 5 12 0xb50c150ce460a145ab841ea6eaa4ce1ea6eaa6364e4f115eff6a8549d52b1aec715e608dd54a3c608dd5499dda990b5708c12c859d8ee16b85a8b4bd552e13a86bb548bb043b5aea9478f11e2d5142888c2252d511174b850a355e2b509ea164a3fc92ba5ea31d3942622a90f124aed639dec133a9445d1e2367f8ff444ea89232948ff384e277a94849099eb746a8ff4487488f92ca477c6d4a3d5bb5d0f5212d56e91b52bc56a1faff0ed47ae48dbbc446133f10992b75b2bd1ae35cc13f90d14237532910fed71d277b042345c9c49917d16d98d89929435d4a570da256d75291ac108d122752bb651ecf)))))
(br 49
(br 66
(br 82
(k 8 5 16 0x3c4369e34b19e495d23fd172772b76b04768dd3a4b633de29d1aa4a4b9b186ecc42dc952943470c5ea20e921c96ba3865a3fc4a53d2dd44748e1b1c24d51c26acb6ea2129f0d5aea5ad7af86b9aae11fe358e2e9368b978ad46e91923299133117089ec44309514b49cc5e7b257689ccb5aac70e92129d5e8b9434389ba5cd84769aac79d86a9a4d7222a91dac1218e935c76a744364ac11aa78cd45c9258790f60a64b721)
(k 8 5 15 0x7abfc63cf49cc446c8e92632b5aa3421ad97f98e0ff88b15129f0f54ac7fb047ac543d61e3fc8d6ca8404f63cf49aaf4c8e94451512560a2af524a2267aff0f58a892bd521609251eac110d92cc5b2a14fbb4225497e8a9768c52244acc62215eff1dac715e1348963c45322563fc790d662b546b84928ff5a888ad4af1fe848fd213115aa269a212252e195abc232ff2131170ad62abd18215e4d08938cacea12d88c5476a23216bb541e30f21e9d20a7488192b65423f482cd44e5b287c44d70eaff05064aff7eb8552cf0495fe70c3d322126aaf56a23c8d33c54a1a60bb45a8a94c982235faff4fb748a9821b2cf1b2bd18e9922a33d159cc445ab54eab9))
(br 106
(k 7 5 10 0x60ae43b65b1507b5a94ef11da172709b498bf4368a18ab1c9d9c8f52621ed5e27a7b1fe695acade27506d4b4c1212c72d64a1f4711bccf90899254c1052c94da494f22421ee4ac51eb1e7231c45d9c63d7457457bb4533115f050f22958e5acb62ad7)
(br 96
(k 6 5 10 0xa116a4a89ccad1ad92624948bbd61e29c4d52587bfcb9958671fe892353eed1ae415ea2a49fa586ca3486cf0679b64a3c4a124af57489f038b1d3e2651787c9450cac1d30f9dc85daa5)
(br 126
(k 8 5 13 0xff0fa8f2e47f8b14792b5c9845c8c55088b1c2a1469150a192a2ae1172ed4cb1c748a14442686f446961ecc349235c21eb0d5882db850d22a44bfd7ab50449f475a48d91ec3fd43157691112d7a9b47ab743aa2aed4c8d93d42d64a6ea3d6207d47a2d9e3647fc54448dd3e889a4b849898a364eacf1ba7a8c547ac44a84abd62a4343fdeae16ea66e6a90ea364768ed9685499d096c9b56222a9ca56ff28e95a42e9212d95ea741d5da1aee107592bb62a21a7fcac63a1a9ed8cf6af)
(br 116
(k 7 5 11 0x868897fad486aa422cea42476a2cce9d08b548a8a34a95a88aad6522921a7896a3c61e14b390a99cc945782257a9d2a64b0f12587ad5fea70bd6c96a1b2ed95814a5b9ca74a9057ce53a54c3c43ebab59286cce42756b15948cf0697aa945796a7aaf5e271)
(k 8 5 14 0x284739471db174254a6d18a21f155eabc529ba7c9120e29f1ce3da5829a0a7ab9c58b74464f5528e746b84c21c41b4e23ab8458b762ab519e45458c3dba43c29513211ea1c562119a3af45b52c541b57a51ec6294af2f6b73976a745886d162f56e869174529b5c22244e89d87ac422e6d7aa95daa90b57c9da1ba751f23aa75622759e2129d13a3d5eb649083691787bb62a3748795eed1da3b4c5969e58e11eb112aed15ebd0bd3b55e3d6c836a1b2d1daaf1ae1b4ff87bd4479dad954a643a9b22c55e33c2264ac50ed62a955233c43cb6ed08d4499ed94e88ab8444b6414a75928891eb1538b5d6a0e2a913eb52bc578791316294aa963898c34262c54fb856a31c54b14af6cd2cf60eac7162578af1eb643658a3650f3e87aa7dda18eed8a90f0f6c752aa53311))))))
(br 79
(k 8 5 13 0x1c2a10ea9918a6e8dd4ca443e8c5408b92051a17a62bf41eae93f692cf308bd0bd92b74508994687fbf4c2f948b64468d925522c11ce639824a45ec95ba24af91ae7faf48892d44662e12424690d82892bfd7a222c718aff70d749e384e90ff748d9479d4c121a26270c9447d24c7739ecc20e2b10ea3f562dd24a3e5fa4a4b988b843e5223e87d94a1ae98aad4388478e163d24f60c74ee4a7b628ed33c6399e710e187916dd3e8e11ec33ca798b148abd42e62aed3aaa47f87096a7f925ce1b261278e763816dfe1195abfcc22549921274ad43aaa622e18a98221b211c2fd242c110224abd88b659e0816c84f639ec16cc79288d7f9111b2a198b05da33c3a95c8693d638ed6ca64524d992b04133257fbf5ba85)
(k 8 5 14 0x2e47f9ec5ccfc8b0e96cb9c4e62e3145cb758e1ec8a94ec514edd0c74a82449a22ceb1b7a91b11b8bc942bc3dbaa97081fed76c9527b1ea21af554c5c8b10f2a4f6384b92bb1dda9907f548d94551639c74a7436a7ed99c8f90ff5a9edaeb10c75089d26245ad50a3a4ff3d422a5750b1e7211158ad44e8e15a9bc8b1423db1dae1bce71e23c5ce428e72151ab522e3149e3051aa10858b96a73ae522d50e96a8d7888e13f50f9f894bc41b4eb15458e93c42e47e9e2f93a902354db151d28d8ce574e93b1ba8b1233f6caf46c8852a4863a4e11d29d8b83d572d90f57493511198df5b27f458c107ab64375e2a93d93c0ea5cb646cb76624946cae5ea7f11a102e9152993fa2e1e1521bd3b6324a1fdd249446c15b23147554a2daecf)))))))
(br 107
(br 90
(br 106
(br 145
(k 8 5 12 0xa5a3cff2220f311ac91194d74378b11ac34d749e54d248a91a7f84793db183aa3c1ad227b21c5434a155f2b11a0df49a592d0a79e87b3ad7623311524a4a992b9418c3b8f4b61c23851a5708d20cee959be5e0e216cee5710c9985b4cc9ec9cae630ee152779a8bd9587717b2b38cbd1e2a414f3d90a15fee9222284852a5c2224830e988a151a067589f42bd627925a88a241d4898285ed752d88a1457a9a224e9a895f256b6ac693153182c506a91111e96c4dcce20a88d8d4b9793cdeef)
(k 8 5 13 0x8902d8db25a58c70ae15cdb259ba3c3a6be7f11645696ff1fe16e566f2ba7291159e624842bcdf150ba85828af10e2a4eeb129a29552e59698c428852b92d3a4ef1df31448871de43cdd824dc4bd4a4466e570a19b8efa5877cdd521df3d4450a87218ef2a444a147f886c454a215823fcef98cdcc7330af3782be523a9dcf614ae11de87105579ec5be864365e438af3dca415e6f2c83a65f295287915f2960898cb488a851215f4b1312755f633dd749e4342c65b110ce7726221e5a50a2425f0d3893d88877099c962286d5e5aa5548ff3041df2d88a1aa5075579ed0a48452c9f6758c4594a4943fcb4da2235d94cc44f43a9dcdee91694466e4b49693788a967a21c4be8f05b1bbe2a83))
(br 94
(br 145
(k 7 5 11 0x43a24222897accc49dea60927748754146b92ca4848ef609d219c4795f4b3da743b9152da857788ca155e1d2751d28906b4a5c24a5497ac549495da48f574c9d1e1ea770ee25e6d8aa3c9788523cc6af3d842a4ed924e49692e922a428389acb68f4fc6c494d98c8f51198dc951e3d5824d49ad2dd2ff)
(k 8 5 10 0x364215b28b182305058aca443dea2bc1ed829fae89bc64f58a8d91b31915e2961ee942c6c4489a889aec45373086cc449bc24a89b260c650a4dd5d15d4a512f58abfc214fe4dc9e1fe4f2151223c3398c8790f7fcac1a4b69f609473f494c443fe323febb1b09fb392921f254dcae2568f3689d4a49bd1c9492944c4692f58a94c214ea3a48526e752b8ff26e8f31893bf65677838c4494ba49bc9c9aa1a364a8c3e4a3669a8521e434e9a5892c3c92bfd0d4290d4a27c43529a598419e6f2712b7f91b3fe4a52ca5a6ed986a158333))
(br 112
(br 145
(k 8 5 12 0x12b213490f27b07abbe7a4315e38a5ab125aa5109429573d7064647aca54a6d12d2d8f5a58f53083ac24424a25342a347f8ef3fcb19de675485b46ab452dea45652e922a16c1eca992c3caf22ab1a3e521d48d13d1de5b30a1c53a2a5665a8515e496c650d2d989ed8f111de1dcafae94718b67232ef8a87d54925455d21ec3bdeb4b0f682905a886707b3cd665a8546894a96495198a8ef02bc94ee6d54a3c3d5523be2ae90b3d5e2a495157492d22b2522a7554a154b1b)
(k 8 5 12 0x214438f50eaff465d22a48d47843a5b1111a36bfc7f9694b623373dcc48888f378429113eb147f875478f75d9b8ae9f46d21288b150e0e23ea3d631509e2a4ee748710b7252ba9ec44851d4ae4dcae8a14787542c6442aa41ff5792892c6e1ee936a942964966f5d2790a13c52e4ae911e495fe852c43fc9e4dc43e22c721e9b93eba31d2d2b349a59ee62232c72232121f2b25e2832547ac44589bc444650aff218f69f8a94c22225b1142a7e3627c9b9193ea15fe4647f8877a91b1518dd1c878aba4da2a4249531b1ea046ac6bb257f87ad2c3e83b9c53b159482ccc44294b54c945093e28633158dba54a1fe3f53f4b15e444ff222af4fc6c186623d4af11afd4e8af0f29f8dd8cf6832967a8f531c575d2ff428ff588f51d2a902a6baf57fa150e4947506b7a92d8cc6c95a528d816331aebfd1b92ba54b33))
(br 88
(k 8 5 13 0xf515faebfc30c341f53e3949b9152bce2f5319290f59baa6663949484eca4e24bc98bbe9af5918e50f530a3427e968a94c9d88da694b94a1b332123955e15e797a94d96882d747a9851a2bb2921315282534ec8e4a2bc87c6c0c5b3c569a2be5b3704569b499b94c3d52521b3752cccae83be2a5b13777c6e9a0afa6bd6532388a3c0de83928a90f511b2552ca416d1a494a887d8ad265323478418f54d6968d24a3d498a4a16d0f434192b99d75fe08394830cc4b3ca4f6f50f61dcd952c2d24268f63279ec3d90e93a95061b32991c943bd065ac286ce59d4a832372394c553a5747f0773dabc528f69f2362943bcec94c565f73296a6cce1ae9)
(k 7 5 12 0x43ce524a2a65243e564dd2515f44c46baf525244889aec5494a2244494bd49bc34889297aa1a573892943e4a0e2891118798261125879119baa443d25749b28531ccc7a91b21e6ca16223d44ecf59791921f25a187799889a593c3687733aa444889319332670d3aa15d2831ca5746cd041c637297a829e52f526a850f5a6aa5d323)))))
(br 96
(br 130
(k 7 5 12 0x2b48d12ad910a31d15508c726f27235b2a515a25e9f10aa54188ccf4508ab9ea6d06d10a5b50ab51e49637599189ba8494cac4a8832354ad906d9bbd686cf26e06d39cde120cf237784ee873548c8ca4c94bbd1abd1237787f1299ea46ef035cc5ea6f5392b24b091324ac8394b943c87327b4b3dbbd5ed5)
(br 80
(k 8 5 12 0x729ea253678acdc74c9462849e6a92b64639256cc8c94a2b195688509d9b64ac50ef23e1e63c554af92220d3337c98a106f98a83ecdc2468f56c94990fa8d729ea3fc7f88511a6f8d842c8c929119b90d1e6d057369067f52b3c0da91d1c48cd21b54b1b929292670913a1fc2766a739984e99e472524715778a391b3d8734fc8c2732392bbc4d6221cd114c8ae92739cd6120fe9f12639932506672b0ba19e46ef9ccddeabd1ea3d41fd4b157789920c9298c224c6c7a189d4452749898a535d2233d095ce5ea510f588a16660bda4a4b111de4c8889f48d67b944f4294cf2f6ba5b8889d98bd646d5)
(k 7 5 9 0x6ca946291152be41f2ad7f8f53f495ab502233150d910a6352b3d070f12a3a64a4d442c963249499c648c84294e4624b091cb1939b3c256ce92839cd5258c8438ef21cce5387af55a3e4949257cc44396227cc3c3e622395b2434f949c654a8d)))
(br 94
(k 7 5 12 0x19e9918aad13e8699e8b2229aa323fe4621af921282c8d3e850f63e42788777c8ca6434f50517ac947a887a470992ba5629d0753f916438369fcf643d193a537213257c92510f92bd59e22c571aa21f2574b3e6623620c3c19ddee93548789a9588f09a92c3ec67b39884c941765ad51aa5243d64a6d47896b55df15498628da399ec455da1df397aa13251ea4264ae905b484ee09e7b33b5646a1)
(br 99
(k 8 5 12 0x111112f5262fd1253a9ca6292b1523d8ad3b8a71ed5f2518af976a649787b07b0f68508e734ca4c4a8a5a363174992bb5324b496d7451ce72b0753dbbdab23578579ec398af6a8ed4fc8d5b0512d1f24fa1f39318911844f90f0d991bfc9f7c923354f67356a3448d25568630e605736c8dca99043a15ea4dc9594944a1c937eaa5c24b47293a4cc8c7e88abe4ea631f248e2a43ab4a5a66445154ce6e1cc750ea8949aa5aa3e4454ff36c8d4aa1)
(br 98
(k 8 5 12 0x2b408d91b84234ee48e564ac39a6b1b8cb3d5a9100ff39cdd42857cb6410ead7094a9d07b3f55a215061f2fd0e6ad0fd399ec90a0a25a4ceba8570c6d4223679236a104ae46a170ab49b8e6434fd419ed9e25aa125a3d8f28f58abc485da08976a3d62214485da0f53b49e8cbfd4a99418fd20c56b3d42a91097088a88aa2d060c6cf9992113a8aa42771ea2462a90cae4608541a562224ad22e1919ee5aaf08abf47ecb50ea95084a9cc7b12a8322a9125a909150de3d9ce56790f624e9184bd60ad5)
(k 7 5 14 0x26472ab66ea11cc0dae529a0c40874b64f64152a14220506434ea7b7292d12f454733b88ac8e57056aabca922a1751a0e23d4786f0f591ba4919234cdaa1253546d1ca485ab39454b7231aa12792ab4d59bcce56a12987703d647253b8478f543ce27774a34e60f62c67b3bc9450ecf150ef29c8c14d424bd43ab93386c641de5b8a8af14e4696b55069d))))))
(br 103
(br 65
(br 96
(k 8 5 11 0x1a42e86cc1437a1ef144a040c58c89578a05d32f18a4dcf5729191cb058683ec3de23c5aa7b0f68a9356c9ca3bc848e594a364613ad911594ba61e36440c26323be0aad08121a8d1024351a21486a360a536cae46c9ea1d25cc3c429e29d1b6c645c34cc48ace46c9723660b633f8f11057a9c48282bba4e2852c66d2189d887abcac9d81fd3a9fc3dea0fef107f4ea143fa84139a0a761ef595ba4b1bbe5ea5)
(br 92
(k 6 5 9 0x2148a88573b5422ad521423ab5c32f1ce038bfd0add7e897a86f90eeb125a7eb84e756a743f50a4950d11a8507fa19194b48ca5b4386ab4a6d9)
(br 88
(br 78
(k 8 5 13 0x6cb74aea725664a2768b1fe2a739158c96f39c8ac64e2e90e72e8dd8a8631752d1eadd27b546e8a13d4aa96fae9fb431153bcee2dc8c77931a1a1b190fe77923233153bcee71748f51ea790be4dc9e5d0e2dd6a83d11543cba7f56cbc6e83aa841f50e5b0e13663273568d914317dea9287d50e2aa121a4262b1974896bd41e52b96a42394e99c87f0fa8b8aa85aa531d28c9c21dcd9356621d30f1d2fd365ea1b29cbf470b943ba6e778e9aebd425a408ba4950b566628650b947a96fa1ba44adaaddb19331ab2d1fa4cc3bd0dd30f4655e7b)
(k 7 5 10 0xd538421ee940bd4749111d281869fe3fcfd142d5bf87ebd47fa194c72895c3c98c643e9c5d21e4368e72ece438c55aa21ae907182b565e18ae90ea43d0536b9422b2b82b54f6af24a0feff246f574932434749f4468511b5d25f2127aa561cec6bf8753d4ff13e73a19fca612b36b94f6d9))
(k 7 5 10 0x3fc39a744643ba74f1408f10a137ce47e8f12549e242f13a975aa0ee754284eab48c9e2e906d3f4959249e256488abbd6464978885242f13ab565e1ea275173690524ad51e24d5ab1748d2c9592b8aa4211534b560a09f2b040c55216aba5e363109929119691122269728acb560a275113950d8ccccf6af))))
(br 145
(br 86
(k 8 5 14 0x24e992344adfe1dd2b0bd235fb435c8424eebd48b641c4439ad0a1cb4923c429b2873c8570f23bcda8f50b04438d9738e73043be0a6aae4f23943c8e53bd0ec150aa42b848cdc9b83a9a6128f2f8c51ce4ae628f29895b64929256c86112934d55ba25ea136657090f22045bdba4cdb27930895b9c3b8993cb75533121b1c9391908f36b7531639824bc4ca45b231c275ba8f15d4fd3ae10c79c93948cc46613a275bb3f10298b1c6ca622f5ba9f29850a75de2744bd423553add135978ac943254d50ad908f0855094d3ae11ba609b23a4b91d36f47831dbaa112242b665f319596c50875638d9218d91426c98f1ba1870c6cc71b2431c2364c78dd0e321c2a195abc9f8e93c87eba47fb948ca62d9468c71b31927ee125a27db3316e8e11ca395b28d05727cc7a18c723a3618e852f51edd9b9de73)
(br 149
(k 8 5 12 0xe70b177a747a93ae50c750aa46e86e8af50c55c2365ea1ca15ea1143638ab848a9b22855ef592a643c5ce1fee52a47a85b0daa18aa75624242da1205f29a349296dea9d5eba43a86d564ff2128a8da39c97a13152d890a849e9d589721228b0c531cf28522a18a8b98b9c2fa855224215275508bd2843a97a6378cbd5ed50d94685eba44d57a6ad26124143bde26aa85ea355051352f5d22f46f6cc243557235427bbd422bcdef5b189f20a275ea6aae474905575357884750857b56622e42f61ef108ea17acbc788729b5421426d315ea3c478bd5723c4495d30906b1b542f55ea3cb6c1)
(br 119
(k 6 5 8 0xe9054ac5ba9f11b35497c1572911225c846b94478e54ea8562e11b20dd47b9492a75620a147a457a27c5653f0513e2732517a4347a8582f5)
(k 8 5 14 0x27682a11722a4d27eb746ec6442872a95821357eb6439516a158852a74116a192c3d7ae91fa8c8b1749153f4272a1629faaf1424caa422a9d58ba61e232af4881b58ea12a47eac51972b848288d7e92d25afd6e85c8af7e8a154b84d924a7eba43847fa2d723c532dd87857b8492ba4638e948522d50b146bf673310b96c8a157949285820b96c982431b272abe9617260cfc60a7c14d3a3c5828f3986c89d8783f51eff4a5cab101d51ae94eaf4788479553a6cae516f50e18a8d5364548d53f58ee1928e711eb936497abdea2851b142a91ce45636365fa2a5aab91ba3f5b2bd22a23dea4667f394885ec24f50a192899305ead922a142a915299928b9152b17eb753e3fc45abc508a9708fd0997ebfdba2bca18e6991ba7e93a8f7aac4285fe0faa17ab05cb37))))
(br 153
(br 110
(k 8 5 13 0x27c465330f15fa18ff1fe8d20a81489593643bbe4428f26ca04364a99ba7d1e234a188546a449f7e8853c5326aae43e61e4944a8e69923c87a75b21317ec3d520a145bd422c3fa75ea8f1ff1b0ff25b37ac88f287417abf5cab10a54c88f488a514b1b0a528c950abd0ff2e52728650d72856c91963884973375489d262c7050cad3b2718e14396b1d021fcc77fa14286125caa4a61ec8d8c73dcdc708ff9b8ff4b4d923d0c1b2ffa18d912d9b9fec73d8a945e37310696386954885075199a484a32d9529250bd92cdd3f7fa3ce6ad)
(br 80
(br 41
(k 7 5 10 0x74c3c548f53fdca1c2e5b38ad2387a9c2c73fe1f250d924a3565a9d588e95e8ff608d910956cb48e3d4366723958274d246c9c25e8e154c961f2b18e2f4ea0ead51aab170886bfdb224e7fb043867213ad593ac5cb37)
(k 8 5 13 0x78c3472c641b5826acac39632988bd1c272c669e3a46ca0478c3e57490856c8e18c8ad394859691b1b305119304db2b2d86ac145e8e1569ab43a58e11ca70b1d2b87c946c97a17582364bd06d52905232e5788e56ab0696ef1623d86cac51e31454b86362a42c51b1ea8f152309ed3e4350ae5888c7152e1364889024951193b955a10aaf0f688aa488a4ee56a87abbc7ac440a277a14da50636a560cdc6a84dcead554846dc2852224ae5ad51caa962847b94395d2395aaaf0e93a9ea1d5aa1ddca9d588f51eaef1ea3aba57a1ec7a8a56cc3c528bd77a7c364d53d97a911fe2bd521b51b52b958263))
(k 8 5 12 0x4ec1c5eb2b21a7acdc4d50a6c89bc6d4abd0f54e8a5215b2b91fa1ec4eac4275fab97a896bd5b20af4a89595b15d230488ab4274f695ac5ca384fd1ea7284aae5b2c117238486cde562c5cad5063c25dead82834b9460c1495b542eae5e2791ca878869d282b950f4291913795c15b2212d95e87a9c47f9d41d31b87b943a846e86e987a756218305105428fd4eb847a94af121a8290d42839a1e48c1582434ff7eb65723946c98421f356cb04749358c8d91dcf6910fd6c8c1728e582a144d5b21d30f0e56cbfd0a532323fc2951eef638e546582232a56c9cd5a8d)))
(br 161
(br 57
(k 8 5 13 0xf124ad517254c34435533f1ea2e61ac720a7a97218e853649d928b91fc771e863a1454ba4eb0f15e21aa4b15520e99aaf5b29f15a4dd5e72848cfc4355223d3a8784962e9923dcab121a9fa1e41522b9738a5242d5276294af3d4fec12e5e26f10f7f8e560873c358e21ec521e1353e7b5790f13b191aa3555e43d3ae713ad912d7ab95620c140a549d087c450a7509173b5572364e94155a791b24edca5e8479d487b643a61e21e7745b95622646cbf4751823f482b05b29f232915c8e9232495fe9db94908a521aff8cb655a8d0a5429fa214f21b252a1499132751177386f2ea36910a5478d97ea7d721526c9ec6ca643c8a53f5b29f08b21ad97f86ca3c29bf5eae55890f052a7e77255e8a9052a3e76c714a1fa8acc494bfca563a14bd122232c77f91952b655add)
(br 41
(k 8 5 12 0x2e42e61e43ce537aa48886f2c8b172a746e93a1bae76c8d96089d22a6cac5ea0d523e1a435b2e71ce6c875365eadd5c9fc738e78891170879222e71f2dd568f53c47ab9c3a9297a855e4afd40b7572c703754273cc4fe18a42a846c8d9509fd3e21486aa454b842e55a26a6cab4e58c9e45c8fd1b3352526cbfd5add0ea35622445c2434d922a45502dd0feff56a858f1b0c131d4211aad4a8c72b5723d43d5cac107fb74feb918e728c75691c468e11c2a163c6e6e1b24ac95a35fec10f298b1c7a88cb75b2bd0f2608f10b295a15b2b987856ae44288517292c44dd98b642e44fc843a53e4155a2b4eb351721d5aa62c46624151170aa5ce4306c9e3393a8508f547ac5ca1b2bd1320dd43a14f23f446d0ad946ae61e8b)
(k 8 5 13 0x35487a9473c443761eff09f1ff156eb843c5d21a53713952622c773842bc472a85fec508f508e91428f7a847bd5b21e46ab9c7ea1edd06ea3c6eb565a73b85521c43d1eae51426c8e57086ab75ea8b4eac4285d26c83a5e28b7aaf4468916e86eaa4245ba1b51ac70de8b478dd0eae76a9111b2f11b32b08146db21ff1b46a450ab906cc3dfa43dd24acf16a8e9122d5509052b62864a26ae74a8bd38ba4445ce78870c14e948b544f9aa27dc22e4e93c90d10d62d6d42858d85902f42a7c7089f8892113a916a8d920562a109f1ea299b8e2793dabc284296363f42f51b257fc3c3d51587bc5d2254b914a43dfe8d07d1b54aa16c92521f2b0a152bd5cac1)))
(k 6 5 8 0xb6b945c90d2e4d2244f6e718257891988af2e4e586bc41b26f11e98c6d7224a8f7288ba3c9a9b33156b745c8de4c498c5521479312f4b98d89a9219fa3e0a49421921568bd92a3c989255ec6dbaef)))))
(br 99
(br 106
(br 145
(br 152
(k 7 5 10 0x2d46095a2b532ed0ed9c8e6e70153515765f37aa89313749cbe8edd16a2a64241482a843e56a8d0a9508755ad54498f64c846c845496a9382d1d222bc8d0c18d952a19cbbc265164bc78a64b63bc39e721cf51b3bfcb2cbe7a1269eabc57b9c77a5e1de7d25aa51ec9eb527a56dfaa1b4815a733d909a1bfc9cbbc5a9421e30549cbd1b2b)
(k 8 5 11 0x2bc7c8a49ceed9c856a6456ce5cb432722b64249410cce31497dccada6c84ea4e4fd29239d49ae873b14ada6c85332b115a388aad42855ea9292225f28aa44235f33912a5096ae59284ea846e91150aa42143965a88d2d1a44525121444d34911eaf49ad5de2b2565293692f21692b513a3fc8f286d2524750754c9e47fa867aa90da133152a4ea398b523d2620a792c682ad4f6af95b84aa848ad45aa342352623ceedd0755695d25439d0d5ee79288f2bc47a4c4b56a2d482abde3690b5708b549a365709))
(br 73
(k 8 5 13 0x1fc928b52a662e715278ce43fd6a2bde22bc549c5ce4f4990ba349152795253bfc174ea7f6ea4452d4e39ca5ad64ae5042ad4a93d884854cc61ab58a88aa8478b04508793c55e759c8a9034cc5bab50e10699890970b756a7f1ce788f94550d5aabd23370da438a516a50b85ca3c444ad4b645457ce44e5ea5095e1f32511b48cc56b339bbbc578c18292f3fc479feb507960abde229b0515f4308f29de28280fa9960bc55e1fee51de3bc3eb7496851c23be0a3bdbb1522a7f8dd29315848579d490d346e91b2f98bc56b732d8709d42a5425aa1c671ea1d6121c284ad50e5b1528690d182a11c2b543cce6e4c4989eaa91e243552ff1633c8479b6628aabdcf2b)
(br 153
(k 7 5 10 0x72ad4f10a7488a156b749d85ad54394c6306daa19291b1ba7b98bbc568855a9e20ff50ab5ba3fe56471ca4e5e20af70c956a3d4ff2b5ba183594c45a8dd7a9393948750c95df4b0ea7895a2a4ad6e870a1470c456a2d454bbc7795f4721898ad45a85acc45a9ed5f5f31895c14ad15a8d014c6795b05ea15b6d98a841fdca444f93a8f1848ad98ad50f37)
(k 8 5 12 0x4ac2b96c52876a251e4c55ee722a488af385ca1227298e6e0af3da449fcac7f87f8ff15e7b9298c9ee55a8af10e5b122468af94bd5e22842e8a1565ff3d0855a8b52b8990a19792f9ea3cff31a441d5420b687849fe22a8115d2d22aff9e84b48f3d05b25b3d988a17f95ce6ad6e9091e24385d444ea5309948aa4368ea6e87584ab43c462aa48639dbc788f1849095a8754243b4eaf5548a1399fc7a854b76561ce4aff0f23c5ca1e4e62b44b5da990ea5696a7b98abdcf43))))
(br 115
(br 161
(br 86
(k 7 5 8 0x12d889fe851090d33188ad44265276b74409253c5da0f2d912aa988872ca472ce472bc5fe9908dce64a14add24b392ba9cc6e3254492c44495fe3fdb2ed25a545daf19883a9842a652dd0dd3a96e1323)
(br 136
(k 7 5 11 0x3952325418d0a9f0364f275768285128cb85ca99075769ea4c8f542ae47689ccc61a27c9cca5eaa90ea0f64698886b946911a8915d98a5228f318684f94c3fd2e4a6113186aa4f64849686946c3c3d492c34f69f42ad43a93210f36a3ce643d0a26e214ea695a8ed3d4989730d13786ad552a5)
(k 8 5 13 0xed173192722e4a96e94af5232374295bb317ac3c70844aa5da3d45121ab5298ff4347fae51a48c9527aa912d4c5c286ad470ae44a5ea2a51e2d5fedd4990f1ea27dc2394989d42da7ebe7fa4d4a850c53944a8e55ca1443cff6eaa6321da52cc61a990a23d495498e14a56a384dd2357243c2e4ea7f93e93528729416e931204396929fb7ca427dba1b5cae11319ca1e3944f96c4f91a73b7bb439439bb4ea3b53aaf212424b7ca51a2446ec3c8570ad47087543c873687f5aa951e1ba910ff86a147f83fbfc70cb5123fdbae512d1199c9b491a85ca3fc4e4f2751fe0f275989cc1ecf28576abd3325)))
(k 7 5 12 0xf11e28d115988f2b52222bc28c56368508aad51e2a28aa3e1a08f5ac5623470aebd48d972ed9883695f1b1222e4af4c91547cc61b390ed9c876c6c3c4791ecb976ce53e4943d88f11f734995d4cbb55e0e588a3c72872d764aaf708b516a6d2bc4fc442750e0da579848ab74eaad84c8c728ed988af15e7315e99139768af21e8f70c8e4b2b))
(br 112
(br 90
(br 126
(k 7 5 9 0xf921c2bd3e52c9795f373dc442969f0876ec3e6223454a130f92bfc7f90f3fd113a8256629bc453e532222b888a1c96a565746c8c5784796d3e495ca11ba491b15f153ad1e6e13e5c8ce23e2a5b22b3711e9688f2127b57c8e5693)
(k 8 5 12 0x8d11a9f0b98a9d43688d2e86d27a75528c44a51a37537a394b190ba5311595836cac852324fc54b622b191fc8a96e6e1cb1913f37a5a4c2a28523692578e51ca8d628af0a5124c68514cea3948a9cb1949c8c4f94a1423d9b48d919250f992c54495158ca7c77b9526233253bc7f8ef488ff0f682be477c8e1e6326e1291ea326387a948791a528a59b87a9847ad0ca69f11e4566e2bc57cdcef4885b1417ca2a092d051af9b8cdd3e9342c6c4588d21c7527e5e39525092d754a4f8c818d1a96c3c4654a9f4284952dae84aca49687152c64aec969691b943d5154e8692a4295eb1bae9094665b0f3d9151d4728e54e9153aa3c13dca93778a513e931cb2321e4fc544cc4fd4a9f96a14879ca8c84ce5b0f989ee6f11))
(k 8 5 11 0x1f4e53b439bf4888929b5fa1b5337a8fd22236a3d728714323dfa5487e9da7b4c54e4b58a9925a10a9512b52e6299578428fd49c8d724944cccc9592b36a4c0774cc961e214578af92a4c9995c8d53050f61fe48a64c606d3c93a8f21e24b239c89f39bf446ca54b60a151958e70f7ea15728d2224ddfa0c675444040c8cea579286d47b953224cf52221eb1143a149b8754489295e46222854f87549bf552a128687890a2a7527d1e2244ee1e4ac1d6870f42c55322865721c9f7e84f944499b4429271b24648e1e1ff234988ad0c9b8ae854fbf498a0a24c24e628592a6552dd))
(br 118
(br 70
(k 7 5 10 0x2570f24a36656ff25621db331048cc53227cff91a9c13e939290f0731ff2349c94879e298c15820ea4898c4a8eb390632568b97bc44f9cd321d46c84ccdc1a5272398a7c12723989eb3909341582f147ae44ee1e1baff09f9bcc4c250c4decad978830c444e5434ad3ed9085478cc4652b6c88719bfe461b27b1234fcc49189fa1bfce6ad)
(k 8 5 12 0x952730d1398689395ae44e66213e1cd4a851fe2654a4ed729395b040a7978d995c8c2e491a55321728f43d0e62ad057c94ea4386ccade2246ad15efd246c110a97895a1582f19887b266c108960c3dea21a750f150cea6307708eafa1a32306562871978bfc3be4a29d0a1df254bca72b6962869cabc1b32f50d2a82ab5e3314c895b045492b60bd4489724ad833109157872a0b2b60bc526791254c9ea11e23d330f288930b69f267371271b2764ecea4552223c8acc5e2995c8b91fc988b9488b93f8874cdff2b11510b257f88a8db2b2e6629921a7a8f51321cd3d3ccc54e9f60899cac52822d4b196cd0c49415e869939cec2d932172f122a999d84adff231cc15cd2172733ca7ca1a361ce4a996ccc55add))
(k 8 5 13 0x2b6132b182f502d6231b16b29a19294461a48c78a4624d0e671b24ed6a7b27250ab656e526294a3239487aa5320e743256266aad0e52f11196c9552aa78d0e530956b744dd2556884c94fd25242859537349342ba15fab526e0ea51102a713da1bfd0a4b429e4b3726224a266473124aff7e83fe7675849b34339ab5ba2b44950956a843f9158889dc6e1eb50ad92b6443d0a27e4a4b63610a9f09da5296c3d0b1b5a82e65b4325e0d30fa18d97fa14286122665a1a5b20f7093664a7356b754af9)))))
(br 61
(k 7 5 12 0x831393fe4b311ea38431d7e6224488b65ff7f115385d32b24648cdc0e19ccde464e44867b438b9250d3230a6da61a2462a90d8c53923484ea7395b54385fe0fb119b87f8ff98cadaa2b51106958e56d59182c9ea868184f325222499891191cdc1e3051e331a1c5c134ba3a48a91598b56c72b49ad413a5d9587689f31d36861ea9f1aa2b44e4da90b55c32b9190926e4f8d595c8d6abd)
(k 8 5 11 0x25ae50737297b230b598ba42e45ca0e9e1eb5791b546a90d086a0ed2d59c85ca14e5106e944c5c398f54c842c445eba5129f2722e42726d6aac50616af508541a244348692576ce54e0b598a9d1317a18931aa3d4989075d36c8c17daa0d53a96b310752f5aa4cbd6468b1e22d5ea314b58a81d55b3112248cd956b14be24d129f9bc6c2e62e1ab359592b1aa8ba64264bd76a26861aa488d5729b41d5625a8b50be912b57a8b06297b19709ea2655a0bf1505b289153683a9b4e6696acae460ad98c5c6a89d55d219183c9d5132b112354da0da633a892c55173fad5268f))))))))))
(br 125
(br 73
(br 91
(br 87
(br 119
(br 138
(k 8 5 12 0x55c45e0a45c88d7e720b71772d0c5888dbf62242c8dbf445d621e4755c9325b02d9d5729176d4c48921237355693985c4c9593d889391063697a4892b5ad0c5e8b2c144aaf6575785c240ad2f6570b45cb621689a2c7292b8491125709a996c56c848991720d021db1332a46524440b73924662ed8d8ed42d5707976d4c6e90b4e55b211539ca62fd1298590b8c92942c3ad05da915cd3c2465255c3c96e562a6950fab50ca5c8654d42e6363b408b51b48f1298d8ecd2ad1721725b4faf6220b74325240eca8bcac2c29f17365b78b90fd4fa46bf238288905b4fae41d4b642ab48d9310eb392a71f5ca45db45)
(br 110
(k 7 5 11 0x9ca36fd10a9c8368e234ab4a6a729523e52e1152152c990bb4548b12873910a58b9642162a2973391728da15fa4b5e317242486462b410b2364d9541a294516227c95428b14b8459955321948a2a468496c1e47d58a82a2c84428b19092398bf57305)
(br 145
(k 8 5 12 0x56a03110b58da02233457885a891505c30128af196af4908b15a92d0b190a5490c45319484f95b212162b51f4fcb57210616a2e6b22d502575695f11f3ead593651225a95d1236116b4d23f113085f42a7e8b05202a2878a0c8f90a164b4954c490ae44ba6b458293112a54e32e11b498a03331319e8e156c844a95a2b64264d16722665be42b920282b844862e82cc48b8b982d169ae5141a984fd349dd050a098ce4b76f2728d85693c43a168b5f113968ad2aa85a284a96e7353888162959dae42f442ae6ca2153f45828429a44850ab91731315a1d48907b56ce49e2f56f1168dcf45697a752222e6728942d1592fd)
(br 152
(k 7 5 11 0x13f170da4fc4485888ca5062153e1f48b90b1f5928f5ac142a4b1586a6042d36362dd4d3e44e721733b82bf48c91f12a8fcee0a0fa53683530a09b51e514bdc869a414fb438bb94a291b64881a731b0954fcb4f21325ca5dfa2731f2c440f1a9572881d0c4c85f224eb1b08a2f85b8f85f3aae5225144cd6253652e5057489334788ba53458db250aed)
(k 8 5 12 0x13b02d995557ed142056a1c46d0b990d0dcae1044bf47ecd57a13f2d28a54e6b1b5ac4416d3320c4d53b3eab44c841d4d5a913292d0da207293ece5caed2225e92115a4862f435c84fab454a031194c141fb1b428709e285256815a8ed2024fa12bd09f46e2282ad4fa266fd1e21e5fabd22222f017ea14e55c8ed173112324145a9f4a61d4b69f1051c2849b50a212bd4149cbb4fa571ca242e5769a55a20c3e91eed10ae51e27e9014250abd047c1440b945162e45e86f12d9093943268b0536ab4f640480c241e573050589b5921733b51672ed1358da029588128aed9c8a2af52e2544e54164d1446e42a2a72ed0c95c94540637111730542bf47e834bf622828fd28b0595ad5134d)))))
(br 115
(br 110
(k 8 5 12 0x3946493911e470912109942ce5171315a5164651456d3e57151524ae5e52c7aaa43fa425ad342a5eb39898a7cac3fc4c4cd162a650c9978e132646a9a3c27ce5998851d6561d44a50ac913e27d93238482528564c24a5bd626b91724c5322d42d69743296a7ce6525442d4d2416af31139415334595945242c905ac2454cc464db653530a955e622668a4a56b2b97c3415321648c97a93916b31085a2a661a27264cd43f96a479d4a0a64a994528ac94ac545eaa2996ce0f5516cf53afca62a4ac48490cbe56f525656d160b1b)
(br 138
(k 8 5 12 0x4d49a8f5889d4728917aa643e9059e8898eb354450556d149889948e8a818a2a9f2ba9a3c2d512152f59c87a93989c2d330d05aba53e116a9d3c204ea1ac4894d5a97d922730d1ad5a1ac3f9223a56b7f4fd2e26424b6bd4b6a336f918265d34515a9c856ce6da05a9b4bab09ac7a92e396ba5855a5ba9d3e572916a09994a5657e074582945075296a996e6226491a2db44a95a1062468b294c59313769492a62a739afc4495aa654ebe26495a5489a9289b3ca5eb1b)
(br 130
(k 8 5 11 0x12f16a97cac8491b50eb367202b38ad1066d9588399d3c3e8b5448a5cbe228d97c8484ad1f495a88317c20256a66b30d1093b4fa4250ab94b888ae42cef595c6c2e52b21292b5093d55730944d3444652395114a89397d3e22220d0da691972d0e060a5d661b4310390872ae6972f2864a52a4a69215a9721aa2ca5734f55e573110b2332f949672832b8d9210939d642e52961e50b2b05f5c885aac6c3d6373d2e820e628f094d563627e22b911e857681c51b81a0c8ca52e508142cacdac1)
(br 134
(k 7 5 11 0xb516a2d50215283204eb290be244757a81eca44a5732f72a640fab97290a5a85ad2e222d48f05699552830c956881b256b130c972912b93a85c9934509789ab4f54ccc43a84c9942f91222572754895720d0a1121d44ba64fa91099a2a15ea232750973ac244ca455a1622e6428517264a44489d45ca65ca1d449e527d075948892632964c4d6b4d)
(br 118
(k 7 5 11 0x44497d4c97a8a28a7590c0c244a6a5e322a44bceac188ae44e642608588c142ce490b24ada685cce5114c8262b9aa9529cc444c5931911e41854c4d93213ac6caa8b96493d2554590828b047aaa4133b6d36728588872a9a97135a1cc6322b44d4819d49a8f685908a58db5f98b262729)
(k 8 5 12 0x425110ad8882b52b558487d2872380ca48095ae10c94d490ca64e27c5cb241f592752aa9c842cb49688f36db687299192b2e4649d4a689196a641ac3ece6461fd2b1229910a2e61275a6ca61617211723409291d5333927a48c52e526ba6b262611e41ce45a94998897d4d1ec910613194ad59220489a66727d8889cd344e491a6cd49c8b3ce58227d6a2aa8315244d6ac936c4636f50a6a6450e47290c12474d93c8616324649d44b95991b842df2370a3c3e86d2b5c21f68207170ab66b451316492370ae4a2a5a24e16e8b234c55a97ca632e5))))))
(br 110
(k 8 5 12 0x44ad4a90a9988a0c16564bc3f87f54d06024d456c851310a08ead90a2b451178acc59215341153051525ea0b0122a54b261a1a4b515290951485ea5928a8a952c90bd5a953012569892d8b9459087f3d827a14a934ab652651094547a10a5f272fd4862e07d9cc55da0718ab247f2a68208995c14919d42f592328a5a72c9192fd229e482aa42672164aa64b51b1fb398b92105f64a424595a165e12942c343250afd1921f4771534ae4255da2545c87f4c9d6722f40b717a2a6602f1)
(k 8 5 11 0x17af52444ac326a71356c54848f67e91109596c5dea252912542269194ab62a8117af11727e83297c830812fad43f90120d02ad3d81d902831099192d8b95345c9524222e228ba1572172c925b018dbf4d2e112a255e21e5720fa1d50eb90ea1141769a7d3297d22414f12524d6427ea1b131298990d9c9fa7d11221b2f3c82fa44693a894a725f3f4fab96490d0d2454fab921a3f572c901f572977e84a9ad0a489955a20b2f25410e69488694aab44295b0d12a1f5820ad32a5dfa22f5522f0511722ab5220c2505224512daa92a698aae49088ab250a4e49ca433b4abc506ed))))
(br 72
(br 119
(k 7 5 11 0x212811218db842b5358b91b3c4386372d5aaf45c8b9648b98bbf43f592484a1854ca69f1b1494f6372370b9442834d3c264fab912f3172bb44bd3b4f95a948fd4c4a093e9710a3a92e1d51aa95cc140f31f20b494b81c65b053f5521c54515b1f0e21c63f05708fd272246f19689cc8dfaa989b543944150b29b542fbb662132ed1daa9a7843c1417af15ac2e124a41a4e24b652d50b545c2ca0bb62715)
(br 95
(k 8 5 14 0x17ad511a508425428d8283e93f4d7a9d2c117aa6a161eb290ca0b715424bed57483ac4c650fa4685b3aa0a5f1aa17e0a226d586a85ce44c4097c4cc5b2fc1c8d9ea4ee0e1fb0793a842147d2b87ad1e361fb1b6a87e9943291b2047ea42754f8fd3491b2534d6a97e92524f5898fd80a5dc2b50fd6a82bc84829ab493e9051025ca5c2b88ac14975c9f4839ea454e11aa16c9782ae67612e5b939c43868e1a4c14d64e21ae720ee1a59490fab9998b91c293a46a9c6d4b4b8e11fb351fa60a14b65f4f88dc14c9192d5192f51194bb846a9ce3f4d570d2542e5)
(br 103
(k 6 5 10 0xfd182f515a28420d5a8125a568f510e81419a56ae11721931311ab9548a978bb43e8709723b626891da71548712d55a384c11e2768899daa1438e2a92f8e12768a8c189a841fe262070940ab506d5)
(br 47
(k 8 5 13 0x2644cc34949728d0fac11123d5150c65704fd25eb1b25a813e85786ad446498c3494a1a25cc95cd665e3843849996d244c9c36d0999693186ae6361eb0d2368690d0ca9f3aae69ae51528587d17247d3196aa426275469123ea7e121f4534fa3047546a7e02544750eb2913f4d12ba89513186d3acc61a13e49e1b5f53c2861a3e91b0d31f1834f4498c2261a4245ad34fa758ab548aa9e2a5923047b468a12e87d25c1f5aa72a8428253e4ed58aaa4c6534106da2a626d50b660952b93a81b0a5c6dca7d097728c13aae532ed08d608afa7c4fc7e6209f8fd35c240c8fa7e121da5c93186a2430572305eb1b216989154c4fa4c45cdae5a4c61ad501d572e54c88908247e66b94fd364e4cc386022a5737b2961734d99cac99885266973195e9f05)
(k 6 5 11 0x1171322a52d820d584ccc448d55252da58c199c4d3f671ca22ce222aad8088aa2e2625c810c125e4e49e024ce26d54fc7c609013d91c83)))))
(br 92
(br 96
(k 7 5 12 0x1211745be4267091c25aa214e59489492b90d3e0add23e2fa9e4e62223c899fe52ed139234998e27576b3c6e921728e53f4769136e9d4ce1e2ed3746e8dd8a927729f420b4b73a54fe3d4938fae504c54f9596e0add42a647294b235da4152e49c0ff274ac1420c893abb44a6128282f99c8993ceadd0710fe33d365216e02888711d5ba113889d5da08c9c52f4529617c9f2782a35ce9f)
(br 84
(k 8 5 11 0x10556c5484919728dd769411baa1ca4215bb31828d52470520a47daa9724ccc8884bab488a628d828e113b298428bb2997c15bb210ed63cf24151142856d6511908d525c429e50efd14f8293342447e66e504bca51af591846c148292b3fc2c2b28d82c86621230e3296ac2497929a7c1485842a0e267f106869c24ae0b216eb9c097a7ab490a360a415fa10a90bf5c221a94a14e105fa792f4281fcbf21468949c48d56c15ba087a7a5446cac4391538ab44391a75768852827922a455db8f12e21a7523cf2870194ff2956886a1333959c5aacf)
(k 8 5 12 0x1ba215215ec5c4fa322b62aed20a514569633915b4d3f50e3b48720a85d3e2a2762433b298ada2c1455c6990834c8515a7c2dba2427d10523ec93e944938839fd2ab15f88aa0499121a7b9c768839fcfd40b5420c438fe313487f27643bbce2ad0ad708ef48e0a1052a70d5897c348e2415172fa1abf3f8690b11332d82bbdfa850450edde09e5f11b165da82bbd3224e374e2e73f843a2e9da626a8a4cb60aef7e817c4f73a649493941eca41ea2e1909f52ee5)))
(br 112
(br 84
(k 7 5 11 0xdd2ab210dd9ca22f506b2629a9a55a3b4b50fe3b418831068513534ab6421067f7a9053f4829fb21106224419fdbaf532c6c6e9ce3d8ed107210ba873c873b2487368dd0c936bd4a492a46dbb2116255e3620a6d20b21a0bbc9e29727374958fd1fb1ba0898a14d20b2b24bf530d294cee42cf3fa3c568ad948508eb392b62225a4e4db117784d14789b741fd064c6561fc8f9c9b5ead5)
(br 90
(br 106
(k 7 5 13 0x988dd8f854cfb35918e947c8fa235799881a86560dda2964419a4810ca444d2416a2a1bc86e9425fd143492b84cd46e8835097f79bb97c374a12f9012032388880a22ef8fcec20e9f848a1a5e0327292988dd52472c8e3627e260fa48d06798284085f0bf47428fa9f102ad84d3420cad998ad8990525a8fc45de87)
(br 148
(k 7 5 12 0x7f0f63fa546ea3c44c56a5c89b753e3f9a452cdd1843764297243334f848626653f82d8db27479f4325ea4b62223f237489f10a1fd6295192266974f9f69a5f05f80a624ae0e41d2b396424b4204b65f20e4b4bd4bd1ce57a825b3325b8b2f90720f499383ea5e269f3969abf0595692a20d01374c912ef53e8f52f8655547acac998238c23b4194d6eab4d2cf)
(br 141
(k 7 5 11 0x214f62153e214b24156319107428fd56b245fa0e20c839ba8f589e4414e540472c84f24042c9ec82a02b109772c86321ece720e9f649f48982bcf57e4b47acc44c6932748c35856d3ee311b982fdeab120e9f1074fb249a93596c6476691112567289f1dbd4d24ac1f52e9f1624f9ca2c65a5b1cb218c8fd19d925f)
(k 8 5 12 0x48d0345c91a6b0112e9ac244052e2b5cb192027ac4444e6245cf6fd0e517e3ea7c84ab69a525ea20c81ab50f2d09f429ea27e9a2f6221b52d2470925b1915a2b67b1112384a323d62373348ef444568ed0f450be48c27e1280c9c9e444739628520f273f8e71cead0fa96ac6063d4870613d9277390ead1ba0c34da596f49c9da4e5f2da7e8a12c3f5d22b68a446325b1239092388923067cb6569196e335d0cf8b8bf45e322fe234b0f5648fd24735848dd07584ab68a32495c24fe13e58cb6328510e22f2d9dc0ea68f))))
(k 7 5 10 0xda415aa17e694aac483a6421e464c4389f5cead0711aa83368651e50a0ed32bbc909ce484ed05b77c0cae7d0fa1f5ce814c836bbc1de652f87520deb1b1fad55083f9f43fa0c8f8ff0113213cd21a471a289cc64da29f1b90bbd5a97)))
(br 122
(br 103
(k 5 5 10 0x22edd1baa121c9883aba4d5958d59c895b54d2354fa48436a3d32c10ba2154d958a6a057ab5)
(br 95
(k 6 5 9 0x50b5421349458889ecd224e5b2f87d74ad47487f2153235478a6439d327d9c8810e93aa5c84a14769a53ec111b3483ec55cee5)
(br 62
(k 6 5 9 0x204451ba4f4ca5c1fc4e4ff5f8d8939fc36a049591f1fe2b1b4cb046489f8888d8aac6e229f2620c31b4f84264f2331b269a212c939448c974542fac6369f9482ca7e0ab5)
(k 8 5 12 0xda9910a909092d82ea540ff396a9d44ace93a81e9d6a6445058d9b542414a0d4cdd11136a3c3a92e15d0a16cdb1b4cb0460a2a436564a5398990d272432be95a271b908ed26444483319391929912e8d32ca44ae524a441cb69218c86d5131888b4d2e7297c3449c8aa62c92cf398f898b246ed1d39afc6cdaa91922629f8887f2141fea68da5464a269a20436b249187f9893f113191544c1752a469ec324da2c41269ac94aa1446992890ddaf90d97a22819492153c40a7e0ab514f2852e05b47a14888939d4fe446361d5aaa11ca20c921b51e99608a120c8f1aa41a3e47da444dba28f294462a354419d6d27f03f90cafc6d062b299236a7ca65721548c921a46c444f90d44d34409122269a534896488921a9f8898c2f88697e9e728814fca56a69))))
(k 8 5 13 0xdd2051b1fad512e8301b652d574ab425d0d80c843f9de1167e877cc622d513173c368f0b0f640dde3bc918be9f27b2425d0242daa33c8b9fd063743fb56721aae780b0411534b25da1bb392b5aa15a2b5016aca56a1ba192f10f23b47699d066d050cc622fd6aaa4ba8d533888dd44c5aaa93a911222d5568f135592b577a1c3553e252097294b96dba11e85a7c2f91e27c6b53d5a416174702bca52e25cb70111f9489ac4e622072713e2fc4e9a0db1320689cc61ac97388aab51122a4bd4c22ab12da3dde3a41ab2980b9c86a85821230832b4d220cad225ab296ead4215056e903226754ac8f06d6eab5aaa9056a2e22446a620a2c50b750e23689ea94782f56b0b78bbd0f09))))))
(br 103
(br 90
(br 106
(br 112
(k 8 5 13 0x20654c144e843549fb0926a41d011065166e4aca629345214a98392d1e4852a51e2d1379abf6133b0ad4de9e4d4a494996a6b477e9374a6031b09dcc454a37357e89194b94cf4ae95d91cd60313098a669f7e8a1568308d23cbf43ccf44f676adbc8ad15a12caa9ed0661227091e53a2974715551d072d12da18d22ab2d32ca50e4250127413f1ba491b9abf459c94ceeaa0a3ca5073b4f95b2d1333dcf66f11)
(k 8 5 13 0x4d4a925634c34a1953151061132d32c449d9528d93713b94b761a08941bbe221fc1e283cde8e47aa62b3120a056cde5aa988929252a92373186898c6c46e5e21c429fe530d0872b483aa653156e92b042d252398a031b29225749a792b98a471525a27e931177ae4246aa4bd238089d040ab4a6873f85f2aa81c8d1a1125f2b4868910eeada7cdc1d43acdd5a87549291319da5a1e62a2530d4542b6534f11548929afcee6e45456ca50ea9262fd6e89b9fca91019a9355489bcd54d1572af019a9346eaa6772378c2459e5222a36ca61a26e7f3be222bb0d2120611c94ca51dcd45761a8d27a2e49111b86a7a699baa49187f29699aa6622e5730da43666a994b7440e22efa388d0912355b290fd918294c27f94b760313))
(br 112
(br 126
(k 8 5 14 0x14d4fae49f8d22bd3f372224dc3d9024ed727f8091113ea194952c10ca66932d1e631311e44572444d212f372669bc1c1ed2f11aa9511d49d11a0f3333389f9a50ab926e17d3b3fa3d93210ca1dd5a15ab9153318385f204ce2133b13a54c9d48c4d1b23033cb4aa846a5ea3215c84d4cf754e8432423d9fd1f171378088b6489a8852547a2e4b651d164ce2217311bb97c64a5a2a5491927b88c4c5c8649945f42abd3e0eaa922e7b0979e93a914692115b311225488530de425aad308ad326e7512924dd925268e5249740cf4d31b)
(k 8 5 12 0x12926f2d45c21c99ddcb3c4eea5955325254e27759ac6446a2e0ce57d16324048747896c8c0eb45a5c64ab89f3ac8573051023d432b9c9fa69470af5c8539bc042767d32a7e5a20221d215c867226e74ecb4485723d569370be54c5d030a9809ea650be2da7d1e2b54d4dc568fa1f4be8f14b8b8972153e2972964bd45795a2269d1a426e7d1a6ab7541854dd6032d3dc442152a193190758cab4762a7334842a698c6696832224851a855c895a349f121a8aa44fa151e2343d93f1108f95a225750b217a8514cb091297a8ad2064fa3ca694556cac77216ec1c2745850b3315aaf15e7b4f84fa3c4d542ad8c88d48d37809296e9074cc4f9033e937baa3c2432b7393e46a14428c953499e34808fa8f2062b50196d4cf62a2ad06d5d51e11ea94297d1b4f25a4052a1d46b05c9ce3710a7391cd74356abe0b1b))
(br 136
(k 8 5 12 0x4fa94978ca1d4afa285c9d6621ee2644c98a3cc7190f62e65e25f4f07ba5abe0a13c9714f97d2e5a15e2e69e98a2653e0b4b8c847a941d55aaf9a9fc23d4a06956cb434842cbd3715b213ac3572a91138487508e8508529abc8190a574f5a38b3cb603130f61ec8532a6622eaf98a12424851ee27353f90906d4351ea509bab65a86ae552e711e568a911f03a3881d1cfa27619d7a8f5292d29f091fa96a147ed257242423d0aa51097e9318aae53e2e4418812e68e13efd64a148d8818485b032d3c7ecec8e855cab4d2ef)
(k 8 5 15 0x10d22af137439cea64a5223515374a5a2b7722a64886d34c93acc4be434549011d51b053769eb90dd8688f21a4a5ba5f7888abbc94aa4192f18b91594ddcaca923665223486aa60b4f5c8b91730d252dd5790d2032989a1411a578855cc341070314a853fbd6520c24295f4510a9094f46bd60a2a2f54249f10aa5095a1652a96ec1c2344f8a25342f93e41a3656b90feaf949217a8428b984a3452895bd4b93f82fae51b4f036d2cfeaf829134a42152b050b946c90a94be8d73b0445d724c42359254653132360c2755455e94ae61a21a40b24968c92352d4a4accbe1ab925211b2996c4e0208754a472f84820e1a8989dc35728d6c884973296e919424c9102243434244665e1dd3d730577ab44ee2e8c89f21c429924855b4f8285cb24215925b09d2dc5e2623cb911f2184887225bafd))))
(br 87
(br 126
(br 100
(k 8 5 12 0x7b0dd092693aab44e9ea1fc8bd4c8a274893d820b53909fc8ca4237636475686ec146e8ad70cd5191164f9c3230bf17389cc768ed56837ab53a2467d7a82f9cc35a2c3868a568dd22c5ceb3906b1c60a4d4aa88d9ee6ae13291313580b84eaa90dd3889127506032a76769f2469d93b219513b6275356c544166617ce6204b9348a94446921290a232f2781fe424e94c4ea0c2f9cd3e1cc7d121454a697ae516204399027f53e2e2a654c4c22e4289845aa70545e8add14189ba4a4a2208999c468a071c0dfc7326ead9ab863685)
(k 8 5 12 0xd71170de956cc4437c141493ea06aa41435889d4cfa732055aed25e1941ad2e7509f39a55b22b5d24042a337424ca80cbc6b8812555b532391505f3d93ed93a4e2bd1ae45d7a214ad3660a2369cab5da07d204d650c7092470d4445d2170ceccaad22e36622242dd8289d24265709c53e35c3853edd22e768ed248e13b6aa1559dbb62a1da4982ab4408ad37a54568485ae8940445e024f70a14d21175692a25d7a82b642cbb417e0add1056ea165eb9))
(br 112
(k 7 5 10 0x4860e8529421442ba5da9d1058d874bb42664f1cd0742b7642892361cf238492107b909d43d9030d71b10e428576836a6b1b424153432a643076739b9378dc860aad13a1ce754c8329113abb44a5da06f3ac860aa95689085388bd41921926983b7441ecaad908404d2ad96c150ab9)
(br 84
(k 7 5 12 0x2b41b4e70543444d5aed02e8e72b4eb0d8881fe5e8d842ccc75424a6ad3644288528635d9d5add8283f9bd050d3150e7379d44cd373ab05dab91093f83f99498a12752624786846cd2471678aa74989298a87f9a897c244150b31a89214d676656e82147539d6446d0d909a5dac9)
(br 56
(br 154
(k 6 5 9 0x9d222d90d932984850917abc43c9e2489d2514910eaad6c89d15a22e22d96b9ec245ba748796c894c1c32a2ee978a7c20b1b48856b9e1221aa50ca195ce1fd0aad8a848c1d0d17a8aba5e2c9)
(k 8 5 13 0x10d4548a8f58bb2439e1a0fac97a841d1b8ab25bb29048c6dba0ba95252ad60c14122c91b22f6a3177489d5160e14b414a440daebd908e7039b5d7b211d29d888a28bd17b2990c1c2457a94bc44a491921949cd5a51637016e846cea9d0812727588a14c922e3c46d4c93b83b7488982073569957ad9868c948c4f89545c442572960bc44ee5229592e928246e462f44588315a7fb3b2652dd8a911103182735ec84908b94bd1b1732160b9c2444a55ac9a2810a8ba2a83150ea10af58387556c8572dd030cadba608309ba48d143983dc1ccad75eb660b43027c9da2ba65223694ab452b05ce4243ab643aa743c5b2bd10973a961a4244a8a295799ae45c9bd0956b040d69f13e735eb660b19))
(br 63
(k 8 5 13 0x3b486b743761a36ce53a3d4769ea5978a643d5d2416221bb518da148a845dea76bc4444769d25998a750a8308130a221d43e8ea5b07320e1a6ed153a06942bb4328b24e8a50ca69a2b76424bc4a4c2dd8488126e8b8cc4086932d4435cd220c53739d4349299b820d0a6976cee2aad0d78a8f1245da434f1123517a88506921b1952bc50614c830818ac642490705568f1232ad03c657438b84fb5e22f503695b1b73837975b3054ab043e93a12b2f0952fc5de220c1a62a7d1ea956089d3648ba221863211930b652a2529d22e0d351949174a52f8cb64caed1da424eadd1ce81883608e78cc1445e961d4a620c46eaac13483aa7dbb1556841b74374f50ba9529b9c34886a647ab251b73d450ab9)
(k 7 5 12 0x1729d86b9c649218a897b249eed22a3257ae90ba25473c550d5292f2557ac11b212aeda8880972d93a8651d46490753199150ead9172408ea4266614a7d1d5b22365b22ac9a298421a75195729d102207055ca45ce103454240ea21ccaed6cae4d2ad))))))
(br 84
(br 92
(br 106
(k 8 5 11 0x1233b46c3f9229dc4c998949fcde21c52667393c87941c4fe673796c449791e1e523b694726f6d2f92d25a9144dbb091412534fae894b761246c8796c14a0a626b84694c31a3c35d1a5f0be871ae4bc97c6c6bc1e82713f84494138a5c3aa72790794f92b2774138b76670d15a075a0d3dda2b4ca2b49692e3cbb434b74fe2463fb743abb5231506b0d68922a71328794688ad248a889455df31488430f21944de5a7999c45156b891e3c998459e65e8725e888f22234937cde72fd)
(br 126
(k 6 5 8 0x6b9949f0856c9a42233956837c45ae5249d93f398abb4243498b93122f212262b6428d4a84851644ca4c5c9e8d42b843983997d1a2248523276a3522214989255b05)
(k 8 5 13 0x2165aa520f090e72e873817e0f2b6cca51a1ce39d5b113a827d3b83b740bf1bafb9d4b0d22e94a23152521fcde4e441e9e4f9116bd0486838871218fe5f8dcad1e4ac46a77394443893b3fca58206f9cd3c1e622d7095a365208d99c4e32ad4a811b33aaab45690e38aab1104f4cd5b0d3a9410ea56cec2b67641e82d72221d4d70f28f2563a9114a55a69a78ad898711d45691e699d9fc56a462aed1ba2233337483a026f202950fe27e0e8d4789f09f2f9310d3213accc94bb58226e8d0ea0ea4343ab8444b74bf4f8d870a1e0f2b1ba83a440e18d9069f01428564eb211073a9bb312230910a4c49220e6f3aa1c8887f979091c32d19496acb1522a9693124a44a1a5e6e9c32110e3a92946c739c5221d47332ccc8e0de4947929256e135d3d5b05)))
(k 8 5 14 0x10d21ae7103456468291124288c15de45497c143f50a23e0aef0ce1b51e1d46d86b9d0f091291a50a46e0229f1b13542ccc144399a485ba9179a9039c839d5e3721768aa823e7651126728523646c9dc86ea7509623d0a4dd1b11b89cccf7357e890dd49186921c1dd65ba9ce433729f1b82b849b80e69f32cddc2253130eb19768698689d9a62ad722282899c14f16a846c6a97484a762a4dc47c260ae73a49593389bb54a25315435aec1))
(br 96
(br 126
(k 6 5 7 0x23439bd44ce320f3117ab5c6a884a348d9aa793ba444c5da223054a899c6489bb51a444ed4eae484a321ae35e3275889d22351526220b318aae5daad)
(br 140
(k 6 5 9 0x89ba4528489134fa95d32915a44d4152b9c6cc3427a8d6b897a361235d4225ea2b5c3fa7c2e6120b68f6ba354a23c5288f56c244695a15b334be1220c80a340eb318192eada7ae5cf05)
(br 70
(k 7 5 10 0x4a4a54242770946d4af11422f8739d91b2772b09f8db5572244a51d242ab6262720e66922f3b44e86a590bb41c55a6b9292b57224228a19eae6f5cbb54a2944fae5ab0d0be485ce214358ad3a9cc207214193e5f5c8a509f90b66120739e929a295584c8daf05)
(k 8 5 13 0x33bb43d482b5ce60bad514176a75729f21a1231576873d3cd782ab49086704bd06434f7a9296b90d2264f4ed908ed8a84386d04739af050ce19ce619daef1b3824a5c76c5412f217a83b99dda511aef1090b9d726bc14ea354378770da8f418970ee6d7890c769e24b9ce76a51b21ead51aa9189915445056b8830832eb54951117aa2a554a0a22f509252ca24fc55da9d5c876cecd70d78aa84379ce6bc155a22f211af112023d6261ae7d88b54378e220c94a22b9a788bc448bc867620cad89bb4379b220c39ae421506d9a7842c85af0504f9cc4ca149dbc4a78839dce5db0d02634b6bca5e22fc41883355734f44c348bf39cedda4c4aa95b291429f74c554a0fa9521a76c4c82b5c1138abb4ea4aae41298aa85da82ab6a27f))))
(br 78
(br 92
(br 126
(k 8 5 12 0x2f4c917a3bd93172664ee629c8c919e2aed1b23be2e22add1df17648974543cb662214b88cc488833c46974511388a549b91391a63157687925a1c52ef50fe46e62524830672fd2e2290995c29f11b98a123b44588ba7a5e2227697038a2e328b88b366234baa88d95aed4a8bd7a8ef0dd9c9ae992f40cd16c942cbc23848c6cbe232d74b94b2468b89e5f04f0e4be8b3389089ee17a83bcb2c908244d1727b850a8d)
(br 136
(k 7 5 11 0x15b2f1069f14b3289cc0d1e2161ad90b8c348b99e26e713e0ca9f5695527db22aad91033ad149c90a44c1feab033ac344bbd5ce711068d90d6c86f2475515556a734f15b1376c64515397682cbb4a2a13154fbbc25e421d68e4fe721943ca72753d53ee1)
(k 8 5 13 0x1db171212c88b33c3490947869c48bbbc76898bb6971910d4c877b744be330d6494f44c37c351522a51515949c4516268abbca583ad2e5e29e959ca2b19768ed70ab47693e2530d1af2106ec565228b2376a7ce24e49cbd4a3b74a29eb2310a0f56ca8b2991a42710ed3d4e60856cca61a2467390d0d1a21ad914a8a87f2350d123539896718cb2a369eed8c814a8d8cbb490bd5c3071416e8469452564ab851e4c89945ca43786f56896cad39528f12b43795b4faac65da4cc465daad1ceaed142628b9ce751db19478711cf194ca948b8e7a0a161a07fa0b748c94544d3e2624c6328fa0bb62b1b)))
(k 8 5 13 0x1f42224d672fd3ebbc3f886c650e6e8733f5df0911316c9d91c869398c84fcde2a7f76b5ca2a2654e320eea78852669b13909214f93b135898a3211233aa8b096e823072289944ce26446367b7eb843d5d20fe44e72f5226911da28715898f546b5daa26735194355d31b1153c5aa4adda40c8f13ea3c1dea1192dc1dae20f350fe39d0ca185b83b5efe7106bb54fe1330d8dc4c319133f84ca4439a7c78a22d58dbbd4abf1158c9da292999dc3f66e232592f93377a3c7e9aa91848d50f19a9c423e1274a3490bf5ea22a769c446442b64e25b09784b544646c9c5dafd6b874a346aa126490977a1c3d5aa911aad75080993bc6e271908aa5e993b89a90f090889453e7347bbc8d91b0b70728a90ba489c653e2325b979c54abd))
(br 108
(br 92
(k 8 5 13 0x37488bb4488bd52dae08a46a44e7051da46bd48f11a1c5224ccdd267093985b613196b9ea4abf478890b7484c660e0eab0bb62208e117058d8a0bd4a0a9f0520b1b2ca34ef42a94445434be663b4e24ed1a2f4ed2233baa897bb43ebbc8d52846a1b291fb111139888d8684ecd23d0aad2e5e1fa69989962223755082a513b9592a3298652234ae895a79119c94f44e7e6f2524be0e44d074b8cbb4fe23207122ca68aed4884ae0f2917a4ec753f814ce295ca51b0d21213f9d8ef4ecca6988bf50aad)
(k 7 5 13 0x956bc14465aeed0fe74bd41e62225c3887147a161a0711df2342c44e60fa46a3c919d2889ce122348708d3984cce6759ac2421276cbd0e48ce63f47b2362607597c44978da3abf48d9bb5c3890e234d63f48d8492121323047cbdde194e3116ba143748d42a455a42448c6456827d5a6726e78cbd2e44d012468d92f111bb0942bbd4abd))
(k 5 5 8 0x35c276d5a1a36a50e61cd1a1cdd21d28d7a877a1d421de991eae952af42c225aef42cbd32b9)))))))
(br 95
(br 106
(br 90
(k 8 5 13 0x46aaaa48634ea7c3f9294e88d11a8b1168da753e2529d72c4c46a3646c8dbc652455d2455231830b0e98a9fa5fa491b415de091c6e529d8093348c46a7c5ea749d9e2455232fd2478c0612434ef085a48a4a9b1585bc44a5cf011019188da7652e589a4427dd227c274fef1949291fc1033fcee522767f78b962613174c551177873cd42da244f66a23691939e32980a943c882b051a5290142c808974553f052024fc45de031cc5fb230c65248fcc52f0529a47ca53fca5cab914789a461234907d4fae60a44c0b14bc9e9289a7e12081216225f44c134f6202829b5624251152b9c5c89144e122f6221b497296033b2d8b903d93e567520e52a4616e1)
(br 78
(k 8 5 14 0x911ae9722a6b9ea74a1235c1c65288bd435c260e5f1fa3f5921b4e911e749f61217c94a12424c7333f5ea1eb2d12d36c4c3ec5509113456527f22a3fc2daeb108a9d43b662c9299823f42c8e92f9fc4b8e911b1b2fce5ea1317a8ea8383ecd41f66a458753fd1ca65f305223040493e9473aca4ff1520f230759889c97deb0b6ba8445511398849c4b6445153260e4051e217331e277c6c468731e2939270d6d7b6ccca3d14e2183278dd9c122f13989592e712d88d2c24f8e9a28f1489c60e27c4f96d0147cec4ce6a3c47f092ef8d84fbd43f8d705b25a669f38c1ece45481d7c3b84b38bc43c62a80a3c124fe22ad72669f38c1e761b9482e8ef3e89f0f18ab94e33b1114fa028f046ccd3e395d240d923a5091da848e9a2a7ce538c1cc60bea6a2ac9226d7237012029712b85a361e33b3891b898e78096d32a5)
(br 96
(k 7 5 9 0x953d44a5da7120a1e52afd1224150925ce28d10b217390b6e512372a46261130507d3fbc5ae4e43fc6c3e85f0fed74c9119ca54245410ea7fa387543673137aa844a602848b3ca4e7a68fe35c632223b677292128d123848f140c788ed8acee5271a19232076707f76cec42646244fef522a849153b4848ed83a2b3b949c64e28450b5c73a4616a5)
(k 8 5 11 0x9107d6b9eaa107ac1d0112d1af43b39c68e1de3bcd7a19b4779f676a514aed0309be0e20b334083ca1a893a824cc48a915839c4fa03ec55ae70cec7eb2542414691058da0e6112782a1a41d057ea140f3392471b36889a14a0c8dfa12783d04968e32382b85621fd2320ae10693f87f1c4da0692fbf48f8299c6466d70ac42767f38838ca5d220e6334a948d94a5a676214828a1c5676713f91f51c8283e90b3183c8dfab94b825ca6ef1272827d829fa711d2649053848d11f82bf69232491c6d157793b22b2389a8480844c0676708afc8c81893c0e0222b2d77d9c44c7fb0878c4d0db588a9e20fc7f8190d2dc4e873b94a9522e5))))
(br 112
(br 90
(k 8 5 12 0x2f5012ba7ac1c3e897808f512f4d27c4a49e9583a043f662838e7a69297a94b3f45793f4944d01308e544d014bc6c0fa469a446a053e4b602405fa16454cbea38654fbd43d4ca2f47527cbe4aa041d4fd95ae60e3f5070b973d344ad224f889869a4a45eb47406368526620e41d2e9107d245ea969969249c45dfa90cac12e91a4d1e36e907f08d1d4c27b2582dc1c3cb952a1843aa22a50753f6567283c8ea4f4fc1d723f488a96028f)
(br 114
(k 7 5 14 0xf65f1b49526a25310925260b2325d624645ca5d4a85057c8c4a95f173d8954044ac5d1e4c42fc8c8f12da3839d0e464bac63612e7d08dcce4613d2e058d0d17052731757a1572fd2924a844a32a53888ca55021d434a551e5b438a5c4a8912f91ea110a17ce21c4d21746f20b474a8b69c44e4e285248714bac6361413e9625784853e7d4b9c4828fa08913182cad63237ea157307)
(k 8 5 11 0x11e8541c649231b10a215326492d80848c860e6d08f6ba12951ae35cf2216c924288b5d0a41cb6c6c40a3646e5a8548bd483888ca458c8e1221441d0ad7246421c46bc85ea4042e4f210b5ca250a80c44e996af435ce9908a523217b492429588b5c83b250aed0911012e6aa222c925717a29941ccf685922755e9010e2406362c5728b1923244f53082d0d722e43a9c68b2b07f3888b1af3141c54593235cc2c514e3174288dc8c21572d70e6859d52afd)))
(br 118
(br 96
(k 8 5 12 0x2770d0a1cc4fef10e6f5047c5cfe059484d27f72abc909079388d272789ee1648490ba423643391059dca490810d1ee7a29e29493312e9d2429f7adfce21c40ef4394b9626a50af3f917445ce468f5456160ff0b1558b90b8a9d4859053888598c83a1642cc67f3aa96560fa7f2663f9411c49712938ccc839fe4ea5728a514b1ce73939d494839c168241c82d0cfd8a9c44e9054b9434cc82b64fd39a353eb9)
(br 126
(k 6 5 9 0x394da394a69d111a288f13b0b50b5c4286ba551e20e8ad4c279df230ff174eabc729152352e27ce55889735c15e2e8cb943985319c553a2a68babc5e83f8e77d28a751e0cac90c98aa7532b9)
(br 116
(k 6 5 10 0x8558a7c12e7105b2997d3e9d1679c88ca825046b25e72751ea41e8a9f3887377a944ed0a48515a4881a144288597d3b493f91713a42c85a2e7f42cc5deaf)
(br 131
(k 8 5 13 0x5893348d3e9707d4288b388398fe8f00ec868585c356213298a5542d907d5887f4c83fa3c3e9325fa48429fd2a22c454fab138a74919271c53e0fed75089391a17b33364e29f14946899284fe1328aac4e2d74ebd49193248c9f464e211b294641fe169904fca64e266168c90b4443fa649993391ca519b69c53aa50e56493a13331246d91321ad0b3322a6b90a8b85865132953fabc42c7f578631fc18c8d918f1859d41be4e24f33859030c6649cc4f46ced3a2723fc2c971ae115989fcae1d539075998a522a753fcc6169d4c8a0c15332c4728fe1f4750eabd4fb64a88e5919191b3234fa5c91a3228b110ca7aca5196c9194ba74e2b9)
(k 6 5 9 0x1fc8f1322e51ea51317388a90a8b858b907b98c6445c2cfe1ec3fa15deaf14a479b29f12e43445a5b1942890a76851328b3f8af11386ac41fe168f12e9904bc844acc52358a15b2d7)))))
(br 115
(br 96
(k 8 5 12 0x11123684a22b510924f0112a7d47a36a5093ce493a825348d1731b8bc851522e46c46cb62e51baf9d517a0c654a2e41ec3ea3cfe4f4e245502af94b94454ea8d941426864542e5cb173f84c4ea7f05cd34eb398583fc54456833913a2e69a914c84e943131313f83fa67539c9331d4634fc2e22f512b93875063939c44ce624ce4e5307f2bb1993c6d723d4389278da9493838d15ca4a602af2521eb1b12757caeda809767a1ea1d4c6a112a10a84a54fe3948490b4d38abc1ed09388849fc7124f01478f549c939c636a53681cd429128a2842fcc63284a9446c9091b4888f42666734fae51b05)
(k 8 5 14 0x14b357aa741b5152e48c87f5ca953a1727f5ac9c8692743438c54869eb393a8f564abc13ab903fa33159387589a95ca0ea5ca94589131413aae54a7f0b19885cc5d4a8d86852ce5311171925ad4653150af252919183255f298a9c452894a456a4ea35ea0918ca944fa5444ae414ae52334793c560a85226214918284890b29115214fec97a9b22262267f52c348abd53a9910b8a864bd4f20e23fbd489b2482a1b014285c95f056c889c6c8f2322bd133fa640e6579d51e0e22653f3fce446a7d4af505295f0b47c553a44c42ae423cc623d1a9f14a2966b015ac444884ea469232442d926d2448d8af24692b500ff4948ca64e2bc3aa951e9d8a84283fa94db1503ec5cfe0f71503eca62b1b38a441f48da492948ad450e8a0eb4923e2a1c446cea7f52a75eae9))
(br 100
(k 8 5 12 0x1222167136ce646f526691c4410b115ebbc4a47f27647c2cda4857a27b151627f08a91f173fc2deae922a1c48ac5dd251493951a2a1428b1ba0844d14f62868dc9c1ccea4151795d150b2377bf446c990af22c17b19a2c6e46fd778af13b8381fe2e11e7f85abe931574a741fc77a943bd4a914283fbbc236ef0da8d10394a327152a443c4e2090d0e4ea510a78921a1cc5deaf748b114223d5e897e88d2322c4a4a448d7a81b54a9193a1448848a14468b993d364215e4ea144eabb278cc1c285ea40d1b2664a54d3691a7311e9d52ba47aa265891f2c445a75722269d2a299a329cae4b29224ed155efd9189110ab90e2214719d87f0fe852767148c1c5155e59445a7c4492353d62855cbf60ae5)
(br 94
(k 8 5 13 0x9f24f011728485b5791b5ac4407391ae48093e48c5d3a11b93c048c82fac64e2448ca14a09c68b2b202899410f72ba2c8d5efd21a80a462bc27d0b278284ac9c1d55e49c855cc3425d3e24e7121642ce2af48c160e237490e24ba4e49e02af12a1231942ae425445ae53e49caf13eb948c1449c93a7d7210ab909d8494d230b7e8b912e48eb2246855cc041cce22167d1cc254e77184a7e22d91198583bd6a7aa94ea2467342c16d6aa503ed256a29414594c1d232997d3af54fba4888838a1ca62a8b8594927622e872922afd4e8752428510ab90911b485858a1c8d533893b08538a7cb61bc4b90a9f45c144fd278c85cc9c5064f0785bf43992e0e290cd50a484556470527e46cd48c9139aa5d623f50b286918e67157c45b2d7)
(k 7 5 12 0x5a9fad9047a762a52ba40e2f53f41a5ea77ad5d23f4b904297e4e10a81275d249c8b83bd5b29f07f4e88509f9387f3084ed250d42bd5b2d710a404fd7790723c49d094287d214e29f12a48d0a1b4247214a91a7124693a14e61fc1ee767d10a83a3622d76c92910a38a4eb911a15f3149d1e1af493649d8feb91b29f4288d10ab9243271733b38c1c388a781a6da39c8e62855cbf5cb05)))))))
(br 107
(br 87
(br 94
(br 126
(k 7 5 11 0x3842e65e47c2c1c476a2e5e26b4985c1c5060ac10de1b4839c52f2f949183219d864415821eb2b23c448e13d4e27b1117ab06167308b03cd56164acd6e113b88bbd1222c85a42e183a14828ad1c93720e9bc85c241d052a7110ad8891170a7c869ee764642e632ed0d6458731197a5c5c8b913795bd61715)
(br 151
(k 7 5 9 0x22c4c895609e44c982f51824288512d6c8853cc1d162928512d4892142a2c3a90d60b66324726a145a19950d4d6224a50749c1295cdae0e4a5826182890ca44e90d608f444424f2982c860e60985ea71)
(k 8 5 12 0x424d910538c84416433b08547842c869b0b10b9085cbb6324b5218293525ae184c8c1de4776c54246465b3433889143450c71a0bd616c12061279184f9851913f276cc14e215a91123190b154e47091339a8f591c85c208548a7d21054c7f050e30d6c886984e19099486842cce32173054365a2452b1728b8a91521a8b909e6170726e41c79215c2224791073cc8483b64e217225c5ca14f229b451e4a6a1642e103da5c5ca1440e9a7996bbe763d44b4f53d9e47ab04998389ec86c1e420e27b21b079698417284a25072aa3da0e79968b990a161640c3d53f0b2ba13e736c9c481b84398f625cb996bbe4605b3cbbc484ef2428b3cc2e2b11)))
(br 100
(k 8 5 12 0x8945952ed08b858a986bd48a8f1528575528ac2c3d85f4551e26753429b494a46788f1a49f5ea20a11ea915323948b91323850b338cd4c3e87f42a7ddb0709dbbcda86a2a4e4479679c88b8a95d454459ad0a6d15d849f5eb1111348442e4219672ef0ea465c242cfe7b41dda13f2341c6b24642dde6d10a1219bc8cef36c260a42c4588b9d9fc484d2a9246f18aab4768e620d0a12789bb45ca223b626854484ce42276829db84a190597a769f0b91ce42133338cd4e0e22c82e04569025ccee2afd)
(k 8 5 15 0x10d01f90a214de6cd344ae9b1509937c360ee51b22141fd321cc4ae175721a7f42c1dcb0528a1cdde1fc3a9226f0e6232396a70b458396a70b04cea70b8c8d4fe6583891232228d2489f52e0eb0d1430eb45779232310b45cee2a0f30707588bbd1e12e39bf44665e0ea9120a4884b6330772996163fa2c17c7a0fce64bbbd32ed1238c90b2de4295a1cd2b5164721838265ca21691b955b1910b1d5531176834a5c247211125742c4449e3251646246ad90c1e0a04fa26770515a215219dc4425645a62854492b29b3101fa16fa2e850cde732160a3cc860f0b7eb84c1)))
(br 96
(k 7 5 11 0x1230d0e686c444341c50742a3cb623c4a8e22bd0ce7050e62427338897266738889d454047c9ec3693c9ce16f517a123238aa223f515a59092132315311212f19986f234f124e46915a1aa705444848e25c92954c8ce6212f521a78a348891197bf4b649d110de1ed151bd0978ca4fed5)
(br 94
(k 7 5 11 0x3bc851c33f03d9e617151724652f76a5c8a8b94a479769214edc23b516172e14bc1c4b8fd899298a847a344b8951d652e184b541c5da2149a838cfe330508f938f70b7e8ed08c9bc94c14e2910ed4151e1c61a8521a4a5da242949c60a4350a8b08582a5e0e434730ea4d507468f6971193e93f40484c2c90ced1e28b2339a1622d9)
(k 8 5 15 0x3fb543bca241c83bf5c220efd435159dab476886a94fe21a8a9455aa91928a84e9fc90b85ca12e5c4fea50a0974918c94d96b9448a22253511d64745123157693b2427d1da1e4fa8b2444a65612f2948962d98288391a6307322e0e223534b8912330746c14c924248490c1d3ae17e838bb4e10be731da0e70770bf48a9c2a94781960ee108d41c444859f54a7f76b6476992232397090d45477b247eb84a29d1c2a9097a0f29415da2a6a1ccc88a430770a5d5a1fb2f1e4296871306f294ff1512d8986f3090d2f923838a49d41e4e27d8aa44939272527f14993cee2a10541ce27d2922b60a8396e469712d39891cb4fd89a1225f410971eca5378693f20f2d3f4a0ccc5293f7e9410f2e199cde2229283a6f2d445232973b8aaa5aab9))))
(br 96
(br 130
(k 8 5 12 0x253010b9a69742168a488752dab420cf64787b728959ec456565862e8f56841cac0d32b56a3c8f0b0918d9170c2490ba3aae55a17493ab46e97c4ad4513ef58d87517c3aab572534a83b43aab64e069176571b42ae5062b499a5ee52962328597c5c214860d28556cad1e7f26ea58837a91b0ea8939937216a7d0441b743f92942842cff2910b41cc4eaad5c8850c21a50add0d2ad15a424528a243419b51ea90e65c9031134b11285424da2335710294d0c7ac6c1752a2050b511022e9d67a12d1b20c728b997a365f5444250aa78909218bd0d1e756e80ea8599c6440e5221423894ae4a67f3a848c0d17a8c9c2063294929204eb092362144b90a51206324648493eb9204ea1031925e4563729a8d155a71)
(k 8 5 11 0x11b22e858998ca3c4785d23c80875479f4feb511e2a6222a47f4641d51e20430a3cfeb594ab43d917536364ac7511b41c5d1e5044f24e5488f85a2b2b4c85ca0c23d066d1f44783f9d53f0b08f41aa622f50e23d921454a6a067515a2a480d2d2b17479411fc4651e07f7aa3e833d1728a88f174ff4d4c893d153d4bd151454a9195167a990b55c87f369190fb0bae8714c67a7594b9427e1247913424fe227014541b51ea94cb743a9ca13d1e10647c5c41927479178588ba3dcb2111e1bcc25050a23e17110fa478c244dca504a0b750b291ba46cfa4193745d1f153f856c4c23675aa89907f5c9d672f511f1511f2122e8a8e52b62626e755cca552ed))
(br 90
(k 8 5 12 0x4fa5911869ec5ca224552a8f0752551e4710520b29324951bab92026492a5cc450a4a44d62a5310ac9255d217222b292e60a4559213e612e4ea5356836c1445503171174359222ac974864a23539a97c8a8dd588ad8280bf1b42cc4989eb158bd443da2a6e852d350520a6ec56362e5314d50b889d51e7f11e2e60a49d238492912b1715b2d7492d20295172123809ac3494e5aad192404c9be8ea8f8886ecac951ea3a93764a3c9b89782ab636e1)
(br 100
(br 86
(k 7 5 10 0x2a41d5520eb09a69ec93a6aa52324650a1a5524a4a93dbb4429521fc54c4e021c240c3ad0eaa116e1a2c8e12dd0ae369675493942442e129d13945d115488f859b6ae10a4340432a2e3a91b4292949cda71a284288549d071b06d214ae21c549d4ca5310a4ca2e405173aa3cff15)
(k 8 5 12 0x891ca2a5da37498d15eb1710a2e5cb19262728489c6063d4a514a71939214e63214b3154c341323fa7423e62a95288f2762a19445d1e45c389ac41d750a6d0e23f87b2c6127d7ac4422e7d48847a14890912068ba16627f7686d11e23cfeed08ca3cdaa512747a762ae908926e8f1134e8711ae064dd52995288508598c8c11e650b94c9d448a6e85989fc41aa5da44c868434e27d24698a168a9113d3b50a1b53127a45e1aa547aa5ea2a4f5152a2c342a5ea514a986a648ba525466254854553297aa15ba1ba9114b2709d748514fe9d42a0c959192a5272a254e334514a3e2b1b))
(k 8 5 11 0x5320b031237ace486c04384911c2971432a62f237a8e125d558287f28b0503a875a0c1656e16ec6c0ed9897ca88f59cb75063b5231c2890fe4c4e19cb74ea25476c8c91c046c8ed918f5449d6228f1ba1fe56808f521add11b7a886b74eb2b4053a3d53125c3fb747aa624b87a9fdbb1b4888696c7f2471972a641853a2aa75548ed384a1d9dca0d28315186a224b456687672124b6cf4d829c450d1b82b852e194a94248dc15baad))))))))
(br 65
(br 91
(br 87
(br 118
(br 99
(br 157
(k 8 5 12 0x8b84590b74788f27b0a24291715115368550ff2d3e91542aa43a6522aa98836a1d6233c81d54d32d88931262b29a498ac62e4e48ba9a9cb743c97543cd2cf06987a2642242554c498d04908749bc6d98ac4909624a6aa50dca6929a4e6060b6691cb4d20687a1cb439cb1749124b47d24278d0c24343a4b94a88a1a1e5355349762a951ce448549a454cb61e8b842cc4214ad34b3cc10762b4867b152514c981ba442992325ca1a4ac9ed5a3260b4d1de98ce6424c496a0a98d042ea9ae715a4c6964e464a1443ab6067b2aa15574a548641e6219555569a62a91)
(k 8 5 14 0x1154442a4a0a54d273ca454894aa52a39d233310e454a996c99a1d2a39d232d23624245a987b8b8dd1fb530aa2a7211d4c23c9baad0d23c9ba1e44a6366960a14485113a8889214b6a65f8ba253e0858dd04e70c23687d9088a20b1b649ec8ba828712d4550e2b6522150320694a5b538b9a523450548a935d4e521234157c3a99f532a72d8781bb4fa19434fca4a6854c868735292a5842d4e9b2d8b939272c120e852be83a861f51ea9242968895893d13d2fa253e4b49f9ca54415ce29f2929f053da4636f514d4a88aa54eaa79392721ec698ca459e304511414a52a2728aa54eb4f0fa0ea6d272515ed2a48d7e36465054443065303095678753689520a34a469e17c95246be85999530c27b2b61f44292db7d6cbe9f0961cab11eb5ba9a54214adad8348f75ba9a462f31))
(br 103
(k 8 5 12 0x2b434a54608d2a522643915183035282f97487978b3a078b21cd29106960879568348c981c8420721454da3b50840e83390d31515534a72c121e506728552c342b41fb53878c1161a9bf4adaa9951534825b0f34c54454defd4a88acc4117538a90f4102fc5d032ecbd22b90c93f88b2631948894d4e1e50c8b4b4305633494987ca4a18472b34d18ac92873981c867653448ce49ccb4a68919ccc4326629489712e2966291a69a4508a1b15227b8b8c914a8b1421a54a43c950b63061ea5328973d84297c64921879a44a97523531318b8c51233990c0e5ef1)
(br 119
(k 8 5 12 0x9986942a7c348854fab4879ca4b53e9509f60a949104f963111c9222aaa914a50cd63312a3497b35931889558192e82262b11673d8b1139b39ee23438b88ccd4a6993292324f92227b115490f0c59cd3e5ae1064a46064e62296d1460842ac52e32535508aacb49a90afd4a917488c11154b31a994d22eb12428a97c8a9391c26162a241858a4e50ac11fa16d821e55a4c5155889caaa98d4e2e9703488a3f358b61635522f3913590b84969524225c4bc8582a50ba09525a24d29132c6c1233d1fa308fd58cc6de374a514d526525365b45252429d3318b929998c9222e11c30f10a3a8c30b0a6a93454c6a62636158c5e8629454921609d3110a521563170f245c3dc84ba514d214a42c85624a464616a1a07213adbe768f)
(br 141
(k 7 5 12 0x15f49cc93d4368368f7296ed444d5113c8f5aacb499ace2ce75b88226532720731aab04a6abe98929184ca26b6126b674c59321141b4836924895566210a549d44fa5f117ace45092d3c84ba735313952a7d820cb5f18b3913150b250b451293d4cab38369397aa3ed23252959e8a27e4f1511212a30686326624b25e7b948a192c3d8db458288298423a244786f82a951691)
(k 8 5 12 0x82c864e9990a9f07649c72ccd3ead22a455ca44d43396429511244e2a1bc8a92e069109cdbc186df219d919978a4c54b6a522632988cbc0ea4b08ea597ccd1628b2f29b1524e28b279cc86068f2422949f14aadc0e4e193219da220c93ad141e68a09172ca5924c643039780edca8503b21aa49492951522394916489190c0e864842e8ea225232f24e56c4862b5f2b7679dc0c4fa4e2632181d0e730d085b9472cb52a1ca7d25c72897a8a5476153131633fa722fc9c8c919183119494d4460b334f816331978759cc3422c4606b9)))))
(br 130
(br 99
(k 7 5 10 0x7b4854d262608b11ee233b1221f4a69fb3158c8c9d8909fac18b94d2433b99836a441745cd669a9f0a6ae53e750fd5c88598ac646e5242256c18d93b818910ad88cc44084a944a936885095a6944bac199b9c286562a4428853aa7c54d062e256a2b9ca2d0636236750a99090c2433b42976662a442a7e46dd)
(br 119
(k 8 5 12 0x2b54142c6eac448b24818c185c245286ea84648f2ad308a510336ab481d84ea4ed3323275a0844c0c2b6232315b652ee1d489a689517c894b8898a8ad247110fa95a334d22cc29f232255134140d148193115351918aac2430da4254ba3ad46163756218430e1425516a915b031baa7d44728ba52cb4455bb3106d23d5a40d4a24652cb53f4532860d142a8a5b0cb451485a8b1530ab5020eb552c4204d680921243455693e4853158c8e2329)
(k 8 5 13 0x207230da2455a7b15a2b458bf52ab91ea2562a1428586972dd0989212fc9d3e1831b2368195816e4205b299964e516369f050b961a8d8568b948cb49392ee527ac140cae8623d2f0ca4093156c442463211e850ad30a0623452562b52b968ad3746e995521848537442cb430a468b1b15f2f8c1376ce95ae66603067a516bf278d84f5835f9788f15a2b65e24489b7cc423e7ac10ea4b636113552b2a29c61aa5a192c96a8a95a663148f1ca3951f6f0bf5f979ec8692b90860d7e5f3b25a2945265a9170919a28a2c6448d24ca1d444a9444aa2918692f1630d2c363122a192f3da776f47d3606e7)))
(br 112
(k 8 5 14 0x34a144b8d225d3e610d25292f48821e7a10f5594a03032024b98502cf16a2b44d5d32daca2224496c3c8b9233489148dcf1906134c468a5dc528b59e94f484349ae5b112722455a9e9574be5a2949525a8588b9e36c5098cac5c9bc5c81d54b2b9a80ba6156cc6524ae474312995840a9490a5c2e8969750b59a9cbe3206156c5ca194394a1f212631977b94286724e51644452a46296072d2224467a1d287d4e5a12eb53da041b52ab967bd421490a5f172e59e4bd0f23d1b8088b06196a52ef84b7422f534a91743c954b890c5cad202852422c501919214bc55563398ba5572fd)
(br 136
(br 116
(k 6 5 10 0x2aac72c410396a558ec52529799e252a525e8136bd49482967b318b890a1695294a2bbca2a625159e810a113158a54da2552942445cc55ac7a1894a04284c536840a7c3f8aa2847a6956b1e7715)
(k 8 5 11 0x55cabd154984c8c60899ab481a2b148d89f1139ca96421fe5240c97c044b8a191244e073952c8431d0b9890352aa4eb0d0949d67218e755483dca445a3c1093fa969a4e4a92c652330958489560a04fa2847b0316a739a6a9429e5145898d7c94c4d8e7512e22aa122cc79ca04daf50b596815aa4d0e6b15069506072da28893145aaae5352940c56121121ecea0f67558cc5171358982c73540d162f4f25a18a44d362e1134d12e5268b35089288b53acc63753069b18ea4c5622c4b5638954c44b48796ea69740cec9e83ad553da29671625158a81a0840a7b451622c51731af9411422c52b670aaac58f5f9dc8dfaef))
(br 115
(br 148
(k 8 5 13 0xea152750a93a9b6620b66d4b83e9d496a4653d1f4d0fe1527d3a86d2469b0d0489351be8a6140ba62aad0c24250d5087b1d5521d3152a5624552d2a425715a69d474a052a2473d12b48d3484a628a9239091563ac45162a4f4a2484b1cac7ba1850c35527542bd44e6468a88a8f6ad4f92f4a849d315698297c6515309231153faa4a6a459243425e5b232068a92f29e4bd365a951151030d4b9b5624bc42d034bd2a54cf449e2a2e45c9151adea9585d344b972455530d3ab94394854f9090289b673152120bb1b8aa154223c6f0ca379fd5221a4a91b7aaa4e50fa54c658dc556209563890a15eb130a1429312e5cb0d08913ead18e951c856b1cf70915a1ad423291e3e88f1ea284fac78dc54eadd)
(br 58
(k 8 5 10 0x31c0c750b2612dd0b990836dc632e523693a721828f8592724f0b1172f0c95c86d40c8e12f50b120351459094ee0606d56ce5021eb390894a95b4d63949063a8592dd8dc548d885978a0a844ee9a5065ea58189c992e53e895d34242a52ccbc93c4e0231429aa5819b46e8dd206a50ad81cbcdb090a1819194bb944e68222741819034784b9b56285a192f116c922a52951248f563cd49c939818ca2627f72d05530d)
(br 166
(k 7 5 12 0xc5374e50f598a364848986a148698a4350a374d2971ba72889bd53548c72cec72cc58e11325e5af55c88abd6369510a2162a424e507956c547a91556a36854f83e8c5368fd22c92126e9194267a4260225b538a9151ba4bc84d867a4be02515278a944fe119424ff150d2e558845672f58d82c4da489646ec2448a24908ddb792b1438ca466a2c4428b136964b79bca294595c641fc909250a89a08fe1aa5)
(k 8 5 11 0x7aa2b5d236dd1159ea36a51ca1cb19408f58dcbc8c86142493c5502324f58dcd47285cc4e02172c98483258e081b1cd423d5ac9abba41d3455289ab14a5122ad0f21b5934540983398a84aeae37642b115281b2449d2d548dd84880c0e42a508aa458a1424c642e51422e8e590b75620db3108f369531524e4489f89b759249c9a921a7c4c486bf0352ce46292f4b545112dd1528488908535d16733552884cb52112d09772c85bb5958839562938e554b744795315648b61b3b))))
(br 103
(k 8 5 11 0x95bd4fd06d58891648c9988a53f441cfa919ac5450ca1a2d4a9ebc47a89525dfa0da64d262a22a31522262b14a97d8e262a54b5e317034984aa91396a450214398b043e850d22ad1827d349633b528a11929121658a549088ac2d2278a95eb291159c87ecb43ace52e5c8a1a83154359212f9ca1422896a5e4ecf5a09ad124bd5934bc54a1418a9e2a11319c86945a96462148ac340d29712e618a8348e2970695352e655aac41a56a4bc694284ecd2973292f12d9da5e45d23a68a2c5e866978a9652dd)
(k 8 5 11 0x3c662f512227d3156c547887d4294d36848d3428941244db438ab9435915569211fa8a9a41d45d8a85d0aa7542d054229a9c86b44dbc548854497d3edd0857e8a69749c9f4479b6622845151efd6ebbc284509d5fa286122841a5427507550a262a4842ac5440a334522a349d42f94298ac5ca2b491404dd0f14ee4281a32e5119b791618f3b1179ca334542863ced52fd77c8c72a12262e926a14b2da6c262a22ea539429b438ac251e4c44b686245030939652314b516a72916a51ca16a91129a1a54bb3d129729298aab44a8ad315222772106990aaf4352cb5e30b)))))))
(br 99
(br 122
(br 84
(k 8 5 13 0x13510b310fd112dd9a835bc422692dd968691fc50dbaf12ea46f1e9ea1b510a788ef72d98b5437626af89692d2fc4e76e729e53e2a0e9a4c56561d287a1e5a46c5262b2b29e456072d8b890c5c4388790827e87218bb74a7c1e6a20e40e2b2b21e2e3159ccb453e5687843945d21ae73219dbb476a2a22b5f2f8ed4544688776ce42548d76cee429a86d234afb9e631120e46c9691b89c55ce15f8dddc192479c6a74f08528a223d9cf3b091a19152566b26a4e69f1ba988f139a9abe6b9dc1dda10a9c83fa7ce2c91218b92b4ec9d9ae0e17c4a8893d91b4f8dbb4969390be5527e2612a5f0bf5f8db55bb2923648494c1dda45d0726a4f4a3ca69f1b6ea0705)
(k 8 5 13 0x111394308769462a1da611cab93787d3f59e8b0eda58758a91239c8ab95724248b99ee90518aa13472d4fa7f2421bd9222e9d97d124b48926294c55ce25ae772a141451a4146ea3c44573079d878dfe2641c469073ece44560f3b147bfc4cfe45446c45055a8dd14476844c5dba23e7a374511826ec5c976326273a233b0c94a5bb131da2c90745d13649f48ba22b1abe46c54662958c99dc5c8b864c5e765b1fa949312633b8b876b053988d4d136a97d0a9f26a2c478cd5d225af10cf48ba5aa2771510b3506d8a87522add42cc5924ac8d891215126ecd489cedce2bf1b242e988881c260a44c8b858696918992d8385b561a9cb62ae910a1f62ae711752c46d17a3c56c244daa3c4899f44692b738fa6d9c8d516d28b241fca21e98c2ba0a4b5396a9246a9927d42b7652a1))
(br 92
(k 8 5 12 0x19425af14c91527d92691298a9525047ea2b2322b2922a3f64694cc422e49246458ab2455cff054ca14455174f89dc5c3fa650a04ecae7f4c9628582b94488751134c9530d6e82668221457ebb1b94c649dc35ca2c51110a4ad330755492c54a9b3b46b0454a3627d1b99b760ae71322555212a992d8c11538aca421d2b2d10f9691533e725b88860c4486cadce16cf10c146c4419e8d48c0c60b9c2d9e21828d88888b05ce9f107456061e622ada28991174cbc4a996c114870aad7e365b8ac4409f72c64c2e70fe0b628a3c23522cf568c119e43a45330398830bf43785b3f8c916c34d1cdb151319ca061a5e2206969f41d4b6958a84a8cb2d22a694588d39d22990d240c679fb39958e594821ac4479a62aad12b7387f08f8a895c560f5134aa676ed)
(br 132
(k 7 5 10 0x2845689581b542a4a2a8592dd0cf4b44553967a85bb2904ac0e9a0af236ec141d4589b55a44d231155088f12a7f54ca5ba2626d2b46e8fe3ca7daa29b3382b9c36a1a2c41de6d88dd52a444f11033490540e565b21a7950858dba3765a81b5412a237ea2a2c4d52471574c44889bb0554a1c4a55a648cf2a5aa82845652ad11e3f923454891128a9fd52d529a3f8a999c15ce91)
(k 8 5 12 0x59cb3a84e915216791bf542246fd42b7442877a76851928aa85ba264a174b3c7e93e22a4532542d504cc05ba4e54d8a8a118a992a46d374de11747133b3b743768f7f4fb9c90942142fd7788aa845896b29678950614ab3c284c22d52354d1c62ba62210f44cb4691fa4c4779ba6954a544a5e21d4c2096ca44a4c25f6ed3c45652ef54878b74f2a16aa1c04ee52698ab3dd22b444c35ce25a59d0f9dba4e725a0fead8aa1aa915a3e94b43e7648d290ad94c55e286a85aa91))))
(br 115
(br 96
(br 82
(k 8 5 14 0x8dcc5213f827428479f474cf4479138dd36720fe5d4fa56f50b990a0227a9913d4c93d2ba5c974eb418cb944e4a7cbe2244e022473b09f89d34899fe12d504ba7c89931b787fafc6c4e4ca81cbe222153b08598d4d11286246630313d7a89f89c6e42ed29e4468a262d53f941354ba4846acac6f2c24acb0c84928f25646c3baf9fcfa0fee927ca9262d5152516731b76c5427c999093aa068a2140e6428d222ed5c8ed242f50be12e8f8cc9e3705)
(k 8 5 11 0x6db186790d4c32899809fc549ab0911a0ff137687f40c3e8857698c40ddb134ca441093fa353e3543a9236aa7dba26501253197283fa548512a9f0653188dcad321fc484ca891d53edd0651d47f548939fd3e8d828991454fc4c4f9435142a4eb418dc14979314e4fe42c82a643aa7e660fa97a2c45dab920a2447f8d8998991b48ca0a4211f157687f82c9c88923849cb2fbd84923c22636ed2720fb1146e62d507f2e4ea11e6d25e446367f6a92f485daa90ca23cfe3744bcbf1b428479fd5217ca09228123e2a99a98d501fd528f76c548d91b2e64305958b913223c5f4296c37484a425d5c9fd3ef5))
(br 84
(br 106
(k 8 5 12 0x4bc20cae9e899bc4a9122197c44c44a5b111ba988ea37513055c85f2c7117095327d2f15a48d056e896133302492921d3cde096c4d3312e4466739a9d3c828a5869238499254d7b7acbcbe479b426305569da11f230c682cc65a20aad06d17e9f138a86f2528abb444c9cbb69e4145f9789798c829bc4b0d44a44999098193142d15131afc6ec625f31456761ba252dd5c86552d9c4a5ba4366250c449bb31849310c6918ad7e267f)
(br 92
(k 7 5 11 0xe513ef52528c8976ebb427d2e23dbb0504929e953793e42432b744325a244654a39450676a5868e1273117a93b49c3894ae510193cb60a12a3d4d29712f37a96d21419da9452b9442ac62948d47c1662504ed18ce11da3d495a151b2908d90a3646d4393c15ba7f0be2129514a2f9ca82cc4fe75)
(br 134
(k 8 5 12 0x4b9d46e86d242ddaf9fc8a8ea215bb091059888b3a9124bd1508646a244b85fa89d64225c75368899a44c64e8f0262853187d4c92446996a65f3fbd48291a11eed8a87d1952e44a441a516097a1c14416022bf039ccee4240c42e733b0be9736833c843893520245c85633b12f3392181c151213e5913e551b43792437837a2d099085f36ac4ea42d0928e28f2f8289884bacc152fa1c9c17d01afc4c2f84e6433197cecfea5)
(k 8 5 12 0x1399aa2add08d1fdca2660a9103fce5bae125e53d150fa27d156ea5c97c16422348948896c542492f34b74a397cfef50e513e2b4dd3fc15c2245ea9389159c25ca576a7e2638481c9c4487a94a893fd7cbe1bc44c4c3762767131224fe41482a94e13d65e5f32c6c8286923715768dd1230584818dda34a5c4590dea0d29720a6d20aad0f2dd70884a0aa51c220b3352924254dd25c7d12b4b97dea375c222b035846eb842fc154b21588115b0d5e565f1ba21303a190b4245694ae9b0c9c14a98c0e4e14aed3d4dd2fcbcfe8f))))
(br 72
(k 7 5 10 0x6f36927509841b55a2685f2942fcbcce262a53f849e3686c649931a14466460daad988992762770d4c9018c9fd4b031aa46c81a3727069569851e1da633f876a640fe995ccac86c0c4c90d46e5621b53819565e9724ea4899296be24727132f5a69ab15)
(k 8 5 15 0x8cab409719569b4374d222add4f8215ba0fe379251b8a9a532f521a8088da1a859089dc5429f054549248d0d90c9d3223d2721a4864f2f8c88f0df2f11f3315b4788fa7c9c27e2a0ff156a96740e1b3b9ca944ee1a4364224e9dc340bf3b86c86721fd21204978fe4364240c86c847f2ac9d322b482a1490c9e322de97c1453d5a4bed223c5f3691b4bcff190be1d499478a1c6e0b217081029f2aa64949293493b4cc35ea04bdda4cc3519a9a466b13e6113b35a9e17e5f6909da942fac61a294618c9b42326327e4e54ca987181c3519979fc1b5624344654a414ab27388b110b0d0918e4d67d4cc857297))))
(br 103
(br 90
(br 112
(k 8 5 13 0x2075d40480b74f52627abf48c8a110948ab6064bcb4918a181a9a0d287294e20a5439b622254910d28756d141662e3245696cc24449da5f45162424989fa4ae1359a997d0a45c5f2862da1cf514d84852cbd0f2d81a3c0fb113ca9240c8f12d12d2cd650a4b606a50b196a469784b544292f9d92f808286a2a2a1490a261a440a54b18ba5c58c5f8b94d206274b22e45e8a90c0dea0aea11a4535ba35840cbca10aa69a9a1c328dab11433ea9a22e7d8888f29a40a455a6107b4bc922ab2f2c8ad34a141642e95d4a21e0253487a3865142348ec195223da055b0396843cb4125420e3451a4874b9ec51c5b1fc8f8192d4ad4a0f46953d2f0910e3095d28745428970439c55b4581c05ab29)
(k 8 5 12 0x44881d361240ca2abb3b94a944488923e0a235e227a58c4488a26764ec29622d58994d12f319134be2345115a3a5e85897c0e228f22af184bbc949534ed2e1ab291296ac354209db56522161aa1252973e834a5c596564ae0ea112b0d24b50f294bb56124ad6122e89a5c5091e1a421e974d2c2a11438ba2644d0e9794ac5ea22e42c349dacaf113b808f578a249592d243574ae162772b262f191c242484bcae5908b9d9ea694b87a9439d9a5e22433b1079dbc4724346aa032d25af532907121424d216caea8a8b42cec41e1225e42f595ca54add))
(br 96
(k 8 5 13 0x41442a1a42c916ac4c7493123c4441d68b316aa248aba5daf50b926225f2b23e429cbd5da992724561240c21f6d36cee522224ed010db1194b5442e520968f0a3a7b2f81ca613050d5988a1a292e9086ac0d23157781034d4893b50c544887f2426d4786d78bd5d245d434bc4bccd0325622b2b2f82cb55434ce221725928e8bd8c1a486c84b25f81cc488aba9c91545e6221b4110d3fcc4a0ce65645c97a2f531419cc3642f504ce62b92868bce61a1eb2f889318a92b087033bc40cb640ce23b949171b481cacb6ce440d391dca494a1e5048d9cc36433b24251e6210a1dcec4c696a18429a42f953339b68f0394c4ddaa5)
(k 7 5 12 0x12906d949176abd44b496a15ba04bcca21e8aa53431acd24b8bb75ea9922a45d09968b1c5dea23284ccc242dd8b90f2c717a1bd44865e3b6c7032592d0a140dda4522ad5438a1b74ed1410aa71195ba2076d2e5da4510f6e87122b4d7695c36845c3e521b46b84b5480a12868358b7171dea1ca5ba22a90d35da0ac9b50a484a290190d0dbb171154869aed1de4568729259a676a5)))
(br 112
(k 8 5 13 0x154569b4484b24b53229f1b8c93b81a943b5421c5191a55a3b49906535c66d213250e5a9d96e4212da988525c6c4ee43438783486942c84284f3050509ae5b1936a5c8c903979216294a237012526191a445365a4b612247038083092f2d888972326920a56a8425e330327a568ad96c468a2c4a124612f19a984ba8691cb62261075568adb0817e3261969ba850e94b89ecbc91b94ea39563034789715a4f6064be5b1927a25d2396c049e835c644f9e65b118d8792621e6470512e07d9ea5c7513e1f52e61748f3116aad46e8dd058f0b2152bb480b9488a42658d90525297a0add0a16e94a284da3750aed1ba485dab108b349851e09a890a5268a536a1c14b575acf46e8dd429318896391c15aaa9)
(br 82
(br 136
(k 7 5 10 0x90c1476c6c42a2a214e976905242ed58a3c859121b62a0da43c9a8721e899686d8990f123a388b8790f44cb676d524225282a3487bb50a12194c141ed1e32bb41a45ed536894945a98d5b19ac40c24769314a5ab13339195346ac3c4eddb214bb0482836ac4896a847c169a152d528ae911b449031a55284c567a42409ad534aa434a02650d284c549d86743a1e4063646a265ab5)
(k 8 5 12 0x4a472aa4369222aaa6b74a1a42e545bc4898a91caaaa2e161830f252f180b5425ca989a42ed1e25a844d328b5489d84d4b88991394ccd52f16a94d4ec35626a976cb47888ab548a9aaf13390506d7886d2062a1ab2d4499d6a17c9692d6abc42d65b154892f11e94cec8d89dc8582ed2524a676d54ba843c626277212132f1161132f5ad160a0ce54c4c153479494798c544ee5646d532176c0c7293b1ba4569a2c4c194c251e252dd45535132729132d0c118313ab8c12d6774d78881cec81b0422f578c9522a67640c949acaeac6128f82887cec51e064cb047283965f3181c6c4be320d6a99da3dda3c44484b62f318aaa47890330626514f112d769613c6267121f0b9dca5aa85))
(k 8 5 12 0xfd40d11514f122a78931455aaa10d2649d22732d222968a0d2dfb310fd34c5453e5a4a62a0dd30a5662676aaa4409da971ba45d0b6a86eca53210221daaa15a8888ed94c6d521aadd2a5162d49cbf48786d43e36ed4b9f48a92d25315788fd648a1224a9152f11495a89dc8d52fd6a894c54a0a5ad52062372150b05da910c96e8a1608b122a4890c50d4d8aa0444992f15a92d04b9d56b4d10325ca6c556a814a48a91522a8f5aa1e2209797c451530422a873a982246c28f276508b1428a11ba8597a2260ca60b09)))))))
(br 99
(br 79
(br 118
(br 122
(k 8 5 12 0x1430ea8507542b0427a368b83a9643aa250ac51170f31b41d0a6289d0fa354be236a3d45ae8513a710d2c53d890921243352f84b58a5f8ba1512b125a234e62744ea351e1cc4e8eaa89fd82b90b6ca6c23262a07135c548bb55ba1341853a3aba4438553a9c41d55e374be85449110d32122a4f6431710b051554f4be8b869909113c921829d582222752364fe230522a889693263696ca42431160a2a4448aa22554167ee70be4a50f46c94c466612c9fca6c74715e376862be364a46ecd4748e99aa533fb1c5cf6a9)
(br 107
(k 7 5 10 0x8f46c22afd8da2450c44cce2210a44e3e36b114331f1b44aa43f51b57854c44af8386c95f1b085a68a93ac45121fa9d222274858383c98caf8dac4f75308920f5f0bf194289d224e22da85628d927519099a1a25721f488b155e20e57a236d2255323)
(br 92
(k 8 5 13 0x890e727b049191b48db30715e4a5152472d83a375127219f3941e528a9390e2790873193c21d3a23494ded836d139304cb1588d0c2be7209d4787322e87238888708f679ce5afd10712a4ec46322465b7e88cb644ec441852a8abf59e4548ca222540ab194ad44889d5b24462a287231236cd45facf56839bf43c4fd9196c3f8492a824994754ec44e74c8568eaaf0d93a9335111132a2a4460a4ebf439ea20bf11329070beaac44ea1fce782a358331)
(k 7 5 11 0xea851070ea3c907a9d0d9ead1122b4d2364a0a14eac1117a19354b6a626e850f64e60ead1b244512c191bf4434d246c9b9d26956822f2148ca645d818db043090d3f445e97112a9ec444ea8544b142750a2a3075694322450c54db30767ab4308554488910725b3c92274ea850ea1d50a1d4348853ad4e86c13f84555fa1cdc0bf5f8d9114566f532be8382b582d99bc8dfb31))))
(br 106
(k 8 5 13 0x2846296c0e77f54b9c3f942739371ba855a886a2a3955ae72981299aac62ae78d9f41e59e589354150e18aad05328aa43155a5b15246873968c52628d2da1e221e4478f67d13a3e88f11343388a19f4feb103a94c9a4543a94d0ea973c2438931224fe48ca15a89a9432320e41d0aa978b5c18b6f2575d1e43d92b9aa76120fe6b8e67918a45dd217cae98a89a88d71ae633ca165a7e86ec4d5f026f33afb9ca3b5e37112228dc141d4b0d461a1123dc367e2760e28e536eca498a224c4c94d6a22253596826a7911285b19ec471726e6b89bcd488b5cdd0618ba22c1478448b1274f212cc94450a5f3d896ca51183ced52f5)
(br 115
(br 136
(k 7 5 14 0xad0569532d34a1a2150d26e9189bb649ca159e4158254e2aad123679158d83a9c46cb14f69da28304fe11530a84999d552ad98abc478ad918ad11aa915a47d4c0753dab5533382c245688db051a2b450e8a9d86ae49b92a0ea7f4281d58a1ee868586933103434553a45450d3f42c3450d9e9d589720553a93b4111b4483da36899eb15823248b9392863dcfd0b0d05f0bec127e4ce8e7b3aa7447a3552f5)
(k 8 5 12 0x67c4c33e261edcb192c6324f70d1522a5bb09064aa67658d9e10a1fd9e538983c953094386e9bc33e86456528106586a2ac9578cf252dd5cce4232e54c82352a1559cd0ceb090fe8c86ea034346572e507b57c565208ca16b2af0ad23e32b982b048c8cf4b49694e2605489d91a3d630944e2a314c913a4b6268488f8aac4479170fb1558aa5eae90a9252252e9589462a45c98a2e54e53151313ac348a8ad60c155e123b3c6444c35055c854d0ab12524366a4d4ea4d5d2a9075549ec4e96211b35548c92a49b89bc4cd229ac52a4beb142a244f59225a5091e89aa65315305eb1b))
(br 100
(k 7 5 10 0x8516b3b085348a7177e8349fd13276fd57ba45a9075c93b2761c647072428b834a149d06942a2646fd57b941cc8a9a6120d33b0a713548485fb155c82ec548b923b3d0c3da764ee2e4242dd0e46fd2464a442505b0c8e770757b74429157491b82842ac40c3433dad44ed1a4ed0aa910a2356ae9888853f42a66add0fa22a857e91b236855788d5aba62ef5)
(k 8 5 13 0x11b12d42c1c20ea9b5e6a2e42e647317eb9418cf544484bf4f61c4b9232d70a942902f583b649a875015676713dabe222143a95f1726a1fd353a973115684a8b7ced5f4313557c5c5042a8553a93d5e12a42ac54183c8dfa11efd12383a344ddfaaf4260a2348111b050af9abf4c17a8f5109468b54e51594a0ab913582abc5a898c1572fd0af9a8af0739da03431fc8d94848dfaaf82ab5ba09d8a92d215fb431fa4458b0926210b5996a6a4b48125b131433fc56524549d88bd4298629cc364e73509d62c4612ad115a1896bd4fd1ea7ecd5622048a8a8ac4e2f59493b1c42143fa7686f51213d8ad21440a7686c588abdd2cf)))))
(br 87
(br 103
(br 61
(k 7 5 12 0xe928699bb43a50345145027d15b30d029c3dd2f5466222050728658cde6cc466a71040bd45691928b2d40ba622c50d95887588845ec74376bf42b66a8289d2a2ad768c94168a3a483c14e222ee94149689dc0c8bd0e428cbb58a91)
(k 8 5 13 0x3b4739d476b046c8852748cb66671120a54ddafd0c98b864c549aa332b0c94ec5dd2465174155a13a6cbf4275fa6c862c45cead9183accc8c89522aad9a87eb262e0dd56a560b530315cf115698227488869a293ad97ec8ca7570a1649b2123011920759cb253b0d73982464b126a54e5287a2ef50d21fc3f93164a75628bc55d23a474ac43666a366469d7e8f5272c515a9d48c568871318aac53a2c49693ac59dba45885cac6fd4eb6622073a1e76e90e707537d4e6236490bf676ad244455d22b4ea4c6324e51507542d05fa9d76d0c5093a416420d950c148abb4ea4548aa54714089d1c45088acc48a851ba50982389d481a086c91948c98c548576bf43755a8ca84465da1daad40a44d23f4f503fd0dea13af588ba56307))
(br 100
(k 8 5 11 0x152749ed0d0d27ec546ea2b050f67e9d3110a935cea46d111ba98ca43b9cb5b1ba91af8a11da77a7447c444168a415ca2873b415da2c47baf89d23c9cb96aefd43c8c569d2a78a12a4748a936835bf5ba690e928ac51e1bafd2b46ed5c11291429412b4710512750aa928290bf5bb1b0dd7e869274fd152ed8d88a93afd7497cdf170f622a7f2a5da2a5456e9152a5ea1d44886f98bb42443aaa62e4548aaa43dd7e52f54281d4fea91743da2a9d8887b1228510a238893fbb48ca2a9d748a913a7b2322a4f6ed15228a9d80854c8e12dd1132372913b238c91711e809d4fe42491c444a6271b54c555ae7)
(k 7 5 10 0xfd72a1412328a3dfa871ec9889cbf60e2a636464a98293110f8da143f4be9d8b8f52763d436686fd8ba74f60fd8b8e59d9ec32882aa62a454a98b87d91a3d0eed26a3b66254c4b13b557a8f53b5152a4455ea51478276325497c918a98a92d4e662858891b07d549db312362a66e13a81425319c8f5958952748f9dc55d2e7)))
(br 71
(br 115
(k 8 5 11 0x48d1519282c643f9aa9111a8720a6aa4641410e9d9ab559e254ad10e9d8aac46e850c460a21c91c459208d82c456210e7b48c36c547f21ab16aaa42228d5088d11aa1a8896c5c96ba48b89d99a871167a2a17c9d10d369ba4ea1c8da2a3fb242f911a384b3f91b6ea3443486d46b243511a787d28eed13b1146e2ab154bd47a813c713ac450e4343750d3a8c14250d46ab6a21da951396788d6090ead1da72a7632434f51eaed23705131a7c4552b9)
(br 103
(k 7 5 11 0x21ca1222445d26c8e950ac491911222b19a5238189196c91c544691177c0d0e1de692470344488b64e64d48d3746e8dd9cca46cc44349119ab5676ad04b50b17213353f495a0a10b351cdd24b5fad958bd44460a445177e8b121b291fb114e91122242ac48ba3488bf55a091a35fa9d085415fa3648546ab5ba2728d2323f48746b64469b21fc6ccac888951fe771534ab5dab9)
(k 8 5 12 0xd9152ef1b2fd06e9a6422d499aa4e9262ef88b247e88aa226954854c555a444791117a9ec3f50d0e63f4b70fa1c5562ed0b1968ed0d309948dd0dd54bb61a42477aa45a95284cb494ac699cfe222c434aa4222a934c262ad50d22b4568ef8889d2b54287648a91322a6126f6a8fd22a4edfa254be693942350e0a120b0337b54468a9215db1177b5c34c2563230d91030957e97cd2ed5886eab4378fd2b5ba856483f5baa91e24c5ba4a43195136cc4dd1ba374d6c937836cc46486b34b750e37420984f6d506f748fe18e6a3a55221ae5051a192d46d52ed8a840dda9d1aa12a69455daa93dac5eb17)))
(k 7 5 10 0x28522d51aa3946c9079dbb572b11aa509ea1aa38a744ad05429fa2774313b1174bd56224676842b662210ad910b1111aed7ea7445646235da995cb3c3f84eb561217c4292b67b5489862cee2ae91aa3143a4fa7f5094d1b7a86d46c898dd489fd5ae7))))
(br 103
(br 87
(br 126
(br 78
(k 8 5 14 0xe13b49793b37b24316867a8e13b4593d49e2c4ed0c990c2c58c5ce63262a5d1171bc27e4697b75921bd0f09f32a5c19442cea45e8ac928902737095350c204e66f768e11023b62a1026ed5ca29db1539b266aad028c45c2384ea1c2b5408709d47aa040fb393ab6562711da14428ab6421230b245c97412ab253e09e22e332c954ea1e55309eb925c64ba5628525e7691125eed1936d2a93925a97c45c22723b4e98aa7c09f0b70a2276c84a68b19ac5ec631436622971923b9312ea16664542da2a42ac61e2c470a042d90b35445ea7b)
(br 74
(k 6 5 9 0x3cb8437b047486f60869153859159aba562364e11a68a731533793e45d0558ae44d5622c66e2466f60891122e13a55a81)
(k 8 5 14 0x3a456bb4768ed898c50923cab68a811b24ccd988c349b91916311998dd2c45685fafcce5e242e19dae448cfa232d931445cfae9588e13a4708e183c2482891d1592dd276839d335569cc4d4ea5c822eed2aa04b16287d1c4709da6e90d9a95476b147556ce44466e4d4b1748a2cd42e687051055cc8dba1a460a042055ab976c54768c93856a09ae13b55a3b41da45cff43a2b24b1398b53761a851d2225da4441e4773d93eed07693cea896081019ac24e242b856a27c3b55a58d4c628829c29f1a55a58d0ce61d4f51b3118686ec142b622e115aed2a6414e1a18dd978e108970c44e28710ab15c874b1448dc2b5135425c2315d32f1b282898bb474c265ec10e15a9ed0297076c550e42c649da875c87ab24ad11776b14348b520ac53da5c4d5d21ecad76c550291)))
(br 86
(br 112
(k 8 5 14 0x13ce29f2e4073cd6334540a441ed2f8b9439d8919d2c5889230811bd0f24687358c9430ba8bcd450e7b113748b8758c92f0ea9793d72ed9ca741174eb262213f351335766b45032d15179aa76324bdba324ac85093f59a2c6450c759886920e40d9c75a2ae60ab51118293313b2b1114d53b2f62897c8e03091da4244ba87050c942bb66e10a9f14327e6ec53989f0a27b1d264cec8c9434dca1914a19ec6f232ae9459335192dd28650e3227c81cbe2e2327b0f7430eb2f28bb53a13e27ceb055cc8434a864be1e1a4e614432a1335212748b61b543112728c88ccce229f11948a1d3a4049a89786d03a9c644ec8a13c3da5ea69b6329d4089109184809e7b30cd454cb7c44f65d8ca742e93e27d2fac88ccbc42e329d2528ca6a9f308a12334381a056a27c88a75732d)
(br 118
(k 7 5 11 0x9c89d32c3497a760de9d5cc44a59b214b03a28a52229f9cca43a50a9c837a749f64c84509114a513143314fc54254ea48490c5c1950a255b32925290cbd3f5113a1ce9d3a9214543c90a45d0d22d153f3508ad0c9aa728acc53a27c43a54a59239ca7440a44a193f155cc64073a2c458246442c367225e793241853e7310a3cc3642c5)
(k 8 5 14 0x4b496c444d522812322450226e3b648c9048b16ae8180c54a294a1a62210a12f9ca74eb115c9134644a4da8bc548b82d9f4f626b190da4a4c22e4ba1866b39a193526b0997a75930d03fa7c889098acdca192a48a05822574525f3342c206479996f2468a42e5b435cc14308b934825cd21bc734e49aa7c9aa32973ac461ad92322873b2324ee8729528a1ca44e89dabc2c13f312632912134d16867f648a2a2a912424d62a3994526b1540a9445e4210a9f1219da762ac912e0d2854f89710a9f0c234d14e6185021749da8a814ec458ae90b5948c98a81d642b9828c99a826b158bb2422a9f5cc14214849c4509bd9252ca4fedd)))
(br 116
(br 118
(k 6 5 9 0x2321fd0a9122e8a917709158ca74398650ca854fb04a1a5a2952d8787b88852839e7613f0fa9c866f43399191132271948cb502c5)
(br 98
(k 7 5 11 0x1094548ab244ed0b8aa948787b88a5c9691525439e424d65b431f845582a521e8cb8428733bb82153f439dc468a731824d68a8888994d4d632919693b45cc928b3512b63091a6a6a5362e1b623431227b8aa048a83ea45920d2490b67d5282066a7d4b46487d52bd62ef1232266a2c65024ac90c5c258598ad0c25cbca18849c5c25d528a2c64466160ff438bc55924554525e438f652a5c8ca2a96a06229d)
(k 8 5 11 0x13527a84c2c9ed8ca6885071a9b04fb0727a22c653684a6766d5893b45c2853b3eca583430f61ecb611c576873187883a863dc2e321b43ec3ce214c88d0c8c8aea2f114a687313f87b2271945c2270b8c82e955452ba8b8a50b29f0cab19dcc4ff4364a747890f3892f22f31456161b2951022062a43d154293145d296c9f48aa5243dc32d1118785d2224a62a4b3f81ee972912fa4c2443e8694c561670a75620fe48c54f122a4548abc67a852522052212317789f592f5)))
(br 96
(k 8 5 11 0xa18a1a5e1ab51021022067a9f9b8429029f8689f1374fc2c4f9022544a9f68ac5739b3111374364227c4253e732b284a06464540ff114aae44a6862869540cf4489194a9b5ce05d4fae49e8a193ce24ba0414ba1ae46d3a90b40a55b30510231519287297884f686730923688cc155712f2f9ea05ce21255e8a94c649ba5239c2c4e44fa573785bd5b2a50d92454a296a520a32a153e0f10966942a7ea209cd0e8a82c8c4cd3e294435129ca7e862730d3dc84297458889bc4521878f122f0d9ccbd8aed)
(br 136
(k 8 5 14 0x7aa1a435153ead48a86d70a944f9025153b6ca74484d9589431333e90d096d2caa7d40b64e15a8a19331172433ba1c35b20c29d9b5c2b54b84b40e5af3d70ad44553936b145660676c354228a550c9a28897ab142334332a1e52c64652408f303aa9634d4aacb4409558c9924852d4d673436281e5354fd0c3c862d1697177ab84ed1391f4ea2c43ea5c556172d5ab653a7b07d9a83fa42a2a7ce64ce1a27c82a1aa509c9d5ea9d13b3504fa72f5259431249d9a9fc4e55d7a9434b445ce61b0b095398890f52c54239ce61a324974eb15ce14ab5073ae6ba1ce0a6d09f2e56a1cd8b2d1091ed2e12e892e5ea9d708508654f8f6890e72d09f39ce5da85)
(k 8 5 12 0x789745aa44364ba54d3376a74273439487aa74a6ad5b30b048d35020eaed1359093994bd53ae122a6c8f5414709d441515a19f44560a48db2b16e8d943494a46dd2321e329649190dd94bc64648c94b766a7d5a835a0a3ead478b75224a46d2443e94391bc49d929414dae116a48935121a1ca5e2dd5281d61b0b3847091542e5258a94b2858b85093a8b116329385bb232527087d3d4e140cd53a7107521b0521b0b7a828b2352ca45cc14228f54f953528b95460a7f6e8917689d0b96e8989253b2128a0f6529adba4eca4ed16fa285cb745cd76430512a1ba76a94e61db314e945c285))))))
(br 75
(br 88
(k 8 5 12 0x1af0d09ac3dc221f3590bd43757221cef849c2ad03fa661e8a88aa5ee725a23d2f0e697cce46e184b544b6461ce84a1ca58a8529fc45e46e17aba429626555ea11ef544c639aa3244c3fbd519748d511e6aa95df1108f77834ca4445156bbbc82896c8e12e16aad41d42e6874707143cd61a1fc918738ba75d24648f0f60e28cb5cdb0516a18e6a13b27a1572267196bc3622d90dd3550e0ea3486996c25c224642622872e41b49643d0a48c6d0da354e67724644e1e8596b841ce2e0494ccd489c8dc25051774bd53a13a750a6950ef9dc44414f623ce70926a25439a748bd0e46f50d21a51e428f58ba464648582ae5b2fd)
(br 92
(k 8 5 15 0x1b2ad1ced51ba6a8dd3568e2b5da9913a568e73d5aa374f51aa3762a275eb471cf114c8d520ad920a86a42e70e71cef54453a1eb17415116c8f18a9248b8d788c3c358ad1ced5328d522ef5b08d935cf10950b3b528919e2990634a5ea39e1a8aa9439d5b05123828c186a2ad50f5738b5415b31138d0c11f112230d26660c15b22943654a2955b057392d14b6cab4c1a961168f6cc45db191da45c91c85ea3b55a1332f10e4796c4389914a852b97d7393ef588834cb43492f81a1c8089d7a86923c8596c4425b178292d2024988b556ae1085709aa45e0a22ed525e89a2ee11b23650f05a38328693d50ee1918d9113708e113170cecd245deab54081960225b2f21c2da7d3ae11022553ed988856c444445997a74568ce408594fb65dafd)
(br 90
(br 106
(k 7 5 10 0x10d4442767625b0d6e84909d9dbc66b2927a4088534842c8e2a25a651238ad24c1a2622071a183e8ee34d0e531578b5c27c924be1e15d3e83e9c67a498884f4ea88c8c6b90f2934b841a4fa25e9d9a8fd6e93513a54c9d9bcb4525fa2765a1a653110756b92d94c8dc309)
(k 8 5 13 0x10512d9487d51d031479692e320a1246699692381a1c13b099690312e8e40e465513b84850cb6335997b84a19436c8a8bd42061ad7829054a482b646cc6482bbd4ac1212424d73b881102d782844d021f427886812c8751ec9d13b8992d91a04ee23d0b09226918d7409a5c2fd0d213f231172911f5d3898a2772143497a05fa1af2f1ae8f0609f6123f484a7dae8108784a94ac86bbf65e1aefd409a5de26b092869f0a1c34ca6910e6b8879a84b4fad78c9edb221c8499425b292b9ae10f3890309c1840cb440bf4cb2f09d5690a05b948e2ad214ca9f0a19d42b65b29329a43e8b640942081809436b9f53d249ea2272d0fa87913408a79f543291ae43d0e4cf060ea4b8bd163221c4a6067d284258fa818487507d96ca481349edc311))
(k 8 5 14 0x39d23445352230922226a7b25e3d9324b279112850ee10629d622252779ec9176882bf4364fa829d61222f0144443e2e276421a53788bd474a224453b94c5456c150d2524549cbd5ae13af5415ce13790bd5d271109959393a450b9e421238889d90b9c3d5617387ab9cb33909bc85eae9a19090d61ac435da599ca133b1e23a6ee43488a42999d8e98492c9090d44672d797b148286bca62a444a295b053491513b116a90310b3b0d73ea0a1cc444b33b769a444676d54790912a7315b130fa82913768f1209a481a22d53392144482c248892c48622d70514d3116a921445db3b97bbc748a1207291424ad1ee78a897b9d0135c73ab60a86c654ac1))))
(br 90
(br 136
(k 8 5 14 0xfa42c3438a0421e1635c96c2e0e10f4b10a96b5e86d910125e75ae83087d1865aad050ce23092d5a2627d8284d96b56964b4268fa3cb550ae116211eb13089b9750a1fca512d6b8fe611163f489c25ae8577809f4397a0e4784084d6a8d523cc32dccd2c848ad3f5924a4d285709944090b35db228425a4d3c8d71e50ad50790c21e662aecd49a9d7086bb649da2e0d59ad2e264dc2f8f21150ed599b84b67b10b478fa1f646102792527f26e2c33142a2e86163117433cb5c47c25df15)
(br 106
(k 7 5 12 0x1e23f9c3292866b89ec05c25c8f1454709fc9a9ba44dc285849432c691885039b6a341dea67f9aa5ef10ee50e2621612e194cec829720819abc6122e62e1fa84b862644c4d4b6872521de4fd1e5b91b5cb98ad242e4fe44c857e8455af49778851025266b1345d0514742c25c32d)
(k 8 5 13 0xd910ae11727f10a2e5ba10f2d27a2061264cedc32f2768c8f5978851b3174bcfe09e90bd44789bb5ce24689e3f8a8bd491a42d7a1b660a04f4084f696d782b6652c11293e9050389e6864b4b72307f163324e290d0e2b297a87aa9458a5b231023d50a163859f5e3290e248c3dcb5ae22c7d2427f0fea185f47a15eb056c93514a455eb0b08552915534857a8b11359da2c7a90b43388ff296e842871215ea1ea712528545d0c7a8f594a327d70c1c13b131159bb5dde0fe455eab16e92122e1ee5b4b05f0f6699d9317a8acac4468d34b969840f25b259216486147a15c2fd)))
(br 96
(k 8 5 11 0x11121ad900ff4388a745687346c15ce12afd3d4465fa1cd1b056c84251ae76a8e7365131b27315339a2645d137383a9ceada89fc82a342748ba5f4b88bf5dab91ea769aa44474cec769ea3d1eaf1978f519519478e91af071ae20b59838209c51f0b428769ab4b1d3090d77a911a593b35e0f150ef13af5435079dbc48491322b3b949411b2514e8ef35de26aa14fe1b3192544dcbe45632e71056c8f520ad9858d98cc1c7a81291492dd2853f82cc448c8b2e724845c7598bb445e16f56cd0ce6a5)
(br 108
(k 8 5 11 0x13b20a1d41d23f9ccea9d20e857ec24428858890b86b5c1c64648c51ca6c8c967113a9489d416427f42823e627d2ba9d09d4298c949c48ba527f74840842d053a216121ce862827383c8c9689a9ce87177ebd4889ba37488a52eda28ed08d4eca5ea0e66b9f48d06ed14fa7f82882c65237e888d04769fa296225b2163b476d0632105a0c643b683438889d7ea2d1e1c43f4e695222465da752864846eca60e2a70713ce622275222fd9d9fd5ab9)
(k 8 5 14 0x1110b67b04f7e9ce7d0c24548a9cdba1f5cf09073b39ce08f13ce6fd9db848885b3d874c443d8fee73e8c90e6d58489789ccd65b090733b89ccd5cf190731fece1fc5b9d84ece74387c45c2c50249fcef8890d4440d5a19fe2ae99d9210d5454f65b08aba54a3a4a67f899ae11e9692d889073fc542db56122ba9c9ec1de0e4be5b0f375c20a65b10a3a4fe7d10a77c243767284884a165a9891725e8bcb68ee17e884d74908d74866a712224bd1122d5d9985762ae987c2c979d225e9925ee98790790b8451d214250a44d1125ae9ae86bc1c4a5ae2bb114a5d3438a9fc2468acc53205f4cd1dc250445dc32d74bf5eab114a8c9fa15523455323f55a25efd1fb2d25ae18884449ead02fc44b68f738e1374f10712a88aca68e028edd48e727111d0dda485c30709911885a3dce70c44222446734770bf5eab9))))))
(br 107
(br 79
(br 106
(k 8 5 12 0x12d91c247ac3457e1a57ddb1114a54d5f4ee227f2224ec84cbe7e8abf4849097a93b8890d14aed3f8a51fced2028aa769d64ac42a77b9b8657e92314a296768b2dae482a2a26729213232e6922871320282c8ca29fb159d898bf50510954c8dea0ff37054cdcfea507f2be3fc3432832cbceafd54bd622c10a5ca6264044bc164641e2a0714ec8c91894a74e22c5027b2522a4a3bbe4715a4882c8d150f21ee262c64607d58c8e2b494288dc151522a45449949f43d92f4d6368abf5421fa4365e5353143505a9c6c848a5948949ee7713454234ef82a13239683ccb42a6471504d988754a52e0754bcc49889b2d328611ac1e65b3b3db8622b5)
(br 96
(k 0 0 0 0x0)
(br 90
(k 8 5 11 0x115163868aec55ea7b09ac36964a49e1fc428fe4b52c1c8691942a2a11e2055e7d0fa529290f67d91cb41b23895d4a7f8388f4546291b109268fa716c9ee23050ba7e8fd1521f4c2651fb15888f541c7ea2a13c54c54c7110fd30a37054292916cf10712d91588a3c4f62a8552858c4442e464f1fa1625b1fa61a1c5431a1431a0ef13db2434a222932f275021f49da687aa0490bf45792ea51113d52e7d838485ea54a951e13c889fa3d4a9838349f43fbf52e654284b60a8509a94b2d42cbc9d9193d6863ec1c4e92d2743093aa4a066226b310b68f26a9d9092d12f354be36fd0819d8ea1f48d9ac3291b7e9d52e1d50a12e7d2368530c44f6e1)
(k 8 5 14 0x1fcfaf53b476a745288ad0c4553b2114b113d83fbd4195ea7d1da3b5e30707f7a9da2a6ed708ed4560b1b42876c1c44a1476854e368570a75faaf0f13d55e0591ea891a47557d35da11997abdc20caed0f56491b0f58da5ddaa94c83e902849b248c225da70c6c76c344ed4d1f592093391d5da12d44a9aed70cdd0aaf27a76941868c99d86519246dda7314412d9b9f492974caa62223682a251501599b9951285a6bb44291b76aa5fac50c9868d98288136486c143eb85ca16d1109e4e912d976870923295da9d14a3b5526921a41d0b11654e36a576b64528a554c451e07f22dca694c81bca93495e4c622e112a2df0b27a2a275322744ea651254c9d222994bbb5fab9))))
(k 8 5 11 0x122c911522522fd172509052760e52898bd4708a250e2afd08abb53b0764a14c11821728558c8c25c96c0c4f6022161613a7797c64c57083ea048f097a9cbc1d53a52ea6286230b11e252f54e92d0ef2f8db84272492864648ca176836902a1212242ed97a5e22c55883b5c21aca11947e8513a40c7f0711e23d4311086a9470a74de28476a7494a426fa988f28622275537ec2c3f53a7891191850c44122713144889d47b84771b1c2274adc6d0afda9cbd927b))
(br 96
(br 82
(k 8 5 12 0x8ba049da37214443f8ea22f4523ce64dc9ea840fad98ba3e422731723c8b957a0d1632e504d316ba9e91117d3fc269a44427e230b13ea9032d353f093a84463674cf62ef518a54e12548a92333da08c51fc488fead1cd1b0fe3a874a127f3ea3e9b1522e4e43983992f459cb149c8733790a7f11e27a3fbd636a9888911522a51e7f8a8c52a445c3fb954222ea18d9cc9d8a98183fa862e8f0fe0ce8242c4b90b2c89f62923419c99642ed24223d1b938818589e9314f542730be8f3f88dc9d8a1947522a9ea042872b1d4971b2ae8d89724e6f2155a142430526f214db458c92123276d149722e0ea3fa326f8d84dcbb61a1c9db24dd2f49c4c64f710ba8c89bd0e4f55848c50f58d85f47cf42151e485278dbb55305)
(k 8 5 14 0x8126248e7a12756d0d02e51151095fe867191b7457e6610a753f84089ba269af56283aa8b1556c4426f21a18f58d82d8f2ad0fe852862b6366f049d12656e8655698a50d1b379a49b89bd744deba4de4f7fa1850b14ad8d976b2212429fcc507f84a8a1fd72ad888c507ad4e369506962ab50305121548a9918c54e64e42c4158a813d8d915a26f4142937939fc3f90a3d4379fc7ac84eaa910a3a9398b92782905137a2d0642c58d8852a49c8a9948a2ca521b3c5c998899087f98815643294de4e5152726293927216ff51152315433734893b15030511785893d048bcc60a28298da4d9217331535c5eb3913962d16224dc4e6a67f0f64166ea9948a925254a6e44cf5a09cc65909d686ed))
(br 100
(br 86
(k 8 5 11 0x1ed113746e91eed1c249d112aa8cbb6466e83c89db84a2c523276c8c93881d0d1380b768a9d0653a88cbb64618444e6b016eaa42a4f6464328eb275285ca77270acce6aa3868b2310a1c485a2ca5bb09236409094e91e46c1853e7121a8db14b606185a3c2aa7485843a3ca53288f409194253a6dab91b15246d3e652369d11752a3cfe0a2652a24a52b369231c4a27b10212b3d9553b572a69188ba94fe8f049e5313314a249cc58bc6e8b15)
(k 8 5 14 0x31e548758cbb43746e9949ca962e465353ac3427858a9552f50e22e8529b42962e91c6c543d824646c5091a6c4d31122375313f92354ca49189198c65da5149c891a2ca5ea2b695ce48bcf42a5177abb41fc9d3ab74798aa144788ba3d5223ca9c2cae9762a26f152ba3f88f36aa44787b549f454e723866627cfe1842c54a3dccd4513d529fcfa454a6a366f236385167522b170753f8617087554d74da857a8a10db150f58daa4514e61f48bcf63685629035141fe8a8f11b9a9394d5c24dc9cd9d03a288db850ac515384c553b1114a0e6a522e51632516229d9e931117a6a45ea0c590a241fc9aa8a8548cc5da4f45091748bb4204ba42922c50fe1fc912e91b0f6652163fa3cdaa51373d852a33534788f11f278ba762ae9))
(br 98
(k 8 5 13 0x1231413ac843d5133904bc666ae12722730d4489cbb50d254386423aa5e9a384f5918f58aac44854536486a3621a657aaa53e28443542594544f90ea90970f68ad95286f1438bd142a5172fbd440e2ea528a91850c6e6a7a93510346eef2d1025294d21c73458c90344b853a2364bce44bbd491a5a45e72243150eb397a89d7089d1d469a2a7d0b1103d86f50a763228b112724e9b22141a495a768b1913ad9a69ec8c9271b275868a920a708b7198da5c8da0a88c553e4e45367225e8da2c8a86f81a0632912228db654aad122a8888a748b84ecb6222769a8909d7091136502970515688dcdc21e6f4588c553e215110e18da5c4a8ca4089ac5e37155886cd14364e18d9274e848cd68b19276386362333d4e89e89740cf69d28a4f52b70c6eee2769b2101662e5d4e848a047acdd131f8a6cdd3b3d93526b178dc554ae9)
(k 6 5 8 0x9d1b248d3a2731925e22b12460ff0512ef588a14978ea1b4dd4e872905998ed0c305b0a129721242505a1b753ead))))))))
(br 91
(br 137
(br 95
(k 6 5 9 0x5cc444c50a21572e17e83ec5446cfa4b4b991b85ea3c4a39fa9707551d731576aa43d83a8753da7cef43cfa1298a90da6b9c73b55221fca3897389310c5a9a5ccb1b08cd4c754ba0487b55c2b5)
(br 119
(k 8 5 12 0x3749c88963842ce572fd11b24652b1d8a2b41ed5f1b1122b491a1d2ac7042c8eca2556225512b97ec441bb355ab8424296bc58a16a2b456d35e28515a2b6aeaf8a94d13ef14b4a399215a5abc69a856ec2c878c91222c5fab99d915858a192c25d2a4651121f2d52848ca62ab954bb47e95a25af14454a43c216229f2b56a1d496ad4fd25a529298ac0c879c23852a45443bf5728522a4a53b8786b4a9a552d5)
(br 99
(k 8 5 11 0x1ea122f537a1ea51ea9f0f56a8f52626188ba45791f15f23368c515e952643d5921aac94f9393248e91448f528eb506b57ab41aa6562a24404fa4055e951923255e3263e204c923a445684d2b522998a8245ea8910a48e4301084ab4bfa9f3922a42c044fc2e9a0ad8ac25470849be9e3d63f399d9ad4ae710a0857ea2a9957842834a55e2a0a943c5ea9f48daa2d49cc544556a5315e95141a691f9d844ce48ea5112454a652a65ce14e16dd)
(k 8 5 16 0x9947d110992427ac453f0d086a453ed506aa546e876a46371f3791c445020cb4d0ca4a5231515a6b10280c7cfe2230d1aa3a902ad22a6e8dd3f8b11d5021274c4837f2bf1186891a2b676a9f43c8d22028f874a37354a52128f4dafc5409ca69728a3ca9add3e901529ad3eb5036a442d49132ab511af8f51f464ab45692e951ea4889cbd64625c325daad8a996ce4c43ac452704bab45a92e7d4b6a62454d9dd9e1a13985d6d5f27651486a522f48aa04e2ad0854cb244b8dd25d5a1eadd1458aab5324341f61b2113ef552ce6a76709ca961a9d87d25a1c52e4a4e98aab4c9a9d3cd6122892a48ac0498844a950246c52a06ce252dd1022254ac5a7ce4a2a462a51551454cd4abc8d9228b0d01d522533ebd42027548b14a2a462643e9d6a6dd9cdfc8eaf))))
(br 145
(br 87
(br 110
(k 8 5 14 0xad22ab93c4455727890914a0baf5329e28913eb9b88f446d4a42499449ca649a45e992415093c54a39d33450e7328da224164c21f5caa5a291c2028ad5dce4252122ac9448809e4529a5628f1ce404d278869192995c85cac51512a28b1564b1c4258ea2b9c8e14a3a861a28a2a644f53258dbe2ae71458484258e3d133458ab2455c44d14f658c151e4303c4993ab3e0e2a4bd13eb513e750750bd3aab5ce958487aa64589453d5336f099424eacf15a4ca126790933c05d36a64d656944a99c8c77eb262a29a95264549ec4c87547972b115263a7e0a53)
(br 114
(k 7 5 13 0x4852e2c52a988854857227cada2c1515101465c24c4289f46d64ce4988c97884ba1440ab48a9b57217305a2d34329922444bc168afd2ce978e2a290123898dbd6722aad2aa80ce6521c3191524565a4560680ce412af5858f58aa034d47b9c4c8829326556891514e222b054a8e713265198b10528c345219ed1e122c929b0519282cc4a6c7)
(k 8 5 12 0xb52e484909b38c53f4d22e507978f53f6826b075908956282992ac58894913e3855a5ecb4bf881568a2d552a0b53ad5c5ea069315848849ac1f522470812394517a4568b490912dd4d1e444a671255ea38484af484c544257b2914d8ab1e02e709f22622405115145693940636e162a2a0b15aa62530b14aa632925a4552d56ae464864ab4f62d53e242ad22a91afd144567a4c686293214b6763243243cdc55a7b0b529a7e8b111312073bb78afcc58e214568ad42cb5155c8c957c569ec29a7e8b4d82856d149c8a6a7e8b5f2ce162b929cec2aab92982a6ab5f988aad7e8b050a9b38a613e852735fa2b25faef)))
(br 67
(k 7 5 10 0x1026ead44883aae553070958fb1c238e51cb2931cfa29b0516a63c46760d281708214f15284ac44a6c710aa1a228a9ba06967c45faa906651490a14ad1d8b115275132c942e724545288558c150ba6898ac4c97eb9572ef)
(br 147
(k 7 5 11 0xf5376421aa89488ad4044a9016e901449210c7093a9f4910d580a956a22a465c23d515528979bcad2934d1d523470a50ad8da4632236918ad6dca8f1fa46ce91ce58b85ea149a6bd4910d222522e912225e02e15a83f49e8ab24348691aa1fad534ac52e1ea5ac6d52e11aa11a388ea4354a44828fd1fa651aa6f4f8908634b9b43d52afd58ae5cabf)
(k 8 5 12 0x29b672ced5153351394f8a94aba439d6a32552dd0a9255aa29a56c54bd17ed5738d533de2910c90815fa7d6a13ec972872afd52324749ba9f192e51ba1ba9f1bac947aa4fa3c48ab94991ce39d1e789aaa948bd447cef56877ab425a7b0f6425aa7d38c052e2fcef1012c481a56732910aa69055fb55ca425351baf51216e895375ea445211cef532ca4d554b843a4de3946793f29202f10e55a8e517b54d6073b758f1f14d2c60a2a622ef2391f0de3751ec706f1d4dd1e301218a935b3c449110ea72c0cf1a694540d1190bbc6ea507e87eac622ef639111ea33dba485fa6911177b5552264c90b63a9929f05694d3e484c7239072421369a485fb0537ac48192e2154d4547d5fb55ca1fa222ef56b1c1ad1a3f4d2374889bad5389eaa904bc15de0dabf298bf81b941eb9))))
(br 129
(br 87
(k 8 5 10 0x3d4b908aa6592ed0a514ae5949398d91125305848112ed8aa4432a968a31464a9b0515f9cbb4a29927695f326422050196c4676ef2624a8971db31454ca45497202892429509ccee2a65b381d68a1ecfb0122a54d2e710a98aa9a95d9e1a2542931b7090d848ed11b48a566289139a2a562034d1019cd7e77152388a8e558875556129513bb7c042452a53603210949d48a97522244755e897d1527729c51ee7)
(k 8 5 14 0x121224829da2b497c15ca14a5fb968ab925233c86c8473a0a33daa91548cf256bf3bd6b0916a3951f5fbd41f5520e13b4eaa983872ca41a5022d5aae115a78c2435467184214ed979aa4692d5228f3914a98cbdcab977a1c0e347084ad69aadb8420a7144a4450602a5478ed0ed54a2454882a2522e75fc9c6a8a57690707f4b5723bc56ae60a4e4ad325ab110cf19e857092b529e2294469c2b9829eb2101d572cf76844a44a573c340915cb3dda1aa64a44a573c555222a7f2121234d38921808456934722a52c06de8f0a90ea8f08f95c85c2cf1ea41522bf2ae529c220258a3c5694a96b5622ef5a8a5172bf006d96a5562b95fc55cb3b))
(br 153
(br 41
(br 87
(k 7 5 11 0x414396632920a09782c85724c6533b29a535da21a88d36be4a5119ca1222244662ed1ca396630530b1c8c901b3909212989858e49c97111adc051ee72521fab970844c3c4b952b90c7194ea9576b3c73890c35da1019cc3c2a53167c344f92717a224d2975a880b9d2b099487ed7c54a3e49d4b55e764324e8398e264a9869760add)
(k 8 5 13 0x4acec6d11f44b9c27c839296e8f6764848f8e76e9df3b4b82fe522028f6ab9e4e6386eb9c6e9a55239c6acc4788f19d9129f0d57391283aa52233c63ba48289563bbd0f0912a8ca4e0fa6933d2e23331729214455249c46662e52b86e83ac46ba3764e9f13b3491962a5c0fd879ed3e4cb950239c548972a65a5ec3c1d4f610e679c52e54c45aae10aea0487728768ed87b3c778d531d9e870fd3743f61eed21a43446a1b2987b555225b07375cb3b3484aa1c1a44b8d51d59f3b54bb6224657ab9))
(br 49
(k 8 5 12 0x2028925208f73b7473b1d3e222e91ce82b7552354a92550e224355cea948c24252dd4f91b12a6b12abf4b8950476a93f3141dca4b4a7c6c4ab5552e11da80882d3c84921769296acedba3759e16a424dd3ea146390a871013b45368b058f90190ceddea513e08582b743c4a59dbb58e1a41d5dabf548dd13ebf17e2fca2a4e9dbb43753e5054b058f9348390d6a8870bf86cedda6910d948a5152bf708bf374a582a15cab9)
(br 92
(k 7 5 11 0x2b55290857d5c46c7e9a2c48d7ec144b60a7e8fd54b84708a98584852977ab463932c982b748c95a14a6b1a58e43ccf1120ae7532a455e2fd1f0eaaf17e6954bb446dded50950ca85ce55e294d24b452c6480905908a53f61f3b14f6ec2dde2a57ee5)
(k 8 5 12 0x890e754afc31cd639cf11cec711e39daaa948c24a998e4040da9932b7476a1639e0228a996ea249c8dd3a842cc49cb7472931768ed6e9d652952b90b39c40d4c375ca9cb1cd63b4dd3943d8ed395926e984ab95743dda55e16ef1924157a728264754bab494a9abd80893c25bae747abc534f63551f12a243295795e76102af738af1ca991d2ef358a91cb2951c548a9949944bb55275fb841ba404dd9cb1d5e24221616af2762250a7b7784263edd1ab0112912b197286ec2439e3e3755ee59c8a6ced1f78b1c2bd8e55cabba4728d578b1e76ef3585eb3ca0887bb484aaf0b57bbc82a1639d5e2b487b544a61b399d905938af39c358953aaf612dd090cedde6aa224ed1115f1911972c9c9da234d20a6e842c269b2173c051ea5))))
(br 161
(br 49
(k 8 5 13 0x14a48ced2f0bf72c1452a4e06ec3d4b3b63bb44c8b15f8c55ab84424e521a84cbdaa314b12649392eb5242a9708c749dda0dd86a2b2924212a972a612e10789330f528b91de99295ca1c552ed9d9a41da77cedba3546e9deb51da55c87cedde47449054ed2747823ddf0584854b74a28e597b542944bddf2172c157206d5cc849f21e1733b90bbc4261e25eb93b4dd90aa496a3611f1b82893d3495b7612255278cad5c2851aa12ee133d6abd17221c4561e32bbd4a0fb21354e90b99dbb55229a438e922676ef18e21c47cbddf090bd9a84b9b4c5968809df4f8d88f1aa43cda9e92196b3e5ee15ac44456223852d1ab311db159d887cee0e394829c29745484a2b47939112221bb0f21ddaa56390f1ba87b1c88a1e6ead59ef5)
(k 8 5 14 0x88aa4355d20b5479731177c245aa0e12eb567bd44b8879f4a970870aa60e2d476876690eda49aa12ed55ac45de26412a998588ac4612ef63a1c6a8e908f889e2ef1296ebd46a8dd4781c53f091a52125f0f4bb856a0da812642e49987b848a915aba42265ba485c26921ef5728d50fa6ab844b61e38642b9087bb57270934888d512d76b761e37642375112232170878ad478b74d5849a44c876c1e5225e4244458bb62af554cec709da45484a2a4b7a84aa3c3850572a5c729eb159dc9c789119890512a2e552afc3e761ba9957c4e65287c1c4b6fe3b531af8ed83c458e3c43d1ba9dc0413cf20ca3cbb62a4c5e2750e1808e187a5c25e2a3c901192484a2cbe1eed78a64325da1731520b0d41c909c30f6eaa59eaf))
(k 8 5 12 0x11b1eabf0a938823e37298aa12e7047c6dea47dd3111aa8888f2a4738e76aa44748d56ea96121298aad48892f67a9447e2a9911125715256dd73aa5ea42484a945f8e2878bf25a5c8c83f63e975fb9425b293287d3f464c04dd478f56aaa5c21caa50e13565288aa444472cad7e4b5cd3c7a9225289cc541ae2a2dadd87a95da294b9888710e98fc54e10c7a684bc065f0973931153071115a92a1db07549f458898a148092d88a5d6a4b44ba3d52e10ed54883b8496bb5cab95fcec8881550a2ca946a8d5172e142aa45a9aa8394d9e87))))))
(br 103
(br 87
(br 126
(br 145
(k 7 5 9 0xe6bd1229d9ea950aaae53e244224a69f649152e42e62af558b74488734ab84236a9648a928a9f152c97688dc04c970a1427cb99c93b6484ace5016c8b9237010894050ac97083a8d7391931b07163972173397a8c928671a2c55ba99)
(br 57
(k 8 5 12 0x8788cc46b84ab5e4337076a7e622549f1dc709ee6b1b06e9c3356489512aed4d5ae31470d542560a9ab5e0f771da4dc3666f11968ed90cec6b8653849a972d7968d73a6430b12a6e9351729bbb43ba6e70935276956cc4470c2e1e242dd1c22e5da651c26ea768597d3e1da4b172264f35f42dae2767d172d709dae4a63ba64868d78daa593332422a5b217299485ae2e5c22042e8d940d545c9374b9354ab5e0a4c42a49a7918b1b22a2e462895abb5e374d0956bc849da424c62b377688517ab90ed8d9f43b97226b1b7092185a641db219b8e18daa59353)
(k 8 5 12 0x11b242386362149ba5daf051b26b89527cb170cd44ba5e0b932a5c2c496956c89f12a1ae809948742ae5c31126e6b84aa158e5c84c92b1512a8532bb43ea2a18f210d79a9459bc6d0a48476c54456424d4b98da15323b4d738552c913235cc99084c9b3118684b9f5021a490c2c9c90b6bc1d72193050d790c444c92e98897708994c4d93853e3849b9c23b6a68510a996b87d0e24ca1470aa5931b0fa6cc3454939648a916b3b888951ba7aa5d3225b2f4146bc44c942ae4a733)))
(br 116
(k 8 5 11 0x9522ab113e2a49788b141c4ca0e28587af4a28996394225462a1515328429953eed26e22a85264e2c914a465da2f45ec44a512e384f63150aed87885a329126f21648489daa10769a52f25994be17a3143152e3150abd888973641a58a852a5db0f1da4cb24a7330e215271328c51b2a526eed0f3433e93b216f5081296164ec4bcce22c518a4b686948f585af42551914a70a8b211c329a9852c8490b84a99dbb61e214789f4768715ea644551b2fa959273)
(br 76
(k 7 5 11 0x54c0dcf0d12a21a254e73b09539b5e1650c21e793991b78cd51538af44aa22444d9388f11226c9c66a3646ba146cc8c86a2a35e0e7385840973394845ccb5c2f522a4a83aa545c9199cccc64c0cfe2e5c254bb43c515948f54d427de32338952709153c48ad150304a687154068a7112aa938636dd)
(br 66
(k 8 5 12 0x1cd05082c8d3e54b744a8b54a46bc14da2e5bae1087cb58a43552ed1236e90d35e6a5644e4c990bb4254e6d7628325bb310a14f8348a237d4ce6d7548950a16eb24152752987125b032e5ae152dd64c142965a505bb0170c6c39840b150b99903085a9501abc8c6295281a02430a2b16466b1521a4c93d58a5373896a846ba548786f6baa5da224950755c8d74e69a0e2c94060a6d09f628c5809732d1424abb5c311)
(k 8 5 13 0x16a3985ad4c734fbd45e84aac5ea35c912a44f9525312a7382b6448887244dae101cea721829393c47320aa9948b52a47309c94c9222b0f39ac66a2a484a0a91152b108978939a1865548a92c4e69f91b746e8c5548142f51bae1153052e8a10a9bb9152a60add0a16eb866a2a4a17694e86284bd204206ba1226d62b8448854ca454c14ba4ac7f9ab745e94248952ed999192f46eb844a51548bb6062246c86c9f56a1b27d4b8ed4dd423b5525316216a7d1b2892987d0b1879dd2e2d462b2425b0f5ab84ed50876b1553331621c3015a8c9508ed54c0e227b)))))
(br 92
(br 106
(k 7 5 12 0xef8a8a594ba193c9ba471588a7c4a43ec45ae0ae810876b9a4438fd1b6771108710e4b9690d9d840cb4949f623332988aa044f88aa95af2d036a1e021b5ae35e6711319111294b622e125e94911384db0181901386469710e8187ea1e723b50d4542d653030711fa9543c45ae087299a61e1c47ec8c6b90e236fd388ed998ed1fa71919353ea9)
(br 126
(br 145
(k 7 5 12 0x9f63bb4bd2024153ed91325490c4e8910d9216675522248c1662444d91b2dd09937464a151a9da28dd365ea3b4a913e9d0810ca8d11a7148b642129f223376caf4709b2f5c59cc82a224568a213332f8d93b4bd8387aad4489ead93893219c8a8c942a7433a547684ace6629963915065389329f1c3014ba1c4c8b126470a3d2e4449cc1c455ba990c9133156ea3d3f3b)
(k 8 5 13 0x46c366924866f0542c708b5409db2f24222a64a7e1610aa925ad98289945498c644ea631b769cc909219d86ba148110b590bd1328590b261611a8510aa9232d98293b2631b10598c645ec55da3bca91331b324a290b13a2753265242719ba1c0d2975a8b50715a90a8754b5c0d285979624544ba2b4d1b2bd4fcec6c92f3869e1b227ce3372166b4392122a2d4e29f0ed4f96512aeda4aa5ae631da1f44fac5b227c4fd25522c4bf232454fa264ca9f4e9ce23430ed11976a751a2229d588f5215323b421e5f1127610ad9888732a5db0f046cb6364bc2765b1b465da2045a98c5a9a622d74b88dcb490cec2d4c990c2c16e367797a0e64b903196cc148d91b3288cc6e0aed14b828b8c157a3b4bd29652dda653d53a0ca584e2e15ac453f33))
(br 76
(k 7 5 9 0x97c64465db2324612b85c35156e891a76456372d445dac710b6e923232bd2370376852a16dd14381bb61a42c2f53eed0bd76a471b8a832c54f10ca469cc46afc21687cb5c32f7a89d9fd1925a9dbbc3289f7ab86229d)
(br 66
(k 7 5 9 0x95c151aa910b48cde9d08d94a1a82831a343a91a9d6eb1c4548a9ce46385159484ba34a912e1d552e182c6c2a44ba1642d530d6c840c045149725ab580c5425cfb05778036a1caf2d808a54ea5dc311)
(br 71
(k 8 5 12 0x8289f76ccd230e64558e294ed12152d8552691021ba695287558c0c0f29f768769c438a9a869db192a60ad920a43476c553a32476a5ca28ed455454e9c632bd10d09d2d686f50b586829673297ac2c294fa14a7d39953056c81ce46858a554a7dba4144853af5709192321e429663196ca7c3a97a7085fa7e329d03c9a53ea976c1c4a87d4f836b649f5a9521ea9f3253a152ef13a0a56b9a552ed1ae2955225479a1875818d71338c9527d82b66821522126d25d4a42c3ea7d6a4ebbc4e89da193b54bb62a1251913e206a51624bd3c4fd163285b657b11)
(k 7 5 10 0x5894c27258ca5ea465dabf1da45676a90ea5aa2a31d4b12152e86d73860a435150b59488d82b64a1a46bd6e858a744e69a8d1b222b43a39151cd0208d9cd0e46dd111a396ae17a8a5c15153840ca9d8883cd0c52e0a8d6cd144353a48ce61c29d2367213b438abd5da9f))))))
(br 82
(k 8 5 13 0x850d51aa6b888d5838a947cec41dba1215897b07042b865b1b07a6a8bd1eab51526942cccbe19424850ad5aa6b4386c8d93a93388ad44cc134fa50c6d6a85050ca454c456ad56b98c1a4ca10aa910a5eb64fa1ea9bccc6ab7437666c91221adb2bd479cc13a853b93b3bc6ea121bb39908dd6c9d501478ef0dd94c6c405c26b8ef0da86c04779531588a3c7789b9dd5240423cc6dd9490118c404cae184b556a1ac8f213195e87717b5318c25a9519552d506525e6b206d754a658a9713388884c55de42d056c87308d7ab648abbd0a22284ccc62c8cef6a91541c3be2b110ef9d8dd444c6850a19490f1e32944478c24c6424849df3b91b556ac7)
(br 107
(br 90
(br 129
(k 5 5 8 0x46c1cd51ab054444b60a14796c14708e1a3ca5aa232263054b5c27b09eca52d70b562297)
(br 153
(k 7 5 10 0x2144d61611aa91983ad243d5c285252384bd9a9c53f0709d25a4b44b93f599ac6dc2fd025ca9accd6361430f7884bd2f0f84a1ad510a435521c4409ab351aa32aa44dcca5e8d513746d8a650eabd31a153e10e951fa710c61c4388ca6342a7c46d3b38896d0d1b429a43e87d38b552f11)
(k 8 5 12 0xe125c12ee182a144841534942c6dc2fd1424d44fc6d0a2931b78b544065225e0a11a51dc3054289d0693da843d4ba3848534a7c54919455354f9c60e27c8a8811a52f0509d90897293358db85fa25b0f25a3c559948a4bf66b1b12e3f90e1c4879a89742ddf156a8a92920e3298a87d549371b2bbcee6a1c475057328e2c90fa38b648d9a50a9f1024f86d6a8853488710ed50e29f1aa354859b9a67613b3e9c46d236c53da5e2227c25e0a8511b17a15d0a8f4f91b11e22503054bbf4113054b91b23729ac854c3c7ec6c94c566ad51526a8d587823cfaa92371522a54cd41f51e25b2f6aa36854f881112d523cbd07532902c525a3be36b08d91ec69429aa6d4bc44c743)))
(k 8 5 11 0x43e6ad508d9492b1024ad0e0a4a5197688d8db642360e4a4ed22a816aa743a8715550a234970718da16860e26125c839070af11999334ad1e23636853184288599c442693538ae71b39907355030ed35428a14e2224651d48ca2a3d66a3d4bf769c6864646cc2cd506576c6ce69f4eaf48688da17110959084fcd636e17e90f0a99350a254854ed3a1b29f2326938c1c214959993312b2938c45da3f50d42486a7d0b11b6a8d5236909cd3f1123286842a8450a5e3625c1d52ed517f438890d1fa8dc845f86a90d1ea5ca199c46da21a4344c94d2f339dbb58aa9))
(br 112
(k 8 5 13 0xdd3f48da334743c478738b68f9aa7c6e8dd4788f11ed53c90511287b544690f48676254d2fd4b82464295056ce65f4292b1b0957e84d50b231214692a7353e370510742864a551eed5faa40fb11222d51aa354c74b2121ea5f87a1542242a7c6c809433da3d521ea710fb113f40667b88a7488b54888484be7b8d9aaa90f5258dd409fa25b096a87ea047e92e36314548ea4d0ca7188a149d8fd284276659ac45521fa6a840c1e528712d87a4223e233b42d0c7e8a93263646c84b54a59520af4942c46661f49d3f412d32cbc4bcbf3388b550e634f821496c0e034f28e9191b8092d48e12d510e276769084b68e4b8d89dc0646fd04b60701a7840d0c8190301057a1a7c1c64627ad5819d67606799a467d0fa714054f10140daaef43c452eb5)
(br 122
(k 8 5 12 0x10b246e910b878ed252d5252e946a742166cce4ce48992950c5438d51d28ac8d3e2127485f31c3c6aa443a4e61cc4ca129147863448fd3b4329474cd84ae9e33538a7d3abd09f223096a91125212a3eca687157490b09f47c452f1fa1238aa3d3edd0738aa222624bbf64642e5610ba997c859ce1ee94e8710e285a7c8790f5f90b1234ac95d4616854fc1c1f53f4f885a5a9f91a1ee9109097c2442c1cfa9f91bf5b2b1042d0c4ee1621686811e21c50b42c8d3e1154f9473fca44ec9f94a470b6e88f48dfa32464c8c4fc2e22b5)
(k 8 5 14 0x9d10a9f46c342f4a994b74858739184b98eb1628972750f26a0e66ccd6469f5eba46e8dd908c937413eb16cc660a2a49d8974fac44489711938a7d62d916add91bf42c477ad4bd5084b8974fba58a26a64ad42758ae91fad910b5a9d21fa9f6cc8c4e9b225ddf033e847a46d905e9e5b24b9153f53ab10fd4e887ba58aa939c443588d3e8fd2253a0bd78cd43e8bd788788829c4967d1e28731ccc389151fa3c60e7d9dc8c3c66a2fcf19983f5233b91a069d08f9d91a7e90343a5d6a274919234cc7347a7c9193ae958823dceb10919c4e6c521e43d8a43a5d52d5)))))))
(br 95
(br 115
(br 106
(k 7 5 10 0x3d48087322a48d33319f53f0921a1230b8a8917aa844aa0a2768ac4d42e5080d6e2a2ae72c5431647112029189888a5a44e73237a8892473308999a3c3264631d1547ac6129d13a42cea27e1a72823e9a71123389ac47a761240c34a2440d3b0913e0eb1546d3b13489110d63da7dc2b5)
(k 8 5 14 0x20aa90448db5372b842440c9388b14ad25eb15119649c35b91c9c3a838a457a2f592af17a0f735648754155e15329414284f691a344565248c94c553e253153aac44a62ac97a8f512a5e9cb1909fa6c15c2852461530d89864af55e15f0570813aa98ac4c548a92f8a957c8dea9904ac548aa85ea6c89f1da869ed093844c8c50ed24a643a946460e6ed13e7d8a8abc8c44cea4a47543592492267f3dbd5521da9918a86c04708751527b3e8a962b255e38470c046292313362bd41ee66e12f86529a1f4ea7b89a7d6a0a29f09f1ce2b0923e314e61cc27d325f91bd53b111c20fa915788a9325f768af5e88acac0ea9191a7d6a42c6d1622c55247cc7150a99c89164ccc264e2244495c63618a2c51e9f5ac8dea133150c618e464e4daf513e5ec253ae9))
(br 79
(br 145
(k 8 5 13 0x4a56af544c7e9720fb2d0a93ec6deb0513a12e5f2d50b7a9111229d01cce3057eae5b2bd20a7e93a3d5d22e4f51eae90a2b16265c9137abf5cac909d7e93341c3090a8f071445214b899242e917b072fa7417c7383b65ea514f523c394d24c8329cc1d5b24ea368a0eaa9365ea3952d93c1c2743489d88d151349cc649c85cc4194d68d8281968a8ca757a2329d4cbf572ed1495a9da455ca10572b24bd4885aa14bd848bd5c8913b5ead5)
(br 137
(k 8 5 11 0x2d4c905ad7e9a98931509333510a44d1c2a475298a93994da38b90975ea869d172232bd4ed1dda38419c894ebb616fd07eb25de2141ec3e9d52ef51317e92d14d3dc6d8ab570890c34b91127a877d1498bf68e9d76c44252a1448893d444af496284444e2b53d8225c33527e449ea275da386232d08d089a4bf49d768b51c34988cc45a8769e2713851251430a34e1988768eda19c62b29a98455ca8914210ae11c2755a9ee76d5)
(br 57
(k 8 5 11 0x2eeb9354232e57089d6a8bd41427496d58a944185c2384e22e4656aa5c46d7a20ad9848bd194364bd20f291f9c5ea7b0444e2970215af7f76885172e570c1cc62230535476a22366cef53dccc728f5205c223c938a117653076a8b8972bd07b7ab862221ee13a48a98a3860f11222848c9215ca1231510787c453ad5a1cec1196ca230776888b544849a35652ed20e324d5308d962c15422224bb657a088bf52e325cb0507527488a8a718390544483a2b4529a4ecc5faed355724348a85f4e9522a5af1102050b076cc149994d414a9364f617329152d783bb5ea1d22c4f62360ef508899d1a3250afd1214b887bd60eed1314290543daa15250a5c2e63e8dcc5fa0b9988768a17ed266b1f0e31926b2183b95c353)
(br 49
(k 8 5 13 0x20f0512917a1c5b2b983b5c76c9c638a90a983ca4c73884c48aa25da5ec1d730b1052f5b2275de31c638c7356927d18e17b1518e6a9ee9225c6397b07349c5ea11f1132488b55ae3548f7087ab650538420b3183c444456ad55ccec3947ab56762246ac1dae2e4d5217270855e8d51aa5e9d572216ed354a38bd6cc4512d747ccc3c4e21f48a9c4a21ab332f8839aa41db3051058fc45721527b15307708e9414839523262b112224453ad51ea828bd889aab921e47a0e41c8f202d59a9923d41ed2eb588b86761317692182cac4c4f70b0bd44847b64b53d88f99c44478b586b5450d338c825ce2b93c4999eaa99485cc64888fd90aa5c2445aa25c855ec1daf53)
(k 8 5 13 0xa3b5c1ead75e8b93960a4a4e518a5ecd418b4d388c5469051aea3c64b972a05c21af5318a3a8bd4290d2764f0b76c1c3b4f626ae11195cbb476b5ea641c4e8e13b60f2785bf43d4f646c4683970ca4d7a984d60f2705266af13860f299db548584e95285ae5da1ec3db15c211eb91aa26b29172a983b867621417b0da38852a442b66764eea707276976bc4451e2a41497938e12443d9a46a9f42f49242e2a4b844652b517a4e944b67112e1da714e871354c21aa2722a513aae5ae2d5214c48786adbe229727247c1c35daa17af52446ab5ce21aae55cc567743)))))
(br 133
(br 61
(k 7 5 10 0x11ed711ea921e1eb2344ceaaf0fd8486c9d47ec3d5e48c4b62b0f7aac43f5523d4e922691bf55ec907a9aea15a8c935c7ea455ebd0a97a8910feb5408a90a94ad0c57c8d1ee11ea2233b35c6bc4d6ad5)
(k 8 5 13 0x6b8e16497c5093a2f512671923b45eb5e2a1dab113abd44d0c709926b8b935ca235c89338f51da6c93a890ed4ec5686991da2a5c22a454ae45ec55ae8f1b2264c95c89ab2489b653a22650ac46ba658e142c7274ce0d93d5629d0996bb1c548d73250a27532b9a194f1db2717a2a532d747bf44e4c97a8a970ba49c847aa5ae3d57213b5ca757a12ad93d5621ae8f2e5c3070f1226f535d42384d75a83f47ea85922c5ea2c6127d4eb5436464aa5ae0856cac4d50d95889d649aa8f5c929064a3d52d7152222ed4eae6864c493ae44e9396cbd45c93257b847095e1b293ae43660eaf3aac42453ad591864a2463922d50ed1ae70b15121155cbb4c77e86b922a11229d6ad0e266f))
(k 8 5 13 0xb91a4809ea629012a4d221482875265ea2644cbd4bea946b841dab92028d4e891236385226957af48087a90795b64389fa3f48f5cb960a22a9908f5cb95da3d4809cc1ea85202fd4cae4958fd7aaa4272fd5c8414909cd2a858d8ed236fd47b95c2b11421fa85226a4b847ea85ca272f517a914eb548883bdfae598a127a880abc80c44e95e8e516223d52f51de20a89bf5caaf768e513b7aa84226fd729daa914588822543457e8c711248d15ca3bd1376abd9246c8f0da46dfa970494293917cf5839131eab17ea848d9115e8e5222c9508c9192ed4c93948864a14b1099269d47291b1c4eb6d237017eabc8d92b8292b768829fa57c6c8891b7e98592236fd0ca89865469844a93f2229544e52757aaa425d7a628e515e8f58ad5c20d27e8773f52ee51fa3f592a10808eae14bad5aa7b))))
(br 99
(br 115
(br 87
(k 7 5 12 0x9ac648590b6493529c4c9b98a11562a32a5232992391947c8c8489ab1462cde2a25319998316775789ba464864a3e16628f507156a16629ec3d89bc2d1947a94478958ccc666263530ad62856d3617578987691c456128f12b19056d5e8ac591c448c84fce5ea554dd1da215323759345af89cd1646264ad26ec519211537652375325fb3d4e271b)
(k 8 5 14 0x22af50f544c4c2561218a9f89b54324be4c88a9ea751eac974884a541fa94899fc8493b3d43252b0939913a7abe0c939cfc7e5f6ad5c6a8c523f337a87ab249ab948a933464c53e9150a23150a7d29a7e271b11991899c44e64367626242e2a5f22244616730a59aa17337a90525a48d3b1513b9184ed262ad51191ab234fba6128f1d23a47ac466627ce9898e909f9bb54889d2f50813a4439ab0b84c8c53d0b6ac4e2a284314a618d0b314fa9f14211174b153ef52950ab52222771f9c8874ee4637488847984ea4d6760db1543c8e121ca3766a62c7c6289f8c86ea7ca68513219e9e31433a73358fc544d4fe1153894d3e7d11a454fe53cde9118a11f8dd366a27e1653e761fd1b3ba9626ad))
(br 106
(k 8 5 12 0x7f1db0b0ef88c8c435ca27242e1ae564cec272efa18e5918294a177b96162841fcfae94fc4c0f30f969292744ecedd2f52470911e23d4a21e1ed226bc54454576ba846e84edde432b88a88988bbc6b9fc8f31a961628635e2a35d4263052bbd0fa1c4c1fe121dd3a22ad70d7445df1350c2d0e35c6b8fa850a1a1cd6918d77e8748a548ca4fea14453eb51e21153bd0c88bbce60a5778ef88d0e263c4a54ec6b84cc54f189a0aa11ae2268774c453e23d11129445de479cc7891512af109978b74e7310a18a843c56224466621e8722aa108f8ac44e6d72521cc3ba1e5a0e61cd0f2d6ec244ede218b3f4e450d4b29052d0e531514b11778f10998a93978ca5110a59493f264ee1cc3ba447e1233910f09abcb4df138583c616889cc7793f3b222444e627e770913996a222649111594922ef3787d4fc4e46ad)
(br 118
(br 145
(k 8 5 14 0x2351107783a3c838634fa14888364de9509f6cc2c94a34e62331f43ab41be0e2726c9bc9cb1403b3db6622ef56cec234be3c51f1ca8d89f7e9a47ea73114789f444888489bc9f6c9cc875682af4782bf4b2ce496bc5324443651aad1e22b446ce6229920e8884c8c707468329cc8911a3190723cf25f7ea7c6c9157e8fd1df4388a1e8a0d946ab48389d4790556ac4728f1394d213aad88a6445532a1a1e76b90a53244a9444aa1d5a255073250a3c5320992c52b212384ca449f14a4fc44ae907a8a422542944cc1cde479cab616445de272990895c82c60a7d2fa7dfa15b11088ce4ad52b1445490b9458ce5320aa9921d92fd9d83da942e53e2151520e5c9351735328ce532fd0be444ad52b168aaf)
(br 79
(k 8 5 11 0x7a97252c6c428b93c856a951b1115a232d9445720b98ac45ea4644dcf71122a8894ab96bd0c295722e50e578af445ea07510e4d3d84cc44a6ad20e4e622257318aae5ae29452d6488bd4132b98c846b655a2e45ccb6233199c2c47cdd3588d1e43c9c41cce3116b86308f399115dcbef55881e5627d0f21edae6eab44c855448329f4be455076e94d5e4648cd0c858d93d523070a56cc4409a8d2fbf4888465298393947b647e87183c45ae6315a7a8752d844bf44cabc82bd417d3b113294d7353)
(k 8 5 13 0x10508d62c448890f1e277569ec3255e15a58899529de1e2945054b11778b131d0c4c5320fe35cdf2d22b110693987313faaa631588a3d4a26488cb42749596c541bd3a41533310f64788f3960ea513a88bd5621ec99324728429bc0f647cee1f1152852a2a455cb2d22a45672272957ec8483832a2507acb5c8a83d95c256866f6b993314c9cd5e272a5086b66561931512a286ef0657790f616c8650ca954ca96427322a15e4ae0e993990799b5c2be7f6b8d703cc446eb65328f0c9b8a6eaf11588885065375b27b47843994269ec2ac555f43399111b28f2be6ca42af99cc55b0b)))
(br 100
(k 8 5 11 0x1bb211ec255333d87acc477a9443dd315a1c447284862add7e8a52d4568b5235eae988a7c7786f14b096e9159c8a51298aad4ef888728a4ae5ba730af9d8a109d42ae5bb217ec2c4e91152842bf452b94ab8ef2993ee95891122a06777a1d0a2153211f1f2729db953efd5c80fca6fd27c454424a6fd438a5478854fb7488851686875c842a72589393688d6ea1e26ef5681ed5b211325dc44a64f6fd232c0890919abc4d0a42c4393f139cb948489f8a84fc5672455318d89908994d3e897eb755f23)
(k 8 5 12 0x14aad16a252a156c5406f56a54e69589f2bc4a8750af3aa54e70991857cd6262e51305f4ea268586812a73959ec05342a7ca595c1dead909511583a84e64cc22a6f23d0c4b62b075c8a19cc143398ac1d4a0df4125a50c544d483d0656fd7a852bbc9f1de4557252ce410f575789f44bf626e507e9ec7ecc64646d230de7e90941e472b20e257074287d52a7db20abc84b9919332932329486a92b983cec9a88d9184f88f21646b97ecc5cb05)))))
(br 107
(br 79
(br 106
(k 8 5 12 0x444569725ec540ca5a92e2b7312e5c97a1ed227325a7a8c62d45c96a6388cbc968b97e9294b56a8acec41dea5a8bd9492b398bd1725a8c52597c2e4be730c95097a2f4b54294c7e9725e93d10b493c56a17a5cbf4e78f8d90714a4b572630ca4258afd0f61ec8dd24c6b588d4c948bd2d349978bd16e3616a8513997bd4bd868509397ab143ca12b903ecd60e4ed2e0ea52cbcc6b588ccc6296a1fa89314b51125aa14bd25911222b52f4f6524fd314b516a8518a18d6aa116abda98b50bd18aa94494c6497a11594d24f15a9ee7713)
(br 94
(k 8 5 12 0x3843ec444b92246d0b4d076ae65f074547e8e14287d18a854b842909214cb534ee0f330a6c8491628857e89b9ee17131fa3a8e14249b932fd4b88895f7e9ee167322a398730a685038d0e6b0719254d2f8d90b3983d90a8989bf5c22168392f2d09b9c4b932d0c4b91522ab97e9cc25c7b0cb43448528e13f513538dc4dda9d0714793a2142147b3ad0c478a53a98c7e897215478dc4dc2b5119839da2d444a145c85cab4fa97888710e28d22297a188941c3160f331073898444972970fa38844cbc38c1e660fa76a0e538d8849bd1e85318750ea37d4c0fb11a1882bf41f66f11a9a5ce6d9)
(br 100
(k 7 5 12 0xaf0f7311ea284af4c8f5089d4d5eed0e65ac150b1b15e2153115e73a1870ad46127626528af1db138aab46284eb856a2d67e0fa2a71b42a26af4485495eed8abf498848490bf4ca8544a2a26e988ae85999154cc98d4ce63f62611ea5455522948d8fe7b12938c556b11)
(k 8 5 13 0x19532e50a67783292f214dc3dc2e260d27382abc52873838990e2633d420e7131cbc26623534b8f118d42a90fe4793206383b95fa11e6320e2751f0b2d89712e224ea995791903c9f5ca25c1ce968d8284498ceb070a51ccde1d4f28f07539ab5b225c9914a1c5153aaa44b879a083a94a5999941a1b6622b91328c82d884cd4f72d4e81950742d4c2144bab6a6735787e932e50fd7289d14a8f27652ab4b72d0a98c29756abc5687523d53115c80972d8c89d7e94754e364ec40b1622971ea8891b42c1c23e924e8852b881212711ea9d4b88395d90a36236c525cd456a364ea044090a214eb113dd0c2950a25c4b7e93311e429944798a216a67b8898c4b8a9a5e221c44ebf462c44a5a18ad215478d84e93140bf48dc4440a3646e22c53dc4d6ae1))))
(k 7 5 10 0x12e8c9294d5c2195da18438c1e22bd202216324de62c90aea3d7a11147b26622b43bd922557a8f5284b4fd4492d25b43769bc768eda18b98a87acc51588927173157eb244c82fa5aa1a64f6bd3982957aed192fd0d917b2952ab4102855e8fd64a642624c65b434c84d55b43649bc888909faed64896a6e5721ad95e9ee270b))
(br 71
(k 7 5 10 0x111223231d23a5c3031c23a9033a49672a02b10d93e881881c9c93c66ab1b48848c9e0221649d0b8c9543ac0c809091f9093ac8d5abd0a99b8e16e89b9bb21258a9252848a988cdc44512399c501236dd99880854a2add9cab4768712a62b1b1392a612384a9152717ac4646c9)
(br 141
(k 8 5 12 0x1f44fa145687aa2447549d456c145284f8ec4f9232d9c85b1c55ae1052c0e560fa7481c492b11d50a534f81d622829c25356ad40c2749f47a913629c2891326b4f92249c3d9f48685352f53316332d12989b6489905a29270fb4594c555abd089a95d215a4867ae16284c84cc86065f14d3164254c4dda294751522a626ad14a54a661a1c22858a3856a2527d54c449493526aa5a989ab14a93dc4dea2c4c51c45a98a89262919ac91a26244e247062d7e2650844d27529b494ad6de3b1499189cbb63248d139a94448aa62a0ff152a428b2914589cd62aad1527a8a98aa15bac9)
(k 8 5 12 0x48e4f010ca8c9012a61ac912376891c0486c4c6c91d4a2031970876c6451653091134dd024254528a2b9ee531513b4dcf61d47b24e6d18a859ae270d64894c64648c51c452a9b0186c0c2f6122b88e9bc8e5ead2121db21818b50bd84d362631429b24568c564c0e2a18a6ca7c316423b462a166d8ab2414ac54f8529da2958b2112736c559345399134249885f978898975ecd68b19056b2626193133dc550236448b24858c989ad47a96b31089ab489ad4f71594ba414d5248c5164621c85899ed3e21aa925a86a8a8580889c3423a2a815680eac591a267b226629c231496b850b01252044e12714dcca534fab56a1eb31054a8b238aab41b66e1c3457a87d154508fb45629cc1351b4549ee1337568b51426d0f6859527d7aca44c498cbe0611353263571295aa427b89c359311))))))))))
(br 129
(br 69
(br 91
(br 95
(br 72
(k 7 5 10 0x3fc24f0d29b157fb243fc44b9d6a21ae713b73c55cb2925a4ace9a6be477846b15b22934d1cf1572c143950d7390d456161cacf468435fee52327fb3d9221a435ce7522a4544ae2b4d738f149e165d2360aa90cf3290518b1310d46bd5b299)
(br 92
(k 7 5 11 0x8508d8292524b331153a8f546ce41d50b99882ceeaf2b76aa4918ff338752c453a02246ff29d419ca35ea445250653e8f547d1a42ceb390ea898758687592cadda42c8d085d85da25c7146cae0ad90ed09dc1dda69548d504ac7d2f050c23fbb4838ff4150b0d1239d849cc71f455da1fea7869b562e5)
(k 8 5 13 0x868d54352eb514e2c44350699768a584952d2eed548893e485883a6b640e24f4bba56b2b04ba1aed54b24a591f218ed07941c356224a43497a198c5d54b943fd6a4b846bb552364d58083faa59209dc6c4ee372d64c8c1c51a5881c5b29754bfdcaf50f94257a29c8a9454696d369c43a91af50e24148576905445ca84841a1aff7ab6562364830d24154d21acf243154291aed20a21b4367867a148d1c5b2e5424768c939562324ed20ab13a8e919482891ba506d946bd552730ff1ff113e5b2414f90968344c1c48374bfe5613441b647108d94bd5ca0ff1325482b656219e2352e8abb433c86a8297768389760b2b086a3e9776b246c83890d31cad9ee5094cad6a3be0b091fe8687512e83caddb13089b64325fe694bbd5527d)))
(br 119
(br 130
(br 92
(k 7 5 10 0x2149d9865ead15a2b4849d4568eb213c93b4bcd510949ab52e354852470b24419c9588e73948eb2146aa45692198921244978a858c8d2188830ab4548c94ad2f2304bcae8b156aabc94824d5b454c65e0b7318a94a21d3b07d56d152ee5)
(br 87
(k 8 5 12 0xad15b2106d2b6424850b489e44b836a268258ad4729095687d2b5310a92c6771164ca46487b5685691275246715a8aac9522f122a07956d7c3e8871e55a973d8768fac9395621f478ab4e5a68b103e88fc4ab4f61cb4358cee234524249415ac9a1cb41f67695c852e39472a442bb610dab19dd1d250f214db6ab491b4cf4b0890b16b24a69615b2124264d142d692566434da3cae462a43cd162ad5098921a6bc494852923298a8f13b43a986620daa506d10291239864a1b490bc69b6f858a54ac31bb41f68a81588b148431a435f061488610fab19583a9ca3732c8c54879a2c55aa83)
(k 8 5 14 0x76751ccf50a6c255aa50833e91a5642356347217559d839a345689425cfa4199f210ad4688911e95234ad3788929506918484ac41a96872107b768fa2651a917a841a3446a1c23506a5041cc68e235eb210a59691a569239795592a45e211e9e9748889390ab44888346bd5aaa914a929aa2b4b119212f1f56bc43eb550e354379311129141c8438446a969a1f4a588c8c918e1b08915150248dab2b10b789aac99dad4a68a7438f1143888556ee3ea0e17299d89129a21e5e2634d9182b6467b10e9dcbe228cd142c8593ea9a2a4e64bd49888a98ab55c2e5)))
(br 106
(k 8 5 13 0x569caaf155418529b5ca0db1156b842a506f518a908c5889521b4a956825661239b5cb3b1ea1a4b9729211723eb9676111a2924729c22b4e53889cd162a7a9b44a9113d5060eac53e880a573b07988d155b21578f5074c84f554ced1b2312d44448a5af55482147d94895ca476cee424b456949368c53ecee2297062d16222b60228b2918a41cb5eb2357b247288f4b894c2ca1c845d41852ca41cb0796a7b2314a1d4910c2a556c844ee422b49687b90b16474557836a0c4a852ca4326464197522af11a12a8d90aa5ea41ca506a4494d4ccc9122ada1aa626f10fa0db2125d1e4947885788c2c405632141827b21788e507d90cf6032312d3695a12191cf4fb111e24ec2b677254b4a4a7a47c8e2345578af0fa2473d3ac8456856d153d918e94f65b1115248dd23a51e3a4fb1570824d5a1132d64c4626b5)
(br 118
(k 6 5 9 0x1210d2af2b614b1b2e67625e9db84b604196622a5a2b948d90b2a65a12f3b19e8fa2647c24513431073157c6e4225c5cd040934da59214b89567aa41ee864c57225ca6d15318fb9652c9)
(br 100
(k 7 5 10 0x2ca48d0b48abc84a0225e4bd8ae18dad457a1694945262b90998db86324c458d14254991072d3688daa4fae188b941ec2a65296cbc14d3e9ee5313054cc43e9ee7618b4d18b2d97c6dc20655a8b3ceed21b51b3110ab68cf15257da65b2985812b729b48fd169b2908d8d84ab945a9f48da2846cfae5aecc41b54e2a4c2089a6d055e2be1611b4b11b3b0b553d9d2f8dcb646f5)
(br 112
(k 7 5 10 0x9934857c8e82e51412a5ea20c7d8a888d7c1955a8712662888b168a6d72823d5a24d4536b963217252952f52cac52b424d5aa28ad2e53b14a56d14dae596a5c2c646446764aca0abc3aab41b4d22952d2b65e81a2829b3188b9439676b12768a83ecedcb41072a02839dcbe36b5)
(k 8 5 12 0x8772bc4808c5106e578cecb90d91b498a34365e34d4c8c525aa69cb311b2b9529454845ca1d62f5055642a51391627d20d1a10a8313b41a95e2d97a85049747898c5506a572ca48486c9395c8992a48da72d939bd472c651a394728e5a6bd56a314528a594b941074d4e6624b4988e54cd363627a6d0a929506d925a4fe7aa48a5aaa4652f578c2c2958a4bc8d568a2cec30a95ca2622935fa2b942c676486360c56cab43ea9ae5a2a94b9072b66765ca364644c1074557b963215e8311957b94ad22657d6c62a5a2bca541cec9792d529231633b0b19da474557a3c40429c7d9db954a4b4b157c6d6b11))))))
(br 115
(br 137
(k 7 5 11 0x12a89075424aea514ad91aa15d4a21b398a838bb5b223bfc958ed4443168e478d96718a25af14344b49892f2964bb6cf1ba984a9235f12da68c509176a24908c548c559229b899c8c909708f1564b1423b5425d1564bb4c3679dabc456a6054d351b0d958ed21a15b1554cec768ad2944894a8d86caecea7)
(br 83
(k 7 5 11 0x21b3f27ae108690d54b24d2232d93954a20b191caacc9492a7e24ae536c3522ff11e3650d4be764a5214fc479cdc2262536cf29484418bd399230d14a48c142441b4b246c860a1b61ab513d908b5868732360c291a6a260aa90a69230d9890d52b95ff2b)
(br 71
(k 8 5 14 0x1cae108914d419aaa58588cd1452c34296422961ad5a3c9c356420a96ac55c2153151015aa96af2f1ca1aae1909012251507b48d153194915115a2c84aca625668b4d829211cb2920a90a2b452da7c81c6b64b70c6c52894c568ad5a3880a9ad5236535ab479390d39439653671596a8acce53d94872ca4acb568ee11d256e1a7cc9c4564615b6792842d1e0228f2917af93891548e4345bf8b152d3b2365ea4ab520291d143946ac548da2ab5708415295a9cb6d083239b4bd17a13d2f0da29c4435014c4e1a38708b35d2f6d72197abc38aa22b562919f229b051cab4c36962d47112a1d2549ca56d852f4d3e45a8184892ca443aad69a2b30d0b186c66ff5b938e51b4429ca36482b94aea507b549322f499709c44a5da1531929b218290572a541842c54b216a8ad48dca56444a44a55ac96ceff)
(k 7 5 10 0x354d9b3a952f082a24a693d2ba94505da4f45494b4d82b64162ad3689cc354ae5b3bfc858514e1bb840b14f91130d1c2d5bfd1c8e31482a951b13d728749955b2922a48482c568ad51458298c9089ea8b8b94dfc20b21244da4492152bfeceaf))))
(br 131
(k 8 5 11 0x38472a647896c6a8e59898a36431532e5468890faa91ca955ac8c495da0bb01729013d48094a7ab9532394255222eb5448bb55212252b941752b222e5a6b840dea56c9151b415dea2d9f5c33b5aa3c1b2a50faf5728d9073528a557899282a588b96322543d5ca99246728ed07391b951e86a95e2252e13e52d1f458a2223dc2950e588a5216472c34354aeca4b24a61a6f579194452b9390924ad91c238612203256c96c7095554e52f59da956a83)
(k 8 5 12 0xd920a5acbd57052c65b20d98ca95fe2946ab1448ca6e557dfc2e45cc1562425aa1215295c949ff4d1154254ad55a9da1aa4cb848690d9391525b0d9da944ee524964620b0d5892321b3b6aabc829052661aff728b51199ca9a4cbfdb3671277285eb64708a51c27193b96323b47a9fed915252885a9632e58287ab6442dea495fee51721bd22a90ea3546cc2d06395012b23b5b25ca0d0a3fe962625d4ecdea57884bb9472bd41ca5d6aa448083d6aa83405b242d27405caa52823e56b379627f851e76830832cc85ea5047acec389159da0c8ca76465065d80b856a3943fdca6ca5c709191c2a9728a50a5b3b9472a464baa5ff052325494d4ed4a525050a90aea5b3bfdca1c4a69748a8b18c92f8485b2149ea5a5d80a941769a4ee92a970ad6568f)))))
(br 95
(br 106
(br 127
(k 8 5 14 0xac8dda0cac1ca6d095a4d22dd579090eda0b95621e56b25058876d0572e592c547c90d325ba06d72ac4b516acf4b88910272b3c728bd7c8e5679bd420ca919f2af4c8dd06f5e99e48a84a08cf90a132b1ba1bd42c94e84c9213a8996491172884be4dd48abc3b642849924448894192d15cab10f18d8e972a56b5388649ca19297908dd1bab910d9092b164d69925637686952487aa1a95c844cb2486b94daaf13a0fa9d33890a759213b1121a33ec33372a8447874c4488c35cab531c9c485da5561224a917c94328690c362a4847aa227886f4552217ae933d1590a853a15e13a8184c952107d4ea0cd70dd9290d0f190ab33d1e2812435d47cad6b0b20a679111d3211f267a453a25667c24f935c46dae0e2e972a5d6a8d)
(br 133
(k 7 5 11 0xe91f29319e6f0a7b3e661bc94b3d22f5115379254a5ead7212b10e91121ac936ec252224ccf508a49bc1498a9f53b092e656285aeb5129324214da48ce5ea12755848948935aba447cadf24aca18e7a792124417321a1c359239e573b1222450249b5c5a88f48c262aaf)
(br 103
(k 6 5 9 0x242d708d24e96a4b116b962e5077ca5e224df2122f96b8778fa10749bbd23297a90958a7448449ca5e223d2d7c882bbd42040c1d2b48c9e12405725250d13b291274bc444094294bc5aeb5)
(br 115
(k 6 5 10 0xdd1e31b1254150d44a848a8e55a8dd3153a22aa148c4c08f4883e9b563274ec248d88f849379d93746d096e823d7b3d2020ff0d4c834a3d1b2469921ac948b764e4445bcdb0119211e8148c558aaf)
(k 8 5 17 0x3e4e50f9b2942b504a50193a453b0905ea4542f508db76725048dcf434d56027298aaf0f93255e26f1b778af24e5cb960e1deaf13a1c515242dd57b2488a5241c57c5572e5a183e96a1f4a62e41cb432c8e574abce21cab5469de3bf1e3f0b95789d06d1955e4ed0d920e24ad0c4941fe2b29a1ae43ec4dcb772581e2c98489093d722e4af3960f771093e859435720f9bbc1d5e3f95817a969c55e1ac95a853b070e53fc5449d5e424a122684d0de2235baf91152aa959dedd578f550c152220e3e5053f9073951aa11277ca0e12e3fc5425e2377a1abdae0e583dac6b13a1230122307729c4394f550895c24e55aa34909422c40fcf2b505f2c9a42d4ba7d20282a44526ef270e52d482a46aa2d4d60fe57455781ae921ae8a20a7d376b2af0d6484be3952eb55c83f1429d7abbe4693)))))
(br 76
(br 127
(k 8 5 13 0x2446bba4449b22e5451cf254ec3464807536a36ae9d1f223c36d0e16af121548f15ccae4aed1523b5e236636648d96bc14549624e4a91aed9468c9938548adc8ddb393c48db6616f5145468c97a89508557d1632364a93260a036bb4434eab14eae47a8e2af0739c55e54a440b938a455e548a913ab92bc5497a91a18a0a74a986cae4add13a2a450ca9b4c2dda1418d9c48f2a40da715cac5ba152dd15288b9d9315)
(k 8 5 15 0x35c38c444eb246920a80ac4489720d74eae4e2074af4ed579fea21d2bd172ed93be43b5ea2a4653b55e1ba325daaf1d21a4b177bd4648c96e87cb75223e464bb4ef4eae5272317a64811f15196d278bb45ecac5e92176b255e3d478992ed093ce5da22aed88842a2ac94ad269d5c8d918a2a5ba74b252250c4e89d369bc891d2365f2bd6bc2c6e846464c2c9893b8ac8dba4ed272721bb3986a35da9d5c886b65ae4546b8a16cc2c6b9623b4b14ec1deacf082c6c8ac358a455ba46c42c939964a4dd92ed047c549386d8d9ad221d286c6d92bd2724348f488328ea5062a911458290da0cac51632434cac98db755ee7))
(br 116
(k 8 5 11 0x2744e8939f27524f2b5a8a92d4274a97692b5abfd0946b9c9da160853ebb5fe1bc4798c46e764551985b155e21611f0b39d6aaf0d2868d976bfe5613a7121aa91264b89dda50d36a35cab1058c8c4694e23542ff728b122b0b24245490a2aa142bb444448a9b277fb9448840a45cec5578a735c14f211627d76848a35caff4eb248590b7a853b644ccd939a75fe12ea71f4f53a848d3a3656211e9712eb13abfcaf95853a74448f9498854babd922bc4ebe4468972356aff13a7cc2daebd)
(br 71
(k 8 5 13 0x49c49ddb1114195be48a8b9888711fe1f622d74bad4889720f57286cc2c7ca173d6bc9542811f21e31b216d71f222af90a70b67883be50b216d931ae53a1ce9d11918b2537a441a64a7f840b3e16d7508859ba0f98d9d522ff0ea42d0918a3fe172707f2e8cc0a6752e8533492d2221a1124ba581b673271a5ba918db9d5ebd0f924a2331541c253a0eac5578678cf7fc35b239cb916741bfdda464af1458a8a91333aa764aff6e84ec9422af94a87592abc4159e41d0b849fed90f912e91aa5feed958cf086c455ee78088a82ea2a8988b9c93a52cf1056e86e96b1b44445682948cf4a64a88d0ce21119995e5d1ba33cba6954bfdcab1)
(br 66
(k 8 5 13 0x10b20a4c46972bfc2c49d7faf44555226269728a96e8dd85b2485a0211a82b95622346ec2c72ac4505056eabd92931622c5922c5262f49d192a93c464c546cb9472854b7657057f882a0c43562549267517a2a5bac957b9cb797554864aa5ba494b797554b65ca4544eaf442d154353a549d45aa1a8d16254993055c8a92350b08d50c15aecf15e15e7515ee54986ec245084eb9562f50b17a82d6ab09272f56cca4ed67c1c448d935d7a648a5cc42e52ebd7f876abc64c2c5888aac5caff378ed404c915e6487111aff58b94d749849a249c993090b50d954b951a64872ac4c944a2aff1ca5a8c523689588e564abdce32449a7432552731061a4495530d72bfc1d55285b5c4062a82885af4276170d153056cae59f11)
(k 6 5 8 0x2bc7a95ebd0950dda18d991af5f2256539d422a96ced72e576a4c48891948f548d7250cd77c8b922aed5489d12395ae44ebd562cf))))))
(br 103
(br 87
(br 131
(k 8 5 12 0xdd1ead522276aa424aed788a142892bc5aac52023856a4c9111478d9cb2d0b597c95aa6b1257cb5c3b58a3963212af909162894b54d6bd7889cc9c6abe47cac5ba22b1b1aa1ed0d355cb11095958e148850b550ef924e464d517a4a9c5ae1428c9b5c3295a9bc5c8a56e942394a5284aa3752154850bb58a39480ad448682dd708a1152dd1bb01395321e2e5080c9d7a165c21f562dd3882a64251c9699428b2b319e522c5121809551ad097089154b74528389f64eb51c24a52272a85ab23172958aa3745cad5c23886eac48a9ea908e343084d356a454488d7216eb85aa83)
(k 8 5 11 0x142e11d43160a3152920a2462ae1a39fe3fcc61fe489c46ea42e19d8a7c144856af185d0c242a5788e127af1b78435623850dc58fe9e1421654ae12fcbc1bc715a81e56b151424ac15c21065ccb50139416a729bd420815ab845ac6d2e7b888f9284f11cb1117b1b4c8e13d47aa84868a1c9dea22a908f6c50b99394962a5e57052421a52a1f5227cbc44469224480a965249c84c943893d90a4f297894327b0170ad5aad7))
(br 75
(br 107
(k 7 5 12 0xf94e9294461a3648d9b28582899c45aab9088c65b2bd0ff3a882954f62f45260a27549709d43e98a2f6321ff19709ec649318a8e17f871234e182a16362f4389d470896b8636692028c98a4648c9f52d709ee2240490a1a08d54bc64aff121454e29392b15995c85de868849df4992c144f5de49527828e1236454daef96c4452552202235278dd25e211a7170ca5aab5)
(k 8 5 12 0x21434b746ca743aaf4388710e2814187172ad43946eb65625abd4232355ba376732158888c6488a0c44632e510246dba0e3111d47aa04fb015ab84204991b2b17f8d9888f52646e9116cac50635440bd602b916a1ab211624456b191ea3d4db0170882aa5b20ff888f580ad5ca434a3c648dc142d63635642e16ea943b476a5ef15c8b93fcc56a86c8d52f5feb1093b556a7d2122c4c6364a0ad46cac632364b5548938992a676e7152ed62a94415b2274a976ae51f2b099979aa848dd1234ea529914f8aa02455ca464dd1928552c6c20c8f52c442953a829056eb55620c970c6c40480b863607597b8439636a5888a538429603119da3c54838b9488aa5c2d55a891cad0145497890cbc90a350a6e8a58a89976c6c9094b7687d23c25f4f5ac5602415931107d15d91a1490897a8290d3e2a6d80b5572ef))
(k 8 5 12 0x1acdd0f52f922a11b2d7035cbe59468dd06ed3cce4360f1b1076e8ed20edd38d2c375111ba2349db7642d5779254c60f235490d3c47cb743ec8c1651a0be8d298c90be8d779ae850ef9783fc1cef35de220ef96ea653ab90287011f50eb90c9918a537c6c4450e1c2a12d8a0b950523644542e137933257450fa5c96f2025f8dcecb3a0227480ae6cb2791b55de244f509dc6c6f3b86f2fb84468505e289358752025f21d52850d6b282451b290873baa440653275283ea34a6aa444b76122a41f6221de46ef5c8556427710e6b0b21225b4e9f4276224ae2aa170b560eb5)))
(br 107
(br 87
(br 133
(k 8 5 12 0x418838d88dc157220c29e872901250a838cc6c9486d27b1b8aba56ae118a8a83ebd5d20df15568b53a488cdc7aa1a4b50d889212d49b8e995937a1c655a6f3d8265eb2d1330d18a2d44ccb5ea86cc4ac9378293720c308da6f1059b95e5a244831d26d86a9424429cf686a95d2428b556c5636c904ccdc429f2476488f03e9a54a44ba48a91d6abd0c60f59ca965a06d37a44f90de28481126b977c560a20c3dcdc1069bcb652f5122266370d3e4508288ee50d066d5291b48c559207a3aa4415c3a8de7b4894b27a6f20543151924dd4b11b419bdd246e5220c57070cf5066f35a956ad5)
(k 7 5 11 0xad223051c22429782b54465c282af4959f21df054562209729c9c9394d45653131534b0d65c88ad0cef829f32b6ab245691182883850d07969c4924151590a5daa4157a22a7b434bd21a4357ae90ef908454fe6588921709277cab425e228a82fbbcf625b210faa6c1452c4515a1b55933b))
(k 7 5 12 0xef1435e8e91de54c45928705284764bbeee14b5a9ecef43c2c08746b660a3950578905708869ec3ddbc18ca30b03aba5e21b4ba438970ba8f3a4c7431314a4f629694c7d217484ee630588b856a08d9492111a4dca71986ba442e1a0f2b582882d0d4b43ab59214323dd2286e943ad48c91b82b657aff))
(br 71
(br 94
(k 8 5 10 0x4950107f3da16ad042c668a6a884c643752528a967231432a33090a59d8adc8dab278087f28a3f994424fe6d28a8487f28a758c94d5a2174b2161ecff091092f91225040c96024a52585ad4849257f831c24a6c6c808964e22b1b236758cb75233710d938acc847cad434b549610b35944a290b939e43f92c0f2c5538793f9ed5a21a5a9f414b2792c042d61a9c88ab8652d53a87b18a82a2a8952c4a48ac6dc293ad5232b)
(k 8 5 11 0x13b1470f3019dc544894b2b4db2b06d0f29114345ad80fd5a6d959ec4ee421ab3b414328ae35525a7c2c2e8964b9015fc54c9ccb4d9585d24b3b223051d49091182a846a9d21d622659b90b20a13ccb37101386b60cb4d959ec4445f244ca4ba5a941ab0595888cb602728ed1d2889ca9dcb45290d38d1492444e508a974f2174868ba4b38cac225524153b277018a88972cdcfe25ca50fb0110d3c9d642b105d2132d21275ad8599587170884c9436c9c1d4f32b4084447cb166f0110b888dd0ea899bb943a85d434961c3293a496875a6be4c72b5881d4a7489ca434e995c2c748e995b854ab5))
(br 83
(k 8 5 13 0x29449952316727520c70901628e516b2d2164b58a6d062cde3612f3ab150ba58c521ca910f2dadc35920d2464eac542c442e90252893294814881ee1a70ad442e1aa508136921768910bd36a065ac564ba43d9231d311708369228326e3d8889ee3265629093144082061279b49fc385023a5fe14a8196a13330f21b66e1238c944e22049c9d2c5384c3455e8811032d0454cb378891b1159d9c2849841b66f11b49fc465bb331023a61623681968408eb312630b86ad42022d408ea2031510d2065a1b4652062ac538494a131930919232ff21a6588d1592ad)
(br 137
(k 8 5 14 0x18ac9126ad15a445929918ad510e10ead32464ad44ca2424e4af9788dd12b8caf5fe315aa0f938ab4e91d244502b51d25692b7fb247c992192ad52b147f6b1222b4568926aa44e20915e9c56a10a56922bd15a90a958a15b1515add0c64b53b2c83aa5d0ac564c6c5ac3552256c6d2652890837a469a7b2d64ba76a5628950c56aa44388a62443c9fcf6ad5e8931ba76844ba65a24c5a9aae938dac374ed428d50ad12a14da132ed1bad54884365a895ac6c6e9ca5092956c64273156a88522aa190aa4a290d889216a85290a3f0ed4298e3610a7b142428f94098c74af6fec56497c18ad55882733b6aa94454d5a69399dac41ba85a29222b456b763216285245521f29698c12eb131d34249222c4c33b62b263683)
(k 7 5 11 0x74ac4405aa56a944ed221219db554a233450a5a28a9a6ce5631b03168b151018ab545bd2162ba65e314428c54890d52ba43f86f2968aad14a455d244456c568ad58db247c92d708e14edd23c48dab54a20a912366d25c5152e28a9736ac44ec90b865e9ea95aa15270b141868add065369278692d62ba4040b16034514f25c365e1c24b68b4d4a636ad1ba868a7d352321a8aced8a85b55932b))))))))
(br 107
(br 133
(br 95
(k 7 5 12 0x858a95e15984ca53ab12124546d3c9234eaf49686d14a7f4ea6423d5e0994e94f35ce54ad50d628325a19390a691213230a53693b256ab047a8914a48a840c5562f514abd2421b436a94918ab5686085528929b4855e95d1e1b5433e5821aaf945436ac43791ea512223e42989f208364c862aaf04a4f538a957a45502266627f4eba47a86d82811f257cac57ad9)
(k 8 5 13 0x8aab592a922a7f847a0aa15eb04285323d47a94aa10792ba3cc251b0520a9958850a1aa58893b0f550bfd8214a2762a4dd2b1df230850fa6d77c560a20aef64ac4778c11df155087f1eaef64aa5aac71ca6085e8bd7ac949b921147359b6467c8b98a87b3791550d06d5038a0daa20dcac18291522b1122ae91ea38496a62f54154a14a4eba44a53ad50d54a642ad8ad0c436420df21a186d252f514a4855a037d0e42834ec55d214b370ad74c550d88877c849489ca566b91923909f49688494a71b481f4e2614882fbbe42836a9ed92af))
(br 157
(br 106
(k 8 5 13 0x90ae46095a4e83bb05422152f230a992bc4273254685289d8a96c90a2a88921445dec9083216423be468ac15623fc3c51e4b11e7f9926b54b1c3ca0e38438c4507358f61c2bd2421ace2b996877a44779f5431c2779ec919724854d06b369213dc8dde791c21edde83828919f20f72332860dbc4851e3dd1d06c778886a5c7790252cfe48d720e996896a22a590d0d064b1294b907549ac88886ca49bc84fe2d25360b21094cb54b11242a6a2263c8dde7b04d9682cd0c833fc5592af09d30642414da1120d2e54bac44e91141eba1ca6d4ba94b6035a5e0f5f2be41c839ad2e25cb12429d2d9c64e1e2a5274275f28121a4460e1cab144686971f28a96305057ca44ba0ab120ec7a884162a4e95ccfa192cfe0318fe0e9721ac72841b52e31e4a89a751abf)
(k 8 5 15 0x4490abf30407f92a5d7ed91723c58e08f35a357e1532312e25e2a11e4b46afd6250c46afd7aff1ca8388f10d6cc1c5290d46b057e485e2234f17f8f53bc3c582a90e5839de45553411ca3d57a3c5728d9185ccb47b1b207f52afdcb4188b3c509e21b2bf0d9378d99bc9c4ecb57a04ea957f438abe415ee94e863c461a153237a8578c713a2765af93fba62ac91110f6c9579217a8b97280dac92f55e7b048abcf6275722bc9d63c1c274a92b91e27592e98ab84484f1578f9162bf50db23e44c4da18e4b42ac450db2bd4c87286d3968622ab917a409155cd0d0a2f4e147870a3cd6115329b448cf2bd3dabc969624b48acc5c2c72462352e52836c9d4d14a3686da1c9562d98881ed7a0ca7b15390a2b4364abd5a0f9a19c449491d458e8d0369e4e257af58305))
(br 149
(br 145
(k 7 5 12 0x6caf467b944e94d829051e2f91b2b11b2bd0ad6cb3e4a24a78b05cb191923c46cb3e4a74bbc589151cac16790764aa4728b1748af3960ee11e23e492bc54a568415fec70f6254b93cabdc22e54728e486d2c70ae9b8479ecb107b3c4f264d368eaf779210da5c9926b1fe16da3a3dde19c3291a8f25b1c24a6d789095cb3d52d5)
(k 8 5 13 0x7d152778ef3e984b964b548c846592e98a92d385aaf912e2f58225c3a83b4bd0c8abbce16ac142bdea3c454992af2428a9624566eef6a915036c55deb13060ac71b21b325609257883dabca921aad6488ac64d5192394a1a2ac11ca78c963377a58b91ca3964a64ab4205ca78b04d54b83fd0c3c46aa86a226472b06336b5f8bd1b2ad0af78b55f229425d7e213272e55ed52828c85b468f10869be328d5293d12138d0d1957b04232e5a58e54bab60acf1824e4e9496322e460894c7dca29aad92a94125a1aa58ed578846a9463b846083c52ead2825eb054f4382808d36a95824353b1917a8289d1ca3060a718f9058cd0d7eff))
(br 165
(k 8 5 14 0x89ba45888f549131e27b57b5450d3a54872c6532424c91922e8e592c655a3c4504569ec16d5a8d8cb948caaf1560854bc51517f136ab3c23e2a3c4e1071748192c74e92952ba62b19578bd1c2d51b2ad67be45f97a15ee52f434ab59e2f4a0b3c64c54a2b94e22f47ab242e60e1e2e5608e55688cbc4b9419070f18cb0472ab4d6cf0ad17307678a55f9290b967c1c78a84ada8b551a1b48aae43686d57972d515a3d5aac9548e51728c858cc5eb070b163ba42a58e1726b57b55c3230bd468f64659ea190d2323948d52afc468a58c9196caf5d2454569eaf10a586c647289752aa423ebf2f61a8d6085348d5fc7c70a13236abfc67863a345e95acf928b911570b1c33c8a94d433f82e67b1f70abdaa07b2f63eff15a5e894b94e3190d98c892a94929259e8f19896e4624a48c98d35fea563a358305)
(k 7 5 10 0x12e3c43bdaac989abc8898f2d0f5949824450512e44d823060a43593291cb2d5688a9e32944d5ecf0ef6c871295821635f1055894d8e3c4356720cad5639112a28fb56a6ef097326a6e11925e89709c95daac9778c9709ad5f23)))))
(br 95
(br 133
(br 72
(k 8 5 12 0x10d1eac90af3588abd5d22129d10974abdab4317a262dd14305608c97483764a7789bc26aa9d1253d60aa16a94c11574ad6521ff154ca0a1d3154142665a74bd44eb75924149386b49d330d25aef1f29088d325ea1f2326aa9d8a8c986ba4416321ad923c4c94cb754a1fcaf0af388a6364af2cf2335a657a3bc48d3a26493c8e7a2749ba96af8aba42bd3a2754a60bd415157c55d30d13a484a8a654add6ac6c20a7c96d6a1d46c9fc3bd6a5e8f9305aa5b509054942150d6cbd532b7)
(br 100
(k 7 5 11 0x1050caf54441b482a1a25aef369ae3699085768851e3317a91b2647a93776a162ae908a9b49bcb48ac36364a50d13b95cb4295d315a1b543763646e763d49db7511428f91214b515af8dd8da9437657092366ebd5aac708a94add8d86e8dd1bb0d528dd8ac6d323e51505566f1b8aa95d22563a5f24262aaf2561f4779d9158da95aa9d)
(br 149
(br 91
(k 5 5 8 0x20db329354768991da6a96d8229a285827c96c419f56aff242769b2b9)
(k 8 5 12 0xe95eabc24a9d60ae4578c725a575fe9d528dd12135a7572162b513a5aa127d16a21a8aad5625eabc3bd0a5bd061ff250ea3fd06855a89e96499bfc2664a1fce24b4ea95d2172dd0af11b4f5cc149286ca7572ed046ae60a45435c95d23c47ca9b411e25cc15daa5608b116a608b10b192ad4d2ff2423c58215d292127f98d6a4247f84ca7436932c72bcecb2a507795d295aae4828ef1de851ce9ea0d4a3c582af6ad0c355821f29d1aab50e958c24fa252c129e82841c158220b276ab9c609aa4262a21315388b52127cb5506e9578454f94ebb4d920a0c73ac951576b04609dad55c8990d6751212d64f0524663bb449c8d828639217fcec3aa424e4e34d09936c15dac11da78a123b4b21f2ed16ab90de426468335b544a4e2328da2147110a3690cb22de832de3ac94d63051598ba54a8f))
(br 156
(k 8 5 12 0x86972b114ec10d5848e72462f8f560bb5729d22a435624542162a4eba4c10a7c5cfe8f7682c4b990c54f912590b048493a608ef0722d8d873d3d1e6d6aabc0e2909ab1b22e748e738a3cda4846b0c6739258ba3c2fa431b429210e998a66908ac45e6248e6690a3c6a9d2214be21a9990c6d3a0e26d0e3212669084b368ac53c4399a421d2ed22ee73e4da8f0e7354da53e431b60a946a8b70ed53942c107f6aa74365424e9f5ea063bb582a72463b62a16192bb5829d5c84ea1ad51ce90a3c2972523dda354368fe485aa1fd1eed8a876c85834310d7391506d3c9e299304a7a3dda24ac111e73d3c554daef6a9ad5e485251e23e5d23f89d17278b04973108324e998686d21a454fe9d74c6c0ec7f988c71c4d62d6ed29a49cff0d7387f0359b64a46e6ec174a3d4a75)
(k 7 5 11 0x11f25262253258dba42251574be4448e9948ff5dc8f31b554ab504b48c9fd4b1b738889194264aa503fc564aed4783e5218d91e6d22e435fe850c67cad5d22d4ef1d2f90496526d3888523cc6a56aabc2430d1c5d24546eae4748579c517478ff8da95ce052ae65a6cc9452ba5da0f5424daaf23625b091d32131890ba6524849d8d612d1f0909dbc5d32938a95aa9d)))))
(br 149
(br 91
(k 8 5 13 0xf939c4a5da3b5823556a4b1056c8ef08382b64fb090352d8508e26d10d949a5624645360a72d8c2c55514d86d2dda52dcb770ed415321a49190d34b9562856c8a0927b2a0a8535429cd98292520b1f29a4947da0a0b21769d40b26d9889dc350550b958229b313e429e9ad902da5d06e90949632520e1ae50b1a5c96124e51caa11ca6a9f258a0c72a54b67d5abfc428bd2470512576846a5e0ab16c8e704ce7b4142c14ed1da9960ae4868929f2e90a194b9d6a48ca0a52e714d0b64bca61aff729091d2ff072d24e610d72bfcb6a16a81cd4e464c950b94a6a1a1b45d50b645a9de1c5b20da2e90d3fdcea71496aa85ca5b1de4c92e0a91)
(br 127
(br 141
(k 7 5 12 0x2f473c14515224e8910c2a7738cfa0b7413ae913aa0bc5216a94d29b29729592d248d044b9ca15e529b582304a6b9545488b16cd0c4869a5e5822c5b319828a7c948f86152c648286d24460c16de5bd1f8cd05ba711aa17aa08b594c95d2294f91827cd05ba2c5ca29233db2214c16ed042859e1caa160d645391952d360a8d)
(k 8 5 12 0x39d09418e74264ae920a84b04394b986a12d5083141a88b94e9adba2944197b257483760ae70b96e836a560a14b05374b26360c644954a21b4d2129d6a8a5608b113ad5304968d0a6b05da3743a875b7a52c18286ea948284b967048a96d36f6ec9676d5848609b3050a0a46a22bd82dd8c9c472852ba450b05da2bc7694ac13485aa2482b05ce1caa51724eb3c9b850bb64284b05aa24b097c83a5aa182a5768a6abc52b060b211ab0918241460962ed19ed5908d584d9c14ac18289db5613433885c90948ce69d0b925ad45c86aa0a69508730e2a572b051a11a3a98223506e914a469b30506d608b574c96328f))
(br 115
(k 8 5 12 0x6aae4899d3190d525282b04c62946c8aeb93882bca560c645c83698305579c4961e34118305183311aa11a396324f60ae4484d582919416d6af15d0c4a88cd0429b3760c164e35419e9d8ca0b4f08cb060a394d5589234e9cc4954a4144ec6683275c93121b4306d8292586c9c94a468692572863d3460c960b1957a3c57848abdba3056a0dac6a6f1915e17960c654b2715e2be320fe4293d2d582a52bc52889c6a464f598296b4de8213b1909d8cbe53116a98ae44149d20b595cd5e531b)
(br 103
(k 7 5 10 0x4a48a9f3070d57cad43560e50c2449e363bc5b3053a3944164ed550a443e5278d92324a1fe86ed11e3b5828da343fa4e0e28ca65baf94eae4608768efaac1e5216b07252555dac1b289d23c4a56a1fd3b0708582c6c9393b3886926690a867176b06821058da1420b1b72a3c949274788f2e5dac14693b21a8d13a4bbbca5a821c48d3688d1f43896d3a4bbb47290777c8daaa5)
(k 8 5 17 0x48af4286a58aba4a1932dd1627798209793bc4274d67124e4698e8f132779671f92d4340d671264db27252ef4e92d63c1c4864e4851ae9034d064248490929aa9e3433893721a6f484c746b054a4544ea4e9924a6395749d3a1fc9d4c9573bd2525b1538c1c50ce213ac746b0572ed2d2163278685cb651e071a19594692723572ed60c145c8f9b78a4c26ee2e41cb7735835a460aaf09d6ea523b62a3c496bb642a52de25b09242edbbc9ce211372ad448a84bb90d728dd7c82c9b4c70c72cc85daa5468a53b452a845294276c4c5a4a092da6bb54a29450d5f056ec85ded50609aeae304e9908f925290bb662364609b2ed5c864b74d5848e91ba729011d3456a894a744eb1c4eae5db077786090974d5c74a3e3323)))))
(br 141
(br 72
(br 106
(k 8 5 14 0x789d3257f85c5256ecedf210a63cee52a51d2829ce7f8dd20ae723eff25abc227291cb2d25a5d07747ce69d5282ca3e4a5d23b094ba47f8b2f11e305aaa026b57c9c31d4a21496ba60e29452b962a4560a22659296454fa2765ae97c9274a5431cb136789d286a520a4166e2964e4b739fc348ff748396267f4e8593fc495f243592729514f5d23949eba474bfc5b3b202cf127aa93d2db3b74ca54a1f29d182e509d2e9ad428d1ea11a9d80aa2788af96872a9452b1ed249c9eb94939ca9d6782cabc5295e83072ca494a727aa429d2c89da95d24dd423b0c95284b6aa25b599e9214a68aa54e8e6242b54b85ea144b5214e5eadd579ae46ef23e47d43938f9394ef24e778f1898ed42b7)
(br 124
(k 6 5 8 0xb71197f85a9f62715060a36330520ad913746a5a1298cabe2ae90929d55e2873b52896a8aa514a296867f1e214b5114a9da294580c6532dd)
(k 8 5 14 0x3c4d916e4e86d0ef35a154ae51194a5ca394465caa516a3954a14a8546bbcd62f47aba48a857933458cb743be6250a2a28add8cb9593230dd6497a22add4c829f2d375eac91eabd38850d0d6e17b271ca1933117a716ed0e82202dd053ca592e50639432d7aba51b171ba28add5288cb757a37471047e8a4f50b196ea9429d1f72ade82052a1632dd03baa95192ba40aa8ee52a57ab951aff16e12546ca5d21293fcc62a2dc52a661a0a546c648c91a4351952a14284c1a1addca21a8ca948c91957b24c122a2e45cc4c5ca9aff123578af989437f9ae32996eb9c6e992738649ceaf2322db196e86ec65cea5388af106a53f8a71ca94890bfe32a5468e51bae715e679191638cb9d4a710e75088cb9d4a8d608e7119389cea532532232e547c5390d47dca8d046a4ac1a1b9d6f05)))
(br 114
(k 8 5 13 0x222d50c188a8448cdd1a56216ad5262354a1a7298b9e27112530546850962214d3430691f6871f5bbfc25d6a4c44b8d94eca46958842ac592f511542836662852748cc15ce23239cfe9d648dd10a971de38a75623bc86ac5aab919216367948d51f4829b4406829da2905113a6ca4838e69d1fe888b10c93ecec41e766b36a5e8620a94a82cf2824453ae78c842c8c1b50acf09d679014f6464ed451cc4ed0a9794b55de0229ad0a17ce920259e526b3891911e38d146a91f394e89cc04a6ca5826d044e87296085f308d54bad51a2850510abeca447864a73114eb9c0e7479d327418f53a687171d23544e9d2715881f5aa451723b22e1f5929d42cecfea5)
(br 100
(k 8 5 12 0x29c47d323550a0d6857791f0db4d13bbdcb4e2a51aa5090511574c5dea1e482a15721b48a8a09ad1a9d8e789a154ac72462948b9f2bd748779e43f8f2dd1de529176ed0c3bcf222add3bcda6b22a3bcf1529236ed04368796eb9d321d3151d23bd62f51de45682bd05ec66468293745e82075a0c65cedd4292d3c4dd1bae704cba4db2711574a4e2641f54af19d9fc3a65a88888c8436a232d91bbdaaaf07f8a8739fc1ce6ea0cfea512314ae78cc553248c44c5cc8e32dd1d2295238cc550a444374fa4452377abc20d324449da6f237786d31c6146a95aa9d)
(br 128
(k 7 5 11 0xd914a22ab90d6a54296e6cc442356a2d45ab754acf11913aa56ebe45c95e2e44babca61ea6d13d91891abd4a8314516b3b16a83528831072357d54b210aaf27467c4417a6d429214e842abd6b23359236e883abc0daef35a95e2d5)
(k 8 5 13 0x8cb744e84ea95bacf1b22e53a3bd5ebd083ae53a3656e4359e8d1132329d0a1b3d3b118684ea950d227416eb9c0fee98a89909d52d0dbaf91de275fe3043be43237a890b056e5c8e71ba2aa909ae46ef57b54749ce8691515ef911a8a9135c8f957b9dba265ea09da2b74275baf90da0966d374e2283453e488c35154e982e7529673c46ea26e711137428a9bd7e22275eb2357bbc0f536a754a8d2ddaa24add2523753a8d08946a2a2d5baf90ff1ba9d5c8dd02e60a854a9114e9fd5e374789d2850dd4b50a51505369c43751a374e29d2328ab054ae70f55aadc7f8ff077cf67623652b512938b054a242dd1ce1b60ac11119da52a50dd739fc4a94588bbd5e3c438ba44ece2514e977abc484af91bd42951aff4eb56aa83)))))
(br 157
(br 53
(br 70
(k 8 5 14 0x2742e50663bb431ca54e9b20b2a542c440a594929a0b959e1d492a84909caa576b04508f55e8a164925107432148f19210b43729cd4ae9101489ca405094e872b047aa74915094f1826490d72d0ca79de27488b94074965066ea74274b2e52792e863f0b280a3d4ad514239863b244ea84b57a8cf1d26ebe4848e9165094e90d1cb2550b55221f2b51116ab9494b240fc3887f296a9f2910c94e8d548994252d5918b5888d592c054b07)
(k 8 5 13 0x23c3a4c17684ea944955e5cb56720d960bb492972d572d0c29452b946976880af44053aa57c84054ae56ac1c57876a0cf51b301478bd0e56aabc35522122d5808f1122d592a960e18f251f2bd0b97697aa71d2245073a57a304e52230708aca4dae908492182a464add6aabc354972489d2d8ed0d557ba4da1da571824bbe42e831c929d7c9d6723a483cb5921bad50f1324dae922b0748874ca42be0f2d72a96867120a4a494b3c4e842d065215e52a0ce592bb60e042b264252bb5d21d24c8e5648c92d57aaf10ab913a415928089d2d5caa5888a53947893a63ca4728e55a84053aa504eb265239602af202b51ea276029183c8c4b82756a3f838b55c89d2d44ec044e96ae51ca9190796b254b11246415ba28448a4a37686af9c9672e44b8dd5c91152d0d9233d5780c85aaef))
(br 37
(br 91
(k 6 5 9 0x729a44a5057287fa13430d30d6aa44444efaa8ff3d5ca7d0795e9016c87940582364c920a571056caf522990da4681c51ae56c8ff1f56ab1)
(br 161
(k 8 5 13 0x24a60bb47790d275aab51de3f894a4b776aabc57892b751e608ef1de86ca43761b256a87cddcef74a94749ba255b225c67838b6467a2a7f76a757207f485dab104ac85ded5578d51aaaf162354dda28ed11ad590a7436a42c15287f1ba5ea34908789bb216aabc3f8ed375f2a53ace4485aa1ba376829906d52ba41b5de3748a9b4e22944ca526d14af1bbb555e3748a94ae920e3a51a2128aa041f54af1bbb553ac922a2952d88827498c5d5ec9748af1da1c4b2a56094114a15e7114b4183e350d1d2898b9868e91fe2b2916a23488ad54a2e4a5254528a58a9c55f2d1722e425d5f2d58c95aae514a295f23e46785295e716ec95322948d6088aac2c9748f13948d11a9720e3a4729654aef1ba2751a0e30993bfc4087184838c95baf91de72883182485ba7157c15aa91)
(k 8 5 13 0x77ba43b58313182122d51eab12be4e1aa7f8987d048522975a86e9655ed53a5de53063a662a7c83956263c54f9968ed35464ac4769d2a5948a5132b115e530d95884e9b2837486794daa7f1ca1027f6a873212e90fe835281b47e3fa7472b656271938f5132cf12d3c9b25a8579c5cb111b272bb4648c72bde203f1077796a4aaf729010a5748e53ec456a12f2d1454b55f2948b55de1929119220ddac7064bd562394b552ba4295dac12124e83f1115a922ef21a305075152b551b0715e45cc752860a951a294678cf529679ca0c6cc064e8f)))
(br 91
(k 7 5 14 0xd5162649f49289905f33cd2b5418c10e50b1729a64a97a1bfc0c936a04609d4a626506102c1a98c16a8ef24a3956343398b522f01162e50b18bb24d21ab3932464b94faf510a215ca41cb16c8e526582b916a728f52f472a0c4c5ca5ed0e2e1328310d3952f437f8990e54192539686778194834ca14af4182886ca4ff4247f9de3051582a85aa91)
(k 8 5 14 0xe56cbb45e860ae5da245caa710a374ed5c992374f50854b9a4b972ac47f9da3b5257c8748ed5ca229d1697cb046093b55418dd25d92164e9488f13d4e92226a8d548cb5caa507d07398ae53a749ca1aa64c44728f550bb60e122bd088a1592e52124352572b552e3546cc2464ae4849b274a45f23a474b2474a444a8e2e50d572c4d4a1eaed1f2419caa516252ba4728a539420ee552cb62a90b56a27f09d2d45aa95370f9445b3014783ead491122264e588850c94e56aa5c649da16b5d748d53a5caa514a35522192a5244b574be686434648b913acf6c89d0e2cf72c445093a275720e23950a1c47e9752bb42464a1254ea95daf9142222a5728911d247937a1a953a404e93956ad583c9c50872a4b073a5da828c910ae51630920241592b9888c93952112e32542f50e55aae422707508dd82a45aaef))))
(br 53
(k 8 5 11 0x1eac9085769a425d0952be425e4acf2122bc6ea4457b964ae70a7294f974869446662e4978fbfc679115c9fe33c6c9cab93fe823747296acf0b93750a22ee574b24d22f492a942869992b75f3191ba76992738949bb196789d39c738a53650b111ce39c41bb662c116ad55c8bd28452b04648e95e8dd8b8c923dce9d19e3a52239e02b5048d34975a848b9d3ad5848cf1b26489cc8ddb071434b523648d91069d76ba491b55ea2841dac15ca742950a4ea0c3d5d223ea56a874d0eaa1aa9d25ca6910a54790d14b2922f11a1b95fe8d)
(k 8 5 10 0xa53e4528e9648a572ac48497224488b95b2e72221cad51f26ac263e39c3b5d2831ea9114e52962e594bfc7a8d9888a545509748b509192b7423e62a57384c54a8bb1c58b66a27f1394c9822f61224ac111e44d83291cb11132479a492be59e1d2831ba74a45ff190cf22307998ed8f8e512e1f582ed988bd0e748ad458b56123646a8d5a18b50e6978fca4349623b4b10bd48c96c7177a89123283162ab8e9bdd0cbda22394b186ccc3d450b55222d53110c456929772c7dfeb7))))))
(br 99
(br 149
(br 112
(br 106
(k 8 5 12 0x19ea119e57c8caba8e42d479b852915415627d0e6a1918b72166f4dc03ed66df059dc8c8e47c589f422552dd24648d3ab529bbca58cf829ce282a11ba82d2d523bc6f29494a0aa15a9ac48e3e4dcb10f22bd6a41e6e599083ab9cb722a82ac4e213d0d6658ab9ca12127785980ad54a8f11223e2a5087fc8d151153e9b60a0fa3bcdb05122a15b847b3c3764233e2b3b08f67c8c84bfc9490511e3bcfb699d847bbe467fac419f298aa856a22b472428a92115e7691bbc196428f24684890d360aff548ff27a5941c1d68edd13d2cc8c94a6e4ec6b4ec542165a3692145411e12dd4e9c4416364f49d152dd90d055e83)
(k 8 5 14 0x4ec65ba82bfc5ad1c5ab9cef22a828b11ba1b5ce3d4dd2cabe8e41482aa494ad47acc4276322a60add7fa0c1bb470dd82bfd069916220d5e14782d2d9e0a5828718aabdce8f0da030d750a831d89ca844ec2bd1d9246e0a837a88da0c22b3b41b25da46490b3c19e839dc542bd1e3fd071b0fa4787abfc3f967a09b44548ecf41d356ab72764ee623be46325da1ff1f08f242835acc5ea4ece70b591bbc0972377a0c1ce9d578e7589c62ae90eda083584555e8364ca59e2a2f5040b759f159d94523eaf0f671404a28649cd5154bb64707))
(br 130
(k 8 5 13 0x172ed15e91890bb4a6b654b250b9235dac11ea1f4e757b544bddaa70dd33ce75c8a514add1ba997f833d728d1725354ad9132dd9282354ad913157852a351ee760c648d8ed3565e1baff0ed7fa647a972c1538235daf511a76ae442dea84848d1aed236e75cdc43b48db9d723048dd1c3066f0b7aa1267478c11aadd1626a90e1828f9d860bb43fb765ef522a60846b05ceb9182236e76e8e70c24bd3b35a1add6aabc6e8f148cdd6a86ec6e32ff41aa4374913c5723b484b3c58cde1e3299d8cf84a9452a664a1ccdd2c44551e1ba8ad1d061f48f29ab5d1646af6abbc21e4a8488519e8d5c87ab649888d5cb9cea45421e5f3108f3d973237792f0da5c931589099292c979df3b2de4bca3bd5de872de1b4cfbf91b1234d19e33d7325b3bfc3698222b456a898cec548db4777abd06b7)
(br 106
(k 8 5 15 0x97abc8daa49795e76adc788610a6bc47ab765e7fd2ce7578e72d51a858ff15f0728e21b07978877fd2d526b22a9d90e214f139d8233c84b753a39d6246884a2691061a7a1c4246ec34d2434dd43bfc0f70d73891cb5e21ec876eabd5248c3092921cda45451cdb2964892a536711dceaf33d6e8306d0919755285bc441ca57886d0b58ab9d6f45578a92dc29b2f42d5e21d52f17a9232162350b52852c952d54bc6128f08f7888d142f123e4607528f4d78c8c10794cdc47c8de33b57828552f1898535921ee16af13a64ac4276f1948dd242f1978376434710f0b3790b24241d075510ea19baa5eaef)
(k 8 5 12 0x3a5150548af38c260edd0b77a8f56c91516a41c76a53643ea022a4af38883172ef4cb7646cf036bd5de26ef51ead95890d1eab764c2c868f511ab5246b1748991528c89953a95baff14a182dd8c874abc1d55e232af8a99f0d03aabd9260915071a090d8cae532dd418b548c4e84e9456294c541d56b311e2252cf86ae42a6028a84c92529f4167ae44ccc61aa547b9c20c839e420d0b155885bc54398ef9dc1d5229a859079daa5ba37446a4646cf148c86b75525ba0c13239c95527891aa77f8ef21a94cbc54b3c679df3b12f9284aaa5e248c54b3dce8f1221d4713bc47c2d3a99115298cf419ceb710b4e96e39c831ce7554820cd7251fe4883fdce6b92a751ac15c9294c48f972dd06f838bdbc5826b0ff7889dc1d1aa719e33c83cecb242d0d173317390748c5ccc4428fe7578a3d4aed))))
(br 65
(br 141
(br 112
(k 8 5 13 0x22a769f47aa0e8f22aff10776864bd47924542b71016a9ea39c4ddaa6d26e8ca14738e7478ef898de9d8a88c8ee0ab10e98a91539d1e2ced509dcc5eac90afbd676dd7786ea2aa1088a16766f25a324dd9dbbe2613b150d58ab75fea91d2192514287b9d9f23e49dba5073783dc543bd6e75074c54ca85769ea3d60a415aa203171cf472be21676ef11e0ba919dc1dbaaf2027a8a3a3cef3fe2a22a6acdc6ac0446894bd60f7525a82913233371530106f2bd0ac98ad04da11e4ed2357c1c0deaf6481bcb2af91cdcf648c899134e88f1d2af9b85168f3780c5414fa6a168f05021d1e6f2d7c83568a9ec847ca27470f996c05bab5)
(k 8 5 14 0x1de94b540f21fd0ab12a592ed0c19bc141baa91d2b589bfc6e9de192b51da0f6852d59282ac5ea3d5151eab71aab57f9f45a9de1ba2a652d51521dea964bb43066f057a88ab54b70dd6aad46ea86a77fa446e9821daf90b776c1d133f905374e7115549154e8e71438ba76dd9cbb51e3b4738f96ec4dfeb90f56487fa747cad44662a3bd194348cc556a7ab25d2535131138ac35ce24648c7cc4cef42b25ba1533711741d1e3d49da1445d0a45d1f4306090a6f9dc1d524c4a093990ceddedd1520a3373bdd21b4ef5b86127691d441f4da54cdca7bbd0ac9768c121464b7422a23cda23cf660aa5db37828e722a7f0c17aaa4a7c4c2a24a553772de763b6470709193cda09f210a992a2b236ebbdaaaf))
(br 157
(br 119
(k 7 5 11 0x1925b8b757c447491147890cf56ee109167c9416f1370bd470b742dd1154962485ea0f64c56f21048aa64add57bb410edd9083d96f21445c241c67ade26222788e948834c441a622c936c1c3c49e7b0f611e3dc85dadd57b547096e23c5bc8cda1222dd1170aa47a992b10b11f454d35aaaf3d852642d510f2508f908d592abdbb05)
(k 8 5 14 0x4362a913c5aa2e5dac91da242649fed557b746488f5a8ed5c87491583abc839056c90736ac6a27f03d88564ba56a1b2e90869ee8eb55883b49ec110a3f99f0723d728d246415b241d9230537173431fe214694155e2be6e7b0d22560a30429e4add12b155c9057a86cb76728f08f122324daaf35c1dda0e93dabcabc4ca39e24166e20b471d23762a8784894d1c877aa3c324dd11d5f076aaa4968579ede233e2616b113640fab512af15788f2bd02d50af928578911b6631564bb60eb704556ae90d57aa3e8616a16a3fc56be2627b0ed16a2453aafc54f6c957ba66e1fe67d0c67ade2610276857d544ec45ab23057a76aa7a82a454a56aaa2c8ddb290af1f56a214678ed2755e7b6484ead45786d7693ac998c560ee1))
(k 7 5 13 0xd5374415bb1920eb7192326326b19e548c907576adcf73120a20ec96e8cf26e7f76876a9cd6b91da23e2e35517a1898cbd159b8a1139978af0961d56d33d5f2f64a4aed83bd4364b567838ba4d5057be5bacf35c4c3a5da3545896e26ff22e22a7486ebfc8f40c5e869b837662ff33c678a97f8e9354ce6b8993111544c89d4e62cf11e16acf2593157c8e0ee1)))
(br 100
(br 119
(k 8 5 13 0x48d4f246af0ae2d476ae498bd47addca63586e945769ab23578f52a66ac46271b2629793925e4ccc6464c491d26ee35450c76b73986acdc8dcc52357c2c749da7a91b6e894bd51183844c44dd0b62372942bd6262e51b0f6cf0d590b743d9dc4890517252cb6229091b236515aa515db291ba2a4d533ddb211725487b6786ac85ba2d54b2da18ec7a905889d2295aa2d60e6baf86ec2c589ec6a8f677052b556228446deab10fab5379311ba448a56ac84828a2a95ab11c58ee6e2c487152415627120ab707788b56473b)
(k 8 5 15 0xb553c548af6e838abdd2234a5aa5aa6b0af19e33e76e115ee71c3110f957ba43795e2526f54b54d71301fc8d5e2e4e144c3e82a45b915589534d97bb5ea444579db23709ee963b44e9dae10b9768e157c8e361627144c0a976bd696162e915253dc3312be274455c2b5262a93788aaa59f439d9ecee1d28d13a215eae125e2369db843bd2d9e3847acbc3890b3b44cdea91c2978dd3847d9d9191c289a5abcd70711a2bc2bd3b7abb48d15e1156eabe76e106f769c60e070abcf62be164abb4246709ed5e385174bc5cc2e86dd4c8af0af8c88d70ad5d2a7))
(br 72
(br 53
(k 8 5 11 0x2bc57c6c9795216b2908d7aced9f0707f95ed5386361baaf3a457b55de46c7799f3b1aa4edc2b58391c838c11baa77f883a34e18f883aa4838e953b855e374c116a25b676eb545a8d554897aa4ce3855f0767860a9c41d1aa920e34a16af1ba608b5152ed83b3c5483dad471748a14ee0ee10a1708ff41c89b3d523c50b57b548f4b0dd769fe1db1ba78dd152e116ae91521c2b51fef1a5b56261d244daab577857c6c57be4708a1202b58dca415ed53b6972f1e2969f22a4af152f17688aca5c33b839bc5794a2e51a454e9708b914acf2be36e7)
(k 8 5 14 0x2bc3b4e1578b716e70ad4fb4b0ed3855f1b036a355235454bfd6a3b454b54530e15a8c1528dd1bad516a7b238a92d696ff8d8f50f5a5ad448c7619eb919eb525c6c3a4a926ee15a8dd1aa1851b70ad4435aa60a94769c246daaa91dcee0e41c608c16785aba5c20a3cddc2b528e7f8dd67aa5aa0d516af96eb3d3719ee725c6e26770a5928ed48e72898af052b5490b76873b3d9291420a96e8b537a6ef59d896a342bd6a5391b845a95e4be6e3784566ee115e5391b545c8a1cec4cae4354762247d91abdbaed8d8af0fae120a70a644be0ab714a27ab0c8c9ba429cc55c22847708737b75ead585bbc6088541442a35da20a46bb41fedd76b0616a7))
(br 128
(k 8 5 10 0x2c473a94738e7a19cc6abd40de91b55e23e491b55ba3548bb75ceaf048e0eaf6e92324648d4eaf5ab842bdba0af48e0edd6787115286ae42961a45583137384555f2f12f57bc489b9c7396244d6a7f6a848d1ed523e48e0e54b7423e5a48e0e23e949ac4f64647e528f6aad5c34b19e6a9373d448c47a475d9bc544de2a48d372467d6acf43bcfa53d1e294f54dcb32d709130a508f48d4b1957be45a9231ad5ed50796a842c654a48c8f9ac8b93791a3d5e20f2354b85bb1b)
(br 156
(br 58
(k 8 5 12 0x2a43889d47ae43bd52d50a58d8e118287858a50a970b5646a110b33dea216b907fd0d0b5ca9c4788f5ba16af768c121c23d321e4cf4aabdaa08f125609c68685bb54af105c9c2af2990913a21d4a53d5eed09d295724c55f0da18a51aa2e61acf0a55c95e6b89b9c2961c4e1738e1538a72471f246ef0e24c5c34b299ec9892a7784293a8f7094139cd51de384e74794e7ba18ef89c6c778a50f29d709ad5e21a48d1511a77cec86c6d9e23c47a75cf4114e47cd641c1ad3a8d08f8b857bfe834309d8abbe3614e8d3be76ed2763d45853b158db8572dd)
(k 8 5 11 0x1ba1aaa935854b54538d56ebfc53bb5eb4b2121aaa17ac2c0b177c2d1e14b6aa84d68708f738f519ed55087f86a9ae2b4b14b35c6dba5b8a13b489942d558b8438470ac51e44c4690b31538e711aed22ae13592322676b9c4e89d4c84ed0483a3c32a65da48ca970b7636b91e28386e9631b0e70b4790b2363c4dda5bfd4e3e5370a167b9c8da9e261aa7fc6d071421f2c1226d578870a148bc9445cff8f8d58992f83aa5bb4b0cf4391b11ac189b9cd6a5))
(k 7 5 10 0xe111b57a162bdc253070b756a0f142d5ed502be2b1b6eb866e17246d5f0d73d0c3747c8b570cdc94b9c1c34173b3e3653c355522d5c34b09d708af38457ca636e735c4c3745bc1415edd9085ac866e91b56761728f284b711148454c55c27ab5616ef)))))))
(br 103
(br 149
(br 71
(br 90
(k 8 5 11 0xb90dea5097c260a29418daab991bbc829fe5c86f1fea09b54b19212495096a8d51aae75c88dc04729bd4aa91f27f85cc14a53e4963d44bd72415eb25a5882d8c2764a276372717249e4aa5739fc778ef1aa9d3e8a0b948d9aa41a4a9d7f8e506d20e0a5e97c46a75ea36482bbc3c9f29d5c883414a7b9ca691b7291b494e5a0c654a5b0de485063560e0e5838daa9a08830fa6d0e736c6d4a22a4ec6d0714183a0c2f90593b9cfe0791434972915085529b4b31b2de8a9cb071093e5064a4f93091550894c54534b26b52b54275f29dab4b6e1)
(k 8 5 13 0xad24b0514abd11a4950652dce4a425652e756ae441420e0a631e2bd52a1448dde232355de5b43877cbd4a1c25b1b24951b19246768ed978494b2eda09f2f11da49ca0a528586b9d729d105708d51aa82a34414d506ad260a8d90c8c294951e4963b43c50b052c842a355a08d82c85aae75caa43688d568d90e24b0de10671082c85b284a343951a73c64766d528ed20ad542414cf2b911a394dea5548b91e4788490e7939b5061b43b54323549212a4738c23fc848cca2a5469acce1ceb90419c5726c820ddb21436f6a507a9b542b7212102ad22a9d5c8d910672a34e752c64b6c1))
(br 65
(br 91
(k 7 5 13 0x9912eb51b2384da4c8e525d6a1ed5e7d093ab52226491235b2384729091edc2ad1057790929ad920a5d6a16af92323db955e1eae10997ab647a87b57b941ee3225db221c3dabdc2b594a04769b2b920a0be7b29af55a9da14d5abd4bf943056c9caff16a64a0a234b57a8a6c15fe143056c8365fe56c15db0d21a285c260823b8470a8484a5d6a4b44a61ab54144855a077215a9212cb855ed5)
(k 8 5 13 0x27478929529c41ba913889d70dbc708e194a1a2bc86830abdbb19212ef1cee14eab41f270b755e1156ed0c7c9f50d4e894b6457b850a3b52f2322325f3e9272c927389c29d4c891122dd3844a515768e786a74868dd48ddad9568a8a825055982c8443642e706b90b85aab9090c149d5c886bc425c675cc154a39c7ac155e504f9242e71ce39d4a2df47a1c164e1ca914344e8349b5e28985b2fa9452a264847896cbeb94685cbe51517305252868a582b6486846a951394b9632c10f515eabcedc223417d72e14286cd1c6ebfc949ff25252828e59791924ad97c9fc244ff72a344260aef0dda6a4e909213960ee15690d21a8d25211ab982c641ee3243486a951ae560890a26ef14d3d9298385f55c51613079187b41c94a1c246dda2a7a41491ca69a3d12d8492394a962a283430de5755e5920e578d72390b85aab5))
(br 119
(k 7 5 10 0x21c3ea74355426c89d76af4b50ad4e85bd063645572484f122a496333f9482123b97a1c14f1dcbd72ad82905294f50c6102b5299153e8dd20282ad4d6b96aa5c4e8aa9aa912156e2dd6a3942d55a8d0a9509211bca397d6ad57084bde24eaf43586f20e5f6aad54a2b40e25f4ea64468dd1331597ce47689d25ab51da433ec1c25cd64bc838b65f5ab557323)
(k 8 5 12 0x9d7cab4579ec2b56a57c6c15a5056af98d8e524aa12365bb245ba36b5948e11baf908abe5431ba391916e46636b57fd2c4368e21486aa4a2a755a21b471478d91b94ab43868e2a51ba0b556a1cb4703eca55a5aa048a92776a74508a154b5582e718225292ab47296ac10b554b54f63647c8c1729296cc64e115ea91b27088ab85f2b58d8b9232949f221b4d0d98cca64aad0e58cb04a38b57c88cca5ca1529976c6d2e2b459e322b5b2b90eda08489255cab4a546915394598cb048d828652d570ad5ce6b1b2768ad17a5b15e59e9af993876ab427527aa88da1450b5682b570857b745ca5e3256e54bb42d5f2e122a2f4c12d51a3b5522823568eb5709ae963043b4beb917221c375e26aabcd6a916a285ea234d572adc5356a7693a3b4dd2d57213ab509d2d4beb946854ae45161251642b56ab864707))))
(br 119
(br 141
(k 8 5 11 0x3752d0ed70a746a9210912be3b72b26861920ceed0ed8aa5d226cd7e26b715a15578a84275db134888cab4488854b9ac4ea3d4abd08cab5ba3c497b7478896cedba7311a504aab64769aa916ec8d524a464bb4789ba3743b662c929cbc4788523cb68d4e88aab4455bad504cbb6769d3c52eb920222a72a02973586b15a405aa6f080b54d697092cedaa214d6a5035a16825059206b4bc05aab99186a8c996c046a95f27a8cc9ca635442a5cd723708af8d72d2944b48f5c86f06b80a154b411c2429274b52f569a45c94a24f495052d7284f552e10fab956b5622b5)
(k 8 5 12 0x569ea4b212274f55ed3c223195e9211ea72ca5931312122638642ed4e92d494508a191b6478a46a92521932976850bc5ea4b4508a9949a5ca2852d484f56aa5d6e084b755a212dd3c54ad910911e870f16aa45429d5e8dd27464a22355572de4273076b253a5b0dd568f1242dd5488f4ec8c2432f50d5a3b4f55b8ed889116aa5d7229480c841cb2511a23ecf317a85ccb60214a80b5643231098396e485aae11720c95c96e47cb65e2028f14a47ae68214b013945268a9e93d5c89ea154b2314aaa95a22452de5cb2d6ac456b3b))
(br 131
(br 141
(k 8 5 13 0xaf4945eb64928a92be0215aafa2b74988b535898a8b190b5809278c9ad4ae516a1f55e2bc2d4d727489b329048c954a5c860a942da2691508495b29d17a2f5b2a50a6af3945b97291788af15a4542a4e34109d2464a8d9cae5ba11ab90fa52cfeaf0e2456262bcd69164bb4769ba2b46b1da2f4b56ec4d2225add096b753a096ab632dd5ad2d724c5190b76492d465ba514d74b57be4548ed15a2a41d53a8d9cb7572464a18a94abb4e5142284f612a7b9489d98c5592484a2a0290b5411aad8cb942751910ac994c556ae1)
(br 157
(k 8 5 14 0xe51228308f60a940e247ce5729d1da2a5aa5e9ac1c29d4782a5aac135a5aa12023b47aadc72872d9d6e54d04769ca394b72e6628d25a2bcb7a4b56462e460a0e1a2948d0daa908d2629176ae4548a912ca6122d50da215b28f41ade4af111a384869c25b5cb74508530dd21aa53890d56a0c14cde43491419ec948245db29709ad5e173152ab27106e51728d076ab4f6e14e9294443b6531515f0d1da8695e6b54b2452897c44f92e55a2e4a5808b7246aaca5017aa1a16ef116e1ed3a86c45ca6e82dd29918af10620d02234d69106b46c064af116992901918792dc52aa622e56a83a91ed50f62a427647456ac447acc45b646515eb29122275920b6831929d98c55c2b5)
(k 8 5 13 0xbd1c2a9064b86529104065343898feb509d2d5ea9986caf42fad6265b25a948a2abcf90f50c98a95eb570ca6866f08d6088d172714e8dd17f91b84325da8485accdc27d246385111c3235a870a759331568d911a3856ae51c29d1235a87cc65ba70ab51e0c1568ad5aa04468ad385f29d898e1232285ea07d4cbd5b2b72222154a22254df3192627cb853ab9091bd5424bd13468f98cb04364f55b8295cb1115af98c8234dd8cccc88861275ea8acc5c2b5418849c29d15a3b4ad6c90938552b715a2453abd2323c6623b4dd898274da1c51948b2506af0af464495bb137c83a8b69d106af366221bb451f33170ad4f62bcf1109468a0b96322a44251b25465e2c122a1aa912851a3e452b6632bd15a495f236425b0991a951a5485691f3170ad4d74b)))
(br 137
(br 141
(k 8 5 13 0x2b572d912273b041e46aa72648d54891dce504e7027a448f196eabc4646c8ed0ced548b75721da4b5c2ad64aa44655e1f2dd0f62b4cae525a2e50a11196d3d5ae14bad43b4d950846b94528295cb19234fa988a513a2762a9150b9d822429d21a3e5ba2beb776abc709ba39e1a22aa114b0db48e73b50d90922a9648f90ad324cb0d1f28d21aa921ad90a0b5552dd08d223196088d4c43ec455a4444454b2d6ab94a98e5a48649cb314a8d529aad25ac912d648fe9d3e84a67a0f7197296d42e15a97c2b5c236632354388715490d4e8afc9522ad73891122d52b5ba2b4a5242a90e51426d21a346c87391b2972c6582394a913b72b84728738e7465ca4346b04888e7465f2445521fe48b94f9468e7262dd2032d70ab4729471226ec8552485c2384dd52ca0872966520ad50ca68ee73fb556a77)
(br 157
(k 7 5 10 0x6a9c32921a235c2c91216ab742e452daab57081e4d2970d6869ed524b06a8d52a622e50e55ab865a0e12bcf6e508d1072176ab5922a44bab4d50af6a8971c2a156a0dbb4304b623015a992252b5152c9a58c92823fcd570ad47684bad48e2f9ed06b7)
(br 165
(k 8 5 13 0x6488d569f41428d6099c3857260a0c578d9548649cc389ce8156839472b8622b50b57091aad1923656ab73e82dab43b51ac1222b50ed648d95aade622f46cadc3653ac11da16ae12a5cb111ca1b31948c954239436b24374faaf0c9769b2b71ca396223d56e3951a09e9712eb72669890196c4459d2d37b55c2b5418468e58c952c11ca396222443eb043eb551a1aa9154ad4ee7b038a45720cb292e46caf4405c2384af1c2813dad6223246cc643746cc65732538417b29173396ca344b496a3476b7572a912546911223255c8739c2384af329ec234ef4394ad55a15b290e5948b992a343964ab52520b53d92546ca5cb19608af2842d9f25482455b6721dc2b51ba30472ad51a2d5532516a1cab5708b554cb5aa6b)
(k 7 5 12 0x5796a81152d50b539d022a4b56aab48c880a32b532652384b71c2ad968b716e70ad6f27d111af8b573c342b56a235ea2a4b570870ab4948e7a3b5522a1025ae15aab52e578b516ae740812956a5d1a7d868a92d4384af5a9bc2356ae76a9ac1f53a454d50e548c6582122e50c13e8e505927b55228d2a4968afccc80cb6221cb2d15b216ab856a77))))
(k 7 5 11 0xfe83142f51c2a90a57887d6caf439e3618c2ca350a375211ba85568d51e28d133a08e14bd5add15ae7548789416e90d24f2573c6d3ab90f5a590d8d87a9ec41c34295ca125404dea536c6de220b4b0e2e58c856c6c15b258da95cec1159709012b47d3d8229ceb923280901a08ad90b8437501379cea58d94b3d46a89d0ad93b9e36b90e78da94feb5)))))
(br 91
(br 119
(br 90
(k 8 5 13 0x1312f8989c32112d6ac455e830a2192852b6421a488ab41f642e16aa5c2065a23446a42911e298b260a10264c15ea1a4d50b147949179a4a7b1127b016ac8c25dab217096c4c5095792323f41708a6bd4534af9193b24620d5f4d11a7a96d030505ed048191b868a4552344c455062425f242284be5b91b85ab2b0be578af6a898a46af88890d052d23215e5b110ae354be14341254af41c8dc31b22a489e20434192c9193178a1dea1aa354da46cf144a0d5f0b)
(br 75
(br 141
(k 7 5 11 0xe50e6f50917aa0c5c9cb111435e9292772d07d41c8dea11f9693d8cab4a1a3e189f41d4ad2c4762b4b1419b4418993e91956a45cae1286419113e858c468a11196d0c889cb455c8a914220e86f10839dcb4a2cbc398a11f507237a850a0c21442a0c42d7e868fcb5c2d50e115e91afa26958992a5064ed310a11ca7d2825f070d4c6683368e5a291347c8fa63452561f5075548ca42bec298c8592ed)
(k 8 5 13 0x1f4515aa4a5220f56aa44fa07d64864a460b431dabc76c4c72894a5b5f7a8f5202e5708969cc07b569b65a6caf4589922b65a1f4ad246969b5c2e588929484728e148513949115ccb5da24650e42b91724850946bc415a46d0e422b48d92a444a55a2a6462a62355172888855883b2042bd5af13db24b387d59ce188b960a2842990620a1f572e52dc8c2165a1c4a12d8429f4db1111a38482ae470d355a234ad1a93950864a44fb216acec3a5ca11f9cca49fd15ea1cb292e494d545ccb5da2bc57a769290997ca421e7e9d91515a488ec90aa65eb982891a3f4510590891a7e5f8f90524282abcfab920a919394b48f9b4286464ee5b2154bd5ab2b))
(br 87
(k 7 5 11 0x56c1464c6d151537887d0913e95d92262f10fa2fb267651447daa91057122d50ad908d54897cf6c995c8c889c242dca46c244fa2450248e36f51624889140b9446c8891196cee0e1ec368913ed0646d564872d0c56b2490848cee0e0f68f91b55e206d58cc41622fd9d1e7b0f11ead5a3c2c8593b9283ca3d2528b156a921253150bdac68b4d14548490d86465162ad5a3cae0a83)
(k 8 5 13 0x1da8ac6c1f5c2569ec8d8e156919454f550850c5464bd48d94331c396c1925b3e8e1568e11ab4150c8c9d85697636264e110ec97aa0c7a8e58c9e239446932f53b522d9122788d50e1369b25f25915123050f66c887414a14890592a2af585864bb42f81b6aad57885f13194a4592f5036a632d64b86361eb0b06d7aa1c729aa2b906244e13dcee4611c89848d04bf1b0f6091afc6e263550e830f643c8cce25b1341c1eaa12f864bb46a992f5192e123c6c325ea445b220a8d1ca485aae11923651af595c8ce6a9))))
(br 137
(k 8 5 12 0x1151da12294ad62a1c2ad1aa286523856b153d97c76a720e3292525a9e34d568ad5388abb42a4bf3914e22a7d22b390fa71272988fb4d2fab636282ed0a6ca5da0b5a6db61b4b0eda58eda2945ac8d5434eda08ed3546ab045694eb5a6d9e56ff10d1f2869f56a49d3124e98ca55a21a2b5d26aca6563249687586ad4488c9768c92227528e326963e637291aa4ae1a9887c966374d5a9f478878d356a237113a81d37f086c96ff4da5d7c849d24adaa1225ad2e1b4794ab4f611c165aa5f0215f34d24aa3ca55a45480a4b4d253476acad06af)
(br 149
(br 71
(k 8 5 11 0xe50f956a14435caa91aa264369324f76b042c6ce7c8a69f2ad428e5608955a9f41ca50b06c620ad506d9886d82b96ce731ca7681ce0b315488d20a0eb618dbb582b924236921253153f894c849396c8d872a54daff5ab8442e2a608da4544297cc11b50622a3d983210a61d9b5aa4c5231823dccc1070d988e18a9fc14482b04766d7284c6663fb940cb31454fea921a82a464162a22a697ca1427829ae527944766d568449cb4d1d2524ead509897d130514d92921a2915436632920a4569af922a46d15a687590b856aaf)
(k 8 5 12 0x304394ed2cd8c42e1a4360a1325660a8520a591b2489525652942c34575ccfc2ba0a395053e44c899828414933186898aa4b25f5c9c27f0b6416c64a505132b3c35222b45915a2ca442d94d0ea6d56a15b24650d12176a0b6321ab1a5d522e4248bae51da7286d86a14829ca4849fc1482b94b36320a175ca2a486a0ab94290539465369f3673fbfc204be0bf0b3e848c3448c54a2915548e12530548d8420aff239314161a85568ff11c9792f1d9ff6324a03736c35ff6772890d9c216ce919b44708289574c869a91894ba62b4524291a2ae16aabc7288cb04e621443673312f8e5075262852d97e5e2d45496a5f7082d4d2751055c842bb58208d769052239498c150d5a97c2a4ea9e86d123254144c850a44db0d729cdfea7))
(k 7 5 9 0xff1b2989c31b0e504cd9dcb25608af20ac110da39d47fab6630b0e6708729cc72aa43e9523fab5fe1aaa910692841a4a6da6ab453485b964a80ad55e7b0b972870a16e50e172a3ce62a415a692464b1b1524890b1222461725729cc182992e5ca0e6e54796dfea7))))
(br 71
(k 8 5 12 0x10b12599a37371ca434e1415072b1ca891aa768ed8d92195c8c276361e305958a0bc43c60b2b3fbe42834307570a0b218db7420b47232e585894c1414f42c155b199588c9c48ca4a20e0aad0e585bb4923543abb48db76422363892b7ca148586ec6438c968615b0539656ff1bb091aa356961c5ba791ca24285829aa4c6360c7254ac76854a160b31147829ab0985a0cdac114a1baff8d859075989e44064a3ac24f62b5371d2415824b5f21d4a514d96be4ff2b938ad10992cdc94929568ff0b956cc4ea3042e60b3118309172e592d0c41582295d249c5cd3e4a4342e60aa6b045cb54938b9a7c94eb2b858e92168da021e42155b1b29cdc376034329a406460bf298a8a6a53151d63627a791159e9b5d21ec4b636f91f32756cadc2b5)
(br 83
(k 8 5 12 0xe1086b2552215c24844a505a1c658215a52c34192ad1727fb06ce37464ab4989777fb0687190ff14b438cb84d72b0369ae1a0db0d568f17286d0da8aa0aa51fee5608e544489bb48aba48886d56b2552374ad22274ad5c27b1ca325d214a831fee5608868855aa94768eda7b04d625aa510a2baad60ad45620ced20a414daad256e51113a81b9b66ec9079378e970ad4f70b10b359063750554905389251ba1ae0b2b1db13bd925414dd90882a2642c6a6b488c12424888554b7442cd620b19a2ab5722a498a8aad048c5552a2b7422b4538a95923fc31cdd6b1b)
(br 137
(k 8 5 14 0x12951c5adaca696a2d55a1aa7115b192a5931b024922c98c8c9549eca6a8e252c1252a93d83ed342a642dd15a0ca8576832c65bb450e26ea943a8969643ac3552d509d2b4c24889154c543b5f23e43a87542d05ba2b52eb922a2a5da0daa96a82a682d56eb06368306a9475a97e365ac355831b0d56e8e52665065aa5084afed5396523c488b965b4d282dd648949d44a5ca122756ad34a08e52b6532560d0ce228a57e831b15f2463656c54e51f27291b6eae47c94d948918a94d6e92972b06326b)
(k 8 5 11 0x6d1bc2b0911b662182ed356d232491b790c434ea709433a482cc5827b0a5868f94541bceb0d14a59c4e9662b19a28869d42b61b4d9889d7092508556cc40fb0542be57218c92da49122a085b898ddb3160c6c4e9193848a995ba1c242a7452c35d21f31b1528590e94c3425319a2c555a6a9050ea5160a415c2dd0f94be0a4bc70c6cd632446cbf3186ab44a4fa548e1919450e135c846364254c35bad55c8f13544554a6adc4465cb290f1a18f19885c890dfe1731036d1e372735c15832b))))))))))
(br 107
(br 95
(br 78
(br 138
(k 7 5 11 0x1b4639ac3a9fc4b4c9a19431c47e4943fa84ead513795b124acd62927598bf44c527af92bb19311172718e750e2bd064cc5aa12ac92e58f3bc284ed8e1d4ff3140c1c2d8773f84f8dabd0ff09bd98e27c5ece45884fc9d7b492ce27d1e58ca60e60827cf3497ebd42159250d624dd5e0af64c86520a18392527e865b1f84860e5b12b2da84eae9)
(br 106
(k 7 5 9 0x24e1e64b39052c967290bfc2d93b50892a654b2b1824b60e41e62305314242f9822654b3992a464c422e4e22d2214983a44d72d26a91ce652f50af1f93312b528b4bd9282b48c50be6522bcbd84852cf48394b5548e42e9)
(k 8 5 14 0xed4245797a6d1274e5daf924e2f6724e6464a5eaa504b662b1868a522dea29452af452cac958d93889bce485918a5ce496c706598a2dda9924a1d45e86558c949925624b55ac8b95ea161a0b938c9492a464648cd4c8d99a144ca1a4ac27e630d92c9c638b938845943419d8711f28ca957a4ac8b4ccb49a8bd57e4a1f50339768851433b2649493224a8513f276cac4a4840d84e21e53e26516bd7ac1c273257ab043a8366b2b13050a2649c94190a154a13383a631910d42838af54b3910a1c442d0d4b2176883af48395d98bb52320e0a51175399af673297a8235622fbb52330448be412c573f86d233332d93b2f438a1686a592ba42642665ab924a93aa617327a68854cc1c2145d3c972214ea06f93d349ba14a22e53331768428854cc1d921c499bd41c53e4587f0cc9c3a8e23a51661172851094a90992be57afd)))
(br 96
(k 6 5 10 0x9513b42891d04911b5ea4e423d43157ca94488446a64e5232706336c94f24260a18d4a3f493c443ece542d5)
(br 108
(k 8 5 15 0x24f0709182bf43f4c241d160c67524a319133ea640acca24e43282f91b51e955787ebfc3f51e17c49532f99b9fd42ed07b888a0c9e0a1fc1c4f231cfe18e7f25a61a4c1dea1b43ea6a0e993c1dea829fd1a4144151e0fa6308f969c449e0a6d83abc31d321ec54e4f077a86d2a707829fd2a24648c8ca467b8888cdd60e4446395150c7f9b927a0cc44f98e8ca82464db0718f2392bb44360e3fe461414dca691bb64af52462e42e683270ca24f5331ec6434875183c150ab105f0eab90bef9308f9082916b938c1d223fc7fc24aa8f691cd50a11e3ebe431929414e223ca3cacfb0721a2e64624b0d0cab910d414c63e9fe0e8558838896a54fa254929c49aa447b391721f52b4c9d210d4968ef947a0f27093cb5721c484871a9c44f6749855ebd)
(br 99
(br 66
(k 8 5 12 0x1924547a8958a9b46acb492a624b52525b31a188b11544ae656257151ee6efd70837a4a65059158ae7b0a0d0e625b537918a09be0e8aa55daaf11927711102526632576883c14444f6496624ae46ed90888bb4469b44685b889ee5a41c8c992612e4225db118aac47a8d648e0a466fe899055c844e730d22721193156a90d20f334ec76c841edc23b6772d13b839721fd359bc562212382c1c1b5c2385058c9728f1ae4aa5)
(k 8 5 12 0x3b4929eb07292285f2d50a6ca5077aa44494f24c52550bf47a865285aa20e19662ed4a896b543ebf4da07b9ea543f52a27a915089152962d51aa49432962d53c892b546aac4a536bb43852a41d4252bd47b3912a7a8a5909098890d4860e3842635d4a86d58c249e9db216a895285fa610951f5420b9768a17e9f42bcfa50b541dab18385b0ed3eabd1e950e251d1e3b4aeb84165c3233d83d8f976c449d8eda19314d697070839f5c2d53fa94c22948394341d42d548824b37389da951c2a107b4a8448899dcc494912e16aac4386ee4a5193b4aebe6862a33b0e21db672335d2dd0c386634b02dced4b3892e0e1437c98c1de864dcf93288f12c219de5ae16aa94db15))
(br 126
(k 8 5 11 0x256245f2b90a4b5435d4cdf070449e44c92a6da3a3c839ea1354499492bd57a4c4b906d7095376a3d2a2569912205f3d9943b65a6d4ccc41e51e265daf96ace42e52a1726a8a6a3d2ae1958d51ec64972245ab4345c5490921829da2266517d2b1c243622bd3d831a648f0f6478895cb8449cda4f4f6d59881d4e23b52b5343426a4b6926f93b5493ae60e2553d2e423c358be415aab970cac869aa5ca2e2a85)
(br 106
(k 8 5 11 0x2764ad4398a473314d48c7f12b3592b92b84f6911f20653e52a8f3684a57a7b45858848c8d7ae195c241b454d0537c1e4e0f64360e9120e2f6135d2aa3b592829b4c21db3107b76c8c384bd74d542469b0542c84384950e309368f52a6b114b2272736c8c1ad1649deb07092b8532f93c84a6967b1328b14b14a613db852241c4e5624ccc47b26241cfe48857e666391bd448e0a0c7237a8264db5107a7aac662e142cb44ee6e58e9e8393b0b9a18b13c83cac42951f3736905909070f64dd7b4d48b865610a7110ab91d24147d3da451715)
(k 8 5 13 0xf65c91eed1324abd424a8f24ae95e83dc35da1da8f0e152905839d26136c843683eac5ea1fc48c919e64a8f08b9bba57b092562f44357a2f50da9bd60e295d2910da1b67612a52cec929fc529db2124a424ed4a9254f54a6d4792117a2e60b0726e4f522e9958206865cb84e9088a057a7b45c54958ed1db157481eea67f88841c7f88bb48389191bd4a187f3dcdd0205ec66423b662e923290c1c4962a3a6424b52321325242e9bd9114e5151b452cce6e23298ba48ca4307057529aea66322a49e4a20ebd74cad1e1218392396891c862abd5c8a0cec8abd441cc64dc8b99a2a24a8f90bb4838a53fa2a909252430774af61a85)))))))
(br 99
(br 130
(k 8 5 13 0x7122a484fad50968de7183a946a8de4ac1b4dea7077b56567d398650da6f1927d42a648a89ec952f4c8996a8712152936442a660e25b251b26d1b29092396c1cf2950da394f24ec953950a52c2165b230da2550a999287d2624c4af919318689da2a853e9ec92895cb509919492763ecae2a2552f326626d6a8a8a566f12d3e8506436f959cc9181b65b497287148c52c95b34b25e0db499d84ecde714ac54a58765288d1da51a4a4a4b496a36463246f5fc909514852d3c921134df493e8f526430b648aa42c94aa160eb11ca0dea54281cc952165b2312d42a664a12a42c55fa2c4968524df6f959cc919250b6d265e716c9fa122244a72396d2c1d692a59499d8fd1bd1f1509dbf5c24348d3e56223c6f52a160eb9050c954a3947912f959ea11e7350a9daac1)
(br 100
(k 8 5 15 0x10a2a642224b998bb43b8b90f695ce489a153a11f1913b21672131a4a149596ac44aae421632a91494e85b4a8b1122a93884ed62712550a2ce57e76b115f9daa416d3a38ae6871576885039a96ed42c544790a4a41f653511d4e2af12f38838ca41de2b4937aa5eb0713d2bf432875d98a1a0a754ce45388d3dc244ed2f13747cf4af36c55eb1106d948794c87cbbd3a1b49906d1fa454e2467cce5091db213e83690b2d14b2114398c548adc4436723d65a296424dc2dd7c3f91eb48ef738acec3d5df29588968a5a9e1af51db2312925749379db072762233b0a89be57297aa9497c5552d506f4284b4c83aa266f549215c9f211310b2b709372933b7aaa40de9cabc8393b2142ae62afd)
(k 7 5 12 0x4794ab10589bc9f0a97792d70a3e4a2144a9b2b90a770aa622ed089039cb5df11222ed54b543e454c4423d6256553070a50deb12160f5f13a24b0758b85da72c647294a36488b951a3e443c55074e9322744ecdc479073f9073c93b2d6a81b66ef511a49467257159bbf443839886e18a92583857dc3159b83bce61d62ae19189dcdc70c8c76d554915234f9132273119bb5582a1)))
(br 87
(br 100
(br 126
(k 8 5 13 0x1ce43530f59ca1a292ad4e9aa0fa9d3550b2b0e247839a74388f59c92ca4c9cb99585f20aad4f8b92562e53f27c396c43521a984b55a9d292d593821643055c9bc2157254c7120a8593a0c54cd5a4a262b44d6268574be42055a08737428434dc8296e561730d0aea0cdd1615a9d0709ea259ba144e8b942a0a13a4eca4a7a2542dce6f2b1aa3d8f5354b942a2f0224454a3c9bb5429295cdd1e26f2b5ca14c715)
(br 106
(k 8 5 13 0x939d5ea2573186898d7c9ea532388894bd6a2a9048a640f69135ca5ea10a8f0da4ac7b48c345890b11988958c73b7c91110a9903ea45eb2991ce41d6623ec244ac86a454a3b53a4ec7f22255df2b915f999119da0a83428330e62487b37a9c8b20a50d0794d443189114e997abb41da9926691ca5ea09942c8e0a7c92918e22ef36cb44188b978731da82a14f6434418539ce5aed414da4ec50e7b5f08f4c64e20d5542ba54a2460e1d42b68ea1c143a92f2f836a9d133bd32ed91c843d891949160fc8b0a52461a23cdb37319712627506bab85b47cec31921524afa5f313aa2ddb15)
(k 8 5 13 0x3d52b10d1239cd4c31a3c37a65da2642f6521c61a0fa4996a4447aa5eb071214257a0db0d0bd91c25eb111ea5289aaf486a964220d0d272a54eba48687349e0a131a1c16121f3352472126a3ac353a1213ac8d0d54ab426ef988888c8dc220ee99a92d26635ce44cd5b2313509d41ccea70725a20d3717b239cbe44785e943a9ab6472176890c8d2f05cab643078282a7070daa0c45064ce468f22227b1191cddea8521a9592b478ae9b50d1721d5ea2e48ebd38895ae50a23d212f43f8daf58886d13e48bb41ee1a4283dca43dc3442a568f36a949087f4293747a75d21f27f097ae6ae8b09bcac44e1b219d86d2af1994ba55b15)))
(k 8 5 15 0x454e50e531a3c20ee570a14c11aa43447bf5256c83eb562a4ac3bd1f2511577b56461130d35448e568f838b13f4255fa21a8b48c76c1dca9914948c98bf430c55da04598643071071cc92fd70ab47e83e9631504b5174725a30a2b4390858cb496c56930772b543a9fa1da729fb53478a9c1d4b455aa830a49460e17b2b3bd1e242fd6a9e431845bf5124550722a1351583d24918feb11239691541cfe08b83ab6423e490c1c89263157eb84de286a9b853741a15721cc9394d958b98693d1730d9486d29b097ab54a59aa122bd6c9e45286945529212f527a90a53536aa0d8305))
(br 83
(k 7 5 12 0x6a8d58a917051158c836b543b41c321769ce463f62aad64aa423e2a14af914a3088f3389f398ff04798cda23cce39cddeabd0f6225392da46d55089793d949bc37c343689113d37da452e4b096abd60ac1)
(k 8 5 13 0x4343f90d2dc1c77a6af948c0b6599885a76c541fd352961a0a27f8aac4429da2962248c70c1d1556aa4394a53f8ed3651a6486f2829104b6af4ba4962d9828485cb057e872a2a4548aca64b190e13c89d9e5fac924a3f592730ed46aa51e246246ed6ca349192a8ab255ab905cce60e0a3cce72f541c84ba64608f3d8e14296c23e0e23c479ae2afd0fd7094ae96482466efd2470710a123078289d20ab91d2569ce468d6caf402b495399d613355e9ca0ad8abe43c87f8ff92bd4e6bd1ea8a87e9b27508a8b2733a9fc1fe2aa57c87f075849cc9ca6a3f9110b3391fae92a65766b0939bd57b375084ea530d22aa114af9092c251e1e542bd8c88f12212b09468939e5097aaf60ac1)))))
(br 95
(br 72
(br 106
(br 138
(br 63
(k 7 5 11 0x38486c9ca48e9868dd4a5931b2964c4e14589db1d93072369385cc143d85f83a66622851b41dc21bb0721b29648285c2ef9cd4c41925708832bc1663683a75d2275ba27498c15df631314e92150890a84f64853126a92d1e0e3c5315bc4c486262759215e997483c5320faaf82cc478c4dde275bb43)
(k 8 5 16 0x1c470ad47e8e15ea848690d74832b25530da851c636434713dabc1c55e9d2be374384dd9dc841de5eefe7b98d1c4ea634f1ba25a4b51b6e91e6353b492b1fb312a7431f4929fa425bab5a883eabc1a8fa5090c4eb744b4e1a18a12f6a654ec7070994947d579ecb7b088993b2d26a41882d4d2d3dabc3e62620a991633dbe5c216b470b6c91ec58e631b6ecee7a10653b84b18a50d6af709ecb72c69d90558dc3072c64ad21a1c969a3bc539de6b0c792a8493c34a99ba77cc4384779c55e385427b13b4c50d578713854e3bce150c1c1ed42b7b88f41a8e13589293fa1a7ae10eab72d9493a4749c23b292525f3130d64945ea63133d87b4d4709bcb60fb29384876350844d92a70ea41dc27fa858e1ac77b1c849f28b07d1cd8c4a4be74a853a5320a2129d29dbac1))
(br 120
(k 8 5 14 0x143292642842be0e7f94c14071c39f48397c7e12b3e9332f8fe5241d31295324d422c7ea11d3311b4a57aa745564e15f5510dea908b4a66f5267274866a4a436a767e49d097caf44a54a1063d66e0e30793845c1cfeaf3e81434ddeb2938ae251cf9164839f4feaf5e8529fc2fae23f14c3fa567c94a714ed344c845c4d4e41c94c4d42107939742945a828aabe57a1f2bda698424e9dd560e17b557c8f92f69b295784ccc4f90ba3fa9441c7e7ca853b2d050c6d3a13189a843f8fa44c69272174d2ef1fe62af3d85aa851249c7789d98c4df33d0f90fe624c54a3fd2d1f21d439b1cc63629642dd)
(br 156
(k 7 5 13 0x958496566b7083ebe5de7b04350b5312d7abbe621c27b1c277c6df37107b29441be6367f16996a624de9a9a935849131421f55eef7c89bbe4a1298651f270a9c27ae17ca86e23e4a10a170a94fec70ef7c9232943fba49494f77be6363e4a69d0989d5eac1)
(br 147
(k 6 5 9 0x182a113160896cc532828b586c6cb72520a7497c91b5285e9497ec1d5ee110d83a1220e534253a4ed2b11252c954914a2908b46a365b90729a9d6ae9)
(br 66
(k 7 5 11 0xfd2d8839ac8d9fe5b6e8dd608609ad8ea727a305ea1ba9986860a3612a510d10d8297cb921a4165a909860e262ef242e98d83f4be1d277cc4a5349831b182414be434c3073584cbd49092b9692d184b2e11fcf6af)
(br 165
(k 8 5 12 0x1327ca1ac109d7c8e11f26957cb44ebf47ea123f5097f87ea12a70e15ab74d21ea84b758323084a066a2865a4b486b9e631321a276623d4e921aafa88af276124c42ddd23e65b3b08996b842de76235c309aa8bd1679dba47ab041c2e95ad44384a75a8bd4ec26c72524a1ee6e46cb715e7b7a8b5868849ea6b2127aa37637090d74ca44c58258c3dcde124945ac4c6d8681a4ea17436d443f662751ca9c4ca944941fc256a9d6e83e67b2d1f22361325212295ea49492c26c729708f426294c3494841b764af911a07d74abdf21d33b4c42b27598c9473ca61b515a81f5167b0a69d848e1275fa1f270ced132127c9ce9d0f970abe5a61)
(k 7 5 10 0x43473c4c5ab1c484693d8e15aa944b5f2848dd1fa7cc6ee21316ebe4e9284a69d03daf45ec96a21354ddde386565b12b829f28b968ef20e7cd45090f6414f9778f970cb6e208f2526aef21a0ea0cd2af)))))))
(br 91
(k 7 5 11 0xa10b9828faf50ffa59eae91722e5fa11a711f5ea4350507d5cc248ca1aff10db88712dc9d7a4141ff413a87b1393d93c7f7a92782a35424144188993c82a14faf51e2414fabd4cb648692529d021e294c34ea3d450c94a78291b1125ebc5de29d0d1e25350d938a746ca4a594993be5d2b5)
(br 96
(k 7 5 9 0x1ac9f291d49ac6c09d5aa364e20c8a9d54a415b2f913a8488da65096e89d18e4ea9463a3627474a066a75117a696745e4a997a8dd102529ec4e8997a9356ec6e2a49c8c9345ca3693bd4639b44554edd14a2e51b93a360ae7)
(br 116
(k 7 5 10 0x3fc5636c93641c4fd0f63e9fd5ef507f6487e8758ab25429d006a4f29c9d1a2247b1fc8d738a5d3449c526374b7ebe4aa9fb070fe2be9a07b29cbb4d9487f26efd08324cf6371570ad41d48d5a89ea1470a7a4253b1516a42c36321e27121a4688d7094277c1c434e19e9173e49eb856a0b66f4ec6cfea5)
(br 126
(k 6 5 9 0xb53248a93e46dfe1a47d1fea74294306b3dbfc7a87ad4d15a1c6d5ee1041d0db89258490d7fa7c436263a8526aa7193abd7ad9)
(br 131
(k 8 5 12 0xf16e9c4829057888d932f144dbaa52761428286b28e5f20b5157cb5ea06ba5ced2114f150658aa75bac9129828854144a54b35788529292827d8abc6260af4cd3f94bc42d8fe2666a1d55e92ce41c6aa8d8b91ec87157a87f08189a15ba4149d24a82abc92c4c2161a4364a0e29f82c9db2bd0a19fa4a4164211946d4b4d132dd8a84dcc78a863c56a690a943d442c5502bd5785eabc92d2ca69254de3224abd08b59d3f7ad3653151552aa29ca7159492546c2f493158ca156ae1)
(k 8 5 12 0x469190ff170d72752c34193314686b0c935abceaf524e8ac1422f3d57a465ebbc3da46d91ea5e9055284fd0c9c9255256af520a96c669a54cff24a4b632b512da1abe2ae11c22433b648bd1fec78c8e753b747c8bd3862a3bca1b1c39de29d22b052f6321198aa4ea50bed98687b0fa5f3645e8e752a75ea09f1529ca193a13de2a56e91514cd913a454d95e87f9acc71fe24319709df1b528d91b2851c3156ed0c6e8c72731b52cc44e83fa949d738bd6cc364a99)))))))
(br 87
(br 100
(br 126
(k 7 5 11 0x14908510a45dfcfb1322a22b075e844ae496c143abd49b937a889bd443fae6da1feaa265eb152aa9383fd1ea61ad274c86f0d28f5cc1d0ae11219c82493a5f9392b2427ad4c46cbf27429f24dc4dcfef52762ae9)
(br 106
(k 8 5 15 0x4b47687d3f8a58efaea5a3d12189bb6622520e26330d7420cd21ace32d52bc44c9214b60e7c9e490a460f59cb1c08f52a0e639d890bbe0a690c64860e7f3e87b48ca50f6f505cc1c3fa96864d96898c8425b213d83dc86464b60e9976a141db317a9050c64cbd41daf54c9e65a41474a94869d27f0c61952d21a7d4c818e629991bb64218e126d1093e6561b446c4798e5af9b891112978c1c529f2e93f8479273ebe474c85da9d0e93693a2949d0c66d26e84a26c70a563bc47a4c44ebc445ba4fe31c9692d3fae418e6b226754e8639950a26458825d4c83995322c4826336cc5db15)
(k 8 5 13 0x10d0a53fbd44563222b195eb848a97a4dcef1eb310da86c54fe4c470c549d8ca644b48aaf5c27788ab1c3d870cb4b18a9fdea850f99689697af125a9da160a1f48d8bd3ebc40c27f52947184b942cb5ea0d647c541c4998abd40f28f155b88da4acfe71242858aaf5c20e14cd02bd0f5455720eac71fa3c23296cd53a49de20f21bcda630da4ed3ac78aa64938ef1199cd4e66296a99c3190f54c6971563a15db0701fd329d8683f87b849f5ea4d4849fc4c612f57781fc893d9153c9190ff1542af5c3111e21fe4e1fd4a0fef12749d84c98c654653a24e7f78a961a4d44e6622764285768214bd0e242a94fef17a890bb423c32ac447c64daa50fe0da7f4786d10a7f2934790a762ae9)))
(br 58
(br 149
(k 8 5 13 0x1b30507b73c342e56a49c36c860a49cbd3e5b22d4529195a9b442af5c28f08abc41fc7b86b657a2d482c5410a47d562abd70c1c11f1524e536630573b04139918b53dbfc5256a455494ab1c3f92a8f70bf45a8aec841f6631582836a3c7b24e4545cad66305738ae847a5643051433c90793895090a634782a46992793142bf450c7b157084e8c11a67b591823058ea8a0a2d493c1e423e4993062a7d1295743bea29914d1ee2641ddeb53e8954ecc5e2d5)
(br 156
(br 126
(k 6 5 8 0x13a23d32264d64113a48d33311378a95d54e4654e4f0724612332a664a5eb643ca0e23c7688f9bda5414c9411aa479e52ae1)
(br 134
(k 7 5 11 0x1151e20d715368bd1326d42c1c9b9155ca3c52a2a0f3718392524a63c1d0a4791c4c83ec54858391747863a9436933313d9fc2953218e6b23217cfe998d87f1ea3fa64f618c52a0c4e94b252e51ee706d2e49ba4a99768b95eb641e4fe5c88522a7c9e43cae5dad5)
(k 8 5 15 0x2324651e2328f30b8424ac70d64c9430afd0cd6c760c6c0fe9aa958e7b07f1b4c61154e982712e58e8f738556a73d70bd4465de4544e9e2f5a18d91c21fdeaefaa8f51b2653c4f61218ab850a2044662e7922a8524ad947af4aa8a52db1522a539124549d328359b44286b29cdb2318e8ba43151f863a943cc562299053c94b63c4fec1a18654541728bb989d3c4d7310797aa3254c9ac662b4317229d15a994324a6b63b042f6862a69d24ac735a160e31c18e889654a1946b1218aa3227d0d32e11fcf606d172c17398c09970c968635b1c18e8cd8e4b1747bb43291b1ede231d1e1eaed17244492bb4f278b04909c22427977c568611176c8cf9aa8b927470973151da651724ed544f6366387b90bc662d5)))
(k 8 5 15 0x18c7085cc55db171170fe8573c6c6c8b52144798ea6215df1108f7687f70c1c0da6111b7c8f911e6998bc52a3c53a3c43691b7cbbd6ad508f22a9d7687941c9570bf478a0e455110f69a87b0da8f11eb992b657a14aa5c94a5c44173254c58e072b9279ac41863bd6871b08b4c8c1132c7529132267f5a9edce0d6b509531e2a9924a8f0f29083f8db1502ca946d8cad51f3d083c841fd731542883c843f9258cc551ebd7081f4f6494348da3dcc60a4c61a11f253bdf2b52628287d88b04828990f7318692313136c15de4f483af5c3210f21fd054c943132c741dc21727f2427d0b95a8b982cc5df1524e49e2a11713455079083bd3b4d2b27ccf662f16a89509ebfc35b1e86456361fc95478950f23fa65ea1163562a4b83b85fb47)))
(br 65
(br 106
(br 149
(k 7 5 10 0x369726322b052724848acc60aef131216aa20eaaad4124c68534ba45c8fd5a9091fb152c8b10e9aead47e8969ec848f56b15b88810e95ad74748635a8fd5ca14d2139424da1b4f97ea3d2ae1135388d220a9e9f52a42440a553a27a4149a95908c10fb0720e371023ec144798d6af1)
(k 8 5 12 0x748951f895828e4748fd47b844867a48dfa2965a3a62a0e1429e33103b42a2ab91e2f982d4c3f8e1528999b47e10c121709d35d30cce0e414a53dbbc4a4951c8851e4957089d8e930c1d7b3187c9e4b51f24e896b856a20a70df642612423f47ec1dc205f31c85d28527682895274839fc9dad65220b3190bc6a64b5212425ad448d8f65f09d7487cad494a74b238488c1cf93c87d242950fab52522fa74c35d16a27511968e938642850fe8da42f177d544dd821ecc12547f052cb6a274b842c62a4798ea607f3e83d9f4db15222748e9aaa1436a2a3e9e42c6361f2f13ea540725f0f24cee23f8da75df39))
(br 118
(k 7 5 11 0x41c7797c7e8f1529ec708a51fea63185cc544ee2ae922afd8ba3c3da2a1ee0e0fe36c55d25c9ea0fe5f031c8cca3d4da8f4e84ec638ad4c5864b174a83189d2ca3c78831a3cdac1528ef3f48394f263438b9de7f1d21f86d8aa46478fd2a7338398d0b39)
(br 112
(k 8 5 12 0x8dcb43f91596ae48d9151fc494f221269829b51e95242455d21f3191651e3d4e920b270fe20b2736d34a38634651f2d42a941be5654e2246ca887b18cd64a48dc54b246cdb4d2525ca372d4287f20e58d1792c642784552d8cd0d07959b51e4548d91f2511592cac2c88f22a4acf65d3cd340e51e13447974f652cf5d2b50c63d8ff0c68f9385f04f35a243fc557222a7b0b98a9113da156a46c1a4da41d1504b95c8e4a1e49ca2a6d7ca3d2afd)
(k 8 5 12 0x9d1ec425ea36899bd53a3d49d3ea143d4fa3f48287d88ad4f629688ad48692ba6927828790ca95b8c1c5a92a0feb5256a6f947b64454a201462a8398cfe857a88f1178c9ec13cf64651f2b2247e8fe31a156a1c54308f5a9278b9fc86a2b194eba474a2a3c82e60ac11153fac50a0f182a363eb043069a4960a8f4a9710b9c951f154eb9c7a92b9290d2864c51ec1112436731b8b8a9c9c4f53142c94a988f95b060a41d1b1094650a9d0f6f97788d9fc4798c92a2e0928523649687173fbd4609393c62e3c5273f8b123c9c9f30731c349288d9fe2e2144291e630da514656211eb511f277cc55d2a5))))
(k 8 5 12 0x26b071194c5d273c5413b218c8c76088c93b60ba61aa5086b656225337708e76087c94a6308f4654a1fd6227a8ca3dc3150e13f90aef74ad44ede224ef916b0d6c85ad55c21fca52328494b3574af4428bd9b85ca6abd6c83cc5423c9bc54feb51155e87122b37a98a74de4e41c8393491c55728570bf49ca5a21241dfb552aa536c21ee632d709ce4c494a6284ad5e22d4839378ab842d662264e18ab9c4e96a84bc44ee0e7c84e97d021b48397d0a42470a7a8525ab12d4f627b886d4f41f48f36c9c5c8fd27693c867a850fa9e92d242854cbc4d21318a89398c93cee7a22a7da6bc582d5))))
(br 82
(br 96
(br 149
(k 7 5 12 0x4d553049e9a998a878921a6cc41d52536c9e0ae724e1279d965fe5349dbe62a4e52739c468eaff92ba41fd4207f945d249e4b413c47fa4e2e53931d969a49d154c49ca62f18b9272848996f24ea7b29391fe6b929b46387f41cdc1b4fe454eaf19d9312428f1219db1c4ee420ff6d127a6b9e62992e60aed)
(k 8 5 13 0x4c48cc5446c144f4ea2423188a964b67522a714e91511b1724a90bfd0ae912541e4618f3d3a50aed04f4c87121442d7c17d0b051e208f3fc662a46ebe09e7f4c92111e7f11e789b60a831133f88993cda494d6222f527b055c853663058c9d5ce24e8324a7524b211fe49642851f24dcff26e92bd4ea6d1171fe45d3d495ea753690c23e9a4edf21ec2d676f93a9fdd347054e375f282446be4fd727507f4c67e991e2d51fe89a4211e833fc55ce54d4d26a750ff152a64853eff13b3fbe5d24848d22a7f2421e2993fcfca7a0e4848a9fea6631253a51e1649998c5c91a4ea6892cc62e9f24641c78a146d359172e4f1989d5db39))
(br 78
(br 63
(k 8 5 11 0x10d45476a368f06f4291b3b4e2e907d6a937748d52160e2c66ed1d1e1da8f5c98c4250d4288bb9ced479441f4c69f8dd0e2d525876a3c3c476cc686e91f3079584364ae70de4788522a4950b319bbb672990414189898d1e17c2396c8c83b4795523c478ee0ef13881b60eed20e739079596d32484f120e41cb617af5789c5d2751d239c9da2ae93751e1d46abbc98ba423e2a425ba51428dd09646d11778485e30d143949299bc55d33b08dc35ce2430d0631b6bb1574c9c369de22e9ec55d26ecc532c9)
(k 8 5 12 0x3bc6e8c931ddf1b1434ccc777c1c3260e4962a958dd9d8c94ac3e6562147d64c1cc6d50d53758e374b69922aa1837627071ba37662375ff1b428ff455251fe7545c3fd298d83098f4792b751e1ff0d23663bbc4cde2dd4c899083928166429935bfc58c2450c8da87257f838907258496dd3190e2464162e9b4c54f1478c711f2514150e42e90c7838ff0b7271e23a62f3147d553e4b5210ea91a3c4b4f11e28f4cb54788f14c93163c1c16d6190ba656264428993682ca0daa5b172242e94f899a149913e5b418ac1618bc96c61d298c964222e8d1dc9da9f61998d51d2830c69f2d845e4b630eb3b63a3c869254eec227d3763c1e72ed))
(br 90
(br 149
(k 7 5 10 0x3e4175628325a0527536c6493b9c5ea6e7c89d985ba1bb292e50a1ecd238447ae447be45c8b147a0cff0710920f370c242b76767387893d2e50b632aa215ba5b4182ca14d2d50ba1747b3688326f0d10691c950a23d4d10d42af63219449d1ea112758a0cfee9)
(k 8 5 12 0x7f44493907709437c90749483b84888da1b49eff8ca3c838614791b35ab23fe32850ff78869279190d2434289b9b47b1e2429a4fee90e93791e50c96c649e1ec7fc646a8de1538cb85fe434286a8d2e91d25c8e934a143a9628f3f87b41c222b970925445ff1922e46dde1645ca2a96c65c2431aa4b6321d4866d0f6849ea4951141dc215cd2286ff24a96b86325b075478d58d83688f354bae90ca354ba395886aa14d27faaa0c3a91e1d47aa871b07fc64eae13d8454f9839118cb844951a8f30883965090630c6ff4187498cfa6917a384f1898e917b352231b7fc650a9f))
(k 8 5 11 0x3544788f41dea20e7d3b6768990d64c549c8389f5920e23ecedaaf113b265da276ed25b096a870ce48f113739da2851ba38a1166569911576bc4ea1294152d78c1c52d6354652455134c8949139687f0ff438abc676d5649b48a896cedda09ecee5a996a913236ff076cf6420b9709e33b83cac708e13f9251e2496c33b3fddb393a9331c31b1c33b0f6232e18dbfc3860f134f9053749cbd44b66e4b4b90f53e9fdc241d1b1ec829adde485bb3b1156a83ebbc78a2b3183c4d9285))))
(br 92
(br 96
(k 7 5 11 0x7f0f527a743f9411eb114e9d42229d738a0bd5da29daa04ec45cef51ead5092b1d4e4545858e8bc953aed3ace4768756e88ca1a20d0da8a2a2325b99b750a1ceb5053e0a0d282cc642dd5ba154e1fedd093a8675929493c49ca933748e2aed4ecac39d021059eb9cc20f573c4493941af92b8b87f9276c971c6c95153abb4f21d4dd0eaf53e446915494e224e2366211a4f358712dc95153abb53a9f)
(br 90
(k 6 5 9 0x348354c60f2b39c6e87516c496126eb9c4543fe2b193c92d1638ac1c1f4514abf4c2e14fa3c10a7fd2dba4542d842d4496a93772792737c1e56d5)
(br 78
(k 8 5 13 0x1393d46c876cc4a65f1daf906cbd6467c9411ea3d4fe3d4b1aaa0c42b25bb1b07f7684cbb4d917e464adf21d4a0d2c99132484ea856ec9410ac93fa266c8856e8d90c93fbc49905f5ea161a13b9c84c4eb4d939193c4a2957687903fa3e1abd07918562dd10d9c89ccc646ed928f124a3765a5ed1c9488b10d93cdddb397ac1c10b4d838852f8aaa1492a7d7a139288517ca543e4d641d234787c9aca1a3d3f2576925192991ea649848488bcaeaa856ebf447a363fa4248492d5483a7e821d49da141fcea1fd0b1b292fd64858c4c5ea145e8ea997793b1439592baa92535bf4524ea7e8fd26277c1e561fc8b1fa5f2c34326f079ca642892ba692b6382ccc4fe0591d6627fb186489f29c1c27e4add093b24a6512da3ddb15)
(k 7 5 10 0xdd3b420a7d4fbc446844d3f153ebf4991fa3f5927f08d7a892a3441e4aed375fa41c70c9476a0efd0f570cec7aac51e7920a1fedd7e8dd3a90539d628508b8284151a4ac1c32b7449e0a2fa15061ea7107d5e9fe374829f482a34769ba235eaff5ba2d3ed9))))
(br 112
(br 90
(br 79
(k 8 5 12 0x49c93bf446893c6c7fa4e25c95faf9021ca48dd1c8b3ec540b6dd4088da4b630d7190ca953c8dd1119db1cff0fd898de44c6f45888cec1ea047ebfc9f4b1fa13cc726984d231c7e9ff2b236232ff27a0c9587ebfc9f130fd6e8fd89a2cfa7b08c9851a19420927454ca791f21e5fa614a84322a7fc6488a0e8c9153f5f2951113087fc54dd8c9e4fa8f0c7af88321927839ba1ba63458248593a4a68d9947fa26aaa32613d8899f4a4bf4969fb3f222848899f6934d2221f5fe4443ebfe9a2b11bae91982883468c7237277ec1c0b707a9b74d285)
(k 8 5 12 0x445fa369a47f827985aa1dc3560e7f3485249e7d3a48aa323ca3c963745b10a690f6253153e9d21ed1511ae97f87f08d929fa950ca791f2839f51e1fb0718c2c9e4849f5aab1aaa0c7f91508392bfdd2212812c4509f413cddae8a7429a5aa2c4a69ce7d2ba4250a69050d24ea418a13e8b125bf412c6f41942e93d81bdaa50d743f8592268d53a14908eb2711522a7b22a13daa83589f427827b568e3554e4b8387f9193da0c839494192d1f2b))
(k 6 5 8 0xfd254254c2264f2262fd07b2ca650a691fa1f41f62a6d1e5aa1faf51ea792543b5123d5073f4d2854fac4849312624c5ff4b7e8fd354faa1))
(br 62
(br 90
(k 8 5 14 0xf110c131a6be5aa9d0d51aadd4ebfc9d8ef899fe3f8ffaa9174147e84651f15749aa255277a9fe4f1f27485bc5cd58986ac14967f1de0fe1a5025d13afd6e91116eef849ff5558a0c0deb16a9fa1fcfd09ed55b9293f49aa4ef929294a9a5ebc60e4a423cc6354fd22ee958a0e12364dd1bac11316eb543e5ab4d1e2ae91941ba4fd7fcac376567ea221e27b08f2756315748fd3a49d2dc3756e370ef12a779460e22c4ab64f62528b08594c1dbb3b12a106e922e0f277a85b8f6950f62ddead90f9a381d49e7b41ba48a90a13327a2c85a69fadd7f88898c535167b1ba11540b74ff45ade269f)
(k 8 5 12 0xa10b17a894942f57fa7c1d5ea09e6ebd441474bd50665588b7509fc869fe2aa41cc6f524e8f5884a5237fac48da12bd4fa14648c96a89db544edaaff226365fa3d4f24ec7ebfd1342a7c429fa356123f486a76d589b2562c71021bb2b868428ed9acadfe16193a1a3762a7f0d9a0ce5ea3546abd542c11da3e5fa25a76c1c6ebf66a2761fa9f45c1e2a3f47ecac1bb3b41c55aa4d49db547c8dd454fd1faf927a0c8a9ba376529f7f823c9f4669ae929a27d0a74bf474b56121b33b1fa4b27617d3b259fc42831a143650b29be91b0ef3f8856cc1cd59dd548890a214e96c9fa1b3076386ca14e922a3650b2945a7dea11576b0477895ba4b6d507ec1c7e8b65f6ab25429d))
(br 52
(k 8 5 13 0x1fa8504cbf47ea7c265fb2342ac44286d265aa0f6d51aaa13a9111baa6bf53ec71320c74ca9d0a4946ebf4242ed428769e25b98a9c1e25b768e97ea846ad1cea0d68d086a36524947118dda854fb0416d4e2c427b54f649c9390a515b8b7042b74f12d91c078b54f747278b72da84ea3e495b543bac506284918ba1dc8346ba45ba620ea7916e8d16ed97c8a1365830d0757ca9afd10942929465092524189e4a61367a690992842ca5827eb753eb50f12344a8fd42ac47ea85923c46e8953d9e43f562854f88b0e93fa0c49c7117c839fc3190786d550a1fe20cb73d8ed3fe461025f09f2783a153eb16c88d9e2752841ba3b682b742a7d82105378dd3f8749ec40b76aab10851821950b433191a41c4a8727b0ff418c6855887b3744a8951950a5112758c5c6e8dd7889691627c1e4f295ba7d6af5)
(k 7 5 9 0x8d90d9c8754c88342adc328a0a1a27f0d32d550a1237fa1a854fac40fef13a8d550898cfc74a9c36a867226286b653ec10d66c8fe39c7e91b2d91b3fb56723a50720e869d27f0ba3f83fc6cb75541876c1c49db2850658da2a25253918fd83ba441cb23f52374af53e9d))))))))
(br 99
(br 137
(br 106
(br 100
(k 5 5 8 0x2642627ccf5e250d3926646152f1152f513b54a965aef0f1948fd3586b3483f50d0d4dd4eaf)
(br 114
(k 7 5 10 0x48e86ff5884a6ae4757b9c4a54e41c41d4a53d0c2d92941cd67d57bc43e9213b9ce27f2307f86cb6ba06d3c8a544c449fd2453ca69629429d5f2978ad44ecd24454b3c54a4454924ae18387eb848aa1c5262a839a486a956229d3f1fd82a1)
(k 8 5 11 0x3ea62f116f231521f56a5315e4c5de6b087368ef1fc34b8542262e72973f48d527703f9ddce29c35a95e21f23d254265fec10d68706b60a954212aef08abbe46a115e21ceee71fe5b89e94ec157bc4eb390a91ceb710778abcd6285073fc1cca59f9fef153923246b50b73eb749c8a96ebd437857c1e6221cb5508750459a5593aad4faf177cac4b49ec554224af924b4922b075a88aa843396a6f14214315143397cc8dde2bc7f8ff549ddce4a42bea6448b79ccb452898bfcda2a47fa9d1b4d0ee2bdf2252a944cf4949299e835be4a6c1d5e7d788a687d4edde358e10ce3fd8ceeb50d6298379ad424c53511aa1297251321b4a7473baa5ba91)))
(br 91
(k 6 5 7 0x4fb74578ff27cd9a59392ce9f0473aabdce6b122968969429dc1dea4454d1154c92545656264a964b7646ef)
(br 96
(k 5 5 5 0x252f129cf91ea5354a455674f95155cab91d5ee7)
(br 126
(k 7 5 11 0x2e410e675081a5432d16d132ff3bc8dcab11623fd523fd4e12a6912a5d23472a64a9a5648e8e35aa5420d69f0d61ad3ea96e92b0ee83cc4870919366222c814a9310df2b53891b94ee690a79589fa4898cfc164d212c951f27d29a7e0e855ab8414f2da58a587d216762bd332d83877918b9090c1cd66922a1c52183a7dc20d69f06b50aa5bac9)
(k 8 5 13 0x2d412ae557b9c708e557b245a857b9472cb592ef0b5709caa70a5729e215ee514a579522345289f5895f3b72cb5920e678a9422cfa9f1ea27e2aa96e84fb747289d1221bcd6a96e87d1eaa71ea3ea44506a21be524de2b2b5ab847288aa7d6ab10fa4ec9d2bcb59689cca457cb5ea4b4296a26ea24b28709a6a27d1d87aac4a91222a5c23ea7ca63bc6f2a4a597137abcd6c942c1c73864b860e39d3a0fea5868912562951564c1c494eea96e87d0a564ae4b11922856253096b260e0e66d1157fb9d62771e220eaf64a9dca99)))))
(br 119
(br 100
(br 87
(k 7 5 10 0x1111119d91170a145a81ad0ab53e93b96c148388ca744e92396c45c2e50a1a672d83a2216b2d26e7f8dbd49b87d1213ebc49bc454a26f1b7c87d12936cb44b47f94a95ea12da3cdc1ec40cb49a4b4829a4daa7272237373f84f642f1414d27d98b54214afcde624ddf24cd3726e2163657c859ccc63257e4223c6d0565c9cc6ad0c4c60a8db8646ed)
(k 8 5 13 0xed3749ea94769ba46c6ac454b531bb09054c6ebe3753915d2967aa4cbd2bb9bd46e8dd3c60a57d11529118487921442ad472c6d117083686d9e9d41235f98c6deb6316e10a2153754cc4ae95d848aeaa6371106b8396e4e42147137aa63691109589f5ea08523deb1b097112224450742ad5c21da7a8e53d513393c48289d968e53d512415f21f29d6ea15721cb1124272b541be221f28898daab516af10f141c3dc466e25b1b13d7ac44dea912d378dd2386f3583486918c9e4720e3e5218d9bcfa09f370b12884716251979bd1e8520e1c495aaaf12165e41c61216be9b92d4b3b076a64ea26485242dd3d47a93b728f54ed0b2d52a220959dc144860ae126e0e2950de7f9dbd49c91b112229d8949bdead554872b74ed1bb0925254bd56e73))
(br 114
(k 7 5 11 0x1071076abc478a0e6eae4bb8b5214f19788dcb53d14e2d4f13bd0c2d65a4845a9db2da18d59e91ebe20ab137a949496a21c88dcd4258bd495a7e9d89dac4f22c5aa4151a4fd2b232a523288c8c41e3224b2b9192d27896c45ab5d5a852a46d520a43ac542e1)
(br 72
(k 7 5 11 0x1bb3b11aed1525ab844b60a4945ad56761cca9152a0892aa676dd1724ec6b54c15da0d646844a153b6eaa41bdba3ead5c30713113195bb60a286e122ab96ea64829da285ea25f057c8b591adc9b87d4ddf210af93c478cac51df278cdd4a112f10a3cde7643ad43e846df27d5aabe6224ab50855a8aac846b25aa154c143e835cb542152876e9252bedb15708f12dc6e91a508a129c3b8d68737aa5ead5)
(br 58
(k 7 5 12 0x13b5ac945ac44528b5578a94c82862b2388b845cadc4550e50923263054555203dc164aa97a84abc4454feb51ad5ed50a55a9211bb154c8a915210a549be4305131828736ec560e0996ec544ee0aa97687ac1c3d4996e90920f738296d235b86d4541ac96a9050cdd52f5242485155a8b516a8f07d4c9ede2af6acac0e6a9355c22dd422840fa9957b55e339)
(k 8 5 13 0xa8a2af51eaed11a5a837ad4ed52b84282b57a93b8281bce6a92762a60aa522a22b0547ae5da11aa10855ca2a1bd3b54c148a8a74ec9da1552dd0de1725742ad5c3070a9172dd768a92841bd52dd70a641ba2a65b055c82354305848b52141ce5a891622d46d5096deab70ed9890724731578b527a4f53196a42a91526e96a0e75350c55c21532d4e4266a978ca5ead50a5478e1919370dd234de28435a349b88f37bb64ae108f37b5484adce6050aa4a491936ad51e1b458a63156ab840dab5a69492862a14214cdea96a96ef5070ad62a5bc250e0b7508b743bd43b5523b4e6354355528750b867267)))))
(br 131
(br 112
(br 87
(k 6 5 8 0x9127c359bc1ec6f2c859395fa1bc37bf4953581d57249632e547ad4919432d5fa3d48aa7491bf48c91991bb44e8da27632768fd1e2247ea9c7e9c4d6c9)
(k 8 5 14 0xe523d19023e46fd39a841653f3788a8215fa8f309bd3e0a4a36436322b3b72c1432482b953f9d83a9f4fe4ed1914d3e0fa1bc7f64b947e83b9962a455ba9d4c86e92c4c4dea74284fc8a9153a9be0b2b10a12d3a105b19be7ec91da234957e93b4e86e9ea9d272fd3ca7c958fd90a464fc1ccdf2b82b951eb90f548c2ccfc4a9ba1da95414dd9f9acde2565906937b251e17288942989054c67e6f0ea0b30542a7c4dcfe7720a23446ce4ce234dd246ed25498b02a5cfd922148d3b53e8f1ace627c8891a769fa1327729c3ba562ac91314ae2a11a9f92c14949254888aca67e23c3d90a6f4fb7676a91432867b1223dcfc98891a18399f9acde464649ca9289fb96326f4784c414ceb3faf9fc42a7c8f2591b1ac6492548d8c1f522851227f0d6252f942a7c27e2a2151594cfc4a4c28a94b9fa3e76b5))
(br 122
(k 8 5 12 0x4ace6b112a47a765bb9412588869a4d2d62b50a1949734cc37d8c1cd1a57cadaaf114252e6a454a925e8aa7e5209f3587347c949d89dcae931576827e6f54ca492a45aadd24a4bc2148d6cd8c8dbb4b62bc968a9214536cac4de0a178b544eece214a98dbb5222bc9bcfc5266e9d9495793f2be672d95c1488a0a0dd94cfd1b3792946d1e19c6b1623f1fc5892f5ca528f2721d6224c429ddb398d8dd94d8c961e3054444f8a93a83f943434c6bf1515210b1506fb1aa5bb293989baa44f9495a8b1081589c4ee1cc2e4915c61a7153b9425a858a8792454e2be7352552ed0794790a21439a856e1db150953892d52ca552dd9d92d11197b9426e759c95311e858abb55ec9)
(br 152
(k 7 5 10 0x4b453a4494a6e5ab244ac9a918913eabc2e5622e5fad9082cad1a4ac53bc447a0a8d60853a44539aa2445394db2ce646f113747809b1536a642c4da1b522d553b255e12a8f13efd246c118211efdb187f959bc6081d6473947a34919054892325b659c8531828d95bc4789159c8f120b2d4556e23d2b12a3a9fc298af9196c9122a9d4cb2572ed)
(k 8 5 13 0x3b429dda2c5ca6f14ba4ad45385489948a9d498a88aa5f4911548a9dcac91aaa48ed1da511aa7d4a8992547687d5a87d4a9851ef126e12f3bd744a9ac9487796c55923042451aa926e4ae2af17684a89f9bc2a52546cde9f47c15b212f64abc379dc6a982324ee950772788888996cbcb506b20a759793c9f2d8b50af38932c9414dea77292924a4beaaf90de25e82b251e1bc968995460ac93baa5baa522a12d2662ac972929193156e89f32464a0aed0ea182391c682e5868c9192dd1438689d294fe2751b21b0537b94788e56e886cbca8a238b64a64ee15782cac9ca3655c952ae9d8ab244b49f9be5678b6416af9b88fd0a542cb51564b751eb9))))
(br 83
(br 149
(k 8 5 12 0x2d53f06f82cbc869fac9117969fa64bd4265e2ff02e65e9964b74608dd4fe76545394553f11b315c84c5bac17a8436a20e62650d54d4582dd3c5feed0919be7e06d78ca4b1939608dd84a4423c9626e6d9d932a597882cbc0b67a9d662264a596bc55e1322144c5093a9ccb5ae899109a4c8d52dd0a590bc5fed529222eb5578a12bc6ebfd3207b0853d9bd6aaf03d37cfc153096ebfdaa3fd37099969ff230735088d64a249b8a19be7e5253f7fb75fae1)
(k 8 5 12 0x1724e5197f8d53fc6aa45e2132750990dad598abd92ed1720c9bbcbc5a8b55c92d1831b52d7e1a4a5257fb9423ca513f3b1397fc8d424552d39452a456a1ccaf2643247f992a55a857a95cb118cb8427c60c65224946aa96124fdc23544785b4fae490a320b69f92b86920a53053e64ae4325256a8c13567f0909f7e8fd13f2554b84e6264c13842a4fd4cb24608e13da7c3b4c95c9211ab5d52cbe762e492d243ab047688d9bc8b236a96a83a98cd56093291395fedd1e227c444ea8f5c8c97a8262f5609f29f212c96e83b53e8f193112721d592fd7092f1fa0dd7ed7c236237170a7c355ea445c23f49913e97aa5bac99d90d0b53c5aa35672910fd7084ee2b43091989ead576b255f37))
(br 71
(br 149
(br 112
(k 7 5 10 0xce595399bc5433c8c9b92a5256a225733f1129b86d15f234ad044e84cc156210ac9579c44a9093954a0793dc1473abce2d5112394da4dc89bf92d26446ae4ab90576aa436ad43aa32af918950991842c9b55e718a915172851b45c95e235524646736cb45788d2bc578ce6d8cad54b25)
(k 8 5 13 0x264fb150f2c11e2d91ce3c46ab9d2b311b24dc75234f1769153b44558213294bc5aa6798a944694a12a61578b118252c15b3090c95796215ec9bb85296b2d4164a324ae95ea51aac119276c552a4550515ef1388394e6b125eaf1db151e23b60ac10c14a876c164aa5238b136454915152a54a9945892a4b64b9b3794d2bc50b6460992ed9b85b51c4a69a609296a842ad4429dac19288754e5a253258aa737f73bd44e65e324de414b16c860c150d12d9293952982f5738c14544144ca931560bc4254a4a762ac91826488173bd4438b74c8a52ab15978de1fa8d918c173cc5dab9))
(br 155
(k 8 5 12 0x92b9c4393b5287f70ad44e8e15a8e1a085ab862a29ae4929518a8f9988e71cf158690d2ba8dbd4279e2d516ae1a1abc768ed708e1588509c2991eaf11da265c38b52871212424e225542a9142b1438ed3d4289e250a1c10b0d7393ab91ea76a1a0f6f543686435e2af3ace47888ace46ed0d723c476ce450d0dea1db391bb43708929251fae43e5bb0924af50739bb255c9d48c9fa2a499ae42a662f515799c264b05119888dd1f24192b871628452be4529255cb748aae26e8fd9291b1ecdd34b86769f21a4a5ea11af5709092e4ed1236e972e17e91b12f3dcc47e9db150a922ab976c34978f53862a8d8fd46d72dd9d8e11514bca9ce662ed115768456869cbb43a9dad598c348d8166a26d506621947ed443b572758abd55ec9)
(br 110
(k 7 5 13 0x1aa8716a3e4e69f14213bbadbd52c9092b94e6395e21cce74f8875a846bb4739a49d898c5c739c4e6c954bd42553e149379a52511b34b2552e11c24c870d2c8acec14541a48e1bf8fd7a8fa26292b64c13a9cd3e2ddca08d399e43f69221442c56769d1154ea6592b913a8d87f13a9f9292f2769f3956a246ed132398999db2552a5)
(k 8 5 12 0x9f76a9476a2a22aed64ae48ac24578ed15ee588b843c54a22ac93643a878a951576864ad44ca95cf315cc34768ed13e43445ddb3921d4a21b4757b9e620af6ab9e123f4ed1f23b54b7f142a915e5a9d45288aae5fa76a7c3b4b93994d246b557b95c3251e2534ca9f8871c35d1ca952762baaf72ad4969414a9413854a2bc2e4d24ab84bfbb62ac9131113295b8c96abc6e616ef112570a92788e64a4b13841ee52f157b945484a9b4f1529171e3313996f25b2f57b269645c18c3eaf21c394a892b3194857a83511829f14a2837160ce457982e592dbdcef5))))
(k 0 0 0 0x0))))))
(br 91
(br 119
(br 145
(k 8 5 13 0x3c44fcb48896f8d9e2b51051e2754ab5423642192959681ce0aa96a89f10ad96eae4a98245e31517ad5a38e90c996896b25e22bb6708d90d34ead50dadd548a113546af49aa4add6c86b29b151d22bd7ad50915e8a3abe9af15ac4c39420c729c52af15781944f049339acbe438690c94a9c4948650cf2b2f8f6d2a90bd4b44493c3e97d924aabcda22abd112224969f592418f4132854185390e85969050765393d1aa91424386d1f532236c91528d94b95222a499122a11624c8991b5524fc8da650add2524e55229b632e50a2732989854d34b4872d0ede9ac6ca69e22847b3939a35b239496abc969111a62a8122af12225ec6d6af5)
(br 65
(k 8 5 12 0x3741b6621b5d21b4ced51154b5aa185e225ad51baf133ad47d0da0db057891504099eeaf15a88aad4fb091e221c5f0be3885f4785f82d34509052f8f14399c1a4ca0cadd252f133b65524b498a5a4262a8122a5348745662f10c98b8fb1b5abd41298c9e2ad1e2b503386d43aa5e2d521846c145aa04828675abc61210ea10fa99036a84be3d99c1aaf111a94c14b22d42ea346d5090dea911ea4c51b8a8d5444f911b7c8f96aa14504d5a9a3715968f91aa5acb47cab43e5aa729a47ca421f31796bb5921ca5362a811d272ca4a6a671b8c884ab47c8f945612952427c8f999ca4968b598842953293e454cc52ad5828650cb311f2851154668e55c34ad4bb3d20a175226a8f94852b2d20e4562625af92531584ab5e2af)
(k 8 5 12 0xb93c4d90d595ad4789ea25ac90949f60a3c62721579132847abc5b24148da5af10f1968f14b456c860ab90f16a92d76c4c20a7d648c94c942f5489251aa78c4c92a5a8dbd56b070f14890911b3ea4505648f16c9251e3095abe4376ca22a917a876ae441deaa1172266ad3d48c95584ae50add6c8a1a446b20a0fa917a882c25f23b47a8916a9f662c957898cb4244fa56c54488ad42a2a8746cd55a894bc464a0b4f2228284cb95e2464e516f90c169eb9025652f1578f14b47d14196b95220a194bc5b246d2d5abd404aabe5abd24b051e2b584be49d9e21e3697a8870ad438ec1cc8f848aaca572856c92b3c44257af55ab76e65b)))
(br 137
(br 76
(k 5 5 9 0x1eac1092bb4f5608a754bfc3d4ad35abc3b42e5397fb041e4ea3b592af3593c2b55e8b)
(br 58
(k 8 5 11 0x3fd311fe3fdab15149122a16a876bc46e8734c5dab94f8f52669591598bb47a972dd7fb043742466aed7fb6427cd617c45592d50beed9889115ad915b1586abc5a8f57f94357884ab4d524e3242fb6464ad6970d988848f12d55ed56083555e5a9f4548af5ac343e86b0fe5f57ab62a106576669f0b956b64b56eca47886b5c8999adfe0f595bfd4e2447aa0c7a9d211a6d86d3c3d4793985c9fd061fc912b46acc4beff54848a9d6a54c306564729e278abc8c8e6b1096a8ed1e2d59884f1e2ad8697d5f4d)
(k 7 5 11 0xf553c5687f5c8769cd4e21a853d4ad1bb312fbfc3e91a10b212e5dac11627688a9e2ed56abc7f8f135ad4285823d552304a94e4910dd9a8dd45552ad2d5fe266ad12ac10f61167d35ad53e122470c92385a95a7ba79ac2a47d6a89f4a9234555a5f57836952f522a999150d61733340a7d82495b2dd21a8a97217db24555ead07fa2d3e1167d08eaf35ad4a329)))
(br 149
(br 92
(k 7 5 9 0x3d4245ea21496c142160aa907576b66625f1ea434ed05d96c15522a442c15b28904860a7320a8354b742650a9287f943a6a645369f29729ea0f26c91b257694123d31234468b2a91aa4f6c32705fa790647a160ac1)
(br 127
(k 8 5 12 0x152f52730d46460845b655a10b1911eb09a4f554bb44e453ad61a2a423ca9a8ad5ea43439906a96e8a92ce2a52a14f3f409ec53a726d07320d52dd305ca484608f572a9c6ea1a72d7453a6639490c34f5a6aa4868569f5ca2a5eb3928ca4488c17a8a9182549cc98a45da0da6ebd50d098ad61b536a8d92d4a8dec911526c96abd944245ea2a2b58687ad24e921a41aa4d2d50676c89ca9d821e48354bb69a27229d6b0d14d54bd4418915388354b945a9ca436badd949d47694d304419b30d6e849ddac1928b4931869699caa4a692792b05ea27211f4d90c8c4aa523b64ac115186b75ca99)
(k 8 5 11 0x414bf0d08295b4d20ad506ada69f538a8e535505608728c9869d486c15060ad8aa0b4922a22aad2d60a9521a6a92925aad152d582a0e62af04896ea616e7e4f9393f8a6ca43fc3417d5296a72d5578d514d94a1aa909cd4d0a910a19ca1a244c16a929434c110282a44bf3f21a929394367e9f53872894c548536a542662a7f082a36622162a2642c859b4cc496c14daa90829b5aac120a94929252953ead51ef5)))
(k 8 5 11 0x1092d42e6426c96b4f24a1524b6e894d3dea48c5aa1b291325ac95fee515e5488dbd5ca4b55a0e657dbc9cd3e5210c609cceb532122d5ea424f5398768ed6e8e5292dd436521dac10b6548e56cd26ce4f7fa7c4f86e93c6eb067e20b19848851a4b51da36a44769333b53e7289fccd5239436c349fbb522737f8989aac113392b94569a456837592a939c242a4b594bd42f8e5278f53b42528507547b763213c8592b9582b9129436867f9732fa469ea7))))
(br 71
(br 149
(k 8 5 11 0x2db540e58cce4f12da43230793aa2498a2a45c78bd41b54a3853a568a52b6a315748f5454369153a9a5aac905ccc61a78915172756a949255d21130548c7ac548aa549a94a3d494b862a7f92ad449d1972899099a6bfc3cb5441a8e0eb4d7f9ab317a9310ea41a160a4a422bd48b9e2172817288328ef1455ea3c5aa5f0fe4a5153d4a25a8f6753e91724a8a9193c62ea517292a2a3c4eb290a3ae515988b593c155ac1)
(k 8 5 11 0x892d43196a4a5926d1058cab448498c55924645aa32ad60921182b50da52d6b29928b1cc4ad15a2b4a58c8b97692472931649b673170c98c8769ea6d115304daad1c2c9a881fe2a455c2c92f8708d50daf50b592d5492c34eb47076bd646c9278b5305391312f878b543a90aa9bb54760a0c7a9332d46a96a6d9886d1aa750d5274da4447f5ad4e2ac931cdc39919709210bb192189895b6f0ad4391b70ddea21ea1aaa99883aa156a6d1ca16d1b7ab04c61eae51319c8b986ab4305ca39696252c19cc962f43))
(br 83
(k 7 5 12 0x2b47495ab50e98c96aa51923684cb245293d60b96423544c86d6ab246a890abb1972b04b60a9416623854ad50ff7294f82b0656192e91ca41489b967a76b062e464b50f2529da4ac8bab56a354ed90b0457431ca50de2294791b43686d569c46a8ff729665644c868ad265ab2b648e91e26b0f26f22e0b242a2ad595b856a7b16a1b4996a844c34ea465fe3b62e3b476b2415ac998a2e6f1b)
(k 8 5 13 0x16b2b48c3a88acad2364a944f84791d0ca583a8d560d351522a609c69e7b074bc55a3e874ab4a2434e913224662294e27d21aad6497c929254b4d9226864c47ac8e363546ac8c3a8e92269d4290d0875156c541fdea3c4ed21aa57484c65675295aa48d5b430f52b47ab86471b13a5487ac8d1321a22b714ddab2b3a8f51d32b709ed9204e5b2909d69e8b8d515d2db951727c2f430da3e8a196de26a9ec3d47a94d415723d4aec15ab4fa183eb9407d94b96aef11e22a4ea1533182b54f72b03fa9474922818a89f1027b1594d54a27e231b7a89cc45251d28a8ad50e6b1b1d27b768998f7318288d876d0ea7392532b6acdd8283))))))))))

end OMA.CellHier3a68e362

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9.H1 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 lit12 lit13 noRed noBlue
  have hn : ¬ OMA.CellHier3a68e362.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier3a68e362.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier3a68e362.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier3a68e362.AtBit] using hbx) with hq0 | hq1
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit7
  · intro x hx hbx
    rcases OMA.CellHier3a68e362.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier3a68e362.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9 | hq10 | hq11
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
      exact lit8
    · dsimp only at hq7
      subst hq7
      exact lit9
    · dsimp only at hq8
      subst hq8
      exact lit10
    · dsimp only at hq9
      subst hq9
      exact lit11
    · dsimp only at hq10
      subst hq10
      exact lit12
    · dsimp only at hq11
      subst hq11
      exact lit13
