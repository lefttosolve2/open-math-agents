import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHierdf056208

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


def rootR : Nat := 0x8002100040000000000000000000000
def rootB : Nat := 0x228242208200000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 123 ∨ x.val = 109 ∨ x.val = 90 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 97 ∨ x.val = 87 ∨ x.val = 81 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 77
(br 106
(br 121
(br 134
(k 7 5 10 0x7d26e790f223e871fe76cb1721aea5ac89bb049db76520b994cedf2692a284823e7b6ba25299e87fcdc7c8f982a9d7285121424fe0f67f21294db5af031f214e4b948f94a4be3f8892f5fe137a8da499a244b65f296b94725f292c61297)
(k 8 5 12 0x9749dfe4ee4612e6bcb44fa5b2113f238492702fcb6122423c612bd7fa5e672b25e25ca554a2e13f6b9ec35c50bfeb228552970acd253f27daf238292d13af149d5509691e86871969689d06746a4de22765f5540ce937c9be4ea728635a7c3f843c0d06107033d881a3646d714311b2f96897cb57a0d23a91d9627491af4469273f87f9f95b97cb5ae9784c9412992b5c4fcde7f819f2304938dea706f939ae890f9538f9af951257271822e5f37b1256bc0cdf4f0ff28ab9af8a693f371ae959be4e6707b8194d3043c4f640c43bc48e28b0337a267a304f91f23e54e6f939fe0b1f))
(br 107
(br 145
(k 8 5 13 0x9f1a692770f6979de4fa14a4a771f1298fc0c55ca70ce0c7434ba348f93719d1f379ec3589099dde13e7e4c63f59348ef11f23f0356d24214ce753c93d14241c953f1e2afc7c3ba7e522347b0bd33bbc46c7c77a3e6f44c141bd313d969468c114e972764f25ab123e4f51f379eeb21426f0de4fa0c4fa3e7d948495319693e83548a2c153b0fa9dac424e8d339d4f25149d9f426a0a8d006f33d262aef3e89bc7c58efeefa2af41d433d8dde25e6213c6f3dcf513110ce15cf6216561e4830bd4e9ee4a24a512c492af65e2a5050f69712d889431ed2f3129a29d255ecbcde2143e84890b059690d3e09f21d0d5f25a4a4e2544819ad31a68c63f09)
(br 129
(k 8 5 11 0x868a6c7d1226f251fc84a0b1f8aa1c8f9bc4566e26e4949e878f8219c41d60b1f20b253f83fc143a9c4569832537852a2a7f088d7cde3fc6f4184b9bc8a94a5d3fc942f430219d62a47c8f93d1224abd10e8924a5e91f3ecea3ed0f153f91f11f8a9fcde1117dac6fe53222286521c52d3f82524937cde1a26eff14d9ed7e3e20a7f9bc11c84cb6be7f15bac8bdbfc94a5cdf372120753c8d3590ea96c260a50e531f1292787fc252e52c3fe12973fcfe4a7b)
(br 153
(k 7 5 9 0x24ec11522352e49cfb428fb297255e88d17a3051b2f8fc2429c8d8f8bdb489694babcd47da5b2f8493107f4bcb4a58a725e5ebd94c345383f8677fa26be4352e07f54cc498843d0e4a3fa5e5a13f2f1837d1295267e717d82a4799299c98c7c26275338ff5893e4311a9f8854c5126094e6f11)
(k 8 5 12 0xff492897a2f47fcecd20eb1f10a2773d34a1de3150fe2574925651652bd1fe379a62a26f3f57e421126f0a5cfe5224e4d3c836a9c71449fe3f0510e3794b07f3a9154b4e2fb428fb4957a2964958255125378bd49cff058fc2429c449c6e623e7d24f313f8861c4fb07b4483aa1c8737bd87f22496a6e13f377dc5414469224ea36cc517112225e911588714dd4e2232f08d4b9436317a44a2c533783a8879dc542f5169d836a2c1ee6e38a5ceb257f85753b448f715222438f98c1a62a1d48aca41ed3f4388888d0c22c2a62b25a1cedfe0df3726294d2d6324a0b4a120b6322cde0da75294ff43858b4a7b1513d9dc4442e428a93742e233111a52c1c52f3b5889f25ceb0d12512f2d8492d8a88d1125898c96ca44f89f219d623431420d3690d30d9d8fd1fb3b07eda6774188d8e5e83))))
(br 79
(br 145
(k 7 5 10 0x11f07d358489dd733b1de06b94adc4294df727048ca48fc54ee19c9b97fa1bee4e1f4788b1bc4ce770a93aa8663050774ed1a4289ecc5271fb3b0fb29358a924e790f21351b638291539d270f6938fd20d53313ac443ecf24687722a6b0e77da2cfa4287d49c3c4867708d47d0aa7828a6a4ee71161cf4da1c94389ba39ccefb1f72b131a6c7ceb09)
(br 153
(k 7 5 9 0x14242a4f0d0869d4c193c442864a8f9250ff1f8487123f2721293a161a50d2d24e49e630d47e221fc47cf64507ba69d48f886b750a71a58cc20a374ea85848dd0b3312161a2623f9ee225642fa3f090856e8be9bc349bc4526fb)
(br 65
(k 7 5 10 0x1434449891715125a182a49bc564b439dbfc588851e43cdc62a21b3b24a889258a87d2161b4321afb948376872510942c347cc44164fe4de1a1319bc9442b7687153acbc42a1a4383dcdca782838a14829627bb18424f6435093aa14849e4872b)
(k 8 5 13 0x8b1373a8e3711531f2524de0a49c8893793be4fa0dd909fceaa11093f911425524a493c25bae711f8494721ac1374e226eff1ce2576d82c24ea8506b3c8851f4359e62a07a16c345d10d3ed0933a144ae2a2166e2c5ba7d9483d8549ee523f62a4525a7f8ff9e93d1f6ef3f9747c89e975228d0fb848c1cdc7cc3449dcf2b212fb33a1423e9b924593d91f3bd377c9f42e85d1ac9299c9b90933be4848fb429ec9a1fcfd1f4609762a798292f4449385397c343dc7c73873cc48a9cf0db183dc7c6e8f70da5cac86a0a1bb4ba6bec4c4a1c94f6174536e9fc1dcb221343105989ff2b7391143447e8b15077aba86ff15207b1543523319b90cea93))))
(br 91
(k 8 5 11 0x22a40e1a77a0c29e1a29d035692b9f8cb3ed4f48c8690d7dc0cbe40ca1a06ad20a7c8a72b378fb8fc9c246526072f7d88196481c3497bec6f4187e94f3a97c999033784ce9e5fa3c351f4888bc7ca591f31c8c32e2a42a0c4bcc64fe662454b25e859193c5e86f0de91cbcc641a5e570925608d569ac639784b98232c1f97cac4454e9594cde1de4463efb12217e7e77a5c425e25fc48d0d2b2790b779118f87e661129716477882a85fa45ce753a444465e8f8691f29153ab447c1433d48d8de212288cbc3490595bbd2e759192320a889f76311782a224151191bbc12985cf450ab6c60d294c2c50c5eaaf11111de3bcfacbb1c550731)
(br 101
(k 8 5 15 0x1d453a444c4f99287d2e473c9e2a093cc6beb985ccc5ce7f868694240d2754ee631513185bbc9dc7c0eae73f82c9727f0593f80d65e6f4dc9f6398c352225222a69369dc14397c354e1b50e4f1729391157e3e24f638599d5a4551f10da5bfc20a6d2f89886f2ca249e2528fa126f0de9b9092130da5bfccea70da3bca5c7c8fc34ce8795a4c3e6621df4b1123ebc43686d3c895a12794e895d148ba22a14493d0e027c5d123bceb3109dcfe5697c252e4852524a2161a4451510b0d3acbc17498c16c70b0a9297153aac4fe832624592f019cc55b5f2f882a143e55a5f8f84ec7c368778f98fcdcce93438a521a3897c9591a89262779d52e4945ca5f0d10d4ba44ff3304264a9d4186f2529d5688307b86a44fe4944892f94c3417c831d52f86c252f03)
(br 149
(k 8 5 15 0x17aff0b1bf4f149cc44fe4e3e4f14b6624f2520f6a9287497ec5c24d5248c5f4291f3e49e4848fd2cce47c8fd05217f87cc7c8fccc47cde4bd0e4e49c27878a964f299573390e47cf6691fee724252c1be7f4355c9e52c90bfcce9398c1435897ca4a549a3e4bc4de5e48e3e4f9d8448da8fd0e4e4bc8ba768326a2e6529d8752965e9398c542869325cde09e871235e92948e966f9f9210dd3aa0a6724f3b097a1af5fe22abd2672712d27d0e3e2741aaf41d5260834993c4a5266fa1b744945ea5ee68f91f98d2c5144346c8e5f09082a126d4b4973794314b84af459cbb92f4ba1b9dfe52d350de456974329b338f8e70bd339bc42a76831412788ad2e3e4a52173d0e5f0d)
(k 8 5 13 0x1231fe7b16349a2e2247ea5e232f0672225ce62425114b9a64a4727e1a5527c9e23c517779647f93b22218c389a677434bc3449e12287098683ac7df245c17e7673c36c63748fc2499c341d6160ba3acc62a455de1bc13e5e33cc61b6349a4449df22763a9a62a455de1bc9187fc2d26592160ce932466b88d544465e4bcde4bc939386d222a922a4b9a4455f2597fd0e4a126f145c58cd24984eec669a1c544691524888a4c499d5520ea8d2168aa4cb21374b9d454ca43aa16f925a5a493db6ff050874192625ceb1534c966225e4f39c3889222aff34a0c3d90e13ca7331153a8f9097a872934c552236a4e1a27e446626d4553b06f1b4a61f28abfc87430a90d26d498f914d0e44454a962a4f921bfcf733010e626746c8e3ead)))))))
(br 121
(br 134
(br 75
(k 8 5 13 0x184c197ca4309822350af91378887d0752fa157a2b446a1417eb65de870308d8c91942af4b5844d16861628925343b0c454eff0f64651a236761c5333f8928589d6e70328f2b2a21632144a533b09d9091194ccdfe5652914a8510b2d11222642092a78caf65ed70cb528789fd0f5e8d717c4e919a6a9c2154d3ab2c448f13ada45ea064669a9589ecb6b62b72d4e8714647521e9d65a965e1fb2d122cb1962765b697c8f925afd535624bc17d2d5995c14efd25b253047b5ea751b09)
(br 63
(k 7 5 11 0x7915f88ac41b526a504d3d8fa11d4a2b9a42967a47dae304f99dac6445193e50f9983a9a460b5cae61282b18894a499c660a8883491cd713e20daf052ba143d9bab984be42bd3745ea5e7b37838ac4a541c0c2244488fcd53b34a95ae1a497a9492be41a72a4bd7a7c9ae12f1)
(br 69
(k 6 5 9 0xa0af4b1196349612f434adde216e838185cc3c5cc847f8d6232d79793f4d42a94818ff2584fa9572dd0695c8a10873ab2c27e771f7890911f1a51a43c8fa1e4743ae50af9)
(br 51
(k 7 5 11 0x534f90a7bda8eff1118c951948d6d711f438934692f47c8e23e43e669f7f88d267110de4b66e696b88713f053e4223332663b5390f21f334fbfc949622c4f216626f1f52cf4d2d730d748299632e6632c8786f97af6121a5aef114d8f90f4390f51c52a53337f9374bcff6b8b7172879ae1285)
(k 8 5 14 0x1ec608f61e53e930f24f8896ba1443c428895cd044488937da4a7a1f774385cc3c42ac6c14f84491fbba1cb72821965cd05826f09f5cd7ca0862a153e496d337889a45b847c613d91f4bd126f6baf40d6855396e26ecb42441b5cf610a41a9e5e21c389f494a153ea513e0a6696b9112b649bc4545af694489f11fa091fa6b5e3220a1a50a44a9c48a7d724953b28b2f0913595b0ae6b42cd48189178d36128d08d528d73d881ade8eb106b428854f8610cb309b50e2344ccd212956c7c82d148a851069f27687ac629e87a14a7a1e6d99a1d7232c5b8a735a1612f9)))))
(br 92
(k 8 5 12 0xea9bcfc222f91be7e425ff431e240df31f26e2361e15d91a1e691278fa1e5d33acc8891a2122ea36463c448e5f095284a50a4dd162b4df4f12384cbc49e071f7ca9c49cf9338f9568f92226722284a4cba9f12b536427c90f033a95fe93287038cb7422d5b7f8469f2789be3e1748d1232e99d662ce0baf937d3c49d1a14d33a354aff033d151a12733a3512126458a6a4cce8d5285369f3326ea68871bd5b277cc7d4e48d274cc499b222cd657449be4349b2a5a1893235672512649db211ad922c48ebf43359370932ec9d67190e21664d2b4f2126b30d6d912691469190df2714a244eb3d21e7886f7f87c9be4e8d338789fe1be4e8d1c4ad45c7d3f05)
(br 120
(br 146
(k 8 5 12 0x4fd344f4aa1aea19ed2f14f9fcf4bb091b22e86c9b450974aa2ccd72463645dc0cf4d21d4a18ba7b27e2cd26691ae9f01c9b4ba2154f24cf64fd36130520624e0a0e30332d2e1ae69a4865bfe321260d242d0c932bc16122cc7fc641ecd619c9382c24ba8d1ae0c2ff25dba4689f23e47e861f5b86311ad71af3b09d94c7ce211c8f93e4f25c4693b09206d73d83d9b34d21edd2129db08498ec50dfe26f03a6c642863ba693b091036b85bb74d29793b5353f292ea942b4a2c664e22419c5995d128d12650a7612f9)
(k 8 5 15 0x127214d903fb053b0914e29c99842cf65ecb4b9234be9a1fd660b3a18a5979fc1650a59a5dff1913313f3b45e5214b039084f4d25294d7cc0c3e903528971439a9279e9a4a88fb2f5ebfe32dd13b9093d4864e14d93c866614a506c235c949fc266389ec38a953e7c984fa364f946d740ff27b2a922dc34949428e377167416caf45489f49c7cc0c9193e7ca2e52ad0b31ec488f67512341246aba7e52167276c87516960a351226ed715127c8c3f9374f9aec121e1fef6b334cf63f05))
(br 127
(br 140
(k 8 5 14 0x49d1f23e0755ea5c4b892a797d6c3f6a22368251d51a683f8c2c137460b14de2cd350fd1fa6ed46e7474bcac879ae1b30f438c117add43cce1672f0d953d0cd74b87e9bb6f27c7e9ba4faa4378dd24d0e35d0f4f93c6c87b1d50e25e7d5ea5c9243c47cdecb21e9f12537b5c35c879284397d824bc93d7e9a11c7d6e8dd24ad743cae670fa4d52f5e9660e2659be9a2f4cb6e9fc14d59cbeb614e42cbd27a1a5c577b08d0a17eda66e4149b93e49529ba4dc439276eb2e868b28608f43309256b84f14edd458a524edd3f84dd253dd0c82b5d2f03)
(k 8 5 13 0x12efda384bcf4a3c861228482a129799cac09d4de6ad9628a717a7f28a4854a2351612a676b8bd294fe4a4a294aa7b991c599ae4f9213388945cdc4860603f9f4a34d448c518a8d13e2349f7b26f2740d826f82c7c374de4b85ed661e2cc5495942d44ac9970f1965463f290616b947282a3ded6627e752cc1fd67593c875548bd17aa52843fa3eb344c860a1ae612cc56aa44f459a7b6550459a4cda12f334855a5ed645492e87b862232c9fc0c4b897598b325cae25c59a42933dd949fa76a3885a6a3441a7c32c97acd0a4bc3e1325))
(k 8 5 11 0x53cf935c99a8640e6e266612169ee116649df31f29e998f91fcd7091608937c9af4f8c84fcdc9d9165060622d3ed78fc149fa063e491a1e27e8b117086bac46b9749f1039fa1f3d84c944653787b742c6c2909c2879371434de4f2d43df23643664ec52825887f28aa77cc962225a6f4cc978550a19acf67c9bc6bc8e06162d911a3daf42f5af3f07b5e9f26f0f6234de35e7e0b252d865f2d11a59d970f4bc96129d)))))
(br 136
(br 107
(k 8 5 14 0x1050fb1512a9f24a4965ebd09e8a8b34553ead2624bcb31c323ae89bcbc91c3c7f8a87f819ec5989fa5c089aec554e1bc7faf8aecbd662b0633788c8a98a98d2e2329fa5c2f43d8f538da513150ad8a94127dfaa99bdec4b8878a84ba34ea4489712e752242260a1a52e852489f8894fe2b372ba2e865cc9e9821a55b1501ee8b3714da2a160b1915da18ae5e86094d1a484adcfcf611a7984c96062342352efd08d092850719f8469c52ee192c3c2b3219292111a977a8977ecde66ff08d459271ec928973ecbec65988957c60912304df370c55edfe7b8187513e25e9753c644f9832912e3884b99d4e4a51f9ba26670d)
(br 79
(br 92
(k 6 5 8 0x1d4ce930cf3310554833916a9abc8c8684f96be42089199cd21f72310669258757cc54938939270508624ed9439451a19c3f8b333c9c93c347f8931275999c9ed9454f2c1)
(br 134
(k 8 5 16 0x24ed90c26c9e4155b25150af900561dcc4c27b1064a4fec10c1948f420c7f609554209ed90832a882b0452d33828874cc59a6737989ec9a3b3c93d28a609372cdb3350fea598305429a49996f9b9ea043cde66f9538b3ab899cdc6cd5cae8d14e041d7ca28f337126962967da6e6199cc4f61379392728b3710a515313d92697432969bccdf24dc9287b18f3dcde973149d66751063d410e83a5be494a4ec1a18f549c4352d675525e125afcceba20d6f2de9b87d1d65e24cf21e5821e497accce49a58b31e442ca5ea1439bbe64f63)
(k 8 5 15 0x7d0fe42b0470acc12a7d2b6d210b25609675715a7a84a9acf515b317dc5430470c5696115a5dc66e3e50602e8937182c7c56e4e2a61f37999692855d26af913750c942a494945a6c548618506571ea3c9192b69bcc47f5086c95d829fb193a933928d939c4269a5d3f4924dcb4ab443bf5f21430520b2560dc48ca4a3669a1068715a6c95d3f4ea857c91f4dc3151b25608f923ead8ad568603bc96868513392c3c82856c962a5c5151267911956a0a8527cdd66ff)))
(br 86
(br 92
(k 6 5 9 0xff07799cee93081a2dfe24a499a4f92783abe62a870f98183bc87234544e8751a50af929849db25325f032064bc672fc8c86a5af94681ac697ca143a90da5a2a7c99d26a7)
(k 8 5 15 0x45443a2aa90a913cd2d916e2de3f2711f5484f4b92d5bb8439e3e20d6e24c4bd3d4e2dca586126e93b189312f031f24bd8e9e6f093a0d6eb194522c73d8e5e5798c3414e623642e9e5963bc6c9f24f49a741f251174465f239e4a69a182e9215a490d94d3253e54b9984ccd28512524a5d3d9e45a4cd434584e8ce8313a0a32545c0d962142eaa48a90a24a7c84d3dcdd0f279a43c92139d5242cf928ae72330f4287395d2e755987cb1410d0625e07190ce4b882c0cf21458c9b2c5308b47c885418aec944bc3607551064148b81b2c0710ea6921a150e0e2348ef434bacd1a20a6c9844290b73a1c419153b87ca2a694290d26f1936a9c4188532cd222acb7c93c4a64a7c83a9a50e85894c3473a1c9da58a94cca594b4de667b153155399d26ff))
(k 7 5 12 0x2244bbfc7f8219197cbfd1a8508549457462d6e4a4bc0dfe7b0253037f9179790d12215f20e3434bc34434449b4368a14e9744e8fa52df213a791a47d8a99d0e1a41f62ab106d40dfe2e62a753f89d4352ecb0fa49d032065f86adc22a753f91a24a3da748db1898972299fe664ecfb2774f0e32319642e9f335b84bd7a974c49788517b2f0fe7b99bfc0a633cf4abcb50a07542aae8746ae5670f))))
(br 126
(br 127
(br 140
(k 7 5 11 0x13726e29eaa4dd672b22e4549bacc93a6e9f82962296939479b9d4a386956a1df3430c1a1875598608b3a1a7ee612e75052e869fa0a1df258a8449c42cdc0fe877c93182898be69a0c1829fee72b4988722b05151428a6a1e9651e6ef922eb1a1b2c609370d2a74b891455261272f07197875acd0d66bd)
(br 124
(k 6 5 9 0x84cac8a93759937283154268725087cd65628f2712f0992897b9a848aa564389324e16992d562b439b91525c8aab54f3b10f07f21a1451d2650d0f4b9593f1370b2da6868734c564acb)
(br 132
(k 7 5 11 0x4cc4bda53f2b6b3166e148425d3a0f6972ceb61274bb4cd4ab8a70a74ecbd0f5e89758c34b992e0ee2757b3303a912855eace1e10f5713ca9224c1071a1a5c87a869aace0b252761d5625348d1ae9da7e0b31)
(k 8 5 14 0x43c539631712e42c14468f54ba4f3110542d2622f5535e67210cb9893e4ed0514b65982939058ad047aa2ee1a19375990529c384fe751ba3da0c829373da7c4366e262cb958a089bc56634bb99052573113f7ba199d2615a13e9331486a1eb192d74416424cd0543e4a6126a3764a26eb390a14598dd9d93165c9eb27926a13baea9b2b8289321ecb19643e76b10cb3d89324ecb46c16622849da666906710a33a9e569321e388a18bac41ead727810e56a735cce1c4494c635ce2f54ba368289142225262ce1e284cb98834a4c67142cb908629a459c8487cc64a1177a9968322e93588d70989edea1ecc73322a339170f642c56868322e7aacc9b8ada1892d0c909317acacf651d2b0ea5664b4333a4dc2a9))))
(k 8 5 13 0x3d92545d0f2788a9fd622b31743c4de5a43e634b25f15709e48b90f6590f0fb1bdae9112f8a8978df15b7ab2f55ea244ad233d891a5dc21f6919d4589230ef3bbed7a2e638a0c659670f08d53c8e964f0b30bd59c3c2c4bd95c8e9697b7c243f8ad53be492a766589f27459a14878c14fcec598974ecb61252c97093a88494f7314e9e5191261ae977aa268214197bd4909479392f0ea0ea7b3ca7c97a770f98d6445e4f1915ba68a1a7c5353b21ecba5cd6622575b1eb4d4bc25620adcac9a8b396c5cd73d96f4f1124d42362eb384c3c2d27dd645a5af414488aa4499b5e3221eb32b23ee9a236b65f21e5a49243c59b5d3b2510a448894ea9e132f5e8b7424848b3878adc24b70ada7d0d0f2d0758790f84b2c3fa5e26f2f5688310b4d21c93cdd3e11b0f65cedf30d))
(br 101
(br 134
(br 124
(k 7 5 13 0x14b33c3c4dcceff0754bcbc2c61e212850fe7d97d8c14542cacb99259bcec21e562e73710e11cff2b1294666e2d3190eb5195ae69b4b7f827737538b93fd8e5e276a5ab63e93053d8c5b91f43d2e56304b74889ba9c1866e25337738ad4399c4f04f53cbc8289494d8abfd5b1f23e2457252c94cbc82c7dce7f4984b8ff2f10a04f56cdd0eff41d0c48894a4475978871b3098f884d6c3bd861f33)
(br 135
(k 6 5 11 0x9d0ea2b8965bca65ea5234a58a5388389fe52b10ae25f294e8713fd8c25325989174be1247d6e4bcb13f898adca733)
(br 58
(k 7 5 11 0x116a720c2ab3721d17031ce40d0f1f039d734d10f2b338870873340e3e266b71634cd032ba5e5e5f0da1b4dd49846c0c6ed55161c52e6f0539890b4887128f251033d8e74bca53a2457221642dce9321622a7158a0c20e4f030e794894c0e161628340e4f5507141931252dd49cadfe425158f885c549d12e29897257094eaf4464d9a68d9389031ba834eac65e7f)
(k 8 5 12 0x24f05a5852d0dcf1f038a9ce7a586f28ee710c2184921ec24a47911a2fae69b4b49bfc528e77f8ff2194d1fe663fc4854a535fe6c879296430f246cbe62a71820c24ebfe96494bd2e4de4a498c15ce7f49964988c2304b949812773bfe629334849cc5631831f2320d3319ebfc3fe323fc49cc5b33546ab43f98239cff1ce7fa380de6197c0d2e1ff470f21338bd34bf3130481a5d1a910fe21dfe2dc1c6e681bfd4a3fcb74682fcbc38a5e4e9fd6283))))
(br 124
(k 8 5 11 0x1150fb0f07d87945574c215a99c3d2e20e073111f87821d2edd95c242265651495c95ba4969a21f2b47c97a9a568ad2463287b7456c9662f121e28a4bedf4d0c63f861438959bede2454542d0e324bca3891a688756d0c40c21cae9356c7e2a27e848568ad2cc567685a4c21d4a4ae8a3752b8495d07743ab452d1e2b4307fa1823516a756c0e4aff10f958a78ff438c94b2350f098ccd0343ab63e2168ca1411d0a8707511233a0d0e6d1e244a342165208e40e3e873aab64a20641a1c2534321622e872547c45ced0ead8a82148395a1c244ee1dc2e85d42a1cce9310542cba45485439fe5ab9)
(br 130
(k 8 5 14 0x1331fc46662ad17a5294598cac5045bd5e624c64a4c6670f2562b68681c7c1fe66286874188ad3485a84a6a6655d2629b2146cc5de4cc1bd83438f92902a5072ba79034cd2b8fcc55a0eb3125692a34236633387bc4338fe46498a5221632ad24b3b24e21c56b06d252d3549e622864a1cea3c848cd2c8b94b8cdce9b2b4987f1168324e0288e27533a9c20c9e871fe972b094b063e182858c9198a84f41ab6861fca19d41d50ead81bfc4692614b7f91f37a4dce53c1a51556a56ff11608cd2dfe679582f9d55b310de738ea085349ce9356c7d0e40c304ba454ea4b442d825d95a4cfeb9)
(br 148
(k 8 5 13 0xad1fee6ff14d4a8aed34a19a43795d97924eb312768593b9292213aa558c4bd3a85c942e64b338789709d9f93d2e697250b741829cd331338834b88525d7a106a1a4a9710a4bcf4eadd95c24a689712e9d536124250f98822d5b4324e4be57090de0df2b3fc2c4cd5798c3dba21687b049721684a1edd5ebc42f6562dc438de24a9d3fa4c4b8419fd3a12e6f56d0c25d2295af5e222f310d2959f43e8b19744ec9662b11377f92b3e89d20c349d662930fe0fe835888725e6f0b1419fceb436ec54458dd13a38c54fe0e297206ff262819ff475297322f471e34d1264dd43a3c5481a5d222dc45dbaff27485892a762a7f22a348be29dfe25c4ba0e5ea506f117a1bfcce52c6ec2c2745749c54fe4baf656f5)
(k 8 5 12 0x7f17a8b94125f311df2585877965a4ac416512bd8abd42250e42dde25f4b14b97a5c4ba5f359587122e4d65e97878e712e4be972b43d7a43c20675929fd630920643ce71153a836c2c5f41a1d4ab929a22c1d6972b29c3f86f0ff4b95af41c656b1a183a90f54cc51926ebd8a8dd4946712ba1cd421f254eac42874b9594b40caabd8487f22e224b18a8a590d545ea444c62f2b7abfc9090f92898c3e6a2069143d152861f425e5eef93a1e42cb987f25e872f95c244ac95bfe161bc37cac95bfe6a28b4312e91a69090a731d0c2ca123bd229397c657af1)))))
(br 91
(br 134
(k 7 5 13 0x8525c52c90cb4a5c5cbf4f038af522364b12f42f6aaf12988312993d540ee5641abe0a724b9e5f4b07aa0eaa8b378988de39ccf4b0e2375f68b25e1d4859a493d9d16834f88aa7d2513ef529727256638fd0c9486ea161243c97988891226e98d3193833a7c3ed3e4d4f98fd550f788488872f0e25683310a432fd3d1f24b0f2bcccaa8ad0a7aa9bc0719482cca6ab6d2fbee5e2b63f03)
(k 8 5 15 0x3d67e4fd0f9296720a4961e9741d8c4ba1f33125b189693182a5c85c3e674f2668c88308aac646f54f8849bb3397bec9789718e9e11541a2cde22c22e2b571ea8c90906cc25076f4293b9392d2ae22e46851f651e46f58ad9d3f431ce49e0a2244155a8790c848ad389ea8591c7c37890bd5f63d63f0309f11a89848a5236622c7090a5418891295ce2e83508fb129aaa32a53e50a5eb749891947e471517a4f898b748ba3506f59786b3d46e844a9448a35eb312334f0f5469193d4b2246f598bbc569032144683aa5d7a912f8bd778830a591bd53efba68d940cf522a454ce087038bcc47aa2e50a765350507d3110a426aa36662519988abd487cc646ef13b8b90f99d3c236464d446a1323879032527ccc55b1f928f917a7a8bd3d65e59c5ec64de2f6aa9122a8291529b2547df2122f920a8d07cc96066f98ab686f1))
(br 96
(br 107
(k 8 5 12 0x3fc7d90b4bcfb23e4bcdf230de4a9df350974694749d0336c953a23e9504eccd194bc95febd10934a821a4ee12981c644bcd28cc554af118a0e31f449038c93b2671f9a90308397a3e4955781ca54a424949033d8fba39c4999033dcdc1fe8e8493794d5c296532528252e12485299b83bc3ce252d2992892a5ca090f389299299e672f5ec349496613f3daae618194114181bfc8189f235e3090a5c0cf640eaf292896340c1ec496aebd23207b9bb164a8d81bfc21c851231039e90cd2611feaef1ac8f112587c8c15a432132578878a15671f246bd3393b2249dd8c5ec548fc0c11233a350926e81ca63e11a30cde32276975748c93725d8b0392bfc428a1424ba1126d3492952834a3e8946bc68705)
(br 79
(br 130
(k 8 5 13 0x1ad1f07146b641bc37bfe567d895c55199b8950937d9fe8d1727fc35b213349bed233fc599276c86f57d26869ff938f99c4cdfe435b2266ff8f9ec3f83fd0aad348612127fc7d1a0df2b21ad914187a471f08f87998a4c56a62b39b93191dfcce3c50913799bfcf72526e2e4ef0fe5ccaeb242cb1c3426e67b1cac95c7d260f12e55b5923e47e124dd4d9899e4621c6b2469b9ec1745cc36967f02b5e31f9199e67570a14ee4e27e8fc9e7a20d6726eaec9434884c648cc9cba4951b652c73b1193f9274ed1ad90872791510f2b3089d974fe42437a12f915b2533c7d724653b1728ca131f042c7e52284b98cab44666e2969337a35fe485314ec9b89bd5c94a56d9a5bfc2e6821734b94a8a3e45cca64e2426f95c7e1b43)
(k 8 5 12 0x10f43b1484835c24d2a0bc45c843bfe3e0794993e7618b092331f2873b276a192b466b60a293233439bb666b0d2321e28d849191de38c253d8a93729b1f4ec0ff4110a9ac24a2930fe8310a1ec7d9fc854988541ca61aa529a9da328f88fc24910ff34972ad8a84288549c54938858a9a44ed8a8d9289498417c6fa593794846a161217c3b9fc4ce9aa1cde4ed903fae69a24cde028d35274b4ce6e2673726f2906cd2e9b2b9392911b4d84c7c1be6e20d37978b1c5537a1cee1af9))
(k 7 5 11 0x48c86c3c252349ae3ead10b1fe2164a695685c99c066b92ea44fe9321a1230d8282131f1e61a3e99c115bfcde3e50c34a4dfead43be41dde20d235a155a3c52e8d0fe47c7f33863e5f0d13a0ae69869fd220464923771f2f86a5c47d0e0b2850339ee969d3fcac3d90d4384ba764a22418d2e9d97c3e1212e7f03f9a46ea332f4ba44ab89998c7f97c3dfebd)))
(br 151
(k 8 5 13 0x3fc2965f1e5ce29db33122a375154354e37414ca190e630d2ca22e771505f8690d42892c348ac9cceb34fca4277257f8834ce1a4950d5c89712eff59819dfe49d2242d0d988851298683ad362a675ca9d2647c1b2ff428a178c2c3aa529aa5b0f2629493750e7612641bfcb9a583acc5e252c34d750a52c41883a1a9e4f0d0b9a690d4a64e0fa5cd34a1973379dc553ef924a4dc7fa153e1232fae42ce5a4b47dcccb3ae890c7dfe47c348c32d5ca7e32e1)
(br 146
(br 112
(k 6 5 8 0x6751449984f9232a2830aa459c6642ff087348a599d262364610ba1b7632252857c8a599cdd3e53eb9)
(br 124
(k 7 5 13 0x9308d286daf112b2989599d43348b3058e6e95acd3e8f99c8fd0eb30d1263d83d91a1d542f18289f859431333dd3c13d1a364a1a9e4e9f86cc48fa169f88722c4cd2667276738938cd0e4e24c9d92946686698a849d349fa9a4b9ec85a624a49734d0e06ff12622c49d353fbf8165ff0310e22c877f93f3794e8613f7f84669a94bfe6e933384552a0ee46526f123e4dd27153a99d3eb9)
(k 8 5 12 0x29d3b55c599e40d3318a81ed533178839c3da867734cc4b986839e1aff06f47e621a50b7f99d2621ef106922e6235c2ccc5e31507b35e622c73159842c83989a4d7a590a2e62b0d4fca44f840d8b217f859a530d24e25c2c8f2b390bfeb225223ed759c3425e062cc99a5e521ae9712e10f2b49ace42ff348ab9173dd3ca1a669f142878a79383d14393b14d359152f128621e060e7a1c9eb224e690309ed4e930999ecd29f54bfc5b5694a854a54ba22c4b924ea27c49acc549438188fc0cee8712e0cee725e1b5134ca66211f498438a6690758fa4e66672620cf314694326e670c233a5a694fc8d7305)))
(br 124
(k 7 5 10 0x2528a934e121a4364e47e2aff069438f124c3c881ae4da34a1e3e1c31f40c498ac9723e3c44de4f1f4999cde4640bb038cb748f8934664f0d1264d63e2771f21b29aac55fea716d9381248b93c157210b19232dd7f81a58b190d97f9065cd2c20e968513b19dfe24c755c8499bd4e41c9e1a0d220c4a4ce698688b25573270673aa764ec6f8fbfe2a9f)
(k 8 5 13 0x4bb649592e25c3a90f2ba5cc424e3242c6bbfc24e322cc42a7cd2dd8a9150f64ba9c29c9bd5e622973149d663fc21cee2a9f86ca449a3e6b8a949c24cce60e7e20c34b5c871511f93acd3e23eb3097a78a74fcc61a1432b0e7958a153dae6f043ca566235af1f788e72772b0ce59c5d150a78fbc49384ba9e1a40e2b2908b819420ea7b25c46b5cb314534c550a5151f23f150f2b34fc65fe11f218ee47d27a29271865a9f027a1cd218428b658c89bd1e6224d1f3a91f9d9a44ee3e22d2b9483aa4e62514fc5573052968f9722172d26a40c53a4e0a40dba20a6ec0e7e14d6ec0eba4ad7347c4590b030851b49750a06c5206dda2bfc3fc750ea9f6eae632e1)))))))))))
(br 89
(br 75
(br 127
(br 56
(k 7 5 9 0x690c93e9594a4d25f12f324fa4d4a1c9c93c84d27515a4a43e9d6ba8688d21c2d90a7d7ec6413e46bcdc22b44f91b0943881040a35e73d0f34a6b30d0862864690caead34c94445254ae5e3748743415a6992c4686e7)
(br 86
(k 8 5 11 0xa3cac51469a1c5c20a69a1c546e882d1e562365e19420cee910e1419f43864a419156e9a6871921a1d449637197c91b465c23e470c5c3ccd20f390aa5293ac1441893d0c834392f1fb37256a1a432549c66caa122a868f90f9469a64ae707746815c5f3a8469f4c2c914393be61a284385263844b09ba4c727d4f87990a5f46986320ee8d1e62a4ae328da8708d286321272154b864a2344dc832bc645166e11945de65f46c3443e5e5156949c4dc6554cfde61947711a4d2c683a1c94d311)
(br 96
(k 8 5 13 0x1224f90ef91ae49d222249124cee0aedd1ae873eaf47e90f3cc97af6320fb191e64665ebd0be3e8f94289497de7119b9271e62454d97c6443cb2c6509acca5ba27c1fe22d792a049290524b11ac9433745e8fd2f4be6ecac978fd17a6ed0d0f258489ac950507da192784b76524dd257c87ca849bc444866e7d1592a92226af32b72f25f2584af4948a183ebcc49de695d0ecb530ee3ecbd7add8c9d43e65630888b5c256d73189acac989cf2f2fc243b83acac3ecbd7b19ad887c441dc53190faf99b88d8ee0a27784b5e4a8d1ae6e909224449dc869e2615e817e562132b929439baf4424eadd1ce1d57a55939314345ea1a06586af49b5b13e42440c157b2502b9d65224b09257295eb74fe11b2fa6305212226230d1093b887c265e8dc951a69)
(k 8 5 13 0xd721a26b0f92919232bda9cbc6492f495196b88310ec53e90d0cb2511aa70653190d23a0cd3431ae3e66620446622489d47ad342d87518cbe4dd22bd9791135c9394120e22c90c9aa92582c2486a2a144fa4950ef922a5e91510727284bd2d88a8eabd4448ad05ae1950e3ec6686fd102105948539a434cae124144acbe8d8ca4eca06534993210ea204759582fc154e1126943e4b09049164c629cd203f2ca043ea4c46a9e7a0a7848d2593ac657a4a4349439492784c9450c3a8619acde8a3f41f5fb4393c6622f31ba122fd7c869232dd1bb255e869102468d2a788834c144fca434b2464a35eb1b))))
(br 112
(k 8 5 11 0x84af427d4d8ccb44fc449784257b2f0dd32a7d032509d24a2fc6d3e505ae2364dc5f3ea7c939928897a75115648446935384892cb5f28197bf4979257c850c96320fa9f284a90ea698883e9423ee5b1926e48d4592c447d9f2143374962265948f94e88d0416335320af94991b4f0fda491126235e6efd0a18ccb42f85f50c94ca9f8dab42b423637258384ec25fa11b250c24e9dc4688d3b8d2ad13726f252dbce5a0ca27de72d09fa9894a1d5afb10e29e0a14d409f49d8ac1c8c8ad94c962271)
(br 107
(br 136
(k 7 5 11 0x10f0fa87af43e8e29f1534dcd225a7f03ecddfa754f87a98c609157a65064d0442a3434994fe125a2ccd270ca0e2653acdd3e0ea712f41f43e9c53e2143e9d57a4997c34233531318dc3c8da132f7e87f11b7ec3c3f48d92f5ec6487771272f846a7e6ef30fe54e4e7ec258220a8d069538493a821a9cfd30c6446a4e7ec250a129869a48a9f492c24e281)
(k 8 5 11 0x4347a8f5788f507f79bc4d21f4869c41f5e27f09138a8a869d53f051ea3cc95929414e29f3d61a236a1a1456c54f578b247e894c5438c140c285978989dc4f6561fd3e8582bf69246c978fe09f8d9fe0a857aa043c66a568f1274e20c2425e6fd24a53c144f60af1429074142da765a21b0714982c6dea8d031a048cc365e21c4390f40d044489ba44ea4248ca126314e54cbe3340cbdfa46446cd44491a52432c64ea4944de325f40cbc4948940c1492895a4a8d4e8fd22b4911a2765f2540c2490a6e24b35849378c91926f53948448893491a7711a7d252928be8197c3582137978690d2a78288d14f2f84a043487f8787526e917ec6c82889a090f11b8798c3cd027f34834c65094692114e8925a7e91b0926e4f48d2054f1997c350abd))
(br 122
(k 7 5 10 0x5f27c44a56bd05f9792f8db24929fa25269548812a541129549a67e494449118daa65e244414fd408bd4897c34992873f891152435116485920af12697d1acb027c69789fe0a4147e82cd44a0859a1c14ff2b20a3490e629fa9f4092f0ee32cfd2fa048a89f8dbc592292848d2185112130d20a88c6cbe8120a1a4c98dbc51a85)
(br 132
(br 67
(k 7 5 11 0x3149a92740c944366617b1917b0d13f2b338712cadd27c67a1b04a189309f82c64ce4d4f908d9aaf61afd21a48e4a4b52521f0dad93f0be9f95bcc8ca2e3ecf123353938829f2949d6562332724a38b9c3889e699f84b6527ca4495b249a9e611c6b34cfcfecb0fe3e97a32c7196892d8cca4a52524abd23294cb47cbf50243c878714b53f2910f27c8da5cd443ec651d4fa5be61b07)
(k 8 5 13 0x1fcc983cb4bd0fe24e7f4983faf487c65e6f11ce658938c1a798c49d0a7f08596a7df23f4739c443c9394587924eacb64883834d4d827f25aa9a0e7ec3c24e752a85f374c605f3fb04af2f5e8839e28521e739c51b0d07f5382a65f9792faca0b190dd3a8ff2760897919a4af493a532d7992910d97a4e7512f8ca4e7f65843e0b3d0aa196670ce2910a4bcce412f8ca750bd3a8cb9ec35fa8104adfa5f25f2712738b9e1a232f303b28a148286943582129145f26542c9c4adf21e6f986bf5260ea88bf4194693f98a85222465e64346ca5b29838f3444be714f8cb1f2c12220f96097d961111c97c4465e4fc9ccefd06793882cac8c9294565e752f9c5020813ab048692f8c869428576589121a78b0434a164e7f5e8f121a4d1023c50d7997c788f14f8810b6f32f9c51a7d))
(k 8 5 13 0x7f2331b5ec5413e5ec6c5eb2e2af10adaf5233cc91c1c3265f151e63cd3f374081032ba0a344f90a2149f1e69597e5a45d96c910a65af636fd0ad2f46495b2d8391915aa14b5e63cde22f454c8ca7ccefd0ea3fc1c96bcd020c94f8a995cb63705035a1442cd5964155a25ebd448428d6565ba37424a14bf2f05f42c163217c9f1ce7104997b2d920388fe7597b2c6593e32465af65f2d05565b9e530d1baa683b927192364365b2f7e85251b49bf50d0937ea1a676092d29e1034f86cbc2065a8a92d374798818dbf63205b7ea060e11482a061a7f09a28e3b39e1a8d42846cbd5af9))))))
(br 79
(br 112
(br 86
(k 8 5 10 0x12509319c927fc64999fe4ec4432888b3d514081a64a223639ea04ce4e843c64418c933c4488ca49d27d2c47c9326e7ebec375f60560acea939bcacce1f3374a505038a0e53190be1c51a287071fa4de5b1b418f90928f8f9a6c15032b2dc9c017e931b9aa4c85cb592075a2d2c0be93a4cfa3fd1ac9075a2a5a0833aca64a698888fbfc88cd44de36194196234306588c6ecf2d2222365a25a5b046a4dfe5fa6c963261)
(k 8 5 13 0x12525b0923693a4a24f3796c4420f4b9387cc549792c8387d2233154e964241dd03497dc9d3a59d2520e41e9692c9c40896d2e565f8d91158e6efd26e7e9ea20e224e83ec6c8d97c4f49e96d021f2fd8da8492c7c16e6e13a81258672fc448fa224fa58f51ea7d0969f632f324a52e162933709acb6576f0be4ac97b5e5b4b8dbf47f93a4b5e62751b4f4fd0f38ccb440c969711309371ae9d07d958a9ac7377f845325eafd252275252d86125b2f236a196d0609d98a4b63a5931204c923e276b6799bc462a7b24e425fa2828dc9c46e4a5b24a1252dc9e12f3968848ee92d344b64ef38f879ae4b1ca450d06ff1fe9493a4b5e6610b9274b625ab94a49daf8819b899d347ecddff2726a9b93a4264a26e7d2763f150c24188aa04ce1a4939fece414fd23f1513d3f4ce30a1cea3f43e8b681234be1341d5728d92d2e2271))
(br 147
(br 51
(k 8 5 14 0x324f91f24360b2d086be4ea0ea7182c7c409258f92514f1faf90d0751dc7ce2a5129a4a3e91bd44a45ca9a52e1b058f8a8ca44e9234392394c242964d5c83fb26530596884c344ad03056c91b236f912229e5a8126a0713ac660a1a49ba046c9d652295252134b4ddf30d42c1c47dba21b2926e47d3a4de1af90949767a4de1b0548840c24a4c546cc3452cfe8aa1af9052cfe5d9e89bc7e1b055cb04ad052a764a52d2924a5596814e9d4a65a8148e1214e7f0b907f48976cb3d0a58d8811fcbb2d1b248d1f5c8c514e6e7d82bcc1d502214fa2055f4dc10e5f6484289309a85a5c6c1ccddf34912b8d881416ce18459e96869fdf32d4888dd9deafd1073e846cca43484bf502857a94b07d4390940925799c57311)
(br 63
(k 8 5 13 0x11f1353aa7446ebe47cd9a5944204444eab98283ac7c88a5f4b86d0c4d5297d9f42beb9828fb57e522866cca447d73050e894c34afc16a2444870d9a5c164b2d12232440c165a46622fd0693fe1a4a4ca52c3496d022ceff07521af90eb2f48a05fa1f294871106439a60a50db232c3421c828fda4a44a614a711414ad4b252da060e10520ef948905a594c8c894a0b190e2c909a1754ef9488388ea3b05192a054a41438a0e33cca273496e36850fd2931f8d9496b835c6cdd5c92909af91030525210d38c163e50b5c244eeb9a590520a5d12944636d741886a2a8121a91122126b983c15f6c11053889d528718f94525b2923694d8dae16c6bd0d064147ca942d91b20a5b48c7c7e93a78b5ebe14a6ba0c489ae5309183840d244ea372d6b96e96f3)
(br 45
(k 8 5 15 0x658cbf40aaf9488b9245026b08292588a3572528fd1fb2d445ae83096cac7746ab46b81f305538b24441f305789fef31e6678617cc6cbe1048394e3fde63b419a4165e27711b488697f9d51a46c9107ac6cd28362a14528d91e9e214b0d136be41cfd0fda0a04d63659e41c86a124254b353a896a343f6828112d4694a83798ad212f306493b2d848d923e96d461b07948fd0913a95a4ac56ca65a6cc6c529226c85cd045053fb3ca65b07172969534b52225b414086bcb506f30928395a358b9173092cf29969ce20e816cd0e0a4348692950543434d284b5c1d5024952d418830ea8d16552d072579ae62271)
(k 8 5 14 0xad3e882b04e21c496e724c5063e919ac4447d1227f97275468509b2216233721afb1f71f1093a8b939e4a1eac97e8d91b2751b23a92d30b9e236b075328aebfc469ba47e96c10f93aab5cf43438ad1231f287233594c1723f52d6bd2d061fafb49cbcb18fa18af90fa25a91388ad1c4cb2911fa5c3423f05222d938ae50e1d438ca4d62e4949725d2b48521225b0d4293f111a5ae5b27141c1c52c49ae64a106569565a4a4375fea51264a65a7ebe6322466b14a5ca52d98491f24c4de3e0ba716c841a4dfe791061c5e28582894b5c24e6eff0754688d0e29d92ae622f3))))
(br 127
(br 45
(k 8 5 14 0x50c82cd41a687150c5a68691c6ba31475233294087b22a454d343828c912271082488c99e98a5d1f23a89e8ea694660a8d8da144e8615c89ab9c03bd0d735d92a2af9374ea0d24348dc55721a5ba7f0d24e88a90add3a9c6522e42e63e7107f42c3434838a16861a5193c6368d82b0411142bd4be213111543748acddf2913a9432844de3250a460afd11a234be24c1c6824de0a8d8f943889291024a511ae9fb19308fd07f829ba690693f834a34ea5b462881574ea5169b37868917e9bb1913f82c2424448c348cb74e3294292b1bb1f11f92a3495a6f350939b8936ec65e2f3)
(k 8 5 16 0x304499eafd0ea2058a913c44652678888b143488d73a4c8ca521a529232f388a0d5a314fd11a5c88d73a4c3ba1d826125621c5f1f66e39c29c752983ab9cbe871ce3a9dc3a8c2237053ccd28346875266959113244ce3e436565142f9a64af97387755cf39ba1c79a0d8a850e23155a22264cddfa09a9e623150e2850ad3e86138b9e86192445f28543c03e55a828b4d28d429d43490d2358243dfa6129888d8c4a48cc466f0f798628c54acbe4cd431822162221499be64ac58fb9c8890d3cd11142fd308fd3c5221f43499221c4d0d2757cb150b373d88d0791d5827e85f46cdd26126ad07d62a144984a62b571f224e0afd1159bc4687634193c8891b3883e882bccd243082bd46921c6d0a0a5aba14495422e62253065428dd2e47d299de1e7f))
(br 107
(br 136
(k 7 5 9 0x20c4fd333fca499883a1ae486898c6c29e7b0d8ca5a91984849317e9350b7093888121260ae4305731f42ca187ad5d071b3fc541928c9fc38926361070b0c23a9e410ceb198692311a424693f96d0285)
(k 8 5 13 0x129183350fa7f25a78896ae5922871f4b6530902dca4fe2368d42bd43ce8250529a89414bc97ca6324dcc905b3895b599a9ea494929fca894b84919297292828d799c41853546ab65a4647991a16d2f4b632a523626f1f8c91b0eb194251b3542c342784f7983aa6f1f608359e4f526292a46690ea78a145691b1e49a5388d9e6f13584ad7256c7c853a96d1a28620f4b48c7c419e28520e3c4ad4283ce7e6b1224694b5c9d5098f88a9ae5a5b38892a048f90d24ab9969c4495028502ed2c3890d83a564a4aea2a92ae6865b8fb04408819f840cfe5610a7896e3ef32c6a18a3bc442a5b15418216cf491732d1820853ac668b1fa5c6cff0512da58814284b61b099a841a6ecf086b3d4b968817a89ba36cf42cbc868ee2b31b42cd5924ac95943370fe4542f93dac89124a169296c6e0afd))
(br 122
(k 6 5 8 0x8a9e417e1a27a5f8db246290e21d0b10f15889092468ab25fa7b040c16364450e06140c4488a0a444a4c14bf1b4688ac6c3263640c458a0bec90f30d19e42486cbcbe3247f43a05fa85)
(k 8 5 14 0xd912d86a1c408d93748d9058a8dd439fc25f111192fc7e1a17c439d60a079c14ea5fa58771fde28d6090d23f0520a1ba83c3d0e7f21a222a1cf42f9d4f182a3662b91116290d7e9253ccfd18a4907d25a74f620c172754897c3290d172654890d46a1d823ccc905b469e70525a92a171119e446c69d1ce6cc3479911b1895bccc143ca4e20ce48bf411b2591bcc92a0a495ce1a471305b2274468e2b98892c20af38c88d3f4f38697c7a0c588c1c38a320e32941522c1094c343ea5a41840c4696718390d60a1e2a20a8d11f3fa1c3fa462343fa1e56f3788fb24a1fe536712553c8c7ecac2691a628869348d102fd316c64b21a434ea12579bc4814698a435fa5f0fe1113abf50211af37884ce9af92664b68e6ccd4969073a8e7a187dd2cff2986a1d0b09))))))
(br 67
(br 63
(k 8 5 13 0x6e92765894a150517285d7c9a8a198d2e0e21423612530c19484294af940d2e560695ca144288526b4b86bf43fc7fc450aa9129928893d886c64b942a9488832c250a296c15e842bfdfaa16b93314a7132c7894a8519610754a350b73648cf24a4152d94cfd2b0a8c95fe3850db1c5c889258490714d41142691ba52be50206d2364f0945de245cd786d2de6471220718288f9c54a7509165a860e435fa88bec8fa0e7e88524af10a683ae51a1f21faf942c34328ea8110d495e6f110278b5c4950a4344c4eafd1fadd3d88c8dd9487b92d3de6ff50840a1496c6446c941ed42ff0714092d3dc1d4b0f)
(br 51
(k 7 5 11 0x4f1511fa5f25acf0be38c7e0a20f2947df20e3056b8f94a5c2910f596826cb5e623f055686ebcde241482c1d7220c989bb1f10979bc4888dd79ae526a9216a2885cdc84a4a5f8c84521a8cc2c8c8719a97d9e49c388c75b24a31d149ba9b198f9091ae43e330d20a87a3e7b23249e3ef9799052562f4e20d6418bd389248a2a5290cbaac6616cf172173233e6971f1521b25e914f98cc3e0ea5)
(br 33
(k 8 5 13 0x204ff234a924a8f848ae553071926b846cd487be4f535c7c87c9d542812224143f54a1eff7e8a107550a04388d71d552b983a141d50a184f16bb042e50a5091a958692565f9f90941d9e12b5c9fe33c49bfcc23fd17789742a6226c9c5062e438b3d0d28a70c1c679c20528fb19b2a4c48553117fd8e6e0fd7ca141c632465f206ba291f8ca151aa587bcc409e20d620f0f38c152219e2f906a9205c217ce7106f30d28f85f73a443e854b84da466a61743b9b616215f20f34463285217152a4d2232f3418a973a4dfead)
(br 86
(k 7 5 11 0x3c4be3c4ba1c483c34d30512967be44a5424a50d67b5c444a3c14ea2a454c44f90f939e86428693f55275509052328abe48c8e782b15221ba3ccdd549a4e724e215faf949bfc3ce32349f21530706954c46520dd0d2f349c640f39bc9553110f94989354c7dfee1)
(br 121
(k 7 5 10 0x24c5c849d8e33372972b2471f12d4886d10a8d374388fa2151b055c90908d92846c964e11b2584c15e247c41a4c43cba42a35fea90cb8c87186887b748fbc432dff0d308cb449b207126878c64c28546896c148cc9c4b47d42c3c3dc7df2a5)
(k 8 5 14 0x11921a54909879aea11426484166eb92a42a5fea16ba1441a3e575425486d24a61216a1868c52126b98a46c342447d548a720a7546ae50a38496841c1496a3f19528e142484a94cb291ae3e83e91a7511b0f8286b9b42154a8d928a520a1a592a796ae42134b23e93a13192564d541a5b5d4b0d38c1c788fa1ff090ff48c143ac957a253096e842e4e49a461ac101ec8ea58c88cbfcb982884a9ec21fe470ff23c65f20f941656ff21638a95060cb0d13584886a33637faf43d6520e784d8dfe4dc73cad3186a9443486d2cc63fcc12abe5224fd1908f27282419417390d2166a3e43a8613dd3632a564b2c50a620f987a861a3e4488831063ac2d972720a851263e85f3a8e209333223193daa5fefd))))))
(br 63
(br 107
(k 8 5 14 0x141283151195288fa962b352164950ba6bd4574bd33d4a23247de2a59ac348f9026491f8c9122352d5c8ff0b67b5391933c8150c148794226a456529d9285466b0d22a25b298294d869529105ca6b4123e96ca61a25a7b84a74e224a81125a0c3486cd43a9024b57250c150b0726a3c49aa363e123290752529395697095e9354a5271fe93c1542c124a509fe47de252c49d3b2d10a2053a27454a151b258491f08546bc44ac44c9d7a11d0a8110224a5b8fa5aa50369ede23c48142a860a3c444a149d08ca165b4f0cf9a85b52d7a274a5d3e5b2b13a4942964a9d2dc7e1af312d2f442a361a23446af5fe2248d9fef511a854080f58da15fe8d548913fc42a054217b0d17a5064a424ea1e74140c9c4089ad257b154ebf42e50a21496909429ec46a254e1ec40a154311)
(br 127
(br 135
(k 6 5 10 0x811053497a40bc43e840b75257887d8aa743a8fd374659194c5fa75488691055cc442e68229f1b7e85055134c6c5ccae0acb46aa48c929ab8815e85d25e9292f8c97c8c842a86521a48d92d3de6a5)
(br 65
(k 7 5 12 0x8a87d549d43a8416523c6329306992c45e65d14a7106e9a5263ccb93d43ccf5a3890cae0a2234312182b2ec607ea44c68b95d82cf45ca0a7ad4636a946919069235e21a45d7cd5c1a64a9085d1a50b94bd44a63224b1b092c6e9e5b1dbcd4a85)
(br 45
(k 8 5 11 0x10528446d0a65c9c2f6c2f11262749e32e4e14ab9429d49e91a5c8a297b196e86ec55823e48ad548529dfa4348da4edd1431922a8f83ed7e4e3f440bc45ec563645486ca4465e35fa1d542f632465e2c3cad96911961ed121e2cb46905252f552b244a4ea9288fabe2050b2713d4657a40bc54241495a0b1910b0d21a0be25f51b8a7a858cb7446509a18852f89e9bb19032a4e335d3c69e3c4979e3298fc954af3)
(k 7 5 11 0x27a2fa4c65865a4c85958cb15242cae0a7514a2a452a151ac91428d8a0bc4a8a7b05435262a5c2236850698c8ba069329764a9352bcc2858222b63286fd10a47c7ccc48fcd5bb1b4882866a93c642354a05d46a9c49d4ebd284d3250d2286320891f51b4115da9cd6f614aacc96371f7985cb04829f2236a934b2c3494a32c658a5429ed1ac924e50d1b9aa1a46c46a942d36346e9e516866992bcc8f5f))))
(br 147
(br 121
(k 7 5 13 0x9aa32f10ea9d03c657351432d84909212812831b02152d6497b4f8dc65fa1032912942c24dd0858d80bb2da7c6e32fd7c88309ed7e3ef10ba42a060a912225088fa4e52244a14084d612839ba7520e8fbe53ae112d296535e32584925234968719e92b3c64aa990946a060a3744493b2513a829744b4dd40a15f2a5)
(br 72
(k 8 5 13 0x1291025e9ba32494a95ea8fc545c9428cc344365a4a5ea52ca9b263f051ba18ca1c348299f2b9694b3263ef910d829299689d5e817305a68a5d4e1b1f26a47e1abd3a90d21a33df31b08d10d8f9d5730510d4154e8142c1c22f4154d3a21419d93173d450af61a07554a4c71102851f24291a215032d10a59dc2f5142bd8dbf4849f2408fd3e484895d2df34949a3e21a84d2d7a21af927a86c1434af542c10869d5920ea9d5e8f5324fb858f10f30d0ea78a1ac9046a74b6bd9a86321a21a9da5af41e2534ea047d92f25efb869d652cb)
(k 8 5 15 0x5ea944e88aa4d72c121a4560acb08cae465a7817526b96088aca446c145051af5658d932ca121a848428baf50ea2eae62270a4c30572282b942a348688aca5ea6c894a160ea5aaa0c409723899645c32d3add0a5408935cc14ea2950520e8f91fa98a52748b4120e18d4e1153045b82ae5266910252be41a4e14985e902a122e7ca74b65919629502235171c23ebe53a2a651d1b0510af95c9d69621afd0a538c1df61969d042bc5ea5c8b97c9c2931962368b94eb942a344151720838b3e0ea541cac2e51220a20a4f636f14297ce108578a35520f99585049b158f9294adeab910d8f8f91eb1b2e30542c1d4ac9)))
(br 47
(k 8 5 13 0x45c813c4e12e42e8b9869fa3f62a3cc429fb4b408cb1057a8f384a151a910cb788fd1facb3a85d06d82bd4848f105794bd5922366d0752eae60acb0b942832cdaf564c449592f444e17abf5261063dbd44b48f9d60a43e2225620c758dc1596b920a51dea21e95a624adeb0565bc51aa90653c5265e91f2f43a994a911979bc52224440a15ea14b4be372b3cdc2a111f8c84d46886c7c1e88264d04829923263e8da79151448ac5c4f552244c9a8895bc69b0525ea7ca5ea2326520408b7308b1940a14929198b842af656f108184b85e6a5)
(br 167
(k 8 5 12 0x3ec708dd42846e7ab94685c8638da154a8311a20e659174ea357245c2e50a1c5070752c3c528b96588da950a32c18430c6d728549b241f28586881a18a90e34b3d982105969c41ee52a921229d021f32d5c8a0bd45caa65285838c92f50f095bc57b35172f91099690b7aca5961921935182a52f50416825d9590b989174a4c2252f542d2c20b3d4a5ea3d596f18da442061a4945754929495e22947b0e2244f69d0ca29d0a38a044d60e26b198b8ee9645d1b252494658dd2c7ea2252df22364a5d1c5c2f3)
(k 8 5 12 0x82894a15f2b920a94bd411142a85257a85291b255c88d1edf7171c252e620d27aa165221a5cc143d50b29a1c1c5c9c28ba560a142c5cee297771722972b65cc47d87aa16bf29052dc37795c960ecf172306521c22e60b31143211e64e92b5cc944187b7d824b4d7aa16be14a832bca60e214489ee2f3f092a942f4ca409071e7251e69a9954a22292cd4388713d93d3b4b1baa9848a51170daa94290565a35730f))))))
(br 107
(br 61
(k 8 5 12 0x2230b0aafd0931f04979a16a51e225f0d17d064147eb855a911ea3d5095ea1e424a5bd59e055a484be96f58aaf5fa1fa611fb1570a743b8ff67883256262c90eb19a5c344be1a3fd1f2fbcd4a1075d088b3d0aff232f1508a1ac68307eb85ea13743dfa895e99c389c22f47ac1c43d7afd4487eaf4448e28d38612774e93c948fd70811b7ea2a5fa4a059e0e2770be25af3469841c4813ba254a4951124a770774187523c6442696e11fe1d4befd5088505ed0e223fc557ea2450dfe8d53886a3411b353087aaf62afd0914bdfa236fd2630d4688dbf496a3f15709e47891570ca417b353847a204e18a88d78c253a5b)
(k 8 5 12 0x12334a4491a34205220ea4f46bf4869024bc16e0a869e24f46a141ac3c49a5b4688928621b2f3a8a8c351223f05135a8c351a5b0f1496320e31f10d26a357225e226822360ab983a154a18218d0a5f50819f2f2d9c444a94858e13c492a82283257896ce2810e18484f7e843d2584af5828d4e9dc4293a64888c542462a431eaff24a7e9ea9d1fa415e2a1408319a43d65e3d5ff4d1ea85c14828b91354b4e30d42c1c20a5f5090511942c365af3528f304ec1cee710c23a84e2e50718ec68524a88897c965a0699a9e7252e81a61a6b25e46dfea74296d1a83))
(br 83
(br 127
(k 7 5 10 0xe74297c6585f73a44204bef308ac3465bf66e1199bb2d9277222234e20e2a520a798f58da350a831123262a2228ab845e9c5fa24e8d046bf498c3686910fd649313c51a7b6592f08d1a623430698892f4a5eb1b21a6284187549c6d1a911262357205cd34f946c6c469fa7b2fcad0a5b)
(br 47
(k 8 5 11 0x3d9e6a50f55493f18cf5658e17e83a8c62a5eacb12f38502fd64897c648492f42c9c19c30a0445c8613e5e858cae40f67ca04c2e179a4c709e227b055c8ea1117ab2c0f70d7abf5922e4850f125ea5ae50a9310942a5e9b90de68d1526285cc5c45cb705468215e249d03090ea38a3e2328d9965f15129938e70924f0d65b97c35962c72311a9379897a329305b499eb1b0753e5261d51b0d26e14b86a6f2f33a05fa91)
(k 8 5 14 0x39d0b41d4a911e2838f141ce28d01ce6b48a146e42e4e931fa52c94d8e0e42c7e8310a4988540852a15060929c54a40a0c20d02e1798850f6c92d8a5244529c43cd069d1ce3b9121c41dd9632de691196494e23d61a890d65ca154a1c271079d74e21ce7542ae51a4b1966c8f34c506434448cb0cb84bcd3a4b442b2e1aa50e28d258988d2a90c95293148c34aa9e6b9498968e17e9e6830bd7e9e723b7c9c9f2f1ce798c5324b652c6b2568513a25a4a67b0948b2cf327832d920ccf979d7e4f1f)))
(br 103
(br 73
(k 8 5 14 0x4966eff03f62b377fab42b68632cfd2323f62aad15b337f93c5c925708ad8b8a5386563f4e1297173b8a91722968192b860e4ac3c492a0e88d06c7430b98287ea2448af6a62f40cd23412822b652698d93305b83d4ecf5f1723ccad34a3650478925409a65659553b3889194811c29d24a4ea5ab983d2e4e6719220a8d096c94ff21a22a94294b12f3e52335075488339d42e8693698d4b19034a160a0d28586a344be12928ff05cc164e416134b958ff3d88aa2219ca7cae0ab912b82bfceaa9659050a93d89bc96564653721bfc3e6924165a46c8d8ff2364e46e97050cef99283e8f4a59379692106140d2e4a6988b855a12956984b90ce434693aa943487f97442cd486631053c45ca1a92c250a1ff052e882bfd5a8d7988abe44889ea6e918cbfc3e461929259bb847083ab8636232917faa5fa5f)
(br 59
(k 7 5 12 0x5f204204234871965bfc7082da0e22236ff1ff0b428e156a843a9073f5221235ea45ea5c888c55c2212425c21159bb85f27b1ea2127b1baf970a047ca1e8d1b8f12363f517309e2912b69e17499a6ee112275234236cb4896dfe9d21e43dfe09a8d17a718388123443487c151a435152661c65f099ad8c3d442c252245d0507184cd442523192dd3c42dea212752361a21f0b2364a3748d8cbfd96a5)
(k 8 5 15 0x2d8a92fa841fa812d87ea04f5338f51f2ad70a747f8f91c4ad8a9e22b4be1e241ec6fb1ff371ea65854cac98cccf37897c9e1e29d3d47a8cb838bd1e2a938470912f525d8c7895a5f33a4465870a4af5038ae4ea0e34152b2c659c229470ab64ea1b18fd1114eb84276564649d79bc43e4455fa81172751f241cf9409153ab853a232cb5292c32ea60fb191195094acb95bfc28446a446c9c60e1427d1fe23486a966a4d66f536588d0979c61288a747f902a179c9cb629432de2a1218829299788ccbdc32d10210dfecb1b22350a1946e95441434c343fe0a1a61a4342a3596a525697a2221a3ab2c5b9387d2b4432122b61b2f096b2d4b254463209e4465ead70a84be19670a944950b1b2f91c2a29638395d3a08e7a9b30710d20f4ba9915a0a16cb2971752c9cce83)))
(k 7 5 11 0xb993c245cc5c2e446c35921c446a05232f21642c2dc9d154891511b0d64bfc2361a2364b0f10d424ea1025b21a849d5fe212235732587a7493884a0446ae49a9f23ec713162a914eb045c94311102414a1be51a1f23aa344951b4524a4960a1266988ccc46899a2b050e3294890dfead))))))))
(br 79
(br 65
(br 107
(br 136
(br 141
(k 7 5 10 0x3554107f9d48b54cc48c85526e96b86625350a7b20a2a4ea1f4549947e1c23ab150a59ca98fc2a8d24f47e41683433d8c94b45495448c7e690751d87e7d38a5c508553d8ef235aa1023ccc43a875989a5fa464b986b04535230faa93a9c2534429744ed0b230abe3e764f54d70cddea5042a4e19bbf46acb66315)
(br 61
(k 7 5 11 0xfc91b541949a27a5c3e90a4bc6ac8f1e26f0d123279f52f6320e9f83a8754a4ca50503432524652d70d4e5e1f494c2c454fac59187ea5b311fa464fa81354216861fb15abd8e6e432464dd236a8c518a8709e409ab3d1c22e9ab2d0ea314751f8f31e66140842c6426e75b3cc5fe6abf6865b)
(k 8 5 13 0x5cd0c4be2a0727f22e527d24f0d26a4d61afd21221281232ffa1881276969353ec360e9728656d5241c7e9373a85d3f4f225e9b8fcfb431df238a95304354c8c8aa521849baa523247153acbc3094123553072f8fd0ea550eaa907d3f87e8fa651fa5b3a8fc86896aa49a0fcfa714bb54456ae0ff05a18d5102308d58a9767a212970f21bd03370849d65ed57e94549c309e61a2e48c9852746b04588ba968cf04367bbc977e82c48c914750fe69a1a5dfe07f3eb247503eb24c20719db24ff056a882b3c7918249e0f1986a1412f43938a79188515f2da4ecf0ff26a5e4a2342e51a2e4abca4fb052af2d839074de1af3)))
(br 106
(k 8 5 11 0x1ec7f3f491c24249021fa5538a5c8d846c8e12f11724d6124b8750f31b3fc540f31b7e91b494790b28d8286125297a5c3092e7f8685c9d4791724354a718acec20f1b7e8a191b231fa1fcfb21828529fc7eaa4a28fb498a858c8c9087123647078490986a140fa7f82883d043e8a998c6dfaa108541d318d81fd92850c23885d3f9e45ca360a3cc7e91b2f1e63ce367f86915043a5ce32911af308d79a2a214714bcbc8a8554b95246c8e132d)
(br 126
(k 8 5 12 0x2765a3fd0ac9041ce2974e9317fb84429522770d3fe6a0979dbfe0a19f0b3fdc3252823d470a5cc11830b26a25cf5a9c1d3a42e6e4b467b261b2724e508819ba1a25dff190c95250a0cfa1cbc5cd477fa6e262ff48686e17a84166f492a4909fe25d0d21a0d2cf9b867d0ea32f38b267715085157504d2c146842d64f511541d0b3b648389a4acb044b4d224e8512f8f3ec1c8389bdb559a4c660a24b1520aa0c1c648fa1acd27110a20e989a6924bdea53531969edc31b)
(br 121
(k 6 5 10 0x107276f1093a864a4952996c245c871949271c4b9908529fc5253ba197442a352d928acd343fcfe154ba1fcfaa18cc148d892a52710fe62a167618ab1232a52b69dc1c8d9fe5b0d)
(k 8 5 15 0x232e14343aa7a3891a64a330512d8c99224aff20ac94654a1c2593dd3425c2fa360b231ea0fea9528a8bd59252478a94a4b2676434ea1fe0a324a6a871926e26b5d536327d70c5453494c95ea4b50d24af525b192a8f51ea7d7088496c84a5c11b6d82d0c1f6523252925e0a4a4679164b9f61b3b03cd04e1117534e94d38490c16364ec90921a09f61a04bd46770d2d292a7425c8b4ed0c1881c95ca53f88146d2e205167d2a652f51ea436764350e4ec2d916f509d4ba47099484bc6d0d2e60b2d388abc54a69c2f52321c692286825243e9c4930513584c350b07129034a771b2e8ee2a3c5298485cceca19190b2349fe3649d1b2ae8d8ec46d4224f299dd0cbb3d11b0b6b99da360a0c29492725f29b7cee1ac1)))))
(br 122
(br 91
(k 8 5 13 0x4554a0b65f88c9c8a8ef788811f61f66355889154251b2130d2121f48397e37230ca0ba6b84a945b3b111a4895c5636e12220d940c1c2f8d940cae360a991bbde217e1b050b4b744b9f48d8435497cb485f309434b8496d2976e812d16dd3e8a8a5ca8c561b3b0a5a194386835a8240b744b497afc8d43aa8918fe2ed34b0969a185b40b76c7278382961a6ea9a294bb43287070b73b0dd918a6c9efe121456c216d02dd28e93d360f630588d285b1858994812a72d2d97df621a4bcec3746edbc7f2ed8e5729)
(br 66
(k 8 5 12 0x1551f4710fae12a42127d2a69b630a5388d2508a9458a885f6cd36c7270e2549c264869152458e14bbec3f947549f6526514a3486924e84a94e246c340d2c5a08c9708a6c248d86864c54193438ab85fefd19e4b838a5e9a1371e552649f462a525d3287b07eb852e1527d82cddfe19e1fe526986c446287d0864dd8a5f5494a315920f18ab243e87d8ac441947b58877c459221af152841c867d0599bb14bf4d1f87b484a10a5a6c34246692189738895c1cfe7d8291507f3e8839f4c30522a95cb48a85f4448aa5cfa509114558b377094d0a517e9b0707f52a848a8afc9c22e4f4d839f6531b)
(br 61
(k 7 5 10 0x4bc3ea4b0b2a292b85770fa5497c4b8718693a8707d17d9e26ecf1fe876491b13a871071258acdc2866f1bb1cbc26315a994d153539588acde86ff70bf40fa43c1c8615443d54c92783edfa4ddc29324b430a6ca4c27d8a884b1450e4a554b83ecdc708973e9955311)
(k 8 5 14 0x70a74549022953b291931b06eca5159d92996952592c63767625d022128ad946ea2d3a12f298d9f443890b3e5e2368182851cfecf0b65c6c72721e521114246eca65f6307d948949094e9f54a7f2126e96c424fa22a599b896dc484cbe528da5e7622a06534c9d2f6545d0c4b97216c5483fd34fb63949150528fa7f4e9bb2912e9696e760329a52f272a73b45bec9389b9f49e2d84f16d4a324d9193094b8829fc5b1092da94528a09660a97a8893a5d170d25e9290d0fa435635d19232563159d90e274458a09f53a86c1c22cfa8688ba1cde4e2a47f9a4acb85ba3240b284cbd027d24a454459d9fe6921d2efd))))
(br 112
(br 66
(k 8 5 12 0x1194852512e889f32d0be20e41df62d30bf41a5fa41c77c9c77d8cfb150976e91522b2b14724f218ac1cfa49ca1b3cdd7d8f9455250f956cac12443425573e8712541f495a98cf25687276ec1c8494a50d9e4ac51677076ebecaf290c52f8a0d7493cb5f28a88ad7c468fd4bd9ca122a455f2c5928a52a24958a4b50b32be4444fb157796341455c7582a94a888d12cb1c9dfa17cb3c9e5af91373e8a198a3ec9e5b159591929b051679dbf43be7609730cecbe3bd49939f4162fd4ae4ea183c6c2960a15b438c882a9456834d0c7d7ebe49295add9594d1faf914a8a9f23e48d2dc947994288c666eff)
(br 56
(k 7 5 10 0x26efd1fb15109839094568611583d0cb6dd0b11f884b7484bf4ae22a573ea5c4b893bf5f63ec2b434bf52f439d9dc18aff268ff20ebbbecb641c27715839fc253153ea6f7309d277299a93b45d0d9e1ecff21c494ca7f92121dfa1fb094ed0c454ae349f52f1110e24f193ecf35289596f094651513dba13a43e52fb19279cdc7d8b8c6cf39bc9c34a1d2f2d)
(br 91
(k 7 5 9 0x10717c7c92545676dd2229383ed2b2f96e9b2d12784849e5f2d8c87ecee2a3f43ec544ba4ea6cb623531256ea2a42525508a694d8cbee5a1ec9d8fb073ee23290be17e5a4b4f903ecb52f1103ed8e2315778b18fafd07ed04505fb4993a860f1b)
(br 86
(k 8 5 14 0x839428b0fb204ca3496c50a1e0b67fa852d8c8409ec97a86cf10249572b4c1e2224d2143c2f88196817c928150c644b4409edf624e0f11ae93c8883ea851646c8dcad071422860e0d6695652d95883a56f32fbe41429383b3ca192d85a32dd2dc9c232557f9193fc2f85f9bc6cfa4b4fb0fb8794583aa3291197cbfc929de4ed2583c6c41d119486b8d9fe96954d29709e43dfe20e978d89714246cd275828279ec7f8929d4ca971055ca530788aa49691b62848552fd4b65624b110d65f1f4228c57f8ff54cc4f64ec5f1274993c4649bc458a7d96d9e21f2d1111f632c51118dbbc8ca2293bed2e49492894d16233b102414fa5f2523e8a724c7724c9e0e61)
(k 7 5 12 0x11512f1b8293a285ba49081b1c948ca5a43d091373e9ba24e9b1924825e133d92bcc24b6343d159892e13c186562b3254566f634089310f96a1d3a06112e93638d92b16392cdc2a64a2a656a17fbf456e5e4a494a1d0f2ef2f7d812f538aa04b38fa0eb4343a760e13c0d27d4b8a9cd4f3153989e53a87145a6a4aff22a1f6cf4567a7ed8e6f11)))))
(br 127
(br 155
(k 8 5 13 0x8abe50d07bb1c94142f98c8d925c949ee1a276c54149aa529dc362b431f22a60a8a8b921a54c5686d50466973150886a4e18632751f28d24e548a93d9194b96925d277ca848682ec660a853e88a8857c94c8726225ca898a8543df250c3894e2b3b23225c7b98a2b0534bf42d915a988a8fd7c9534b9d65e2b54d21c62a1456c5486a5210a690ba5e8629a46498d350e82d4c5161a948fd4560a2ff4d2c6a2a2b053e82d94d21c940d238ca61b4b2c6fd21a4358b454550f433dc449286aa142ff192a4fb11a687e87e96d432506c943889f48719222546522e7118cc352e464938a1928154bad98cc148cc354af3)
(k 8 5 12 0x1ec92a1a3548b3acbc2124397bcc4389d952ad15ab921e2a3cd05222436528296c873d81c62ad51b27989dc164a86a154a2a454a5293a8486a2b3b6ed0c7e8f312e94b76123742e5baf31f2534f93ebf63207d79a5c2c9ee0a3e4528dd2ebcc4bab4d515a3cd053ebf47c8c5829aa4f482c642945d849ba5b798426d24bcfc84b7425e4a9a884a334343be5fb655090d0b65f12e6e9aa294dd29e1b430a584a1a0e213a948490a5f2dbce7627aa6a94f90a5c34eaad01c4a9a69f41c45f3ea5c5491a2a4f616c551fcbaa582bcdb32b))
(br 92
(br 136
(k 7 5 12 0x9d1aa7d24a97c34354cb373ec364f24c4989aa96c1cfa25a41583437d8d917c408f2c18687d3ec263079fa5f192762628725b3b83d0eba4f0fa608e2426171503c85534ab4366767d83845663070f219526d52faa41f66e2b4a920a2b62a7d83a1b27)
(br 106
(k 6 5 10 0x1bb3b1f6174f27f0d68d0ea0839d662053279d4bf0505f298f309548fe93212544754684b4ecfe77)
(k 8 5 12 0xcf2531521c2e32f48cdd969296cc9c32454ca65a2a64a25b29256dd8a9298295103d07a7f3bd0430ca61b3b0e224f3b0b6cf42e1a2866b0e21c4eb15083b64692a8e30d9490d22c0eb0d2da342a30d1594a61b279d833e872796955f23c47522c7105f3a83f4944b4bf0724a8d92907f3183cecd2a982ab449c46c342948d86c1c414b624f05ac9a6760fb1d883bed1b0524227693a06530d6c9270591f65d4364e7f04660efb828f11fe1a8d49893c248cb744a54a0fe696e87f7cc544ee8222a49e6f3b7c81fe76939a6530d0920412e9fe4e4544683096ce36f9d8712c35d07f8490f4b06111a75a585d11b093fc9db305a1b04364e20f12d8e3093590724dba0e28d24e46d27928175b24311a4ece25b959ac549162344693c459c5b2499f60a11b46cee1af3)))
(br 82
(br 147
(k 8 5 12 0x10513586c246eca4326867721a8293b16c2db26524a50591cb43488b20a849f5523752d3887cd2c3f9054a6872d868648a192c1492c5429df30d152326521fdf214e3fbe61b2d27a1427f82b6636850fe10983a4d439284253a3e5290937cd2e1b071154ea1a3bcff1b9d90746c1ad094ec95b2c11e250c84c1e523c414edd949e3090fa3ee962127d50c144bcaad2e1250e530d9d90909ac36133b115a1c1483897aab0710a8aa9e87299688dc1d29094d8e0e46e570513d3c6c7256cadc5149490b2d143257c827f6155653070714ecac389e3258487d41c49a9c6c85b4082f96d2d8dcae0af3)
(br 157
(k 8 5 14 0x1f7291524ae52dd10a354858d87f3b83ed2c85468d52146a8fe7725a42a361ef902dca4e24d446c1de641c815b8949c4919e225c789749094e8520e7194addba25a98842a344b9de47070e21532332bec1c50a0716eadcf12dcadaa354b716e162d5989df4b21477bc478a7aa90a1ca6c63bd67a58549e269359c64b092862a4718393d3ec7dc1d6e0754badc539c50224ab708d95bcde208d60cdc2fc1e37051aa2367d304d220f1b3555212984d0c4ad25a1a5ed546c94896ca4a6d4e1307388f125b2924a354aaa9d25969059ec256f150d20ca7d6a86942869469070a89259ac1e121e73594d2c9483ba5e12234776ab24e2494853c483a5643d2b9a88529b152572fa19074ade70912b484be0f39696e0e4849696e2a1254b42ca56f0d)
(k 7 5 11 0x12f2d25aa911a435426cb0421e46be50e2a652d520a7d85f78886c165a3c5b2b70ba1fc3c416e565f94addba4ac548f34697d262dc2dc54cf6521033d82cac5bbbc87ab87da5681040cae7a182591de974ec95b241410aa96a8fb29b535b88ccade65f152388710e2972a5e62a4716aa1e5b09)))
(k 8 5 12 0xbf2d2c697cec456770d12e8112e4e85bacf3b86bf4428ca58c9d89740ade2a27440a5cf7112523889d9f2971b2829f281b190d24c5b8873b415fa19e275f3272424379cac275fa0492fa5d6eef11149c88c56a622b11193534b88a911a99c53a0fe43276c925a4ed2e4288593be479aae1c67735868dd2a45b92c2dc4b90a716ecec374653f93b1b242c348887f5b90b15b18a1286276dda99a4f345c9e53070fe4690512e2de57530fe0af3b38bed0a0719da741d53a25d237ebee22d5081278a17884adf30d0a795bcc1430d142977e9530713b113d8798f3435432b21a434ab070a29d60e9383e5fa86c1c7b4b8ef20e9d1dc698ad0d823641bb291b30d8382ac348693e96973888d1e27708d11aa983c45aa87)))))))
(br 73
(br 47
(br 112
(k 8 5 14 0x1215c9ff0522a45420612ff959097dbf4205f63bc7f93352e8b1f5691f12afb4287d2b442a2b370818f94d2969bbfee3333dc444c4f9408fd0b63f515a9a04f60b67e984a5882c64b74505b98927a2a42485ba2625b4864ab90fa1f4811d854a852195cdc9592b4edbb295688ad2c90bec458696e95a2bca43ecfd4a91905ba2c7d5a8142c1c285119b9118f911172f911f5ca349294b8c88cd2d72dd83bcc2b43d87b569ae3e2567d2b5de2542daa67b06f22c973ea149b8a18c87cd2464cedfa24f2b82ab60f1b)
(br 84
(k 7 5 11 0x6acc4eafd08fcdc6f6ac144bd2b6a83ab560f091aa3543a9fb2b988dd1ab4d075375ab2b8fbfc3d8b111b1120f0542bd47f9057a87e9d4ff6aa84428cead082ab516445150d619d079892546d078fc1490a1288911223058384dd5b278ab54eab9)
(br 70
(br 121
(k 6 5 8 0x5b5c9bc4345c9bdf2a70b60fad55288ca4a4ee1b4b11f9282dc7c7d82c9d722e4d514b9dc361307)
(k 8 5 14 0x4f0c10f993b561a13e22b93d47784a96df709222444ff354f98686a8e77cc365620ad51820b6a9c46320c13569a757cbfcf58f85c87d27c15117ddfc1022064eb97d83ec9eb98f824e515cc7e1a12b47e4f05256ff0ff52e3ec1928f94240d4b20b24091f4ae4b275cc15aa41482b54f50f995bfdfa212f50fba58a5c7d2773ae622671723f59e23eff2e45c9d62221477cacb4c7c6a8d59abee124449dcac9a85cb06bf1f1721f66afb86cbc869722154a2b4fd1445c9d6621d41b3277cc16563546ac448c9aaa5061938614ee0a4dc2dc9ceaf90b6c18f83a9117abf5df1b1aa678429034b58c8fc660a25c4650b0d3554a54c6088142c343ab5612212857a844662fb0fb3b2a2145825464a4c4d9828754ac8c8eac127d2c4b55a458199d4ce0ad3a96c3a8751f6576327c9d7307))
(k 7 5 9 0x20424ef9489d4868817f8c97acdc4b9026791926a436c6f93a87509e4592e7d848657ac1c3e8d53a8c9192d5256123242128132c45eafb12e46cd5528d90c26c9052c9f5ea20b2b10216cea4ad11a2c5496a0a888459f4b19372192b2d9d62ad55c8237157c91588ab4838ea4554a08f9d5f3150eb115cb5472ef))))
(br 127
(k 8 5 14 0x30c34dd13a6eb9c5c8b9415ced50ea0b2756a87cd0c1d60a6956a348a92756b8414ce7348791228d3b86104d3c90ae10658faa48d0f2b91aa798f98da44de0b93a88d11ae73494d162167acac8a8b96ea1743085414a24650b6edcc3557252854c54de246174b21a6ea2a1d442a2af92532f0f94ce3f2534882a94214a98cb75e63e48a922a96a915164f50b27aa45fa0e4a90a6810ad8aae62337339190ea52be43dc447cb5432a3646898be4dd48bf4b6a7)
(br 147
(br 83
(k 7 5 11 0x850b6e10a9828ba153059688120b1b0c982b55fa242c94a61a910ca3c8105a1cb491a6a34deb910a3cd053788da1afd098c150da8a366e25b29034bf4ad32cddc212d436a26f5cbe49695a3c51a1bc85a23372224a437c465a4a4469a4a9d160a2347786c1c889538290554c549b846c160ef35c9446a8750ce124d52d9650aa5)
(k 8 5 13 0x384650e18d8a26f0a8b84de789fc1d6365292d445720c2571f6379fcfad525a3e4b620a3e62a595cab47e8750ce3a8a6c14feb9608c11fa1fa759ba44102fd1028d33a541032d6a897a6e674c4fb4aae44e97246cfb3f8b9459f60e1c2850b67cab41d60a415f220a811f6758a81d66e37be5aab90fb459f5de5322a23582152b96a8a50a69d50d45572ad14ad514a4881bef6b927b063e12ed52b4568fd488d53e9346095a52c943e55a3ea560e0977e8973e94a3e572d5779ac5c94a7e86aa9447c92c1e0ab92451a0812460efd708911de3251f7c83260f4b3ec8fca54ad522a455724890529515245ce21aa52460e245f6c13f833a3456b843546aa447749084a74d552c94468c106784b5692fb122295aa56bbd2e77))
(k 8 5 13 0x528675c83aae4b6384b92230d8588a9aab98d886952b93d4428b97c9fb1b9b8b90e786885ae4b2750751ed53291fae195a9c3f61a0ca858890d6e83fae58247cfd172a98a8e10759b9ba9110a9513a1bd2a6e91b3f5ea2ba4de2b290df1b709f45488d6083aaa4469f5aab98394324a7a91a244ad5491b236f970c1c3c5f20f327ae5821baad1aafb5486eaa5c31f358a5ae45cbe4a501adab09489053743aab4d55caa408546c34f548bf44091109e2d888c1498c95730756b854e3d41652e8d14a0bb1f5c8650f27d494a50651763eb96a9fc0d2654bb84ee1dc8112e299f441e0a88ae45386516c839f26e94dc24886525c4594cfa8512182a22d512e2963e849370eea58383ea14358de8b15a41c7acbcfa978888ddf3b))))
(br 121
(br 53
(br 107
(k 8 5 12 0x41c25cfd90a0e57e4b0517259eb24a507378ad26b294bc34709094687121c939e441692436328d56825e37054a9094644699e1252582c6c5051a234de2b4c21c446ab52f0d34cb42e42e6ba61172304df2710211ab960843919a434869388f12773549d2a48d27465725b82823582ac88d464469849a6f08d3889d9228d14d8ca95725b86c7c408b945813d1ac112a86c1c2363e10556a5b292770d839a4de4b470ae42565a232c147ede6119f272d91949c2364b099181a61a46cf67d0a9929254a9952f11)
(k 8 5 12 0x5f0bf2f49c309ba2f92b3764e6f07149d4a153251021c67a24f1946b6492c457221cf11b31910f2b84c8c5742bb0da9c1652235f21aa8d16e434925249538cec91838ab72d9fa1c21e5a6aaa61249449652a11452353b92c45c206f53c142b4b625b19416f3451f225af96c8e188a74b695a285ba244489bc15b439fa5e5b291494947f41542d593c1c6a8e221a92be416d6e3885b43c14c23e4dd11a389f5e24155229443e327891943a342d8c2434afc14436a30f0f9a8bc51a25252c151154ced721c4872a5c227482a948891a19d16b90d91f28b5cd042e4a182a4448905529296e8b914a2560e91af96c3e5ba888505f3055c8d51bb191820ff614f6bf05489be4f1f))
(br 61
(k 8 5 12 0x852a41853ae121a42830a05c25f0d98c8de0a93494b1f4466e0f12574ba987f87195d2e7aa502a60f1191a1e124941032b96c2447cc223edd4b4969850b1926e15b1f2f88fc960f1170a9c18b378692148e121030912b052326a92b4f4cf8dbf692414d51fe84b1483892cf612e1292356422133f929378cbf54220ead46c3066a8cbc4378a6a2e6e1fcc51a9291a438ab4c207daeb14516be7f9ec14379299a98a54c37a9ca6aa7378cc363e29a6aa32fd0fd0b27f6ac14378b1328fd3c9352c63233c9752e530d10a21a6919e7d142234bc265a25281103430650c25347942d14de12b453fcb71f13d12ac13792f1b18a466528dc8c0be5b408cf29a3e92d27efd34b143c8c5a6b850a3fd5b4bcde22d7)
(k 8 5 11 0x21a710faa95142e4d548d5254e97091422a45490b3f0a192d2e1ee109ba44dd508d54dc4253a6a9c44b522194558cb74fa44573271195c8b9708245421ab2721b4b3ec2440b84829b24ee1ab92997c8386ea0ee12e4a6244285225cc1e4e3fc86b74244b929c1e96374889ff0d23262dce6e3146ed0c3ca8449d05a1a947c86cd0c2fc7e0a0a692aa622b917246525a1c2646a70429facf0ba83b14be2843aa0ead05519832883073791141cb67120aa7a192728446e4a5c91b4649da5f0d3896c2860a888889f4718c88586cdc888ca43451389421c5432dc1ca6d7)))
(br 145
(br 53
(br 33
(k 7 5 10 0x20447e0ac1354415de1e31b455aa22aa75bcec548b74091f11ab7788e711a7711a3ba942f89a7e9f5ab0908abbd1b4083f502a712e315030721cf6234185111f94a8120a20f291e2308fc53c15025f5bbd42a43c60a8d5388d22245676a98f84951b1f276789ba3762aef6082060a3762aef08d88aa5aab910246cc57a8c54b91b205190954bb162247c8fab33d60881152f1568a9c1440c4448aa5aad7)
(br 41
(k 8 5 12 0x2343e8b96c9eb0503bb55ba3158223e839c4839aa67b748393cfa2748d953071023c5161de8b0dd45ca4fab77a911454fb212d514e3ed1a46dde5b5ccec838dd3ed5a1e283c244089d7ebd4ce0ef23f09609fb150ef42582f12da1c8c96e6a919a190504d3eadcfd0b794b7419d22c11ce0ee8ab752220a555cb55f64153b3d46ca2248b048290544572d57789d25a7d0c18488d355fa91109276220fa7194bd4204409c438a1dea46c710cec148dc60f2723623449d1b28a041651af1568778e2f16088db042e45c945de81075888b98288fbc6128d6a8305e2445aa8d1826aa041a60a3053b2de2c9ed7)
(k 8 5 12 0xb9222f51522e4a96cc1484892a9482ae5b241c67bf5eb6306ac1e1220e7b7aa5c6c8812a4f1848e711aad5c8fd2347e8b73f62a78a05ea15af12123f5eb150b93d5e28d1aa235e2912d8849ea48ca484b541f5eaef4b97c528ef5c88dbc51a50d1b3c52241d1b115a1a36ad1073e8a952829e13115cb551614aef1eb1b0e2414f58d848c25ab074bcec22c45bd56e0d952c66863c41eb4d40c543bb04fd11a39cfa1dce7488918288b58e2ad57d8a91ba46896c15116aae48a9aaa57781f652364a097d02f51aa3551a1c43ba34a0a5c29d1a5b1d88b2aa943d4e23d692305023d4c1948339dc6e8f97ea85aa9183c9c608969c5aa2e45f304569c4123058db1502414445096ac9c1ab0997a36f1468ad25e84a744460a1edeb1b1093bcee234939de7d88b552ed7)))
(br 61
(k 8 5 12 0x92c7cbe3c4a782adca914e430a7828629443898afb20e42a9ec60a96aa9453a041ddaa62a44428c53546ebf42ac1d160776a9d522532f8429e211162c54f14e94d0f090a618aa782840b147ec947ebec5b9522a4a2a7b191b0a75bbc46e861288a782883b24d96291b7ea0440862a060a532f8309e24e94d0ef5286538fa50c814464a4449287d2375d88bd496a124b41e64af5ae956161094e96c6a9052da4413b09969ea2327d88a5c30a962743aa44b6533886488ab263653622f507118430a2aad15a456227d40c158ad7)
(br 83
(k 7 5 10 0x8dbf44155307082c1ce220b073f4d32d2847c9fa6a8d50bf271aaa98388d494fd41c9698a7143c2411b3b428ca214651d466a524a2a65a0e3150be3c49dc54b71f364415522771f8ac455a0e21d663116aae41275be76691956e18a690d2f10fd88994234d231484bf4be3f45bca4cb55428b7222ef0812fb14e2f5)
(k 8 5 12 0x22a5b45b96fbfc54e27d04e9c4faf52aa315ea13a2049d7a9c5facf1aa4548abf5ea1ced584b746ca226e9aab925a6a864862996225b927454324a31b7e9f5ea1278ac44d9086d55cbbc3165a508a11ba54871142dd0e24a5bb532a9f6120ca438b126e54c44584a958b76aa7d24e49c7232884a53274e9c5ea0eaa925b2735573072aa315ea10a3266e817e87e945aa08ac6c56464d3636fd3ebd46aae5de1221c652215ab091621942a4caa1428550e46538bd438ae60e3d4355731b0fa2a47d7a95a6ac1c865f))))
(br 153
(br 41
(br 61
(k 7 5 10 0x20a7d29c7f1117d8fef50e12d84f0d53aa4488bd4628c2e17d97c6aab69586ac144ec463e27486bf438b55f6445ea0b68508f96cfd30a75c2870859292512271384b63644e909429fa0c2fd6a8c93544297442ab5ce8707ea04c216d0a4145b216866902da166e47c2b60b11a5b854eff)
(k 8 5 14 0x810869fe8549c70a367fc7cb63fc7fc7dce3c40f13ac951a7ebfc2151b279bbe4428f540825a142e90242dc4ca3f4d22dd0d173271ce8fbfceadd1097c8d578a1e3f4172f987c6e7616c82cde4eef1aa192650a921a853ebf59e2764a5c2b726a275c2fd0b9868739732984b55bafb0d54089bc9c8daa45084dccb117da159ed71aa77843c64ef708d51aa877891f23ee7939054348d9aad724a9588d2750d8f895a1d72213296bbc4245f61231f73848c7c2463ee710584becff2760816f1f21eef7887d54cec2dc47d22d51390d47ebe355292530b435f623f0973c9dba6b))
(k 8 5 12 0x3542132526e9ac45cea7040888ab4ea9797b5c214b6444a71113aab484a22d56bd0c4a5ea223377082ca96ee2a488888c958a153113f663052948f856d2c2b64b3788b85fe0ff2e870924d5309350e2949bb848890d1c3119bbfc2d8691fa619ba1c629e224430a1c308a5c44fa48d34488d9324c305385ff1f3b9ec1aa3d62278b9d4e0c18491bb3a5c236f16093b5b9ab0f7785bc150f2a4212f17385cb54495aaf187a1c16f09738435aaa5182529096abc61f3b8f84a632868756087d6a9114bc94a921d622c1222d58da5dae6b))
(br 69
(br 125
(k 7 5 10 0x2970548934b91ae388949c572172a9214ca510a97e870ca4fd04d32c450acf0428a938c1c4ecdd0e09a568693893c3549a856b9ec2e535aaa4e15293c1c6ac349d9aa2775f83c2652dd1ba4141c60e3550a3bd29889f61235434cec77ab482a224ed9e0fd9d9f4a2716b8889c41fc714fcb794881102d7889f5ea51c82a22ad05188b557315)
(k 8 5 13 0xe2b921454dba489210cf0eadd429298a9c5c25ccec1d471839058ab5c3ea1a1c4d95c8a72e446dc229d075c944dd939111b2b91231f7f907285af4b15a0ff70a144964e3846aa350af910b2790a21b5593b742746aa45920d709222ff1fe4eb84b9aac554e1c28520a88911a5c9c85b742b50b17270c9eab15778dd1aa356ba1c2a142a1ca49722f2b92886aa44851470f27222374848ca85111252e153c550e374f51296eb84708e188d2e4f558391f056cf6964f27aafa9a850e25cc1c222fd23685122d5538811055a25ad507588ab573156b96c24f1515b115c8a3bd425f0d38838c568eb98382a4ba349727d02a622429d62aad6b8dd085888fd10b11456aaff3d43a8716a92724f157793b08d9fc9e0eb91fa4ea2205e51082ad0ea1c5aab98ab5cb737))
(br 61
(k 8 5 13 0x852a63e41c88a0e7f7d862a146293186c54b6414214ca2a64b117a8614541fa612da75c2870c208792b9d8a24ac5109628109d4e291384b620a61214888fe10cc23f488a743e58a8523e9bc54b68711121d0a0e3112db854eff03abf522218355fa9ba454227b090fe4dd3d48c163e464968fafb20a8ccdc4091956c942d9c44084dd42818cd749e47d2d1c246e6a508d5236e196bf447daa1433748898d2c3855b1f4082aa042d9231f1e86a8d583a44e3051024b592f53082dc6c7126ea28a4d346ac161270c7c3e9093895a091849c5ab2d13a1f4949c69213740b25faf58a8f542484a4a4646ac254e7f10522afd408fd24a56cddfe16e36e1428fb0b715184929f61747f8a856c9416d5b3730a04348d5af9254148db855f379f625aa696d159ba1622d7)
(k 8 5 11 0x1cf1b1ea739fc36502275c2375721a4c9384b90715cdbcc23748d54830a040b67140b847092a3ecd53fae47d83f9c4709bb1f4acde7d0dd2e5821ddaa918acec609351aaa90ff157d886b041d53a2b5723f5aa18355a083fae4f586c54b68711fbd90747cfe173050d25c88770d547082aca52228c1c435222b4fd103077085594b74b60914093c608876e86aa1addac8ac4a894c54a2212e120f296e96df62e45ca231b0918fbe48f84a63ed586b75cf27))))))))
(br 83
(br 107
(br 106
(br 145
(k 8 5 12 0x54d3431c7c2365a2844b97a8d9288d1ee7e1ec3d86f31a96524a4d0c44d44b68d8f89120c3190a5e85ca169a0de6925e4a224aca8a78a635fbf99c4b86f0da448fd074377c144287b24f2f25a54c944292d0e2969b506ef4b8c947d310f73d0efa2af5124f45c8b982ad25d0f620d0a2f4215725b37cb51b110f63c4b64e846cb52e08d5487b4bcb6621ed2b9f8418bd4e816d3535e2d1b2504688d379ad7b2b9784e9ec44aa4a88512985f3d86f29aa931a363f09)
(br 65
(k 8 5 11 0x7e891fe1fe97154140da37d0e172d04b8f71b7e90b82a84aa8a090c3d9767a152a19689ba5c509ec20b153d93b58d0e897e827a247b46c441124b9d55327b3b8888912d98913118583788522410d136397bf41c6760daa9282968ce9798a2b118dbbc4692e4547b12f2f0f705212f39683dc15421b48a974988f67788d97cb44567a4f66f6388c941728a9be3642446d065e53c4d54b2f14f8d88d97d4e5a0eb1b1124292f5388814a8590bfc2c6892c6c97ecbe770d)
(br 121
(k 6 5 8 0x11f16d97891a6bf44282169b1f449210ff34c952f0512f4b846cbc4bd0513b2d4baf64b0910a18423e7f3da151214b9aca54a15f3fd6c44a141aebe2365e4250b2d10a4492d84af52f0d)
(br 49
(k 8 5 12 0x45cdc9bc6c4dc5b469b44391f9b91f939e2a523e7e9278890d15f98c4682425e23f48fc34869fa49eb7119ba242f5317e921252bd14f94cb61a26f5b08655058aa65b251418dcc6222f496a1b2f84a5c09bcc5122b24ee63354bc6dfa25a3c4f73123624f4d8fa247f92d37869246429782895a5c42e6224a7f4bd2f2d089a6c7e1212f219bc97a5a11a6938840af44687184cb64a97141ae8751ecaea0a26f1b9da25fa414226bb419e8a107b26a365b31888979377f8ff103114b6624b5de8b14a3f47ecec52cb4ca1fb110f72d38a5c36937525fa26b3d10e57cea21e76fd2be82bbe2244452d04a8a9a6d8f89495b43c14829a4afc257a8903890e5a292fd34a462b43)
(k 7 5 10 0x17a75088a06623317a6d17a0ef389a4bd17b3f198206224264aff43c54456160b75f98822b372dd7cde044c566f117f8888fd4d10938c563e7b17a409119f92d0877ea849388726f3f54c466217afd08192c244392fadc342052e152879bc448620478a3425ea54b90cd733)))))
(br 61
(br 136
(k 8 5 12 0x29a25f1b4b8891126737a0ca69634852e3849a84342d6e3e4b5450ff8ca6e978dbcc08c924df4f868e11fe5520e7e4348a9a47fc2c2b363a2a5b1928a968ad4b46f98b866f031310a1a2c6450cb498c6c4bc7e2f4de2626f7ecdcca25c8dc7c8f91b4b9fc1263625cad04be63499bbf4d223438a5caa6f408f311246a0c4c62a0b745145aec563f5f1fa24b45818e128aad3f62b37102799093248293f7ec645690962c94aa2b44dd02fd15a7ed84d2977fd0c40c44c5462a1417b2f37a5cca0e12f65e3f21217ae1979bc235123862a2350a6717a0e32f37a5d0323)
(br 126
(k 6 5 11 0x9b99c8a86f418815a414e5e6f9b885d3e36425197fd0ca0905216423fd211094865e11a64cbe5b0d07f212425191f87534cbd7a4652d50da52e46d190fe971098c8bd86a169af3)
(k 8 5 13 0x6f14b0307f5291af112fa4bd414240cf6321a49ec64a19ea533f8f548c8346c143094d42838c55e23fc8f8b68d828f111a0868540c164643450e32169469e5439890b25cd3052422044b898da60aff8cb8496a167091f12e1c5e225ed2ffa1ca606ad29a29b37969257f91f14123f29a1c0de217c4289ea9b194a606a50948ac9e66f1981846a948c846c650b4d8f8b429a6d3f91a1128d16bc46294d0ada8ca44694aa6cf63e26e55294a0d664a1c4234bea51458fc8c42d36328182846a14a488d78a5a9711a4b52e1354ba74f197c8c2f52da192d2f69a91c649192f3fd2f2b8491f1358f9fc25f2b5e8f12163e6707f0c62acbd7a1fc2757a4d6b72f96a5c44a523251a4b48fa5a1fe564f48d97a16322b31f17b699aa94378fe53c56633378191913d8ca9446c257a2a7372b25149ba9632858fd361af3)))
(br 121
(k 8 5 12 0x1e282c7c2a63f11046c14fd1222f65e46c34de710fd90a0c2348b8f8f11022065e8b1224291133a0e1b4d18b464d620c41a14fe23446a044086d2051abd0694091a7111946a2c86937222434d2714090d58a0dfe0c6fd08b5e85ed35fb1904098c6b5e8e21e3251e2968f1206334d42c24325fa2c48d968811025522c6b06935a157b0d97a5c458bd928b1106718191f25303789251026b2be4589dc7c8fc66ee5f26a8f94d2141c6be9bc7e328d8292524a1acc29bc7c25e32bd13b40d2e11a6127681a5cd63c49bc0d2f419c422e3e1a6b29093d0479ecbc46a2c97a0c4de0622e3f4d8ca161aa508322435a5d1a13b2b1625352d4689d5ec965e3c51110346c1470a224d48d829ae3f23)
(br 126
(k 8 5 12 0x11b3fcea1fe3340a241a502488ff19445a04e211a2357aff21224f1946cb288a04a08ca2a28a9a502714b911124849153493188a044b9223fe56714498c21e2221311222ff46881a08850d238a048887acbd114088d1097aa22813898d2e46d2717a7517a222bd38a045ea222494d212bd26f114083d4a0c452eff4dc6497a2f492425034d3898d13332362065e2764ee82ff11140cbe8625e8d897c6e223d4a8911277438a9a4e2814b90d10d40cbc536761561b1119240881a691af529a22c8115622672151283)
(k 8 5 11 0x14d08d9a82e62b2f204496068da6bc4a097a25eb9a6a061a4348fe892343fa95070d2324648d5286f4ba4611aff4584667aff14a8d41c142e51a4b8978183390c77c6c971728d918439a4448ef0ff85a1e865310e2f91b1d5ff034588dd352d0d21a5130d08cc15fe91a35071109788897868235199f86f8ddcc46a5e0620a2045c9e28d92cfc1e3054685ca36231f0968a2c95031170cbe46217151e21d48d2161a25c4bc36233322a16c9746c0d16ad)))))
(br 121
(br 127
(br 110
(k 8 5 13 0x22ed523ea52a4b90a58f96547e2f2909719725a093b8dbf45891f12d125c88f9fe530d1162949bac441cf52607530a9497ae43a9a493a9a2e8a51a50abd0ea43875214871628b52b2c2152e2c64a56442d154d9bc0c2f50a214ea2052610b374589322dc218441892c0cf69727a8b04bd448e85528810d2a548966862526114a8515142af44287b1d69b03868812a2a2a142948610a535ac5cd0d17371457095b3d88b2a27ba98e11c285a0a1c2e4e1a085c9bc9bd465e10ee11264dd0aa53dd363f19)
(br 82
(k 8 5 12 0x12113a4d49d6ac244f6124d542a1c14365299a88b24c27b5f319268d29a2366a9e88d9b9ee0b1f1295348fa745c9038491b2e63e8d7887126a40d1fa19ec19c87789215c9032774d2074384a360b250859e88b34885116bd11649cf4319264f42152622d9647a183898c938fa348f9454dc47cc238cd51a26e8510a819e8819d49bc7e9a7b8288d2f4cb0691851a2e9270c30565845b84695ed0c3387b20c82cdd2617ae1aa882c0c25cc6bd19628a7b81d3686590ba9ea864b1912b4b9350854bcae9620a42c7d3b10a4166f51909030c49c6072f044c0d0997d365210c8322e4b906552f48f93781840cbd7b4d26a0b22490c82a4c831d88b5ea16330d)
(br 75
(k 8 5 13 0x282fd25309414849217ea864322e1ed435b21250a444466e2233750846bc53708b4687b569c6863c5091fa0fcc608138c24b23c6f74320a2427f3f4f6a1ad854a9b3770c942f65e364bd0d92f6d259958710adb18ad3f4e35524ae109a9c67a10cbd7e893568d940eb610abd708fd48966861068550c648c91607594cbe064a46488938cce222333d1432911a22ca1aa6838890e6e19e5614192d0c508813288138c443d8d50cebd4484657b2f1aa5f408219c51a632224de9624b4381a0eb6124469c48312b90d34b49218cc0d230d)
(k 8 5 12 0x18a26f190ca853c892a34c345107092062149bc9622494ad21e3ee1111868d59b869206f117b1f25e819aa1c4f70d37881c3506444f111186d2c7e88fbc5aa4898c356124ac8fa070d222fd3490d415226f085207251033890b0d34a0cfe484888852cc942764a888bd82c7c2f4a5c44c22e438c150b0d33843481c7cd946d1486c2435676436127f10911b1192819d1b058f8a8c7d112361ab90b28f92186a469a89))))
(br 92
(br 143
(k 8 5 10 0x9d1ba7ca443393b43854486f937a3448d221c44f46893a2493922810863e4ce6ca34de1b26f05dad97381cdc4ed4f2e89dcdc82c8ce2434398c9d8f9bd8ce2142e86b42a94dd232708a59399ebe19ca28e18193cb997e6e434339ab0508d82a1b0721add043a6f0da897b20a5351a6793be4de930ce48c67a185129449493d7df247145a19059dc8cd64ec868674688109a75215f247232a1cdc9e38470b74708f98291c3392557df241519206e1919acbe8b)
(k 8 5 10 0xdd0e19d8932368bb9c94425265908dbe64a0e211a8558df325af9aca581c64b3baf9371f3118cc346c955939114ec83c9c9e20a9311949ca4849f26ed5424b63939ac94892a36763e6230d12b22f254991720d43239113592908dd451b3b25251687118690e9e6f01bd274d4ae1248449c65ba1f3030f98188329a3e5e248c7e2349337e2e1343928a51a483a2c4a54b0307ca8256e424f9d890a824f40e868d4661b2f))
(br 112
(k 8 5 13 0xad0f9a78a53e63f2d02b52a1a42fa4c34a1d0b454860edd12796945838bd314a128247ca7d169a21c62d3e5b038c9fa25c5692e7b23e96d4e233711aaca461ee9a49462d360e25e4f69725848c51238cb7430cb5f241c9e91f22d5a7b1199e86962a362225e25d3347e8a3aa7add13d8ca1225e232da9862c1c5098a53429af943c7e071909ea4c419bd1a0c529f3dc49bd1f3dc466e2134d212f925e7cab4978f9a78a508b56be63f2d11fa28bfa9a49d4442d15f2dd94a044443daf49ab760e24f092865649c0d6ad81be63e9d)
(br 132
(br 67
(k 5 5 9 0x8bdcc8e45c46d2cbe0e28d25686b548689d46835c9dab07040e872d83a563147f93be4df4f)
(br 82
(k 8 5 13 0x9d8d5499175f19238d2c1ac8da6835b566a53ca1a4e710be50d212749a8d9689ecd656534f18c9293c46a8690ce831aa9310a6b469031ace38b035c0d2d388fc78a864a1ad2d206754ec968b0cb6763f125359262c53d4294f56ca2cecbe1e3032e33ba1a3465a7a4b51a1ac4bb2d2d38cd46589712ecba68a9d6465d34a694d40cf50b1986cbc1947b96897959291172f1e35f07c31a5e4a1ec96a8a78c64af8bd4b4f197c949292d3643550685a7d548e4cc8184bcbc949ab2796c1c1c6a678c643c6be484d2274e20e2830859989dc1e4f5faac94d64b496ca4f15092d2b7330bf1720f3b05518e96258d5038b265b439d9032fcbc3588545de2215034195922d3b4a44291647a5d3e1a7f)
(k 7 5 10 0x284829aa8906b0d6fd97a5c3593af902350b2312e4e86f2169b436a89d28649b54a6865c9d3a811aa4ea365b0719278c642349791a6f2328529b4b8389abc5f21d43fcb4499023248127a8d96a065f06a8e2c920438a365aa5ced2f0d)))
(k 8 5 12 0xf10d5a092b8d831682811931b8cbf44b8978c92d29e50b560e5346f354898fc1450cb78392b8d854e5e972076706f40c96a068d1434ba4e9a1fd0e6b26e25e5aa18c8d50d5a6c144994381881d342169a43b742e9aa633f893339bc22cbe17cd531cde3ef911f9aa4a494fe8185350b1f4a41fd0af9828d53749b88582a240971fd0daac925a546a60d2b76eca430857c7647ea2854686125c929224b906853fbe61a15335a3e812868fca43fa3f0310692bc48c91f9a91f0ee5a4dd4592853cba0d68142cb497c9606f90e2a98429b228a5f659455bc651a0cf3724a8d13792cb5f248446c951f78c164ea5)))))
(br 86
(br 112
(br 127
(k 7 5 11 0x2144866e1f254a96438fccc7c8554686e9552f03087a291fa59110409ee0b1f998409ec1ec978cb76068b0aa45c4292f1112e0ea25e4f196ec0c8e2748540c97206f962a0c7c88595595c944bc445492192c7cce4ac8b12b7e95547c446ab63929a4f625c85bf44dd2f1112585be44949ba148599cf640c34a14a9aca929849ba8a5163e6707ba5a2dba4dc914bc668693)
(br 143
(k 7 5 10 0x1ec949bb43097ae5294d449d15bb07102234853d92920e91ae52192c445952640c34a4cc24589da3430d4c8b919514fc8cd160e18452eea4597cf614b92a4c339172305b073652423aa3527075cc149aa0a2e65a4dc5a5721be0e9393955535292522e4a9a74a9a5355a189d97cb606f9)
(k 8 5 14 0x4ed2f2628109316cdf0b20e9d2624dd264d52555c419df3b91837cdc3bd0f2d1514954f37ca44a44996cdf2785be4216936489ba4c3aa15f212b7cd0c30c1d253488b25af91233e67e53e5690c9422c5169a9398c1d73052aa4c537839271bab9a19432aa376a614394a4707a2a04415f213f49d0dbab929a4a6aa10cf9a1894d54515299fd0d26470a29bc8540b16921432869343c2e5b1924a14c8320e85a4e6e0a620e8330b253a4949290e214f6314498e4bf190358be8d05f93a4cc269408a586999aa41de8b5488b2fc8c4bd4598c1d73110813da0e4b44189bc6486811f29d3790729a4a65a1f2871f2dd087219bc4dcc21ed1624e612de9a8397d020fd071f26ed0d73199f896b765f03)))
(br 92
(br 73
(k 8 5 12 0x1848da5e82a048292f20a29b051699ceaa902c9d4164ead5868a906986b662224b4b06b8f911a98ffa5a566782a349891f6a86f125978753784edb3112fa361a2343ad0c9d8752d9531f1272dbbc24a8724b27b888726327959bc1d6621bd194697e0b07047dfe470610c2ff239d632dd03abfd160873fe8686ca41ff1b34c163244449c93cacd305252237053ab555211688b548290528c9ddf1514f2482494f948ff43a0a694288ad4d055a44392f2fd450249c1d64e6f0ea429fe8b85849e3f0554424a5110492a325f78847cbf0da89d51a20b190694ed0a23e19d65546866f93cb410a6fa6c55def9)
(k 8 5 12 0x1f21c5aa40a444be062228d84323f053397e4641449e572d10d24e9192f81c95e27525a4ce1b517ca343be864862223ef1918455ff0b13182be6060eb432662228a94e86ef0f940dff0b0ef3a8e215238c4666d543879093bbe2b230da3892d85c0c389033bcff8585fc42e1b3323d45f2854092f25aef3fc3fca60ee5909a2fa14415513b90df33308788a0a2323ac360e3c5057cc0c19c9dc7c7c92782965de40d3f0871f2fc8d1a8b21642cde4642070da58d57f9b51610d3889e1b6228b40905152d53e49d4390521a1750e16c4f3abe51a83))
(br 127
(br 67
(k 7 5 12 0xfd02ea44de3492520b7536d0c22b0d488868c58ad0c819f27929a0c3c8d22a4712064a4f98fa564a7b0f93f4a63552610a6c9aa49ad63e63e531f281b2ca28658c945a68659889fc0cda4a4fd103196e9030866d17442d7df2193315162b43239112165340c494d54691f5497dce8b)
(k 8 5 14 0x829ec41a3495915888a20dd3e6869ba14a99482997c909066d242a1cfc20446ea6858c88dd4d531582a4c548a620d1a102610539ba346a85f7e8fd355374860aa924a445fa4ae0b3f023953298cb742060a50c4a9030b94893a174b20b5324f4354c542166e5a4a1c9c3994be5266712582a060eafd1528cc6d371fa3e6321d482c86623f48d86cac44492a344462e0ea452a65319b187b1054690e6f43498851923f1aa464db5501f9547e8497c91ceb310d5238e21c64a0773ab24ab0d41a5c4a5f2628973e51a22f0d41482c84107156a8832365f22b1f82aa42365f25e0b1911546d532923294be52691))
(k 7 5 9 0x5f5bca4949073c422e0646d26812f878a4d2f0520a86854c55ba2530506f5497c3ba5d26d510e0b66f468259dc234b71f4585ba530511a5bcb6060e478a1c974186f23686bf48d05b438f122ad582bbd26f9))))
(br 100
(br 106
(br 134
(k 8 5 13 0x4d446cbc739fc9789347e6a25e714684bd1541d0c419c4ff3b09dc7e664ed1122331a58b1d2c94d3e161cf3125a1fe766125a23e58ebe7f9dc5686b912f12f3fca6622a67f2569787fa9a441bce222c913fd0e2a0eeac91a4bc94954e3350b8cb53b3fd0c499177382db432aca65a083389fc4a6b32f9da452f09098a225363f4b23f150ae9132ba0a6284829491a0c7e2a63a184c62b432424c5214bc45060634bd6c9e89ba42fd263434bc44ae834d74a613d30d76871f99bfc4be5a094d2d732f88865931296b988a2e662aa9b8aca6f3165a22ff47c116a50b988a2696222ff4b82463e6f299fc2bb31296b9888451f2878fcccc64d51109999c8e1a4b62235f46c7c4f488a25722344491b1f489bc858de0cb2f9d51a53c17cea8d5c8279b43f52cbd2727)
(br 143
(k 7 5 12 0x4143fc541027f4ec250e29b15489094ec4492228b1146bfc5292220b4d1354ec568a21cd25b1155ca122e4b27f31d0c234b93193b3581e28498d4aff3d87f0b684d5c3f9ec1f27f7f8549fc93be6125302ecf4a59fe0a515358885351a4d8490d0f3305d488f9444a6c251a20484a36772311a4b444a22ef12788a357226b15528a52a449d532d0720a598d349a2a527aaa361293)
(k 8 5 12 0x32c49a5c32c52c6d265f1260a58a92784a4d960bf093dcfc7c9155c8cb1fa9384cbc419ce0f61bc874365bfc8290549896c16623e54a1237c913050894b64f115cbbc16c4b843c9cb6ef08d0fd234b6919388d849bd26115419270901d51a5b49ae4b21fd232473529a959294bc46a4e765364648c3f92f3baa84a65a2a50e6f2224b92d2a32f8a9fe870935896aa47b11197c8c828898892e14a69164fe1ad1a445528314a25b095491112249e127546a4e6307)))
(br 126
(k 8 5 11 0x126ef1bc8d89712f2d33b147ca7665c347c87b4388d2772f3e4968719d8714be66970f993a1e1b0922a454ca5051112f48e2a81629072171527a11235a4cbf118d93b0ce8d067a0a444ecde22b414894f1153dcbcbe1ef069314ba091125e9dd052e13b4bd043da1e9b3386bd420d23359434b6564451512f8acac45567409642c72149cdf439bb844452e7c9111c41ed0f378c87b3e45ea5e56116f92221a65e95a2452e6e7b298693d4409c4889557a88138a24f91110914492e6786a2c484d22570d7a9ee6625ca0c343e4d2089308894b9a61b1112b4b89762833a247b86bd506ff)
(br 101
(k 8 5 12 0x47c9d8a5a4d032f894d54934bc349e93a1032ea065a4bd611023e4c74d07a4b865a68973a9c61a2f47c8f982a043d8da5e9618fbc488a6a73a747cac24ec9120435a69070e78aa2ce30d43c245e90b18d3a25b1b7ca0a24f430c640d1b4d10e21cca7108da6891194e32f86a94a6846a4c8ac0e7e1292fc0c46a4e5e3c4999114565f1b266246161355329358939e440d174693d41481c5c81cbe4e1b4469225d85a0446ec220446c6e9af198817d1a93276319fc17d262451185893266ada2e4f2f86bd429452911989a4a08f99b8a6be6331511a488a50b345308a514a8d9395d10e489c62b0da1884d0c5e8f9a6c644a5275ea9a25440a2e330522a49c8d24f4d98bd4a0931262913794d122244e22f51b2fa589129a8ca868b9bc3606ff)
(k 8 5 11 0xa1a74828a94167a0c28925e1a1533322a82d0c82c641568626f4381c350eff11f59c8d5487f98e1610e8d62bd47aa6e3d57a0f29e8819534d4a9747aa35fe21c98c553ae112d0ff0386a0a08da6c349d0819fd3a40e1a8784862c3529152629244998a235525f0536a70540d45ea254a59297aaf446a528282fd362a810838891f03fa1e22758aa75c22055121a5450309102e109121e1a40c70a35026b1024688135881a448882e65f29446867517237929a79092831514b299792f1be5b3b86a0ce307))))
(br 149
(br 106
(br 127
(k 8 5 13 0x414528f19a8cf1f0891fb0521cf65314b4d63e415ce438bd2852e11c9129b1f044c3522e70d2244433796c2852297a198c5286e415372f88da147b0f67c9bcb641454a1c319097e8634ba0443453448532a50e21a8946e0a6f4881ecd2f1046c1498c34d35914b4ee622260ab9143829272966998c248d8235e37398be418c9211c491ecd2973a84ba04448895c9bc54b0629aa9297278f9270d2cb869d4bd27e98a9a12297318929319e9a5527ec14ce930fd2d90921282c847c89782a86ca25e7683)
(br 92
(k 7 5 10 0x12f7387c96e4e2a6468d21c39c2da1d223bc77ccc215f26f042d0e1ae705f8292f8486f10b0954c8d1a6b03594386a350a214de8311a25b27858670a994a76dd8a88a81eca492cbd52dd24e85cb61239c9e91b311ce1d64f1f1522349ea264e6f075438750b72737bbca085b0b26f9397e0a2ae234d26f2964ed270e7a8d34909a51b1f27685cbe1a93)
(k 8 5 11 0x4163f3305b4385b448714b8ef0b71f9998c8da960c65b4390d21a8910d83a1c44c2c9b90b31907438630c68da6be48a88d1a8979e91f86c14de930e749c8fa5315788e723691126418e72f84a6434317e772f0e748a4f1f8686ea1b291e28705b43c9c2f92725dde23f518691f8acedf2a51265b88d1964b2d33b978275f28d10d46d45278f86320e48e5e6b25e25e8d2da4cbe10c2de9f2d10d31b2c658cb20a93218fd4bcb72d97c3190b2866312da1c1527273783184b0e2633588d2252618c1c50a4b4193c47cc620f3b3752d91831a35265f528318a94991f12707219bc37846d0c96a0b278f96c13c7ca7f332d84fcb6472a5267509337a0d0f09)))
(br 126
(k 8 5 14 0x204be4352e8d41421a329bd260a1a4cdf1b29b0d428835bbe47c9274384ee5af91517c8989f34f9aa1e1b090872253a12fb792e898690d2831721a5f12e2831793a0d624344be1a5f5ebd40f7492a90b284419bc919432f408508dd93c2493942f94eb84374892a41128106944a35965ed2c1ec7134a5cc625c81112bd17a710972a67a262a97a9ee662869712e46a144b90aa11624ed175351229b3154bd5061ba8527643c341ba852f9644088942a446e86111c5f3d96c205c2828f598917415120eae11c2816e8e1225221d484a142334d29b3740c347a875b9cc4be6715211a2048a204f67ac5d3b27e9dc148ba6a5960b613491922e9a94d8299d229721a8ca4e048c366e81428671653aa76694bbe526ff)
(br 101
(k 8 5 12 0x813f83f92cbe3d52721221a918fa1ca73308aca486be5274884f5287f035515e3770353f90e43522e714a13d5e96194c24bb852d34c3196e88710ea582846a948714a9186d2dfe6309b99d4a45c634886304f6133f239d50e11a910ea873790d08bc9e3639c8ccbe1aa525e244c654c242a50d48bd4be0f6a511a369025f08ca04be3743e51b3137a444c4be2154a3d51b0538ddcc37636913786ebc42488d40c342ec144a66211b312530da6bd6965547c94a2469b0d9b99dfe93)
(br 91
(k 7 5 14 0xf94545160e4ee2ae10be488c641bd47a90506f93be5221dea522e1bb2f53e5282bd5071b0be358871eca625f091234be1221e0a39cbd8ad84848f51d62b2517b4d0fe2476f2784890f053092f8aca47a8e748c6cc63652741a04a59229991f21c3e64e1fca0a5f4b52a44a5cccc614b4289124ea5329fd070d)
(k 8 5 14 0xe720af51ba1654aff093a35727a8629a5fe5320a7c9de1f25497e9e20aa93bc94a0a917a8454f95c8f91f254c15226f0ef4bc5e4e06ed44b2a50b90592fb64928d982c669a7ca344887ad2cce6eaa5fe931de468d9528aca9454ca4a6c15ea22e86a9421893869bd720a182b64948a55098af57fa0c21e1221c81708871de1b262bd484a52e121a06464254b105489512fa0411f37c147c9d69ab90ca1bc82c7d72a90489055c9be4e16c7543bbc438be1acde22a21e0ab977887067a6c14818fb8526162652e42e4ff0d4190913ae10849ea434293b23084a353a1a50210305253090b946b84b22772f86a0ce21265f1fc9487fa185ecbe6a26b4b20d0f0909baa4be2f51f91906f50de919312da6e1064b1265f408834eb84f707)))))
(br 72
(br 177
(br 106
(k 8 5 11 0x3a99c2864e3fbe452636fd0fe2a86732d3a0be6307ecbcc66b3ac24438fe1275f28650cb940cbcc71508725e174812c98e2b371357c824e931b7e86324c1fb4149c9c1ba49318fd1d527318abbc469454bcea46d1513b29242276528741884a340eb2f8a8849d642dd2927c92184bf5270725e43a124bd098a817cea46a4c4dcde2126f14a71a198d9625c4092497a3646e160eb2146a4dce41c39c8ad06de8387ea4c428ca839b95b4dcbe56d433fcbc939274dc5062b439788165bfe770d)
(k 8 5 12 0x1bc5654a468ef1690c21a693f917779193e51a830f90d65f8686e9ea67549154d4f977a4c205c27a91a232f91f27508cc8c9340b85ba46443d0424f3b46be441ca61a2069d11af506b43c34e3071ea3d51a3c5293867a3d446c92204bb3d31adc0c72721609263979ff1952931092185ff197c86b0634090b204d7297a89d23229a6b7aa94f98a821d4a21d1a2532f35c0c379310f9429d51a9309a2533525239c94d0df37524835a94e26386b2c43431a0443c1d1a1029bb740eb219bc1dc246d2323646e328521a70c542dcc621c5ba250646d192363fccf3749c9df2fd))
(br 106
(k 8 5 11 0x4a5273fc1fc8d246979d931858751519ac7dfef926246eb245d33a488dcc5fefd1f22053a1ac7f3a92912949c9c2dc8e0e1f2531f245c46be66625a712a6466b0f149cb67f8a99193b226866325a29b295493b1d51a938fc2494929a88f95c91f127434ce124f48ba6f334088b8fe9dae63646e963e4a8ca49da2e53e6709242ff4b92922497b746eccc4a52e4a65e2131f9998c113358484ed2e6394a4e4f0d)
(k 8 5 14 0x2046e85a0ff0dac82ebd65243632a508ca961a8d0a53f87546be47c94a3e52d09394a1cca1bc849ea3e4f58dc8d030dd7091a934088310e424f93aa361a434276062769d13a4ee5e43c3506a51c28d38c1c3e48aa0c3e5c2535ea9890710784be420e0f1529a41e3ef540ca40768586320d03297ac6cba45d1a1030fe630f1a7a5e83529f31b052c9e52738f51f34d318f94bd068186adc4e90725e1a4249712d7a896c0e1b07409290c69d2172d16e18d0b35bd41ff0b84b7473a521272993a761430ab4b93a77291271997831a05ff0d52941097ac91710aff8cc351a40c31cec8a8f10f16ea0496ade3e031a1e871f0973fcce1b0923207598c6dba4a61aff7cb2c274ff2368693a232977fd051a213073fc13b2183a2b377091b2328d9d4919198da5c4ee1a70c55f2fd)))
(br 106
(k 7 5 12 0x13b2348b93b4249abc64add1f245d214b9254be770d0a921a436862234b8393cde0c6a17fa1c949fe24b3b12e12e39234c09fe770725a4a5e2495ff0b7c91713d22d44948f94a6bb2f2a2ff869175149692945e767f276ff84a9442c9fc26960726d127095490b0fe5490b2a663096e85be864bd5da593c909fe388fe27b170eaf946a161ab9)
(br 127
(k 8 5 11 0x10352bc45287f5c91af90f9819b31903da82f114a126475c8c546be64a217297ad3c50cb62348c9c27912908f19384d24396e0625e9a858a53191b6870d3852e4f43f9f30d1ea6c8849d5f28d0ba3d4f946ae446b850b111f24991a25e9724ee226e971c43e47cc6622853a86ec6c4b94249d1988d0e2e1028912758a5c849098887cc6d261d51a859d92745c97d3c12715b1cdc4248abe64b437081745ba1c550efd)
(k 8 5 15 0x7cbc43c56f4f219bc788e2ef10786886cbc12f0d22bf4779154365f3b0973b90d2372393c5d622c44bbbc7f11b23697a78ef93dc44688d49d4f8d95b86c5c0b14b8b736926360df1525d0225d0786cee220ce6f0b0912dd5b93188d3c5ce5a5482a69eb71126737886ac4ff079490d10383ca43d846cec9e54c450ef508cc34e211934d3c1b24b93bc4fe464f91baf17787c82245b349fe1a852069d92f25e677a92945612718382844264add7894b16c7abc4a1c0e1a7f232928f58a9192327ca15158d9410f585d347c92584b75e2ef5ba942332f7c87121a7f52886a943abe51a174a91b2434ea7ca3622b911a096339bcf640c439eb2d0a184877a2e2a81a056e10b2912f1ee2a4692527697c5419e5f296ea043786738a760e14b1157cd8e5e8111a3ca75fae1)))))))))
(br 91
(br 65
(br 82
(br 134
(br 157
(k 8 5 11 0x10f0e217e42cf0e298a42fb24298cac22ede22b2f6a9214aeb28912b929153554f3f84d6cf572ab1512d9acad9e4ad4f25642c1e1e41ca19bb2b97c244559e1fe5641e1e545034ad0fa08490921f4e35d55c83c3c3fcae5e214a79fc2151523b3c83c3ca8a0633e5687d0433e5a50e2a41e1e57485456572f348f525b2f49c448d21d86796c92851f667a0610e5e9387f449c52558822e0e0fc3c9090a4865e5f2a6296717d9fdab29)
(k 8 5 13 0x4a50f2b19e2f90ecb0a9be5aa3e54392cb410f2965c5444bc4a29830325605b42cac9490f575087112fa1b5494b752525e92c544bcfe6792b25f212f9290e325a7a165a10f2b43ca18bf2f658a1cbe070920e2871767896d3c84a53073f84297d4f2134d22a2872125b3c4b69f299788dcb4439072160ff4383a169f291e29094d5651209790d3e532faa8a5d3421ce29729e4247da0a2bd3cfe52d052534f2fa1656f525e216524243fa5f297a8cf658cf25e94bd49a9159484297e5ecba98429fc08594a9b2f7d97c9097faca1642c4b50b2f94d560727))
(br 106
(k 6 5 11 0xfa9692d87be434a52f1043e2afb78cec54a4a40c43c38d565a1edbb95123aa93b6ed4c43a360e4bc8a9fc9da5b0f7d8cb0896e8b12d97e5709)
(br 120
(k 7 5 10 0x287252846e90f6ccc40d34390850c8e4a48c46c5e6211b17121acb3c84a2aaad365ef5034cc52f496121128d82cec53676234938899883fa5e710ca0e4fe0b63fa44e25d94d35ea2765351321263090fe42c42d277a9fe8643c52d277aa774397ca5bafb)
(br 141
(k 7 5 12 0x1f27a88ab2cf59584a4921ad0a25a195eb2925af94bc1c24f6383896bce5705a797c8393d2764eea7071fc3c8a85d98927329310a998c3c7a9ba25a7acc4969297ad3e4e65839fc4b5c212e2c50ae17c846c8c98c2dea25ae112f70bd62aef)
(br 148
(k 8 5 14 0x42deb412871593a76cf0754b885a2af567cbc9dc3c3f835a87274590913b87c1491bd4fa3d4cf153a0c9c545eb3b6e88b115206f59db3c48a2b2796c1c9396520a97216913f885cf42174fa19159dd559e10390bd44b6068cd1e5e10add4561efb0829f2973e884bd454a83059e88a87d2169e25b3cb72b10720efb8786ec648b87b2514d8a91997bec2483761282a5d1567caed24944647dc5c6ecad9e494659c61e43925162fb2fa5c42d07a092327a7a04968cb6e8dd20f2d7c903256f98a84965f4324f0b07d67a4b0322e1164b9a48bc0c6e8ba7fa1885cb65e0ff1525e174ff1724e225312fc0e9afb058d34859632daa87d97c8b2627fa3c1c438ce29b154b87d115a6becbe0bafb3fcadea65)
(k 7 5 11 0x27b0924f1912784bd425f0f848f943c2fcbe32256cb42e4e534b3ac6072d2067a883c0cf53e8f91eaef96c54256978494d8c8e140d193e5611033e87d8cd365a24e3a9276c92460cf60a3849e87a536070911a41e4ef992892c0e2b45))))))
(br 112
(br 148
(k 8 5 13 0x850556e9fc8a8ad40881aaa549112a4452f6f13b4b9095084be069da5e2a25e2ca5c50897aab75ea7d07aa1450922256ab2f15a8b378872446ea848b67d0c51dea4ec9dc3cf52b450893d55ea9db74ae1216ebd4a69bb1532aa4549230f6b6d9442a232f19ead4b9434bca6a5f09a3a1e14221f2f50d2f2d4edba535531fc117678fe7db2962297039792d54d548bd1deafb1153f95a0612a69a1fcb6850ce4542b9fd52f54a85f19e850dd429fd432b)
(k 8 5 11 0xf7033d47ab74a690f77cb47aa0f250f336c441ec93cacda495baa10c20d2610919ed2b20e492da84a68919072db3e06918cab4445fa02d9850396c65224548ac0c8a90f7ec448ca224461e2228acbd0f77cb52e13d84b74f50973ebf484a064647b4bcb543531ba185f253eae05f2634f3faa5ea4bc3fc54f94884910b2f03ab750a7f50882a8ea9141b19166f13ba389dd1e9e7f0fa41676465430f8392312250a5b190c53292d9188caa72d87c4450491a48abcd56950a5af91ea3d49195c55df1b))
(br 122
(k 8 5 12 0x29e262225df477891b2e89296c848f629a78c5c95c36829740c143e9de28289868504be894250246c1ee12815088b4f48d54c443385b95893cad42092dd2227d0c216e56424fa5091545d2e5fa284bbf425ddf11098aa5ba7d12e22a62d244b91795cc69a14223552ef8897e361a47d1319596ca08fa852820fe678cf16d0eaa33e564452b2fa5e1ab10978692b28e432e85f2069596c5fc48a2250e2e45c6ed8df65350d95d3d9e184a79ba5720e4f69f410654568e9594d065a6b7424c35132f2fa5d0215550974b48a12ab6983838a5c958ad8441d2e50c9433c8e5094353df6176ab2d22226895b3c5a50c341ec810cf309032b4a92b0612b9fd427d0a6cc65648d2f5342dcadf6184853ec2dcad4248ca9065aacb4a6a46fb21b2b4b97d6329)
(k 8 5 12 0x4343c5528d23278845a16ad948ad40d022a51b05086a165a4150d5088dbf40c3058d8a7bce532d4360ef90b14a881a4ecf1fd421246ca07470fb8188b10af96e8aa96c456aafb969a52e1e6b10fd58c8443c2bcbce236433e567996df2978685f0be670ea3e50517e4e49c5f81a848785b9682fcae0a25f2b1292bcec416572767905223150be88cbcea974085f05f21e691e82fc0e8e750d27f6a90d0f986886b3e0608acf3bc93bcde25b1de1a5aaa91ba3da0a24edd7c87b04934be61a4b477c54679fa33e2a30467d96526921e3ea2a4352d1968995be5024fd1527f2b12d7d8fb88c3daa97438968b65d27a46bc432cfa7ea0443865a5af94bc347d9038691725e8798cfe2528abec8954b552309))))
(br 72
(k 8 5 14 0x9ead0c2d51479494b988e1adc0c6a8d5818d54384492a3d4ca8b116d55494c49d82142d5438430d53f4ea892b5161aa4ce1e3563e873d92d14a5720ae707d84a1ad5052a165e58dab0312d1094a61ad5a7894c64849ab0d2668cc8c9690daac0e5e9707e93b25e1a81a25aa8706a94a5b9190d284409052950a47de254c2440b866623f2921b4d1e286cbc54b56067b2fbec0d2bd789aa21c4248da257a96d0c9697a7e91b4b44565ebd3f6465f4b889354ad45bbc44847e5285b54354c7152328d9336abf64e1f40f65d509438abc4968fb3e87d2624bbf512d58481ec8da254a63212908bd8d83ec25021243d8fa810ca19512a594c0dea207091f47c8298c6d593a841e6938f70938894a1c8192f2750831a764bd350ee1271529d61acb)
(br 82
(k 8 5 12 0x32c1ec873592f4488b77894a370525f0d113036590c45897388f17788b6598c6a83ed12214d52c97cf617c2fa24225f67f196870be1ea817782f9df213aa5cc72b23e10ea110994a5efb0d54386ccee831f359412348b12ea79ed9610e4ed1208a878f90e4622c870879493b97bec4590e213294bdf621e3e6b12e438878fc8cc70f21e3c51a49df23e449df2dd4590d2ae49502434ca5b13b32c3cfe1257c824ef96ea2c938b6878511194a64edd1e9fd0249484cee1a6b838f924a2a7094164e459093e50e810be4586b438329a48d11a870d28b9dc3596f3)
(br 112
(k 8 5 11 0xa70f6e95b0715a2f8fea11523d8569ec43ca68b8390f2b5f695050a762a64af3358712b431c3df69721e24e87508a949c30a4f454a8a108550a1c10add79a5c568ad5092e7b07d7990f1e67d549533e47cc8d5a8b838dd0dd56a5c968bea115a2b4569a68a957d99443dba3754218c7cbcd2a19ead2770f07b5697d038389184b31c3c4461e8b77c6c23282cacb65450a2146b2065f3d85692b798f9429ac43d0397842c3c3e50a83bccd67f0fa3d42bab4be7b5083187b18e1efb0bd1c48731bbd2e81)
(k 8 5 11 0x534690ce810ea3cc79c0c5e865ac50b0d3fa844a86ea548798cfe2471f2463761f0745aa487a06071869ac95893cad02252690bef986b2de69702fc0e0e95835bed231de63878811023f494c34d20fa45a0440c35f2cb798ef3cc81a243f62281b555240c44465ca616811de1f67b87bc4869111fa78929869a4949e22161af965bcd4287005742a06465f0c67f508713bc2f85f94c8d2e1ec21c6394aa421dde17d2991a5ccef5)))))
(br 75
(br 101
(br 122
(br 65
(k 8 5 11 0x3f952931fa3ea1c3f8f646d311de3c59f430711fe870d95c145ce5e8688dcbc24a1a4507f67a0a6978835a1486a0a6908bcae4e2149e7d2b8819f49521a694387d152f11fb0d3db24a09099789d1a48e09227a4997c6c9f81f6eb2d4f65e4f64b29549055048186967ca48d99e4a51b2564bd2b94b3caf51032b3cd22a482c2449cd22e6cf97ca4af3b38a944165692a222ca1a48f117e9091931713b1112d95c1488a8267778692375110da8a5a8d8679117795ec73b0412b90d4165644488d0e83271ba81a1ce281)
(k 8 5 12 0xef1de5f1177796419e7d259ec4254a45d1b4357a4343c4813f9530994a44428ef2491bbb8234fe46dde6b9db24738d24690550482a15de7e88d1fa469a44697c3be0a4a4ef2f90e6744846d04468891030997af41657a3e953294891522a691025283fc35232710d46886a36765f07fa68579494d235298b87f3f61a2f4611053f9fb3d25eef8d8468ff0d11b1b889f482a227e91146a25929311a5488d17b1b8b8870d2506ce12434a94d7272a6521531522a8b13134a37051124548acc637170459c50e17d52283670ae8b93ca59303))
(br 132
(br 67
(k 8 5 13 0x1aafd05f44905349aa2846ea1acf7c9d43c47e994fe910e721af93f840a0e86bf4f934b244b46921ad593a2e7c92d0d51c64f0d22f1964c0c4b6a64b63211327355fa26b1924e6abf4789f21f6819c5aa4f9f8a988cd4e9f2711992cad9e58c789a464840c9e0a88d4c4fe56f90818888ca060a2568bd0d6324e2762a2065b532b84d3f47ea44d24b48acadf24920a96905789c5de83027af123c9d9e4a4486aa3555b49e5b070b99fc7c9ab2d0fc967ef3)
(br 72
(k 8 5 13 0x38c1d4b2d2763e9ba21ea683ea16567f042cbd26ef5ebc44f4ea3e4fe49c41bbc930595e9fe5a49dfa81083878bd21e0df2f5eb0464bf47987cbcdfa752a89da6a6f1a43da940fcca3ce1e49c3d8ed92753882fbe49987b0f6711db2424e661dc7b1daf40d32949a04ff0d08941893378fb3582262edd117879313a912fd0d621b4381906799fc960de6b21a419e63cc6a9a8fb0d235499fc45dbaa91339085ecd6564ae2efd2f9212a40725f3e9fc34952448fe830dd2f4d22a5262a4713a9ae764a4891f60e34d869d495bcc798f3349293cd4a6b0be5480e4be7d3fa4e4ed5)
(br 82
(k 7 5 11 0x40bcc348ae43467d4e568305f53495d962e4ae0a41496bcea649c9993d9ac3c4d49ed650a21481a6cbe1b1925a9292512fa1cb4929a5aaa907cc146725b534181f65ac912d2c915979171539a9264e834ebbc33e566a89797e1a35497c36060cf95c9c6b1ede626a9d22ed529a50dba96ca441de6065349aa2710d4f61e8295ec73b21a13b3f8a92d2750d95c9d0671)
(k 8 5 12 0x2429324e949f27524e2a7651fa7b969537c92794a048b8e23fb54778811ece21c4549ec9692d7ea05070f0ef33d02434ea33cf62747119e7b1057789d7e89ec152938a05062526aa746a8d582c85272b276355054b64e13b9aa4ed5094a064f2d8386acd443daa4b5f2fd05f499214b57a7f86bcc5e9453a9e21174bd272d4e83d8931ee5e24dfa9d0699093593b540de7f29a716a93b49ca7cbe5b298389d9c452cbe4b5219dbf438906355261172f24d7b27868ef03f97dfa20b3d4b64e3dbcc3f5de278d521b2f388ef3f4949c50233cf6831e2428f13f86f102869a47f7ea4e56c9))))
(br 82
(k 8 5 12 0x252f907d145030523267c34829521aaef2a486a0a8d2f86abbd0e9310d6090d3251a4555303102205823243750236a1c9241421df2dd08186b04aa45c40a1c232877c93d82925de414dd4951b355528311a12d428ea49bbe364d499cb479a361e20cc92532b3bc1dc94a373d419e70f828c91269106a679f4878cf7981fcdc90b3ca8cd50671868a1ca4a98acec798f381a2a33ca0896a0e560d29367c6c33c8c9b32b4188d79a060a4a43a88594a443887745b246489146a4c5a490cece292929494948ea712aa0c1c592235260ab2929b370e294cbc5852f3886524a94b74aa6941b3e1b27)
(k 7 5 10 0xd71905ea32dd818568ad358efa9864cad438d8ad0fa4657aefb1a4e2af11021ab15256325df1b2831749840c65e6fd041b266a325071a4e707706a9993d26d5948931ba17c7720d9217a9394cec98992948c92148d499d65f0d))))
(br 107
(br 61
(k 8 5 11 0x4549bc142566efd20a125fa2b2fd34826c144a8cafd96c6c949630fe6e192952ba7ea5a4dc95989a637110d228715426921eb154648ccbc9089d13b0d96d4dfa4dc949639bd0e22831298c919233296092911a56bfe4a4942b343b5ca4989194264aff88947262969c34f2524b4acc944c492232499ec469e6b29222a78a56624a427a69acc164b438dc0c164969252182a121e305081ac9e2525fb1b26f1125e4d54309928bd2367ec449295b234fa4dd072d868c5903a99ac4365a3c4a3c95432b2364b61a4ac50a5b5384cbc124818287d5ea221426596cde32f3)
(br 65
(k 7 5 11 0x10d1fe869a4869d43c68623286a9488a065e222949f44be4f0d34b044450246424e7140d04075b2c443193b1f91160a066e2148acedfe69a19112230d0e29d2a6454e23d48c8698a9c59288a065efd0a49a60a24e6988891c452d84891c4497b0440a4a26f27889c6321624b48b3b0691628596cbe1af3)
(br 49
(k 8 5 12 0x444a49241a45ecae0a951fe24aff4692f46d0246e861fea94a8469e70d2ee5365e3be871b44bf450d6221a899790e254d2224951ff092124ac9426c35e606944c344264aff2224abcc224ca495ff437e8588b9c368a1fabd48a24828fd77b247e9de2f4fd4a9a6368514a3bc8919444c357a2f48919843c1478cf42057a4de1a1df4126623777a1c45fa891fa40892d0c591118dbbe8277348fd2944dd0d88a043cd02113738d844a06121349ba261abd97895212409dc08e815ea068946b042164a2965e119496061dbc47a912814683ce663cd1ba0c0c4392734c461a25f1b14186bd44090e29275594d3110999659b9a622f30349d6221ea41112694088cc45fe1243bd1c504d3118dd0dfa71)
(k 7 5 10 0xef431e2408d28506911b0d8dc0c92bcc235e2978469159dbc448ab43a8fa7888522897ab477a14d2438d9195cc389d4a50852292552d047087d60870ced471053ad4d5a690f1608f138a36061148c9a492bf4495fa6511a2364af125a92895822a1e824938c35e66b))))
(br 119
(k 6 5 10 0xc9084a043e502873389399c7ccdd2220cf512f8cc2443a7592fd119358638482f4ee4be6e63488a51b2529114399d06c1097c444be229d70ab450871358f92b435bf5265291532488ab5c31b)
(br 125
(k 7 5 11 0x9790f1909608338c56761aca1a5e838c9234bcc584b041c63291926415060f6874e93586886a0dea2128b83b88741cb61e8113b3b9269d70bf43d87118c838794f25e42cedea2146713a349ec4bcc64b4f641c3c5493a1846925f3794ab5c311)
(k 8 5 14 0x23211c63348690c63ebfce1246fd428869232760858a2219455349412824964c9c494d28cbfc349c21f50d7f87d648869932719292bfdfa850da232e13a94b34ab47e29e64bd4629c22c4c9385fa8521e4ee1ac11c2385fa4655a4b979253f44554ba1c443fe8625b4388963088ab6c74392b843fe8607d42b2622f53d82dc3412da9a96918cc9c2d94a24d433488b1b27d29656a863254c8b2224386bfde62043d862be48197c24348d93384b2873b97a94232690938c9b20e26933d0dfead151388819385287d829b22b543191379dc35fe4d54b1429d165938712cb3d3ec14546770d08ca048f2d84bce5683)))))
(br 103
(br 86
(br 112
(k 8 5 14 0x98c1c50e2f1908dbbe5a1730792c44779292d87fbf642252fb325371217fc96321733309b93ddf27889112229291132cdc26f1949c7dc860a4c64ab91bb2983d9441e0a3fc9fc16421dc9399c77c6c26293d2e0b078cd4c274ee20c819de9e0694648c93e6e837f92b2362d88dc9503072f9ec8da2e0be698292510740e4e5f24b178c82d877b19034acbe20ea19d452e8e4c65b2b93c15721215c93749632837fa34596625ca520de3b929277314d43ea634d2625464f372fc1c92bbe36257054d5291024dd1b3fe4b5d4b632f9)
(br 127
(k 7 5 12 0x34921338908fb051b30d469052228c8857cbf41e65f3090a8d048be5fa4343f697194693e6e832628893103a9a50b257c87b0854849baa64dceb3182921889a5522430524230c3449e0a7c92b9099d1a49c6124efd1429f8eaa91424684448e751b4ef37262a29424c6ca8ac842a705309434352133ae433a1c7e89bbf5157ca4632cb)
(k 8 5 13 0x103083a065f8ca3503051358390546883cdc9793719e87150cf1b77be48390598894c1d2f938c94dd4f21879cbc4c47cc9c7654c9391598a1d070720efb2d84519281082d2e630729650c37dc60f27338838672165e96c448a9373a84c4ea877d87548417e0e1d483c9cce69a9c155207d34c44214a1c9c50e4f11969435351923650c9f378abe44cd8f53c99a87272335334837a5b157cc15de4652f24e670d2a89271ae4a10a4b64f5186be490890a2e7519725988cb1de9e2327d21a851334851b488859596c8b83540e321d643451969294b83cc4be26ef326296c1c77a4a3e65a6f091b29319690720f2d3796c77921123318393114b83aa65b96841cad966793c151ab9)))
(br 121
(k 8 5 13 0xdd05b7f8b94854b0510510546ae67a968f129e631fd420b97cc9410f4b92cd53b090fe9a860a86321fc7885ca350aa521c348c84351aa5232172f92ea1cb60d225b054351aa521cdc5c9fe286562a5270f67c8a9276ce4bd270752750e7f2a543258492713d34bfc54ae6220d60ce8d92ae48286711a4341a948293584850e4f3d7fa86320f943c24424fa5ca744665e2151aa586b2c829054354a24e54cb4811963e9254a50646a7452a3242c36124347d0b6339a48ca4a5448510a672761a8d105a1aa57307)
(br 101
(br 100
(k 6 5 8 0xfafd097d361ab9127339721f4f62761f6227f97c24a90698a842cd46908b5c8ef3bcbe1227ab98289786146d361aa5)
(k 8 5 13 0x2740d3255089d3e91c43cdc26f254693ab91192330d97a945c87fc5c414efa1c9d4a25ea5082a1a8546bfc860fa9d3f9273c42e8fa3fbfc19d0e05d93c448d5ca748c915436c658e823fc1a61a77a148608d232ffa5c5c83ace496864a41a66309a5c9ccea5aaa0c3e8b91f41734d5493e963747d3f8789fc23572a93788720a5d0ef848f9829f42e531548a52128ca1c4253a7d23d2c1ba86be50e549bc7c87d2e4df373a897914f914b1912f229f229497914f977d8c3fc82a1a77a154a4307d4e9fd0620c46ae43fc0ea5f82d2d72a911a3a912092693bc7f9273fe0a08ab986a34116971941a94cf2b1ba275292520fba299d3b177a820e4e792a5fa1fea520e1fdeb29040d2e4f6306f5ea5252e6b2b8483ecc6bd03498c7784a962a234106ff6ea9478a86324b5f291))
(k 8 5 14 0x46a74469f42454246bd4204d62424666e416369120ac9a792b374374caa92fb8440c79275c23d44eb8593110e10829f59211a46e5ac929654509469de235c32b2f8349059399c4a4cee11fd06b9838e1444fb0e1828c9244ca45492c147da442c9f622afb2fcad730754a141f69144841df2831fe3ec8abe5069110628ef9212c93e9ed3afd13a2754a4157226ea520ab97d92709d83c2422a86cbe6e10e671fe0ea52224684ec1e1242434a13150da2332f2c893ca4d30d52d55062e45e9154e905468469f2837ec1c2074f829fafb489410b9a597c5c93a8d20a4ed513f89789797d72a58cbec25e631fd0d8488d10f350b9469414dc5c9438ad2df3274e88c82ca766b092763493584c5424e694695778c144d5199791a4a54349cd30d52a0e56c1))))
(br 63
(br 92
(k 6 5 8 0x16482cac6aa446a9d411a42ceb05a392923f0595c1c889ab152168892f1f7116488d096c4592325f6518391521a8d445829d)
(br 122
(k 6 5 10 0x3fdfa1ff272e93a7d1ba3ea4417c534938fd1b06593ca60e7d58b242e9110a997ac62a274da42dba06558cec911f86e9f40ca7d5897c21a85589a65215c17dfe839a60a83)
(k 8 5 13 0xfd435151062861b071022861ac10e7649050f9a594c78bcd42454a5a2b3b27f0b21a1d6220cb5f94c9c0a33b0416acc6964a498b54659394b22244493b56766d4eb243664e86bcc32a4e7891524f0d58935193614ecacfa47c6521b273c43f4455f6d541aa40d53b97a3e4ed1f1e8508eac1938dd789271f43ea2c60cee2a9d48c24484243318297c37656454dda1a14375e6b1418a913182d4c7ec9c3d8aa91e167520c7ea22435826ebcd423cc92927868c18c8610d3271fa0c2fda594e56232fd434dd79a850e4549393b0d22a456aa52c2c62a3f214589ba7cd561a8320a274dd86bcc6e8dd8483510add13ac186883425fa1d60a262873c4a5ac5f32b3e893b04185f2fd1fa4c61a47df2d509e3d9093c5ba17b0d47e2a9d0fd6a8d541aa522ff)))
(br 67
(k 8 5 13 0x7dc1c41d92771e639cca41d927d0efa28355fa536e83ad8d828308e4345d418649f66a20c3e59250d6341d15de20e1642c489dc43522838ca94354a6464792e8ff7c87921b611f28c97486a32435aa7cd2c6e9113e612424c14ed550624f0b5cc0897e86986b542ebe662630d54264e355e2ef48a843fe2a6e8811a5f2222414d58a89da15f2b9778929118c8857cbfdfaad1f22942fc9d92212f114b274887ca44c91922055a7f82055a78cc40ca810ea40cc55aff7c91e321422b4ca348d52fcfc569bc465e62852222a24632f956bfdfa294528fd7ca444151952b244544462ad51119dbe572ad77a2c418de7f852bfc4ac7cc63fc4347c97dfead7e89acc44495b1f1bc296c60736335a0c84909858a582869222d545bedde67)
(k 7 5 11 0x22c4697c5c9055295a48840c142969a8bc6c4f4190523282ccdf72702c8ce0eb0d48a34be1ba1a62aad12263085c948b5687cc35228d7f835552910be0be8d64848a2552f520a488ce859051632fcc552b90a94152a47d722c47aa0aa92c817e0aa93a8a908d375531b488f913134c145351b8294d88848c7e2aa90b93a85c9d6530b56bfcdee7))))))))))

end OMA.CellHierdf056208

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9.H2 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 lit12 noRed noBlue
  have hn : ¬ OMA.CellHierdf056208.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHierdf056208.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHierdf056208.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHierdf056208.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit7
    · dsimp only at hq2
      subst hq2
      exact lit9
    · dsimp only at hq3
      subst hq3
      exact lit12
  · intro x hx hbx
    rcases OMA.CellHierdf056208.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHierdf056208.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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
      exact lit10
    · dsimp only at hq8
      subst hq8
      exact lit11
