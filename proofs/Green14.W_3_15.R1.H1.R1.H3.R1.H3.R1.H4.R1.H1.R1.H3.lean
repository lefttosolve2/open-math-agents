import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H3`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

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
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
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
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR117 : Nat := 0x2000000000000000000000000200040000000000000000000000000
def rootB117 : Nat := 0x1ff500000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([104, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 124
(br 101
(br 91
(br 135
(br 123
(k 6 9 0x13d46e264b5314f61a630894789ea32976194eb32964c6b652e3317131a5a36089afcb686ef1295148f5a84cd04b57f95b086a145988e86ac52647d5e2f2b)
(k 9 15 0x408f3313c445c993ec7796c344b5f63ed72224ad51482ae6621371b4b61a19d1b1f64348e9bcb5eab1126478f224c4798df608f398de33a34236aa5289f26e8a515267912b49b4e2e1fe86c5cfb058c362e2954d7d9e5761f6ff12a5ebc47892a48d315e8ff4362e790a6cdd0d8bb4d4f3d048c748cd15758b8a9255860fb052144c4f2954c9310959891f1926f0d5a82652b4d21a8ccb57611a5a8fb312e42ccf269c345290a4c8656189b29a8f5ac656212295464a6947599e56327a8ca1a4c52ad346d4f291194c9723ecf5153374488c9ea9930826e998c9e4d30a1a661b2d3887f95a7da2499132b91124cb4e4208f9ebecf52e6224dc5ca33291f6ff1fe4a4bb1fe9226f3d4495a167298c83fab44c94f75869e4a38a1c35764349b3cd26264c33ecff2d488fb11a5a99c5a8a198df72d22e3fd5a2b61a2b6327908d264e23e8d73ed12d358c54264fe2e5293c52e5353729b2b1e3310f142a9b291fe2e4a3bc66226278a244490ab11264ba26988c39e8b595a065375338389364ad193b871252b32c7374489bc153d435034112b257498a9179e92b8692f8c96b1264dc5e52b1045e7b759491717431ac44da0445c638c8ee99a295b4f44c9de1b3113653919619f6f13c8630fb31a0a4c885262798ba4caf9de8cca44987d99d663ecc63ecef478db147fa5216a173314ae0b45246ff10aa6844b0ca70eeb5baca4ce2570d1024adfe8698c97a564ad2386c14a68c3598b51668510a62d36c7293c8852b6a19bc97945a3bec488ff4a51224c8f58b0c409623fcf54492f4ad26b59684993e5c859a9e534716a21b5f53cada623c7d0c6b31eab530c31bec2d4c347ac44d92ec50b558e5e216ae2cc31bec77a3a4c10a3ca7cb3af929a3a9e3701))
(br 151
(br 128
(k 8 13 0x12323224e3689a469711e3fafc50e2a2ce360c7379e4498fe8b46e27050872f64621cbd136569125ecb462c652e08daaa42b3d7c31c8daaa932311224c8945a5c0b28b27d122eb41545498c82c94c734d9be0b3312e224a55fbb4aa91b96856a2c3de3663a6c9ca8a8da5a7aa3cc622c7b98e9b2369691b2d9ea8f25cbf9488f2b40c6658ca46b128a23c7d2b65a811023b8a531a250e1ccc71dc499f43eaa4a091b9188796a257a02c9e4854787331cfab10e63d51e890b2448fa25d8a56a060ab50b34b9523fc82a23453c8c5173334e4aac845cc14439331fc9382d15162b47fa94a9a5e5a1534592eb311e4598c4ba4e36fb)
(k 9 17 0x2644650a5a8b525cd37aa44829a6d715a244ad7a85aab44b9a6b916a69bd44596a5991e6bc6526059c4c59c64f5a08f5466429f1052cd2e5f96aad0fa2f57e5aa44505a6d744c549e96a23b312b60a11e23d324c4b344c745a8de4988ead512911662d49744ab632f72aa4c56a265a646c573de322d52945c7d8469e29512ab5988958ca663a13144b4c5f9a6f511318c4a91ed34cc641554aa6632f14f85cbec4a9194854a23d32d312af16b8fb2267dcf43c52a2256b3114a5a8f79896307199d56364c4aac6c2cdee97449150e2852d527191264b8819cc81b1c98c6c8f5a896ae449c6df628e219271b69bd522ed16a3dc9f8288ead4469f705113699177dcf5123c4d32aafb13e6bc157210a45d4a2256a11ef782c74429155c9553bcca911312cda64ce0a9f133429294cd4a8a89382b5e321226ba34a39aefb08b4b43991358d4737c6d22b57a9170c78ccccf11334392645896a0a651e4fefb56ac444de2133052d6624f5f62d43b626f127afb4a905226f122698ad41fc771e52d789fefb5690511eb50854798e7f9de788ff5a92e3c5f72d13d4166611e6bc5c78bee5a20a4ca3e2a790c7a190524d1ef78caec204b15a91914a22d1a0fe459bd3305116fb20a415021cc714ca5c4c5324089326d62b58e85a9f63c5052d4fb40d448cbdc414f189a327d9e491863c4d2b828ff7d8378e6f711e798ca65761f6788e7511f678a2c8c9133c60a8a9e5ae22c9908dc14f2fb10545bc43c512475054093120532b50738d91763844ca639b1d3278a5d5ac5))
(br 127
(k 8 14 0x25a24cb169c342d9a63dcbb9685dca42d4a6d551d499772da5c644f54b9c858a4c49aec19d274b96bec628ad3b5397d8ed0a724eab298c8a2ad4d32fc57df739155526ae3ee872d80c6c5262a628c5272a48ada1c55f62ec4490e3146b29cbb4cc5453977298c8bb12d5692315177298688f315431a70d16262bbc4e54e4888b11733a9c7f5685298d76fb9e843aaf410bd8acf4968a7116434696b4322b3980c8c14afb9e8b51fca7232ed314186fb53849c6562678e91509ec5526ef1a634d263f94f0d14f194883cbec338f2a70f2c51163c8a75f849a456b1556cdc236ed0a73b6aa6299c8dbde323b4f70a53986761a9d7e24cb1434bb15f8dbb4a2a36266a2c528296a7224c6321e8b010813194b49bdd6b2b)
(br 119
(k 9 14 0x62c7461927150f24588ca2ebe4b422ec28ed1d2613182c7482931436bf197bccc5a8c34cc12945b16665d933a3c860a4143991eb51375a97ec38a83991eb5079224b1afccc4988f58b0e332b1f69986bd0e82173639088f15afb35ec248421c549091599d8539067529614e5522e52e6b8094721a80a2ab51473390151d175d27211e7928e8b8abec065b0c3494c55053c848d8ca28ad466ab5f15b4745ccd6225c6b95a8a9394ce0a7921a2960222ac7434f156a2d8b231318c9012026b16af70c54bccc5a93293ab9159184348733232f715a7888ec356a7db145fa32464bfa0923466664e443087999cc18536635a8637dc06bf1b1ea25cfb9e87da469225d154984f529454f22ae4ba449ea065b5320a43632434815365b335d83288f4c97235cad40a2c47a622ec52b5cad1055d9af31409e495a3a56c6d8a52c86a629ed4c8688998ad44ae63051532ed2b98899bf523197b89135c6717232c644cc8d45937434f24c52b7bc1445a36fb272989479188f618314cf3749844cc50d0cb1999ad56317)
(k 9 15 0x1f7230c522517130a7246998284a966253514ccf245c4de22469698df64ac4ac4da67f08b8292386886c8c5893176c4de29f0898e91948919768f36288b1ea3ed3362c0dae0d73ce0b211f71515a5461b231f60b362bec7dc7523829234ae1a34c3f4ed4a98a82d46275f3f876c650d3143d5195891b76a4489bcc44d23789f64551a968fb1e6f1459294351945462c14f2252a73b51569b5d1e132ad30c488ada0986892068d8598c87d16626264f12369186a9c242591331d89bb57f370829a71d86a3224418d6a18e0b01063d0e03198d9294c498b4c4051631c662641482891255a70d16194c4cfe1a73316a8ca0a16c2c98cf369cad6f4794728e80d344a9475acc451c30b0d1640480c65314b6a71b22a9497a318634c8d321b41172eda38b579cad7ef71a68295127aa6ca4226629e90562a0469a0ab98984c672890c52ed033d7d8a70f235d02c51226bac61a2c4a7132388a798865588a748c741fb514cd4ed718ebb8c8b129cd73cc94a5abb7a895c5486a3333115a98bbab8abc6667750f32668a9da915a939455f68b06f25e32829397d89135cf39bd444886b9f6792d5264c44b9c511266917685b10c799ac5aa4c1ae6586a3333588b121a8c9ea995dcb44ac979692b828978cbdc2c4f55aa3229df623249d4d034cc21c8d762d49bbd5e626f05206fb6bdbc448aad463211b48ad6529e886a56464f548ad44e5f73d037c356a2aa9135e33335885456af335d8a25c448e258c74d7099cc56a4ba45da4f5313d4432563ee7a3ed0598858d1632790958c9eb2d5dd7d1e3b4bb43427a8aa35eb231767685cbb52f19232868f51030d5da2a4c51943486a32263477a9bd630504f522a70fab186b4d3f17)))))
(br 79
(br 139
(k 8 12 0x3d458c34778c1445ea7f8f31deb386cf477c544650d4c6be2a30d5da2a21aa51315690d4650e51deb232327aa4d622c51318e5ccc4779370d096a62b1a395f2a4ef99bd4449322ec86b0432ac4b999c64df050ed47d0d7e8b347c8fa4c2661a26572bb778b917222532bb3b632971213fd122ec8146cc79891322a9323f210ed4bacd722ec8146c82b1c5d888c8ddab97a860aec254895d92b4ed66ff17676912c70c12657676ae6328d13158a3611258cf42cddb197f814b7914b3d60a9c223334d85990e4994f3d09b43cccca444b33eac61ad3)
(br 143
(k 8 14 0x998aae477c34568f24458e22a993b57214e22a8780bfcc722a3e831cb7514b5154c8889827522298a65dab946c8c1e61a5c8b9338a0a030d1154cae52e4354f0f14e14f1b14eff0ed6bae422532539dac7468589320ea613b4995cb5c0f2b176932c741846ae422572993b486b0d2f1928e3e8c725c4b85518d8ebb4c8a91524392e896186740c43c8c46d523cb0d4e0f260bfc408f24cb1c4c6c696982b976afc42877ac519329121d5724a83f4c15cb5c1d573413789d8efa0d5458cd4fa0bf3aae49523216d5ab125a28c63a42b99aa253224c598894d43ccf51a2f50324dfb47075264b60fd4f4b6ad1358c8fd56b050f2353859a24438fd5e83cbf57e950bd7e8990b6759aae42e4ea2c50e4cc65daf1)
(k 9 13 0x45c04bb1ea479e251c975cbb4449055c915568bb5f8a91524cd37051dabf808bf2264cd63057a824e362b49345c542c48e264809630547ccc8dbb632c711511546bb6468282a50580c8d8e0a9a0a6653c8e1a21b234ac305fa699334acd3588b976c4de2069c4e3333058c658e465731517248c5cc6667011e2455130ca3a8992ac6572ed97b5ca3a3a187018ca2a17286d1c1a70d4386534daf33099244b18684cd057315061a668786896d044bccd730191825e5f15099d7d2e2cd3312669ceeaf018dbbc608f51830da38b98a8bd2cc2cc9240922a6ae6022e446d5a46d665cc04fa2e4f543498a1a7aac48690d4bc553223701618619e4c134c4ec549366991b5f51e031b18228e932cd233c9a70d2464368ef153c3c9e8c334d238a9351dca714ebf22ad38684caec235724388915a8b638c74c9871528624c46ace76a726a26b5750e469582c686c797bb63221ca7286618a92354f0f24629cc35488b30ddebf043a2ced246c3ab98e1673b53c642ce822ae5568f1b76b4e02ff)))
(br 97
(k 9 15 0x2327923297094acd172bf1b8c82b62a60cdc8cc6df71f04a567194988cacca944919236a9809293c41f6b529502671e24092920552529e45494a51df651c6d8a2f4c52c5374a48cbc48fa028c88fa5c51d666f5484ca5cf162c6c8f93d3d519378ad465e2c1145809293c4fe27a9493d4a5675f253178c93713260ca4498df1b54917264a3a2f372569eca4afa2ea3c6cf1629e54f0f23646e1a2028b46e3220b0d3f823a80ace329708979a02569194bad63e2529ba1ab308dd7d173ca9c4484098ab32944e61a94aa67a2ce329787bdc59943808651f6b311732862cdd06a510d3143a933199b88c9e62eb120245c58cde321dd172a33762ad51e4ac3166e4f687190ee8c89cb049cc6cca26f1520256ce44e63f3d15b3510f9ac64f2fb15a62844922652147531632f153bfc8c91976a021223dcad4e4041e33d4a5479aa9e1e1527f0e221e7946d52a714aed9b8a5264a928c81cdc1fc8956a1c86876a94a995a5c5e93215f21d22549ce363f49bc0c1c6a32b3ca9e3e50c86a620a986d4d2e46480aa44c4eaad45c6c46d521dc56a2e333704f54a54bfcc71f7bafc15a99789f65f84148cac458c5516969828f0c1518879e4c15483c916c521ef558905568b12a422d2d1e532ad2b9fe6e43c918ff8a8f11472987d1c4142b4f5a3c3d6243d8a15a9120a47ac62b3733886a0ac5404ee15b152322c62b2b0c5405463155a43478a8ea3265632303cd85f64dd0d5ac7d0e3042b50e2c51e791122462a23c2651f3111e45a058a19c4553345a3d62b58b93310d465525295a8bc1456c3c86a2e099bf5230d1318ba050eb514543529a3afdeeef)
(br 88
(br 127
(k 9 13 0x993ecf72028c895a1e571195aca45a9f67508b4ad0f8ca666e126b508b4cc65ee2ec43e33032cc4dd6a4651aa30fb43e7a176a31575da1eb38c9bc879f610a3cace32938ba3c21a4bd3b8ca65065987da24ad07da24ad528ad20d33194590d3c420d328b8711da650ca9120e771949b1c576024ad0d87854c04b089395b156a2b4c5789392728922e599011d5173d093628fead7d87ea36891668f0fd4495a8b07922cb222cea4ed3733a34a1a6e4dcd6569ec2a512428a319d1a244d654c63cee366f10f95aa6404912b50f9d8ad3f66e938ca9c628ed80877c0495a02c55a8ad315e21398bcf41956a2462f0d16a76c05a62769cc04277154b6024b61a6524634e5a20d8a48d2f80cf45449ece48fa47618a896c06368908aa8d1b4b4ca22b3d4b48aa3688cd4f2ad7d84cb1c448fb29cca22465aaa4476a2e538a9a34837bcac7692f4adee2246b8b86b4344cc7c9abed8e276ed3ed66bb095a77455a9f631dda4f54553c04296a1cb48fcd53d7dab63287)
(br 119
(k 8 13 0x414476671934cfb11623c23516c79988f7d9331f64cd37470454f26090d69ccd36d711945b1cdf2310522e4647d1b23220cd38acbc86a3e51c9cc06bb235a88095a6ba6c2021e55a6bc8d365314a1b98e609197ba0c8c90135e46d399899a43054348fa67191171522a97c6df6872329b9a6878d77d9371ef1f0fb6bc3cde47d1926e69c6c8fa32fb438f110e6b98f190ad455197bc146bb4c90a328dbee5e4348ab4cf12660ff3395c143c8ad7bc3c99a1e2e62afba3a4c2664a50d699bd362a69b99c4cd532f8ced349833a1e5dacc21a8c2ba3e7b8fb2d6b21c48cacd4a46c8fce646631ae1bd762770f4dcce93478c53f498c6c52c644cd82409333dd1e3de1b0521a45636fb146489155151b09362ce4ceb5093236a52b849b14a6c64ca18b3d4084d9273986b4d0f17)
(br 99
(k 8 11 0x46446424632a79bc8c262fb4488da66a77a8a9a666b922a78cc5c919f6043ab51723132f39b9ee7f099d7cb7a666f21e4643489bd5e67b89cb1426eb5899f6890f35489bbcd0549bd4919ae4894d3f4de35c9131899a96bb35d27198ba3c4763248c891511e43ca66461aea59dc647888aa6a91295f6ad4388918a44a8ef116a2a9333ca368bc65271f22644d015a9e21e25ac7c5a878a4c8b5cc4c23cc55ac06c23c55a1ae41a4c2a4c549854c048abcd1eb57a893099419264f202489764c4c5499065981962e7ba4dae6f041a650e22f5b22abb286f70e641cccde286f74ccf64dc155764cdae6f296416668349a3e332f)
(k 9 14 0x464fb1f69318237c8c3d8a934c549a72b23219d8ab30ce32d1d270f182195192b46749a528691924d1e234890e627a723d636465824f49ec35a67510d3d56a7da32435a6911ea8ca3e67378c54647a92386a32c146c86b4c0f2c10cf1b6293d4a6324f519435a69387c5c2d49898a59c665e45c80a768b9e6b58f899a1b051e6435270f3f90534d0f1193788ca4e1f175384dc042230d8b816cc70197d2c86895c35e73725e21ab579a2f0f1e624c6f8b8f304298d6b2f80c144151610f4316a37d4cc65985da4c4ae96631bc4ad270f8bc651ef7086bc63e06f78c7c318df0f1f64d4c58fd1d262063eced319fc99a3c207292e51a21c6378c7d0f918789193c50687860a5a637d85ea0afb69a4c2a5263ecc68f106698d3998f17687ac45197da1c1a6b923e8ca26f131824df7050937d9ef1944ea6599be5e23c4d98af134c1fc8f8290d789a6997988724c1534ecc7518ca3c47a5a23d8226e86a6e0a6f1264792f23e0a2cc630654a6325358a93879e4948675c8464f53989333cdc8cca4b93788c98a5c83cb165293878930658c9517aaa44ae1e6347a34539362de8712927ab92fa4e5e172869379ea529387b4e2ed7))))
(br 94
(k 9 16 0x4c47aa1b511eb1b3043d62ec7053b1e462ec4ce62416a241582a78bb5c80854a5ca726e1af721a7a85c89b63c8c91cddae7b9fc8296a2e42a60a5ac0454849aa56af563869bb4f709b82889a24f569ca4c712e69952b96bcbc869728090d404975a886972976b88d08d3f66337126a9236fb3c460a1a4f5e243c8d4e044ad536871e21370d404895aa4d8f1f1365987a91b8082026f24acd125ca34798898ba6c4352623e938d849c04266830d7baa52e48d1705c9bd521a7292e65e182a917294b4e2e936b8f11bc305364c50d54c5ca386f1371723660d1d529353c3c7a825ceb1376863a6ca51f6a9808971db3731ca711f9b94e29d8e6f918296032f0fd4489ea254a1e54e29ca580c7d0e23e8090d4adeea910d7ba6412b4dc35ee2448980ad5e6bf2028a90d089a0923150915a9464bd3316a7dc6d4b01438b09eb410b09be82b90c712eb98aa244b8d70d346d524a5122c242ccd729731cde31c910eaa311260a950f019188fa5cb31224dbdc1469186aec528b32d52298852cf448c35ee878b90d0b57b8d32d6031b057429014a4f737c3c35e1e7d8b578c7c80a1a3ee2a2d4fb8f89910d96a527787d1c23f2d3ecaa844cb56a7dc6e020d75cd0444a0a0fac75ac062b2f252869155c83cbd44c86f21e7934ce30d252b9a08f52a4b516a5495cb998c5d26ef14e29d7e2fca734df61a677a4434c585f6ef52952286fb53a267a2cca31f6935c869c5cfb122b50fe24d5260a9e1a1f65aa1c1832d2d5dea50c77d9294e56aa91124551a234b554a9e02ff)
(br 82
(br 127
(k 9 15 0x16b0131434d167d9da43e2e232d37b90f34d8a1ee62a028d0c53de32d36087ba44878ce1ec637b8f748a241a681245ef0d1190632d8b32ba26ae2a4897bc056a8f0ed45c9122ebb8c848a243bc3424cee24c37acd13015a880a2df6c71125d9612468f9c6024342a4633bd063dd1f015a8c747c51d47012edf623b4334cfd2422c31f40a5438a4319019d1a4798ce260c05da1192ba8c31e32ed2ec4acd3256838c9530c68386bdd32bf0e24688d9c5f611a610ee2ed66718c8b3236022fc8d3f46393b8dc647e90f3f494a771b8ca4d22464c513b8c98afb08c9d48cca52abf608bf1195d95a7910f3cb1532a717e2fd2a29d5a62856c54c5778bb0915f888cd5769512d8f83cc467a58543126ef8aab428a791862a46e42c57d891a9c5d8b09e58afb1ee62b4cb5868165fa4c86b1fa895d9841dabf9587da251529cf7568a73ec418fb3ca65767115a45c4c94ebf5db047d8afac6fb2d63e16a7dc545a982958fb56ac71f49841acdda252c10b28b12659c6d4e167632b5ee4bc79304f75da46320a2a2a798c863c64ef5fd045f8639c632ed1de40912b511b4bf0e47c9192d8fd9cce2872363bee0287)
(br 95
(k 7 11 0x16a7dc0489a3280bb44b98ebb1015a9f631d377693731d4e1df471db3710d9ba9cc737c8c405de18e31d0c3b65619cbb31880a34fd8185da026314ced63c8e3e16a7dc7c8fa32ed08cb1e3e44503465f6bb23e204895a92340cc17691b7dc065e8704dbde1a25c8710248a22f70f754c056af3)
(br 119
(k 8 12 0x242c520a7dc04638c135dee5dc64998c54cc54638d725c5ab1e02102455329713d9090fa0a02406c235d826f62c8c24632122b58a8489831916b0d7b8a09c425d332120a8120ac1628ad1833308956bec1352244ad6028706bc650f448fb2328da3f41389192b48db164223663c6446d0e1c4df0d4891b10f37d5e023ec62c150143c5a9f687c345ab1e8e3ed050c52b62a09938c56334111b4a4c78ca4431e33210978ca0a4ec874156a46df70197a4c868914487bcf4489ef1911f3de3223c8721e699be7a895987d92e44cf40de9194c64244de28c934bc357610e79126975684c88f4349595b1b388992b469bf5034110269a37216289b34c37aec18d1e414d343b158317)
(k 9 14 0x7eaccc53ec3ed83191830d0c586a02177178cb1c80a3225cc71a68ba9e1af710d798c7918539133d253190c194902c514f0d21a8cb1e2ed7106629664b8de808629da7ba1c22d17629826f11220ac162905808809226f0cac18cca422e899e95a44d8a808c51770182a05ae0dec50d7112b35490562c042ec915a86baecc524d2e1129120b010772caec12e715db5cc517641602b337c658f2f18a315e623b191524b8a90b6895ac065e123a89a634e5ec51a649923629013165ec16b853c347682456b5153983191ae4692e4648ca3582c58b882b142d5e68bc3414337cbe0a10595a872f5ac04264a8c163a6b8a0c1444ad60226471244c112f2b8bc65ee8f1324ac632cd0e8b88da450d404245178c8f380a3d6a24cf3233174b8732323cacc2ce32a3a4c16649d44f730633170df2353889404c510e8b8a9244c10de839486f86c6495a5dae2328f062a655a4689dc64329393cb15f612280a256a8709912f3b11a4bc5e329363c7c31532123194056a167198b82a602b52328095a930811e68b9c61abb09949a2ec54b8814348cb04b30eec512386847a4d8a993ec28c8f6286f5d8c522b0d4a527176b8711831934c1bceec518ab318a59d1c37c8c34e1a8c8d307960b14216af1949c5d4f0f))))
(k 9 14 0x3dc464d7598c54654e46c913dcc75ac7c2e42e52eb38c8f111f8cacc23e9b808890978fa4632b563825cb38cae5af2f09112eb98c9f66988c98a97232c7139449028f27288863c65231f5ac5c21df621e3211b69c051922efb51811c9bacd231910146a3262bed4eff119979820bb8cb1cd75c8314b997c651f111244a6923178ca3c8b84dc7d722631f628788f762c741268f8b88f97aec918cb1d6a35cf71ea8c91947c5c3ed1962c7d4e1514862a20731544d35a94e3052d8fc8c10e40cae951e3193d56a2228c897899ed722e463c65772f5f85fae45ab145397631d724752162bec3143dd1e4398e5546c106c72aa36f111e915a89daecc553c65fe10d8aa3ead08f5c95a2b58a86b1c12ead2e63e34d8ad71ea5ca1a6384b56a898f8974bc4d5114550d43c7d76bf102478bf4166241447d2b2051eb56291331d5a262bf23f15415722570515b0f26e4ba1e26cde2a262a049b47ad43f89bae52b4d88fd8ca092ba8cdd52bf86bdde699)))))))
(br 122
(br 91
(br 151
(br 125
(k 7 11 0x2372d44496c1496cf4aa88dd56b63051b2e6321fc569ae9382b142ccd74e97246d134468e57c489721ae8faf98c89a062454669a6443e4288af4ae2cc8f26290a25393f858c5d1311359848995371b27445d926ba3c88912b949bb4465114590f464b554cc651539898ad22e0615a4da268123c46a7490a5a48512b949890a2244ae5a6cf)
(k 9 16 0xc93143150e5ec2c88a32cf19e35e1635d8b0520a226bf226d36789cd6c972fd8a2c49d314d71de9734c3098a4c53abf858b128ec51366bc2c42d197791e9704ea8dde47848c2d1343d364650f6ba3428e1640d136798abf0cf5f9aed3b5a641f57e22d151a699479132e431c0489a530b5985d234ad12ebd13634d1e9911635cb326cdf01059a5cd3948b98289b5e89b0e669b5d330b44864ab4d70812252eb312e18ebd649a67d265262cc8f1a6d72fc40485a060a7d05ea0a9124689c053627d015f885c3c5c8bd4151301599232b6d317a82a52b36b9bc13e7d5f887c551e6ba653a43c9491a2897240a5c4d93a56982bf0d7274ad40897449722e44ea24df051ae3bd2e19c85b5d1a48d7e9962d0444c89a6cb335e164ac9f19e49b5c4551f0f46867862ac526ef44c95a261de89498ef44e16b34b8b344d5325a87a6e9311e1263fcad666bc54779ae2824159a270b146525363bcd739b3d93172362831313244e368f878a093e87c4c8c91995a26b34b88f1264560640c8babe731271b9585c8e70fa1943236934791b89a6c24d1ed707faf91b43898c6d7a54496a32b13048dcc62eb364821e3694d6ca2a3694c4c275378789913e9d85b5da64dc5491b0135c8aa26c90a9879cc548955c888ae57a20689a3cb94ca7d7eed2165862a5160214177c2c18dde4151f01226405de4051e932267791509789d451ecf5684298488a6440cae910fa309325250126e77cc44dcef8d9f5229312931cc9a08ed42e623b445672bd489392be82a16028907b09a734891215c8f1cd320e75b22c7795cfab14d8990ad4050234c8b1cd22cf5f90f4e498ab426c8f0ce56a567798a648989380932226931168f56a0477901479014dac58ab5))
(br 139
(k 9 16 0x59c9d2b04ebb4b159cb442d6262849cfdda0e6d71ae8fa887dab7191518cc4e4e18a768cf1864ba3ea3192a22cc3996b5324d3611e7d0c6811cc1cea65996c77a1e9358c565654413749a998e23e6e132935cc5431d372e5222ccb960bb4ad953a48d723e6e234931268f1024690ab313249bed72b19692d136599ae2ccd776838c3d8a3ec24556d767887b14b17798c35ca75598ebb25a9e86b9f7531ae64cdcafcaea28f9885dac4911225d176244b16b9cc96a5c5d8736baac27e914d898a454e4ad1eb594d3490a5a216c918ab59f8c58788d314a5aa329478b3a9618b51456be8f959234a455c86262c48f2ac4ae2ac925a98c3d664a42828162aac85a2ac96bbcc649314153e4c61e0315268d98c3d4e1db2d193317d8598d6538a747d7c76c3e561da9b29c4696a64cfc13731859217683bcc41b47749a8f2162c3c76a2a8f9b843e62b525a98c2c2465a292919bc552977c6c3ee7a44d150ab2354e4fdaf3d9188aaccd70c9a399e76c4e4e23655c3c57d9287acc3b55656e1e9fb5c87a36fb988c922a8da7c768fb48d4b8aa3ccf22a9ec3e5711)
(br 135
(br 141
(k 7 11 0x2cca7137306329ca429893914f21a3b148890a3bc42a729b448ef26c8f49855a058a2fcb361851e27391df3129a23ea72b0c53ba8f3753c043bcb39695b9c8778ef2d4e68614f3950d55232c59b85bc4cdacef372ba56eca1ded73f98c2c4de325744d96644d1b4590851d0ba1a6e9b23c5892256ebeb39687723c5187da268649a6c4892a23602b32569ba9e72ed)
(k 9 18 0x1375b1ae7f25650e5a9fa1c89a4e96d34126fb8a98a990ee4b5215f9ae1372d7db3c304d34b4fe1db3934c9cad4305926996b4d4988a8b580a4c5a9f6bb18269a9d0e4b44092a779a7154ca3c4fc449da4ccb52b4d844c044d5997e2a49ca25de4ac88cfc4c532d353880ad44ca6c67afc4b9264db1489986b318a26d9efb408536032d22a7692b80b4c809dac147d148c8bf35cb39690111240d05311f6c12b4828de414bf619477d8c176d24a08779094140982c51de3b9ae4787f0eea35fa66862635b1864cd0c91a43137982f692b31867694950c38cc532bf046cc6b695a9c95bee229d26219e8098a4ecc47696a454ed4ccb6861dcb3067678febf0a9d0e0276a3ca9a86286a4d4e72d729234e6234ca99bd2260a9e4e44c4cafcd7226a791aac8991e4b566414c57780ef2d8586f1fe2b431de4aceec512da0a3d3216647c9c69cad4e23c23d2f2b11e5356633cab11e99a1cb5da4ad2d7dae453a824c49892b456829d0891fe82265762be816788f2b69b2cd632d1864b5f631682c1a18506265fc8c28315a1ab72d798cf1f73d26260b142049196c56730d1da61a8218b05264cf242969153f92167d4c556421369996d1c4fe3254d715ae5b0ba183b51b2115333df661891768ed4ccb48084dbed9e194ab5388f76840aad8ac11322548d28e4c4ee8553b4e721dc8aa3c95a265ac8aa035347b4c4f5478990147b0442e333fa68c542c47c0c62a16a09dde737))
(br 119
(k 7 11 0x61c069b1914d5ac54505324c44ca9b378c90528261cdc4e5864697f3f94c2ca6a729089cc14bf94c4c415622b58a4852d80889314ad264c313296ad62a4fc6d15ac51418a88996a661622a85a244b84696b3f22cc14cb149f8892456a46a9e7323123808878588d14662afd324fd23101989019fafd4e16248c544996232491093489933f98c2c5e8bd0a739d7ea64dd3f91c056b1b)
(br 147
(k 9 15 0x5dbecd729c7d894b5d4eb324635ca78294348df62ac64b5c94a26b3156a722643672fbaf9fc7696a6987f1e66f2827695a770bb5a88d126b56297e263b4809dac91117689ed36b8a321aadaec1734d82a468d091429624a50d278a32ecdeb50de21498a1a6f488851164f6bb4d4f3f03bae6262744e9726f5984fde6d3435ae535232d444cde434b3af9454e6470511b436be4349d82932d353a7c769512b56a2d4127515ab14be3244c91176aadae44cb50b5a6c649c913a6c1480922d353b3c4158a192f32ad0580879cdcd76786b92269ca49bc55323ccd720ac509989aec4b956698d325cab459371774344cdf01226324bb15701a18ab6b8a4b5c4b9921fd574344de715a084351110313a8b3c24d03151121266796d030111540d134097644d157985695649a0602c55a89f48c8da4613f1340cb337c142c516b51168d90160aac89a0a9593e4e41ae2695c449bc6c22d414e53f89a570580911455056bb4d4e287191a6a1c5435da71116a4b95664855c05a713768539774d22b23069d362a769035dd7df68f04ec4d16275313eda61169d59899226264c14e9115cbb46990d89a9d3e4b489d041022ed053a53c545ab3c485164854140b155a08ad26827d90b4ca744e98228c8ca428b4cb142ad224e9032d694a8d32cf22244552ed6b87dc5447972cf28e44e9a60bb592464628813156a4c54f1b05aa3c81a4a622d68a12243a0c4602bf)
(k 8 14 0x42c8684c93abfa090d7dc8c50d0d445f614e76cac5f853d456a69ca626cf121898b514f0b4ad136792925a3ce530b44d7e4a498a0294c0c435294068253c8daf3f1f63ed5a62885ad53646d054a48dbcd1e07dc847dc550daa90534e527f2473f0fb86846c0e3248e2a8f6b8c5455571da8c83fd0e2a91c0c274c5458ad404ed3f94d53c4c4a4ed3684e9418aab4d74c88b204c1629192026bca69b0b1034c9138081cd0260c8d8a0912067e6196a030cef5bb6cfd2d4cca616f304c5329d8589f8ef3118635a3e0220430d03011024c532f362c6d7e21a2729334e2afb05ad0d4d11635ce6519a76b8c8799ae991e653ad6530b0ad4054790a5234cc14fe9a798fb9cc4d9f37))))))
(br 121
(br 107
(k 7 12 0x33d0d4450b09d5f95a17e41c2d822cc85a2aad6481f489639829f0de9d5e842d3f2713a24493274c53ec7d57410506529bc7d7e82a2218b2325b1f8690534c96afc5063eab85a642c52e20685cdc8a9155895ac76489f0609329f4eaf5a622a86a3c58a7c4fc7d573304cb144cd8a8f1414e92358a7c316825452d4866f1f558b1162a326e56952c71261528f58aad9317)
(k 9 17 0x89a3646172b54daecab0bb4556a57d1f56e5ab325a45c994e9862744e89d5c9bc8a97650512b5217172164f5118fb0d662ed1322e618c345c89c9e2a2622d686951318bd6cb920e16b30975c8608c15c9bcb55989520d871f4fc3c16293c55115a90125f1564861ab50d062c5d628f9b89f22cc913eb50b54f88f64956ad094a5eb549956c589885a2a80a2644c6f55d04b51133f91f17089c2ca0c04506271564cbd66c720a64a6e0b93b8aa91ab94188d21c30572774dc3c4ad72d34c84a66e9584bd0e4264886cdc8f69ae48288f64ab44559221ab969850d732128f0d8290b9ba6e6609bc3d06ad61893a3e6b1514ba0c4464e69a3c52ea28aa5a20e16ad089a05261633751863ac449e5689a3e9ba051ec55ab3c234468e262a763e2768e25e9d638bd17aa32163f98aab18e5ea766e15a28d7a47d375593f0b0778f88fa16819b90b4fa748f982c53e84eaaa96c7c47e6a9894796c2c2e50d1a69d2890d96b3c5866a26e3b94662c50b917a318ee7f25a712363e1fcd38a91f25e8fd9c4ecdc25d73478588f09f4b90f1f5d92f51c28d3b1f20443d0d8f9dd8b411318598a25b0f25a89d1d9e0d33b8519a6774ec2c1de3694b1485a264c61acf9b94755d214c44fe6290cdc2ee43550975d86725c46a16774e886a7e7762d046789f4e9772d8fdad3247c8f894c7d32bb11f478338d343d0502c5069a065e20281968991378598a69a0652cf5a894c2c9f840b3e862a44c61a9919e952768f0f07f4e93226423d5a4cd052d3b81847196a549d2a43147fa0a650e2a4cf1667f13238a752f1f2421331f132cf0988e2875491f46d02c510f0b9f82658b1b152174814cc2cee09d54c7c8fb144e9330b81cdd86bf))
(br 96
(br 107
(k 8 13 0x829f6b11217d96245d46cf10f464de4cd016484cce71967849d238089f2464fac66719b0a3c485196780eebb2ce8705379a6485195f93525f2106793f21a1c14378399dc8b6784cafcd34fc66de47d21243051f6133419a73f4f85d4d59f19b0a744988ba4d525192120aa75e88cccc90bec3391e97c5c4797aa719249a8d623ed174cc204998e6c94d91749ab487a0a20c9322e32a711f8ca1e8ba8d9f3713e3ed9e19f3f2fc2a28ccfd6267becd3888a70f629d33438a72ccdeb126620d335892334d4e9f08ca64a74192724e8fafd4699b3eaf0d)
(br 95
(k 8 12 0x5dc2cb4c3c93a5e50d4991c45212172d1761bc578582b90e47cd5dac908f93a3e8584364f0b4585053b0b0878fa4ebb4c8abc8c48d732746c34e4e91c348dc7d4e2049686321cca9d0572274742e5e4b63e2a4632664eb976a7c4c9f64b523769235388713276d5caba36a78f8a0c2d010de48d0b4590f48d32c524255e3e8da46a725a9092191bb66e2830b40442d1687a02c51f64caec4c93a4088b2748e1bcee438a0c7d434fbb41bd223b9164fa9e4eab09f2ac9d939212435521b2d11f49d77191062061e4d5214b519338d33bdad322ac96d1df627c8787789869c3e5a908d388a649092f47d2788869c3e5a9d76887cdd2126e4dd0d3caaa8cc7c46469c36ae464d388c9d4ecf)
(br 103
(k 9 16 0x146d33248795647d0f4389d21e7dc368e0c999887992577dac4408ed278c91f676c3ceeab9b89ba57191f68cc4448a1e4f8a364cbe2e9b202879374184c9da8334d464dd01067408993bc3c93ce556c51922ae775589b3242466eab8b88ba3c51e1a9ba0c9baad8623eab13a86d1c4993647c5c5592626e5a1fc544ee324ae9b10249b1673377dab44d84d93e611573bc148b18a31632990774d93eed41862a32931214150d9ba2e9b7d81f70f4666e97a6da63b4fb04c9deaf1f096beced2791644cef370992868fbb5064150147c9c4891e08f3ac6622abc5d56b912786a168ba264343ccd50b15a3d9469b1264d5473bb161e23e47e7e9388f9b93511e5ad35869c449d1f4ded6217374aeb243e6ac5ab88f47d0d88a0c9ba4e4cd278888691e7121e23d5ac5abaae322661be6f1924e95cd42ae264ac62cde334d15626b1347ce60a1059cb1495c65f60c387cdc7da27210ce46511436ae4351147cac3e88b4e58a27e1a40476a232b20b3947c9da6a7)
(k 8 15 0x2b6b31731f2645597242c43cbc4e9728dd1d66ed23e3b50b1fca399d66c31134793647c6f2eced03fcb59282d442c59217cbb37c9c15687d6d1f96c2c85a3f1959c5c6188f4351b4f8de24c548fe47b0df61fc5da3c4164e9190b4ce329f5589bb0c4991961bec4d6ae27e725549c84e9c4c55dd0499a6a9bc66ba2328f1dd5a0fe8f6184fc6636ab8f8bd21a47a7c48c8fcd55aab20a55e8e126a942c2727949b1636b306f8d91b4992326f1b5588f12b76c6d3ed311b203199b8ed202275dad3959392730b0715591b3ccd49bc663ec387a9c878a745e0a5e8414df17041cee3223e0aa74f90142c58c5d922f44788f24e8b88f999be0a9f037c5d1ec95d823291a3c80c6d4e9f6989f2eca310d41992ad28e85a2e8facc43464c5e6643cc98f94d26f0f47c9c90f2380a3c23d0d8784ad1f3382847cad2369a9d86ef))))
(br 136
(br 107
(k 8 13 0x1e61e7dac43b4cf5f8995d89f324fb13d9fc8c23479878797dd4d628f17a58899933a88aec7e7eb18c9275f84cc6511e799fac499b3df669c341529f1277688399a2eb18c856a168b16317649f6c7272a18a7292ed918b12ec28eb64ec76d4d1e571da538bb5f899ac4bb3b4a747d7c2661626562214c72c5da1e4d353a7c466a24cced3c916cf9393d27c99b3c54e4e4564614c8b21b5199a3e2e2a2711461c4a0a8ea2338932c4f27d0b12869ea8263a44ce106b13cbb431c91ac4ce246ad3ca9cab9413383ad05393ca663eab)
(br 95
(k 8 13 0x18c31c3c7694e3b4a787863cc6027b043c050b459f6c90a34e823e4f011070b459231223caed6a2267b5384fe3eb912f48d727b08791a3dda9f13a7d9237694e3ec1e61eed236aba9e3e1227f27485a028b122a72be2a4792053eed93aac548a93f855a053a5389fa9c43a7464902a323e3ec314e8992113b318785cbb469ad45a95afb978972d4a730c809928f0b540992a38f848c64a708f5cbb443c87a8c51b4d02b593b3c46446a3259939270a79fa4f0b47c93a3f155689fc7c31898a87234fc9d762868f9f61db3f919a6b923e93c342628999d4393827ec28d13e61d063e3ec27e8291a0c7db4e5e9d0c37dc6e8e34c2752fb3c2ced076c64559e4fa3b51e7dd2433ced9fa364fca398c7710b9aa7d3b4311b8599e0713ca3269b3cb2abb0b4ecc450cf24d53113f414e8a348d7228cc38dc7e1e99)
(k 9 15 0x7d9329d30c30d62499453c8932acc34e94347d0b24e36b314347d1e4d94527447976b525e2ad1b4291eed0ce8d91ec35988cc7c898998f8b52351e15f89a3d36bb22a5594546d922b695a375f49e1e47e32b38ba7c27c8f558c391895a3c338ed4cd1e9f8c8c31fc95a3df61322644c90b569e6ae338939e55147aac4f95661c8c4986746d561fca961bec26aab4ee3608d4ca7d7623d1b1073f61c663e23cb915627d1e7917a4fa7485a3223e9d0798fc6d52c31724e8f2131adc2c8d8d94657d3b54d1eb30b323d3e11eb355986d387a9c8b89d1861a54ead8f84fa5f131da809721729f30d1e2ad5b1f0b926cad8f91f4b5a893a5f4315645d3f131015989f5397230d1e27c4ccaba0d4eab30d5b1f8c8979868f25eb30ad4f91747c4c5a9665c8b5113a8c5cc3478b530d5b1f6489891f1711e2cd0e2b55623d871f7db1c4c9923257645d56116c928efb08f28e3264c5d620c38faac558798b88f6189d4cc6411ec7a890f85a32b508f87993ad5175598ec904bc7d17558511e4a8c653a4ad172325a8f33f8693323e8328e9fc4d8efb56849e624f63eab1869d0c73c936fb18e2753211f3344c48b1c8b58c649596ad353893d0ca8c7c4fcc6a8a3c24c539da838f8eda196b0f2a250d1f23d6a45b249f92b8689922e8629cb52663e1da5ad4499cac9fa662d499a9ea31f13a14e839f8ed29c48ad6a31347c6423d6a4ad0d23d4ed30c997822e5e97a186522e6394745d2f45b2536245513266a10fa2a748b0489ed8e20d4f3f063a3e6697a57518c8a3a5ca769bed72cf)))
(br 141
(k 9 14 0x1470c5a1c2cfb45c4051342bb459b0c618c32164791314daba8f5b42bb56615a23cad8a93176a16b38ba7c414fb6190b2024fcecfb080a5e322b5f6c38f8a9a768f15f4695751c98d6e162ac19d629362a14242c5499531dcb35584c4a3acd22852653ed322e3b6563b5f62574d2173f51e3ec387a9c202a727e3209f24d0b0b217178789129c98c2d15277012f56a17b01649154045ab24808852654e9f69bbc47d6618a970b577a4c80876a5d22b30ef5991941526a758858a9d8629c808a748c7d5624c45d2640477a4d6a55a6c979de8facd92126b5186a74f9010b5778973ecc62d602b111f80b0c47d6a82a7c4990124d6a2268fa7c935c880a4d6627c93126b358b251e29cfb1de53a2e7da5c4b8a75aa7c5a9f6c309727c911865a9f6818faac7790b448479de8b2d4c3808ef1868f27d62c956b1c6198a2d4c380880c8c538af0b202629f6ab24e8588d2056a9f23e9b90140b0c30e02c9519013ec4b5198096a1cd4e9f216628c57d94eab20213543a9e3e31462a2c629de6ec3568a3dc449d3e61cc426f4326f318584fa8cc38f84fb4cc3a3a7423f35618fb918c3a384fe62d34fa9c91a1e0ef3743d4761b1532bf)
(br 86
(br 151
(k 8 12 0xc913a5aa7c25cfb5888922a9322e7dac592d710142d167d88b116505329d4fafc41859c5d2e25c20b133ea0c80a163eafcb54f83a8f64fc2c45c54454f622cb54393f0111544d162ce2eb164b1c82841ac632465136489b0b12e926970a324c1e4a69ba8b262e09f24e328322623cd73bce6419269722a45513204f6bf4c8489cc2e50648519244e6971021cd924b44bc85515c9195453989a6c4092112f515c9314856112240d453a937d88f31ca3926910c73d93e244ba18e9f648b949c045f851afe1625b157789362a056acf)
(k 9 14 0x3ee2a85b5c26c8b1ee16c716a6b84056b1f44d8e9f03ca9e1e08321e919e6028f10b9f9013c9024051f370815ac35de42c64c7d8ec324e3151542dae18a81216c918ad709348cce3ca9e3e48d1f18a80c9c80cb61eab25a43d2db594e1133cc166641441c3d861132742c49c0477a448991f44e160ce9323d8a0f3374b5de815a9132163bd02b564913122408812268a9c5929b21a31d3f89cd4448e22d47940b15f6cf1de12e993edae638454b16b97e1f71563a1c63c2d9248cc924649cfe5d98a11645551a0cde160ee998fafc7d90b5fa4e272c92d63ec70fb8aa163ecc542e1e17c712663ed75585590b5fa0480b243258e35d57330a3c9d8e42dae8b1472831f42d3a2c50b6ba648ca16b54f88a83bcde161de3ebf0a3c3c9bc550b3390d17e9d10187901204b18ad4ca34391f42d0d3bbbc1fe2a85901193411de3ec76184398e8325c4b502ab1566391347b244341de6b194188314c2766b1917286cb52e0ce6b8ef1f43c96a05564b448a43352043b8a63150d245065950d3ddad7e99086d1c9618e912e827d8e113194792755c059213780a4e95ce493cc449cce4dea3150a32aea2859df2d40ad421a8735cc78c8c789899a571544e8e25d1312e2049e4b58f159b9194d4b115686a6f310ba40c861efb13a1de6e8698e2164d46787cc455c85320ef43a748f20cab1f6c7588404f296c7c8abec8aa5b0b096afcb50a679438cf0f40b0d9f43))
(k 9 13 0xef023c40a0e62c55a84ae327da2c9b588d31de4bc64b12268aa324fd841754727d1a69887a328347cef3ed2f215cb3c5e82f49339a6c41a7d62d713123290bb64633c418916797476c8d724c4c51a6b0881a0d0f98b3d6a1215cb3c5cbb45053124682a32a09418ad85069d4fafc858bd7784e9626f2d444cfe2e49d85bb48290b44cefa286f0c958d3573174f89d3bda613a15e1643dda1726f2d454bb602bd216172752f5dac90990ae4b63eb9768459da5d0ee994ea7d7e10f62992b120240458a0d8a1df0147ad420264a1e817690f4056a274814cafd9e2cc1329d4f840bb49967afc4650f7690f1273726ec98b85710231a4df6b16b8c30b53b53e1873f186d353c3c34d7a252c5246d3102b561bbc0d319ed6815a864af536202b56293f34d052d54ecf16633d7664886c9c62862b4d2d76c3c4c895315db1f55b5e72a3)))))))
(br 107
(br 136
(br 134
(k 9 14 0xd32fca925a78ae453ab43e95223d7224e8fa04b956aac3ec8b3c572cf1a615a47ccde29693f7dac4418549fa93ab52e4fca0c7d2755896b3d7e0f35fcb447d565fd06169914e8b86516f3d26e66132ab96858c5c4ae4ea778823d727507949cf70e33f53ac63227f013dd1716e4f88ccfc9f58a9da616f4713d08f99ac63269cfdf61e44ccb447e669f93f9693f47e82ab23e93867c9cfd12353ade66f1162938c12e44993e3c49f53ac67ed312d5ba7efbb2a1415a4daae6642d3345e5a2ec559335ba9c99a2ecf78826e7eab25a99adc51d335bb3df6950ab5d856aac919a6b75392d14e5d8f32de66f127e8b96efb13d8b8a79fb4cfe26659b4c569068b11748de269a9d3e2dcc134c60cf420de24fdf6b11f70125a8cbdd1e28c2ae822acf33cc8c439265392e41947191414fd390e3518b93253bc63e21ca0a5af714796c2c4067efb5fa948c825cab38c7de242d7e3c54e0ad48aac4788f4f99e2aecf23d2e04cd5d9e8f94c8f55c642659e2ac58972cf298cf478b979bc458972d39989fc4cf713e5fc2c4f84cafde63dd3f55c7e8208f11ebb29d573f07b9fb3df735)
(br 92
(k 8 12 0x1574132499b4cf110b33d164c5327dcb44ce324648ca2e022accf1235b90f8589faae322dc9faada6a79e88fbc49193f699210cf90a2d9229d1f78cf4589264c8fb2656e1f68f5599f2db2a1422d233c5179e88bb3d314042cab7678bf80bee5a11b5127b0f3ec4ad1f9ebc4988b7bbcb5da950599d493648465330b0d331d32935886497f132329ecfc53a170f126464774c94f1f559193c48ca5b0b2c48ca2c96a3258a648c91978a9d3e116c94b44c94e95bc44c91fae87d1c4ae9d66719151978f14b68e163614667efb67cd4978f323cfa48d4e1fc8f9993b505611566492645ccf3d2fcad8f90f25a972fc8bb244994ed39593b4ac3d96e4b59f4745df715)
(k 9 14 0x21e5f89eaddf62dcc90b776afc17eed91d851e24664c7c5f93f4dbec4fd17918c91da6728e3e48c39c3c42c5df73d12d9993d8b923538bb22e9fb3df61174d89b4ccb5db315591f3ec45ca78fbf413f2bba91fb2bb45b84dadc4bd6ecf7d8a313ebf23eb3226b7768b3246b716e67b054f3d78a541e4bb7d8b75f84cafc2c6c2c90328f2b13267a26b3f456c2fb4792d2fc44d16c907f23d628abed8e2648593253d953526629c9faee824f6471313d456461f5921f49929e831f1314f67e09b2dd2653cf61e45c9acfd9efb55852aec54626b1053a95657ec7c5385b962fb13e1e56ea7b2cf5e2ad09a9e89d89f9ea9c23df6539c5627693d12d99ac45f93eed1da97aa6f717e8f8ed9187ed048e88376a5a56cfd3d7baac1629f99853c763e2467176bc47ba3a3de5a0f723e5f87b47c8eba3de5a7176b1d4a13f3333ca999ef70997b8fb12699588b156b1c4cd1f588a7264b167bc433e263eca742e1e4cc53cfe3e44c33ce214d5a33d1f337baae6b1910f528fb588d33ed6e5f83b57ea524c3ed2d52a1c699925f842c8c99cb50eb716248d2a24e99c7491cf54a5052f4cc2a56e4f8fb58c8e2b61478a92829683eb4d6243c76c9d1f047c65f623dda232b153cfeea8511d9194e7d89fc8c49d030f7682de7a5f90f4fd369196a5493a3e4fd0f9e847ccd3f8ea5aa512387827e86652fe4e8fc55561632d09f558c95e8ed3252d3ec2ae7ea6c6562850ab3ecbf4888f54c5423e4648d193ee3a324bf3ee2a11f4396a958f01)))
(br 121
(br 139
(k 8 13 0x15512d58d246989526eb142e5b311724dcb964889254b96989fa4cb155cf4999264b56285896ac5e22be8914ac113eb10a521563492a258a16bd69c342e446a8c5291a113397eacc6090d58a6de24f49d15af10fd78acc78972a3648264b13e8e24dc342f5265353d4ea54b912626d624eab5571f1722e45c95aab8f91f1261fd7ad386c5407940d0426c9e4c486d4440ce4ca2669faa24f456462a486a2a81a0c7d56294ab22455ce4448935682d8f28f1fc6f4d8b128ca0aae3f0d788a32ada6c5)
(k 9 15 0x42c287274de3a4de1701434859ee49893c04c5828c578c4c85862a352d172f18f89aa0ab931478ab62610b94a470523ef109b8f8bf85cb61a43433d265ec4c0c12acb9a8a624a607555f90b1565fc365a09aa0d7f032722fe6b0d78c7ed69912f0b94fc9e168a82e5ee2ad8a8513e156c59f8455726295b5797a4c274c7448f74144fa5e3dc9d5fc5572bd8984f5054f8b794c2c2ad0a1375b93f5593f5ca4c4486f4fd72bd82c4c28ebf919431c40b322c9f4ea257b619392d1665ca4c63972bd97c560225abf0f7ab8f71562ad26c59fa53131013167f2318a34cbf7bcae1a434b917e2fe1a26a8aafd722b4b978a7c3c5661369d3c55a167355cb244b61621602868b91134eab66a2b49f8a98aab1524d85cb2566434f1214c12e53e2143b9c442ae4c5559bc2b45f9562fe0685ae66a2fcab628bf2145f983350ee2047755b161a998fd048f93609d4dc7d924b49d47409d9aae53e132ad4dc7de2192cf8585cb4c5c9571f8a885a3f2d13e4d8bd4b8bd558ab2dc4aa7da71d09d4f92e31d92559a7158091f132569632d13eaf84297b239f84295a87282771329f8faac4f9621568562a561629b1625ca7c62aae3ef112b5b91e16260a7dee2c4bd0e2ab17a10e9b20c8b60a7c24e56b79fb4e1b33))
(br 126
(br 143
(k 8 14 0x4c957389470d08519d66951654a5153b6c21668b99ca39eae4429323b449c5cce51b1424d3213cc7539218bab44c51a304216b92ae6a94885cd61b510ab3b97b31b58ab484519325ccc5dabf0226aa31c49aaea260c5d5a45c28ddb350ce3b547155cb24998c776863bb676264a7172ed059bb57263cbd261da8aae53e54449b04638a35cb262e1cc8324d0d1731515a54972c56789dbb45c8a54cd4476932428aba658b3109fa8e2e27e77211da9484fa9d333b67628c5999cad8ba45571912f528ad3053e678b93143b9c4ad14d5646451a7c4d49a49aac5d9352557e2fd195cb3d320855993eab0991269560b3d4e2ac5c90a528a562c65da05b1bcaba4a54568a48a3a8a263254455a8e1aa51565689917256a4c9caacce126ad97893324ab51d5443936294a74989ba95462148999ca355b162ef1)
(br 129
(k 7 11 0x1354ac5390b5b93e2e59f31172c913e4c63a0a71bd8ab727e263162e2e4a767bc4132c55b92744d9e08b5bcde16bf11e378314a744a3e2e10553ca5151724cb142e499629cc314be1e48d47853cdcde5fa256e3c4b94f5154f8549321728945b14998a78289962cfc24c78a52a3a58a737c5d9f19)
(k 9 15 0x1a7171e26493e2e5a72b12945e8214ec127cab698cf78c3421aab33c20d4e9f938c5146cf2ec69a9e2f192568593d8b8d30cf8bbc61a2eccf172ed8c92b24f0d05b956c5938cf16662cbdef190ab7b8789729f2dc7baadda464c9414ab67c4c2cc2556e2cd4a5b14a4cd135b9666f789925055669c5e92771ee3c61a25f331e2ed156f78c8414de69adccf2be4f84fbb67e13f5f7b87719276cfcf767aae261e25b1bc9e83c58b0d27f1999aac999da62b4e2e42d0d216324f114ed35b8f116ed34f87b9bc9e976629da7ba3c9f55c4c5d98a7689f266ab7bc66ae42c95a7b171a678c342949f538c5998ab76c66768522a4dcc9129a4bc4d38b84fc2e62314a726676c544bde22dcb969c5e5622f3f22ecf0ab4dc55d051756833ddb3545572c9067aad5a2ac55a04c762853cc5730528e4bd175d8a4a55312e5da1bcb71da37cbd172ad8af189893862d062f3f0c54d6628bb3c2e6562de2ed328e95853b3e4e3153907514e69b1667498bbc61a1ee939df530c593b3c1568f998ab42816c6f78a254a8283c8d344bc58b172526390514a71a88b94884cb14a52b58221456b146295aa578cbc12744d568f3bea611660c9d9e152569665cbdc4797278a14529525c8b9599bc3bd13a09dac797d5c0b33793ea727a8a93f411df3311e67bb64e151539828f27c328b929d8acf3be2f3b8ca4c5fa263b4cf31cab1a62ad2b0b089cdd4e39c16621da25f5585cc42630baac8442e6290c142676154521898a71925f8f69f95c55720e34110ba0afc42d12156532de66112b78bb4e1abd)))
(br 96
(br 134
(k 8 13 0x29c62d045992717085a0d324ac41ced4e4dca0c3c5992727378bb33c498deb13162f0514e45cb75d88ba559e22e5b24c2de668ba156219f1f11f4d94647d2b49c5d8af125649a1629d3e5053329d6e136b129449a8c4994e58ade2ed31624ec5191f17499172a6a3cb56e21453b14315273b16f2d67bec498bf67905898cf858774647909d3149333cee33d0b24e328323e7b976678691467762afd320ca56a570523e2dc9333e4e91a56f127624e7a95b4c1bc872469da7cb74289da14a513b33cdac513f0549c654e232a524c8cadd131064653f0b0bd5d98b23051c8d0e4993f1fa088f3bc47a949f09362b3c4f839926a72ed9e24e935bbc4439264f84993a8f14e9f5bb4e6757)
(br 130
(k 7 10 0x78a9c4999efb0939493e3ec9aa52a767ae4958c62fcde3ecee5891325e29d178799f2b499294ac4dccf90bee06c514e4fa1618a9d1ee8f13eb94984f9730b4a67613f2713f3f2468f4dc9bc2c459372e53210e5bcfccf53ca6071913a4653e8985ecdc9d8588ea3227e76851729313a4852932af54e1465388f49cec33d2f90af49bcb5f701)
(k 9 15 0x2fc8fb248b8b74e5437da542fe3e3ecbf81926c519eb910f34e2e33d722dc8b21e16e67bc606a745d8b2922609f93926d3538d348e6644d2148df70123e19e8d818789926793f1f40c3e95a25e9f5ca4cea29c9332439a46b713b698a778a7d0a2069b08f2d90aa70a737b3c234ee4dd231cd0ab719e4bc97b3c8e47d2f39a4d8a077329532c87762a75374a54b190b74288f24c23e66634ed175289ba148c8bd649a73308569a9c2953a2772740d1efb808555e22c49d29593170931192da7de2a70f64999efb568a709ebc4d353c4c34e27330d3a48c914ed39ec5c4999e21e97a4c1bd3abd1265ea06cf9e85baec9cb3e92fb04d8b75eb245bb4e6617a64a744dcddf7014a89b29c7d8819bc63919398ba9422ea7879f63ec7dc3c8cc5da69311945ca7878992349d7d881a657eb70ee498a329d068797e16e49a75f6cf62c748fa1e26cd34ae2e42c87bec2ec69cbddf179e867c5c64bbc67bec5293342d17648fb67cdc11f2b163558bbc55a22f1f42c8ba16b721687a2e45d0f7db3d722c43bd365193ecf19e4f9267504797277adc9f9989f8f8b985a148b92f3bd1f4a50b2e93ea58c88540d0b14a2953648cc910a4ab4d6e4fccc4ed4a25e9b5e826d0a43d2b4d13abd5b89b67bee032d12317264862a9de2cf8f828d9ec52e462d04498f167a9e1e3243255a628bf5cc7e1633c8d34c216b94f87767afc4cd5ac98986f20ca73249f0b94ca6653b3c5389d6493322ca75293e206a74cd9e5b25e3dd3e26533679dc2ee5e0debb29e460b329dde9d2e6164fa1414f0f27e7643c9f8589929c53a67576789ba275d116ad97a4e3335)))
(br 91
(br 129
(k 8 13 0x2830f18abf08098d1e54d474ebec53ac256890b3d0af119e3c68e8ca1e266172d09d67867b266643d4e43c67afd322648f19e4057a9d7d8aba64cf0995d99e9503da559ea778c742bf376497e878276c23797a584b967d1df71504cca494a9c8caeed63ec4a6d6a7679130ff3722a4c53a5cbee8e151539654ccc6170505893785a151507d4ea6f058c8489e33d0b133df62c4cf648b10519ea9de28522e7d853a74f15d8fb29d9e10f3ccde17052c21fcbf126fb0f2a70ba6491e5fa2e6f15568a3a44a915387a6e852664ce6f15809172fc22d174eb24455019b8474ebed2a26c9bc14bf04d9e53afb0a78788bcde0a205f6b12327d847cc52b233378297e991318b9174642fd5b13459217d8b153bc58b4d)
(br 94
(k 9 14 0x2ad0f44c38923151564e8ef48848ce4528cb292822af15b090a9d44cf4195552ea9d4285453953cdc539cca09f61cd3210ba09f77597a760a4cc8ba26ed4a45f9a6488fb43cf245d0f969610a34d64a745fa164e62e87aad2b311133251623a8b5490521e8910ac929ca939876a54a50e64594f0524469aa6524b477a1e2248ea469564dd446993151923ed13052667d87da5444a165a48c44bee3a225338a889126fb82cbc226c94a8911c62b4d4e8bf20a5fcfc1c5364f50a4c69a9cc3d570112f45d0b4591343d26469314f443d0b4ccb498a4244d0f80d352a0d389a1f01484879318590f80cb50a1269928221741486c24a6929d13e3ed3a4854e42d3343828911130129222cfb5fa56712561aced3ed7f4d1f65589d2861f46d2ae611c6268b5f8931fd2f69893a4699c047146d862ab922ea086f0de912660a136915589121642e2e99a25a70d)
(br 150
(k 9 14 0x8ba7c8ca0277a44ad038a75121c495a034d5c8fb56c540c63c532898ca1a264ab56a02a513d8b9179587799f1543df633e1a3b4fb1a6599be029513a26c26ddf1507da6e03054890d10f4dacc32a7d6227c4596622e0a9d5c81f6915dc142cc8b48c543c62e2e5f6b15690d27301162ad0fe319c54a1df0b1a631bec48d771721eb28f14f8f19cbb52a5b1293c50d4888d5c854e1e8ba1a6321a87a2ea31da8590b43e0243d0142e72d34a8fb1e3391db0f42c38897aed3378c6485c34949570152878cc46793185ae50d21e859f701829dc85a2e22e7dcc44893228f1758c3501828449369122eb12b62a1da71404f14a88ac6406587a453621e7d19563010b182a2aad09fa58b327d62b9077c2d0f9889b80a569a17277a2b190ed87c044aa0afb97a4c5c99e3c44ad62b90cf4896278d243b5e233d332c4eda6cc42ad2258a5f3d8b937262952e4244b14be2e54df73d1372567aed878b91562666e50d7331858ed25f330995c9df0b8c8cf42c42cd38b9f6b186869d7c69a3218e1e8f2ac465f699ae42168b2cdda99887a8cd37dcdc7dc360285)
(k 9 15 0x1f6698cf64a5278c4c3c653171db0f21e7d9a70d0bb4063a1c487a73010718cbc5da86a948b97e0f30d7d899406320de55d04204c63b4e6798790d1f676c3c9cc5de2c52728784499e62ce62e2030f3ec4e99e5dc4e5e21f2995c142b5194ad238293f19229d575d8e9134ac8bccc8ea332715393a565a444d573f0e629d667927ad39b91978c3e9a0ed879e4878ed8b91d67b248cbc444d9e80c144f56211f1976b4e5e1da829f679040b14ed404f282aac409562b56276b247da2e76bc49e90d589da49d2341602d39c83c4d32ae7b131274c67b0f031c4d0fafa9a4c55629de22244d4f47889955b15db191a6558a73b5e21e2a71e2ed878cf80c7467a1649c93c6489a4e8b1a6a780c1489a564588929c99ac5a70daba148b878882cdd9255c4e7e1e2c593905102951027894129d2b3cb161e49c7d9a7331f669a1f2b1922c459a74953c92b69cde2a4752b1f664957131da7d8d319eab428fb3c58b272d6a9c3c23df68788f22a81648811630d6984ccc469a2a8122a9155882a24ad254c578c5e7212a62c3c89a1ef121e3b62e06787a559ec912ad30f1a59f66990134e1f059790545464937788cf7d8a0cfd57131df0b149a5901a98b5a9d413b67e54d2b69c3c24267cad278292715a3ed732b8a8a58cf9bb244295a27b3f3bd8af119e77bec678859faae2627cef8587d8b13c4a953ab44c86558895a64fb40b1498a549bc061f4db2862a64ed0c54c898a55da9d34c4a62685a1e3c4468f30f62899bbcc943e2a05b7793ea782ac4868ed1da4cbc495a6f052ae2634c2ae26f114e80c163a4ad2742c82cbe322649f92a59a56a70632ce32ed87a16ae93))))
(br 86
(k 9 15 0xa710b4fd045893e67c5c26cb329e8245d6267c3c3153224c49a65624f88f1630d67a5c5d98a4b56213b9fa5ab1498934b59efb0293518b9fd0f5d89329ca8c5e3e0a38f927174158a48c14e2dd250a8fc5c778efa392d47d498ba4d6212353a2eb14fbc489a168290b4591513e51a244d93e47946b114647b3c4f61e1471f7892d0a34f4cf1f4566e938b8a324c27e8f49b3df6c910f7d93f89941264a78f8a70be47aec64b3c2d917498a4c5c18d1efb29d0ab193823e2e93063a9ccf29c7d3627c8bb3c8b94e4c94129aaf1f8591708f58822e268f40a1445d0d4799f3b22e10313103174793123a45e7b3f8799e9307d24d622825340879505331f62aac29c629924b562fb2643bcbf9da0a5885fa2d924cc2cf63148f0718ca2a7db1c7da048fa0af126653887cec29e1f037dac4206b1455f6c943885cb4a09416489d42d7f3545485c148a9ee85a2c4b97e9929d3e48c8abec18a8f27d0b13162629762154f0f0851dd2d87c2c4d53a1dd8a19c631cc9f1dd3227d4f1f558c92ac0733bcd52e14c7b5f83149d3bcd5569909d1e61e8284150f42cd556a722a558778ee7318e5a14e732ee06fb67d0c8a99224cf11de89b2666414f110a9f22a4ee16c90b94ba4d16414298c633c732ecd218acf3b91349a5c3ba5a18e3ebf4c90b2eccf1670f18a5d89f8f8b125b1f31526f11154cc51c7d0e4f842a8d9e2925cc641b9163991f42d1533cdc9ea168ac3d26c98b8a318a9311d46526cf0b9588912c49367cb5f72f)
(k 9 14 0xbb2fc24c63a15624157a4acc4112a55f831d12a55d8419a644a1434cc79a8c782a4d631907692b465273b47d522fc7712e5fc7c90a4d4a21463a4d62c50c598a32255551dcbf13e42c665a42d19233492332d226879133b50b8ca4c39896c2c4fc6506465271f9a858d1c5fc2cf70c6bb2167ba7c31c699ee6358a4e0ab9080b3d7e33c8ca657632480a7d722ec9f33c76c04fb9d82e53eed26478993178f8b93141ec573c4bf44a943b4f6c911f3252d3c4789728fc65da9f3b8ed10f67aec3c51244d0f25afb45e7a45d0111e78bb51f8cac48b992b94287db4c4688d8792e7daec3ecca23d8a232f13ec78a32d33e887a26ed0a99b9a71727e69a5afb44ac487889bb52e21e8cbb48cc5d926984860a96a2422ddb197dae5260c98b93eb315614a899e8ab80aec5299e1331f55b1429d0122eed59876b3c3b59e47aad7645c9e8fb3b60286cfc9ea0286cb41f67a8091786b4d62031c5cca789a6b104798d62ab62a1445e7a10f769f6952257614e650ef7d9561961a3be7a699f453880c3dda11e633bdf63248d2a4ef0be4f9ded38ba25621f62ae2e27f0f34cfb31ac4195561c47da2e6569aa58a931da4048bbb5661f6a522eab5d8a52642ba1e8b8a0aa63eab629de72a3)))))))
(br 119
(br 94
(br 96
(k 7 12 0xd320ab7091a36b796bec43e7a82acc878a1ca60aa713a10a654f9414e41650a4cd2748cca49d238288520df76113a24ef13ed23428aba0cfb52cf54e45c378a741b3c438246731737a8c699ecb720227de24048bb3da71b4dc34649a634d8647d1b7d90b26e4ec5c3ee1f0102bc3d8634e2f293c67a45cc30cf2ee8a9c9339ebc46798699b4c67a8a2dca79ebee1a95)
(br 126
(k 7 10 0x28a16f1b5a873828a7044c7d6a3c4d316a91912b799c6d2b310b1105a4a462a34c2de671b14e99c1662b90952365ba6c2eca65ba256a194539dc8fa2e91a369b788831129f1ee91698a0c54f74a57f0d)
(br 91
(k 9 16 0x1157dd8496a2b410fb4892948c85a27333ede29512222e7da154122e85bc65a292a1cb448ca60a12e4692f5f88987d044c889a0a462ab90994f97610a7925c59a6f0f2ed1207944c3c8dbece2266fb2ec2edf6a096a8913a16b49505131b12a25d052d5133948833e37650f33d25a99a75e30d0854e9524c92212246d929b11b6490d0e71b5fb3ca73e833ce44d90f539c40931cd4f0f21e5dbecc9a2a14679762150d4b616b5026cbb24cc3454b453a6739328539e499cfd2d399333ed2f4ec151213d8799297a143253a1f4c9858718b88924e1e1e30f3250b4519e584bf4e9454b51229ccf9589fc2ccf97c157225a61236c92168790f8690b3ec649f7338d95c30ae48b8c99987919cbb324917da7487a522529e9e54e21b1b45d9e1e4715d83ed92852ea714ebc52b310898786b9188aa24f78d88510ab311264a6cfa1ac9b12d5c8b924536972725cc148290a4a91d2ab1b4db266648c2747345512215729cc141ce36bf5388ea750f17244a9b1511d978468fb15a6cb42949509b64a163a25e8525444a965a2675f1124dcde2b1b7d83ec6c96a54a9086ce449c6d369114152636474998ffb1a6f15b085265b2f4292d21b1b9ca256b01)
(k 8 13 0x414bf2541ee9b31cbf27e0a13f618aae4399e2133314a896becb5808fb34c8aa16bf5c8414b586cfc1a71758acc399e2808cf0d337c5e1a9b1a6618f14ca5672a304359e80b4d3e31c4999e2c50169a5d7213749922b521680b2480b4c4988bcc50164b3d3624c989014990d78b3d4e09396ae449a3e24cc985cc48ba1642d3f0d12e6494e324895a9f701599010decf254a707dc048bc3562b30de405a6b922a4dca78599e24602bf518bf078a4d9e952aa4c52a0c748d562ab919e14d2319ea35fc35331b))))
(br 73
(br 126
(k 9 16 0x11b22aad2368ab148b8ad8dc346391d4351715aa4c556e24407544994918dcc59f3722e13d8baccc333d5a2aa89b3d2145d72c9192324e22aa7d16f0d25e9bacd222369ba66cf25211ef75d88361897a6ef74a5668516a6197645d154a5666f1065d992c70b9a6955535322e6525162eb1ab90d23c554c95c95a2aa915ab3cc714e8b91d94ace76292a6a76b524317099338b125e2e7baec5a9fe9db1c5684bd54c95c899224b92456acf0f27b8839fb0e3f190b1898b3448b729c6531c63acc308cf3dce258a3e3216267cdc45cf79bacc58a3d5a256a72d48a895c553f89d24990569f47ba3d9e25d6f33115a4c5d7226e95d841c51e9b9726f226c70b74495a2e4c395ac58b0514e448b74a88badc8bb3d7215ac32328db3cfa26e95a7699c65130f317252232b52e59f1b479131278ca2e8dca56630c53b3d1326e99c5d1b8692b10656c345bc4c3aa565d8b156c5c2dd5b1b6293b273170aba651733aec4ed6a2e532c7064c6c675c8b93149c91ba4a249fc656acf8fbc44ad4e0fa48c648c853912cf8dcc447c356a4348da1aa7588429178291b4659e910cf8ca2ec95c88da56a729441883236a795ac58ad3)
(br 141
(k 9 15 0x22f0f0c58bbc4fb2022e4814fad42d5177b93b80b244488f8091722ef1202fb123195888ca034d14f3b21b174f93b22ef742d0164a14325163c4c98b87896c78a02c95a94d25ca9a1d177dab48088ba9d62202c95c84b93b4ad4eb162b4c265018c880962852656a42c59c6459c0442ae592c70809f678a9d8a24444bc45253f4ee330108ea8c409928525619da6999890d7889bd85392729ba8c3263a8580a5423b3798881809e2c55a878a7c699f61f7454b5375ac044e8815ab244c4f15a92d5552228a96ad6024049d22e9b64a144d52e5a8f11372d4645ad5522995c81166b191224b48ecde02b5096c056a8bb248ba6ea98b932501192710ce81a69359fbed5acf0cf45d92789392ae80cb56a2032933c11e62915aad4e562032db9ad455e02254ad8bb2486bc4b60ad556162459e62bc4679495562ec91154a90d33c67c555a1631d2b58a23acf80ad66e1f4428fa4c8858b9ac3ea1aad0d6a09e2c50874a4fa15a858bacd2e5148510e28ab1254c521652a70c53190b43ad44a96a62a6486a62858b92565215a95a14224adada56b162c5e1e4048bc548082b6b6cf067a9c050b2d080d4e1e9bd95f6b7)
(br 91
(k 9 15 0x20b1313d64a0a949e22d4f186c5c6295a589053c4434f129ab66622ec595a5c3c48ea1ab57f84a90162ca616314949372d8bcdc1624292a62ca4434f1a3c154e21c868b162c156a4dd532a72b619313144dc353227a868b131693532ae2c47d316a72b8bc3ca39474acce45d474594721e808812462b5314756d129ea028596bec20ac595a624ad13649137892e16b159b8486562b6671d2571544df625690ab44dd3d4ad02194478cb2b58b1495a530107d2544d96265a3cc61e44c1e2ad5898b170b182a27332273f095ac60a5a8569732b4650a21495ac58b0f0975c895c153743cfb409190b995bec16b5395c3c2cd2e5a8f33758c5692117878b978cf48eab44150f9890f80cac2530f3de62808b92b5e31931c948f143e7a21ec510f8bae6564dc8bb24f1569452d53f0b5479732b22a5acde32b1ab8266320fac93ee029b10b43e624ccfb80a5445c993ed3643c8bb250142ae44090b788fb08f95a1ec980ab65b4d02568b17648b92b4b38287d404952b56a20a2d62b571213c62e4056b2d9b88b116ad15a7d12b58a3a15af18985c98f0522ef1abb1443a5282929414fa42d294f4b18bacd2e4e5452328093d4650142cb5f72f)
(k 8 13 0xcab127e21b3f7d9e221b2745da6c31764c50110196bec87a2e80b4d869509bac42c4cafb162f116278ad586113053c59e044b3e1b271870f0ca78c5da6c522e438ff2ab174b89b9e317649172c48116a7d90b47e2ef133840ad4fb0f758c5d1e4148bbc4fb5d91f45d2d22c2d63e8ba8c7d9e220cfb3baec6490b47d6a828ff4350654c62bc50d8789ec3d0d47df73f10f93a2e4745a9931f9f8f11130196a3d8622f051614b49fcdd0247e02b522ec912147e7e4065afb67ab45c98a4b8b17d844ad59e22ac53eda631c31e32bb073989e23ed769510508f5dc658e2328aad59e26da6b920a484cf7d88acada6c54c878a0c62a5cb525afb04de2eb14b917649015a92d7dacc1f52d4ba0a45d924dd6122a96c056a5850148490a032d7db3d5b2f))))
(br 66
(br 91
(br 171
(k 8 13 0x2b435a9c3e90513e33bc54e7b0b92b6322e4ad8285cc15928b0c999a2e4c98a20a8b45c8098a44ad55a11942c6f99c14b52164c62e8d91b45d1947666f1539cc8791d46517649e22ed015a880a5c89a328bb257243cf16287d047cce328290164a2c6288d90d54e1f2d47602b55698c789015a8b143d015c84593b1345c4c50d9493b0f46d4e47480c6c3993d31c3cf162a8c9ea6e82a164c45691f3d8b894a564f52b98a9c328f21cc639ea3e1e4cd0b224b53dc47ab4829174cde2a78cb0c4c6361ef5f8c90f3dcc530cc60c329e7a44c3c30ca79e89ea9d12f12826194553c66524b4629130d25aad0c1475318788eac5933d1295894e43cf1858a2b24a2a3a8d7bc662eb3)
(k 9 14 0x10f19233e26878c90ba6529cadcae2f310539e61e78ca494a2643e2f3d0c798992788f18b894bc636fd029d8a798787940458932c57d87dc051715acf64867c045194e4fd1b95b156b1d0c5a08b38b88bbdd234b89d28a794e4c121e4888733e031b7d9234cc870ad998ad62c5ccf7893322d3f266f718a29d62809231b5ac3497858a1c9945e662ccc94345898345162b57b94d133a2a9a8780846d229721ef194c6444c4ec5d234d89f9eeb9958539873f14e8b9872b48d5a4a499c5c7bc8c91a2e809732ba28cf3dd01224679eeb9123809ee99ab65e1fb3312258bdd018cc1487897272a2bc62e4360a4c53229b0f2564f898a5482a2eb9465923c55b330b34f992186f156c2d3a17286d048c84d98cc32cd12911724c88f2e51b3087b1948bcac5cb253a44cc5ee11e7da9b1943418ca38b8c9619314356a45c997da542056a18df6ad5d8ad15a86a6c4a93312f173ed3645cfb5698c45d922448bb25362d55a7322e868f12d52aa36790b48c9ba86ff0ad2891b15b0f3190f42e0b410b25c89b2b41f53651236a698d92089af8de634b92b15b97a6cad82ccc51831a45360e6cf56846d926344ad41825c98e9a2b72f8291b67bee032d))
(br 97
(k 8 12 0x435f669a9c329e22c56a45da6c526e8f93d7d91f85896bec47b24f18b84391f373c61e1e231cb323d6349828f10f144cb45ac7e1a3ecf10f196c2c3dea69b9e30f2be33df6244815a9e30d216435ef05a1ab44fa3247c8292ba2a6b571e232a324663f0d5389f2167bacc6982666b578ca9d2a1e4c91ef190b178c3419335434a620c9ab251f1f08f5d99e2769a0c943a7486aeccfa1cb44f61e22f555343fceb358c9554648f82d5d5ac1078c9e1a266a73de320915694e5b34e2e4ac628ada48d39ec5c479762667934d4e7bc66ae29c8f2622c632b508f56b263efd)
(br 103
(k 8 14 0x6396ac525ab90f134d6222ef16288098b61262808d39c9fe895aa8c4d5e210127e1ad3029a5ca77d88094ca329da6c5589010634b92280bec4d656f126a95a02d31161a689162534b899b1d174db2572272595e29729c9c9e33312dab98c0899abc54e732022036b2c33553b4c4a98a206024750144a8d6b1b03590651b4d6213d64a5c2652245d929b5c8b924e28f0d8fa2e31636f11334ee2e31636d35388dae43c62e8eb143c4d39c88dbc66b0d23646d3b47ec244d1b14e4a9bd13315abf44f8c93ec45d477d90169ae53643447d1b3990d41bec2991f39a1a26a93c3506f113d8ba1a435358db4d4ec1093927484c19aa9d1782852537176489ca3a28cff32451a065b015a9354844d8e63fd0646c8f31ce40c19ca42a73990d41cec60831906ff8093340cb5f6ad)
(k 9 15 0x4489b80b1c9790d10719232fd53aec8091742c48c641f6a0a24a73790f018d90d0de897eacc404fb29c97639173ed76ad10e2369140445e5e4349ec5dfa14c998db152e1fa8dc5c4ee368753818e2f053ec319f6ad5d853106c514e2256a7da331b18a4652353bf42867b232ff4588320a91a327b539f6ad6388cbfc69a1c3c636465fe34cf11951943a9c9d91f4bd1b43bec2a6b9ce50f1499cb4e7a4f485c6d123f63219c4baec8ca7a912b456d1ca53193d4648f90d41692ad43c5d66b11013f5724d818d1618d2e4d9fab91ee4b6024cd013dcf623b3347c1174396c05fe2860f62b9d6aa8b85ab58e3f5760978f8c146e022b4172f77ea369723e525ee8f8b98c25e3e18e4bc6e024f62e306166f1173ed5a7b92f46e028759b24435ee80846e022031b86a9d8246d6223d0d1314056a9516a21b0560a9d7640424f1f42e3689063415127b9f446e6226c7ea36898695a23c96d5cfd4be3234d2f292fd119a2a1ac19ec5c05b30c6dee46e02b50d39d8699e33d08f9da4e4d6af196090b1e289277198da9d669f))))
(br 59
(br 91
(k 8 12 0x69538cf5c95a4047d992c14e994869017d813b1799c35297888691280ca57ea50895d848ab59e21a8714ecf80ad44c8489e2b92b6661bc95a1f2953886a4481102ad22576122a7122ad286898bb244c92b6669d6792b43e03050b5414fb8e8a310280ad451becf18d89cbec26502b517618cc356bc62e0a7266a6732524c912a387b145287322cc3568a5262b54c89143c246a7170f18bc2c529e2648c77d864a56b921aad82ccd3a50428d12b514751bec95a16c309b9b8a6a549b378c77dcce022d54d1f72f1865a88ca1f4d7d886bc4436a69b8ba543c58618cc37d96aad5d8ad2645a98c8b96a7308b2ed2a414fb4353616a7da452156ccd9f2d)
(k 9 15 0xf746c1cd0d539f6c13f52f08da8cc180851bec86a658a3f51b53bfc418a1a0d5a51c2c315327e85fa1c4b94e45bfc828912254312e9996c2d5ac70f604b98de31756837c5dfa18a7d8a337c5d82bb05cc5d76202bf22ebb60843a2cfb1ee808809ef1947d0e405fe1ee16c756b247b8a1a9d5a0ea20e76a76090b4c8b51330b51917102b50a3b194344deefd19282851ae5333794e25482ae50d8bb0576202b510d53b05a69f11913ef134d722024893e7334d6a2fc25cbf3c63669ae45397e69b1444972628629ccd38dad532122649172653eb920a5f992a92364ce328291746c62c7de245c9dc6da6a7106629a646d1d4648dcc44b89dbc5071f338194ff99bc439a2631a329134d1eb57e83ee323ee1a9d1053c4d34d85fa653eb91194357e8faa41ce368c839c7c8378a0a20a8ca1a837d93b19c37a769ac6da6a76083da3f130c9485014b8815d94c25e2e5a8609032d7d98c5f9015a91b7d8b53253e18afb2d5322d497a868dbed02732328290d242c54c9015a88ca1b3b2872d7da0d5acf16a6994e2d4d3628b5414f147414ac780a1a85cb448a821032d809931f23a324f18b90d2ab0b4065a25a8124496c048ba02fb11ec98fce55a21abb1575294701101649f71f2328fa9c8c8fb3c50d23286b3c9b9fe86c065a11ec98fab58243493c641ef4b568d33c58b1719229c9528c8f8cc7dfac3))
(br 52
(k 9 14 0x33c7bacc5d98617f0117eb9a68cf30e72a313a30c5dbed174a9175281953b0102bb0d3380a544f9464a8954eae69a1e23ee02959cadc3c576232f15b81470b97885a8e37192370d5f842d7e9f46cb75ca64808cf13a295f7015f84eadc9925622cca22c995fa7d72c109985885b2480a168b96a9f5982665eff5d8972d48aa7447aed6e2dc5196f4d29a42d154047b8ff0d9c85b9ef0da1d2cab90d9c91555442d0e7bc3687356188330c404c13e915183174790ba187318c837dd2c2d522236fb908fb609659e25cfb216c91322edf65aadc3ed2290b3c123159c90b43686c305dadca1906cf7d94361c058ead1663151b4c8831f6c72ecb35683c58ac71eebb7e8bf608b33f4c110b6390b59ab5920e6ad2021cc8386b047e98247aec80b4c2d55a60acd3e2a4324a669ae49909f5c94e4750d4656afd14e3ec39afcd35c8435a6a762b045f92e324fb9984b94cb55d8bf324b523afb3990d41ab59f3b0629bc7e95a633243c4a32652a2329924278bf4c15ca7d7646c8da2ead03f92eff45c5a9f68756982c909cc5cb5518c92d55a29d829f59814dfead27c56a3c305e2a712a5687dab51ebb14e464c90a722ac79cbecb53055a830c57891543422672f15aa8d9e18a652d45390e21cb55192d1e4c9478a0c3479062a050e4fad447b2686ad122478a35a992fd20221a8311efb11ec956b05871f)
(br 45
(k 9 15 0xc66493eb30b539b3c46489a664662ab9255761ccc78da644c8c911e33a7d7645c8bb2478919538b94656a9f5988cac4c5132b9236b197262a32a72c229d124ce32b56791961bf45d8f1599924f93520c9ca36fb04fd85024e602b5117998b541b259e14e3f93916a64d0d0e5361ab42e44c9198ba553e3fcc904ac654e464f18ba7d66193131e27315a3c54e83678c915a538a7192874a94d86c11336789f33d6a5984fc644bd124aad48c8bf4f869b3e36b94c895047c5d2a9f0bf4fae4619174facd822168b2cca09015ab1c42cf74c96a59a7cab844a1c338f63c6aa7f27e722168710e9b88786cd443c7c45532c7a1b0c2728da44c1205f62d517102fb398fb4191b2052113ec19989113ec161b3d5a102b92d426e667da542052a4cd7225495ae53225ea6a6c9512a9930bdc3ed33608535363ed7f0117eabc3499ae41f5727dab60a15a5ca44535f626e67018a8b33c40c74da3bec4a517ab856a04c9a6b0c95a325692f53537334aa740b3332657210d8b8917dd4c46d23334d83cc043ecb531a44266637d96a8156b3c3ed172644be02b5a987140432d36663ed174ccc3264536669b4a87b1e43ca64434fb4d91e8156aed6f2d)
(k 8 13 0x3fcc6202b52c49f32676b309ca02b539b3c2d50620d8e0de530b94b98c3199e835d9869909b6494a20d32318fb43825e2e635d89f1923191b43bec9087f2c49f9cc5d660a631a5c318634b9929b0817d9015a9cc7d8c92d463beca6202b5a19193ecb597a0d9e087299e44393e21c634051eb510e25b0147b2586ad2325a94e5d917598b54f88bacc4faed9220c18a8353bc45497256b2427c873984ca54892b51941ad59e2b4950b13ca3c4c8b147ad4c961bf429499378c94f8f111e4ab249f5983252b4327c86a32a72324ca523262e8f6184dbc44db243391953a0d9ec1)))))))
(br 125
(br 91
(br 136
(k 8 14 0x959e4652d51b3c449c3469a26bf18e0ef1b09599c34c60ca8aa7496c6d26ad25634c4da4c6396ae44f52a27a95a9e1a5c89ea949ec555a14e4e6bf3d3b4a496f9ec551e2e5631734b21a4ad7218c2e69a9356d1d9f170a5ce67a465014e63624d5115a4e54e29d2b3d1530c32ccfe49d9e5a57e730195843656b921a3b88f1dcc64f526ad99bfc8da020bf10a77a3a870128719968a9c048ca022bf018d972ed2025cc56564045ca8b479884994ead404568cf2ec934a8ffa19631675f95a8e4728e56879304d353ce67b0f1398097233c2735b80cb49cbb4918bb33cb39ccf52a2544f562ad12d438bf5ec054a254136cf64ae426d9e9cc068a2544abb4a2c0480ab56b2f)
(br 129
(k 8 11 0x1314b44584e9ed5a3c48b53c742e463ab4f645c54908c526cad8acdc478a75fc9c314bb29e3aaf9214b6a60f18ecc52da3c3c8e9e26291331d5a4566e254c51312eab4176c52fd7c2ec5dd7d5a8f0c97698abf938569fc4f51556a3c1228b51e626293156b3e2e33d192569bc044ea6e4c56a95115405569b91d255154e829d0b3d78ab44f64e95a6ec587d3412d9ea62897687f2f45ea260224278a55311492563acf19e2f5314e83f99f4540c057e2c4788ee5451ebb13acf2464491378cf487a5a33e3b01568958c1aaa03210bb1e6a2609161e4b0cac654ec758a55433e6280d143b61e568cf80cb4324ad99c15732f)
(br 94
(k 8 13 0x97a6243d1b44bb451c4993b4d87895d35fe10a9306f42a0a8997c048b810da3a6f1d40636936793d43451a9a52637017f8a312180a634d21a98a031b87a9c1c63a50d1b8a867c74f14bc48a434d21e979617fa267a3b4978d387b3e622369129c87b3e1a43ca0c9c95a5b4713a48d34166898d923224a528f054ecbe02bf0c9979fe193171270f11764a1f2112f4ce43050918da2e24e1f2d13187c359e28ac92aaa2c5c8ba1f2d7692d12d4869a95282a192d97c1497a1a43d2f96a160233d0f24ebf19e87cac4e8ce4d916891fe20248b3d369597f1b1275f863556574d19e2349397e7fa24679fe7d80d862ab9)
(br 150
(k 8 12 0x1171173b515488216569bd3602ff1264068e12753163479c89529301a6c3c8c88ba251976919112871130580cbc3b5fe10b1b10a18cb34d67842a0ab122e4abb5150b66989b49b3d22266a18c723285a6bfc82cbe02454679269525e5269ab387ae40b1a1c550193a2e464bb0858ca0ab1085a6a0b01978a1c35534545352608fa998d0b0116656d0131ac61e126b14cc408c62e58e52d2715286a9850cc685a6c05fe4bc638ef4312a808b92da861fe950b6b99998c44877488954c9029367ab44368e7fa1e3f8ff4bc609730f7694714787d342cd0e82cbe0221e9798c97b4d9ebf)
(k 9 14 0xb92d68f086c4d159985cc550d9584a94e5ca032b4e6364548aa273919225e0213d5b1b9bb3c584ad8a83058a56d363a2b5018dbfc449479895351e0213aad04a94ec18eb145693726d2b3125701a68c51459bc349ba73014c6370f20a26705589134150d6792b26c978bb7fa1f190a326e02305770d1028096218cab1569b60c758a46cc123243ccf8db4c87a328e8c18693318327a6867132c10878793d8bb4e7233d018da5445d9e28dfe8b539274bc97c0497bb493a724165e87d1c4e51245d1d203059592f18278993399e9fc95a4e157271da9ec5e722026f21e36a75982acfe85414978ab41672a5112ed12b87a4e237059784be3b2725f0f768a3cad2f67afc4e62e5f86728e46c5a90b399bb4d9e24f190799cc751b7f8ab22ea3060d350a52acca695351e72d387a9c8b9475f8636785364e8dc75fe49c8ed0d1b2362cca351d83398788dc6450cc6519671d2364ccb340c165ec53b84f4c59c860b24bb47c5c256b98aa724e48ecae364549cc74b5c6e6e112959371b18b398bb3c8c8c58ea2a23a8ba9e722571d8dbfc2cca79e93d4ad624dd2b4d947086b3d019ba14b18d834cc119c6d5391754d4746c55b0566850a398c8d9956616c6d53ac4a99158b8c1a3a6e730f087808b13048976a0a193055c91922e679331d1630562cbd2749)))))
(br 103
(br 86
(k 9 15 0x5443fe433f24243d474de3ac127e4e68e9b8856281954f3f4dd474d84ba64b513744972513249ba066b1b08acdcff4b89bd0d5646447ce52f098a0277878c54d6428ad0ce623a8cd84485fe8ea1a8526a8ea32273433061a7722a8cb1d064fc6299c8ccbc5491d4358a31632c149cec1dc9709e8acdcff31cb08c76299c32536324c154a3e7244c4b8ef339786195149d1c18e3baae26192aac4cab318e626e3892a8723c398b6a76182e52f5546498aa2b510e33b2527358dc7c7f92258a1a12eb1545215c89ccdd1722e82cbc97cd44558e1070f1030d42891304813bd0cfe1fe6924c25499288ff488933fe02609dc8d841a5cba236912c66a077a1a44c17f8c14998cc78c90d05b58cd48d8632d8ee5d11b50c8386a0460a4d372d12a2ad26478a70ab33a4d8a26b19055cd54f0f0c7418c718e831cd4f47a185ca0c1c5310e3614e9355ca4cbf2a28f97c0c80a5a9e832b1d0f3fc193438e951958c796d1c3b98e1931f4fcae4b48d88396d1e1a9b2628683d926ff23e7aa9b291d5352d0eaa889724c8f8eaa56a4cc13b47b09478dcac4d8ff23d533d17263a3625e1e18c96b1dff438a92f4fc3892b1b4347f887a7eab4349fbfcef67236584a8ae51b8f8a8ae65e127777fa5c3c99250dfe5a52d2267b8684999d7225c9b1615a992938dd1c38903267194e83bbfcf24ae362a4262c38d9e43d926b54667ea70832e4a7a193340d1346e8e11e41ae51329e7e226538e2ab27f198fb1e6b11)
(br 96
(k 8 12 0xab153470834ac8fa5a9b9b82550549c64429269b8bae40a62e5071f4d92b26c8f91b8b91b3baa52627f214751f2731710620cee49cdd56c521a8ea7622c39a557a4760610d5e886a143da562343122809271b4d89ea547511b40d164a91e49c05524ac446568f13937a224050d21a9549c6da60bb552868da8a752223b83991f4d46d2695416320938cced3d1322e5272b1373fe3a909ec8ea2622e8faacf133ce41ce764750a4652147607431fea39a68f89b2151f49c6d8aa7)
(k 9 14 0x69c6495224819a6b51023996a58b1424e2e44d0f127194bae40c74dcb6b9968631727312b1233f8cb0e3e26a89254a922eb9498c326ad311961c7c69aca8fa4cbd0d35390da3afc6391a4d9a68f88d34c9b5e91914ed326d26b90815a87312e4aceec38f9375cd2b5549b2aa8ac7d6123f2149b15320f2bd30c47d87352349b0952d4b1a4b4ca28539cc6312e53a1825cc6890634b94f2b9a8631d4a3c3c31e6a9125b0105363b253645c6726c80a5c9aa9da6b91e229e422e6021e24ad62b0cd63e14eb116a58c0429e1e86bc692c542c6c5a84aa1c388694aa5d520c6619a73f16a4750154a5d1e2b643e8a5ac6421d6a95113a3c353217b1512b8692b3507946d3210a9aa8a4acfcf69b1450938da56620f6389d61a1fe3fc3ba398e790cb3f0659fa3e02a9086a02858d91ed31011d5524c90f13f43d62759a8a8a8a8da7ec34a887a7ea91221ec9321d528f5ac654e4b535535511e2516327117e7f17e1352e53b4c34e2e5388363a6c25a97a570f0c64597e4b53625a5a98e57474b895c3c789524dd1c26e8a9a96b3f53933137470c920d373f639ec0534b94f2b9a895a5ca769886bc4a2b24b290da38c751e032d4da1495869cad4e3248cc7d8e0e7193252b8ba3d7311)))
(br 95
(k 9 14 0x55c3c49dfe49d56c5454a39fe2ad772d10f49d570312723286ced2d1671f7f89d8ee1bca781c9c628c53bc7d56c118649d017f84cb0e8e13226cc380d1e5a0539c69251e1b2713f9392da3c057a17ab30ee5ea8c968992b66aab14e4ad019384c95b3515a80cb68ec38fc6c76a3e808314d32bbfc4b6027b3a86918a5d9dc348ef0117625d8a4f47fcb602ad10196a06c1318a4a5b01828599035d91f6292d80ab50e28c28ddb3b40c43c7d9231490a5b1f1465aa76177199683ba8e3e81bb532192ed0ff3a93a2bc04995ecbc76823e1a96c8e023c41cd4eab1493b501a393553b0e1e08f8ac8c91aac14e9d51887479478db0e3e0eaa52f41fd2e172bda3bb42b576255da15352cb54580a1e5e15b3d5242556661c7c5592d5154a61843a94b328d1a4bd1f27b1d549a7010e2475565e94612a9a9c4a961a9c469324388728cc655aedff11)
(br 99
(k 8 13 0x2f4b329c6294e5ecfc8f147809195385894e80a15722ad8aff03150eb37f88f232a761c7c46d018f8ff1526526c8f8a97fc044067e30e3e7fc654e2c4ed17b011928cc5c318f6ff5cc444b48aa5a24eab81d0c2ac96a961a9aa2f113f881a235f111465625d9378a8852ee02870aa98e2b1722e939378aa02c3478ab30c3f98b1710143917405868f1154050e26ca8abe7f3155667186202872acce30d1f11136598afa3d871b8f90d454aaa3215715a18619574380cb410e31acc44b0e371f08dcd63e14f334040ff2d26c56868cc45fead)
(k 9 15 0xa1aad5b2d2229d12f46d0a3148d8de2334931a15118b97a464ad18a56c6d26444a9c6d56b311e47d472a5198d851e3f1b62b0c122b1223014b88ca64c11264bc457628c4751947d32bb01634949a3ec34bc6cc16291f28d1106396a232f0474989ec66222ac9314a638fa5c45c88cfd568f0934462a80860c9e3ec356880cbc62a031b18a47d114b65e16262d1ca3c7e36ad0b1969018f949435019d91931501978b12ec34e8f0188880d1e36a323e80880d1c246328098b1f8d93b24e15c32ac5a6bd5189a98a21d0a2aa7149ac55a9709dc04b19389c9633b2b827701938b18bce52f3f8875d89d1da80b048a92780c6d2625c2c67a8ac5e224ed2d22f3946c8095f5363660c9e3e8f59bfc4f67e17a6f518ed4f5194785887761926a30ed429268f9c93143476c6434c8d51cf430d467f27a2a55a9585dcfe328f888bd1da6195b3f2228f8d8d323651c5ca8ec11731126b1b69a4c435a62f4a3a7b391a6936089334e2231488bb6371714316b19889828daac6995a25701047a4e72a1cf51960822456aa4c5b2a4c40552bd8d8951c4a92569eb4c9e95b3527b1988b0e1e0ceab30c61a8c23d26126c518a56ce48ca3d561278ea3d1961b044792645c8f5581e66a8ca3d871113515aa9039a66561264f1dd5ac526a14d544e75f95a7f1961c6e3e47c55b05112f42333b4aca38889cac4bd2ad822c442a1c93af4ab0752f4b6938dacc1dcce47d5a2b48ec045ec35196088c8852658b492f48c9353b8af9ce571f8d8950e295d0c8695a55cd456a02a926b1988b0dfea7)))))
(br 128
(br 95
(br 136
(k 9 13 0x55c8cc92b72d06593d14435311d68a16e55acc8f8ad045164e91a5648c52d05793585bc9d2b0f693c8e1a2a4950cf54d1662146952828ea95158fa9c19f275492716649d1f2b11ea0c7e2a10ba3cb52312d7fa1f2b23a86a6208fb2d2e5a274ab33c8723e8b272631f4a9271ff2b23e93aac54af4f352b0c2e493a5ea913e8d04fc9c8d6085196f315c9968a232a0a8a7123e3d92710f3f24e4699cad98f2d47a043586b47a3ec15284ba3c1ee169388fa8a0423f19baaa2b907b4c4a8a3d732d4abb44ee2a11e5b2ce3a8682b48f8fc550da090d9888696647c9d2f14b67cc68a14a4f96e6512b47ea2a495b11f1fa0c547f98e54cc717667cad5b47cb42951e254f65bc35222dc8f22a96ab48f8f65b8d33cccf4790b2dd2a18667aa50b1e6b75696c18669a3cb743a76679dd0257c630b67528af308b23cea2a4a2c2cd340b3d72b5)
(k 9 15 0x19487a1676a548590b9ba565b10f42e5a7708f554c59f91522a7f18aa718b0b9bc0c29d1a10f2431364bb52a5062abd09f3489f3b89d11f37ae57a4545ec14c525a22b135e913819bd6e3155a33c42d022254a772f42265a23b6142cc533e062c2895eadc5492d5c96e26f1d23f2d67ab56a49c93a3e2cd1fa3842e5b1f4b9a43893b1d59247c409534d4f9dc23e955c952bd067c4cb344831d4ca3112b3968b31670b2ab135e8b344d37113aacc606b776cbc458cf1a6b72b56a2cd861468b0e651a9cad81c64ea32dd1611f274dd872d348b334c69adc4094d2dca548a8c7f99e5256e8b044ade92a70d34f8d367885a04a55185d4b56e2cc39b3cb756ad4939059589151e6e123274de5ac33b852956b313b27d66b52b4538b516a9f2aceea304a5132d3b89f24e8725a77569574dc45683273151ec38f8b92821a69561a4414e8d22ccaa911a5751626f5547d86539c42ce0a1670545435a6222566869be82117131cc4692aa35388690db0a256ab75ec6c5e8adc6d137b8c926259af65e40ca8af66e4b4c513e274910e2895e91b158f8a525acf14156a3a5062a33cb716640974ad9696c63a6e5bc0c175225044d8f65bd8512bd5a8f710b59869c6c69a172d3b8529668923695aa57a81cdcaaa822a50b0eec59b8710eead077a3c2e5b1f61bcc8da06a39fe1dcab9d44eeb6b0c145b956c59390d237550de679567511b42e5b0516ec59b8cf27ca514a35889ade1a49d374ad8a1a6cf106a59d9dc558954f94b1f13e6796ea6c0d4e0d23b88fd551a650ee9689f4bc81a3ea9aa9d44591e5590326cab46b144b51fa387747c47cd68f23e87aba95dac1))
(br 83
(br 136
(k 8 12 0x27d1f3fc5e8a92f6beb71137b91b7f9454564e13f56c35158faac5a88f55855d0c56a7c8f14355cfd8e4c49f93f3d13f157b89f30c4fd15a191eab8fc8c5584793f1d0ab4fd164e2469f2468f7b88e96b0d343a2c9d9e13b12e5590743a2c9d2b7f8a6c6d3f1fe618b5679274cc56cfd571d8fc644f9134ad1e13123d3e10b5f5bc4dee51c428ef3f15f8da1a5ccad9ed324e49d1b4f452a621944fc664f450bda993e93c568603cd3636ed17315958b92731b17255c563f0f)
(br 96
(k 8 15 0x61c7c3a98acf1265293e56a8e1d45ca5286a14768eec5679452725e9942870d5ea958613e8516e679dc9308324d9f0d1264652ba2b0c9ca5220c9ba393d4ad86127398dbb4f30f1fe8f945294c510aa298a17a851d6aa44c89a065eadccb5d17a3bb0c5287762ab48f99f1b9b9432729ea9aad18a24d371b878a518a9310fa18ff54e3685085a19664758b3b21f0310a5287762c7e32ab2563dc4f9570f22621a958db3cee21eab08f4351b87a7c43d1b3caaa8c91949c4acb70fabadc93a263b6564dd2b55636cf4288f09b3bc3c3ba4e8db3c8791b23d0d3b59f2b49b4c4f873256d35b88334d9e43e7612b47bdc3166e2a68f95c3c93a368988f95b3d261377ba1eab2862141de87297b9434a461ce61e679957b05)
(k 9 16 0x30c4484696b3f8793f22e0acf18624d1367b4c4fcf718679878cf5a8931271328247a2b1f558c32acc72d6cf82863a945aa7c0ee798fb0c8786393f2318ea58f87718e697faac9f8f25a93f22a798783fe2a629a4778c87782b3e86ad21e8291322695c3d232470524621c86ca4cf69913829133dc95b4e1f574289499f372ac67b4c4793e67c144a4ab8995395c3d260cb052d48aa0a3fd375aa257a13f464d37bc4c7b9fe3de0a69cac2f4ed89899aadff372529f8599e4d33166e2625998a7910ad395c3e9a33d052ac82c3c5a89f246f78299e1cc8733ca2c161e10e43d9eb51237b9454ad2387c14aba4a146796a2825ac9d560f34d33cab87c0c13f3993a7b9be0a4750d3fc9b9cd6a0df0508b1cd12b55491510aab0ab42c1572bda1adc678ff5989bb3c568ff33c5aa1b0f2d667c156f493b83796255b1c4dd5f16757478ab9fadc2cdee9f03b9ee26399464652b2ac44d2b524eeb727da621c9f216b72ad670f2325a94955a56ff07328d135a838d0cc518aed18a5bc361e2865328c2ad6f49829471da434ef3728e315db2b69b3d0a09767c6425d9f0513f51d9ed3149535fe61d57a9c3c55863d1d9e55c254775bd4c62d1e1f1311e16e7708562ace1e4fc7722c42b1d9f37498c710563cfc414b55ba7c32912ff1524ac4fcde4bd0c518a324d0b3782b3c1dd524d89b1670b428852a42ce0a76a256f0f5e8a6a1a852b4428c756d044295a24caba08ab24ca32b62a24ca32828576ad44da8251d5f9c83ba8c4699e8576c3c59986498b31dd46428ab2b467986559a4a6a76938ac663f1b)))
(br 89
(br 91
(k 9 17 0x13724e9b9fc34cab32462c6505938f34166e8f24e4652da182b63a8ca166eff07f2ac95a4e8db4c46e5ac90fe6491b44c3c8dd54afd150a17ad32ac24e1e9b31c2ae4ef38a82250a224b95ed7c978932161f49828b9628af957274bca4a07370f32ad059396f55dee25b0597a3c4dd562ad8e3250aff4590317a2b915a491b44ebe62c9c4154da494d3f882c6ca1dd53912d0632f67b75a1a72854498b0f0a54169256e5a27452a24c9818b922a82a257b2f37d041131508979a565a49e0a0fe4f89747c9c414a6c54fe47cdc53431c452aff648892c458c44888c9349272b14d81887414c549cde1ec32360b3c2e5a9710a216be46d0e2ab1b5eb265e1a655c741aca52868596c644e5a664a32324aba1897326571b7f88888938889ba87fa26729522255a94558a3a5f5b50c6492f2bba8649135b2824b6871911f3d4aebe34c44cb444c64514ff96a5697b26928517260b161eed)
(k 9 17 0x3249323688aac214bd326366f2162257a49896c4456c6d56b510b4648ca572d2762257c49b1636ed222c31158891151864c6d0a46d154155a2328528cde46c4995f4ee228f081859a68ca8cad5a91111fa1a36ad2168c88f93b058610b3ba332f0a1cbe8a23c675cc4423f5f4bd1e4bc1deb6466af0b57d0b1b12f3bb05da9f11b4f84fc6d56222ab4790526e23e4e454c58faac42952a2b25e61e67f19255a3d1623e096a8a6143d7e36ab08143cbc409562be63204ab8da7c888a520a9320a9f97a3c479264f956ad17a4b450d51969111725d21682978f8a0c7ca5a4c4d91a62a151147941234ad25697a6d3ef35a8f318279877466369f12d56c3c4f8fe608b53243895b2d79c7d86f70ed8f81da5aa1e162b74155c7e3624c4b9925aa1c24e326f9782254ab5192768b0ca56a9323ec3478b520a5a9930b048ad63eab0afc9d1e14aab324b58fb0d5a22527105207419b9fc57e4e414b55066e8f0892b56b2f79b1c2949f2ae822872d5156a325191922247d4f95741089a1a56254c9224c5a295550cd33163ab52568c92e3251963896c2cd3464c53bbb63612969d5c87a4caf9928c8b655831b24c32ad2f1f21e5590f2ad6af71a664885558b1324ab458d31dc8792f2b28b195a987114793712e379a61bd4a14a77215934110f34c42c650e112878aa42b24d33b88dc64a6a172d4bbb4324894b90e1729f222c93b97ab5518c911d3bcdc1568593a6f1911e5589564b0c9b84fb2656324d310aa498b0f3bbb5824548a98aab10ac91194b885649568b08f418c727c8f1dd9249d3750c4789398f433f9a4629dd56c311f24e2a24d159c9191925523e8ca866396ad55aff))
(br 98
(k 8 17 0xb733c67a1e7740c2d467c1433e771916f0f3b82d64687a3218eaeb733d0a2630f81a3c61849bcd8e28cad67846d565ba04a916e67a2c1e6b549b1d03069bccb716e559a6c18e879b1c79adc5ab3cc38d9dc30c54962cf31e36126b140d6e206b733d831922a10340add1609340d6e46d1567a056a0b53ba068161ab51e102b733c3cd565b8c1679dc1de1e6798e9310f76a2a2dd8f034dcdc25cab638971462b502b52ac10f4b98e3256d5d6e2d59e0be47a5e0794d98e1eb711ec704dd02ad5ab3d2621e2056ab733e07130ed5d98610a971270503ca6dda61c3c0c68547818c81bcd0a8f40ad56e3cc40adc8508f40ab456b0c11947b4d522dd6aed67cac5055611ead3cd6a2b446dfe8f618ab2b58e28c47ab45594628c9b8eeab60bb424d37479e62a5460ea9322a4dd1e8156ad59f1f)
(br 86
(k 9 14 0xc92ac26c4da159255b1ccf0974f863a5d6e67889a3ec70a6c7d8f3355c542268524d6e27e3193e932147710a2de5ac799c148993621493a6ef310a455e6c92268aaac3b86516c6342c151e3242dd2e24e633cd928f0773f8f320ab747cdc55818d6e8f14182a7d0a326231363a2c8f91e0878fa5c25e878fa6c4bd0e4452d79a3c7f89b2463eab11e898a92e63e4451f25b0335a7d8e4bcff43c4361e13786a4cbe27cd7130d64dd2f4350f48a6c1dd22648774483b92b2daec91a6e6b26e43d3742a4d028f5b92d2367711b82a3a0873264e6396a1449e5b031438c83bcb61654c0ea2ec74ef430938ebcd1f3715243d6e205064b4912a48aa5a8147cac9883bade9224e2a4c48f4de3a4461b1308c98c24ea2a98a8c911248c644f926a98e8a398c24e5f1914315cee3fc8141c2e5b1f67ad47f8489dc93678324b53bbfc5a90d3fd06cf95852d6acf0b522a1fe5ac96385ac459f431922ac649566915677a1bfc8aa9a4e5119396e2c6870f08e9dc9340cfe24ccf31e3212635ad4f30ef055bcdd1e0ff2944f98f158ca0c4f82762b436387f47842e5a95294eeab11e0a1d954d7fcb52a11e23d8f2d5282a50e3f849d3b4341b1c4f98e8f8ab2421d9e0d687638a918e6b4f887102ab25acf3b8551231947ad63ec3)
(k 9 13 0x4f91e76c44c1088ad63eff11f7988f11e4fbcd6af7047b0447bcdee7fb4c47d264d8c927c6496a9347897226c911f4993eb5888a913a548a95e8b54fc4c8aa0a54a3de6c71194151e23cf3136c19b82e9dcd323e95a6e930ee2352e8504bd162612f0b34d0a4b495b4c50e5b1947c448889724e5216188c4d3711e42cae8af35a89b9439da3f1912b26d43bacb48c9135a84b96b1947c444d88dcdd56c176b3c2150547842a0a8f9b834d3757e8a6511947a1493c162621457ca31ee9faf4de1238aa0abd4f81acdf753bc4c21e97af4de9b097d3493bcc8c91aab8a895cb60a1849b126ab42a3e8217a3f9054f92f3bc4c7988cc4431cb52e10b11256f3648854b4429e71169889a15561434de3295a1495cb60a8f04a90b2d17b057b8c917b050df1397a6e6623688a268793743c8787797c4eaa652324652dba92d25b1913f0fa690f88a55dab7))))))
(br 134
(br 95
(br 136
(k 8 14 0x286898147514fad416d3e0b69fa3a664e4adfebb2267985183aab68614675294bd30ca1a668f2d7f8bb1064ccc44ca6313296a28a5aa28330d5b6793c2c95879cb6164adfe2372da385187f1550689a64a1a261d5a6a70694ab0c546c216e6ab593b3c0cf4193343041aee99a18831069913241cfefe2f441a668e081419334379cb6162e479cb44b6e24b68f438d8d301fd2a4eab49129906c30956189da3d077316e6197a4c8bd59899106c34ed0e4e03acc56b4b0ab05c9d532f398d0626f70f32ae6a2a28ccd444ea25289f2acf33ad05325040ee87528cf2ad5a46455bc5334327eabc8ca3538a0a32a50f7276968ca55861069926aa4984ac93f46d5da08479469f33c7ebce92750b93a94e6199e2054627cc30eacf478954cd456b1f)
(br 94
(k 7 12 0x24512b55044752d4c529b590fa0a6413e7d1d552488b55056e2249889d51dac16e4dc4ca34f8f748d04c34cc6c44986106a91ee5056e89b08890614dd1248b0cba0ff4111b9bc2c2247fa8a831f2d61de8e5bb3c2d4c72e6a22a47f1729b2de82f74cbcc16a7b448f34a5231ee53cad3233ca719eb598851e630b47de21554ab0c5b8574a5318589bca5497bad5220f39bc2c2dd0b3ce6e8925295bde82fd)
(br 59
(k 8 15 0x49ccf09948ca442d332d2a28f8539eec32dd2223e14c639692daea829916e47d2d67ad442ccf969eec34085063eab2dcc378ab428e3e42c8fb0ccf2dc922dccf152c32e85a94e9f0a75c902ab2dc40b3c20491a48812463ec3568cf28ca8a831f2dca08b7518a0c7d86c54cc6c2adee2ae3e0ab8fc2d5a2a456cdcf71525050248c7d8643c5493f2832d0ea52d44ff1f0955496ecf0a53f8a8cdc9554bdc949379692d5063f0b2524de3695a3e4ac20cc2a8c7e82c54cbcc1e6f733e260f1a3b3c2668248bde3651c913c64e0a74de6a146b5a3a64799293cd864ca445599e79932f18fbf46288367852c7c3cd56f70834ab3c319464192946d2b47de6c54c8f32ec879fec50bb20cf35593ef71fe4f9564d4c579c7e822873744ca18b7a9c9c5599f1b0a3629a61be868dcec7f93e50d563149567c7d4ec1)
(k 9 13 0xcf2acc315661a64559862acb93c532fd078a9481b08c37e854922c32e85aa5a5cd44f10f730973414cbcc29d562ec830833ccdec54c8478fe41a64a1a36a752b0443d027891542c87922f74c8a0c3c55aec2656e61bdc7bc2d5a1ee67adc858c37b99ead186998d8b51747b840d0e1e9bab487a6e33cf795a65e643c3ce6f0b1febb33d8216a53a7c4c94eab1372550248b0c6795627ccf2acc3568c34cc6c4d52b4c8ab264c34889978bf433d6a1372555a812458608321cf730d444aea2f10c530973414cbcc0f755d3e831417b90ef34c88da948da7d4ec18f96c7b8cf3dc8588167a8c5a94ead0cf3dca642cc551a663642cc533c9b97241bdc2a4c5a1a36a7608a5102cf21667895a0dee99798913c49918e7b99ead0f1678ad265ef1b0915a90b0b57ba055a3dd0b4cbcc799378599ec196867ad461a444ea5b411862449f51853a7ccf2ac4a94ec3568a330d331b141b08c32e848b0c61d055a55d2b2445197262d0444cb9a8a82f14cbcc0c741bfc5ccaca74c8c314e28d87514889978bf45593e2e4a5315322aca51069f53b063e69))))
(br 89
(br 143
(k 9 13 0x7f79a5c2b456906f3878f3788a32b448a152e9f10a8889abdd823fcc75689abdde6ab09f8d8214ca9f6084ea5de66f146799118c93909129bf4c128231c9729ab40eb557ea223de728f09b1fc7196a82f3558fd2b44994a8f1e67e8b1226729f78c5c60841bf4c146c7ea36a527e3221687060ce616bd12b9cc5de23c5192328f122788918cbf4b0842a7c4785342a46331b10a6289f24636c155a9c21c8f609e63f443ab4c122260a3e3223d113f4588e24f61ef34b85552ef32822228d9e697589113cc4454f1b48a14236855891b48a3c6293a17c8f3f9620e27f48ab43dcaaa32a7428a0bdca79ab0556c31494d5ee26af7888a4a22a0bdde6222752447b94e9f8d887a72ab13f3b1223dd374093b13f1778bf424ca52c25ca05eef31221e481a88619035146cf73089b52d192e4eb11478bd1729f518c723c40922ab10b40a7d5ab5)
(k 9 15 0x10b216f311f1b11b4295a30d1e414ad24469956828d32ad0548a9c11ead11e9178b0c57cd34154e9f5bc9c3f4ea315e63f51128c4b66ef327a89a56525fa888f17992d4455ab73f878a944292688ac43f51b4292688a9c24ca715ac555a0a78add1e3cc3c50593c6c2c64f112621a7494464f1316a829e26985e93d42ac42dd7b15afcad3f1718655896ab56e7988ea56b726ef316a4b896d6d5717479051a682adc8f0d32ad228512e205112b4c123d5669c5c5591941686c32322de0a69a9c10c5b8d902444f34790b56ad53ef7047cec51623278c847ca45b96b2769842aac5b8b7a09862b456c2d563dc892b56b2d25a9d8ad22253c764f19a18b70c358c447ea231915a4451eb59588a9eead1563dd5ac11625e98245cab34d6e126b156ce45597a5888bb4c428ca8caac42ad52221c42aac95a32b12f5062167ba14505565aa2e9356bf66eff0ad1631913a58adc5bcac479455053d4ad6ec58b94e2d496852cb5eec30a74f95629cf761b047b8c1628aea1495af54e1632d61ade861178a9632d14361bdc5e976588a769a8c29cb13162e29cf761b046992b4b6821632d6195317a31526539ef2b8bade7229c45d2629d6e29cb7a3b144f8add4d568b88513ead6191729cb95bbde3645c8b8b124e528a9172c41c67ac3a3a5c4e92d8a98a0c5988c1948b196d6e2e3152d61adcaf8854f96e5e83ca152d8b841cb44b4bd3fcdd8613662a14ad5abdde70f))
(br 98
(br 143
(k 7 12 0x2d487820e32c15392e78a9408147d44a0b05fe1e677040d05e68f7b8ad08f1dd5ac153aac2b5e220c935888da14991621dd32ad55b1c2867e94179a0dee1eefd46d2e0bb7ebfd1e28cad0559de829924646e1e8cac54ec3085306721e5513055a132519e623d5b515a8791369cc6c4e54ec18784ae36b11262baa726506c18c83b93639926a723c5a94e51d06fd049d1d4ec108524d4e8ba8c5abcde2cf)
(k 9 15 0x31c6798e8f29c789463c5fa43d6e464f134d0f608d343e3619ef749c8cbfc1e2a72d54124e98d1d6e182a767c3e8621e7faac9ca36c30a72ac832b5821c48126455b0461ab636cf0f130d5a2d4a387adc22ef143d6e2b59ef39b88798ea511e50e1e7faac1fa833ce6e958fd46d0f1322369956c64878ad8cb054ecf9d9dc5b99e33c30d6e67c9c67bdd0f186ff479391870f0b52ad86ad0aba09a6f31563cd0f5b869b04f167a6c618ab3cd8e49cff67a0e6e49c87ce423ccf559a687c6c1a651c5e7230cab15acf8dcdc7f96a2dcff8ca4649ccf788c32dcab33c679de1f435383cd8eb11ee6389729e1eab1415596a45cf3788a787adc328a78791b4e5a6204b9ac56acf8985388ca9d8eb111e282878d37ed6d4353aac4ac95a9da6878a714f0f1e64c637375a88f4ade2cf9d85388f232a763ac4898f74786f23d0f53aac1e26f16a5f43e2622cb547846d470f53adc95856a56a78788f08b5898283162609a6a70894ad622b662b59b887a9c53cade2cfaba148b919182ad45c8c9a71b679197f8ad18269ce445e631b878539070f2b45698e1828f8b8832b456c5d9e14e8bb04d387ce441860b3d5afd15a31d1e4742a66240982ad6782659e9b87c6c5a8b516a9b8785aa3d8e106992d59ef39b89fadc8d8214b18bd5d6f0f3fc22f576091941460b4cf12cb0f8d89b9e2b579b3e56020471569e6ab9fadc51dfa8d8a0a6e78a25e6c708f2d4428f2a75bc3c30672568ad5a91b3ccc1828f346cc187b3e2693))
(k 9 15 0x7eaad1eff1e62c493226ab47bdc3b88ca86856083063278c7dfa3c47fa3f191de22a71173b8ab2d63e16c3794e5a9de8616c8fc64f11224c87740ad5fa3c4a71324087726ceab5889172824b9e25ac7de69f0fd3048f3cdee44445dfa8da2287aad4ed325a829e2444831fa47aee323fc8b9fe9711e8596d5a1fa835e8b52324da641d56a8cc445abf4418b5888a73dc20cf14c96b1f2dab53e2462c49347cdc1ef112c45aa4d1e4fc4de6c71055384c90b312c52e1dc42a9d56137a8a056a15641c7c419a72b10a25685829a6a7045842a6d327729d0620a771293b8ad53a155743608770c1aaab44095156ad4a1a6e16b513063f1934c9383b89347aec9dab2a38a79a91e838fbc5fa2d4f1136829e247c938ca7c3b8499a6894654e1e28545c96a3e78a65370f093538995a88522649a652e29c9723c9369cac588499dc97265170859a926a75583acc4969264dd03515aab6360c65d936559065a91734ca39a6a8ad6572d15a1325ac7d7625cd32a2b595c64a184c91e9f20c4caee3e51c9729d172d656f18889711195b4c26c699574bcae67050994d87726e3e26cd32229795bc489a3e4455a25e56b579b3c4f8829157f99e7ba5cab569e63de1e20a4b91555ab48ac3c3c4d349bce6e3dc4cc3c8d84562ecf569438788ba4c8799ebd79cdd3613b170fe67aacd308f5886f27e16f109f2b6662833f85a52524f367c143789b1dd330f8991119e7fcb467c147bd04aba2317129414f34791b3cd1167a821de2ed3958d30bd8781deaf0f4ada634d1b156ad17b0f78a143c57a085225e21dd23498d9192b52babc154eb7))))
(br 137
(br 98
(k 9 14 0x14e3cd8eb12722473f6386f1fc8ea7279a3dee46c7992e47bdc8da9e1eab05391f3f5593120479ac56a2b426e7ef378831a6c76acc4c956a787adc304814d95a328a787855a0429e36b114ec16992b15a810a318cc744a56b15ab3c060c64ad7baad1e2c4478de2b61eab538478deb12ad8e3cd1d2253d1ee5dc64538a32fcfc519672f07898d5a5da3c14e6f5988f31c3d6f5704cafcc7858bb0f17eb1e2e2cc4fc634cafde61fa8d8ed504f33f8a0c5d1ef718256966a709b7e9172832356b1c638c153891ab43dd66f3a082db05dabf558a31828da9c568b151ad49f8c6bf0ed8e88dcd4edaa91b8796a2148d2d49ad5672ab67c7c0a57eb1e2e304485fa60afcc75585a95a8f0ad4fd053da9c5a9820a798ad5faab0b1478fd5593a4a43b4ca538c582a3679051dabf2d48b99e2ac4db1e0a22d6a4bd7f1d08b9b8cf5588b5f89b2668f22d6a1363f91e5fa2cb529de2ad22e204c78283f91f1709b37cbde2bb0fe4d91e5a860ca5217695355c5888523d834d53c3d6f0316646c87b054e157174dc8ba0a22ead22ef3788a69e6f123c569e7375a89b137390bebb08ba3d02ad27a4762ef355cfc414f12d4ce2d55a1e25f0ad2fac52f2f1664d8b37988f4c8b13c431a3d6a1e32f46c31a3c8d982b376833a142a6a3bc52a7913615d62609b54f0f5b8a3bf47e96e47ce445d1ef31fa5b9412c5e622e79bf5e28911f9c92f8285bcc56a2ec8fa5efd78a6c45d1e2c4bb20e5f196390521e55846e56515a847ad479ae4c62ac8da9cb56391721e8ca6443e36a70f63c8fd3a91b56ad553312361db1b87a33210ed87856c5e0a4e50f4ac8d8cead2565693779d456a81272256ed29e1e8289945c41956a78cb059e93)
(br 92
(br 143
(k 9 15 0x10f30427d7e67c4446ecb3105593ef1a4a4226457d4d5da8eb598bf479a1e27c3b85da64753cd3ebf21e79aae8217ef343d1a0ad4f99f472370f09f5f93767bcd6a12228c8f2b6a2b52367ebb446d56798c756d0593351fa19ec98d891ad45fd05e616a6728c5a89f5fa642ae46bb15619e815aab4040d5d3ebfa0bcec3150325e6b31e6ab7b851b250f3c41eef337a2ebb4f851af47baac47893a75462755a60a7c43cc95189f60bb57e43c47a2e76b259e2ac919e3471830f53cf45f8c72fd322fc5ab3c67d0d5a2fc4bc55e617aa731c22e8f1dd6acf04ba657e45c4ca5cb56785f92341a658e557e8769176388f67bf445cee2d57e67bce7e33c8a899a8cbc4f99e27c9922ab55fbcc2ad4e2469945d8e132f314e76a7c539daab5f8a8b2453afd9efd33849b1c26d3e55afc5f9927695631c2b56a3949b3e36156bf076afca79aa7c4195629ced5fb3d8355)
(br 136
(k 8 14 0xb50bba88ed5a91913b312629ea32b3a2a7c539620589f4a732a7e8a3c51927dda0b164829ebe654fd162e4f42c593451e2ed97adc13ea723e8a64899ac34578899a3c9f8c88f2169f5ab1c3f941464b72325a94564c5c45d932313da09454f646f34783eb241d68b1908326ca723e8b2324e1d423d76ed988f30b68f91ad53ef704e932514eb2f13a2747598c9e161d44fa9c07547d453eb55d94913e5bd1427541a29419ec8c1d5561d53e0ae85aacf33bcc5ee27c1dd3f311565b931246a3d253f2717a5b85dd153f2f76afc769a629c8f05455a6b2fc8f93a562ee634b5a88f1dc4b91f5f45c358ee4789f24e8fafad5921274ae9aed0edae895bb69ab5193454d632cf)
(br 94
(k 8 12 0x8aa0ac733c82a2a4c5dabf03ec548a8c955662ed5fa8c8794e6397e2653e1a75519282a159f1b19e2fccf4ac9fb092b4bea213f6399e8bd56421475395576afc76a0a51da6cf98bf47b841a7d8e42c9d3dd7e67bcc87922514a1cf44990f538c934d9f5590869a1e649e33d2667e8f176a544bce243d2f428cf7e8f12fcc976d541dabf3c53e2fccf7984e90aa787899a74cf13aed64d166224e97c2c9789f2fe4ea59615967e29d9e99cc421f492375548ca60a414378f63eafc5054982851d168dd557e911231bcbfa0bcc2396633cd6c91431f4b3a0c3e2ab7)
(k 9 15 0x45cf322e3dde6c90ed5f94e192fd3cdeeab0f35d83066a8c9fb2f76879aeced878f3415193f62e3cd197ba7ca292f4a60a10f94c154e13a6517e8799278a55dab713246cf39a8954d5fa4d4e24d4699fab54150216afd2530526646c97bf56b354892f46cf30ca2760ab734c34caabb4ca8296b1772f1a7475abf6621339ac6582cf18e4bd173cd621e6f71e6c7648a71e67ebdd564f41bd2f99c143f96625c6f47ac49f894c161ea710f32859c3e3222e8f64bdd6e43c989fad323698a2ec911b34e6a25cab34c69bf662b5031add3a4bcf33f67e27e9baac7e96ea726e3629cfd22e53adda7056783f556f716643d56a708f5886f23d92c71ee5387bbcc85a667bb24de2ccb13dc558ab9ea0aa7879290c92c4c73329c31bdd1eb7aba143048f14b7e982b34f89f23c949da6089f2d5e6b38787e9e68f18211f177e89f43de6b37b864c6c45e3223d3e23d1764bf40fa3ba64de3c4834f8f74a493a5f1547bcd8e19337262ab1fc3cd5664a3c25e9a8b94d45d920ca4ac5de212f272af1782a7c7890564882d252f2f14e11f154c929455db0f5b8fd46c98935799372ab357ead45563679847cd49abb5337eb2498c14326367e9e615a5dc650532464d44e23247ec145a91564d450225e1dde6232778d9f4415198d9ad2220a87cbc64c6cf31375aa0afd9891960d259e9310f5592f08d2addac125e465217ec5d3e1932f09d97a7d8e2ec5d94e76aad7e264b526aa711e1925aab5065fcbc4994e769192fe6a45ca782b048b87745ca3a9e0a5a9275f8930ed33a7d92fd678ed15a7f1669f43c5552222f19455054f88aa9ced87a3456a1eab26622e2a4bd31769173b59ec922a4a54e67833e5f3176afd6f03))))
(k 9 17 0x7719f0308b3b4a733e06282a5121b08e2655eadc8f97af319e5051e78bf43c5fa47d823c6222f4f12422f5e2b71e2fd0f7408b70f29f78c45da11f9aa52f70ab7e8cf2acb738867956fd2dd228884fb3d8223e4fc45e2a71e610288bdcbb4c8f15e8f75b8912051167ad42a2c938877265027892316e5593ef188bb692950ed2ee5e558ed5b89923ca329c51add9e2645587691e4ca553efd132f31767699e3b4ab33dfb0319e5592b112d84f99e798cf7e8a34c9d442d6e5390b4cc1426447bf59e5bad442c55bdc3cca34f96e9da08ab33cb7539112dcc97690b14eb70f6cf5a8a72743c54627cf7559d5054c9f42dd1233c4493eb7538992dc4186129976cf5a878a643393e64add1111e5589978bf5da953b8f3146799d42ad6ea70cacf3b46796a1e2995381e49d3c56ec909f78a65da9523629c7b19f1b31dfa798539da650e24aa0a9d5ba257b3113e14a4f932ed9781f652a73b56e2644c9c45aa44aeb059e0829e28b2ad4eb70c128d4e2ad6ecf81849d56bb42c23d32274f12ae4eed1da4c54e978ed2d54593b3c0aaab33e6a3b54a29cb5262ed4a8ab3ebde23191763cdee122a8cd4a716e40ad59e4d47ba2c4666a11ec75d99e4d5ee9923a9ea6a4d4fa1573598a9c4f96e67ad62229c9f22ab716a2ad4ecf81846ca318d124553a9f09f4e8feab06313a77798c73c48aa753e678cf5d935262f15544ea2b4155a6420d9e0e2831fd56a70a74f91b2228f22a8167ad63ead)))
(br 140
(br 95
(br 136
(k 9 14 0x9dc3c50e46246a52869f539273fd6abb05ad9d357f8649d4bb978106a1cd53250d869d167a2869a7c974c8b95a9d450d5ba283c44fa7687679aa9e1f0b1721749f4c94e077b3ab6992562a61ec3013477a1c3d2b3aa9e6a13e43ce6a713e3993f3b8adc9d2b34b0d2a21e3aaa49aa444d63625b437fab446cd20f1a19a6a295286244992b48f3aae56acf0b327ac3a58831873f8585593ac354e4e918a98c385cfc96a6b1b12d528b733d6a2ccd3a2852aaca2a758727ad896a9496ad430d93451861872d529231732d5adc496830d32ff0eecf9ac3e86f71560f748e3aa511dae947354c84f9d4a324651a54558774393e91a954e2461d66a8ea7c5766a8e946cf5a93f19e53c6cb511e55a9421c995391d67a5455c27c87abc6c4394f3f9aa75871f0c793a3e09b2347e3a50d533c61e2a49d3c6562563da656a11f1d26248d1e990f749d7623e97878cf2de56b93c52aed)
(br 129
(k 8 11 0x8594e64a1c8fa163fd0b53a7c4593229478bfd4eab1fe5a828d3a55cd445522ff53b3c2d64e42ca79b894a9ccf9588aa744c96ac512a5c9fe3148915ab59bc2c22d325ab3c378ce43d0b4d9561fe5d0a22eab5164149eab4e6a7a1adc858b7629276785ba6f0b2ee8242c4aaec2e66a4ab3c7f9573fd37aeb153247d2b2ac9f2dc5593e4d505256c56796f571fe17473679055b9560eab93fd3f4353b045b9fe1234caac56a56b730d8a49d760ab18ab79bc8c4a6561acc59ba86ff539535ad2949d9e2d6cf3fc9bc8c2ae8667a46a713f67ad45394647b0e3efd)
(br 143
(k 8 17 0x670952e53e97075768769c54a649dc48d762c72104fd8dff2d0cf2e52f154184fa5c7751a645a8b53249f2ad6627cc92447161816d3e4aceec34c90f3245c8994aa7c58d862e44ca553e7751c6c648c555809fa092290cd455a948aa82489e2ff41d0c5cc8d325a81e27f9dd0e2a2914859e24523559214fd0d4e1fe4e9c44d53b210ee558777fa44448a74891e16d0e0e222523353bc6d86ad0639e363768b524278bb53e3dca513ea1a9c78a62ed5591d1232921c633241e2ed9785c92b2114e91a6a7c25e15544bc686634189f1dd46992865385576aadfe09a8725ca725e770b5488b578c747f9da5a91d53a8d9e2e450ea2a73b4489da4d9184b87fab52aa92524ad217fa647f8ff8e8a1bfc3a92a52c6d4e27aff4a51b7ba4586fd18a528559de6a13e9a94a8328c20ebb234c87328c62aac4aa7c4f89a3ba954ec1)
(k 9 13 0x19e122c37bc6c948eda9c9c60929314ed5b91b3059f0f18228729538f114e4cb058a5748d95ac3678992b462bf45386334d32c17b93718b274ac52d5195bf5daff0c1294a89829962864a8c64bf499089529c4f1768ed5d8b567cbc529924c8c52867fb3c486870b569290a787a6f0b0e669b3e36132c52eccf21e315fea7609da17685c1442d325a9274854ead216678a35390b9bc6cd33b0ed33c7faec4f98e4bc2d3226442cf761a5448ad56e16a4cb3c97a6f0b122f78d90b2d4245ee85b0d5a33c0c6bb4496a50cd34f83eb0cd38da6438922528788e2ed12238bdd2a33d6a454ed13f0b33c38922f74cadc42cf74c96a33c8dbdc22e6f0b61ab467a16c12d8cf3dc264e22952278c2c43d9e1fe990915ad3616b719e10651c2ccf4c867a456a48427d3226546f176cbc0b530d5b37858731374cb4cc36789930def1b304ef2d))))
(br 143
(k 8 13 0xbb33c8e88aac50620c9367976990c74192e679561068919e7f98e4b95699909e21567fb3c41b1c33d8ea758ab47f99e25d862ac5588543bb425699538b147b0c12676a9c48526774cb3e1e2d4c70ab0ee934c96acf11ec3156484b167986a756c6c528ad5584bc5c2d9264750aa7588f729448d562adee7fa65760ff41ac44ba941feed41a4c4295a0faa71dc919fe76a0d32ab638b125c4bbdc55a6290952256972ad62a761847ae4892647f8b6b1089908ff58ab44cd3f55ca73c899a882da3c8358c759efd16623a8f11ef75586f3fc9310ea50ee43d1d59aad4e20c3baaca3146399560962eab47741a9c1dd321571d2b62e57487c6c1b556ad53a4d9ec1)
(k 9 14 0x67c9c56c5d2f3fc2dcad5893d4d5830f22e2b4c12de5e162ad305fe2b4c187acc7f858982ff33d5a15ab325f311465b95af10ad59ac41bc67cd54ec187cdc11eb15b8f10539e56eb13061e2dc4eab4f122ec167cac2c58e5b8b79590f3fc254b95bcac43cad5b98616260c3d57374781835b4ad1f170833dd625bcbc58986768ed2e451617375bc3c505722e6862e4f115ab1306b61830f186ad9bbfd664fd2705bcfd32043a2e46fd58982f725626656a56b17e8d360c5c2c4ab30e36173313c4b15b89aaac93126b760c3d4e85172519fa2c27ea256e4ad0f2ec87adca1a6e2dccf3fe57514c88daac87add0a156853f487adc3bab47e9563f59e5bae42ccc7529861db0f5b8a32dcfd67a25e216e63a3c7f96e3fe36a725e3dca78791b7facc1e61e43cff8d85456f2b2ce5e935888f156b3045d668f55bdc878a5246ab24e2e166ab7fa9c29dfe2162e958a5265763de1eb7156538ab20d5a34c834c8ad43c8795b374ad26cf60d24478ed5988f12e47aec56893608b142856aac42ac52e22e76bc4c12c51eb37f88f236175830f0617ea3646d622ad82ff53853bf45d858a9d5aff1325287ec74ad58a3d8e3fc58982568c116aad41cdc569832b2867e9352a44cc84b1568730e634c832ea4d82a767cec186f12c5fa6081bc932ad830f1213c4a8ac5fa60bfd4e14eff117478a1a9dfefd638ad0992c420cbac18ea1e0ba7fa0d5aa71832b6792715a0b553c764e2b5fe262a787d0c1e4c1a6847aa6afbf4116a73cd355b37266468b15acad6f03)))
(br 95
(k 8 15 0x10b3fc3ba1d82a70f17e87fca48760bb42055a43d820ef3f0ef0f455e60a0a74eec153810ea4a061e2363ac176aac56887255822b447bcc40a0ca35a88ebf4878ab46b05dacf20687877799fa29cff8e8c72aca710651bfeaa1dd1a0c16782d855d5cef3179c3c3ce62fd04de6357799494ddff1d0ffa89354a58233c7740e6233c53aacff90d56d620c8ad45315a829ca3246ab7ecc521129aab05da1570f1471b0ee8d8631567787bcc5586116de715a0a648ea2aa882694f15a0a420eea34ac47c3c4785b439553bab5158d9212373112398a65fa13581cdc4d66f5109d264b62651b20632cdcef310779f843cd61e8ad05e6c3)
(k 9 15 0x47bdca725c5c88326d1ac70429e5fac30733ddfa609612c3571617fb063a1871518676c2c3398251c5e7218e7fac46399e8ba043fd32538871dca723d867918231c8ba06c1539861dd3355569e61179cab47b98e1323c94d4e544a73dd1efd1174788f53b04f39186394660ce460aec4558e305fead09b2cc8f8abce82ab1e67e8478eeff4d461c55322641dd5667bf467bcc6393767ab430e2a15aab13747b0dfe20c41aad8e15b154dd9f6140825656c6dff35099798c729d5b15a087e83ba4c9b20d32c701dd32c729dfaab30c08141995fa2648f28c831463990649902ad9bb3e6223c958fd418839bb3c24d1e09344bf506c758ad4609e646c3b6369311b3054f0b3cd661dab3282f30b53b63697182a755859bcc8725c8f04e91e792ad5a8da9d8612953cfc9ca629bab45c98626d62f30ab2d4ee1267711b212c54e235db1b0932aa831e54e24c9b0a1ce4eeab28ddac167c3c2b4b5559da2b47eaedfe08760a944393d94a2eb121e0ef352173d6083cce4bb7e95aab5384e4ad58847c5ca7528531366714ead55bf58e2c4ab28c79946b509b4ac778d887a6d2b21e8d9dd82a70ae83ac0e8ec153cf42529caac4f53942a9ca360bb4539172c419ceeb50ea19d62a79c89cad485a8ea7418b579bf59ef1)))))))))))
(br 128
(br 118
(br 99
(br 101
(k 9 15 0x94ad427c4865eb7968ff11b7faddf61369f242b77883fd1fae97b390934d8595b98b295a87f8314934bcbca6bfea63fd2f90a94aea42b712e9f8ca444bcff5a93e0b37f895ce5020df232471f0874da4e8ccbe92b524e8c9fa408fda48fb25e4fc7e42bf5292112f37ad4466a63ce4e4865e9711b7fbed6e2dd2312727e3ebf16efb12f8f8ff4be36b55ea245f8fe4bd363fc8296a5ecbd260ff7da7493a5e975b8bd48c8f8106bd4e98e4e7eafca6a3ef10f5574c71905d44525938834ce324acfa1312ac9d03054fae493a3e4b40e28752ce5fe24e5b9943c879c851285097a4e3e83b15e223623cb33911f959ea839e411e631c64e47dfa3ed1b5ba256a25f2146c23e468db140f3115c907093af9072b9cc9e0a13f5310e4153e27e3f231164192649d2343821d4a4f9273982bfc536a616a55a4a4254d491072182cbe32b1)
(br 91
(k 8 13 0x12f4153720f294648912f8d91b83b246491b3c40f305af8f34bcac49895414f58ccdd1e21681cdd3617a6f17af112a2f53a39936c91e6a9a5e0e2f51140df6b91194a91b0fb3ba06a519e9b488955c8972328f206fb58b1432686326562567f2063f8c949a3e6e20e4abc454885d5c8ecad2ac915241d22ab9f87a9215260a282892465a9708524d6224d5227e9bacf574ad2ac9978f11e264d5c4fe523265e4644ab265749054d132b4b95612e428fe9564cb5feb3)
(br 121
(k 8 14 0xa940c54bd51f3709fa7c4fa3cb5889fa1114fa0c4456a3d51182a3d532b16285952444f115285c153f070831072b08ea3e56b54990723cf15289b9ea1728120aa995a0e8f5890755b14858ee42d121268ea3e564752d4dc324ff2b838549bc52bc42831b4750b49ad411ba0aa4ee83aac8d92185b267e1723d55305049cae362a63ab51214b90b4a9254851b54b265e4849690b1d18b1b7facc908a98e8a920e2247aa4e4eb13f83d5632741d1e484b91e28928282bd5074f85ac7422562549055e9eb2197827d0662ac41272758bc458952c90f5478f54fad44aa225e93eab9fb5c0a544c744fc45fa6282cd2a4eb24b912d52966898591d07111e819790b9bc0c92a42f5105908892764abd03cb5e669586bc8c479672b9fc4552bf)
(br 126
(k 8 14 0x4a60eab23ed723e85acc1ed563ed1f35c1ae06bf10b49a3e81b154a791660954863e515418192fa4afd4a40c59d240b6ca6572f59a4c1ec938eb3d6a19e8590b6bad491bec5293e91a16bf5ea24494854f892a1442a7dae4fc85c7c40cbc4d84dc7d562153ed75ab248c9562257a1e2a52163265e85598839e42d53f1e63f391261272f8fc658ab10d74985fd0519324e623283aac59b245ea228fad423c9588a3e1ed7abf21885a4d0347c5f96a4ac444f9373ed9e3ed7e629ec97a463159e8f3c8b330c5a92b1109753af41928ccbd664663e25eb31565ab166e938daa44d96253431c45034f90b1368c85b56b2995cbd2640c5a9f71112648c674fc7d9e1365f89f64c94246bf3d8f14fa557ab9)
(k 9 15 0xbf1eb0524e8fb0c4764e81a3ecf17e8fa072f19267a5a818cf27cc38fc8c2cb5f20a416aeb5165afb26564bc67a0a64d966e33c6792661c9cadcbe5a1672f232aeb0e3e04156a64cad272f30dea17a5895613eb52c48faacc6d719e5591f217374148fc6526a716a119298c697232931ae53aad62c50b5498fb58858c65562ac8cbfc414de55c2d92b342c6c27f1f5591b11955cfd4e27c4faac5593f196b89f91997a4c237198faad662869f091c153e46556a7232b35884bc41b3e56b913e15327678a1a16b520cab0b5a1c8e7ea70a926d7219eb99fbec48c41a327ac9d3e233239f841a7e5ed7018cf32742d3e20d234bc55a5e792473f3ed52bf3d85aa7ccf24e59b0c7da4e23ec348c246d7829ea598cac42d526127a994d91afc2fea626e47054f89720d230958cc7cfb1065ad0d9eb917e2fc43927194165e09d5fa1c419365fa7e4648cfb67aa51f11081a6d722669b5a95225c8323c8c9ae62c156231496a22bf528b935c54afd7a5345f8df051e24bc7a90a6f82ac41bd3f5989b2fcf6c917e14f3f16a52952bf3daf6163143d90abf0de42acc2160ab104aa1566c90a91bc6341af5fe0a92f4f6bf17e216b53c454afcea2fc7a8bf88d4e0a7305ed4dae54d722e4bd2a4ff27e938bd44442c6667535f98c20af52f4f62d4b12f50a830b908f4dafe5f034f8ff40c0fab1539ae628a95fd4c14f115892d2f5112ce1624af540c92a72bd23311a99c41c6865f9ae2558a2c488a3264c2d6647453966ffa492909b40cb60627e4e9fc539369f09d64afea6855584e6931911e4886f1ed530517af10978f92d091969ddfe4b5033791947acd8707)))))
(br 129
(br 95
(br 131
(k 8 14 0x8d1125492754438aa50228494902b32a5922949d284a95ecbc21d4d3296b52e6215287535023c57a22333a9a7c20652192818e88d23a94dcc94a3a99a044cc571427f328812147f5e83c9c4c153cc6a62351d9daac9ba665152b1673f4dee61125c9525ecbc9dcb454c9447c451d2a8304c9428b327d134911a267534d93a4f88b539644590e378f13250a95112bd98adc78a523165a17a4ab249b93ea916e46cec46ca4193514089b954815497b2f9281aca192aa52d8888d54440b14b7256a98ebcc315024442be9d31911439fb491fa5358a7924e7e835a3c6762ca5421374aa92b709d8ea53274489527497a8d924cd3d51451ca494cdd52c3)
(br 155
(k 7 11 0x50b0c5c952ab2c65964214254af487918bd8588f55bf429e1648d2f42d0e2a685a9d56c108f2ccc5a682a4fec39792914d45d4d2f8989898a59cbe425352749616b7065628a523446994bd7e8a51fb2b08933af642282274675ec9616f3)
(k 9 16 0x1e23245baa64a314a92dde62dd5725278a9dfb1d0b97e8a323d525bc4427c815d92b6789094af3152cf11e1e6a178b0c67a222ee56152751526389d5cee284f144488bec528f150890a350b4e88f54d9d0e2a4909527512178a1c3ed52cf172bd1454a5124a47da75920711650a4ab244e89b4a9e49092a897889b5ccc41552ca744ea55924a50b485121f69d54b0d6f2f09f3b90b19ca710e8f92821d43234bd0b2a62248d2f19e53aa441956c542d821672949496cec899872f1360b32961cad6f0f21630e5e4fd4518a85bc454d05e608d60d7c60955505e6a90f14fde70b131558a4cbde2a29454fe52fd438c3182cf25278a82f308d4d8c154945136f10f260ca5fa871966085cc8c5cbcd36146cf628a50b979a469b04ac75e24c5729f7e99eae2ae519234a4ce19ca39fbf44f8a94a59e85b04cb53c7c7da623ed8617b5519f491bc3266219f4940a15464c4a4a7a33d29aaa626510e18d3e27c892354613b1d45d5d8208f41ae74113b5bbec2e4da409522ac97b3d3b518b92a56f4519ea08cf97a76f119e2dc5599e35a8ee753929491564e9642acf29489f30c27d0aaba4a845092b47aa46793e4c56eb9888cf30cb747c30c875098221ccf54a3c679425288b3054610ea16187916495284a4a82894fbc45b9454fae442e7a54e92142c92630b9f847aa41e4ca5290aa1a0aadfa27452cbcaaa82a288918cbda9953789230cf5f112bd5ca7c0a231a751227572b713a2949d47c5ec95122f445ca49296a8750b0d9727)))
(k 9 15 0xb910b92a2251c4f525abc2d82b31e63cd762e4a954c245664ed535ccc494a9a8e90f9daa6afa055611ab30ab3c8f1284b594b15862ac97ae45c88928eb99685091a51d134528eb98799211b4778accaf95f5c8afcbc3f68f1f495e2cb4fc1c08f3cb0dfa3c50b2529bb0d8230c94c8d962ac61cdc30e52f18387d925a1a5711276a3c1c4f9231723c9e30b27caa4a68ec112b88929252c549e0e51d3d42ca960b0e1ea70ab314ee7d8952e4fb4782e64b3711e9bad485a26a1bc49d91d47bed4e11e16d3ef13ed964a42a4ff2512251d732d112949299bad492a52495722526f137929fd66c90fe57e521534aca53b92bc60e252c50b25eb2c4a62641d1317a9b5c894a6e731254a87d2257ab959b248984ac1c85a2690a6d8a165212741d4b290a7cbd65bc4224cb4e8cb7884496659254a9478752f4254ca4dc4572fb9788924ac9078d1d8250e2295a420b24a9e4892a64a112bd25483aa4a390729b13a99865994a9c136592f5292e9824f4a1d16222a4952ac4daf64ab92525c892a92792e44da0e95ca4eec513a2249293a2768aa915f96a4ab92be62a0f2946892a5241e8e8d42d5653430e0f29495e20955595f5ccb525085256ea92ca592b387adc51841a8d0224ec15592f47d234785587754c443c4eec17d83b98247a947aa8c4a4f527e87a3e7760aac95a262adf6b70fb3baa58a4b50f3ec1de262268f8eeab33bf48fbcc3b95220c7755896c7d3ec115648eae2232b3d64e8f0ab899f6b75c91f4748fca511094bf63f230fd8e9452e6228f9250a12d553119fbec958fd9f8652252b9383c97206755d1cee44bf48e8629b4bd94b063ef11254a56e2dca98889f2e4f116e5498b2960c3d4ecf))
(br 144
(br 107
(k 9 16 0xbb17ea4aacf6156fd3cda6950bf34a94414f13b878adcca4dd1b0ca7aaac4a9ea62b4c34d3f5589f2f4b731637050b72ce768f89f65bc672314f318acb1e26992f82adc78bf65225e46d9eb72a68589797acc4156e9f8ca444f99627cb32ade633c598d35fbcccb0f152bf4d20cb62d3462bf6522a685aac8599ebf25eb323665a7e32a109fd849b829ea1e232e32a525e4da3305232f5598416726525e52a6c91a0af513a8d9ea49e0b194fac46793e27de613ea57e834de6f11472dc6d6212f4fa8c97b2c276f152bf4789051624fbc522f35990525a5097e69893cdd1b82bcc7a92724e4dcbe0acb022e6e65b2bf57a25e4fd7c2be97a2ccafb09f4294a1dc28a152a24c4292665a2c65a7ccaf107b4a8a5274ee1e697bc49d4289d5eafc46cf14a91b7a8f146e0ad35ba24978f179845a7eab09f32af5fa2dc9b8d897a8c859a616642d5685b2bcca690a0f35585b8da16cab74a8b326c97a8c2f53a2f51226f5f3c50ab704ed8455936855ebce0a0ab5196e9513e5997ea1041bcd42156672363fadd2a2ac9f1fa9b4293abd92b24559198d82fe4a7aa8426e4ac9798d31932912e649431b1424893f43c4fc7da6ab5183eaac7ac64928d34ab256ea9)
(br 95
(k 9 15 0x5ed1c5ec9c1dcbd2869a3fcc5b08a2b251942d9c44952649865ebec3c5193393a3fcbd96c7c4ee3e7f89f30d3b2f65e2a485b268e2f54e4ed5327464aaca8bfc9dbc64f250fb14ab33b8a34c4fb2cd0a2cd7a0f159cec99af64a224952627d9668509f1650a43cff4ad3427cb3448694ed2a1f7335ec95923d4829c41dd674d49552b729226e9b34c4dcffa8a16494ff4dda6694a54223ea3a6e9b13a78c2c599375eadc30e3e47d3e1fe9f5e942d34488fa7f0b2dc4d93f858952256ebd11a2dc674a88d2564a2350b42acd9210e4bbfc9b871285ff5112b59a3e4dd433f1425ba747fa6e50a3ed354bcc24a9f24a3ee0abd24e7d896a7e3ea54494d494829273fe4abd12734de2464d37fa7d42cb23e27c8facd4a5e84f912bd648bd22d52246872f439bcc62ca44f97a11294cfd4a13e9509f33a94d2f10a3d264e10a3da2c6499e6e2a67eab50bf45194219451d274dcca42dfea16489b94e851121646996a927aa756e2845908599542c9558ff1364eadc235feab5992d2848f835a3e654e8f37f9a4928cb829fe8902ccc4b3428ab8f83692732aac46bfd42c94f8c920a46992414d33b1931f13782bd44e8da46a8552c1)
(br 91
(k 9 15 0x12f2870f0592f5823fcab8c9435260a105a4d0e1e2573b12a82d2489bd5a6226a1d24bd788d349d0f0b19d98649bfdf6a725e678969ea912c4b22532d0b63bbc52ac51f622de2465050d344bc53e4644b96305082a253ef11125ebee5e4649f059226ce62bc44997afb03bced274e93ed37fb2c8c8ad98b1b8299215c5ea75f64f4828711a477789f6234a4a253d27319af8631dc388d2358dc7fb3cec1165724c649fdf64bcbc559a657c49c1482c64c92ac5e9053bb4eb73f27257e0a2a33f8c91918aa4c152e22c9f10a9712e458b63f90a9564cac3fa521fd4a29277214bd24e7f377f9390a5254d32d25e2569a9ca4c64912bd122589924a8b20e64e9bd122254a38a1450d1b2ad821ccab9cbd44b9a6274d354982294f50b238c15623048550c414fa4292b4d64d24a6a729488d6091958b14214b24a93b3889da1492a4d122948d214911131b24a9d3bbc61eb3)
(k 9 16 0xfb46566b116658a4c588a12c5fa60aac8c822566fd78c2ca3a52c318265a3232de29f1662162ac62a4cadc2d0ab38d855b049b14a1a7470ee8c91f44c2c8ccbd462741dcf5a3aad82b34f90b27c8ca16a518630d525e88759a8c50e0a4ad8630d521869d2ad662ad1b4fb054f0f14646d2e11f51aa58a0d360946799dc4ec44a324648d7da1f2f0ee44d1d4610554993517986998a772be2776769a245095f46cac6992f62cdd8287216628638c89d889a3c7d4647cc92255112b82aa5e6975992923e9dc6447d8620b392f566a31f61dd5647d2b46d2550b054e232b1058c14a1939a6bd11a69846c14f1162d3a3acc3c49cc164e1128fd1c4167327699058ca7c2ccbd7d927315e218b2b2260a2cc9f8ca9d96ff08960897a8cf30ff2acee7ab054211b50aac2acb2c111926d26304ee26cc150aa58a14261916315525ea8c8f9192a58a23654becf15ebf469a0a34d42112fb08534913052857a414a14f84adfea154b054ecf))))
(br 149
(br 79
(br 92
(k 8 13 0x2360a8f0a71de0ac112660bfc828c70708f305fe23446b061e11a41506c13ce0eb317a2a542143192a4a9c9e2224f0523f0724641d27a9c451e20e88a3e630ce92af5fa18c7504546953056091341d1129aa0a8b1f79afc465272fe26419112fc2871193a0c4fd4f234788fa34829e25fa1e419dc1270554a9c24c83828a12fc83889eb2760833d5c8f9529708382c9de6cf031d4e4e8f90546482c9dfe4947fcb429af392bc49c8a14d95393c160ecb049867659e423ebe9794d7f96e0a4bcff57d923d47fa0f2d464658d641d67054b88c98c8ca0b330c7133cd7e11e29e867307947a4c46ace1eb7)
(k 9 14 0x10711ed333c23e1eb728a2ecc323293b3d07478d38da84879fe2f51911baf9ff050829e4e620a8f49c3d6e122237193f5428f21eb70a18789cc9c3caa60a1425ec9de2c1618499871b1868f09b2a60a26de2c1678509631b3f443ea643d1f61a3c4794d8f8a12731f46c9f95f4164e8f67b0482a1eb769a9c46e0a46d923c63e272a4cb45151baca9246e73050f3a888d53505af9faf12a6415e225e36c9838464ee46d4e83d4c46a5e20ec914ed3236a68f11a478d32353a78b0446992b7878f314264b049c9928d20a2150510abd64adc4b91e25d6f197facc44a322c60a1253ca7448a3da64165e48c3ab4c91bc63e28449d3a4e637050bb24e7eac4b3a2a4a57c9cab32782bc60e24e78a0b491e249e0b390ea438a1a68a1272b182c65fecb1662a60e25454a963e0f33065b1f25b0723e97d5c34882d251944923415924451f54cfd1e262cb17ab71252f56ec92a496a4a82b04549275460e65a0487a0e50467d264e8fa994924e495a64bcfda4a849391f6992f4169289127609fa4156ec9087a3c82c1d428faa68a25a3056f4924e414bd5bb245e8c13cd428faa44b56e65c65fe18247da643d1f254f3590f33063e8792f1675383a4e699fb4924e7eb244bdfa65c65e2bf))
(br 84
(k 9 15 0x8f10547bce0e3249ba0a19282c6d2ef3192c111943e7625e3e1059ca0c8dad5268f7facc47d0f26e82a1f074bb0c34d0e0d347c7d2610546d268f305fe1831f0f23d9830f20a28582ff61a9c838fd9792f6091f4bc8fc8d1e0bd38c1c43b05fe1dca9a53110ee3f50730542c90a188929495fabd3d84397a8fa2307127545424a5fa889ed860bd83c9430cef1d2831f27e83c45e6bf05aa9e3625c575c891a849334c2d4632c8864da3e698a723b373ec4758ad349c6c24d4e1ec935c92734d7f1147891a6ea113747ad43b91d47b4c3b8444d6b5223054bae447da613735a3c7b9fafde631445afc1a7275f9232fc8e8d2d34158a8f21e5f90543cbf3bae41a4936286d0aeca4d2c5508c324c2a67949ae43d8d28f82a9d82cf12605b7fa4df68787ac4c7ab0c934687f91e9321e735a8a9a768f23612a6947b3c889630f6989343cfb12a7a8359ecf382a5c43c87c4cb223ccf79a3572234c91f65160a465054b9454fd1b64cbc9d9194152e1dd92ff0936489729c7f2c85b1fc7358c3d6623c3facc8993f8ca765e859cfe236105a8a2cbe0b493b97a1a694a3519416225923a88bcd7eb7)
(br 94
(k 8 12 0x7992f7eacc79a5ecb30c61c3c6188fa1e7f598a12c596ff0f124cc38f838982c387861c1c61b0493b2dfea71720a498dfe52587278384a63e892e4439867fa859625aa8a6cd37988f92f1ec33b0d43293241f6509ed2ab97eafc529292e46197e2232734d2ef3305420f1608f146cf6a108da5cf6b94d84d8e31b12726cca508a578b054ecf25234d9646cff4a4d35998213a94c4c3edfe67c6c7d84eb4c8d93a398671ce729759c3d1243c4953abf10a3fd1b4aacd922744d9254eb244a9254eafc348bf43cf67a848d053982a5d72b7)
(k 9 15 0x8783864c1dfebb0771fa47e0e79a852e2d443e0e23e633cdfea14788f2241228747a854ec30a1479761a63890a525297991b88a856a1ec44a4c3d9271103490aa18db141198da851ec35389726c33936273274bbcc939113cd2e8f5cb3c6187b33cc30f6b9888690e64a4ff31a841ed42c9043c9cc550b0e0e1427b08f94b0dfa26c1ecc350b1430d42d314278986fd79afc464c54b9f618634a3ccf43da65645398b295a90f2328784e5fe937d8cf43da6a72623fdf6bf4491b43c10a9b319e661afd923cc79a246797e18a9387a6d72b708f4991b2371961840c6ca71821271b97a1c57d4e60b0e1e11e8d0f18f8c587ac48793f545932f12d8f951274fe414f12d496abea8a34a8b251ef30978fa1e29c96a1f1f47b0e0e44446c1cc11122849564cbc788fd448a125421626183458fa3592f31513160e31464d45e61e2a17eb0d7e19258a1c87a9c829494e443ac4c378992878c9476a27f11b20d0e53a1e20f2d43c3268294c6c53a1e8fce6be2e49d9e6c9a8a34588b16089fa44c194849a9c975cb144b861cb48fc6d1e65c65fe0fe4acbc8292d2764990b3f8cbfc29cb63982d964ff0f172478589fe0a46c8dc142c6922252b199784488996c6c9ca5a42c65fe27447a443fae41c5263fac61e9707f4e8a9a154e414a758b4c232590853f54b490ff96a5512bf21e2fcabcbd0f4d858c14f5092854b91b1132d1fe8b1fe47a147f4ab256eb3))))
(br 94
(br 159
(k 9 14 0x2529b8c17db3c20d3e3c4c90fa4aaac275e2649ac379165182fa5557075bae48da16236d32368fc2c8da4aff23e2e4ff968ab1e283859fb074f8b920ef125215d0b6083aa44955caac4e88dce5294889d236ff44b4c41d0a4491342c3fc3c3fc1d2ac95bacc839231ff274a5822c4ff1fe252ab839fcfd27298a3f0b598b927246d12711725a9e2fd6795541498a52f10fab914344d6a895b88da52b5036c95422233d4a56acf54a9c698d3162ab28669894a84ab34cb21fd727b8889f139324e254aae0e29c9316a64b3c69a7c89a368fa0eab7e8325fa3facc4157234e369f1413b8d3282589c4be34cb92a53eab79887a2439aa42f9520be9125572ab11b9ca5246d1246c8da2552d30ab0f61ac7b448ee9d89869a7e36254a90ee9d87b256ed70839fa88d24519a64bd237eca54227d0b3cc85a4a94bf44c52d4953a94add1224b271535593e4bc9f518ab26296a8c9f85c1c23eab85bccfd11243d0b117134a90f117134953ab764850c44f312f495119388f9d51185a8c2226728d2afd0e644d25445162268b28d2a2268b1cd12b75c8f325e83cf4a491fa6a7b11071558895c8f30d6b74e8a33cd032508b225ae8fca552bf)
(br 169
(k 9 16 0x770b2995e2a71e269b2c2ce361668913659ae4b506f5c92d59b2416572f18982ce7b1b7dcbc2ce4a898d3495137e8549722e4a97dc44a8a5b13979130449733128626cb0b94a516fd06b51c941ad315c933525431193afc112a7608c116f2d8989b09ba3bec93a9e36cf13e24ebf17e324d32fe4afd858bf0bf2ad722748564cb44ea5acb172fd898969a689a469f0b799afc20ab94f8b95fc9c2fe4e173517d89f918a12e65b2f88834e4a82885918c99691434cee34d124c5397ac9c96a461cdf64b8da0c68993b3c4152e91864a6cb77dcbe36d7038913395397e0899ca9d960b769835adc855fc96160ee3256eb31a64e56ecb27a1e3439ca9e36ff0ee1f6895384db25396b885a5ca712655b5cbf0a13ed7e1221a74950964b96b9ee2211b27686a725293a5e92afca18776983bcb52585acd460949dd9e9b08996a4a24a96d0cd33bacc9e91b49e7250d694e64a2ce52a76089ba86324fa9b07d9492989925a1a9c4a52d97afc1136992a5afb0ab34cf19ca522443c4ee85609294b5390fe37a54f5495720bf1de5a92a52856491b0eaafcb49c8972fc97b26eb2949512b32724e65e2a4b9929395d5252d6524a44a93ac92e49ca265a3241ce7a910539267a9ca241dc9b48912578db5d6f0f10513a9ec3d3988830697139884e8cb29d83310de30c634b95645983399387f196599ae5bcbc5564ebf1ae1529d30556618244894e983555bc3e521ae157394fc146b860ccd3ec90c3539ae3256f0f24e49ca9a587f22e66204851fc670b9284a92de668bb488b7eafe4a4c453a0b390979cbfc4164a9890b2cc54c16729f0a9166b7948b729c1dc6f5bacc5496ed79cc3e3707)
(k 8 13 0x3191628469a253ecb33c65afcd7105978539ae5faae4e16a50c9e53111e64b65e2ac97a4ef14f92727c1672d948fb25cc94e9e32f5b84e9572d3f44093a7f0f341d569f10232c82992b74ecbdae25b071fa2cd6e4b5e73708b5b9562acf14fc9c78850bc51616f2920450bc65a1529f08b6492d44add3b2f5f897cb4c10fd699833767c4c83996609a6196d39991113ec193860aacb509f26d9660bc42d5aed39c8509921a52f27de2671866793ec119e6193ed37e83f8ab6bacc7fa7c5f8616b99e304f14fa6c6b99630d075fc9c0c64fafde61fe9f65b4e5b1f1363ec318eea15f9662ce7227291a4eab18635cf654ca6224a478a52672529d18650d572d838215564eb5c4a50ab30715f94ea91fe44cd329c3bb5c5d65eb394a256e284919653b844e8e7fc9ca1c8d3ea70c93c50a7aacd830f)))
(br 89
(br 159
(br 91
(k 9 15 0x9f4289f46b242acfa1ea7346ae443d1b9c8ff24652414853d4c52c63209a85235920de3ba35723d46497e8521f6311a9344887a37391ea628d3235631904d4291ac90910ee8d8dae48b5d0c97f9a648864a33859d841e4a8ea32454bc324ab7f89d699232d3b87f34cab3042957e893250a09f48c643b8ff0f1722328548aacbf0854152258b4e221a6892349111ab9089305a69d7a96423a69aa9ea34c89bc50a1fe9f64919232f110ad310ac958883afc539ff190d34ea6e2630578c4c51cff96869949293fe5f0f44d244a5ea8c8855583fa34ab5c81454e85234abafc89a168db4d121d43fd127a9268b1fc55cd33febe8564a543260e4a57e237554963220b2f252295058c8a58ed24ee4650f119388eaab095b2b252641d190b30f20a8ca82ab34c11f41528ea4bd294692abf8892f1254e60e8ca1e8d23243e4a4be52c924a41e52bf34deaa9)
(k 9 15 0x1193ed1e9327c2e4c13ba32ab0abb09127a91128e330b0f52261647d0b8c8c123c858d342e36f521678c650e46c8cd4c8d89d46cb9205470b119a99198dcbcee14b1b2362331b85a1c42d8247a369311b9e8afc6e32ab24a9f53c3c488573248d10f8fa32b19d8f12d48d152c979885444565e28caab1f11f2687f4650a915588cac437c2c3b848ca458c64609650a19c94a326d1c459175422848cac692ab5391108546d1c4151198a3a929118cd4c5c8b9172b50fea148cbc438ea82882b0496a15570b1258288fc2de2f34fc1c88a0e23c8597881224a985894929788e5e608f54cbc7ea0f0b040a6e8d898a98f87aa0616f36492521679c7c2251e4e879a230b40cbc7984650b42bc473074f9254443c5378fbcc3250a2354307222285fa0871de3ea979d0556bf0850f34963a8ca4e6e28c50c6d0b08dcf6729494c24d82858a124e368908524d1e214a151c650e23ac111223e33250a17dc6d4e4642a51a6495620aa949a368f0a95a9f6172832d4d34f8fb49592a3286a498a92a524e5298d8c92ae3ac11378ebccee27c2c63237c148c89f37bc42049596a34479054fb24928c92ae323151942e5a2a4c914b19a49dc42c46a1659969295aa0a4a5e242d9214958a1c2c692a729aaba929f8ca1414c399648c975564945895319439494fa860eff1fa839e243cd38d8a346e5e1e297bf52615378c1c29a82d4da71b1a634ea62fe5ea34f88fc6427e331b23e444854ee36fd09f4286715c9f48c1d561375097e649e27f0fe326a24451dafa342949f7899246d1f558c95fbf4505378f844d06363b8fe2ad3716b295faa5e6d7))
(k 8 15 0xb707f44bcc79afe2737096a05e612a572a254a04a52327ea7e26018eae8996a5c4b512bf252c9116969824ebed6e15796c4daf2f1864f8ab2c49f0b528b0588cbc2a4f1a2ca51d26e1633997c647227cab0c3a2ca45a9571d2724793f1953c1c3ccc19b8559fc1d4c5609e7370fe5b98b2f969372ae4bcbc4bd3b4a9524ec9bc1563398cbfc30cab27c55a9cd313e618c197d5dfa1564f8e4bf29c50a74509e23fd92c11fed3a28f1232ff16a2c6327899cc115652d3ed39c89b187193143cd3662d04d30773f8cb12aa325e3225da6232b13058aff96c7c2956e30d472222c60f3b8f82dd8707187110b734986c1948b751d4118218258913475bb4c51cc5609535356e2dc60d1e86ff968815145b927290adadeae50dff2d1fe55ca2aa42165282a256e9d0bf7fb065f0f))
(br 95
(k 9 14 0x2dcab22c9f079d0556870f22945b95741389028f222948f313747b3cab8ea1610e55a3cf3a08a3246a0a3d3f1f10b48c5ca52f3359f64a45bae5ae20a9f2dc69b3c898d791bcd1e19ea341c839825b9644a58223cc53ee4a554c5839bc4968a314d794bcc92a4620e6b8cd867642c64bcc8710e5195734d1ecf1e65194134d1e9f8f9a45191e23cf6223274646bc95295b88322c35916b7102a306b5c9ec35d0744e6648cd68fa3d3ef508fa7da647cab07b6493f2f5192525e92c3d0b25e479af135b90f23a3ed0597c4c94c7d8244c85a531f7e869a83130d34cd1e4ccd32cd9c87a82252b769b5c97bec34d1e2ad471f8885065f1302a98a79a0c7de6770a337860c8d0e41c873d9370f729798a32267b10ed30f33dae435d46495e681678810f6b908b10e0a35a3d3e4a44fc944951e31546314d710e3bcdde7410613b862c8cf3439ed56a1)
(k 9 13 0x8f23e9f09323e9f60a9c479256089ba4cfb26e8f20a8791f55a6e775c84dd1f47c647da3e4dc69c7d56776287dad4468935abf434cd214cd3509268f1425aa8c1cc82a4cf211f39a528d9e505698d32253d14d42c153b3c89a0e9b93720e9ba3441dea6f828790e6519be1e20f112167755893226f512644ca326e93468df050e6519270f1373b8737a926b51ea3d47789b4d4eb708dd05075585aa7c18b413baade633c2843cce6f59191b3cda69f16a2c49a46ccf25483b154249879d048d9e6d33baad1e1f72f48c6993e67d4c508f309a50b3d6b2907aa356233c889423ba1c8c93ef55a9931b2e426820e324d8f8c55093d4652623a7989f8fb4c939e61cc618fd04eeab51858a4c8891b7aa1e8d06b1cdea43ceeb510f3b90f0e71b7ab24499413baac43d264e50f44d1b3ccee494b588847c450f155318f3234e617cd71b7ab4d6ed7))))))))
(br 100
(br 119
(br 146
(br 91
(k 8 16 0xff23a93116891660f33b5f85fced05449231ff4d17f3b4a9331271b5ea7c1e4675988b2ccfb4a8852051e23d9e10a8f08f3c50ab30cefb49ab48790f319059990b5984de67051e22dc8e5a51c1f4952d637570814a4cf8ea0a85cdcfb20b0f49894c2c8788f35e7e54d4d78c8dea4fd2f48c9ba670b8184499c732148d33cfb10a398cf69099c8c6bc767e35e3646e5a61085999292b899cdce6c15ea6c458863996648d057a97a12b0311e730e6516068b6793f0b39f90c8e966c749aa48ea16217338285fc74c62670b21f0549816cc723091a54bf7fd34a18b1cce9aa3c165a24c1bcf6399263d2467d905788ad0d2958ea2c0d31d3186b39afe761ec574cc4dd3b1f53394c2c5f87dab495a68bf3ee771d8187d90f4cca6950d6bf2a61cd23aa90b48cd62173348dae475237da6d7a9d)
(k 9 15 0x9f26c4f8d70aecf4daf45e9574f93350afc499fe0df574de16b315224c50b0c5d9673b13634cb31a639b5c4d942c74993ebd0bd4d89b54b3e3a0cf5eb1c63a842f54a2368731d5246c6731d42bf91bf442d8e61841c2cc33fca5a6c619fea11fe9f5d89d27ca92545493f311212f54a19d3e186f51c5526b1333d8e60e72f42d3661a857e2160febd176398fea17f9c48585094a7f21dfe46c3fbfd3e8559c1c5083fcfea51fe41a85761063fcee4aa940733790f334590b41aa43d87b4bd0e83a857e0fb2857e2f4a91edaf2317e2941ccaebd6bc2c8fa0a978d7858429525791b3d360abc1cde12abd2bc2c0bd4a943073f8a143bfd6651c41b5c839ae6797b0b1ae2148978c1430cd350899a857e2770759bfd3ec10956788b1163fa55861024a9fe874ed0510548cd34fb3d6a187294ec4f90750bfc24ea12563acf13e498a5b0c81106499872750c157624d1f4ed051075d8898fbfd6627c93126d3126b310549a46c72768f8ae1cc9334e3acf54a3c2851f48c479428fbfc4ed3347c153e1a69f4150b0794f91e0c6850c6a11e283cec43c7cfeff59899a2c0f681ccc5743bec8588b7facd7e41ca11ea81a3e2850347d3a49d344e8fe8fa1c4b5261fc93a6a86a5c1586142ff186918a1275ff4d0f625a7b4ec149790347e46106a147dfe876383d8e69f26c9321623e9b23e465711e42e6e7f840cbc7b63a0c4d93e4dd1b4988510a454791f236fb23d2a23c478ee9354c759ead))
(br 126
(k 8 13 0xbf0fab7819197a8d331d4225c9f1297a97a4a542bf0bdaaade6631c9eafc4daddf61eb3d5a847ab4a131c50afc5488f568f52f536b7a087aa3ead252a161c8c2f44ed6e5ea7c23d264d86b3ed7ea918e0fe6f22d7e1ee6f3ed761264591f4561a842dd269d89367ab4ca27ca1142568bf17ad34f9552f56f3316e598a15885bced5a8b067a4d5a508b733cbd4dbed0a524a92f42857e6bccc31cbf3d8d74984ecee81926652f59efb1e26391e0eebf18ea123e9a94b0d4a16e4fa15030852055a9316627daf3b0ca24d5acf0639ae2256e654daf56b1d)
(br 96
(k 8 14 0x10316e93c146991b59bfc679474dc9bc6d7e1ea9b08a955bc8c40d2d1b8cf246b79f859d5e530b21617b0b4f88da1c8d9fe82a7da606f8290b7aaa41ec7fa5e732c8d6a512d7fa1641d5782a7c9793e25e874d84bd0f293d87b3fd0b3787fcbd1b45a857e27d0b3fd764b5210959692da2c2c9eaab230854f88555cbd4dc156f330bd6b97e2f56e7f91925e3d8b79dc860afb05ba565a3c42de9a8f7a9298588ca8494c7c23d5a23c45a854a16c8f8fe774acb5fe3d44f89d41916154652750e1148c9646d47a860ac3)
(br 131
(k 7 11 0xbb9da14bd2852116e568bb508bf2ed4a4fcb49d97a2dc752f4abca65a10b297ac2c5f96e09f3bb0230d26322dc5b8c269ab44fa145b8bf4286316e6156cb6430502ce373d0ea2cd7b2d8592f4cd314b60a2dcbb34c5260a2ce768540c4d966bd8ead48291e51e064849398199a4305509ea16647a949d11e23a8f63ab482a5223c6f7f88f5d93a23d8ea11fe949295353a18c99bfd0b39a565ac3)
(br 91
(k 9 15 0xc34cc82c3c30d338584cd5a7713e8582c845e8bd828b530d3f7a9412d4c396c8c22c9f44889598216572d40c61ca45a86b7dcec5ab3c7d96abd4a881ccca29f65acec274ee5250b0533d5b1d1365e95261a664144d98699a832d91849ad482ccd2d8c899cb424df614356d255599c16423ec56ad42563d8ee37a55872915a30d333b93342927050e649849a07457db3c4d9f603dd852e5335cbf1f69b99af63b2f12b3ec95b0c96cce0a8783ecc395c14908b39fa5aff8c92d15b0308b26e7e3d6de359ef4120b3308b10a9d90a06fb1524e95a3d5034ab0e460935493b0512e1f6bd4d88b0bd4dbecb285067a2c9f1169d5f88189d2157b3317a13a6381bed36650854790508147966854588f61831a1424e8a81485f6ad256818cf918f748c6f998bd18e4ec0df61dc5dc0c31e569361a563b4d1234a90b4752334859bfd0b48c2cd1a2ccad3099f1d4289fc8dea1726b2cd26153555142b4eb2d1663ea4c26cfabd0b9595554589b27ce60faad3191d0eb0b5987d4989b5ea16822ae5ecf4adaae50ebf2d0bd8e86f143afaae8b96a54478854b435af57225a8b1ac3ea4d2a1574597a5493e6b5f9570f6ab92b2d0fa2468530af5375504a9ff5f96d166626c274958e96606342c7536bd0f719ebe2559e12a4d99d7a937d9230a0cb4f50f1124d6bd91a6c968bd3d52d9184a95a4da1444af63a630f55488ea14f50d64c6168eaf5362155a731554c57a2f442a54ad8ea4d6b1b)
(k 9 14 0x3d56b23246c71233fd6ad32763ecb54984bc7dfeb3162475f61a72d24d6acf21642d7a2d444936bd4f88926c7d2e44fac44fad5a62e47fa162e6468b21691a6c2f6169363826cb18ebec12e899689f24e7a126958ead59e2468b1555293e21c6f10e3d985433309b91bed7e10c6b3dc5aa825ea4c3796a0dec71af3b1d68227d7b0b11e18d3e42d8e1ad0e0eb412d52eff59a140c71d7fa16474fb6788ea4296c2c8fbfd661dc7f063c7e5b2342c4b51f6391f1428fa5ac7a6c742764296c15860ff99a2c1cd2340d0efb10b3a90e3fca69ec870871233e9ee9305998875ab1c8590b13f1d10aff5a8870aeff7dacc478a2a7d0611f1d4983de3b45485f6cf10b3a83398f1daf9190a4a947f1d14b21a6849d152d23a8cd242769231e5b2182b0e5e2d5410f7afa7c1d52f0b10e2d52eff13e27e4627c977fb4c21d16599f6bf03dcb64612da19428b12d43acdfe0f72d85b1c2d8e6498937db3e36ad))))))
(br 89
(br 127
(br 146
(k 8 12 0x2168522c50a348c8851cd1a255a620e56cfd528711620485235464ad374fd2ab714a22c8ca1685508874ab1c6096e1bd469f09fa3a76508a128c42a7c429464aadc8f9f842a5479a858e4b4858d342d4242d0b6547c518b778cee42214872dc9f5ea2447837a8c82a3c9da7f074f91f41c254d242c643c8bd5190742c9d0e63aec27d6e1dc8925aad63896cbd370f32b68ea6c7d3b90878c3d1d0452942ad8269a14ee27d1d15d5b119f841a1f432768f04720e22f30ae8eade562a32b14a9e92d34e8e5466f211424ed524a93e544a934cc237cfe0e7f)
(k 9 17 0x25b194742f63a4769ab70a9d5d2d8ca161568517a958eb0495bcc7b849e0a4acb4d20bf38a557a41495c642dd634915f5b9571d42c6c93a569ea5a2575f257192572d4287d256b18292b4644acae3fcb52b1111f29296adc4ad2e548978fbcc8ca928fa8ca2a5a8fab44b9524fd17113a92b49c49e571b1119f92918cab8dc74a188b9592bb2cb4509379f91b3ccb795d150a02fd1f93d24c7378bf5191f3dd1f1b4442b90ead528518895b849d8ea1569e623cf337d262b4104bc64ea2b60a24ead528b12343c8fe47ab431c7f3887f478770e68323c8b1fd5aa512e17e639cd5a4788b5b83fadcc12da565a1523f8714bbcc3f89795a3c1fd2a4f91ead13e47b063e25c49d2b6392ef313e20d8e14ac745ab4c15089791593d243f90f4b54a82cae22c3111939439692f15b2d2364f54683af6a623a97ab496c1c979e62b5192263647485cb60e8514679a0ebd0ee4195d2b51e1073895a872b68f3a977119f91f12e4393e8527a1867196c1c47d2f41cee27c6342ab45ea3ef310e4786315d2e27c9713e46a3d771195ad44dd2b5b823cea3f9dc8f97a57079878ad90a3287095416925eade5e28443d1c5b95c49d0f1f8d85453f4387f5bcbc51e369fcae22fb))
(br 121
(k 9 16 0x959fc8f2228d88f4fc4467f65958a1a6f3f85b1c9083fd964e8da16d7236f7111454fe57d3f10a7aa2b49478f5224de1eb1340c8dd245484522b49a3c7c3f50aa2cdd7e1524b55a7513f4be5a888fd8d9451e32d85a1493a2225b3f12e5092637cbe26f54558e2528dbf5550bf4fe268f9498da1481c545588acbc5090b2763bd5ae2e431d1b969fa8523689a564acfb45455ef410ae788573c44ac8f4a4af2f27e958675e9e3375f8254af1f4bc3c63f0314154cfdae2573f0ad2848a4fd534117f0b093418952bcbd8e4dd3b18f2f26e1fe8e31e5f2104bea2452551e5497b3f17e4794b4fd513fcae0f2523e4ad1e49c7f20e8f5b8a2a36948971fe5aa0c7c1fd0247cbc8fa833715247c5ba252e25b1f4dcff2b5f9271fc93a0e8f14a5695222e165890b449152432b3fcbd8e2362563e1571f8ad25eec30c34be924ae5a49d1511a97cfc2bcad1e4bca0c7c958574ac4b657418fa5c4ad1146838953499789e913494ae828f7b91f23e570af2f1295052d8fc0ca092f338519363f2b8f52fcfdae23688a823d6173f15a7a9868f1494ad0a7aa06584b3bd52b49cbd8eb5)
(br 133
(k 8 12 0x51d1f4bc94a4a97c0c31d6b3f12f61a4b210aacbe061fa60b0d2590888b1c1bd8eb59fe0c4dd6e4945b983296ba7e4b4979370deb59fca58f5711f92a7ed312f49c7ecdd7e3f5ae21e97ca45fa1eab17e50e1e2a65e755b826efd15e5215cea46d56bf0f59495622c549bceab79f8b725aad444fd0de4bc4fcde97a15fa1ea812a56f2917e4451b8f8b71271b9faad8f4111b4f8855b92f35c55afd1618242a4c529267f25e87adc3f8c245afc2e439c6cc29f929113f4d714642a7d6abd)
(br 130
(k 8 11 0x5b8ab2dc9311eb188c9c2fd7b1b08f83847c6d268e9194552b2f41528f7b98e939788789393c451b4bc26e5e8c8d7074fad4838a9c1d5635d0f4992b2f56e2430720f2b20ebd17a9592b44adc5b98e939788d91b83af49383fc9e0e5bcad3f2508f17b1b9787f6391146c4ad494792b2f50f2f7b847a4c93ac4a49459597b2f5bbec9ba5e90847cbe922dc16f37a492f63ab62a07f47c3d0711e49adc97b1e56c3)
(k 9 15 0x4bc94a768f18225e813c64ad724a7eb1c6b9fa25620483a3cf19fa3669cecbd928ad20f3b10abd5aa7c49df692850bf449d1f454fead6388fa7efd6b82d6929f92711f37a9bf45fc6dee1a72583aac4ac23e4e2f6375511ead429292ac5faf52a0892b692204895ea07150895f8892f4de85a093b2f423e765597b271265ebdc5ecbdf653455a4c34e4e8395d95cec4be521e27f24e764fd570320e2ae4e4de5e9faf64ab718e40eae14abf31e5618ea118e47c7cc62942b63f4115b1516e838ad2558f2ba68a10fd8fa0e8f3044ad2ab7948f747c23e7f56c5556c30e641cb1478a4a571b0f5a4b1c63c9447a362f5eefb0e6292f78d8bb3dd1e524950eaa963ad65e08fd26365c91ef7172d712510a1b47547ad65ec7498a4c6cbd3d420f3b21e83d4d1e5cc9410a34cbd3e984569e63610f5320f3b4783c91b3b5cad53e35d1d1aeb11073fa7c2fe4e7b8d73dc2fe4e7ba2e8231cf77d88f23f411271d2925e9069f5ad7c6b8f741cfe1f4fb2d63e12f412c61e236fb0a98da2d7e2f4f5494b54fd1c6b88f17e47c6dee1fc8f24a23d6a9f2fe4e4960e3d4fb2d483c961f535588dcfcf717e1d51f2715a7a8614288f0c22bcfc639732f3a89b2925ea14a497af53ed041567f27e4e1fe0e28ea99fe1f2503fcae1e5151b97bed6e43c4bcbf43d1f4ad0f1b07f87a3e83a3c5f982234955b90747ca42fe4e839471fe1e8faac12aad23e3e2544a94b2997b1d8711)))))
(br 99
(br 86
(br 125
(k 7 10 0x2fc8f24acf19f0324b1f0a19fd5626d9e1567f33e062baab8fc746199e23e3705054a1e3623b65a1a3eff25611f5317f337b8c319e4cd4155854a1c8f61d763e0955bccdfe5044951e7b07f3692aab2563db3c92bfe7f11)
(k 9 15 0x778f8831fd42ab07b2acfe48e3e9b0ff4bc8fc45153d5054188fa2345454f51070535a7c20b499792312b8892fa4c153e4456e1453dc451579a3c7fa9a2270ba29ea4c44be32f52364092b26e432d27e7fa5e2a7074fd260a44c2165b650ab859e7451e6f5a09f44188eb3d2f4d8a15f89bbcc4766ecf12b67cbd1e2468733c48d3aab8f89f99e97a6c33d3620ef540d3e6b0cf4d8cf4f891a7d571f09b1fc22a0d561fc834fa845ba5e18d1f9192f2669f2de0a47523102836784cd077a9ede68f30841d1f4eaac91a160f7059788fc8d9e9b25e919e68f29626d5647e4633c67a85069f3ec94919e623cbf93a5e4752f25e5fc2cff21689bcc829fe79d24ee3cc4dcbc4ce269f3fc35afc0c3338290548d6e79a3d0a4fd130fe85afc3fe566b1064bd364bcff3bd0c50e4618c99c153e57c318eb235b87b2c4f70f6175633f79a3e221575351ca0cbc44e8e27ea697c1489c2c9fa5e4dd2f47bcdea25e1fd7f23143af92b44e221363fcce0a51d333dc4d9fe469f2264451d48d7eab1570b0fe1fc8f58a164dd2b44e5ef30635fbfd428b246798a4a6e5e085418ef437f93e44c4b52e50d3e8367888a1695a264160e9f085a5e6ecf3588725ecf1234bd9e9f12343a6c4b8a1a0d3e4daae3e4148295f88adc20cea1d60b2f2660b6b77ba3f2325a9782a65683c44f6f311148d3e97842a7e3a0f32747488cbc79cad373db3d1eb507f3fc979fe83958ab20c958aba195f3594d24e416674923a88d0d069f8381fd3a830fd2ba7fa22630feab4181fa0e7ed7cd69f04ea0c52d527e9ae22878f88ea2291a57270f53f8f55bcdc2de6e4448cc1496a672fa4c1c0c2aed7cc652e221fcfd91c7d1ec3))
(br 95
(k 8 14 0x142fd10b4e91342d42f30ab27cff1eb0b8390b798851ec292a6a160b070a123d5285bcc26c3d93e8f5488728a852367ba3d4a28a851e64fa3d3a09fae8f7a2a141cd3e8f50c44c33313e9187fa471949c99c2d0a13355a549389b99a1647a7491a2628a6123e66a18889f2ac2ae3a97a1657646a17ea2c558a910e2f512a524608b32af63aa17e89b156952221857aa510b3fcd6a93d888a0b530538385393a8eab0f640d3f2f266143538cbfc8fa327ec8c2aca681c2d0a44454c1482cbc9fa569ba3f234785ea949d08aa1142fd13755c2c389424a91e4eaa5e7251277ea0a4fcaf8f73dcce2211e152f73dc4455893a94a93dc6c1ee8e1ee7efd91899c45fefb)
(k 9 15 0x41e1688aac45adc929fa88883c956ebd0e24787b23e224bc979ec4165e8f92aa454e368388f978215271f0f642a7e162173f4bc839ac97a3c9f871aec7e22b50494b130d1f1b09f92987078289298707858932ac97a0e24c9f9998455a2c8391f41d1ec38888dcdc7e9521068b589872b27f130de97a4a61c1de630c3fc9b558c347c6c4649b5589fb3cc347c440feab8e87f1868f91bf5f6a10b51fc9b9584fd9e9b7d8ff27c4c536b513e4dc960e19e37a8441d197fa748ca168b23683a5c88a4c9191f0fe7b9791f41e163ed9e9b429050ea2060b2f1194ac3ca6e2223f1923e9b4fc8c91a0a2d6324d923929252d44dbee22cf4789726c5a9f71107b4d85ec953f2313626e4b0b7e818d3a50a2c4ae66a0aba972269323c45a0f0b0b54b92550bf5e60fa5052f27d171313a4f92e2764b07095c16ae09f99c1489a5723969ea10a4e92a8b88a3c4bd0748c4799f3792891cfd3711f2f45a6c40d114e8cf4dbed6eb913627e0a9789f26e468584da1c5ca4caeaac16b19419369f0b54d8be26cfe12a4dad53e7b8884dc2c5a885ad4f69f286a991d9fa4a99aae0e04d912855ea7c49aac27cb593c443d8894f9272f09bca56a26ebd2ae4a08993a7d2fa0c2dfa4450509f1c49b5a9522a5272f24a2c47f1631926e2323478ab2665a9272f0294a992c865e6f13fa0a1652941549627f07a9c4fd5a8b5588a0c4458a5ef554a3de6d7)))
(br 129
(k 9 17 0x1dc9b1255c9870721e17e2630c3e9869d0e69f1567f8392f43df643d130a99f64b0705197e5efb5c8b527c6f266535292f64a5a8b52c8fb2f085d0e4a5a92342cf53ec3c4952b4be1efb4dadc20e4a1571f11f4092d4751f55ad55a16e19c55a163f250ad4f8ad3bad5720eeab2e48e91d11f8e9dd56ad0ab24d5ab77db3c8590b60a2227c8797a0e156771554d95c4e94a50945455528779817a594dd556e5cc9b1561fc7751885a744097aa32a491a7d060a943bcd0b4dc7c42cf38f843bce6e27c23552f3839ac9793779854bcc9f83a864a42cc141c42d314dadc8aa6e2363ef309ba85fa5b8509154e9529bc7de7410a142e4e42cf38f8ab12a1429b9791a54bce0e1aca10a3359430b9bc94de284a3262b705495a87b3859283315bcbc24b0b0cf42c46624446096f332c867a8d43271fa569561656e1565b97b2585cdd160b7152508b74ea1e5e9386728cb73cc2dd170b9b879a1ca38f8ec2a5e6444f347c439e67f56899a747f5bcac14154a75e651885bce6e22294aa49f28e0e6b6192308787c443f50f2f09da747e9fd563f6472704ec32aacff1d9389b29a9d97aa397addf6bf14a549723f5111832311f7e86f60c2c5a80af2530cdcb13f84966ea0af44b63eb537bcd3618323116cf1170b0a52a5062342f66e9fc95414dbcd7e44488c1c5ca0e16167ad48b889ec8e91648e4a78b053e3cc5f9729f20460aa44f9296789fb3d7e8b246fb2460fd94a8296c7de64f84aca48b4b59eb55182fe4a9d0fa9f0b94f8fb1f7254e9ec3f92967832903294dd7e23a891fcaba16bf4e87d0bd8ea253e8b23a889f6932862fd1612acf5a90f2fdf6a30f14f89286199cfc91a17375f84a64b0b87a6d6ed7)
(br 94
(br 107
(k 9 16 0xbf2dc9d17eab1825b848e1e67a6e3644448d36611fa5ba4d566316e3f4c116ab7949073f48fc44f3559dc226b78e8fe44489add7e1e71b678fb4445bc4c79c6e5e8b1235b9073f5562825a9ec44a1430c449da5f050855ac8e369f1fa798829e7478d87ed1e162fc859e61ce5e770bf858bf97a2c26e36475235b844c6d829f998b733c67a370548c22c935b9372f7d907156274ee51d2f459434ccd34fc2c5589d5f93626ecf4bd16f392c84a093e2de462de3a1e691a6cab52888a469b27dea20cbf2dc4eaac41a46559728da7c3cd23474e6528b71ed3a246c13cd522ae229b92824ac12de522dccf8da6c26e82ab0858da7cfa1566096f1d0a1aae4f1122223b415b94197c4c215114153e67c6c89a36f345925183050cf4d9722147b55c45f60f6236679196e0af1b79a6c91a7c1e688a6ceaab5acfc6795642d7e2fccf4d8f74f852afc5ca7cab09f5a8fe9b13e1a73d26c9f2fd5685888851564fc945593eb5838998bf33e5233cbf10a9f92c2c4f8fb4d8ab25e9b4585091a40a6c9f92819d2645994ab528ab4296b1d0f5459f65ac45fa10b48cfe37839a47250aefb67a6c1a71b998359371b92a7d8224c0733891d32afd1649aa48e88b23afb4a85f88937c76aa48e4a9d28299a4a2fc898da2234e161cc6b91a7c5cd0725efb8e839afe222fe1627e4611b9ea5ab513b2587a6d6f53)
(k 9 16 0x13f071294967e46c91cfe5e4945acc48d9827d87adc27f291473792b3c27cfb69894a6f250ff60bed9ea1083bfd2e3cc9f01e7372ba164a7da6d9e27c35a671313e298699fc9d28e4b0726643c99cfd2b27e99cdd079292f45a6c4bc9322d3a5188b43ca9a572f4dbed6eb916e7e93f79893c1c4fbf4988d627e0ab70ee47e7ef322a16e9d888a527483a6cab13f4dadc5ba7eaa2949b27c27e2a26c9faaadcd62ac85136f38f8873cc88a0e8d9ee7b509866613f333fcf30a193835a8dfe13aa11ae0f5323a8d854cc451a860e8f91b47c54c1de73f09dcdde64ee162ddfe28c731de5e20e9d0fe67a0ea120e6ba994c9f8ff4dc9b89b27d6f331524e9534fd46274ff4fc1cd62144dbcca32229188326de73f8f89b9ec3d93e3fcc67994707509864a0a393c6d2f23b2524e24e67a14a988897a2292c9ccf5191142c1452532a747f25e8933d6f310a97e8ff4dd4642c9bc8c8d937858a69fb632234991d749f93f8ec943f646859ee555ff335b9ac51d3725e88a4b275189bc7499c544452999bd5257ea85161474d8732a48b3dcf7112464593622c8555bf44d95226d3a25e4bcf729c8c4cdfe4cdee9398c939ef1345adc3f491cfe8e2469d938a3c9c48d3a15e432f5ba8df6bf))
(br 144
(k 9 16 0x55cdd82cf12524b074f84dbccfd1564d93f253ed9e0ff07d4fc165b3313683c9410aff3f4959dbed6eb913e12d2860e077a6bfe3e9f6183fe2a1fe4f9de0b3312f4da0f2507783b0c87a5e18cd37fbed6e2564fa0c3b93f1f0b79da3e10e8fa6c8ea4d52fb67ab47f9373fe3624ea17e905097a0f1913eb782a143cecf3b1fe304ad2ce3feaab7458aacbc82c1d3f2d20e12f1b41d0a7e84be0a8b5689f2aa82a2d82a114d4f9e71f998a3c2d2f266ff21628c9f7f9ac7994785cc479854bcd0b98cec938ff968a92167fa7e0ea114620c4fa8dfe2a5e71f928f33f428cb714725448a3262b74a93156cb44a93e24aff3b84f8eeff56c7c3584fc1e4a09d43aa48b569faa161851bfc519872f1192a55a7ea1c48dfa16545c8cc3276a397c9c7f8a3978ff1472f246954284753a4a98c7fa5ea39daddf6bf1e61e65b0f6a11054756e3cdfa85a3a163cc594cafd938b73042acbf4591b4fa147996e8f99413eb74ab4c4ed6f15999151562243fa556e5f85ba2d9e2dc5ba4c2dd16cf97c745b93f8d8b733c9397c15f64ec4d96f2f24e4b60e9f19e559522dcbf49d2f4582ae5a7320c9316ed34fc2c5b8de2dcab4596554bce4ad7)
(br 149
(k 9 14 0x8388f285febb03fbfd5ac30b90fead928bb2e4444fe2147f4dab5f64443d8d349ab56acf0cf5084ee4a8898c4450e51dfe737d8388fe8f2848f911938773fab586bf2663fcf348e4a445f61a52f47488b0d7e3ecb50f23fb0c3fcd622cb530d1f611fe3fc8f1a6cf5a867c748da1f117da144588b1fd86f35687d02ba147767a2c97a1eb515387bed36b70fb1a649a3c8893b9786b7fd841ddfe16a15e4b655051ef35b8f712e11d9fa3d2623a931022866e9b1e63ce6e919a68f928a3a6e9b20a46c8f8ea4df6ad678ff20a8abcc3fe221e69990711478f30f679c1d432516e928cf475133b899a1cb0adccf266ff8893326d428b16e23c3fe22b7318a3a1ce6fb021d5a22c871fd6e9d8886b508971fc71091a750ead8fb0d7ea920e69834d1e3b92741ab59e09334d1ead246b95b90723ca148c835f854d7f110b95b95f20e93d4d7f05125445055fbfe6611ebb2dc8391e67925127055bae47aa4a7f8f54964624d3382923415a61fca967ab4fa0d32e51e4dadc23d72cf16e304b724a82a3cd211e5ba76224cc9b50892c9c449434720a889ff3316e7ebdccf42afd1641c91a0ab720e4151e2228f67ae423c9dc74585030549887c14f7698830c3190ee20526a911e8db4d9ead5a88c90749511469fa1dd115bafc4156e445059388f879494460e0ee5098c9396e3fc15fe2751b0feff8fab5869f)
(k 9 18 0xfb4793e494495053bb059ea11fe47d3e21e7717c79c1c0c2f52187ad0ce627682d6c82c4c31a0a6b6991349889d05e68f5b88ecdc9ba6c91a3b1f0878f8ee24689c4489a4c48eca8ec7d1eb520a8891b24a8dc1526fb67ab46792641d5648c504d38880cb3d27af588ad52591a7c5ab3c4964622cb54963a24b411621239ea3ab54948645994d388aad1e0fb97a4c318e63ec8f49b3c7a91b458d313641c8e4a9f608874ed29136cf23a41aac24aab888ab8ea2c495562ae46fb129495ea1c49f2ae2267ad546474194958ea4c4948b2d63a7712a069a3c7f3d1dd6a2c3232c2d31a729126ab92c448788f6984452535ad646f55b94111b888b594bd411f238891f3b91f445362ddea34cab83c95e6d723a7e91f798899dc47bd48da0e79a851f2da4467aaa911a291113e3d8fe43a860a1ec479114a4f64308d1ee5227c7b889cdea619983591e691e6f5051c9e3a7987328c51c14f383a846794179c7c26e46445e648e3e4143dbce0e41c889ea8f1e6d71e621e471f419864a0ad1ee667523691a166b05bccece0f591a16b7358b720af74788dc45ae692263f511859dc899055064619e85a8cb99ee9bc8c8d8ab410cf93a47258e83dd3e8f1af1b1ee66a14588fc942864b0515624a73146aba08731dc67956f73dc45f6bf))))))))
(br 94
(br 92
(br 146
(br 130
(k 8 14 0x21e93d4d4119e8787b98f2b97d2c7b94e6b89b67d0c156853cca3938a731c42bdd3618e5fbcca3548d733da62cd2b1224eb5c4e88abf5bcfc4d86bbccb74889b27ca7448cb08b32adc329ed3a2fcb72ac4fd6ea721e54e5e34c3dafcab9fa6d0a24c24c7b4eadc6baac2348965a7c6798e26f3f5ba6c42d0a11b3f5ba9f164121e31d5229ccf35e8635e162fccf31c1466f4593b550ce458c72fd3a639392733cd76992f2344e9527b09b6785faa58e49cd36bbcc53a8e7e8312742c9b638a70a755a14859a6f35f837afc9f6584de7ea725e9b13f2b04f98c43a3897a2c9faa8289ac7b4bc97a7e7ebf5bccc5ac20ca32ccff0b0fed318e8e3fcb71669f958a313e37acc27cde5597e6334ea60f651aa47994659c9c799fed32ca1f4d7adade7f07)
(k 9 13 0x4ddfa5bafc29c9b5bc3c5bb4c11aa7428a725e46a6d6f2314e1167f29d7e31c6bbec6bb4c538d7a9c3d2610a3dd1aa7558bf28c1965a9192343cfacb4f8879f66989b969ed9e16467a7e3ee5e4fea64f994559a65f8d310242afe7f41051ebb0f948bf34c15ebb0f14e3586b6bc8e7e8d5bc442adae63846a9d9e26ca72ad7e1a6cf11a41d4243d5669b5c4194e1fcc72991669afcf60a73d9032b86b4fafd4635c1dc734dc3c87aac2ce1e67b4c1ae691846545877299362672735afd6f0b17e5985fa354e2fd562ccab698d321622d5210a5769afd4634c50b1c18d425486f6988d2d2a94184e9a45751afc83a46274a92357e5361e9f6588b24ca314e55616ab13e3b90210ca72ac5598ca342afc2ce162cc274d3691665fd56a6d30ee358b648cfe338910ee35a2c699fc67b08699dc6b166699fcb229d0a8d5bbfc5b84fb1c9bb3d425046ba4d5608d8388d7fadc0f7374db3da626c4fd366b06341a744ed474dd2f909375061a48c35a3f4d1522859e214d76523f419f9bc52e0e7ba5e34cfd9b92f48e7e1ed422248510b4e9a69fa0eaa20c20ea33fa09857ef3))
(br 125
(k 7 10 0x4b936538cefd08d4bd36b705fa8ccb286b7968a332c97a1eb70bf5b99715a6bfc28226d4390a163651d4119e4b4a377d0c90cbd6e16e77a24979fe4b5df61276a39414b52197afd970510f4bccf2a6b734e5a3f467d343fd4717f534bd6f2d4a835ccf9fcc42de5e5f8b77f8b726d9f2d8282dc7b5fd4c5bcae2b11)
(br 83
(k 8 14 0x3f42aa855fadc14d1a08346a15fa5bc8c2fccf91926838bf518bf3c45594d5f8b2913a0cf448e7f4d78a1499a1e558879de8578842d357f555b88fa7e5fc84469e246ccf4fc9fafeaa857e8a303fa36722fe52b77ac2c3beaa838f12fd4611a78a14558ea43cf116686aac8da66bf42d5455891a674d46c556eff10f5ba822356b3f62a23e650b74ed045ba3433cf6a17ac443fc6bb3cbf468932accf4d8bf858932da8d21e4e64e9f9ee222ac2a6ab989ee0e3fc42afd460338fe7b1cc2eaccde8914390a56778bf1bcab9f94755c5f9df554fe160df3f3be828502ce7e7f0a28b9c9391673f8885942a356f05)
(k 9 14 0xbf7e96f230f731cd73787bc8d3e09b9b9af1b67bcc32e5a7897eff0d77996e46c8dcb43cd1ba3a6ea1c850a33c46adc7f99e839cc140d650afc7b97e67942f5918cf2fc2fcf69596895cfc7f93e27d072d1fe67ce60b111de6b98e5f8bf5186388da5e93bc517551a62fd1685272f55b90f31c55b5cbf1de4bd7ea3093a1e8d88b89d1d3e3dc4fc9d2f43c4a61eef49b2c44a7223697afd0a4acb0d7cfa0b1a25df0f0b39fc6c4b5398695f4be7f1337ade0a25cd722695add1513f27dae49d2fb0835926b795c14978b732dee25ca1638856b8d71ac42a0d7e8b88855adcd718f2f47c48eaa8a9112de0a31c8292778adcd745a7c35cf747e1a0f589adc938a92dcf589b1e7e6f21a26f1b44d0d47e7ebf79d047a841b1cbf828789371594fc1cef82b1c7e8989760a2046f79a22bf3d87f8ff77a5cd707fa232d4b89d25c9b82b1c21a8b7f9e642cf34dafc6b8571fd7eab428bf24c918fa7aa7c6391f4b8d731cde3c53e26c7b27c4f9bd7ef306f7b86f6384d9bd7e2466f21a937784451727227073bd3f0565889d044b8ff55cb426cbf9190b3fda678829afcef4a54d21a2ae86ff1565fc465a950de4f89fc6d215f8bf7f84fc4c69b5cef03a90a6b45afe175517e3bcbf1adfe17e6b12e559a67d88c54778fe3bd073788922d7e27f072fd560ee850bf42a2c1ecba429bd3a3bc244ba9c9bd360bf35a2c2ea726f20e7d4fc156f33))))
(br 84
(br 101
(k 9 14 0x48d073dc7dbbc295250659190224e8352d853a4961a14a9d23ef79483bbec591be36bf17e8787da5cbf17e5ab1e5e18f1f18e7dcbd0f498f712953c3c459537ba3622c388ca7f12e8390d93a0d3abf6185a9f72f262869334bdf62cafc2cc3d6e46c9d1f47a83bc953a8d11648d0f7a88fafd0f23e87b4e4a6518e92a853f1106ba3e9f69895b0c20c7fb7c957e1a65ab5c69933257415fbde1a25c97ad4999255065e7bafd8ef32363f89f30d3a1f69d1f71b5b886a7c7f10d2191b4345b9869d2cafe4e23630d3a9f2364ea5c8d8fe4993ab721a27e3627cc34ea9e1e0bf459860de8b34d6f2908baa89c9bd86525394fc6c27ea651c4fd4eaa4cc88b0e929d8391b1163b8b795ca41bc99afd8649d4c49cfe4ae1e1fc8b2049d5fc35ee13e5b8b77d9862dc49d4e4a9d266919314e64f0d1233787b9bc7bc95262756e1dd8729778ef17ef32dc77a4c20c3d6a27d93a7c3dcfe107254e847285272f63c148797e699f6106bf0938ea7afb528a127abf29c9ebee2a4ec3f98e53c8c9583ba7ca737c3c5b94e63bee4a276a1d44aeca49585bcbdf641cf76192b4a54f490f741c77619074ad4f39129aeaa213e499075d9d8a8aba894ae861b4894ac69c1e7325828a31125ba2c3ecee9311649a9d6aff)
(br 95
(br 91
(k 8 14 0x112b529c4be929ebec29c88d064e3d50521aa72d67e2d65e44488c34d729a7e871889ae6624e9f8ff999ac92a5291a5e99a7ed70658893f4ce4b0dbb90c4fe362473d5053f1fe88cccd64fd3b4cc32a2c44a9c44ad61a555150d3ad8d648ca7250e6b5065888899a6998a66585a2dae4752f14669bfc2347b204ca46d333fd2f3dce3117dd843491a11646c6c28e3645cde3a04944ad44692545996522244bd125d05d4491b23628e6e6b43445beccb2513746e3a9791ba09c60a6f2aa4a5118287ea348ea5228e175523688c154e1fb1d4448da23057d90b3fd050e246dfb1d07b4491b295a9649b8aa86b8a89f82986665049107332a344e9fc899289f9026b2256af3)
(k 9 16 0x30cab48c459418dc2c439567b91621c8b8dc4446e0a4155610669c94a722c43ad61616a831428b7f888a1c831fe889117aa2d87070a59b91baa8a72aab51558d9a725858c754c55d1c810ba5398626c9f9bca531e4b55186174c3498291b292f723694b3c9b9274bd474dd0d458a529c8b28294ad67f0b7e8869867dc147b94e619f68d12529cb5638ab31e6221ca7116f724a7bb1df67111614e8d125839256394e9b22e7e2acc7b3a1a7d99455861c6d0d678d30ca97358535388b3fa86227b22a20a61446921cc815a94d22297a569bd24556369bcc5861ac4ba048a8ca7f0de4151561a26822041bd36891fe4a2447b93a7f16a378fe9b18e18f252d67e69837c9437d04c34ea0ce24dc4166e7b9053d555639373de1a31d0d37ccc9b86b5558e86ad4978a59ba56c320e0af3f9b89ba84505659bc35ee2e28963c94f6f31fe79a5e4dc30e6e7fcbc8fa5e4364f111fe9790d2ae4e43a8886a6ef3086bccd64dc5767c9494a1a46902b50578599ea73ee7e47cff4dc7f8ff20587070869d4812356a7dc442b86b46907256990712226e6b4695c3eca09d52277065164ea358651d477619f6970b251cd20b27b27e6f46a9e3646d3f4bc2ac8122267996c224b0533cdf270df371f69bbfc206168895754d555260a7fc1d16a3))
(k 9 14 0xf711f60a7c60bbc1564fc1e0a3bd6a7db1c415a6474c17db3c3bcff43883bfd2e4f81de22fb41c7da0e9727c8384e52982a1d820d3499dd46ef61907126f36392526c4e60a92b043ba1a24c499dd82fb67a847f92616b11414f62530f11113a7182c1c8dbf49b9fe948ffa88ff54e36a3252195f621691a227fc9443e22f5508a9cdc3fc6fa99df6b20e77d54958614488920ccb2982b058643c5093d5ac0c22d1b7d8891234dd16715abf432832c8d1a26f2508b929954222c21e464766f61091cdca681cf56a0fa378ca9b82a8c2248b3287f8cb25508890897fa843d8e6459960ac167839a249d08b24ccafb2364e9fe42d1124ca3878ff7d87f2229d3fe0a8d03be367fa8d1a1cd122252633cff45ad56ea7216838919f669a1e67a6c5a9f6c721eab8889f12627e4629e1e69c2c09199537255089b22c937db3d821132301963acf45becab0a7236893989bb3d16b5112d35b867c9437bd44f92e418a09bc9f4dc8c3793e27c434ef1f24b3fa0aac92925a092e1371d23486d04de22a7accc8ad049fc953ed3156505365252e5b8b74fad5e6d7)))
(br 68
(br 127
(k 8 13 0xbf0fb399053ed26a704fafc97968d38296ab316a3bd05539052d56620c6316ab35f8b3698bf1865aacc59a9ce30712d4b8a8a7c9ca92c38296a2d52512530d3ed35fbcc1f6bb13ec350827e0ac313e43d1a27c8723a22e0e6f509a7253ed6647477c944a64aa10b330cfe4a491ce5df0553b047d86b16a7308692f7daaaa4a153a1ad3e8b5f850d497da2c4e56a7da4c46d3950d6a73538d3414a721e5f9a72512fa4bed66b709d16e9f8290f2fc94a924a6862356b9cc154e2345f8cb5517e389dea50fe0ff2d77c54a187f25aefa483f8ce9f0e250d2b3fa9e7305619151671d4a4828d34a443c16b697ce56a4748aa5b430b78ecbc8da5a25aef2de3a4b5435862a21d472dc90cec5bcbe0b497d92f1061df2d4160f3b08731d074308d20e468789f69877a8446a0ea70a234cd29f82ce477ca64acb)
(br 121
(k 8 11 0x2dc4fd42cf10b3f66ec713e5b94112d939fa92a8497ad58ecb12e9b818737829fc618fd1034943682977b8975bacc829ea868a116e4fb4e921427f0f52e96e9f4591b31c50c0d0d37848d3e9723663a6ea11169f8a0c351b4fb4e6616f3f40c4d92e4583795d6626cb79fc6c5b88e9bd363f50b4bc341bd2ec75ab5c9b8b78389b2dc8d98e9fac863915414ba9f29427cd639ade6641d2f23b3726e7bd645b85bcfd034d89d4fccc2cd6e5093f40d3631c9d4fd04de14a8327e8183d8af498d8571ecb786a6c3191a8596e525417ea5d6a1ee9ba949ba349bc2c4fb4d86bf)
(br 130
(k 9 15 0x9f19ea70f6378d34fafc29cbf3d8de29c9b6793ed714e5f96635c294b53dafcb3978a78586bc6d3e1949d61c1c698fb67837bbc459f6cf12513350d4b43ca439ce5dec3508c30f741d869f1254b5394a586ef5990b46cfb6b8ef10b6b99e779cc27c9627cacb0cba27c77b0cde9d0ef91a1635d3e50c8dd6485ca59e4ac94bbd866553b047b8c3839073dcfe2c2a194395a92f72827db5e5e1ec8da4c46d2953b0e1e41c54e4f230fb5288da1d423ed3b2f14e5094a49d3ac35f8919fcb0a34d306f24d1a41cd74d8d769c6d3e0937bc752d4953913e27e4a21df60ff6b48ca561a749992f24e4a275872977b2c5f86f2735d5992f35cb32d459afd4a4bcb343d213bc97a1e4592f7b9832b11622cca3d4b342ce73f1df334d92b1273f22c878ef99a16735386b916a505345a9c338fb33d169b14e4da4c4bacc43d2342e7e9690b45982739b88d21e3ee5ecb09f379164bdf6bf143304e6a70de6086f3ee5eb307d99e9b29c9fa4b5e364ccfb039c95363fafc7db5c4b91646cde929f6b306f609163f899afc6f39a9e1a226d725eb33dc5f9ae32cd72fd2fa0a2c868d3658309ad0d5fccc899669997e46a9c4bd7e2fcd350d0d25eb37b886a864a67697da45fd66572514935d7e525de2cd332428da674997bed3ab7)
(k 9 13 0x3bc77afc294a75f9c41fdee544949252953b275f852a75decb14ec11361cd4e4f9252d426eb2fb0c74351baca9dfa27c46d0d929eaa111b7d942a7608a71f625d6b2f2356e2fc4dbec77ad426df6c117e29d1b17e4b94e29d27375a832a2cc70a724e6e14a49ad6931b7dbf45392e4957e1c4498e7375a88b43422d360ca9b3184d995271b136c77dade3a29c40d235388fa4681a9cd75abf45094ec10d30734dafe4a116d75a83d91639afc39916b553ade52cf1412d65e1deb534cb0aa686a6ebf9284ddeaa124b0f34d820bf9bc945f85fcfe6f1d0a7639ae31d0d5fd05fa4f52d4845a94761c74296a9afd025bc960e31c69a6ed718e599df2524646e1ea72362dcd71aecfa993f33d8e2dddeb51dec31666989729469a7dae29c97b5dfa0e69b29c6b9deb516677a5cd35bd0672166b534c9194abf15314b5530d7e69c1c5394229c8fb1cd71aecf5a8cf698a748ca5a82a55fbf4679ae2854ec113377a1e282b34b8b3698a720e506ea929074beaa8b5f887a9c8799ed720e9790334dfabf5aade530b))))
(br 148
(br 80
(k 9 14 0x2d441d8e2d52f6b8934fd4e21d7f0b107979de12351d0e6b29d7ec313f34d9e43d4e29d250d392a6dae49d0b34c859a74b16a9b5f8d73bc88a16bf7e8bf34c2d57f331365d9a61ac7f34d7f2529c4ad7e77b0e0e1fcef42c77b0c2fe16fd3486bc94c320aa70d3928bf34d6a42d4e49cd33bd8707186184a72d4c35fbf4b27b1fe25f05216f51075d9a7257789fc9cd34947abbd9e29a7ea228b1fe67867a38339b66e2ad0b3fe0f2510b34d9eb55f8ef17f1120e5fc2c8586f839de5fbfc4464e4fc8b858bf77b3d4e0ff3ba06a722222c77858a9c1c4a9eb4d445256991f4bc5ad1dfabf10e47d373b8fd4957e286950ff9cc1525839397abbd86a305f9ed2f5a88fc8d0f20e7ba3e87b4e4a41c939ee839fc4ad270f1ae63a0e31e572f03fcbd3621e4ebf0929c83edd539999232744393349bde4aef8294b4148f9fa9721ea7082c464e10eb5295fabf20e21d7eef61895a87055acb511653b0c699df257fb2c6785dbbcd79981fcff9592f3fd66f7091a6d07379072cd0e8586f7fbbc8392f27ea99df2310e49c2d36d71de2467792536cf9281be0e3bbbc3ba56cf61821cff250ee1dec34390f33cef3da5442d07438de10354d2b28eef61a1cca3910b33c8b528ef20f0b929073fc83c9d0b1074392b41d06ef829a54ec1)
(k 9 16 0x1de9b16a83854e16b530d46133a69ad6ebf0c34e8c35183e8b28fa5d6acb0ef2fcb7a08bf3fd6a32d86b30f15d96e518a3618f7222c70b5243059785da623ead67eb733c67899a349720a869bc4688d4ce0a7d5bbbd3619eb514a495562ac878de9b216679656a7b27e34cb54a8ab0cf37c1487ad536b76b87b9aeb50d32ae4a2170f3dc3092eff5aa147fa8c4b9568291643c7fa1eab0612cb4e4ab759861aac69a16b50c32cc449287b1371b2556a8514a134955587b30ca9a7f0b12ecf5abf4458ff42c4de167f9ac234ce9bb3e4a2227ea4a6b1de699fa34cef96a5586a304596b0d35c45acc408f6222b53aa6c9a494b54a8612d4b2b75f8294b2bf05fa1e8d929864bcc310f5b9f56b110a5618bf43c46b4e4a5abfd96910d37799e11a4b9114dad5ae504c35988388d5190a6510f3c505839270cb0b3bd467e9a482a227e8f1414b50efaa96a4fe0a8d519654e035d1a9b37c14ff10354dae63ad47b878a0a9d77b0c3fde21656a1948287f7f9651aa765ac434d465b841da6a361882adc69b3d361f4829a6f71464d9fe61bbd963fc1ff0f468ef2dc9182c943dd568292ac359826d1b0f12ad30a50ca9b92c15ae042d9486a9483a8725554caab165295553285b4abc4429073fc3f9172719f0b0c335d3aef34c154ec1))
(br 52
(br 172
(k 8 12 0xf135c7792560a8446cfd618b77d91b2864abf1467e91b49542284f160a9c6b8a1928bf285f63f4a11e2c153c7446d0759996077b0e0eb326e34c3599e718d92530e0ebf48853b3c92afc92bbc998ef9294349c92bbd870712b7b8bf1872b87a0e30c9591b83a7cbf939251ef3977b2d4226e7db3c61a4aef1de3bc61c1d3ecb12577893b0d3eb31254fb5c67a7e43d073f830d429d2ac4287f92855c1e4265939dea760c144b89f6995613ed30654fbc5961fc92add411073f86f93c145bbc566116c733c6b9ea196c735e6631d0735d1643467cde4a7f1ee6798e46d376bc9c27dae67b4d4230c92a0a4956e69840e4b417ea449292569a857ef3)
(k 9 16 0x29c2fd8653a8c508ef53b04b70a1538a7285f71d055bed7e12efb5994e08da5c777dacc32942a70d33be36bf5184b57ec30c31c54278a9e0e23a15df6b306b43516123a6a45f6bf29d6e1f66997f551a6653c429d4a8aa859610ab30aaaae3aa714e52a8582ff11b4f92e5581f53ef1658812dcff25a2de82ab1fe5056ef159895282282fd61a457e0bfa38bf9184fb4e9b33504638d37f99e204ff434fd5fb0d42f30d72fde64bd960f7599aef314f0713a6b9ee4adfecb1663dd96678ab6b8879fecb41d4e71a185392d61c1c95a4627666cb778bf35c6bbcd070a327d62cb69c141eac3495426b850c6cc71eaf153867907638a314660b0ddea11ea458b7142ef92986b3142304fa1fccf45b5c8396b41ca3328ab10a52bc5821fa7721f3d13f9b8c146e8e3c51b91bd452c1d42a7858cf32cb326e8db5c558d733d432518e65966c319e659664ddae32c9bb5e6632cb361d342dd663d4b16b92b35c44deac750d05e628c928a361a842caf33058634c5193734e0ea192acc1429f618a143c4f87f50b4e4acb0fa3298210683c954228ccb3069aa77f81fd2779b1c7898ecf0ff33d4610796a8c789fe3fd2335976c161bbc27e4a2ad163e87f33cc141d42d71fe1dea31aef3a0879b5cef0519e67f3bbfc42c7fbbe8e27c6f1fe7fa9c1e4a1fef30fec161acc3fcef5188d4f94a3bc9f5889f31cef1277b98e7f9df2b13330e4e30ddf0750b2c389961954651cff8387b18e67256839fecb27e679de839fea350865294599463990733cef41916a160a9e0b39))
(br 156
(br 44
(k 9 15 0xa13c46b89b77c8d590d769c443bd36284246ef4dac4609629f65c147f859bfd1a13ef342c14d66ff698b335d5642c658ab59bfd8223633e6e63bcc63c2c1fd3734e0eff50850bceb22dcc733c5bbbc3f87f29acc5593e3ccb74da0ed7196598b733ca994a6f4db0435cef5d88da6d9e1def52a69b0ff778ffa9c1cfe2ec42d8e7f9fccf29a860b2518e31e161de6badc5b98ef319625d66ff5d99e166ff1533bdae59c2d0210b3bdfebb0ef51b3d4235c13747137236bbcc65bfd6235c32d8e678cf1a64dac5aef3ac8b731c9f16eef13ed71666b8d712e6bacd021ec85a0542bb081519aecf1076b8a326d96b182ad4518c718ebb1e263b3c0cf6334d463fc7fb3c7faed82ef508fd1fe7bbcc559e20fe9182b056620a870789fd221fd829f25d96c30a31de9f94b0785841d1a61a8c46b2dfe1fd2b0fea3067558ff3fc1e0a2951513f8d98f2324e4689f1ecff05888fd42c65bfc46c443e87fb2dee41ca39f89b0a39fa568d8dc15622163fd1148ed2aaaac7f887cf50785a841df4d859fef10835089f20cab42c1582a7)
(k 9 14 0x2ec6b51ad4c31ea3ea6c4bcfa3bcff51936cb0f33fd6a61acc2dd6a3dc43cfab7222c733c1e27d16eb58585b9f50d82bbd3633c6f10522282b4cfa9f0de4a8f32ecfaab10b4d8f34f97646c9f67ad5ae2225191b3c4d34f9f4c31e631cf34dad59627cb71eaab1564f96f0516f0b12e78956f320e2acd38583faade62ac83b4dff250d721a8da0e9f8882bb5cef2a707858d727de624c839e73f12f1b34dfeb51fac359a445a841e0aef518659af051aeb54d96621aff42c5555633cff2acd75a9c54eb119e3dd0d46d4e16a53d4c4f99e53c6dae49533166698a75598f1124a1ed6a53c2c5994eff0d653976c3838c730c31e46a71ae24cc34bd8e9f9a70b7e8ff1e2cf2823fccf3790b17667cbd6a41c859dd86ef0c37f883cfc4ac6e16a7518539ae63ad4838a99fdee46dae0ff276392748c91a6c63cac999870777c144687f34d3e21d6a6187f53bfd964ac5064ab30c37b9fe9719630dee3c4ff83a7c4bd262833f3f8839fd96c727e63b3c2cc498ff3f9b8cf8d83b9ea9363b5de6a1))
(k 9 14 0x12d1aeab13ed32b2bf17ef10bf3d94d4f8952951537a843cc852dd7eff0a55f9a652c1ed7f2350c446396e7794203f8d3489ee224296e615f85f93e4465e48ddea118e7793eb165c148387f10eff659fa21c9f0f7868fd8d9ee223fc246871eca550c45821077fd54a13c50558a9c2c5465b91b2dc5fbf63a20426cd342c6c4f8d355c1c3e9023db2c2fd02b78291d27c6596627ad74d8699fa6b236cf5fd6433d0617e6bd64f6a10d733c9fafcf62fe3a8119635d36b179ad429c9b6096e29c5abf4b70a54db063a32c1ecb75f99f1b17e6596e2de372f828588bf97a8ca68b348adc508b0a1d6221cb712751afe5ecb21a1de3ac17f9234752f1ee58c542fe5e26d630519e1fb2f438d717ef733cf6a188bec2cd2e4e8cb12ea75881fde62d4f17eacc82869c160e798d3888b53c5fabf16acb4885392a653c5824ad071fe8e81ed7f1588c9c4760e97982ef20e609e61ee22d317e31c818e8bf88bf542c3)))))))
(br 130
(br 119
(br 91
(br 101
(k 8 12 0x5aa4c2e65a92d0c968fb90a328392d2d61f3b030e9289126a98e8c358e3230c4b91e37d8d438a8458934ebee432f02956a63a19414944786758952b5499872b276a1a721eaa6a932d2868a8a99cdbcd6136b511254c944ebee8f2315a4e856c8cf252459205293c44f8ee408652c9f69d4487946495a335f09f3c88b25279276d22329d46c8c63bed621f691a1a9d11948d162ca3486d04276432f043458f21653a9f10d3c93a1233c96c6b1bd16b15c8aac8cafbdc434b923c723dc2ea76525908f1ccf22e5574590d7b9bc94a1a4e84347ac4479261e49d4bb1d5333)
(k 9 15 0xb327c59488b326cad40ce4608b32669b48ca4479664f8b18fb9998c58d5799c2ca6a93234d90d2055a7924618a81a09f6081a6a5e9b99ae486a724de428790f31845afcfb9990f4cce620e62a4451a0450d332b6a1b0d2230d8329052b14ada1886a6e66619e4a194661a668901be870da082ea74ad21a9b99ae65a1639b890bee5ea30ca43ca2c74f212240c756a14f0f37d0c2265e4fa1a3ee333315227290cad332672f4892b4cd374bd12c3a49dc8683ed36c19c9339484ddaf5d1fe94c84a1a670d44886d04fb13627497a6cea4692f2b503335c8a72328b0d7330c113a52a257e2050d5683d9629d25d7263081568c153899a74a75c9cc43d1d4668227489929f64650753ace7643c2fcb986ccc4752943d2b5388ea4b0d1728156919217712050d999cc275e2a3ab92323a4ccf6a0a529114e7d96a27c632cc4be667da74ba2d46f267071f648cfb99cbd4a890569866611ead5a8f77da0456a324cccf3ee46266ad31946276a73ed66b1a4a149d814f2b3ed0fa4ac4f23152d4551927e7da67215c87fa9c99ae4ad54857e33633ec90a333b1199bc2c4ed4e5a9870f1413e94e5a8c7276b1629f62c4c761cac17246d8d2eab9197bcce722771920427f3b10b4dd5e1a10baba6d027924214e1a2d5028918ea99284b9872b16a9b232589123ed724e4892e50254a344891230d33588c390933495022cd532997a4c2ce7ea48afa4cc3187219581bd12608897892b4e98ec30b3a3c960e273251254093954a7f29858a72d4c31125ccb450d872126e225e3258792d25aa688b23c44bc445ae6735d1124a552c3112409524a48978c9646f5))
(br 97
(br 101
(k 8 14 0x256999dc2723f8b199d9e468714a52c595082ca3d622944f9454e4b2a121a50d5b7faa47f91eb145889968b114a590f1ac9b427c777faa4f214a8f246f107f14a8f38886c8d0e65033a246b4f91e1e48d3fbfd824ac2ca24449529f21c224a92e95d7f9fc50ac256854a2c891fd7e99843ac50745035a3c87ad8165125d3fca93f88714a9f99d2d3b2703fd1643afd39ada5e21e562c44eafc6f99c1c2a4a5398a1126a98687f21ca524d3af7)
(k 9 16 0x44cb444bd4978893d4d2107578ca842a526127459a6a93b832a52a97a87a8a4a44893bcbd7e12769ce5435384dec6969a5192ae3fd1911947d8d2d9b88b4b64f3915b58e6e24365938a9526af2f50a8c519665254a06fa187199a9cee14e892c492a52a97a8a2c65491492e8a9524e248519a695f58c54d5e72266464bb552334d23254d14538419766749b59bc399e29b91e5152b4cc59cdcba1ec8f0e62ede24e92b49ca747974b222a93a728f639294847bcdc29cf7a9ab7274ccdf5910622cf629a38d251ea52aa46471a2919a684b4d34d1c490a5a10771486665da48b111e518ce6b106bb29e72ff50c1c4866e998a520eff959219780eeff48cc7a49a47910d5254a8996890a2423d135909f1b4a93c9490da892c51f237a9414e54910e9d272f7043672a4a1c83a664e64e9bd64ba27ca4a9a8723e465290c3b8894f88693b6b48d0e067318ef492730d14a349b51f4b10e47ac40ce694191621a919a51e2932f2745265f2343b1d424bd4d4e4a4a7208f9cc9d371f647cbd1361121a4a72b149ab4868ff5985495a7312344bc42cca790a3237a469d0de0daa791a3dea224aba0c1ec839ca9c418c64a4da8f24291a1c4e519439274cd37ac84393e5391f3914f4d9194a432467f89cc8c41e72ff349590e678a1a7fce47f94d9bc64ba529648790f4aeae23e4e4644cd378ca423c64f592e854a1c33a7c8f1eaa79186714677272a77f88ca7c41a9c8f52d2c94894c34ee4bc94d0c46865434bb3921f57449231e30f4ddea4bd2715741cdc26f5dabcce3255490d0c3fc65548a790d14328ff194d650d4f39839bd42c1))
(k 9 15 0x3ed255fa8c2ccbf44850c863222ca7a4ab4429420d2524f7336392529c8513331906a15d9494ecb525b2559c1c359f627e660e73b538509fc50a7c9da9d76c1044ab493acd162876928f211132d9286731c8c8438cf6144953277d8166d289126a95ab2c485fe918ff8c88cbfd423fd0b498a4a847d2d4fb2cc7db5e5e4bc40c9cbb1422ce5ec734c97a4e4bd8e69a2c699391fe91d24f563ccca729a3fc7f9a73b1ee69a4e72fb568a71763ed660cb0d1668f3fd4f3b14ef560845c2cff2ecd3037b1e1623d3e0b3a4a1459a85fea718e69ad60e1a72748c51e5610ed393bfc24e4e95a5e49d2b7f90f3792f4ac24cd39da8e34dff2745d0448cf74788b638f731d2624d231a691a2d0e126919e44e64ed30aac8e4e83a2d3e31c8e9498cbdc10d3f0737ccc639fe19c97bdc9792b9cb1d262248aa47492473912f63c650eb5147498937f96147849cfe937b851e4e936b98e48d272432f12739121a48a39c994ad11e293217fa247b93a56dfe63c650efb65ac41f641a857615350c64895a812e7e93548b11ea232a158a9c28552a4891a2450c6440bd672b50bf4891224ebb232b510d3c51636902bf5084fd7e62a855325518794fcd350ca2a3a2065a20493a7d0b9c8a49d49322a8197ad4107430c64192739509214348196bec8c8c53ecd246434ce5420d26d27e96c348144843a8c26e7e9354c955a4ac7a86f5090669a872726f0b10e27cb1172a133c8c50c34a4685a8c42de286a0d424ac9cc8deaa710a0f6ff508a310aa711e4e61aad2a49186d5190d41a84d20de919e218c37a8dfea146886d5d2d52c943190623ca128e91a6ca596bed82cf)))
(br 99
(br 84
(k 8 12 0x2ac569e6cf166b725e5395ac30c529d2567847cac3ba262d656c524a5aacde62cd6e930ff618fb256539374ae4a93478813ec43b0d5a0ff3ba0e10b439757eab08323e568397e9f0bac379a84a985a8c523c7137c1d621029f162b514d4fc95e60e3072b586186b35bbd4256832dd5a21aa51423dc9db3aad7e1062ae66bf16e67cac5b95654d3f07928b319eb919ea106b5b99ead5a84b9267b2468f07149a26cf538678a72cc837f8ad2ce5f2b0a9a9d2e4bd0707619234aca3a462de66f705fd26661867b2de56ff1562468f67cfdf7110819284e9072fea2611ea839be661ee839bc4793f2511eb506f2d526ff5282d46f97a3c7f96a3fc38cbcde930fa1e54e9f588919237d9fc378fa9f059a675f48e4e246b54cd2b97a3c9296a93282156668393397a5d6ecb)
(br 92
(k 8 15 0xf541cd732c9f83591f2b35e82551ea35d270b20e29e221e72b41cf520e9594f1147831c6d0715557516f34288f0fe9314145a7d960b69f1967d98d5a24d114bc50a224cd97232ae8894165bfe3229cf308537c1c53ab6162468f126f306f4592f3fd26cb62ac479862bce6e3ccad11e8c88f62cac3151e4b9191e6c54993f135a8418316568147a844647f41a7c42d0a40a6e4a0f649c944dd1926cc549c6c16b41c4e4f11539117db3c4890a15a7521516111afa047fa5e4fc94afccc999668988524a40a4e6e26e473f2369b89cd7e561fe9f93f734dd23928afcac7726ccb99c34f213e59a4c40a66cb0fa1ac869e56231495a269bd74479973340a2d2e16683cb489966f513ecb3787b2c47f8cfa3c443fd3a4bb2df6b7)
(br 88
(k 9 15 0x214d729cf510b0714f112227aa5a3ee7ead0b22b502cb14e6591112653b2dea4fe0f290e2236ae9f6d729cca57d533cc30d662bf11539c656038d4e22a726623d86a18387d9876555c8d8a79fc4451df661cb55a1f67f13e49c6c538ff958ff869e4388509b495a0e7d2b4fe8b65ce43d5662cc5ab5de61eaa71539ca860e22d072cca756c2c5243591e8b11ec33ecf2071619477da5c839ea6f1867d926888ad30c95bee92795989f2744788f27cb3394a49983ed1b4cd2bafce61a44d1b2d5333ee927965adc7a889a56f32b5079699641c23e56b516e4ade68399761948cf09723e567a87d2d526b712b4592b3d56af31234adfe1bc8b126b597b2c4bd1653ab6920f28f11e69045cade61e68b23e0e3ed5aa10fe5b91b2bf2b47a4c284933f92b478b597b2e72c507fa163630c2168aff838852b46b96e4ce0f7116f5dab8c324c6b8933fd4e59a14979864ce4629dfead166b71374bd862a697a866707a4849c6c59addea27f4d1f61ff530e2a6a8b3f539b49988f6194210aa12468f5396629dae4cdf7490ff1ec32a3d4e4fcff59816a8f29e473f6bd76222468f050d7d1683a7c2bb27a283cc9c2ccc53ccae822cc9354c7dc8e72ff0de06faac8437d266611f53087508e3495acbd9719)
(k 9 15 0x65adcab17e9f1664958a34a944fab46b9661dcf341d8a32c65a4a32cf545a0465c342dc5ba7e2691d255a7917e1118cafc38acc3ecb38cab45255ac51ae5997e2fc5fd252562bcd4a2fcad0fe85a5223719a4a1435de6931478d9e654e0e2fe4ef51fe3ec9b35c3ed332ca32bf3d90714f2714e5f9ff19348a727e35e8e9b4fc4556222a70838c8815a94e7dab59e10738c44525fe0ee7f7991147acc52949466220fe47c343fd072cc8f8cd24d2ad618932ab132665a9f66188f3ec3bc34f28c83dccc5d99eb50eec3a4ab41ccf39b9f6283137a89b49b14859f6618ff2233f5583ed0286a927721a933cacd6e9115a858cb1aeb52b64e0ad32e7327196c50bb978fb10e45b2cc632e464948b2eca75986d48527190c583996216615f92f24e9f17f0b9290b5abcd4a49c9f0ff4e90b4654f1b113999197d8349fefb9c84f9ff3917e4f9ff1992862bfc9f8dab4999254ce160429bd7e3f93f330ba1fc733490aa7a9c1c3c9414ccd220e576267f938b341c9f0619ba8ebf4fe1644d0720f3f3fc3f86943afd8af35592f46c44c2065ec512652c656a0d2c51271953a3c18b2b5abcc25e814189190719929191a5f6ad67814f39839c495a0e8f13e6788f2eccf9cab483c2c979fe4cc7fa0e97c844be5659a0f495685395a52cdd0747c6586a1))))
(br 134
(br 91
(br 59
(k 8 13 0x2731317f0b25689b3c5be3630de644cf3ab87f1e75767cdc1a65663acf08b2d6e6d78d8a4c7479d062625acf85cfc859865bc2a2a94a6771d30d1e1bc2cd299dc7453c2e7e30c599ae6f0b335e1629e76d34f89294e27d5513e4ed5e66b9196aba22a9216a38acc967634ca34ceae895fc9c95890cee921734130d8a55d2b287271165a94f3f8e8a4aaf374acbbbecb7aaebf99bfc95a8644d4e57494d25595a8b5286a74f83795b5b4ac8d9e31334c928ad8da5696d0e830f)
(k 9 15 0x9b0fb9ccac959f6ad2fc2c59e569ae5fa2c3c9ae5fa7c408fb488b127cf2b312e4ad360fb4dac5662169b15f4d95ab145899a2d3eb90fb5697e0c695bed72224b106b7dbfc7f844d259ea71fe2b49baf858a3ca79d89b4ceaeb909d44844c751e42d9ed70d73050b449575cafd161e48912b49cf248d1334d12a7112bf125918a748e7e29cbf2264ed74f8f1079224b9a0d7c4e56278a3a43cec224de4594e7dd25668512b5a8b52255a44d2b5c9256b8afce42c672214b15ccadf60b579ab419656a7548d71ae53b3c4cd2b53bfd16224a92264dae457c87d5e56a713f8992593b5d3e17254aac87a8e12d4ae728dd0495b0ebe972564793e3ec9bc95fe29d25879e5669316629cd727e2729fcadfeb33c8d72fcf6618b32fc8da4e91b5d3e21429d3e599e5820b634c5b2c8594fa9c9f93ed72523ecf2b3588959f4a38ff9989326ebefb2be5f92b7f83aafcf6102971e47f96d628b12b1274fe56b1afacc16e4e569364ad2e1d4815fa7d72032ac54e49d672b0b6328eaad0ca4089f3aafd531124e053ab53f273c88b1f65993e3fd173924e9596645ca47da5629cfb59847c9cff459414cd3e795889b25c4991e4bacc11e7bac6be5f9417fa2c3c85fc9cff458ad3ea7d7227c7b9237fa1e1d4814fab44fabe7b939515fe4e61f2b0fe22cea3cc6f40afd52cb))
(br 103
(k 9 14 0xf322630e36ad1625693646da62e45f8d35689b5cc940c71b93a1669ad422e4e2e427e46c14d8b12e49fab4c18592b69a9eae85256224b906f34aa66e06962aa4478f642ae67e2a49f83b9167b9bae63613eb92a5e644cf327e3166f1ba4829d52629362a47756cdc928ad3156a30456982d353caeae930c31aeb544851a2cd75884fa248508b62a95822d4fb08961a7c30cd342d1277569394dc26d0325069a5c409169b8da14c113642cee4fab5732d0a4a04c327e26d52fb1864adf7395686914e4d8eeb94a44de522fd2b53d5c85a56539867dce5821722c66e9b1732b26e51afc899495f9594e656b5049b051210b42cdd7e24e56a70ac9de6e56656c312d5268e0ee9b15ac52a66e4b422cf7390c649cadeefb8d9230ca5ccdc588855ccac5697e4a53995ad422ca99bb0de63dd371ee7f062a2e6ea19a4ac97e4d8acd0d0b3bae41829b16595b167f290a9aee7f55c5665773a1847ab52b29e4e2b49b2a72b6283bcde173926e2b4a39f90b9483693e85ce50227e9bd4495ce4d2a992a849caa29492d9f829e7e2b49b29e8f398d826e5ab127c5f9ae27cb153cfe4625c08b4dae65b471063ecbf5489f69858a6c57d425faa4d343860a6c34aa42e4d258b4d4f3f9589724a61ab4d70a9568b92bf392a656a71295088b27d7254afe4f11)
(k 9 15 0x1665fd4465aa465b4c5c96ad70bf4fd5f4d86954895afda6f7152348773d9598585aacc47b2c27cc25464a5aafdee10b314d2bf2d5ae089518fb5689f14e692a6223dc6927de6b30f33058a494c10b31154afc4e4459254fb064e6292b27c95a4e7bafd52cb7fa94598ad0a6c11ec2ce228f3ce7e2cd3e1a71b1a72523660a6c5aa4a27d4ead878fb29c1a64e4441166f50cd2c115262bcceeb31399398a699253ecd334972ad7f87911e8893e69a164da4424da662ae5ae13f79a84c11e626d27889825924e0779bbcc93c96161e692a84c1629a40c6a9a151b4464e29cf324f2585ae43de921a5821332ea85e6274690f72ea864a3dd2788aa57eab11b32cde5a895acc4993ecb538d325615b371e72ba0814e7727445f63044fe571153acc9593e4a52325262cac3ecd39cc9d0e2b43c9532b53b2dfe26c539f6d309f8d8a746e224ac95a2de6b3087256f3479291172718a4e5532b7f88b37b2dee1bc65ad48889dc9cd39cbec444fe3788953acc236a7449114da7daeb1054b2d11a2856a84892a45086954c94314a93bbce6e1fc998c195a9c1532b88a5c2b479accfe1dd8a2b4c10eef354cdc495395085696739968a72cca1ca44ad4e5faa6221433917ea965c9dfe23c2a52b50a9cbf1264dd275689ba4d82b30c12a53e4b83fa7c95aa54ecb878044952777fcdd66f314e2848959b044587f9fd662865266eff3b93ead1334451b5683bcdde6bf13a588bf508379fc9709d22e66bf54b2deec3)))
(br 89
(br 164
(k 9 16 0xff2d421c659bc3b92f43bec3fa3262a9dfea50b5879ee7f90f8882d68e53c3c53b5ca3bdca39ee53bfe363dca0bfde627c6991d07f509a4e2a783aac4ad1932ca3257117f911236659bc2243f98aad464534391b1bd2eff21e0f28727e3621ecb37b5c8da223cd1b44516f7a091b222f719624e363d6230f13e2227110ad355c1c4ac8528e362848583837cec3ccad964652b88bfd4e46c43cbc88a3634d1929d96ff7dac4488592a4897f84452e2dbfd620f29f0f2451a6892a48d8b69b86316e1e3fd1b69ac489a5e8a897c6497c4c7fc467e3fc54912bf8da2c8d91b978792c4a925a8d88dacb755a65e89879be8203894c5f558752d8ba1dd113c8b2911a6282a537a2437aa40f73fe568da1ecb0b629a4d113c8f1698429eb0f10b0737ac54e2569bbfc628cb4e9621969719d127b8ff51c245027f93a7f3dcb32f7dadc8d91b4447f07f24d3a56c938dade5e29c7991132d4e2227f2fc975bcac3f8f34b844afc975bcbc9095a24d6f377f85392e5f93f5f1e7370936596e2c4a17f89312e7dadc5b93eff44cbdee3151126e46d2f7bab450c8dd7d4e225eecb0b19582d8f2b11ea6fa1ade1e2dc4fa569b9ac879375f93e25d2f5bbdc1bd6e0de3bcdd2b38a9e0ec3)
(br 144
(k 8 13 0x57cd71378d90b5bafc4dde625d623c4b14756eff0a92257e234bf1526f7f8930d2bf1261fcd2ff558ff12741dfe6f4f8b90a92e68ef528e97b2c164932fc5b48832cb28d5cb14165724493ef15bc9411a87236ab2728d9964bac5fe0fe8e9633b4dc499628ebfc3f87f659272f5bbec8399627d0b46d0f41c8da0e6092b2a73951d3b65bfd62062cedfec10b22e9eb075589bbfd0f1573f10b2c58a8ecec4688d548f13fd62cb21e4f91b58bd56ea71e61e2afb2cbf9384992b7a837ac49d65ade5e25c3993aa74bc52a7c2246b50afe0e14a49ab43d54ec112e2754ecb2569b8f5a1ade1e252b70d64f92e53a852d12b4bc3051a2e8d327a28a72dd279cb2dfec3)
(br 149
(k 9 15 0x1392e4509023c8a0a4a50bdd72b511e4f97e152bf27d6a143194e45a865a7d4e7d9644388745843a256a4e5f68105988996a97fa941fc792a5fe1268f32cf37b879bdc24d2e444cb3c44bd750eff4592f11b4450eff7d888a3c47a4c8c9a69f13b6093950447d7622514369523cd055d65bfd4eb10cb5c87f4a519232b112e46a244bae6ba34c225e697408d332c5b3cd521feb908f3c927448ff23d72810b60aa2dbfc3fd7de6a90d39f9115f91927f111271d7fd751612946d743151ac108d2ca242293e6987f2ba2cb151ab9087ca5229c97e1fc1fc939b89b24e1e533ca046989d1ac7f4685b2fde6a9928b12be87a22b913e2c5969d96458aa41e57227e9cc449ccecb213a912249d95f43e22b9ae82dbfd0f2735f54a345754132cf5af90f9db4d4e0931fe735f1eebf4bc4ecb6444fe23b450918c9723cd355f49bfdf6b709d4f91e97937223275f8a78385bbd5110892a52e5bb2c7a9424a596a70f223cb7ae865bc44fa3cda54a4e1e25aaed0c8cd34948db41112306528cd14a992d11a3ec44cbae888d0c65a232736ce425c60a9d420ee3f8e6a765831d045392f3988aa5fec3)
(k 9 14 0x81237113fc6f102889ff251fe489023fcf249d1120f255cad435cbf4885faa46b93e5fa464a1f653a4494a32a108f7d96a4454e4ed1220ea7509642228f948b53ed259ca04479258385988aa5fea5119438f37b84f8de9b9112231943bfc479e6f7236889110ce8179b5e822228ca1c88bddf63fc7f88f499eac1119509ea49c6c4ec45379ff0712634d3e41d197fc454eb115b7fa363fd823fcd7798ff56853b0453c6d070ff929e62a32583bdc7f8bf79a0ea950853b0423dff251af1b07f928a11a44c519b5a4a5953c1e76272ad1fec11ae7b9fef314792c1e5a2fc2fc9f23cf393bdc3ea4a2c5e6d70699fe4b0704693e58d6d1e23dee2b41656319438495e6690fe8d1725aa7cee83bfc94a3241c4f88d27cb17fc64da13e469dc234b17fc6498a4b072ca9e22ab1114b62624e368c88cbfcd31bd622fe1624e3a2e4589125c8b9699192e5575d26e559a6812a444888a44790ceb9228892b45ca14f54450215693445528b2b61125cc4e5a224b97a9be8211249a34445223c888a746b0f2935c914428d37a8d32362259222498f79c846c46523dd122ad07315728108d839078888d7a8f349aa64a0eeb90ee79224a9059559fe6b8a983cec57e3283c44489621bc8d5c91220e6f54bd54eb7))))
(br 84
(br 149
(k 9 13 0xa71825691e9f05abfd1e3fc7ba3c43d2648c62a4dfea7588a71e652c1c3e91653bfd3ecb2667b96a444cb49465ad488bed4abf0444933c8c194a9e1e22265a957e2b49317e0d2ad1ecc153c445f8f3444934b87b3054ea112724d3e1dc473f8afca43d8e67953b2dfec31e629cc3568fb3fc3de47250ff929f63ed36ad1239289b7d8459a54ec10bf92bcc25dfec350852d72629a72514e628a73ed1e0c534a9c46c94fb5cb045398652c40a6c8f928a5a7f657dab43164a252a4a3d6af3498a70c123d4e29d8651df71b1e62b5262fca5a9d86ff0ee4b94d27c6953ae622cf0cf1ad7251ccf186459ad7e0d6d330d4e23c79ab47f9a679afc34d1a3fd62a72d856ad4a730ca4bec99911699861ff1123a46987295388d5c964619a65c97ef33b87127243e9a889943591eb911ead49879ad4c3083a364ab9162a77a85396a8f25e8794325e8f8d85a98c730fec37f8a524a5d1ee57d4e3fa3652590fe23e4e7b8f71fdfef307fa2ce21ccff53839a9c8b27c7f3e8b547ac596b7)
(k 9 14 0x92cdd9e9b0ad6196e0936095b3712650cbd9efb0ff61860cdc56a37496792924cf55ba9c6182754e6f14eff508c31a65c94eb77ac1c559e6266b71275b9bcf32365356e30de656d24ee20e798ff51e4a20e7f60aac3064629d4679b3c48c9295aff34b0d421336084ed1e4aab14e92adc9788da9e6ec37aafc5289761a4e14ec38789f04eafc9f52853c6cdec3838fb22c97a4ec31276189dc9d4728f0792a7ca77f84f97e9d34c2fc9f99c1c29e364e9a70f13a948394a4b222c45a24de1bcfb58cbc9d93948c5fa472f1a73bb39497dbfd6ecb11e4f9075386b1ef23444929253ba943dc62c1cde23cfb8891b4947dc44f33b862c6c1ef23479472514792c1c3093b110539282eccc83c951130bcd42ab5f8c53ccad15a09b37c94b562a260c5a9c951b06f8dc4d4e236c12b5f69304db166e46d7e23248d3756a3c79902bf5a849cdc15a3db15029b1372e66f26e4648c8ddcde6bf92848d1649b044991a2fcd2a35392513649ab41a4ee5386949b05f6a12264d8877d821cf63bad5251a6fb5f82e8ef4344c89a468da7c5c894d257e690fa4d8a632ac54f1167853c1c5a90769889a6f3328aa6a23075c8d33cd33267111558d937899e7495f837d24519a67522669a354e7722644d5a44cb153a4c292611ad6a11a83c957211e234d72508135ad57e0deafa0e8d226398cab153bd56f3f))
(br 79
(br 144
(k 8 13 0x2fc65c9c2157e163272dc5cd9d96ff2162dc79ae64ed716e2aa892e45cc9d961fef30b24492d5c996b75f8b92dc5250a7a84298542bf0b997aa679b2e0f3315a5088130596305ae15a5f8a56b996c11567fa86321fecb35c18d333cd42bf348ad1fe34d6ecb2a67f947659319d9333cd42bf4490f3fc67d1c5f99727142658ff5dc1c1ecd240b5c5c51a4cc9340add73251335b87f945824fd620e6a4adcb114ac120e46582a108b34d62cb2c9072b434d62cb0aa3f9a6c1348931234ccd75bbc432e4669a746596eff448ad0ea154d2c11ea49add72a71068388341d1214344adcc1538895f85394a48d2f5ba74aa9494e6ceff1fec1658bf2b47f92753b047fb2c46c2a8de691e2559748dac94a2732725f197fc1d42c3)
(k 9 14 0x49d86a116e50852b044cd16b1658b11fe3fa844d8839396e69b054e14e91136a108b658b7196d353ac692591965397e186ad29ccb0ff6594e8da1860a9cbb08b58b2cbf08d91f3950b0e4e1f456a3da66917630d42116b70b13e91ed324e6996ec3568f13fc99b04bb1fe99916b1266b70ff3f94a5bb0d96284619a632d0733de234d1e30dfe6d10a888c31fe69ac59619e9b086418a1445872719688b4d8246d453fd6e5910f33d36196b16988da8a7fac56f49539e45d97e5b91bac834de6bf2de661a6b12ec205967aadcfa20ecb2fc18483a5e7fda5967aadd1609b60b3cff23647b4c34d3ab75391b48c2942ca92b765a74234d38796ef561a241ac7d164ae8fa18669a9cbf2ca744eda68f13f478938dcbd6e14ec1292ad2ae4944192669a9e7e24cf54464e8f67816a93524f547b3cb77b8a4b0c608ad30586575495ba9c619494493b6094530d42bf0c3478c3608a75888b30ca750b2dff1919614193bfcbf798811e68d22260a9c1068f8898279d74478633cc83a191148c9320e3224cf320e4f25678f305b478bf23eba8b0cb2fe4656de649c94898bf399473fd0f18287d7d26a70f73fcb632d2e444cb5fccd6eb9))
(k 8 13 0xab14265b0c3d43c5625cb2c7a997073f823572429eb071eaa79f83bc1c5cbec7aa6c5886f4486f5cb2e5eb71561131d42c32ebe3ee5e6f5bb5c1f6b7568839f6b75c8852ce2c5f6935387dac446483a328d58a9c3ecd3448699654925f55292fb5894d5cadd96ff0d723262cde360c58dc8d0b49c8cbfd820b9464a750d4c429433383825ef58ca52911ea94b044ce5e4cd0241c3b9973346ae44292f65a256e28cad14656a2495a4e9b9274be4649c928e307379330692360e6b7fa8586bf0a7448fb10aa75c85ba445ba24b1a48c12fc60b146ba2425d366084db156eb9968b92fc6b92f4957ea30d7949720ca7f17e8d26cc5b2b045cbcd422dc5f8ab6b8b94954f271ae5cbcdeacf)))))))
(br 136
(br 84
(br 103
(k 9 15 0x93d15a60d29591afc58a1e8c886a5451a26755f89f845cfe8a65698c7255420f30f12a28ceabf34ed6a71a612b1943cd35392743452cad7ec3032cfd0f465ae21a2b527479732b6984ae961967e297034ac3b8d33f8eda44acd2528b99f9034ad1e6bc657e2574b465231ae1ed4e4786bc8d021dc8ca3cba6d0f631d1e2fcd31d50c9444cf61a7454952b13d24b2ba5a051e52d0f34c31d0e24cea28c9f4089334cef1f0639d52e27c9331cbe52cd33bc4c44ca5cacf62574b48d0e28c5b48c8fa56d340a3d5a24c34d3e52d0f44cf649cfc52d0fa1c0c296879ec69a3e4b2b12ba58936389328e3e752329582da3cca22c3f38ac54e47c1e53e52a3c1d481699dc494f643902a111623c799ae7f0311dae88f2948192cac91abe5289722c873ac357e24623d633d1232bc9455c749f9615196145c0c938879fc35aeb524695a3e48cc740c619a72ba3847c0e5e2447f21c5596252a3c819a67b9f9394ad7726218f3f4f463c56567b2c49e93fa2cbebe28669850d0d3f4bea32512f9f8a723e573d25f4512f929039ea8b1907928453ad67e30d8e17297186a731e5739368c10ee4392ec331c638b59f88dad4c72e8c73492b0f25d618b545562a72463d98627f1b3f45b8f74597afc26d6297b5e9246c51e372b10d2ae8f0326230c7b95b1e3afb)
(br 97
(k 8 11 0x31c4398efb0b57fa1e27c43b1e3e20cd343e0e18e877dab47ba0e63a5221af715656b1e3e15a4b96f193edfe454f521c970953ca0eb787acc47d0f23e87ca4f34b85a9f6ff25618c3eca6930f5b82761f4d3cd3ecb12b12ec78f9fe20e9f25686c7c22a7a9e53a4ae370f4388cc7ca4a56ff43e52a716a514f5349272dd4a15643c9d2f2e84ec3c3ed3a94cbc8e941928439e48b1163f90e9da2c9e0621e9d13aff1074ea362544ea95ff4d092a2ab74e8fd8da1c7fbcc5b9fa92ca65619450a545aa042864a1eea3bccca5d0419953a7ba961abf)
(br 91
(k 9 15 0x6bcfc478755fc9d2b28a8d11e658752357f230ff958d72ac599ae8d0eabf9fc644fd2b2c4879d4ca4ed294642ca32755f90f2fc9197e87a5487d151aa714e6597e7fa0e9f88f8a93d4346b32c4f4ca5fb5e4611a8f2fc9fd145f8ab6ba96333309dc9e562fcd71f4ad3cc539ae659f92708635cb279cfd1a35cab03ccd6299eb3f6ba347b86b6bafe462ac55a9483a361e0ad29c8eacc35b5e7ed315a35afcab0d6a51239f85f9673f2183b9669d07ea71acab2ca3633251fe2d945af8a732c9fb5e462b479b2cb34b8d729e1e13f2191a32c9fb5de7254544359653895ac5666b9d5a644c468ea1354ab30759fb5d56234a524a46861528ea4313f92bcd7f41091a3cd63cd13499131a7073a87509325694a3ccab153857e86869a6ff232698f54be4640cc73d4ff256162718c9eb27afa3c23d630f6586b0d68f0873cceb0d5f87321e39a3c8b0754f822cca755fc3444ebe5fa466986b538a31ccea2fc3d6466997e6b798730d639a9c35a1e8f58cfdaeb50ff9990f959495165e194bf1253494af72664ce56ff13352a3a9284091b03a2cbec21566505b538d7190bf7b94587859cadfe474fd5165e7508f6596610d99d2497d157ea51fe8792f43e068d2c8ff206cb11e86b5c9588723c7f5292b8aacd6223c99bfd8efb)
(k 8 14 0xd70d34f90d8f8398cb453d61ea707123d6a7d8fb2d4499f6c76581ee1b3325686ad431c973190efb5f853883a1da625ca729632455f6b310f539f629cc75ab2d621820fb5054a5a9dc49c65072c51eb318e458c724f0d21b3330afd56ff07b98f251d56645449e7f256b86591ec71ea4568292b5e463fc8f196435ae9f69863c5448e7ef52aca2a949f89d3dc3491b3f3091f18f073dc5694240879284ba46cfd3e4fd4723a839ef4b52c957e13fa0b5c970b363bfc598f74987bb2c27e6b6bc8d4a1eecb0f59f89f9949ba0b5d628f083a826b5692b41d1e6989fa6cf50f59fb4c4dd05ae9f14528b0d35cea41cf70fd43a167acfcd6292a29d4839ee35e466b52afd6af3))))
(br 99
(k 9 15 0x53b0c8f8b37f8c220ea0accd7459072cd862b428642e3e6956d054eab10b3cd4a4cc30bcd56bf16e7aa1a35e5a5250d19e5ba565233c568ada492b1d16e4ac9442cb75692b2d1e65bc34f2b514e50d563fc569fd860d2ad26d9e11e67bdc2ce5699bfd6efb14e4a96a928fb5b87d95d5aab447a9d9e2cc7fa3e4799e59ad4956185b9874d18c5faaccf0a9becc34acb43692b2552c6424d962cccb41e5a0f2635f9f621c3ecd65d98c36a92938c899907a189994cb3858b314f431f71b8ca14a1a725069249632ad5589f97f0b0f5459a42fc5fc2e4a5aa9493a969f8bf9983fab5160d635e1650539525fa795aa7de649493a161069f24ca58cad449a468ca9c4d83ca6d1952820e86ad34bed9e0d2ad41cf50e2478a5204969a55b270ff59a3e83c2c979293ed238fbf49792f3fccf3888321c52d255a4bc3d4ba52c7d0747c6586a102b4f5a0acd5620c6b23ccb0ffae956b38c8f520f2d48c1e533528cf7ac65423d4ab19e2b63e4660e1eb1947a847aa5a8cacd862166511f3cab4f52522b5565759f2314d33d4a4a43c8ff42aaccfa28cf7ac654e4a51924e3d5fa0f2ab33d298581c63eab1eacf8ca9c27c8f938aec7c398d63da7e168cb5c7992925a869ea79939fa5ba32cb5a88a8feff12b50939139869e55acf23e0f2ad67bf47f9663fc679fe5661a7956adc7f85391ea567c65f6b107942cfd2167ea0443616755a891a851929cfb589194b4ff4cc86903412464783fcad430c7337fbed6e23224b23466568b089bd5258ca9c498791066d4f91f15a959ea8f2268fbf50b40847ab453c2ceab512b5b8b7349431374714e08a794d9073f3d896a151558bed9eb9)
(br 134
(br 92
(k 8 12 0x1ee1d5aeb51fe539ae34ceab11ae1a6f71a6d7799251672717e53c2cd37faac968ffa08a74b54108b968ffa09d55624a690f275226f714142859a2ca73a8b392cfc65bfda6204214d62548534896a8285cccea8b10a504eaa75f822c1d666635fbdc54d395465649666ff7dadc48d42136752165a12a408833e89b45cb64a538d31fa9f42c6983da7e16755a85594f3f2ee4b50a690bf4ae8e9f9eca3a7e9b12d42ac5f6cf)
(k 9 14 0x3ec94afc24e8f2b566252a4c9cf75faac5a9a634c4fad5ee0ea5288fa6d3eb56b842d4b2503db5d3eb55fbcca48a5948d3252bf8f8a749c4b9a6f325a69ca5fe3fd1f1e694afdeec30b34b8a75585aa9ccb918cb2cc494d2a76993f0759f84d9d53eb514afb13e16a759fb4dae14eab11e4fad449d3365966d33edee166ab14157d96b524a4ed96d32729da66fb7f8528b53aca43292a5a81cc5b4fad47da54ea2d459bec558e6a7529e40cb25255163fcf77d8f749c94d1d862827722c95539a57eb713a2accf3c83ec27e7ed353b3c26d4e49d295257eab4289f2742b55634cbf94c940a4a7da6a7678a7166fb2fd6e1ee5bacc27d5aa724e5bafd5685348a70f21e64a0b3691e54ebf0bf3dd6e14e4d9e59e7fbed4ac1156528bf026ed3335fa942d56627e99a6d7e16b1f69a7dee4a49189da5d24525295fc7c8f92934c3dc9d7ef76185ab4c599f65397eab0f39c885d2cd394b0c538fe2d4c316a61cb64e10eb329c94afe16a57f88310e9296a6190b49d4f2314942842afd4e9298609faf86ba4afd6ad31863f834cfda60f747236f74dbed9ea11ae2ccd796859986f73fccf50823f417faccd7079a0a9d5630ca707facc7fb2d1627ccf539d42dcff599ae1673f47c9f15f4fb3d4e856989fbdc4e52d22e8e26c45a9c539a6a19fb3c16f2b9cbfdf633c7f8ff5bb2c3dcff1f61c4d395b3d162dc5bb4d3ea70b734d0216e19616195a61945b11faf93536794fb5d6ab1))
(br 129
(k 9 14 0xa716ad715f27d561729f5a8b12e4282b94fad5ae172b516b075fbcc2524a527a2c654e23d190a7a29458cc3e0e43d0715694c9c53a5e233450a7a2d264e25b272671983a857ec31ae7d97e2fc22ceab50ea2d502794788ac3c87bec4664a5262abf4e84a8b2a72cc4594ebf2330714e599f70f5586bc8cab15754c5994f3f92c3c538a56188ca564abf116a49024aad6522cc4a9666188f53c3c29d2559aac274ab87bec9289d458ab275f60a5a99649553afd824642cd865152953c3c4b65e87bec11749478d740ad5621668d16683aac91907558591a43491a7f2828594545666755fa2c8ca461657e164a2a4b5d87a9c4b545979154954587bed72b708b30d7e5a86bad56229c18645a057e7d9278ca868a44ca3bec24ab79f8489428b30e4ebf28648e8e26291bf4b742c92c667e4664ea75592343c5a982588478f6b550c645394a58925508a12c56ad7186538815a8b54588514ea52558230d0b50afe524acd72566b97e8b0a1918a2c2e1e08a36c9632a705b96a32205fa10a36a9cabb5e16b50b16b8fd5389525e8b5bbed72cf)
(br 89
(k 9 18 0xfa7ad0441da687855d76327aa9c5056a29d2587813e592551a41c94494b24aa9cb513e2154ea18c84394f197d8b92b4948a78c840c94955cd84539823dc469fca7479644651e25aa08a0d6e328f7b8ad11a8594c49c650e2343fa8446ae4ee4f54327a929252c8b9ae92b195392583a155610f1911d8cd048793d08555d7632a70d39e8a78cbed62ff1fe3fc929fe6bd05565f8ff10735cbf48ca45593e792826b93eb95abcc2448bafa1e0ff29d0a2452b19559195f88d4b5192324654e85232f5698693d47ac64b11a6b90f25ca068241c93a0ebf20f0f0ff22b4c20e792361f2914e7b983190692361e282539a5562149d235a6b992adc5397e5a9f624e2b4fe795089fc74568a72c92b2510e53a863212f5d29c8cbed6224a4bbfc4fad44a56abf7991934cbf3fc348f58c89743cd3588d343d72214a53d4b940d047a9fe2ba8d8785cbd51541caec3da6a715d7f8812361e4a57e0d29d4a446ae5a7252369c9532beb987852a4a8146492ae45887f42ce5fefb5b8bf41d0f16a92bfc2dd1b49d7e46e1f5921e3ed0f8d8f37fce45fa5e29b1b8f87aa9b1b2761e14a2dc974ad35ff1911f3fe3214ab787ca5872b14312b19539f60ad93c5485a088793d28632a711b53bed4a49c53c3cfb08e29d4a8e823a9e8b1911621df6d358847c429eb2755d045588da4e7e9e53eb579858bfc69a9c2fc46d0ad324eab3a8bf24eab5291525c42a2ad358d041e48aa04a525669236b18792b7f895272852948d9e51d3f54597bed6e294f51f6454f522b2714ab7879e42fe4e47cbf7ea842fd0f938f77ead497a8a7a8872acf52e90f5891f4e44f91e6317e20cb54796f2914eab52c658749)
(k 8 13 0x29c465f6539e6bf14e4b96a43c31bfdf65f8fb1f653afd82465231270f2fc3fcc64d8ff43d26fb5cadc2fe4a2fd4e18c932864763224d6eff7d96a49429a935bbecb55cb3c43d6e465fe4659e4644b9a54e2947e9a57e235824a50714f0f08f4eafc46636cf272a8a4e29e32ff50b0c1a6cb29d6e3cd7e0bf43b0c5fbcc187195f9a6cf4788ca9d62162b541c2d6be32ca71028f6989d5fc9c494b54794f0f20e8784651f0fa6b0ea614e5f8a769d7d2f16a0ee7d23d2653c3cf311f6991f3cc8fc657e29e1ec30c32d5a68cb3e361763cd86a10f2b51962dd4e16f4d61c3c5aa4a5b9022de92bf14e5a8c12864a10f928c123c4badd2b4d61c65fe1234688a9f52e4cc6b0b2a75fadc234fd5fbcc26d19538a114241c664a24b195ab3d729f))))))
(br 121
(br 88
(k 9 16 0xd71ae5baa4838f54f5ae5ca7c78972c716e3d5036b8a163ca45b9ae35e0649c4e50d55a1c26d56f72dc0cf1f559e2d759859996f7196b735d52167272a4d32dc5cbdc9e9391469ea161a40e2a7ab5d3e10e4fa15153d415b3f8993f3fd6613f733d5aeab062cb62686bc58f4121a7fa0e25a78a3c9b5b8969e4b925a55b1455bd48aa6e57c47b16564b51583a858e31d2320ef134d9625cd325a25ab355862cacf550857c50cfd8b2b78b1c31542142c791850956c596895c35a6f70f59b827294c351d629eaa1958f54db3c86a565692d3c56612386b4cf165bfeba2e4cb2cc2d92e8f1a66588aa84ab59bdc86a5657c2dd0b1d4351559869c3596ff0f23fd665c8c51eab35585250aad2e4a4a5ac511d93b2de221421ac53cab423d8b2b09fb1626f550b1e828b19e33d8e1fe7ba3f0d0b747c0c40de223d42c75689ba5623e3f0d1074dd1f036285bbc5961c41fe8e5b8757fa245bbd43fd8e3fd2ea1103478f78f84b91e3f98b2d7faac4798e8391b475fef159b0c4a56e679296388f206b720654b3c3fccf4188b8385d48c7aa0e8103cd7d3f4be560f24282ac752940cac94bd66e931eaa947b1d8a21ab72067f90d7ba3c48d2b49dfe0816291d54cbc57e5b2747b1d9611f318859f91f2153f0d096a8d9e4351547445682a94788ecfd2d4fc0c4b8c512f659eaa915f35c9d1e1eaa90852863a969eb274fb1daeb5)
(br 82
(br 97
(k 8 11 0xc732c23e062068f0de47b1c8698ecf50cdc242ff31d4218b493c850cac4f98a59d2450a263a40c2de0686b2c142c797a3e23cb77face532d11241d0d6294912b3fb1c4fc1c96a42a4bfd66f11151671b0d321a49034acaac8552284508a12ce92819e497a6e2de928920632d0399a569baa63a26f1f26f1b0f1978b79bc8416e62a16779bc342858a5bcac3c65e4841fcf244c966f03ac833acd2b43454c0c959074de07251ee78bf652bf)
(k 9 14 0x7890362adc5587978847c754220e47a8486bc58ac716e41d3e25e9763a46cb10d5588e93ef15b8a113e86bc5822ad8ed7085cb51d5258e0e25b9fa892a46ba7c3b94242996c7908892a42ab373bca61a1af1f11b07217378188198e3d8b73f53e314d3491038aaa440e2a45643592da8690d7e93f40d0d85ca4c2bf25635e0635c7f91e3fa5ab31fe81a3ea95589f33cab2ec1fc434feab7b8ab6b850d513fcddfeb30d7918314fd95c750b9bb1d420ff59a2411b07598ff9582dc6f62c1c83b5e07297889bda490a848e90b4dd2b25e42e6f03ac9e486881cdc286424de07331074de06869beb2890f74898e95842e6e7bd2d3f869071032f10ba5ac7370d652d4d40cfe072912b34a3e4ad962ab0751497b1d378190323e46d3746cfc9f94e3a52d2b29626e8d8fcfca5883a6e6baac0e52a95fc945f90d6590d50863b2c63a1ad713e85afcf217ec71664558f2f0818198e86c2d120c7509accf1035f8d713e4dafc5fb1d42790d781833902bf20e7b88192a3d660cb92a050d16e4ddfb4963a2418ebf35e064988f434ff0d649912c73dd96a98e8d74750b1072dd7e33cbf0fd409128f6bc0c23d122848ea25962250b5fb1c409273f63a11e89468c721a102879fafe16b311e0de47c0dae40d7e12e639af231ef4b65aa652b5))
(br 142
(k 9 14 0x1dc5fa7c44adc6bc0c6297e448bf50b1c50912b31ae2ad8e32d6e2067518e7ba7c9fadd7e27e939ef4927f1f62aa46597634d5a3dcd731c3a95546aa57e18ac706186c7d03558d331481b5c789a6cb17e6b9966f5bccc3fd6e0ff4aa06b73c91f24d030bf5b8b355ca42ad5a6597e2acbf599a5222fc3bbdc5f9feb317f0331c86a0663b3c2fd02434869a6b29f508ad2cc0deb332de2b708d4f90d5bafd122fc5097ecf0ff5991f4fd035faac35ccb6993f32d035fadc196b75f8bf2464fe831f17f0355a045982dcee50cfc5bc0d7e8d54c941e250b1cd356834d8aa9678c718ec51371233f63848cdca0cfdee4b43fd24a97facc0c5a4d7c9f13f3f50952d75582b68254a5c244a4a5aff505666baac08f9faa5ae08faf9fea965b4c49c48cfcff5999640c86cdc329a73f6bbc56e8b09f32cb33150d488c7434818a3206ad86b3d1233c2b53e6796f03116cb18a33c35add5a935487920659a2416e47b5e0665aa51a23c7b9038392eb30a95998ac735c4b449d2416e4e83c0d1e629036b9035f85f8f70cb2747aa596b70b31fa69a84f22fc20c6b8188fb4d26ad285529f40ad41fe89598f74ac5a97e224a94bace3e2445fa24315a64dd290f78fd057ea93b8b7314b32ae8396ebf8184fa244ad7ea9658b317ea132c6594217ea132d5232d6f2b17e152bf8396f03468568bf286ff44acc569666284aafc5fb1692772829696a26e2ce823bbde1a2fc7795c7c5b9668fa0e23f075fc0c41d1e2ec894f8ff08f5aab58e42ca9454b512e9d2168907947b157ea10ff78899adca95f88f21a975ab2d02c3)
(k 9 17 0xda314f540ce43dd3e6b9253d56eb90b7599256b88fc957ea91fe2fd6e16a7faccbf23644adc5a9965f96eb94f8cb2fc5fbf45fc95532b17222a5cc7d7e24a8aae4928bf8aaa5af0318e7f9ae35c3b98e81afe6618e35cff26cbf3d566910bf86ae447dae7f91f40d7ea9a083fd074789b41d22b331c20e8725e3ea95a8b92a4b50b32fcc52245fae61a35ccb206bf54d044b9a6788c52fe662fc3fd170d17ea9a09a42ce7e0b581cdca096b3f5fc2d6e2a425d52cb0ff488f741d1f3fd56224a95aacc868ab28c9bade0618a26f2d5b9fa915990343481d34fd54afd8623e7ab5cbf23e1ef1f9faccc70d762c345fc0ca29ea6291f1ae5fc350392842accd72fcf517e435ae63b1682692421eebf35e1a63a067b13f639416b9374fd7f0b18a2fcf19285a9a73f3fc3d566819252d61abf24a7a98a214f53157e69a08559a65acfc29aae96b039b853504b59fafe16b70a32a42173918aa99b90b5fa84f19289bc351325681cbc6389fafe070b5ab3c6399e40cff06795952cf2dd8a28478adc83a3e8f598f11524bad5962d481b1495a07453d43dcd35a93762c344a9ea4ad0362d3447d074de07255fb0d0235cbf41cff28222d2578adc41d6e67883c94b559883c95ae2d433c778f90750c957e7aaa432c8fa057e285fe284b52a59e246951967aaa56f2b1fe678bf9988f942bf32c5b99e2cd7ef561c846b93741c8390b9bb0d7e2cccb35c9b9e3070aea670b9b9254ce0ebf5b85ac7c5ab5c6196abf67c0d1b29))))
(br 127
(br 88
(br 142
(k 8 13 0xc777c6d07059778a323660a4d5241d8ec50fb2842a4c77dd2636214a183a9c789f655a0e1a4a1518935b84ba3e7520eab388c75243bd2b5263646eba8b119839498da9cfb42869a32751493151955a9c3ab0c2ae92fb60acc14321b48ab14355a9c33d42c3a4842a2c45d2429e8a6d8cab42cd4e283196387798e22c9f69d2449d6677c64268ca1a6b729ce260aa4ea31c8c9e269a2ca7182c325624d4363ad652cb)
(br 148
(k 8 12 0x25683a9c5b9a6cb2560c195d154e27b2b65aa45b8c54b60e574b516a8cd1596c7149294c5b091941d1623cb7305863043f9a65ba145750a2d74960c6487a332b0b2526323058707a2854c6c50a8c52adc90b2c8c91b2372ba08cb41d1b53a167ab3046e82b30da3c566a74283ad5434e374130d9622cb732cc1187070cb20e1e636b3429831923665a0ed3a2bbc549a67789734cb55b86998ab360895c3c48d2745b4c63ad5970d)
(k 9 15 0xa9182ef34d1b2570f10f3c54e2cccb284ad31587210698c395ace1e0cb61c1e4227c7d996a916e789a62b4851d4ab7dacc2928f2cde2699392b4cb10b497dbbe373d20e32cb54f84ba42c31a625d8a5bbed6632c7dadcc519656c7d0763cb4879a624ecb46df61397db2d8e3ec7db4c7dadc2768b7d9a6cb41e42514508cb46df7490cb5a865b4d1b7dce5de0a1638cf34ddec31de34e42fb56c5422d2d7d83cd255a2acd325afb608d313d93a4296bed970d11952566778598d38fc34ef9c82adf653b1c25c8769bbc9d8a4c7ca143836c64a4a572d0d33bca7a4cf50a1bc9711937a1c8ccec8ca7a9faad1eb38d84598efb31421d269dbbc9da928685aced3e22a5aced52a70794390f27b1b43445ae2a4c650a1493c9733d14a8a90a8915f8685b87cae5a4b49ec5477c6c2d93986caca2a2b199dacd6e21e8c9498d827c8da1cdb19a282de56a1c3c12e872ae931b0aba4c7e5a2ac43a84699571b8aacc8c8ab4663e2ccfb1865c9f655c7e5a2ac2ad667da862ac72322ccd38d869c7c4ecdb19a289310ea18abbc28cab969724b4f24ac8acb51f9cc355a46c5298b2d11f49d0e9dc54788a78793b8c8bb2dc59907194f93b4f5532b2368c8629e4afc7e5a07d92692878ab1c69a364ec878c8478b324d6e5250f1b9e811727a48da878abbc34e3e4ecaba1e462e53995c359741)))
(br 82
(br 148
(k 8 14 0xbf41c5fb2c2ac6f8d92743c8ec6d4e21ecb61acc41d4e3c4a150442c8d8391e2a546b50b79b85bdce1e838952a4a18cc95673f16e5f8c5304b753821f1b50a3cb7305862fc50b2cb73158e233250b54091b41d868f1458c8a787b2c234c3878c35fadd6616a5bacc5a98692982bf0b72fcb323d6a61b2d532b0c15f8b31e222cc72cd43071163c566b732c50b054e2fcc52845fa8c96adc5fb2cc161c845498a2fd46156b329cbf5b828656a724abf6085f96a61adcc518aa117e2dc8f5aaa45fb05970d0bf8d96e4b463c6c91a2d9610abf1e25fade6617e8508578c1c3b8bf42add4e2fc244899688f50c1c1e4bf96adccb61865883abc649fa36a12769993b55e36bf2aa2cc59a548dafeaef1928cb284bf1761ed7f3317e17e7350a9c20e8f0ce3da96a750b0d82ef)
(br 160
(k 9 15 0x772b4599962ad5ac7031a76b340cac56a76559430d0c75688b6586595ac717eb717e3ecbf63b145b9968dd7d3b236236b35baad222cd1f78d242fdde2b58e3148fa3ca32b5664acef6588dacc32d8e1c4ad59c56922ccc732c7798e6d045b2d1b8ad2543191495f919525661dc10aefa4a1aa703b90b4977a1abf0b63b94938acd6e2cd1f1de18cab63a842dc2de733f5991f639de8118e0c33bb1461a85de1423bb0d674913b7d94e3b80a72d63d0c1fd8e85ce5430d5688ca848ca1e23f2d24f1522b1943e92b323e47e92125a99b5498cb1c8c88fcb443c5692ef25a4ad23b4a730d659e45b82fd633190f2d0cb2dcad31c55de47d1d1962855b1563851e368795f8fcb515598ad30c284bf56996ef0bf568318a6a1236fb65b1c6588b1855a4ac874ee4a25b3f23f2b9cacd0228c142c3142c7a1ab40ee797d96a5fade1a8908aa333b47d1b09dad4eea31f655add662dd1b29637cec51c7d7e475191172746c2d6ae878fb126b5939ee8f29a9f086b71de28b2586afc5993e49b1d96a9)
(k 9 16 0x45465a046384696ea723e6596ec316efb95834a9c8f996c316efb90ce43145b98a77bee5a3bd8231430460a5e3dbee5aef508c72cd1518e59adc2ccc77d9868ab142dc8dafc4be36fb30e5a41cc38abbcf22cc56b1c32cad63c5425cbf3c5860feb331df6b7166638c78ab142dcbf0c18fb0cfb968f1286428abbcd3491164f9de2449da7e9b88514e0e65a856609524d8265caef21661dc959a52a18ec529c9dafc34a76b327697b2e42910bf32e4277b0429d3e2fc4fb2e422b4cb41c4290765a9d6626eb324ccf17e59a9c53aedde2b44fa5ecb63a864a16ecb0b73b8b7349420e649a9cb760a5432d4207b39a9c42add82ef087196a706990869a4add2229d42b308515a1672d5b9a5220d2ad508872a69165b1df61377798ea10ef5099659069958ef608ef23e77a3cc150a5428691a569b9e6e22dcef14248accc734d24658c132d4232d1f20e65a84d32161c641dc90c7d7e11955b148cacc77a3ebf17e3bd2b41a461be1ecb929193145bacc8fafc1dc4fa0e328791f5fb2d86a918a77a1a5b87d97f0d60827f0d67c94495023ee42cb449230ea67afc9ba462c8c134aac33d12304f212d319570732c1cc798f8ef63ab493b0542c31662256e1a45f94e63a8431cc689659210ab93acc538b39396eef196224a142b1e3617e9522c869e4459a582fba48b8a9ac3494535f61f650b058692a54569f6929259f8a724efba4acc42855acd6e1b4955255a06345a8431a2596c70cb9e8cfa494d524b53ee5a224a1a2850c967eef8c85b85d8d982fb1f63ed8a59a4c4951e3bd49519831f077a0cc38c8464c6534eac35f8755a85f91f270d6b7166c77db2d531d)))
(br 142
(k 9 14 0x59c6427e63a46320fb59a469269292811262fcd365aa42d51212afba48fb2d55217f250d36592d24aafa244b53a549ad7e8b1525365a12b4da4844a74a965becd2631f63ecb596856ad4fb14e1e5f74d4988916a7daa5961f65acb43ecb554b2cb22d4a488965bed8e1f65aa243c94e304891e5f7490fb5992d16b3f77c650a751e26997e658cb1374fde269accc23c47892e24a59215a6b31a6cb25a6590d28cb342afd16196f116351a66bf538bf29c50d52cb5aca4608cb304a212a77c64508ca31aa69a182a132c14f075098265c84478a15196e284a965bbe52063ab54232d12274952b438a9a56a86921471f20e5192e63a8449cf75fb2d526318a2546596ec5249371def192ca5021828c8ad44846e9aa92b4c1a49dc5ba36568fb2cd829320e0f349292a0aa55a2cd831f129489823bd1214f233ec93c654117f2954b2ceac320e2b481868bf0c15fa0ea13144fe4a18a7760c345fa0ec70a7509218391e5b9214fd82b394883b1e3216ebf2b45ba0e8dacc2cc56b1e3630e0ea107959831566a721a59becd2c1a48599d4953142dc7dc6d669318283a8451a0e11ec560c7d52ab0895b95a255820d32d5de539f69347d523048d92960a84142bf29cfb8dc8446d122251f5394646d42ef0fb53a3e30542a94682a63660afc50d6e609233c636a725a50d6e60863d249eaa636fb0a1868b72fca72b45f95aa1779193ed1f1a647d2629d46a154c94d2cf)
(k 9 16 0xb70858d9254656eb3196224b910ab3204a95bcac5199610a810cb21aa56eef10286814d7ec70979e8b5504ee5f8ea4694129cf74fd1eb38d8bf5188591ab36080b242a35673f1421ee92c70c599c860e1567d1723b9962ad8e155908ab86ae50a8b07711254b2cb23bcb34350aa70cb86886b2d52b50ab3e9450ab5ca15162cc4ed66ab10abf18e77bc64a21acb5aa0429c4ecb325598931252d596a90a787ace564cc65a9e42172165664aa2c96ccc49a9c8c8b2408934a865c8cbf54c95de8d5b8958b786ad45a90b50850cad8a5f85fa85df2524a538a79085ba9c8dad418b655095325958a309328e36a709fa454e548bb2fd432577a359e2ccef2d42dddec5434838b7959df450b759ce44ad422cc47946a14a83bc1c77a563badd8b4d0a1958b7868aba85df2505faa4ef928a16289396e7bc356acb0a32dcc14a8b3628629670f11e60a851f1660feb729d52cb95895314242a196c1c62a322565ab718acb1334e9a7251252a5215085da852ac177a342fd6e63a560eeb717ea377a1a2566389098eb759a44518b32fd6ea9a68959de8fa9cb39c8ef4343be9a86aa596256a70cb5194eef12b8788cd2556b3609d58729))))
(br 103
(br 142
(br 146
(k 9 12 0x9f12aa113f8c88dafc51c65420fb4dd2a93146a144bbc5f93f5394260893a7ea7146a124e6bb0632284bf2dca744c0c6094640c46cab518bf47a864611eef23647a9cd7498d31de6ba4c479233ed4e5f9af035baa44a8bf608629de8f3054224c23dde63a8420c719389108f3692a710c12851e559667f038c9030a19bbbc50b1c8f8fb498f12fcfb81a549b96a4fcb1d55375f8f746df64fde30d448d72d4ab23e49a06fb13f8f855adca30d68f81afd52a517e5395a2fcd35b923464d3232f14f87895a42cb75fa245fa861a16e56c645395afb1f6bf17e2556ef117e568fb3c56e910fb3c5765f95aa1778a72b45288b28d4e22d6ebf2327d97e14393a7ea75589fa9cbf78a448c86f5d97e2fd4656a842aeb214a5bafe52c18188d28e91a8469886a4d4255b14698a7518a35287f06f9ba3c8b91afc699f62b469a9c9f9debf27ed79d8ab13fb9a56bf25efb81add5269)
(br 125
(k 8 13 0x96b1c478ce3ca5aef0ef454f296cdc484c718f034890331d621dc85137639df2d18e54956459df03a1adc7ba4218a2dde347818789570321a1dca154cde86c12a23068a788296f749a3d523045ba2ca99082dd1254d1426d124889556cb5de3c447ab47795a78ade072f0c12a434893549128b9b8a2cbc2d6933747c224a9a2cedde1133711f1f638164a95392a4495b470772b5562dddf3b0f231552448b75f88f56cbe06fd077a243dd37868b52b5de4dd8ea1ac895d1c34cdc24c6f31cd2a15489116a24d4e8928e49aa4244a1226420ef378695221493779471873763a9422491254ef538b7314ef529421bd5215255b14a72858e690c50d34b94eef18ac742ac6931b)
(k 9 16 0x2858ab1112508a31432354afc819562fd5258bf48ca5626c779b87751d3706947957275f88d284a96bb0426d622c44d98a8d0914abc5de2adae3f446b044a98a912a57eb71561dd038c89527f030f145ac45f9a6a915678d0d6e15622e6e789a44a98b2946440de263891bbd1f252a2c0d7e8911a47d7ea9078bbcc78f90a46606b17e842ac458aac4895224434aa6aabf15534885588772aa9354b4c55652629624489354a34f125631446afd4642a86360d32feaa8511654b1434d0ab11038c895789d5824643c6062ac81bc686b722650e4e162c78f91914352962f181bf477849caca4a7649bbda61df4351de20d28b1a649cad0d142c70d2508c749aa66f1bbca9c2ad1e7788f3c5ae538a92ac89cdcee244b108b539ae89429030ef0d31ca95690313744952ef0a57798e5887740d2a54adc6389354ab65e284b14a45086290d27d4e8512347a85627906ba2ca124c4994a77868ad6392318c7328c9ba4dde891424dcad49aa63623e9ba4c548a524d126295ac72763c91224d521a71b12e519273729692ef11215624d1f873c8a73bcbf1e2d7459552ac4654e6b97f2912af19fc0dfab50b5285de28433c0d7e2569ba9c3b942bf8d82a52aef0f148dde287198fa9c25f034891f54afdfa206549d481a9423d42956087917e31d6a890898f926a9142488ef27c9531cf247c47b1d12a50ab11ea163ac55ac3)))
(br 148
(br 146
(k 8 14 0x91a1ea7142bf126d71a66094628d7f1f08ca4d2350834d1949a46a1608935b847a4cb754cac78a4624cb718a1b57e91305464fc8da335d2254e2ec91b0446cdabf5086bb04b72fd52ef14e338952a56e4bd1629cbf1de6b8a128d7e538d72fd525d119539ae930418d6a72a51e51c8c54ade7e1521bd7f571de5fadc5192354b5d830313f40d6a8588b0a38fcfcf79b8819dea30caa910d40ccaab0d75198685ad4958a977a068d0549a48d1dec347946a19190d4ac2dd7e28daf03878c717e6bc0cef78a042acb56b851c7d7e2848fa9d8e0952a53b478a960c66562145d982498c141c6462afc53636f112320cc360a85de143390852d269286473f1825bc3e1a29c35cbf409424499c8b08f28c4099d7e23d4e28c8f6b8ef29cd72fd6f3f0f1285de2ac69539196b886bbc2a67e6b5fb0606a5)
(k 9 14 0xbf1fa5bb1412aa32e4b77791b40dae206c1206fd1431b5f83be1681b04b725677c6d8a8d085778ef16f2b62ac477848dde850a14a8ef42afc908d377b16360b2ef20618aa6ae6428b0a344a5424d2aa2aa56e484214938da3e7abbc35e325c851c7d7f037e8ef10f34d5345119458c1368d3548792861a2331f40dfac50f1236d37782261b37246ef21b2b45878bf58e850c77ebd5621de63a141dd2a77a1a0e74d81adc45a1a3c58e286f148dde112f10ce4685958c6433a7ebf81bf47e834a1683778fd0e6ef21f0d3b8ef4850d4590d2065742d2ac152a9c46869d155208f62cb58e29cbf4f44094b0d1ea5fc0d460b24ac0ca92062a57e53a9440cf56b90d227032157e8111e6b8a953ac56e24c51c7c8f9ae42d4a58c3420c7b9b8a52c63e1eab153b1c16319538469628f15d46962a78f84fe3e8d5f8576328d0a9328a344a95af037ead46998e29c8fafd0d40c788f550850a057e3c4a123ed39cbbd463bc3c52334ddea7033c0d1f52afdfa51450a5420c8f50a9454877142ef0f29552a9d82c3))
(k 9 15 0x779a48118a3bcc78f8d72fe06a91425b982142c79c85bd2463ce4f227f0311e63a863216e45c845396f03053d2582ef16e4e47356b1cd2fb0c729e061de791de63c65421e32b40cc70c1a4bbca90a78198e77a576334b0c50a7a8690d7e8ad3047798e86c7c4f5fa60c0d860fd46e1a851214e58e60856c3636a11fb1f09fc653d7ec0df612a8f2048f88c9b4c550b1c3063e46d42ef15722d0650c3487a7697c0e4b592067786baac81afd5247d25464ef0b71e2c18cc0c8c8d321538a714e63c7d030d256982ef6191b3f4ef48450c343396e60c0c9e9fa0fd41a261ab508d98f1f9089ba731f8692f81b0c30d428f8a1638bf2861a1dc69285de284ab2fc63c645fa260725acc2c63a3e22d0331d1e2a4c753850a86ad1eac10a77abf5de4f50d4b4b710d5390d6b9df1b13d53bf56a236465fac52728d881a9dfab509f27e8ba188b24216a7899d3ea77ebd4292459830d4b6864b672284854b427ca953893a7ca96b9df3d8d881a9c9ea6f21069bbcc78fce5fb6510a30c8ca2d8a13e1433f45c65eb4dae90d1158da849f9de3f5173b0977e98f1f13f47a5f030ef508a742903043cb686c7272ef5689b23ca1a36a760886a14214c54598f2d40d6e2b43490a81a9dfb6512e5396e12e69214a1778b714396ab44796c286ad96a14a163863a3cb781d35f61ea62bbc3c50d1b5de07acfde2ef4dd1611f559e27315a3c5828334d3e2b4919e2fd63a9c6289ba3f0d31d4e6b88da3247e72a377ad447e1a8198e4e4ad305dec30f177846e6e8fb1c91bbc8cc0c43e068fc854e31d0314256982ef61d3616b1)))
(br 133
(br 88
(k 9 15 0x15a28cde61acc6193f070699e2509eab39f87aaa50327e214f58d982b387869aa486a7c448a38c8f1839ea1e2c1818c146d073f452ca434e0f4d908f134c69a261ab38fa9c499ea41ca790a1a43d3729e0625c9f8893d50737bc49693f42b4c40cf5398ce379862428524ca1a9b033d54f0f59adc2953e53869a7c69adcc18690f21ec181b5c26e7acfd1f539ae0deab598a6ae44fde2b35b8f516b1f0a13d682b3129449eaa77e8a6a2cab1871f0a125c9fa3eaba08ab61acc27d1f7884fc7d56a75685c8a194cb41ee52f512947cf578942a730c284a794ad454d024ccc3acaae0ec723a2cca330e3e078ade7a56d0d2f818f1465417a86194e86c7d03078c6e7a8cbd48183cc34a38f9ea0ad28e1b1f8dd050e3047894e25c789bc78a36ada0acc83aec466661671ba08f12d63ab79d83dbc450b1c638f5918c71215c98ab778ccc2ec3d516c7568c78d88cacc930b978cec78c0cf55bd042cc59a4e1e48d215c93948d8e55c8cc0cf578a9c29cad3160631462adcad49878c65ea3d4ad2330750b0e9a29c91b1c2ae7a9bd66458a16191b53a8c7a9425d87abc54e61c1c6b98627b0f28af153b04a298a2050d428a094eb307d29e8a62a4e7643c19ca2a7a6f5998af181897102f17aade52ef)
(br 97
(k 8 12 0x3f459adc788f15bbbc83886a85035f85f9575698251c0e3e2dc8123e5356e839d5df1d1de4be065653915b418f8bf21ea717e4b98e4e51953c7c15ac726eb75984666f0f47d4e4bc1656e51cdd7f031823c8a18c8bf54bbe9a0ad3054e63c7c8f94254a1a28e06bf55a948792d839071faa15f8b38f91f86852a3ec1166b702069b375bafe062dd8e29c62bc497afc2fd1a2fd02a113348c62c3c4acb51a14ab3102c578896cdcbd9132f5fadc40d2a5386541ca550b05df29)
(k 9 15 0x8531440bd4a9092d0e1e43d374d97e1259b95cf159919224812e47eaa5af03236449e24fc795c9251734d4088dd152554bbc1deb53c61a2ccef08977c342cd8e909df4d96828d7e6bc8428d7f0d0bf9290da0acc2666929886ab4c53994159bbe7616a99cf499c8519266464bf9d957251126b8bf1e489868d70deb354d04559e24957e1372321e5fc94f22cc92afd5243cad15278bbe334d81a943bcf216690a44d240c819de79409520b56b94e83a7c468de3156a69cfc9fa06bf11254bbc4f97e2fe7e29cad2a5df4d3a8b341c69b5c434a951886aa5a68194149566bf125448449644e9e2958c86f25c49ad459afd52ef9d8b30b33ca32505533f16628ca0acd5281afd571d26e839ae4dc812cd21979371a66296b071ea1eaa983a9c29c53a826f78941559a6b39f84a902c512581a9c26f4d1372581b5c429033793753a4ab3878a0acc116c55566653c850d04ce4a2a4b3a09bc535e21029162a2c4dad44a94616d3645a9e6f035f8a92fc44922f118a3158254a3448a1a2143ebd4ba90f2fe8a7aae4c52950251449b5c52a1eb3032a2e06bf54d044aa46254aaa6de218a4a937574b9554b5035fccc2c8b3548654aa4618a9309b2ceae79878f5117034cd7f252669fa464fc2c86f16d2b577893f5f93b4fc4d8792c8592550b5787a9ddf29)))
(br 148
(k 8 12 0x7892d37acc25d668f08cd7d6e15f8d9fb2747b1cf716e29e426399681863a844aebf0347c1c90a0640d6e23283a3cc1232b75992d3dc5a92eb765cbc34d1e2ad5f81a567b83ab050d4ac8cc0d4e4648cbf58f1f0a1142a57e92d1faa132e428683f60ea132d1f9592f1962a491234a57ec9c468912a48f94e8d3788f19d4a40c1c1fd332c36b54e4e1fd334ae5eb781afc9b9035f854b4d030b125a812969aa1838f113381afd6e284f11423a94abf658a11ee932666f51c2c832afd52b71375f9e281044afe8a32e66a5928b114e4796641a94950de5254aa12067b8656590332d2229542bf14a29542f10915394258b4dfaef)
(br 85
(k 6 10 0x4dc7e9832741c5f98f2d043274a79398e2fdee29c5f93f2131e0ea10548a73cbf57e29cbf2ce0f0308f7e98256a0e0a553b04fd25b07a49075acc718f038c8c128d531f)
(k 9 14 0xa14f83bc7e06778a12cc64639de791ee4ddde8f8ef378f73bd2626ebf3bcf7919375b98ea907798ea12c91f20e27d7f0314e56b1c5b97e6295a3c4c750bbcf212ecb31440cca628cb4eafd52a51663f58e34cf177856b1c2ca92ef3c8295de9ba5e31e3e598c8a732cc518ad354ac47b9035f98e285de47d03142ef31c819de63a563247cc720e56bbc839075fc0c17e4fc9c31e5e2851facbbd5a1dea565a2432d7e20ebf81945294957798f19af9447d9666598e2d6a13f4cb5f8bf32dee20695afe0e4cd2b078a259650543525420fd41d426f1124093abf34ea727778328ef31d42fb25a41c56c7e566385bbecbf818f10c75692d83a85de7923e2c4f1142c797c6497a3e6989d1ee8fa057ea9a68f72fcef1074b8b1479071f65ab1d5b1f20e25478ab48f77823e5eb77d8813f440c1c4bd2b40add7f031fa778bf305ee10223d4aad638b327c4e902bf1128ca3c2948196b1e0ea124e19dde1522053abf838a91f68917e7896a811e24bd275aac56e434a97bb2ebe6316a3bc778c1a4c7c6396677a4ca69fa6095a24e97add7e2fe0f033c8bf47c2fc499968f93a6e1267bd265e4de3eb30cb4acfb4797e8f95347e0f0309548832d1e5958bbe3240d1f071838fb5b982b309f2dd8e464b58fab441cb78184b93e811f71b23e8f59b2c939274bcee8f8b7119a2c1e06127a29e30365afc5ba0e5d5453c5960f31f16ac756bbd121274de36bf1faef0b540cbc2cdee638c777a4c7d8fb6385bcbd7e0bfa6adc63bf5de24ebf83c0c518a76085aa834748c518d34fa046996a9356c7c839ee3ecbf4e91f41c49d1f4eafc5fa323ed3aefa28fb2fe3686b2d5275))))))))))))
(br 120
(br 118
(br 98
(br 99
(k 8 11 0x97cad263f4cb3ce0ad711225b3949481bf62efb05a94b2f2730b0679cac5fb1f0ff13b7fbed6e14e24562ff6589319e950b34996e4e4d752a245396e558d7529e429c9724e564ed2f276ff41ac5fb1924a8c8d242c45cf34a9a65a2ce3e0bf79ca60647d350854bcb432c85488976bc65621b45d9e64652927699a7f254b5237112949459cb52245d035d92979a556e35cf310b8fce4b111f6b9257991f9c9e55707)
(k 9 15 0xbb21ed729c41d7641c8ca52fd3cd7ea504a5271b7fa1ecf0539ae5fa94cf1fe8f9aeab7e889519961dccb0ee49996895b8659f72f2fccf12f8c8912845911332d6e897e8592260ad745c844bdfa798838937dce47d8b126e5a913cd6e4ac7e85593653ce5825bbed9e146cf1561fc6f5b88c88926e92fd67d4c5b9e62860e8d14a28c9b24d6f2f6b87e94679aec0799c912fd6ba4c538d326dae83aac479463ec9cc7c51926d77eb3c485251227fcb5f6149349268989835c94fd0697dce632176489ff2d83add2a20ebb07ed257634cf326d0755b5c24a7eb5d56cf40c5c858ab3f4f32725f9e70b8f87ec6434963490fd42e731f1e62244b5f73948ade2e11f94a4af32520c31a513499293b214912164dd26a4a76678cadc226939097247e7215679c7e5224c43a9c9dade331b0b79288d22652c187829d231b24216f4945e4a4b496ae636fb25a162f3a489194c7c2dd1b878cb4197612e53c6c43a8c61a3c9da5ab716e2c50ecb48c65fe1ac61a9d0b2a63fe16244712e51a1650b2c50a2949534cec55848adc854a87f1768f0d244bfe2e3cc952e66a2c4c395cb494a7230446ae5562e5631f256cb83acc0f359d2459ca63e30c45d298fbf458976c11fecb538c12943baaca31fa1dd82a70a7929fafb6792942c94bcc20d4a5194ecf0ae85aacc35f843e4a21e8990bec97a5225f3d14659a268e5d92106d60ca61f135b92f2acc305ba56b22dd732d05fb0cb744879a3c79add732517e2cc7b2fc60a9d5625f254dc50946bf14243d22a7618a72249109129e6e6d0cb9b8f343d554493d0f76d55522955bca60f03))
(br 107
(br 99
(k 7 10 0xcb09f9588fa6e4a12b9aa4a935c88ba7c9911f4cad444a9632fd12f498cb91827d972398891294538e2992e64b050a527e563c8948ab3ca5438a664a29458996321194bcf6495e69925e4aa3292a3e9317e8f8f312679bf6568ca7d7311132588ae5d837a3c9b2ce2e2cca52c5e62546f14a4a90abf071469631f5580f7495c8838c9a492a328506326af35cb2d3f07)
(br 89
(k 8 12 0x1490b79fa929523e142bf9fc9495a4a2363eb927e4ad3f8d85bcdc1127f235e62256f3f8985bcc4172a34fc962f0511b5b91b798798895b9195593f1b0b92be895b96528349445e7139f93513f4693f8ecec338888fe8d2229f9f89aa349f8dbce3e256929fc8ccfc69a7e46c7c92a3e9aa7e95a7e2efd13f469355248fa7f1958824b4b439fc47d2d329be2e26b1f1a4a515f3f92d8fa7e8d25ab1798850aebf08558c7d565252d2927f2fc5f8fe13c7f4acfd6e13f3ba22659ac8b8cb9592d28485173119f9fc659314b52546892a14cb9a9311724aa932d4956f4713f8b91b9ac7d3f0727a41e9229242ac6324983264a27f1146e328555919232a38b885254b90895289329d0b19095a4a22324b949c956f0f)
(k 9 13 0x3891325f0544adc44d6e465254c8fd4950550afc658ab2fc3fa7e5fade261372f4fcb70b23487b4cafe2226cbb25ebf1394469292ade1e136222f33da943f4f621d3243d264459ebb05dcbd323f511439e64459eb50bf4c9e643d114991167ae656950a4a6c214e319069a4a256e07188c645399ea15a8cf0fe3f59e41cb737d4c6796f2f20a3ce4a9aa35723f4a520ab12d45d8a15acc411a7d26c7e936a15dc950226d070aba4ad44ac9b9289b889497e8ab83aec8391126c88c1e4a1a72fa4adc23c995d90755855bf5460ef254456eb94ac5c2fc5fa94b5a489f8f3494aa4a24f2b5c84491324b174aadc47d494a89fd248ba9d42b505252b1195949494958f8224f7470f39f84cd1da72189afc47c939794757c99132b58885ac45e69a89ac7d2b16b190ee8fc962eb97e87ed24938f332e6a293117eae4a49414b413f3ecadfb495cc4c5b879a26bf50923273175ccc42644ca857e2e24e5497ecac27597355cc960a2247ea8441542b122250ad4658f63f4e62fc32e0b5f3188d79ae444828d232d4452a10b19588a15a8a15592d29ab522296a930513a1dcae3fa3f255cc5c5f9622c51223ebf2928fad52a6591f13a96a3e7707f25c83a693acb5ccd60e9f)))
(br 101
(br 131
(k 8 14 0x79a5ebf11b465fe122ff6196eb32564bd35798bf6185552b2927a3cd731125e5d9e7255bc0c5a976232837f9e64d519589191b492973715244897679a556ec725e618a99665bca43daa697cc4979fe798b73cd252a0c3959e7273f5423fcf3095489e6b75caf497a62445315e8a3a5e9995f4be5b131fb1f12f899fa2849588c9c8fa9ac725a8face9244497c94598635d9251664e60b5f5ca343188344e5e059509734d79a6c619e62860a30c416b2284b9a6bccf23ce2647cc7270b3a9a9a12a50d2482a9ab9a3bf65617b1f23f2d0b92dcbb97c94167455c859cf52a49c4ccbe4b118188d93a46d668917a5987e8c6b38da544e9322ecb34a8a5acd13250472fc4ea0ece9882fc8331a763e46c37906af9e71f59ae48da668f91f59c666a9f)
(k 9 16 0x2e53f1312a4653f210f327e4a51d1d7dc0c7d8fb908aa9e49926e892e4489768ebec255224f9772581cbc3ce263ce0609f3cd7b1317afb13e0aba64955dc950e5bc0e5e21c49606b70a18197ac3206264b98283dccc1fb7995a434714244932a789a329f93afc5c849d3e0ff354cae60a2dd3709f5c8b913e895bcbe0648d117d85893f273ee32c70bd9182e5e7030a12e5e6bd5f903464b32c458a4d8e0a1224b95f8b946646445e6fd24e7ea46638c73cd7e0b67ea4ac75cc0d3f1f2420b344cf63a2cc58a7c4a57a4fa92950aac0e5290a92a117a2652a4ad612fe6a0f34fcd5fab98f91b0955bc8420a8da3ec12fd121125ccef1b5c8b749d1b47e422ec93afcb995a7c2e4899a9377e848a9d862251f1492e68f2b4f96eb314e4f87dadd32c709524ea1a48aba1cf3415125c8a327ca126e93a9d862e449cc6bf4c9434dd6f03928b7162a72845c97617220d7e53cacbb4c8912ed6e9523e2a727186a79584394f551731f9aa7c4d50e47d2b5393b5b8b120c5b90e919bacc8f8915383291c9dc7ca75885dbed1f17616e95ae8bb29caa594c895d551f4fb1e32ff))
(br 125
(br 92
(k 8 12 0x24c50a221bd3549b3c265fe2657e4459e23c4c89347b3c3490f136c949ade2e9514e5057e03d9b66a8891f45d477ea9d9e4b487c4445c956486d87c956f03051e3e4ed1e54c92d1d4f075584d56249a5c5586749a9e2e0ab9ac1c47c942c51f197f8494ff173fc24e4b0f5bacc7e83dc457e44445d36fd678255232d4456ebd19e22f034c9195b88fc648f89b8197b177e88ca4aff12d3497a81c5e0e1eca3adc264d214f3f3db3e22c7)
(k 9 14 0x24dfeb716e5889fc66231711733c5916e619e49992890a4b0f30c4956e47447663477eb3d130320e2448920699928b12471f0cf958659c8cf16a929c67f118cb1cbd08ca15565b903156bb1237eaf41539ca4e2e4c606b73c8475facf1398b91747606b744903206b72f44fe4a5e90f4fe06bb4ca546486196e9d29429cb76087fa2f1f20f3b48ce45b88f1c52228a81c5d3b46b264a20e41dfe8115654d6e59047bfe4a8396e6924a8d93d4e4498ff255b88f95c7f83b252a43d1722e7fc9421dfe8bc6c30e6b0720e325498bbf48388f153929fe2e45d1b475fe2372128e8bc961eb74489f93f47c5c539770718658853cfe229dc3c9590658883aee5a24cb19dbfc4e62e9d91b4991d558a721c9d93f4e62e8f12241a15631f8cacc4c99214f032ccc90b35ba0e3251d81cc5122071d08ec0d215b9332f41ca392b2ee5e8ebf45596e33c959e693114a8879769d2949514a2dcab4a9e416e9d29c81966a5258ff21cb7206c31035390352b3cce890c725e93c0e3a157038791131c678712565f035da645985596f034c85594618d6f034e88733cab1272dc7f83cec4e96651c7c5599e4ed2f5bc0d2ac9928b3089528bb4cb1c3d99e2ed565b92f4eccf2dd1223e6794f2b2ec8ea5f314ca5632bf2d24745997a4a96b11ac883a544296a8919e40d7e2ecbf4a96a9998861867c0d7e59a246792123b035f90729d7699928cf41c3fd663fc88af57e44507618c10bf979865ac459f2b04bd9e9b88a4b0f19e838cf1570745cfe45d3645dfabba488893219f2b5f8cf45d769511b8791b7f8fd28e2e29cbb83ace32a1))
(br 95
(br 140
(k 7 13 0x4961e0874ccbc7e8634cbfccf95a544391d559076190b20ec321eb744acc0e6951fe85a254a47c5dc1c47d06ff1770b4cb1c4fd2a43d079a830ca397a56ff12b97bf43e92b4d487cbd1285a485b9332f0b91069997a56ff10a9ac1e5a132ff29243d339ac1c8e8b997bf63e4949792f8fbf49fc1d4221499b1c4c8b5215425c9534acae229f)
(k 9 15 0x222993243a850bf65687992bd0999081ee7eb93257b0b23a85a1ea38951fabd2a70393aaca3852bf656524a490b52512a512ac9598c91114a8b29fd434913a4bae57af312a2549689292934c3e9289598f3131b2b24968f398ae57a0c659a241dd4e2ccff0f08b26e66c981adc274f26485ecbc90c95321fa47cf3889e49092f42e62990b792b252a41481a0b2f059a168e4bd3240d4982c94a492f819478fbf4ab96ef344851d827ea0a79a2498a4a29b31495fa4d9a685a42991366994728f2729a449772f7ed254249c50a22fd24a88a5e4bdfa54d2f9392f5bc0c4c96e7992747e221163ccc5fabd5ca7c949929a89aa7d3218e4fa64c9428991329f5e8c930d0327c2de5e619354f8993249aa7d0b3144888d645b9562ccab409132910a96b244f8bd17a798a52f65e2153f1f969272dc9aa14fd9489f1e6234925e4f8f31024ca7c96b250a1fa4f9e49590b4fa6442e5ac95ecc52a4a498a524f5314a67ebd22230d5594a630309f4c911ac8f326cfd94cac798f3819662cd5643cfd2cd863fc7b30c93c3c3fbcd7a25f1149c89bf53f4950896a6482a5a888b0c7e6a9f10b3cc9f88b1c4456e0c98fcd5114fc0c9a91f08b2760b13988a3c7c326c30b9687b42cf30ea42cfa3ca7e22bd5c899324a1041976a597864d4d56050a065e9b4d5e61724abccc95b90f3ccc961c0c508b73481a5e6b726ac3448a98d29564acc4d9322ecf3528215929555b1c649354c8799e49909a95d0a34b252a166850ca95c0c324b3818b33250b354489d1e64d47f0323e695c92f49c4a966fd50a7e4b07))
(br 92
(k 9 13 0x1fa7724a8888f969829b4662e25a3f51992c5d669f1258785abf427e571106723d3f258ba9c92a5a8892520a892569227c27e3292a4c648931dd3f2d065464a5c953f118b84f9dc8f1fa888a5a7e4b1711e27cc94dcbc4164b0f8186488b799233f2621de4e9f09f262c94dcbd0f5eadc15717478ab1257987155a3e0611f1126a28e2e799dc4c52589919ad9e610c731ec6395a849595f96a6a4be4a2ae63034f9310989644fd24ef052227981fe92774453f2507f92a549ea8a192a3a565a9887f19279cc48793b79a3e4b0313644422e7e4e4ff2da18b2a0a91324f314e22d369f98af56e47c85cb4468d28f20a4d52e1bcff3cd1eb10f39a9fa858ff42d4ebd0fe1827d21e712449ca1e8d5383eac4368ee8d47aac879112f549828969bc7f4a8a3a7677223530879e73f8893b81a3443d3a5392a6992adc95a629689111147a356a4c4a3a168bcb49fa5696c452a4b48bcc43fada7ecae0a176f30f39fa574d0b9d467ea5c5d5303f91b115bd1e4a45cf30c64962e829e6691e63ce3e11e7da49dc255fabd9aa7d6625a970f69b0979a91182ac496897c960650c79a3e222169b20e3e9912d4450348859a07256492579adc3988f7991f0f3a5cc4838188f06f20d1f494651f34a7c50e2218c838f89b0f64d9069f98af58f07)
(k 9 15 0x1352932d1872925a27cbd2063e166220b7a99665227cb73491254c85a572d648449925709aa165a88a7c3249f9a84fcb56e69a4a542267a1567993e30c9f95c4426d3f2da488d1fac394a8430c7ea7d024145e902959c8b71428d30e522549130c415029f448c342c8d27c9aa2485a065e90a9564cc427d020fe45dfa9f5085909f42a542ae3e27cc342cd4c11864fa067212a48aac8d122c307fd451a3f586a19489f14e4fcd4b7348fd08d53b0c27e37c5dfa29641d266a9f1294ee0643c54d474f9be92b7448b726c9a8ca9f1474d53e8509b408c327c4fa166a9122e2dc9da3d464fa344fa561a53b47a55932510f92832adcc327ea9a7cee42c6b21646d1a2733f6193ea74293522e6516e12f174fa54d242d4921eb726a20d0fa4b0c1a4859a8692151f8ba7d1214a9a9a429c8323e9f43e9229c8343c1bd4e41a7c8793e899aa15624fc9fbfc30e7e29dfe912ed0f1490b28fa173f42a7d4319)))))))
(br 103
(br 119
(br 126
(k 8 14 0xb529cb913944a32535ea9918a27e1a8ca9440e7a8691f8c90d465eab12727a89b2e66227e1abd172c91499a853a6a8925458ae4c590921524c98d8998cbfca4a8628c589aea78f92516e62b5e36304609327a94ad78cca4a4822d2244b1453ae60617b319187131481a264b050c594894a9d0d26a4e57a94a5427cc2b91498294ac53b8c51768299232653251630d04cd16699a60a2965227d93494489caf490a6b1f23f250b12f6730d0c9192b9978c916c22582d34fd2536176535aea52c46bca63223290ac4bd3246193e28ca73a8b4a34a4a7d1224659224a72e563351922ddaf297ac5c17aa73c89b2fd3240c4caec4aa06b7132b5448948bf4ca54348a324d2a2c6675d9373256e1ac9f8a329e87035fa264a1325296a7116a2c94536a242d4b79d93f818b58fa56331d)
(br 96
(k 8 13 0x294bd96a4b1723292892a8c2c5aea7256224b75d8589133529446c95af1994c0c958a19c91f5d99222e5da84c59484ae52672ec5b97ec992861cac2849594aee32ff13e2c5ae044b4d3f358bc349895786a3230c51d5c4d94737132b71464dc5c50841cd63e47dea3d57aa79c919136b71314dc5d762541169526d6f311174dbd5930b161256c526731139458a761a66f591829d3e6b93330e7327868c524661a6ef509b9cc34ab881325ea26d7b318b88113f6909f29d122466950ce450ca44f93a52b264b05)
(br 91
(k 8 14 0x49a5b1d11d49c5c6b8bd272b18b89945c46d121124dc6d329309d29512588934ccec5391b4caf63b0d095948b9256721f65acf525649258b9298c925464349295e99224e4a8ca563aff0c599a3a4ce4a4c5251131d2c4a49497acbc5251243537338b89b058d25124953685172bd22e4a489929252d65e484a3d252958bd647050c594a3a1471d86823286a5cbf9994c739d8c5224c91124aa64324b92fd16398bb3245da944aa64a604ab2499aa9650d4dccc465465c98a464a6cc50d4dc5e5a0c92663a94cc44753229c4ca6e730d0f64cc98c5ce6b95e858c645194e8bca49c993237ac2c29e321173f928a724294b152f1ae2263a64c9476254bf29d250de45932538c95fc844354e3253d1dd2a57c29ec2af9bd1228c57464d8512254b22661a8b5fc76862865f94753849c952f4492f193254ac75f703)
(k 9 15 0x224509232931434c9d82905629a44e90d1a44abfc45dff292728ba1b0550aec469392250540ad45a85963a894644fd577f91d246072961a944e96ac911f14b2d8c8772fd292e41dc3ba84892aebf8ecc490bd6062943252396ae45ecc430d1f9ac645645ccd6aa2e45eb0e722e4b564bd61647461c5c5d97e2fc53a24b2cfc8b17e9d8ec345a94e2323b912b523244aeca70a74eacabf8e89fa9c4198e6baec19eae53afe530308ea848ea256a20c44a8576247035391914281c757eff92a64948f58c91f908bd0998caee5a1ea6945c7aca44b6c24855798917a49ea898283b0f54c96a8324e4f63abf81869c5ca3a62628c37a84b4d361a24f593886dce2f0511217a959ea32ff2ae8b8f54584d8755ec5cc396c2e720d24cc74489768c91f1765fa863aff26a2fcbb35e522648b1765fa763b0310217f4734a72297274dc2fe5f4744a530592a8c1928ea4e2e1627b0b92f4b19c99c2e67216b35264b18c9d42e57a2fc95314b91725a963199a8bd2fcb194a444f512264b52f52a50c5a97e99495431d1722957ec97f84d90c8e85ca5c9b6494c4d8a5172bd539cc4d8b5464b929864aaab939a648c96a5f9396285ac75420754dce45fa7b295ea8e1622eb1136bd2ae918b10993b936bd8ba7c2d4b99a962d7050a8d32093aba656a2144da72a158812a7324cee5f936995ec761b1b))))
(br 107
(br 129
(k 9 15 0x4a4fb1318ba4629e52f50be3888b53c642d4a78ca0a112a70c91769998a563b432624a58a45dea1f72306d53ca5178c82de3b313d50d26b19106948958eccc86a6a3149594894cae0a4ac8914b198ea9eae29c53c65050e23ed2a2254f1da1b042d43491aa78f84cad444a9632828a70772fd32951325296b198e8a33ec94bd48e91a3d4b54c87152c662efd292254828b19aae656284b99e8770f2654ac7e89929d6e1735138cfc5c94e328952e5495fc9e1a13e91264b10e241a6a58a942c6522c67a4a53d45ad6331113f86a561731f17e17f355ccc44193f5fc35322c446895cd53eb92dc13e8ec7d06bf9984fa528ec7c4d51d9fc356af30a32dc9f4089384aafd6f112a262c14d211b35048d1e5550c744894a27c4f95543118c85ba945b99c8b17e2556e9d08ca8d1a52b040ab19314d223d4a146bb3051aa117623ca35a8f55b85b9a57e81949191eafd23451ad48c84acd5eabb04aca5ea3badc5949f888a11c63a1fcb794afd3223c1ecda45a9c45cee8ca749597e990f64f96349ecb1109d9fc15721eaa3146b50959ed3eb90773d52ab708e8e6b74e94a20495519273f4a34fafd9325)
(k 9 15 0xa54a45ccee36fd0c910a4e89d34ae64b051422ddea4bd655cc449da3e24b290bf4c9f71d878a714e4cbd443c9fc9ecb252863f6923267afb24a5397e3ec7aa65761ed7204d3ccf6635acae22950bf2e66a4663a13d132f35ccd42d52a4d5732b4645f9732526a1e53f4c935609461833393a46f5888609e6b94c42d646f52567a97e6087d6493549c9d5cc960a9f11d98a3212f4da568109593681a4a7f119289b4b4446a3230ab2c65a889cc5b91d608c94764a88a4df6224b73045b84fd244faa2c94dc9418ac149cae0a13549d244d9724a58b1f149498c947d3725089529339d8b588844b04b94fc65fa0815194e4f962c10b76484fb260b2510f518c94a464913055bcbc3066a11ab72ac4cad45391a9511a28d6a2a74955a0652fd2662d65e0c928ea2b53053e23ca30608f29ba4a0563117ac5c46cfda993e27e4616e6296a6979842c6c4da37171325abcd6227c27d0b1b133251325c98228c42c6d63170f62d4b94fbce6a45cb71179cb045250249cc53488513e3ba7573250b126e8913eb99685b936851de931b27e2c68e91a56f38288da4a60c9c4ca6c5aa4a99adc254304f32dd12690f35b9dd321dc41a26728ccec2656e0b7349328925582931365189c8a58cd5ca3608991329b79c7e3a2dc5b9e4348b73ca9407ba48e3514f4d2b5292538a327d2a5251952b0416a5fa7e769f85a96e773d47992741afe8e266bf1614a8bf2ccfeca24a2fcea5917e950778e9c6a2991322dd4e17e9929eca4acf611e3d9f449cf6952642fe4e9aa32754fae44e549479064e48bd253620c7d2e4419727f08399c644194e9b4fac6230d))
(br 125
(br 136
(k 9 13 0x2647b1932f117a49174597ab104c9c443d0f1921eb78192f5e861d1e1a2ecc91924850d8ed0c87a566492b474bb2cac99998c8e89ad0e8e649cc4396f034aafc256793d8fd3485e9e4699e8699a46392a99929392571712b3890324d6f478688ba46959e4919229c9235b9a6690931cd2a20d2b5ea65ea122b121a770b19f8b18ba2c3d9038ea544c841a3c7b58b1e32a727a5453da28bf11663a664a4850d2f4c77a84761abf28e8baec8eb1c7aac4fe4344caf51731d3647487c0c4394f0d0b59795161963170998e847cfd8658b1e3245c3b94e8bc3486af5a6a10a73a8a3a2d3a4ac99b1c5458f3f43c968c79293595d1cf609a3d464a8f354e87aa749b3aa2ca88f54d53a26c7aadcea952565f89aa752e5b8974d84ea5cb77aaf65e2dc8b07a9ee8f0d28f0307b2dcca47dea47d36c7b2886a1426d7a45c41a5c3da9d1614c41c658f3512e4cd3f63853cfc3d96f4745bd562b9)
(k 8 15 0x32411f4ccd52a63c6447e4a28ea77ea5e5bc0c162b7a3c349285394d3256f211422dd355caf6362545096ec78cbfc8c9391368cb049cbf58a182c512b8dc348cbf47ebd562464a12929ca32c50136bb92d45424649b0e629b1d721d5ea9905bb165a2ddea2dc8f8cac69a136c11371b1361eb4d5cadcfd5e844d6c5ca5e2358658a3c5c9766184697ab98d856d26b997a64619624488d2c57229c53972b17abf66a4945b9ea274ab26e4a24cab11a6397a9b7eae5931704c9131b86895b04c78f861a64294958cb04a3bf4878954f50da3ade062644cc6cfd071266370d5e85282665f255b94f032f4a1a8f0d12f69a5a8f91b21ab73f57a324a19faa706397ade06955f895464819518b8a56391922e45cc75dd44d34cc9434e1a5ec6c495198b8954944ac66060fe4da64a586895a7b595eb05431d))
(br 122
(br 136
(k 8 15 0xa384fc64d34392e9398e50d1934cee25e4fad48bb0cb147cac31cb11329f938b12664a9069f8c89fa66162f5a71f05ab1e4e4346397c9793e7724e5462e8f958931261dc8f4fad44f87ea7d0627d1e20c7ea4cd33ba663eb921618ec94ae5e4acb293f25879193244f9f463c945893f4f8609a6b918269af4ee998f8b114591a7c4f92358cae2e9b01627586a2cbd1a69f9389113533a7e2e22f274861e1d49507558af4419224e4eac701e506428fd820f33951c41cfcd34c89fc8c8c9fa9334cce12641d8c9ab4d1e9f8f8a39ec4cd238c87b4da7c20cc722e321ed36b109f8cb0c11ec14fb4e56a725e4345261b433243254656e660fa50d6da69f938a189f69d1c5eb263e28661c849e8a38fa8661af61ebf)
(k 9 13 0x496565f89916a296a3a454efd11a5d993258fc0c0b792a6ca7878a71fa9292528efd53c7e060a75897ac126e27e3e4d847a7d4efd86c8c464bd3244d84da7d4f351364654f4d608c12dc8f2329b9789b29d354a4c9928911624d52948848e6a94a6d93371194856214f590994f8bb58ae66a94823ea335051d466a2f6529b64c7dfb1710623e8ba5d722f5362530313f355f82f4c98ba6cbf0a75e8a72f61b3951899091a6c5c9485aca57a40d92bf0bd9ca9d6e40c4650d4d94eb123e45d3613e995f91f13f0f4e54f3505bcc5364c54e23e9b29e72bd17a8b97ec96090d28c9b93794894b262e9b08393a2e17b399ba9c22c9f9a9354c57a64864af652bf14e4e57a0ee5657e5ca644c841ae44fa6299b1a72a79a8a717b392ee524d4bf22e9b64c7dfb0b097afc93d0c5e88ba453922ec945cdd4613791a5e92891216c98ba6c5a864c0e4abf24a2f672a75b89bc8c9192b23cbf93ccc9bb0c27e1a2f6722f64626b572673995a9c2e4c981c944792b4d849cac859369f53c5d8305))
(br 98
(k 8 12 0x2571722f0b092982ff42e6a14660c3c60cae52951fac714a8789290687a957e4a458b0657031e6858a7273177e83cd1946bfc518ab28ca7609e70318279c2e6a4acc717e3b98e3cc8f28d6a3f441b054f0309151982245fb179489b14f03106c758c7c5a88da7245dfa750a385a0c1dd86f3528a743d2b26e8fc2c9ca1e23cc195c5c619164acb530eb2f358829d82830ee45d362250b41ce44e5830f24a284a529cb160cac22445a6c92986779b9494b5255f9472c4c395bce0b0d)
(br 95
(k 9 14 0x3bc7d330b9aa528ea22951fa25a8fcd61621f6747d2b88a7c85885b066a494950b73f5124aa9652132950953a94aa70b5294e22254e1bca53fca74abf4133437f88f28439a548952c942ba44c94a711695a1ade3a30c508b21cc834ac742d4a71425aa2c5a94e958ed0c2d45aa2c958e83e8d75723d3e23d872b88c0c49d377e91b0a8a663efd9a8b91277ea7d7a13785a64c328e3c9475c9595a9476193f4dc4dcfe5bcec7e96f474caf4294f249461a95125c9674dc7b15926e3e9f0b3af4779bc2ca3a6ec34ccd5e624a285e6609a429d3e509479689394ec13ccb781892c3d1ba4a240ea858d89f608bd27de61d56eb98288ca84608b73054e791825b916618b75a881adcc1538b1a94b792a2481877137579985666f0b26e9b8d83bcdde60be891513b9fc9b929572e628c8ba1c0cbd5ba663a0994ea3613226485538955bd9e171d079529424c9254e89549549438995bbccafa7a21ca7a8cac99aae1a69f9583ba663a0c14f8d3492e421c777e9369979c7c55c8f99a764ed49b988ca8453a4a1d52a99143539e63a1324f8a73d82ca65875195c9c618b530ca709f93d24d23c8a1a0cc31fc2cbf4519e6b74c8418f743257330f6f35cd1e230d)
(k 8 12 0x4ac4963e9f23e49c5c4d94e1dc5da6c0b7574f8ee838fc2c8fa5642c9f3b8774dbcc29d6e26de63f66a20c6392b45bcd0ab11173b895a154e48d174d89b5b841a468ba6dfa47c4acee48c4bcd5373379af41d54e4f8b723685a1f4326a79a165bcdcee21687d0c459068787722de7374d85391f1b28ef30a39dca73d89d4fb06570528e4188f4f8939ec41a9c5d9e69ba184fc643ccd28588f132f34f9dc20c854ca6e3e0ee53d1c4b9064f51e1d48334d4e6911e4189d8c87b23cc63f9174da7c4d66634e2e53ac65711)))))))
(br 133
(br 119
(br 91
(br 122
(k 7 11 0x18b3918b2314191c344151229b1b4c84cc6c8dc5d93310c52e4a08aea2cc39ca260a0bfae964a3a725dc34164eb4d0753587586d05320ad3ad0450512bca64c30ea44c5d932d025f79ab95a5f964ea12f2b4b32cd3563190da5e88930ca71124a8b2999c859314a70da8914e4ca557612eb314552c858ba6c9514b4fcb230d7e4aa659329)
(k 9 16 0x2c490b249dc749c982192b342ca443e52207450ea4850b2d64853133038e9214bc45d673b107909032d14b58d3629e870382cc443cc9306520ea1dd3b2f6661163bd953241c898bb265a204c910b292729dc5c53a643c99226cbf1dd32bd8e93b1262d676c902ec931ae72b58eaf4287032f54f299ea5450d923267a1933b2869919240d33551033a88b2d4c99dcf63a26e1de871d0ef2102cce62e8ea435582822ceac920a9c8215553aa2d924cd0c26c3aa2d1764905555325910544838a4d92b396ab49d8b1126c93a840cea8ba28164ea4aa6415a2c92a75998954c83ad544c5123aa562ec913e245364c8758baf65a1642668bcc53abd13fa1822e076b4fe6240eab2182ae424227d2b2d529455545390a6093295948a5162263035384990ab159994b908558ab69a0aba652a6b2ae9dacc29cb33284c9625908558acd5b4d8ec649da0608b9a6b2a5968c12ed0f11a165465daab2d11640c935393927287a15873d948531cc50c56ccc52b0c5853948a8cef2d25a94961988892b53989a4c2264294848902772fc8998c0e0ac5096d0c4dc6cea07756a648923234a061e46917656a665b595289cc5c2992645d673b40d624c42b49d81a0f2114b51d57449321d49927cad5ccb415b5c95a7531455e2e61a265b3982882a2e2249b4c89949d5c2fd33032322fd3224c4bab44b8deb39ccee3a12a4d89b5a94f3908553ae45c8bb268b94ea657b0d))
(k 9 15 0x23a8923a23f1d56a648395562ca42ee522cc59ab4a1a6a3b191728c8675183d906a18391f13ef56091725d5a11229d179c99c9ca329f25255c912329c8869f8bc1c7aa7247c94bd636a31194388911739a0941475214644391b49ce62ead0c59489d9358fce61a14e858c821e33357ab05660f707090a328b438533d5033dab58eb127a4f6525c8b95f8952848dbd48b9625391722f2d5dce45fae5461224fae453858ace2f390a15f9768b8bb4e54f29838a127c4390d3d62eb310d3d67294a9d8214e9513986a6c17c8396a5298a1b0727247e6a45e6294bd43b8bb4d87b2ee0ec72524a65e8dafd32bd0975c896a54b914b8bbd60e4c4f52558212d4dae4173332d5370712d3d8909ea754d81d65a7ad0d16ad6387a8e227d0b072627ab042430520e8dcb5727aa644588b264458f54cd0c7d3dab57e0a9aae6f44926971eb1712d262f58bc1c4f926828933d62ead0de45d2a25a98c5d3ec159b247a82fe6305162f5508771293bb1413e48cb4ee51ccebf1122ecee25277628f553ce546464505ea2863a90882a948118e990ee63b265b4304498b052c54247519ab9ea4144f8ee63a1a993247a98a8196ce55a0a728d8b290832ce6b1921a5153925e1be7f218284cd5652a1252bd28a4e4c928c5fa6652f509f2ec2254a5ea0d4227d6620a64a1445b1d5a244ad14a4ea0c569328b0ce9f05f19d3294a8d7f2d83845d128ca7c868c996a32ad232448bd43a8486a621325ecc50d9194d2067acd63217b3d94a9d82c3))
(br 95
(k 9 16 0xa794a9412d569fa88b244b5324b5119fbcd8e49c4c89979c7e422dc13b472dcf398a64c90fd4464e444889e7419f888c9c79c7e42b95ec4c4458630c4492a59d1f1e7115ca7e6a1314a52d44666ab09994a22f325a1732d99b258e18e4593eb91731109f79c7ca116e5293ea714a4c869648b9638992e434add163245c9a53e0f35560a9918e4fa95422e464cf6233311234a2229d42c3908c909194894a553264cc494a844e896899989436527e6620c9f53ae57b0720628699ae89b887a1c0ca1b1c81a9c2266ab552852c842b445d76862d4a78785ad366f035b883a7c52acc14e9f9ac449bc0d87191358392909993a3294c0d6e13e4bd0729d33350999ba5f0361861acc5b89bca5fa20a94a8cb2a645693626494a2cc3519d65f031564fa227e95ac76489a8a788ae49785b94e612369d9887ea5f6523e8da9c97a369d9a8a1a3e47e6a9d88a643e844ceb114589aa63654cb244c8992d5224cc9964ca57af504197333838a0a6448851a27472c9135693b40d1222c9127c4f94755516755cc1427e66099a2d724cab64e26475a3c4428d4e46e6f1d5b91104fa6622a720a888a74cc1c449424295a25a7725a8b41c458f53bc6d3337618c31e42d56e529868913e16a9f88ae488911558f62b32d27e96c460e285034b66e2049f1dc2560e4b8ee4f0774dcb9aca4444973418fa65e60b25b922419651e53f23f517991b14a88a0c3ca7d4e1653a9907e96f55488a33f49ac445184ed2d07074f83d96f33151888a77ea0ca094ea3a384eccc9979ae57b0d)
(br 131
(k 9 16 0x17ab321a5e85c97b2f47e2e0ff45ab445ae50d03ba6572bd08fac58a2c4bd32573176988b9fec5618f5088d45922c4bd135254f5a8895aab262f1f13561bfd669711130cee2228b5c8776284fc7f3bcb496ae428cde25437a2c799867711630cef2f96b14315024a856a64c9256623149594bd62e18658a0a0991325f829dd5a415721a7057a8b988cfe1a12d4f5927984dc5c8b3a88b9644cc34feb95e8c925a4357a4a5ea7f0de7fb0d66b70434deb1295660414ce6f59b0d42166b713220d66c37a861acc30d0e4c85f55c36224e455aec4c9723fa0d7a4d49ad1c19e2f390aaca53959af63e0b190a6a949214d622b3172bd7fa9c2b5164d8c50913fcbead558c92ec648b162972b529c2f462adcab488ff1fe971feab5d82ed2e4dae593332987ab2422e4c97e7eb70b73faec2443fab56e2e57a8b15a4c4a10dec59faae262c429d4a21562c50b9588b93156e23ec555ce455aec414994456e16e55a3e8897ca7589117fab44855a2652145d72c93984895aab06753ac448adca8a7e08598aaa7a9fe2ec95982f5162b4fe142c5558254a155b14234c94a8c552942b337cfc4595a62cbde626eb30ab7f8ff1fe45aacbead15622433a1491379fea761b1c418c350837b0c835384725c17ca7398a1445e6c71564454e2150d41b0d5a44c1ea50a6e667328a869218288faee6a4ccb588bcc3b96aa320d724b45297a64a5458935414ee192613f8b1414deb909533ad4c31625e86f5b88bac50502ca323b33aac4e879225199fa0d0a26ab126305272bd60a9d669f)
(k 9 15 0x2f44b5054fc5c09f35af4446c2b39fa5e04fd560abd0599786b0de774fcb62eb715a13ead44490bf592444fd5e93345c991bd2f11735a7d6e20a6f27de6c714e2b44daf44fbcd8e2b42b6824c9dc8b8ee9f22e9b105568ea4fa9d6e30c15617d62ad186b7091348f25c91258bce7ec714e1e69d2c4799bd6e2dcfd17af33f85cc6c9a95996bccaba5b134fc5c55d827e9592e5e62b58e46ca3112c110a5186560972bd53c7d670d058acc2cd62a78782161e56982b37f98e31d1714d87c0c21f4d81a9c24d5a2b5fe08553ca61eb35b837959588599399ba4c7782adc5696e79b1e1a10a22eb1415264b65eb715a214935b9e697b1e264a44a54ea50971467e982a759853ab58eb18fb148b91b5991b07955eb64c6367ec5d131660a8ae66afd8bc7d3e30c266627ea369f0fd30511868fd305479a8a33047e9824caed7b1f1824d51b44562182b36189cb048fc457b0f5384de5303262466070f19281a5e4c61f1721a4b5290ad27cbdaacbe2f13069c364e2f488c3489a6f179f85ecc61ea72261a69f5384a69a7f2b498b244651396a629f8b88b92a234bd53cc61eb35b91314f1f0a75e85ea9cb13a8949631f5d8a744d3e22e4a4b58fa6c45e3eb364bf429d8623eb3222a75889facc9793f1311755c7d92ad0254df3f09f4dcbe2645c618df3f59add8ef5))))
(br 98
(br 130
(br 97
(k 8 12 0x43c1375ba2566ff2065fa1e112b78bbd44d6b29c8f5284cb9084ad4ecb59c1c5f8a19c808b50ce51f07142bf34822c779b966b70ad99afc56deb0744c342dcfd41d222b3073f4cb958fd41cb75d8cb23cb72c4d39c82dc6d1dd123cd2ca4a72ac96414e8b9fe9234e72b1568244a19c92f28ccb0ef072dd1321107ac92f3f69317ad9071465ba0e14f2b41cf228c81a951214f2b1dcbf41d43250a52c4a195bf422546588a750ce652ef)
(br 88
(k 8 12 0xb712ba4a52d7024e27175b8b5272a4c5dae8112145c4e62f13065ce64f0d24265c1d6e8b2261ea6f879fe838f541c839eb0f3fd4e20e8915b0d22683ce62eb31e665895bcc32e4e8bce61a3cc4e5fa1167f23de72b0cb9c92fa4ab626226b712697b2dea0698b8a132e673914f2983b1c48ed20fd499ea65a2465ae6822b45b8a322d96fd14e32e9a7eae64213324d127aadc95b2c4be4253a2e2dccb34e66ada48a10a397a465bb2c4364e112b71a6ad8b8cb4ce5689a4e7218e6596f330fd6392324d964e56e8b0c1959ea83a9e52ef)
(k 9 13 0xa0a2e92a2448ca3c965e4ccf634d2453a4b2912529e53070bf21ac7998b335c525032ccd2bf0bf1e4f646b1e4af318e2b4a7878695f85997e53c3dea0b353c3c93a8ebf15a79b1e264fd27226c710f3c9723cd2534c345190f56840d051f176b87b13b3ccff639398ba3431d0d3c9724cd028bbd41eca786a2e63a845398e4cc47c961a11f5914e29cfe47ce62e6983aac19649c34f22cc49bbd122e4569e44984d9bdea3bd96892e8779e48921a899df2d528c73bc22ed73b996779e4659de568ef5d8cb24dae894089d58445d0d4e9dcb09961de913b9eab9228931125cbd456b2c999137a852502d744d27171295f936275964a4a3a2c459264da06270320e15a4dbd493898227493cab596c7056d1d1628d477a93320699a2cbb12244a8cee25c99a759644d26ef978499ead741c83a5ecb13f9392720f391965fd1c89b5d160a35fd1d333bc342b5961973383b1c43536a183c912ad658a72d5256b93f25a94d7c5a8df2f89c0c9193989a821e449a264a1271348d4e2746f206a39268b29e520893ba94225769d12d4891232cf2ad99bbcf61ea65c1c43dea0f553a4b0f90acc2ccee27313498b97ac5c7a8f532e0e32cf589b1c4a5ea1127aca62632cb32e427e87a5e7925e594d9132992c0c91899cc487a27414951222c49c5d33262a75c8a31237aa9e7224c7a9bc3c9392ca2c498f2a794bbd1ab7)))
(br 121
(k 8 13 0x86a0e6920e7b13ac322e638d717261c1e6a8d0ff40c6bc5e3e8988b98245d428d07fb1d0345d1a3da060e20489892c0d17839a48b805940d355183c96068d5b8b3047a85024948132d66204b7102bf81c1d87292268682fcd781c7d0717e3dc366607723e1b5914947ca41ff1f41d1394a343f5af2f8b86b98e5f8f634d242fcf21ed1220eb335c35e92bf34cd423e8d4be2e41c839a56614307638458911ec6b37c1c5fb5e0729929391359bca411e35ca607252b220f2d5b844cd57f0d61a9463a2e47cd741c45dfe83acc839af0320ec79488bacd0344c16e5912946a062f0796917059d252d8badc1134140b5c50656524b99188f8bb1e1ab1)
(k 9 14 0x21a3f4f515b48c3494c3d660fea50feb17dadc434ee0fe47a944356e7eac566a7139538979781568142ca486902b116a4ba564b6721dc4cd5b55a05773547c1c7a89cc1e6a25a839fa86d645ba1e869fb49529074349cbf562142a528cb71422dca319cbb7a9472250a0ce58902a19cc1c6992b50a927abf652ef0b72ac81928b716eb9908c13ec43cbb2fd03254645dc1c2cd5b8c883accab40b0e6a106770d2bf11b190c75dc1c878b511aa78c9172ee0e14ebb77adc478ab3b853b2e0632c830858388da429aa9d9691598fd1fb171765394650c1ddec3948236ef969fa47d2192a6a8908d947a6c5cfb2831f968fd908b326b1731c8bbbc204695f8ada0c7e4b49034bf481b054e8b877206bf9288dafc30cbf7e9834717ebb033bf4c15388bbf5872b778c3186672aa5954d5564a91142bb83ca440d4e2cd0620ca75d8b723cc7ad8c318717304519831f9a848acc5d8cec709546c5c40e4a7e982a725659b0e53195283ed078b8a0c7c56c5d6647c5cc1d8f2d15a236fb18e599970727a9a9faef4491b32d073f573212061fa915998e0fd53ace562253d0fd61cadde0ef9e845cc359a16aa910a75995532d872b83ca45387ea447ea0c23ca7608a765cd56619653bf53563c6562ff)))
(br 88
(br 122
(k 9 17 0x3bc1027e97e0e11ec72dd5a43d6631d4e2430711e5390d56ccc5b92b7eca5de166ef1de5988f63ae431cb789851b5c9b23eb314747d66b983cb42928b10744d1e815b855947076b91346c478fe899df0705fad91f77bf5672964826d769913653b045096627d4e5cbf42660e29c3bd865da8495acdfb295ec5c5e91730d66186b311730d668f8390f07f9587f2363e23f3549e1ebd53847a27171731f41ca3a3ead94e0859aa4f4717a4fd367ea329ac7e2eb314e0f33383b2d3e52420cfb3509b2467da4c5c8fa4e1363fd262eb36b83da9c8f8fb3dae41333cc9d3e97b2c4ce923ed0611e8fc5d663ec599f65451e18c938fc5d725741fe674956b248b88f83a5ec3638618cb25d3231d920d68b3ed7249c3a9332324e9fa2d4e4fc44ca4c362e1948d53c9d6747172978b990cf429cd78b98e1926bc5d67295bc4441c5260f358b883acc8381f6224ae364d60f175990765a7c8996649d5a27d96c716a4c84fc6c59c1e2ed71214690720e60c5d1b9a859ae459b051b32e4ea722e1ae2624e6b5c8c9264896b827d2f5c9128b21a81a65962826f22d66227272932322c93acd4eb729245e6a18265c9d2fa08a720e65a148b94ead1075d96e274569068b65a6642efa388f29c32d165e81fd06cb4fc1c47a2626a4d551526228f2160e44c64c9d5a24c93a7d96c7042c860e2474925f215691730d820ad27d1627d3b2165bbe6632ca740cb316e5e8c359c1c4bd962160e4ae22c716663b5c18707106cb4286badc41a0e5b9aecb4cbbe5305)
(br 134
(k 9 15 0x14f0f18e5bacc43d6ecb19632c32af672ef11e5694e2dd0759949778b30fd599732b11f9c9824ca6c539665c859c7eb3075ec5c2d59659827d97330f232a9d5a16699cfc2dd6629d962e47f958b756d1d8e2b4a72e44acada3ace2e29c569722b54753adc8b8a72e43c8a732ab56e7f0ad3196e8f24e4d85c9973345d6e9f838a72643c8b632a1422e9f2cd4ea505b4fad5ae29c1d4654fb2c6393e53ae63f1102467f2468f88b5e2e16696c5e0e088a7e2eb332cc7197072568b86f27e4ed70ad6388bab4c122ea3598a344d27089d455b116b829e4ec714e4cb5d9629c524b959c5e0e7f0990de896b8996585262e65206a486f45a256641c264794f85945ab45992681a254e2cc4582da2d4ead14f075cadc29d179c828c8b22e89a4e72b7305125054922629e4e2926324e2f395692183bbe8e016d173744ca756936b7069ce53e49cb763b2c69927508a89a7390975b9a7498883c9069f658ab09b65a7c65add730705256f435684d95a93b0456996d39c8568d39cc5d2183bbe670513226f17ac89b2dcd330d17a4883a2c95a0e87b0c222b7a38a526cfd8fc5d6604dc4667072664f61eb708b15156a64fe2de0ec76589f31c41e662162eb75c93345c82a645a85ac466613275294b58fa6c4ce224c88f2256ab711f8b87d293174fb4daef3)
(br 140
(k 8 11 0x4fae4d719613d6ba7d4e43cd75c86591f4556c0c5c996c7129539f68bacc88996444fb6390745c29e2294c3d661fb291fa3ecfd5095721eb76593381c75dec318e4f4526aa525065dca48bcd56623ec723a20e8dc7e6ab37d89ea6aa708f29e0650e528b2524a56e439351232953acc9a91d4f535539329f11d4d63e57652c7658cb236839973525e608b38d99619745059c5c99b19a7398ec7c9a8bba288d8baa120e8dacccbaaca5deff)
(br 92
(k 9 13 0x3f4fb08f97b55485fa41e5a3ec77bf45e90a0de4faf6db079ac5c89a0e7ebcc166a78388da0e7577883ce477cf5fa17afb2cb079688d99647d3345dfaef059a5ca78dbec9085dc85f61a621567498bc1e6aff10735d039e8b72f47dbf429e0e6bcf50a16e63a2f130bd998b723ed32668fdb62f07a2895b5c6b83fd669729cd731e564dbec2ac63bfc479ae65a7e662ac5e98e59bfdf616645aac4798c9f1fe4f89f35c8f998558c6d38fdb62f079ac4479966264cb4f8283274fb5c93b1d5516e45da749898b732c45a6a22ca790845adccba4a24a4853d245bd0e42ad18e4f94e24c33a2d972b778ef2561a659d2469de642a725a2cc4e566ef1ae5386f59916d306f59ade931783823e2e4fadc5bb1c65935888852f44fb2e4214ed310a90adcbd16ec716e9fa4c1c83a829c92f2dc2b5a624d6f1719723a4856a0ec734c81881d0c6b42adc498de5b88b2753ecb90bbe6705)
(k 9 16 0x11b7f93513e853ce0eb309f799031659c9fa42acc83a7dfecb10379b5c658cb81823a855b9830f41cfd6491d23a28e3e2d5973910746ccb20e8da9e4229c64ace52850851d6ca5a9299abf5feef14727e0a7f8a49072951c7ea9d8620b5134c544d396a0a7e8d394d562e093a7e0a2d5e6c71e623a49cfd4fa9c2f5fa81ad5ff1f1867988d09f9ec9cd3252fd7f85e98f2924e7ec854982c1d962227fcf5f60d38bd545acf449d8e90a2e4ad1722e9ba4c15ae1ff2120e7e90720f557fca4619fa265297fc7428f079090745d139c895cbc95b2c6590e7f84e5172161c1e521173908599887b0e530725241d4748e66cba4c15dea114e05982c0cb35b83fcbc82a7d8e09f31d4e4cbfe3e08fbce5a8ec0c4f63e29cc952c44539173f89f292a76987f13fa4d04a4c5e27056b84f66721149968c30a14594e31d876590bfc9081929b4788f1fc8b1cd6e2dd3e34d474996c5c34e3e1e42ca1e664850320690a9c69b0c61b267b112664ce2e51c99b2e420d3908b70853fb4e2f4713608b4bc44cb5b842a428b69cce9305839171035b9036388ba06b723ec764c745993d8198e3254b1118e31c5998f558e8b7106659a65bace7aff7d9172068b95523f45061a1592192851d6cb3d7fc849d88b818b77d986514997f84cbfc4850a45e3ec9aa8fb19681b0c4e4eaff9ec743c91d505214c849b5d43539411266599321aa90f48490a9c0fe6324c8b9cc5e921972124614e49b4e2e0c73ea86c91a68918622e0665966434999c15dead)))))
(br 93
(br 121
(k 8 13 0xbf4c93582b1c5ba4627cc797bfc40d6f0f0a0a3a9aafe065e88725d3f1f16e24aa5324a3c857e064d257efd2a33f639253f62f13017244d6d3eb38b84facc4f8795bb2e1e0a5449965ca7e3e135a3c3c8e8449325ccd499860d5e6afd4fc7d7f0d065c0e5a2e66a2e49d4b45ccfe4211f9aa7e1a2943cc4488a6418e9927d2ecb08f5588fcd53eb922209f4dcb6420f64fc461a24227e22954345591f4853eb99aafe6605ca344d5729f88c7c81967295a9216188d2a29f13288ab415b88a7e6ab98b8992349f11a2225ccfd3e3241fd1a97b1c52a229fa58b9558b325ec72663265f032229f5fd446189f43d96b710f52d1a52d3e31c990eeab10347ca8a971146a7d7231c87a7d96166691967b19681cbc4c912265729f5fcd64b07)
(br 127
(k 9 15 0x40cc707b0f6c795a5e40cc72ce524be3ea50a75083c8e2a79e897c0cc718f195bb2c4cd170698f942a52dcc94a8fd46451ae461a84cb4f864a0c3895a5c9433330d8e20d7a18e539a44684797f2534b242354ebd22e26abf92a7d6707156255921933d088a1d6647d118b883a64cb63c951a0bf4c996c72cc222bda4a5483851a9499929968917eb99a892a7a9522e63ab56e15735474b326a8e91d16e65a3461a66a2c78cbec949063257e2670508361ca5426593d25e494ad32d8e5bcb492a7430d5a658ad32456b0cb7a48b71124c8b364d1e4b052662652920a94b0d4265c1e4228e99063d1d3294832df69956d544ae523ed0318ea199c945b8ad2de06659395ecf63a20f5514a41e0a30e525c87ec14a54495b491f624cb337a53258b8fd1122253294c948eab494a929eaf44c9fa60b263e47c4a8952cc3d93260a854a61ca632ef)
(br 100
(k 9 13 0x23e47bf4445254f892a34496a29f8bc1c4d92f7e8558ab4ac45f60fb1f73d2761f659cd68f254ac460ebf17e082c965efd63892bf62e22ec77d8c72ac2664a5aa7c495334fc1447d364b95640c691fa774fc5e0eb904f8ab27d8f118f84f96e9b1670524a23c979589aa7e3f1187863aacb71474d64a9f30c5b92b0b39fc949accd3e61c460e15147c443f91e4fc1c4fbf416ebd31e8223e47b1c94a4a98add1a444fd3045064a609fa88c7c58d332bf1347931254895b983514fa6c4a53513f51478a8a3e2211e8d27e0e1514d5129f608959358fa7dfab38bbd421e7da556e7e8992545bc3c4a4ce31d325bc0e4a264b530c7d13a41c19cb34f927472dd132509992bd424d3248666b98290716e4d50560a0e891268f827d8247d1e8941d672520e126b74a51f92a5423e677eae44c96e4cd4b838677e86f26c9560bd62eef)
(br 97
(k 8 11 0x53c3c31d1e26ac109f4cbf44fa1f11086a64893f93f5b53c5c1194c88f5095b516385ea9c1eabd53c461e07ac451ec71112c8819ea88a3d8ead1461dd6e1327f0f513246c458e8fa8a9e2efb20a18f434662226afb063bd66a8f0994696e2266a9f26a5bc1451e1e46438cd67e234b77ac454e29c5ba3ca54141e56e11f5163c455b0713f51d125e8c75684a68e7724a5297a4ca9c819fac75085b982a718ead41c525127a852a9c95b1c52c1d432982860a1abd107469124d441e6b474cbd4a48829de5a266997aab423e6611a4c94aa71028f94a862eef)
(k 9 14 0x44c87bd487afc234fd8bb5c638b944c539425cccd3e23c5c94e9f8bc1c14e793d8b523e5e43487a2e95092d062e879170f30397ab5f61f6950ad7d9194961e4be0f030fb83b1c2653f0d658b504cd460725099077529e606ad22e478992944c8e2b59fc34a48fb4867a21f03137179288f0f24ccfe1a956b93f434c713294c5dea26c2cb5c4e932cb07b235418190316a778690702653b2f92c0d964944ca1a32e4a9d2668684eb2c4ecce4b2177a241e4892665e44d8e44c496a3036b832e6697b1e0e45d0722691a0683cfd0f8687b132930992265a292594e92f2267b474f33377ab41df29488ef27d3211b030da3d86d4851aef0de48d4e4ca7d12f582adc27c4fcf63e43cc725eb77d85a94e7dcf44fa860e13f0703cb2d3f1f8685596e4fc1c14e799ec3c4c838b1c55a9d1a13a994fc7dea0a750c3c16ecb87c3427e1a50c1c4748eccc49ca5422267741d3386bbc16ea7182cb8789f252b78392977bd60a11f4fc1c4c50d538fd50bec8398241d2a1369920ac13f496c1c9d1fa83ca5421337e860cce729b2670786bbc3053e3f4d213e77b04f24d44fa845b8954fa6c989314cef24ea9d320ff0720e132a78fbf4b71faef94bd62ebd)))))
(br 83
(br 127
(k 8 13 0xa1c0d1118e2acb730e0729063aae3a4fc7c5b91a23446922b3087cde06b7949032cc59b0c88a6a9f08e96487a3a9581846922b361ca63213f3d0ce4fa3aa18fb2c11f569cd8e47c5720d6615ac714351d1ab3559552231714994acd6e41455c4488a3e509cc8284cc7e6a264b9286228314a88a0ab34f91132ca10ab8888d1428311a9194acc23652c7619391669f4f427e923f672556524a67aa111f9aa7ab95ec1c5c9325289930c31c8dace3ea59a8b3284cb056b1d571f8e85252555b1c4656631cb355c7c4a8b70b74e51934aad673d8893d2e57afb15a2664a4950531e922928cace3e07b50afc42906b394840ceb1d2429285cd2525829038eccc449034aca56e2842260a4cc948b81a4b29d82d241d63b3d052d249fc0e4a4fd498c860d549fc9408a6752d2543296185bca482a3a30c60d2652a12e57aef)
(br 97
(k 9 14 0x1111253f4b7938ad264b78289113a9988c3404eafd330d21a92c4409d5fa661b0593b2c18ead27e2ef514a5ea6a18e8f2fc2761a9291a5b925435358ca7e22106bd31c469fa5ba7e0b070bd868449e492a760611908f9abd4f246582465a6fd10d9ac1e2e132266ca1b4a4965133f15a2b4f54788583b4c9593e1656e27c398de598385956a7441cf52253e24a86a24f59c87ac5e561655ac182bbc868659d60610d65a067587886a06757797a08f5991a5b93e6926abd10d4d53f4fc643d519599194f97b0f88cf449d0f6588289143d1a22437a1e3f4cea152acc27a8d3f542bd83903524609fa8384893325829f424e4a2af255260a14b4983887a3b2581a242958214633a34992964a8188ca93177e94534ca5838a4bf4878a52fe7f25256c113943cde52c1e0aa1778959a65b88388c1c4ae0e48e72ef1325e9de1df07132fd3ac5deb29)
(k 9 14 0x264696085a4d34727e232786afc5fa2ef50bf868ad6387eaa2a10aa34bd43491b114fc1c166a183859c1deb291f683a4a44ca3c1c92892cfe32d78190713e6bc662e107b28a52553a91132ad0b956a2e28eab2cad38391d51d7e7527e2943f91e754589b4ab5c8b8952742563291126b93a8bf4ca7e1a15f918ea9f2268188d085288ea9f256473f15a4fa4a4fc5590d3aae643070fb4660646c929eb4759c3e7a43cd70b38393d6ba54598996bbd65240c9f09f8bc4c44a2e4fc1c8b88b1dc2fd163bab4f632e3a264b922465c1d3f0d1172169249889d1cb3c8e06ef0d78194977889265eb2982adc2c8839f67b3c891c7c8fa0e794f8839fa9f508a11f627d971f16e1e4a14fc1e7a27b3f2fc9f3ec4d53f0713f1f5c87b2dc3dc1c6396f3f05c9ecb7a3afc14916f513c93abf9389a96f3383a7c558ea2ae3a0fe7ed1c65c8d3f1f8685bcfcbf14755a471f1723ca3f0f1235b90f48c608f72724660c7cf24ca7dea3d45bafd0716eef02e49988afc5fade1a7a9de54c1661a5ca760e9f20e2470f2fd073bd4219c79265eb29828fd16eef1299c87eacd3f071362cd078fc3420e9f5b8fd26b078fae43aa1e304994fbd62ebd)))
(br 143
(br 100
(k 8 13 0x11756bbc45d5a9f045cf34aad5360b579c0c4b5e67e8d331c5d4647434cfd51c5d3ed71231eb174d89aa829b1329f5c89f56b1c4c9f6264a37f8991470379afc2772516a2828792bbc4ee4a8ebedfe1eac108d478d37f89abd53e13ec11f68f77c94545ea8e8f54747acd53efd12524a7adb51a3d437cd53f078b86bad5410ff928b525e8241e6a69125838fd6ba35e6b313e26a92bccff5c856bfdde15a9b22ea314683a7c4fa2eab6b87fc9451bec17335495e70309abcd72bd1113fe4e9f5fa74054622173357ebd62e9f598569637ec5c07756c5dfad3779111faef0b97e84aaccb910a47ad622f563855c9481ab424ab381bcc95879c95666393b4fc445c95a282ad92a2226c4e4898e9554953ead12f90a4a2266ab97e8fd2a3117ac5dae93)
(k 9 17 0x8396a225f616583941475f68913a8ec6522051d264a89465074f88b869bee828956acc23aad253250c72cc9f929f74909f9aa3b1944afc236228e827e0eb32068e9194fafd3aab09f6590d2e4f563886929142d37ebbc6098ef51fa26d8e3f53eb98b84a542ef13250b2c2ccfb32e6a3ed3588ae5fe17efb196434f55fa644d5117d8fb5087d9333544572ff1425c84fc450759c5d3abd10d2f5722f51113504798279a892e5c93a474a544c5d3f0d21a4fa4a1bd2511a4fa9513075985ca3c9713abd13a11b414491112734d3a9956879274995e8970999aa2420e999aa75729f65888ccc52ca41bd7ab90d34f8b90ee7f86a6423a4fc94a4a1ab55291d1733526a9f1faa0a3a0ae4fae66b0313e8e8b91fc9ba0c3532895f91723a8891ab325245e1a9d12a47494c95664e85563b1721ab544a9445d2b4a84696a5ca8c9b24a9aa3a494b9a0afe06173350b99a9a426cef4113a1c6a24dc761a990fa4a942223252a3173c95a2b58224a1f4759ac457234c34d5a992e53a1731709d485729922e4cc74a4972304b92661b4144a7daef3))
(br 78
(br 153
(br 91
(k 9 15 0x111206206774f89f5ec144444597b0589afc3fd0a88a065e892b2422e424a93f1111196af49093e5ec1572206c9099359498190392c446193e90c155b0704fbce0e3cd0727e0a1e7075e8ad41d2524f1d09f0e6bf83bcc5c95a13e5555b2f49e4b0581b2c49464c1e2232464ab455516b97f911474c92e57a4744a9725687f83c4606fb0cb27de60e69f8b91d4949092198a3a17ec94a51d92bce06d703bb5c5cafc5f8bf5caf5e61e6bf1574cb5c4cb2e3a103654647924a9909f83b2c1e707b293eb909f929473ceca0c3a4d942646b4fc964ebf8889f077449372d3134cafc24ebf41d32cb08b568ea79a2e41cf62fc65c1d3eb982c3404ac94b0ab5930317b0d8e815b5564c85291433ec3b90aad2529564c944a864a155b1d7f81dd924f92208e1ed0a3bb249127e4a891324485a5331d3bc344f8c920e9f988a1b253105997d564227e1ab90819664216555192478b36992830a1425e2e918428eec992a3c3b85b1dd024f98659a49691874986ab60aef)
(k 8 13 0xff0b9649562847fae57b07026e0eb925a928fb8e81dd3f2513f4982ab5922149920e60a6c9f5ebbc099479194fab60e1176490d40e3a435491fc83a7c8782ab5dec317a26abd1355ec144850d82a229abcd3e107869729f21a13e43ab60ac377b2c5585ccd53e2e606304b98688b85ccd53f070939de9f56c0d92d712127dea8686927e0e13ecb10d24e77ae53e991561e4b91727aa653f115e8ef4444162649e0e12544e5e1ce0f0577a7c6b8952f41f6229f83aad9232c2664a8d89965c349b9de2b50d32e4e34d3510645bbc939de9f13238af60f0511910649535658cba4c364e12550cac4c88540ab42b64e8ca7c9ab260f116188da22bd0285868b909212925ccd53e27d7b070ad97864ab63a55e3612164a5285284bd83bbdfe35c5ea6a13f359295953535254bd27e43070a54488897a3b9fd322f49f5cc35e6bf))
(k 8 14 0x2ac0d2953cd0f92adc479495bb0c6190745c8bacd6ef50839feb3618ff5e8f51fe43e4a3d586b32f4979234ddfe16647a249587848cbc8cbfd164c84dc47c3e4a893d587035bb2c10397a8f135b8b77f87d2f51917af54c882adcf316ef5a08b314af31e67faac81b2488834c3e921934922c44acc811fe799928ea5606b7928448d35085bace4b070a559c64f561afc16681bd56e2545f96f0364898a4ab322f071255b85bc957f0379b5c28c839288359992167175e9051ea991eb170d77a89128f0f0ee81b251240ca38d7053fcb227e40c7481926c94ac956e23c43d12b7040d131d43d4620a893d56ebf22e43d9640d0f5b9478387f20d82b307aa050a2fe4a2f50560a8586ef))
(k 7 10 0x324ab186a122245dfa47acc44e5e25e47b262e2448bb2566b70c35987aaf58e7f8bd1eac71254aacd6ecb23240d0f92925465fa1eacb22e638a33f58641596a15e87e996bd12745dfa65b0c0898ba16363d5fac95984c8b3489172cd92f526247966891fe43d92955bbbc52844a8d92224c1131257259fbcd6612a7ab24f355879a0a8909b234998bbd479887c9622494f58ba556ed7))))))))))
(br 118
(br 140
(br 84
(br 122
(k 9 13 0x10f2fc26ca74f97ec721e25ef759891ac49f2adae27c93638d70d7a991aab0a15f82fea70545d8e9f17e46d8ec992887accc735cab14d45c8d6b8871ad055f85cad48d266bf20a8363a7c8792b638874ecab45c41d343c9064b957496bac6228f1ee3dd8a538978ab42e369125f211364b93f57455c8636b11494d9062d48d20c9746cab58c45ae35c6bcbc1a69f97c846b93f115fa6427f1b859868b93f34c4b8c353c6e1e11193a7c93b2455c3d7e4ed231272f45d29276162719793f1b11b87a3eab6ba8c1114f9ae262451e3dc88c3c24def2f7d837cfc1f67e2a6d347a441bc88b4e7e9f0e6272fb23eba61a370f5389cbdc4e463cad1a42da63dd933f226b1848bde5611ef7649053ec8dc84319263ac46732f149928ab9c9254e5492375b88c3d6611342c94bdd928792743e233f4857e3ec6993b0f42c274fb978d32ae2285d74939f6859ac9fc6daeb7)
(br 136
(k 8 13 0x27e8f0ab9fc745589720cab47ce47b93b0f0f76188ea3d9e33cb727e43d6e9d23e186cf9fc6d4e43c8dbdca711b87adc2c50e4e4f75b8b1559268f59867a9c8f8c367a558efb15611e9f6388f1ec2930547a7d9e3ec9143c8788d4fc9433cea4fc156eb90859dc47a867e0954e8a52843da55573f0f6c78e84a586172b51ee95aecfe1e18f3f25e4f96e619274589f2dcc39fbf413ec79f88f19e5bae4c793c1656bf1ee2fc85b4ea64fd17127530939fc750b55a3617e872ac93638979623bcfc5bd4c33e571b0b18b91d2c67eab0b11fb2f42d0e1631f55b1c0da30d851b4fa848b94627d9e2448d1d556b95a8cf31cb924e2dc8f19e7dae4c79f9ae4ad7)
(k 9 16 0x5bb5c9f348ff64c943fd2f62a642cdfe3fd464156e49d2f3fc5f9ae30d8b3f1ae62bddfb4111645d2f7d92f45e0a1255b9464cafcc57fc846784750f20cd211e573dd93075990525e7bbf4878b3959513dd92ff5f8b730cff4bc7b90f679fe97afc265fea77d841caeab2dc55bdc4bdee7eb3dae7118e1fea71221fe9fc2ce307598b743d7221e7f89120d8e9911e7fa1eab12f7d8917eb3d8a24a97bec64bfc42d93055f8cf0e248c1c9791b1ad339f91b2ad9efd0834c8b95bc2dae2dc41b1c5b832483589f420d62649c60eb31662c54e1069923d8e67b145bae4958a32de82324b7064c1e7f6120a474c983d44e228cb790afc4196e23ca3172b77d925166712e483838a32dc90946cf7eb5cd33b19e2449f43d6e16e92bfd1b1ee43cff5b858a24879ee7147acc3dd1e6792b43d495bae5f643cff11b7fb3c7fb1c43cff53a8c8f09fa459e20d8efd628c51f68f172a308f24ab97dadc638ab11e97b1ce25c89162bf5ae931fe3fcab122cf7d848506c712ed335cbf0399a70b6b8ff1ae638d33bc2d8b1b4c834d4f1b2e48e9215fbfc4fcd39c8a78dbed4630c6ba2e33cc39fa4463823d06c762ac431637217e85f9ae992167fb248eaac4e66a9fb0c1bcab8593e61853b0dee8b90b30c61d867e9118612e7120d6618e559c5ae186a762ac60f1f0bf358b93147b93f64afe0a19efb3147bb5e3624ebf42cfb1a70f23a87992ff1fe679923161f1b35d463dc7b8a77fb0c7f8ff2ae3a2ac95bfc9f9ee8f4f9154146b20b3f29282bdd92bf13b2432f8a8a9d056a2ad8ad77e8ab21ec3087598a9c94c5415562d455aa7054f88787b21d92bf1fe4e89539a9c9f61cfc7f9564fc5e0ea1)))
(br 99
(br 88
(k 9 14 0x7b20e889cc47d56215fe8308523e3e47d3f88b0c61a22f51118b91f3fe363fd6e14e25ce2419a43e88329cda1579c9c4539f66a4b45592f39a4a160e27f1b14920e228f292b77aacc7e87b8896e52427269a4c1420c41aecc934cd60e0834f93f4bcf71112f59addeab91fa7ba164ecab838ab8f88f3ec1e5269da3efd12e499663f54eff9582cdf6b723e42c1c2cbf63a20e8f2dc5991e4fd1b53a144794e994889323eff151555fe48d3b1272f3fe3efd41b14298e64989da0c3791e5c92b3890693828f742cf50e253aac85ace3609321c9723ce2a508f38ad45588397897a0d3e24c831644bd2338d251f050a71c44fd4397a0eba09f24d1e79a4bd6221724790607b38a3e931103dae4b34b84bd251e419a49a837aace22773541841a7c38aae928583b5c7e9ee247390a724e730526efd8b859c5e0e49c414fb939eeb71fa82c8c919533986f5986b8799c915261ae488f79cd4d2331c5d1e24d2307dacd0e3f527178f8d710e378594788b23c935a93557506f7116599070708f5d891a3c478f737a4dae1ee871ee6f27423cd77ba4d070597832a1449d2f498af90e66194a7919e4839fa4be0a834f84593e1bc829ec9f53c8c5388b2569ca9ea6730e21228d35822491afa363e0ca44cac9162a4c37836ce53b244bb46acc498aea4ca21c4fd4395d315322cc4693b55132c582a0dfecb)
(k 9 18 0x20a2443da5ebb5ab2ca48b20f67da94b55dafc29e0a2ac91afd4a1975d0f61eea624648cf73dd765f495ab5c398b523e47a0c47aec9f659232171d2a6978fb9194385aec42e4641a7d7e9513b3d4e27e8fd444f60c235ce30508347a3e6bc4422ea76bbf48b92745d1e45e3e2922ed2af711a23c52cee47b5d3b059784891f41a75fecb4987fcac7daec29c938296ad71065d92f24d0b6b9848aa0a20f2f33cff5ace45f9f6498969269d996ff097a48ffaecbd064b4931f67fb2d7645c2d60f2f42daf5122e4b4931ee6bb2ea61eecb20a9397a17311ae24c7b82838d741ed766d5a88311e7daed2b1110b3fc1ce171f24c47df67fb2e6a36a453226cb3136fb11a7dcac659f662a0a7a8f5ae862b2c4bbd4da1eccb2cd2a915b87e8fd2663e2ddea2647a98c4ca0c4cc1596611ea41d969122e5252d0cb4d3c9221ec36a6c8f20d321328310731a2e7922e419b64a12748d966bdbc2747965cce0a0bfa9a5620cbf99a3c4bcc667d0d1f7a91f0e641a6447b3d2b114fae48f8850e28d1fe429865b9569109134a560e0cf47c7c34859c2c82adc59bfcef075c890bfd051214c90b250d22a696cc50b0710a8fbf57e41c2160e9112224ce2991fa41cfd42acc3f4994490b08797a3e9b03dcf72f42cee9923eab38ad44e8774c93e13efd49ae5ae27cb312f4d95627c935c897a4449a3d671b12f4d8245724acbd3f59addeac9))
(br 89
(br 92
(k 9 14 0x10735c234ee34a3c51c2c18c6f47bfc35e0e09147d2e25d1e6320e41cf532d1e43d4e6b9be2e20e7ea5c4ecd28f32c4b93b32d1e6f7fac4979fe3fd175391f2932f6b82ee932f08b105a4bde5ed7658f7075888c2b519616397a0dee9d47a4c29d4221e8d3b84bc7cff12647d1ad77e90743c48bdc879fe245ef4123448ac51eab12b0ef2f8ba0e8f888c3cff12f82a1e41956f71fa2ae2317061244ee45d5388c1d1e42cff35c318ee42e23070ea3fcc71f03bc1e5a41cfd8f9257aa2317518978919ac1c2728da8846c1cff96c5d969f27e6589332d8a1f44467e8d9293f1d422c739fa35ea3fc58917049d7d1b3f1263acbe230503a8ef0f9589d2247597bd48791a3a88d0fb9c9d522c5ae8879554967e8d11a4b9a4558539ef3f46c4445d2ecb11a43d1711e22c7746cfd22f536865cc47a996912724be564f87524e1f114a8c91fe24e1e2adef410ab92a2a3a92f829c45590f4bc4464818a72894b87d82ac692b7)
(br 100
(k 8 12 0x25cff0953ed0e4fbdc27e16d70c2488ff1137abde368f02c6369f8797e13f056b88fa1cbf7fa8c8f8ab4785586b292f77fa857e0ab48c7c55a1455a4c2350e4f9562ad26a16bbf446cff4388fc6cff4b89f0974abfd4610e5daa2952768fa44a4ac51e097469c45191e1868f3fce2913b897a1cc32acff11b4b53938cc421cab3fc559868f3888727d2a912ea0e28f9a8971fe9f047cce7b9c6728fa4ac50a157134943fc9f92c5c35a541eec3398855588710b2d7fd254307125308839ff2d4ece24964224a617a8838fa44cb4ada173b1567da4c9f9174fe4a11b97a7e6d89bd52222a6924c272717f91e2434932a14a4a268dbd56211e484917fa76691fe35a1487a4c43c4493f173dd0b25e5748bd52ab7)
(k 9 15 0x30c9f13f7b844def3f6b8a74a61eab0c33fe562ac1875f53a1e1e50c53cfd3e20a9f42daf1b22e7b89f30c5d93eff2ad7e46c932a69f1497ba368fa2eab6bbf497a1629dfe555252544aa741c63aa7558714942450e95091388ff10eb89650a0de854aa9d8624a5390b8d8bb29dfe854f8ff1aeab27e2e3fc8eaac7fa7c156a99fe634291d43ce2c3a4c1ca311f1ef2f4381769797bdc4166e4eb5d263dc4b92b53c7d8620ad741d3e122c310695a1c20e53a163669a7dfecb032a84538ca858388fa9c82b5d964fcfd1964bc1c25e674fccb050e70f5b8914ed0b09748c1c25e56f70cb4fd220f52fcbe56b712e21d4e5c55d4856f0f0975b9964d60e9f26e6593f9d8854f8f54156e21616d78d91b26a42c1c498ded7041bd507429969f0f54146f978d31be7e2147d4f87a9cc851f4909c61eb74e89cc7d0f35c4f91329e1e4fdaf1b0853163efd0d729c9f5089c9af1f13b438714b94f0f135524fa32a7d0b0755882d744e5f7491fb1f14e5b85bc4cb7d24a77ac3c097a6d4d6e25c31a0c41a1c7a996a4c165e272879f47155bdc4169241420e3e9dcd420cc643a7682d24d24ec1c6734915641a3696a1e20ca79ccd50b07042c1e7e4be1e7ea7215658d225da564bd11878c520a62a9c62b2e724510734905889056587bc44cb7a966a63f42450b079bc5d1e4ed2f11f53c6c0d24990b39a4adc5185d5b84394f3f23c834284ba44837eb143792e27e714189fa9c2ece349508abaa73913e5dcd44f97627cbb9cd250b071ee4e5578b8915388b1a6915b9071a7174f9354e43f58a32a449f0fd3dd1b2b0559da562433b4accabb43b2dfeb1)))
(br 79
(k 9 15 0xcb13abf04b9a653ade362d453a74ab8bbd45d95643d175b8f546c8da0e85a0a7aadc10a7d4e93226c429ea7d48aadae13a2151f7fa6a7a9845587d4b51f7fc857ec911b5b91b5391111f4ca428bc2c428b74be9220d1b2ae230511f0ab3e906859ac1c5251e4196e266ab88839a9e36f56b893a2f0526a329a71b20a7aa74498de3290626a5922f1f69bfd96b10bb92a222ee2e45d5613f53b0e3633ca71ee6794e69d4c898d353c6c3de2283882d4d218dac49299e1ea9921562ab6b92f23efd246f724e6b9fa7bd4c47dfaab23e34d32494319868fbf656ff5f90545c83c6c0c6c3938c353861a9e4207991aee2eff65a8448ccf929325b84bc97a853226d1f88b3ccb1920e68f8792eb77a85ad7c534cb8fc8c2631f5f91f24daf2f7e86796f2735c7a9fa5bbdc8896e4459e7b865e0daf5d25e455ae28497a64a9bf4b77bd260a2dcfd4b51f28420d1e50a3ecb7f9110a128c525ea8f928525337aa3e2219c8f3ddfb132229884da654247c1c5089fa66f58889794288bd532445facf1079688d24ac925d2609d46c94a494b4692f0588889a3deab70a34960e244a1157117e84967e9cac7110a145d260ad724a4a92e1428b82899c153a223337ab2e2e33d17236d73fc8ba1e8dbd496a3e33c8f47cb17aa648987f9dcf547d7e6ba8c3b851b5e3f0701e56317829177f84b906d783b2e6ab9)
(k 9 14 0x35c28c26ce6479054eadc2451eab6bb246791e25e479fecb11e0c68f4cb5ccf5a87e92562b5d56a112b4bd3711e7fa9cc55b89d0de26e2d6a6595ba3ca9a5648869adc2c9c451a3e72ff65ac47f8ce95922499624b88f42c649514c51197a6c648479f6f532d226f222659ea0de9162ac56e4dc5ba232b0fd46a5e4bd25122fd4e6a6fb678558fd4459f7719735107558695b93310549a85966f6bae467832d86ff5f8cf27e67aac55afdae18a4bd96b70fb14ea165bfd6211342d054e867a8556d71fe42c7dbfc10a34a264ab74e9564141adfefd1567fc9542bf64c845b8fb21e3ec8f8baed4e65854d615a96e8f5f829d8665bfc236a76197f0f19e3ecbf32dfebb0fb6798a0935ac759633c8f5dc5c62823e223fc4cbee36b567897bdcff6589312eff33d76252fd32c53c3c23df6cf1515351e2148f628a765bfd864bc8733cff11f0872ca3dfa14ecb7fb0d7f2b508bb0bb7b99e45d6ef516e1f67fa8c7d8fb7fade42bf6484bbfc5092e285fecb25e285febf0977a892a85114785a942f513649942f74cb3c7d8f63de264bcc63fd962752643c659ee1e5272f4dadc5191e284992349765828450cbd26559314452f4da642864a7e91f88a3d9e1ea25d969110b3ed263ed973112f43d37115bc5d7295)))))
(br 92
(br 136
(br 122
(k 8 15 0xe641b04a3105a3a1e7b3cc414879e68d5fadc43c9f21e82ade5e1ee9308d82879a3497a3e79c2e1e9f1434f51b4961eb79facca08a925f398285f9ac0471ad7e7b32d3f433ecf22dc82a469f43c4593624e6b1643da84794f8f72747987afea613e53c2c0f7054fb3cb70832467b878549ede6264a928451c6b3d9e53ebf9faf44b846a4d4e13fa6a929cc1c59c3d3e25c87c9c9b09cc14fb3daf429a9cc9e0a87a7d9e27eb32a459a5c2351e235670f0fe67a5e87bed6f2b23e5399e1622cd3f4cd3f4d04fd9e2745256a2d260a256235969f33e4611f2b25e2ad5227a8f4696eb38782ed26469568f25e9729c26e5ecf25628a46c3e5eb77dc5c23e568f91f256f34f8a1b3e963cc79a7d7e1672f24f2512f49d334f8f35bc1c1e6cf359270e679a5c9fa4e834789fa4c4e53f46add672b828b713f3db3df6c7)
(br 125
(k 8 13 0xbb35cc726cb6a921fc8f35e2ab1095a1ebd5f9ae08d2d465b097f3f639ec2571f43d4e13687accbb7b8bd45c8ba5f2b6ba4c8789fa3eb37b823c929fe7e8face0e07b5ed1d7e0f658af5ae1368d04dd262ab18baac95863d0c53bf424e56a93482fe065e9c4fd2a444e2e9b97897a7ebd40ca193654cac418ca4cc834d92b9fb1cf6cf15383a2e41ccf4bc96859c1c9b2fe622cc9b979d68e25e4bd498ba6c57d8e146599fe2f079c92f45dae4bd4922e81aa72587897a4c1ec4b9366367831afd5f8384dc0cb3236a5a4e5f650499e41e562468b3839febe67a1e24c3aa0ab397ce656b7)
(br 131
(k 9 16 0x27ebd2ec0c67924b3fa3927b8a7c2071598881a34a192bcc5e9e61cc7b12ea3aa6633cd3e0fe6308d549cd6f2b08347d8e558991d4f30e63d906c714298aecb34fad4858f65b9035591515f318978b956651d42ae4a3adc53e31d1742c818b18baac154b54c8bf3a9561668d26e2e85a7d0242c85aac959564ad7eb715620d8e2fc31d7e5657cab8189b56e2e9f4a83faac85afc2fcb34da4e25d6e2ac8385a7d7b2d17a2fcb379858aa6bd11ab325a54e4b035583caf4f30f74fd534d0e69d09d81aec4d88f3cd1ab34f9250f6bd4ac4d8a19e4f625a71274e70312d4b84acf4a3c951ab35bc3c0fe4792f6d5881fd8e5faf4f62f44ad6649d8eb179858af487a7eb345d562f49f8b326292916e232c8f1dc39acc599fd028d087a976d2721e4a132e9ab1d7e560feb1a275f8b97a1ee771cc671fd669b15b5965e7985f956154f64328cb897a63a9c9c959334be9292aa53e03fcaec32d0754f89f93f1731c1de7eb346dc495a4aa907f31858c9d319e53e274f6bd0f613ebf2acfa0f64f9627d328ea35c752c45e9ec99a8a9f3cd256f05)
(k 9 14 0x7992f13f2782b1c4bc95a5e8ba7cf2b73dc81882a7e4e7b9e6bf093638fd31e4617af35fc7c3f6463f4b35a89b11a7e8674db2cb38284fc151f538ab3cc2471747aec4d9414b5669f7b92b1ee4fde6ab0af9e4af994974f83c8a49e44ae9265af92e9f8b89797c156e13ef709b4f9fa27de72312d8194b7e9e6b51fa4d85b9de061ed7a25679d255225727106799313bbf41e677a4aa48ba6d3f056791f20c3aa4a5260a9f03b95e4af30f73a8418f73f3f45bbdc4fcfb054f8f71063dcfde6bd1051664e0861d4792dc9cab33d770328e2dd0320afd979530f631adc318f6cf93cad7f13156496164cd274fc8f85b1ee56b526663a560711ad53259fafde631c24abd5fc2e5a2fcbd31c63a4e45cc70b62b8d69f4692b2a27b8955842bc967ebf54bcc1ed7f0b91885c961e584bf18f231065faa654d8f270ef1712f525319f93f5257a8bc4c878c793ac2264c75fc944993f7988f272cb0d6f34f8f333c4fcfe9fa18f319e930f60bfa9964b13195f499e69f9387b1e69925e930a6a66629c84b9f4811e679a4a7dfa21eb32be9f0798675f4f9e4bf5bcae0ad7))))
(br 152
(br 131
(k 9 14 0x9f31c4b55664acc5593e166ab9b84fcc727e97256490b27d1722eab9682367eab292b71e6859495bb1c9791a4fd2d85c5c85a2e1477ea06929f829dc22b2f03197e998ad7cf313646a4e2a763535fb054f845562468def314e3faac8298279a7d662c4bb14659b5c234c56baac2ce5a82a7e2ea117e3cd8e12f2f18e4ba362e0832760ac758863966fb0f36389759c1496afd6e495154d49595f8bcb4226674d96e7e94b55d159a94754cfe1672b25e79cd5175d95345e67054fb2c63a2e79879a3c79afd563cc47a5efb08d79afc2fc7f8a87f92b256e1152d4c94ccbcf34b53f0309fa456e509454d47e84f98d3a1634abf4f31513e6b9e72513f79cdd7e05593e794fed32516e5f90b4bc9fa59391fc4cd943796f2f27ebf156486bcbcb728e8b8bf5bc5454dae1ed6e97bf5f645c24b473dadc8ba7c9fc2e5a2ac9f8f35f9ec1ae6f8bac46b93f5f84e8f24898c7b22d6e17e7b19248adcff2f16e2de5e9f93f0f7535fc2c4486f4c865bf4f258c929069d1330b308970de3fd7d2226d0b1327f0f22e8cafd50a7e0abd)
(k 9 17 0x9963c2c2658e29cab67c0c6389f2de067b82ed36c72dc9f82827d8f051e7035f91709b5f863a4ebf4fc0c0f260afd3efd8fb2c55a462643b966c112b9391a4db2e0a13f054947ec7d4e20679aac4be562ae771629793ecb8b8a3a5e59818afa7ca389795cbe921232f2be3792225d329f5ec14829174bc82a7d2613f97c157a4be06c95b87992d60a7c9784b9ec9f79af44157afd08f9283baad6e13f056085393f057ec0d9e2dc49c49d97358291f32c4bd7653a85fa9f09f9784fcbd466593f4ad6e13e9fcbc938753249f4fe5ea324e9fade164fde64bc9fd1c97cac9fbcc3ca7dfabd02ee6b253f53e325535b827d827ec9cb7678aabf52733c459464dade5f035f818d7eb733c48dfa9f0fd558c95ba162acc979acc6496a1569f48e4b177bc4c1e72b8a87717abf17e8bbcc3262eb7858cb2925b99648d332b12f9592d1e65256f3f89a16b3097a4d234c84ae2a937992b65b1c4bd12959424b5393b92f03cd353995a7d971709f9aa1657e4e2735f0919fd129f6589f13b495b9172dc268ee9597f2713e22e5e5fc2d32bd8289f44d0b2165b9566390b0caa15ecdc8f94227c50aa69793f1324a9ac2d7abf09f958aba2c1dca14f87b27d7b3f89822cbf4caf617057eb5c5b9fa156f711b97add660c94165ebf20a6592f7eb5c8a8a735dfacf0cf898cf9b8bf9395d46e5eb75e87e9970520a8d9facf0a3d4d2b8aadd8e31c63982978a77eb3c9ba4e51ca8b265eb78184951e6096e9b23611e9b929968d16e65a36b11666796e6ba5633cb74dcbe2efb))
(br 148
(k 9 15 0x20ac720af708bcdd422de0aff16e6392b5ea0a1e7372de06bf1377e93f48cbf828bd878cb25e8d8a18bbf4978992cde64999e5bc144c8b35bc3e56d7035d4260c5dfa4acab20cc7182b31172cd1e112936397ecb7f84cb1c2453247b3c284a72ad9ec118e3cd7ecb81c7c3b8b759860b3cb70cb6b96eb30d74c83fb5d9625e915baf60a182ab21ef32dc3250f5baf42a59e5bcac659e6608a8a864b177b8c12fc17f2f4c89323cab2fca760b3c43c416c292b24c241446a6455d4b87c95222fc369530f60ade071316e659329b8cba4a2e132cf2de560915bb242dd923dd674917e67cd44bd6e3cd2f67cac79a4a2de5f178984bd7e67895a456ebd1eeb3256c782823de6c701335740c7de6bf08d4bd3247cbf79b3c30897acc89aac97c1522b781bd45f9035b956136c72cd9218a4dea32f08f35c63b156a5f9ec4b86b9ed7ebd0a3a5ea9a5d661665fbcd362a32f518d731cf6c91ea819173d503469033daad0240c5aa0ac722e819ae1ec9b638f359b2435cf6bd0978f69525e3daf592166bd24b03878f52a418c6fb08f6bd82adc45dea0593fa1eb723e06166415af535eaad22324649bc598bd234c6ff13246bcc54a062fcd75e9ec21ea3c0d17468bd40cf6ab5088b892afe0611e8d59aac43d0554a920ef0f81add8307)
(k 9 14 0x2ccc72dc2cc7996ebd12f2fd6f038988197ab77d840d7e63bcca4addeb150b77a8ff292b735d661562ad0279afc89861a4ade062dcf363881a164e9022749b79afcc735c2cd226b83cc3df612f43d3a611e49786f1de1e9189add7b251617e90f2175150447e1761928799322c56f0512f27e2a1029f8bbf65628c21eb7599498ba4c3f56626d8f1f7d8c726a8aacc4a858a5d8e23c9514982a5d66415172c53e6926a45d618284798e6b94755d5359a049689f13eb39fd8551929dc5184bacd0203faacfab713f54d56d71fa92acd22bd83887b3cb720e33cb795a7c5baf44f9e627c81479ee23c9f0f34b93e26c7f47a060e11b43e7e0ff071370f95a456eb31361f6b78a85bacd1f8583cd1e46d66972169b11e40a7e0ec77a89ac3c292b787acc65896c1d560cf7aa7c3d556b3878cf09355acc1369332ea7177dc94265fe45d3e12665c5df627c5b925599dccb839071072b2a427cab8383aaa442c7f4fa061eb37ac158339))))
(br 100
(br 122
(br 148
(k 8 11 0x992565fadc24aa95f9ae12f639eeb327e97b5e370509bcbc8bacd6e4bc93a8c4fd578fa6ef32dd7f030bd17aa1678cf12a2457b2f1412465eb35b88b28cb70f754d2479cd49796f035fc4c5f8bf2cc639662a3035fbcc5d93f54567172dd1a02bd7cdeb31ae15cf74797e2fc7baa2b3284feab11a0627ba566246cf748adea645cbd146a9136c714240d3f54afc15c7fa893f4b551439054b454d45e6b325ab0847aa491a895198ade5e28ca912a54acc819031473f54a858707)
(k 9 15 0x15663c2c4f8305574959c3c4f84badcf3598609e6bf409031eeb355c4c35d7a638b32f4b78984f89f28d02102f327c40a8d1a50afe060e6559029b1565082ba8d02bf11e55a7c40a92b326e51d5640af61f2505bd4d7a1e6bf26eb7818f363c545e99e10216f2b60a7c60aa43cd1f698b78d87d47d82bd8784a91b5eade0e42ca9a5e54e17076389f079a5636b720e40aac87a1623e2aa908aade6e2a69b10f38adc9f8d8a9a44812a67155af441cf342d6a22a8f5489f20f1f55b1dae15383a1e41d0f47d5627f074551f638d747d0f2be9fa1eb716e9f18e4fd6e5f21683abe879f69527e8fa1e11f5383c9636911ee8a93f3dc79b5d1f858951345265e8593ea33cc7ba3e1e214f31e66313e27d473f1532b8fe8f83a043ee0a7b854d3e54d1f258381353e8112da4aac54e4a27681a4a3e1ec159ce454d7a46e563cc59add8e1374d97e2649f2adaebd828bb2ac97a3e2ae4e2ae6ebf31c97a6eb7818b3166b70c13cd020ae5dc9556bf23611b5bd4d7ad716625e9facd6e2fde6c78583059e6388da5efb19eaf88b47cdd6e9b08f12285a163679858922851634d5b82c6beb723655abe9f1ee4fd258227cfb92acc31d37978b313eab929e62acb7162a313f0b8db5e2e2ec23717236bd40d6e9b05ad4546545562dcab4a8afd4d1b22eab4f838a36ab5eb5c4dc4fa3e8aaae0609f559e57abf22a9282467f2522a92d4d1e54c4f91e54cff172169ac7c27c8f4888f3fc955642c8595c54df7258dacc20d6220d3e13e955590b27d7e1fc9711e4288f1fd6e955990b2161fea6ab27c25e57488e2b74db1e0f31))
(br 107
(k 9 14 0x16b39085c6e428508da7d6e484652156623eb35abf40ab38d25618390720e818a879bdc2dcee16e915ec1e522270b16e8d889956b7a4bee429509d5b8a3126b1216b78b847a36b108f82add3e24c83a140f69b83ad58e16a3ce2a82ce424e2a829c48d849c2d8e85598b709d5bc2c27c732269d5b9e7051664b51b4d93a4fc1d7a1e7151155ba36fb0bd8d8b3799174856f0b0574a4ab25296adcee2d437accb70aeab428b71c44cca57b074acc44ecbd9484997b3915349409073f44d56654855c1d0b5e885accbd40ce6c224cb72cca909f85af6a21568dbf45ec3c31d565488516f535ec2e822cc42de67eaac21eab4893227d3ab70a5c2de6236bd5baa642524ab31c8f9464990f2768fcd522b3083d4c8dadd3611f4d93983a448fa1e9355af485a1e54e568387da970742ec2276fb22a8dbf426d7b0ba0aa4e21561214eadc9087b3b926aba4855c5e7622e90add7afb1179e91fb088faacb322eb71535eafe6212d5fc4e430b10f23d6e43d662f491558772f652079274ee4b50aab2dcb3139558794faf663074ac947e8fd8a879aa48591b79acc89a168d91b42de6bd928839e6bf13e46cf307385c1d5717085aade62ae0e8dacc828cf4bd0b79842cf69d83af66222af7079cad178a8599fd2a45cb392c1c236a92ccbd92bf44c92f7e92f59c165242c4c45fa65370546c5f89b2a55617e7f11731a6e0a85c9446e62928bf8989b26f3117e5993631a172582bcc55937204ab8a8732ae0a2cc5fcdd1b23e51d7e46d3eab92bf642a1)
(br 95
(k 9 13 0x3cc3cd664fb04fd0a4bce42950c62a5e616e9d5e8a916647d525ea067d558ab97b0540e5227c51d3a892cd1f90c9415679d262a15685c9c7994955d1e4a1527b07b54cbcf71523de56f340e5211555bf48abcc1e67729267a3c9642a1242121a3a7e9bbcc4eadd7a224b7304a1142b30f32dd3abd82859adc59bcdee27d2f146cf26e9789528d9eb781cc4508ff2aca390ea12768f91f3888750aa44392755893aad6f0331c15d462756ebd928fd21c609fb2712f3fd6e951fa2ad833d19e619562650e274ab939271872f5b98e18ea91472710a4a8c32cca344addff259090517a28e0727051d457a30cab938ab63c9459a06c112f9096649d2f5e88ea272f81ade62fb042a7a9526a54aa32540842acc44c0d820e6b98d72503faaea6bd1259f87b982a924a60d4461bf692b32be2348f3047b548c37e84ad5525a8cac9788d79840c755621435a8d87035089b2ac9f1029d1464c8a344855a64559c44e946b74a8c46389fc752a12ab31259fa4ec710260c0ed22cc81a569531e5a851514a92d10a4aa0a92cfd155984ad542747fa8c94204871fea31581a8427626949150fe33889194a14ec96d21651ed0b4a93eab3caf66307)
(k 9 15 0x4297b3720c474ee429354563e5e9c42163a04d2163a81a4a545e94913542cb74297b614a84f91e7f214a35c51225a8d91f33a7f6109f2dca9a3c478ab4f99ec27d12a3fd7a894887f9534ee7eb71fe42d0a8fb1cab8ab8fa76a9a3ce21a4814d426d6e4faf4a91534913e47a242a4bd5256e3fd3b54d1e7160c9410b352f52260881902a90ab4796e9115239b04488b71495ba6d8289928bd0fe852c25e90a23cb792a452a2ac2551a61a1c25e61d56a2525fa9750ca47b8c1aa84b522852f60a1fc8f08d4bd5347a6c2ad229f9284097b692445ece448c943796e4f88f31de68513654d1b4fb051242d3518f03022a464a7729682847c96722172596a1455af4e21e68593ea31463896f030ce4f8911fd6ebd236a58a5c96724951d1e73fb491d42e5a854a91b10e22af322aab3fbdc60a7d43311ee4ed495b8b7908b77e80c126a6d120ff05454e3070b18b92f9088f11f2f44ade6246ca4b046988f54bfc47d3654b1c51e922a4fe2f4ae499032f454d24e224cbd44ade4a2049ec75250857b842c1d8e18e7f1268f2372f5bcc425f1b1fc9795d6f214a9170b392851ace42ff11708783ace62f722e25f175d90360882b057a2ad1b13d26e2e20a9d3fca1aaceec190b3d42fb))))
(br 96
(br 122
(k 9 14 0x32ca74acb32f447d4e5f97a3dd670b1258297e0b77da256624f0516efb09f3caad7b0709bafe1627e0e156a733c27d32bf8fc0c4f89b13ea713ecb4c8bb13ecb0da5e93ea73c8cf16653a7d422cca733cb7044acd6f2f14e5bac5f61fc7ba3c5389b7db3cb114f0b13648d4e59a7d571713a12b69a7d4246c24687a7c814dc5c46c4faad4242d4ebd3c841c14d3236a115627d43171a627d96538bb46d42bd4c85d9e4a72cc33d365bbec2756ebf17a27d66d314e1e49b8b966aba48f7095adda6b329c2753e1e692bf0a74989fa9d86558479566d4fa855311156508ab156a1069a751b44897b4e92b3878bb20a9f09f69c7c4f8bd27ca96195630c9f2ae221a689264698c327c6f50aa6370f538a7112b322e978bb09d598bb4d8bd2cc63449961efb13e8791b1125253b0f59b4c53a2e29cb387aad6e16e891f66995699156c521e45df68289988a9c18c7b30c539a53a27d56a167897a744e9029f09d5b8812062c90344ca1c3e929d4f9a443cf34e8879ed5607ba1c153ea915245902558988aba1c14a14fa657f2109b29e0a6785ba6c18639a260aa75e8bb2dca71765b91b23d4e205970523e47c8fc6c4450595a3d4e65b4d3e43d052dc7b98a47c4fa1f1b20a8f53b4d5224a41c1cf71ee619074bd1b5bbec8588fa0a9f42dee42d1b5bb4c26d6e4f94e256a9a92b72a69f30d1e23c20ca9d25a69f40c3d6616ebd1218fa0e9f3145ea9c4d5498389127c8f8791f11f0f54acd5739)
(br 98
(k 8 14 0x41c44ccf41d56810ab53883aad6e678a329cb71078eaac5b95640a657f0316e6997eb3067aadf632ccf20eab4091f11d7da0acf5490f4142ad4e2ad6efb065c14de468a955c1d67390b37f8b33f44ad5259bfc284a3106ab29d9e2cc7710f554cf2549c235e7371fe5599ea75fc0e3e0b35fbcc558ab08f224db0f5b829e1f3d14f2b2259e10653b3c43cdab75fc0e262dc799662de06bf0a15488d5988f26ebf29e06ab83ca4284d37f8ab43c2ae1eb7206bf0ab81b3e261a6a7206cf25687afe3e45cab3fc43d56bf08b5283ba653955893137170a18e9dd5222c498ff3daa54ecf2364e5564e449a2566132ab81addf721)
(k 9 16 0x11b2944410344ca51b2525217a46a5b392a496d264aab25a5e842d7b3904f9bd7a8992c141bc92a1e6e8289f274ab8889290687186a794a84598cf81843d6e2a59e3dd567d92867c946783de92b324b035bca41dd66214525ee79a0a771fa79c7d3e25eb7146cf81cc51211e54b3c2ed1d8194741552ab26281a0a44454c164e4c5ee264a909b42d252155a7d4243cb316f03092c0d6e8916654a845596e5995209f92aa42ad3f4950c4440a6a50827d1285285663cc79a3aab23a79adca99429f81cc60ebf22e3c8559e4aaa66065e85b9564cc0d7e30cab08f95add39598591a48b9fe67c842dcab3ca924cc0c4d8e2bd19e618834997a33cbd264faa904eadcbd2ac8116e69a4854d36ab156328ab4291ab79c8b70f7a0aac5587ba0d267154acc33c4eadc4caae065984bcff4c99e558e30f54afe4a2a433cbd3285ed046519e7fc164b21117678b733e061365b9facf5ecc44756e07b53b3c8ea5e879feb790afc21eb7908c321e9cade4a24cc306f428ea23e0a4151722f032f4cab798acd122f4a92065997a30ccf2ad53250f63dd2661854a759e28e8ba6ca955d24558ab9387f90f4766e7711b9e92f46d3717679491fc55bf4d320aa953c84619ee24cab20a5997ac35385daad7e40c448cabd67cc542fb1fa69845e42a77d97e3ecf741c979e6bf0f76988197a8ba9df612781a0e9f5f84fc5c4fa2f0782a266213269a9c7d9a6ff2fc5f8ff5989930c7daf54e206839febf22e45dfed320e485398b9411fa69d1c69ce5ff054fa264a09992bfc53c5c30d4e3fcf35fc0c525fe29d86b325220a7f7b8bb53af4939038f9058b9078d8a486334d33257fa7d42cb)))
(br 136
(br 122
(br 84
(k 8 14 0xf712b4bc8f829f6c708f7d91f0e30f6189f30c9fa1eb7699053ed8ea712f08d98f3f0fe44d2f2f2cc141f45997b4c46cb22ae930f5b895a34d30ab3dcb305156468f73ce930f47acc5e88f11e715a8419469f23d561465bc6cab31c24cab3c838ac56a1565946a3df62d4792929e8f27baac4e5325b8b20a7aece495a874d38c6e1e27ca4ad45aa8c2ad6a71252b713f46838d256a8f69b5c292ab31cf6287274bc83a26a4ca56e27e85956991ed0623c48ec20f32326697c16927d11e23e465244ed0d3f23d13829653e3ec7d13a3c9645b91f54da7211452ccfc34c7954d0227eb74e897aa6b727d1e3dc7955d261e11e8712347a7c518aeab11e94addae21e8fc844a53383a1f4906bc8ec247d23a288d23ec39498f3f79afc43cf3619130a787b0c55a1e79afcf63cd0f35d461134ada69f2fd1ea1)
(k 9 13 0x61a548d91e9f1e6b319e5d853b4d8613ebb8b835e3695883a7c87afca72d2d7a99ec8dbcd7a7919e3cd7e20e7bacc20e89a567f26cf6bd828cf30c618bf3daf6460d73daf5a729166638fb9086b89f659031719653b1c27d7620dae0d79fa1e7b5389f65af4f222c659ae9f1ae829f6c720a7d96eb31f62ce1e3ec6baacfa11e31cf7659ae7f12eb715635cf7408ab2dd3a9b8296421e91c5d1e538bd22e9f6589b2f449e4655a7dae20a7d9fd27639e692b121e6784db5ccf5a88dad56e1770f34c4e56e879a71b4f855b5c4faec539ae828cb35da64bdf6b710248c55b5d1606b2265946a753ebf9082ad369f1ae292d793ad423ea6468a711a8f11e9b4faec5654543cfb46855b5c4aa928f5aade2e0f30f16efb14e27d9625c836bc144bd6e6584dc6daeb51ee1371b247296b99ea112f54d0b4090b27d3abf19e4f89f4d92f3dd9621e79a04798794fa757e0a197ca45b93f1b6bb4d7a99))
(br 80
(k 9 14 0xf6cf10b4c95667c7440d9e24f0355aec4c8d3678bb24aa4c9cf747840cf22a64aa4c9ca4bdd569f0ab9f8b30c63d9573f7bbcc4e84bea30518630ea70f21eaba48978ab3fc150f9490f2ad5212a4ca532b1e65592761879102994fc0c948a2cf48793f2742cf2bd17a4bd0f438b32f5e613b2761879af48eacd561167b8f7308f2a8a6d3f4920a30c2569292aae1e2ac81a569fc95e60e6559ec8f4faa57f07061ca6564f92b13628ab169891a0a790674daed1e8da7e2e10392c9c485e71f5f92f2f479c5dee25c4bc7b3cd7a7f14982a7c4f8c327e063cc9f49d7abf83b2c92a3620f0345d1e1a66797658c5c43d4e2ad7e67c0c8d9fa33cbf69af4f22c45897e2fd7a7b25687a1c878bb7ba4c5fa0e7b833afcf77e8f769b0c2fcbb2f53a45d1ecf21e838b11ecfe4d90f14757e070745cf217a9b3f5eeaba485eb4c8baec3d91ebf07ba2ebb47a36cf0a3c1e068baad322d4b32ac43d2e41c5ec7d0f53b0c2049d6191f4951d55afc494ba5a9ee4751ecf54bec4c8fe5892107f3c8929fd32bd3d905498d345c99293054f87eaa269d245a92a991264153f5316a27d631719e2473d33d6aa9479512473f22d2726cd324a2c49fa4905496a620ab18b9e44aa0a42c9f92a2e9920e0f3a38d64a4aaa5562645a9665e8b554cf6361527ecf49187b3dd2332e7aa52571509ea932f439e625ebd3d99eb50f791a1f250679272f1fa4fd533f92b54c994d9ed7a2352f59c1652d7)
(k 9 14 0xab34d491e47b96e2725953bec699398290310782a7c83af4f2cb06989d41e0a9f0d38aa0abd658811e624e9d25b074f90b40c0c40af57e9916e5e87b2358e2ac55b1c5e9f5ae27c7d93eb71a6bd658f3216810f22760a26d020d396a0a9d90a7cbd055a2c818189d5e8f33ec828bd96a46d7639c57e0d347adc23d5611ed32ad6eb30f741e8e42cf7415074f893a8b49878f741de6bf10f948d313fb0afd1e0bf2b9e48d0f3a493fb0d0556d70c741420ec32dd3a4787b63a9df63ec1e68aa9c3c5598ea0a0a831ee83bcd7e2ac7db1c478bf6387726c418f74fcaebf55d05ae7154c9409363c7c8f5a88309f6384fb1e4aab098ad467a4a8faad37230812ae4b0f6b8d729cb71175bc6c1c60e4daac2aea62deca0cf4daacb7928ab2dc7e96e4dad692c77d88ac1c55c7c63bec31dae479f6b5028dae4fd4d022dd1e3ec9f1f70355816c674fa3d1f1e642e46d707b91956fb63c944fa520b69f479075585d9ec6bc2c3da9c85abe7d9aeab25a3394d42c5b3ca7d8f315f855c3c55a3a9593f525e61571d4ac2ce4af324a5a6930f83afc2d5361259fbccf75f8b723d2516b4987b5c30cb716acf8d89b47d56274ab0c31ecf246b1e4a1869d2ac3db1c35d8eb5a4bed5295)))
(k 9 14 0x2842853e2761f253f42764a50bcc7f8cf7e96e8d8b73f48fc6d494a85261eb70ff31d223fd062dd1b17ac387a9c4cafe4a49487c6c45e365fbf542fb04aade7a2fcd3276951e65b8fb1e65bb4cab0fd3cce6bf38d064a3f42ad1b4de4af350b5c2ad423d8cf142d74589347cab2863642d03207130bf97bec6397f054c855a3646dfefb17e35d261aeab50c4c8d8ab859fe21e6bc6d431f51b145390f6b882a7c8290f35e464153f2f5f8bf15669861a9e370f142d75189f31cd718e40d13a890f44e7e30c994e83ba6f0f69afde634c3ce26bf1ae8b91b97bec2ada64953a23489a9cd78dc3ca4a4a494a1a6ef35f89d4e51b53c156ef51fe63824e6e43cff9ea92895b8990ff5b9fa17b3d8da254e2367ea5c8da9d421a682a9cb71f695b1c3fda622e7fa9c7fadcc77da2469a36538a5214939a7497fa8596069cc61631c9aa7b1b7d93782a2409da4c15968d84c937a4c15e6a16b859c6c34cb30994bc6df6256b365bfc3fdfa43c54c7e3647cff65a9c87897a72b319687c6c46d12ff7dadc47c46e72651fa8d883245968916e7fcadf6c715247cfb1970563b5d8a43cd718a35e0a2ce1e4150f21eb335c4ebee5eb709f29cc71f687adcd7449531b09f35c8b8c735e5f4982897b5df6cb1664f90543d6e32d8e18e55d25aef319653865c148dbed6e46c8dc3c8d89d2ad3f056ba65eab1))))))
(br 122
(br 100
(br 136
(br 99
(k 9 17 0x89a8433d36ad03debab16b879cac7bd754212b67a3c415627b92b47d9e9f56a0c859ee568875082a506f74fafc52d2747d7623cb2cbd1f498a16789fa5e83adc4d88d5fa7c35d1f49aa417ef31768fa88ce08d7993ebb33e7ea119ead30c9441c4f9271f358932a3071272b093a8c4d1e162936b889a3ebb33ca8a9635d1fafa4d362c47f1cc89bdd662b4a881c51e938f8936ba0e89a84399499988f35d1f4994b89a6c525628aa3e7baccc21666ba4ca8a0e2c5ae7f33c498695d913679ee20e6bd247bc4d628f1260e35f52d6215b513de831f29c5c599ae2932745e2a35c14e66bf0bd97a7f138584ce568f14920e5e9facc0d6ad2853e47c4d6225eb315a55b5c27e66bf08f8ba83137b827d7258cad9e8b11e20d3e23c266d74fa0cb330889a6c8f0a49ee85a165e45497bdd1eb30954292f45c4ad7d1f1f4989f1439fa6cb30972551a3d9134fa3c5c849a349f42d2b1f5d9490f747eba49d2fa4a0d6207947a7c4ad1f4192e1071f4a8791ed1ead67ad495a0e25458a3e3e4bc20d625dcad070f7428b110ef7388f741c7d4221641cfc2a4953f9674988358cbc12a793de961066da0c7d66c312a508ce4588f30cb708f99d42ab5d8a8c5d3322e8f08f8b9873f1562b50e45cc347c7d6222e7f27699afc063a9cc62e8f04391eb38b8955589561c7dee1426909fa555a0f3332665ccfd367b15a2147f08f99a7e8b50ac59efb)
(br 139
(k 8 15 0x25c9f04abedeead23c5c88d30d1e2ac9b1234d95f89a3c51932256730d64d9e51eb94faec2e5621567f8a9452e52946d2e0b93fc54478795caec8d9195cab63f8f2429452b71b3094546ca3ab68faacfab14f89f26a97a5442ca48790f4b93f1b21e3f87f4faac1fd221fd0ab90fb1369225efb1f6a5c7d2a2bb1f5c93f89a3deeb3045a3e2a11f137b85eca447aec1f53eb14d83fc544f88da53492535b39ac446c4dad92913e652ac26a3e922ac8f4a52a4a626f75987d8ff1512fad8a8a3e2614949cbdf6f70e67b93e0fba89234945ac572b704bce7294989fca51b14621e9b8d9562a6a6aa27108a9c56b4947aa41f5568da7d62d70fb44d1e2c6521ae5143ed46269f5589b23c8b54447a4649c7c27e9a2ce79a294ba8c4c24e5e5e8b145bed72cf)
(k 9 17 0x4d9ae172459fe2ab720e5baec4bd6e21e7725c7dadd72cf17e6b85d99ebf162d739844da6f72c41f4995faec938d38f8699f49989b3d1e1226087b1e47b9f532bb0d355cad23c3de267b9991634c8989b69d9532cf09b35cfab155883a3ebb33c8b5c8b12ec20ad758c6c2bf074c96e1e47b23c8b2659eb995a7c8389fa3dee3dd861ee8f5b88d9331fd560ae5b987299fc2c23d3e23e3eccca9bed564a4ab6189f2dc998b761ca67ef75f89f93f7d89f99ac49189f24ea6f70b124d1e5196f291ee0714d87d1c51f4912347ccc5bbed631b13221e998590f23d2658aadaea9083a1f4954e4a7d9862e52921e83aac459d6162369723c47a7e4f92997a1eb735d2627c4fc9c54d1e5cc3c948f327d73075d9492dcd725e8b10f5ba0ec3115a4897c6d6efb5884acbca9a5e8f1872909f5a9f6b915615c8f2ad1623c9516d47a4cab7d92f12b1b4a4ab61cd45ca362d53e43cafc6ca096b275582acb993d04fb5b9412d42550e49bee5e4bcab4a449c6d87497bacc679f63dd6609f91bdd7e3dc4c8f6d71ee15e16bf13f92adc132a35f8994d942cf9487dadc3ed6e2ddeeb309f7bb5c1167b27deebf8d87da26f723e23eb3292bf285ef411ee43dae22d7f0b0b33ee1e7b8f76b90b12a1fd16f75fd4c9f5582648b3fafc4bd164c9f6b71665f845addf61f6b74cbdc2851626df61fca4c544fe8695a3f294cb3d72bd)))
(br 148
(br 139
(k 9 15 0x17a9b35c284b5136b9679ae9909b156a1679ae17a9b0fe67b5d46284813bd1f251666b9df1b035c4c58bbc2934d58a3d7208189a34122bd0e6814999f2f149a6ac49bc2d361de9f98644a4cf71de282489b50a92c2c468ba237494291322677aa4399133bcba7bd269ab15987f33c67c9426c7da4ac452e4a52d414cc2daeb70a12a4b14786f1fd2b14b47c4d6642d6e0feb32dc8fa34b112a52e4a2e8b72ad330b6bbcc598b346a5e2cc97adc59942c34486ba644d946555514ba245b966559fe161df2d2ac98aa2508ef61d7d7623c40a925d3bc11a6f3bd6635cb73bd361525f4dd132e4ef4788f05ca5d666b84ba056e9b1f9373bd434d0ab478813bd42525353bd668558c1c2aca38f89114655a0483a5631e6a40ac51e16eef0815b98e67840962b7779f433d2233d024dd07266ef58a3ca8c7d3628c1fc932fa568f95b1ee5f156b9afa0442d6e47dee57c7bd2d2e910810e62f481449fc4098e4b97eb7412561bc4b840d7d6e5fad85ba3e95d7c4b957075cac42068254c4bd5c27a977bd2d2224440d0562ef598bd28c2aca3a8a044d8931368d27a9bc2d6e51892a9277d2d66102cf55a44216994083f9de91599562dc48acd7a5a826d6e5994681136bd44d05ae2e537172f70be1868f9586d8f86d9ba0ec70bd49912d70a096267598935d87719c8f61bbd42fd)
(k 9 15 0xd70992ecb589b3c33e2683adc7b96e41d0b6b846d3220f3308b1ad6ec39fc2c8390b285fa42cab4fd32102992dd86f75faa47b854e169b2adae54c55bdc2a4ab285fa4954627e7b95d330b5f90b136fd226495364957ea367867c4d072164fe0e44c9fc959e9b113679ee226cf20f0b3dea62830b9fafc838cf2fe16d75baf485830e172f5b90526b0b6b88f27e4d686fd186b77b905046aede685ad45092e4ab0e0eb30b15992f4d97e2cd1f2fe1612661a4b0547854d560952a49b5fcccf70b142c383892a8254c939bc2dfa2164be262d60e9b27e42d079290b41d86b35b858c1515037d0cbf9fc2c5f99e5265f130ab2a2a1928b15a93f27ea161c1de6c711f7e841d672f79826f0b97a6c15182cbd0792986b35b8f320e16b1f7e9e69b05d79acc5896aa31253fa7eb76b9372670725e4fc9bbcc98cbd324ddfa4dd2f0d661bf49bbcc30e6ea32869288b30e6eb73fc2c47dfa47de683aed7e23e990a32663e28e26a10ab4c927518a31024bd3f98a656ebf16e102bf0815fc9420d02b551b5d9f0302ae97acd2e2f5370b5b90b0bb10abf85c1c67bf66611b39916811028397a6127e8da0ea4a4441c45926b785acca911e83a864a0935cb4c44cfd5cb3c9792e8390b7b99ebf216bb23624e2624e4a26c40a2c7327e9385826d7a2e44d9f445b5d030ba0add322fc5bacc1eebf4c90b24685bdd6ea92c47e90b83a8586ef))
(br 140
(k 9 15 0x13ed73bc11efd77b3c186ef7e855b06071f19e6ba071516e2a68f16eb94d53e17e752c55213e23d9e5b9415f986fd77bdc638559664fafcc7182ef5d849d833317e2fd565cc0c0b147b0666ef0b15b93f2267dd455ac7678d72362dcd320d1e2c5732b13f568b7478611d57ea925611eb98d841a3c5bae65eb319e5b95f23e360835aa668f97b1c173235b88f4cc9bb0d8231cb91315856a306ba99a3e5eef7bc146b98e609fa047bbd82fd0b7256fd3053e3044162631df7250c725e56fd47d45763045089f2a454b1d6226e8f13f4d6085ca7c388ae36b1ea2fd8f92f2844c9461169b5b89b116b97ea44458a39793f13699a2ca6a45fab116a55a0a122b92acb58988f1af255181726da6d4c639732f2c56e095a98891f53f2518f2f56855a44b108d2446d47ae427d262c51ead26e55b5dfb511463bcfb35ce62a353116b12e61ce469f478ad23c9b2c49f55b059e2b47dae40db13a887dae4ef44d628f12213e44d1f51308899de8f2e562b31de598b3558bb2acb309f1de89ac5674d47b0423cb75c98e282a8962b91de2c5515ca3d672f28a31c89a3ea212637a3cc32ac2fa26c75088f4ad2f598a6ac424c4f8ee36ace5e99d4572fd7bc5c5b8f7172b759859a7c2ad66f711b3a9eebf1565cb3c8d84d2c556d79a91f2fc5fb3c17343878992fe6eb735e0626cb31ae2dcb35ccbc4f913679af258b84a936b715a0b236a25455b8b72ed82730cf2ce5e2cd6eb92664ccea0e649adc39b5d331b77891184892c4558894f89722d6235cbf3bd3f3dab48b9360be37cfd66282610da67a24b177add8f0b)
(br 152
(br 133
(k 9 14 0x12587a2eb31174f892a6d6eef23e45c5bcfd661e53f5f8b333c499369faddde16e7bacc92afc93a2e2464d92b5c1396ba6cb3609255bbbc2dcefa597e69c1ea6810ef6188ba8c3cc4c916a33057a9b678ef17a45d033bc5ae2f3f4c9173be0e9b5b84c95a77a5c608cf3ce662a5329b1518b87517a40a2532b76b8c12065ed45151525694151860aa4a3329d57f3717e2cc30ceabf09b27d32d79a84d966b70bd9bafe7e27c83a6c2e75b4f93f87acc4d93ed78b893246a9a6c3996e4cd534db5c16e9b3aafc2de76555538b90f5eacddf1b17e1aef341c6b9871b17e26977259a859adccf23e93951454759bafe0626c56de692acc498b18d9e6d71153fc1e2eab162598b11d5561367b1365594c92a2e732ccc383858b5c928859facc8a8bb92afde611783a6c26a7e4aa4a77acd6e1367d30c9fa2c449623ad044490230c8b3ac544a8bf33e6e2fccf929ed5ac7)
(k 9 15 0x1365fa7c67976bd1321eeb75a9872b1ee30d62ef19e4dcab8fc0c13767a6c67afd7a525454948aa3ec3598ab4dcc78390f33c4be2abf17eab4dc4bcc38ab1e06f318e2ec1de9f929037d8ef99b3c549def79185ab3c599de61bde1f0523e2ec9547d374788db1df62c41517da358ebb8389f07f7dbdc2c62a3edeeb70b14560e20e7f1868f7db1c958932ddf6cf5687312e51916811028f09f48a4c3ecafcdc4566ea9c1d02b120e23cb72b62ac71074951e41d8ebb162102b155d8227d539290f3ee5ecf4d8c716e31cfe1e67f08144adcba30c5d56811e7f48ade4b1509f2351e3cd8ebb0c146d3e6384d5b8a9d1c204915b95b15a4ac456cfb09547d356e25425e7f23df7532ad8216f0f27c56a1e2ddf65f21e153537da3e36f7598c70f32b58e9ba371516e54e4a97b3c2ae0e23cb74bd07a9899d2487d6e362675d545151e6c718247aa66eb16b92509f679762ecb161887ac4f759b04678bb879eeb741c598b37bc6ddf17))
(br 160
(k 9 14 0x77c7c55850bf53e2f4ef5bbdc5d9ee8f97a2c4f777c3c2fcd73be3f030b95b8b716e2ddeebfa987d9aeb781c546b8c78988face1e35c2e64eb3045a3e4ec718e5fa3e6bc0e2af31de898bb11352566f747e9a1671f2263dd66b9226c79791347c8faacc7798c71debb18e5594947bddfa0e25c97b5116663a242ccab23e8f14647ae53e16efb23d1f6388fa3ddebb928c716e63a3c7991e4dc7c13647bf58e23cfd11f255bbec938b99795b47de649c47ade4a13e814bc2058e204ab4fc95fab315a7e87ea054622d6e3f5560599fe4a9bbf58ed78ac5c6b9722fd1f35d561e72d11340972798fd1aef31eec155cd56647c9b92559adc9292f4956e15640c964e1f525103159bafc17e5ba066ed78182acb95bc4c4dd6e9b0f33f5568f89f54cab899720a32ba7e4ab30793f5023cd56d78b8f70b3285565ca7c4bc97a1f254d897a1f2559adc979e67ea4abf24a12f7e9829b2de6e55b5d7a0c1598995ba045696eb90c15e9172f45b84d6ba650325779430eb1325e9ba2715089ace5e1031396adc01b5426f59cbcbf89bcc1b66e2fc5fcd45f9362053559cbe26fd0bf3bd7609155d466a0d77e845a2627173ccab408d7284f3136b75ec958f0b)
(k 9 13 0x3bcbd3ed9f131de618bb0b74d9aecf92c3c6b867a6c8f3eea635cb71ae5b9eefb30e571520e6b859c1c89b1d7626c2e57a63c4d9e41cd720e87acc6b99f2b0c383a5ec78abcc2dc9b2ce1e2acb98385bc4d8e28447b05de1426ba663bd867dc8c1f68f639ae25efb30d671b7b88b4ac0f69b40972bd15a2b4a1939365b8b7284ada8b1c5aa6689860ab4a192bbd9f050b343d6e166f743d074f822cc19ba6d9e133050fe67c95ae0fab733cb323e59b0e7e3dc83a7c2e6262e63ecf20e7bacc928898d8cf55b5e6a0c38fab441cfa8fa6c5495a55b5c92a3e41d1f26cb39692513659c4e0a26c36a66d79ba0483a3e24a4d667074d8b52acf36b8b5495669119e41e664dd1faea7ea16389b2b4d71325e99e82835c39adcb326c96e28103e96a9b2ecb3838b935d32265051ae59c956e911321946d204bd44a843793e0af255997626459977255b98649426d6e8167b05df0b))))))
(br 136
(br 88
(br 135
(k 8 15 0x9b079a4b5c5249b5b91ecb1f6b902debb191562ae429911e6795623cb75ad253641847906995c89945d96264b94645bd245b943214d54e9f1072f9062653646c3caadae27d9646c859564d50b8d9e54e264fb29d72bd1313ec8f236c3538a324c730b7399471b2adae2dc9f16722f31a3d146b8795391f1b65aa4a490b8c88da7c8d49cb72a51913e47b2c3dc8da7cf235cf755d244b8674653e5bae62e1498d972b77d93525c8f11ecb126a389325def496193f1e41e60e33aac5bae45ba162deeb1b11f9aa4e5ba3254a3d4eb3)
(br 125
(k 8 11 0x912b459c7c2ed0e55897a5c8f14f3f61c1c59859a1c599fe8e22c9aa32b3568bd5dbdc4ae42434204a98aa3e2e11747cc5ee51d2b97adc8b88bcc5337b8f71159891595c5d1e28f171eea3b0e7e21ca395ac38fb1c4fe1a51d2ba49174ad7221b4727e51d3f5ccad1626ca714e4bae57a2ec3fa0c20e5719232a7131257353c84ad073f2ba9acce32ad1199a88b4d43d91e7f177199989fa8e3fa0e56b963b3c33c8f4fc4d9e69226ca71372f33d7a09e53cfc47add5211f172ad8ed7)
(br 140
(k 8 11 0x2929f11f106a732d3f0d14ea4853a26972ae661ef4311f44d9f5d23f0d41b1c2ce2e32cc725eb314e45d669f7b841b1e3f6317244d1e3dc23e27174d933659175992724e8bb2c2928f8bc4c5997230d071f63aec32d3e22f295b897a2f290cb2be8f8bccd8e1665694e41b1e3e27ea8c348b87b99849d075186a7c1ee66618a7186ad08b30ea257e667141b1d9f2b1274d5568d841bdca4883244c1aeccc93a561d667518691723e9fa9d662d45389f99c2d524a497bdc99c2d8ed7)
(k 9 15 0xb329c23c9f59a271712759a26f722e1493ca7e4ed70c761879539325cc7c40a1a5e85ba6ca74f9172922dd0b86a7cbd6b8a11e58e1366594e29d9ebd19627e914ad4ea9079a3c83899474ad4e24ef34bd96c7a5ad447d722e5366591f53826d7abb7b88ba3c1965ca062e54a34a493e27d4e4bd96b55b8b5142285371709fa845cc5e568b1173c895a0d13508994cd174d850c5d722ac8f53a7c4ad0689936132975c92b53af59e2d411f27559365bc5c5385bad69245d0d22f493c91b2ac524f30d4ca7c5a44f94f493ca524fc4fc6c5ac3532bd047aae6623c539968d8b83894f1f10d419465ba7c8da2a999ee8f14e388a32dc5f16e51a7c94a667ba3e933f5aaa5af23196539664852b11661ace5e13f59d1c1fe8eb7196526261365bc4c8d96eb324ecba382bf3152646cb99a7e2e0a91e679989318b93197b2c5a96641841a7d3f5386595245d735f4fe6694cac1073f29241a7d2fa3a5211e932ac2b4c63f9529f99c4d8e26b170b71667f0b918ebe2cd2e55a7e2f470c723d6a5393f61ca422ca947856a5c7b30c5251ef32ad8e0fe58d5763a0cab4fcce0e2931717a11b55a7d325449198f3f2465592f1ba4d1c2f4c75a891cfd4f296b8a72628d91729e4e22cc309fa49735b97acc4788318ead97b2c2dcc320e7e938c72ccc397c1c2473f4bd7a5998e25e91d244195639a653ed77b8c725627e264ad4f352f445e26958f722c86957174d9134ad4e45daf49226958f74d9ae53ca49588f20c4b92741cad1644d2b53ae59f05))))
(br 103
(br 92
(k 8 13 0x1052565e98ea121e43d3e21e9b15a9f4b847a4c4fa6d422ec87a472b29c5c20e0a5764608f4b89f41c144b96e23d3f232ca97b4e564bc97c8c18e4e8ca469f5fa2c69a562fe862f49f34e3e868f322a42e532343c257295eb4d4245c85c345f9064ea7e329923e959134ae0a1a49191e869d516133594f705638879ed7a47c9b1430f0914dc1423c3ca470d1823391f1f3a886a0d3b194fa9c3d91e4a6324f83ba4c2331f23d272f23e9f8b8959eca88f27ea4d050914992b3d87b34c658e12b3d9331913f2307b94c161ab50c78f8992067e4fc63ccc6996f2b21a47d3363851d16d32de5765349254aca8a8e09b95b1ecb3f17b0f3d8930938b85ba4e569509fd955195a2c1cc9334e1e95af65efb)
(k 9 15 0x27c4e8459ec53a7cc355a53210ab11f194f899a3d87171e649d1934cf629e160d2d30f7194f8698f24ce329f3cd7e1ec9f5d8fb48cf742c20ca79fb4c9ca2e7b89520ca79fc65870d143349868589cc4e0a28e7bb0df61a49f23e29cd2c308799a26618619a506ad8cb1c4e98e8689d4ac7dc34f631e724849294f3f45c44d2b829a67b94af42fc3497afba4822d7e53a7e3209f5397e509a46194e5e90f14e4dbee2e7909d45d3f19a283ca9c30ca74fc841353ca32a74fc5d562f45f94e690d2d31766bbec50a0a26c691eea17dce45085453ea49855a82949919238b8a4c8c569274fb4d4e1a47b7d9e45093a0794fab49d2ec661ac116a17e7da2c55a86422d45acbc47cfb7e8958cb0e2e2d4bf136539cc48cc32d4bf20e324652b69a3c6991911ed353816cf2d32e250e1f195fa740f31f8784e9a71f8c8d72864223e899ae4dc662eab4f84dbeca117e39c5435d6a35d7e285a7291f620c795fa757a4cc792843f9fa1e4a14da7c4a67f0b1fa25e86c3135959470f653cfeca4fd174ad86fb25615a7b999264ac7722d060ef391aea1bdc29d062ed7f3f858f71425f8a741cfd860d75a9230ee3dccd7e49cf7419840f3335f9d45f92330d4e9d4fc661a99))
(br 97
(br 84
(k 8 13 0xc747d0f15a8fa1ebf1667da2e63a3e47e1e9307f3ccad5b8f320c41ab58e414d322ecb4f88332c59adc83966525969787886a469932c8f9965ba7c42d154390583a3ead04950f3382a3ef329251d3f858712663f0f5fa744a49d31e7e435666594b48d7e13a24b3f5bafd3e20cb31063f83f906994eafc4b8938db2e1e43cfb2fc349330d07d97e9921e7da1eca3eea245e2a8123220e0a7db1c1e62e1199fa0c419163fafc2fd3e794c9494d45997e2f9073f82a755af704cc1e7e5f86393abd3049f92995a32998f841cc7419a73f0996988313a998cc7c7ba3e2648f93282a767ebf5687ba2e5467f0522e2b44ea663f191ee8fc8d3e26b3f34c8fc6c4c51f11b35a3a761ea7)
(k 9 15 0x832b441b1d1f2fc4655a9f15a2553e25ec7419848c88f87845d5b1f7b88f63a4c5e91f43d2e20d2f15b1f6391e2cc5997b0f21a21e7ef35fa74879174791f41c8ba0e8f4f823e7efb1f7070d247855ce6823f5f645e331f63aec4f97631e7294894c343ca7294cfe1623f3917f297e847a7da6046c5d769521eb323ec713347d1e9f8ca9c11e9f5d8832ec2050d358c283a7dee0879a68cc7c82c1d3a9f0bb5aadc55906698438fe1fceefb8b8fb2331f86bdd5a0974fc5d070a1a7d3b0f0bd87bdd960ad86881102614fbdc2b5164645b91f69c8441519ab91fa09a7354f83ca7d7a9d5f8479565f847c5cf72331f1f73f5d9174d52b87a541fafb9f97e1cc9d09d7daee3e3dd1f2370b87af448cab8b8d308ba375b9aaac21b199f93f46e6a9d7b92b256851564e92b46e6247cd61e42d2308f2751a85c3c20c7347b4c23d1b434c22d7354ec663e9f53a64079b3c2c2750f1f1fa47e331741d3e5b84093a4aab45ea845596e13afb2acfe2dc7f87acc435066986b41c835085593b0f13b050834ec65669f7b88da469f13a86cfc69c1c2acfba896e3edfa4fc55a7e33171194d5ee26a699ea170f011e9f69a84d226a9f25455a36bd3c82853f0b142fd11ed34c89f09ac6d0d2753e998cc7d4ec1))
(br 91
(k 9 16 0x1173edee8296443c7bb4c92a5efb5997e07d956b332d241664f996929d15632a154e69053a7dee4893a1391f72f59bdd0b3ac641a65f9af3f9286bc662e0bf2b696d348c4ec3cb509d87c5c8388f8b8d307f3191e46a761efb8a8d72d52585897a0a69acccb123a3afc8987b1ad7e43d96b509f5f92f59869accb0a52bf9f865ad4ab63c944bc97c150f5990f65c5c988458f6bf23d2223e722fc34a3d5a45d538791754cad2a68dacc82a2e8f97bedee23d0f09135cd252cea8791947886945051d53ed31a6415224fd5a41c914fa1ebf09f5e91b43448cd36bca4d2b510f27ad79fa564ac6bcfc9d0d79fa3e4a43c8f7d94b8ba354ea911a43d264147990f5e93f43d668d4e869cfcad0939fc3dee24c9d0adcbd6689bdc49aac2cc87a3e2a13e87acc4fc4dee8d8b84d99647c8c8592f1369f23def1909facc8f41def0507bc4d071eeb39fa5e454f747b4c08f93d062a4361649491a82bd435eebf4587f4ac3fc5c95c3c11b1792a461d4878eabd09387c5e5ef77d90f0b347a1eab10f348488fe47d2c8593f86a14ead31f61d49186afc9c93f959134f91e7d93f1190fed39fa449f43d668d53ae413a8d5e89d4f9192d4559a65f96a6917e41e42959259fa3449cbc2d65e11e6bc8d1b179492f41ca9c3c27c3ec3ea6bf15387bec1ad7e97a1e8384eafe8609b31c3df7211a67d8d343cfb4688f5acac5055626c87b2c8f4686b23d6a235f7178a8d311aa708f45afc4d90f6594e27e31c3c9f5f887aa72f7daf4416ca2fcb5a9a822fd134fc3443d9621f414bdf650447a344ba7e27177b8b534d0f1ae87afc29da626d6a2335d13a94af57f3f20e5589f5a8b5465415fc361699)
(br 94
(k 9 15 0x42c53a7c4390b559267118e5fa161765d4fbcc5d8932edae5f8bf35ca9c3d4e7b08b3f8f713da9b5cc7498ab1ae63ad5764351b20e87a3eab31d4f391ae5f9238b94e29cbf5185dbdc9fa9c1a73f9294ed707f6bafcf7290ab35c30a7cb2176a12ac50869a84c245a7c1ec868e69f5089f55a9cf2c113e6389793ef720a7db1d3643c3fa1ef71265a9f6c710f8aa7d962169b2ac7da4c7ba164fb043ed0f49b2dae1e48b086a2638ccceb0b153558919847f2ac7d9d492c3cf6495134fbdc1169f65a757e2fc21a7b5fa0c3d9970f24687b5c328e6639820ca4ec8d0f65a7d4ea913e3dd360e69f21a4353e9b5d90f0975d93345d0f4ea7c87bdd9624687a7c4eaa64690f3da1611a9d4faed4e20a7dc34176b586a3661093978bb0f6a79189b24da7296b90f3cc9494186c2c35d0235c578593ef721a8783cc353ea710f8588d42de623e47d0b9fa0ca0859829dc34c9a794fa757e9919645c79a744c996f71262cd3b0f4b882a1ecb4f822c9f99a74f73ed8e1562827d9d4f68b08385a644c9f70f13a7b8234ee9d4ca7c12e4fa3532f35f87b2ac558833dafc55a1659c3c21a79284f64ca7d4eb9)
(k 8 13 0x21e49d0f18254a522a50d27d33475fa7486a2e6395b44d1741d3e0b3a3c1cd794a9c11abf63883ae441d274cafc4ceb645e26a74faec434b345d1e22eb387923266939664cd8e54d4c5c9065998e2a6634a553475f91b4cc6992741cec5f9ae598b35c9331a659c9d4f5348c2e567174fbdc8389d1527d5f9ae638692e45ca362e11b5998e9310745e1a44d8ebb1495f8a12ae2e45b0445d965f91727e928fabf2d63e18f2510f65c5cb58aa16a911a9ea1e4591731c8b8f643493c5cf2bb5aae53e1a70711721e69973156588f94144d1e23f2343d3665c5c4d61f075da7cd713f5d91f077a0c2e1a08fb4cd246a74a5a1e8687721e5721e7f0b5490f4353f0978fa0ebb07923486a43418f8469a71f42e7e9d4fafd32f3))))))
(br 88
(br 148
(k 9 15 0xbb16a91a6c936ba64509665dbf435cde18f2f35d6acb20e25d6e6590712e3bca791bf6565db0c2ce0e7782d4ab83b1c5c93653966779173bd2e5aadd2241cef5d85594e4bd7a77a6448dde5aaddaf0b0cb99823e56b718f0716e63b2c5e88f63b5d6a2dcf712b5bc1c5da56ef618a306baf455b1d6a2ed87070c75a986cb16a3bd762d4b33bdaeb7b081fe1acb06f30d67070a723d163dc1be932f14e48c1d66b70a744c5bcae3611b1fe8e932dc41cbd962acc32046f2de0ec70b930ca75b8bb29cb70f2418de5bb0e0e12733256c365bbd0a06f86b2c95976a38df0712f4d92b478a754adc65a369f95324e5ed71ae30e0e21cf713ad7658869bc18def4b0df3f0b94593b215bbbd33051ae40d2b4dc8cbbcbd4c8a709ba2677d352f1714e6bad56e48c4354eb513726e818ba065e9de912edfacf1562e8559069bb0d0220461acd2e40c83cfc409531711747a5c2f93616465a04a947ad56e4cc81ad428d425a9571711791881a2e8f1235188f5bcfd6aa922eb36b883c1450cdc6b9665a85f11649cdd424150d41cfc6596635c49b2d6a4b8b5127054191320c41c85432f22e41d130c53f62e86cdd424cc812de0a08344d02a113f4191765a6e3154989a4c49902205ae4bd1765aa56a8f6388fa6ec316e7e86ba0e06b525618a4dc366e8b082cac86cdd1350b1d9ef3)
(br 140
(k 9 16 0x19663cd45391e658f75bd352f1563bd76434c795bf431c9f22e5e266bb27dfa116c340c45dac609bc7b91663ade9a11e458a7abaac9b97263cbe6a3052f15afd11595a2c568a7266836091f3bc47a9c539175cd35fa9f91b3c5486bc0c6796f0d2665bb1e8611f4f9af0d27ec71ae35d32ef8d87798f5d16645daea9978274ab4f96663d747793e6ba870da09171ae2acb98ba7c1565ca7e2e4fd2f7b8b929e1e6b8b95bacc5cbbc568c55bb1c46dae518d7608d75baa69a31c41a7c13ecf2ccd74e97263cbc599de538ad638559de4fa65af1b07319e6ba750627ccf55b066b0b09bc2d337793b4ddae3dcd78d8f76587bbbc65b1cd79789108f266cb77aec4bd66d7b58c7065cbd8e32d2f77ccc639ae0d74eb05df0b15a55499cacd760b3c6b89f4bd5a2cc9f0b335d069d0de41a3cab6086b94e9f8d92f30d96f79a897bbc77ccc4ac8319e5ca6ca72bad74f9521ae8f2ba23dae61cbddef79184fb5c47bdc7bb2c4f89f7bc6c778cb2cdee13e8f106cb638b331daf2f4986f27eb315ac718e45b3c33e6e18b3b33c32d8e59d7e4e0ad3158e9bd362e31ccf97d444de7e535de226599df3f97c2c21b432ce4e3be462ccef9791729aa0a92aecbc18d732395bdd6f05)
(k 9 15 0x4097a4c9530b13254bcc33cb335c8da9e1635de63cc8dd6429d965991b6199f350a7618a4a7ca73bd666b8bd1cc8123d9626c8f67d362e7921a26d072cc27d0d2f4f2a7859e626e83a3c9ba6c879527b8f7a4acc4f90f5989f5ea9e2eab0b733c678936baf43c9334d8bbec166a730e1e4ce462161cc77ace8e99c1e2e11e0df17408ef0de5ba9cf30a74184fa9cdf0786de5120cb4f89d77cd432d3e77c34538836baf53243c23c9f6594f27197230cb878b332ca73a93f1754c14869163bd867d8c31df033ee5e22d133bc4ca6c86a9c9f8a745bec1228b7dae5fa46c7dbf4559f7070d78789b22df6234ab116fb7eb3c878d77d89ac3e361f735838972acfb285fabd8b8cf19e8fa2626e0e2dc1fa9b45b3cd791a5c6193e6b899c8d376794126f5919eb963a844f90749ca12cd8e265176baac5b8b332e2e20c6796e9b32d322cccb61c3de618f2f081318cb37c5c87aacc30d731e5e43cc78da4c8d883c351b4489f916ef4c822dde995cadc6b856adcd74495245d075dd44618b77d88116e56d245bae65e79b3c448cb26ec1379491e65992f65b1ccf0c55b88365bbd07458398ef2e567078b85c9232ce931b085305670753883bbc4f94ecb1366589f5390d2e5deb723646c9f3989f25c834e91b55b5d3347056c6cf313e20e5ecb63840d0c53b049b9472e445cdd36f3678cf30c63cbdde27c77b0c2e50a2055ac70831bdde20d3ecb83cce0b21)))
(br 96
(br 130
(br 140
(k 8 13 0x15753a7c31448d3ebb93afc434b35f899cd52345d3ef713e2cd0d45c7b0b3adcbd8a272958fb97accef24a8b923538ef2fcd34ca7dee25f171666997f3f122175124e88524489368b9434bf4cbbe16b7047a9c23d2555d4e65a7e2e27c870eebb2aea726e8693f2ed3b0b77856aa4b3142435324ebbc8d9664349d77a7deec315626e7b8ad999ed2f30cee29cc30f6979869d7793914e4cd3b2b35d16113594f8ab2e411e5ccd54e558d74ea2c5189ca3cb9538479af354bd3aef09ad5c61d0eb29f3a8869729f24c4d5729117222e1aa110e418832c87b20c99cac41b5d16116bf29ca19ae834fa74a2cf)
(k 9 15 0xc311e86a7c3166a29e1aab2f423d8614f352059e26a41e1662c5d5633ca75ed641a637adc4fb3c7b9e683b0e1a14653b0c9f3a9331a63ccd726c9f37adc4d95a5193ecf4089d4345d93e3bd4f3313e3bd4245d334d8c34954ecf1363bd666b841c1d4f0b5ea245b88394f0b3dd861f6bf5589f29d0b5e8c513e5bbdd0b40aa45e9de2ad3e41c34d3e27cc35dbbc5dafc2ae4e435dea7998bf17e86adc87a2eab6289b29cef34cbf0834ea1ac321a8baadee41c434ab5ba6c5bbbc5b956bf13f398bd4e883a7d56a71033bd0d5b887a4e835eb5e16990cb839de27c83a4eab5f827e0eab0a934e0e77b0d4e1474cafc26cde50437cbd7226e5c8519dd7f2f4cadd8a1567f3bc29d7a13e6f5b8ef61a242dcef3161a35ca720cbf4e9569913eb95d93734cef15a27543431539284fa0c9ba851635ca126cde2dc5bcbdf634c86a85864dc6953a2429d650ee53cccf624c2ae8679a2ca7348fb0d24d9428b978a74fae59f211564f98611e86b0dde2aca715613553aad3e61c1cd708986adc5b986ef5d861acc61c1c434ab1bd3e87a9c5c8b959a1ab717a11253a7e1ad710d538a7176892e56e4dd0d61bbe1624247859a9e1eab0de1bd121366f3ed0225e91a16ef2170d21aab4cadd8a136bb13ed732cb324646d2339a9c4f92749566ab0b9928b93bd322e493c34ef4ad4e7dadc27e3627cef918ef10d44a7c3bd12a1328b327d56c37b8ab0eab91ae6188f26ab953a7c29d1226d02bd09b2b4a79193344c29d33919a51e15a834cd0226689a9d72ef1ae95a160ef509366f99844ed6999e45ae4e958ad216666913e858d21a6459746999a254e15a7b9ae53d4df61ee9b94e8961c359f39))
(k 9 14 0x173418f8449734185a7c34d178f8b33be16255417bb0c18739968ab45d393cb3c5d9195384fc643bcd55602aa7d4d53c64ef5089f9df19136698ef1af0d5fd045090f2853911f4353f4103c9070f549de4354d23686cd53f1953b0e160ef8582554e792aca18bcc44f9de40c95a06958f8ef858859bca11164faae2f19053c2c55c5cf2495131a655c2e7245e424cd2f1ee9f30c55c5c5f9de20c9f3bc8f9de86a9e721435fa7e1e6bc2e33356790f34c5c91f2e5a6cf35c27d0b3c8cf0d34fa7642bf0b98f8c55b9ae42d0313a62c357f4179a648789f30e1a14efb286429c8bb33c4deb23be82a1186136bb6b8bb5b8b767bec53aac0debb538bb6b89b6786b9cd1b1869d50850a9d57218b88b9861334130e3f0f2dc41c4d5234f91fa0c35a6d71a62273743542cf798a92645991b539e414e5d24dae878a733cd791a8454aac598892a4996bb4c29e6e2cc8da9cf24dc6bc8c35e46734354221eb321e8fa9d5644d0713e5056eb31325993ed769ce616bd))
(br 92
(br 103
(k 8 13 0x142ef18a50c5c40c29c9f3be1611e9d4be2e914ccd44f8915683148a915bc140fb8ba35fa1fb170bf81a1e7dcbd3234c2661e8d798468977d9174fd432f1f68badc26ca727e46fd103436664dcd343c87a864a34c35a344ba8532f35e8d317f430bf4fc95171a692a9c63becb289cb151a45c8b314fb97adc418bf1a69b13e5093a839289a9a67712ebf26e9b99bce0b2122663a2e818c7828a12d5054082468d8b923466069111395a2e48e06a108bcac89ce54217f0317e69bbcbd48a432f4c82ac86ad50290a0c4caec6995640d6a1df430a781a2f1f468287655257f0311a8c9a6ef4c9231ed7a917e91312e69cac40d7e55a0a4782fe1689af4ef1565fc0d323bd4e29a62a362e915b84352b21b3750a0426e42485430511a8290331d43252568690d40c44d0b40b1d42b5242484a1868bf81a65e729)
(k 9 14 0x1173dc2cd0d839032a57f29083b161e2ed3e46cbb5fc848793e315221df130d73f368ef1de86d05320d386d0483a5e34e7e5f897246aaa35de9194831c6f48cbc18b3f27ca4ac32f48897ce52ba0bdc436822a49cc35230b10f9c8971be5e5545991749cfd1a2728b45c46a9c40d1a25c919be5e99a3c843bd2286849cbe421d48d2454e11e4bd669192851dde57e561669185a04489559cc34939de9c89997c86832982adc489234f8b732e1e14ebf31c538994fc1c4fb2e0a17e831461eeaaafd3234cab2fd251de0ff555f9a6995ba44538a751893658cb29c85afd32264a0cac4983dcde5d186822ce4a915bc145b9422dd571794af46993e13f05638388debd20e4f92e995f8d312e4fc3cbf1174f9271670f5b98e31c5ba7d7f418a8a0a7c20e6f5e932bf8f887a7cbf06f4fd0505035a3493d05054fa657634c2ed1eab31c13b0d13b034cafc93a0e8b846c14d39f89d5fade52f3))
(k 9 15 0x3f50b0c71faef5dca43de1a435de23e8f4850d18b4d177298ba641de958aa168b95627e7b89f9b62ebb0bb77a06a31de2ed2a86a6652cf1ee4f9332eca73142b58b373dd7e0484ef376293ebf14e29cbb478bb56b1c4f93f2729bc355af71762b53a272a2a1a8927616948ad7bbbd8630c998bb30e7f0313f4cd76ef11a4e586c71129f0d79f886ce4d74592f4e5dea313e77917558ef4e87749cf74dd39868c363ab59f051aea8a624fd221de8d17e9925e77b5e520d3236a798c2c6588f8d35f887a3f1b53a66173525729618bf3dc4f89d1516293a53cdd7e638cb42d29778cb0790bf9bcfce64fd3a2758ead7bb0c12297acca709d9fafc9c93f48bbe162b53915a4fcc4112b329ca24c8a794a45eeb78289723446a9d2910f5389f0974ec3d9629c932aca16baf48390f2fcd38f90731c3fa7e9793ed720683afc4f98e4d825d3b0f13ed3659ae24a1074761a757f151ae2757f1f5e8d3046a7586186658d34183bb2d1a9d4cafe52f30f36384f8777989f69a657e12ec318e5fbcc9f658bf1de5f98ec35684c9969f27265895cfe3618f551be0ec3538ef16ea70ef2dd963cd7e2dcc353a665246d0709765a0e9c89329cbf56887a9c69bbc91afd32c362c1642a9))))))
(br 126
(br 100
(br 92
(br 136
(k 7 11 0x63aeccf22e22b5f4989945c6393eb58f882a4ccf8cb5c8f9ae2159e04c9dd9f0319ebd05f9af5f9a8cf82a7e660afa7e6b512c42dc8f27d1a27e6b3d8b847d8e9315163aec6381ca443ecd53ecf5ac4c22eb15b9ae2ecb163897adcb316ec72f5ee264595564d9628b2f44c87b4db1d9efb)
(br 144
(k 8 13 0x19f1321640d770717667bbc42eaa3be6a8ac7c8291f33dae1262149367c6cd30855886bc6ca1c0d9e8b25e5899e2ed330577d7433e2617b05838bb2dc40c4da14b28fb3c1659e2c56e1269769c15de3ccb2a0f0b6bccc22d3e678cf9a87d1625da845d9a71f0de27cce2f60a05ea24cf152bace0e16219e3eb32ec8fb3c5889b678979635549b4dde42c5991f51a24cf22aa9a1647d1997a4c4d451a0f15afa7daf1702cb3779b5d263cc7fd962a47c23e5534cff0713220d3e5448b34d26d7858bf31c41d3e27d7e675d847e168bc4c409561cd5115a17a615fd9532244994fb5d9f2517e5b855b5cbf162b78a8c72de461a663c7c22d8e1fd6f158b84dd16b70bd4d93749c1456916558ad498852f51f4dc5d9efb)
(k 9 17 0x10719f1326b1f17b0b19e47c8aa6a936b90b1354b9568591b1f24d6613585c7c936397b510ff48d0b45e7a3ed071051ecd32f59f131f6799ff1f24b0bb0891c9492c5c23cb30fe57d771f8bc1c8aa162f50b47ccf24a938bb5c33d1f24a938bbeea28111749a3e4296a1ee2f59f1316a42e6b1f06ba4ccf978f726b1f4f9550d36bc7d0785c5c9a136ef2cc32a0a9f24abd4489f2cc45df645dae9320e45daebd8aa446393e4144f62e4951783c2c63892accc7163599a7178384fc5daf153f88ac146bc2c82aa29e895b5e2b174990731cef12563883c562f5122e48d177dbdd76a1082bbe6655d1f11fb19ee26c4d63e50a5c33a4da6ef41e2e31c63c1418f1faac5df6b108ba4e4a2ac9922ea38f87f02a8ca812f64a93508b72ac8528455ad42151f2d536545325885dc9542c740cb68d72866692af42862a2f481d45125d93558c5e0e46c47ca142a0a994cc5093d58a6b1777ca47f8cf19ec73fc5a9ee25d761dd0367867c9527171fe91a2e19f1719f3b0d767c0c11e67c94b58ba4ea624cb311f4c926c79791f3fc3e91245c5d3e61a891f0d7498f724d1f4fc5c7b84f96b178f87ba3e4fc5d26b30f72ecb8b3d6a4a60aef13e499175d845aac8ba0a9f67c0d223fc59c5cab20a9f18e4bc9f7b88d4a4f727e2e931de22e8d125a8cbd8e3fd0545d3e3ed177baed4240c2bb0577ccc82bec25d5d5c50a2bb3382c5d6319)))
(br 86
(k 9 14 0xf363a2427e66f704d6c2a4a7e6611b4fccd2590b3c7fa068f8ff1131d0c34ce930515263c45ee222a91567fc0d9f191561871f638f718f1f40842d8f2545cc35091711e63b0d620c78bc7c5a830d434982bdc61a2eb18c831d328b9fc0a1559fe2f03206b109945cc3aa863d964b0b055b1e2e55461d95ff1f90c1c47e2e23c9791747ac56e40d1f5f87f11730d428897e40d112849299c8b3fc5488a3a45cab23d6211eb161c7d8e2cc82b1c478c718f1d45e3f190bf5492f25f3f5988fa0c55c4d8f117b89ca4c475114d8586231b22ec12c2f749aa42052616e4c9dd570323e11e41cee321069926e4220e22c767bec4098e40c32c5cab49847c5d1b08f27e2ec722e0cf1722efb09f50a2d8e7f04752f90a83179ba4e2a4848b98e5f93f130d34862f1f1039b87b6393e4bd1f27d27258590b4145594982c6452455c4d3e2ad6644cfb63c45ee237210fb8dc44a491b8f849cce2620b2192a7c4dd2624cab8f845503371368a8814faae921569f88c5d0367b5c22e9f6991723aff599174982de671d105898fb30d338ea2e31cc334e3f390b78d8d32ccc37f8a147d8f2108f9d89d9868f998d330cc78fc65620c391c14a494258c5c8f9452663a163458b9455260b197b8931258293d8ba047da2eb11364b8fb415265889f26c8fa3d83190d78d8ff9291b3fd324ec4d926d71ff1f8b89b236937dc859eef)
(br 80
(k 9 15 0x137046b1e7289a6f550718acf427e2a27d77491ee3dd06a4b0c42d3e4550b3f977251490f33dd0b63af43cd8f21448ab12192b1d761775509f2ae92225fe85cccc323e5d92f828b30ce9f31e172500f6bd82cccc3a48bd92ca60e0639ae82ff1ff1f1fe4155230d6648c919574163bdc5596623c93a0e90aaca4a4aff4f9234bc7f9ef411fe97c958ebb8cafc30e2e083a8eab3fc5441d56bb5f8c307f55a228288797acc5faf46188dd24206927f5988fd247f5591f177b91722e45d250aa838ce92aacff1523eb112b22f25a891f33aec2ecb38b817e4d3fc7556618c307318d1f1710647c8e32f763bec4f9569e84755679c544ed3755c16923cc4dd66638e71727c31d3e79bdc47d8e9e8b32fcc727e4b0b3f88588f4fa0622d0b3cd8ebf10ba093742c4098f1f8bacc1cc79b1e2a282c723e65aaaf51226e63c5c8e917486270b06f22d564651363a9431e3285a53051499b819e6f175984791d8fc5d5646495a6e4ae931763c548ba3e15259cdcab0cec785840acc32aa4308cabd94c9526d722e033d162eb344883bfcc71259c8ff908ff8f99c4648f8b921465fec15d88bce426661c1dfe41d8f210c34798f19588a2c747d9868bc144c8c761a4606f47d162e23cc72468b987455260b197b85d9ec1954a82a4c5dbfc699665dc5c82976415eec306d2462ee2f5d524c3528ff182599a71710a2eca4bdccac3a28994cc305761cd265854b515497bb0e0b1908731d660675eb1c8bacc47917339a6c34990745c8b8379957ac15dc9652ef)
(k 9 16 0x42894ad4a53bc5e0e2ddf6b31465293e5048fc2d661364fadcb5135a49378fa26b38bb5c918b37f87d9a69312969c7c52b5c4a4ce47982504b1428572c5212ae8dd0526b38bbbc2f4c72dd2631c9099c47e2ec15d917224710fa8f983294859e044c5e3e5db1c4ecbd8588f27cff5d847cc147c5cb729252bfc63c2ca990637a7d130708bc863e24c5b9415288bd05268994bbd6612260aec54b3c1ff035d9c442d299a8911e74119ec1a48f34147fc0c7fc7e421de7da6c3589b8f8cf7da949f08b85acd7a895f85994a304a09c5524fc2c22e81948913056618f1f5583991f9cc2ca0c54e2931562dca920a8baac8ba065a95640cc154ca4facf6bc942dd2647c81add624bcb191f60c5d7634c52a52c10915ba4c5892360c7d9e455174bc4ed178fb1c978c78f82a485a48a29c63f171272f47bdc8fa2e24ab79484faec20b4997bdcee2ec23aff27d1258c7c82891a4bdd0b071fe94a065d84fd25ee3fc3fd0a3dcb13051f178f88bc7c82a2ef71223e8b1245132949bbd661c4910c3829fe42d24919ff1f0859f882cfd5263c44132c79192511f81a65fe2ac9287ba15fe8893382a7cfabb11f27a3ec45521ccff778a1bfc4fd2745aac548915593e7d81b3c16e4fc14cf166ffa487fa7c7db1e3e246c70a567ca422d464f8a1a6f514c893a56bba0bfe06895f826ca34a4c78bc7c15317639568a87d16e3bd668994a4c31d6a5491124d6618f114f87129238c144f83ec4c999c6a71155bdc26eb72d42a271a98faab8b81f557174f84cadcb577844a8e062ac9ea2cc1474206b53e983290898ca38a3d6b1154b3daf19))))
(br 136
(br 125
(k 9 13 0x5dc5c48d3351d7e9f9198bbdc8c897acd177b895ae51911e7b88f9fab58eb118e2adae35dee2ecb32e45d972d797846cab5398ea114eb98f85ca46f75faf44648acad3d4781e55b3d9f88ba3cab28e2a4954652256c6e3e17a46d52a75f88aa3d3f0995392a46446e5641a9cbb5084d4f2b12655b1f6382b48ca7aa791cfc8c9195392a45d3f509961573f45cc756c7c4f62e438ee27a812c51d5984d2c4652047f56cbc5e93247552bf7bb0c4ad728697e2e45d9630d2562c4435635f9e95f52495ae62a8f8b90d254b921aad09ea33238ba3c5e845a8f3386afdee30459bdc1663ca3d5ab123256895a8f0558ae65eb70a7549030754f5aea931e3204dac507471325dafc9e9654c96554b5e1a35c55a6c30e3698a1abf4648b8d78d89b86b043297e4882d4f75fd25198e91b435aea94a9032728cc348c89aa5c9aa3cf2c72062561ac122e8193f4658e30c2a8ea5a8c34a93c31e7e898754a9ec4d5652c4f2a786a64039a1d7f3f3068a45c4384d16a4b538a724c9f3f8d93d59446e8e7b30e1a11d30e634747d1b0e661bdc1ecc353cfd8ea95688a97656ccc6b89aa0715a39ec4cd23a3891a424d9f84d932c78fd94568b51c8909168197b7926cbc4d55a26c63ab60a8cac572cf)
(br 107
(k 8 11 0xa95b97e55ab47ba2a12f4d97e3cc557aa11ee216ad4c8992ecf75f93d42cf72656b0d117509722d2a52e61a434b95b9154348aae57ad31178a95a1e65bca42be9f53a2f155c8b91175cb3e260ab8aa52a115663a527ba6413ecf5a88d27d4eb998c1449e5249dee8b84a67e1a655ccd298ba9cbb5b91713f0d1728bc14868819ec435169927d722ac8d9d4bba5f3d14e5c8b997ca44b95621d471f54ad59f19)
(br 101
(k 8 12 0x56ac5334344a4b15bc64538a75b8a761afc5b96218658ad61a17695ac6324f4b91421333c942b169c344367a5d8a158c653f171a65f8d30a961afe1a17e8badcc38cbdc2c65615aa7172bb12b3cac494bde962ecf75f9a61872b061a849194a9c5a88d8baec139529870d939274e62ef720627294c9e1a8b92995ac632ff17a3dca9618bd0f786ac47bb0d6a22ebd050ac62e53a7da621a5cc5c86972bd252868a78bb0e4613f170c727d2659a9c234d38b96ab104fa1e1a29e568bb0e331f)
(k 9 15 0x3fd1713989bdc42d7a6193e3dc7ba94c354ad413f1f7b91f3fc47d2b3cc5d62d30f729d4a47d3e5b9863dc95c5cada56ff27a9ca8a618a51d54f1f58c648f91f6794e3fcf733c67c5c5b99ea76984ab3e3229c4fbcc27d4e42c9f8fb3d6a1237b87ba7d8ef318e7b90553af445cd3465ee22f232ac59a2ed313f0553adc8b8b769a324cc53b1d1782ac41363bc5cbd698958c89f1dcb29620b1999e4914fa9d1782833a4c20d8e9715651c4368e7b2452624576771a61dcf68f0d2a703911f3da5a468ca7d6acf89ae43dcf333e9204f9e6f75ed25424f47531ca717a2d5e6f7105558b547b3d5233d1f3dc3e893b3cf747a3ead1e6a109f3dd2a19e3dd3e8f15a1e53f48cf74aaacc73acc53217af71e6bb1055b97aa71320f282a7d4e12f4fcf641a7d6acf5c855a532712a54c7c818c395bfc5b986598ff63bdc638a89832b7faec9e8399d55a8e8c314e93a7c23e671d81b3e320a92e57a5b499c8d414cd1cf31e65044aa26b723ef34c9d442c55a4685a7c3a94b85a52b730e4e27c8c92b50b0e3e49d1f4cca88559329f60d0c5b8f661cadfea70b9256997f87fa9582bb085a650650d4e47d274cd5644d411d42a4b9999130d7334ca7d7a1728cccc93a66ad08b1327589d1d6e2b4a92324655aa3a658610b94d2c4ca374179bdc5292a1d427cc343d1cf35489194e794644fad57251493d0cac9e73f0b54f9874717612a5a8eb3347d3f194cb3e1abf))))
(br 140
(br 130
(br 88
(k 8 13 0x55a2e7facc1865947bbc7ba7c61847b0c9f5284f84e5de5937a3e4613f173bd2620cef41dfec718e4cc8ba7cc75c848d164391e48cff41889a3ca725e7fa0d26c76287f96eb91765b9868f1fe63845906c723d86a1069d75722eca9479153dd8e9377d5c4856e5493e29c5ca0efb45d6611e598ff418ff22e9353b143791efb63854ca5df3b0b711ec733df629c45d37479feb711747b1c4194ecf6292b4dc50972918bb33c3c8deb729d132910e2475d5385b28a595b8b75cccddf031378b9ee5c88ecdc3de725dc5d8e2462a491d766ec73dc4dea22a6667bc5d1e41c1bcb999c5d3e11661ca42dd16305712c9172dd53333dc2ee2e5b9334fae491b1dde2433b13e5994247c5ca9a7649d372ab21a0c542ee064dcbb77859adcc729e57291398b8a12cc8395bdc1e46f20d661069363b15fecb)
(k 9 15 0x65c54f717e3dd96c1094b2d263bcc72cd1553863b2dee18e81afc24d8e225154fb2c659eeb30ce60bbd76a117e1dd4e5988724d8e2fccb54b142065993eb920623aff5991d639ae0557fc553ea1538bf31c7fa7cb91293fd7e4fb05761fe5488da6f5348d8e8ba845c8ff50d25ee1332123a3dd06a91fe3fd260758eafe06c11ee5f845afe06548a524d23246bf106ff63a858aab27e4dce632d1e8d8cb065a08599963aa7948ef1fea71de93141448a0a253e5049f56b2e2a065a0b2dee2a41ae9394a2a13f497b98a9106588b49a362a62c857227cbb166c509f5c98a930b91af29538ef35d763fc55a527fc758b0360adc5999646d150cb295392924c7fb2dee236a73dc81afc908f748bfd8a1df031eecb608638870cec794bbc839de24eff0ff3cbbe2a1feb325691bbe52a71f61273398f150b72977aec839035f853aa5fec51293fd523fc529fea724d663ed8e4cd232a65dca420e5e91b1ddef750b0c62a521a6425c8638aeccdde4dc91a488990ae44c48f779f63041dca79fa458aa9498ad1f649d7e29d8a8b15398a533f26627d5222c94cfd2238a42b927e14ed79485f98aab4a44693eb999b0606cf))
(br 127
(br 88
(k 8 12 0x13f8ea9d421ef2b1ee2b62b3714e959772986accb908323aa75484292e49a9c5751d5a8aeca54e29e82836388524c4762f372e48ea9c4982e8c28f28d4e61a0d66c50d315542ace76294b581848532436aea126f038a819cd3a2c7e3a47d0d2e4b32565da8652ef14a5a917234aa9d456942a52d67a16650cac95c5c9bc35ee48d2713790a1a870a1908a12b61b3b8a8832cc56906c762847e06779527514552e569ca6f178e8591662c98b5d063a0e562d5770d0c718aa723d6a41aa652cb)
(k 9 16 0x7bacc7bafc245eecb0419969161b145f8f72ed9662b0461a2a7788d30c9f17e599862fd3f3d1396193f15538cb117659de673057645c14e4bcacbb4ab0d8aa10508bb60c7c29cbb50c55de1ee8ad25032069086330e571f5f854a449798ebb18e5b8478ee53a54a961cad8a990bb81850c55de284244831429f8a9eea9658932fccb05fa448365bdc5f95b95b14435967b8a962b0427d965f86f5998e18ecb0c32ccde63bbd262ccc727c81916598554fcf54e30cc76282ce2ecb2570d7b853b2c65a5e2cd039395195afcef5da854a0a7619275da84246a1257035d886a56a17bafc176bf29c83638bf2b52b54b15334107729d036588729d660ef0d14f035f82870353afd5631432d1ab35b886afcc51668ba069fa9d8614260b2c29d42b318a285ee1ecc153afc3dcb948982b70a1779963045291aa1538a725c53a858ac395825c46a9c4ad96f709363a061ec8d7799d4a3bd86a117e206bf4a823d2a8d186a177966c15dca432d662ccc3538bf67a3e47ca096e61b2dee047d6e833f0c348a3e65bdd8a0c761bbc40d7e32d665589fa94cb61a9c59861bbd261e45599c2ac994ad454f1f0cba88bf13e4ab2c94bbccebb2561271722ec365bdc25c9363849a9d2a31c2fca781a2e952a55629c478a74ca54a961b154247c50a3e4a453c7e06bf11f12b45d2b2952b2c558a72a433d4e8ba554a4aca917f034cb15831d))
(k 9 14 0x3dca73bccb11f7d9de23d8a991ee11ead15686a9ccb6089ea9c77aec86a7a7b977415092f47c8f62a94628cb3bc658a177a9cc5958ef5dca431d5a17c8f6288f17d662850320663a3c63ab24ae531f538a723d961430d16a4a5428f77ac4638a2bbc2acc74cc7d4e41c3eea2c73bd7645cab1dec77b8f70651329577a4c5f8f76594d2cdde27eef17e3dbdc45deecb4aa96522fc47d4e254a75fc0c47c5d8a11f3dd2afb1eeb314e7bb2d8204cb1d4f1f063a85de1827532d4f2918e2fc50bbc77a3ecb94bdc5390347d7e285eec5548ef062ca48f59840ccb99a3e8f7790314b1f6396462aa5631d0fb3bd620b9305df4d18a27efb63a1a2b434d35deb18f823ebf3ecef4cd342b5deb181860bbca8ae4d70b9489aec51ae3154d35d82a51de3bcb9122c515a62aab598f8fb81ac62e2c481afc254a560bbc77a06434ef40d323148d0ef5285b9f4b946a4552152c52068d21aa560b5e523bc8b3dc276ef4993f8f8abc7d3f81cc4629374a5de23ebf17ec59f86f24dee9118a15b3b11ad70a955b162e35c3a94a4cafc4cb145f95a62aac6b85f9ae8fa64264a92ea9d8b2981b0429d8a77853b1c20d8ec50592a51eef8f8a718e47bbc41847aa54ec581ac63acf)))
(br 96
(br 148
(k 8 14 0xa724c3fe4a24aff659aebd1aef319e3ccc502656ec579cde1a4760eab11f6282f4c350bfd962c4b730ccf285df2322e0bd92bfd960eeff4ac65bce1a14265bfcc324a3fd96bd8384d98a50c5c61cadde21a92892942b385af447e2e23ea586bcdaed304d917376b8c5434b723e40cef5083ba9c4aaee1a07b28cee5dc344ca4a53c0c2ed42ef62a95fe504a140c4ac7c308ee29485a5447d373bb15330d7990d21b1f0f3869de47c39c95af0367afc19f032f5ae778bd35c61bbd424ac5bc1cef5c84c94f031970712bb28a7b085896f2bb692b91bbd8a152a12f42f45eaedfecb0a75e98a50861a845bb16565dbbc778b98189fc0d9e42c935eb5e4b05)
(k 9 13 0x7bbec255f7070bf3bcfb818448a92c4894dbbd7a47d0304cafe06c5206d723681bee3acf0cf6297e050a657e69c6dae2847baac23f354cafe260bf62d047b99f3586bcc6b91d4d63e5090d21abf09ba657ed781907099225a6d75ec2c32d03569420b15b99f033bc77a0681628b33bd034d44f92627d961f6cf81a0435d4e3bcd73986796e6ba6d02bd4486bc0cbd0d7819de5ea84c54c85b99e7bbec5097b071ee40d9eef1eecb16267956c5548ef27c5b9074f9df333dc5bb144ce06cf12781c2d73050ab0fb286aa92af62e23e838bd6bb4cbf8588fafc2657e2f4a52365ca645cc2da6d779862aac47d8a23f1777b4c8e9358f88ea9c86a6606bf2065e95518a5cd34bd8b88da5424e6ec58ebed9e14e2ed8aa120eab0c58f88bc7d9615ab133dde2c4c583b4c4951a28349528c519e62d2486c0d1f4cafdfe29ccf1de33d52ad0a71077faed32a11ae2dcb10d75eb3e6e3ed0716e67c96363bc50c1dfe8920649903678cb588b12accf548b710377bfc5fa0eab4cb144f8ab5d90785835e6efb1ae7dc0d9e12619606b7206cf62ae60b21))
(br 92
(br 148
(k 9 13 0x50c9477a0e910ef2dda72b125499562dcab1429369b5c7ba0e3dd072fcb74897634cbf12f6997eb76bc2c958d312659a35221225dc350755886a0e8314229d7f2b15632e46434ef41da65fa457a122ab0c58ba1a7791795c8c5999645e3e51dde51e0ed358bfc20c915a84dc5da62052334cbf10b40ad4919a6b11365faee1a244bf23e45d22d37790d42d1f45c8ba6e81ad48197abf6bb3c32ccf2fc8bc8e3e216b716acf05bcad1f9184d98aab09350b1c5ab3e6e31cb519f3f142f75fa6433cc79191f2dccf69ac61a33c50a06bf11a45d32d32165b99e1271746881afd33376bbcc5b881c2c67a16142bd5fc9424de629d6f2b6b895a9c5899e5bccca1833b4e565253f5b94967c842dd399ba622c4b795c8dde16663c2c6998e59996ff1626b8d78585894ea12cdfebd15235d6624a7f166a735d7aab14e588ef52485966bd488bd6bade0f05)
(k 9 14 0x4349ac7c3ed630311a264fb978994f89b4cc4b94efb58af440dae2268fad44dd6ad740848cd38fa07354c92321ad3588cf1a71313f4368e0579ac952226441a9d3ebf09f5f89aa45a70713322ca6a6a995f89ac949969b5d7b0b06b97e34cbf67c951a1a6cf35c81a3ebf4c84fafc5fc546984ba657f0b2266982dd364fc944ba657ecf5e886a653358bcc5d9ee628fb1def70cf2fe0633c81adc65a7ddf3391858a4cb70b7628ef13ea71defb58d1c4bc9f4086bbec4f962a75e89f2d458a9e06cf16e6794757d3e3bc9f58cce264ec5faa69f85ba4454e4a9f83927495aebd15351e4f038590b19eb518e40d9e40dae2f60e2f49333cb777dac2dc54d3ebd8389f33c5ea0657d3eb777ccc67881adc81b3d1a2065eb3ea62dcef33d62fb8ac1417ef323e8191f122a727dde40df6cf4683169aff1aef30d340c3ed365fd36aa3bd1f206fb46b3d323fc31ecaf3196284cf77c8c3bdfe678ef0cb458cf77ccc2b5df178a8cf62b4c8fa06fb588d73ccff2841bc998f91b4344fc9486a659e47c4fa9ccf7f89913ea749445a7e14f478693322c996bd5616bf21b2322a85858c1dfe22683c2d6e5f9171422fd330b6b8911370d67b4c6b8b14bc5b809f5546a6e2e9135d9efb5e89582fc9f30c2c5952227f654993ecf19ec592b5c32c46a4e2a6292b45c49a06a39a69911231cb725c3d92669a9e56c51035b8b7659a733588998d38bd2445c0d9eef09f539762eca71769f14e6393eb2ac542041a7e66b1658b335c35c50a7c9a7f1ae34c831669f35cff0b18e4fac44fa865084fc2d66a75ec1c2fe2a1a69729c91b1d6235cbf55897a4c234fe1275f459a71517e1628b77a5f335b93f4dc4586ba05274925e5889b489aebd11735d170367bee0b21))
(br 88
(k 9 15 0x20e778c765c1433cd3415de0a57fb4d9616f0508fc6cc753b3df6890f33fd567d8a71feb31fecb69c3445c8fa06cf7d877a4c9a88599f351deffaac7c50447d3f177fb2da634cab0d37f98eef14e5b98e7799efb82ab4859e641dfe282ff449323ec8b9ff071feef22e839de41dfe3bc658ad19dde83bfec641cef1de30e0eff69ce62a1967794eff3cc41dfe63a1b395284c89faac45d2f42d169fb1cff9c899a7c9cbfd970709cd55fe20f3963bbe0aa111f41d562aacf7d877a4ccb698ef18f0b132ff5088dadccf31c63c1c5b99e34ca91a6897f9231273963bbc22ca9639fe152ff31ddecb82b142f60a22f375085a9a6ff1e63ecc48b869bfe0ea1658cf1fed3081246659f60b31032e569330d2382a85de3cc14b3779a8483a3e8b883285fed3085294bb508a169bbc2c88f798c722ca914e47965fe10a5296aff18ef350850bfcf369b2e1a31c53996ff22e32c65cadff4118e53a563fd97230c77993d4adfe3cd9f370b37f93767b4c33d36508a731c4d99650c5e4632ca7152cf0cf24cff44a56c75a8b369c7c508b37f90b166ff69863a8463a56cb82c1c30d421035b88b65a2430d4265c1c81a460795399d2624d6e22d9620ca161cae0a32c8f942c308fa8e8eff23ecf69bbd8b29)
(k 8 11 0xa119e8391f41d8a6baac628b7142c333ddf050c362a1644d0d678ab30d421870b3ce3e285252170d5eafc3be467d85bbec5e997070ca62a52ef8292942cc30ca2aa6586af57e20eb335c4350735e16bf1055f9aec5559411325eafc5e94982c1c619055b8a75fbbc2f505538bf4162acb7f848c755eafc3160a287035fbbc5fb5c1aebd3166e2fc8eb155686bed9e8b0c555a463cc4957a264bd8fc2c47d8627c755ea9c47d86c52aa133558f8d749491c357acf5f8c30bd12a24d8b498eb3df60cb13ea153c1c67bec2449367a0e65b160b1b)))))))
(br 140
(br 101
(br 88
(k 9 15 0x19439972b71664a56f0735c8bbdc4ce4683849b5ca8aee2e177177bb1c5995f958bb818b708399c8c8691d2ed6e2ee4727639ae7b831c679c9ae16e37926c75dd441d56e379520f24eaed8f330c62eedef78ba3c14a524cab315245c8ebed668f7b8b9484499121ef2b47aa45688b1bc95a3eb64994923deeb35b86f6b8f72ec934cc16aa52850e2650620d264f2929a839a3483ae883458630c2c51ee715a85dd4418ea6f78b8a4a6a8399a3c9988f7b8b1bdd062268f5d8932a649bddae6f63cbc538b729c5ba4f0d0a756a071514315a1be73374ae1af74588908b4a63a3dd2995a9c958f741a3d5208361c9c2eea3173dc2b5161265dc9df68ba1c22aad9ee8b3a88b24d5ab724e9b8f7959270b6f7314eaa759848e728d08d539ec959233395a8b0f79595b3dd5a5da1c4385dcecde830a131656285761bd069363bfc274d3428d76091d4ad165742edfe34d27274c92726e93c752b6181948f9ba4ec30ada088f2b66eff1f72315a35d262d46f5dcbe2a24cc3059619272718649c5c3291e4ea1c978de4bd0e49b1c5d95a31cb92b5164eade6608399a3c4793a52a1c43883638a9bec8347a4c5c89320d8e176932c683479bc18c9347c5c4993ac313952d6397a564e4ad99addeeef13211e869327912f53539479be2e2a7271df2f0ada868b9c8d35693253bfe2a2e44784350906c7172869a61e48363c9c8886b10e46498a54443ca4d42434b93790d69c5c9788693a5c90c9334e2e1a73993aaeef08610cde41c1e669f)
(k 9 15 0x15af72ec49a2a6288f256837baa45993e2ccef27cc74a5264746727d4e29c4687949b1c0ce8d8b9032cd4e9f5d82ed26c7628b322e97a56c72a29cc35eea10a14f83ba9d8a2ee522a5eec11ee468c79793e27c7313e13f518ba3c265258e81464a889941aca24864a894f87b3bc57e26264f29f4bd5a9d282978234ca618eca49583fe82894f8779fe7b1fe9f08b266432f56c547fa1a4bd419588914132984274499d61a718e877a567b12e274889cd1649cbd5af754897ab43b8f6484ef45cd69f126275af2909bc0e820d79b9ff41a489f23643150ea6bb1421a8b2cca93a87fd0469cbe5656bdd72b707920ec14f88dafd520ad50afc2ae95a2c835faa4223171063cc9d07549829f032a7d820ba4790e5950bbd3a1fe53b044ad7e59a845b8835f8bf3fd4ea91424ad82ef9492b27c7fce4651fe839072757e22c28a24935b8ff53ab4274a79593e4bcb327e0e11e6b24c49a7ca77f90721c9c99c93a4c3390656a75dea18a87faa58a3fc2fd4260c347f982b303ac36722de5e2b48e95aa77f93313545ab57ea90b39ba1a4e6626082929d24d5a8750bbdeec3))
(br 136
(br 103
(k 8 13 0xa927e8b98e95ac44590620d864bc63b0caf93945ac51e3dcf6a110660a0632423e6aa6aa2b163897ccc4ba5e7515b9aa8a9d13f9998697d4552ad0a918e86a7495ca4f609326ceaa931e5e4cc23c23e667d8988353a753e44ca715d99bec2568f8b93353a7c3ee722733395a2d62b912b508695c895b0e0649d2f13ac3073438d223cc23a8c34eccc998398ef3f97b2469986434c3998348b73ecfe532b5492716729e4640d0d9389d97d4491bdc4884ad0d3da84515927d3083ea3c348fa9aab53a0e6ad3044da6ab93accd3ebf172050ca67f033da5e5885cd0c9fa2e86d453ed7)
(k 9 15 0x7f85591e9f3fd7e6bc0c2c49d979feb307b2adae7d86b9f73f2fca4cbd5ac70a79f8c356c2cd3e61a9e4f0d1564f9174bc44d3e9d08f8693eb15b889adc5749f89ac58e0ab23d62c77d8910ab58ab416ead4e94ea91566196e2c51f0d25e538ad2c664a3c2e51e23ca141cbd62172c911e97ab50d4eb1c6383c91641b1d621868308eab4e8b1ac44b9069d5ca7e0e4344fd86a931d2b10d31e4e2e35383a7c05d43906a9618c395892a56a9156c76487d2566996e608750fa2eb0d52ad2e43e87d48a56c94fa7463863a1b2741c49d0731cc2073429f53ac94faed7f33053ac4c37f8ff29cbb838ab192c715d58992ff21ab75c8c30c797986c929c64956bb5f82858f3f4bcb725e9327ea70b7538b759897891d767e9963ac5af291562c56e16f434f829d62618b74fc9c7f93e5b89f272b147c5c5b9867fd0d662ccb70ee5498e59b0c61861a0d8e494b730d672f0649cd6e619335c8a7495669f8385495ac32cc15a4eaa586a7107618f6c716e0b19fb1e462dc34b2454e7231c54e62b39fac62e8f0b75485cce424d1ec959cbdf62a6ab2dc29c6127552c3156bb15393a3613a5097371998c7276469f09184d99b1cf649c3ec8c20cc24eccd3e3fc5498454a7586c95f9274fc11f3f58c8c49962106b163cbc49ea618463972b197897984b191a7daef7))
(br 129
(k 9 15 0x22a99aad0b216d714eff13f5a9f64d4b11719aaa4ff53b3c5397632616058c7652a72ec5c88b2757f339385cc54c513eb129cbb2bb0b6b88eafcad10b5f9aec91aeb107145ae59e33c2c652476a2a77f85f9aecf26ec52561ae9329e6f1526e2b49fa6eb327e63a6eb177c2e9ab713f4dd7e0478de919bafd865b9434ddfe45c27cbf559933f3fd761724e98ac70b754e4e30cb716ec99bafc5b82a68f50b0cb74ebbe660c32dcc99bafc4996ed709108716654a9e7ea1618915bbbc5b8a7508aba85de1925dd5d515fbfe520c9ae8c9a8afc649423266e324b76393b16f334dd3aef85863bec538915b8939299fa451ebf09147b149f839afd3aad24e2a43ea756e275ae2672118e3ed3b5156b2424e99a745b8b794cfd221335ba7642b9266a189d157519f85f9de6bcfd4613a3bd4e439af3f24e4a5539fccc49cffa19135f9f66bd451ea167c9411d53aad7e2c4498593fd0d53c756e12623d4eb76b90d06f55afc23df689c5c86b5cff5d8b321aa716623b4353bfc9b8d62acb76297623aab07fd0d3b8eadd4ebf1625b98616e61cad4e55ca730c86add76ef0a75893f4dc9b9b453c356ed79485c88f62adc4f87721c9f1bc64cdd560de9d23a64aad375bafc23ca7618aca744e91e5ca1b575bbbe66192bf08b5b8b94fb5c4ed415ba6e4de9a29c86adc418b79bb5eaeef8592755cabcd411e95906efabccc998a74cd7e3250b083538833bccdde29dae14ebf3ecd71df0ba693554c325f66bd445097e4ad8a4d46d6bca64b3f17211639afcb9998a9d44b4ca64a35df6284acad7331af2915d8ec2d4e173334945f8de5ad0627d1d55a9e4e49458a3aa77fd0d9ec1)
(br 80
(br 103
(k 8 15 0x13329c6b98ab53ecc313e174ff24e5664aa45aa666198a1933f7db1c30d334fc345c98a5f98635ca4afd3e18a5fc741a496919fe49cac5fa7c5fb255227c8d14a46b142a2c39fbed8e18691cfc4fd2691bdc319864189d3dcc7a4ccddf251395385591f399b90d5f9ae29c9123a64afd5249429c8b11715479ff3977a8c7d852bdcffa193730e3616ad74f89b16a8730c2d4c39ba26931fe5189f13a8761afc4990efb5488f21c8310e47bed8e2427ba674927e7b93f485334ec94588ff31cce2d4fb216c39f88324cc37bce5dead14d1565cce62e31495a723dd92fb5491722e7bbee1a26f4511a3d92961cfc44ce5de46cd72e495c5c24e5648cc926691cad7ea907fa35461bc8b29d060c27720e664cc4ea0c4faa586ef2521271d27c835391d27c9b9de5b2ec295064fa2e6629cef8bc36aec1)
(br 97
(k 9 13 0xf709f7bb051b1ee7fb1447854a9dfe4558e15263cfd2f7bbec14f5309f90a1b459390da18c721a63a3cff9b8c72a453837a2ca9adb143fcc954ca45498e4f89f5299237bde7e3fcad93735906c70894f98e4fcff6294ea9ab84bd8e4fccc5498e4fbdc8a93f4bdeefb14e0e2c97bace930709127cc928c9989f7bab52b5490722a1930799a7426e7fab552c5048c1d524fa9c5691d324ad5493e4dd66f7a4afc0ff54d3b3f4dd0b029e475d9fca64a18e47946b10c733bdc24cf79bc567228b27153534de94cfc8aa16565457bcde0e4952f1624ec1c132c74ce5e1933383ca463a6e4ce0f151124a64a31c4eab65e26e9997499b260ef7a48f74cd1514656ce44a67e31e66106f79bc1c324a5948f729c94a3c99a164e5eec74c90b51893aeca714f3342c5393ef760d742ee5e839292c49d9989bc1e2a31c9b98ead26f077bd242249d24d5a26f0b518a760aa6aeef)
(k 9 14 0x1827353bbc7b87353a7c6294e49b1c41d4e7bacc41d8e77966bb20e3fc24ca35c9fe1651f2f41dde24c49ab449a8c7b8995c9238da7dae1dea30fb7b9ae4bddead09f53885a2e4fa9cdf070bb27d0a2ed463dd5aff59824e9224cff41b14498934cc49bdd06ef246544f749b5c4793322e5e4ccfb918ef3edfead2267d86f3fd662724fa3d271b1ae419334f88f1bc9f528b306f9da0dff0763ac47d90b3dc3388f7ba648b8f74c87b27e670706f97a163d9334fb05de24cf742cef0b9859ee9f6b91542c308874eaa44cdee4cd255da7c99976859eeef5f8b1182bb1de3bd072e62f0b22e7dbdd662ba9317e3dddebb15113e8f5d89385c943ed624bdeead0b93ecb37b8fb5892f49c6c2c4bb7f917136358bf11eb939907334fc1d8ec906bb14f78b8216b353c1cf718a568fb316363245898a6f83b1c639762ce527bb5e7e24ad72ec1ee996b95983a9c19291c6dae22ec983ac53e41d15122648c756ccc92c2c8698e2170d31d5a6bb14305074f93f41d8ebb08eb05078691b0e70763889a67074fa9c27cc999a4646d23a4bdd7e2c49311b41d8e59a9c2fcfb41d8ebb17e59bddfeab)))
(br 157
(k 9 14 0x2ec63966349265d94ec50a762b042757e11e5fc74836290714e5dbfc9fb5c6ba0e22d4e5dafc1ccb34cd15539075da7d7217662bfc9f0b323e2e2cdfe4fa9c8598a5d84cc993bc354ebf60aac778bf3be6647469a7c3be3b295389facc86a7ebf3be161fefb25263bbd264bc8d12b54a1b2912f90c547da0e778bf41cfb13aef4888f2fc90cbc4ebbd5a1de6b4fccc8b933779391ae3be73412aa3be7291868b32fcef90c2d72166959de4761b2910d27d724850d5f88d27c1cd3ea70de29aeddf3309f6b90d1ae93598b377c2c378bf9083d96111e53d463a77868b929c53a4d66c560adc31e0e55c915f88395ac72ae48afc90adcc1778bf35c5f96eef24e5235c938a89f13eb310799a4abf048a76662cd82ef5d8b913eb31174fb5c92afc6b89face0e4855a2cc54a42935b8d72cd82ef85b2411e41ccd8e2dc47b1df621ab727c10733839f6c75c87d90620c95a4d1ec7628b723cff2a49f13e9f9fe8d87320c27e6641a160ec753823c6f9badc62bfc23d8a0b6972853793f0b83c5c1feb749bec2de4e8b894a160e214c14ad397fa9d6645ca725e6f0b39791e49b1c538b920e169f6b89f9a69908553c1cc11ae10d4856f410ce274652e4df1720e6959859ab4a28b99c93f90add270b11e3044fab5a641c41ab58e1ac431f6935bccddeb1)
(br 164
(k 9 16 0x97a82b75fccd152a2a0a2a9488b9ff512249d4552961a9c264ad6196ef7041a64ad3088dafcd348956122f7242236a73dd22ff61b140d291628bf5b8751227f9a55acf16e30cc72ddde23a9ca5697a2a94add663bd5a1fe67a458a930b37b8c53de2e11b94a2a7bd05fe4f8a0a75291de639663bcb397bdc97877d05170e662cbe662465277094cfcf712b7ba67173bc56a56ffa091b4ad154cd3e1f7333dc6bca65e935b921242751213d921979214fa4c63893909a59eb91325f91719ec75689c98e2a4c7a8b3c56956639662fcd725e49acea2f738877ca44f88959bdc2fc9788bae53eb79990745cef5d93354469a724be66b767861c1dee770c725eef27d7222a94add66494b71ef2f6ba4d2213f0717d568fb5bbbc42afd1516641d7e25e9d77aec35c2265e775b8779af251af1756b3e42c905db1d72539ae4bd173fc4fc6f3fc9f53c1d664bd074e5de13f17236979f6c716e2dd5a53837a5e5bae49fa5ead6392f54d3f0718e6189727da648d6e18e5bae65e20c5bae48baa6a783bbe6631c63ae4638c753bec34c86b0d5a30e0e1f72330d6eef07dc8d8e48d3ed725e1867dcfd45838ff1f6c98d8a730d173ee72b37b8f711e4f9de51c5c779f6ff1ee4cdde0ef3edee99ce62e3edfeb70c59b9ee4acfb7fc6c7d844d06c76285bca4f75984b96eb931c99bdc3e91e59ca5de4a44c9f6f76bcbd26b1)
(k 9 14 0x30cb732447ac45bae4d72fc26ac112b60bdd7e304aea6ab11630b6ba7c246f75f9ae3dd0b2dd721ee6d5747b83591f6d99cd499a6aae91783ae4a08da9aaba85b5d62c705d9235396f331565bbdd7e6b8a99fef742c999ee35e16b75c87fb1c9f16e29c7fc1c8363ae485b5d630d048c2c99986f75b842e260b29d23c9ba16732e44fa170d99adc2a62766a5953b0d82183331224cd82bb0ad6193330d6e18498a669d4fbdc6b8b9488b735d830b648bb29c4189f69986f70d74194661c2c5d94e6393e29c8f6185cc4d6f3358bbc3fd6e4799e0c199c5d3e548b125e4fadd8e24e8bb0467c6c3fd6e67cdc3dd175b8a9b059f2b868b72c429d9ec101e62ec12c56e7f88eb059f0d029d5a910d395b059ea913210d4dadd2214e575069958b1d8a4955d1b485cd433e4e85c34083aeac65ec76b851b0cc72dcad1ae478c726d6e56b244cd5d9799e575172167bd0486a6448a83335bae44795d6b8d74e54629c8f22a85b5c69c355a4bd1725e4766f0b22f2b2522e52f130fa86a27335bac5de93)))))))
(br 92
(br 136
(br 131
(k 9 12 0x45c3daf4599168baac6588d7da2eb71423e8a145a2e9f2a61674924a8d5b93e21a992ac7dadc436669f3abdc2fe1a2358e2667b648ff4bc79a34639ed7a1d44aec24ad47a498c8b9f64ad0f3ce4a8d21e7d8a92f50d999ed6e55cf70f3658735f907334fa740d33491a8b2f4a390f46acd5621a8b2a4bd2425497a3fc8f1fc7759a356e4941ec735f9563a8bf20d3b330e641967154fa9c1ec8d6387b64917558a749456e6a4dc5c92bdc8bc543984da64c618c1dcc639a349b26a9d79ccd3ebb17a3cd8e3fc23566b727d4e0ff6996e8b14ebd1fe0a6975bb1c9389b11e7d5d99625d6e9f998a3aac22cc73dbfc69933485166394759851c7e659fd2f31addf656c27e8e99cc43191e4fa674d03c92e632ae6a4cc8ad7d6e0633fc5425cc73369d243fc9f968731666998c9f13ecb8a87322c9f2ac4793e630c6d399db62eb1)
(br 125
(k 8 12 0x933fcab081cbd6e4e51b4fcbd6b8b76392b29cc77fac415b035b98e2c4a721a24e56b70f65bb1dff332565f849ac4ab162b70b795a3e2e0bb5fd25ff1505262e86ac4bd499565848d18e86ac48f21abf22f2f5bbdc698ad5485b9522a6cb2b2ee638a935c4db1ecb3f25a2fc9b9990320e5615a97152a72fc9b9a90d1035b9a68b136c71365689d95aa6cb473d849ab49b0a3cad3a1d5368b0b7136b0d1caecad3abd0ad4e89326ceaa99789740c95a2cbd0a70c697958a3b1d5b352565694ed312e31cf625ea3cad16b728e2c669d262e0ea31add165ea6d62cf)
(br 137
(k 8 12 0x17ec917eab1365fa7c5b94e31c9f8d34cb5c5ba9cfe2648b16ea72564d979938679ac5d3eb1097a753e5592f25e9f638af827d0d31a757f2702cb24b1a4cbd6e1fc8f0ea4693a1fd62b707f608ea5895f2b53a9f8bccc7988f5b92b1625b9fdae16f275f89313351692274d72cebab797ca449d1e12e5ba3d5a2f49f5f94717f2f3b831cbd978bd1dcf649d3e9d92851d2f9a9a67708f93b1c4992e47aa41e4913a8869d64e54a7d6a2a4b127c4f89d5e87916c9d25d527b13e19c835889f2f41e53aa93dcfc2567b54883638478f6792743daa53f27538b10d3a4d9c4ae675d25e19c9aa3d3e58d6e2ecf)
(k 9 14 0xb387adc43d6e2de669d2ec5e88ba756ef726aa4a06207293dd322ec81b3d6a206147bac9d3f5e9944f92363ab54e15ab133c1a74956c562e13e25c9f4ca2e0f29f4fd4eb1162798d349858a9d6f2915f5b96a57d498bc541ec9f2ca4fa2d4e13531a7d6a8bb3e561358793534c5e966b79fca64ad7093afd561ec9f1a62fcf64f9d56e18e7f97ebd117659275fa7c539964d89734e560ea9f5fadd3a17eab24e9f5d87b3ccab0bf939aeb70bf0a75bcacf6ff948a74ac267272de56c702be794fd6d3623c1965bcccf24ba7e571719631c9729c712664bade56ff2364b8f269a56d758879af4ab28679a7c29ccb35d6235d3ead16e7991b0c7175891b45d3e9b1e6558f35b8a18ea0fa3aadd3b3314331907274fafdee35c69a4ebf2ca5955209d3b94f3f69cac4592e5587520d4f4309720cee4d8a1c9d7e49dae51cab894d1d3faeccc9383ca9e8e14e839fd96567b0999e4631fe561023ec9d7e4d82a56a8b94ead07995a3c46c41abb2ba38539072b2fe667b3a85392e2b2aec9d3541cac45a6a20e4ebf4ea7c6b94e48ca745d3616e4bccc69c5c3c92e419a6a795ac59f0d))))
(br 144
(br 131
(k 9 15 0x8bbbd76c92ac9994eb71666397622cb35b85dcccb377ac45b93e25e4fade662dd4e45cab27d76770c71de9f9984bc9f0f6ef34cef335b82665e1cd474cc4cca51ab76287b27c4faad762ed5b22f4716e2dd8e4fccd6231c6b9bc31cb337b2422d7eab18e35d16599de15a64cfceeb724a2673f2ecee9f85cb427d7613ebb1664fa4e4fe16a708b6bb155624b0b274978f631e161edde4faed923bc42d2e51cff53accd72167f93379b1c3fd329f58a842fc974e9764f84fa6427d327f1323bd2f27e6694a7425e5e43d1ac55b8d71e620dfec702cb4c6f45845966319fd3a4cd36b72669f58b2c35cb72fc9f458a925da627eb70f641916bf27e164cd170e20834fa8532b0a2c4c8fad30d751d6b28729968b720cd727d1628cb320e7e28c9969c2cfe584994a441a2f0b0859a65bd961b3313e5b85b9fca3afc9f85c953a132d31e641b1cd70cb99a7d623fc9f93f7fa168316f0f10659a7d4ebd)
(br 119
(k 9 14 0xa127c9731c31d26d7126d31a625d766b893136a1147a48cad39ca8c4ec934b8a3a6697a4da6ad12f51d26314997f8509a6936b819e56936386751cc735cde265174cd3ecb1a6136c7498bf9983dafe164b49d206675d90b063d265ea1ccd5ac9286a49498b82ccbc96d0e661a72f50d034b5f60f7331164bd364fcb450d1653c0d82cf09b9992918d320ffa68ad26e5f334e897ccd9e256972569962851a870b0a7a199f490a7a1946c50752aa9d3169a9c94397cccee4a4cf2169912f9492367d24ad93b6087397ccd0a4ad3b4cc45d2b4bd8c3151b3f25622e6613f3313e58cacc69fd344dd8a4a53364838a2c991f45694cb34ad2e15bb0b14aaccdf72f4984e98a58d1ccf28e94a9c5ad4e22d63332661cd330b0cf19f4931516117439989b126c9216bf4c88b4cdf72f8189325299a742569722d324bc8d4eb142353a45ac596b7)
(k 9 15 0x2f49f25eb72ec5061e43d2b2ee5ec51324f856aac9f2c54e1e6b332ca77f84da17251fecb13f1b216f36384fccca7094d0d4eab13e5dbcc93c2d7e32c318de3a93ebf0de5f8ffa093ea71393dca49ca562cc7787b14379a6b10aaafe4f0b5b8b726f1b26ef30d30d379a0e5651c8d9e7374d81d50a5696f1b18242bcd7f3304fa0e5617a95d1c204bd594f7374d88524e8126ea389f20e4e692dd7f251825b8bd0696095b03a189d214bd0a934d5a6992812e9395a7e9bd94428b156d2636a767c3433cf65893e978b73cd2f858b127d0b0d358a17391421835b379a72f8b8c534caec9c93c2c85bcc67a1662c6e1a314cf1e64e52f1a6f34993e5bd045d98a34c5fade52990c56796ea7959270830d3a38bd40eaa993088317e994e9770b15a5093e2deca52493a16834eb3c67b164ad712632dfe35cff558cb1627fa5e935b8a70a755afc65a361ed1b7fb1c57e4e2f4931265ed54637f88185691cbf26c5e94d17552725698e5eb799856996d70b1519971719640cbdafadc65afc2dcd39c8b765bfe2a29c9724c2f5125fcd495a3497992326ca9b0d35484db1e5a81ab435d1609354a9cd7b2a06c12669b8b2a4c48af5034688540d62214931ae1ec9b64af50397add9efb)))
(br 152
(br 131
(k 9 14 0x10b0bb3de5e3d8c71761bd173fa0616c921621642d7ef729d1642e2e3dd0b59aac9794e998a4cbdee07540c5c9f97f0d3be16b716e85ad67da66638b7778f30c6ab1a6859bc4ccc6b7868b30e68122c3faac6998e4b566459bc69a7ea2847a050d9698d0b08b5b9a634ddf338bac442d8e4cd3e1ef2f1ec5998e77c2c35e167b8b55da7d9214eb31ee2ecf70d11b1742c205769f5584693f33252a710286b14779179f899a2f3f22eef96c2d6e7701bd16c5638bb4f845cc6b327c4f98e45dae6f0f327d8e7d8a399cbb29ad727e2e8158851c9f3f94eb31624cd3e10245afc9f85c3427e171755885b1c99bbc7795985c5d92a112f639334f9173cc6f0831be669f5888a9fc8a87f62897a2c7f58d1c92bdc8697e0ea8d2c5de2753f335bb2c7d859946244d7699be2e2dd2516ea79487d86f27e2f47069a642ad62718b9fc5596e44cb34fa9e2a2fc5596e7f1e614c7b5ba74a71473f9de37ac42e8bf4c89d6584d916a70f645a756e9f998bf0c93faac6b9923252597844afca7a39ec4fcbf459361de771ed3a53947324d73fadc459462a7253d85f18532495172ea7e16bd)
(br 119
(k 9 14 0x27e6a2caec95936c7126d32fc45d7645dee4ec9340e16c903ba4c9b6397e22e9b24da6bd05da6d428188934c8ab5c7da2e3ed176b91769ce52627c1fc9397b4cbf5ea8c6285da343b875539ec2ea4640a7e66c113245c4fa662a13a9f99891a2e1e53e8904fcce2e9b22f2b58b2c455f68b85ea9d153de82454cf192f7979173dd3e22f392568532d622276b22afb2ea2fe2a2870f4adef411ee9f19e45def2f14e459266590a45e720f3173ed0332d36126a745c8abee56b1a49614ac2c6563ba9c5892b658a33bc5d8a18a81216bd25222e167721e468a3a726ba2c73379928922a7ba164690b64a6c14ebd4686b162930cb97bdd2f2b13f4b503858cb4be2abf4c8304df1708b196a99c90b2c522117393053e17b3964a240c2589829f3269a59d5f22e8ad8c32e2ef7306729b0776092242d9217a3bc4d3ebf027afe8eaf865ac44cd5d398a824d62978bcae66b7)
(br 107
(k 8 12 0x3dd2345432e2b3510f32e6a27cf314eb7958f314e92ade92b310b568fb65893cbd0b6489f21662c94629ee85a65e6c71268596242d3e42de614e4cca4c51125697e40c54628bf4cc2d6e2b4c13cc3b89f5f95b2567c0c272b127297c2d32272b133d15a48659bcc715624d6e65a04679567762c5c264a75b8992165b99ead1762756e2759ebf9286299f5316e9f19f0b059a154e7d87934e2eb19c8629ee85a6427e7f2579c344953a2254e27c9ca9ebe0f6126cf97a749f29e924542fd3a1069d67c95e627d2909d27d13156592f34c4f9e697cac24e5e4bc8d5bca45b93e87a5e1ec6b5fc2d32bd)
(br 125
(k 7 10 0x2c451d56bf19232d62c7117434fe81a5e2c4594b186a072799832d63178aadc97917659922cca95592f25f2b11eaf89397c5c57d630d5bbdc639ee9ba2e2a463cb4a1c0d5a4351728e8bc0d824aca39630d11a58c0d175b84ae9250aa4bd22e5bc0e5ecf)
(k 9 17 0x2f443e527b859c3d8ab714e6390b5f8c72fc9f65885ab49f14e4fc3c22ea9a3d576089f56bdc938c15392585885c95eebf5587b8a38bce48b98e45deecb5887b14240a7c4cd174fa164496234c41cdc42afe4a40c92a66859de86ad0ee4fa2e1ec9f5383da3c3da4c3da169b14355e668ba7d02c1679171d4ad4ac1dd8a34cb350def0f26e15a9597f33939034ad9e24b29879ec8789595a79a19332af179cac427e7726e722873f33d5a51d7f0b01f55a7965a7249cab997179983cc95432fe162fcb324dee9f5b90b17e4ae7ec7056cdc42e6e9b2165ba6ea3afc2c68f2b99b3ca08679ec9f92c3c998b711e67ac45496e9f9590b21e9f92bdde70d1961e66f2d56617aab539250fe4dac4a74553e2acbd15a4c98265a6685a7e2e23cc92b4cb2566595a26a9342d921dc9b32d7b2f15a4553365a7c1276528ecb4965e42e7e4fbcd8e4bc5393a9f13f0b1334f8bd85b241d61640c9f5d881ab481b054eab22a5da16f35f81be5ec70778797f0343449a06292791bcd365895cbc95c3e5243ca3c0e2a31d0d256cb6282f5e73f85d041de1a5ea061272b435032f64e51c525524fa4c772d7032f61ea704bcee59d250387a1631ccb40d8b25045c35035f8af95f4f9575fc345fc0e4e9fcccab9268199625b5b6294d0a93a9228d196b12be9f998bd85c5d6e18e5ea076b2064e57ab7206c126a858e224d526990331ca934ed6b5103a189318e869dc34e72bd28f035b983330f65b8a9cfd473b8a714296c9d3e20451e7ea124e5967e935489fa9ca9c9cb78184d9525253f4eadd7a0834ec9c4e98ab2cfd8f2505ed554d17a1634d96d6d6e136c560c5d9f13)))))
(br 148
(br 146
(k 8 14 0x33c46a16b707ba3d7e214bd83aac5f96e85a8c639ee4fd0f1ed0b5b83da4c3de1a8516ebd67a6c6396e33d0b146b73e91e15707216b759855c1d8a28cab2dcc51330b6bd8414eab2dd6633cb76389ab1c85b24cf0a99fa5613a7ba4a1ab73b887adccf25ec716f0d1662de56d749855afcc733c4be26b71e667853a350b5bb5e06216b719e6390f4bd6f1310b868b759c1c2756ed75ea442fcd7868658eec5638ff3dc81afcd755865bdc49a16c710f85afc17f0b4cb5d7a0c55256681a0424e1e4ad96a921e13a59c3e264fcbf13a53cadaebd1fe7ba7e1cc771bc7b87c356f410d78190b6390b6487b3fc639ae931ae5fc2d7a3dc86952bf35c85c1d562266b97e43536f30d78195286a3d9ea11ee14e18d770d5f89facc428d30d838a921e3da170d21e2fdaf035b824d022849334c345b87b1a54e6bc0d9ec1)
(k 9 17 0x2f417b2f87a4c4bcbf4cbcccf28225ea0af5322f54eb70f367865cad035b8c74c881adccf608cb0c132d6e3059ea909390acf8d8a17996e2c596c716e2dccf60c0c5f99e13a53afd4635d9606118c6fa0a66915b8c7256d72dc50922bf4caf6aa2bed71e61ed6ebf1628d9e6cf16e34cb72a45bace3616eb379c3c24d7a34d926781746f4889d30d056e16e63a65632fa48a4bccab12fa4adc42c95adca75f92f06f1fd26cb25e95addae67af46795f2fccf0c9459332f5bc0c324bd42e5e67837a650b4d5e607d23d32a4cbd6ec7b0c4c126c59c8bf4e4a75e8bd21634d49588931429b34c85afc49b5d7b2f4c9331274112b499fe87837a2d3391ac5961773329d821333da1697a44878611e4854e4b38996d556174104ec4eba2252b25637a6692b12260ce6ba0458a275d45858d24bd2ba5ece54e4ad2313a64c4c35d7b0b4cd8489899408aac0d52c15bbbc50865cd5622dd8216e3bcb3429335ea4429c7797b3342ac45bb06da1625596f3f31cef20442d920dec70deef3fd6255cd4a383fafcd36496e4fdae2569ca854ebdb085da148aa645b8b34297a910ff5e8bb1df33648b32a556a10b71df334285bb1c2de2aef4cac693070b710f216bb5596f07216f3428ab19f5319f0b9c81ed0b55c1c85bcc2643beaeaacce16b7488cb41c2fc9cb3cf685bcd4232cab1ee6b97e3dc639aec542d32f31ae25a91a19e642c9f9ee87a6d2b9cade8218e6b96e4db2c5b8c74cbcc7996e33c65bdc32ceab74d86bbcccf3fc22d2e69ade57390ab3085b9a6854e54e3cc3f91eab1bc559a6ff2b665ade6707588bf14e1fc34a9e0e0c2f714340aeca75faac6b879afd2b0d255cf67799841d5d4ecf17e9592b6ba1e22ca73d837bccd785add830d))
(k 8 15 0x8b9f641cef9991322eef3ed9e3edee858bb33e4a117899de7db3cf720e6b9f7151de8b9f75513f2548907132ef19e7bbec27e0e77856bbc9f679073bc59bedee35d073be1689b088599f1322f0718efb0bb83bbc839f715508451498bc4c2858e1666393f352dc0df471fd66d38bc1c2dc91d266616e2dcd3998b9a4cad7bd262eef16e679ee2dd163dc45c7bd2526b759849addde63bed6222683a1a9f1762cd0d53893c35ee14e54d1747c1d8aab25627e1a215de3bc4fc35ee3bc44c3616216ef1177787b869dc42e2e1147b42e1a9362adc6b9f629cfb45d3377829cd2898689b07554a4c4ad520ee69869dea162b3d8339)))))
(br 100
(br 86
(k 9 16 0x9689f2a59f2513e5b89f2a59e42c54b3c85b1e63330c34f8c327d8e1794f898da5532516e618bed453e5458f49888b7256bf142c7111928b7a49069f9084da7cd32dc4f87f1352de928f24e3fa0d8f3358826a54b0cff4f9662764ed258f110c74ca2e18e832a586a18a8c316250c5d251175b97e54d3e0fe7709f3e93261a858f310c331eaa9685f98ea192c86162a4b331c558b320d8eb508363b0c34cab13e55accc75a854a7c55acc5bb1d87497bc1c8588193f0b0d398bdc89a5681b3d6a1265f18e9b9fc8990754e629f22213f498389f4bd3798c544ae9225e8113a5aa7e62cf2269093b31d5344d3741d2f98c2e2e0fec7102638651ed3b0313e31cff390c73f8d3207554ec8428c932760646cb50fb512421575146e92611233fa753ecf92b5c24b2140d6e0ff92c85035f85b8f73107b3fe4b1163881b5c81adc4e5113f91ec75882fe07211ae41d11638c7223174791141d7f318a93531d1102acfea112f47c45664dd52152a11071163cc5ee48413a9b63892a6c5964a9354a849292b0f7312672563c449795192a420feab07f5587b5b9069d26a5b92554a4e630367bec304a126881498ea5851218e61a8469986225f7617b8fb1334944fc5e923eec2811173ed36c122e24df6a16790b2273318f3508b5092642d87611a6898c74cd8644cf71169b9ff478bd256252430c50d55fe22d8e08761a846198e5bc0c2fca1adcc73090718f2f50cef490ff5f98e1ec773ed6e49d87254eccc838b724c7b0f64eb1e4b0b137a18499a7498b84d926419847fa242fcd3a48931cc7b1367714e6641a764a27e9ba4c1263dd553b037db3e42ef)
(br 80
(k 9 17 0x60a624bccfa4ccca3a66858a8a0485b1d762a45497b2767c9458a2a0872ad5510e55d24e27f07f38ac4bba88379c438d5616292f727f0b61846d534fc2e4a176c717a42e421c5139885e93ea8984a8c46933308959952c317a3048f548c7243275d827cb3a3c8617255fc1c26e41c85115259e8592726c63bdc40c49b1e630b4c90728c558ab2c54683c544c64e4c536cf2624c60f0b8b95121ea8a4c499fc2057e27d662cd8e40e5217a993052626cab2fd3b0b13e2164dc855627d035f89f2fc2469d6089fa751b79a6d7acf92b5c67858c5c5fcbc638f759c1c35e061ef2f5998f113f8bf22ad731c2f4c78db3d3644463a0f1518e23e22f70c75dd2f0ee7b9ee22cf5492131c26d2763aec8198ea1860af4c74d83bb0463a3d52cf92841d3a5dafc5590740d62d713a41cc35d90758b1c30455c1d66638c32fc8f31d52f722e2f43daa62240c4eaf423cab1ecca1ed3aa960b3e62fb1ee12b94a4cf7639296197e2567d98689d844798f3112b63c844ad8e26cbf339ef295d85f89363c2c8b8ff4a4ce19c19e432f63aec6199e4cc63ca5768f92892aeccf093912ff5d8ff67825f5599afcbb30d3b2110b5f9666798645d0b2ece60f661aeccf4783db3cbb2fcc34ecc4859322ec3da5ebf998b3216bf2ec228f6cf9287761ca5822172513a9087b94cccc710b8bacc27caac2cff9989f106ff9284e4c6ff8baec5883dc853a4853985893cc5ee20c7b13a871768f10ec194b0e0eef)
(k 9 14 0x4f9f4bb4544289f5ec2c8590b44ad427dee44b0c0ca47ac56e6389311f117bbec9989d618c313f334284493b335e8c72f50342c2a4b767888a7d3a206b744cce2633c88bdc88a269d16625eb78189d5ea25f6bf09d5f840d6228b1348d9e17ac72752f85a529b1ee678772153abf5b8859864fa52bb2c49d176771295daf60e2ec4eafc5d8a9c5d664cd7e61c1c4d89b30c99948714e49940840cbd8599e9b398f733c7724d1e22ecf1dcfb4eadc45cc34f86f17a54eaf17206fb4d88197ab74cb0512ef09bc0cef5b956599620ef5b93e55c2d7a51d153dc5bb3c5ba0f0b1ee67a16a690b83a23870b78599f6b5a8b728c9bc549b956cf1264f9565b9559795383c2e2e2065e93ab72acf716e40cbd4e956cf2067798eb17db5c5b95331ca9ccd76275371399badc3d84ecc5215bb1e1613abb2422673731d224eadc275395eb059e33c67982bb12681867274c11846b5e89340d2f42cfab79481529131cfe4f8931825ba25df0b20e1ff074f84fc1c6091eef44aed66264c72ac5593e525512065ecc494c4552cf1074f890b1c90aa29f4caec8192f42d8e7787725e85b1cef5d9112228f54903242ef30c81c2d6e445133bc54a3c42cef90a144c52142a16b74fa744448197b51679c45988113e5ba75de33d0b4dc2dcfba8a760626e9b27c7996e9d5e82cd82ef16e3044e936b777c0c3096626c458d69d5baf65230c9f13e61adc27d3a3bdfebb0b77db3c83c2e42895f9032f43da3a2dcef97a4c4d8639665ea6d39498812f43bd6e5857a93126102b7818935eca4265264ec84fb0b1de818a8a6d7a52481a744453eab055c453eb508b9493ebd3eb3daf25)))
(br 96
(br 98
(br 148
(k 8 15 0x21d0735c7fa0eab2ae779aecf13b3b90743d6677adc43c9b8eeff1031dc4187779cdd7f33868cb8380d2bf41d565b8879dcd767c34b31375f99e43d6e2169b33daf03928bb196b133c274a33baddde6f1ae21693a4d6e6581fd562bb3779afcd709bcee3ab73b82acf33bafc3ba26b716e2dceed7819071e681afd522fcbb2c423e063baddde99043b2dde4dd1341d7e21aa36b9210ee49c346b8d79292f89c0c3b92b35c4bcca3bd1e06ef5b820e8f2b0a179cdc2261a40e4ad714a5192b51cd781833afd42ef67a2c54e1e41d0f5b8917f99e2dcb1041a56a186b3d1629495b3c95ac45b97e67a2c2ac8eadccf869de061a6b11621dd6e2949d0de34a459f03045906690d23c9ed9ea1778ab20e40ccb24cf2b15989332c87b3d52a7)
(k 9 13 0x2cca711e53b2c9b89b40a1ab71de40a1acf11783a1aab10224c40c0c26cde3b9270d5b86796e8b206659271758a2435cbf819561de81adcab4085fbcc838799dd7eab09b2ad261e44d9be063cc40cf3b4c74eeb786a642270d40d7e24c5391ecb58850c1c50a06bf558f3226930de3bcee8b87553c0d9ea91de5f897a4dae274379f651cec3bc9b379337dc0c7fa4d6e24c3b875458b728ddf2d09d2c5164bd437dc0d9e2fcb101661a7740d7eab1264ed0d3b845afc9b29c97a4a539de06b71621130311a775bbbd320a765ac4285035faac28853a6efb498ef22efb29e06cf54c845d99659865a2ca36b877accd71af2d1ae93037c354e45dae4341e61b174788143491a2e8f77b2d621164c9367d9670d21aef0a38b8fb598a728dde1ec14f1d3c847c747b37cee1a770fb4087f43c1dd3258a3e1a935b81353649a047d942a913751942ef10245d2b34879102ad0f234a965a29c85a945386f479a5430d678b31f71722e087cecee9986adc7dbdc47823e4a2654f3b3b943071373b92545d36538a989854a4c45952a17db3d5739))
(br 134
(br 148
(k 9 15 0xcb35c2a55642d4abf043b2cb3136d75e87ba165dafd5642d6e0a55d906bf13ad767c942de065e89d2c56619e8315652aec3dd0642c5bd066ef35f840e4aa50ee9d6b84793699ac5966f17e5b9ae3bcbf2dc5bb5d3a14ad767a2c489073dcb74e8ef274f765b0c838692a496294529e5762fd0626dae244ab33cc30f254af46b952b1988832442957633d060bd43a94b733dae79b0a9c5e99e266819bd6e2dccf0775bcec41c0c6186f5d8c341af54e1de839bc49a9c24cff53af41754e29d0f6990f3ccdeb70931debd37b0d662c481adc5ba2c5d9035b84daf506991262c48b8189d2aeb596e655ea9dae28c5494653b3c504ba459035391d1af0b4cadd7e8910b538f707f42e0ea755887a0ea761907186f73fd961dc3ba941163f9a53a7b97653aac5d8bb9291650d4ecf5f853976bd14e5db3c5d8ff2ed0f448832ecee2ed4354d5583b0ddea1)
(br 156
(k 9 16 0x26ca70bb33d0b29d6e558679ae65966814fa143dd963dccf42daea50ef5d8ab2dc9b3bdee1de9b85a6422e83a7d662f4936b856c5d073fc839074fc2d4e07f27d86ad15b888a15eacc2653ed70bd3f8ad49986cb1963b8a52f4e21dd07508911426ba7cca30c9f56a9dee284911ae65a047b9ae5b9fe35cb316e4793f1332e2e378bd538b77d9e427d966ba657628452b5c1029b7dab59f511ae0debb3dc5393249c2d6e1df0b3dc2cc9fbbe172d618c31862dd36bb03d96c41c2d761bd86a714e29c9f106ef85832a9deeb31324f8831cd4ed75e86909f779ae3ecc356cb48b902348a76bd5c61936539aebd67a24256598891729cc319efb56869a9c69cec1be2e53af5de45c27e2e54e0e2f5df0b0b73bd164dcef8b9f6224585079da226553d1c126795392720ca788bdd66194879de24e6e8913633ca6499a624c9b37c5c5b99e9d9defb106699261a69f06f32ace761667916622224499e57aa7106996b8ff45c1bc32b4d3e27e0e49c37c5ddf330a720c6f83845a7ca7568fb1364f9bc438794fa9ccb4706f538933f87f3fcef4387fa2e6547bdd96b1)
(k 9 15 0x2b502bb0f75990753aac3bd365994eb70ef4d94e27d5acf1965992b41d4ebd02fe667bd056e1dc8b22e9f678a129cef1eeb361835c9b27cde5fadc7da6654ef28585fccc8b4fb3d02037add361bcc34fbbc27c41bbe16b30bb4e9414fb5c77a162d6835e59e176ef99861cce0ea75e8ef0831b54ed73cc1bd3e29d7b0758a248795a30c5997e55d12b717e7bbce8232ca733d7a2dc79afc7797f0b15649996f717e3ed5acf409030caa72cc7794e7b86f27e0ecb58aa42dd761bcab53858a6ca71625ae16836b8bb186f71761b5626f6588510a65bdc79aec40d56a71573b90b5b8658ef3379a757e2dc45ca72dd7630d06ef0735896e839e642cb1216f341b5c7ba1640c7779afd1220e77aec79bdd0b50a645d94e26653c0c935b8ef20e77acca761851cb75f94351dde6bcb453a8e29e8703678b733cd70831be0ea75e84f97624e16b730c51e5a81b3c29d8624c9ba8ca7679a435e3683ac427e0e41d4e6baf6f232c41b5c658a77781fcb2ab156798772256e9d5fccc539076589b49d7e6b85bd1ddebb0a1838832fca1778539de8920cbf6bc2d3220ecb29c6589f2c5de1df3b40ccb5f91d2b4778bd2c64f554fd4f3320e285df0b0d24997a17e7d94f4381b3d53211ae5b9fe1966b9853e2dcff27d7635cb313ea71564fab5ee136538a79faa2d71f6539334fab59e1eecb1eed713e53831a7d764c5eebf285322c4589867993f310cf9589f29cf76584fa757e5909f3cdee3cd9ea11ee29ca8bdd865948994f4524b5167ab55311)))
(br 86
(k 8 13 0x27cef4d435cef5d9ee67a0423d6245d07558ab33c81ac4cb9a8d70fb7baac6b9ee9f33d033108bb3dae10b4462e29e42ab13ec3838c333df627496b3ddf591076199e589331f6b11ae7db3d020ef35ca769ac427e0e77b0c30c7f90325778ef40df6cf90a2465853c1cef42c4e8fb32e62f761853c4481bbc49903988a749622fb67aa4539ee7f827d4e34e2eb110b11169a9e2eab1ee85b0e0e45c8bb3dae12745deeab30c7b94e47ac424c9b54b3df611e7fcec409fecb0e6479fec324a3ec41c965a186ff50b3ddf39)
(br 80
(k 9 13 0x1273fcd2ac952cf4e443d7a6794f2919e0cf81afc8189333d7ad794c4c2f4a953855c5d7632c55986a722e2ad4e61aee420a7558a761c843fcc353af65307061bfe424e8ff09d61c85762a47fce59e2ec3fd4ebd05dafe6648ca320c7b53b3c3b8bb21eaba9e5629cbb83b0e52ef0f71664f8a754c1c858657b8a94e92394bbd862a45490b3dd66216b353c1c5397e7bbed562a48bb5c8ba0654bec4793a2a652ef67867bec274ab13f0b53c1c1534fcf685a9c73948cf42c42d4f294eb5c29c5db0e5248c91c2ce62a442c7b53987294ebbd7b312423fcd20d2fb2427fbbd9e1cc679de9d196839deff5e9031fe2fd57211febd0bb7fbbd323dc27e43070f765a0ec320e7b9aebd17a6bb3c5e861a7642efac8ab1de859eec32227d8ff27ddecf548c310b53aacff0c37bbec7b9513ddfecb216d708591e89618bb7fbbc8b95245dae246692ca3b912ff77b3e7235c8390761acc67aa43fd9650c43c43ea67f918939784967a6d0b6baf421c91a16d72cc7faec859fea75e8379fe8920e9d246379fe42d4aa720ebb618a92f42fc8a5e97733139339766b9b48367bbe5325)
(k 9 14 0x12d26667c0c8b9860de4a44fc2ccaa75e97f0716e7b93b40cc3206b10c383af54e40d7e0655ea9d9efb1865896e0eeb79d89988185adc40b3e5a06fa3accbf0a79489985a66b730c51d4ecf8188727d0b2ec8bb3c3ecca4ccdeb725285acc5d86f6186f599f62730b3985d1bcfb4ea9d7aef0ef1de81c2c77a07295b8fb29d9e21440a4c164399b54e4c8817dc0d622be41a9c5988b9f69b24d6220c3dd7d4f37132505173ec379df5325267cdd368101be6f173ed364c9230df1742d4e732d6a0a2e7d8fb45ea245cfb678a745c9985843a163796f4129e529d5eb5c4cd3e10e9d043aed3ad710799a7ca75e843bbc8ba7c8b9f6d729c1be2e7b82a35337c5dae731ae7b9de24c63234779be2e8f589293dd86cb1de6ba423ecbf13aef35eb21845990f20dde5fa75522cc5399eef12626cf729d7a67b5e72121679febd0859ee2dc9b29e52bd83acc95a428192d2527dc0d9ebf0bf4285dc850b1772981903618909372d24294c0d9e1ac678999bd6f313ec949fea71fe859ee29e52b35ebbc2edde2cdee43cff5389cbfd3e21e7f9df290ff599def761b2d1325)))))
(br 136
(br 134
(br 88
(k 8 13 0x19e639ee83a0c83936bb16e4da0e9c8ff51ccf95a9c5458e544a8c5c4194ef71a6ff226cf9c95115ba8ce49a9a64fc4d96ebe86969cce434983ab448493a2e7f8713eca783ce43fd465b87183aa68e2b6b72928f0bead11f1b0ad9cc9d077b86396f3f3fc95a0ec312216eff958651a66983a9e52b304cab49595b5f6383ecf269ade0e49dee177173dd1e13956ccc28e8399c1c2cf4728a34d4449a4699d7c598c75b3c8ad69c5d3e10669c847ba8f2d0ca83ca42b68e9cc9c638fe548aed1d4b94cadfecb07120c519265f29c44e2e539f67f22e53a7e8e236a77b91726d2b67846d2334d4e8bab44fcd38bc1c9191b8b86996498a46799fa6e9249d1715641cfc31cf2136792ac839f87d12ead1067f2dc3c95648d069b4fd1c26e3693bdd321fcb726c4dad42dcd351d3f3293695a9e52d7)
(k 9 15 0x9f4e4559869d083a2e9f4d939938c327c839fe4f9e6a2bb22e8d89f30e4e26c2b4bf99d469229cbd27c7d94eab0cb93b0e72f72723f9361e6a39ee4dd257ecf1fe1ecff5e9661ec3daf479976ab5f8bb0f6f367987291ae156419f6c72dc5e95a27d6ecb28e798f33f96e619795244f8ad61c9c50556619fc18c6b4fade66bf4e826d3ebd0ff5593ec730c55adc4f89f5589f0aa3f9ed8e1867f13eb74eafc16e9fcad7e2ddaf295382dd5a4d94e47c5c61bfc27e2e1ec9f7fb2c32de67f98625d3f070f247893aacb79fb5c3cc2abfc938f3a8b1cf65446326d3ebf5d8c713eab2dcc31565b856cfd86fb16e6191e2ecad0ee5b20dfecb13e13693a7d5646de6d71fe13f3304ed1e66835589f5b98650c4fcec3089f4d96e50cfe2dd3b332931b79afdee990ff658839fecb1e6bf0ff95a0e5fb0c1073d93eb730d5a1e6c72dc8ba0e9f658ab2dc61cac4d4fa32d2b2ca7c4f83f90e41c9d86ad24a65bcd7f334e85f9ec17f51275969f0839fe5f9d428ab4f61d428a753eb720e2752b5f8bf9f87fcae52c353853b0c799073cd86b316e6193379b2c4f89f5b96b083839f73f61ab46185596e20d3f4724af34eafdee26c29e7e1ee8f2b159514ea5153ab2892d1d3f28f33a88d261ab448d1328d3e08f2deca94cfc3dd1e5629c51ed2a2892d9ea3331239f97799a8f49569131475466651cf74fe9325292c379afd9ea9))
(br 146
(k 9 13 0x13b0711e41d5613f276393a35cbf41ea2bb3dc6bb3c3fd9e7b86b9fecf17a4f8ab33c6baf4b22acff349fc27d762adee35d9e9ba8d242f5966ba86206cf3cc7bb2d0727e81b5ea3291ae27cb71f6c715acb21e3cc7993e7d20634d3e63ab666bf4e8ad2f42757e9f13f070bfa393e30d5ac70c77dbfc5f9ae3fd0f35d7a63ca54e17a5b93ecb17a55b5c157510c69d4fafc479567f9276390331e5218ecb136d70ff30cf363c1c40afea2a10ff1af51818fb35c9f8fb3c8b74eccc1fd427d9af5163ab57635d170f325250c3d962757e4bdaebd1065f8ad658a12b4c37d82fc4fcfd2fa8c8daec77ba64638fb7f8bf1e656bfc4bea26595118683186ad7db1dee0509365fd452231d5afb678cf10630c7f98ecf56bec9398e43cf314961ab5eecb1062fde64f84fa5eb70d269906c3568619e7354fc5693f79b1def074e8cf13f54566545430716e43d4e292f37b8f743cc350b2e52a9)
(br 86
(k 9 15 0x11b31d15a4ac48db3c33cf22acc7206639e4525566995331cf317588ab31c63ac4f74ccc42a57e13aa95b8ab2dd761a69f22eb70a14cd3ec713e31d4e31d3231cab8bb5d620d7a4c0cc745ca494e46c9d99aa59f13156618c318f33156205a71718e20451ebeb74d4d38b9e56207f8a9ef3505ba5d62618c3558b169c5c3893a49e664d5eec74c89f266b722a7b8f74eb0d522ec9f2acc30c38b8790fe5ba743f96f153dd3e4bc23ea25393b331763f93b1525ef763a644f9ee07b4eccd6e2567b88399a7586a9156698ff1453fda6559642dcc33c92e2dcff698d355c5d16157174cd3e09f3fcb3151eec35987125e53a2e546667f2664badd8eb1a4c1c31c7b1a556618c76785bb1c958d733cb731e62810b37b99e7f87bcc58f351538b91751d5f63ce562156619631717e6bc0c4ae8e7b93527eb130c47ade62c74c87bb1c7bb0c4e8c363b3d52fb)
(k 9 15 0x5bca6065ea644cd9ea90ab30d523dc4fa2b170b79491e16556a7588bd1867997aa95fc1c2dc8f7b99e0f32b4e42ca72ab539322dc4eafc2dcc383a9c55bdc53b3d52fb20611ebb16e9d4f97a1864fa9c4f899a7cf35b9869d3dd5226d2b03ca756e5382dd529d3f8999069d4fc1d62cb22a27e8b9fd62678932ec9093e8bac4cf4d82c53f170ab5d81ed524fd1d9ebf19e4a4fed78985593e61a9cbb1aeb10ab27d4e99a2e1564fa9c658f32ac9f63ccc35d6255c5ea27f0f3948bd9789f5a87993ebf9986b93eb12ae2e9b0f64f88b3dc9d55894a9c9d61aa60e17e7fc54f72ec5d9aeb11628197acf0a3afcc7558979eebf31d9e2ecd7243074ad627f0f75f8f79795611b978fe47b5d622fcbd2c47b67a6c7b841bdd563dd8611e9167aa5f625e7993ec70ab539762a59ebf02754e875e9e618f334f8bd2cd560e2a718e4cd295ec9d862c62e29c9d22a9f13aab0c75393ac354c1c8b8b130cab838ab30d8e2cc55986c7156a97b8bd18e9b2a59efb0bf5593f1e52d18f3958879962c77b99e2aca4b1e2a06593a9cb594b5e62a1))))
(br 88
(br 148
(k 9 14 0x618fa8507ba160e1324990ab706f2dd0b0744bbc5a94e40cbd4cb5c2ce0e2cdae22cc3265de3dc95b1c5b8b763c1c1ee9995a0eef3eb2c4bd8e21693a5ec740c1e703658c71e7034ccc42735f659e648c934ccadae1fe6baf43fd96c70fe8595649c90a35fe14ea4a14cb61ace0e30c61b1c61936485129ca8c1bc994ccc33c895b0d3a19c638cf2b4586f10fa4a4cc37bb2c638ff538bb9986720c23e3a87dac4799623e92a50998e976184794e521aabfd870777a842c2bd2848b14ed3778936b96126c23a894ad0a1132d9cacc34d26d75b8f73fcb70b79f9fe8b16e7fb0c859365b8cf23c8926d6a42c9b2dd32d7798b711e5b8ab3dcb734d0aa701bd0ab32dcd3538ff2ecd32de664fd3308353af45288b7fa8586ef13234c995eb5e0e3dcd7166b73bc5b87f3bdeec31ee34dfe48dde1165992352d8eff3bc1de83619964f611525b9ae7b8a730c4cade1e185ff2b2467b8f32de1e48dde9b16e3fc6f43cd3538a126ca71e649dfe5ba66d62dd861865bbbe670765c3483886b5c23dae5b9972b0c765c1d6a0676592b5bbbc65c1d8649cff19e7fbcccb0b732ca7818f332d8ed7186538c7509970711d6184ad8653c0d6e0cec383996efb08a725663c4c67850b3cd751844a4d6f0d186538c750c1c224b7498c310761a8d42ef2562cc1bd16c7838d70ff0714e61c3e1a30c83a568b126d377b2e721970725632e0ea91278686bd7d3f4bcff958ab14ecb2860ec712f4999616ea316e6734c5ba2d1218e932dc16e91b1d1669b2e561a6cb83bbd32c5)
(br 134
(k 8 13 0x8b34c879476bc6c30ca7568b727cef428a75ec1c30ccf7790f206ef3ed6e3bc4edfea3d859643cff0d37f96e63b2cd7798c519653c3c539f6cf19e136a7a3b5e36166bcd1c4299632c692ad5356cce0f4923679a0e26d0765aa42edde3ec81bbd6e2dc27e4e77895d1dff61658153477fb1ca3a7ed77990f13687a7ed78d8852f43be8e49cef315fea11fe28eff418b5d1d3337b2e0e9928e858cf2c34742d4ea090b619f61f6c73fc7db3c51d425ec1ca38a341d429dbbc9992741e8ecb4587dcfc5097a65c1c62a16d7065966a7a3c3c5eb3e361ae77a4cbd0ef99b2da739)
(k 9 13 0x13918e992244c9122649ba265e2ad3f34e73170d3a498a19f1b5388d98e4b9a7474ccac539ae10a895b889658991aecb0a31fecb3f937495091b3fcd718e9920646cff49adc5b9fe3fd8e204c76bb2d8a31c638cb4ec9d174fc9b9966bcbcb088b1a6cbaabfc81b3d5afb0c57f8c52858e40cc50994d8ff448d7292810538ce8ba4bfe72a151849a068913922526c55b8c713a9b2249b8677f98e0ce95bfcc74593aa11392a4ca1124cd85fe1952b2568b63b15960fbb0bfcb0aaa69996106cb1f7614e8b748ccb63a6461a2e164aabfc284b2c74593b0c363a867e69ce46388b987397f94718f3328299986a19f8519064bbfc2cb1d1630c97c5c50a862cccd3a2744991765bfda74956bbc1767f34e920e6890b707fa0e66efa4ab50a102895e8ff1864913e77a14528d7409fead09f39956638b9d55fe99133266811174798877b0d3314ea50c377bfeaa116c762ce42ad4e6b8ab27c2ccd7389322955b513f8a3acc9f1f6d74d8b3166ff31c22d8ec377d25421bc69adc54a044f8b769a745b89f418dec716e4dd2f54d474ccde4cd028907331cff4c8ef133639fe8b46e721fe712649b22e618c799bbe92a109b49c30d33a4bbd4227cc7418a7116b769ab4409a68d98e2045b8dec7458b330c8b44845b1d3234c6f54b159707)))
(k 9 13 0xff31c9592530ca756b3c79853c74c342d6eb32166794e42ca726685b0c53b3d5a19f370d25ea9c5ea166293b2f54e998d89bccd0b13761b3c1de6685a65e62dc5696e9d1475586f61b1451de62055acf1474ee4f0b92afc5f95a1274e9fea7206ad5b8b72b62a46d251fe5faac46dfe4951b4bd7ec36285ea06892fc4d9864948da9d264bc4396e8bc9606ad67bec5f8bf0eec362813737a4d8a58c62cfd42c30bf818bf50b3d46434ff0c550cfc49b4c9787b1f687509269d0c30f661d250324d3a4fd4969b3d5a0e69d27ea72b4224cf252a74590d267252aaad4ec0c935bbbc30d4e1162fd3a62aac21c974e98a274c75387b0f69d13aa7314de4a453d25fec3508448991c53abf0c3418994fa9d7b070ca8d8c313f2741e1a638bd30ca71e6c72567995a97adc295860ee40ab4f35bafc34cbf2964e868a583a7c4193e1f67b5692b61bbd3a30c9f0c383d543bd1629cb7698994e89d63cc43fc5f94e9d6189d34c1ed3a459447f87d4e98e995bab62a0f3498619e62ca653b0d9489331c3794e21e43cdf074bb0d8acb)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [102] [104, 106] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
