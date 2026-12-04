import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4`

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

def rootR119 : Nat := 0x2000000000000000000000000800000000000000000000000000000
def rootB119 : Nat := 0x7ff500000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([106, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 107
(br 120
(br 100
(br 101
(br 130
(k 9 14 0x109264b30f733d2a2069f62ae421f098f881c258a4eca190949cbdeead12a21295588a3a1e3fac4f756b0427d2358891c04f7428f756855a5c81a469f62abc59a02156f73f50a47c47c7ccac3eced56f710a4f6122164ab14a84bcad1f0859293d84ac425d5653526f75681f52a4baac5593eaf03e9fd3e1e50949ac44592648c97c252ead62b4c9d89f1a6ab8ea1e25280c844f9fd0f9199e27c4993e34d0343cf640d9eb9206b74584b9f47b8e64c5a68907d23a89559014fabc40d12b71ee918b28f855926f747e3aad13e25c7b48d4f9087b87ae5321a68796f310af3f87b87c8cc133e4a0b12b4da87a4c939ee2de1f4316e26a9cae59f038484f9fc95a470f40c43e86f761a7430c3fc8e1e57844abe8e0d21a5869d21e8907f4e95f2325d8a1861fe470f49e02131305370316eaf12355a5e3e2572712f0367895aac47656cf08ba188b4eb0deeb5)
(br 98
(k 8 14 0x40c4baacb1055bf6364ce1281aa449d3b698ad27cab13efb13eaf186a6ad51224c5aa1c43a769f0a9a0a125aaad2e12681aa45893b50dee50e3681ad59f110b72ace627e061629f27622636ab69bfc09f21ccf4ec36662a47fac49f8d91b40446d6b0d4b88dac521404489f618d6b0d5792524b014442b64b0d69824a913dabc57a7c9996a978187f0b54a863589868f25e1f2304f9f6427b82aca9494fb3ec85a60af266978fcf4578549573d69c96124bd1f48c569a61267513e37ceccf54cce1a13d3ca127baacaf1235592661aa61ef9)
(k 9 14 0x4c54d1625b9952513320699adcca0feb192b3c4cd1e3ec3056147973339a89b2968783fac6668f21e999e64b2313a19e49bed61588f720699b3c4e9a61f582b13b8a925c55a742cdef110d3588ab7bbe458c8c6091646df618357045d85526099666cf9e89d1f20fe7d60ac4918b199b3d36951621a6b127655bdd0a24cb1126f712e91a752a13a69ac47b9f2919d424c757b8c15893a95868d310f10f3391a74919034cc91c3c3e8ff849fd8251c7f93ec107f4aacc3fa672369ac64aad0d34993a0ab35a160207d92aa41f71d54a148687dc75729d67bf46783eac61e1f60210f332c246e7a43c04304fe11eab57ac493a060fe658db3e1a48446c3eb061ab11624363681b3c33d3b8d94d93bde220b39ec049e92acf2c42559f0320667bf5fe156264b799a744e93b53d2f0ab8dcf4d7010ab4a91b2be1a2ae021570f40512b11662cd86f71168490999901274952c6064bc23d723ecf4809129786555e7a6b11eb11120cb0d2a6abbfe7a958d8630b0c36668f7bb3e3ab50b33042ccd6a92d49994d5061e06b8dcf56b2312f35c760230c9d91b43e7a40d1b94acc8888799c438fe19c7f0ff014cd1f1b91ad41fe1a26c8f879fe46d0f88b0495a368ea522343f90d4893d879f426ca3a3d56b591abd6221e932365aa1eab206c325e2c43eaacb59d8ab8dc45ee1ee81a66c12462c4f788899a064aa2c8191ef78ead59ef5)))
(br 105
(br 126
(k 8 12 0x66cf44be22f51373314b171125594a1872b22ecd568ab2e49f99aad20a8ba963e931128691345c92c75055688724c7cb0d1f5ca748f8c111e930a588a3e14b1189aae8e27b2b44d3361861c4446e22f50f5416567da4e5e495331831f8ba9c2ccb96688514b42accc18bc0423d5a222c34bd4e226c355889ab4af0ad899258da3eab3d84fa2eaf0ffa0a2eab448ad2aca72268fc143d97255bfd2e44d2112b90a3f050674995f1718612d1b3ec7b22eee28f21b0a3f1152810b3d88cac2962224aab4289f57c4c99c5df2c5)
(br 86
(k 9 13 0x7aa4b030a79ea3e16c9b99c348f98a47c8d956c5969331664d956b107b4f956c516655858b05234dc7e4a47deaff18a3ed214a51f9283b9273386c5c4bd2966855a5ca522c44d4b2520649b354e1ec8512e3d8fb979338da544ce47254e89325e819269da54a51613686f4aa144989fc0cb213b1f8693b45c9d2152b255884f8f64991355a54f512e1ea49cee1b2f7bc7424e3e44c92c843aa4b3d5384b484cf4db130ea30cfb5b5124f4fa08b96a254b21628849b442c743a9175298b0d090a6cf22cc9092b13f3baba7e9b14a933f90b255891d1165353b86a945287d9f5099e90996b1457676f57bc4429c55a74938e8970de9b09729aaeab24d622433b03064b47959259dd5c7ba3d3e113391259fa929cca425b233f895c44db3d246f761891cf424e7224e232924e24d8684b144864e91bdca5a7b1f0c52c68e4ec4b68f233f9263053f48e3f253d90913f4712e275371f0a4a3c90a5cf64f986f70a59166d7aa9c8b89716c849b52195a4e5f05)
(k 9 14 0x7b99a126f70f71f82ae4f5066bd54e48cab3d905274819eaa7528f529d661057aa9c414cd3d6470124684923828579f313157099e855c2452c1656c547c942c50a94891c061a202b32bc2bd32a713e5c91225c44a7e02b1668a71562ac998fe9914f52c36cf53266a9e46264ab7fc05ea2bcf51eb0125a7abfc3d60227c92aadfe8ba158b1b07b2ba8ec7cf7090a6e3e94c94498fa1f630c8b449edef0d528a92949196655a5e82c7c8288f48c3ac6e7aa70ab9dbddea12d438f74faa4af0fa928fb1f4c3a69093ecc39eac425eae1ef354b53d36aac4255257923256919b54e29c95916a56184295357186849b5568f045b0d4a24c868da3ea7c975884f6772542448676fb5784b87d42d5c4f4fa44c846d559ed8b11043cce4a12f99a1df22c53347e2e16240d4f2323f174a84dac426e768bc7cf752884ac4a711f4d94e9d12a27c7b24a9b3de1aa5828f708ba253e23f0523f174dac422e9b226027b844a7c8fa6d62b31174153e48e06a76684964648d53011059193b88bdc6186d97a2212b0d22221e1a7d14d4f4923a9b48d86d1fd3ecd91a9deac1)))
(br 97
(k 9 14 0x2b4868f97ea74b50ab88b1453927050f620b3d20a88b16561827ed25f6434f92943e536ad1215288ba75f2fd22e86858c5deac1999fc15b0527f1162845dfa568f94293f498ad1573f88b16260f97e95b130f97e88098afd8b897c5e1b490b94e8c120244cbd4a10a9d5698b2d12f7f92f3062ef599a2c568fd9987ebe58a2b456b14459f63165620afd4d84592995c1499be55a9d498ad0c15696b3d0479172b48e7ac58891109b5894f2307f60c0447523548162a933a6c58c5d83337ac3c295fa48d5a2644393aad94a02043a9d5b29405821259492962a02fd15a136a57ea74136a756892ab4f599a02c13381f72594ab42b65280bf413a4954ead94a02c13d91147424a9d569ea2258b292470110d21ab522486b0537335bc0c5692f7a844a9488bd492a0a4950581911415eaad94882905a4a07250934451e295830d21e88982f510a40d118681ed4e8d07988a3c8592a0a4ac81ca5337aab562294828f29796a9920a5a9eac13f602c70b58ea0a4b61a22c45ad5ea07b86a94f50ab9ea5aa6b147a8ab9e844cf490a4e97c34f54cad6224b4f521a96be47d9567aa5f1d07b91c14116a5414f56389ea1cab22d6b115684360705052a226b21e7b91bd582f7)
(br 125
(k 9 16 0xfe63ac4cf097a6e1ac121eb710116ec533e2efd04eaacb762880a6d9a56c44c04cf7ea146093623b332ae1e638ab7b8679ee830cf868b733e3b330b72158a7bc4d173b0b59e8ab628fd314b567822c559cd6b3d2c45a93d7e827aa939a54b586b3c548a1b3d16c58d82ae7aa708b55b161e2ac899627eca58e0ab9ead455ab42ae7ac513e67a5e4591b55c35ef1125262a02938cd8d9ee2363db1501062c8e22f74f92911b91c04c55b82256ab10e6358a50d6b591c0491a225b9177eb149190d246c588bdd56af04e9ec7bc453e3143d86696b3144c756e0cd539ec6299ab70c12756e2c6521825bc35250a74cd6ecd80a6e462223f51d33512a72dc2dcc57e88dc34fd888b513a5a89d262896689d2252ab78ea2d9f0307bc44a58698a3e55a29499a06cf7e92519e7ca0687adc40d0f3dcf623a475259dccdf2ad0f63154a40d9efd4e867bf4b12667ba2e7cab47c87c96e1e33e06b7668cd3f4ad27a5693f62c4416290a27116290122ec57ea24929fa31486bde22a519a568b762be55e93)
(br 129
(k 9 13 0x82adcfd44420afd57a242bd6ef50f78ea52ad1fa33d6e274cd4c84cadd12132b77a8af25c5b1ee7b56cec5794e415114285797267c75320b7475687ea234733cf72b066ca59e19a7aa9e4626224a93568ad264b77aca4475eb010fda79252dd9a23afd4456acf9d8f733c7b8fd5790d3f58233cf74a59a6521a829017e8a714ec1202fd66a24495295b8cd7e92720b1f404f760bd4414cd498c71258fb056248deead3d93b0f5808cd7bc8c2b4f594bfc2256a16192a62949945396a8966b3e36b311d3042bd1362a3afd18b113d83d5662b501338f69305be0ac53da7e760f52b652a77f9114747e8fd888fd2ce3a6709d7e8fd539667b1fa88a3a18b299583f4c594d2cca43490bf494b344b9665ac75131b67856a74891131d20ac50cd3f4b544c041dd2a1ed8a254c5448669ec2ce4b1d568fd7aca4929ea314f594a0a8884a89d2259b3b8eb3d6e8b1fe48c3d52558bfcce4748684a99a9d2c64b235b87e95a932363d43f93a53c94f72315a1ed4b53860c9562ff29298848d9aa71234aa7493929eab794860c142967b92c8c296f58d9fa29305182b192bfc1fac17f94b828f50cd52d3a19d632591ade3e4ecb7053a4a7b608a724a8ead63613f53b349fa4ab55bc8e029b)
(br 89
(k 9 14 0x55c9d0f0f588bdc6710d414809ee87bd5822bc7abde2231d0f929ec87a02679ee2b5561fcb114e7b2acb6053c14f6c1105589eeada5d0c18266bd54eb715e2bd267b8f758822d6e222a760a5460ad45392616e934587ea4d5e13ecd2d5ee659e90d414b519a5a8b582b0466916b7117156b58fbf51222e5b1ec2bcb655d0f94a4c4bac48496af756c4c5a93b2de1a2d5ea13d5abf4f5335fe3fc5ba2203da1e1ef59184cbd5ff3d1fa6684f522992dca5bf41edfacd7aca54e24aad2228fc349290a8fb3414f230fb1110aff9e8cd94bd56245c4d92157a94fd13d7f835a163ab50857f86b29e7a2dd2345d3648c4296aff10b1744b345b8a59259fa9e468b84c92e5acf4539164bb35fef58091123a7a91d5aaac5696a16b0166829d563dc3deb237b88512b0d10afd222445fa23b213dc7f855d5cff8ecf50ab50919288b4a9fa4050948d17116ff42b359f1b)
(k 9 15 0x4b98e47e1e23a7ac3dee20a9712e4ec3cc7a18f547c8088796ab13151eaf0f653962c79285ac3c678cf1ee7e2c48e9eaa73161e9720a08f879f447ad56223c3d854ac51e7d0b147ad58aaf0ad2869553849686ad58b1c5698a10fa09f5ea282f507d4751f3d5abde222d49d16a4045aa253a2d42256a9d62abd6e0a73dd5ac71054e8896289d3164aaf15e29cf731c29d094b87d2255ec515e47447cf5eeb588844a745052e2bd1715eb544b15fa494f72d453b1c4b68244612975696c8885ba74a5126ad9493d049c3d12b7126ad1268b8a724c9fa4f5b7cbf42b68e215099fc458a15a5a92d62c45ee8b8982027ba163a4f4f788a5c4b8855887d7babc15e0215d8a8f9115387aa5d62222c523ab527afd2428b678ad3147e96a5689762c84629126787ac04a71fec533d2e9511d3d52e57ac4c7430b588a5229c1eaa79ebfd8a45cff8090f15a629eb117b8fd03dd35657fa3a8513d5ac459e730a523e58ad61a29dfa14a22d12af2129713d2b52e2c512b56285aac4a714a4ed6af78e85aa9d1f16a53b15ff1324a7a87d21a3e9ea8f5a88ead45abd54e07d2b562f5949251ea6b10f3ed6c578a7c44d618c2c61a8fadad44b8977aa9d8a47407d88cf56b0d67829cb69d10a972d4588c527a8ead4d6af0e61acb1578a74b91d0d653cf56af5808478c6b527a16b3d8e8a72d5eb0f7bc8e36ab)))))))
(br 103
(br 102
(k 9 16 0x22499062ca45b7fb0416e6a52c62962970896296e531f044cd51d5a9092470d14d9c91d4f6130120248c29e465b86a25628523a23291c9562292629368ccd61226a4cb048ead48e85b4666ab17fa8425a26c9296e0b4b518a3294b10fd9a9025896c2464a4a8406768b5290d424ff519a48ea127fa844e4b9225099a8ff1174488984cd5624353914eb906f4deaf098ea1636b30fd82827e3a4749f82bf57223a8f23b1b5a85b253330a553bf58207ecfc7ad0eee112a5266ca314f52551b294149dc756e3f4b9116b7499354f4588b7231091bcf691c7494a328487b2528ea471b53892ca5052771d45adc112a594a0a11ab916aa7a263afd59841b0484c143050593a2c263093d48982858c642c4b71f9489685899d822c47aca4b72591d2ca6884cf5192965b9a93d2263a2c48d24a52c644f4a5204b1a59945298a899484493216aa52c6029ed3e471b51c0c10b1d3f49911d7ea4d72264284a3c0e3a8b5a89712550a6d6229c4da94b123299be58211d99a2c24c1fb679d827cce8e8b8ec0d6efb049a661a849351466096e65255f2293353e50d11660bf4f58b844d248ecf450851a863b253d5fe24cb1126990c6424f999b06564943063286be49590916f2d99c745294249a5b177d88cb048cbf44c9192666a1193ecd563251ea465821ea994cdfa47d3b4ac58932f52be4adef1992ca4609fa50c7acfd2b92c144251a34962518954c858994712543ee629e8b53ee86895b88908b44a65fb1d818b12953b4b480a8424a529a4a1a68970df032866aff0b39287ea254a404fd4a9093f4ee1be062944adfe84cd437c95432925a1f6b73f4ee14f449be06264448f6a350c7636bb)
(br 90
(br 136
(k 9 14 0x456baf71123f4ca7ac9cb1a4e0bb58a0def3b1634fd7627e8b09fa3d56bb61cac868cb338cb60a7e30c928a39eaadef23097cf5062866927b2f458b1058a3d872b4bd762eca1a0c27e5ec31614f62a4f63b237bbec8a9377e89f4be1a2eccb2ae7a1217ea7a694744393d4a8b131b2c4a9ee58aec4a89758aae864742c51d9fcf49ea1a4353d8e962cb9191522a9523a2261b2111d9ba6af723a25455a14d24f84590eb9254438ce894ccf566137a6a931512f224a49a58a4be32fd26f1d0754d4ca4e4196b3375893958c528fb4f0cb599794f29e898ec3420454a7cb13e8c5254a49f47ea24ff10a58d3c8698a47c7eddcb13e92b593483e8b1224dac58487d254aba263b3d51c6c1972b82927465fa12745a7c51b0c5d982b1868265129528c86ac63a49450e4b4d2362e48993a32fd24b1db2935077314549969a53d193ec9493a7e20e770d047cee1a92a331d7b8fb29f1b48c31636919a42cc8b9d842d3d578da569f10a3e92a27d7214e519d51246d3f46491a7e9517659916b90a21471b4fe86894cc74958a332e46c32129f98650c44d3d460b68f14f8da8d9608f2de7e84a36895dac67b03)
(br 130
(k 7 11 0x30c25e9c8896088f2dbd696a30f53dd465baac5d8b1305872b1159784bae45da263e51d159386918233a24274975cc9e46187273dcbb95b2c2dca391844a8e3e23cb747527458b1204479062c4ee8eadc2256f1f5d909186c195844a12832128f25c2052e293352133d13a4bcc5131f09ed658223d3b2304ec7484ac51e2351d4bcad9703)
(br 142
(k 9 14 0x4a9ef031431fe73abaac5287f9a67a295eeb312a7b8bb40d522acc340c8492a54aed620de50aec3de76ab0b15dc0e368f1f65d88f819031eabb4a847906bb588fb11f03256bb7b845b0c20d42bb97853dee4a9ff03162918e6ab04b9ac37a2e06bb24240e7a7bace3699059c0676116b92368981881a65ea30cbb978fb1569dc6c22d33034abf47d850ccd7609fac49541aec54912264449592a67a694aa2e06b70f523f095da4605f419ee84aee0616e2d93d23d56a914a89272328bb23cb12667a4c5434f49ea865f44c0c3a854a1275264ca44a8636a324e1f628dfb330afcf6560a92e8a937e0e6703458ff1fb331fb270bb13d324a8892654658c0d3a1632b24e23e57030286b27526546152bb23d633384880a6484a032f09ea252e4f55213ba7a5f012ae448bb32cf5326b27a1ff3d5c93d448b312eab0a945adcd22ec89157819ff3d4ca548493d27a8d1d552195353fcbb4c90127aff44a8c558632af034794f4f4a12242a67a4f5128f51ac6364ad3b4cc4ad428c89dc05124ed33351f681903319035d933172548ea5885f12d330347d1c958a1318a7a7b1b4ad7628ca3c0c2a4973347d65eecb)
(k 9 13 0x1527ac0c658cb3593f279470d10d9d9eb170c390a7a45c98c6c1073181c65fa7abfc48d2f8a851c8c46d472f868773d5fa24b030b328cab7ac54819470d11b8691b4cc8ccedfa7a88abd5471711945925465460a992d94c390bfe9aa5028e370108f659470392865c0dea30cab10a46d427aa8c8d946cb8a8cb08f65c6c8198655881c6d4611e7f15920a32329eaa365d361a2370d3d47d8bb46c5dcee1a28cbb7ad362e232f514665a373d10365956206cb46d4626632e76832768f5dc95feb120640d3240d823dc99058c350aab8d8a5c050d40d4646d0112e51a4e4bcacac6370d18630d3213d35a5ca34683ea8d630365895b0c7eccc47d32186777eaec979631b0b14490950a3ea38b8b32ec44a3284b2c5d8bb65947531666591f11703272cb4a8bb46c84a33031128cb2d468d1962850308191b2d46c315620c1f6068f46d762ec44a3250c6d460fa46e12a3106bb65ac5ff35))))
(br 98
(k 9 16 0x16f294142a6124ad4f110a57e9825b8fd1fac12de0a16c8313e9788a2c2c4fd4b8f725ca76096e3f42965222b337cb043d87ecbc7b539438d9ee27c7b81c444cd4a40d3ab7458a90a988bf45bccc2552188c0d26fb1117b850e423dbecfd4b88b09f889cc918e69d16291a5227c3ee86b188a5e36ab09ec0c48d56f78893320b0308b9991181aa5fac3081a7e2222d0982886ccdf246c4a636fb1f3095589722c4ccfe3ed334b9169f2662126d2464250d999fd3eb160843ae48108b8da0655ca408b61ae64e7b88b246c30f645ade07054e830e073d0ab8dbf421b332128685b92c0d1eb12122c58625e58bed098d84253e61cf44951eb1818ab30def1104992f45c550d99915435eef954b2c112f54a4f94592d222f752c0fa61bd6967baae46252588657cc54449eb050b130e4f1111527b097cccc3056282a22929050fe47c9d8699c8d961127aca492a13052124950982865226232725288a2c0f72924a84909494b7058f8831826b91d2c34a22225114f98648d1a0f2c3222929f492a6a869ea4a5119ec2562cb81909212891238184362f5934a945262a9295986886d362e7f8891129ec266ab12024269e4251229c53bfc1646b81c267a089a59a5035293553492d3c892121f6073d58ca42a4690754bac67a1599ba8665292a1a262e1424495255a2c27d527d27a75294969fa4be1a29c8b9e9a49e84392ea786ac69e0a94482dd6c979d48b3e875089b18eb5b22cdb3d84c4636a3)
(br 96
(k 9 13 0x7ba0c4a963331433f8ff99aec998b92c4fe1fdeec32028fa22a312332c5cb0cfe2c44a962bb10e58b0c58b2e662847f8697caed231431b11b7fa46cb51a742ec348a33ec8d6228c2c59651c8e6a424b930c99bedf2197350837da4681947110ee4cd962ed337dbe52a30c2c666bb28c3f9864d91b51c8c8d9ee5d8f7618b18180cb4f97c6d0351c454b0d0aba84c63dc50a8c172a5458aba85772b619093dc24e91b0d3ab912a4eaec4482253ac391a8d9630c4f94247d3a5b252274959e9291430992939869b49489d84861cc50944a8e070506d8282c4d723084c7e9645c15460f70554c31ac44960b03163335d89a9238292388a8c40cb649d233fa6648c88a467d51ac5960d7350db0513abb2462666a8892320432e47054ea8c1334d96c48c8aa1b334d9fc99a46a33e84196c4391ea327e7f13641a053ab1088a2a7f5d8a5a8e46147238191525f0d99a9586f525226cac9f54a2d892ca63e4649ea562212f2f2543492ea3172528ff1f31f14af55191f3d52b335d8a54b42b29907941a962ef5619051054eae4888f94aaa48f91193892ca5118d915254acbe666a36592d101296775292b29445f6465350a392821d5251c951a1dc28cbb1952880a4b4b4f4a597665c7d2b2912b1123e92c1606fd)
(k 9 14 0x1f6bb40c81adc459863ddf6117034b881d5c7dc857711286486063dd562427ba2d661fc6f5dc6c4b9762acc325d0a22d6e116fb30c22c937da5cbb888bb2cc24df6b703fc8d622543f91e5dac449bde3acb4ec545b9967ca2232d2e264cb2067dc457608545c6d111032ae3640e229711d8da5ebb528bb26681adc8183da153b45d2359881a65771b1352c4fe4b9214e51b55d094cc4cceb1909724e66778eb2d3b0d2065d9035b88b234bb08ea6b0930e06918849872b1864d6132748cfe28681d3ca791295b0e429d65c142ca8aa7a69428fb09ea3516cb40d2a30cfb2067da562232df222e45acc4cd26fb116c3186459f7035285b45d1d08745b0c82b2c24d1b8ebec3d9162d85b29e4abee3a186cb22c8f96e0b034e91d44424e664551b88bec255118d8f999b2c214a7a9429516958ea2222e0b034b92f45505024e2e5d9a832c863a7ca0a9d0973f869195160df1d4483ba5e5e82a94818cb99859a648da5852c0d334b956475117da5576fd)))))
(br 97
(br 98
(br 124
(k 8 14 0x50b4c4ad42bb12321436a4d121f43ea4c84a15625b509415420da869dc4989354893215633d92a8c91899c5d761f449546abc250a2aea905b899f6a31092ae6f89a0abb4988745c4e9165d9474d2945192b5dc1424f134cd167b899a2c9323d7622699c25472550ab4126fb093a6a2e1e4cc3ed12266654ea4c868b94c5099ea141f6999769a4ea854613a56a4c53666127139289f9b60aa15dadc34e2e14d45c9ec3e561ec5696cab22e269d28c28e2e204b989b4d0a3fd0d45d0f0652b5162b482a2e9d5dc4c8295241576274a987cacd349845e9690ccc4790e9089311ebb82cac1335dc95214e55a2726795c4d42fd1561573d87913458ab7b85b1eeab48c9ebed4627f2124b1308f55cad76147170859ec4c9ec8ca688f9e8a57ecada71121222ca6a4e1e7b884bed0f4cc87c8d46cb)
(br 136
(k 9 13 0x27cab10e398863fc3c4793f031420b9878a19fcae2a2b4ab44a2c5093e48d56f712b32cab11252a2e4e19c8b2c495a473d87858ca6061f68724665aadeea91ee19c7f43c3f90ef78a88924e7b24e5b096a264e7baae2605b4dcf62528b4b489bdd134d8196328f2d424a38875366e97bddf6129a3c0c3da0a17244d35f621c7755bde46a3053e5aa38ba5e05095a4496e0b3f818549573f0ab3d94aad21a0f7adaae9fc867a55d4d1575b96a262655c50bec8291f0f0f61b51eab95aeca6a6e1ec9eaee7e15b470a99e88b2a55b3f29a56a94a3aae4fc85a6897c349fa4f0510597cb6b6898981128ac5d463dd1c338ad294a13d93d2b496a7aa6a2547374bc1ec85a68b194842a84a943cfdf611e4165e73172549749e845cf445c155a47a2444d1e3f6b694a94429fa08b36ab4fd978829b497bf51f1595894a0aa305f519427b4ac11e6d42893d6d4751aae46d3)
(k 9 15 0x246a314d56c5494bf487915246529dc84a2a86a254610d45696a343c4494abb5b852c344694a58c555a1063c9423ba95fb4916e569fa0fe5dab4b71f6848fb44a8d1a2672f16e56c44d352551bec4ad4fa6a52fd52cb4879765b8296972f267435182eca32528ba5a95faf51255d9a613352e2e1e4898ad2424b498a96509518cb212a39a890c0c3c844d356e173211525cc4dfabb15a1e4b97eb4c92913968a98a925908448f3210fb499eb151157a8770eeb92a65b4ba6a6aa352892c0c92a121e5098aa8c246a32ae4ad35885b9fa65c0c4cc44c4d6e1ea819e45351313569037eaec2c52f568ad2aca57eb4c7e8a92269a52e464d5092ae9aa12a59b4296cb8a9651a49456c55621f6d34cd031ea3f4ef4b52a8e52ff24681849c4c3c96303207239e84e9e4b124652ca6562252734c539ee1732d3d4d723246529261ef233bc944e91a36849c4cf64d444eb693448f71ea3f9033d54f4b1273dd435b91ce54621e9329b031123f87f3c8ab7bc8c40e127a84393e5b1eca29d1593dd423dd12b512b1ee3f923233b88b1ec3dce6064ac1e673237a858897a2d132b49b4c52836cfd15295421ff3f45490a94f20bb2b0932865689cbc8a837a4e274344aed5a07aa9c6ba5a8c8b0a7a5917030f2448892b54281aed6e5052d4e4ad0d21647907b45ae5273d10f4987b175425a8a513a52ae49ca428aa52a15dcac24c2e526a595a26d32622b4958f69d3c9724c4a594c0dfa0f7425622c5594255b1524e87a25031721ac8a9fe7f3cc8c1e4b998894c850f4492743cf721f2b8a835a8c165727f91a744ad424ae2a2764648d5b15b152d6f744ad59705)))
(br 90
(k 9 14 0x89c0cf51eb170569134d06f89cac9b818958a34bd16997a8992244cc8d971d0f55183d666a37f845adccb212a38e8a10d6cb8289f917211f6a341487cf622474519170523af50b98e86b82b2d3a41492c2482b04529fe256fd8ebd44848709f5cc165643ca37dc441095c9d63a43e2224e87a242c259c8d3ab982b2cff1516e40c7ad6c52c4ccfdea7f9186599c659fc65a222dc7f24f5b84a8d1226416d0f0321ea30857a87f24e91a8d130560832d0d6088984a8c4c91e60b1c888b732e3b03a3823d964d911136c113acb3fc3c4451e60b1c4653a112cb3d5823d497aae4464e8928612a38a8ff0b73049b86d24849fe1469b8ea8416e9b8ec0c1fd3227509518a6c5d82f5212cb99ac47e8fd5090f1fb337a891b2c4cd4658bd5fe4bcb1266a30a31169999bd42cd1509d51c8e4e26666cb08b9892591c0e3a18ea10d63fa1ef5049cd6a321e939fe46cb82c043f66a44c99a2715a692144d25819334adea2241ddfaa512558c5452962f58b8fb12b4fd332109fa3cea4cc4c27e835b91eb113a84a8c588b14ca56f5262266b7275092269a23c1dd62b79fc0e3a25ea11427acac2b4b79fc0e0a22c45a12892260ab2661b134489958cfc4c9721219fc4c50c5f4c91e33cad133d27e0ba82ab458846ae4892860a8f95c5622bb246152a528e54c8d460a54dccd1340c51c8d3222c4494a9b137233ee5e14d44a2aa329b034cd960a12b4898adac28e4a49d97031eaa186b1eaa4a6e5e14b4d9569992c8e0a49c0c689518894590f1526f0323a92c4c978a55363a51d4329ac10ca48cfe4a29a43cde2afb0f55194d2651d0b9225462b4a343c55f64dd2f0ce2665f3f4d941282a355c8e22f7)
(br 96
(br 130
(k 8 14 0x6b16c4db4d0f28c8981b612ad3d656938f5919fc81a1e43cf5173034e895a470356a9c1fe7a2854a19698a2416d2b53a853a27489222659fc2966d81a9d5b290cb9882571109b2d3fa940d6a3143459fe5a21f3521f2365a757221e51a744ad3aa75090914e21491b2cfef956c54698c71464e94a7f14ea10da28da61fe1ef512713b0f3fb2e470109d294ad14a11a5b56c4494a862613ab92b41b55b1111a94a84f59590f15a44ca406d4ed7e7b2b81aec0875691aa3a1813656a36d29bc9465c9e06284f5206294ad05b2ca744e95a4bd4a6d7ad2c19e4a98ab2808569649f93f5354a6d7aa6e46f7)
(k 9 16 0x1968126651be44f5f28193d88a9c8b83a94aa1147039491744df24f51388aec7fa1218ef94284d8f729818a33fd9611e469548521e8724e84a2e43d1c3cca622b109b32e660f685286260fe8d4a44d9968788bdc808f91f297cdd723e5191eeb94282a4feb128c4dbdcb9888a72ec4dbdd421fc94a2658ccc2843ab2e6a1974b20652a30a39692f43ca350c5c1472d55cfa28c7b90e855c83d9d4f721e8708b22687b08a5a1e324da8d42f94e8a121252cb48996222651ca542234b165bfc1fe4625691a1d1329a91ac491bdd0a1134790e23d46755088726687a46a3146b13dd96f912751a1e13f7b93f3fa6ccb9184a4feb11294962e91a6ea324a94bddf631c5890e7f95c455b1511a215622c47752852c5452aee5a14e24689a66874e8a55889b1edee851334e9772d0a3589eecb7c85190352ac452aec929374bd2752bde230d0a55d852ca45265e2934b2ed47355089a94b3326a28d4abb9691314189ccc14b4b8cca49aa5265c55fe29c8994abb10f28d1350a75f249d2b2b44a54aa70ad8a8b1cbd4abb88bf480899a46a324652666b18a8519622974d80c3c43d62bb07f22c4ea8cbb4c87901f9949d4d976a3529414d44d8b6174a55dd3563338b887cac48c42cae1eb103fc3e4631c3fc3c3fb4e571504ccf656bb09927e4f5324fe9a9b91bde22f5))
(br 130
(k 8 14 0x7f2b43f926851f291a8c88a069fa12224f969a9caba5a4ad2648cfd819272470f65a747ea220f989bf53a25a978879165689256f956aec4993a428a35b92308b6998f2b0294a73db1e568d888328859ec4c1fcbb8889f498699fcbb24d4a29c9334d0a06f1ed76a1047833339ccb24fa4d3b2b7e9233e47c92b48e928524605987aee57110bb22e2610f1bcb2bb0b2d395a4d5a246ad03fc8e4e24d2387a75971502954663cb6460651664609f3fc8e4e87a7597011235190348ca1a1aa58889fc0ca1957235688ad0c49a7596f7)
(k 9 16 0x2ec4eac4f7099c4eca25e7caecf796a063dd96750ea55a660f9659d4ab7b8630f6c71b42d956f958a145d903266a322d6e2ecd33ed333dc99aae2665b01978ab4fcd322c55a24b1113a0a7e146fb9ba5ef788a948e9f2476724d43ac765e1d499c659632c8ecbc23465ac63a1a6b188933445f28556824cf769cbc28d2f7bc454b0d0a18e9f228493a690a22f1d3e41d4b18e9f34d5b81ee7516eb1a6c759607934e9a932142151621546b70ab9185d9a7213dc91a6ea37d863a4c8b2ac8f1767b95c454a2dcaca465b9d491be454aae3dd414694d24286d054a0ab8bd25620f75348737828cf7a3a46752d957437ca14a0a9a8b8592a43ac863a1d51707d28823a2ca93ad35f2930b0a12a33dc18d46b18e89ba6691a8df2cb1ee2ae1e0f751aae464dc9f87952c85f61572121c5d9a6b195c455b150d37c94a1a7110d342be67a1fe9a8998e824e5645c7517528a54d5f3334e91d11d45d3b3513af91260f72145833a2d359981be3b33b290324d3aa55d8234ca4cd0352c760245c24e5e99a6a5262ea5095d352653d0a133b0c4d1b1d12b45c8749852d0f330d33586f43cac2cb47439571342996f91f64bd211a68795c462afd)))))
(br 124
(br 98
(br 85
(k 9 16 0xb62067a91abc49840cf626bb0a99e95f2135795b4c9e9133dc7bd350d22669cf4a644c869139ecfcf710d4f62691abc9e93d27b2542626bb246c727a4f62691b4cf605b9ec4c5793d7bc8c48dee06b95d5e7ad347c448b88bce424e4a88cf62643d277d8fb45c86a7b1149646a324287849aec458f2a311a4eabc29b0f485762728fd2d5751a262613aa313d9ca4aaf91adc44d16204932dc3ea13438792548dee084c44b713222a1c8d2e4843990514a79a191749cac4b86d8888b5089d22d0949c4d7644c7bc8c8ad0d8e45c7bc945092688c24fb07d8f9ef2351ab452d2a9089311f17828a32768b2bc5388b1f55221572532b64fcac2ed3a24d16508f2ad1269f95e2ec934584e63f4b49e2e898985790a48513132531711147cada6fd03f6228aa12af10949b4cf79589094f8aa96af31c454fad391888abcf70af28e7a28d5b2512e63843cf4ad51c263e27b2b09ed7cf284d0c24cf24b9ee57cec2bc793ec8e1ecb)
(k 9 16 0x2bc45a4c28443a271124d5a608932bc8ac4546fb0a392892a2aa160822ca789a2ea12bc8b91545e56937e895c547bc3495bf622d322a889a64fe261f6a311392a0a1bd12ad10f4590522687cecdefd498ad0933abf44a5271515a7ec45fe24a7f4550f4cc29886cccc643c90a2526ad07f6989998d06053999dc90a84de0a68334c298ce6f49bf42667731926a38baec0b2ad12357cf456c95093d8af15ec112e57a4c25f092bcf625e88c250e25243c24af49a8df622e931f68709724df67b13b999f653b043d8849ee964e4979ec51e2287111a39398b92797a4df6a369843cccaf109296a3bec84ccd0ea321e4ccfb51886ccd096384cd2f5193b3fbec1f62a84cada69365ac49187b9f497c24f616c45e12852722b64aafa588bc9c8357c57d2d1607b2672f4583dc4d5ead1139384250d45cbe66c124e12797c2452b069257a22a37d89daa48987d589ee1b65e14e5b22d1e27b131f6b13dc441432b53bf48b9524350945cee07b4be12b122ecd22e2d73386cec8493d89d5d0a22f25454fd508fb2767d9dd2b12b84cf4fd88b049e912918afa591622e7724caf28e97c45f6a369891a8c91abc45854ced821230fd30d650ec18a87521e13332761099ea6725485157d8b142484c444941fd62549f68f159587d4ce46d365a7c9189ea9d093d86ba590f52d163349312699a2c1268921e77a494288a8c9ba46127158b8a343e52af7d891abd960cd9ea52147254862e97bec508930f2af9e8af1f69308b579e447926a15688ba848babc7da129344c4c8f9fa8a893a6856a129322aa1112afc7cc629f1544d099487e9dc5694152512204897ea1b1f8bccd76b7))
(br 102
(k 9 14 0x7babc20b1f4eb0428e26b30a73dd82d3133305095190957b2c7d91f12a18e6f44a4d320de3b8971127b9bd26bb1f624cf75988fc5c25a7ba448937a4d77435682ee5b191a634d3a7b9770d608b334c116898c9173b95e21a5692a991a634cde8949aedfaa50935d88910544a4da648cff28e3ed332271f24e2f0d1f634cfb42884c4cd33ed26126bb8fcbd461f6854d44e60a4f53932869cd4fa5248fce62f0d6081ecb67da8c2d92322f3b42acc5262e0df178faec898a52128bc15762428ed95f693568aaa7a91c3c27b1f7f84d5473d97c24aa90f9aa66127337dc649990f3ec43cce763ec4d50e49cce5e2c33391c34242b94353284c1596b111f878918a73d8328f69d10ab1a5a8c49a2e2620a8499caf24c57ac59621f3d093459494b547337d8b111e47d2d48896bed26ad1174a6261328bc7c2651256cb666a521e32d2d10931a2e20d331f99899c748ec3d177d8831dc90a528babc4ca4e269515a2742bd3a89252ad89c1576b7)
(br 96
(k 8 13 0x1f459a14197099ec141969545e1210ea313d65891a66cb4da54fb0d26647c8485b929ec92a2afb519170c728e4b235988fa23175d821e669b084a2b3343a8d96ad1f691a2e28c9db4dee34cfb53897c2517588f71462aeb129da648c69ac59695828b9254a77e851bec99a46cb166f729c3ed464547da66a365ac55a109264f691c7c1ed3b89acc22b2d51bec1dcaa1ef0d34b4d3a9f21e08aa4aa14ea8e2621e1431551a75f64142862a82a744be1a3f43bc36261172d8ef0d99a5576b721a2764a2be2a0b728c4ecbe670d117879233fd173f98e26caf51c55f608786ccc869faa72c41373b86bdc97896b1d0a256b9888a7a564d9fc43b1c7fa2e53bf543156991310d999a62c7151472d22a96a1b3331c5c9991323e18d43338a889ae489a85faff25a1fa8fa2b254a6262332d434a199add76a5)
(k 9 14 0x13a9399bec8f9ee4f546ab09d4a84ea55261b49555aec31d625d909998ab7bb2c47d4645d761f6a322e45d2645d4622c7b1124e9ee934caec13b333dd32d39787d9a6bb47c9d956f788a9404ba4ca399bec49849ab449a654abb0f752b4e5e4b4ab14a55a4f1334c2ee7efb888999dc5d9ee25f0958ab5970d16e658931269f22622ca314699d35f6b74e8899a69321445946b70d31a64b946ab9190f31cbb34c459a696a8df62acbb34e57115285b2bc9314657891a8e22444589474d49bec45d4a25f4d06f58c5d26bb24629c93a19435d849d0d2351aac246a34f842562a331cf743899a8cb12de9a55b2d5b15093588a355896aaca0a128ba4d762135713d49c9c3d8de132971bd26242ad28d4abb1ee5892621495a4d32d39782971f4553d07bab931a5a7547135b89ec8d2115f0f42495aec95a471525a5792d2bd322dc5b8bb49ab6131f2424992b1a73b55bdd97050a4a251516f3d11643c5b4ea8c8fa2aab8985bccd961175392b49ccc21dfe4992b8b92b55c55a634c286664ce7627437a2532ff2664cd4727437a25329321e4ec99d252d3788b1fc33a4da71712a89a5611a5292a998f8a4a97158baad76fd))))
(br 127
(br 88
(br 102
(k 8 12 0x31c14b2581a4c226c120a7ac8e96424c17d87b0f58088bd24f59981adeb4f94c8e36a31461822b456cf64b3b8185b246a325243a5e36b30909ed5a1ed821ee361831b0fa46e124c8c1929ed3e0ff250b692aae494f6c115a21d0b1b5984bcf74b14a60bec91c6d46d316a9a92b8291f1093da849a94a2650982a4e5e25c266427b2cc59bd63624c89906699ec24d5aa50f649946b3929350993e90347c9423c9992bd582bb08dcd50569863cecd324b0326ea1c251b59894c0c4c8428f23fc953ed31358fa522368792a8d8247cc72429c8a392b4c9e92992c0c4794635c6e46cb)
(k 9 14 0x851a65da545197665a74519766593f498d355c842ecd33aa2ea509351859c6d0a14669bee2228cb332d3a1ecab11b519a7111a67d9769313e5190e55b2d5b1518e4acb38184ec4c4e53da5c8d4628c4c95a9315b3907b19d1a19d5a4acfb115d826646a313b59aec91b1d962b44b946485272f11f4692156c442ce3e27a9991b2da70509d9eda65d9964e5098fa6644444cf703146771664d946cb948519114d9f494a021367da48a38ca74888639468712b2965ab62a4e447e0669c2424b3b6989d65c041a65dca54a23ecb34c65a0669c9612ad82847e068dacc63b2c4960699aec8d94152d1b8f9238a9414d666a37ab044d84dc94f55195640cf522b110892990699236a31124d91e4548aa4a8ea7a7acfd06b75d87a98e47e061fe372311f51b046397642447aad471565ad45b892c0d2644416af5478426873d428f556c6c22a84d0d5ac75585a89f60c0c91926c7658cb10520b3d496463eca59f6cb8a9e40ce933ee2b09129a59f62968765b041564695b418a85255b419285062a91a1c4568291aae7a45c7aa7a8aa468723eab9a8f54d53d296a7a7b5d2429aaba4f4db6929f23112a78a1569eb1594c6d4623e42c6ccb212c11568ba127dc446592923583050858d9823ee22112a79f5971520a468ab22acba7c944b84f9571142888c55235191b48c28c794391b48d571565cf43f8973d8fb32c1f6427b51888a2a92beccb499251261e4fb2155ab5a6c5))
(br 82
(br 98
(k 8 13 0x12b1ecfb2228d83cab58eab14b40cf62971f2aea5c4d5614353cfe525253d494d3cd72314d4a4fa971ea52d4f358a1a97418faae3624c20ca64a4a932961448a7a972945cee49cb5117da8c2b4f5518a324c88a36f5358c13f45c9f456c94f624c928584fea396b0494ab42b52e63896d1d47117d8f522f1108912679a0bf456c9556d3111a7855bf4c195933415ea24d2b2b4f53c8ad13395893569ea5d1f624d5a7ad94999a646d461f6d320d42484a37aa234f94849cbc51c44468da4ab043285d95a9efd5c8ab20c37a4cc1126a3548fb0d27ac6c3f8f697ab420e2e7dadc0df3345e9a4cd1794837d2433a4cf5a0bf43f94646d2d8b9350c7a7ac32d7dc4512bb)
(k 9 15 0x202ab1328b0ce7a86754833c4e3211144a2c82a3253552835b8fd474449eb051197e88392c4c509072f106508a18083f907217a9753246492c450326299bd546bb069a663a44e0a48490c7495cb62244d03113484fed37e85192609949cbd771d11d4591346d4622da625a49c4d21475355dbf66613389a5f1d29228c51d266a47662fd2062474b246ab519111614c54944bf490ab57645c48682ad156519668969c163e1765b87dccd471d414167210ab42a8e3b1b8088f926d32ec4cd1f21546b703e916a3a685acd63e508d32ccab16a5269e1ecab44a8d0b1b1264bd3f4ce2625f4d293358d96510a49a254f69bf45d83da8cd3428fb2ecd349ab44be3626ea3485f7118aae425b138a933296a781899c54949054ec0d362971b2964da22fb3d42529b9291f8c93547d155c9ea9d14b25dea7dc0546136a12262b4a5bd5474918e4d5164aae4153254da325c9ea9d69879143290a6a527f8991325231cbe664ccfb51c5428d138187d226b93491325542fd15a5091545c89a068b255730512a1a4889ee0a4cd46f55db0456a4a224ada488c9ae3e112b715a8da8cd31035b946568ad28e36b3948224c1a48c194a844b48fc75324852d09399c751225e4be3f050c744cb69224c90a844487b5088949d2652ad256b29423c92b0f649a668fab5324ac19c8b1ed4234c6f49ab653251124b493979034b63a1132f28cc19a9358f8ad166a126a8994c6576304b52cc2668b266a35b982fb06922636999335b93360aee02cd))
(br 91
(k 9 14 0x5c96b150cd305f73313a3f4f56088fb2d6a246cb095809294e94eb3668ab62c6c534d222b1b0998eccdfa52d23828999118aad447ca5ca63699bf505236f560847e97130a714eb3304b64cd011eb2991c6c99899c7602fb66810a6ba59571314b94a22fb112244952248d948fd4b53d035a267a94a36231b62a8c6099a5a9262124c96b054cc4aa0a1665b32c9908da4b3f488c12da2d9b294e89ec1452dfa4a60ac111d9e88b999334fd1b1125692a7ad2e52cd5388d2524996c4a54e7b2125ab2d8b0329a23281106998e899828f54445491f4c93d9fc750536899c2444e3a88aa62a1317e91f485eb410693d48dc267b1110646d335191b40c81cce422846989c7447e0619e27054483d8a1234918889182d2488a0b0915a0d26d2969fa127b508690da754893d0a79ea74ad40853a127b14e1c4a67a9b51b2922a8490929afb94913828b53ed0988a258a475292644e9221029d0f2ada69ec94a3a829ea1eb2941449c76b60cb9ead47db1426636f5a6a259a28c9491514325469294abf42849528d1a222a344b1450a07051322244eb149516e5282b3482bd582bb)
(k 9 13 0x11d21a250109d5188944444d06371f29c8f884c7d11538cb80b1c4191e222958d91b2371f08e97e3711898889ea4794152cbf1b51aec8f8955d8912431d27a90c462a32c8dc44227119f8a78d9135dc756a28cd31134b888cf636a708da263a14f1b34d1b1513d9aa2212b138e85aa2b1346aedfa44c22e2691a2a80a5c91a8c8892622245dfa898f8cb80b4c23ead6996f4fd57224889fa7b89aee0ab919627b498d863b2cad236fd26291a8c3d55a0eea3448a3509ec31d965691b34dfa31c4b9771b34cf6812366999634dfa2374d3f54669949154a50911369889a467942547250d38ab2c2155744d2e10a369ada61b57644d6a224bb0be44c7c44cd4aba9e7a9768fca5471b468d3246a30a3a19a684ab42ecc712da5a8e2644c8bceda6fd2464ed236384e9413ca3f3b48da6cb82889aec96a12c71f631e273f14e298b52a44fc84e610a8fa5e26141aba9f1513da7d35471b2ae9f9099e91f495179d8ad10a8fa2e8989b4e22c5))))
(br 130
(br 91
(k 9 13 0x22b430b5a1abc49562424cd22d2647462cc5768f93147d15b585da3e49a24668895acc4b39dc3c928cd304668b16096d4e5584ca7458912b56589516ac5132264895ab2d5e14353539adc3c3d4cd2e4b54e8449ea8d628f547d623347ab054f4b51c8c3d81ad12c55788a98b3f1270f45817266a254e849ec4488962aac224ab8f88badc3c5094e448a72259a25b150a73dc7d7227a47d12af2858a424a70b93b90a2e489579ad634b5193f08962c54628774a9424b512c104c4eeb5335120eeb550845ad55a16456a7a7916a8ba258b4d11a1e5093d912212ad11a3da259a1dc424f6a160844a84449dd6a254a12b5629d5dc4c2964248c895a92353a1227665c7465c85621632110956931448ad3d531286895ac757651c931964951622d26c51169296b8e94b91a9c8e84c9131d98844c249690992a358a4b4426869dc9582bb9e88b27f0913aa71162ee122ed4e8d2c42d29fab68615a44d25317e859a7e91ab4f592b34629621129ed2ca5a6d4e2129527576c19485386f58acc8489d42572146a7113091729489d2567a7a9136b609ec52646224b160a6ca3a86a093d51e620a72661f6b0eeb59f8418de994249ea52b114e849ec4488496d2b4160aec0339ed3ac5112cd2d66291b2e3f03)
(br 85
(k 9 15 0x58c4d2307a8e62233d3d4a689a195323e8aa8f435691e212a32647ea22891098f90988ab626bb24643d151498a83eabe8f235881134757c8e0215a7e9329d2c44b93a57a12898f844cedeecb2262d4b13de4624c95a2ed30891ed7625cd358c4c7bc8c2c54614e9728e4621ea3a2b2b22a9fa431f5dd0d5a2c48d05b46962ad22a49a3c7b22e4f51f15ab145656d30abb4ca35892d5d81ed225acfe3f1322e2663e7b8d328c699467d147175894e47ca707d9ebdd6b23888d30a3899a68909369895b4e2f150a3a2e2645da6a715308969d1e5622e2623a8fa2423e57158baedfa15a43cfd44c7d01276f728e878898fa46a312e3dd1f44a2a91abca39151214492ef7959534ee3e26646d30af8fa027bad596b92a6888b92d488a24934783c8c6498e68d0f221f4344d041dd121e52e52d4d5a15f3d0894fd161ed7663c444e916578f25c84ba3c579767b958af2823daec478f68b44bf45c96251c932964c63efd25a55e131144a8c22ca11e6b20f225a45d05125b11258a4cfa4b47914244a2d4a4b42c692a112e36a4c2c4db1184ab6264ad1345c8ba8c2b67e988ad529632511e224449b626a992122d259d86d28e2f111119f925ab8505124fd1d1e2e44b6828989a3e295158bbf5a62bcb51624b87aac56a29caf31cf71113e24af73d8a74b917495a66387ba256aad222444a3ce62e1ef115a87992a8e463dd4747ca382d50944a8caf25e3e87d0c225a63dcaf23e49b1c3f512d305aa127334e3e97a9cac1b479638895792e53c92c9c98c7da73b086358a331d0f9289d23eaf5ac8d96c5)
(k 9 14 0x1eca31398b91f3de4a4949d51b349d94bb68d26687f0993dc3c9ea8deac107b668ad6387b1333b18f116089324618262c94a3a47394fd2c4255a4e8af25e92c2456ca59a246af4258a31466a24ad609ed47130c15982964aa313651b053e0ad264c14d99c4e58288826ccec12922929b94b34c7929ec6093923f25a5a8e4619a95d1c3dc56b164b3b49c0ca18c10b73f898ad264476724fe4b131254fcf74255b2b121445324fc6d2cca52b49992cec479254255a25d3211e569333f89cbd26132569826f1112b512908b39ca1e8aa4e2ebb09f24e561f492a12c53d92312648cf610e971767b08995a4e5eb94c92f0c54bcf7130f624a7ba593723518a32ec539664d897c7e2e6f1462d92328e91ce52f66a7c24acda39259d91f4465e496467b08fd0452c95179d86d12552d5c92a2e67081489152d866d052590890b350936cbe56935683dd3725153939098fa562649cc96769f2768f853b14ad88816e3e42cf44ac96132f1299284ac94ce1661bd364ccee03230bb9c8334ff39808ad436224263f1760b4c63884a0d762549b6980b5a196cc734c8aa8def2f4395318295abca328e56d151153ed1e56494994263ed323e0a299079599f68f034f887aeca321290b4c23a6f87851d0cd3938f731c90a1ebb34e574d17649c334df0f9dacc84c55261469aa7ab91a749179a69799e92121f154bd11a49e529242809699ea522067f1214fabc21ccaa3202c727a80b4eba991498f9495a4639a61fcc73d8c737ca6961fc5198f479ca1f25206638c737ad646cb)))
(k 9 13 0x42bf4a52c414f1b8691729dfb1f097a2ca78d8af08952a8df7150a720651ac440cb652aee1a23e9513d4aa9c4f62a5292abb7e89e9624f5471b2edeac11963ec8db2e2a13d51c6c08b449a4759ebed4e2bc9b1ea46e1aa304f4872387833c8d158da06cb588b14948f8959e9631d3d4869427aa944fe423ee5e46c9fc74f54363e43d1b24243ca755e374d22681cfe7a891f68dc5576b501833d45bec91b2e1e1cc234e6ab095a1a268b8d8952424ac8c8d88b44c4c8d8b591b2c89889c34fd35926fb57851d171325a9492d449233067a95060becb59e891b2c9392ac60644d0324648c91894ab2652265b4781a1efb14d429234892a12ac127a94c8cea0ca5acf4429230d588fb0d68b5290d21a651231ed4e4a4d73d252f54683f50d8b87ebd56b5b2131f22e56df65585052dada5317919ad131b518318f6912067da245291a25efb449ac3b8c19e92d23efd1f70d4f5129511a44a8e8ba5e818772447aa3497897d6e2e898da8ca69226084896509568fd1f68bc353d1477da2f4d44c4d76c5)))))))
(br 102
(br 124
(br 105
(br 121
(k 8 12 0x25686a2e9521286a2e890a34aaaa4862e82ae45ca2e262bd09f29666c186a742061a4354a434a56087aa744ccfd4492f4cce22467f60c357a23c9313349d05731507d91a2e45d8222e90abd9217599c8c1530d1f69d2e667150de3e8af7dc9c27c9b8ac5d7b01024e67498eeb95183ed02af5288121232d418aaa49b92386b053ec524e1f721829218ba1a31462ca427aaf4992912642cf5464cd3d4bae43165e554aac752999c36124cd2b1734912313733868931ed72af0499373386899a4c975caf41554dcce1a5cb2e2ab1)
(k 9 15 0x9d2bcc51fe48cff45d0a45c9f5787fbed26b112153972275293fd763fc8c9199a9216284888990ae60a935889d1194dbdc82ac4415124aaed7a3144f612998fb49ac5472f099a75014f899a74b913348d3f0113329c4fbde1a27e0221a4364e9f62cecd21feb12323de1a8092b1471762a7cee0a722ebb3de1aa514e8089d3fe3255c7b8a725e672f86ac43de3214e58ccc9dbde1a2768bc358a49d2345e029f428a9095a3d2f43a9c8c899c354e257096292748e02137334ae2a9f7a9232667dbfc879339196b8b89d22a86ac65e9b0849ed2a48d2f4d89b4eacc435621364a91f338a826e5f0d7b88f45e029f21a4362e2548f7faed7ac10f72e4465febb3150a172a70c162a7c5d92921a8bd058a21abb42a967621aa527d5e2568babc45e1a465febb2e526244b90892565245e1a7faec4cc998c92f86972f710da097225583155ebf42468ba5566404f73fc87a6611780c3eaa7a84bcce2a935490f0c33304ce47613fd1260c548c8611173b4ce1af70465fb179492f0fd37c5e1a22efd13b8cc85febb071266c18aa1e3fc60c5dfa22e651028bca449bfe42c5528a91fec113b7fc041fa32c5e6e22ec12a61a4552113d50642a97fb153e2468bc5445d26425174fb148ac64315538ba0421c80a329399a12194a545449b162f2913222e8aa1245d2999a1d4627697a2f214549dc3c8b9155e8ef3349ae41368727c97a4e66232aaccc4089dc3d27398bc349aa7a2532f8492f45c8bc8cfb8abfd62cb))
(br 125
(k 9 15 0x90cfd270b92c449b152f33091498938484ac257a4865abb08718c772bd622122be2e45dfe97ac526a30c94585db3e5a1ed5e242bb0fe4b97651ac48791757b240aac852f2d9996193cbc16315b2890b3e5b4349ab442cbb9690d4845dcb65e28c850f6af58843516a70f6af6490f2bc87a6c859154b5febb5e92124297119435154d91545ccc21b335e82e4de7fa743fe66ad96aed9ec11fe8aa12a48ff4bc809013062b4d0c1a6b3e5a2933308ad36672d5182f63b3303c92244ccd7b154844cd534e92f15a97ccdfe86cb576257154b52124214f49a74b957e2b3312b9989d909333044ea668d8ace55e2129311d425265daf410a9320e172d12625b0b45e6e4752da985dd4d5f05dd4d271786ce44cd2626662abc8ea5abba993319c5b28d7220c1e4b69328e6f4d87adc90a2a4548aab4324992958224d629b15a3150d2128aae59e4b449c556e8b99a4e266bd17a4148ac050d588935693348424e67155cb3d2e2e5094545296f2d2428a89d314b993832c245b95a15b55525731599a4d460b656c544ce2b01064c867a22a9b1ee02105909338ac048aab4c5b0a74998aaa4c49b2642266931491c5268d8aae448c1e56f338ac355e43443666b142c93b1490859512a596c042955e20c41a257b1563bcc62857adcb15c8bb7f899a86405e6a56392f049ac5e62ecc55bccc5d98f0b848b72ec28e2f4b246c70bb22c7f4982252ebd0aa3ca1e461d458a1c4baf6162bcc711224d5b470935cd3de7338a82c527171062c4b949c2c4350649ade1ecb)
(br 100
(k 8 12 0x9731e6643c7acce724cc750f599a1f1721e2be43054984360a7aabc9ea0a7a92d3d42167a7aaf49cc15270f5b9214cc7ac3d830b117588c18094e7b8c12c42b55e6094b84c7ccf1827ebde2619f572aef707584b1c9cc3c6395f212dc579197ba1ec185acc82a2e0af2b58f0b057ae6174127a15eb9aa92d80ccc9695f179089b2e50d21acf7e9654d50d262868af9e93331d3d7aac495a262b43d916b93d64ecf24216e952b44bae4f59982167a9aae55e26ab92b4f563c2e12f3)
(br 130
(k 9 14 0x2967bd0ca3304b716e60a9d170bd17b093d884ab59e22a90d0d295b8f513289132c52b4424994bae526bb1274658212f8a93144ae5fa2dc9f24d170afa5c248b569090ad84b3c4258252e727e9ac4a4c54c89d538b94a6127b1294556e49a2d461fa8aa9486af51711751909569fa930ad84b3c4e90943e5286add7713084a4d8e2e5095d8bb21a5ca4dee2861bd624b50967aec3786f5893e6795eb32ae129abac4917b894ac4b987884ac4b94ba4d5a15f4b21af743c7b8f58795eb310d4189720e5e2028ca1a8321a7aac4de12ead26c8367aed824e484d5d2121220e42bb080ce6521323683395e8d40a4cb39b9730f5bc2c90890a94c78590b2de1e18262a95ee2dc80af490949969ee27d5eb90938783fa4deeb13e849cad161474b09b3788f5b92d1627949c3e2e2c49f2dc5b93e21eb125d272b12e0fe7b97663ac5264fc2e1214663c7c63c2c5196262851d5c5ba474b948975c98f2112694839ade3e16e7331c39926b985c3ca18731fcc743840a0c73858ad0da3f88cc2d8eb149bdd32cb24e63851adcbd24e57ae431e2a2be4f4f3e91320285c848989d31c578deb9a7c54808af628b909d608935cc053e2cc25d26b967c9d162b4b10af7aca49d31c858deb90ad146b98f91f62bf4988ad3d6528f8c71eaa362c9d322e53731c7a96e0af4cbd4ad19695ae5262b4af32c93bd5632912632d624bc49c9c5792f2b5cc545e8c12c460963277a8a325a58a5d5a22c44e961275795a5d72cf18e4599609346abe5631c95abe262e4b1162f513eaf93b143d55a5c8ad27495ae489d2d5e24d310df4715b3763c2e12f3)
(br 135
(k 9 14 0x17b3991acc4c8f77e824d1e51ce4fd50e2ebb0b30f693589013d45ed342f4a64a506bb13d4d5ea5eacd830b0974c83caf4589f41eab13ca64ae252794b44c5012af0d5290d58972f7378992726f9184ce524cc7326729266c72e57a4ca4c52932570ca5c98e2653394929529be1614a63234589234d9666f0b9968a92944e52933ac4f2938bb2c468274a79cc8d664a5532aa8d23e794b5153d41e66e4cc73949334ed34399374a4539cd06b313394898a9e5b1cc62a033946955101132819ea54c5454274b6264c539d0c588814288125b3122f014a858c662a16d8b4d3ca4e1618a4b4f3331094e51d182fd9987a94c84a4c7a9cc9c9e65640499a3e5b5323e54ca4c5cfd99c3426509498831329385898a034d126fd99a27295d85e9330b2470d26ea7a4657c57d3e67290449ccbb96891ca4ce2c499ae499a472957a3428315449622658a404aa8fd98a54a51631511e49932c594923869e596b7)
(k 9 14 0x978bd265fe15a3fd0d60ccd9ebb09f3dc8a899c568290a029397b2c57a665299e2e4bd266a565833deb0919ea1a5e27ca565ccd822e48324c9a94acb4cc2c8f863cce2a1014c6669d0ad52932c78591f0ba3895a294cf60cce1a4a45e92660c5460b3c4f6529b98f0b84bcc588bd608b11275eb05665184cc2c172bd1729f58e8207aaa4b9152c137af4869729f99c559647c21a5c98ebd8ad0432e0217a9b14a2e53ecb8accde6304939ee5bacc8b9178aa8c9ea2e8085c98f411471729e7a8a3358bd2bcf54dcce2af305c95e51d0517a598e0afb0a3d2915eb931e66cb46c8c15f0b15f138a91505ed2e2a939ee89acc9998e265ef0b09333e6633cb156825b33418a75ec556e29485bdc3fd07214caee5e4844bccc5ebdca311315f0b8a8bd48e4e48c5ec2deeb322a4544b51f333297213337c2c8abfc0a66f99b3d2e1bcb744c4849915d4a3d4de5bc2d06bb6085296e498934b88699e5ba2c4996eaf19e5b94ac199aec998a3678bd17263a4e2a7b89314a893dd77137e8a526422c4b576997fa0c8f820d4aff4ad175d8bb0f24592e9399bf4458b12dc93097379624990d2e53e751722958231d62870c191af667150a51355889731d4a9399852ccc9aa5a9985bdd9719))))))
(br 130
(br 100
(br 121
(k 8 12 0x26c4fd66931214dc7c93c042564dc252e0855cc845a9732745b3c25c2ccb2ae6428b678928af7dc86026915a5c94f42525578599bc938b9639a72f498256b944e1297166143095c95b2740d9e1f72724a2bdf721809ec2775d52e5228f394a64e13b03256c721ad312b3d936af08941936b51a657bee4225d0326231e4a4953190d1c3f902284f54192b1ecc1578db2984ac416b5724b475782b4a145926992bd8e3d4b90569434b94972af25e4c4b39ba8ec7848569724ee1a92c8455d69a18af2ce9729067accb72e5162849b848c72e45c912b74ccc6070b)
(k 9 14 0x109608abb0460a47215798e14b2de4725878f743c63ae4af2b409d2e6873187add270b09b2bca7948a70f7232961642c4967ea692b67a4c52891c2cf69b56893126142a73dca445b3dfa1fea712953b3c5389d4f94367c2c8f87b94852e1e7b2b233d5e169b6091f1093d9632933c264a7a1c2c2750d8f89bc96160913d9832594a6c4c5260b74b539318e85ccac95a3a9d6789294322652c1090a24b9a1cc6168b5bc0c2de0624c609262756f036794331c63c261625e57b0460c9e021128ca9caf25e8b0e646467ce55a25f197ea4deefb12545d62679ee20258c5c87a4ea5a9d8226ca75b884c7ccf087a9d8256ca626296cf2527fd0c24a539ee524a59efd1624a4ff53b044a5262e54e51c1e49192ca5621227b22d9eb78184a697091263dd0f31cf73918e67c8448a42928b987adc3f929908226534381894c25ee2052987b0616b316a29d722028f92849bdc848933de728104ad272f94c844b93612f8fc842d9ef394f9390b636a432f10236ca526b15684bd1225e8949ae44bd72f714e2e49da5e40ab527297e884ab4b111f58a6c40481ac536b30de435013d50343a9c3d890ac4892763e4c495c6495c25ee49d2d24e96a433b80a7d82d3))
(br 88
(br 132
(k 9 15 0x1475dc4d0307f2d576cf05d9a74718f0b3fcf63ec9731c9098ebb0975cb4e5e992527f81dd027b1029f10294b3c9484b9dc89ad877194895da4e262527fb3e061373dd1c93a6e4fe5e933fdf6a320611e89226819ec4d94940d1ecf10ba1a5d7633c3d92f133ed4605b4e98f4919e7fc0c90853194fe23e7a9be1e4b89763c2d66147130de2dc0c2ce1f0b0ce3f90f1132137aec81bec899f64855785a5d264a412f2f49ae497bfda6ad0de28c40d366f9b8568837acd43ecbb419666f4e9133ec28d9f034789b0bb2ccd328e3e19ea381a24819a6ad087a0e16f5408519770325e8fb4dfec10932ce1614d49c2cfb579293ed4615b4315a7aca4ff5d88326c3fe56908f59492998d0c9b9fe94c9442e6f4d81adc146818f91f24263aec6385b31d0e34d4337bde5e2045d9a66f8b859a8438a0c94972639bc53436cc606494f53045dcc5062849f59a06161a65198f2f1a7172524a4fe10c7f7b81bd734354d764c43f8cea11bd8f0b4989313ab32bcbb14b948abc2e6f035b8d32cc5d94647da6c125e126a3a1c55fecb24e7a9472cccf929479b84b9a693206579a651e4e5b28e4c5498aa8c2bc97858d3a3c85724c4ad4ac4bc2c25f4f0e29ccae2a4bd3785a4c418419f4f65988324a9c96d2747638a32bc5798e6d0da1b60651adcadaae2ceba12e9922642555254c4da931ea4c4f5448b34c4c165a72819485265e9bc75214a4a5a0663cac3d96667c95fef3)
(br 144
(k 9 14 0x9b16d97030b93fd967f1e697035d2c9b799967da8c3ed4612343a8c93658a324d32c719628e7228d0228ccb256294979daedfe28ccb2ed721e6a324c996399c18f4920c4b98e9918e28c9db1d072518e51936b5798bb12e63bcc7f8f348cff508f33fd26a37dcfc20d9632d0b598933fccf1bc79a1632cf32ca3283928b328c49b2cbb8b8bb28c2ee731d1961ed4749115658cb2c849b2e32837d8bb1f679a161f4713da46831e624d76974ca7451886ad44d90649976fb5b8830f6639734d2168bc548589945cb5a3c8d9631d0d2e49192e991072518eb512685bede6af1765195e32c4ea4eb314394c0c2069b36932bb378a73ec51976994b90b1298190d275766f10b40e1aa70594ea644061a1bccf4ebed06c111f52856cecde499f6126ad4c8438f6c113e52926cb0938fcbd2323ef38686095aa72665227693246a30fb1332b49cbc4e87b4c84ccac44ced26cb12624c8fa5d3224df6f35c847c9397a4a9925e9287b24a935d9f6ad08913e5b1ec25cf6779d9f60d6c54cb0449a969d9f6f307b4c9462649dd1c41c7caa9fd3e14b3b49b2dfed3)
(br 156
(k 8 13 0x18f0b44cd32164662642cf334e9e7d057a8e2631e1669a9c4bde62bcc7232ff65ad4579763fda7171e64fc9d5185d9473f34d263ccb7578af34c4eb1d96fb19e0b77348eb648d3b5993b4ade62475b4ac166913d8b73b69863947471a649857c8c9351c05f6264d325e1bc369a6993ee8e9320317256cf5d847d1c919eca3bcc48e0216c8348cd3a3a7c1e6c7419f669a4d97271968a8699969309389adc92c8e5245c49cec60b4c699964dc8e0232c2bd6e65931495828318265accaaa4a4960229c9998a4e170f12317ab324e1633c9308324e4a20c98a4d330b5d92b040a4d5a0df0d60cec92c8da62ec4c93b60a0cd313256a4df61666990e20cd337cbc1bc81419670b13b87898c34da253473f9314ed2b63a4d96f7)
(k 9 14 0x1967ba3ca194e40d157da2e890bd1650632cf743d034791786a648a859c3d035b8a334d277990f45c7b912fb658fb2ecf313a69b2c449a7031970f1a64989365bdd32b91826588bcc52324665c961e022502cb3ce822266232cf392da423afb799414c596b99387dbcc98b2c09393bede665ae431d2365831df72379d262b010b9699f6808fb18e47d1e4a11e86aec27d3ad323ea36083d8a34fd1c63a4d96274abb0427e4e4ad6faeb2c4e87fd5c33d75820de43ad45a8de33d75971f13a27448cf6c79290d275824349d10ec70835286f60d5d970b818fb1f618e935d8b969a640f6914e92340d1e40d0b48d8f2509ada47d96d3a24648c0d1ec120221c6f85926cb7b87d8daaf13a9bc0c50a3e5ecbc49df62c2a6a3d6acb0a73ed1e4d5417fb062b1920611f33c0d0f34c21aa545492f76592743c32cf303126d356881d0d821e53f196b4d3cfa206b7126519a6ad1ee879465988950e0669b054e216bb32cd3041c3436cc52379983031a6918cb49891d75e72716f0f4c824e6f5316e0decb34d4a146ff2dd8267d5c16e4dcc61a6587d47c33d9e474b19e7f96e798930b241adcffb2849994ad16e9b86859936671f6473f0a51830b33eae137030cf41aec3d8ad49b4e7e34c69a1c59c2c4d91e31cf723166cfa5bdc3da561ed36658ad29ecb8591348c5d9272b5bc3e4b29))))
(br 96
(br 103
(k 8 16 0xf71214c54f031034f8a594b55e56a115b2434b96ab483106fb4bbcc20d422945ca7c2e642a17990d11948a429d09aa4a988fd1b65290d2ca3becf650e16a721a205729f81a2c7988317a20e5afb212f34b8fb7ba6c84a3e2127b508833d4a10ad2258a227294dcff509eb0979856ca4a726a98a4e948a123697092528c919a5a2e06a321650d29466062071915a819bc9ca52a1232466261029d1eea585a0e4a52c909b62e12ead274a12061fa9728e275f09d8994b54e1683849090da7fce521109928fd98af44850d41cb4a3a869fc0df6bb)
(k 9 14 0xcb1f623596a3065ca58ad30c52b4a194865cbc8d1961be067b8caec8a98a3fca0ae47fc04909215cc2d1618a205727fc5426aaf5cc2e1221b3122a7dc046290da7a172952851ae428d215c8518b990d05131f0b95790d2e6070b1032848f9dcf551b1532f314e47d17176fb17685a9d1227487c2c85aed321024ec2d150d391865967371a69d9290b34e1af79c83fc549793f1f21f0b0fe1cd124793a7fa8447942217374490240c4c840c95070b3cd3af5848a706f479febb11e29dff1516665a16246f74551e868bb7fa2448dee1ec4cc2c9fab8b32ec9f48a763229c1bd764e94f191664bc819ed0b53842eae7ea9e321332d86a2442e061bc43d0349cf685a9d663dd033f485c3c7f659133fc32c2d76a19484e9ee85acc7ba1ecb216bb13a49d3ed31666597669c5c2769685a9c44893cbe32fb80af4235e63cd133ed464651f4042568b799f6c509b20e1290c2d5e13a53acc275670b8785c898a428b08351c24fb44c54212a0a25371f147459292568fc251a1f627613473db1445844973153da821127b94a9c6288d4e9315061a29c19516c5086a6c8baba8689948b30a72da2d730b8188acad0344c40cde2243bb151a9d103216bd10b81c65014490b2ca265130362ca43c8c52251aff1f68993f4ed4781c3576b7))
(br 92
(k 9 15 0x2073112f2110913b9fa5721263274b898c7444a572169a4c22c9363946c51fa25ca398832da689044cada6658d69790c7c0c749a5e121164e895b1d269790c2c15f218f8458b557c848e9032be430985881a2caf2d5410ab946519a84795a5b28d03098a94b2bd2115e4c51545c9e029f1a60a396e62a72328abecb334dfa3f50b1f71513a2c29596d262758e25c4aeaeaf31e17090f67d88913e57d3cfb8ac05e61fc879fa891f442d0309109194fe2132921eb321f312321f6571549a8442d154052e21709404fe9f08731df62527b4c61212e69cc5329d65af4235e616c40895bceaf153f5215783c9cc989025b1230b73b5389d85acc2cc7b4e842499859cd26cb87815e9340c54628fb4e82dc248b3ed261228b2af0985848ca462913313f54e790a7488918c85b848a721e8914f15a0862c24fb26445a9e628d8182062aaf22b0351adc7d90924c9112e286937dc857626290c0d6e212bb03da9e965d9170317a8193f3dc4c67f0349bedfa024e565b8496b031fa9096a5241f657571f695a4e12970855264225c4acb2bee42a19f898a424f90957521b2a4c484ca59656a193827e565b81a2de6cf)
(k 9 16 0x1031971524232cfb8aaec48dee2165dc0c5d89363bdd322ec9d13b2716a274937dc5449bdd9647c4ca528aa4c819f6a722abb1f6f77eaf440d76206b31fe4e91ebb5682d62b1340d46cf1ea448bb1024e98f0b1969492f5d887a747385a266242c8197632cbb8f865a2681cc65213a4a4e73185a256e12ead039d051298b140e6ad4b86d2f4c798c2de61665789363c2c3fd3ec51ee5d8fb1270b25ebb4c8fb07b98966bb7e88fa2485acc1128127493a9a5240d0f31e173118e7fa7242cffb0c559631c81898a2a9363c2de6bd2061a4812d5761f693206b31213483da17394bd02bb568408568ca815d89d15a813dc4d461267f28c449034fd2128e521ec3d99c819bd3a7facc455027fad41eec24c6060f74b4baf5e6cf50c2433c465eebd7d89f698a5936cf518bb31c4ed772125248e7221f29247394d9273de3212d7fc54948fb2d4d34793b27276504fb2d65ef743c8794f3e8d38b88f3fd6b3944af59648c57bec5d8a32167dabc7daed132119616739167290af9b8a7ce6528985c3d6e2f45b89f5ac844e829d25397f8bd63c5411e9f5a894bd567270f52d4af908774e52993a845e927578b724ebda08b712186abdf625e4b5397fc542dce642d032111f275aa25e701)))))
(br 128
(br 100
(br 121
(k 9 14 0xfda08a92e4b1998770b2a15633d2528dbd6123d497a16835aa5c48df62c47da94f61ec96a4b0b498b545b1c2549381895194f5129818658db3c9d45adc47c48562a0c367614186ccdf63061616c4792f1b3eda61f5250fa5292d44c2c4fe4293bed264952746c93a36572368d12960c2c4bd051625246e5b4f24693a374104ed5432a36a590bec8d9414b46090b3d282f593c247d91ba694a91c94f6af1265284b91b2d5a8af92845c9c42e1297172af07b0d242a2d2a2c46b4bc6e7a25a938c78d92746d16953f48dc5c2167a0ce5731e5ab54493f52c9fa976955ca5bf4ff10925ea3cb616c715552d162d52f1b7aacc849162463052558947858f72157857a24a50e64ea52254a586b048590b2c61a97998b50b52bc7c8ba3efd424608f60fb3d983552d52558c85a6485252422cc7b13aa592cdc90a6655d094cdea7e9334fe4b290a52e8f64ed822a489254b51ec9ba8f0bb48a5304529ecc2294ef0d818bd19f492828596333162978d392a82565415ac7c22d6611a7315eb1609410ae458e73716b2317a57bed121255e9cd9eb715e2be420df5734c85a5ebd99a76369b)
(k 9 15 0x10f42443e46d305ec8ccf4d892a665389f5ac8cff6990311713f0b12e2f6a7235a83ecf72357a6c13f332d6462c4b5266977f844a7c9b8bb4c27d6a505fe2d5218b890ad50922e4be134d368f713f0b13f175786b0d73d26c5aa2e890a13d93e4db3e3ab342c6c3ed5e24a9b29cfb2464c525499670b8780a9964bd429cd126785a8c6670b54cd7a7329e7dabe469b04dc74b64949509b8ea16420bd8ba169b0737aa9e1eb38d91b2768b090ced3f3d84aa2c99bec4ed164dad512598fb1212d6768b67c7492889459254d892c850f5988350d9f0b0a74956627eb514e7dd3458d5f54e1e5a95f2dc95372381adc57929ab8af908af247218d9258785ecf452cb49497b2522e5ebd6662665390f4ce4b230a58693a3a99e50c5bd5e524352d4a49b8a55e833d4d4b94c95370b8190d42c8d9337fa168b2364be1a4cd1748d0392a6df621ea723646e2e43d1b92c8c949299090d24b2981a1e15c928752167aaf27a7a9b6370b0f58dbfd661ec9f29c9994f1b13343d362ccf646d3f2509f5e90a4864a0852ba6637a6c26e669f24a50a9e37172668d92d2671b4f890cec9fc6d66ff69b042941127ba5a9e0610a9f2dc9bb3c3da361ec409733b498b316a895b91b67c0c29c44abc47a952640c895b91b67bec5c91b1673b4fb4e3a0d644abc4488d0e75333d36bd1124f5eaa715e19e734d92749bec19ca5885286a71b1425393f3b598a724a9f60b4e2efd))
(br 121
(br 105
(k 9 15 0xb508f32c6d25d531d1ea455125093a2844551236aa5262a51d08a9bd534124e8dc24506364ce2a2a63afb4b89ca12a11417a88f28e46eb2575aa248fa3625e82204978eaa53611e931262748bc34a6ab31b2b91b48cf6891f62d899bed2649d233dae55e4c49cc8c4d9093da367fa84ac8cb26e2e3fe12c129a48e8220d3a26c36b2d26a9212535414285b1852a46dea46c2da3cff2669d8aa253ebd1217d93d49e120a327c97a0acb1b2caa0c3425ca71d4289b1235193690851ae67a7d09b2b27fa5e3614d579966590bec13e4dc6cf64cd272b27fc6d2e136cb60c26aa2129f28c498774f9470d6291b126cb23686a6c8da4e0898dd2486a6ccb99c243d9261fecb1ed3e2253d2929cd3c4e50254d05462671b2830d4d9f44d9268d89325e4e564bd1ff4932e66fb8a886cc499c545093a3ed26af0b648d0d3fd9648cff24cf69f13f455233e8a39ff657da8c9f8f2165291e646424acc6cacc3491a7f293690346d233da6e4a23aac8af2862a1ae4621cff4f50d44a8c91a7c918890bb1513e438af238d92386a6d6ab1)
(br 125
(k 8 14 0x5cabc44c6c14f67a2c44a8c28c4a8a92062aaf44ccd6f1d1496084ce2a8dabd124dc9f92157c3434a16c715f1bac845b1c4cd16518a31968b5a886ccd1b578b563a24a193346d2da791ba4aa63aa508accd2622b494d9094551b23646d1550a6d2e4fc53e129286d18e2aa11159f9822825ac348ebfe1210b41234b505b8aa863749518448eea302668931c5546a111593b2d8e214975352503da95238ec9c6388326eaa508c75a892a84f627692d649324e9993391d5454a953f32c844d8573dc6c1027b26cae48d173f92620ca32929b24e671557ac40ae894d909224408dea93991d09d2e63b2719e939673fe671513326ecf4dc6d2e4350b0c12a48999a6c939fa7b02dae64e2a4891130d2e666935787b0d65885c9ed3b6123a3da24af1525893a1525cd84d644a5d8ebd)
(k 9 14 0x32ca30cb26e665cabc4f96611d65ccd5e51c9c59889548fa28c4f93a3f95ecb2529b998598b335996a94a64b030a48f594a6d22214f5112bd18244abe66183291eaa91825494f818b17a933579f5471b0a51364693e8eaf4b1063aa42a4ca1966526e52c15288909b37aa57b2d998af0d6b90898d8a92e62a2c71511254cb45c9531b37af4b1a08a93043fd8224cff44af612970b349860ca4ff46899ca445b1d4a196ff1664da671b0cb295122250b49b1d7a1fc3da169322c58a8c31d262c546474a545dcc22d4a8911d4e57a2cd0a20651ac48184533e36bd9290346d3352a6c1f41753e1ed03095884dc7d1746c18f4d92c257af59b8b10af929ec4b9295798ecb1335287b0a563b2c28eb645d671b8aa240af28e527d5891b5ebd49485717a58ccccf8da6e46a11525c8408cb54a256e0a346c9b9192ea908151916b90ca4a93d2a491a6ea312a8d13751a0512b7096a8d122e43fcb68946b3e3a29e4d996a925a31e92890a13c90b11e63a369bc7513595292d1371b12e5051b7a91b4dce45048589767ce5ea4da846392e1ea8f246474de97658a511b25a5d36a90af9da160b67f102975991d48c2dc9cff09796b1d9612f8495f0d21281cdc23f1511b5b3788f2dca59684e6b66f294a4a3a39ade6e2b31d2728d91c6d36895e90321aaf2121ff094b9276384b57d2c81a1b0b1ea2bd37434ff08ac26067a9ae960812be73590653d489aca3b37090d65123d552284af9cc8c849521ac2d8d6a915b2d98d13418da8c49c1127991c0d1e113236388f57b2c27e57c8e2a12f0924b039b90325c4ba46af21248d5ea3868890b74486752cdc9c8448e263a0a5c9e8af3c85d07add512369269228d522be73238da6d62b5)))
(br 103
(k 8 15 0x4849294b1923ab51424756ab31259492d4b896c756a4dcff4a42c4329a47b9bc7542a32362947ebd428424d225096252a0e7e2a677258c853d6b1b13b9293b7ec663b030e64242d56f2d5d88c96a7316ab38d8c114a5bc644ed435bad6070b0bd284978d85396ca123ab5206b759823cff58860a3453a4ab194d2c9b0851259f8b1a7c0d1a1531d14f4fe06b15a88d4742d5252dac5431b51c8c5a96e3dd0326c8da068b6091b42c8dbfd7646c4dbdd0322e97a06bb588f72dc7ba0645d2f5db041cc91919771b3f57a1faf710d2e56e7ec0c23442a956a5c9035b8b10c647a85764dc6e3afb)
(br 127
(k 9 12 0xeaa90b328e360f53594ea391a345d865a263ab5176425461471b0a344cce3afb1f61335dbed6e2ec51bed821425a9f6bb1f6c765860aec5b85da8582fb1f65a97648cfb63b2e2a18c63916cb12e182973ee66bb11650845b2d6ab31339192e4645da2435aa5f61968faa56aa38da944cd762ec13b1524b0943a2ea37d8fb48c45cc791c545a9f709659232ec2da462152eb329294843cfc45d712dc556a0a92062b41475f621c8d32ca113394bd646a38d9174a52512e16d3e4f5664fd1551c6c4ee4a1dd2594b046296a92a1221c56e7a9f8d93913e54d062acb69ac41425a85aa152f1b599f63ec4cdf6b72664cdf6c10737d8630c699b052e16b2d464fb47c6d7642484b1c918632cc73509f61768f5ac6d960634752e4f87da66970894e942bb47c6c4247a8c7338d91b7d91b598a10b19986f8da5c46a3d7605b99c6d3ec110d9da468494b08f5ac8e2a23cab9229f8db2da6bd)
(k 9 14 0xb70a78784f96d42224855ac6c285262d56e608225666f06094c732ccdf0f8daec0debb46d422ec16ea9224e6599594e6471b5a8bb1cc9b2cc2669d46adc9387b2c4d97643c29cdf1b3992549d26fb1364f84d91b44c5433a768dacdfa10eb309d4a6d62c5598d90d24a99ca499c6cde9b0a61553f4ae99d66369f60829b1b36894ac58244a6c19d36871fa9983aa461a1dd3a9f1338aa4d96d30a11413790e975991b40c528af10ea6a53039294d7ac6414d4a6072529af54d8f559c3c4355efb6088da94579298186f8d98f1916a21e362369498e6f10eb581c8c5d98efb129494a7c8cfa14252acc20e529b3792949c3d9648ca5224bb0af9192e5aacc24c815d8fb25d8e2662864b232d60612f238d892c8c112814d94a571434cd8e5d5254ce529387b2c2629cc3dea40e8e3ed2513e4d14e9990f21e4b2991843d07191072952b057a17a9b19c53d36af2822464a0e69b99c0c5d8c148cb38d9372448ed5e0640caf252c12966614b0312548a661e48b306af2941c64287215d8a52ecaf99bec2af032060eb1d2f4e626e471b44822e6e55e1b03116225371b52ad43d88115e5da54a94496621441ad4a0bd44093b2509b2ce3624c9b409721ed3b4d5885492540d0492d641e4ca4e969409534d5289304d967553995e224c15da340ce894d85da24e6b521219c5b1ce6e835e9572aec10b324d2b392b626e6684cb441926206953cd34529261ecc1152a52ccf32594c3d6f0b)))))
(br 132
(br 100
(k 9 15 0x2527b9295b9ec40d627bbec13ead5884ad2658cbd2ed30b7818b18dacc04ac7d4ec1698304fda5b4c0c19ebd54f1b59c5c4cd82539f625da640c92a3e9e93d58c6d66ff026d7a4288550c6d6615b293048e8a5cacad3d652b714b9492959c6e0624cbd3dd1b237033fdf6cf08798e5c9ed32206952e487bd56e1729912949ab52e16e8b1294bc968817aab4b79985ecce369b67850b3c4297a1b5ea3d6061ce1eb721e8d83d4a1378a13d9fcb12ae87a4e524a494a4297aae1ee37354b446d5f3d3a83fa7c9b67ab56625423f6b44c2ce3f291334d8f746d0f59af52b3d13726681a749ea631b4a5364dc8ca7b1b4a5673511b1cd362d69b5e9332970367857ccc2d881a2e663f95f4b1670f94c9443c81a67372669ec6c87a36b326bd5830b12b9895e2356e568af284b925ead4b846856c9d03a0dac56d6d660ca205eaaf0c22b65b34d0234d42ad1a695ae4f610d978a1b2ccc40d72173212855e7b086cbc8d9987d2556ec14e84cd82af1d4b505ca15263044b8853dae55f3d15e639672521a8d8c73d85b1fc8db1d6627b1b0ba86ca52ef55885097245b1c2b6935ca622b531968ad2e67a2c45685d58ca5ea9726a2dcaf9e91b7ab040eb4b2e55e4a6061ec8b25e3649492a5aad286f563ace161733d4c45ca1a2cc26642b9b2a4c3e83da1697136c156cb41364bc6e1a5caf43b9065992b49c0c11a4ad1b3d88dace175523694cc66a19c8b20617b3352eca7f92a849388b117279ba1a12742d4b3fa84b710b3f8e642c9750ab43f92eb194bd59ef3)
(br 103
(k 9 15 0x7b8e9671b10646d670b0b13288b236a362a4a172971fc4b8c53f8812dd5c8e91a56d1b3da8cbd9a828d02b12f5eaf3242799131335dc2c9a97af360822ca362bcc2ed8213a949feb37985dcd4a5976ff51a34609722e5293fd76990bb6085dbfe4a45442cff3fc95e6bd50cb451a26819032ee162ecff103599770b58899aec5dbfc20d6f0b5e848576990bb51844aed3246d7aa12064844689d5eccd7611581a3546c11664bd214cd7640d46b19a850af492cac2c4a192c0c569335bc2e3b192364756e1ff031622c5422c5fe8ec6d4640d0b0bd50c6d6610297262056d3616ff23697ae642408f520c98a257a9907fa253225e8f5ea8420d321258caf51e3fd46b15d85ea042e63a116891127aa0d33210834c822516998e8b35ea843fe961ff4b24a9ea6f1b51ac5e6b51354c942304f71825baed7a4fcbb1150a15e963254789322d6f330bda68bd2866b1b7f82856a08d99a4d73351594bac42d45654d8accd2ebd7987b8a999a4c99c0c8d8b918a5ccb66681c8417a9b7ba362364cd1ebd5d823e672546e06b1092a4dee0931eebd92a3e664ce067993340cf38da863afb)
(br 121
(k 9 14 0x22ab534c2cd4242cc5608c1089285825cc5444982c5a0a348a98a3157222469c54236ad34e2ac550c74448c111b51c54103338ac75f6b705ca5d1d7d8af0f665ab4c1284578974c572d394851a84a09a618e429ea65d056a23b4918e5acd542891467d8509fe286367aa8da6c162857a8446d36b54c47db0424c73569355c9297a8f54f56a9785a644b5424d497305f634cfb1a73107da261b41099a4e8224c4ce82af69ae4869fe2bdf60ff1fd129f69b0434c6a11ed33ee364cdfe32d8e26c4cd36fb4e87325cc73ec3fcda23e66d349831e5623d372d1ff4b34cfea18a93113518f25112f59ba84449022828950ad45798efb85af432cca628a3a7e9b0fe519ec56936b39294d21620652971027b7a89b11b519064d84f51ecb04796e1a509eaa3a5c5421a9b236a32d8ff4187f85b86a8e9611ecb1ea9e90346e9a9b07ad3666a38f5ada8e6e891027f89b5093d26e1a1066518e8d97442d06817aa5d6a284cb0bd8da669708aa4c8a9ed7222a8ecce1a1ee36af0fa4490d12eff3b87fc941fd03155095b16f3357832c35214951549c3292e448ff4362b3349a8ca38c58e87b928891ec50a8c93a66cb8ab1df625c4498a2b4c594856a063603da1502a324c49a5d7224c90a36977fcf49491b4cd294b849b166212e8528251b15830d236949471272998c9427caaa6c972e82be7a892b4566925252baaa850225c28d025ea4d721273313649c5c49cbe1a1426d18a44aa450a04ad856a6ccb9994f95a4e5212f1b12665cbc2d97a3ed27337fc55a6b1)
(br 127
(k 8 12 0x60859c7d0b456828d10b28210681cf69abb10b4cb2d12b510b4cd12267418a982fb1762ec49a5df62cda61a65da3c69976990a6a53032ec5db4d6624c69a6e894662acb5091b32c998fe4ba32bb08688f92ccd76fb099c551228576d360af451894c548aa8d9605b8ac6c4492ebb0a38ab2d6a13559c6c638bd5dc2c32e6a27f358d91d2173592c0e3232c9296e65a0c4bd2e2f576931334f41ee4b659f98227e938aa8df632d1b0bb1ee5e1ac7b8da5c4dd964f55b8dacc4f92e498fb1434b46d4628c518fe9f24d971514622f4923665b15199a87b10ea323e9987b97a5e1a28c21cca9f92b05a6b1)
(k 9 16 0x2530f8dacc879134c56a43cb558899166fd508a160aec599332c526267155082dd12bb2cd6acb05a9768da25327e84488958a6c4cd4258a1c455629f1624ce6229b338aa4d961158da7c8a91558a6c45536bb60b4c24d125988aa2489976953158215e5361e932cd721f7152cc1274d7d8b346ae63a224b312731106c1948934a42ed1a4645d8e70f418810e71b5aa2426cbb4691943d2941b053216e252af08187bd58216eaf09d20440a5d82f5999192d6069b097569326090f3d8815baec4652563843cbba686d8aa8494a5d5a3ec3d69b0f5ba4c31d5a2366d31e3212f1b05b8de49c755b5515aabcd449a3e2b543252629aa4a8dbd61eb318a2ce4a5362a07f94c0d1b13294d5c49b1e6a1ec870c737acc1bd8e9313e4993524d3a838c91b1373731d6a14d40a524ea0c4943dcd542b318e06d9b99e2e315259483f9949d0cb292e4c7a6a4e1e13a831155da4df6cb5888796a40acc2848da242d6362d58f314d8409ed762548318e92a842e66a7aa5d26990a19289f266a1a6850a74b9988a11324bbd6824c4b92c426662266322ce4aa19a85a92f370a14d92e59c3cfb4084ea524a47ad04225523d5625cd34f30f0ce5dbec8ca6243dea4c572972621b66a4662a46439a6663cdcfb29e59a9b0f92a8526cb2327a91b21e5a9cd122cc7dc55722ccfb2d5023d4fb1ea5cc3c2042ed327344ad662b70bb26b3750841bd547106b72361424192f334ecd63232c3daec5bacc4d53a13a5dc95024c52594a0e1e51c26e4a81106b77db057b0b)))))
(br 122
(k 9 16 0x34cb708d948246072985851aec4a4ff5da659e1a665bfc40d0f5b849a444ccc5970b0ff5d9a619f0334c7baed32176ff8d8599a65dbfdfaa15ec646999e20685a461ff0314d81c2e32cf21618b1b3fd4269bcd323cd0b09d81c8c1373712f1b85c3c4ce2ad303cc2e4613f333fda646c811329d87ce48b8bb22a5db4dfe0a7275665da8453a824ca669707d2660687a0e17195eb048588dc2e1e11b15e0831fd33599fc356af3236798f346cbb5088da8ccb2ed6aff9090b20690bcc16f0392a3646c972dd6624b034cd964cd1b14b92a67037984cde7150cf929e66592550c0c0a953a668d266a17fc6d472394828c2443d91e41aee4a495472981b3c5da2a22a94b2c27e87a093f94c96061960f6c725d6612f4926547298dbfc418939999620cb3197334e98e1ec419225aadc8693ac12823793220c6f9996acb81849abc608ff2e294a764a830a0b2cc141a4465ad4c70bb6089f2ecaf31d97338a8b732c26f594d64a9d31e1e27c5753599a6cbb2ce370b8cac487821e8bcc67a29650bf652a71fe94ac4f78d88f99eb746cff1410e64098e7b2c55a29ccf7e811a9945b3c24b3f46d22a7123410b648ac56f2981827d0d10f60cf5298da9cf73fda61631b13352e528dbf45049333cb194c0c999411ee064fd3908981d063e40d9e4c499ca51b58c35e6494f718259c3c2b4c13ccf32d0813067a236b333c7110f4d90f59b049a46cff31c3ccb3306370d44ce48d8b70b1aac6d666791b2cc8d93583191e61829b879ee63848e1e638895a8b50e70f4c95399a6c5b8f652cae29cbd3cd1736ace373119e578cf569254b433d17575b8ab925a5acc45966cf79859ab5ee26291a6c36839916b74898eb38dca616c9)
(k 9 15 0xd3049b4d431921e7d89b2eda6252bb8cb0481865a956a29ea14845d98a19632d5a1ed42bb31450af652c16991d252456828d2e49930465946698cb2862a18ea149860c0d4e534a6d1ca0c54a691b59ca44a54265b0576a50cb34d8224e521a71b32e2a4a5152a625d1ac15daf632ff2065d846a3ab311a4caed723044c8bb8e97b1317a45451966a594c6c484c1a68459665c8a360a365222c5aae63b038c85eb0422e067b91b9085e8454f29322e07312068dc85731d7db3c454cf5a88eb3df63141328b67ad424d7a628bd1272167bec449316297ad35c84c889294bd8a89927d8ad317a62852c84bd67bed82f30f345d662cc9727da612f69c5c594b52b91af34d8d31a71721a15e69c34b2ae642f32065052515f1727e132458c33f496830d798a1132af2e490a6a9292b1b48b52ab5a72949844d045cc84a11731f24250859a864b290c146df627b1b598b915e50a3686a94b321a94b05a71708314b4b9484ee5303232466529ec6d66ff5387da842b527610a1699f7197b89ba451911d42c85131218ebec1f7214a44596a970c197cce1a112972cc2166e7da6d298dbcc474ca2bea59f7655c8935694b3ed123fe322b456a9416e653063224d5b2594c0d9ec9))))))
(br 100
(br 126
(br 123
(k 9 17 0x23a16a9f1ee5e13788ad59f1b18e3d83dabcb51194151141a94c14f8b51014285a9734388a2d9e20a4293b52abc4857256952cf49bec2949729e2229df20bd7cc642d8b931d167dc442f414d3aad4b9667b9780c2429173b2432b3ed4ab912125e25ebb119da567dab52614aa6cacfb2033b1374bdf61943090a8f9dc448f9197da761835395c148c82f54b3b8692f4ad8af94fb4c34d4a4e96a4442b61af94b821572a52b452a74435f2a913a25c2763aa55c8972755a2955214a42ae486aa5f33b49854c7445a125ac9c5496a4b9671b14a18aa94863a21a8caa5f33367b2c7da362a6b5282d30b1c866e9dbec8494e12f4119e9f5a89723c7b4593f243474ec9dcb5a71310a5aa760a5214a931cae4fa64fb112599274bad6a71b88823288d4d6acb13b8f9194252195b4c9591993bee0a0cf41ad4a4a3e80b4c25d2608f3094142a949fa5da72b12611295a1e73a9bec42822642b55c896a429cd8422e724289711e615ad255a4b5398c8a4953114854162c4c1f65ad24808892c29762d06a71b8e842656cb08cd0462c2656d318e69862cf535848578fa47a943ea14938fa14d52c5a0c4df2ab04057294a2c4eb2d4a22c2853a7b09d3daae2626a97a4ea57d83d8c7458a51ed571327e878b94a65efb8883dc7c3053b431824e9721429d3064efb8284e8d61726399d164342155a4e53550a74f608526aa14e9ed5713022d5a8ca744288b4eae4ce21aa965ccdf2c3)
(br 103
(k 9 16 0x46d032f490a748da069992f388fa40c48c6c8b25e711f6ca751668192e40ccb45a949ea22909213a84b92f45c44599972152c342ce3643a26226652068da2671b080ee3f9053a2cc45b2d4a6590c947d843c6d662424bbcc21ec24f6221d525216431b4d96144426e4a4750b2165ab4939f64bde615365956730974dbcc4294a53ace3681c0499a7646e2279846e3b21819132270310d4465e4a490c766681bed2611139c6d13559294048ba3648a233d06b4f9272165b144bd2e25e97a59f6236852673b04f4d2738dc444b88d4bdea4052144488a031b4290d46c3888948c642a50d539724cc8ca376544c848dc44d2f311d5c911465217988ca2290a3b3b1fe8eccd6e18a44c848ec06370345897a2c9d88b235e7031320e6879ba964dc5e9e74b358854589ea2c9111aa72ca80a7a9f2dc6d66297132427f856c863a0ad224e64bc843193f1388c6d5624482a3c48aac4764333091405119e911438ff476431b09d476662948d2371d59c0c90a224ce3a49c4b63f0382a5d96b513311388c6df60894e9528b0e63d516a708caa47f1ce664f52f4d45250145a96369b0f526697a6abd538f5097ccd3645c354a10f331ed5a10d34a2d6a97798a714e4145bca5f6832521ff1914b29a583fe32809941a56a899091982a2e0629499aa4a9852aa6669b24e266a545a069f02b5194ebce4e8d92d203354a60623452ca4f999a5d96c1)
(br 128
(k 9 15 0x2dcab30c628b35a9a73b19632e662accb2ce3632da7170c725d5614e9d25cf614e4b9521ed8ea513659ad6ca2d4458fe63a9586f31125b8f68f85a96c97538609cc998a953a2df66188b2cc538a793b046193659aa4a0a129987ad2c5e9eb1b53a5ca38b3ad87ad2d1b53b1de72f0c1999a68889f166b710a5c8f512ea560888a345992f415abce3630ccb14a598b354c6c99abc52d66d38b857ced1b09f2bcb59dc0c658cb8d859c6d5e69c5c4490a22e4ba4a9d18263a94d210ac725cf609d2e54b3361bce4231ca925cc33ec39842a2d6a1671b548869733352c5a8a92d5eb1b4b8a925c2a49d296334b14e429523d52f1b63bce5e6b2362de063ecd31a6c5156b59d8a730cfb9790f0599a73b4f96f1b09f25e3646df72f8885059655ad455996618cb21e99b0d52126fb266cb57a9465885294a78d826c894299653c6d6a46d5eb31ea32cc332839becc353b04197534ec65d2c8d89fa5a156613739ad582d38b92545d4d1eb292368b91ba6a2294cf4294f5948b3928852949290a529ee421a629c2ba155e4bc6e7b770c1998c193b0c1ea8d2155e2cd6a2a47a912b5a5d0429c9b2cc8b5a859a2c59c6d524b84ba950946cf563cbde67904296ad33ee1e2a4a096a53accd38d859c6e5e3d4cb1f70f0736594a5498232ca725ebd3048494a539eaa959c6c658a127619c185367fa5af4a5b2c92a6a9ea156626c45a84a70bda5a76658acad63646ccb4e9844de367360b4e2e1524bc3fb0d833308b52941598611cd8229d4154c6c5994a2cd6a16d3f26e4e99d83032824bc8ca37415aa5c1a4888f59fa9e7b506364854b0a52d4a97ac6e5ec7182274853157213f36c6d5618ec15ab4de687)
(br 98
(k 9 14 0xab0872ae2279b0c1e711558ab2422ae228b618a0a228b099a371745c8596a50ff54d13558ab27d1d65a5c4588b2ade652c55c9c9593d55c3c339e68b6186191f45e7a90ccc9ec3d96f9088bcc88c0d162429d6588d9cc445212273fa3913ada2d562225048fc4626ab156cb4bad42dd3b90913888a716e8b828a52dc829ec16f81cee4244e2256c93a962e49d3f4260a937d91113e529f3172221f7119d9f21338ed34f95b899a7ca5172f98bc8440d6e49d034fc15963e44fdf68dc4447517a189dc44adc5df68dc849591fa18937dc144f6224b9f21ed1b8f911474f911f0ca44d6c6b88c6d0b13558409ecf95049c8fb116ab888559f73913d849f7113d90d15b3dc6e822825b27e9ca7aa0aadf3130ab888bbca4419567dc44f647c41957277cc15e6af0a161a42126fb15a55b0e22089b0d42b9132458774e8e64450aab0f37dabc9092144d422430511f131e55a1e6fb5784cc6d131331f55cfcf624c82a2e415e6af10557a7c8ba5245cb58891790895a36732153f22287a263fe375ba0aad1232c43a848bd05212822bccb908458f341486964f0ab7f87b32e424f62261113888a3a7cff256c390c0d4a41444e22ab242506221024ae430544e3b3b24212721829412370929e232f13d318d62843f94122250c2521ada3ead3d89bc24add0556ff4b89c94999c5c4e453cce2e8117a17a659854b41117978894ae26a110a4ae2629e5f111fe1ff133d899c5cff65c85f2d3)
(br 83
(br 158
(k 8 13 0x7cb0cb307fa231b59bd421e8dc45f644c39c6d5646c7aa2de60678d8f544516f3528ab088a2d1b349eaf34b819c7aa5e36f359ad47d8fb236b38b941234f91ec0b540c9d124854afb0b55c85aae6424885a92c7b408631027b8da5de6af0b32962e25de646c5292e4adf2f35789708994867b7a1a4ba94ad4990d1031b7a82961a2ad12790ab44ad42ad133916f558892965244d3b868892cca58d98495a36732365592f49a5e22d31f64844852f0d46de60fec320a21b334bbcc4353e52d864a5e6d312e69c6e3e43cd31f6295a70d13e438d33a8799cc975a94b1b8881cc571edf6434f911b569ed2ef35786991779c3443e226994b79c6deac1)
(k 9 15 0x1ff2107fc0cfb2828c95b90bcd6a46443438d256b1769a2440dfe21a8ccbc568695ac85e697030c34ffa084b91933bcd031e6498b2ae542d322e79abe42a5061698f561881c85191193ee4225e5f1b025a5e5e2be972a4af40e430d79889d0481c85fec11552e52545c4bc650d799862329d0af89c3424c8ca854ab969be487a368190330d17a58c712e445671b1424358246e22d3978f90b5294e30d2222ac7b9c8f95c8931ec556723e66b0d0b53093ab9166609f325b09942d67288a24156f9b09822acd388ab62612e609f3652247c9824b8d3449d48da1a24cab30d8e3cd5e45c869565cbcda6a509797855966ff23655972f3b289b2ca5baad12b518634e2e7c89729b1912e49d835579a764211231d571313f4ac60d2d8ec309d2ae4ef31829f92b52e430314a569124b8ad6393a25c895cb4e0b1f10386a4a34c69952c3505ea24a7aacc61830d2e06c12b2d34388dacc971ea6188da85e6c71194354a92b04928a121a4ba4d4a445ead3978a59f70d4d44ba7e608c39aab40ba7d958c7448932bd5a30cfb12681b4d721a6932bca5c0e1aa590860bec9398e3ed27578c797bcc1579da7ea5c649dc958251cff2de3b0312615a9397b4c3c8da4e94a69881ab439a9ea5a86a160b0e0b29))
(br 78
(k 9 15 0x2329716a891354494a91119978d324cc389a843ccc35489f0fb40ccb5aadc1bcfb5bbcd121a6ff15a49a5ef34b879a6ccb22e79abc69996b911932cfa5cb0d4b2105696ca161887658699034d987217f8ad4353d1524b90d284a940d6e979872113d468a925e5e61c65e6c1057c951743453d594d92e57c65e63044951990832a2e26a1618af2e44651d44d428f1428512ec169be43cc79a5d053e9055855a11979ad50544889186ad7c8619e73f0ab44a9479be5221a72f0f645cc355a121ecab7cc4c61c154210556942c322e82b2c699868b93d12f2f7990334cc382c6421c829fcc761be58249d0324ad319655933495a6ff3e4305a71705bb2c9312e60a6c449825712f2f3e66609eaf15e55936a53e64a1f2af34e2ef315a93972294c1818f96386140da6c390c7c508ad2867e1f499ab4a14b8b92bc50a1c7da12424f661c866a2864a05c95e7b798a9c94fb81855a248fa3aad0f6b96980c34956c84a161cfc42469ae64250a5e0a2243ec81996c3868d31334bb2c81996c35cc854a1ff03105295257f8874be2ed31fe46cd34cd0343b2c1ed2e1034ce1aa541536f310581adc4da066591f40ccb3e8478cb45c1465a068756854a1d0550b0d8329)
(k 9 14 0x2ccab113559e6af12f4162229642d30f39aa0a3cc799a7117ab045b921799824bc4dbfda7330f332c90aad5e26c9f2ac4d8cb2053e55c1432d3e4d956a569c5c1fe9725e8b897799ad6610e57a9479a5d9646479c8511111485e71b2224bde70d22227b6590bfc485fec74d8596728ed8469aa682a27111a634cf3b2c8556b507944e1e81865c34ab4b888bcc434b979c84798b981c141ee1a10a6b5c957135791340c5994ac3638f3061a94f3110f26392f2f099a5d0352c8432d56594cb22e895cc15a634cc3186659667a95a22d4a3ec3ed1aa0bcd5e2e4ad116438f24ba95a73d24e4b85494252bcd8e09750af4ad21a6392ea569cbc2bc618f386b1c86c0c5ca1a568b92b52e43606d352c843cd4a3cc4943dbee07531f71d579192244cae45c8610cb218ea5e61a94528a7ced2f4b8929f7534752f30e7ead69c165293)))))))
(br 122
(br 96
(br 123
(k 7 9 0x4cd74b58dc8c8ca46272bd10f3da66370b07b97886ced3e27c7b8890554c2f47d3dcde46d30b3424b511e46d0f1197847ad4a1c459e07b4cabc39a1a8da5c418e68f85b2c818c78fa2213f1985a46c3)
(br 88
(k 7 11 0x18665ccc65abc998977998621679cccaf65cdc07f99c5de70d0c3858952669779b1c2470d658c74356607f4dcdc2b43fcf69642a3c85b1d0d61c3c12ea727a5788cccd092d52e9b798535598ba3c859fe21c9f919fc18e2eaf6594d4d49e98e5707f31ebb4959c6c46d6a31de626d1b09b8cbfc859e6c723631de74d3e9194251b3fc61966c756879ccc32d6b311334d92e48891247413ed7499c261b03)
(k 9 15 0x30c4b5e71b1fe3ceb282c0c0deb54d8ff599861e5054fb4c868ff18f05819118d94b1a72f9c863c0cd346e1225e1170d8187ca552f84bcc236f38492329697bce1ad31174aa1e296f381b0e663cc435870f12f3ce128792f48cf386b4c4262e2d49748d0f8884fc45a60ae3dc4497c25e71b9ea9c296af12e57cdc9a14b82abc5e92b33478268ad30c144b91e7563844cb427298bcc9617ab34e4f34b18e5952d4d4c22cb490991d6475d88cbc4ca2e999252d5332664626c970e6af0a69f658a70b51fe6e9b7988b95e3f92e4d2227959cf63617b251362a5860de9ba9837ace373d08dc8d3646c3ab1d6631d8695186137534089eb0d1e63c161e247414c45ec94969d496a2421a575755ecc44c9e72d449530c7accb541283093aa542047b639314e61a18f2d3a9394dd0d44c16070b266879e60c254c3d86186f312d3cc2e0624679a6c4d952c327da612b0b19610596985870f21e32d3758646d347847d6b057f90321287a06c323212a5294e7b93bcc426ba2069b5e90596c2d8e1e6bd07f2d6467984bc8c8587f91c952b5d24a14f3136836d4e9a217251fe91a1d7a3cd0b96d2ca68f32d53396cbc494b529ccb152264f64fb4e460e63f88925e7d2554eb38b8852a4970fe5ec8c5e9cc1ad525e93ecb07f17a972689915c9f1ecf2b38585aa5c4bacc3689722d6aa714a5e8855ba6c9579cf63701133658568815aa5d0d79865916ff08b82c3606cf)))
(br 132
(k 9 14 0x11b809634d0a5acd1a619632917a4a5670b21e4a455a5c94ace16f71662a69f2de062acb745d9624c49ddc9f0e69990549933659332669347823d8a58d4c9355be4a589932cad949390f635cf636b38587b24e85a36b31264ad1b53a169713349ec2f90b320cea1ed4e3e58a236034b0489f4ad2566d949f24a6170508540a1a2152e7cac5e6af111619e62ac8098ac30ab62b2e6218b2f0c565a361634355c2c9e93d8592f8090d2ad62f34b84bd314f6370b216f70cb0999ec6e1627b1b79c056640c1ef0b4c9334792b4452f42d2ecb08b25e5e22c80962979ba1af367ad48d88d12abd8587ca4c5ab0d1e0f6599f2c30b17c8a1ca4610f7a1a82752c5670b568b32ac4b92b46e52a712e598f92cc4a6829797815a6136cdc268ea30d1e0b0b0bd2d435aa65e46c2ccf7274ac044a94d93a06234ad599277c899c343da3494a66ad4bac5e6c7252929962cd319789714e97c6e222a42858aab11a508c523516a711b8098a7b08d21b2f14b4bd1b294f54e49ca6c6e02977992b25643666f3055c9de62a52f88b15f2d3)
(br 90
(k 9 15 0x88a02ab1562ad670b1118595d4b602f31e646dfe82a2246cf34144f6371153855c6c56843c8d9679c3448e7305054cf63711628cb246f3055c8cff6590579cb4919e625aff25b23a582b8574393f2313e4d89944bfc46bce7b1b80b4c46d05889054455627234e7aab2dd4e116c311b98a22ab24612e55cc60acb6291b24a0d32acaf3d4b637230157232bc6e7b111870580891c6c4cd3d4451e5bb0c55a661fd860c71b91b2d6246c2228da2662730bd8dc8c2253139b2c139444f2890f331398224f27391aac1e5125752d47a4631c37aac8f52b0c8da0a1968d9bcf2b385c3c4c59e25a890449e59731858b73ce0224685c6c404cf4aadc224cf85b2c8f98a67a168c889a0a02f3ac91b18a67bfc24741568ad166998d96f0b2168c90ba0846c94a0cb602f3a590b33c8688b32d9e20617390a7314cf5b85292ecf31597318284dadc294978ca1af307946d3657b2d630310d42c8b6195a42c4050a43c9ea1e9d9325750b0191aac91a16b38d9030d39da36ab202cf09798902464cf4793b12d98cad57051691572da088da5cab23e630b658658292a6ac51f2355c9c48d5659c6c69a162168f65869cec43d1f235584f53b91aac4f956b38dd7622f7)
(k 9 13 0x42cf325221a9185c1446d669183e9ec93858919f5566589348c5992682c2c48a1eab42bdc8591e236a72370b79856a5e2b60b0b10b5990b0fb1b55bdd0ac70f35391a0f386905444f39ea9c55bdcfa46d0d3cc79a0aaf62897a0a9313ec519626622f75e92f21f3d21ec511d445055684898f112470f55bdd0ad303da661642d017990b4a60a2468592355c6ca9842d049185b2dee42c5590b404f759c6c2ce162aca521602f30a09e6162ac50b0deead6393d4bd0531482bdc276cb1ff1b59891c9482bcd1b55c041e73d4bc92c163e7b98a9169cb4272952c6161e6ab2025894eb38d8f34450f2468d9e646e2221d3d87a9c8d8ad25af3266cb86a1e88b144a9118782664688cf6363fc79891cf6368723679a565b01698859872914e30d8b314043ce3e08d598daa794a028703fa6475858a5c7d0b9c92d25a9308da58ad91a9e523ce02952c6062530b0b3458b385ab442d662cd2355c6c80a1e4066643d5614b336186f2cd194a42575d4c8ab61cc616cb1266996610b0ba792361849c2c63b4c49d0f49b2cc30d39da3623e46abaec45eea9))))
(br 130
(br 96
(br 129
(k 8 15 0x20e329d14e84ab44e4a30d09b1f6b73d86b6185754b0d0c34a9064da74ad588136a58695ab110d528651b50f12ac75e90f31d3a1b55a7b0da568991f62d8d64acf66d4eb0d4f2904dbfd6a6190d2b56218e6d1fe63af50d0f619d36ad5385b1ac15a6d619ec4953e61b2c3ccb75aa122dc7b9295f61a6d3b1f14e13a2de1a274b794bed062b4a9a1ab513a9f6592d1b529262928a72848927e329d43516cf12984863a543d9963eccb61a766213ac309d6199c5e95a30d3a7b32e3227cc31217d9862b49ca74a27b186cb86bdc29c5aa257a14f41b3d3a252bd1064da764a19e44af40f6459b4c7ae89ba987b22c8367a76324a461a4b391259cac21175794c255a2772929e13ab73ce973128e4969f390f344cb61b0b)
(k 9 15 0x2c4fb0ad948b53ee02f309d508a18f84a92d5293b4b80b0c59886a335d3ede61434b61c2c6188693a639ec4fb2d622c4bd09f30eae63a744fad60227e3e16a56c451f53865c5c4e94a14efb30d5b2919701276a58c327e4e4bc7e421314ec7c92966296c31fe4e91e9f5ac065ad3096b1c94a2231e3e47e7aa71a634cc736ac52a28449d2a4a5423cd8ea709750b3d7a23ec70f34b8f311f4f9e6cb196c3938c33cd8e9508599ef34b81ed4ef332cc3938c363a853a2264f5e685a5c32d2e3f91727162d323e4e616c714e27af34b8c33cd8e12eb169d7c538cb2cc4793ac319e7314e8b938799f72947c2f52d466730b638a7699b44a5e61ec599e67f08bab88fa59d616af56c2423e434fe21a639ed4f235986340494c8d962c50129c9294f23203176991132ca70952b62229d421fc3fa75972924e32e970119615ac724ea5a74f652d371f618a5c94cb0ad4f5024e6522b58eb315a4e8852748f9eb0e170f04ea854e4ec9ba1b114f95e1ecc717aa72d4273194a57b0b5982f65e29e768712e599ec4ee024ed4e16d6a8493b4bdf69f69852a128f2cc97a1216669cbd6a870e67d84acf44bab61223cdf0b0835a909106b547b3d9614f3d27a4a4daa510e3fa52ad0fb32c43ca55a73142297014a88756b1c65c348f87321c831ed4265a7586f7))
(br 90
(k 9 14 0x808b385a642ce16ad085808b329616f314e588ab30c88bcd8a18aab16262b0c5898acb98863c2d6612f62b2c9791158bcc6593d79c2d2e3cc7988f65c9c44626658ad465e69767c2488849e8ecb5889921256e42ad24684bcc398ad156899c8ab15626a8f4fd6e4f1124214795a4eab9893949e46cb628f313f114b492a5e568ab6587d2e455c9de721167098f8cb0f38f88f0e642c44cb3ce472d09f888ab659e72780b4c26258c4c5895b628b1809118fc8d5644488aada6445011112dd371f61923156d3262918b712eabadb146987f61c0425d5661c7d96294b315750d5661ab41ce6291adc1fd861fd6622444acc4e479a1cc4e6cb85c3c7993e1131d5b89f0d64190d4dbcc4dadc43536cb58813b6545962f3116b714a4e8b94bb2d9e2dcf308693b2179a6c4e962136c354e624c4cf8489d33c4dac47f9724eb0e42cb8f8b32b49b8cf4e61ab709ca75622e50d909091e4992949b19e9716e9d98b2c19f259c8cf8c8c71164bae49dc3642f385c0c598429ac8b61840c245998630e87215689d88f4fb4c2ba8f419a6fb1162649f7db0c479f625b5323e46ab889211a652d6620cb34bcbd0b1274c5214a943287034b88ca0d1ecf03f94345a64a55c88b4eb0c224a9a16a533d06619664ac4c6561de4f5311252ceda64baad96f7)
(br 105
(k 9 15 0x40d62f30b94c9eebd0264f39e8f6b93e857a3c579ee1a11e9f5eb1424d5a1570f9e90f27b1d132bd111ab98e878619f6b18eab5ee850ad3cc8ea468bb2d0f1e643d1765cc415f273da458a0f6f332c3da3aad0b93da46521f43dc0c31d031870f3dab498a461ee1ecb588bd2463ecf61f67b58ab42c5314990f55b2dee9d09ec45ee32c53d56f315e55c96023149295327e2ecb1868fbcc4788fa1e91a654f26291c959629e929a4f912534abcc379c053a2f45eb1462c94619ee14b1762c4430e3e2bd8af348cb424d1f3de1a5c91225e2be76fb628c511f3da7462c446285cced4b172978f863a9425d3ab949cbd320c33686d4caaca70dab110d9487b2c444b0e3ea511f619f64051f928b92bcc32e88f95e47d727b23ec34ca75e61feb12522adee2e50d112af58a944b95e559622acdac511d27d328b87b2964a2467b0c5a3a3e9f57880c5c4f9261ef3b3dbec51d4b2558897a1c22e9e7d9ec25c9225c7b4ca4d729d6582ad8b470a77dca440c639574b9292f8bc7c5598630c9f7dbdca7a2e0fb9dbdd1f868c547dfe52c49d3c5395e4bd26fb949b47989f206c3448f332e4628e4ed23949ef4f14b4fe3f252b60fb3b7bbecf619697ca465a5ef74ba755b2101b556cb7b88f3cd4e4f46d01fea67fcf50acb58898ca465a22f75e823cea9ebdc24cda42ac425697a4e524be3e485ee4f51f58a5c5593e21442a7c9b25d62b3568bd1626d12b8888faad9632c3fc9336a42ad97a5c798ab2e4b165be58b09)
(br 99
(k 8 15 0x425270b2168490b7bacc5390107785c854a0f6b94eb0c8f92117b09538bd04d2f47598cb459c245992d0c30d52c861642c1674b85c860214a3daac53b0d3a25b0b1863e6170947c947ba42156589b61212355bdd0196815e7bc0cf70d1868090330def2d5292f1f6819ed7b110b185861c2d034e8ab2cc2ac7b2853ac37b844586f712761a765a40c818b385c948590b3dd033dbec53a3e3edee4e52f85891a167da92f7428f91ee8f9ed3ac39083dbec55c4d031668f9037bb0c3e4b39cc2e12ad12d276522f49d4b6161670b404a72c42c486b0e52174a5a76a3c361615f0d12f2d1f68580a941e56224b3b5248585ab457857932b92b448d5b4ecfb3b95b0d9485d1f7238083ecf73b0f6295574785a764208cce4f69d2b43d94e588971727b4e8b156ca49787cd5e6e2f456be4b3a3c2e12f3)
(k 9 13 0x93859f645b0c12167bed2642c9348d56126558f7391438488b9ca84a19437dc8586ad073a1a064bd3942497c850e1725691f092068b67822d4a257214b895c859eb92c44869a3ed9ead498fb2023e95a9310f24297859cd5624e4aac490a244a97255cc448516a561b2c798a7b162207b48b146287b1270f4e8b1050c953a3ed8a7b48ca49194f36859c961e3ccb748c2e7221aa7086c44f65b852a2d96c509d495e71f1965b89d2c5e615b232ddf72918a32cf34e82968ef332e1a172cba78a592c2e42126599f7390b385829527437dc8422c32a1a7b8181ee7691c85f71113a96a424849913b90bed56cb7b8f92cd190b38890b79ae40fba69ec89be56e3dd1f25d960b9286527b0daa392594ac50b1425cbe5e69d1e63cc9f966939489b2cccb8f87da7dee2a6a59fd0f4844f5394089d50a42f985ab427d962b4ab206b70b948a8e1f69194893d84ab1632936bce7e42cad1f689adccb25651e4ef37cb1612af)))))
(br 124
(k 9 13 0x99bcc2227d92af48992713b3379817a798f74b3ac9616ad1119e89ec45258584e526a5a66b77d9531174fccd9650456cd499c94888ab58cf5e6c5096b0c5899ecb9995e0cb9995f2543d7a49cf315f13095799f62c59733080a3e955991f61891a2eb165c3e1ac115610ec13cca58683cd0b92c257a24226d3afb3cc26d3ac304ea13135594b44d2161c7c23e99c96422ae12b108996325848429d4b11567da76430b56b1c315564850989909121424a99eb1422e5b0d858c5618a92f445a12b3212429230a184c4d3aab10a22c899ed0b0a1898c529aac9aa43434e862a1a8b54b0d5a07b61c358219e52aa4479564ce3abd156908ab8490f2731148461c7552c510b095314a5618752f52667ccd5223e95295830d65bdc2c4f788921156f76584ea0288a3c80a12f3054cce1280899aa52d295eecb043cce4a162772667bb2d2a4cc65bdd4ac1868a121af30a52561ac10cb3cc4392b2596821cfa21e4a4acb5830118243d112671d2670d42596f75e8f332d0f222799117b87ba7a851522473d55b2e1f391111618e8a99ec5cb924a8baac54bfd97210a19584690b352571d0a94789f2ac8f43c55d5d0b3d8890d079222855595e2bc931568558cf5e64dc434cb2f4acf70a92c61b3307926285558855c842a7c2e50a935889f3fc49c5c24c8f95aad533d65c258ad3)
(br 90
(br 150
(k 8 13 0x10342c34cc342d825ba24426163fd0b6085ea1cd33fd9653c113413cc2c559a6ff8d8a50894651a67c0c4ab4c9399f0979d2c79859c8c52c2cf35e8a0bcd0b84815ea6ab32cc31361cd5665c8c55845a14a91327315339aacf30b87843c6c12a858d91b48d96ff0cb9195d8d91b35c444fd23304fa84bcda73d23632c65b4e4618e31cf34313a5c89963d5e164ed0b18685b04b709969c6c69b2dfe31c3e912d3136ff0c7abc2c69a06c379c849389b4b8e627e67bcc79c9c11e752744191ecf79a5e122cc4cb0c858a925cd645bcd8f2f186246b3085a98299128511ebd91aae360add055754e36b330c9d98623d3ed30b0a3e4610b538daae2223d1b11e8db3cab19e265861a73b55c4596f7)
(k 9 16 0x88867c25e61eeab1ee972469d6586099679c0c888c14ac3c2ae2265bdc6099645c9579c257b351666086593a32c699f4a59e820923439374b0d33e94b3d5eda46796622e85d2d8298891b4c32e2e32e16c1acd76361972330c4297b0b0cb9191730d0b59d761e2f49d10b1e71b468952169b5eda42564623679a6d661968dc8c234f30b6095967d76062cc7fb04304fa2bccb52cf440d823cccb1e70352a764221440c954c8730e6819ad7b0b08d2f43ccf6164f4bd79acc8d93d859e681b3e132510b90a120f30b818f788885b1d0997888aac52a6c8889b8190b57aae5eace362132522e858d35ec6c34def114790f09fa4a9b91a23035b82c6b2d34844b84ba552f5ec248f94b2d3412c64619e52d3c9b9289990c0de628258c8c5289aa83233b890c8d370302a67a8f26e4659b4c9a89925e8233c679cc9797c244ee3693bdd9648c79d1c52cec9ba772514b91a1e8d8b1939ef4912342d7a65853e372381cc40facb48d0b8d852c6de73d2427f91b48616236732768d997278b8c722c63a367349c65a5e5f7d24e49457563318186598669cc5ef110f348e0687a133560c3426cb324242aae3632c2156232c55a167b1b09b16691a659721699252dc5999e22eb35792f2557b1b127678ab33d2ecb8492333c58c449089b277214cc6c4c99e58b2c2c49dc85122768da2d9eb7818c300b7615751eab91923699f681c4467966214b32772355c6c1a73b46d5640d1b67b2def1d))
(br 98
(k 7 10 0xa533d1119f1b3cc14ac342d2314f4bb3e42cb091adc8587dd344b93b6191b2e42162f32169784abc25aa9618cf2ae362acc3888cf30c30d3a11e81b3d531d65bdc91a36798f78ea4a46c2ade695222f79691b0589b69ef325e120f64bc6c3fe624b89d0fa9f266971529991b2e42d3)
(br 94
(k 8 15 0x8d996f708d9e74b4bd8e236850a93ec9421e8510aff8da2213b2392a1c2763679a55a6206215a71104750b5348d571b0932ad3a126a554b2def2d24a494cb10b1b3cc6587fa2e858d9e6d309779cbcd624ad331d0e0ff45d0b1b3cc79b1d2a19ecb7bc244b98e1ec738d93331c4ce5b1b099c2e1213a34d5211e3ec2d2339c944cd2ea524a5ba16373d35892c6c24a7f266978db2c46c87c94c791a2303088a165a2672345e6a26cb331c9f92b4d0e1cc39c250f0c739bec25d2d8dbcc85896a7a929ce3642e1eb314e31d065991b25a8da4b0b09d92d6537031173fd6622e7da748d9fd3ed34a8698cf65cd5eec1)
(k 9 15 0x9d65c840993e90642916cb90aa432d1b4291b09740cdacb4e855c451b15699b2d5215659c6c46c652ad522acc34eb2e42f720626cab8d87d9562cca7aad331b90b1c46cf3558995996e46c36bccb7908fb40d1b2dc81bce1204bac47b9087340c9784bcda640c679a685d5c7bc4463cbc559371b15669a3c4b612186771944ba6e064c53f5353b0b13ba5da6f32dd5207b599a73d194891529b0972d91219ea925d371f043a6d5229ce64b839bedef111a6798cf34c97b0c90a7645bcd525b9dc5994e42eae25c8b30c9b2cc44936a73d86792153c8c53e630b8d88b5b8c326c44accb70da4bac44da9de703608f33dc819e6c7091a169965925265e64bc9292e81bcd8f21085b1e5e2ce36264c77988b26c99986f765890b2cf322265bdc9791e8d8c3495e6c796aa41e74b1173d43cf730848d8e87a6c3cd5e45b2c45b0d524cccb3cd2e0f648d96799dc3cd066192145d3ca589722e429b81b054a31cd313615f2369c6c42cc363a0631e5e2ae3699206b724a58921242af1532d6387da4a5353b2ec845595e61cb5a607ba5a3692c2457cb4aca46186995283d9de9b2181bcc7989b19413321919094869aaf819ee53535121559632569b2c484b1659218192d186699371f05bbecf3a6c0d2a254b110e40d628d1a6242d38f858aa59681d364a40c658c326ccb81ac66a25ac304b9169b8dbcc4592ecb10b3ce430352b053b0d))))))))
(br 122
(br 96
(br 130
(br 132
(k 8 14 0x206659a620e16bd146cf18a7b99e3dd86102b118a58adc7bb0e0651c4f52e51a4ecf24ec5798419574da045895e12e57a0cf340dae173705acf5863dd9630da651cb7176c324a9595393b3e060b56796e2dd7a7325a368bb5ea0c5e858cde4b0321ec385a3c3dd0e4f98611f87976c39595307b8f8b11ee8eb716b27d165d9963d8bb32ea6cf26e9586f2de3ec3818c33dd0325c5b8b330cde3dc37c3d064b9344d44196e1b4df25818aba96c387a3ca18831166f4895387aee1651c4bc2c4fd9f2128f2779a74859e60f70b216f35e92b3dc4590e47c2d86c7)
(k 9 13 0xb558bcc44656c31390f94c9870191844b0c14b4b2edfe998f89d27c4e825d32ff62976a50ffa59238092b5db0e42314bd14e63bcc7ca3e08b2d67665a760224251be58a9f93b4c32c48e02d32ed7a45c86997235896e4dcc7125b4a5b0127aa08b796be49a8b343a465bce61629695a9c86aec95931486965dc7c23cc7276965dc049c969565313e5394e94b4e58f0b61c3c23290cbd962764610631d67198593912524a87ce616b3232bb111465399793985b2c92939979252d5539187b133394fb4d7a32c20e16bb0a323d96b5679594bc4ed0c4e89d9c89ccde330b2724c49fc6521297394ec8d86f70ff9685a98630c67a0d2b2dac85d99e62cb467a16bd14e20d9e2958a4b5130db4842d0236a748fa16bd43442d7a86da45d8ff2763e23c9d436172d4c86192b50d9e9d1861d59e629627916e4359e618cf47de6a1a2425b1f7f85bd5c8fbce1a1ecb10d63dc7cf72ed3a9990861aeca717a4356f470cb918cba99fe49e1acf186f725631c5bcde4a4de470b9c8b710628ac441a722d48ba3b3c5b9625d95d1770d2f49d4c86393a5ea84b75385b1ac9b5a8429124e9045196a90a65871f0f627e9bc95624ad3e0de9d12b65ad59e1473f2730d31c659473761bdc4356a63aae0c329d8ebd26b0db483688b2453a2c58f3516214a6d30cdeba28e9d9cc2e3303))
(br 105
(k 9 16 0x11522b2f0fa4c95391bdc979232a71b8089ccbc4daa7237ba1c8aa0226c6523c47cedee9f1214566e8684e5ee8acdd0d4d91518ea72ee56c323e23e51a43014ca224645054688c544a899504506771190aec22b413c9524c9419089988b154a4548fa2a46e025d88faed874b03f5129b8f899ce5118acbd7aff14690a1247dfa404c542428d8ab513d8da9e222728ca7484a32a70226435b8f8c795c45862230111151b1462862a7b093f54e29c9f13ea34047eb144fcf6231b202222a362bfc35a0246dfa13d469d4c8169aca7afd538565faa762c6d0d454618a99994b40d0d53a2b210c328d154ceb246d214cc8d92fa6c554f1909ec6d4e62c454a1425ace4fd2724ce329d2824be660d72f255361e4a0a553f1508aa369f4ac057af318a4e84665e873cc86a9cbb21ac506598c1f66e8689b28d3a65a1e460eb2f48d337f93328c518a397c3429e5ec779c554a09565c8d2b26e7fc040f248d0e5292b3386a9c485154266e7f899a1ca386b14869333cca38aa753e08f919fe0d64a90f334ec549188f3fe669392387c04bb5e90f10f2470d99a56a70bd3cd4a2547d519234ad4e11f233cca34ec541fea32748f9192387c0421e8f95aed86f9)
(br 90
(br 136
(k 8 12 0x9e923ae90131440a9e7248e2ab721a3dc43835a1d2f2f27e36b31ee8d8bd878f743c91a1f1b59c2c10e894045753d8da1f0b0b385bdd7a455272369b2bca358851ac410b41a5ca39bbdd9ecb067a5dfa9388cc7e1a27f217f8b16389c98a4fe2b2305ea7e028584fa8d8b374844e6022ca85a64bd4489f28d8a14e9f91cf44b8a6cdc4b9033d51ac636f319e26ef348d464ac8ac2d8e087638aba9aa4c566f0b26f237b92b0864594d63c2e1ec3)
(k 9 16 0x10b2167bb0c4361662bcc18b0385887a070b3dd861eec30a342e12cb08b28dff0367d3422b0f4e840e46c3146818a38bb2d9e2429b30ccb0cb67a8dfe33c819417fa6c232f767b2c63a1e33e06265197bb0e1646d151018d98e22a819a53b2111567853c6cc713761a169dacc65e6a513a868d610224e8f13c4ec5646a3659192af410ee2da36a323650606cb7f93d0fa8f0592567b1b081ade924aa741f51e7fa1b4107d47919426362a71986d34455034d891c5416d0e67c0c86d048da1e84a2a4950f81d351ecb85851c0c2b240c547f9988a915a6a6c4d93351b2e1f1714181bfc21c8f8189d435ee4f54d8798f0b6181f4576469b8dcf416f5da09374ee9a5654d8d85192e4197c95ade2b192367f8836391b9e9191324ee07594e8cb2064b92d3d0be5ba8e1b2121a21c86a0c12e51cde9a43682812492b207371471b5bc25e6b120625c4bc0d9622a1fc7380c6c7e847d2e1211547a6e1ec304dac61ecb8b939464b1236b3099a6e2a23e06c3097963018d8cf81b2dfe149113698dcf4a098e5269608fa592e52ce6995a60648c4c9674b8d8c72931587cc423e9a58a1e09ba5c0c35a5c738d8535624b33e2a524599374d22b417bc649e8b723cc32ce9616e30d1f4b8192f11e23d0e59d2e3611e872ccc3236a9cf61f39137399065b840a5c31d8659a1c6b10243d3a83b593730cb7137819868147c261648c2643796e898dcf4868a5ab297c0636237230b31cc834a8b7358af29ca13cd2e2b3914e4cc40c54c746c35c9e5e277030972fc5563191373e89740837a6e9b081a68b1a0a5c9226c83282955091b5bc25e6bd))
(br 80
(k 9 13 0x36a431b0b38d83a94e62c6d46254a35dadc9bb3c9b8c743ccf3dcbb56895b1cbac3062a8e365d8bb8590b2ec80a167bcdd864dd9e12d8099e62a8c8098afd23e8598a484fd88c6de64b42ee8203b8fa8e9b0323e5d98afd7fa64679337b833d16ff81848606ff5d84654e29cc5459214dc6c4d8cf45bfc8cb1de6067c85ff0320690a2c90aecf711e4d916c761a9431c7986f175865ba74146c579a173784861cdc619335d899b0d46ff1e661b1c3cd9e484c7246a361a762a0b34eadc2026d2b51e6382ed0ba1cb45d90f3510f394eb0e1ef914e679398590f5d95911ef95062a11f3340c2174b8dacc16c8f1f285a761e42d8ec343833e6e8d9ec8dacc2761e63b0c6187b4ea36bb4a826f09799669711522b0b61b1c4b839a470b0978cccd3611153a171959c6e5e2465d987110618f70f9aa2252d474442249d4d87b5dcd6321868cd1c5d8c387cd48ca6f1148e720f639a6533a0c2deebd)
(br 75
(k 9 15 0xcb46c658b38dcbc9f23665c8c8d89921c2131b599be1e4ec870debb18eb38c89cc0cf7169a7c6c59d973314e4c88384933294b343c3c8798e264b11ee9f14a87b48a7bde23195ec2c099a1c9f2f62acb918b110d99a7c32d4a8713391af5090b13790f0f85be413622e4303242bb13312d62a663646d335da8d4a2ed7a236b328c2cca3538a34cc6562ff222435f2266f94e8a707b538ff80a167d23e8587b539f29d4c863c2c4b6169921612d9793e9d90891c6d3731c9d808c72b30b13e9d8c84b58e26d3b157cccc293214cd3627b213d9f24848d98e26e672f8ca9d4a09580a671b2822732f27d411523e93af999c548589921709202a706b4dcce5f195e91b1fe4f5018da9c35a2a8d921404f94dccc4e8ff0c69dc6ca5a569db1d4e4bd0110263c2e120c72594a31d7a4ea0c4093a9b99c6562f31462750d3fc99c2d4a22a32d4737434ff7c8cb1ee2c4a52f4bb1eecb99c2c8690b2c5ff0313b5349d9392b1633b81858c24859f258a7458bfe96216a510d97af4acac4f999bce324ec2c6669b2964da8c4c90d99b2e46cf)
(k 9 15 0x9d84ca4ab165c0c588bb5e8bd30dfb1744413665947238abe427cc32dcbd2944c94aa3808a514aa36783ec0d622f45794b81946a7146cf2661333ec55464ee06b186897a947cc9c294f6277594f9630307b529627ca8d3a13b53af432e669dac58ef317633c67a94b12f66609d5dac61209ea513233d4a5ed2c5e93a578bd338479f42af334ed3567a74b648ac6064349d09e534cea508f204fa2665f8685dcd53ab102da6a5da75624d5332446d52b3def0b23665899c348f2a6835d8bb20cb78888696ebb0c52ecbd21ab18bb2df24dcc7010d1e7d2b53631c9959ac423d7610f1b59af49b92a438a52556e079a9a048f2743c88f2ec79a9cf57a22a9b1368aaa6810fa32d7a8f15355d3627a929bd769d58a0e160a55652a32d63334442c45da3ccb99be458a9686c8c5955998898da66a9684a9eea9067b58674e91eb11623f91545a966f0b1017c9012ee224f488ac4f740852c550129a528a58094d58be5110b1294814d9162c51f0b9b81d447af682ac84b1129cc469b0b639e5870f))))))
(br 98
(br 124
(k 8 12 0x1111624ad56cb04f9572782bcc28e122b6421474332e0a2874132c84c1521050b0e66a387aec454559622ae230985855c244ed5685c3d9615682c25e6c7079c1455a8c51c3e723fc2ae4697a8c9ec445594a4c8ff27cab07f9be3a3ea6552cb90855c8d2f18623c61a8d5630e571117a558bd2ad52cb15e4f94e558a75193d28e4e95865916a918ea15065ef38a8cb18611e549333d55c442857b2f25618ebd27aab93bce12d3)
(br 132
(k 8 14 0xcb21ebb1128ab0c2dcb50b195aad960bb509152ec8aa8d6ab721eab8d82ee56b52570f6188da1cf710e8dcbc8a92927a8f44b0da71116a2ec4ca22b56183dd43370874ba630f5e855abc44556b50bd498b52ad96c758c2c4a546444a3162c79b88da4ea3162af1274dd62c75588691a89086d062ab113d44a2b115a89ac6d1109ac6d324f6225ecc4888a15ec55a6f316e2dcf308b61cfd4234c5b8915eaecc7186818c779cfcf609fc45865bad4af0c32dd7669ca4798d32ecbd98a3c5b921619e69d1214456a699762ecd398aad124bc568b565c2d2f05105518659e7050f39bc456acf)
(k 9 14 0x48e371d11b5197655996264cb69a9434e521d497a644c94aa314afd16acb8eb0c9198e40d1b21e31e0a1fea30fe3fd46995ab2e42b118697855b0dee3dc43d86d34c8c73dc12e995eb4d2230c25d562acc350aecc734e4215679b1c63887b0d7629c519e648656c369a862a1ee0f64b90b1b51aac5583de76975e98646c87236a379b4c518f75d9e66183dd7a79a64c369a85fa176b733c103154851234e72c322a0ab46cc7a4c541572346d472144ac4559862ae4215a896992746d0d1236199f217b8ab16ebb30cd314622d9ef37ea656a3f461bdc61a843f5e661ad42ad87230ab7b8ab588459ef372ad870f04550ef35a8ab43c959e651c5455a572161b4d5311176295e6679055b869bdd055e879b4c3ceb2790f345986908a5946f31a6c37eca4678fd0a369a35e60da46a8cf71e6fd8885b9870f3de0a21d051565d986f75ece54223665bdcc715e3cd8f151565199e3ce2a4b903454479e651c74f2b55884baac91b0c1e68dc8e3b0308ba8e1e1572d82a42bb055b2e0a484bb2469d22291ad58623a88ad59ef71e655a42082a457b39484f62f41e642ff4bb4c518d35e8a540cd361855a8cd379879ad59efd4c80cb52cb58e1331b69bfc23d56659a6bd0a596a1e2d5232953234cff445232954643d96c314b31d562c56a2226d69bcd5301)))
(br 132
(k 9 16 0x4d9867baa424e1642c85a3d8612549906b179b1c42cb642c93bcd227e895c44b716e42e22913f5761970b24ef363825e16f70b71268f85abc619f23de162c5e6c79baac7e96e282bb6588a9cc9eace3619e1634d33e6f2513792a369912e40a82cb07381976b78592727b2b1128ac2c20e162c50b33cf7658f761cde2213a5356297088ac69a444b79ea243992f4bb3c8092758881cac55c9d122c4a112e55c9c4352e32d8f2f8ad040ce4cacc50c54894a89128444d04f219e811565992e67a4423c97248ab2a4995664b013594d08d9751e55c541fd1ecf25d634b79ad4579762ed2546cb70b38d84bb2cc324d8f2f0bb31d9626297d345dcd6362d4af0f6c72ee4ab119e26f254c9254d54d568ab12240a5d96f78590b1434d50446c2ea5d6a42c50953011422a4d71563cbca692b4944192f33579255a94d08f8ac958eb179c645d8891773d3dcb15589ecad8613d5baec8fa22c332df246ccb0b165ccc8d99701111958fd196f9999532c4b38daee2e23c24cb3889e444526b11660c358d3446e9b11478952c5965bad430c9358b1c29b19658b392a22f716e50d5611e3dd0d8e14258ab4478f7112dea6444952c636bb85c3c10f85acd322c59630c40c2c81a3c81adc4b8977b8cf58b2c19f2581947196cf93bcd6a16f031665696f0b25651e4e85bcd5e2441fc9194957431564c891216f916a5090348b3d1f251420e74b4ad030a5c2e534348adc9489755c442a70b4c88f27562cb5d8c340c3e55b0b0f958b2c1f34785bcd8f0512f8f9764be2a8d855a5ead0893dcbba9849cbe529982849a845da648ac4497b2df2185314448125ea918e1fd2a13f1b2acf2a1055c9d1b4ac05e6d3)
(br 126
(k 7 12 0xab22af330c81986870a7989872f3dc46cd32edfe8b9e6186ff22af33c8f346c24d86d3979eea12366993743d2a46c2d4c38fa2ad39782cd6b1b1294cb4def1105ac6c26636d38891b8b8ab1e645e8246d17a5ad4266362ed1b8bc3c47cacc6de6d34a80d6b54658ef31671b97843d962d45aaae3669c45ef01)
(br 138
(k 9 14 0xcb15a65a36ab196579ef2308d8d996979252b4b74bc2ac939295a65bde164c48d9a72f7991b1a6f32362dd1b5a98e69a1c69cbc2b616f7508ff16a4e9ee29cb557c2c999ff1b0ff5dab4618f7548ff5d98e48cff5ab2c9995e283255a9334ad1b05ad1d1e9d63bcd631909385923558932ac87b2c87b0d5224b57244619530f5d8f329c19cf750b0d8e2ec8946c793dc5599628661a3d7648cc31ee8db2cf344ac415661ac61e5da3648deea95a86396b2f156f71e64fa5e10f2f156bb3dd6a61aa5a71118e8d889698ff07baac44952d391c445d9563fda71b478bb40d6e21d2f3dc4bd8e0ab5ac8c91bfda64bdee892463fda6979eea918e4e91748d19548ff3dc7fa471b0b238a756ab1658b12a44e91d8dad452c52e4eb14bd6a4be32c7139033ce56a894ab4de70106f488cb12b9288f32e66b18c83cc450d878c312518649ccd6224e5f0b32c97bcd8e247012845586b1fd1e95c44a0a664953354b2c49d2b13b333c87f4cd2a43450a7454942c797bcda6f9)
(k 9 14 0x1031e6c7186d324a6193265bdc87be4828a13ce064650f4158e0c34abccf9415a621e997bc0482846e027ca224060b0f5d90b3cd112162ade682c04f96384cc4488a1ef90993e5114392a26455bcd0f82c05a64150b0b348e0b0129e42c87aecd34cc45ee9112f2c63223701445a611f111a68722218ef965ac61e16250c2d0113b878ab918ab43cc769c45ee061a1e46216798cc0c2acc38890f0f222979113c8f94450ed305598723859192ac559270f34d230ab9b9a68789b2ae46c388bde72a914d1033944882a165b833e0a9d79c0c5db4c79a171b5084da8497a369932dee49487b2cf32471b0797999632dee42e376958885a7a47d631b0b78f88d9533d858c331cab0ab91c6d630f0d332c58aae4e48e3631c918a922455c8da68f0b32ae471baebde22444f322e91a1642d6e2c59631cab88c3c91867c8d325b90b13b236591d465e70311e11f238891133d96f70d34ca322a6621eea91ee6586b69a6646196a92652e0ac9850e995990b4744c53b879a621cf72c6471144c6c6586b225e642cb732c8cbce061a7112224ce3acb7b87b963192465b8ab34d0e589eea902c6765bcc51d3889da46f788a2637691fe85a5e7981131b4abcc27a8943c45a612af3296a0c2e0659448d1e5ba1c61a162acb38d9a646d2b11878f327c85885a3e470f82ce602b5))))))
(br 124
(br 96
(br 126
(k 9 17 0x1febb21a659e6cf092ccc51c7d8629425666b725647d464ae42c35d87f93308390a9699a958a7bb2c4458af39ba846788d2f57613367b2c95b0c4ba524cc50a8c974ebcc32d9e2a6c333d76226bb7fd54ea13a679ef1317a27499bdd42c313367b2c3a96e3dd7a30c89af5063fc89b3cb746aee4a30c99bccaf07514b3de52a68ff3a8ba9d61a846791acb2b2266799bc41b0d22bd8a850b0c4b97a15e832929ea5d4ef332c659135092e44d06bb52c648b96e0df270b7a5894a845293ab937aed86424c313e61cac678cf5dc5d9616c4e98e83062cf5194e8c36384bcf5725d0a3a5a7e26232106c38a8b930e3e9d12f6391925c959be4ea717a32d2a21297568cb5cb3c4ae2a13ea193a3ec579c140bb52b2e2e44c8983ba8c1dca6aaaa7a0e1a9599aed6e2e44cd064a51f26b3350a744da56a726a94854b2e66f711343495418a4a6a9d0f6b94a542bb61c3c4458a12af729c99a2a9d25e99a56c54f85da84999722e4955d92517499bfc89cd5429d618f72ed150a794a2a4edef0d2c229cbb4b69e30c37986bb95ae424a6120abb9db147fa2e798948f38aa2c10f155ccad4e4ec9f30c7b7b87b21e89a2e8b11647cad8a30d170fe3dae44664289bfd76a110f2971704f90f3d8bccc4bcad8a099c84df175db2d4a1424aa6d2b1868b88ca5e665246929492d662a9d12f8689930e321372f13a9ba5e9da7cc392bdc8690d8b847cac4accd86435254651324a957faed7ad3)
(br 138
(br 94
(k 9 16 0x37a3c599768d16679a5c618f34b95e14f2b187133fd765b109859e64ad0b3cc599973750850a0283828b315a286b33cccb3ea5c599963dd36a120caf918294e2294fa530529c47d286469b1432b699fc1f64658d06136a5c8c1f5ef0b5984252f0d7992333c8cbdd964251743489bfc959bd760ad379070509d7b88f5da85861e68592967a5c79abc869febb7da446590b14a4ebccff09b7990d65c8d2e11ecb10e9b2ed4225c9d1e69b30ccb15947891296524be1abb8c8f319e971e65babc798b757a6c23d9e12b294356e535febb08f678f333d2ecb7d83cd2e4f83fbcd370d0a62c492aab2f4dbfc1bc874d89b97823495378fe9b79a7424f47564a56189b9184347d97a6dfe8f09b27ca58692347b2da73311330d5a8c9194dd1e26d3d18691c048594d61c653a14a23c89a0ca59bed6c31f665c5d2386c3c5393a4954a38850bcc5493a25cfa50b4c58beccba78f330d0b162cb0479f562fb8c8971f650b0c3fb2d5a42c7dc8c0c23ea1e464bdfed3091a1c8f50b0d36c7)
(br 82
(k 9 15 0xc30c3878ff5d98efb256d33cc618c3434ff5d89779c7c6983e95b217d8fb34cea17651becd38b8c77991717620d870520af38f845df6619773d1a72f1a64a5177da8c80c144e899a5cd31fca38698ef3969a44191320a9b2c24ea1a837d88bc34416168bae418df6ff5d89695b0515a7921a836183f92f0d11a4bae4415192b516c7798a4972f31727f43c1e749a7a324db1da68507b6998634cc326c698a7799868b11a96aec6193645cad4b576579487f1a68d186ad478c324299a26bb16126cfed37f8d310ac30fe8b0319fd1abb5c84151ec30876998644c5d21de68b0fe9b63a8423d0d4185bbed462dd0d5d83ec64ad2321067f28d337dc343d9163ed1350b1de6af0c3878c37b91743da612e8799862a7c62a66875189721c4b632833145fc45df4de43ccc62db42bc8b99a1e579493313d3ed2248d4687db51e30cf312e6988b5dc848b88b61c3c4584592ef3358d343ccc3e83eb4d0ea35c891ca4873cc918a34cd0e12e69ccde7638687da8c10ec551b4dfe1628288f37c8c82c2c51bfc14e4648da648d4f99a1c4b90e45bcd8ecb)
(br 86
(k 8 12 0x4cc918af85acc4b97286bcc21a9762891cccfecb11648cc565a8c578f349c79abcfe3fc9b3cc79b2e6607346b1496996579fd46fb226919e614628d8efb888c71e6424f621f4985acc7faed0a4145997618d4628d8e8d146fb65ac42852d998a15184b54b8493697136a5a8de60ff46ccc1be671911384c15762129726ea312e9b86f8cccd961974b25a25d9733088c86868992d32e66bb7db3cb5a9a949592c265c8c4b45dc7ebe6f8283faed0f31ca310f31caf11146cb7d87ba0a6f1ec378ba87133438f6a326e266a5a6e871ed46cf2521eca37f86947aec4f90f31c65a8d0e43c18df691a8cc7479d542c3)
(k 9 15 0x11f18ecb2bc7d8fb9bc0442cfb32cb733e6e4798ea10b75093e57ae446a5a4de7a13e50d5761cb48d5c9010abc2cfb32e6f3d4189f11e5cadd5e3cc3fa7c26d76b70cf2dd763cd3644d233ccb71f1a613e67cb55709f33e5b4f208699f7091767da44ca3ccb74da147987dbcd3e136fb5babc34cfb5899eb08b130ccf22e9ac267a33c4cda6b14db2e1a9515e799a61f4af5181f50ea365832d2efb6788b17657a54a112a50a8d6e1a73d0579973328df606599b2da70d4f81173343d5eb71a611eaf65ac45788b98d965b8cb67a8c459337d8af659a615f4b22cfb21a479fecb51a7d1ac51093898a33d7210e7d2e63209720de7190837998705ab8834ccf312eb334c699231a5f6a31f67984accd76232f351b3c3cc79bee6626cb3879335d8fb1f66951adc3285dcf52a4f4a33e87d254a19d5721f4b942823e02651467d20a69ae4d2c3969230a79ec1427d0589acc96a0a8cbcc0c73dd2d06c322e415864cde69b166418ff3d9055b91967986bb8f889a66bb136f32262971979a8c4394622c7b28c878088792843845a1d4733b087312a8f21c4394b4152143cde8b1ee5623ca320a7b9bc7988b51a1c95a26599ee321ee6f1ec8710e3da8d36c31664d8955d89b51add429d))))
(br 130
(k 9 15 0x10146456ac4918a726e9dbede6a50a14e90b56b0c4f89f349192e53d0c75893f01428c312351cf635c041ec6b48ac48b986bb5e8c51722e652529769d32e421870d08ba961abb0a7a644db0e470196b4c69a461668704b4a1a1aeccb529be160bb32e733d1a665c0437c2e2e44c59c2c89aed6e2b51f12b2b63eb923f0d2722f4cb4b45e997394a88f25a29d0b9c9766f5685dcb5733d0bb9692d32d4a42cbb2844dc7d3a4b4939773d24648eb3395ec05870f099294309214c9219da1ccf6586584da1a6f5ecbc95a769f6990150c69a9c31e96274c709b4e91e63af5a725918978ce8305ed2e4b2317a399191426f33d06bb14320e4a14a39d0d32cb0bd538bd4cace1650c2b3399b85eca6870b29624a9ea02bd9c93d1429d09d9eaf4a5ab6872361bdc5899e13e44cfb67986834e837af48f9ee9f1ee8fb0c4e976b717a20d7657c2c3dcb19b90b162f30e6c32de5216ebb25ecb10f55d9661c2c2dcb69ba16fb479133ccc31b44f8856190b3ecf35ea0d3b3d4a90b2ed2d17667a347b97663af428d9e1bd865ba75422ec8f8996595f3d4b44b566579ee3cd9e5da34948f330e7a10f9ea14774ca75722523a9cc47a149719630e3e1634342a5a6f08f31cea588a132cbd94dd447cbd539ee30cbd47ccb588f33dca3678bd06789b3c50887cad1f37b0d775f17a13ac327ccf5087b98ecb24ef31297b842cf61e8f9612d73d93b0cde6d1e63dd3eaf5685bbecbb0cf93bcc4f885a356eaf0ad3d9771f028d72999e84bb3c9f56b2d8b09)
(k 9 15 0x1338599e2ce46f710b6184e976c317651b3e1226cbb27c9bb3c4a62699867c2e6e91b0deea10519d42172d3aa52c317665ac432d76cf84bec274859865b9febb4a856aec599868714a9491e30e0216e61a3d762ec5db0d3a958784bd4b190ff8c9174aaec9190e4ac05a633d0b2ed370b757895142910b1678de5b9ff335d8c308f56ac58efb0cb99a26598b3919134cc216736590b598cb0e70b61cdc52d661849d4dc8d42f71fe80835c0430d1ebb938b12ed139992931c99bfc7faee1208fa5c8c4ed8f1111e63c4c4ae5f097bb4e4abd242146f3848f7919231770b87893a57092123e996b1222a522684a7da62669590956b2d230a34ac67ab612fb14f4ad4a084a3e5737212ff24289a753ed392857996948cf146b74ebec518a323d9628cbb08385a2ecb529292528328ca98af1de52bb5bc3c8491743c4fc250a047c253f372e6224851722f0f13f0965b4e7ac51e644d2d12f93a14938b732c48a66bd9485baee5a951325897a25ecb18ebd9485ed1c58bfc5dade660468cabb58ccd9f252663b95e4cd2f65b15f610a5e8c332e670b7b828df631499ac5971748c25612918a722cbb899530bb4a98b4b4dd3312a62ce5f6b709523e99a169a6590114a4aca5f6c3878f7136a725a999ee9d1464edee2148bb2e12c51253ce5a1e7012ed2ac304ee7265a552221465a54fa0ff4bcf3aba1499a5e4ce2e27d8acb84ac44f5290f33b27b179393b32dee25e1ac9b79ccc9e9174a65ebb96a944b54a1ac9b25435897cb536a599887a1c4cd3e958090f4cc4a93d4cccb0958848c5c4792ac321225e9b99bfc2552f96a957630c9f1259d8652547d26e5e6f24b11266a57baf5a70d))))
(br 98
(br 126
(br 105
(k 8 13 0x1050f345d5e20b175051113389cc53ebd141485118a9413086527490a82ff5da944ed0f44c3ecae8222220b5349cae12297298baac21442a8c1950598a429d619114dd291059dc8444d0a2270944cc442a220e305485272b5584dd2b2569993d8bb2e42989949585e99661988cb90c154ab913b1572b878c73fe263fcab8b895c74958939dc3c55d3b27aff428ff2e57b139882ee7695a4e421ef3b055d0513131fe2ae6f3d26e25d7255cae2299111538899760f29310b1195a9d86256a74f882aec8babc95a660debb8bb2d4a43ca59419dc4c5388510f11619111970fa0caca5a7652de6215971755a041948997933264c3267097fa1e156f34ec295165d9574b26627caba5b2e2e4bc8bce47f956898992f1562acc225cbb2ad3223d86510fe65a5f170a5439e6484876199c3cc5da64a712f0997a4e56a1)
(k 9 13 0x22cc728c6395e519eecb1095198e579ee23e50a22a331de622ecb0c70819eabca393bcc9392e5794b213215d9ef2b093a24ad6389356c23cf34996d5e5191755d272bc93c257606144d647d2a64345e9775329aa4a37bc4e82ab04255a95a842a4a3af8c71ee8b9dcc49ea4e95d05561469309dcc50927a93a574189aac286662835389add7624c126a99e9092bd2a7b90945d46ab15eb765931113459560f25319e5621245a54f765aa423ca195931504a9a862620deebb2223c894a22ad50a8d870f18e05c96cab8fcc455a8546142a361855a4c55c7c2de9649d56a1127419274ad1f55abc22d422649ba4cab93845956ad89b1de645c55c3c9d9e6af1e6c7658a5242932dc504c290aac24cde5589527586b90bd308499131317a2c64ec7d0949cae6224e429903b9966f8b96e24d1324ea5861a084e95f6158e7289c5d568122e24e765053913a8913aad89917294ab2dc2a9322ad164e9630a29d84a4c126b93391e0de8f1ed3ac395a857705))
(br 132
(br 105
(k 9 13 0x9ba7c2863a86b0c86c5cab0a318e51a4c55e7a4347dcf54685588934ccc75ecbc5e8619565ecad4224cab2842ad633d518559fe85256a113d7d93d51d2f95a4c2851e7f98ebd4cc942ae6a9e81ec32a8e7b374bdf644c4f89f5ecbc55a1e27cababcf48ea8e4844f957579ea6413f5797854d5e7a8f95c441fe8751863cbd174989994197a4c958acc5e66b126697a564ae3a4ae4aa15e858c553d23c8bc3454a5e4bd17a5bfd3e45c43e227b90f4846d49cad56cb0658a349a64a98e9334be1a2bd1a1495ec542155628cab4c861215733d25e4ce2f0da089ea1a851275597254a4c54b2c4dd3e55af662297274dd2f24a2ae2a8d25631d2f92af493a5699a6e196c797c754227b2922ea327c4f66e6392f86d6428caf5c9154958f470fe4a66619c8ea2a65b1e5e266cb8b81de7aab172fb938b927b3722a54ca65693589274dc4dd632b1579bcf622f3)
(k 9 13 0x2b52b42cf3186518b75790b3cd8ecb1115d81c52a3cbcd5e444ad908f311546a7a4e61a56c4d4642c5195b1312789bcd8e2230b09eadd1185abc43a1679b1e6eab23a30cab9a8c311355986a12c428586a39c84690d3c942a1aed6e2ec2a6bb9ec2e2221a93286ab176b7146c30c7558ab2a4bb9ec2d970f1865199624a5baac44caba4d6f0b16ecb1298984996c4ed5d4b2ae562c49f2ae4ef35780bd97a65262642857a9365c2cad89365892d1d37858ad898ab93bcd8e21e50e42b716ecb2e4498c75e9962f49d988cb90a64519865e895aad6e21e63af45596e484ab23d86ad3c86596ebd2a861ab489a56b74ea85770507b32c4467ea355851d2c276525eccd6e4ac49cfc4e9722c6532709d4f9292e49d5bccde649450cbc3fd42cb44456a2224c4a67292a851151b0c88921a192750d1151aac4cd0f9ea1a38a2224ccb90899bfc28e86ab12624cee9d50886a3b0f0a14eccc9ec8512b75d8a332cbd146456222173765aac658569bd428888ea85114c850c157a56451d1d1158bcd8efb))
(br 138
(k 9 13 0x48c91ab491c4415645a84a956b0c50556142c3142a0856cfb4188a4aab91a8c8599e42d564dc55aa586cb0b49e686908ad8994614b1715a51aac50946256ab88b0c95a264ce1a52d1394ade1e17a559210da4ea8586ad09322eaf40890d0d134ad42b72525cb2e0a30cab15e1c4a15e8ab88ab4498a16191155a8c85a2e7f9335eb2c4191d42850d2c486c71112699abd0223b0f1ff2113a7fccd12b77daec2855a3ed461f650a1c91c159642c2bd46fb246999f6cb588bb3eccb5e87b32c3295a49d23a7c146588b5097a0f6af58bede6163430b1226467b09d91888942872c686ad125918a1444af7da8c7bb2c4fe264fe4628c9fac64ef355b1c28656055c767249ac48913e29717558ab92abc7d89d4958655a854649c19e4efb0db2b0f6559274cdf628499d84b195abc24c85588b929442ac4a649ca58a57dccd120da5283cabd1b612844747d1b52642ac657490de619012853a4ce1a2bd724ac959b55653c8963af5e60f6c313d478890c3adcf546ab13d91a4ef327e1ec44854912659ea8e6efb0679ea5e2e5e64bc8747cae222f43fe82146ff3ca944acfa4ad4b8baac48d2b14b42c5d565841b6c2a09c51152ae41e4799b54a5583cbec959857aa106f38899a4e2e23d11798504de8f25c97a4d7a1ff210ff1962ea34f93729e9ec8c8bcad56a925ea68ab31e7227a1ae9e3ec8d2b9292b24221d474b8b8484a3a5c5c4f8937f88724e2f377d863a1ca6a1a9f21a5c98e9399ac596d3)
(k 9 14 0x7da4cab3c9432509fc063af32168e8d38690b11e51c8c2ae46a127691a1a89b4e4af7061d34589ef1d26258cf5970f27a8e845d0b98cf454e271d5591d1462dcf33186889a4c51b0cab5482849361a8c8093d43461c1662b74e92342c50d5a658fb48d46ab6391120af32264c897a2685889e7571134c9e7330f61ed6244556415e6c713e3d8c327eb627cc313a937d95b55a8c9e82253d7db0cab519230a98ba4c4f50aab65c3da648c48d8e2032351aac6190123a7d55c3c61832e3b3731c65c356222286a7d7a2231d21f0121e4f6227d55b4c858d3246ab30e0a30c91a666234c6194655c8e0218eab20aad4088992351aac8ea0a4750556b0d429d24621a65b0e1e21c4451651a7c51b0da60c788a6436a1e8f21687b2c0cb1d91a8d56a97bce430c4ed0d5a13ac35199642c8ed0c9d23b295b92319642ccb61c3c30d7651856a8cb965c1482a2248d5a0a191ab5113d888c8d4614154ced96ab7b892a22fb1268895abb226919f6a310556a3acb14628df61270f3ec49c1596b122248d4648d13246a32460e72585d0d5a414247053cab47bc7596ab638a10c79d9524ea4c5887fc75524e91d50cbc8b9f64946195b55c754224c9f24aab57a8c3ee3a127610fb9b9567fa8e7a1f692a574d055aa5473d36c4414ac72ae0a45cff9e827cab888811f62e7fcf445d4a3fd324ccfb26517498653fd3e4ed2345d571d5482967b1708bcf54ab90a5c5e7aff22eab36b2da721))))
(br 126
(k 9 14 0x465571307b50b0c13b0fa58cf12755c5447d154bcbde628250c54cf6590f2ae2624b41156c31193793721b0f9d99e495564cd86cb7baa422aab898ab23f0579abc47c49676f76588a9eeab898a094255c4d2f79b1c5692a8692b256f71257bc4d56282ad276a0a630d22286bdc1865ba461a16f09276629587827523331324495606f24e66989c4b2912914ec4c2824ca4cab95bde32213330ff4259653d6199861d2e569524a4653b130899331943d2644c8f5587b61bdd420c218453a744e95355c266289049cae524e88ca92ad2128ba2556911265b9862266f2dc934798e1ec8f2dd5630c49509499868f1867b12689add3aa182aec13e49984852d91345d0d464d628536119a5bfd1709752892985424c44ba732b82a4e523fd2946498a548988cc4ce21ecab11ec34aa44528a5899130f70d4a93182a2492892a570943c33c5d2a11eff89a85765646121b171e689879c362e434c34144495a6688ae445cffa5a5e89986a18a888c644650da0a228912f2ac4cd4cc38c892cbc52cce1a91086cb461c652288ae44bd13928a3c96122945dc953261a85eed3)
(br 105
(k 9 14 0x935dc647bc4480bcc4cdeecb099ac45594b63c05e62ed01479234451311e65ccc89b1def2509d4a865a54808cb999ee85868b121af7247011329d2460a1e6b113d47aed011238293386855a468f89bde4b3902965e9165850a1b2506b8c8a586bcd3a46447c9486a2e245fecb04795652a267b115d83fd23253cc18655a464711091d2d1e4cd23658911f70f88a1c2470d79a541ac99919960d6449332379c160220a86c9427b3b878a924a99a461a4ce02cb09930d4a18f2392c45ef2d21a798b9097a22bb448cb444b15ccf4589e70d428f72c4bb042ac67a2c61acb17286bcd2a18eb10c758a4c17294cac5c98f2f58b2c31e8ef382897a84445221ec8f08724e5ecb50bdc1fe95488a3cad134bc658934788f7fccd42bb01266d50ca4c709b2ee66ff4c8ff4bc94cad3365863d1c63ccde63fc7baac559fe950a9a4e6e7f9ee4de8e999950ab192c243ed2b2b29b38a0226663bec1b586848ff2b2129b508c3061a251eab18e30d1e9b03dac66efb12f5c88928443ae51f2b888b9172931429d1274ad565cac43889ed853a4153d24695ac5562c5726d09b8b8a1959fc508e2404389124a943614e87d424a52a449a12b18686b16220258a14d69707158a4d73330a0a24a19792712e49ccd2f58b1de6142548ab27d0ab12eca5a463fcb9979612e65613d52513111eea11425c955494fab19b9b4494f39583eac4a12e6467f0a094258d2e5e1fc892c646c70aca4e5691c3c528869c5015489721c30952935c8951272f1721858e875089b27c8698e215729358ccd9715)
(br 123
(k 8 12 0x82a4cb32321bc9382aec599865d8c79189d31c37aee0a1365db1d421429b06f4168645626bb1198984fc862c696a991aad1f250c7559152ac156c38aa12bb588c31871521f0917655986c71254d9255daa54221f3921250d872d29e24739618ab42e130510b8492350d87150a14d96661889a1719186498c337c15760debb55c9522ad0ab9290d9ca1213d49557230a99ea1a21abb4c8bb61855cf612284abaae4b0b96847aac87850c266e91c2e2b1121e28487a6447a465a2866f8a850a450f8484951550a0a8711a50c2c1630b8293b878494f32d24b092171550a4c4952d9daad8e232cf22a15c309ce4a434b913792a865a12f338c837cb50d27b0b87a4c4a44de2a92a4d42c302bc2c92ced2661aad52cb)
(br 99
(k 8 11 0x12d0bb30d0142e0b3944482b2c4752d79899bcd0b2665da172d05da3c5dab6261ff3324e5d92236ab562fb928992b4fb0b94989351e4a56c2c1429385b2c92892cbc49d1e16f382c2444e322448cac5f630c9b50858aac97c2c48d62fb888fb1137f90985aec588b191a26ab16248843a455621c4496242d768f50b0d5a10f23123ac88d266970fa99a865e2860b2d216a1a67096588d21a8089d8ca5c65a845055624e897d8932763313232569274bd72464ad50c1414e8d3d95625f4f2b60a4fd337d9338cac5e715)
(k 9 16 0x10b21624df655c9422a92aac48c16164cdf6b704ac3e1642df689c44225132550b2c55624eb11231542c868914a89358ccdf61225cc54a3ac4a3c2e0af3196888951332c513428b74ac3430d174899642d135bc167214a8932cad047b0d571122245d962227924499d656e95186a196e45d9705969330f2fb156434ab294f34119701079559f711226559257d959266fb4a47dc342256eaba08ff11eab8892f80aa430e0a45cc3878a1ab492a228f32df6b120a5487daa67e554f224c99a26b732c7310f3ee3a8f948ad1113ca3c4ad133ecf2b755896a7efb0fb5696f337f8879f643e2624c9b99add3aa10fb0f647cf62224b0b286fb44d6e55495464cb1138c9f7251564b4de619f6938af89ab6524bd1730cb71870b44cfb8693311392c649f847cfe4afb7fa462a2271521612aa13f91150d2509785cbc5b92e55a55222b41365ba74ff92a86672d10d4a83cc9542254ad11544886cc52a50adc86b2c2b5621e4ad1363c8cf1bc9354a3ccb0c23c93ab750c9666222950b74ac344ae231512a32d42196a167c9522fb0b7444ad9e8499965b95388cf52a32c1e4914aade1b0f15a32c85a3cfe50ca1adccb87842caba4ab455a52b716e50837aad5b2548c1612bb)))))))
(br 98
(br 128
(br 59
(br 130
(k 7 14 0x1970b14665c8c46a1a5e93a48d6a2c582187113cc88ae418e51c8c9198491a5d3a5aa64c1968a5a46a313b4c962cb13b86b0642d30b5305962ada6176b732e170f11e18e55becc309d3d92ed34c84365efb1f64e557235189daac5ab0ccf658fb33d82f7)
(k 9 15 0x264918f3699ee2f61f3914633c879a755132b565c8440d9e34de6c10fb978bd6599e34ccf608fb22e60b4de709182425562072323681b3d6a1626d2128d274bd7d8485ff3f1525ac8cc16986099eb518232ca381c8c88855ac4a585c3c2a48dc25217f939425e6d3a7c947b91b8482c4ab90b1c33d96c191a1e2c43d92e67ce47fc842bde667c24848b72c440e42a56794d425e64bd033de22c17d8c318290bfc1ee721f6b1608c184bcda62dcc319f3512367a16197097fac434e3628cb1819ef115ac3446da6246cf7b8ab162d3186588b167c0c46c8dc8d9ef75a87fa5ccf8482656b1b28cc30b163b2c5182bca342ac5965b867c0cf731d32fb13265b4e431d2061234cc0d86264d346dfe29460923305a69979891c6c8dc2c32da6132ab14a30532a30d65eb4e36ff0ab4c97a264792a54a0a3535f6a560a0617aaf3061223460a644ca12bd69bce962f41f6a526546678a5798fb88b043cd8225d9f0997851aa461ca430e06196a9638252a37dbfd82a50d361848e36c111b4b9824756b036783ed46c112e46d56c723661b4dfe99908ab15b919f6d3054c8e22c323a4c881a6622236295971d44552cf7bcb42ac5aa8e368185da94c17d82ee5efb15e5dc5d7a1a688cc45584bc93a972932956a322e94aedf6a5619032ac40d3240e22b511d4c84592f4ba958225f110979798729236979ef1d54bed9e52cc72971b093d054646e96ab266938af122a3306b22f463a944c94aa3a588daa41951b4354aa397bec1cd3940cc1ac8ab264bda5b4de6fd))
(br 50
(br 167
(k 9 18 0x6199e990c37e94196a943cd82236f36387ea2af3698295e6c719622b3579b4c4a4a579b044a4a579bf696870cf7d87322a67a2c975a828516f31354bb2d824547dadc7eb0cbd5d865af422d42f363cbc304b70c14c8c752b2dfe3ecb5046d2ea565b048d99629582264cb5ac0d9f211fa0949646d2a65b1b14a1ed1d27d33211722955315425fe43cd312d88c0c528fb34e3a43cfb88bf5862344a5394266a4547b2c8daa10858e8fd88ae4619114faa440d093f4f69913e46888c3488cb481cd532c112d608fb3062a2bd110c254cb5fa81a95e6264969964448892194cb636c116afd11b968295524cc6e470367a8c152cb266fd06d7d96a295531161840d1699186a928c61861956a9968c115645aa5f71167bdc2465299ecb90885a5e7228ccb84887b2cd36082a66294b0485c84798d33d92e3cd83391fe5052979c261a2d2b520669c8428d9e1ff1b4bc263a07fa8d431b27218f4d4e542f314b79d5c46d9e262d348de703123678d32ac4988750b1de6505357fb2c2ad1b9c8af31d725347d9571d54c462ab105593961a8df62ac90a2ab91869d65845622fb04ccb646cb172f36384b97a12ebd5c962cb09996a2af36982dc4e562af418b127cb751bec45bcc4f962d304fae59e589154b44c9172152b2d8305)
(br 185
(k 9 15 0x46ccb2dc485821164b976fb7e8bd3cd8e222fd1165dc756b2f1565b8c1968cf7e8bb2a45dc3467bf4639fb4118667d353248479c54618a5ca5e6fd1e6a58ff3ce9a2ed86a0cb54a2dc22d6a5dcbe3a790f3608ab23684af42ae368abcd8e3fd112368abcda6870a9558cb16a2ac8b54c45862232d0cb2656b1d67bdc3edfa0fb52c549491d908ab54c6c4bc25fe40c7ba0624efb43dfaa51fe8e8912e455aa623152067bc8d8626e96c6c5365b031962d494b048ea52a98dc8d9e11a8894afb034c56b23f65223672454cf84a84454fd8888522a9fa2e3a52ae41ec9f8892d5287dce50946b048e9fa40c67c266a1592fbf50386a641fcd23a9323ed4aa979a8c819a631cd39096a28ccb84887b2cd360894b045a9f7210f64b8b51a7173ed83391fe6792979c261a1523dd0325ed2b54846791b4bc263a1a67b222ab12388bec26ecf519571b16a54935679357fb2ca682f942c7a094d43672f38aac428cb70f2cb5c8d34c87b01b5f6a37bc8e721f6a32dc2664652b2e42031e47397da8c9c8d331d623ed23177435cb2c49d722e4b163bce2a27493a645da1623ed32eccb4c9175d1a71722a27cd3968b790bed8305)
(k 9 15 0x439eebd1034ca12cf18225a88c6c5393303518518f3998a38bb04c7659872317630c548a951c6cf37e84b636ff24284c2c4ca12f363888c8deeab0799ff2d4c891c35621724ccb6222a47998655a044dd52b125c2c5965598723075549035888d996f723665917034cb3e3ab50cf0a5a5bce5a25af31ff21638152a37f94b79cb446879b054a58b2d118a833e530d19e7988d265ff2d19f1d2f61230c8d9961631d5a982cf8181532d88b0c96a2225c992a63acf7b8a5aa4528a967c745ec5c4392d51bcc2a5462a5ef117ebec8b8b542490a64bd0cb908cb8aac5fe2462a62b116189da5a88a1c4891a4451d5492d4ca8c9ca3a29b334e62ab179b4c6587db2c32e4679c558e0af44546fb09d5c89d48532cb7b85e9972312248d332d197210f332d731569869a9d2d1ee8a8fb969a42ddf679abc2c490a95f64e62e3dd214cb2d8305)))
(br 167
(br 41
(k 8 14 0x236cf3fc31c9784863bcc51c6e2a1ff1b96aac2ec4b5571b0ab8db2dfe1971b858c112f468cb58c55e63dcfd237151467bcb622b50ff16a4bc6d9632c2c62a90aad8f2317a8592361c3c8889692d32e42ff3cd8e162f325ccf84830e5b1111d54b3dee33cff28c5dadc67a2e2ecc77fb2c5898ef30a9519627bc462a25e8baf42eca352b0c8a8639e54af311b4c8f746d52cf7e85b99f2912986a2a908f396a947bc447f89da228386ac582fb115589236189917a455631b2129085193eb18ab2c4fb05fe30c8d2643051a3f52d4ca1c549829c8c1848a70fe5aa669f8aac5e6d318665851bec4e83ca5d72cb7b8fb246cb09245bcd8e52d2326427e4648d3293a2af30975596a12eab13abd5c92113e2ad1b1558b2da60b757a2296bec6395e45bcc58b4c7f8a56393a48d275cb2d8305)
(br 53
(k 8 13 0x86a2a81a8c7f88d9730367903182cb91a5c3cd8eab081c367240e4233e1233cff1464c8f748c44f39691b2dc67a2e7fb2cf316223573118a85d916a519e7911d67a5dfa2530d4547e91b110a37989f67cb582fb051c0c8ab2d864345199735091a8d0a28e0665c759e50467c74469332d18ecb099519594e51d58c0de610d9ca5a3cdfa9920640d234558679ae622b508b79852962f3638c37bc144159622acb197055891b10e4bb2cfd5e8a33f58649cbd237571630314682cb5e6d3)
(br 83
(k 6 12 0x1571d42d03156f35a8c342e1e1471b2ae4622af3698c342cd322af382dcc42e1e162a32ed6a3ce0a22279b1d5743)
(br 56
(k 9 13 0xbb859870f414618c333d165dad416b0b415114b4bd8792d84aac8591b559113fd7661915425e646c8ea2a96a0af369d6c5792e42c54b0e1e3ce0a46c2db0c61a2cbb5a88daf4c33cda616a90a642f52d8d9e6a915e96c25562316e6782b8c6795297a22b3919f0958869a4c7ec45032f53219f1b12967bf4f35483da941ee1ab115f05608cf294bd1159c8b728cf384ac45b8b78287b528a358b042d45acb4fd888d34997a990f394a822f5fa8a8c13ce5a236cf8eaa45e4bc67c6c5dadc16a99968919ca2b1108b6386d1eda6f320696b048efb16a0f31591858c75a62f5153f61e3cc4cbfe5a2429914ac1828a0c552d18f3506d9ca12b112952962c10b59aa3a484bd96a6494a2a3de3a2965aa97d8469570f13ab5162919a687c545abf4918b169c74618a54bde614b4b4bd217fcb42d5214c89d60c146794a5e93942562252a52c58213b354754d2425ecb5324a51512f1d14b2d54bec5ecb)
(k 9 15 0x43c79c14970c133de6234995188b61976b518646c8b1ede6d316e1cc7fa8cd38d90979aac31e4642cc387a0a28cc32ed6a12da097b0f425574356c33d4645481ad62240cd36096e28ca0a3a96aacd38d8ab14655916b51823db4de619ea30bd4b636ab1febb30c8db4c5a8b58a8ab8492325a5ec6da6f3ad91c2ed2e2dcc3878f38285b96d0b0b6c31868b2ed6a30cf369879c2479aa4888c734e5a995588c67867c6d323fd462ed6e31c8ab4de60f786a9b391232d173158883d8dec30f64b46f52bcccf7e879abd030fd9488d9cc44295e667cb5824bc67c6c4555e5dadc57852cb4bd6385e9eda6f303dc354d9c85aae4919685191a5aae62b112064354d888cf96b048efb20612367c6d462d5e62d5862d5766988521290a6467aa5563f4b728c216121467b9cac451852cb5e633dfaa90cf7e8d39da2248467aa65a2a5095ea64889118aa5ac17d8c321f0b16e5192d55c6c8db4c5aa0a559a6f327242a2242431cf7395882965af3548cf42481c843d8a95299f2d4c9111e667cb582fb238a0ad481a421e4ff31e2b230ab8889785c3c7f8872c5e6d319e5e9821566f1cc52956634c8990dea554cb44cc14306b226ab1849094852d4c84ccb5524d458c55059c896b1d090cf54bf4c194bed967d)))))
(k 9 15 0x65a167baf4cf0cf51867a8c976598e7bc8c7ba121e71b28cc78a91b7e8f33fc859ff2128c4ee22f79691128c9294e4847bcb532c791aac236ab2ec51b2dfe444889571b246cb679864bd4b2c5e6b512d8d9ee1ff2d32c7bc44bd8a92928699a771d444bd7e9093f484a2a7ed647f9828aac52f0c14edfe4fd9f21123618b50f2a92469767bdc33dee18267ca4bd4761249c7bc8c63cce2a0795299f177ed9cd63fc8a99f091567990d5897ac70a56197a67bf46188ead59ef70a35289758b04e22c42c58e60c548a867c343a90e51cb6528e97b0910e1e6a5474f251bf4888b567bdd06fb052932cb91891becf32ec22de67d996c18a925264c30692f5321324e9232351982fb09797a76cb7bc14659214c8cb0b591a660a24f4b12e60cec5198249d1565c8c9088e91b492e62aff58899234659564fa1c4c8ab27e4e8ac1460a725486d06d55a362ab17983ee8ea5c55236191722a54c8c91bdc9c89f25e2ab113b13323968b98ac157ad3))))
(br 136
(br 105
(k 8 11 0xcb4f9771712e22576990f618ea513e971ed324245aae48e93e997faac5591746c5585be767f4fcf50e10a226733747c5be6e2667f1b5193b0ab3493f2b47e0af322a2252912f4bae5f60f7256874ba8444cab27e6210f535044bcbeb6898487b093448f6bb0f69f0731ac870f7569ee5e7f93e974caf43ec56c4c90cad42226850daa71222725d42a8c9fa72988ee48656a113d4ad16a55c82167f131f72f47c9e87f22e065253d0ff2b5da9532c3)
(br 125
(k 8 14 0x3dc8baec9ba8e9fc24a987ba387b4cb1c07b42aad722ad8e24cab4bd7646d1311d4b556f71772f54af481a2a40c49c555e25251d56a10ca52a645284869e44cdd398aae5460832ad12992528d94789a5697a8576454a391621b472cc0c41aed82b72c696a2a28f2b818a34f61e43d2f7b85e895949563dd0e97aa49492997a8e7ec3094abc2a652a39f882cb49fca5156393744c9f8a99ba8c2d5322dc4dede9f60cf636f323612f45a9c7ba7c2e902975c88b116f710d968b745c0c398733cd0345c6d321171b2765392d4fc0c22e362e4ad3da5e9760824e5e8b24230e530318655bdc4f89f09f329cd033cd1622c7355c6d52cf)
(k 9 14 0xb730c0ff52912bb4c852b2c9b98ef360c149692626576096cbc96bfd32bb32d7a3fc4cc6c46d1682c0c8193b8da12cb67a5c20d2d5d8cb2267b92f1ee0abb5e826636a32262650982a1ebb5b9134dc938a34c94e1ec9f45c15e644c7f9725dc148320695c3d86a111b56ca0b054622c9b906c14f88aa845da6440d1621f1b5191b43d0365820626832370f5da248d93746de622e06c15b81a552224690ea34aa42a48b32a666f1b0a7c6d17030264a99bc6d4626f2713d9bc6d16f323a26ea334b2d9e1fea90912560ab91322659e8304090f155cc3d86b50695198e2257628ef345894a732b20a89aed4e4a489a57392ed86484952f4c710aa32ec639466d177311ee898a3368bb5e83bd6e42898489f56c79c545e9139fc2442a2a4553e21e5d849274b50f61a8c1ee0a25b2b61aec214358e6958ee952e867a1489146429e695348cb46d133ccc340ad5720f34499e8b0cf8d9cc21626972725051f4267e2264e33d1f09f67a1636263270be184ef3f79a8c0f69522d124b9058f89784aec3da56227417f84c6834779b1d3227a79cdc11d51c6d13679e6b545c4de3a226f39f89f9892e67c248991314689c6dfe4fc57a375b2631579d0493a563cd134ae5a87b0d52ab)))
(br 96
(k 8 12 0x2ec4a63681976658bb50a9432e9e266622423cb2e822eccb196a394b4c659fe5a84cd164b9960d23da9c2d93b45ade07297db3c05393f1bacb4d4a3ecd31dc256874de12a1a089ba94518a39ba6429ca34c8a122caf15286917434ee57a8d4a2968b266a35bbec22d46296695388fa06a70ee4b51f27a8d32d394bcc1eda65d837ca5961ec459a4658cb3dca49491f40d4e44d1f51a642e62a8fa129f7985045c9ed4257bec4fbcc7da26bb24a4ad3e4ac13d167dcdd3b90895a9cfb94c0d6e42427e12f33ec3d9161ee420f6a72868b3ee5303081ae53e2d66284881a5ca394b2d9f05)
(br 132
(k 8 13 0x46cd314669a8428297a2552f30bb50adc4c5524c542c30bb13d55c6c8db4c46d56296ab69ca5fe282ab284d3051aacd32d68221c25a8d2950a25e6990f350828e8228d42f3448d34bc74698fb34c79aae822ecd3226f33fd4215631d42f39f8d34b8ab31c97b4c285a6ff98af4619562dcab0ff51b0d4228c61c8490ae4799865ba441e6933fcb7518b757a84f6146699215d8d35ea64698bd5da44899e65184aa425ecad76a11a628c55b1d426d98879adca0889a8caf50a42ab03fc9350aed7a5043bc845da85575b0f332d46126ab6994154c49a26b70ab2dd3abd5dcc5120935d9a72f3fca98d3242934caad2f051f63dc8dc84909218d9eefb8e97a196b5127798f77da460acf)
(k 9 15 0x24caf32df6a526e7d83dcde63bed4b1d0fb52849a0661bee5240cc332c4c94b1b12e4c8de9bad429636ab18655845b2d4a4b49d09da1c0d26fb8eb3c658a32eccb528b561852e5aa332c8e8a556e831b55bfc226c3698b5236ab23689b4d3232cc32ac1acab61b4d7a050c6d1f4554a30d7ad3798b5226ff1ee5a956c319679cdd0f053cbde64bd132272b61b4e3a3cc81a8c55aec958bd89a1ed308ab1de61a51d43d9656d2b4ec8b4550f69d3c18e5d9a72ba48f32ec79b4d025ea9c4c86997c379fe893488fb4c69b2d0232d9eb510347d3a488771768a8711de3f2ba48cb09369cac8f9dd2a13b1547d7ac382861b3c3ec50b4d86a513345cc3698bb2ac97186b5186d34cbfc5096a558a124ccb2ada612b52bec50932116a152b4d8626496aac65a064cbec61956b567c746584b9ee064eda61eccb15e518af9dbec9da56d3558539f7035b849bed03678d3196532067705d34d4b2b61c16422f4cf0cb7f90361851bce6ea1050a8de630e5aab1870f0bb12152a8d8618e57a04910a58d8a58aa85e61874b2448da0461c859efb126558a50a32ed4a52d5717142997f88ba0440ed250845e968ab2d0311619d4ea13ca9446d1f40e62489429979886a068f9ec86a1f310a74092b53d431510f40ed2454f240ca190a9586d315622d9628ea7132ff0f6b733e062ac4ca841e54ac7156af7981a54aa712290a65a614a678974094279156678a1244f62bcd3274a18ec545b99f217d92120665cc432c54388ab90a941bd3abb242989224854ad361c1652b9)))))
(br 103
(br 130
(k 8 12 0x2b4894449385ac9d13311872911f49d6a8b986b929609d84c7d11519192e44188384a25771308315b4b51856e133f2125e9974b4b8bd17a7b2228b1724f8b54bb2e4ef30bd41852a5cbd0834bc467e09765cddee4b498a5b130bda5cbd76fb24220e6216f54d0731448a5a87215c85ad474eaa68324a93aa73d125a5847d2d86235162748f7dcfe3227ea5997250f60654e92a569127ba5a9c0ba7b53beca98fb9f84a95a469cd1fa5b0e5303)
(k 9 16 0x46d0344cff3ccaf8a5418691ecfa4cc4421a5ca964244d217f897c6c4bd4b0d94ccc9a8ea65a2619444996569d5e709081a2a8194a2240c4eaed7a3cc24e9f458f761b2ca9a5e61aec52e52a993f03529294443cc79cbeaa29e2abd12f5d826e672f7989b2ed7a2533365a952e32c8da26818f31e7031e68bb2d4b4d1fe44de6bd176618f728d9681899b2c518ad186a928e97038a8a5a2cc32ec3597617517031764b933518a3067a5ae516cb52ca51b1923212f1b8882da5b1b2628cc0c21a695244aa66371151881c6426ebd8cd2ca688496e6a0954fc6e22a301a4b99e91321466062325ca7c49e6e6988a2de62068b0b97988b7fd2d86212c32342e642808a345cf356632a512ebd097349871165ad422a8b1171b22a22e366912ecb5291912e075ac94a9797c6d7a4b4cb08ca965abb2b25daf62e17a65a068d061a355232d5a30c9b5ebdc2a4ad3dd1a2b57b15056a35961322b51a6f818619bc20d764b91b39a6d7a951161171b2670d968236654d9fcf71e68b25c1965abb3b841a5c30d334092e4bd06bb5e84cd06bb1069765822d2a909bc4b9174b81a965229420cd22b4f69722697aec9085b4865e20c9b9bbdc2552d484b3032ee25c9f26c9ebce9e0b73d44c25de7219f84d9cc4d93d4bbce6e97c6e22fb))
(br 121
(br 128
(k 8 12 0xfb4ab0c10e35a44b914e5a9377da553e25587110b74a9092e42e5a6c39a8571f6939278c9ac45e1a5c9039b8b78dcf6228d051c44ea28447c90c0d3ad39a888bec50a6ad34a91747caf1225c84fc6d37acc456a99236638539ecaca6d2e31c236a5a6719aca6a97358195f65ad6431c7398a649ac252abd136186c709f1372f4ea5e5a26eac9e499065cd696b95a94b25c54ca42f4d73712e25c8b53ae44594ec708317a97ac897a6a7632266a34dd1b31c51a7420c7b4b95e24e7b6386312d16a70692a4ca15932a7cc33c83f31d2a13788995467f12e19499a970d968a7a9aa4c6d0d3b84ea5cc75e893a5cc76589ba7b1b889adf6a5)
(k 9 13 0x232bd45c25e5a8c8a369a642557305105565325e89ede5591659bd26222f632b5090ab4a13484bab4a152c5295a29542d311a2854afba485297b315494115a4a942fb414c39491141482ab48c941445f68d041c0cafa096a8291112999abdf6b7097a67598c91b11ba0ccc63bee62bd44c542d4fb4f9861f62668b5aae54a09740da65aae532172c33ec2e5871f828a50c35ea848da3e5662ad33ec5c85cb0e3f0598865a5b352f6121061ec9b20eb24ccee4f44cd3e61d6596a522a26c9799a26bd0bd93a56978acad4c38fc16322cca31124850347d730504192e778c87b22c69a8d722669734c4d9463bbee1a25d96a50194d28b28df629652d47193ec81c151ab71034cc81996419434b8c8a10da5b15a509bc8fa0e0a2dc51a84cb7d91f2849593643c0da6c394a745297a2f682186754449912f18e25e37598aaf40f6a13784fc0d0625ea4a76a5a7a7b4ba963231c19dfe63a530324e819039491963a0c1432f1427b5297a9711940c8caf62a0f661c0c8ca86534b828a5c1494c3449e0a22b314654a30c9907b22ecaa594a8420c7b52abc63a3711232958c746e6246c4b8e70d07397c6666bd7d90347d0544481a2250b0c8f88c9ae0627b032852a99095b0e064bc25c596568b5c93b86c8422d73053485cc848acc5191872950a95a6a7))
(br 127
(k 9 14 0x29c294bd4ea6ca094aa31095ab0c4ba42d31662f596285194160626cb940c8bb2c4366692a2ebd699192070504a97b0d4669626e06d3618c340c6184bcfd470c38cd2d4381c154f29232425195a88ca74892660a07b2a69b5bc0c2656a8cc6d4640c12f198daf56640c5aa8c8190327e96bd65865a8c84ad40a34ed352981c646394d8184649b4ecc69705618b926452a0a5e9724ccc48b93261ca427e2e0f74b61c64415368969c7c286262b51920a56a328b20a465054ea6e0620b0328d9626d1140c5251945936a132c98a52a4a329d698a5c6c9488b4491f46d4b8c93752d37035b91b105466069b08cad69682b2ca484bd42612668d94a32d35e8a19294c5730514b14f059f88b20a5ed2e27190529f43cab6925c9494a43ec653ad361c549492a2124ca52652124c94f949d44ca52956181fe12955e92144c4ce9329529294ccbd4b889a94bd0c3a594b5185ec56268d17a978c91312e37c0c458decb27624b092073111b1937af44a5094a912424994ed4152d42b722615a509726f9591f2628caf489a8696c38291111190a0a6914299266a78fe53ccb45a2253e62b9142116b990a0a32c7b4aca41ec89a2d4222d971914752c94a333b8286f112226329911e4bc265ebd08ca848caf5170ff1fa5844692ad4662621294994ad2429b99b0da6bb)
(br 130
(k 8 13 0x225193dc69a07290a73ddf65992918494a2494a329d69931425191a7295dcbc46577170fb34dee09969a2b3112e7ba063dd4769c653a9f11f4562614e8aa84af7d87dd1c5ac7c2663e9091f8c9253ee529d1194e9721424a97210512a3965106899d9ee52a781889c244ad3b46c644ca428491340e329d12f7d89dd94a0a2607295dadc4662a265311277b86f2de3f0911f4fe4223f3f5ec653a465592128ca74988a78cc547dbdd8e15a5292a1a53b2114a4ec653d20618e8712a7b8f91f5391f7b81bd169d29423cf6294ee952328d5dd7c5d83faee3e7ba657206facc7c12b4b20dee93d0c538a7699762948caf4aec45ee2942ed426f93bec53c7332d3a31c509ccd35385096eab9cd772b2325685da35721bcb729ce62bf3565c0e52c3)
(k 9 15 0x11abb2d50f176fb34c14b4b698b509b8695a5ccd4a59989926a27a8696e9594a34699063eceea55dcb40eb414d4a52e5764ea2a4d6024d4b72945ba6a2ed4b4f94a844657626c97aeda71f05ad66663ee4e8788124e52d6a87cd443cfb51a953acb0950d39ac35254e8d38f90d4951308f61a55768a832eb29d09d69c7cbb8c84aaec5db2c39906fb1f632e1e2b2fb5db0c438438ff4b599865db4e5230c39976fb34c30e1e0fe9b32c2753624a8aa6e3627c9d65d65a68718610661ca5f61772919c4ceb31b69a5602bd1195d9f63dcbb69a2e40c43c808b52665e978dacc25e36819eecb117449ee1371780b4d0e4544be368191b7d91b69c0446d667d93b69bdd3e0ea4aa2a1014aa2aa111253c3c8094e8aad5471b44c2d6022d50f53c0c2c73746d4651d3620c26d2b0325ea380897a8c80a524a68f0353bec8987dc354a2a6fb4a8435f6a344c8190d2252911b9ec25f6954691325542bb5b91346481ad42ee268320695c3c309768182854aa7019d163fa9572bb95b4c0e6959492f8090f48529052ca6bb2f7b897c34b91214dca486972809099e8f726e52955d92b12a909ef298abed8711)))))))))))
(br 100
(br 126
(br 98
(br 67
(br 122
(k 7 11 0x43c80c6ca0a36ff0911850252d2d0d665dbe1a141898cb2ae0e81132bd9c85ec1d2d0a79e8a799c35e280c8c6193f4e44bc4f5294253d2c978f6978689929e37290b591849cf43ed2e562d43493ea78d829de29c8a529e974943484af65f11)
(br 132
(k 8 14 0x14f1965eac292cad3d15e282796593c5097a495411173d659849b8a614e9e2bc8db2e7a25e93959cc2e6761cc6592f29ae69e2bc9332e7a17b1b17a5315b88a2ecb95a5c4de768b9173fe9e56c85276af1fe8bb2e7ab325e4bd139697a29cb1162ff25e58ca6765853d88b3c909251969bc5c92a6f1bb088dd9490a4b3b22e8db2e9e12645d96a512697996b12167a0a19c91b4b9c48da5e4b92650a143e9263dd3d8bb2c215268f95be4a98a5ac846d26f93feca173173fcab969011fe9128450aad7a24b53296ff256a993da5a6613c9749c5d9707)
(k 9 15 0xcb23c9d1f2ab1666591e4e941196f955984508cb90a82495217c8a73ee22730a66593a55a5c498654ac8b94d7af12368887dc3c53c6de61f495a36a79189ecacf327a4b90b1b0859ebec9c90a4bb2e2e48cf951c4b90a46de27d0a0a051259873215f2b50e6a71214a622fb0ce1f25342997179dabc22ca7918f9879293e63648d2f3ee2207d1bd975312e59cbc88996b11e2f98b88bce4919ec90885949232429cc5d96b111b94893909e32f08ba36f18688bb2e42f9a788bbc48bce511236485f67b10590a2e45cfb88cbc65a7219721308cb45de219c7b14d2e12b8bce5294450ab12461862e7886122ef1868f18892b4f642f99dae4435e64be223d87b284958da298be97cb4244f19ec464622f3348c7991f2b7c895abc579ecab83b0c8690d20eab8b96f2f42bd025ec14448bd2e4ab4b9662ae0f179ca422ac4baf4589174babc4e92e24a9cdbc6730a842ace251542274ab92a15f21574b28e2aeb7392b68d9569714b86855a3c7b4b6de4be373d1728dcae224442b8972acd6852bca717a41e2e2f5f3330ab428892c4a52aca78897a0d63da145957d1de31311e8d8162f1448857c94d1b4f858a14264b2a10f98b932bd17a4b93242acc998faaf358b328eaf1843c55e4b9f459a64f620e4851b9e9f49094196ad45267aa3c942167a94c5d562d47d24a51c39a967f90cec41cfa5ac8c2ae831b0d63e6de41cf9a38b194c5d96ff)))
(br 123
(k 8 13 0x9d9f71d12e27b3b47c242ce22f51ea898899ea8f59c8c12eb3488bb25ccb2754a23a589f23e4dea71f25894d266f9338bd97996975cc5c4dc4751748d16b94c911528b9246f544c2c5163dced2ecf24245c39bee22056bee6e95a963a2cc9dbe4458f648c3427a95be6768f041cecfb9b8f9959ce120a63dc441f2a4c44fa48d149d9f28bc3626277410cf9dc04424732128f9dc4416d1e4dd1640657237aa7c3e51d958f59187f23c4ae3ab925709246f5b187c884a83538ecac2035d0f683d05eb2339941474a0c4490a467c847c063ab589732e2eb922e88a4232c8fa0a944792e6793d4adf3099d885141428679f253212a09ecfa9f05345a9c4090a8394a0f7113ea5c48c84cb6222947da0a3e26ab15a3d54a558a10a191aacee26488a7483a4691538732968b2ed2324699be53ec3)
(br 88
(k 9 12 0x1fe349fc78abc88867819968b21a948c3186ada2c5c9fd563ec41d0ac357a845988941c8120c65851429dc868da409233b8c3839ed5e9118633a2e838229163eae4338f67890781b0cee257470f942c5c4ed1b9e9126728e4ad862162f0757a4c3e456b3e123e5232255e7f87895713196af3fe8e22c911133914a489847f94af11133fe466787fcf5f2858b8428858bc6c44cfaf13fc67ab488878ced17578a388b8bbc6263e5fe8933851e0645c32e467ccede2af1967cbfcee9f0a54f8619e43c90240ce2af498f119e40cdab921a5c929819e2a5458a7a269db3d0748a9c9d8ee4ed2622e814289320c42676773d90d1169f276949ec3dbfc45e9e0bef10e30d9da4d4a1ac8b0eeab11b9da4c7f92624e3624e76127174599c4994253c99bfd3b3b9ec1acab8b8a292f9ebe61244d2314d9ea5299c5d16855c91b236ab25614c6b8d87713e539d871215570913b49a9d5e97)
(br 130
(k 9 13 0x2e4ff474c34e48b8b991a3af919e5292b4b825d4b1f369f30922e1ee522e6267f87d96b1d0f98b88bce63ab93fec281083b0ea624683c76c24bc83c74c32267b5c9390adced2b5ed86122bd2f12e838bb7f99f1d0af3ba0e2bd2e7b06d538732ee0ec394a4429df62acb98b88f20c8925c7b14e4baac1f51e30cce4b8973dae626257294e41cc9736cf6122943da649f23e7725e4ee12972969da5b177fc443d94a4ac8bcee3a2951d42556275861dc9732c673e4c30ee4ba0e7b2469584999e764adf26191f48c4bcecf7615c9234ed0913b5ca132f1f61269795a0f1d14e83b0e5241c670f6559dc9da8e1ecbb99a7c53e528f877ada669da5dff2107792a2e1f34725c19df3175292347d3312e33c5c15e4f52e7b91a2f4f5c8f912e6f15e4b9ec53aac2268e4b8ad112678b94e9f8984bc8d210bb1ed2e4fccc3b8cb83c94348674fc5dfe226a512277092a94f98988f91a9d1712249c1d86f1)
(br 137
(k 8 13 0x9c92f44a467b10645a7c52e22112529f27da08f992a128f078a94f9618225e25dabdfe534b33e53e30c618f6af11e44a7ccfa399c558909e2a0bfd235784097b23424f90f99ca6692bc448de246d4b2edfe1e485185574147c1c558c3578534bc959122bc859ed5c409e23c512674fc5c40a82908b30f14195622d3ea58887d11ec31164ed1eab7c86b22c4343ec4696204f99c83caade28f9185cc84274fb11082444d69167883ccd570a5102f941eaebb20e33d2c579424e52288dbc88a668fbc62ea712da09f25063a2831d3e47ca7e762ec5095a265722135b222b95e9ee5e282ab141ada3e7b9188fa229904ca8643330af215760af3a9567dad89999d05fe4849787d539454f61311678531772f2565686383ccc4f9562acaf244b942cf62e97)
(br 144
(k 9 15 0x3e49f0fa7b0f616a8ba04a12247d4f97427ccf9b8f93c8af32ca14b8979f24fc6d4e4bc78a7c4de8e4dcab9ebe62ea50266ee9791a2e22e939789333d177c9230ce45d2e53cbc4f62ef99dae42369d9cd325292213e14eab27e7aa512b97a769714a4889ec6ce6cf8891b157074bc9f8b84b926b90674991765a9424d7255a85f30922e3b923206cf45e9e9592b8384bccc8394e2accf4bd6c99a7e53e77018d9070bb2769780d3c45df74912e56996116a525d572b948839725295acf19eb321267839c24eeab27c3f956af099918939d9338b8ad6783b8fb0955a5e6e053a4c2ea5d025084b9ed3ab9142126a7206b540856e7655a5cf2af0e65d845d968b1fcc224cf2a50f648d1733cd691b0c7405994a9d4a22ea548d5a206919dcf61f31733850a9c48abc81a569383b0c225074c91741d420f699598839fc2d47920e734c87d4e9dd5615d17186a1196494c33da74658f140cf6915789999432cfb3d0f665956770bb2bcfa45d4a894f8992b4529326b14a5091228532bb15b47d32ab15a5c89dc255e2bcad1f29dae4ee42499509ed2eff)
(k 9 14 0x3fc7fc1c3ce6e99c349699614e4bd044b94ef17a92d32c65bfc9c94ba09e2f583c8c9194129de641c57a5dff1b29e5049184842a5c29682ab7f884a4484d0424ce240be55e2149313a48abd87170f917e2e057116a67cc5d5e14e5aaacf333d1b07d53c8dea46d2b15f173e6120ee53c8d17618a5c5c4bc6dff1125248c5c95f173fee23fc408b32bc9748ca424653093d92320f1761849a95f248cff14e578a555c5c5992346d175792346c39ced4e48c4ee127fc6d576f2460ae4ed57098b91748c57c6dfe97a08578ab29dea61c8cf9236ff7889729ca09f3172364e6464e62e2029dd4e52b905594ef14042ae0f4191bd448a0279891276971a42ae0f418b8a57cc245c5293e43dd052e4a54155bfc8f8778bb0e96790f52e4ff948b922ec39c8bb0cf45a9c7fa5e124351730cff17a50c24f5a0845d4abb2cc4cb3c8f11f4f4f51fe8933a2e9f13d529ea27a7aa2d9e61a9c4f6124343daf5ea425fe978883dae45ea7c41c9745e1a7a841a5d7aa57887aacc7f96624cbd52a5c4351b499eaa70ff30d5a19e33a4c8fa5297528f522ec353bc4f219c78a9452b0c294ce186a58b8ff1fe285868f83aeca0917889114cacc5e942888a5286124f52b1e34f5c8cf444a1142b92cdea1d5292229921237af5fe971428892b53d7209749a8425e5711848931e2cf0cf86bcdea10394a04a521294a226d61a9cd72f)))))))
(br 128
(br 102
(k 9 15 0x4963683a6c92ab45893b40d1b46a9c4788f9d8ab9dd473dcf64b8a125c25ca79dacd3e41d862373f10a5a849ab5f7371362c48d91eb553849bec36a3d5b3b67c7467875618b31ea8b4b925276b524a9e8c6678973de76ad4f8871669f1415991b4f9f43d91e8b10e47b0d4233c3d4af3dd1c47d3e1ec9fa399c3c606164817a9332d57a8708b429ea9713330c7aa1ccf2c93330d0221ccf2d5335ec1d362344791246d0d5895aaa9d41f4795888fa7d5a47c33c0caf469432511b818b357ad48d89f27a8d2293d5052936bd54f2317226ec15089dac45e91b4bacc306363c50d58a9cea2b424d5acf11f5395a30d2950b04578cf3054e598c1126cf569d68a22441c890ae7d5889347c83abd1a1828d5ea6c2e8f1434fa448f146d1aa706f4d91f4f926ad236112672b56660a0ea19285799f1b29307236a714e17b074d89b27d666713e4ecfb49ab56a28a9713e4bab4113459da362ed1b4facc5995e4b8b34394546d3ea120e2a6abdc48ed74a0af64a2cc9741c5e972cfaa8b323a2b4b92bb3e8a9b42c5c212853d52e1125728e7b12e1f65745d128d0853d9234851747d1ab911a0b28d44ad448ccf9288da6eaac8425eaa8110e3b99e22d2f0d3a96ab14d8cf11fa38c18b8fb47d0d3ba6c47cee8f23647a3e117a29d61a9756857c84853d4578b12f4af91c9542f3)
(br 122
(k 8 12 0x236f3237111661e242a655651c5996b074d8b92cd2e30c452d461a354f231e614f1b8889b2ac4dad430d364bae446861a34d646cfaa71364b91b53ace4611e8da3e679871109729e228dbcc5986741d360ee5060e7f559414b89a9368d50447b0d4f23a59e42e445acc83a844dad45c9353e8ab2d4a7478aecf5294d487d056679918998a7286971916a3d8d246c6de6079aec8d2b16a53c6c2c8da5e88f284a7958a78dd2e228711f8890725c9f2ac61ccc3d8b923cab4b99f3b8e84b8ab3eab44f95661a845a843aae82b3055d2e0ea70a7348ab5c88b2d4be184854387b15a8b504a739a3e46f7)
(br 142
(k 7 13 0x5d9746b0b93d9969d2b44d8fa7d9664e8fb5690319655c8c919233d9969d35cd4659558384cae59e4fd3b59ad432d3a15e61a9ca10973da6ccb08babd969d18e619e24bab4aa0ab83b2d6a08b638534b8972fae425d72508a183abd0ab116a428cf458bb25c8550855a5ccf9d85155a508bd4bcac508cf56cece633c4fd5667a4633e76276ab33e8a8510a5d93baead57248d86f7)
(k 9 17 0x972ac9f07d4b94f2314e4bbcc2d6824fc5c25de7210853c4fa1ec25de68d166b59084eb2ca716665ad465c5cf3aca1c45e6a9285db2d3a0f1659f50a5aac440c97505e62ce2e358853cc266cb4b88d59c5d0e29c25d4ef31e2428854bc5d634510a5a858abc358b142a5ca7065c0eaa1fc6b2c50a40ccb5aa1c538854db3e464f49ead4ab8fb90a9632c855892152cd3358b8b2a06874f494ac5e623287246678ce4cd2e53a2ea991148d17438cf48d171969d19e47d2ead58cd49a91754e7a4cc7f33c59cf50e4f52924622e2f35589ee850873cd1710d43c8c8b8a743acc539214cb3d1ab59d91f2069d93b33d4e33df71111b47cf2274854388c9f445a1562f3065d2e6a46c2ce7a7ba14f31664ad2ecb468670f74bb2c5999e26ccb2ba16a612e6799c5db2c9d2b44b99e21c44ced668558c5e8ab90c73de3e47c31d4595a3ef31595a94e14b8fd6478d155a2669abdc8750c5d82838a5a842850e35cb495a970315a52e3e1079aa6e075991b0c5c90747d361629b1cd5a5e93d1cca5a6c59a1cf727643ac50a30415e50c6ccb4b9d426c5da858212657c6c674b87b9cc32dee588cb3aa5d5b4516667a0e41cce285821834b166f75e92b4ec2c5434b5684bab5973519e26c87599414d46096665cf521398b333d76b51ee2e4ce286366593d2c49aa860e1f445a76b927a9b6784c8de4b93e7921c5c90eb126af759a162e10a4d9372148750c6c29ca13596243b0410b2914f3b8db3c2f4ad2c4aa2f465962ad3a8871625d42a5de709))))
(br 123
(br 122
(k 8 10 0x1094cc59956b08615093315667a44a18c95330cc72ae824ad3394c7429d2214ec340855a9c45956c3508b09568f17a44d0755a844094b4790755ace822ae5216c479ac569662857247a2c25c89a3d5a54cae985667b0773d95d5051eab8cc8c19c9b850a1e1a7d9789e9422d4a786cbc979564f8f627c7b84c7e7627f1d15661c7e261cc45986a12cca709ed75165388b61ae43e8f6ab16a2d57a1ec8b2ac9dc7c45a761f5573daea3e4711)
(br 92
(k 9 15 0x17a6715613a978bb2c47d622ac8b24c459969788ab45588124456c454e46459a47295089332d3a6508cac4559864ccfb67d863a41d29466464745593361c65f223f0924696c4e2247484be42acb39ea041f22cca71755a444b9233e50e558f961a848b9f294a122acf948cab997178cac49193d8484ba2cbb2ac55ace2e3e5862cc897dc468a8510930e2e1863a474c39490911f1d4f5f210796be4a3a3a97a471923aa2a9e185265590e61ca54222e9dc750910e4986721517190fb10eb34285f49ca48ca52cb58895a767da4c35942992761428b3ec53ceeba1428b1426b4b93b5d99c21e7627b3b8bb2e424dd612c32911611eab22cfb32e52ad14e47e2e47d2f7d8fb11f0d9da26890931911a618cf24cc333a5e2ac8b4251e45c45ced973d88a9425ecf1034d48d1d8c8a74745c65a32c85a4a45f245c7ccec4c8f9499849ea56978cf9daee420fe45cf425f494f6761571f4b52fa593c96897cee922acb39ea149e88f156435f2679de76bb88ad49484bd4e3224e7a5251908fd2519408b35ecbcc31458cbe433cab479494b53d7c91f3ed87714892347c5e86140c642aca3a4e56918fb2468f9dc7491b0c23e56f9b08a49a4a4cbcc322e7da5f3b88844a649daec24e521a51265a944b89365a743ee721f51f4bab642294909f4ad15d94a147d9218fd845592e4cd262156621c937d945127393ec656305)
(k 9 15 0x32c5851e3e68a2447d295571308f9492345d1f59b34446268483ec756a08f4764697c441c48f959f6935292923d9a30460a7449a95862942acbb4899a5b12215691528993285ac8c7db3512bd12f2c50e102589127b2a6bb25efb4f88bc4d568559832a2f0915621e2ea565c644bd3b08f3ec4e223e4cd2d499a7697a9444d3b9a935669095a89dc454ac18b85eb341962f135987d1c48f1f26509710ea58bc25970d17a9a9173290a28a9f0853eaad178987b23a853e49491744e6ac10ab8ec1d8630c9325317668c323a5e8fa1ed8666d143350e5d865aca87588524fb1355855c8d07266f961a144751730e5a17a8f0c345b1c8eaae82186f9116558f72311255c5e8a2a67dc74c394a963232c2ecab8b997350c388a2e0f6c39a9948b897a2ef984986750c3968448737dcec44c4e224bd29304cb8ba961aa115691858d150d242ab8b87b19e8f19f0d061214ee4792eab888754d51d0cf47957114144f66a3aa0a4dc3dcbd1759a0e4149599655c5d8244497bec23e7a86ced9e738488b32c96a3b611833d10d2ae2e91861116b18ec643d9825096228e99d863a2c447c8f55c7460cf50d9dca49d9f624ccb1613995663a1b3bae8ab10d9da4ca10619db2d2f210194ab258e73d8488bc7c47bec22eba1cdf68bc344990d13efb398fb479573d9d88323c8b11e7b11e3daae2711528898c74354a226a2c448ca86468b058a85170f645c462647c83a8646ab25e3d8931cc8352888cf52f4a582fb619354f4117355891750923093679671741503392461170d8ba0b190f66783ba468b618814988b1ecc350ca59aad)))
(br 103
(br 92
(br 88
(k 7 9 0x8ca06889f48b93a3e89726d5b1f19a4e8fa40c53c7ccd338892ac3ba6c3ba5d5b350978f82263e975683e9ed3b0511626c3fa5c8b34835a9c8b81a942cc8b338b32468b2acfa11f35a5c4ce7a8b2ae2e85)
(br 120
(k 7 12 0x11d3344cd0b050a797bd426c995e8fa26b1b47d1742890c7486cbd4a25e82ce43d65e82cb43350a829eb1dbc9847d94e4bd2123acd4c853b344759a9925e90a948f92d8d8cd8ea14c36522213b88a9452c3488bd65e06924ccea590890a2f491ff1f8291722e5863f354850d66a241f31b439171371d21b4f978fb0ef551ee420f67d23d1f82a74a791132a0a13246c8d117a92347ca7c6d0b3d)
(k 9 15 0x294da6111f9ec244296a22e9b5ece48e97a23d1f7a90945c84cf50a2f51d82ca427699c750af91333ee3e2362e09323cc2b58c96523e8bcf6122b4853344f50a47e0a669ec3d4f24259a8d9489ac6d177c91b45c8cccd1f25a99913466464b49c88b8ccce0b6511f2672311b179ccf4414f61e55a47c8bcf499c150a22f3d46883a128f2cc99c351766ca6e28117a11b393e62647d1327b1727a7aca45ec6489be4d61f31b44c204f95ac650e12f898894f62f390932f65e3d93b4cdf31923e8b88f5396729669294f4466468fa53052468ca52cd10e66923899234a517a995c8fa2613442cf62e8488fcf4f594a344f4f57f855214f59493344d1f829ec8c91796be6e245ccd22644d2966d948fa268ba120a78fbd6528d0857f866a14f594896c4d1f829ec9188bcee264a59b1db0a4426c935689b15a936691f22e9340d3a55449a3f3d126266aa9eb3440eaa8f9f69d12614e8ba4df64ccfb45e3ead9a8910ce3da247da744d9262263e24df6ad8293b51c3ecce1ad334953c35a3e468fe458ad19d12690f244a1a19df693528a711246956ad13d23e895399c559654f5663ba649d89da9df64c89dc7ca7a76b2becce935ac847aa0a0fa5a87b42ce62622e4ca1425c9b3cab4a5bd65e132ad1221fc771ea874cad482a5e2ac9989a16ca4845aa0a9083391f6789d94215f67b226f91ea4354722e53c7e8a3d53b28a56e7313a4cbd120795690a7b2127a885292a59dcbe5244ca711e499165dad47ca5f1710e26c8797a7623c7b89853c4d218ebed3a47d2344c25c87898992128babaa59dcbc3d4854c83cab49d91685849ec4251742be67b11)))
(br 86
(k 9 15 0x24a8b96b1f16a24d4f0d16ab33ec4d899599f71d13652c3ac449ecece7090f64b88ba749925d562949dacb254dbfc8184451eb51064d83ac451ec73088f18e40a6d3a25e3db0521112418693e92f3a8f7114b8304fa4ea9c4490a3daac435563d94a3ea5c2aaa4c34c21033922f114287b10a814ea6c9f1304e9571118e55a96261571118e55a948b9ce12133348fa9713a4b86d1848525d1eab7f91122f090fb30ce41f5232787fa3a61206729d24625f4b8b9ccb091788a142f4c22f549484d245c8ec8cb2974dc14349291a5fe4a6123fc44e46f54747f88ea154a7aca426e3e11b29476764f44dca50309b09824748e8d252cec4b9174d5054d94b1f14b0390939073849ec9da262975719c978f9092967a9f22e7d851d3f45898a526c7da362c9ce1214f0d31d297acbc3ed3b1d889e41259caaca713a42855a16129f3e88529c216369f23e86a5d4a1f645e1a4d43f9d4c277156a59359c83b92f55e2f394ec7c29c773e82b9fc3aa6a27a0e2f110ee974dac44747b4d87b4b87dc75262468bce449886cccb0c25174dca5020858da7c2063e9b21a26e3e975887acd44d93e3d4829dd2e4151f190774b9361dd1f2960843512a708ba04898da7c45cfe9b10d3b89b8fa5c25d29869170ef377da4e42cd)
(br 89
(k 8 14 0x2d4cecd0b56696c19e2e44ccd83a143e4d66690320e8558810e857fcf5e2524bd20642ac46689dbfe06334b7210a5162857f89d8f70322e8566bc512334b50d666a444ed2fb2a5244a0f0320e27cf9b088741452b35e241cf958a14273654a6c2bd38c9444cb14885d924459843396245ce2915291d12258a94cd818891f42ad1b53a4429d22cd2d8712648122421d0594833becb544a457b1903cc7d3627c89a3d6a2269b5e881ac48b9124faf59a44497a264a488cbe06334a2cbd7a7152c3425f199188533652247070ce7fc4d1d2468ea5f194248190e48e0e19ccd53ca52214f1f09ed2e0f237891f14f2314e63cbc9794e63c4e22f5)
(k 9 15 0x1250e64b99b190974848b9e4879da2666c348f91d91a0e8991944d075ad3244d079291341c8ca530d999293ce12f518225c4b8734e912c1246321e32f44c78982cd86933495092126b21d13335ea21ccd1ea86984609224299a894faf4304858ba0e1573ce3e899dc609e23e8e3170e23ec1e4a08f48b348287da670547a741849738982a58c889a34cd2269d09e8f14465e718b8bd83a961a20e47c4deabb0719291711f63c9512424a58690510b133e825e3e83a473d12e4950942c4deaab0304ee7d07d4893b1f928304ee15c778fa227d8c92507d92a743ea3ecd0978fa224e91712f1f669d445e22a586ac447c4bc46262371f668b520649a948d9e2cd0fb47d038988dc7c8f3ed9a89226669f23e4ab31d623e5822c51d789f64a10e488fac14748d91e488c746cfa4ee121f2918ead489a764ee064452108b63ac4d21f72149a941129f3e5824a562cd8c84665ec10974451934a06b123e294b5232294e2b19dc24446de8189d4d838a5d03528b11f2c109b978978d91f113ec4c45d621f49aa24a560b361a0f32322225d231321a4888cc8d0248c47c4d2f88ad42969dc7e2221ccd0ce9f91911222c70a6c65113ec3452e22f197b05eaa7))))
(br 143
(br 83
(k 8 14 0x3d497c4c608bb52cec5353b52c74182f1978528cd60a3e77051054492b0ce9b5289707919d4a9b978979628299a8924258833b1cc266a94979da4c1f6269d83ec4c47cee0a44c15a6189a3e3aab030a97114791d444a5a565322282895ca59a8f28a63a5286cbd4a5bc869f48c89f56c1582c3091334b620af14d9391113fcbc52ca5d64cd35a3d8625cf11873913e8e8f116a3ece6262526d61a3d572309b5284b09f66a6cc360820d4b190974693b26d4a294cd60c345794a434f166a246689b2ad4a26ccd30d82ad299293c4234a52d5734d48cce2e4cd25c5c92b52e52869e2a50b99dacc66888c36761e26789878a7d361fd86c197c5c979624144b94ab1578529745cc1490a3412d732f14a12ea55cac676232912c486c84588bb88d14a2b05862228d30c5091b60cbdeaf3)
(br 88
(k 8 14 0xab2467f9e69b2461edfeaf11d4269a55a7c424949653626ccb4f8929ec92b2d5f47176558568b2c14d8a12ac9b5985c9234dbcccb578568dc569665345690d3c59ac14dd5c3346696a52c34f14dcbc578a52746ecb4fc5c45d662cd361025cc5c509735b1424dc8d5e1f48cacc3ea6c4da8452a2e14af192a2432c9b60878c94659371791ab53e671822243fd174db06ae24c26e469f3385513675091c95425ca740aa9b4eab430d5a5ca14f60c14dbfc8bae49f982c311260b35e67703dbfd6628556186b949b1c868ff3ce723fe420df3b8c84d8cd448ab5694c2e5760d26f4d99c2b49ba2bce2e21a9b10d52a848b99a4ac9cc64774290d52ae42ad3e86ab61297)
(br 68
(k 8 12 0x27e7a27e5ef544c97a764f53b44d56b525e0ee9314a9f9da26fb0afa3893978f14f85caac9f3b92f27d2f0504caf5365998e44c7d113889e299578638aeb527231de32555879414899113c5ea9910578c944e5e2cd4fc8c44488c152157833bec4852e7dced72305110ce26d2f2f7a84b9a4578ee4ba343ed5e2f4b54d95d9af32222be4225f117a83da5eb94f60a29b3906752a0b219988999b391139c8779ec44638ee2bc9b33c856a242c748c5964233652c192bfc978673c53e24255b2c4ec27d972388855c44f182d155e3ec9b3cc2f8ab57b2c599372f09765a5f3b5c8214b5296c252d3b88cf45356a1969f52c8432cd252d3b14d48d36671829094b88b2d3f057f8af25c46a6c56a7c4b82955af14f99c434f14fcbe2609b4699c4851af314d30536598b34bcbc19d19509820b6ff908569834978a7d9b17)
(k 9 13 0x90abc3c8c242ae4a3a4266882ae466ab4b53b90563cfc136cda38cb3d4a12e4669365a9975b3384fcbcf319ccb8b90563a9417c8babc8bced72414cd568a51774ee2eb92770965a5c7985ca7aa57f87accc7f93eb5a683fd363fd425ca940f6ff5089b4fb068e18690a84668f350b04ee32c9b1727f19650a7c14a66a7d361567727d42c10a9a6cfe1949b464a9a7619d9b3d4face2e2849d9fe8ca7a335eab90b98289b334f52848ca9ab97989b3d5ff33105a9a762e50d979194f5ff090979e69b32e1a4a54254d2b1e64865e2148d65d3573174baec79a46485824847d8c13b8fb63a2e658c8ff24660c943fd82b50c197b0c44d83178691712e2bc978bc347f92114a9f8b9174b9f59626caf2229087b63b0c8c84dc5cc3b08c345e220ef2545de323037a6de28ba5c4b9254da0a1ecab27e2645c8987b20e0ac761b055a24aff117495ff211fe30523929f68bc4c23d2f63b0d421e7331e6fb14b47b0c535233d96a7702965e9b13f48e228f246a5882a6e427b61b1c4d99626e47171e67fa464ecff48de2485423cccb8ba5d729d))))
(br 148
(br 83
(k 8 14 0xfb23e8aaf30c61a840d4a7a773d9a883a8444becb332ae42e4c34266b0d0389427897681b0e0e2bd67251e61e68ba352f5ca3a434a121a819430707521d42c161a74498c14753611140e6a7926ab111e7dc157221a7dc85055788f48d071f647b0586ad0ad0eb0d28586162af0c192a862e21a9722526cd27630c9dbcc8ca1b59186678182c5193591b59a1a7dc5c58bcc35a1a4fdf6c357847b0c97962f31624bd236199c3351a97831d3d622349096283618af0cd959cc8dd3e3b17509071cd4f29f192e4578e666a3c53cd69096266a844492f51e0678861cf49fc850527f2f39bec999033ee5e9dc3526a510d4454179911619411e68d2561e646c39e8572350e0daa514b61a3c30cdaa12cc25ca579c365e30d9af5)
(br 88
(k 9 15 0x2bd1915f2527a83ae44d92ead1075c89b2bca592b2c0a59e8cb92bfc49b351217c8b3349acdc82836c5d0a2149332d4a30c8b91cf4097428cb52c5c65c8e7a21633675c9ac295364489b126c3568499128522e4398ea55cbec4954a19642a9442b35123343ee0618596a50fb6390e4252e8389721e2e855c87fced0308ba14fea50578b8929fe069b56acc0c236ae4cd30d5a658304ee57a6c9d334ad9287f95e8483b9ed9a9b1fe84b2c66ab4ea45d3b0879d8224ad45d75417f98703087a76611ed722769756a4caf09d8a5a66795c8e24f43b2d4b0d12b4293b1d445d1624683a2eb9334ff3091748d0761a1415e3fc5df631d8612e22f4f3fab4c2a5b0861a14cd0b9428c752986321668392f0912e668831fcc70f345a5cda0978ecf6971168704b9376f24d1756917839fcc2a58687f8c75299a8b10a52a4653e0ec34243f90e10eb366841e1a7f0fe45926c7529864aa1)
(k 9 15 0x7da6c6595e8f07b57830af54a21c8bbfd970d18e7f8929ac8f434fb57a2423c4cd1e86a6dfe265170f6fb5789b43457bec88a3d86ad12522dfe8e8af0d6c721d86a11210f6a1a788f43486c8497a866615ec721df62474510aa528a42abc90942978b9170851ed36c71428f103828a142a1d86b911241c66a25322248f4355630c1eb113c65e41e0a66af44164a7aa1ac752847a1aab6591724511107828c38899a8f13a669ea52c342bd124152125e8752bed7213b4ba9444bec8389b295f70510225d1786b355a08b30d4ac70bd7aa5c1ea615ea1c5c95a21cc725cc352c845283daf4c23d41b55a8b4b986cd50a4c295662ce4a1fe9b12ea58681ed4a97495425c8b914275083a2eb35c87f12e8394b8bd2542142ff1432f41e1aa59090d2e44ba0e8b8975ca1aa5053e0e214f54bbfe3625c8932c57acc4e8b342ae4224b94295e65a962f3d20e4b94a25d6609788a15721ec3d98683a3c0f6a586a5d432f359070fb579fe8912b4bd2e839074e8b341c2ca5d4ab9828893d452c3479926425174352157ae47f84352ebd2be2eb3046dea97267071099da368399dfe12f86a5c8d99de661867186771329749842c650d4943090725d32338469dd83498ba859abb)))
(br 153
(br 83
(k 9 16 0x30c4495a3c4fa6698641cf95c87cc4ccd86c5c5cbcc3cd721e7451e6b93e9f6246589f233583170c12c4faf38691b2744e866d2460c95198d9f479bec3055a8f1239c87d3ee4223e32b919a9092f21c60b35f24bc304fb2116a4654ab1798ad14ab10c266b062f0d34cec3e5725895b1730721af99c85ac6c47a1261c344bd073e56a1e48b52ae4c22b44255b0d1550b156c3676b94b8c3475e245cb922f0d1f31b1f28f66a4c529f22c441d73050b9a3be5262950521af96185b1ac58b34c39189d0899ec6c91a0e7cae41f31b41ce30d8b843642a521a5cbe44d91e869f61367d435f339058c3496970892e50d90aede6af24644d128393918479aedf221cf311e60b0d3a46490a2658890bcd771b087978c34ee461866b21cb1798b18bc340ff2121cc24252146562b952836a4c86a3283a3723236237555260f1766a8478a5e25e6688f20e479f50f0d20f3910f1909ab0cd68d866b0c3ea1e1af19189ec3c60a5f190973067a97c6c10f41918459844f25c3092ec197c35e6f5)
(br 88
(k 9 12 0x5a9f6af1fe798f941d26416ae59cfb2aa4e9e27d9dc94799024ecc14ec6479a2e2aeff45c4bbcd5e1ec79b04870ea52a5c5287760c5e770d19a618971071e2773ea1a93ab891982772469f2ce1fe91a2e6986a5e76ad0f314d89c5d2e10d3ba6caa8a51de1a979d87d12e7cd550d1f241e0a21c7779d94869f73b4988bcd44e8fb050f98b8933e9f68557ae421c799dd3a25c7109b7c9122ee0e6713e3fcee4bab4aa274c32ec4eabc84a5cea184cd24a86925435767f086a6cc2669769f22e4357641d1766abc909215ca320da8b0d64bc7b1d9861a9752856a575541c8b84bc76b69187d30e0f3920f091239a87741eaa41e4af90b94589f3087761c650aa107ca0e931f29f8489d4354a1099e8f1929f4a11e60ef098bc353609f0d1423cc52c5e1b09439251f7190fa7da84919e63e44190ea58bc355e45c2155ef308b955053ba4c126f94288b52a1d72cb)
(k 9 15 0x15a2b55e5cce40ee9b30d5a1dcc324ccb5c87fa2e56de68948cf941d5f2108ba6d5a5c95e2bc9ca3d86a10ad3e4569055c9ecc14d8c110f48d079c9f2b920ec3478ad4f886a32c132ca10932858641596b94398410eb91f2af10ec350a140af26cb2ad0cb2c9671965943482b99083fd1789ab4af08742ae54245cff196a560a5c44d7a27cff1fe45e3a9b22e83b0d5a22e9b30c1ed367711748cb3be50a1ed076199687089be5074294a226871f30782a3c8b91789a3a1f44dc354a21b23475179a88f136459965982a5d72f127a82a3a9087fa862620b133b91d07b5c943130ff50c868e2850d0cd44d4286a262e3fccd081848ff45de229642b9113475fef525e7f8cb8bc344da1a4751766a4245e267aa852e1e6143217fa0a3ccef570a19790d465e623a90ae490a85fe97ad83392eff10d4b8eef31133361b1722e2960acb10d4b89099c89a42977f83bc4c4b8eecd8ba85821962269b2bcc33351f191e2359133fccd47a244b83bb047132e2f0d119478a53389d3b90d10a9b1968693a7711a49abe2e3fc65c5cf3292216aa4867a5920a42a3c4693a52c352eb9125464ce435194ba2e14b191ff2590830a7c25c6730bfcc303ad54cf1789a85f24145c882ae5272f0ee5c921508b982b0c2bc935c8509dd871721a7a9861ea82a3d72057418d6494f713272cd14a3a83a9fe4b2150bfe0ebb)))
(br 158
(br 83
(k 9 15 0x12b414a2a1a7dc5c43d72f30f95c858983453e9f648c919f31786cec8b8adc365e21a78cbdf611f0921e55e2f45958a6b3425e12f38d8cd11786a9486a5c8691ef99da4c2ed8630e5621e764ec95b0e0a1e52b4ed1b256c3918909f258ae50d1f230cf9489024ed2b58d144eccd90866d3c869673ba0897335631b8b8a29f717117a2cac514a2c35372312146a8225d631b79abc21d17236af30e4625c8912e8d21a4ebe4b122e589f22ccca8288b93d2f2cd6ab912f2deabc5e1a46c97adeaba2f0d30976162f30f939a1d5e28afb25f0d49a9676294c1059d2e2e294f995a5eb925e4ed5b1b84923122529866712e3390d48ede554b3436af1708f9192fa291755c9fa3d2f86a361d505789f6271107d19d2227d4f30d0260852e0eab436822368f2cd0d11b33a342ad1e97a1a83a367d78891c3c3589f0d1831b7987d1e62ad3b4788f3c4ce11ef115615de70d3ec8c0daf348d1a4fc6c56c754ee1a788f127c938dcbe22f5)
(k 9 17 0x22445cea5ac343099a2b90683905789f445e1a4485295c1c61a44857274b28727c15d823d9dc82bc4fb1113b3c4cd3e8ce38a4c84a1a45df64e8f345c8b9d59a1c466a256a16a4f0cef122e435e6cd3eabc3fe2e3e8ff45d4a1fea51567d15645c9f25dfe8942acc8b87fa7cfa2469f2cc558f14d9dc8690a979d89f05992e752b9e29b22e3bb0c4d9664f92ea58888bb0ccd09da5e1aa549ab4498934b95e48cce24c970f69d828b321c8d846e2e9786a4d4a24cab0f655abc4641b52e7cc5eae0da3fc8a55c5c8b0dac38888dc248dc5d5e6b10e4252e1ac8b2ae2eb342ae44388bc34fb2724e4f94288dcec4368b23789f55e11786a9492a568da2e7d13e4d94aad8488910eb324648ca58bc34838857c8a59094148482ce4f19189b2ac9f21e367d7f8f107d4ec1448566368358fb4b45a942be2e48c7cc5cfa59a1572cb21e2be2644cff8c9ea659132943591ef95c921243572232f12fa29e210af97f9723e4c34bcffabc4c535fe79c6cce0c35c9eb1127679c3c828f94158655c4cee0abcb54f7fc4c2ae232b0a0a14f57fc6c49859bfc7fa2426622b942cbd2e2ac5cb0c2e58705092a3cf52be261f432cfb418dbfe0e3e4c114a41cf9929c44b9823fe0e7d1fe4e8afb38a9abdf689097334b5126a5389830d0388fa44a7e2226cff1fe97081a29fe8da7d0a0cf3b54ca78cd9d8cda9c6d5eb321a4347d8487109f9da8a7d13e895793b0e2448b1414fa9f7fb2c8290a5a94a83888a15f220a9729466c1cfa1494bd0a9711142996a514a4bd0af9358a5868a521429e9d98c589bd0a9711aaf59ae62ebb))
(k 9 15 0x1f43360a8b9fe89a2423e2644d12f90af2f4559de27071027f8c14e996186445ff1318283c14225f2cd47847cec359f63351f612228299b4553c642568f47492bfe26f523aa2911465257f86195e9d0ea277495293b92bfe420f947b0c479ec908a541e3a8baac3d93e479394bcceff8990711283c5cf324a464494ca4494d8c99d0797bfd9aa110587a5e485354be26464f125689a5f1109da2f05464fb214492d4ac88cbd212561e6a1908f397a9d4a4bc97c4c6598623d272b7c88292278a427d26a66a5e0fea590a84669394d62682a3e0eb90b220e3d9827d3b9261645d99a7d578499865295ec73c54e1e2593ec8e956789077f9f5961024e964fb1f22c90219d3e1f67b16ac1334ee579f42bc45a958ea715e2c9f6cb8c88b32c2ba0e9b0c11ff074d98666d5483a46499393c6763fd9620e9b24ca72469f116c78c92332eaa7d23230d3a475e230d8efb569351179a85162265c5e6e444f9958852952bb68a740c42abe326b1394451d9ba56272a2a1457c14429264394ea58c9f42963a45e6a0daa58cbec979e644d2f3d8cd485119188baec49b3449a15f3555c9114e4067a2c4e7245e6a2147ca963a1d4a590d84898f62bb11486460ce6595497a15f21fe5d99b211fe215570983d542aaa2a74ea2e48713e7c9f43353e3fcb96390e8b25e15e7b91a0e7cb0d0a514b91261848545b1d4b190f6799217f9414e6460b2ff838116a53088b42b1c428f69d7cc9542b1)))))))))
(br 122
(br 123
(br 136
(k 9 15 0x2848b2650929cb519622d4226509404789f5662ccc75494e152b329ccb18a8b5aa1c29d4710ea387da29b415cfa912d64eab0994244595647ad64e17ab306d59a64b522c7d97b3c152a70f1529528b97b0c264b529c1b4a953b0cd61e2b32ba78a64c33d8a2a44a90855c91eb51665395230d5af145885304f11e21e27b23eba8b1e224e7b23eba990ad1f5e228af136a9c23d0e11e8b93ad4285825a8c527a7d78952c355c8ca288b7885993ef129cb591893c2427e4eb567891a7d1d272538bd8496a5116a84aa49e96b9c9099a923a09f5564d51f054dde962868f2916a1b5e2a2c8d87130f15293e5585594af115a15b97ab5e254d751617285087a3ebaa91562f4a09b55d47b043e836a833744d1e8fbc5324750d51431ebaa925e11ead4f847ab47d55b054e32cab08f9388f31e3b690c515689a0d145598e569722ad964bcab33c97a1c42a3e9f47d756a4d54d44c152c597cf423d3e284ad23cf71f15d2d47d2343e91aa911e949b54e6593d62cc6133b)
(k 9 17 0x4ee729696a29de31d1722ce5217a914b4b5336c230cb53366229c47a3eb978c1459961478a52cd72788cf296b394c242ac7b30e0a1567b23e4613e43d333dc14999132670d94b3c99c8d0242433c7b2ad0b1d1133d91347c8d42434458868fa7b9dc7413347a7c7b30e0a89c8de24a46696b050cf2d86130cf620466985170d166678e309212a108f3151f82a1215b3dce54913b2b2b0a2cc31d86bc65ead25e898ab8788f1ec24672ab8c8255867b09f2ad4e9996a8f808ab19e11f84a3d56691565d8ce47eae29a9c99b5351c3354e30cec9daac19aa742676bb47a7c4f8c724e8f568b34c92747e127b0ab8f856bc456aae46c321a9e91f848b39c83da3d0d16653b1e3214e5b1ec539ac3daccce262f14347b131369ac30b1d532f82b0489855c4d2b84a6649d2f30d332570f82867aec5064eab19e44d41202b55585490aab61cb430d76087a1491a3c4d57398e8a5a9c59860ce4f13354e29d866b1ec8e9827895b1436907d304799c93942c3e8243d862d331504478ff2d5aaae470703dcec5ad4d2613187884c9cf73b25642443ad64f53558869e2971331b5528f2126094a5aa1c78a6293978b3244436664cd1ea915af11227893b43d33549315aa4c20262cb4f118ab595a1e1bc4790ac51fcb59daae3acb))
(br 128
(br 102
(k 8 13 0x1050f14f8f7233fc1fe1293a3e879332a7270f70f828f116667c9d337f90f91a3c13f271334f92b61c3d1e2b5e211f2713330d1f0f7c80c29f9990f61a3c78861ccd0f47c964627693c6499c95fec10b529e7613e1ec6b4bccc23d0eb51664da1e3e56a43d82304ad4fa9e4624e8f0b593a7c8713d4a666977fc6c948f914f29678bb24a25e665ac6dfe0f6af09b3fc941ed5e2bc7f152874dccc1373343a9c6786b2669b43ad44794e2a50f2d536c391c1c266a15d9334d896a6c3eabc4593626d5f33136b5918bb0ce48c892d4c12ba6c50656505772711a102afa09865056b2d8f89ba53070ad2e52e578a15d96b27848b549c871f29390eaf27a3791a7c86d84a5e36f3)
(br 130
(k 8 14 0x59c9479b1c888a756d149da6227e7a09da3df325ae84fc468ab50ab27ca7a28ab9a9452ae7a2545aa257a4d44fd155ac1091a3c3eace22156639ecb392911a2848e7b110a3aae47255156a4d461d353d15b45085b486da2aacc760c3c91a1e2bcaba7a6648d338387caacad798ad15a4fbfc56b1c8398eab9284a9867ca3c7cb2cf3156184bb619238ec1d6a31cbb0fa8f0ffaba4acb1fe4a6462ed87070c73d9f261bcd5209f32cad26cb39189b2ee3eff09b4c94783aac215361ecc34ab1c92a661cc5da7d2a27c4dccd5a3e49f5a8a5ab5868f60cb44cd3e61a9a9192b49d331163fa6723658a91661ecb3549f43495749cc73d93e2ecab24eb38ea549f8755482fa3cb34aab64a30c61ccc2a661aa4fa4b52a2663f9ecc356c960ef1)
(br 74
(k 8 13 0x5dbfcf919e475664c91d24ef948d1eb51337f88f29e464b4ab7caa50924648ccf0feb331e3af105ab3e4e1868f8787b23cf19192724e1874b96c7dfec1025d7653bc459ad53e29c9731d562a642ad4a9b05f21e2609f43f93e43a6443ad44f56a4f5e260a9e4610e9925ab515219c8725cb3788875acf5ff1b0c119e55a372d7ca3a2372d24af17f8ab0d6a91f261b042b4b329cfe29c9b99bc4988aba0a7a96ad647072361b48d2368f9ecc33e68a11b5151b254f56a24f1947d1b6085daa4b50c75496a8316b3d968970da46d2e8d24e31d067b25683b0c9398e29cbb31d2e24e4931e0e236a7369a612f3)
(k 9 16 0x15648d662ad824cd520c32ad1f235ac1c166538da11a7f96a672383bc479c2416b0725c5a91aa7918a77982660e2652ef112ea97fc6c8d8aec461e08da9d1a5cbce12246b332c91c1c2cca79188d26454a927d7fc6de21870f46c61893aadf27d6088dc8c2cc9914eab8dc7414e5dae937276a78dc4429e4e8d98626ca746bcd6a4443e4fa0f655cd55ac11f20919675da09f2ab28a8d88ad491c0c5398e48d1114f530faf960888aac79a3446be56b1b11b7f9330ad14e8d0fa56a660e7f91bc42e4a92d46791641ccf4792ead1521ce6a8d79c26967921e0c35d12ef93ce3607d79c65232070f06d3e97a2d5f279c6d8213346cfa5abce122670717a46c6de22372d111549f42cca929e368d1522f582848c12a4ff18229de32383ccc3c4c142556222c55491118284bcd4e6d04c88d53c8de284a2217b252650911aa78d9fc79a223cc7f9f636c724a1f35d4b5097987cc943fe827ccb60e48c29de67fa345485ea5a31d0a54d4d36f98d8cf29c8d19ebd0a94697b1b88ad696029cff23a5bc448cff2d1e260ccd110ab29cb979c243fd5e06d65bc4c15e9522128d5c8a92354e1b4849fd671b0b3429522ad1b609077c846c8faeaa6230f0812f4a943c55c9e0e1528d14e9f2ce3649d1b7f8814251b7992b2bb1b88ad67a87))))
(br 98
(br 120
(k 8 13 0x25ead266cb8689729e261fd2d5042ae96434e256a9cc3065a1d2e6186b53cce0f2319652d332672d1414ce5b138384b93f338dbfc25e5229c7f55d33a486194e5b1fd339c87b10d3895aa70a7359762a4ad3dccc368ad2a666c38382a49f91a2d0929a56856c9d234fccd970506d51c5ec7e269e893a8f134bd160faa291321cda8f226ad5390709da7a52a7e570525683a1c2b46d5584bced3f13122ab935528a5a1e0f2f0919e89f2957acf8481b68f13116a5cbc294fe4fcdb2b0fe1ee7e23c2aca7479b6961528ba2c8d8711)
(br 132
(k 8 13 0x9189c1c2b61a24435a857b2f25e4bc2ae633d959412ae2665853cbc97a8497cc636f901ad7b6117b312b65e1274bd1e55cc5970511b26aa0c9c939f248849df2a72ae6220e7ca9c95a4eaba0cf4f20e661a4e8f06b46cda3e4a533d16a7978f924494836c9d573182854cbd0f09ebe67695a96295964f54b55c9c9e8539b4a9989f31b43bcc10e7ccbc514b5bec4d1a25305252a28c333d1e22c9755c4d5a07f2450f2f44c9aa722a44ed1e9198c1447e5e21c368fa9789d157a4ac8da4c8d90a25687d8d4b55cdb3525e528b7a96a53692f42be46188f4ed1b4993e5591b4389f21c3590eab3eaa44b94a4f8f943d5221c3a9ad2214a4790e73236a591e46d969725e499965851ea936af67b11)
(k 9 13 0xcb0a0c354ef321a3e94f1125e1fd3383a228788e95a8123a7ca85118991d52c41d0d53cbc79a5e14f2f819ac2f62286a1c9da5e29e4629d9f1315d3e9078e843d66995e8f386c15233923610e79838a1c997fc6d0f989614a45390f6592f21de73110e61c468a15661c4c7995661c144450e48d11898379e7278296c979238990d439074a50d82a4479a264c60a10f1b7c82bcf7233ccc34be0f3328ea9a3a186559e64688a26065cc61a6f21af382c3e72a920e87a2612389a0a5b43d524154f4891320e8995241d0544d22991fe86a268392f43507b0ccc898a183843bcc44c8750c1d52c394883c8cff20e186a97991b7fa1c41cf34ccc354c1662434558af48c1c87859a460e8707facd22568ff2ac949fe9183c4e832d097c35e619e55c1c8399f2f44e3a33c3ce1a91027d1f23b892723a56c8ec2818288d9970d4e5f243487843cbe263cc87226ab83cb68240c919f29784c9568f27dfe43cf93fd0f1b2568d8c33fd762368e854a3c7991cf447a56a5c1557070997f887a4f054990e4f443d274991f0524e8da1d56cb9881f48b55c4c27e9b0506d3e436aa69a86a1c9593d82c3c4f4d62ac9f8994d4344fd533d43c6e22b5)))
(br 103
(br 132
(k 9 14 0x17b312043e8da5ea44529725ebc41847514e308eb2f40ab454d65349134ad1f2568f4f8f62948f9792d294cd2f53625c9b1371f2563087b1ccea8f56b045a9225091315695a9c3f90a48a6c978c789a860e1133ea9c978c718e7589a8582f90b34699a0cd4787f3da857a2f4142cd408da2966d5983fa84b35ea665e4f4599372f0da6388d2f5221566d2f543131365387f2ed42cd83826c9397c348989d9cc9b9789b66a0425e2620e9b4bc3f84b369ed9aa156ca45153d1e35d9783692294aca5ac9c2446d3dc7c2cc9b5e8fb2fa583ed5c2f4ada3c145e8fb4b16a5c8bd4d88f2d5263e5371574fbc4fb3d9582ad29a59b43e94b5ea44a6a7ab506725e3e94a5f4517a56b1e271125226e63c942ecad66ca60e334872ca691428d172f99584b91ead25623c7d45a9c5c92966a864e30423ec2b911e9488d638b540847c65293685ac661aa711e8689b60ab4438d61ac61478334daad94a865ef3)
(k 9 17 0xf30fa5ec44509721733d4747d559072269931c639f5660f655c4c99c155a22629e0e95166509074ac7489a3420f3d23a83c147cc4d5644d667d12f44d421f566226b34caf5233920e89a1a23c1f51d4a97a9110755916818289126440ab44be0af38c9073cdf21570798889a7d2f1665385b2ed1e610b3418ae9751e23c93568fa43d944390521eca7c88b97a2622b50ff92840c15194a55a7987b1324a542bb83b348c8ad436923fcc718ebd3345ac367212b0d9e8828cd2d4a586a2c33542bb20a23e26abb787b0a782a228b0cd50aecce21b310cd7fc648996516b0d97c441ed424ac8b5391355be4fac10b911d4cacc469138e8faa11423eab43e9138e85ca657a919c8f312f56a0e2ca8fa1aa779ce41572383cc56a1e73115a2ed324bcad53ca59a29c6692b4ad947f8bd63a1a8913e31cce15aff3d9e71910d538bd488ab21aa75a8a763ce583031669990313394c1c266531350879c1455c1e62252a10a183ae44960eb311903d986672950ab59a226b907b11ebb2adfe292b32ae0a7cc94f324a284bb99c1d22171bcce4f91053e52f478ab3e60e79a4447847aec9eaae0f315a831e2682aacad13eb51e67f8b582cc49794754dff1916a4d942f960cb414e47c757214e59c0c2972755c164a056cfaa797c3414b33495360dacd53c158210d5c966558869d4cd53c8c5d90507d4898e9555819e963fc8d67258385cc8d2b25ea50fa5994b52c94958b39f8aeae65e1ed2fa5a641b6564be9623c9925ec13ea9e22f1))
(br 93
(br 121
(k 8 13 0x514b54a6222e42a51b2984c9c2350d53c6c60a228690d14f118d898a23450a788ad44354ec18791b1f255c9e124cd1f08d53c6cd73d24e49e322ac8f2e61e43d072e51b3fd0d99886a9c304ee1dcb98194186d663e2350d1872d23693a0f09949074343b8c153c3c87a3693c267a9510f49e1229d295491f23c99a125c9ec49d3347a1af94891f2127b30e221f261a5486a6c55a1aa760c14282af5c90f12f1f12f1b4d90743d0d21e86d05311824d60f090f68192725e128688d1ecc383ca542cd)
(k 9 15 0x4aa0a66c9c4151e23d058890f24e78c15962550583d1c4e4f12370f9e8a3bc62624e4ee1e306268f13d939970d46df23c478cad0f2771b1093c68f138884ec9caa733609970d1451830989893cc48786d93b06a628e5be3f09066a9d8288c3c888912226d60c9e761973113943676a9b06668f092d1e2618265d1e5619aa74444c6af258f889b043d8cd6094b2599bc60a9f20689853cc4f1828917c9131e33d3e63624e8da9c9ec158225d4722682c9c44de21b53d6096a27c8f3ea9e2221296c4c8da272929682a3a24a84c452908f9cc76274783aac948a778878c14f94791343c3b92b11f3347d4f056081f46d78cad0f1452d68e14a3ed1de3138883c49cc768e1b6531325a27a8f5c9e21b6532b17286a0b3383b0c24a8f8991144c98a224b44a99b4160c7c295e225b1360ccc4c96a8985ac44a6bc42fcc67a1434d3e59b1b20a78996296224b53360d1cce4342d51f11094a45318d9973d098aa4919296a6087ca829ccf53e95262658599129f8893360c14509661324fa44a18d83da8436a669f60b364e244f133448895429e266ccc48891969e22859a990859c91b44de3110cda091341666c14b9271222565296c4c2d63a11af133478a2666a66531b0a14c42a536f1a6a824b4f118705142cd94cce0eff))
(br 83
(br 148
(k 7 11 0x79a3425d0346d147989961888a64f3468f30b6c34455aa911b4bcda2ac36b0d1e1528d1b60e282ab20ec3568ad0d62972f86a345686b12e9b46c1c61a942b88b1ac97a770d4692f4ad866d79c2441c1ac8f61c44da2563a48c88a0ec34681b60a93116828f223d2a23c7336aac2ad1ec356bc497a460da991e2ad0f136c1d86cd)
(br 158
(k 8 14 0x1e26b2125a9e2ab2363c4b555cc4334f19190f1b586424f12d5570d20a5061e3e6120ab91c4d0578866b0cf11ac474b59ca1278aae0e2768799b310cd86bc49c9e31d8d8296ba4edf252d1b13f3b2acdb091235591af12a455827ebb3b8d843aa612b588a3c2acfa46d5216136cbc1f6ba548ab46cdb118491d23441e46828912a6227d20a84a3648e0e1d6226d7890f20ef146d9a9912f78a360fa66bc60e272ab13f1b879074bc2b93f1b50427d2a20e97a36872acfaf186854a1c93886ad67211f2f849e29f12f849e2c38283693f1b01ccf31b4f956b521e2a636788973c5565150f619f62243c669234bcfb451459590943e768f24e91c3443c83c9cfaab7cb04889f221a8d21a55be672435075048fa37115a855c3d0d11143caf1b6092b1f32508b5c957274341b51a97c6e12f3)
(k 9 14 0x12313b8499af90c3988c378c14438877c835a1e471b21218697c15e28da6491a0a84a8244d2325e2253e48c891b5870578ab4978f1335864c449586f1828789ac5a931668c378a6e470712a1f50e46d9a10ecd83a2684897a274d4ec2d4a512f9aacaa09f4c212f3e96d12878688788d91e8730e274d27630e260de519781f4a9979850f0d12b84a3221e3630c244954fcec8786b35f24c44398630d5a27c8730d9a8f15ac715a2628966bc43e48ccbd0e22c9b4f88961c360ac10a91164c536958793118ec18288d2b445a3c97a56458d6c7102369f2b911997c6e12262a93050904b4aa0a3065f1916a1ad5210e6160c6e1af3089ce5823c64a9782ae273909997a26f18e8f12121f4cd23de325212495e2ad093c6447c24f14f9093c5564c46391f0961b060a1b4a0c34a930c5494b4ecda26de28dcbc78a36618b5212505e26d1e24b9f557131454f854d761e13b479566d8489f78c162243d0d27216a60a6e072f2224bcc3a2c15e71f)))
(k 9 16 0x46d030cb3ce1a4bcc38888ea1a4697a9131d3330e0f39236868f346d3330e0f2d11e569968392f30e22f111b9e92a2e44b88f63aa4a52b65e1565ccf431c6d8394a468c73da5426d1a2350d5c95b2f79c2488996798f1839471e72741cf6494cb41e3a3c44786126d8ea925a2f612b921225c8f78ab65e41d87050af9295a8d8af414988a14bc2456c35e6cd24a257034265e8d87b09daa4b598a3c2b52f2f8291b1ac27697849092d6372f1257884fcee13058891143454d152d0f24ace44bb34b5798a0bcd110b33e92740d7b25027d6655a3cf33e891a9648e2697a3c9ea5ef35e93d4bc6195b9ac4c265665595a9542ce430e723fcf3416624952f24a97bfcf3a0859957253cd232d11e338ab92a5e13655ce498c6dfe8293920693d05e646c23d572721a5ece44161e4f52f8dd7622b515e5997a3fc5ccbd325055a8d850ce53104095c40973030af0d4dd044db0de6cd12e3ccff2d5361ec4b513334aeff5998626456c1433a0687a668daf53e0b51f4c3889e493a5b05097918ffa0a231355b047f91315aff9c894a82ad9795d8d85993e55d570515e598c755bfe4a234a5956ad28a0b6ad2cca5aaeaba08adae9f46095e0fb5d3f8da9988bc5131f)))))))
(br 130
(br 101
(br 132
(k 9 15 0x49d174c4a50ad5ca5c25e8ea957214a4bae57a0b28fa5d5b2904dacb3105ea3c54bfc813c6633d3e822e81a99fe78934754a42041450a5aaf66245c9f609e33d4a859a54a51334854a975caec38972304b521447cce27e4e8bc7415678cf50e6d4a82e667310ff428da7896a3fd4b3d3e8c12cc8f89e9f64e08560c7e2e9f1827756ac455902608ab25e7321de2134b115626cb45594a43cf4789562acf19e8ab589f66254c7323c8f8a58baae321e29724c23f534ed2eab5689891eab12f43acc4f4613e4b143a9421c93a2a423fa5d72f725e4f93b558f19e84fbc448676ab2562b65e7321c90ae6b60ad90a2355267252424846d96827eb7219dd8436a221b5633d5288fa2e97d2c5863f3b1ef4f117368a59b6220da875889dc7d2778cf5662a65cac278cac589e33d7c92b12a549534ad4f3e93b14a54a7c5494b5336cb43b83f8db539588727c7f0da97a7af42a4b52e8559fea93c4b53e87fc447fa9447927559e28721e93a5e7336cf662c5)
(br 127
(k 8 13 0x11f047aa66245e22c5125838a5a7e2ebb1259d8429fcb591c0497a8e8fc0c97a3a21c3fc1e468f8819fd5792bc4979579d8b113b2f55d079492322e2c46295a2b4c2549769fabcee02033ced3f178f858c5c8b3cc4c96a45c0c4d92a3b90e4044aaec8fa7498892aecfa52b153e1012e53a494fb5d2b5633ba3c842755e4ed3e264fb2d6b63ec16a8f15a9f44847b05314ec044c5527892590843acd315ab142750e18298c5c98a72fb4953eb1a382768a5aa3c274568c5a6c85f692a7e3e264265253da3c9ca02989012633db493d4649ec5c60bed01a289294a951f4369254c53a8990a7d7727)
(br 92
(k 9 16 0x94912a50fa86b14ad10d5289b56ac4989762cc8127a8ecc5ee2661f60e1be3a95589612663dcbb8bcc4a7a670196a1423c7725de6101aea64fb4ccaf41c939014c61e40531999dc93a5a99a5cf64c4f710f98933839dc839fc97a2e406669749888a467f25e8bcb449d234bcfb45e222a727113178091758d1434a0258ccd0e18c589174ce0e3f91d15a4ccbd2e9313b13249d17472bf333b8185172f4b9ec999234ed474ccf61ce5e1eca39ee99a95628790a74809ee4e9013dd2e24f3b10f2f09d43c8d161ef1d48c4bc7c4e9238e91f97c8532062a5e5e7b13647e761de4e9313a276422729d8ea45a76468799bc4478de314f7405564c50749862ce424e4f110936293b310fa5693b213487b8fe931bc263274858a23ca590ab37ba1e5e4e42ed03b48bb9ccc42ac931bd8b2120f018e92102ed849390b14215264dc0410b2b08f3090b3b55bddf2b5)
(k 9 15 0x9355845e1a19de29f5d8c15888fa663f976c107d5daa449976f15e887a3e1dd625d9f43b90f2507b3b90f3315643c5d3a13a47a1a931034ea1c3e60243d0358aad6a12347de2ad2d4839e219d1741d525aa4c549e24a96abb1e22ad6ab1091cccf68b85a9fe0e2ad2e9d8ea6c939278885d87d4ecc45d84fc5c8f9ee9e9f53b1122e21c889f53ab1a287b976448bb0713daa64fb155206d3e9ec3ea7d3b310f618a9d4fc465a21a8ca627cbdcb124e4449e93a44cc5ee8f5a92f25c870939ec8720e669f23e27c8799c34098cce4f0d4fac44faec4366622f0d4387da670d4651ef7608c510d7b98a4ecbcf9049c9e1a4347ba8e7d4eac42b51d948869f53a2ac99c3493a3b2962a5c4ee4e8f8c59993347c86a4a7d24e893153a9f90a94113215d843c356209fa2848cfe9f78c055a157012c56a3ec90ccd1728a9991f90c6420f2788a4241de23c51f20e4ee4333869f44ec928f19ec9cf64cd3d22e93c7c93bed3e89099c848f8fb233d91f4fab422e45e470d4f87d48d624ec9ec5d07267239388b9f74da289da2e9741c99a4f238ec053a2a4b503ea7e02889118bcb4868fe14b4747d572109f448d247cfaf108f25d564cd0e51d572026d28f2110d90cccf607d80cb443d334ece445d234ea1b213c53f27040c353e23d565a8b525b012c3214ec758aaf))))
(br 121
(br 97
(k 7 14 0x2225dc1e5a87857aeca2a9e4f3d0c5131436068731c486b7079f90940e5621a62cb46390e53c0e5e29c5c8774a93162aee4f2925a11ebb29e4f0119a4287b2ed2b5786286b26d3a20298a3d770715ac796ccc33425711a6ad51e2ecab22455d8c7f97230456c852d5599b573b840d3a54d1456d565c8224bb4d4ec8455a1a49d214cd3a1d50fa2b054f1f)
(br 88
(k 8 13 0x4e486a32436623150d94a2c3895a60a9d252224ee32b513d4351f10d4594f299d88f8fb3d4368a13a9b2727d182a798c3c31d0d528970d2c12d419dfe7d13386a023ec3b9f4f69d4d83ed3a86a6c4ce1a434c752cec22c7d3b99e7dbfd2a0c77da75720c30d25cc714e4bae44d92eff56c846096a294ae8ab538c77d96a95314da2acc72e442855ad4859ccf429d5619e53c6501638915cd74fa3ec7d2444e4579ecfa2bdf6b94e825c8b52b045c8a73ec855b2728a9488725c8fa6677868434ee9b25d5a1264d8933b89b4392f33056cce428b10efb5cb34388cd4d8ff0ab38a9cfa4c47f956639f4559ff3d4a88514a7d1364bb357224a7d1fe558db3d628499dc608daa7116c725d5b09)
(br 124
(k 7 12 0xc186a6c8c8cd9893190ae4639723061a174c12bd3a15e9d15f093067aa721a5392733492c85121167d94f3113114e7dcf5232713392a7b094a85793199c8572bb16a2a4bd4d94e16a4e99a4297b2748572cf1525799a2bc3ec5d4eae42bd72cd9084853a5a99ab993c042a4b593855cc612c5)
(k 9 15 0xde8392e43a6c4b897378a92e50e9d3144b8bd25d3612c8b09645a5c4ba6d4a40d0ecf08f1fe0e2a45ca949b338951213eae52ebb14a5ca4e8488b116cf47c33d8a4e95b2981a9c868a72e4ad94a328489d18aa9206a7988bb2b44252e67a6c81a9d8225c4b99e9b12e25d3625d72bb136274ad5ca9c5c84bae5322e4cd56a4e4245089276622125c866c8509a3cac539760fa47c653145c9d9e4e484cb484cc58a2424ae4ea726229e42fb8f88fbed2d03ad154f2780884a3ca728a5c92b1728b63921426b6cf182176ff1fe29e770d90ccc1727fa5c9d972a790c7c84b165e3044d89326d5a224975cc845ccc415ac72e64298982a71f64d95626cb94b89b2bcb953c7c3e8ff3351246521091a29ff314a9215caec5a8bb7f93321aa926284af53649c63c254e136ff12ecd5693116b111074cd3a24c9766c8572cf19a0cd7dab6422a429eff54a5466a9ead96c045a84c556ff24a80abe5a274af2225aae67233e12c5b29a424a9d5583361a928464ef333e9f69d579010fb3b91f24298ccc90c04fa9d548cf19b015e8948c14e894a32988fb90bfd9e26e02a908f4e8975292520f337f93d84aec425763fc7fa3f2149e02ab4a833d7a911f64894b2129e7d931406664f499c650d3ec819f643e67311f7119c89da3e4344b97731b2ccc63bee429d133266528083b95e4dcccfb90b341f4cd5d99f095c87d99f0114a888af082348a93ebfe032d09b999f6c112e63857aa433e92aaa3e977fa4e49c4ebfe4a1dc57b1df72113b8690d494fb6790d53d259484bc34929f7211f72780b3426c9ea5d9f095685d888a75721232757ce4494a50a947bfd7614f54bfd564cc48c955f2d2628893193c258a7b))))
(br 131
(br 150
(k 8 13 0x1272b26c126b9679febb157958a4d6e463fe964c480c768eab12933d36404c533d5631460b3e2648c2bcf655b14f714a89b3e974f07884e91e7b66c8cff80889cbcff5d87ccac5a89b4e8b3295e2639574b67c942e5f23e67b1702e5e29b678989e29b2edfe09d334b94d880b355f230f14c50d4db3c5785c95b654d976ff3d813b1733e629b043a6e4626d9e2629b8bae5f23fc789ec60a4259d6378a6c899febb97ccc3592691823cf63588723c6f4da766610e4d8b547d6c498f116b5b47cac4dcce020eeab7b89d2a4549ac2446d2b6b5479722b48f78cac958a910e6d2d6b6ab628ab26caf12a57e5699a3d76c3)
(k 9 14 0x13147424d9e30c935d93526b11404a58bda9cc55727176559365688693556c9e221570f177275eb048099e33d7616a61a14bd7b857b0e1e13626e9285136bd16280abe66cd0b92b4bd2c666618a9b1449b3e5629c88b3d5624495ab6b51ff335d84c5360fab13dc8c92aa628e2556ab1222a728eadb1646ab14e4997654e66c3878cd53c66cccc37bce424a9b2e53a21a9b29d9a4c87f986ab1337f99a9b1fe619561fe66ccd370d56892b3cc318aff888c52949b054a558ec31394eae40f69d5ca642d5722a536ad09513a5aae4c58e89d0eeb90fac7618b930d5b2b4984ccad2929695d1c1ee468b8c7618629ec86a6dff3357c844f54951d560bd67a6ca4a225eaae7230d1128eaf90897a622454792cfc5382f523475585698ac329eb622e915dce6264bc49cea7c99aa70cf9399b2545c334ad94a023e4c51b67ac395867a6c91aac8518a7b99ebd2bc979ee486029919e979112bcea66a9c44443abe462450122747559273359f2518a7c93958a0317a587fa6cc30f638ae45c94e478e2cd13661ab40f6b94b98610ec34045cb3d3685172435174d856d727b93836acac511e9d256acab586930d619e7cc9ccd44cf644cff5d91725f6719e5c8f6cd21a45e62f94daf666f1))
(br 96
(br 86
(k 9 15 0x12f4a4308ea9ea5227b3b1ed1ef711e7db3c1f745808849ed9e2122033b90a7299a7c8f1f68489ca4292a7c90a0297999ec4791f404daab34bfc27d4e514a2bc5621a59e4ccf10d29d28ab111796a66cf7f89e8818fa7c25a8fcbd0225d1742b3c47e2e33ac6129b0973d93e23d562ad2f08f30a7a9f5384b6128f039c25372f21a4251e9f6787f836a0c8524a7b78a7c4ec96424f69712e819e29b0f131e2281a2d62a512e53886cecfb277013dc86ccc4dc7cde25dfe3dc9b0ff0d30d99a5cf62248f0abcccf69723e2047b96a6d9e4850924af107893b57aa925464a7479394b61b3310d96a06cf13986a32f710d9d847c953396c044952f9d88f14d998a745e8a90cecb623c671e31729d371f4fb3445cfe31c8f03c8db114b58e7f9492712b49d1f2d80831d1f2d9986d2034540d4e4f481c3488bedee107450b63fc9d31d361126d55d5c3f92b3ed0629c3fb1d372f05153a9b639ec31e5a84880aac7b93a3e3ec3)
(br 74
(k 9 16 0x9f13ef713d4faec2f6665a90358897c0d4e4b503678bd29cb184a1c4f96647d4e2c5161624ea7df62c4cf0e647886a5f173ecda18e669f5d859896aed3b2509d4fbecf64ed1f09f4ea2ebd1623d93e67c0c3d89d4fcb6260f6bb29c9eac429cbb9e9629f84a4433e521ed3a21c9f1ee1a6389f78881cbc4ea06b120640e5e87162cf0bda292d868bb404a778a7c274c7928bd4c9f67b9889f0f19eaec78ac6129b0836793e3c4c73d92f3c43db1c575621ed2f94c360625ecf07f4f8f6bb5ea945986725d360874dcbc4d9ec998f64cdf69f4e8939ec4b64e424fb2af33224ce2748919e2e9f5d847d458c91798a7499899c863e81c35621164dac4435622673118e26e6725549ed9e25a25a9bab84d93f2da6cc496a660f678a6eaf4580bfc8b9ee2574518e7b0da1774d7f94d639274ed5c7b89d538a963cbc539271dd768f8f82a6668fa74ab95754c0427e2e23ceebb9689d2ec97a9c55cee6392f53c7c4ea621ed2f86bde06c3)
(k 9 16 0x3690386a1c13e97a2f2786a44c311147ca64451e09f32c3489978f94bc23d129f13e7c91140e5e878990d07e47c0456d4b298bb47a243f9254186906980ab26f44c7c439130361a7425e6d06d93c44368cf038c88ca52909e2651e290a331f24e789459ec448cc0e1aa509d23e323c49d23e0213e9c94c2253f5723d2f868a7ac244c3423cf111e9d92c04d255c8f48d2f12247912cf27613a4cd1f3b2d88f12197a25769f21a4bd3a2ecfb47b0e3e3c433cbc94c943293b190cfab8832265f0d81b347b8873fd128084c922bb047a7cab4888f4bdfe895e813eb132c343a8ff19563192330111f8b91f40d4e40c47cec4067697c5c80a3e5d9e3254fa259ab325a5a99a5e84f99ebd3348f87b81a669d16a6697a718c829c8792a7a21c97a9c47e5f1798a7490a0630e5a8c88b9bc87929031031f2689f42b341ec9f13eff3391f4f50f4ce2ebd44899cc48f92f11798d5e666914e4bc698ba246386f1eca731d528b99448ca2cbc459f653ced2d3c62218e53c7e0624278c7c8fa5b3334a944863e99ad422f1f0f94c62e5ad2f438f7334e84f93137c5d7645cf11e29cccd9ebd1866792e17b3333d0e12197c7d4e07f1bd7b2f55d1f8bb361a4b48516255887c450e3ecf61a43b91143ac490952639edfe4b5869d069969572ae63c94f11770f98af42428f994ee42890a1f4745e4a22eb10eec31ec4348f4490a9fabb36029b)))
(br 136
(br 86
(k 9 15 0x33cf721a928869f66b2709d6299e7b8f724e7b99e3fa1e9d18a3fd9eb53e89318ec31867d9ec7db3c679867da1467ad573391727f8ff15e7f94ac524ecf928a533cf78b89324f0112ba9aaea5ab6c53dd872d0fa162c7435291f6558fb869b54a2744eac5720f7869f48690d36a9445d3a5aae64e1867dca42968eadb147db3c536771f7fc84899fe49c8f8559b54f131628fbfcfa21b4d06d53a2f5549463c4c62a3eff07f31e4a1ee9f07eb18bced4a13948563175c852ca424f5b3e94ac53dd86f10a59795644d27678ab24c9f5a9531265399e808f1448af44d3a9f23e42834a5ccf4e94747de2b119f2f8b81166d86a92f716b53c4c80a3e47cf752d2c8f8459b64f5b2528f9ef2361854c7c97854c644bd9f5594c0c5c81ee3e9fa5e6d61bddf7450c727d627b89799d1f13da2839cf4daa714e638f14fac423c55a2cc25553d36b142ac7b9da8a1848511e559b67af7528558979b4e694cac4acfe157174ac528e72f36cf51f4b839cf4558f73d834ad4ada8e9e9b53ec51364b8f14fac5660f647d1f4b4ac1cd4badcbca587b8992f7dd9c47c1b51f273d962584b0d165e7512ba38b5a5c959f09)
(br 61
(k 8 12 0xc747c86ac46192e10f589f4fb3b90163a744b64a7da12bd10e6390d3c486b1d625d9097b8528fa851127ba44f127b095eacc619f6638f221b2947e42849e23c4fb27a67c257a48c9199f273fc86a029ecec63a1e939e29091f23eff27a8fceeba990b7ca493d6d014389b1ad0147d8ec33ed3ab9186187274e84eb0cfb4894b55c55e4e1dd524f54748c965a44c1deaeff0fa5296148c9c8995b93b0de223f253ec56e1a4343ba764b27186929f6ff9084ecef2d0ee2649da46c2bd0bd488a927689af6ae0ef4b17a9da275736cf612c5)
(k 9 15 0x19c5ecbd190975d9627b8ff2acf14959e7d1e233c9727e5e3fcf133a2496896cc56b0116221278ac42c5019da7ca61628733c9f339293fcc797acc25d2611621ccf29a74d22ba7d08b8b9f69d5889d224a53c5862752d57443926bd16a21c97276937bd244998667bc65eb91267f8b307d59912bd2745592d24284cec677fb153e2e49d1b421c8b5c833ae56a8918e1ee9e9fd721b49d4f54ea5121424a75289d44b158618ea516a78a2463898b0d3aa718e2edfeb30a525d262d4bd0d69d4388918e45a9586b914a4890e6185ea4459ad57221c9f14a44b0d3a1212ea7c877fb165e9908fad53247d7a13731498ab24cf71e28492b96b3c202a743926256539f6b967a749681b64ef15385494b2d84b14d218e5aa6cb316aa731435909212b37dbdc093a2cfb4eae4898bb93a12b53a89d18aa917a3c50954a6d0e22c4d8f13dc8cc9d172325a9392b7893d848cd4acf0f75289dbc5729384db3c4da961293978ff29413a678915dcb64a7d867cf612bd084cf54e2329ea9c84a4ecf27a49e32f73ea02b50a5976912a452922f1928388ee911fe7d5a85ed846794a1e254ced4b36cf4528912a59f2b84b153e2ec8788993c0443d27246c75c8f143d4e9d1274263e424f153a94112b52767224e9d0e23e95b44ad44ae9a296966d968a5aaf131162acdb277886d84b15868f)))
(br 86
(br 151
(k 8 13 0x1273dc31cc394cb4619fe5cad4435eecd0da12f1f2cd2b0913619e8512667ad57233c599f6f7668b3096b351e3352631d36cf84a0412e931f70317227cc73ea16724cc3ed0d7bce42046d49ca59a1272919e4bae44bbfc4bb1e12b10974e94e3edee43486bdcc533e5a1ff493145992e53ca4959f6cf0c38694f7dbde06186a71867fa7c4f98e7b14e212c767a6c1fe6f4d9093da5e3e30c4bb348f8cf7dd144ceaa3dccf7da3eb919e4fc1ccdaa5539334b8fb7bc345266625c36a9e7629c39a5e56294cf15236a9df72949c8411f4b94e9b379091167d11f3dc96458f710d7b9498fa24b6cd26c22dee4496222d8aa54f8f71ee8540d8623c7d25cb11095eb14639094bc7c5299a61bdcf620cc322c19a52c364f5b044a3d9a49d173dd4a26684d6d2f3b23e8b94e9b1451866d539094bcad26f1)
(k 9 17 0x25d272929c84986c507b27d9a18e7b61bdc5ca1224c9f1ed9acf14e7b98a2f8b513ecd449471fc66bdd661f631e669d1333ed5ec53dcf610ab9424cd0a723e267fa124d99a6909b89a124359a9f13393a268491349d9a7b678a716a45d238eb145c99af712bbb8b53eeca668abc24cd4f893c24f6cfb0a043dd6623a9b2e449b359e47466a7cc30f73493f3b0c39489f99abca61127b9f4b33144eeb65999efb3386299e7bd3c629eec30fa628ff29b3b86ccc30d8a3fe66679eefb3dc841673d0f7559270d8e87d434b323ca71494359af7212c54f8a73dcc50ce4cd1e62a1a89618a4a1a49ccc619133ea12c510d61bdcf6f10793343ea748567891bc467a747f9869199ecd0cd449662e4cd1a52f3b099a5ccf8b986599f65243de929f3ea14a613e4992e59cec1f5e22cd0a2cd9a8b26cce0fa9d21e99b345c8fa668791f69d0f74f92ecd34cec849865989f31df622691a67493ea1484986274cf3dcfb030b9116cd1f5093ee764cd2761a4cf6b10cf9ca5a66a1231d2333c3fcc73ea1443d69948b333e72cd14a31d6667c2562474c3099a6d2b87b3430cff49ca93e826d52ff49cd224f0d14b4acd28f66cb60230ccd1f6ff0ff998c72ae3ea51013153e58acc3364e869560ef4747c2a4cd3b84ed364f337f89d639ec31e1226dfe3fc4f8fb49cf69d66b3e421867d1336193ecd0ee3f88b13e9b3389f18ec347c8c6288531d622ac9f3facc58a669484fa6cab8fa94a691f3fc49d34ee2bcb31de8e5a53314724d9b21938b1639ede325))
(br 146
(k 9 13 0x1010f180976951e24e99aa7097a7c53b0d3a55b142729d2d4cd988c311f61aac61a5eff909311f44bd4ecd78a2453a6212949a55e22ec47d36c729e5e255172bc4db1c4f51f4c61213b1f909e2a761a945ea3e484f180931157213c43c5561ac9354c044faed2a176ff10e3ba7430ceeab629ec78863cb5213c602628485014fbfcf15d90948462a443ebc54eb311d5a99a968b318af916acf8484f98713252cd19e7ccb467a3254d4733df3271f24b4bd67c242ce722f59e33e5a23a5eacccf84d85221762264ecd19e2249b99ce4137653e99a2eccf5e98b0919e628bb19e5da7448b14ee274cd2d45d95691448669525dccc4998e274ef1f18ecf4dcb66223b2708ebe4cf13b8eda64eb519e5992b87b34938a91367d13a26d52697f84e90a31d529b98867a8e9b66cb6024fca749c3fcafa394e7f19e8f8c533e8e2971f53855c7ccf93a44548775d91f53ccc5495e152c533d5626c5499a4aaecce2969d89d899ec62be495b3cee157131f267cad4f570cf59895a9ccf52b1de28f)
(k 8 14 0x3149e8bd6291748dee8fae4112cd5c9034b58b294249c99a848cd7bc64122b9122c59699a3342e59af78c859c749133425cb35d8b37bae425cb38eb167229cb313d59a5447cbb3d92e1ee4d2f566b90b35eb16136117a8f8937b8f747d29818bb206c513a274855c84d2758ef79c91f3dd2923e21ca7818891bc937bae59a2e4a709749ea67f8cd5caec66bdc3696a2e4bb4285aa3cb9498a99febb5ecf4ab99a24d7b290398ce35a457ac584cc43fe324a4ff448ff0a549b1d2a30c61c0c4b94e930a70738e93aa549853a75872912e47c6b2ee06ff6288730c7b1362ce767f98631c973dc7c166f74392b26c896191f3dc0c5398e2d463a74639854a13ac73d89d3352e935cc845d912136bd117449174aaec81881a3e8966a9e6219a4e97b314cc2748998bdc2c92a5ecf43793d25c89243314989b25cc73dc7d72f1))))))))
(br 120
(br 98
(br 101
(k 8 13 0x435112027ca2241cf9122a2c8e4a22243cedf6af133839332432d808a6a2e1a484a7a6735435f224c36aac8b3ee22b9097cf6b659891838ab21a4ae7a7bcec25d522f4874fcbdf30924247d07a090784850642505218d92d46c9dc86227d11b059cdcfb2151421d669188bec3e5521f43fa1d3e10e9f24e43acd073e52a27c49d3e43acd0748c267a156870872c53e4e92a531dc1f56290a245493b46d660fb4526e9dc25f291cf490858a7d6691ab42a67f12a878dc1e4aff)
(br 86
(k 8 12 0x4b5250f796c5c4b94e25ca755921097bee7a6d4fc4427d661569dcf52e8b82ae5af739c245ea0625c4baf443562938b87b94f2114e4b5ee589b48ba269da5a1b68a971172c4f79d9fe22a507dced3e25d47898929ee4613f134862eaf21a8187b2ae0e3dd23295078b856d170d4942bc8b3e8f60ce891ecb615696bdc8f29cdb130db090b229e26534ab45cba22d622ac8ba2def4588b0c4793d18d2e49d174f91315e61921243113e8579d53b84cf41fd664f847e772157c94f61213dabc25f45486222434d92a7df6096c1c90c44fb3d242484b13fc9556ff)
(br 131
(k 8 12 0x932bc2bdf2548db4d2f4425f22123fbe55e5e821d231312246c26233d236888ab91a2f0d035926a94b88bc6d661866b578ff30d7621c971b44ad2352c69439ee7f55cb4678af618cf8d8a510988a9c7fabc5295ec335892bfc89b0d7642461cd5251872d2127f12744c52e5affa08f922711849866d55a3c57966498af618932ccaf25849986b12127facc8b92d7f89161abcd62e51727a96c24a993d7c9f4c322e25c6f84844e233d3e986499b49893d2c5fe4b4589f33d849fd5685033e4e97c24c388911226a58a999cb5fe15e1fd574112390b0cbe14f96848c4e2229f2d7f9f42272d4f6224b5ff0912d91b0cea444af10942926227095e8276427d4255f3d2664be1261c35f21867faec215fe2a49167acc0ee9d908ff3faaca987cc4e8e9192128f137fabe4a7b)
(k 9 14 0xff2764ec538ef4b91c345999e4cc9ecac52e1a1f4af9ecedf30914755dfe7c857be67a95c4c2bd274ee468093344df24f41f67b257f93525e9d93b32c345497a2f5ff3d8493d0ff4892d5c93d84984329252272d448a68aba0bfe7a7d09abe61214f4bc24a7a672d0ab2c693257f9254b62e5342c6c4ae1227caf7d8774ad233e458956896185989d6794c3e562770fa4ea264a4bc44c4c2ad8689bde5a27627e2613e55d05fe7d1728b0914f9fe5155efb0d65c9223e8871ee43a7d662af2b4bdf21f2ab12eb125e9d9223992f46d0e9f67c244f891578f94392355b0e7a19f0930cff09ec253e618294a967c24ff30cd72f25630ca70daaba58910f984a47459ea1c30d124b6560bd4f90e9128e53d1418cfa1f53e1f5563e587579ec4c4f88fced2713d3ec4d5648d4e0f99dcf612f74789728e8713b30e1a96c9c61bdc57a1261843b0e1a650da4887fc9454b0cfb909093ec46c94489870d58909156c37b9dc3e9f6619139694730c5890e21ca3ac55f3b10e909632714747e42ff28f139291322c89bec2adeec386a247d8fb2e6762e491494a389f2adee7d0f74f95efb8989d95713e4b95721a09f45987d153452455efb7f9233fc2a50e51d5f136191b44c54d7a559fe9dacc5c8b34884b93e6d588731f49154b3c9ba2651454d5e5ef984cf4f711))))
(br 102
(k 9 15 0x8914e45ca72267fcf576950a640d4e47ccf4dae45787f99e9545d760898fc5d0924667c0d4e10d3fd9ebb2bc918bb7f884a1b3b3ec9dbfc86c8d9eb347c9486a027c8b929c53aee5e26701918b32bc9d2ec2cd2b017f84a8ff424a7ab922b309bb2a6a3ed2ab907d869f629612bd678af22ebb10392a9c45ca75da54538ff9ea3e207352559eb94c901202cf2029b2bcb10895888bd5e0222e91101424cf5767acc8f858a5e6648c579334bbfcaac5e0245c9722eb322e9b67ae50b1b0435013f9174eaf53e33cff0fe3bc5c44e7a495fe2024494c86a029290d406ae778ba7d7611b86be42c45eb3e1a80c8c9284eaf43faaf1f86858d1603174d90d44d1b21a808b14064b2309f9292522602ff13e404bb4a88d25c7b92580a7d122af1f24aa2c0537175981375786a4b1721a1354492c52a6a9b8b9014359f1f10d496470353b042f536207255994e214bd14ec305eccd3653b3df213581a9c08f5ca6d0a26d7b3304dc354ec314e136cf1fd6657c964610ab32548d8954cd772d04388567c6d662bd77257f8af18257a9cb31015994e6b0ee2cd7a2655ebb12a9285ccb45ec366680a6e2f0704ee3e86a06b11322ce9a9dbdc59a9b014f90314a80a3c97c7c8d87bcfe770d0f751d4afb4989288f1eefba69ec40d62435eea561841cfe7bacc97202af092c7e0647ca78691b0c60fe679dc96029f20e8187586b0e4615c9f2664cd167da74599090ce3bc953e47d2eb1092a3cb33d8852be3647caf7dc05fe3ec5b22c93097aaa0e20e7724e1b33107aa967292921dc9386bdca284fcec59abc9392c044d8fb33843536c1ab89b0449fd66fb928931829b97c7e2ead)
(br 134
(k 9 14 0x49497899cbd9e7ba9467a468ba542e4bd979862e59e30caf20657ac64613b449eea51258f99e9b13a52ae6227b0655e9133dd4a2ac5dceccf4a89d126a547d0133d139284997a9d987333dc46d7a2e52acf7c93329c9999f0709b2ae3e8099f259187512f679eefb19e5387d99e755c9869d0a78993b3ed9e3ed3b7ba96228f26a495353e98622f3111799c4d3622ef725e8988baec4265ecf274ca9b5e8679dc5d93a67af4404cf44d37230f74389ac0443ac6124b4bd4051f4dc5d2a20688995071172c33b4bd9e40d629509d5e93b48c97c5e3e222b123e1857a1f6232f67a6d4ac112f5da022adee1ef3b0b999a4b231f645891ac64b1d4e8772cc9717a558ab24d319dbdc9789d93b43ccd622c5337bbe42e66627c8758c8d2acb0bd4a9627b852a4c65852ac452bdd274d1eebd97897d34af045d35ef036188dc04f747d562ac4aa4c93a7e4ba740f73f3b98e4b94ab127ea689352bde7630c89a9c3a94a2ad4e14b3b09d55c4e4b1f13b3ecab5c88b61852d16515f72f12f45b0c7dced4af7888c322257a9c196b15c94a61ccc4bcfa53897c751392c7c4a91d92c06465249d0a5a490749ac452d13ab860a6e5f1f15e495624952b0111124cb3186c125e8a1457d9172f52bde2ead)
(k 9 15 0x137655da5258a5433d36539292c52b1b444498f78184aa6e3e2148191e2c50acf8d91f33cf7226909ee9d25647cf667ac622b90c74d94e2a4b329ce229e26588b093689c7c31e0649ca4b14ac94819f64be3e40c8fa672f4848b92f1326612f3389a141173347dfe7da553a25c94a3ea520688a2d4e47c7d5542f89322e9b9d99436a142ccce5391f40d2e8b91f3ed72952aa51d6625f114edf64ec94a2e9dcbe3ea5588b3109429f4c3036aad0a2ad2ab911f0dafb11345a7711b0a95ee0b3589eecb1ee851f68f87f59a56022950918689a3a136ff13661c1e669d12f8188f1f60e45c22627117da9c484c77fa2e44d173fd829f83f98eff91c7ca593329c7552d5230c659f659a3eff9089b1368fbfd2b010ab11245a9c91a7e2627dfe09d1fe3f231177d8fa45cb20eeff45d2ac12420feff2cc1c23e7d22e953facd36206499640eeffa4a22819f429d82fb6183fd17599fca724c27c8524cfa444889ed664ecc77dd1c4f927330792153e4253b136ff3f98f1f52ac64aad1f21372310746d0eff8082455610947b3d364e9d420f334e88dbfe0226c8da233d1094dcbd9e2cc299963e52383aadee8523e1372f679077ba9572073848ab5c94af756848e0219f4f4cdff1b07f918cf48e9e48cff99c1c5d93b131767cc24948c14ec5d2a13183a2e84a5441c2129b97c459eb919609563a6723095a5c5e0f019a90119e33e228989d14a0859ec25174db3e5e1f655c45eeb90a5498a55d99e33d2922e7da745d99e4ecf44ba77018da5423699c067a27abb2752a27701080a1556b97bb2c7da024eca2a027d12625c8f55ae43eec2a57bab63abd))))
(br 124
(br 98
(br 132
(k 9 13 0x42a227d25633e0e285e657d3b21cf388a341ec8fa39471deba3fc8f1e67f8a147d1d1a1fe1fd112851f4711e23d43335ec944bc50962858d93b26f214bcf78881fe5e1fcaf1dd621cca990cdc9da2f331562ae56f7658b14849ba8f2b83c7413b4388797d863646c50a833312f506660f2bd286968f141998bb2acafa59c60e08d24e9ea713ba7a1c52d4f99c94aba8aa094bb0c5de610716b3943c6c4b9725791743ccc21e2ef765c344297a2cc3eaac95855a16ca9308543a2e1c4a0a3c8555abc98af60e0e65c94a932bc498b92155e55d041e5265288555cc4498ab578ab42ac5e61522bc499cd0b1d14a5793343c5c214999c62f411562aca52e4878bcc42155627dfe5297257842c5d0eb1256586765862e1529f176957fc859611655d2e47a94799fe47a3415ea5a5897926479973b4ac90a568bd2d2e6d0fa4852f368499b44b93e7d6588bb2c5b12e43887499b50f3883ea274543c979b51ea913e5591e24c9f23cfe1f73744d171f72fa289f3dc54893559acb1ab8ab2ec8f87a16233d)
(k 9 14 0xb32f44f9f63621e7d55c4c7da2e3f889c6e6644d3d87abc10f9e9eeab3e87baae3ac30534ae02214812849d90e42c06363dc7b94d1b24a61a3c939ee7b88881043abe370127b117982be0e79a0483913579073cd86a122e176838873dbdd87119ca743ce4e1e665c36663ce1e4c51d267258d90d46c8ea1a9ea2630def572268e88b9e6af30e1b33262898f78691132e7b0f9c880c351320214d2f2c6c3113cc23e7a4f59679c3c5790e11eaf21a5ea1ca656d33404fa3cd4f1ba2aa4a6a0e126872bc2628789a7e365150716289c6e4a44d2f3dc499134fc6c49957078e88ea57011262ad5f0710e988fa5ca3a2e5262976110f0157c6c21e5e0faa721c2ad9f27898b921def114790143511043c9e22c3086d650e58abde62bc4992a8743c8ebdd96b518630d260c34ed1c30c7d9e89d92bfd5e4744eb0c1531d9bbec27689d1d3b252469da264ed4b152fb7fcf6220879ba3655a9445e3a4951d8d854a7c8727b17a288ed6c3ecf556af10e8b95612f179e96ab928e12aa98e88babc45d56792eca99ebfd9721))
(br 102
(k 9 13 0x17abb15e4ed26a72324a89721d724c53a25cb358a14584d229d26152999c4915e961232b2913315a84d967312c29a971969358490998ae50acf1453ea667d94e328a74b4932f52a2bd2d2f45e9748689bb3d3b2f63b615a8b32543ed174ae042562e45e67751364aad424a1e9996b2d07d2d67612eb37f84a8b34fad59e26e2f4542c04678b95d8b330e0229c19e9b5c96a30d772d3b861a9c999868baec3fc8726717869355cac43fcc39696b01578f71febb0b523691598914db3c4da668b96b015e87faecf733c67a6c33d6645cc35da5425cb3589ee25a9b6782d65acf45d76b90ff99a2e4b56b0142c1c8b9458788daec45e8ab198887ac4579175d88babc7758ccc5eb3e1a45ca2c8496a425a8afa2c6e021174e9179e91b45e1abb22e5490d4b56b014a821e7741d174eaec9099e4860241c4f50b174366684a5c4ce1a10b45808a2ccd3517731878cf8489390a6c49d174857610b3d5156246c3ee9b2180abd72f30bb8490a20e1cc9d8baee5a45c27d77095e8cf19e22e4faed2a539dc12b4d2673b167175d9ee8528a2cc955d8a2acdee2559ebd8c8266b29954e6925a538a74b52a7707b4f84392d30a9536274a507b27e6627e2e955d89da5e2ee2e957b89d13e9567af61a2544cd2abd24e26cb323e1e850bd4ac3446d4e29cee1671942d145984fcccc34acb602c1)
(br 94
(k 9 17 0x46d073cc952e4255e620f274e52547a4424a9b3d9452552547a8421d13869255089126d2ac121221227dfe959687fabac14e4b522624512444a13053b4512a7fcb444d1e7f847a44c14ac264a00f66b86a4a9110d60a9542475194941d52f0d4dcbc6084fb054227cff47c4c4f92e4784fa453a1272f24e97a7c4fc5e1a029c352560a7dfe959983fc96ace4a7112d4889b328c120eb332d4b0d1229c93918435a465a8909b4293a0ff4fc5d223ec4fc5d82262911e645c8f1cd3ec184a567abb0c18696a22643a44c105da456a60a544896ab3929131314ea54444a1a289b5496a60c34107b2a44c14a859536c789c9636262889829b2668b8c192a8441d1142ae44e96a5085dc1d22136ff60a565a226c1122b34c4479830d0854dae4a28549227b05d9d5228f22643b064aa184b3c214cb7f9115c893c9463a661bc83a367d42a4a46c4dc1ccb5acb50e4948d8b924a99bfe0e852364b51d839e6b53052b010912149da2a2e10a4bd1f3d84886a3d6a0b9a7a672d08f49e5ab527a24e8f86c260e4251307b9987da296b2760896c348b91122e8596ae43a8b99e825c9124cee2676143c5e1b0914223d1721a932ad2280c7596f7)
(br 90
(k 9 13 0xb909567a031b095679ee80c1c4a898a0e95678b917225557077b85cbdc4ac6c2ad2b0780cb47f895999335892f44cb112258a559e0ff4acb51d80c945889d99a02424934441f66680abd4e4ed2a40467a029596a1af322287a122563a1e69596879a0f2d0f35792f49c3453824ca29d2266325999134251d10949c3441d2246d0798cb44265e4381525b539f62621d135cc459e4345d94b48d572d1120fb1d8c9074651d5c9134ee1b117b88d857c6d1186842aac8890a9b96a1c86a3a3cc99a970796a5455a3a14b5591d9dae622f780a3c4a82b93b7fa6cfa29c9da7666212899f4956783ec9e0233c2427d4d8ff30d2b0196826d0e4aa7426e76b12124ab3c8888f9dbdc4798614e7793c061ac121e26caf4740498b9dd3657827c250f0d998f31720494dac61b1725a8e92d5c9ff475d84dac44982ecc42e9f5372123626e1a2ac9b96a1e021128ca9421d4a4988bd2d3b55ae42e48f4988f07d3f91f3b55c7425f4b43824cab8b9dc278c2879dc35eecb)
(k 9 15 0x46c84c1c4267a7bc44589eecb03ed093dac484cf4f7888f765cec99a7a7b92d4853d83890cf490a369e8af99ac4f765c5c8391e6594e2130727647b2deeab2121769120267aa65a1625d927090931dd772d389091ee1fe4f95661cb5769117625b312859e80aa51e2eca908baed872d07725d3d5891725e8bccd770979854c248489b54ccc2e66641e1225c9f1364b93f3d8baec5c89ca3b3b4bc9e8ab2c4ee2c50f1784bdd9613ebb29cb11175d8f70f384cf5015383d9e74558884986bb969dc30d767b99e11e79b0e02a11e68b90e7fa7a0ee8b90f09589eecb6082be12f3079c5d7653c4445e124b50f1618491196c5d76cb1092ed96c10499d48745c8bcb60e14558aa44b8a15d963097993b3cc1c46184c5c54a12b1658a111712f3b65aec43ac5833325a1867b23e2222f4512f446772d0719ea0e0711850f17b0c25962848bb2d82f752857d146195f3909b5d95e61cb45793330d42969330935c95f1b12b2d7992d20230deea118e30e4e96ae6227b1e6889252ec88ae59e29496a54968bb928af9ca442a4ca4e4ea30d2a4bc9544e4aa1998579e48d8af92a1c95809117ba3c9da222965a3dcc30691f66a2766992c4c88a954e1362ecaa4e4fa48a5a774a8439869507726e671315689986f750b053b0d)))))
(br 128
(br 102
(br 121
(k 9 14 0x4848905d1c61ab105d1c61aa912157ae446e1a43422e1b579690d1074db0c1dd26fb90ab40a63b9ed075792e46d2d25a8dd5c3f82eaf4b14bccc5c9622ec85362bc60a844ce3645e121ecc190a6ccb5522e8486d17199a7636212af2664cd76a110222ecaad96a14504839ed2e0f6975484ea5c3d90a9b5c89b10d348f69756883a8412e3bcccf69d5d87710d43aa447cfe47ab58695043b0d52162619f7211f6a096261c7c25d5e58c6c2bd1215e854b8b160c5d361ec9712eb12368b8678fa0645d0a9b2c21f721a690aaf5c85051e2bdf71b2370d04da5e827d9871f09b6091b26d2f1756d144cc3d9fd3622e4ce0ea15d883b0ccf5483bccc5d88933d17211767f0869fe121dc67142285127f9087f41e069b5890720ec30ee3d8b14db3d5a49d4d21a2c97a890f64dc8c2ec7b5087b4dc1d5f250a099e9320ec35688713d589448f91b47a1a8924a96c1d36b5)
(br 131
(k 7 11 0x254a72068dc9426caf29c93a5a8f9584da1493a068dc948da9c46d1eb567c744b93626d4e2bc3d936bd0f72d9983591e53a549b6188729c8f12d43a6d6a0959497a9b15e4a87b5ec6c9bc0c5853147cb64b2304a8854daf67a1429b2ee4225c42a4aa110ebd0c6af8dc5c4b8b547861a849eaccd61430930c0fea192acc84a6646e4aaf3d84bc84b552c94925254c3a6ccd76ff)
(k 9 15 0x90c5cff2067d89f2767dabdfe7b09f8b83f9ec535213fbedfeb312d3387f3dc8c2427f5892a2554e4a48fa1a959f71d4992b0e686ced3e10b294b5214d8fb167293fcf6cf017a5496b5795b3c5a5192d32b67c9e3a49c5d9120af5dc9d6649d0967ceca6913337f93729d0f91a3c2f4af9296a16a5e8a759a7c284a9928fb4a81e4ca932f56acf8e85e95f3314257a9d2513e678cf5e95eb591816ca95995f2728a84a669721292d5c33e3e5e95eb57f84d8db091362ec9b23ca12cd3e09b2ceaf093ec27d2ab567c7425e6626c9f5ac8c4f85996a8f2462ed669f9390e2cc369f42e4a733267094bbfc33d264cc6d0db454b89717a5da7d2a19f4550844a7c970aecf4d89719e5da7c4fa243593e67a6d67174289712e59a7c5792e494b529d3f2307b5793e1ec754bbfc2164a53890a9c49d3eb5918a110a8f25dfe27ca725c929f69324a3ed2a24d6a8f1f627d6a858eb3c48cb34f9334b8af5389712e15d368512ea1678a13eccf49c5d5b1b103aba36216124ad0346e4a089254a18dd4c224cab15384b93f4f4cca730c61a3c99898a7b6553c6c30d1e679374f90f1424dccd0e46d4f259189d13a5319c1ee678fd1413ebd8791f4ee43250b394929929270a659aec9b4ec5d8a727dee27c9b87cae8a16c4faec8b13184a669b86d5c2b94e26690d5442d152e162214bd2ba6c50a9d0e1130d12abd0e6a10ad26cae854fc6e2e2544651645d3b90d142b49f8498699853212b39dcb49d845ab499a1427d3b8498699a565b4d26627c214a18ba5e8b1b133478479273da8576142575993b0af1b2ae9d97a14e9b334fc95fec1)))
(br 90
(k 9 16 0x12d24f0d0bd32caf0c756ae44f8af4790f278693108546ae4c710f2796c6c4866a283312bc2cc59b2c9b43956b91555593647b0e5b0717a658bd8d8cb16954d0f0781a5a21cb15784c52a54cb50361c9426291982cb14b84c1e6a1164da36c12469884da1d82cb868cb1965ec6c65c848d843a349f59a0eaf15a60a0ec392c5c26c908b121e4ecb8684aa2c90a6c43b2c5069621ca7887a5a6cab91c1c11ebb2ac9b27d2a5052731d0f1b96849ca9439f459d145999f0920e9892d46e8a3050784a54264c132e7617656acc9db053e6193bb2c840fa95428bb2a596b192bfc938ff11ba0aac93a7e1a05497a9b988bd93c94938a74799651454d37318dc34a08559f64ea290d2f4852a66226283a6c98a0ecb7f865d4d412357224e8f61cb50e4c54528a26c8798c6c5797248d07618618a97f9f454cc432c8f3690ab943cb67a57465aa4c5055e63034d92765c356208fa2a625164f0d2629388d9dcb496a8a5c90762b0def112125c90935836cd436cf426dfe84cb50e2e49392d7f90d5cc8c8690db488796a2412aff9692d84c1e8242429e12435721cc434da8757d2c49cfa5c86b2ec53b3cc184cf4539fe4d97209936a1d5f214689ea5b0710e10e9596b058624648509838a767c9430e0684c3562f31035999e2ce7a5882649da3d562659e61bde222ac47bfc478a724cab5c937311562b53e4f51e2bd4e0853c91e514dc8c26e9dab6422f42eca74fcec1fd0b1714eab9eacc3ca424a8ad3e89348426433ab526955cb3e3648449956f71eeb32422c64f236588b8bd2bccb5599f1b0cf24a4aaa9662accf2aa938dc2442849aae4e13f4daaccf8189512a54a6e12b10a9c9d5624ccf24eab5c986f72b6266922ac4998aad2fc860f1d)
(br 98
(k 8 13 0xf330c79a228da1c4763679a5430e22f70ff659e646d3343e4a3de3a24e21cff8dd2c08b61c0cf61f4a78d9961b4cf79ac68aa909d83952153110fb1ba28f341e663fd1b07755986f31235c8a0d2d337f987074a85598630e470717215b4b2a587117bcb42b56667898c5c9da96ff658ff45c58c763610f4f0a910eab29e96589b42a50e58b3de63ccff043a4b4b79865d2e2f3512a7bcb44292a7b839a54f73fc760f090b333d4d7f8498b99d9431d8d8534cf7d857cecf6ff0734ee3a7f88ba355f1b568ff05798723368ab568c34ecd430e4615f4b296ab132bb7fcb44b89940d5630d262f8552a49d50c760e29a83abcb922e3e89d264b2a5d732313b3e84ba757257c74265562748d5789915e9d4387d12da5a4e874fbfd9721)
(br 94
(k 8 17 0x9199f3d3dc5c83ec95fe018eb94c93d3ea163621487a653383a4b2310a2153292c4453d3342a4aff439233cc91a0eb9474a7a4a99bfc839e63fe4a9d4a81570732d0ab97bcb42668521f3520631d0b2543892c8cf30bb4fa1f174a92d24a26c599365d9f65a957fb04799822a44bb04ea3fc8d997173cd0a26c7face4a1fe8522e6591783cd47fc950e20f1d0a12ccab8b86390ecf2ae0e65cd5ee1770712e5dbcc4b87face4a25de64cc929fd0f83a14235fe0febb7990d2ecff4fb052b09)
(k 9 14 0x2bcc329c4f4872c68a90a6c45e8ab91fe30d3d3de2215e8792a3c559760f6ab12ebb7f83da1d5e1ed0329b215c8af2421ee8a9b2e56240d3361bcc96a422672332a6a3ed1722f311e621d3d3de2e97a293148e4acb117a288722eb1928b13de6a9392545c7b94593c449abcd8624a495363ed2565c85fec113a5491784884c763617261c0c5d9872d1625d91f2c4bb7f8fb0da5d5c9331771f61c842c59e3d8c7485fe1ed86a90e654a0621c81b1cf62370328458ced2f097988dc8d1725a81bcc1624f94e76aba361ec9dac5e70904b98e9b8f87b136b13b87750bfc40c63d2c81d36468b92d47d0379b0d829507fa762e4c32ebce4229b2124ecb1ee49c57c6c4bb2cf31713d8d8a71d64e588cf182c37bc449d8a6c851f23e8b9d5413c90325d62f3a28b13dd2d186c113b55c1e52ecb8b9e7099a847d3709136ff206c30938bc6c22e5a484d218e4cd2f215c903618c714ec10d281a5e12f34a842d1433d0309367aa47fa2e67a5e362ccfb9ac8430c5999e9ac24599079ac8606485094b84f99683c250ab11078485992ecba292d1562ae0f0942bdc25c7db3c922f84bae42accf4ba6c8f2ce762ce0e958e883b0d1724e4e8cf54bfc8682ce8b4b5488fa06c36087f31d072ce1230c40d1f61bcc3fa3ea3a76a6bfe42790f231d3a0b341cf384a6c3c93a60b0e061835d1ff0942ac433cc1869f65991f1cd072cc83bce12236b33ec8f8fb42a6c9695284a42697f87340ca948d0714b8fa06c161a564aad)))))
(br 121
(k 8 10 0x10aa695e4bae44bab4928a5869211fe869fcb54a9072ca90a5d7224e4b94783d942964a8690d4d60e6109786a4a2ca96ccc3fcbe0f2950aec41d1b4a64a21c972bc45cca929de1a1dc24e1a975687fa363fe8f211079294b0d5089326caf25d72b10b19292f294b1868774bcb10ee932aa1ce7a1633b86a5d5a15a9325c24e429b2c5724d492a6a611fe5ca361fc8d9217faee4a2af3b86d9452a4ab10c19a9371633b4be1a25f331627f92ca542cf)
(k 9 14 0x11e2a4a76099441cc19a8c1aa821c7b32b061a3052f18242d5c60a5f332564cd2b839fe4aa120e41d2f4c8a12671b12d4dc1d0ab91824d5255082da363d87b20e771fd36a10814db06a607f1ed432597842a5c8f9429b58ab43eec28c9724654208f53853ca54258a94b39285292f2908f4a54aa71864990250bdc2e69a14ac394840a1a9f14a4ba4e76b1568254a15d9629f0ad2567a11ea1252ad528ad4ba4e3609b58894cad4e4ad76c383842acc42ae4498932a50d9eab456c842369726d5ab1139184b14a55a13baba664acff2913755d364ae4e24f3355c7f9da3e4a07f4dcae0e24a554ca7b0ce858da859f1d262509720bd98cf42859e988b319eb92567a858d8a1484b127b1b21a24e36a50abd2c86ced1b58acc4d9420a155e6a9b5888fa53219789328636cf5693d4c494a84284d62bd36b10264a53fa84bd0ad2e4bd3fa1536cf172869865e85aae65abb8384a66b3126e2863625a8fab467a86535511f328855994e27c5dcbd2a1dc67a142d9371f56cf409f9dab4a19a88722d4a23ea713ebb4ac3583170a527e4a41d721293dc1d4214a8b22e9f11f9e91b4eeaa97568a129447acc4f5218da5c13f334a90d2532550b044f6962e44a52daa8a6cb64aa199c1d761528f2e410a7b4bab429b194354a2525db045dc1d1baa8ad096cce0ebb92a859eff))))))))
(br 102
(br 124
(br 101
(br 88
(k 9 16 0x11b8097228b012e6623e94b56cf70b638ccc7b86a6c4c47d26e8ba670d4dbcc8dbfc5a90f45e0a4de1a4ecff6293b0c579cdc3152987d1c4ee428dbfeb620a8b2367d062a1b3b87a36b52aa629014356a4360b17a28fb0b52e662869f73b266909fb17236ff8ca4c4c484c353628c869324a4aaa0ab9082a5321a785ccc47d2c70d99c1cde9b9183e891ccd2f1093296b3786a6de648c8ea2a997f84a5ff3721a4a61290a2a7bcbc9b8ee2530d7bccc4d9f626e94b144a66f0d799471298697262cdc98a1af79dc3c5c887ae4fa2773751d8b2b499fc838fa4ca2e314449368111555536b92668bc35e623a5d93d3fa64475154c9edfeaf23287a568d8425e32b46c46462c8676ff3b9053c4ffa39192670d23643e7a4ce1a1949197b0d8a9f44591b454fa1d42bcecf384890a2aff4cb166e3144ed6690cf44ad3b87c0462919314cb3718a081298af5580c6c8093b0897ec8e7aff22a2aaa48ee9b9987d2669c9967b0d8ba7c53d077e87d4046287e9d4fa80c1e664a479cdcff131a3c149e972628f399c1c4ac94cce8e4ce0f0190879c2449cccae961195071e680a6e672386947514294992d68f210b9a396afd0b52465ef70897890d328915ccce32049cbc4e667239b9941369ba8b33919094ce5f0d1011334f918759789b24de6b91f67ea7213f4f918aa9f49397bfe2a27c84ca497a6f151224fccd018d84f53e8109cd2c9eced3eff27a95a946b18a52a0a146579168a535293fca2ae62a0ae40b14a2a2ab9465fb470b63586b5c8de173594c4519227993f45918aa8ea82a6c9f2aaa34089b2aa7994c6b52ccc4cc9e2373123695b14ce930fd535454094d3f57286bde2e87)
(br 79
(k 8 12 0xa90f53e91e46d66891524c8a9265ff210ff7a92f48e1ac121e95a2a23686a5e66232f143cffa384ed673d46c486324ee7aff10a4093b4cd230d8baec86a5643646485237f8bb22a42a9e7d8d8870faa91578da1abd11e86b06662bcbb2cc99c34aaa2aff032a44a9aaa2a10abb2a68a0af55435831b8bc04247157f9091863646e624251746ca0a124f62eff909234247ec6de243d1b21e8dd0482a023e9773307ecf547598892433d0b6909dd7717408ff4c80a3378aa1b4109ca061e8dcc41be721fe7d8a88f1f6370122e45e6e1f63645c997fc85524cc7fc849b9e32b2822ce9e99c8c21452a1e121dd331b29e9e90a40840cf52a485474f486903333bc5d82c5)
(k 9 14 0xb547c543d652bb0879dc879490f4789ba3d6ac510727b175d98a22ebb316121bc7723cc511e3ba4e1e2bd1726a2be8e62899ad52149a1c49a5e2ab90c2788f5488612644cd7291518611ea915483fa649bbec43d7211f2310f1711ef34488697317172f349d047a966c18a83b91e910894bacd7623286a1c1824e5230d4d8c12450f171722d4a916a54cce1a937b84791246c4389137ccc42c5d729b10705c9d666879182e6668724e2e46dfea309723de628c9b1338ba46972468f378a323dfe46c3dcdf33236fb0f547ad51749aa602bd11248861264915f8952328697e7113d43c7da66959e7613893d90a262a51d070de2247149c5c4edfe1c440a54898babc8b840bcd2a1177ea444cde61026f8bb047986f8b9c61a975d90f45c8ba244ee1e204898bcc44ce622d51e23e5e12260ca62f190e24391d2ee5e3045d9c4bf21e2f0d7b88921c95a3c1ec6f548f21128f30cc4256874493321121579321058e9ec931bc47bcd527123699a1e20b61266425053310f177ea0495a468b94743d2b4788bcacf343b058aa5)))
(br 121
(br 98
(k 8 13 0x294bb24e4cd026092780a7c264b1518b109ea67172032740aed3e2c487a362ee4e9f9d9dc404b9065439473bac546102b52764ee4640ac48d93d4064e0ee818baed3e85132549722365da6451ae4264ee43e761bc9928aa6622e45ca8c98a945550d45484cc59ea93884559ea9256448995f91b456c2b540893ad4b90b58d88f16acf93aa6020ca871dc2133746cfa9f58a4c5192b54851c250f16a339234ad0e2ee4f1517e28d0f1b4c915131405155488f22a815a977272124087d549314c98224f15103015ac6d3ef522a849f649d8623ca910d54a7e8230e0205b20c7b9987b3e96a9f22e45e6611f159584e68b0122b6193b0d02234c311595ad440ca494a2e91c347d87d49ae44a487ad88949c6d62af)
(br 92
(k 9 16 0x46a1457aca4c63a7ea553521226e1f552d45561287bd48484dcc61e90c149a90f7a921127311eb2982a7456d024f555266fba0a424e835d045797f47275ea4f54f16b4922e4392e38d5451eab2127a2be9e46d1749e9223deb4149c5441d2724e9724e8f7a8fb25c8f4991d4a53511e49df74111e4cdf6811f6aac855ebb23a86841e0a8f25e624ccfb1272708f4d95e4b91725c4dcbc7dc9d27418a87dc74aa88598a824754149c6c25cda49d4624e7b24e8f0fa44a9a9799c5602bd1551750d4d90524e63519451272630fa3c152628c32a14428fb3294982a4d0e4143b8f6bd28aaa847434fb40835c5c35cce468522e98a1a1174535882ccd157da4d2e07d8a9448a8fa7da343a877428fa24c871e9171f4fb46d541272b3e9f70557ac42f5523ed3a1ea9920e3ba757649c9922a14cf586ccc4297a7ac2446d155ebed2e2374923680a1421237a5e368aaf44ce2a1ad5590bd53622a86a2c54c248da2a90bec2433182a1a08f82cc48ad550d548428812da1d37332128aa643391e484aaa93154cad526cf)
(k 9 17 0xb1162af08f8aaf413e8524d7620b3b1f63ea0a93588cf21e8b91725ccf8da257b3111513b3333d5219e811174fa44a55d8914556a2055e0ee71454cf052cb5059883892f15a0a2412e8bccd76915e80de45c9752ccd7a9d04090b174f837c5c9752aec0ca819690a1bd7acf6085151532a0a812952310932a0a5acec8b8652d6b21fc9791af48ba2a8296aaf16a3b90e14a8aaaa718ba4d630d05ac1e3a86a2e1056096b2d16a930fa7dabe4217a970bd9993a2be8b470715797b178a80df335ea5c1f693589555ecdc24d625155e554c15ec5c4f9458b89343ad6370122a8084fd469d33d8208f15e2a995784c6031b202608ce224c14bc557a2249124251e2a8dc056a13a94d1c19e8d266670746d76f51458b87d87a122f49d8a9150bd8aa75f6126bb2128db3e620bb16acf83c84266530943d1b0591f65e276468dc55ea0fd52ca42f5123d45d40c545e95217502cf14a2533b2759ec1868b53ed0d48c0f59baa47aa758645df65ac843ee568bc547d8932f62e1245d5ac6e02bf14a23d0d578c11312670d969ea57b0c27d222470d60af53a09b3ed02af0c14eaf4408e26091749871578c1182975ec342049d3e89db391e86bd62a20e2962e296527315e359f6811868b9f69d12640a3c84a1e8d92923e0ef51f68b9862f54a45d1b4fcc44f838a949f4b8af2f4a58383b92e4fa04529267117ac18bc357605abd64307060d3d2b7ac54548e220ebb2d5022529da043bcd5830d67840abcc122ebb08ba4c93aed02b50c17d88da3a9323a855ab3c93a8e2ed02455ea51c4b4e28157b0c4553a25aa6bee3645c8bcccb5869174750d272476b2a0c6d2248c9d0aca5c9f99c6c8ba470d60af60295)))
(br 96
(br 122
(k 8 13 0x26e669d0a308d93a47a1e469b99c04bb099d6d2b4a830ccd3a13647cce0221a47d5c8691f2712b44d1f471219da4e99bfd1b5d897a7451e5649d0f9d88b91a3c93a5e91c344067691c6d4e2367f9d4868bb8792b4be120a2a78da14458c229d333488da9ca20d33982a74586668120a47a6e7fa369962a7c5190726c2f6668f4e847a743b90e8391e95808a3a0e9b5d847ccc4dc8c4e831d4d1f2b53b0c8691e4860e2ed2b28e93c4d3e4ac4789983aec9792183a6d7249c62937332aa555059cc4d46277272724e66a23e8f1307d4e86755c42b148f5ccad4ecf)
(br 94
(k 8 14 0x871627b9766f122cf2aa8b84ea3d862ecb113acf7d9946788dd1515589f46190e2ed9e2453e1065da744e52f589f44ce2e913782c4ca871629127e4610e61a2e9d3dc8baed4b0d06f48d0d41d3987a5a8d9234292d12361a2f398288f2748d08f9ca367d8ac043dc37aee2e2edf62c4fa27c7b837c5d76852748b9c47b9f61a52d3b46c4b5fefb80acc4ea26878732762e27ca52ee1228b2f25a9d0de91a3e2a2cc6b22e619f69d13ecf19e51d3e5284ca3c9f7faee3220c8b88b9bc3da7e669d1175292f45d3ef733c4cd3e4b412cff1752aee1a1f696a2b4713b3ee4e21a9f998cf4ce366f08dd562e61a67231338a8c323683cccfb96bfe0295)
(k 9 16 0x958ba74999f70112b55cce2562ebb17628cbb4db0c868a9809174d91b2eca926d72cf07daa4c327cb3809014acbb25623d769d5c88ba9c7ba7c53b3c0caa74fc04a2a1ab910d538bf29d4a24f0d4ac21287c9c29c5d2b9c9fa49ca78dd2484a1b2f4fb1676690fa8690120b0d8b9fe0f1196aa829052461b17538a33fc8ba3653ced8a29c951fe4ee2e8d91f012662ed1b8b90529c2ee6a40a56770d2568d92b46e2e424424f6435772714e2132b4dec721102435014f4469034929c5d1b9db153e23286ac480cb43aa6a86a9c3ed4655d1741d76956190d26695a53451338c9d42561d636a73e9134ac5dc6c755ccd429c9f8b812d629726aa726a9f8db143f58a2e62625555242554a6c58b957484aabf6324645daab2923335868aaae51940480b145d93e40a6b0d8dcec4353a46d0745d2a137010758ca1a80a555245c95d5d071012ed2a3ac6d732d679dc5392345cff1012452eb31018d88ca031b9d95b4ad3b46d0ea758808f95d5e3245e1aa761880ac4458f65d843503170bb246372d40536b914978a264ac3792b9ab16124061a4050d256246ab358da9d9e1eeb3276a6a0aa70bb8489d8b8a72ee329516246c414b23291b8ccec9dcf54e0ee9394f3b14a99c5d764bcabc5dee4ed132d71713553c6d9f0d11b599334ad2346d4f011ee78a2e2573587889bc447a2695cd61245c9d9334f62f570bb8bcbe1a292b0a57352668b94953c35018db153e85)))
(br 126
(br 94
(k 8 11 0x2ec8db3c16675454e25885aa445a9366b16b310e248a3c5a99eb344c64224e211b679cc8f4882ce52cf788a31474f98649aec898992d636cf98a542665acc427e2a43c30a7dee1ef3b4bd175dd051222e94aec97a6659899c654a5abdd2245c22f553a96a9b58c340c2cf989e24148d26226347456aa991464b92628f5533a156206f67a6ca32aa4649b37a4c1accfaa898ac498a4e0a9919e515ee94c5d22b9)
(br 87
(k 8 11 0x93186bb4aa045d94e11ebb102479e33d4aa648c93b9ea1a2ce1e24e563fd175d889a2ef11f48aacd0d4fa24b928290902789094848bbc45aa053e0ee1769583894a3e568161b148b9027f913788b51f478a9e322373b2768ba6e1a1272b2ec8b88ad5532591770d0f649893959f5721f4534f5072671310e23aa53d9275b12e49a1e4fc6c56c3c6428bcf4ce1f4f62728ea5c9f29cec0d7174b8534f91714e6749cad8ab1)
(k 9 14 0x4ca9cb52e4bb1124c8b540b145d90d2654e22e7fa658ac311312262c6d4e244bb11a40a6d7223c62a36995ab3c4d50598a1a4798a3154e2656a21af712223d12bb08f5a8f14488dad532c54f853c6482ae48c9727d20a5a94e41573310a73a96b0d0ff33a363d90d46d4e58d3ec558827d2a27d1ebb2e42825aa04f14fb14d33b0f75988b9c445d66895d83ac344793b86bdc7bacc2461a2652a23c8bc3512bb03fd7651a09e23fd322563bad502c54f827d174aaec465294352245d1348d2b78a9c256b5409293fd32c56191d0b9489020995d936b91733b98c4c2aab9488b978c5c2456613f315a8f12aa915c85aaaab9434abcc5771b6791b08b8b99f0d1fe6793d8bacc21b174b8cf53ae445cff4b94b46ca38972b4fb144352e116b916a4bc53aaa330d5389745c33c875ca9d6610d3c67241a5c3fd0d29a5e9f21a8da9d8b3b58a144d88bc34c55d86b518b1314b93d89b2ed1e2ecb52c4b90b9589f415d7e4b90e4f94e29d62c516255e625c8a72c4788f158b0d8a6716a1e29961a3e5627d152d4bb2e45391955572b113216a814f85a9dd0f27d2b58b142457e2aa915c82e523550774dd7262c756a16b0d5db3e362249514b0d23c23689988f786898a248147ad4449193e88ca9e1ab12628691e3388ba6d764c555489551ef051f442c3562b91210ca3ba7d6a528b95389720c7717286a36a758b167693)))
(br 131
(br 103
(k 8 13 0x9d14b5991ea9119406968da8c4a97299048932434e2b1065434e24251e4cae53646c99538bb2d423d364cae65a770914048da1ab104b8dad54e24e8bd2c2d6031b59846c96a726c3291a5aaed721165dccc5a9761e26b1e24b53cac5a8aa92d4e405665dc6eae2d42d636b316624448ccd36b996a142657e2034b13248c6ca58918da55461e23dd2c5a946488b580c6d661665a932955d83b9d48723695a6626684ae68e4b08cb0c7da28f124501969742463621a8311982a46666f4daf4206264ad0113a4caee4e2cc30cb59c9222d502a32125d94e5c9c452d7e51cff5a9722e4ff5da6642f5)
(k 9 16 0x7bafcb30998b8bf7faecc50f7598ff5da148b878a1d4e4353d13384a2e4cbfd760f184bfd1762abc129a9ccc8721a712647b4d92b1452d4de9ac6d4e7f9172b68da1c7f88b1ae2e971febb08b43a9c7f94b2ed1b8bacc2ccd6459762ccbb318c52cdff57428629ac628fa4c9ec5c90d2e435b14c71707d434f64047b62bfd5eb10f17b8436a66f588f712221a9d78963333d9762bcb326c80ad45784055e7b5c8752443dc051e038d1432c35622c4ea23e02871622c45493a308fe713a88f8083a9127a93a8f489bd3733919392644ce373109b99bc446d6611b338714e4eb23252a3955246666f4dac5012ee2e16701119789624ce026b109264c6bb7faf4628b118a53bc451c843d54e3d491abd8b393a89515ec58e843692a748840a8c57a3e0240480afc4cc2892742480cccf35b57b14f61eb01202405eabf091aa5eac54589910d99ac4b52032d1ee244f153a14998f10de917b878c6437a470d5888f0a93ba524e91f3380af44c44ec854e43c87cce02f54d88f2c40a5abcc49542895579217aa9c5f9625794e29d1f0111e12d4e23ca929dea25439a248713a78a14409e280a3d5ec59589b07b4e8409c4994aabc5290d2450a4c4c51eb293c532a7109a38f1122809a462a025d0ce96a642655e819587aa32464f596d1cff99a3d76c3))
(br 141
(br 103
(k 9 13 0xabc24fb0a949a9c20501a2880d5cb648acc4e922bb149424ee24533969012ec29e025b49ae47f8f124501378f14044aa8a917da12bd09f5489313749d850217b194891d4b4a2a569ba77612ae9b97a9da5a5d077a9a773980ad45557e17e81224695a889112c5122bf4993111d4dac4911364a96b015ea8c5a85896a5dcd5158c8bb0bb4997b314a83bcd42d5579aa4c25526bb0779a8952d5271d1fe1de6a2444a8eeb549d557205ad253e8e9dc959218e85ad8419eaf21aaa4d8a99048accb52c424e8a2d66a89117265765aa56624b53525a9a9272b22e55433926b59aa5abb1e296848d25fe245312aaf149c75724c4585624f8a724e57351631d628b52c45c89729d631d17a2cde22c2b5408532d5172cca758a7c55d179996abb868b10b34de8a14c952e4b326eab1712e59962fb155a2926a724e9da628e91d263534ee8a4ed53968a745c4a8a73b9cad60285)
(k 9 14 0x53ca5150eac52ed0109da9e0213b53927015a880ced7629cb50773d56a811ea9daa58a9f1e248a52224915da2a48c933fc549226f246499fe37ccc54922fb272549233fd22b580af4578c54982cd1216af540c545996a24e2f0122e54b153e09b40c5cff11721d721179ca258a21d4eaf23246445c8732d557229c871dc8962a4d6222e952e4122b949ca5150de4396609721e67555cac41ac26d0f33162b5919337f821d37330de6b24e2f015ea8c0abc34b67aad453a2ebb4f8891125ca757a0b344848a4d72bd9485d94428cc4f122e4e56a816291927c8711749832c349dc650e4353e46652a71558b88724d4e1dc870a9bed17489175da5c43926a799ae43b90e14d2e53895a9d261dca714c9cd6d3ec5588c51bc7d18b1722eb309b2ce2ebb24649a9c29e467f91749821d1e49976c52cd02b51fe50449ad61a28c9f1269b2467facd221367fa2e935caf446a3228c9724eaaa288710e9325c9c8fa554a69f6296627c931498ec8d4eb180a14276a78c92a2aa4666ab15c8a77a93126a45cbb29c93aaae4aa91d9894e5da54f59485d963192aa1275558ae4f58a87f9dc4cd2e5382c4a7490a7a4d6d3e85095a9c7758a4c56e6290bd58a99))
(k 9 15 0x5ea546199e87a2ec51867fbd5230c518ab1578955e9eb13186254c52ce2e7f8853d64622ec529c773d6268b10d29c41526579eac56190912d449eb0d67a1e18a7b07acd54e08978b168ec317a7ab3e262c4c34b431501618f6af1154052abd16621d8a53bd6475b22a3145797a7ac56462f4c32c461b14cf8982f4d73d05e95f3d35d550d1625e88967acc3c50a1e2c32c55ec58bd2c1626f10158a1d7a10d256a6969bc4e837c356280af62e1e286a9c8b9dd2d08bc356245e02bd20248d4ef5618f52f42050a3c57b1767a6c93a1e89a1a25a6328e938b8957f851d1753cf445d2a53c549ba4e8bc044995e45e1a4e92745de2c561bec434c56789d33cb12d89f2266296acf1726288ca1cfa3ee2e5387d45eaeb142882a3229e1a2e4bf3dd6c28e87314a758bed2631448b3dea1314550d4264e33c97899ec4e88b9bc875899e9b23a4cd4758bed7a2c478af4a71e22f62abf162262465e2cf4557e7d0bd2ee82589e2484f111eb52c4bd1e27d8f147aee32176932f6628908167878a4d7e2044665a49bc44993d5553eff25a49a3d761fe47d842ed1f310cf2ee7af15ea543c521968a71f489a2ecf4295b2ec9b20a4148f5d93123e3b3b07d90a128acac4859e2ab211771914f1d99bed2612705454555e298c742c4f782a457ab923a44c40c5c4c53d21d729b9ff09428fb2ed1d12982c84476767d8b555c8ec86570945526c52124e94e44d9e2975523c23d3f410fa2fcb9aac862a424a0c549b955959ff2162bd5332f)))))))
(br 121
(br 128
(br 88
(br 92
(k 7 11 0x415227d0da3da129b0a0a9b1b23f5b3ea8c259fe315268b08b4db3c1962a4489d22c6d4d849d95468708516d0e22a7d3d8658b6871ed3a1332475b3d9f4fb518892047d9ed361123dbec428f67d49abc49ab226e2a2bcbd29890c1450c5448dfa85458532b63fca6852824ce9b15848a0a9a5363a8513b90c14ac8ada08932069a95c55f697)
(br 98
(k 7 10 0xa1434256cf81a0450a1c1ed2b1dd0750abc3b83b9752386843d6494d1d23329290ce43a52592a483982777fa8c1dc879f8871167798822f334e4ca95abc1c53953495a66cb32a1e2a932128e843c8c3ba4e364ec3ba4d23868989595262b2716acf408c129315425fe9f)
(k 9 18 0x40c339831f2428aa3e47c97472068f9748fc8c5a8fa1fdf693103358c34963e174b24c51f32ca426eab9ae1224e2e25c877d8fa21d6a4948a88d92cc51f0eb5527244bec49941556b2919f436912b52b86721c5e92617aac927259ba473117a1e43c9f6b291927550ba1dc8749bec3ecb5496b31f32c6c8d9214263a23f394251b4a5fa424ca10e4bc6d171868bc7c2bd1f8b9968a2bcbd40c8bc7e2a0ee7d3ed2982a042ea461dc82a04bd9c8f210f231253b974b21dc91a5d529d0ca5a93e2f59e0a27507b0fecf3066e65414ee253374ed2324d03438fb2124edf75948d2e3051548e2f0d0b633e1a4e4fa6190922c40bf442529252ff3b884d95130d4289b89f26e4667a0f1d1129199f0d5a840d21ac87f9c9590ff4d8487b1750748d3b370af28c8724cd31b2063fa7e0b59dd659e91c349ba0e26ccf2e898bf68e9188b49ca4a787b33cee53d414488b27ebb83bfe4a267591174da0f3924e071acbed094b92b43c6c43a468bc34a08a0a25079cbfe2aa11464d8a286d92cdc5da3e4991550c5c1372550c1cfe20a929e446c36ca4ff92a843c91730e52102bb44c7c495468d8f2496123fc8144becab9056099e415295667f0d3b917121ac9f4415027f90586a244d8ff49d167922a495155094186c253e22c8aa1b092124f5417f91b436b2fb4bab483a3a2263e41c3296a898b81dd3643927171270912621d028b948949238ea4a48e0a41cc1a2c9ca29079284c64e7721d2341e0b2107d9395e3f90f154e891a1c8a93d91c5e1a3050748c27d83272770929651e3e91849a1c9f93c55fecb)))
(br 94
(br 92
(k 8 12 0x49d1f3ec2bc35a8e72690cf049cc6ae20499a4e6f4d8da4648d2728f338a9ec2167a3f499c16724e4fd1ea8bc2491a562bc9799c569a8d27e2767a23684cdc91a2b33b0899bec45e671526f09a689724d150cf3ba2e4ba55fa3ec8d4148b9f75542c7444942246379ad2e45c849dc8f23eaba2e6f0913786f44a5d3626c8f55c47ccc7a885258f689579151ec4f64e84a2a379ea6b518939ec5494d3d45b57a2447dea9726651c552741)
(k 9 14 0x4149f2d441d8648d3e27d9648c4ddfb1f45d0d12f1b4dce45052d25abf5187fa5a954f9a43fd3e11a61a8c46cff84a7d2a4e44291b094db046189f186815a8ff16a61a062a30c4ce0f1521a4dc33e6f2724667c6e4a4351b8ad64d21dc4d9767f2661de8241d2a0f52b93eff3f87f0f599a5c7aa8cd27d28233d3eb521a455074797641d274e90d176ff67b0e722631712e25c8f2e8cf3d47ad35024753b2af4d09749e2b4149c6c5a825d274d7a9590ff4d92cdc496768e9072671520f25a6bfe12a111e23e8229215e8e4de828f4681be8e8f6187b30d3a1a43390947a344ea6e7b11ec30fe4792e23d87150ce3fd375051e23d86b5262594b59c9331f48dc269a4268223d86f55087da350d24c24df645d474d95c4e91ec3236869ed5e0938b824a4eae2848f2d9eb1b22f0d117918f549515416b29d125ac8f5be8999ec5b91833985273725a9ea72416921338bc545091f09a6bfd3e8907b4988e9fe3ba4d9e1f63dc5484bd52e3044496c7b4f833a4c8fa4a8e89f476363061a3911d9b8671dc978ddc424c7b224978d88925e1b410ee15d2e814d92d4553323a33c6b1ee4b3722e91c348aa6652e5aff1123d99e425332d66e2262e424fb4bc6d7e1dc9f25c4b93f330a0ccd2f0d126113394fbfd96534f545505474a694d7ac248aa0a4549333c67d563afb2763fe9aa381ecb73328ee21accf34c941ed36455264550544d041374136a0e282574491d67ad51ea9))
(k 9 14 0xb52b44baec22a4baee3686939425fea1081142ff4355e5f87725d1722b275da241feaf2fd124998aa93042d4bf2b4f234a1216a811e425d1540c243ba5612e7753cff5d84bc257e48c30c54398fec5569a5420ad9396c3a90293b2c568774d99632d266d1333b8c59ba4e7b15a9754c7425d2640865a5e3e274998b596c3445886ccd96979193b29ead8c115a97abccdfe17656a243fd8a24aff65aa4999fec193c14284ad3145c95a2b50a7a9ed658482ed4254c9441dea629463fc8124d4254c251a1f6ad2d494a125f83ba4c9f12a92a364fdfebb26e9d9f6bf34a84498b58f8bf46893a4c7dafcd2a9090cdcb54985ac8c50a3eff1573392e9346890a8425e6efb34ae63a0c560a8c1a43d93e899291f4b5f6ad17e1fe408ff34cb52762aa424d524693eb523e2d642126b593ae60acf054c568e5ae6e2251e47d1724e8bc550224e2bca18bc55fe2bc92aa4c1262839824b14649d1f549bc5795220ef52434d4954260bfc1fe37c1d5220e47e9aa91274351ead4488723ea32b5827518a254c586a8a7a82ed5e7ac1ccf9c8a32847a98aa9a69fa51467b14f556a065224e9bb3c484a0a6f09525fea11278a8772be0e6786b254a146aa41033f54254b1662285278a8958b53166ea12be0e818e82a4bb2b1fe439594a41ac8b54a52ff83ccc3fd524a48f56c9e0ac3)))
(br 132
(br 88
(k 9 14 0x16b1e55529432e2ec50cb9993b07f4daf68f250933ed5a243335089f62c74286aa294fb097aaa863a03fb2eaaad9ea0424c40b2e6228c9724d5a0da196424851540d5433caf25508aea84a921caf1129315e1b4a951931499958b290d62f5f624ca545662454cf9282ba7c9289b27c93aa9dc97568cf4c44b94a67d5467c945252e43c55421dcad94aaf11252a7c56cee9362c6cb2a522264a2769f2ec8b32c9327a8aa0a7d1554b996fb5688ea4e99c542b7374ce3a41e2b55067d254f41ca49216786b83d1eca94c954229221d4a20d52af15e45cfe438eea311227a6721cda3ba4c26715a492549d1d113419ea7d8aff0ca4094a49857c5c87bd91717a57c1c5ea5cba33d5b0f32526655e768b93194994ee0ee9307d9ea7c45c3fc1c99a1cc20ff070e232a1e7a182653ba6d962951714632d370733c9e99e4562e9f10713ecfaa907929dc45cee428a54552697568a54c5070ca2bc7725c874294b2923a2b72f4eeb22b33794b3c8b84bd044392f4b9792915b4199c5542284a522e508ff3ba8c5052944abc9e8ca419414488b2262e504ff3ba7c50451ca5fe8713e8b8891950e117313ba4d8b0d07b4d9471473dd6d46414c52628698a894989312624eb6a34389ea1aa6a24b298b0712b369460e29319629a1e6715578438ee9b67829a14284ce810f63b90d3eca6435555245ecf4d6ff0ad9ad0a4c435cae0a25ea38aa4d2eb9)
(br 103
(k 9 14 0xbb11b98af43fc71929297a91b1eb2998afc2d63a1eb351557aca50226a8e8471ce535525afb90ab41fe598ea62c50a58684ce4a8aa0b315e887113212533123a4ee530d5f894a048ea0a94c855a1164793349c744c90382cc58aa9097a052623ab54c84697a4be0a8ea4d52204415267ac852e4749491a4165e81040a16523f5579aa0a46d155ecc41dd262352f7ac8536b911b989ea1133529497a6abd86882a249a94b0d3d57e27c869fe7aa8d8a10d96a6c46d27aaa7c25cd242a944d8851a54b294155a10a7aa5c9a9324be0a46a6d72c111524b3746cada770d2421a4899288106999d262b4d528f509ba373344a9a4bd274351b0833493b3fbfecb250ff2e68e51eb210799a4ef524e99d248dc969b155e82edfe5c94421e3630dfe4bcc386a9493937186ff929378d90d8aaf4314b2c85155c899a2aadb0dfe0b69f13ec5165ab9de369924223731434f54492b11b4ccc62a819a8529a420c7f528b94c847a9499bfcd36517286a4e4bd2b838a59b9843fd1b3b92b93a0e5643fcff5b9bb1441e9e49e93158e89bbfc62a4c4758a1fca39285fc945fbd4da0da2e95e4255d2710a36a72a7aca7b1372b95b7fb0e6a99033a8d825c9215d8a35f8c517f5517e54c95fe2e42e5167749a342b48521ac3aa8bb10abf2b486b0e6a58555435318a9212fc15c7756b0dea8121a21c5d99d1a4863a31490d5525434d21166761a9652a1)
(br 98
(k 8 16 0xa383a64828e6479154952d2671d54a942929ac6d3227cb90ff46e9245d967aa662b4111b28c82a52a92e53223cc32a54b310ff93a6e83855e6a8ed6c9aa83151359b8a399e5214933c549ac1dfec3469494d48d9722565246d292367b9acc42fe5222e9390f494c66b1508ebfd2a1fc3d5768f17e5ca1e6b074c84ccf6af27c8ba0e7f4351b06b93a0e8f0e647a1c4797e4f8feadcdc45e9207b4fd6e6f1d24e4ce6e10f338d95711e7f86d64578fe4352524b4f4c48a23cbf9b83fa347b22d0f2952a84839ea46cff106a95f849cf643ae494a6a3ee5a4548dcd692ff5184a542bb0693f906bf196875289ea6aa510f0d12721c739a88d21d4b1b1152350d4de82292a7ccd5b9abfd3ec1)
(br 93
(k 8 14 0x1212c22c2952264238a947a827a95a0bfce2112b0cf449d5b4940c5427a94c855a46dea9723a38899a8eaf32e424865216a8147c1c8da533124293a2e1032712a2d45b40d062a9883dabc8f838fd20a7ac852eb90992f60e27c7f25c4866b475292717b471354c97b070fe41e668da1aa53092522f1b135a4a4aff05b3d57a52c342434d4d4a6c95ff4744886c5c58d6b47c9c4792f33a4eb51257f8bd2961a5545297b0d8b9fc0b6358f6584d3274783d96d5e10d3fd7a46c1d173f8bd06b1ed4a5e9645ebd52f338a853e625b48493a0ef511a4353140b0c0b27b579073f90d4ba9652a11365081ee66971fe7f5e8571bc0fa3dc55294b8aabfcfea14c86710d8b90d2860e7f2620ff99c569232e7a4be1a9752893a2aa11431b0ee2854a113175ec353ec1)
(k 9 16 0x44a62991127aa1a98afc1128f4cab405736cc47aa5c4ac6d4ba957ea11354166243482cc512236ada8cfd4bae45e8bf5095a4f92b5789f1965c94157a642e68227e62bd0fb49d86256af468a69ea8f5e9471ff630af94bd532a1368c11a4f52b66086745d2761a84a3abd4629440cbd5f95e61a0432d1b2932747a1b41040a3d7a4c94aa15a8c116a6193e8b96c46893a7c8f21c974c8b522d4aa110da0a52f513624ea1479274f8f526d2ebd14a2b4a5949352f572cb07b5290230c8d0f6992944366aa68811b6526950840a84fb1fe3d5028f11f3d1025ec3682af99851afc7a9414aabc5792ead047a2502b510e11ebd12ead999465aaa44cc97a8cb54093317aa39888da4e56e5ea32d4152cb938af8b90e1ac714bcce82b9056a7e2e2d45e92b5aa7e4e23cb925e4fad4ce2d4a54392f4aca312b948b92f5eb334ba852615f4741d1712a7a8f556ca415f415852a1967d9c55aff10246845d5e28ea5a9e815fca44d55aff4c894cac86ad43da1abf5290704dcbe0e8bc3465a0eff5ea8450826d7a52d4b2f17b17868ad1325297aa17fb04ff15)))))
(br 122
(k 8 12 0x20ec31871f4545797e4545693635943070ce56a25872914222a8695a812866633c246470541c48d431b0a7a554252683154c9331ac414a13d9054ba4c469422846ba0c54938ce455054b8972860ebb1121fe82a826b4bc7c4a43d9394d89b25d5b059996a09b1ad7e8d2d483833c1e52a14cb3e42b9099cbc9f678cf47cad61844c7c2ee1a7f9214c53b33172103311fe5cc8666cf08744899a1d3a1dd5ac38290f0bb8dcc450a3e2d707678ff46c61c1d772121e10eb98ad042e642989762e531628b98fc153213647d3e8913e4c9869d1154d90d50b3c225594f932bb20a4c9864363e1ff2712f1b5d99e13651c1c3fe66978ace57ac1)
(br 126
(k 9 14 0x1254c925448449dc9f25d5a265431b07d47d550ee4fa6497568a3a7f2550bfca088a96b414489b12ead103a096a89acc341e6b2339268b89b6586b2471f49440cc445c351247c8b99e4fccf3b95924d174bc355a22b311463b8774294b0d28e8b8a7c5d5e51cee5750d43c954222ea333c8babc24cae32d028715e3fd4622c99499dd8b29043666814d88298a9112662a853227a6b2851f0775195ec522a22d8b0d5888a91f82a5c20b498a8d67d8b512f058fa2419d178a899a97154152ebb12e2047da35365a88ed5449ad532cf1333ed5e8b88d438af24ca14b8fb82ac6424d48ec14416667da343091225e2a12efb67af45091b4565e26a8ab3c9aaed1a21c9723449976629ee0a25cbb33cc58ea64314a3890d1d27053b903126cb43882a649d9598fbed2eb198ae414acf314b13c882a7c4cd3ebd20a62ac512115448774a8bb508519dc8762c6d3222a8fa0a995c89f099283497f97315099a2e894f94a3fcb94caec4a9124155a5cb3c4151246cff56a1ab1908cb254b90b92fe0665cc48b9871f1466196221d1752c342fd3247d46c51173f90e45d16454bb0955fb153261a8652c1)
(k 9 13 0x19ebf1f68f99f251365f98694a3e2fd9f0d09727c83b0d3a25d2625c7767ab40ef3312f1f868a3bfc83c35961265153b44c34929554c8459dc97a4bfd5a15e3baa49310e3bb2c92a1a65a2428c9b678933b877264934bab41dd261fec35788143b1652b123e2c59633d7e3985ebec27d765fa64c34e8b1186a994854d541fe7761c7c4bbec4b83bb0e3f295680ee9b5899e4fc9dccd1f44c8432e673908b58896ccd9e2b587298688a89f93a644488754c346793e86ce45199e33d16206bf1dd332962b048a99e16c914cc578ee24d0e19c973150722b4943516b118225e3e9a92f4747b40844a0f0f08730c5692999484b947150ee4b8978aa4c23a6f99a74499367d85e9524da351d99b3c8f91f9384d9766f24c4da1c5d9ee1e14649afc9702cccd9649a1e2a99040a8cee22aa34392e0fa4cc3d2725c3e88a40a1e86a1d26b1988af0634bc7c0d6875f86b19635a633347d2e9d11547cd28ea5e1dcf6455290d297c7d2e93107579494c50747d2ebb1364cd1f5188b0f73311299498a307199932934387d3ec3da64935791f0712b5f61ac774ca4d2eb107dc7d2e21b3347d362564d86f56cccb512efb49b3e42b9)))))
(br 103
(br 130
(br 96
(k 9 15 0x131404948a72b6724cc47cae132524a80840cae631725214e5145e7280c342a445d3e8198808199a7d12bb86883aa60213992a128f1294e536253335dc34849479c90d25e8141a66fb5688f07545aa426286a2c7b5da74428f14ccfb34a5c408772051a44cf69b5c83dab4a927c5192b4f96c549394253e26684d6c89a0283d2d466962cb4426567d854902975c88496c4bd2efb13a618774b88147aed5a23230e034b25e2951efb1e21ae4e0d28f61cad4e14aac9314097c54eae6f085528789bd621cd3ea70b94090a9713e588b9469022e481479dd371f1763154a2fc5f98a8b23d52212bb25284a3d5a2ec8b212ad11684b153e23d2f094cbeaa2d731a3a2c4865efb1194853a4bd7211e8730e5218a6d78cad4f032124393383a2e1fa99a2438ce50910f2992847a2441dee99a763211999aed39868a3cb421af792cfc91a2f3980af4425020ea8b0f661aed3a2749993647aed3e4e49984eb167291212812124da25460f66f21b190f72113f2506f4788f1ee9b40c244d8f74e87741d1ec35692f2329c862a2e5e7513a44b0c848f1434f21d5129f12b8484543672434b91169d909a54ef5)
(k 9 14 0x1665396a27c4ad4e692f5230114e29691598915dbc426ee28489b9892b3dd2780aa44c447c9b86c855223e94a24c54344861a4ec65622fc5fa250d3d424cf545b15e22450126c4a5624a602112224d2b323eb178d2e4a2a4f130cb12b68c845de32d44893bc5eab30f124d120a791bc5eac515258880c5d7a9b9ca8c4a5091664ae3e4bdf64bc9b2667b869fe1021132b49cbe53215487520449c7424e42691214b9f625e264ce4e7b023e1281b087d9ec5392b3ecd29312b3ed264da06432f5c9291a486a4e96a42890939f86996aa42ccfb34a4245d234850d4487b5c8959dc931f6959a5522d4fb136177493493f1740ce6020ff8484dc5d1311740cac4ea1a7fc94ef4905ca2433a0642113214264b1f2424fd57948a742453ca65f0358ab42524da24ad31412ebb5698aff58829e068fa242ccbb44881a256325091a9e068fb15e225c89a9c2152e214b12b689a354e08ba3a468d126854dc742528d5392f23c7b4d8671ed629112e20440a1536bb11f3ed269089726d6223c8ba3e7da4c8ba6d02ad5cbf4136ad9084dc84ee5e838a6c90ab4850244df294daf5622667b0e242877548869c4853d54e8b11e0f7334eaec3d4855392d4562e3d5211228ca3c90c343d8915e848a350b3199a6d7225b2724229c29dea8b0c35e9ea9b9c8448d254a2c61a6e5b2310226d7229c48b0d1f2b808b32942034b59a8c22e9b5c9621c54e7709b4ad4e24452cad7e58892a034b598406462362e9b5ca145d9235984684b48cd2915382ca1a9b09191a4295a9d72f51660c380c8c3883fce603174d87b06f48a2e9b5caf5e307))
(br 120
(br 142
(k 8 13 0x43456cb18688fae48ca844a9724c57f0314221535555724e5334852afb4ccbc3ed6652946252a51033fe52848d2bb28d425887da9c7da847d8853b936b109b5084660757206f745d2abb1fe819f63ed2a2669dd947fca542bf4cc942157a52a0255d334a8819f69517e5396701488a75887d8b186ce4808ff92ca41a5462c50b095082ee067fa545d9625942164b295fa853225424d4e750819fe49d54ea4aa6445c9eaaa9ac26ae12680a9d17137aabed224350912eff99a15731b0bf4c89916638a94b18c85f94e59a44538594dac6023ec4caec277190d3558b9f646532bd1175e9173cacd2a1942aa994d899538b329d623eca780a14308b380a5572fd)
(br 148
(k 9 14 0x17e599624cc6c2664b0305d1ec2f4ba9b9984cafcb32f4b18dc1c23ea1143258492f306061163d4a14dcce0e8324a2fc5fa8cb1206a77e899a068b838284c56093392c25033f41868b99c1d07470b12ce4a2f4b34a90709319e1246e0f2550828d630923707628b32f4a31665ec1deb390bf4c9253058630460b0d4e18b1b14230d4a58c949a833c95422c436a958ac184887116a1062942b125a9c2857e132a15e9629b0a5819ea628abc5cbf2ae6750b0e0f2b07f4ce128d89aaaa1146d92a844960695206f54c889206952368b8c34960655422c9612a16093d3d51f16225e952254b190b34492b1b112167194ac5dfa206891175ea544cbd445cc39581eeaf258d9351393d9824cd545fc9420c7b4cbd666a183aec7e9075d884c1cfd598bf30d461272541c92b049286d6292aa31464950746d8aa713d8d8c53d48da160e3d5fa164891463fe0ea192acd1a22e85254429ea4aa8c41deaa15e853a0f4504b48d4e8514e50c94838977e90751b156301)
(k 9 14 0x1314645ebd5332f0a6cad398cb051b14e225194ad4a4c86746d632524a29442ac4bd8dc3446d19488bd9c91b17b194fbf414ec3358b330cb145936284811d461a6449542b113661af672142c3172599873524a81ac41bcc34daf5221ea92b0e570713e618851395390a4e58afd139b2a772558c048392d60849c650d315fa41c9cc349da1a4ee025c98afd5887112642a2434b1460a0ea10a152aaa2764993650aee4a992428ca4ab10c19d94913e5f1663f5173b42c069a07f5dc1c4660f4511b51c341d4958c9012e4959cbf441d095097280d357a284305768920e7eae483b145d81d6aa86a6c43536bb9992b8fcbc1769928cc1448c1628a317a3148940b061a2545923e86a92897ea7c26d02274bf132a73e8c11f699448a52049594a256675da6451a754262b0c5c89f62862b04fd9d84fa1a8927219c9f84b14b9428c128d0d2ccb95e883a64a3508bb4ecfb0b94dbf63eb19ac5c5f972143253d576314928c38ca0c5991208b92a32c12670750aed4a1ea8da8c8d9422ca6b3ed4abf0914cae40fda4a728123683a3522b30c5529074e542c30a9986998c89925e3e3f4c18b917142978d820c7b99a36a183aee6a3d48c87ac048caed42c1232fd22e919335dc1c8c8a12cc9ea32a39c89511ea15da031b5e91b46441c62a8e7a2e5fa31451a864b6520e245fa236a3628a324a83a0d421ec83598b920ea15dcd562ff)))
(br 128
(br 142
(k 9 14 0x1a44ee332711947c0d0911993834a328f8184788f7dcdc49834a4d1f3b84a843d9462564daf4849ee515f6959a51ea90a13f90a48946b12769b89dc644fe32bd14e569a51e15a53c0e524ed621273740c4dc8c8baae11aa755cce3d89b1f6bd1a51e0775399c5ea3d273b5cbf414281a5a8b26e462845090a2eca44dae4918a12a4ba8f95c1c3ca120ff3ba549118a2d55a935489b1f65396a8f15a5a8a94854e935c8b510a4996a24d8aa707b8190ab30a794a12a117e23d66a90937e89bbed091263bad51e2469b25c57646a742ae51a2d459ca4948b51ee12a111e1269b42ae426d4608b253ecb547aa57a17ea32b48b9f6b32b2a48b39f8b39da9c8b9f628c8f538ff07756a4e12a109714e93569374fd461bca73ed0947aa425d377d88f21454a429353ae4d2554fb1e4a28f6a115948d4e2f45d48d3614ea151a34a7a763d94656a4425cb37fa15631b)
(br 148
(k 9 15 0x1073f4ad0fd142ad22856d14fd34c5c839467e95a1fa9b28ca12b50a09b28e5a50ab5eb0914623e9511e49b148f8a350bd55ac31525194228ca1b2889285ea237558b8a303d99536a9036914694791b5190346cf6a19284892aa320e6092b246f740e4aa161af462840cf75da84a928e4a1532518aa722e45d6645d4218a59a44b924c5ecdb2353a148b94e4957a5149521433c957e2858aa38d8428f55ca6c24b0359aa4849094290940ca2c6e4aa10da8d92342a9c90a5a21253a8492af636a383846d22bf23661a9c929ea4aacc3d536237453d54eb97e90945d1f1034a90324a6b5faa43292a62a8c8498645c7fb0e8a1ee8dc8c4fe36ff92a85828d23646d0929d8245d4d03ba3ec12b54f1b20650c1e8a25c2b636a30fd4b947091428b20e7e8aa8d625c6d0db5859c6cfd91a9d0a3050704690a5d53c6c9da730d0a708d9de76973cbf58a146b30bd47cca9b11a195825186542a9c8d8bb22ca74291b51a84488da8687f43426e126d50ab64ab1)
(k 9 14 0x4ec136779d94550c6d0d14e4dae48d91b9d9bc6191f4da76276a726d734713e4d84ad16a11429b8384d98b3b7e89f1429b5691f46d46810aaa6e3626c45b1422d4e629a426e36c10ee2d86d9289f25d8aad9d84dbf4a38f85c99d2512e454b5515031b08915533a0636a31724089b958a326e370750d642e5fa13b7eae4ce47c7ea050d51903838a72d49ca928505b29e6b53c0c5690a5196aa18dc8c1434b51982284a392893a14a18382154243acc21d0a4e542a325e36ff0a4a8e3628c9b839fa2c48dacc8da7c83a6c2353626d3e8f086ac5368da8e4a234b12cc8f28c9c9fa11f278da7d6a137071074da8c13792a7283a84d641d368f618a5838d24588d3558da8c22a9b8db0492844c966e9cbf4839fa146fd9b8fd5c9573f450936a38dd362e1f6a12128ba8c25c7da3ca350b04212a3a59770704792725ab9222722a6e28f5a953293652124e4d34d51c6dfebd)))
(br 132
(br 142
(k 9 14 0x2fcb516aad16a236ff2cb144b90d3fd162b499946c5498c52d51ea911e498ff24d1a454c52d532b90499c58a24d5a1f6b52527f8770b53ba4e36c54c8629fa8d2aa5a89362a6573210b326e367fa3228c42a9c518e29b8689f26c972952946c4bbfc1dd364b90b0d5689dca44b94683c34ff14e5193e0a6774bc6d8a05b1ac4b4288545a9c314ee5e8fd42a5c45555a38bd9aa6d72b118a55c7f5884991ec52d4d24654614a58ab407f4854aadb0ca41fc7b24ec2b906126ec5a4a3216a62a4c7d9164da96c28f0fb4a49aab2b156c365e146b10933496251c349992f19c7b9d8ad0da428ff2f19e57291f6ff1323487bda533308ad1532b6282a46d4994b3b2aea3a6f2b94a3e4a14f97a8ebb25222c9b5c89a974368fe5aa951f2b8388d06e7b26e8f1623da6c9b89926cf64b26eaa84c9ec8525cd44686b4291ea512e4e4abd251eff0629a4993c862a5cf62ed2916ac53ba4e36a1)
(br 148
(k 9 14 0x18ac124a555721fa7962ac44edea3f889237073d546a10bf5084957a52aa51e294f53148da5eb91175c8975e88b6192f5fa85322c4a10b910ebd2aec350a3c4858a2c57216c874d5550932d88f43c94618935ebd542990b12958a235724d542c133cac294bf2f66229dea25f216292f1554ae0ec30f620546b322a7aa4a049bd5327f28e721fc41d397aa4a8f95af5420859ea1a4e52b92a244d4bd929395554624b2b26619e575583a8445a5e4e5467eb15622945194e89146214a728d6240d2b08b9b9a54ac5115256a3c957a0d32b52a8582832426085e8a559a256212f6092f429073f442b051a9b10ab110a7aa657230492cbc2f445609254365e28f134ae0e7f2aa20f554966a0933bc957a8685ec1deb331553d532295832150aec3d4c50f68d987554c8479a4856083b87b3fcd43bc84499366d126479334846d4185d937530da90a1b2f3fa95424b4a10c39ea1aa527a3061a50cd42ed4b9689ca8ea5a569bd85431511b41d36304a13488da0e65142853d890c1d3961d541ee83a6e5a41eaa11451b0d42f540859ced0347c1b4812ce76205218fd5428e6a2af35486aa4d44d9b64a4e55586a8562ad)
(k 9 12 0x4bd5a454c56084da853d839fa4bc256a596c1c5895a62bf66e176b115558ab61a12b09b40ce543151833d8dd64182bb449422ec47d629b568449429f0b14d89b29582ad9b8bb27a892aaad0c1aaa863607724cea2ec935a8c18aa643a95a5da2ab15cd34989625098222497a845898250ab5022b4569760b6555faabab676b109f4d8286ab335d8bb0739caae9f9db061a2b4c51126295556ac446885aab0497982a18d8c12b4bd26290942991fa484a14c9828d08b338852857612ebb26d5ab15ccd423d5a41c60aec45489a9986ad508b910622440c5576a107da4cbba99333ed860fb909432512681943153dab53218a5c92d31481b0d5a991721f6c34855a8117612d47a055ac116a41d061266186d3da6481569391332546c20d5b99c1d76a19a8b930427628e36679c84cd0707494c124a9a8338ff25a6a3d76a15e89e8fd41897285762e44960ea19cd9451a7231451a84ce41cfd418b92361fe0ea15d8bb0ee9728c418671f4f6a156cd562ff)))
(k 9 14 0x4bca6bfc54d7628d8697ca4454f74cd864e54645497ca49cbfd32bd1219a81ee269994899139509221134ca055b29133219789901ed3999a6d221329b56850a6e562849086d1fc999ed42995dca60eb90a38c828547392edfe4ac9f4e45cc4c958b99cc1ca38c390a72465215dbfc18707186ff90a066a27c4bc9f30e329ca844fa6c25d7617661a8672ff5eb0415a62a64898da1a132b4aaaad315fe2065ec8d1d0abd667691c34ff8c886a8e5da244ecf228ca7a38912148da76798eb1459a1a314b312e53c367621aa7818c34663ead94921049ad64298aec4bcb516a8113d489768d90cd448af4246aa1773d207155551a10a9198a32b10a75887aa0e8ba6c45d1f46a9c918853162f39488f54848b886ccd174da0453936b156898a0e86ccd171174da345690ab123e8a90a4a9217aa657729161465224543ed36bd22a4296a1bc771852a62a666222a8d22a5552a0ee935a98a9990853c0cbd14e4bb142f6628558c75721164f90d53c0c5cbd43ecc59d8b98fc5c2e66a58bfc30e062e4899a9625e889236994fcc440d2a7a94a588bb28c8ba7c8ba6d7b1912a45ca75c8a7628bd29632206c516252c650621b3b40d1f5684657a9523e4c91ab923ead5dca582fd)))))
(br 97
(br 130
(br 96
(k 8 13 0x7b97719404f50a97ba0e3d45ec045943a745d9ee2c8bb988bb3ddea48e02f11074e9122346f5d848e72bd80a3c4050e4051f8b858cccbb8387b41cb1a732f7bc3498a321744ea53251293289125e834e91f191234e91f0125f0d8f91911f4a64a0c699176628925f0d819094848f93991bdc2ed1226486a25e21acbb4792b2ec9f2a53b3311e548a94ec05eaa7054a7666818f740c7bbd4b22ec22469539eef540e1a7d8770aba96a2cbce64d5594ea9c95a7c4a61a4ea6c7d936a38f8bb14593bed2323e19d7680bfc3d66694a3e3d4775dcd4a514e3d9f61b4ff273355d9a51ead)
(k 9 14 0x5698b410c552c853119452a2a314e214ac5206499eaa798a3c45490aed5a494ada2b4962bfc4853a4a427e42ff62886a9c869217fb154629c8689394893315ff4123e2668fc9c91a9e1a4cd1f7f877246a714f2f94c855a17af70a74ae5226d6b0569bdea57a74ff99c860ea913a0719997b0786851c354e25e9ca0f0d1461ddfa83bfd8a4e49ca0f1927422c999ed073bbfc3394e3fcee29c7749ca55ab107da9d124cc54e4e8bcc52324e26c898b8a73148f91ce5462a499a25230ff23cfb4351223cb12a62a23e4739569214b4adce49485d4e85ea251f2b1465687b0875ea6c5e9747a89b5e9bd3a524bd2925ea251e0f645afcaf1128f7fcce0f0116248e0253891ac48962844bdc44c342469953bd4499eac5978bb112a709f44a52a509b2ae8948a5248e02a3091bd54e2565da26521ec5da24a5137237ba664a1dc49a9cf7049d6e4e7b9ec177573b94e4bdee404f711399a3cc5a692b44d272263d64224e1b2fada2429e66949eea522e20294cac2ca6d4e4943dd25ef235693129294ab44c523242a54893958b15fa1eaa715b569ec52962214f53dd5a8b1ea10d429eaa717ab10f553ab6661ea5ec8dee2f52380a6cad8ad2966611294a0349202af242264daf553cac949019589b29c7799aee0ef1))
(br 127
(k 9 15 0x33c5433aec5daf426450ce4314a190916ad94aa44c97a23cbd5db0420f154a57624c994652925220e3241c99465293ba843b8a5a8c7794b15622c423e3294aed82fd08f3ed5a24aad50976177351214a52f9aab492856bee3e24aa1040a3e4e8bab5774d448b12524cb148b0c58e91f56becbb176266422247db14bb50963250bb8bbf54a2f48c8bb5098a1275da52a192a648b8cea31610f67dcdd025042667b9bca47d8fb499774d5089358ab62a2842b4f6c515ab11062525ea851ebb8389f22a22e5258ab44cd1ebb60c24839424755a2748917e56d26a11024990320ef52b69345ab65220c3d90620c83a4a7b94abc10794d2503458937dab56212f14afd12989b068e671127e9831725299c1c4a4266723d653472532f33a2e4a4af83ab576113214244251356977290ada68ad7d8a545d7725252fd04ceaaa3ca4f65dc1d8af1129468fb5e94d48c5ea9afb1128a8a19194d7dce54629a91ca48a92392ac55a0eea3116ad284b10a34a83ba327aa8493aec4966e93bed1ebd60857a3c14257ca6667b02055a50cce5258a2c3d92947aee0f01)
(br 142
(k 9 15 0x538992f5268f17a2f52629cf75354b2904994a40a8495902c594ac43ed5a2b562494bb26eb15087d91e4858a9910d56ac431529568c55f94e29cc547a8423d324a5422bd0d0a156ca563250c558862a3d2950bf54a31497a844bd0240d624bd42ad8a8a71628b26cbb11f2f09923d4e58890a6f29508a714214aa194a2c8f62cae0f092629183dea7311ef332d6ab91522a8fa3cad1711f237e88b102bb26c2bcad1623a8a14699c8fa38a92848f2e8ad1dc314e256abc4a50950a3d032b11e5086b1ed5e5ec8e0f010b18ca1a3f6027b880bf47ba657e1624c9b40da99929197ea954e14e2fc6d06d53a95332f20229652246b1518f70bf99a945fa066d4cc942657628f1958898c0d179493351d1748e02fd5084ca530321a8191340c49a8e809eefba69ec86942285332307dd1d7640ca75885148197bedee23c5d9eea194a955af1)
(k 9 15 0xa35e8a5a9a6752ca4a912341e1a29695b1491a56a194ac4459f60a69f5d8949fc9f568bb50850ca49d4d90d1432953b045184554262a64ad979fa11f8aa24a717a8f9769509b8fab4a1608b1838a314b51ce495cbc4d8c595c1e6e3f5073048393560cc44c946839079893160a543f6563045dc1eaaa11fa4acbb83b148a8b12854a2ab212c4a1838458a38f9435560ab65222aa313e142a556cbcfd12fa5976c1058d5536555770786c248aa52928589025e99e9a4c6ae26d230b12f62a1625ec564a2f52917a9d1128aa069b4b2822c4bd928b122481a6bed462b228d02b1040a6d7b237e83ba848f9d40ee9b8fac44f90e2b29f28d2a48c4ed65294daf58213a40a845dabc4ad230877ea054215b2b57ca4205294daf60f01052d5dee808f7979253149cc3448e4b0112580bed4610249ac42664b231ee9492992a955a20250af499a522572962a95fa0ee4357abb4a44357af74045894aad14a2c4a5a4a9c0ef355d8f72ed320b29aa7426a8d3baed7a52a858217e53ccc5894e0ee912b66614540a84bd80a6c28aaf55e8e2f48b15a4d9dc87998b1266a515e1646dab933a4ca43165299cd54f2b10151e564d4c52b4a2a6a52a6e66264a514a4ca854e14262ac680a8f2b57aee0ef1))))
(br 127
(br 88
(br 128
(k 8 13 0x48c94a0a2bcbd8a9434b20afb2ca2ec45a5c93a2eb3a2a2a4848b2ec9995b93c34b30eefb82ab48a9669188ad1c5ecfdf605095c7b9dacc2ce2ebb2769f56c941ec8b4b9464f87b28c3da7d8a1059cbec2ae9721ca621cf73b59b0448c97aa825cd73d428bd8a84fd0ea327c1ec6b328ee4752929a5d8a51443a8d424fcc11f61156547462ca4da972768ba7d5a45c35851af4a2a14de971461ad0a8759c6c12e51a84b335859a149496543a85161668512543892a2e52a1062ca612af3d899a844a6122862e9713394a0a7b5dc1c9c9394a6964e63e21ca0a7c51c8ad050efb9388ea8222b418ba7c2dab6244d68722a938d88fd142d47d3ee430522e15c83938fe284911fd0eb305a6cb2512593a43054fb06760f6af27293a7c4a67a2d4919c91b4348dc9515a0a1e46cb)
(br 120
(k 9 13 0x21442a5c94a1c3f53e7d12e21d225d93d08b96e3f254fa2428c93948873052341cfa1f7351093eeca252853f45da666b3d1225d8b351c91c7d3f2544b2c94884b2d079a91d5144bccb41e8e94cd6322328ec6ccb0ee8cbf4418991ed7707aa89f065a7e471f05da667e83d1c41c9341907338598f7075dca64aa10a33a909429397e91b32c7512e598972cd7a858e8a3a3e671466587da5cb342a44839467512e449fa65a0ebb9a92f0b39ca3efd32c999770782ae40eec141d463ed253f4cb418fd2cc8f92641ceea3126cb488cb414fd0cbb4c9432e0a92d249ea4b094fb14509294150745d66059c96523da85764dc6724707658a54987b27e933b845a1422e52a10fb428bb8f9bc4a5427b082cbeb64651f242fd4be764fc4cd6e367da4d2e2b6932122cb25426764c890d2525829ec819428b232849099d9320cf1f82b2d3ead)
(br 132
(k 8 14 0x56eaa8fa5c51c550712e8a86b8391b8ea84c50939cb2c838438ef3941d4618246e0ea325d8a26443a8d9621c7da3697599d43149cd2c4394792a72fb5189db14b37e955272aad2e0e41c43c549365a0c5c94265a2e32c99a860e284cb41d5e21ac10e242bf483859a15fab920e465557ea852ebb1821ecfa23685304a34493d08759c648a9f49e88bcf5664953d8fa259612546e2a990eefd14f4662acb5083f512c108ed253d979fa4164a7b0429333daac6c24b15a79414d52544941475559eb2d8a9f1428b845e924ceaaa18390745c252579da2ea1598cb518cb2952625260a8cee177491673b0a71f1660cea14595c3b89924329509ec4a4f65d8abbf52f9d92f7d8778da4d2e1426714caba06285034c94940e0a49d2520b219d9ec1d8a659c6c9aa3a828991673b45e7a2948bacca0b063e4dd178ab2d3ead)
(k 9 16 0x13f339d996ad112272a3132cb41d7228cc132c49996996284b90d4e9667b2069d92fad9969356ca460972568af21a59a7c4193e3392687658ad146cb94a3e0b3a3b2e06272a3305072b4554fb43b2e2b1911960a0e4ce4a25c52cfb9ca8c3d95e5dc1d722647d9332512e4fb05076288fa5c81a2c81aec3ed2e25cee819ec125a3ced033da7cad95b458975d9f69356877176af123519766f081a7683a3a1c8a8a59da4c449163e91f4ca2e4ee4a9f65c8432c24c916588aa7c9734845a7c972cab441e4a41e2a3e9075aa84494b59c8ea197474393d4e6764cc4e6beb4c9421d3b45ed33d9a83b92e511033ba4c9ecec5098a4953d65a1c32e7b17a0851e7699c960a8920649a3e22b4120f555091f0ee970c1282892d8a13da7d8a991172651a5089945e2a1331d6293b24d0782ae642176598bb24d1f2ce7a86a241ac91c7cce4152224c8fa7a86a5d76b912533925a39258e84eed32541d76a119641c4b9de3ac521a508a132d465988b13b59a3e6f1427b4b865b144c8c2a112e3bc3526ad9484ee1a8fa5ca3a3e9f16a8e915a089918652a10a117a57439172f4a14bacc5793714347247174f86b51c9327a9485ea868e5743b2c8ea528a859ce45ed549c88fa5cb3489775d82ae632fd))))
(br 94
(k 9 13 0x115112bb06b8f865a7ca38a84ca3c971054ca7d76f5132509053f5221fa86aed832911f2ed22176b509f25d769912626576fd5089d1328aa7c4c92e45c50912994faed83191723f465ce5124548949976092b2d3e8911d49ca428c3fb2e7224e3a0fecb4fc544c99608d8ad2e0e264cb4f8fd4b89741d1ebb50875065c7d129f052cc7075091e284b34b89528442c644c869a4a66894faed83090a147e367d99641c5ca642860e3d67246e3b331825b1eacb23a8cbed3a23ccb132f512e60a0e951094a4ca3ec9f25d298c9190974cca5ea20c6383a8576f116635844c9d762cc897d9234548d27c9fbed462241226b4bae44f86d2452e43acc1eaa1368a127d1216b272935759859a9a99c248ea9afb4ba3c9189ea93272ab178a8931ad2e1ad66a38d8b30975095e5995314d4a91b4b1424269663519ac599422851ebb838424d67da840c69723d42bb08f8d9f6a30972128f9d884a5c878d88925df6b31664b492c24ada671b2d8254a647ced335da7d822447f10e6112643c5c48bec24a5a95d1e16a5745526a922e0ff398a8536133b2cb39928476323fcb5395aa841fc939ea8e2461fe0e8bce460ca51a117a5a473934a8c918c149d1b48e4a49d154e62e2844b53b42b049d9254b69a8984a7d9701)
(k 9 16 0x4eafc4353a44b2cad09941d253da367d88ba7d96c52ecfd04fb2e3e8a9767e91f4a42fe528fa4ca089918652bb50c644648cafd3a2b49f15b296286295a4a9432946576284cb252c51322b465a54c510745cfe4ba8652252a18caedfac115a5484b5f6ad60907099a98c22cd167dab5421665797e8315e65a3e0638fd341fe2b414a542ad196508cb8fa7d12112992d4cb2fc658cb38a42ad11d6597e4a55aa1498fb32c7e997411fa56997210a31f68da4ccb8e8fb3f51b32e8240c7da369332e42990cb41c264f6bf8e93e45ca4a64ada76486367d997352767da3665d0451d553d9972956a844b97e2848f5682b73b509ec43b2d3ec16293327a868ad436c2810815692a49d174492f46cfd38d0492a5e4bcce25e679394947ccb46e2e4bc62c6d2e32c99a96af83c845fa3226aa49fd215683dccd21242679291923e495199d99dfa464bf12990ab64e19ccb46e2e4a4992431b252fd4b8909219ad2c4188d594c625b4d4a4f73383a84314950f6a14f842ab4c51274a4f6a14b88fab434b14a13fb05770909296689254a10f6ad9487dc64a1224c11f67ea36b305745d6649ab63e3ed1f093474e3192cc2be0e89132848b39489920e60cd51f4a632952928c91923335609092962127f99a6a61839070bf8ede41ee6a894c88c97e9929e4b97ec10f646c1e52a1125579664b5254bd1d5092f15f2523284cb5f63ec90a3a84a866619c978f892a8447d262cd5e1b5215098652ad5d84b521bc851cf69f2ee4a89045d76c146e5a8292145dfa28e1ed3e5da24106a3a3afc3d976ad92d243d90617e839ee8e1ed5a1bc8d5dca4176abb050796850b066a2ec5693e5dda44cd770792c258af1)))
(br 94
(br 139
(br 128
(k 9 15 0x176b30871bd676b06f94c8c9311b4cc7f4a5360f1a58912d6366b16a3c4fe42a6d0f0708a9661e27f83ce51923686a25362bc4ddf68da76b3058dac2c6b3073fa6d0e4988dc8c8d93e25cdeb30d61bd664dc1d0a126af27c2468a9656244a6c24d5e15947d1b1555536b911548d3e49a8458a72226822252e4a84dce53b2c541438951e3192253eb333bf48aa0e7ea461071025cbf667533788d1059ca4a7ea2ab111a4e525172fd589bc2e56245525166fd10307a99ae9624cfd7d87726c2d5362e4a687058a6d0f330974da4ea79ac4aa4e36a307d9768da5d661fc9295c226b294a3446d2992a2a4c478ce60ab14d8b313a564ae2748946832c951521b0558a6d0e2365b2ec3c51b2eeb29517614e768dacc8da0a46eb29b4fb0453d46244b92c48921ac14d8549145cd343f512b34b94120a92cc4226365cd344bc652628457093c95431907ea84aec12b24e8fd5c860c96528d1195087ec6d294488ace54d5cd0449499c55424cd46690b513a86b05361828accd462366749ac50e224989dc448c14943e91315ac843cce4649c6c429524891548cd260c353ecb)
(k 9 14 0x5988727d96b12625888aa8e5e4560e095c55334393343d273165ae416654c9d5d90e32d3e899884fa76321124e5373313e9cbde1ac1142284b94356207bd051294a84a29422530713f2386882a1c935cac6322cca14345989f4489f5d90d58c6582fd12a3f51b23e59b2d1246ca30972cdee8a91549b2d720b995a6426d3243d964fa249594612b0f4563643c9f65a4c8daee6228c5d9eecb23e4c89f65a2449ca48d90746e6251895a1c9f65c55424653122b0d09f42946b311b4c946a103acd44d4ce3a9bd363f51b49ae44986713149cad0e0b39ea2b1b4353ecb588cb26c87a8eb311b14b0d4daec958b3435ee32c9b58a1c143158d82ed2a215133586a7d83090a12cd8283883a847ea0eb958898a8cc1139519830d0d64dc1c3594650923086a1cea48c1cc14dac42549b4c84650d37a6d8283aee6612625576519314dcbc464a12cd7621abb1629f4db049c8a12e6922c4938cbf63e2cc4ae0e7e926a1126959484d63226cbb86b05eef1))
(k 9 14 0x1ac2c50135a8cbf18258a02b3182809623f52e4cc94a66b125a23cb199c060e3f40fab199c1d2f495ee9b06758858a6d072669780b2c0975cac4f74c87b92f3916226caf23e030799827457a3e0f01136f792867224609e24cd229d0ce2e52eb1086c753624566f713a59aee5e7b12365a0e97887b064a12f41d22b913986a3265b04f199919232c104ccae5eb98a852b2c0cf2f5c88f4358278a6c78922b37b9194347b840a0c679784ec9519a3886c3c7899e469b0f13e8a333b2c978fa246fd1372f41cceb958887a24b124a59b0493b2c1629b5185896b3965829ea3ac5534d9973383860a6ca3274a913665ac64b2380a1c0a3aa6028f9291926258a241ec438cf15a3ae5fa24e87c04f12943f65621e662c64e87cc48088719d73150f14052e2c4f10b59c92f01ad899d1d572af0f98ced961c4910bb98c2494a1a21d96b1133869eaf127e26e621332b8a87b4ac9b12e98bed22b997a4c448cb4e8cb275622c612091899a3b2e624cc3dcdea3c248486d4c91f4ccdf310671b53247d333dd2737c651e891764cd1f3dd12266cb4ebd40df3999c35820a92251f251471372392b0492889b0891c953a48cc12a61acb8087b93999c347b8994ebd4609239cc05e29f))
(br 73
(k 8 14 0x1ec628672444baed732f2b60899cc3444bc58a4bd72172917da8c7888fa56f162812ec5979552428a912c533cac94a1225c8990c7c8f9f63e88fa5c8a47c7d90c6495a3e8189b29e5e1dca70ce893de77315cbf419e5653c3ecf633a6c7dc9e8e17278cacfb26e2e1ee53a94972b68f8f16299c43d573b92e21b257b90d25c92a7e4e7b9d8f118a8fa1b5749c8ac5cf72124ea1a24aa4c248978a7c8fa1a7da5c435ee257214352f2912124f5b868890fa38a2d7278a9e5ead13ba3a4e1733122a98cbc98cedee8b93b1e34727633c9c4ea1b174f93b0c53ee8f2745c1f687d1c92bde762333b0b98c9e34793862ae62f4d10f3de760b990cac949335cc3e8e0fa4e973479389997e2f313b862cac7b886a62f74565ea3a0c4c6564553b938678bc050ecb)
(br 79
(k 8 14 0x60a25254650131426e3e819019dab447e4284a4a1f66262a324cd3b2771748e02cb07e82dc7d828998a328089db058a16662a3f0913b9ca4b015681dd8b31464495153e8678f98b0913993c0597530a38ca02246a3a2f1922e91c059616451d1fb0c849c8f3011174ecde4bccb28e471956a7456d3b9c897c84ad9ef1913badce55a47d0348501262a0a42a92064ec52c5eaf1926615b939ee6f22e819dce58221c4e491c6667272671765c341829b8f88fa767e99c7b28d6648cb33e89cb061a272c18089dce49cbf49aa8249612226819cb058a26509113a3a473925697a4749102868814367628f1345d2b27299c8e92850b3305232dc7c939257b949a3c0d5a18b2b47c8f9014247940c9c1fa8962a028ea4a8fd1c4e549999392674927325a390193c8d96f1)
(k 9 17 0x3f63e42ae4bb1f61f6ad8fa76b306b3ed46770bb5698a176815c907176ada483dd7262bf462b043c54a80ab6762b48cbf63e9727647de247c485fb3b5ca9c8698a177075cabc2034b48d535195ecb11f1fa56ced2e2074b1733b5386095b2f1726728d0725e518ce8393433c0d3617286a6ca7a66599291292e68f334dc1d962026b0b35ca2cfb17256aec9b13352cfb5193207d3dd23436669b2ed5a4048b3ecbb42d24232b97e84dc8c78a1a7ba029728eb356880bc49c9311764dce5ee1664dce6030d60cec9d86b4b8ad3f56651859ab576264ad1017890186b0478bf5371f136a989b5c87ba6e1acb8b9bc5990a26e0624a99c1cf7658ad15a854b93b40c24a99c1d36cb2ba4ca5c9293241ca399cfaaf919ec26cfb519827e89b83a5e918339947d247012023eccab325e7e88b83ae50a20e6b3ec62a5723578fd1ec599474dcbe061365990252cbc8688c965014353614e650ca78d1d015998ac1094b150221f310c54492f2b46572fd9d93b48d170fa3de76103338b9294ccc591ce45c8b9989333dcfa62cac418ea3384dcc50220c7d4e90722491b15e245c519e28c9d44d99d734704d93b4713659a9a83a062e43490a728122e16666b910799bc478a1a9b0b25c8fa9d91c059687)))))))))
(br 98
(br 124
(br 122
(br 96
(k 9 15 0x2ed4eb946c4d11b519f45197e828bf28cbb9a8a72fcbb9ea7444e8e4852b43e4624e99a4263997471534de7a4ea364cd972b27645a370f438bb7f91543421e1a4eabb3517e43c99c55275388aa4f6f4353732d0f3d79a944164e4d63644cada562fe6f0f2567fa6f1504bd0aa722a992d4bb1ba6840d144ecf387a2a29613379e8ff1153cd173746c43e6a88893bcc438a779d162b7d1394f45dcd61e264519089917e43a9e376911b44e721ce421a45f9cc919e645a1e2ab51279ea7290c153a22b2310f414b59dc9c9a94a538a6a056b1b15f898692a4a55189cc9e0a3cd1b32c799447f90252aa50f3386a7c27323879372123ecd4264b54e9133ece6362234d514415773520a2061a3ece64e13e5da76422bb27146566731b097264fa4ec860229b2725628e6e9ca749ba1e95a7249de61e72722612d0f2ba69f62a27cf314e3ec3c29e1e2a43583fa1ea5439f6132b15221f373ec8482939918b5dbc3c9f5e7279eaac8993d958f3117330ba4e8ab3e87d1e69d43cae2a4d497a1289d7431e722563ce6eb588937156518a32ad6a7d8ad344154e559473d1334ed3f0d9384ccf44f88795a7642cf)
(br 132
(k 8 13 0x8acbc27e5e838558da4694b3d79c9c8691b1b156979962f4c322695aae0e27c95a4eab7992b14b95a27074bc468ab24d0af35c844d57070a72d4a32ae4ef30fe5196b2f4cd042a5e64f61e41d2f0bb4c94a5493d55bce4e52cbf043d6de72f8dcc41866787155cf60e43c9f27aa565861957072bb2f46d3321226146bd4351317b2b9792f0a54392f49af45190a4caac97a7e36126879770d12b2ecba4a53251c46d0e939caf60e46c98c9c31e5e5197e8d25698861a8e72bd2729a824e832f8a852cbe530d79a8412f4f92b798f32aedb5b25e21e571546843a8f2b14b23663ce50e39cbc97d149b8a4ab28795c557a25630ea68f14b372569baac5194a47842a267d55a6409f529966e27c874792b55aa489a1e9786724ca995ae67b11)
(br 144
(k 8 14 0x13d1f451e2691b0c5d9012ed56678a52848eaa49d618cf15e539267f8a9275866789d0bb61aa5573d022c6f5493aab33e9e126a91769d61c74e3070cf8989ba0ec320ecf4592327c26f3941d3ac333eb633e961370faa0d6e473916b11558ab8da8c9193b499fe438812a53e13d3c939549f451ad556cb11132d2f9b92f32dfe19e61c7452cdc83996ff0fb1b0aec04faab3c83785b1d25e8d93d575fe7d548ab1fe37ac2732e44e4732c94746d334eec22e4df1d5a853b0c4696b1115630c95a4cab2c8ab30d77070735d9271b25652d2b419373fd1b4fcbd3a99)
(br 138
(k 9 13 0x4ced713142a09376197a55c8c45a962f49fa087f98ebd508bd043a2e661fe83a5d847f89f3f8ff5196b414ccbc4f843a7d4e08747a7d6a2fd4b23a5553f2f4c8bd27c43ad45353e21556a711a29697d857a99508872f42d50e51aac919375f8ffa5a66031b0879984fcdc9721d3203fcc2994fc8e824ac4b89943c8e02cb08097655ad64e28ca712f4fad636146272a0c050eab1565a8ab46d4e9f26e5387b23d0ec3918c316b2f10a618a6d2c2ad1f595aa1e571118618657cad2f338ab4bc4c9022ae833d0aba08cf46caba4a8e4e2052b49d332827924ea3236bf14a4091610249d3e3646d2b50a832f5381ed5f33113272fc408ada966b22d42a0cbd8e063a2d61506972f1465596b270529ec6ba5ab665ccc266961fca51327b16eb62d45a8fb5b0e242d3d56294b565c8c53a662b2a72d49929aa129b01a7c6c536020aba6ad62297a7a2227d1749daccad0ef3)
(k 9 15 0xab79a03074446195679a230f14f1b0cf539565051244ca343c53c6c43e7a13d3ec9d4689aad3222c9925e89a9c89b0d4213f2346c518a33ce0b0f44482828d0549c3e6230c8d8880a72354d0e61a8d0580a6421ea7798ab14ef3468f382a046791653986a14ece4989e63ce1e13397d85010853e94e1fea343d33318d8f309ecacbb61923559964c5e70f14f1b18711a296931c91a8c16d3216de651879aad8f0520253888926a34cc6c9e8a189879cc491c060b0f13a8e848cf623c91a8cde4990f3110ea1037a3e4648d4648d0f015e90d46c47a8d134153f3312b415138394679b0e72a91566591d79a2215b55c8c30a022ad030544e7233cab1332f11d8091d67c1c56d0e4c8a355913067a6d2d9f110ab28e228ebce4e405110fa4288710e8f25e8550886aa443a2739408bf44d2f4ca7c21ca3988a38884688f43d2ca380aae36b5)))))
(br 97
(br 136
(k 9 15 0x11709edac5490b5b84cdc495372c6d72707b908264ce51cf42ae2a908a378c962e3c53522aa2df4650bb3ce4a892fc3ccbba2af4514f127c44bccb0aee4b4d2030d93d2ca389ec862e4848707f5890e4e51d909ecf31213b89d43512152ff22a652744fbc67aa39bbec2eeb620c9e9febb9f83dd7643672892fc266ae7ba2f3da59393f4b90a93d87b265764c5faff07b225767dd1413a6321e7a9394d13e5195258cf64af1a3c4c474fd4c88f4069617a4c96445a7eb610a5943c8ac044794b0a234d6d469f55c8ca6a3a4f6720e31d1121399baae554c93726f574295711f538788f2a4db3d848ab1269d051ce654cde3a2d53a999088710e850a721d729b99ca58875585656a875cbcc4245ad650e8f8a84e9573d14d58a262ae849fe7a8507f15635d5e7a8f788a71e63c4ce9ed5d1711e55c19d1f4ba993d44d2106747d2d7213e6778d1dfb2b)
(br 121
(k 8 12 0x13e51a24992c445d32fd22a7e8fd4361227b2745eae28c848a34f61e8bd5e6227b1743c8bbf445dfa9ed25022525cd1c8e9177ea928158a144750d549154250d25255a1aa9a0a022ad6228a5ac749ec3c4f62e95bf44ce2e2c2894f64e4042e91f6195c5502af04ae67177e92b22f3128eb18492b0809634b928b0a266695c5e2a494809631d0b923cab9ec2411e55a26831511e23c6f4ec164ebd1392b2b58e91d8789397b251592fe6f1d14b99c361228e2ad29a5a6717089a48a719c87a7c9c5e93a2756a10a338bb4d36cae2a53cbf14f94a6717109a5cadfaa1)
(br 126
(k 8 13 0x27aa4a4a98a1492a62bd0bf92a62a11423fca38ff42ac442bc48397ea192858bc44e60e5fa86421434914d9e8f15fd5e63132ae55c93102af9e8a73dd1722757262409e2932f4a59ee89a84ca43490a3aff45cee2727b14243d0a78a2c254ee4793d44d0abb83ccc559074083dafd07508ab10e56cee5fa8c7b23c8ea725153955c1d7b2315e51d3d42821e268578ad60ee7d1e20fe4fa150317ab8932bc2fd4257bc41dd021dd26bb2429c976990b94383c54f572be7a85839470a524d6252cb5873a3c854329162a390e296a1142b18b849ac6a62c4a5a42a194a045e94a538b14852621d42b90b14993e24d4a45d2129a43c4d42f133867424409e298a133d0bd55e6278c14408672f57219d421437778c4d1f2b)
(k 9 14 0x4f50d0f71ded68b0a92c4a18e9094347893a868655ec164f5b2ac9ea1a27a6b5ed2c82a02404809e27d476921ad5b22a8e94c829dc988ab589e33d5ec8c7895e5e91d19d423c458abc548ab588b178af67a3c55721aa113d434b24fabd131324e8b849c766e12689126a186886c9d17788af24c43a853afb16a4e87fac50a425695e8bd1cc4dd0916b27485f6ff33884d24a115249e2a4de12bd2029d3d9133dc3de3a4ead42ac9d89ce47fc84898909ccab95c26ae23a80bfcf12743c68f130a189a2c809014e90944c44cfa4ece49f78d2c8b84fa3b3d898f13de46ab26e93833a134722b370a12f68f277f921285014e9274dc0ba6750d1de2fb51850a029d10d44d42b50bb4ad431511213e5da24e21133344d2b50c242bc6727c3baed1252d2b28e95c4d42f147c94958a73c6264e878a724ec4c43e62588ab78cae7a1479cc4e3a1ad5b11ebb21e5aa721633d8490547454d349d0f25a93a9990858d3436cf45da75e22c46d1628529a4863ab52429db2cad2644c90d6c9ca4219de32b22690aeca2a1e4acbb789334acbb909b487a025d8aca9c90a4f012ee4a9d0ab879770d24e10af7a2a728487b22c45c8c4e9272ed332b90c75420f19ea1a7540484c74998f128e91ce501476b67b21e919234051dadaac2ae4e848ab54840c053a4251e13a55c4c84cf50a12109745a3d349d13a479273d78cac84a7a8284993b47908a3a3c3c68e7b898479ff3d43482a7666bb5790f11ebb2565d8bb87aa43da565d848d4687a1d562ac5494648d567112355ac50a28482c0447aed3b39139474f6558792a421c9323cab9ea16561dc8f5dc249488f24cab9c849cf6565dbc57b07))))
(br 82
(br 101
(k 9 15 0x11d45c2c63b1b252a0a7a98c3c2c63a27a714461f4509dcf5458b8bb8d8868a92ee7b3b87b044989741d175d90f27cbbad9ee3e91743c4967705ae820c9f9b9ef3b41c4dd3f0f1231774ba292352e9e0ca9f43c5caee77171522a53e45d76ff9e89922e31d326518f058ec8446cf7494da0c750c957a08799a6a9499479c1e1a0c7509ccbb0e250a5c9b9ee99984588b1486aa82aa63a4cc87cac8ba1f312568792b3690f9881e62e5d1b6c2710651e6764749f4edfe4cd3b8bc84878da2648baa6aa12b5ca5c9591e4faa4cb1110d2768bbfd3e1e4279b46143ac49592b43d1e4348f4f89f1ee99cacf343b067b091214ba1e5d887798971e6876089ec45212c4a11e62ae2e791622c3173cce24f622a9079a2c67468f33eb068a09721e572f0879988722260cf6571710e958c7979338bbce1218ea12c4156659b933958992acf345d339e9849094f0c74cd1d174dec24ad3d88aa63a21c4187d2a53e087b0beccf3714b4393746c446434b0da51c8d3f1725ec77fc543ce6e06790aec4f4bb94c3e7627c9325d0f13e4baee3622a23c8730c9427cda21cc7308f27d1e60c2c7ae9378aa2c97918933cc4ba7c4f90579a1e6613e7999c4788aa0b474f8794550e7b855bdd2e7d1764ba4e5622c4aaec52d477fa8c2853e2ed06af05c9ff151fe61a3a5652de68714f4ed761833d282a2bde56204a18ea5e2efd)
(br 136
(k 9 15 0x177211764fbc4539f69d2f42ede30d1527d8fb909354ec11f072feab370a99bd16131d0a184a820ca50c25411fe2fde7373386528495d050e504a09cca0aecf153bf4789213ecf14e8b0c84638daa2c249381fcc74497f3b0892fe6e43d16daf1928a91332125e5f83dafe7695c263a2620bf84cc6964ad2f48576a12965d94b95d048b94195bc5fb471e241cbf4e89dbc44693b78a74176a184af64a4ec3daee1a5144ee6e2ee27411765590950cc5fa3f5098ebdc24e8709f49a8e92247494948b9179b89bc75f665b092717b251fe579f622e9d3f4bd4fa1f374491749c8ec8c8dcdc799772526a8ebed7e25ea59fd27055a66431d95c541177f984a98a89da2e3ec8baedfe45d568d909217e83891ea91fe8b9e6559173ccab46a2612132a0c545c95632c257a09254c54a0bf41ee772107126444d04652a84b994da43c6d0ba36d5451a1e6554c25273d)
(br 94
(k 8 13 0xce4c9464b9e48d925a2aa4265253ce1212e9d21e877e88393d4cc251509f2ed12fda09843c905133b0c74829ef25262f323b1b262a0d155213e5dd04959763c84f9ecbba0cbca0c6c63a2e9391749cf2f38a8791766f24a8e984132733c93330cc427655c3d2b3c895afc9f2ecab30d05fa71063c6c3f98f2f4c92731de641c8ebcc7987f31cf71263d8febf8ea641fcc77989919c8f958c72ee0e27cf35fc96120e65d99c8f0fe4ad2e5d8970c725afcf2990ce8b9564393e10e671ed2e46c439ac799ed7e617ea843d9f6257158d8bb8384f8df330bb4ae2a94c5dfaf1)
(br 87
(k 8 12 0x224848ab78cac849171fe4ed1e4213f155889f12344d17a5d1de2a31154265648444ac4f151c6c5485da74558a0a96bb7fcf51d9084cd4b5dbfc9ea1b1713d3093d474e250aae121257fa2ebb78c1c3c90224e99c94584e258d155228450c942c255cf64e9592723a6115679a49c62a414368ba7910d4a90e4750d31d7ea108b90f334ee1a113334ed8eb184bcc3ccf2a0a4229c9ec148389795977414087b46c46d2b3cc544ee3a95a5d6225cbb09da924b79a9d4207b899179dd1c45e76bb14e8bcade2fd)
(br 80
(k 9 13 0x5fbfd1514e5d8fe5f98f09063afe128a92b47c947892b476122fd150499e54e63895a9f2f1fd2e5fc85331b063d55320a29c5770d26ea39472aa8b1d848bb435e307063d764a0fe63cbcb12fe3a17e5d1843faee1a1e44969e4964e6d0dac710e4757f498abcc8b97e08727d7f0921e89a0e8b17e4850f31ee71506745e5683833a369f5fc951a1764f9e76f12e3f90e5151641c5c4f90e3ccf6bf86b041cd3e23d564ad2e1fc9719d7625c875f895a0e7f31c958ae8ba0ebb1072434f5d91724e569704f498fe5d897aed2b4bafd323c4bb2362ae263c4bb9592b25cbb9dda421d8236ae41067125679a7667369474cd451218dd3ca0a93130fe3992e33cac4bced824b538f308779a4c4ae42898999790e1764bcad0f44e76455e66712b41cf360932276f128a4eec2a4ae4cf1745895a373148497c743da921ee6225cb144c776f0bb7f93e27d2b4ed0e18f25237317999c4dd71a793bb089f2ecaba088b2244486b95a1e931703fcc5e64f86b4387fa4689d1cf33dafcc2fd)
(k 8 16 0xf324a8d89f2fde6a913211ea938c2427cbb2fe4af12baa286397f5d2765243d1317f1b9a84f94f1309f4693b053dc5d9064fafe4a29cf320a7ba7c3dd06bf86b04608a72043c9ee82b04e60a6a72acc214e204ab7ba2f414157627cc778bf421e369d8bb4edfa23a929e683a1e4c5418daa4a092546c95c1c4f50598bcce64b8795d92541d1d2830d20e6d54c242fe361e5e7150ca3ca2a4ad2e5dbf4e24951b1fe4e84de771d2569d9783c965aac76369927a1c4998e8bb23a5dbfecb071762ee3617347958892e47127a27a7195a5cbb9dbf6423ec8bc6c84917415530712531e4e31d52124718abcc45cf32573b3c897276c782bf5623ec28efb51c9495c6c5dc1c5da36237319588ba252b9dbf5e293))))))
(br 87
(br 85
(k 9 15 0x1111ff07415011e20f651c46433d2228d9e64453943c93bcd13150499030f2569f3cd12fd0712160e20442c8d962373905343c55e74f242789394860249cff8a8fd454454fda0a224549fa76fd588bb78dbc42c044ee2231e46a9298a93f47fc844acea4fbc4499233fd3e79c548a9153c90a3fd53013ec9425c25d12bb29880d14f10bb9ec844f6725dbf60e27b3905354d143fc54fd799150f341e029e9f4444f1a28da879132773d7e94d0a1fc3fe3a48c83d2e026b24d46029d162a13b9ea7cf37edbd971720e10a9cd049c9e642ac6368782c6731b49e1a10a9cac63a4e424d631d7e88ecdd0f058c766e4ad139cbf43a93f2788883a8e4210eb11626591f2b0fd32d11878871028898e28e2f4549de6898a83ea8ca28771ae3a8523a6590747a0490888c9d15479464750ab980ad444946234e241d2b3ce7a11f250789d4bb47895a1d3742c6c8e93b87a56cb2b643e7a1650f43c1c21542f39a9214f49eab69f1fa83aedfe1fb2b28c2ed0f44a571b047ad87e9179e9c657070e258bcd2641c95cdc9b88783a34bd10f4ae6efd10758a431d24e9b8b195c54548892a4ea15795a2e53429072573725679c5c9c9530f3e87312b47a26890e24ad17298eeb146cf62309)
(br 79
(k 8 14 0xff22b170f6318a68744c89aaa4d4c6499172d672b11f65da7a23663588f10fb7894d1b8993d03ebfc9d9092748d131f5e3251219bbec2c63a5e87fced139ec24f7111373c65608989a467d3d92b0ef338d9210bb7fd05052768da464f65622f3b48d2ba3bc43c67651e568dac4a6fd2361fa3ed6a771f73d7f8851f5e20fb8aa12ff0ff445f69d2d689c6cfd2468d9fa51e26f144a8c3ecb540888a2482a053a4cc7ec8c205771786893d642d8a6952728aa127ea8cab849ce5338ba4eb18dbcc2c63a84901525379d8578b8a9869172a42a5f630c84a2bf50224652e2e2a430a266f151764ec8ecdc8e8fa46cf4c22247d1773d54c849d9239ebf452d5b9ba77097f89094d8abec425fe27a7d3ee433b46c51cfa84cac27aa3a9e7d7ec8de2cb)
(k 9 14 0x4748ec947d10746d0a28b1b5187d404f616a3ed159614c3ecf7110a63dbf4869fa204f14ab2e768702050a6b14e362060e3ed4614751ae4a2a05960974accefd1e235c1c25dfa1ad0b1b083d1636a328a41885519474552acb31c5c1e30795878972fd1e30728cfb2029ca3a4e52a16b0143c7e85b468b58ed568b1b8b887a3695bf6769307b88a362127b83996196871ec937e83dc449dbf4cb41892a8ab50a992c848da2265c56023eccb11a3ed2e25ca93a89bbee527b1f6938ebfc3b92b10263ccd06455395148698f093f846b1c84ae68e1fcae2732b22a4b16ccb0b54250aa128c45d4765a365c8fd256b540a54c646c84c343f509508fb51b1c30865a15fa44612b910d9c85b8aa8a32dfa814383e9f651e12a31153094784a84f613d29e5293cec4497f1b22a7e838c56aa8287ea9d09948aca9c8bd56365ccac22a849c50e53e2e2e64efb49bcc8d9597e925424fb88907203251f47e9e211a4bac5118e892aa6027b91828b55359fb1b41c7da8e2e17258bf4a31622a4898892b78c2451bec8a85c91f1184883cade27d49911049aa63b1b1018d89bbee23151454f623091119ebc421c935892978976fd7f8fd4541f50949d051113a2749ea154642442c052ab9105479011c526a903d9f685518632e52a0da224f30922efb1394558e7d49ac5e6bd)))
(br 92
(br 94
(k 8 14 0x43c478fb51bcc3ce0a23c19546858e9113cc79c6c4393d51c3e8aa90f695829d842c5272b0ab24c99a7a57018d842ac42c46142d8499c3c509632b14f99a570165844a7a9945cfb4ae222569398e9328c4ae4e8f79c548e94624d0f08558c76360ab95cf442c760e214a1085558a0cf50549cac559270f6585490a931273ba8c51952989428f798a2c74879e610aab2a49795cf6230902752e55a148f20a24c8f25ca7a12878ab2e56f10246889ad0f174b88ba132f415265580de7f4a9849d1eeb48934cd17aaa163a28c8716282a4c44893428a32162eab87842a4cab1333ba8de6fd)
(br 103
(k 8 13 0x4844f6268ba42c141c48453bc69a484f19ec448a9093c411a6750927158d8a113d93a4e0e28497a268aa0a2167aa70f72167aab609093c42aa852a61278cf51588cac509094852616b6113a44d6a3fc9390a64509264c6263fd62858d92116a54a842c6128583855e6258a141325ac6e42932425892149cedfa2267ba42b525e9ba762d657092128aa42fb88c747b94b4ae2a2d44ae2315486365152183886c9d152b31b4858301142438d682888a748ea128aa85161dc1ad319788aa2d62850d693a124cd2f4ae2aa123693c454e25e851fa8aa742865e82ad44a90d4565e82aa526f3)
(br 85
(k 9 13 0x1771311f2b1ee8790f93a433b24e4f62e4a53d8993d87846c1445e7af795d5c8791348576226bb4062a43c60c061a454a907751ad489a163b1b21e8e95b4ad2653487c3442c75430721290a0a9e9ee2362a20a21563090b19ba2f151523f93b48d174bc84408b537a2e214a99dbde3a4ac5ac6c91a57151825aa2e4ed33218087bcec919053de76770f79da3e1ecb212788b25da0214d32c0443cae2a1825ac061a2421ceaf0921253bc48992195a2ebb0c12a6764ee2e1cc874ee130f9e8a909990ad455d21958f79dc263b1108525e5619642a5e6e196f79d9494ed23276931ee9ec44a493b98873216528a88524d1132e7a4b87824e373122f3d222499138bcac8492a4252e4154e8b842a5c7723a8f7bced76fd08528ca9424b5938a341482b04519628292b2971749e7b092564266e4f62efd3b90512b53d2742ac54e20288ad453d5b879294f64ec12468ba564f64e1834932e9f15196498468fac19a94b4f6230913f989099b93f95bf50ef3)
(k 8 14 0x11d5a45764e49e0a21e3bc9e7ac10bb29d1a829114163a21465a22c124e42a8e7b092226594628d8e10aa35389ed249ec44cb43c5453e5229c8728d05a49119e83ba22a313d42a9cbb98bf44b9466584052b509271b1462564b21d4e10aa75088d49bcc3fcf345c8ebed0b111267f87fa8c79a4d8e1e6851466d43b2e2a24c95a3a850f62150e7f9271b07b7f90d475424ac8549c1c429321bd163fd4610e8549b2c4551a14e49cac49c3e7a24c638ec441dc88a1d4622d1109643a154e49cc715553a1526f3848a688532e7aa312665cade20a132cb31712e19d4242a9c4b897214f133a4c32c45a84c20959d9dc7fa84934b84ad2e5389918d171ed547fa2ea142c749d9964ac46d0b3b43865c548549c3c24d8e142775188510aa153bcdfab1))))
(br 127
(br 62
(k 8 13 0x2c42d6122c5fa444cb6083b996b12f5e2a311149546a90bd84a2a27a5fcecfb9293126249ac5fa51c4257a5489358cf41ee96bf88890a2f3d45596830a9889092a57a22265c85135584cacc4a932ab0ab5e947658eea30a35a8a33c90a9358c7488a0e52e3616221d471132c5e8b165d3e2a14683a4c23556499152a532cb90c044c97a425217d884cec3faac908bd51bee4a2c5211335529f018d95b22a1dc9390889c95e2849eca58fe2433749eb6ab28a25f45788adcbc9da5f3d84851cde2a24d5b90bee222c4589ec9eaadfa02235558cf4c3090a34486158bf4a38446aa7eac4b59fa893fc547ea143f9462149ec449ea8f2528efd58bc41e3455894615d4790aa5969f)
(k 9 16 0x8dbec8491b7ea429920e8d91d3388da4ceaa91219d9f624c49c0636b52367d847aa46591ea18484be3b1523a5dc245dbf532bd2425d90732c83a542860e65c8602ab0a6932bb3ed42889094f676132bb3ed7a2a4fd1f6c11f65da664222a3ed2f84a64338eec10eefd2031b4a8fd07da35422048d8891b42676c15fa7c78a4244488996b11e2bda286596aa10cb51ac5fa4f4fd146b11fa51af6122f4fd444889ec23e227e9113f4f73b14627a97c2622fb22a8487ec2562cb4183391f2508f93a428a93d84c4451ca6fd266adc6c4285494333308fd4c91b56c7ecee127b1fa3f91146eb6ab2121fd330bd8a8bd84d1e4a8d897a6f5b08d2f68a8aa134788bec60ade304ce3f446df6f12364c9f71514b9ba5e9dc24fecb4f93b28afb09d2d68b1141c9faa617aa9588c15157f1b2362860e65c8499a4a284bd8d89bbee2265c5602871522657e265661f63f51565d1c32d4237c748ac05462643f5328491337a3d76226b32121ee4e8d9fabf29640636a36788aa125928a60a360a74b8ac0441e961e27e8f13f4ff0789aed562a4991e242662bd11565a228d8cb7e8672a65e8716a32e2a1772f46c5db2e12495e214144984777ea541277dd1d3321cca46d11434fd3b8a0c54fd1f6a5c2455bc512a325e9a843c6c43b04fda79150675dbf42edfaf144c4c265525a8bb60911789254441773b46b061223b27183018d94b7eafd3e69))
(br 132
(br 67
(k 9 17 0x2572546cf33f512ab11ac11174951b519e6b122e928c7799fa8da647988da6446c4b4f88f46cf355b044ae5e8d956b19a88f146f1a3a14609e63043d8b17991f4792823e4ac126f1b3ce6a3048523d2f0e64286558bce7a21f1b236c115258bce1a2c44f94e58d1dfb3b0bf4ae4a4ae5e839e611e51ce43ed9e55bce1a3043c4c792d1c3d8bf4c94627cab4289f2ad8335087c6d0742946ac95979c34b2bf49617f353f47990d3f6769f17e9d89dce4f386b3cbaa10c14f88d93e7993d95d6427e361f65679cd556055c94fa9e8f34e61a45dfb5903cc36729592b46d2f4fcd562cb0a97892f2ad62494fd1e25894247cac4f95278879588a311b56d465d50ce6b218e2851f2524b0704b50bf4a58f1495f6a3a3af42568f28e4a4ae5e4acab8384c9627d2b687c36364ac1b46731d06b16590f10754bc42b71b3ed4628d2b6592b49532a10c74c9464e596b15e887aac8da645fa5e54d3b55a849da3645d9663956b17e8479463f46d38aac2154e5aa644ed4186aa44ed1e2a4e22e8737ea842acc745463c14fa194ab9e8a31c485868ab31dfab179a4c0f56254899051cdd2b8aac4ca2a51e4548aac4a95592546c52e2b2b7888d91e78893d6d567d20f6f18e1ceb6bf16223d3e7bc942acfb46d3e79846eaab125e8d9e247a7c5651eab95c551a1462a543471373ed1b4fa72142733c4ab23e57155e842accb128c28d63550b34c907549cc899139787f95bc44ad5243c87cad175892b147174695f4ee26ab0a9a294b51a1e8f9e8ab0ab9bc84a5ab69ecbc07728a89142bf9bbceb71b1474f8a127cca8d8a7478890753ce6f5b55cadfb11)
(br 57
(k 8 13 0x47865cbd8eb510747aec444e2a71320cb3ce0a97a4d5251cbb17ef30c797a4d42bd24e7d9113f4c11ee8f9589924c24c5d3a91b4ca849e97e7b93746d331108f5487ec4532bd9791b444445eefd2364753d88aa41ef253f47bc466e8da643dcbf92a36256f77ea1a4467ac19d90d4553d41429c775095960a5454888a3582bf79a7c14288c1ccb95890cd5118d8498fe1e4fd4b86f1e4fd7bb2c9e91d7bc1c4b9594ac6ea646ccb1fa8d92b43d96791970508e9fa5388888c3d96f79d8286b29524e24d41305119bcf495a4f0579aac8889f444bd9791183824e5f5b1274fd2de61825ea232f7d817f1d8893d11abf609e72717a1fb213c5264f6232f9d85a9118e849a9de64fcbc22253d26998ec844fafe36cf)
(k 9 14 0x23c1fe228d98ea329c1745194f111be2e14f1b196c779ac4889118e8a928e8e8b88f2366391ea379af4538995e879afc77276879e71b196f125e8d8cb9d9394552779b1d62930a72cd322f55231d06236bd29ca9798a314f1b17ac7588b129c8513d5493d53ced8224c9728c89a3c4565624ea3799498e8992c6ab1b88858a9c3aaa425a4e8da8de2cf0cb9085f8bf8a859d8d3b9e9fa8927aa988849bcc258a37d8f7112668a83f86f2f0ff3b9eb2d620b52a6773747931484ada2b111665197e8924288aa4659264d465c54cab18d8bd24e89ce42a6772522b1b11746d2b44eda4ad7a4bd2b4ed139ec44829624dd7a4f676cb78a7c1dd820fe9f1829765858c94991eec113260cec5891324a83bdd3d25a141fc9f25c96cb9a852d539ec5c25d824f48e9faf74297a56c12e4ba9bdd972b22e9a97b13153474f342858c94855ec9c55d1343d27ada7a4f4c123b391e32510afd7bcecde2c44ba0a90a64b29c48f12ecb1e258a431b11e22f3d65cec9e85745d622c64ef349858cac4753d7bcec9289f8a95954d498e8f747c9c7ea7a1fb5b296abcf6564ad3d4fc4e22ab)))
(k 9 16 0x63aa53229c63aadfa12b7baad8278853bc4c713a4ed412c6364f44eed61eea3a3d34fd78a7c46e7629d8214641b1d62cf0f1929fa3c672879393f4b18e90f5049dac4c19a8fd41c3c5469dce646ab42853bc49c9fa224b1214a9a2a36166892a49d3f47ea7a8578a7c2a49d304a7a285f8b595a9e36cf27a3c44b8f13f9665610aa719e25ebef78e83c48553d6d3d1fa9ea3af74faae2231c91a22ab23633d8e19e55b1d1bae9315051143e8aa913e46d56146c758c545487b5195646d114fbc57a16a992a4f11ee78a36679350a68155b0433d4e55bf44e5625588128ef14f90f27297a367ea7cca1829f2c49caac559e27d9e89f29c8dac48daae561e32524a21a9f78a1e43672c146c16a814f9564e562fd9da1428a639e347b98f19d9292564fc6cc767851bc4a7a5683a145597ec14690f0c141b3d3a0c1a78a344ce48dc3e1a4aca72fc2598e3c4c79191719d02b122eab7ea843ed179c93d3ecfd24a7d9fac727628df6f1a38f19591b29695c94a3a7295ad4fb679171212d4fdadcad5622f39060cf50b450b54ea8a86c9c4ea7b211477bade45e96fd13b52dee28b254ad4b3ee8ef12b71b4fc4431c2ae2e27cfab122245d429d9c92546c51a1e63ce428d621c68250a234554851c952f13f1b8a830cc463a629909963956b105fc8cc2a1445fa45c7d51c7ea0c3f5572b2728d9177e9173ee229f78af50f13))))))))
(br 120
(br 103
(br 136
(k 9 15 0x3e89127d3a86c9c9388b9793913d5265e9127e4621c6927e56f50bf608a92924fa244fcac4ea464e1633b7fc9446d2b12b2fd833b5284ad272f07ea2d0ab15c828caba5a76b17fc5c2fd8214e752452b5c8830893da45fefb16246d3e46d1f9c848ac45fa7e6e21c9f10eb19592b15613c978f66b29695a1d5554887519d42255624489519425545191e9117e9f4ad526913734a5e3ed3e10e5fa7e56a59687b1525d036ae497a454e518aa9ec489472f549d4958f728c54a1cea0e643aa4ba9f13b46d2b43842a7ca33e8a32aa7b0a3b198c3d9466d48ac67a23c912a4a1236a30a348952244871eb39509ec21d2e4888724546b108528cfa1467d2ce10f3d9da3d522567a97e7d1dc8da7695a3d2223d429f5ec24216b620e9ed6458d144f4d75b48835a449f9395564e1ae8e8b2ae06146478fd5f8a355a7c28d1e19d7e24a9e99c5297a8f0d2a3358891dcbf3da4422cce1ad1e3da0e9645c3dcdc21cbf488854f891ac92d4f53984cbdf651d39534459233d033a2cda3f85297a6b48a3c2af3d8493d7aa1656c3)
(k 9 14 0x234b120e7ea66bd20e5e91b14f0758ae42360e28d7af520e41e562b2fd12dacc1d2228c22e1ac146cfd4fa94405463d4b12f5fa4b451ce45ea450109aa454a58a2c80aac27cae0ec318223484a8d22305726182466b0913b7eae42ac80d2d467eb0d624250713926b1b84986a312661bf57a24cbd21a8390746e12a309dd36922e4969a6b2fd05fd2496d64d22ac9f22c8350b054b1714d3f6422a4b1929070a358c9612162fd41858c6c2126b5e87b46e6b073f522424b90a3a592d8daf441e6a92ac602ff0858d8bd2365ea160e17e9d92925212c1419250a584b0430d623ed3b0de8f9a4b130d4afd24a2068b838bd0bf3490761a94a7912b17ea468e14f0714f7ea0683b0c41d2518251d7483cd51a11b83a8ca15ec242f61222cab83bd672305071621c446b04bd5293b10abd43c24f508524447d5c5894a9c99e0ec395892bfc2c48da0ea34690728d7b0910911aa7839faf5125518b14b4589468d146bd838b17eb0e0329156958ab4489f2132b5488b1265ec9c9896348b0ca5c24f52972508961a1249c22dee53a4f237ace54613993d6cab1872b048a5669528ab7f87b5c89cd6cab1232b61cb48b9863d91730e56bd0a311a4e4ea48a9c9cb0e460468d2a79ca2e6695bd60e1a49f0b148ae497858a2e0e8b85ea4646c31565894b4187b48bfdfa2944ae9e99a2eb913e2ad1a4ad5252c247f8a75c82953f4b4ae131f2564ae627f83aa9d7227b2747d2b84c0c5293e25e4fc8d161a4b9538a327c1b65aa584bd58305))
(br 127
(br 97
(k 8 15 0x3ec1ae967d99c938ce7d9155dab451d5620a895d8892fcab051d3e89a689f8abed4640c1dcfeab28e8baec4254a589374fe52fb56c9423c23eb6913582868f4b15594a0a910fe1214b529a3a869629a44e52a1adab4f622e7f24e9f558294bd97d1c338913d8b1568ad2247751cdc518a35284fa8e2b177d8892b72f25e49627470ff175dc441ec8f27e264cc5293f130ada94d6252a129576284f747338ee2671548e2efd05ea45014782f9423a884ab51e2527557d6cf644d5617a9ea0a204bd89a3d7707)
(br 88
(k 8 14 0x1ec359963f4f6af1fa658871f582495294860eab0cb3f5821ecab32e0ea324a3ec1f67aaa9ee220d252ca5fa10e2f5297dc55968313d8881ae0ebd08988cf42ce7b25429073ed1b4147da0e8da233d20e91c95463ed092524a61241e233d24683c9596197414444cd1790ae45e55d44997297ea446084396c7b2aca328ecb9282acfb8b9179b95b9dc44549692c8cbaec94fa23610efb2ae4aa30fa7da13110fa1f55255612cb9e91b22a455f622a59cf6131122a45612cb5e9412d3477ea7c08da08799ac55962347d608b942482a6a7d099ca5099aaf60e0a6a332c32e9e839f453d079490784a364b01079a4a120f3490f70907755a254616709226197417ea253e4fd092252608324e4afb05998e36c96768289724cb3949ed4a2368889392bec929259484bc8447d8eb39d93b494b3829ec1fd6649b2d22ad)
(br 94
(k 8 13 0x41d1320e97c5427e2a80c6c25d761ac8aa52bb7e83a8faa92ee0e25d071a5292b50112ebb27e37331565d8bb4550120f0528b11a98405565dc1cad4691b444a94fc5c56856c550115a25cb348a03298d84fc559611fa2acd3f4544889797ca4979154faa448ae622fb22a7d95a15b3d8d89aa8a8acdc5fa0a8ad2413e9754847d1b4facd233d8882853e4dd5b1513e43acd96514244cb2acbba5cb4809773511b32d22568915dcf60f09)
(br 82
(k 9 14 0x1074452524a889f48390792937494fb8887b3ecab60cb41469323cd23ee5e4947d3ecf74d156948639ec29aae92fd1fa44492909889fb473d844a8df6832127d83ee532d8d83da372d838892367da8c8dc1e4a2928924a1ee121465fd1df72d8886b1edfa912128b888a0abf22209d92c44fda3a243060a8891f51e4aa924a96a0b093d8a3a1c51e4a24e9a47d4788a8c5f942c17da7ca0925414f62354155852d0557927414442b6af24e83210f5a0a22828829ecab3ee4226721266c792da48b89324a8aa434d24b1128f053d8c755d25121ec8b8deab24a28c93a3893aabee52093284db290895183dd257f110b32ae930584ab424b115fa422b4bf978fd496262fcf52123c888a4b2125e8144ab414d3ec125222733495125cbf4224c13f45e51311a0905226c10c25cbf6660c63f53e892a52992d5cce305291827eae42fd8256c252e17f49445414a427d12670ca2997ec1046a26924461223652ad8b9130fe4d4f649ccc2844692ab93f94157d2c17f3396c260ebb)
(k 8 13 0x4151112d4f61365105849ec1f64a8b90720f2927b111830584a3460a9a224b92a67a224a92e65a225fa22507226c13e87d4251b4125a28e9a14ba0c1d0232c7ac6c90c944269707468cb15291c944b69ea094145e970782c041093dc4444bf47aa26c14b888a8246cf41f4f721414234fe47d2c9288f25e831383aec426221f60a21244c2ec8513110e6224fb05082a24fa81a08849cc48512848f21cc90a5c7f28e220fe4b8ee89125a49e60a7d46ab445e2251a0a45c9e91f90a272511760a3692cd4a5a429ea3e8983ec850344e4a1474923f138bc44227113f4fa51d2740e4a28efd0693f69689a8e2f05448cb0d3250ee9e9eb1154852d469ec4488a4a81856d13112b4cb1124695ac19dc16129f)))))
(br 130
(br 97
(k 9 13 0xa7274a52629194a912565595e5da24ab8bb4485d95e8910f23295224bd271224ece4bb3dc444997a2491644d238894b2973148e4a25e52e228b08ba4f1144aad3e4c5238091744c8b9ef232463ddea48cee7b24e8b911898adc4c7bbd646899ca8c81ad6498939f9332bd03528a73de4649cb592745d26891561ea7944d462247ad24bd478f7239c853c4cabcac539ef2311692c9c8ac5e2245c499eaa724e7b9ec498938b9ee8b14e84aee5ead04fc4cada532b528ee24458973134ad0e091a44d2589b45d8792e656a5538a4c562efd11e498933a89323e0212675488af24c49ccc26701126ad2f88f1ea933ad6cf61392b5eb330ce4e96224d11488549eb23809110ee11254cccdef525e9356d6d162bcf52429ca5b0114ead5593f26b335d89129445956578af0dea9498a9539c43b95653839aa47aa25261ea7745ab42b4de1e489368795e93324b579aa3e5707)
(br 85
(k 8 14 0x3ac9c7acac3ac4c609967ecec8f8ad938fd32d07958fd2b4519fa75898cb1ee8fc4489bf676226ad1474565693a46cb1233a896bd55b07a79f451d237a87ac8d4644c31e273b40c899474e64693bd58249d13888a3c4dfa2e51328ef583a2c1d60e2947eae51e0f2a556834a94a088b274d2f51fab960a9c2a68e2c51f2223f4d3473e8b114da3aa449d135368e8948d07579472ec49ab54b2515792849b2c7527ca0a7292ab64e0979591256b2c9ec45258f925206292898989f95c4411e3ba2463accfa52ab4468929b55240e5ac1a382253e5a51f110a08ea979593ecb25a11f2b1529f3688f08a772ba5346b049692655d693e86d52ab6770914a55d8211f44c4cb97e8a7ae49caaf13838a39015ca134b08927cada3c4d4717)
(k 9 14 0x9f1727a87b2ee272f48c89a4623e7b2ee5e889fa65cec44e5e23f119d844cf72f25ead1233dc1c2a4a32b49f91b2e9e7d1394f8fd0f5569464fce6462724e4f665c9c3d92365bd427cad4e4f65dc4e5e1c53912f4e5237a83dcbd2252ab4528a556bf6773313e9d95a25648a7c2453e56cf73b888549274fced9627c6b2ec549ec3da8c24c88a7d52cb0da2927b3e94a3c87b48ab65f0910e4993e5d89ca7d3b126b97e9464bc5d95e8d11a97a449f24d5b1722e1171748d4645d234adfa203236594b2228b116c10ada2d2652ab444525a382b6b6932f50397a467b051a1c51d16935cb2e4e51c9e9f452869a3c94a68935c894cad4a127473dbf42ccf656d26225491272952ab494b041f64648c44a4d72cb9d888ae5494e45185b1f4a5569bc9da2222d461392a68f1160a1c16c8b4495a2958228e8b51a7c1a48797939918bc952a4a729f27687a39ee262268713eb311325f3d888b39ca4aa30554b33ec9c874fb2c11a9ececcb43b041b53e49a2a59824f5b44a4c7b2cd2252ab612b1)))
(br 97
(k 9 15 0x3ec43494bed133915624701a591509fa6a95f7251625e892a8e4628d292c4285024997b2f8a87dd3559525294254aad1624bd2b5e81ad46bd918969a428e2b492e428c67a7ca54afd28e80a66898ab89cd5cd6a70ce57a1c58a5eaca4c5f8bf96a2e560ee43d1d012b42be8f132af2b55933117135dc1c9c84397ea14968e29a509215364b478987f21c9f2b4a694794c0c9f88741c4f90656d368f13458478f6bd1ee23d421632945ab49f146479124a4bd4893f15b4d24ea3ca516224a113d948a15ea443dd7e478f72f9471127bafc8f50ab4f713ad9131fa5194747c8c3de4e3dca314e3fac6462128f29c449fe26ad558a311e830a317a8f9189d434b14488f224bf52a444295a15b4d13e45d5b1508956a94ce44c52ca51e15a6d12945cd2890ad9489f2b62ea551a2c226a323d1223c23c7793a2ea356aac535424e4928f550d1cf741889a468717e9eca45f942bd4892f4dc2bc9c5f8ee0677ac4d4292d1c55bdd5a7ba587b27e4968f1315a2b4ce2c490962af142873d93d1dc5353e890ce3f8eead51cdc3394619ca35286715a4968e9ba8e2b1709143887448a720c5ea7c84ab54b2f7d8f71ef0745c5e94e7b9158b85ea3e0f2f0a74794a0f594a4b473dcf651cf745d1223e0f135d8accb4a5a42f506752bf4a688f5292d1eb4d449354b60ea122684c948997e2f6124266a1b4979fc2b557217a86d172a57ed6c4264a1127f27e536966d485ea295fb2925e4788f17254cfcda51d2f19c3f9228f55d1216355e132515a21d222c4ab36a2e0f3d11e29e5e5890e0ad5894b44c2443bd4fe2264219c53542a7142877ec565711)
(k 9 14 0x15e1ed498984fa469128428c8748943397a9652924e12f232ac9f20e87899eaa9083d1cea21d222ae56b911f4bc43ca49faa454a967625c54a7c949eea3a1e2651d2b5cbec83a6a8a8b920e919ea6e28ca9272a12b6917a8a924432e0e7528e8aa84284a97aa7b3b4389ecad15257070fa2a4a13992b3ed0f2f0b1adced2620e7509721ca33ed4c7b22a4ae0e8d2765d9073aaa4a127a9595ab15584dd1396839aa48da263b91e919e87d17e51a2691285eb5b0a19a85fd6e5aa524e4f63e49c5f9268e9d82463f3d58acc42967124fa067519f46d5487321d43154fc24454ce1acbb9789f28aabaaca6213332124f97715406360b39ca22499ac425134fa02246779caac52a2a13f4588bec9c92324d1580c6d46167092441471549abc948831e49184a955a1264b1095181d682566730949c6c9583a9428784a26579acbb095a1c715783ad1c2162b015c83fd3caf0ea52d468784a26ab8384a5f69dabc3489fa48b310f079cc4c518b312f4b9ad0e20eb14bd2655ae5fb17)))))
(br 128
(br 97
(br 131
(k 8 14 0x12699126b109d4395947a844e84557aa147a8c7f93991abc4151113396ca50e19d2651aa415e6b819150bd8a8bd3d4af285e6485157fccc4b64e9c92d54c8eb67b12d12d3d59f39919053d66606b938f58abcca2a8f03b5915272889397a92926451a6a37ae449c6f94aa65b23ada2c5154f938265eb210614c972555532d054c4662ac8b52749a8b2409e45ea9aa97ace64623aa9c9c88cdc2c56a7e94d53d4790c8e06ab11d20af39385ed64358ef173fc9aa525c9ff0599aec548a99485ac0c3cce4a9454fd5884ec0c5e888a1d3b391e68b85dd1439a463b0911da28f3444db15ac85495e586062e49dab8b90e729a68ab24caf33d2da2c76420b996d045da2a2e5534d1524891a968ab23d5a2457a2a4912745ca3c8649d5767ce60b2b)
(k 9 14 0x3e91a8695ab1296bd8aa8c45d23328ee7a95a263171eb232b4be05ed6e4f233dc148b8f59183ccd4bd2c43cc5c519033d4f3291230556b3c2fd4b9899e9187fac62a414cf48c7dbfc3b99e91aad5211d9199f2b4787faa4588b17fc549ca521b5033c88b54c8c5890917a829a52948882a4d52cf568bd1417dbfc8ac8c4869a8a92d456467b1fe425214b503488ab1ff2d549233fc81c756acf4cc949383d9729d10367a4417ea5c9d9ea9a292324e2a4f5919ec415525ab3e724ac3ddf62fe4e7b02d5325c9534b9388f95b3c3d84a4992e6b7272a54651cada972747c8e5a10e5f9ec8f2722b4d2a30f651ac421d3a4151e1b546b911e3da1e1ed4622d0f06b2fcf6a3308479143391e815aa6433a1e116f72fd5a49c439b45fd14f622c8751aa62b1116211f4b3c9464cd2b8e8a5c7ca5cae2219c444bda5a8ca5b3e2e19e994e4a3887172f7ad83b9ae961eb150875e99f3910e3bd2d56a305ebd6ce22c9caaeb20ab43c46968f0ee4e54b4389d2adee7b91bf42c606998fd2a63e52d1f17654ccd0349c17e58d1606222a996858c7dfa24abd24e81ac6126d1fa5f988a59f70947c9c93254a1212c23b69539aca3a2e072b0bd446961223c96b5952c5cc165727678508b49acaf3d4a1a78a199a3ea726614d5ca8b4b1425ed6657471f619caf2f69e99959959254e53526b4910258abc418febd25711a5c5c1f7634cc589028897b6bb0858d1d455255a958bd17b590a721d56b14169e15aa12565693abd0b9b095a2d65711a5c9e2af3))
(br 103
(br 92
(k 8 13 0x3f5351079aa347e9079a87ec6e52265073f57a1faa7256fb2d6222231523626646fdaca1c60a2a7e8f30f62071546c1e6a1332d132fd9492d454fd5e879a0f1513279ad45ebf63a9507b7e84a5568d6083fcf72d12d94bf48396a2ad828d13f4ee3622d3b7ec75332122e22c42aac5593b4cbf63a25ab53ec691567dc7622f709ca5ab51ee0e2a4b514f157992d05acb5568d60c145592e48d4e27691247154c821aa142ce45550b15889091229906d1fd56475168583850c544890a4548ec9c8ea1a8545a9de62ccab1162468b0a63bced0aa7091a1435af69e0f33b3ba5dfab1)
(br 122
(k 7 12 0xad40ce5092f4799fb1d1e611f239cc1428cbd848425e683a351d102fd53ca47e96b111234760e79a224552111b395396a41cf384a843f4d25a8b582b049685fca612608c11fe55c55093f911212bf222f748891b05290c191aac96a2aff5187bc756a2771d08b9b87355c8c91a0647e97297e8839571d3fc40c73838919cd037eca64299)
(k 9 15 0x4449caf458894b04f341d1a5e88d0b6b12967b56cd4103392666a1465fa665217e9f1a41a5532588cb49c9112f49f1ec569a51e17ab11ec6963853e5a8b94c143cd07444b4ad64e11eb5818f31527dc44444f341d7e495630320e88bde8a08ba7c1c3ddf71196895c0e4240d5b26efb08f7bcedfa4442d53229c99918b53ee22bf099ae824cbd4bcdc3acfdfa2c495a2d64276a727e9da66462b4750ea39a769949c86371d17a41c919a848ceca323686893b1e8eb1132399222849943cd5e6276fd17e51cb44951b49d4f5f91b51a3415d7ebd03bcedfa40c568cb3b9aac47e856a36422357e7324e95a0e8d91b7e8a728c42a851a21a7eced6226432ac4a924a8da0ea15ea1e5249d3b2a495a764edfa2f60e54bdc17b5995a6a28ca92148b9b87eaad1b9dac47b91b276f74c9cc0e66bad89bbf4f37d83191624f2149c1cf3958bf3dc7bbf4f39d8abd145097b37039cdcb9ced7e515371cd3b90a4e36918ec248e8fb0f38aac42431d8da441a6221153ea8c9758b069223717056a465a90982fb9485ec5435cb441d564c51d8dc5c486762f4b18dc9424cab8e8a358ad44992d888937992d8dbed52474a6a3b1b12a20f4b46d462444a522519a57f2d1565253f8d8bf7d84297a7d29a690d2a1a5c54469070ab2cd1a569cc41e5a56a466a1ce9a27e24ce71b8ec853228cad28451956c1296494f39da644ec79d2e5a0ad39c848d8852b4b39dafc5593556d2d1b292360d31b5fc7428492a3a0839dc94d2915f91b51af49285ecd60e47527799298d82f50a5490659957259dac612ff)))
(br 121
(br 88
(k 8 12 0x5aa7260a14a294f7f8af8eaa49c952988ff838bd2462ad7aa92d47fb060a41c82a0ea92d63b27083ad5458e8a2a9d722732529c18e4683ad55f0302994f292769fa530307d3dce55e22c4e6468725646d170ee4ed654394f23a7a1422cee4c54f035cbf42f47fc34fda78ff5f92945c42bf440e5240d7f2536894c35824a4a28852a66f1d83c2449d5611649d3ca3a8327638a314649b1c9994b93a7c24d49638a94f9f5fe43486d04a4850d243cb2e8288bfd0e053a16d2691fa3e91b391268688d24d567f88ea85027907992aa41c66695a7292c255e214931428b0f617d26af11a1e52629f4d428889b516a71333f59629f4d4291136a1d7315)
(br 76
(k 8 14 0x17b053d51d0bd2366a8ec24ac9050e643cd51a4fe3a1eaab1ea8b10ecba0c541fe695191d1a454bd45da460a3d4ff5f8a343cb48e9ea3d6064164e13f051227aa1c4890ea39688710ef5146b97e88716a5dc142f64a28e5a8ec260e28c7310528cd239bfcf512a51ae423542878a944849ea2acc720e73152ff2e52a13783c244569eb93d422291c6c2465a84d2cee4fc9c41e128a91d54bfd4648c4893b390732ae639a5520b651aa5ea3fc4f9772741c4eb1d232d20e2b58e5cc560a46c2369bcee5a7ea129105daa65a848919772d48bfd7e424c73f44e9fab90c73e93aa9439ec5c854a8dfe7e8ff4b4fd08dd25faf5888bf28c7d1469d14696d9428c93a1d3a9f09fa58ff51929176ff5fa366a27c7aa3f5d08d5cc540ee9f21c9129eaeac2697f89d7acb60ac1)
(k 9 15 0x3d436ae48b8f62bca6ae4f5a0a0511474608659eb4127335535728d17254886a2a969fb414082d57254d945c8c72d55341889090da5aae45a97284b051a173111153f68281aca1c425521b5722e5024249aad51a2bc7eae63a9505c953418882e4a9a0c44d222a6922ab92a63a0b284a1cc146a8c2bc8729f0711d3aa4ac754854bfc8e843ad51ab98a851c549d11a8ead41b4d2574f65054f8eaa446b064f0515284ab2103154266a3f4b514e9130493d64a29225aaa62224457ce44754260c252a2123d622c10a5bfca5c9e22a9518c112d22291bf522609a48a9ea8eaa43051b095f891ce43d672c10ab296ff93aa60a9f1397a85fbfc7384834a8c9fafc23a98afe92fd15e4f8af27e0a24f07236f551ce45f84d4f7373d5462fca383c252212755a7c4f8f6910a0d2e4e849237a8a694d96d2dfe691fe63925838a0c1c4958e7b9384fbfe2b050e65190620c914f8af3d5093dafd5220e1f65f8aabc5493a13ac78ac1423c378ca83a14d222a7d22a939bca791593beca3a83093da8d72bd)))
(br 94
(k 9 14 0x9115e8e9eaa9126454a93f556454fd43ae454c94454fd5c8fd7a85fced264ec2fe5b271eef54f93b4952d454fd22a7eae44e90f8a9417ebd50e9913e2e443bf676fb10748853e47071f7115c81ed3f231261be463dae449d3e25cb30ad939ee76146838f53dccd2591a46721f71115698c94277273d9274bce41969d95a21c9f7acce7292c8c21c7b9193921f41495570754854abc29f2365830aae0eb98ac14918cb25cb315a51a0eaf1328388713382a5d961313bc344ec1546b99c89c952af0ce8da0e21d962369cd3d0751ae62a1231d0cb9c9399d8f78eae5fa1970d10d5689ad2d968d9fab314621d960fe43d643e942938dc54948aba09418a9418e93317255d2e6b0784c5c9291d4963625234a44998cb7dae4519964ba0e2fca317f1b41cd21472555aa45192e2b48dafd6646cbb246a5b2e0e999681f49209f519a425ca331d428730a642863610f4f658ab32e0eb90695197e28cbf50899c1e0aa98a8b324e9da96cb22a8ec6ca3aa60ab32d0f35a5c1e12ff)
(k 9 16 0x2ba56ca448d464458265c34c72428ac7448d1551a0e27d96af14665907126cb9090744449b2e2ab90a30b591a2acb23b0722223c9765a0ea95790f19683cb41eca3b2d0739c84b524643c9cc8d968895383aa43c95222cd249d2d242734cb05ea13225a7ad2d47070974cb2c3d60e11a4bc5c45d1b15659e4838976590745ca7c8d46a9047a362210e58493a2f394697c7aacd964b42e8be8d2829fa5b1d83ad425cba3a92d4c87f21c65a5c90a1e772d683a2c4b8fe574ef1710e478733bad51ac15caac8aa125184c952265832d4560a12e3ba3427c734cc944a4b94688d4749f4cb2d079090720e2e4a9265462d5251326086b54d3e0b2d1464d4b1d04a4a9f0565a4b150995359653e0f219188d11e1a5469922a9a92d485099492108d2664296b045cc560a2648ac5e9acb0c15a941968658b92a54717152b52662b1112d4444465b41548a682fad51b154845a861a0cb5723d4a108d659eb2129e0d261a0cb532035a851b3584c1e964a5112125c9094c92d54d051d25a06b96a668218e99948992d51788d2c3e9722665218e1f4b92652f4f16a4ccfe3b218d91141ccb22265a0ea91568899683ad4888cb41525ae8cb0cb3ee5291146a29a61ac1129428a7a7e3ca535d548b528a9faa63b1b1420dea321d961327b4944893e4c8ca30525264ee2455acb41e4e4ec7d9331b22e28533074b83ec1465c34839971d54c844a4f621a7b9d9274ed96242978d821cda852a421a859dafc56acc5489dafcad42b064a0ab468cb56d2c42953254760f090bf2b457a931d8d8849ec2ad6aaf8384c90a424da548a3265072b4f3410f3356588d1331d132ad88c5562ff)))))
(br 122
(br 136
(br 97
(k 9 15 0x5dd2d0f146878a32350515344c3d3a2256b391059c97659c8ba58bb52d6b2116a21483ad51a2d55a2ed7b09296459565d91f44cf715b233d8673dc22cc2651ff415289fa7313157230f6559174b67bf427e4626e7f2d65611e5197e33cdd073dc90902a7248870ce484bf91cdc91bdd074592b54e1f150fd8982164739147158e8b516b153f42c8a533a2e561172b3f421e571579891aac5390f2b878a514b5728e83a3c95a0e7706d4690aa75dae42965dbdd6a10e1ec836790d19d0af79c843cfc5f9561eeb72317a3de3e19e6f4b0675a84ead50f2b8a8b92d3291ee2268717af72f92f44cf73dce5fa4fc9faec8a956adc8c949295688aa2c732ed324a4cf2b0368cf21d3a7b28eb25f82edfe9499ead3f4cf4b90883a15211b4369293cce64d51e1b556ad14b52bf421e965daf612a11235f8a7519234ad0e4fd4b15a8120aa50adb384ecbd16999092320b2b8784589f55c8c3696b4b7b894ab45154287af612a9)
(br 132
(k 8 13 0x43c98c7d27132548ad60d1c07336b044faa67a0d2c156cec2ac8da4ea34149ba768dafd1a4a527252bf0c74a6570556898a931b4adfa43c558ab4693f2b03da64a514a8d27eae29460a7e6f1b9ebcc264b90b59b9567d1564f94a1d4a55c905489b67a0e655d2c23cf628557130ea4851350cac489422ac734fa5f3b5683da771f28a9ca4297c4dfacf0da25c6d4491a0cf0f6f351865236734f95427ce621e36614c8978f628cf74f99427c9d9ec87a1eb62acc798c15524bc5f9ee9f11b4f9ef6913e196358f675979e621c39afc4fbde77410e6438bf28d267993e8d1e667a5e44cf68788727c47972639ee77054888399f394c443c5420c871fcaa990f32fc95a7ce6146f32269f25e4e62a878d8876398542bd)
(k 9 15 0x4f90ebd3fcf31ee3cccf2d8f751a1e9d04f96ca367a1427c8d9ef2f5e9e667a447f89ca9b2767893d949ea7de6c11490972ee975523a25d564fcf5fe08b4f8f69d67c849793e43d0e2432f49c90cad9e0ce4fa8dfe12751a1e8779c544391b4f88a955a5865286728797913678671567725e8725c5da7dfe1dc7fafc9f2ca4fa1de6fd2426084cc1ca53f44088da497250c544c9274e4fd454d246d3ec12562951510ec18d8a34164f6b798a11463698e86b0449e469592f2867613b2fa5c844be97153f418f2b52e424bd2b8a90d10d50ce46095a16d3a990da4ea1ab993dad9ea71157997a3f54e28cbf29ca5034bcd1622451bccfaab6088abcc0dac179a9d720f79da1ebd21493a1e7f9e6c148427cfe51a1e7f87f43c7fa8de7150399666e17e43cdde64bc9d9472ecaba5c85fefd4cd045064e265764e4a9878992a53e2e4992a447aec54a7dfe24e8aa2c469b443a0406da6a1a7ea1cd2c12a43f539455276091554a7ca49024793e48d1b5f88dcf48dbf50e997984bd0289093a2c79a1d4e519562571549d3e49d1509d2b50286ce542691021153f53943bccd22849124e5e8eae47993d2b4fda594b25efd2571523b27a49274e44ad3f151134fa5efd4094b1fb2f27d1d90a659eb5)))
(br 132
(k 9 13 0x95c1cfd2b43f6623f43cab6429904baf6562f60e05512d073c946bd9c897a942f4a53c946c356a844684bc4cf651899294a3a56bd9785697a509ed2b22e0e7ea4448941449669888995a9167824652244cf63ab49882e5293da45315ea665e10e4993f2710f2a51e63cc44c53b939214c61eab658a91526d0d23694a2b70f47ea6a3cb43a94a4e52d34ab45649e9d4a58f87b27c96d4e4e25a751a463c4e724d4c72e49aab435916a597b3d83052624360e8a851cf68393d60c9c97847a2e4f154c88392767a8427b0733cc19389ecc43eb0636999a831d0d97c545088760c6c12f3c97ead508939ec8da7c21e372f60cd54a4ec9ba369908f2e5334128e2fe6a46d2797851c9e8291097c56b251e6246d279a8978a331e4f15a0a857a2649e9fa54cc44694a146591e532264a5549c44b60e29cad6789dafc2a6c32f4f428e4e3386b2fd4e1cd0f4b52a4483935043b3cba49c351a08d42cd53217ead4b4fd0a721e970d52a86524c4c113d48894a7a95a459e2f4992a6621eca3aac6794ac760c9e0af3)
(k 9 14 0x13911b3aab42b50252c1ccb10397855cdd2983a369905dc1d8627cc34c8ad20ec30e251996ab11b55855cb4ea998ebfc838a32b49d9165693a49a64cb9784f96a4cb2ca5a8f07558869fea34bc434ff99c1d870509924454aae72454fd0bb7e922997f939454912564588b5088b48c1c8e91d48bf59e40c19f1d82867a9e0686ce44586d40899a088731ca325e63946a72654315081142a545850a954e28532fd79915147390da51c1ca288110e51a862af314a1e50229c791e6a321d42fd61848d6acb29ea0a8f070fd8e8fd5d8b55582852f1d0febb2ad32ff1ee3390e5395b52c48e0b39518459265189353c7495c144ea660e116409331d7eb0c818235172921b0515945c7494a0a44e3a7b09d9a896a46524acab2468b8ea660e091a2d3b4cc75facf90ae490a722273925f214c897c854a11b5d91b9aa644bc9f4cc841764fc8532454792643787d3c9721fabb4cc854b417f8a72ac9ca7c46d0f9881f5565cc3c5c9ff15a0a644365e11545a8d2f2fcd221d524c831c877ec6c31e5f15aca95e629b1f1523ced3271570f0f3528cf2ad1227d530d1561769f2944596aab348a52a64fccd524ccb44e9234353e28f1309ec9ede2755256cadd4c53cd243d1e5b0f0fe4590f538aea5a691029f5ac8d562667525e23d3e8b0a75c8559a58f1310245c359f3913ea087b4c89923e95a77410bb449524ca7d5622c459ec9f67c860ac1)))
(br 136
(br 97
(k 8 12 0x4bdf6146459a456af696cf0e622e965da945594b868b5434ab9c8ab84a52b10bf97a562fd2f17e89cacd24ac5697c47cee569ee720489dcbfa5bfc52e561245ea457f31948959b4bd11f3997620c8b23e96a584a8422c28cce489fc4292240a9c8732885117799765f1055894a8b081559770f9e89145c246971f0a31ed23233b86723c4e942511764e94e484a723d426d11ea595ae45f92b33a2e3ed2b439ee4f4ad52c47cac3baae4611695a0c4acce8f1063fafc2ca8232942a752848e268f2fc67094a2e467724687156f73d9492921ecab3ee7e47d554c45fd26977d0f627d562e4a3a73297d83586b42cf43d8cead1febf08f569315faf697671299793d8b93d91a2d9e99)
(br 88
(k 8 12 0x812f53917a9913b44825df73b94a9418f474ad122f4ab256c74c816a8943aacc71230d9cc4c25d3d12f2b9c8498f65292efb9488a9422ae0b170f39dbecb544abc508c7828ab2aa979081575b44abc2fe6e224bf9894b51c55d6e56875ec244c9224292e4847da2ebd1e8931e6ab1243e9123d22627643a2e6795a5c5387a1ec5f08756cce3dced2e91828f312e79cad42b922a26290d553d505321323cd733d4a62e4dd31262aaa0b3d262bd09ed5697218484868e79a256aff)
(br 94
(k 8 14 0xff2944ae5eb92528e889898af28c932568725c2150e4ad2e915cbec4392e1464b94d0a54d2f4492b4bc97d15310449ae6e5987b1ef3b3ed136791d54d2b44c9bcbeb64ed0f98cb47b90f98887a247990e8f10e5f9ceb74125e4f93b3dc152227c9721c558f61ee734f83d8e69143a722457647c4ad0f5b4b8dc2acbf4489f528bf27d221fe3dce7374b83dd1c338ab9697f5b43985430909ba5c4fb3c4bdeeb38488f0e67ba5c599aca32267fafd220aeff2b24acbb98873a4cbc399ef1d0734ed27410e6898f79d9ed4a24cff04ba4e572f226519ef1d0e69da267b5c84f89f4ea2451d3e4261ebf14a2129dca489a135b4bcad0e99)
(k 9 14 0xaf23e63c4c27cea225493494b0909f9d91747cc7898a51cc52982691ec9f48612991171ed76b906b1ec5f92ebb29615aa18da7619c975dd05320bfa59ac43b2ca9949a0aec44a7e2e17e6b22ebb32c4f4ea4c5431b13d2e93d224cb43cee12141448adc847b848734c860d2d13414d2ad1414baec89c741831744844b061228d329f55bfc7fa3a8488ba2445d1287149448892850f09608691ed1d5c90512b4de12bf11b4de127b4754a2fc7fb048da6221c8d9cd83094f87b0f6a523629e569b937b184509f95c14e70917f1d4ec31c9f828c72967727d462931b4dd7eff12b16452e568dd26127fa1d32f313e28cad1f6a5a369da9cd225ca327a51acc979218da9cea4ec7352c9725f05528591a44894a13abf292ad3485ad1d131316aff069568a32ac9f4482fd3e7325d2213e732926952c258222e7dcec55a369d9474bd374edf71d12f10f377d897a4337a588713e63956f79d94b2ab3d5253b8dc243d89f5588ea9e362b51d21d8f131462b4f627e9bc863aff4c82d65e9910e06553a0424c731ac8b32a665e3da44498fb2d50e2766553bcc276992acfb7b89990c7572cf))))
(br 132
(br 127
(k 8 13 0x1075dccc569773b058666bb83c5c50883a54bf4853d5dc6c9993d9d85d957078b93b4cc49a773d8da64559965d91715b1fa5a760a360aac5589ed2c43ced9e990a1a58452549ec8576a5a384499e60a64658e22ed22608bb0cec350a95e729125488a5508a4a865e90c740ce4b8ab3bc7e9652c2949f3da5c4baee660975da943055a5d8c14faae770508da7cbb4c846d4b3992e790955d86ba5cb492a630548925474979868eca542bd26e8f9964f5418d85593f3b26299931506776f30894cdd2f20e21c6badccc2ac9f9899e59cec4f53179a3a1b495aac6d0a12a5e942bf0875097a65a8c9ea0e2627721de6069449dd5aab18247e629fa5848ab4485658d9658fd548dc752eb1)
(k 9 13 0x15643a52a115741252588a5a0acc588875090d142aba0c1c28e964a6562ac9ccac3baee0e4cc55c5cd1e432b05dd1e43078eb0c9d8c1969262ab3b5897a4cc58cec1ce424bcc325a69529622c57b4703c946bd48861c7d3b276bd58ce65226efb2931b14b3b09990ae43dd2f7d839afc49c8636484f79da444867630cb95eac63acf046e93414c9654bc3995f415e85790e49ca56246cabca4216524a5960a742a4e76b125e9da66a3af66225421e3612aa194a6430996b160829e771b08da6ebf48c7446d22bd0a727e7646d7ab16793b24a958b19d91b4365f650b1678bd16260cee361832d8bd6421d426592d2bc21d62cb278cb1c434996913042fd4b34986a139850a9c60942675dca49d850a9cc7a792fa486117e739bc754af317a2459e245864845ecc4599e6295862971f67a44c1398b32946197b3119e2f489b3cde21c9752a44c1478a525cb321e54d478f8a525e57314840fb3133e8e0f343a249749ac48f865a250e22c8f32d4ac155838a9521256559e731147265566792d32d4ac10c24b94724e72b163855a54991966797a971175599e618cb58844ac44ba457a6f17a2bd6214657ac4ab3d8ab6099f470b13b90e47d0f988bd0ce3892244ac52e3cc9167a4c38a425889eac5963cd0f5ea957305))
(br 96
(k 8 12 0xab09932c69988349973b94a9498a424a5215dae452972294b127c5cc16622069d9734794b3c8197620a692c54e2ac06b6393b539a51643a9410ea79da65724143d8a197a0a9921e32d0e2528aa2c349429963858a0b3b13b1a4f227c5f9a4ca53e0b0317ea153a9662f31765ca821075d91579d053213e6932d6213e5d9e6891765aae447de699828cf2e421d9632cf25ca9432c7d2069144ac4559222453e2e57699908a32c44bb3c92a2eab17e359961ed9e28d624951724a4ca2e7555d1c4b89755aec0ee43aacb18b8a314243afc518691cd56774cbce52ff)
(br 92
(br 148
(k 8 13 0xa124450ac4285631d0993ed02266623ed224749929d564ec19c979dcac4ed560cf3b49c3c22e3a28e1e3394f0f6658cf3b499e44387b9189da5d0749a4563051338e837a9481a7650a6576ff1029094f4ed6222ebd2c5050b153d1d2220b3112e42ac445840d4a799dc844c88558a463acf11d8b94e24c4bd02a76784ecd3051024eccb7d845c0c9353da422c8729d0229e627908b21c19e5ea73ca854a20ab4cc467a44a14c8872bca115e4ed0efb12251a642592632d0e43452a463d143156399e8b14f1173b3c93b10a8ad3d42a758bcc99a9ea5a7241d1720e8b99e5641d7609167ce482a2e83aec29e3e8bbcece042946fb8ba0f1d11e43bcc52aecbe0ef0348d2b12b49a5a33c3bac607070f252d2396c5d1610583a441d8a655e57310be4ad4eb187879a1c23c67408ab2ee0e3694aa7117a5833ac499909dd42c3)
(k 9 15 0x2f489a3614244e5a2852ea55dbfc2367b4bcc322a34a3e4559629cc381d654a1ec1dcf6a34bc3bb0d7a1dc28c8724c50a9e361de1f4d2368fa2a2368f9dc3ba9e075958bcc4c9965d97a558ab8989924562099adb1c52a9de629f3b25e7b9628b6788792bab99c77102a725a0ab22d634781c1c41d565d9071dd16f761c74448f6266bb08199649d3d8e2054ef3528770818ea9c5daa61dd078ead55619c3da44f3206919234cd038ea2d9e25c4ecce21c93879e648a657a22c9724c81a440f29325c9625697339228112222d3225c49a2cce1268b65a544b844a5c914caf56247c53c0c458a7958ef4920e47cee9520e43d0ebd61c140c350bfd4a123173fd6222e4ca4ccb2844cac44caac7ba2e2054e2067b207073bb0c1c5260f3035887720e81a2c499373bced32cf8e84baec4ac8bcee3aab07da4c49a963acf1074985da56935287b4cb0c3ba0e22d3b0974ecb24ed969395883ce4499872b0a525e573b338a3c0c4ba06933fc4c4ce25cf73b48ac60b21))
(k 8 13 0x2071d4346188dc0e3acf2629d9122be720ad9da94af63c145693e48aca4ee0a2850332e3a2d4a3da4456c6a3d04576c640e8f054487d244819319dc151d4cbfc499560979da4cab828817994f4ed9e40ccb1271d09332d8f3b17e4394f21d3b53849a9c8aa2cfb63bcc9d83eca7419173b81b3d4a2acfb0979dc1431d2a529238b915096a553863d3c42cedf6f3578912147914e459264909322e064fd477d91f45e9620ea11bc93116a595a465710a454850d6538ef033c9071ecad22a83a6267215428123e95a2e3cd174091d10367a0f39a38f3ac8acab646ab61824546244f665c8d330994bcec264c33d99647d474b0bd2851f32e969da07470f6494998d93f51e071d1228a90a297234562e1dca333c9121d3245c81a967761bcdff29)))))))))
(br 120
(br 94
(br 103
(br 92
(k 9 14 0x7cc549aa465289731c4da567f49c747aa2a7d8fb8e8f51ef159599c3ee6a7aa447c8ff475f63e51d23b3d14b2f8483ee3a911224cd1727b098e858c251780cec5f9174d9d48ebe50a09326e2b2b0872c53b9aa4445d238ac044a89b2cd622633b0fea15fc743fe3a8abe5331b23627b1b4c91b3ecf623c26e7a7b30c9eaaa9918efb1364553d3ec4eb0d1e2ae9722ac722a7a9fd332b2c92b414f5257150c3549333d1324bac4ce1627b0f69b08fa732f4f4f74da3d17136499453dcc747becea1873d0ea0eafb8ed548b9867dd142653a9e8959373958cd43d9870511d17e4dcbd32f548c4445e0226250a4c61a3e56444889d539404f624661a668f0f523c9ea2b312ccac22e91a64fe45d0b0109a05f2846f2ecd6d63dd0547a453707097588a7c6d3b1260e73b4b97efb1623d5324e87b4a9052fd0a9b1264b92a429324b1f22c676678e8991864c8bf22e8fc149530a6c4786f4d93261a2e255f69d0fb22f559a89b8e89b41e7225632b14891b26efb4ec53d360fe9b4a89b5889b61c8c4d532429354ac5e02fd)
(br 80
(k 9 14 0x2121d5357fd2c8fa2e91a6c47e128e94b7f90191bd426c8eb0e1a56c9ca6c9aa8e9cd2e1214b194d41f7356187dcd5360d64daec4da0d4b1d1864ad7e4c5371523a949474ae1207ba6cff2b8abd5332f0ff4cc914384dd372f122878491d3fc8e88ad3dfe7d155454d24891d4dc5c4e66a4062b095185da02ff2947da127fcd42fdfe1fca34d92f26c3fafd4b1d10e23aa5202875f83fd014c4ff17146874dc55331b23a528a511b51bfe2e21b1d7d92f2c44da571584863cad4511ea52328188f7d88f95cd4a4a571561843a5f2b0a397dac4ee3e1394ccbe57090a39188f1b4c795b0deb111fe918ff3d43d8f9989fe1365dca5ea61998455469b13626d46ff8b82369b9a89b8acc44d9762ee6a26c99a96bb8abfc2565dcce2af54c85191e3dd76752948b9770d28e2c576809019b8a31ed6652d1b2032b43cd43d8a32631b8087f46c3fd064dccd7695c545da564bd2b88bd61228c99ab67b13a5189d9c922406469b0999a83ca64678a92f7acac2c6562c666bb61c1c4a62a2666a25c8326c20df69f25e43676bb5289b12abb0fa8d936a37f82d93e4ad2e5d1062ecd6a504b98e832ea6c5289ba571525e3dcd536f708c9d483404fa26b014da8c1ae8e1d6723fe021363ec565687848752941d6332f11945d233aa8c88a4652c34b5923ad91722f010f25193b19a592f5d84a4ce874be57352564ccc7a59ee26cbb4ae5e2470151c55864544c987192724bcfa4550127d320d68f1368761c8c97a2a47c97cae1218f2b61c45eac1)
(br 74
(k 8 13 0x465391fe8e9f31b2363d91b518914d977071ea7f9f2c116246d3e5187ec74f53d87a8f57fb048da1a7abf5075d882a1b3946c98a728ca527cc1c489394a4f930bf482a32949f2c14dccc5989f4754a1faa52cc7f87540636a33584891952bf420d4ac15d842c1c38bf41bd22a32622c632949f2c14dc5c3fc3e5fe3e63a918d894a94246024cd3b4be331d7ebec8a89dc6e0259e0e4ed237e8fd7c93b1065dcc54a1f67ccbc9ba2f1b2b28b98efd0fd9da963a20e26dfa8307f58947012371d2ae3f62e4ce0ebb7f8b32ec609075dccc41e2a7f27283a8c13701919012ee528ebf5ea99)
(k 9 17 0x11d25f1541483a0a4be2b674ec82be42128ea3ca3548a3588a92949d27c40aed2b608f72c4a318e7b96c8ecdc874c8a9304a32c47520e88983450c3244ea244a358cd43aa944bd323fe9a2ed83153e8244eb55176919f27fc54979463edef1d38c6499a760eab19c8849092c8a538b053e22297aa4b110216317328b114b2f3eb040ff17979457b9c5763ec58c6c9794a91a36a38ec3447636838a9439ee22a9906d0fe7d9aa2ac10998ebf56222f1b23b2326a2f9944ca2e84a1446dfe4e5358b91d272c3919d54645c45d86c11864c5398bc1e0b011460fa37a8d222946125e7d60891a3a48e02a30408fb119589f91b058620248a8c4ad4ac184883cbc3fa1c27c9188bdc4051d3f88eccc7f7b90ea34cbd4475153e63628c9183848c44276915894a8aa6488a36a30fd3a8ff8a8ff4748ebf54a718c8a309da16227e91b51a7c2131b429471d869171271d146ff12941498a6d5251c1c618fb8ebf6023f493a5e2451d99a8c1f4924bd11b384fc4676997aafc4f5153e6362ec913e60e0bb7fc548ea94529623ed3a17735474fd4c994a284fa3a999a81e4914c94735588bb41e2a7d8c8a341c9d937171fafb11e4294709868153849fe0e7e8fb4250a9b1177ea444d91b22e8da1612a311d7e8a59178da8e2a19c7ea1c839f50a99809070911273dcee23091764469652c9b9191d10efd9da65eab3))))
(br 139
(br 128
(k 8 14 0x1670529648e6a48ca5ace0aa310a4a92b4ce2a1eea5a6c950bb30d423dd6b4dccc2553e5d93b599863dcb14dd5c52cc34da8e6a1861a43f93b5dcc5373982b0442875518992157e2cd2a2b4aaa14c18687f282b10a62bcb9569334c536a326642531474fe1335549afc5da569894921e67598ac6c176c39985990f090b1aa8d655976ffa59354c41feb32b0c32ecce2a04d97243d2e6aff09b2ee66c307f8a861a6cbb99cc60b0709558955454067aca1d1a1f66f0cf3b58cd572142838a160cd49a87dcd533acc558646c952fca3276b31364c8bf267595cc563afd)
(br 138
(k 8 15 0xbf17f1b256498b35dc1c4d8bf1827ea6d3e1c4424f960a6d770d2b22edf22ee1228c4f9771b1770798a5421d462ed820418fea54f90e61b04fd9592f19c3fd313fa642567f439eec123aa34d846cfe9923aa35f861a6c55d1c849872b0ff3faee0ea117e3ed468389b85fa4eaa98c6e3a0aabe4fe88a0e8512e9991f285311f3553fa6425ca4aaa7f24cb21fc9333bf656b925a99a5e46cfb9b8931525ca127518684a86562eca526ca29fa6713655a8c295372f8f8c32e4bb088a6458ca5fe6192b23e9b236ab5c9fc8393641e5620f4d4de367da4eaa2e5090935497246e134125a2ec49c6e5f59868296999fe0a7b92958a6c91aac99aec889fa83cac3f9465f87fa129b58c6e92ad)
(k 9 16 0x89a8433931466ae3e5fa24e0e9525a8e8c141cb382ab40878cc443e92ac10aba5c1e6a2222ae0eb920e59ab60a1acfb186ad10e4d586a11f6256f935ae5fab10fd3063220a30b061a3f47fa2661c1c3ca26c15089327d2a1fe618c33bc1c4aa267ea3a8287586a5d5a1f2555fa9b1f2183053e662950829f2839fa9b2c8fd1faf935ae4519828e860d55fa41cc19aa8414abf2e461a6d0a1f261a3a9b518529769b60c353a1079a9fa9b1828391d7ea544151d1f2fd4d9231faf935ae483a468e95520e91d260aad21283849932f98e8919f230cb983ce5197ea844d9725684dab646136a37c89a90a569770983889a1228c970fa7fa2a6d830d58ccc2c566518a30934c95aa5978b328a82c8e221069ca6c43536b128a3fa663391320affab882a6c1fd369f97aed8225749296a9a7627d3a4649b2e562b32b2465fe2754ac1272ac93e2b4aca6cb958c8dfb1f0c141c97a4cb1aa8c13f4839fa715d8fd8e888a0f554d4b12564bdf6935f891474b12ed662367ec74474febb02c4cec37e98251d1428d1a588673049ca8d87350bb6093352d46474b18d849c6cc1126a37c8ab2ec7f9873346c589873583d55420aaa4df32f2631b3045d91a58889a37552aabb96c1c2ac95a4cbba2bf52a15691a6cc31fe61bf4609134b913599131671daa8ab4a92f30c97c754abb236555457d9458385152797beca152a4d5b291f24d63214752a6b1909b4f84dbe5230d889391424e572ab2d62e49b52896d1e22fb518509664d9871912a14a614d9455dc35820a389c8cb318626e5ea529a598fb2329b52c7416345a694d1114dd15821633959899d354b0d04bae4c3a4886ce491d24c2246b94e4919674958c155af7)))
(br 127
(br 128
(k 8 13 0x177050c391a8c14b849d5462af094a9330b13e87d61c6493c266a4e430e97197a85095b332961f64699a8e2a26c999873982b0427b1d22a59cd5f626afb8f8b33ed1f26b094167610e63a6646cb1358c9154c9350d65d8fe51c561217e29b4b50861d35534d94d5dc566608d20ab14dccc4cd362848f35b0e470705192a7f20e6b2ee9e41e667d8b1262bf084a5ceb3d8e8fb53d3f4c4a6a3b3d0875fa0f338a8870fe35a8c5fccc254bf9d8bf50a65eb1b)
(br 93
(k 8 13 0x3d44665ea1113509138c9137aa3c8c9f6cb25e14c831868f89ab44a9421f4a54555a7a919454249f24751550cbed211ec132c7da763ee5eada29192b4f515ac37e882bd4ad9983d6528fa7a99232c3056a94f98d89ebe63b33ab99c509090a197bed1e07997a8495226f5115979f5824649dbd42c6327aa85321e41eb39468ab8ec4c84a67051334ed1b48ac48fa32212368de910999e9f48a284991e69b2f56a5c2d3153f84bcfe31c549ec6d134c87f46e1225e3e93f96a3d862b45a56197a26a11ea4a8589f55a2c513509fc468f99e92644d3d61a3e6707)
(k 9 14 0x65a54a111b32e3ab904ca544ca853e0955c9426725c4c996c78ea6c4a87d265095097232e8f070a326c9f99847ae58619c8327d32f5266849326182e95c9f30d36424c3558b94a50913e9965ab452a3a7c88dab4a14c612618f523a97a844dab6661431146c50a3665c7425f1d5292f4bab5f61ea992e4ad4147e9963f4cb9b8fb389eb312220ce63a6e5e8d82b52f2f7da963e41c2b60e9b21241e671b0adc9d376589f27aad8dbee2a9306b5f9ea5c99614b359074dafc4d8a35fa8441d361d5721368f50c558619688a0c88a36912371d11b32d221dd471f04397ecb36849a1d47157d86b23a9ca6c41e724f5f2951fa9c85f41cf94891b41d393aae48384db0d1e4544dbe50751982a199a747da128e8fb6588727d6610759cd44fc54fa4a5093e484c1c579073fa643e49cc24fe3e522cb0d6849f6122fb6589f608c74c8777ec652a246c33eca3c2484b2c25c6d8ca644247d658998c87d30c99aac544bd1baa91b4654665c740872ad553219d86fd509071971509941d119e8cb4448dd55331674724659c7e6a9123e26491a8c4dc1c9199e0a4cc33c7dfb390ab3ec59c6d0a26ca106faabe5323f49b8f999d548dcf49196739519550eb3d65c75725553d22a28e7acb3ecaaa3e1f43eb2e0a451238e83f8ea671f62a09f24cfb15659157dcdc1fd3641c1fe2a573eacd5ab1)))
(br 124
(k 9 15 0x1972b3ed07263092631b20e84a844753223b2f7d9871908dc75f620ebf285864750d086a1d0761a8446d228eae44351d5ca942e60e7ea1a1366f27c938ea548384fa449b4a91d3f495c1d730599a74659421bc9328d1b32caa9099ec457232ca2c463230c2549b999871911999ae5fa0cb8ea266f24c2ccce26e6641cfb2324e95a4624c99bf4cb8eae60a4752713e849f72f09161c8c4f89b30c9f379271971d498fd27c8d9971d91cce1ab1132197474bdf66190720e65cce1a0fb97c7488a8f1311328f2f41e8b092262127b27e5ea503f68e8f8991383b0d420a597913a3a7cab2127da3683a4d2abb1868493d888c38c824d970944425e95a6e936589ec24c388ae4246c388c663a1271d20f23095a4c24e56cb8eae60a25f4124e1271d97c243794a23acb4984bd3652b053f332226084da460ec386bdc7d93230d1b4bcfa1869189b4247d97a7cbb8685da331b060a949b998c13e91d44d3221c589bc931770d84cbc89bf52a31c26536266571d28e9187d2665f131119592b3068e1772f86c244ae2208733cadfac35087dc447da9ecb25e30e6e4dc899272faa89b44423e46cb9ec744250e498ab24e3625c8706761961849fe2212659186677e884a1cab2129365cad7315)
(br 130
(br 97
(k 7 11 0x11520e4e507999ef0d020e67074e9075d91d07fb38fb237bbd448d822672383c044ca227e92b83afc14699c8c95c1d620c7888c77ea0f2b8a91d4e455c1dee07d1ec872748f91c1e02b9202137331fc3fc4451936998ff235892b498564ff232228a93d526467d24e9983fa6e5f0d7b8899dcf725699c1d76ad)
(k 9 16 0x27c83a8eab0bb899ea3dcb15ccbc8fa4e978ad2c4bb89d9c659822b50147d262b50d40465ae51f589013d4abab5767bcec7ea0e41c98ce6460b12ed2252ab49c97656c4c9c8b156ae4f59787e9969f1133d536659772f0fd2b5394d8b93d59723b391d44d231ea5cad29f94b2f246cb15a4d89d2edeac115a2c572fd9d8972ec2b5ea5ca6c65a4c4d8b965a1c26d8256891bd5969f09b5c89f2ec48e729b60891ce48fbf47a9225c94b2f5692321c60a46f523a8fa6291ae5973b30ccc89a46474499632744c58c8d5a1ea4dbdc5cc54b111549913455761731548d62ad97898ccc978f72c6771d12b2b5731f0ad5cc544e56323658b90b39eaec7aa7af7166b1456224ad13123809ee48d634f11524e89ac4bb979012c64733839f4939628e8f6b388acac7bc9c659fa88c7c40493474f9134743e9221275552ab44f93a4987d5dcc47b8678a844eaa8fac49d3d91549d1d49ae46597e21c9b27c9ea568f47dee47d26f59787b8b958cac989ea9f2b41ac7a9fe0e9cc04404d63dc8727d3610f0127d976715a5c883a72b91394dbd5ee47448ab41ec872ce7ab95887aa4f071eb39809264648c3d90e4f84d93f1f30bdc27d9613e43b2e021ed729d1822467d5691f48e021ec3dc8cb35cac44c501222f54faec0b2b91f52e5292f988a527ab93d6224452f3f63e939da6422a7bab498b2e5624cb1938cb1eb118f92945465bdc7aa63271971f558888ad609268e1fc95a4c9f126ad2ec2ecb14d4a54f90e498b1454a55c8b112e93568937a9245889b15acb498952b57767978ad32d110932c572222612ecb10fa8fa4d5a24cbb7ad6c253117aa9488976b31761ee2ece73d5688faedeac11965dcc67709))
(br 136
(k 9 14 0xb13dd151074bd7644d458f9132269dc75ef0d176245ee8a8bb3dd152c8f704f9fe47153cbd428d5a4f4757b855a445590ea320e93588ad8aae44766a3dcbb5289da4c5d9eea54555a4d48ec54475264b43dc75ee4bd76a55084bd3b9aac452bdc8ec5572274bb0a1918a11228f0fe9b2ee76f713b276917ba1c5091f4e87f2749b13b3b7b9133dd769f1424fc43936565431523e8ac6e5e4a51f0fe97bde76937aa644ed134bd1fa2811b9bc7d3e47d5612e479cc9b0f361979d62a1eea51ef4926e959270875587f4fcae9315508a511f4b96620e59d1e6ab11663aa3af70ab1272f56858aac63a4e57155c92f0a14f8a143cac25ea19589ecae2a295158fa4c4f65619c978f8a127e26bb23e51e2649c4795b3dc7e7626c27eb73b97bddeb0917e4b9622848f11ead26dee0d72945458d1c2868ef74384de2a25e3ea3ac4978a1a3aec2863a5163e898524f7459d88ca965ef74f88ad1d2f1377b89714af79782954273a3c7410f2f4b8b92b54a10f478ac24253454b856ca54a9f84fd233517225d5b4521aa57bced26fb17e3ed5a5153518e5fa95427a8a1106f54e8bf14591a0eb920e4dd2f48e8aad12b5554256ca4555675c95a0f74514583cd5434758889bd44d4a53d543471420db2b7ac1d762946514a7d26e514a597c3427e46f514a27e1a7aafc838b1a29ea52ae48688697c58a5367a29234a5eaad25a1ed29a288cb04a541e6a44c3093b237aa85ee07f43cac7bc8cbf20e7bab42f9f6568fd162c70be7f95ae49387bab5f6524f591843bf497962c795a862ac3)
(k 7 10 0xf68a8a14050d91ac4a398f13089a465f1d4a13dbdc809ee7d8f78985c93650bde46a322a5897656cfb938b12ec4c577033ecce45443546568a350ac58e3ec8c9f686a6c4d8a5869f6ad03d99c5f4d93ea17bcbc97a26177131f62c55a750bb97a2624d7e58a868e28444c935cc550109350ac58efd)))))))
(br 96
(br 103
(k 9 16 0x1fe7d12b2ed732d1ff1f17e0fabb4ad731117620f4b4bd1648d354453e4a52a08b33cacbb2229f1b8bb27ca99115665e7d1768d3f90713e874bcbf252959992f25e30ccf2b63a84618752ed727f90712b2ec955cbe42fd76ff998c33fc8327d469d1724f899b0c2fe6ab95d8b1172f94a9091428b40cfb1633b444509362862e4eca188a7c1ef3b88aed4b0d21247e6247c719291f80901262bb8681365923e4a86b0cff083266bb4dcc53a083949b4a91770d528accb51f206a52025dbfd2a21c0febb96a1aa508f30c8b2965623eab3a848d872d47e0245d032671f5da34349f261888a3e47cacea07b98a3f335da7573050999a9019484ac7e0a0fa9509a9f57e40d2abb7f8bb4049d29d864645f85dca52b0324a869a54a06b9a91f828bf263054e8994a9032928fa626952aed72fd1013e9011d4bb455fe1471947c2ed01a5a3e7b30c9593e809017ec8c21a7ea7e46819a83f54e45cbc45b0c9b20f2b1163dd369f0952fd76ff5287d2949d146558bf4589ccbd4e7507b3e94a0971f5389d1f46d50a0cbb13e14a9f97cec3e851a8456e5ea73a86d29c9b4fc8c11ec3a583e85d36b0e7a19cc74f4539f4574fe2ea765f2b888c327c96a02ab14d25f0936844a7e1aa71395194e494a74fa5449495a9b0936895a3f0996a1aa511f96830d334d9667227cbb4482d8f6459d4bb5ca760af5)
(br 97
(k 9 14 0x7c8ff3e692889f4888f94465644576b913e9998ea10b98894211ef917645d073e5732d2527ca86661f2b92850127d469d14b4ccbb9a8bb7c89f2ee2245c539ee9f2228baed4b0d016d769f275123dc52aee1a41c9d8090d2620db2543606436229d53845aec7b9331fe021dd768d1332672b3a88f809769d5cc141f5621dd0721b175da0244488a954e29c9d4043b8774d8a74e91140d4abb5c88f296834043e51189aec348ea538f943a7542fd09f8a89aa8e0213352a83135d92f48c7ecac9185293a3e9fe571522614252ca13e93b470bb3d95aec9787d1429f91bde2244d230a936cac91a6a54a1b333dc95a1a29d767ba942ee664cd0e4ad23494511d501246177694e4a992ccd4e13f237ba760af5162529151ef0d4288d29542295299687a976a504e8c750c56260eaa151ca442a06b17f852a1a7aa4aa71ea45e5e29452c9492bd626bb0a73f49ba2e468f54085d2c9fcf252cfb3d49d29c9ba2e7f51c54948ab1498b87d55d1c7dca64a2922cd54fb8aa1ab1117a2a2a157234bdea26c3e9ec3ca9450a1a1fc777da364af7888949b445aa4928f599897c467a49d154ceaa590b94e88925b334048a44d23247017aa3c22622528bb40d115c9337ac360aad)
(k 9 15 0x10d4042a529b6a8a952b409f91db445e3e65d152a27d5a9b13d19646a7a874a88bc7d5b0923e47d5a86a948483dd1a9f4053652822d76a51ee8f91780835a5c8f22e775da357227c4fa9c47c8f3a90d2a53ef72ec13647010a75da9451cd24f8de458a39649f2cd3253a75ea5155925693a2e445254ee3e3dd1f45d370912b495ee505250eb098fa02f521a47e1294a948f84591e752c8a723f1786ae55aab10127d4644c899412e54715568a11f48fa7c88a52ad172bb7e8899160898f977413ec442753e28e025da65ea3d447d127aa7c8393abb04cbd41dd25659a53a07734a4acb26cb946c044048fc5e8a4051f7a89d9371f8490147d72ad8288f1429f12a0e28125612948ab27c94c4c3ea3ea3a4ab45197e4fa74494e23e89727dea0f3113d497a0a975692f2668fc148a9318288accd2d47dea7f5c92f22294c4c97a5c898f29f5085cbd47aa5c9f4a85727c8a9fa0f67ea849abd666975faed4a1f48ca029d1094a8bb4693a47c8d12534a76030511132d4651d5628c9f1f68b5293347c659fc774d892a52a4c4455a52cb8a9092960aad13e1f4895d8958c888c652956bf562ff0878688710e7fb2d2a434889fefd3e82e60a7e9d43fd4222f055caed560f72ee1a50a347fa745090d4d8fd7f82ee7665cf42ec5fbde768bc3612954f895976b943429e2a7b89f388539ee9f8688acac8aaed72690a7928fa555155c853a7e1a8510621cab9593e21c9f43451e26fd5389f1fcc722e9dc35ee06796ccc3891a7f0f79da2f0d14745d3329ce2fd5da854af9)))
(br 103
(br 126
(k 9 16 0x45c45e6a992947fa76b10b14293a52c44998619173d4c6465262e8fc14f9045a648f528176aa9b3d47cc14298eeb12fd0a4e94f4ccfb08f9993b7da5c9da9e7db1c9da3e42c5d2a11f8a9ea8d02ed5536828aaa62995fa148a83d8c74cde5154d90347d62952364cd3b262aacbc8f458f511a8523d362c419449a6eab2f097a7a8ebf7da74b214f46a9c42a425fa648aa547d94f51d16167219da948fa76b133c748da468b89d4bc7a9166b21c8da2ebf4c853bd44dcbc952fc3d4d65fa663a17e3ecc32ea147a8bf4ca76221564511f3da5422cf69d27a8d8291941d1712a4bc95aac6df223e2cc9b0ee7b4ecd48f91147cf7050678f848519474ce8b3ee069508bd866a5863a55453cf6224744b8cf1f45e728558a445586753822cd643a2a7aa345fa6a852a6954c88fcd515276950a7a7a1562276b111f215620a633ced1b358b8194f590a349d8fb5fa1426e9e8b91751d377d869264b19da563b010266428bcd47aa5f1d26a9ea2af909b1de3eb12668bc151a234999ec24cca41dea9907b9a88eccdea0f735979747c837a2d32bf11f454f6b1083a3e668bc153a4ccfb11f33ac453d3b4b89dac4cf1d12d47e670507724e66f923a7ca0e9923e498934cc5d2a4751145d3322f3b4bc8b92e83a64349ea9d87d4b9264ec499eb331f68ca632f4599d4abb)
(k 9 14 0x11f23e50927193fc95a3e24e32aac245f84ecc51f3de568cc0c3de565d8bb4ae3a1eebb4ec550d4144660684a0286a6aa69fe82853e0682a032b4ed338ebd47fa128191e4ccb10dabf428f91f2584eb1d1f28baec5d85fa641b57e858ea962a07726cbf8e9d47caec7ca3a9529414c7714e9b14e3bac53d14abf8ea161b1b2562c4995d92b12d2434d4d532bb5284cdf2bb8682ee429917695a945388f6188f4c94b237a84d91f2345d2b0f69d26629b3347cb4618fa4794d4e48f14a1653a869c666930c347a4286bd44b62e22c9b998914044b522ab11a45e7280a6e4623c5248b349f33195a160b0708b9f73b1f71d3a97646cfb1332b1d495a5ebb0fb8e91d3a9fc52cfb2ec49cad323dc862a2148f1172f2c47b08f48b0e0a41d2346cfb162979870543430cce8acac1fc95c8532bb1374acfe458973dd7621a7f22cea3ec7b97f3b1263f9172b338b08a725cc74dcbcf72fd0a18e7521a3ee32f747c754a0f73a8f69d1768ea949794d52c248fa4e97a460ea6d4749d95a9c2e8912ed2b25648a7b2f368486575d8e921116959648e88b978f691256bb4ea6419e464f4479b4284ce850b29d95b0deb11))
(br 97
(br 126
(k 8 14 0x52c5d1112241d5b0522e63c742fc42a1c7748be48ea0a1431d52905294959229d7c889a462228595be67aa711d45e6a4365e19cad23286c450391935414284cea50da19df285959034448895440e470525e9587d436462232b7ca167a23aa10b2508f942d5e66b109d8991d4166226b1707799c160e7c861274b11eb330a195a262665e28666a752aec0e6b2c14f9498f9509ea31ca78884c9622c422ac6a77ca14539428d22222ea7509267aa94ce22e2654e2658ea112f2434795c445392b63bd63a10782a2e9308f8ebd497a4695c455a0a1444f54ca3c82c1c294fe469113ea9d175dc54456563d64645448d0750cd62f01)
(k 9 15 0x2025d9a48524d034e94b050539ef2382bd44563a1ee534869d5174994281c754a0f7528c729cf73ac75ea13b3918e538f7456d624c3dbd4a5adc752b2ee0a14ebb2327d84f4dbdc96895a4ca18e8ff4ec5429e7a1ed2b2ed3a3dd2b2ed4b050f7828a73dcea958f708f284daa78ebd5332f2565d8bb5289d404bb7f93922ebb86901226bb7a8274853d5164dccc538a724cf5999ee11e8b0f524cb29b4ece422c91cb53a11f237ac044288729d3a10aa713242a4cfa455012751f2b1333b9333d49d47aee0b07113b293a5887dcdc5198f197b828d4af72ee1a4ac9114abb27a83a1a48976f78291d4ac59ca19184c943238ebdc133218990711e50d1e56bb7a8a4a7a23deb2307f23c9d9bbec6383e9fcc74c91e31c7a8a71fd3a990fa4ea3cb211af522e828a59fe4252d8ea533cac4ae423d87acac95c5cfe2349d47aee2b112024069a5887a8f597d0423dea498c7468bf4cd362a2944bd27158b8934b43de4652c0c47bd448cea8a94a274a73dcb1428a54552629c48cea52d1c52bde0611f1514d4dbddeb2f8e891a2a5925a45c7bc8d15a4a067d226406468a9152c923456928f2262964e8ba470d0f745c7b94f23a48bbb38a5456aa14e91d251e14f332ecf786cbc429267a8ab2ec5d95749214ad8a71de56933e87a9644ce468ad251e10a515261bdeb3386c1e0a3d5052c4aa88586883cbd2b48e0b3d20a0ff234bdea12fa4a7b053e8b125e8941c45a961a295f6f70959fcfa28d1e7d863cac45d2f3fa5755146829328f45c5622ad))
(br 124
(k 9 14 0x8e9770d0853dcbb8392b08f29ab59f656f72ed97051335385393b1d8a895a273d14e8bc549d22e955dbf4264854acbb8d91d4acbb888cb22eaaa145199648c932ad1742c7465aee1a2aa24e7a9915e4ad264ad0b0726611abb4765e1267d9592b47646cb828578f665a548522a44d3b9e93322b174a88babc9724cb329d0a6713a4cd170b39d95e4999c99b2d2a53ca712e53ccd1714229eaa5999d0b1d26a4ea0a45d2a53ca745d0a214aaa1a9332e6610a4a9ac12717a2a6a829f44299755a3a448a8b39ea1a22c930ee7b4e849a0e9907749ccc49c5d2abb7eac421496a651b1377dc462a869fa10a49c1c4b63688c549988bd262afd959153dc127558a84d897317ba644e94e26cbf4984ca84aaa149fa6e938ac6c21493338a127433a4ca799853dcc95a4e2afd0ea0937d8bf4ccdd2b8a93b2adef118e896c543fa761fd422fd271d0ab1ed42498938ac6c49a1b070fe2fd267b8f65252b8aa1b11098a65fe55a2e2644cbfcab16299a2b175088b26499cc50d49bf576a5)
(br 127
(k 9 17 0x244265077a9d4111a0bd4a091b0544ab446883d05ea7e8758e893121a0a3a4c87d17c909651a7f56c548e9411968d8909fe0e997a88d2b49da4ecb29e2b48d2427507d9088d2c9fe970782c041154692afd11b44d3b4cbd44467e242ad3f677054b8fd047a5532f522e1ed3189c160ebb1113d4fd8f8851267ad34969ea9946c42942499eb073f41fcbf31c8e44a36112a32fd217dc462a23efd243110954cbd430aca46e2a9327412761132f546c9bc462a26d118f9d63a2ac4aa4c478c74589b2ad1b105a4a14a487d3ee431111655932f53f9491f72123a46e829549c555a475052fc97090c145faaf1d339154bcbc8e8977a88f9266722a8fa5e5ead2ae08fc855a449eb4722b173f89d4552f1112144d1b3fa660fa50a5c12a9950966524fa7f8a8a0cb52126aa0ccdeb07047ca190a92a6a63330a1a788b44d1cce25e9ad3c50cce0e4eca4ccd358b97e262a4ccc98a3e5d1434f4bbf576a503d8ab91c7d2a0ea7b23e97aa91b4448fab54a2148ec440bb9ab2d321d44ca2ebb88a744595646d2647445a82992ad9626e519644b9b4c713255a2e25d3f7dc8622ad8a93d47c25eaa1ec8522a939e8c725e3e47d472f11a4ea2a8987d8f8591f4b347e7b111664f488a2cab2ecfb0727a48e3a41c919ac80a7a7d2025dacd1f46891a0e8b2baaaa7a994eb2c456929092325e91d2445692aac84fa4f533197152c8484f64dcbccb8fab60a27f1d23ead276bb050a2ec28cd1c4aa0b39050c1cce489335d9178fcd44ccda4842b5331f4b9664dc8fcce2b5510a4aa222774f4cc3391f4ba0ebb9a82c96711267150ce56c8d1f82cf5fab1)
(k 9 16 0x8fa06a514e4ad2e458677ea0e8509d9aa4648dfa8388d12e9d88a644e94aa314a0a33ea3f492aa8fc850d88ab4cb0fd9d8fd8f89728c35a2c83acd0a65845936ad0faa312e5394659a144d966338677ecec26d46136677ec7c338b363b2e466f27a3e89da9288c4eaa1fcbb19733868c725e3e525011f51f2030d2cc3b92e5858f5d1477e8b365d3e467b0992165e1ec45a14af838f71ee910f641c9d295161ee77474ae222471327b3b2468b89589a76910889ac9d9f4cf2b7e83ad1d2b4053b202a3901a790199c8d9687107998ad19d0732e5647d0323f2b424459363dcbf1d21aad997279789b2ec4c8677e83ea3e5f5697983cae2e2567d47d0d11f3dc44908b22b7213ea3e12f2f45e1aad23efd21a8f91f44b2e769308bc04f72ecb14a91a5285d1a47b2c47d28e1ed76a51ee8fa2e1ec8f4f5130ee53c7e8e45447c7e5625c53acc7b4893b11f4745d768d8884ca348a96249d1f51d3b7bc743e9232651b0111f449274ae2a919d59614e47888a4252de4fb2b07d4c6561f43e9673d4c6274720221a7553c8c26485469622632b8aa03178391729c8f87d47d1758a443b94e8391541e2ebb7e91312e839ef2b2027bc9c37a131f0ee24f0147d2e1bc32cde97295ef3b2021fd628f9ef231ee4845983891a0f795551f1ecee42493a0f4147d1c1660e23e892942ca4307a388f0c62cc1e46a70977ba028fa2a404f747d464550183c5d5aab)))))))
(br 122
(br 94
(br 132
(br 121
(k 8 13 0x28297a36990f23092b88ae48125e20e93ccc49e364dcbe9a25ec7a389731d3315727a0a8495a369382ae4f411278dc44f22bc6725cc74a833a4e8f0e64da5c2566b47b1e5e8918e2852b83899204569465a93652b044da865e23d3118ea1a39fc22b0714183c36668d85aa0a9eaac284a3a44358e6b5a5a0a262990ba37a467a8f93aec608f2245468284dce6915f92b0ae2952f2f4d83c9228f0f635a5c97897c65229b5c852e4ea32fc25e3292a1a0b635b1d0d4490d30cbc26e9a93a564ac5cd2e5f1550b3c23d565c85c98f3314d9b8c752e5699c642ae0e41e6e63c949a857ae4ab31c2d5262d4d68f156bba0c9c304a1a6c6d2a4dd250932d66ba0c9c4791a1a5431b518c746463c9498c6d7f01)
(br 124
(k 7 11 0x4bd3b46d474ac52e8e284a3b062626f1115649a849f8d85a9261e4fe8f0931fd1ea1156478ab50b065715055b0488aa68f93899b0e0e20f2909189887a8586444a149a3e8ebb14628cb54c89928c5197707488912d43f9154a49397a649ca8c52e8e52e729597707508508d64dcbc9b8b9a5c9c97a4f1311e285732b888638c73a8bb44d2b8aa8582cf)
(k 9 15 0x2ecca2ccad3ca649ca5656a042fd5a51c04177073f4b0cbcf2132b328c5197e8f85759ab51a91091a390325c6130e563de025d880a567f2ec1fc679c87f25e572f4c82726140d227b06148a6c61896454614dcac23c7f89aee0e16c4b1ee89aec9b0f28993615d227b1763cb0c59986498b630c913d87f25d372f568aca6d1352d0151a8412e83ce56995833a6cc7097af913a087b11e3dcf6a6ab25e506269f1398988f2bc57079569de96c311e19cc725e5e51a4e3e49c51c7cc310f2f18626c8730e5e7f049a6c3aa1e5e1272f5687526ea14fc6c235564f53e0ff4b6186709b33ad47f31e5f2b8a88fb0ca3a0f3d0912855611f4761c4d7616b2747c2447f23d361433943cbc2b65ec315f46a824f85dd2d871313ead94127d2f4b847a7d2f5287d1371f23c1f6b69110fadaa418489ada84f62ac43c7547913495428723e508752251e9f60cedee08f4dd3e1ee9b0f2ad4e65f3b1465c95a1223fca539509474e450843a86727b08f4a5429b97850a0c3c942ad2ed874b11547959508a589b30eaea1948ad2858e1429730d732b67c449289f0f6ab88861a3c25d1eab6092b20695cc451e4a24e4bd6e231f4989932c658672b65e810b397a4a9123e9788fd6e771124a54c47cee3e25e911572b35821d36c7309530b331aac4ad3b54d569793e8f44b05ee24428e8f98c949893ecb1864f89f30d1e55c448f8584df3b08937d4cc347956c15d8ad0f7111464a443a4f534798f2508fa571156ae44798e47c515128f56b059f05)))
(br 96
(br 124
(k 8 13 0x23ca4a730d18e4392e54a6c9c8c261a848d84f91e999388f46c46de661c34ff99aec11e87958558874ece64606b256ce2ce0b392767fa8f2511e4ed2359cf64e1e69b24a95266929332d4c79ca1c5750e127aea1e22142990ff3f90eb59c88792d2e370107b5186b5a87fc650d06b5ac4542cf026e5e7f7f93a44c7f99d1e13a8f1562553e1964dbfcce4bcae7f2564db3e6e2cc19d3e9521e5186b5aa3e4e28c9ba560ff50a665e14299919fc509367991b32c295e69b978a123c3e91ecb26e46176a11013ea6dff334b90f143330fa46cc2b514a5a9666592a09b979378d95cab509fc2d52a2d447946c350a7450a5625699a8536cf438a50b241a748d8ff33e66979f499a5ecb23646c679ff33518cf3fd478988733cf397a858f15)
(br 136
(k 8 14 0x2ad0f156bb1562ade715051ce44dc3d0e51c3ace50f2ed56f719e8f851a7e020c22a6a7012ee1e21c2ed1249cbb3eaad2f0c29f7b81f542a92241f51e4f9e62b250f38d8f71762bbfc5087ea6cb328e022cdee87a98284ff15122f722acf97843e4679c5426e6e43d0ef72ee82454455fe47e36b319e7ba2a3dce6a110f46d152e8cf0ff15439ee9b4fa64264aea2457809ee45426d0f017f823d13011ee91558559e71521e24556f7a0826cce7ba1c51b3e5e47c679eea11ee9b4fad44ae025d825e9198536cf2ec91a57017e8a314b479e433a0e638891f50e9b26e8398e48caccad0ea18a81dc9f448ab56c80d2d0ea124a8fa724be962043faac9d91a6deec3)
(k 9 15 0x35cbc404d6a30f7284b6454f795a7c9c88fa5a56c3050c1c50c567225c4bc54478a361a5ef78c827dee8f80a6c47caac553e2557613652d1344c7ca5a26bb13651a9689b3c618fa4c8619fd330cea33c8359373312f6392f596667d14663b0ca68bb19e6651a65421367f16722536675ac567230c9d29230cae4cc544f8c3a5a26bb1462b8a326d86cf8c89cc6c99889265395ac54455321874b9ca329515665865c8c508c761d2e2a8da8e02ff19e30d418f84b9e42d4d625d469b20e4cd2e63a544b98e3fcc76789731d46a18a887b0d4122a67cbc30d3a67a8c5d879133418ab2c56446eb29f99a824550f618ff46c8dc3d32950fd2763e47d1b5d99e5048d8c363d662aa1988793f449c994cd2f150a325e9712a9f999869d09f4aaec2649f18ec34a9334552751861936fd97b3e321321dcc76191f1cc9d3fd1b4fa544cc99509334d43e8de28533233d8ad4f986a380bcc564c24b84fb2e4e43d5205a99ca9a2a263e2247fccc7fc947fa64c35d85ac9d9e13eae9e72709f99a74a389993aec61a4e2ee66cf12b4ceae27e5e2ac97b1c891864fa764af78c84393ecb26c4389f10ec32f8c363c3c93899494c3878c31869d434ff99aec5aa6623c4db1c9d92b3c929236189d31c2a4de8f09f30d530d998b31669d09b9193e8f4cbde7213961ccc9cc8d1f2569d8ab9193e4cd87252666389d93e13e511a6a725378ab27d6a27cb313e32e468f0d24fbfd33272629a92330d539282fa7c95a46c3026d125d9bcc3a9a3ca9aac4ad86c79cc3e0305)))
(br 128
(br 126
(k 7 11 0x31d0720ea3083ae646bf3dc8394b30ca38fa3a1466b107488a34c9869b91b3c6791b48d7e0733d937237b8a988fa0c8d2b2bb1b4385999f190b38ca845999e9909b91a362832346e9648dee895a92b0ee283154e54b4389b2e49ca85ef2361c448d8612d63e2ae96b393709facc6cb93384f8df334b92b46d8e0772e4c33731c4ca5d4613a4cd73231322654298c6d7ef3)
(br 138
(k 9 18 0x30d32b547c94256c383a371d1123dc63a1ca3a46a9aa64a246f719e2fc4dbdc87919fc56c4d9fc26cb9284fe4ea1c9f9199ea30f71368791c3d3221c4f8a323d0ea908f558ab7b86594b47aac2ae83230ab478ab65d4d0e8909b4f99e32d2b46c9b0ce67d2d0e995a863a8c19c2a4814d97250a1eaa19ca5a1d1f2311e2968f43cad871109d23e4654d4705ad4d1f2b1461462246b5aa1d1f23928c32961595aa1d1f2b0b9338b9274439fcf621e52d6a874788f132b90a143a75472388821d1e4cc995cc8d9612a51aac9394f4cd2e265251599cad53343c8e36f911e659322e4993f84b9528f41e6609b4ca34224994dad4136b54789b4cd2c4c8995ab2d0e1868f20e8d9842663683ad52a44499c1c267554cc6ccb5f9252accb16ba6aa7331559f8a14f6a6264b92869f1b2664c933156a929a99468b54cdf261d2d46ff13a2256a266975c82e6669712e9d17230d42c728250547339398398eb54a8a7c6cab19f4b05cd354199c1c2acb9a08ff2e49b99a5c8d830d064e1434d4754199b1d4612f23092548811ec4b9ad7230c5f28e9b50ccd7ef3)
(br 90
(k 8 14 0x414f948cff2464891224532549f28f12354a8c23e4609b2ed1f532acc7878489528f156a5a8e4f1104988955c9e22225fe21e467cb2c6793233cf993bcc465fe15259912871669f88891966992a63a12254d2ccb0c23fa6450952a315213130a1d3252465cc522bf7cc6c2a63a41e4615323888a5be4ff28c8c9562a5471109d23e467f8a922557070f92252af30b38c847aac935489321c4790eab44b2e4e1ef1d41ccb14192a3a4ed378cbce0648c8913d4c55244bfc44c442fd5213b4deab1111e5190f2550be6376912379a2211b83bfc8389126636f923e9199e28323839f2f34a88dbfc4f5369389ed4cb38dc4452e0e284b38d835ab31b4788926596f9438ff0875994254c8c2ce361f55246d42f951907204890d65da6426676b31562251e6390ecb19648d5628cb3136559768fa98cb63c3e0b39)
(k 9 14 0x46ca4f94444691ba5a1c7f87f9570746df22851913f35236f906f13e37c9ecf4179a5446df20de2ba8f9986f35be64646de612e5554b7cc6dfe67a8c50a462829988bdc51972568ab11ea3176ad378ff31c63aacfa2ed324ad3b4cc47c8c33c9f4795663c95ee1768f0de3dae483aacc787c144fa46799fe3ccff449f241451be49193e28dfe79851a85f3333082a72583892c8d47051125cbcc44be4de1ec919fe0d73379a5ca309f43e0a7b946444ff43b2c578de4153e28dfeb34c9071f248e0b0f11183a46f761a748d9f28888dbe51143911133a6bcc1334b8dbfc5366635c8d4630dee1469949432e473320e09b47ccca391bdc9d8f91ec89a988906f47a76470f8283fe3643e228711d7991b888cb0754b9f31b7f91f1733324e1ec6f4b91e6b91a8c26622879251f26f2aa998dafc9284cc8d9624739444276472587c144e5258293b07b2651f2388bdebaa9))))
(br 124
(k 9 14 0x46c50851a852339050ce4998d854a3d0d24428e7241d1b152f34dcc43d8977989331c8751849a3c43a8d6a11e51ce586a199a7479a223ccc3509321bc44e8e5592746de632c997f9273948907186a110587b2d5212661a3c479e727236799961865491331126a10de9147ccd6abb20e79a22378a32cca19c8f31eca31bc994e8991667997120f3147a444c86b2ed1e51a844c843a754223d13115ab3c3c8cb13e49de64e9768f548cb30a4a1b53328c7f15e438da998579e4fe519ac97a363cd7246d7e1fc8765d54368465523ca4c9d2ee661e4fe8f4c823cc789a472507f24d332f04ba2646cb11e5c830a252f4b98e23cab2e64ef3a08f3136a59e6638f323c7d54c943e84ad0ecb25e256a599d0e8f44ad41128f918448f28f95b0c5196a27c49afc4fa1e95a1eb646c3696a21d3b234aca612e2e4ce4f8b943c8d1b087a5cacfe27c4d93e7f272aaa8cb597a66222472530c26e5649d761774b88897a4c9f21e361e4671b53731c91a571161a3c3fcce1e51e1234acff4b8889f25c4b93e6d13e9585920e9621c674d9fcb59781665e9315544449d865e7f93e7f2ee36991fe4de3a878ab25c9781ae66ffa5cdc24e663e87d61b1e72a317251c23d6b4d5064e0fb3328295a652e49d332fc35a372f63bcd4315)
(br 136
(br 76
(k 9 13 0x27e4ebb10f47bdc8993e4bd9e8f89b2ee1e13f1f8d92313a47c9c2ed1f5d7bad41ed224e9862d49722459a763e46c82c3d764bd9e43c5997248ccf27ece878b94a676911961cd669d7bce444c61c8c9bcbd9e5e55d09b2cccf309394499c6791277112978f91b4ac142874ba732f176958cf91b0e52166358914da772f09d9ca964da6f2313b1313b4f94b2ed871f7bbf42fcf78e88d93a711ec734f9234ac248f74dd434b618972bc9317eff17e2852ef30ce0f65926e1e871fe3dce62fd3a9f2561e6bf2489f24695a1d42c3ad89f21ccf256c31e67f99e2fc8f6192b4392427e464de572509d3de4679c3ca6256cf15e4d99e11a591025c99d0e4fc8c15c8da5bfc508ff52d2b83a8ef312b878918f25ac950fa392b24b4b9b84dc7deec33f865a568d9369f2822731b52c9ca6c4dcacce4909b4f87f568aeab27f2d65725256339293fc43c6cc207f4195b4b3c8fd0fe67a8c43936b59ca865f15)
(k 8 13 0xbb11222672f70f31e6ab3cc5444a524e8a5a56799e4798f3a587f31e56618a94547c8fc3c14d3a4ed235592f63bdc4f8c7978f327c4fa8a51cbc3c90e519eeab3e92b13f2317ef329c5553251764e59e7b8cf2ec7b97667c648f99f394e88f21c4ad0e4999e5d93e1fde6798a87ba1c43d04498874dcbcf30574d99e8a9ee5da3d122244f51e4faec9e912f70ab1e6a991b20e5e934785594647d4c959072f438f74fc5552b513a5d8518f7392ecb57b843a74bb246f724695977297e86d2744910e3d9845192b439ef3910e7ba244bd2b3392b43833d2e6e839ee798a887ce43c8794e52b948f34ebf43f9021ac7b4e8492570f284da13733d2c3fcacf3155c851c7c24687a1cbf3d95a51c541029b5689b05f9c9ad4631d151468798f393dbdd52c3))
(k 9 13 0x11f20abb27265a0af709930d5a658bf4bde71511f3de722b497bce2a81105499767ba444c9e6414b510f4e9768aa659731051ce5156785d99f3912e4bd4163c55e60f32f0bb36946ff1fe9392ef312f499ee5dbf532274891064f93a49c5444d1ebb23a5d8ff4bd3251b3c4e912136bf49c4bd26c78a90328e97c559ef35a87ba8cf30f344ad431de69d2469786728cc77f87f99c47946c779c5421c8ab1d3a5d9237bbf586a119e33d020c749d3af31facf488f70ab28c9325cf315a0881b3c48a747b89167bf47f94179c55323dc266c779a747fa5e31de7151266793afd61865bdd394548a9527e89d2a4e2a08499fe4151341d9f3912efd4890748cada0e93142ff15a50b3c24c7b14b97a3aa350c5447542fd30ccc20b3b4883f87f25e6d67a862a24449a85fa99050a767215a31c9923ca39c8c728e0e8114628c672ac7b4ae0ea18a847c8d1d47c2b59e810959e49d3de3aa17eb0e52b9))))))
(br 96
(br 103
(br 124
(k 9 14 0x2ac47915486aaa710241ece47a5429c950a3938958aad4d64645ac450142449d337f845ccd8f15508909378aa54b99e97492a269584f1ccbb90855ae4a723ca112a4ad1e50d344a853c4d0914f054051f3d939b4559155c8ab1222e4ff4cafc55a3d6a2e4ff13641cd65dd9c2cf018ca2a8f4a9274241b4359565d9d66a2ec1c638c72ec549da0e4ce2aff50cb499a2a0a79ec9c89a5f154b50a2ec93a5e3ccbb99c5499cb52b0d080bfe328692f4ac6392b55c4e122849c88cd953d7995344602a30f340632a70a33aa7a28e02ab939274bd330a129c9ba392f52e731318e31c5194e4da065ef314e55cae2a7d11e3fc5d50a323ce1a4e4ab4acbb28e79c649a87ba3c4c5085aa1ca33e8bb5fc4416b3b4f9770d938bf1869b1374ae222969c89e8b83947898c35da864249d2f1773309b2ee8f130a19791f2b0bba38a394e9b08b50d2e5e95bce2a9d)
(br 136
(k 9 16 0xb590a4b0708f35c7c35855a3dee29c50a2d0f2724e29cea47d2717f374cbcc0b9a5a9cd6459275584c9ef5d4953723086c860e19c8f4147fa8e3e1f50d0914588b5da7423d56ad93829e431f117277983e96a6b0a323c4ec1e9626286a9de68b0e693aac22eba92a6e4616b1542463a135915a84c1429cb55691f10ea14ec8656045c86d684cdc3584eafc7d45c9c52c979b8a78f82869a8b116bb93bcc2b47d2744e9d673130b590921454b5638538a14ec86d6264b504b3a96a1b516c7ae851d5ac784caeee692024263e1427d2744de12ad93927425e61425697f273dd099d85ca6456c26267b0a726445516b5a58fd9d829ca1a2d2c539d68e31d3d3f449d7e9d1099b9f52213a869f4b90813e98e86a9c40932b59c88a86d84ae44553ac795831d069592c539094096c424c28a9029b145286127b56cbc44e1223e9b4ed4e26d2525e4163f095693b5a85293b4ad5b250a1528a156c2495916b59b87ba8489a9c4867689a4eb50ea2164a23d4e2056aad55869184b513baba4e49edea712345afd3a48d2713b7ea4ea71273de76b586a7c20c3b98e7b06d35a3ca38f81ed3a831061f536ad979372b71f7982ee4228673474bc13a9b568f75dcfc23e8e568673dd76112ad1f490a76734b8987d1369f0f75594b5ac0424337558524f27f4dab6461726d0a144ab42849e5da74639379e8a156c2419c875ca6e15b4b63c5656c3)
(br 130
(k 9 15 0x10d13b590ba968591a44fa053a3ccbb86a2414e2ed86ad13e79a562ed7e164bb4d91f56a76b211facd144d91f56bfc4fcbb96c35123cd071364b977330bb999ec2750d458a51d48153cbc5292a448ad3a88fbcd2b2ed3ac35cc8430e461872347c23d8630e3eb9968b92d492ab64222483ae64f010b54a8b58689f30cac8b9289ed3a43495a7c7b0c7959eec341848936ad24a7b20693a7c7b8f3535554364f2f368a531c26c975c83092e7b6392747ab44f88b185862e49392ead3d9769d14a569e65dc3667191724f50d538479733d0c723d472d13e53a5a45c352a116950ba27d033d12b2d1170d5a890a5a4d9a4538bb5c91c5d848cd28b5c93330d36591720c73aae461964a2164d28f226978bb1765f22e670d4e8348ea40ccc9994f4cc92cb6ce590ab9392b2ad6a618959d567998751a64a8f2261365d97e670d56ce42054e1029b5c956174815a9331364bd732d09b409062e6673d52837a3c8125aab11eb51564bd2d5353d4788b26d8ea53692709726ece591479392f898928eb47958939bc5d9d4a5206668f29aa288f294b38ab3aa065a4cd25096618e675acc7d5b09)
(k 9 13 0x96a24b9061cb5125cc845561a1465cb0e5b3907bab4fa40d4e2269d2972d3dd0361a67190c3539275193e25e5d2fca356c242d47d26e5ca562a988f716b0305d5ac541d68e4f976fd8ca12114819b45ca560228c12aa39c9d48caec2562b017f9194843e93b392431309d9cc1c4f89d27e42fd09b20eab28ea64f9862acb97ec0483a127e86d3f5724845dc1d194ebcc4d946465761015e69681c652109d90a73133d91348586ff9aa642b61a8384fd646721aa308b349870726e1ac9b1364bcad7286cbe42136a725e97136f724e97d5422cab26cc31369f7e84fbf69b471257bcae322ec20ebb61c845d857b2833d1d87197f896a670d18e7fc545c93e6184e9766930c63c0c4bc45b0d724ad8f15acc8425e6e1ac8b639154ce1a4dc45c353e21aa719c4cd16c761c6486a9a4f92b6180ecd6b9076358a145b1d0d97c25e6a5))))
(br 97
(br 124
(k 8 13 0x23cf315c9c9530720e798a94e61e872724e61e285e6c72261570f9187d0faa995890bcc86a6c3e885479724ecae66a712d5a88f4dcc7528a58690d5c8874a855a1cc710e953e889a3c28d1f3714743cf62854648d0f4ad1e13350d1de6871338793379b1d3a24b130f34dccc19d3655c8c3393d4794579cad4f15242153211464798f15998952745594e7d242838b933a842d4a39fe2a8f958aa8f29b284950a7559f49d16f8387f296b526ea38aa3e4622c0fb4d8aa6c275364e557230a113a4aa3d4f2b87c0444d1e1732b17247c4cce2544ac4cee0ce47c4d33042d567a4e86d2751f2b538a12544ea1aa713d276561d49999a3e0ebb)
(k 9 17 0x56aac55a745693a19d075da9427e3e41c15e8e83a3c6729a9f8a847c4c8999d075d92109528e3e2562b4d80a644e431e67194e8436333312181a1e2e5fb1f539152ec3e9fa5ca9c53903809760ff809f49d8c853aee1e1dc81a1e7ea9e3f354c8c708b63a74bb21a8aa1e4ad2f8492b21f351fb2f2b3338c94727b3590a9d4af325624323b3a4a2a72b8781755a7731c5055b0943c4f8a13bbcc4793e2d4ee990f32b98e9d04ea0c9f4c89f0f2ad5590f2b695c85e6a78f895a1f3d053bce3e2ae572113229e3e0ad276427eaac7ea668f135d826487a5cac5589d438a74cc8c9c95221e570f8088795af327c91a3c5693e5347e8fa994799c2d4d65189d4f8672e448556ad3fcdd071fa4284095289284fa204592a487a5679ae42c9e6164baa14ea1c9f85653a8795852bf4ad1561ade69da5b1c56cab918fd484349022eb1c9090f0f959012b52b47d2fa5a9e2a2ac871332f27e2ee964852513aa1a3c4c28501358f6204b91724ea1c4f88121572994d8274b2548db0107d3f8eead27d57237bc449c847cbe122ac47cae1e3cd3955c54a429cc1c2e4a9908f38c8ac9746911e519cb1c358852a4ad5c8ad639214e8a943e1aa7998750f64d956ad088ab4f64651e41b1c908ab569e62b64a0c752c242e4ab5693b213a8a9aad2b87a9e3e4cc2e52a47d5a7721e2435721e8f3ce3e3cc79a7479c348f99a9c8788f3fe67075d8a5ab431cb92a4bb998c70deb995a469d20e958c78f883a3e472d063a76662749553895ce4c22b4aaa75524cd535dc3e0227c99a469b09d1254ec066697a466b18e48d562ae7a1565da9c97a469b4ecc415a80ae49a94a97b1d36404ad5595752c3dd4d771f1194e4a248539444a554c35ef05))
(br 121
(br 82
(k 8 14 0x15663d641a56a4cc44a390d97c24558974be1a2858ef90b54fd3d10f47908bf988b9264b588a3e2e463aa4ac87b5ca5c1ec9faccc45652e4fc66661368dafc4389ea1a6b4b89715929a1d37337ca74989150aed662b4712ba4a8e9aa768f8974552799d964246c63c54ac90d454969391f4d48ad657321030cce1a2368fd65fa46cb95362b191156386b27b3122aa18d93d4561b099791911f4f5371b030ccd154f53645c353e274a4c342768ea4c5410791c8482c9c49e4299c54d62acfa4561b3d7ca9c8897e4c60a51c5f8fa46cff3f8b93fd1765908671fe2464e9d927849273fe66973d8a746d1f14e5092b271217fa1a29d3b334f90f06b4eccc53835cf57250c9d1b03c92a96cd50599c35f2bb)
(k 9 15 0xa72d4d629d0e1428b1224490ea71162c9f4b52e90905da4e7d90a9c21e568fad4d228e5dc9d093d87d0ad458895a8813ec549391625cfabb06d22a44974750ba7d9088b47d0f1d67a0fb1543a9e83111412b57647d0123e809a54f052aa1ac9a3c9275d8a7a5b1b10e0fb3d53c8c53cad278a89393d53d3aa72d44d99646d2b27b27539f602f9056cce3e17f0d2427e92a3cc7c90a133d539012ed090bf4ead48aa7a45439cf4f249d0e48d1b5fa9e224250d21a4647fcc49ca330d4eccc3fc56a76665a887a6d4f1f0a790855a9e4e47c2b67645936ff99c0429e3e14e6d9385d24e9d24eff99aee0a10f0d16b0114203b30a6c91cf49788b26e471586a9c20a4acce1a21a958d89593aec2ecbf08799a2aa786a75f29f0a78d9564149513e2bad53641453d9c7c97653d5482a831f5c880ad45397626d565551f8da7c0d6a72ed72f92e8a09345a89b519567cc542ae0a2325d136ab46df30120a5f92abb9692d1054463e2e488c6e7aa711b8889f9a9272431b7c8ab2e51b9e8f996c04446362564e2e51b9e8a0bfe5abb368bb4bc9f1ff410878aa02b57e85f8439f301519763f44265f3d1777e8c64389c939a5a7b652bc448abe54f1b115405465dbfc8a8971fc3fbe6025d89a9f2bec8422b231e5f33d53aacfa2fc5c97d538bb4c50121f195f95c5c9ec43887539014ccbb5fa7c5c88c9ac7ec6d4f2f12e5397e2d50e5749090e5fd94ae3d8a726e2ee76bf4fc442ed7e5392f0bb5fa7cb22672114f2f0975c90e7b35a3f0514f4f443afc9b933243019a9159eae4d6485194f4bf3ebe53a99))
(br 124
(k 9 15 0x48c26e4626e7665a1cff24287a3611e43cfa9d4344ae4e87cf50ea710f14e4ea1e9911e4b91b539d6461eca326c4ec451b32c929972b43ca389d95cbd0e7fc5490a5a8a84d9424acb50d99aec8d9fe2ccba3fd2305ac8eb6878693b48d1b242ff0e647a361b52d7f9d6021b4215673d20214b134ac2568b3b9ea3ca6c6c91a5e4be362772721f239e92325f1b8ac354e2552b14789a0a49c87a4e89d1d2a8f2031b20a4cca74a92752c34406428da2699bfd761765f893ced2f25f1b53c3429cbb4aa3c40676277018d890a1e1229993ced1b5dacd3a9f0839f6569081f646858789d29483c8c839f64e44d0f41d2722695a4ea75d92d43495a1e19687919fe7d063ce50f599429d25610f0f49c4f4fb2b479138da9c5091e4ad2746d4ebb8a848e5b0506b29e4648e2a93a1f3d0a793811f0721d27919ae5ab514e1ad6628ca750a7428d3a46d3b12e5190f23242ff3f888a7229f2d83c8c8398ea7a6f1b27a50c9cd649c9ea43072431b539f602ab)
(k 9 14 0x22691a5693898dbd2d2a61e9941c27d4e8392b43d27a98a0c1c1a51ead0d69891e83a9e8ebb16a15344ab6125388f0acc94b54255a7731c84ab2ab8849a51ea7368485572e8daa714e9d4cc7c22491c6493a1e958528ea56a3e7709369538385d27a6d09f59a75322d4448ea5d9b448e7295a1e5d93e9d12591a5647c4e65692a3e76adac8448ea6d27552f713a568ad9289d11ead5396a48d2112595a46f717654c3c22cb529e232704f8def749e4a43d212d727539a4da2a69195a969a60e2d44b6a628ccb4f97490a1e575217b8a7939b44ed273495339a7533010ad8296a415114e6824e54127d3209f5a933110993d93f054e94127c16aa0ab697118a84b83ea5e4289c444ba0e56c157613e4ec854d0992d6971113991a7607f1ae9f23969252d49686927d3a9993c16022e49f0b91e622ad19632d7e4893e9d127a3941999130b9908a3c85158899c88911242b9a0c1cfe1fa4665a32c4599e4248667471335f92b274f888921a0c549088ac9c612e683334baed4aff)))))
(br 103
(br 136
(k 9 13 0x43a6c95a4e7baaca11e64387123cea49cf69d256909faa51ee2850a26aaec653a1b62a07f509b4b5a764225f6722d3b29432a14898b35565f6b7ea644e882a142d9169d9c91d1e6339b44acbf79a742ac9b3cab64248c5693a63cac15b213489d2b65f4b8a93b23b2315a33a3b13079294ce215224647956cbdfaa71238294213645ce4bb4e8ad14a294f2509b424d5a22c877988b24d769d9084c91e6d0bf19e46a5a14ad2462ec7ba5850a1c7995a762a09d3d91e97d2c1fd324794a4294b2ed3b130ad978ce14a3d081569e51f237eb0c3e481539324ad2f47c30e3f4d2e955284da4bdfa12f3fcf45554b4f656799b4fd5287923e89c144794b0eb4982cbc2269644c8fd2ecec356c244288f23a99202854590723d5624493aac47aee2621cbb04edae4e91a2de648d1f0d6459572720e568ce22de669123339e62031f20233c8d1ec314d2764ef909d4895b2fa584c8ba91126ad21290be51d9d853bcc9e8878aaf29909399d271f0458fe6d8a93aa113d84855d2d2f8aa3e56b5)
(br 121
(k 9 17 0x20a81a442664758ea14e89d23e8d475233908d3686d4083592ac709599986a79326d50c548f91f4350248bf45a823eba9d102b5828266729d12b4e60a8ead60615a812862a2441ed2f30e52817ec6413a5acbc18e5ad2e5e1b4b595a862af925e3e64e1b6524bd1949d050b593be44695b2925693a53714089ec1519488454f997d345fa5f3511a4be1b2950c2453848a3672234f94756a4741326d214b595be62a23b231871f7e9354a6130110d0baa1998a16188b117152ec9712f0922a5db0c2065dca6121b586a11424d916101488da5d2d66199cd6a746871107435354685d86125d365d21a7b828a118e4bc363a24c2ea85f3330ac97536a71051d44d90e5dac97ec34e82ea741425d49c74176930d6872ebe56a27a29c6128652474c3ac9742765e41ca7424b5468174f29b22d8626cbb4ec8b8ed84438ce4bd373587925e61d661a29c5399e3efd5282128d5d884cecf69712220a694bc9bc74c24be125391d5aa4c2ecee2ba121e4bb6184f539594ba6d5a2b49d1368d2d48c891468f95a9ac274b50da4ea1c5291d5a9ad162d5f3550c380a52464b5acc7c4689f9b4b58ea853321)
(k 9 14 0x13927313036a865223b617cc549ca564a54248c2484a6a2570912d4889d95c0e524adf21432b40e3b2111e7f880a55132b2408ff4cc866a44d0d29c7b8f70907944ecec307940a0221ac39090929d228d0c24e8f711a3dc4d229994848c4c5ac863a2351d242c32667b1212f8ea48c33c4ece592670d03dc4e125a92280a3e0a16b0522630e5a0a73ca062a12d89a2a8f8c88113b40ca613610f68487b4c94e20a84d6d2b4991f1862049353c35372197ab423e2a40846a5a9917c2653a46a2d22133309224cd772d0a3a9f335d94d95c544891a19d2d428bb1ed3b39508b54b5f225656a04469169108d9ca5623576a12564acbb89be61207bcae5a12b2b8ac744b51d5ac8e022349e9c45a88b2ac9b07f94a6abb4694b2ee5a99041666935d8b530d562b33352d36ad23a5d8ab08d99aec20b4999a6d5b0d0a3c4c4d9172312f7cd2d32b30bb7c8c38e84eca4f905597645d669f1d388a59772d0bb3696b1d4ca86430706d20e8511a61a56020c386a3e5dc854a0ce2b54a1368fab50241c52cf62ec6761bfd33211324690761c066a2548fa348f8611564dbdc479e5021ec83a6c99a770d2971f90ab429e84ced3390aec4290929d5a1672147d194c89b1acb347d1a9104ac660653c47b0e46243090f231d2ac38fc06524a499a32910c34cd362068d2069945913358a51169da65672109aa6eab1329b1374ca2e469dc063afd)))
(br 97
(br 136
(k 8 14 0x47c0594ece6028fc8c416022728f9ecac4e95207b54a346d15249ab41fc932655a41de69d9483da7428d5a79a249314ea98f8a519c47d1a224f9a39dc44a9d075dc84959134ad07949130f9a3a0f2b5d8aea7aa51774d8fc2431e3e0f66390e9d29e7e23c6731c4bd2ba5a9d4a0ce2b90f4b0ce438fe2bce44050e9d094a14daa791bf4978bb0ad44ce6262b49d52c52c592968b4e8ab22dfa7314e4388b5f86b284ce852422948751aa646f711e978573dcc729c1e6028f8f8a3c3c53c7de623c5f8794795c948479ad324a451a666e671160da40c7cfef711a26e1e1b436a34a5a7602870adad9012b69655a9e461fc2645a91a50d1cce4854e534f3639ac28e6741d1e484a143d4e7913a16a264a94699cd606735926b514e8d2751e2349d50a1e5715)
(k 9 14 0x22a4eccceb29264226670507fa849918e7ba062b1d080c14ba3de3a4747bc14994ec8c8a9292831522a8fc069626729518518673f98f29898ab265350ae338ee22d8f29908a3147274f68ac4cf74863a48c90cccf74060aad04494b4124652c860a0cf154243394f210cf392432b4c87bcb53911f1505198f1594a8491a2a0b58a99cf729d33218e8f74549c88f8aca5090c78f94e28e67116c78ad044363a454f72fca74c8454ce26d8eff94844a9cf782c855b2f04ece652918ad3dc9310e45a74bb9090925a84ca489a3b152262532b1f27fcce82bb115999394b6463e45d8ababf0f9cc165701478539ee8a882ccd77412723de3a20b3356977218689cca51524301242bb14e4b5214a53a4b5218091348576f91019688f28c95b1d018aa7227495a4ca722695aee431d50c1c2765222b21127295689099d075d87ba04a111f4092f2fcf750ca42534f51d4a455234c84cc56aa14e9926695ca5432112ba38bb14f1599c063afd0296327cccd4e5d8266a58c899a861afd426521fa7729e3e4a4f91074790e6394e3088f47c5692f47d0f3e50aa740d045fa0e6390e0639ae5ea529652e568153a862a0a563c351f08b638359332909920a5dacccc285f34743a7483aec46887ab5022860e435127c833a348952a9e421f321050c1e4205f99c8729d1b41474f98accc4c9f23e4a5a8f154791552ca3c85432b29a8ac7e02f3))
(br 121
(br 82
(k 8 15 0x8fa66b5266fd4542a481998539b4c750881133308975d8a7afd2f53a85fb29050ccd6a12f538a321e667104cafcda5aa862af91279e87cccd2f8a8a91b4f9948469f2a7408bb454869fb2950c244f56a264b52525e67aa77e92b2649ea9c52e5614f1d9ead62a4f51520e1b51b2984c4486a3e25e9da8e9bbf4ad08722a9730a64a3c2421ac71f2458f697308869fb2f21b1d3c953330671474f4cf112662ab54984389322a9e9ad1f4ba646390eb5027a4c2fa2d8e21b2f0d6f94387c89b4eeb27b13626cf66f22c1f26b45a652f334e93351c93267072764ed3f45927849290de1eebf654748cbe666975d88922c1ac8ba3ddc1e5265f8509b4ce8d0e625cb52590d4d9491434b358fd2b5172f2921ad0d9ec74a3891a4e6b9ebe54f21)
(k 9 18 0x1213f5131f12715056c9e8a9c86d0ad93a8e2a909fb011054849593aec15e021432b498469212460a14d2b275da2c2b91a4b90d15c8d8388d7c92b147278a84155a15c7725d1b275d90706da0a04939274a535a589790a3603090484af113e51241c49d0788a3c49df28722241c8f21d02938a8889f3275d82b90e8d26f1d26e5064ef980ad41d622829294450515b213488acf44161f0d10d40ad484a2a8291f90ab45a929848878a8ad909b6822d50512f218e87eca436c048721a14d1e4386d35cf487c143692e25d261b49780c851a10982a15f2a7176576024443da830117480a34146978f9431d4290121f1110549a5f3510e839334b9653a1125dc4449d76f923a0da57919f223673015a8405f26b47c41d76808a0a5e3ead11f554a18088192e8d5384f56d83d048d1ac9f97e46d54a12831f5d9b4087aebe6025dad43b90e21e0e7c93308b2b926cb2ed2e21c891ec99a0217d59e0b3324a5c9390ef9358a70d6978fa76421059e836ca50156890aed0146a5c2b5264a5762028d47943070aacf43693d42a354e485272662465249e7a8d5dbe6122fcaf21c43a7417e5721e0215c8727480a2294a9e466d0429ae024e9767b101479218fa24485119e86b23ca1949112b3218f88494288ddd652ca47e6a88a349fa771d80a5dfa1b4952044eaaa46c847ea8412f3f4f60208d0d68b4b94f55286431d09e5f90e13a87348f64f44bcfe3a0cf2128e9fafca3ab68746c445a85fa14b58e8970f6bf11e955693321444ad51a242bb04f9e9ac21cd62fd76081359d50f53d549e8bb4a90e8f0a75192a90c7c99a4e5d94e8ea84db4112748d214bd3d3689729e3a2fc2ed7e670d69708f44a1c2fd3d36a9d1a28f2109729c873591f3d4ebe62a99))
(k 9 16 0x99aa4b525687c2446d0790a229d04ea66422370f20e8da4e12a72361218e98c871962a49d388a1429d44ea5624c49c863a999784ca4c8d93d8790995a1e231512188a3683aec9096a7ea3e4453a3e521197410a94596b118a85a9331b2665a9074ca6c4ca0e7ea228b32c484b58d88d9fb295047ea372199a4c7ea365a93241ccb3f516266229d8e865d05111e5213f44dc7c3d92149841d3665d04de4c849d0449c851145c555a32c4859688c9c889fa67133499170706790855ccf217e9213f4b5888899f32d133458a09b5325ac860e7f222505074462a0da4ea644cc44828ad4587f4cc1e42285194449493b45933217ea5d76ff0915d8914854e23dee48e021ef235181e6825a92b43e1290bdc4295221f394853248d6b016585ad3456a5cb3242a50f75a9a47b1ee4c9215391f3dd6a47cf784a342454e1ef1f203275a92707b2a69b1f84d4c2d5094688da6909534f611b0952893c04f724e87a9d674714e404a73dd6b2388896a14a914e48dee87a5a912d42454e4ad275ac442ce8f2110fa9a4624f5308d9cc8d6b018391b139484fd245322256b1f129485328893941e824444b9073fd055a44d11127218ec544c96a2227ea2c4f52296a2a7e86d90a652e11f132261fe429911eb583aec41e5a8a911141a5c1d1620e4ba728aa8c28e2a909b483883cb51b4852e914c90722b1110793843d2e2b412371d5ac05fe23c4ae1290c1c8d94f29242939218d89525a90bfe0ebb2564744c94ea18d89ec8d274dc358b543cae23152225488b29c46e42993691543c878a38ac450714653c6d0a1471114e938a323e6f1b14f52e5b075ac05f2ab))))))
(br 124
(br 94
(br 138
(br 80
(br 77
(k 8 15 0xa3087659e6611e6fb11b32d2f3fa642e4ce20c873047b23c9ca8e8a1254ea3c23e4a9ca8c47a2ef308f349063d8fac1acb0c0fef332e2e4a5372e4ce4b8c333d460fe6d1e67e8c4a95f826e63a641fc7349c5cda5a9521965a95cc730d565e156cb126fd187237bc744766e1fe564cc0d5962e4ce47cac6392b4ce2e5ac932966f1ba48bb05d8dce42965e12e5d8bbce1a4cd1b28e7bcac959e72f92c241fd964e555404ce10e9916a495fa6710e24a5a99e6ecb588fd46c91a6ecb5f87d0fe4b98ecf10633a02875190d4940bb2b93e6d3053249533308c7266571332b926675ad565eff08727d824c843b04998d81fcea25d06cf0b925a1d4651d230b59c98231c91bdc61d1e4b592a51e4bc97a5c4ed1cf713)
(k 9 14 0x24cbb1727b0734f98ef312e24ce65c88321c9363a643fd2e438e663b0424c87638877f8975cb2c6088b9fc8ba4e9f12f44d32970ab608934ca1e362948730c84986730fd4bae4ce274ab2e5e60e62ad0f091564392eb965893a94b916b130933984996cb543c2493ab289b0d1f2b1322a51e3e88f32c4c91e659a440549659f5fe1ec8f3cd8619c63984799967952827e367b2368f0878b9fecb162f31fe558ab3ccff3f8cb438f36387f9e67330c5aa1d1f250f347c36128911e8da5e1e5e613ebb608f31f493a6572182cf02d8d7592951eb51729914631d827d8984a6364fd4792bec609462951e4bd96b50f28093e29576997f9473fd1325693d6421d823d8792b28994b93a6eb531d1e18e0f26b47d1d472511e3dccefd0c70f28f93bcd87190c3338ff2572f0ff358fe4f86b4385cc043cc75271b4c91b2e430d09399731113261bf4f60f646d26b95186392f4ace70930c97a56b97987331c979e7090f64ad0143896a6e95a5e6149ae44f880ad50e49bfd96bf))
(br 92
(k 8 15 0x32c6145c993ec46ccb8b91b32d324dccb7dc7419717266aa2a499478bf7dcac4e952309274c8938b93349df6f316165a1e133549bc35c8c3089b4f6122a461978ab46c8cbee4e9379d0409b3f92e49caeaa2ab1d5183094f42d5424eab2b8d899a5e45c30d866e8783fc5c972460de9b8b9864999e57550f70d7e82aa3ecde3a8787d959fc21d464ad268565826646af10aa3091a362e33a6c0d6851ee46970613d86138895d251925631e9f5542830abc8cb1cfa9379ac414717498639321ae4f41918a3ac92d4cdfe1360d7234b8975593349d3cff6588bcf5414ac45e3aa7ccc28e8223e7b2779c0496a4e2028ed866e4269248c1f69b5897f374bc3ed365faa6aa1328b987239e9170ce47b0cfb1493fc265711)
(br 68
(k 8 13 0x4fa3e8e6390f130f3ac85991f231057e9e7171e6fba2abc1968d196fba2bfc4cd173ec924ccc7548c21860a32d0d2cc4cde6fb3ca9431c2ee268f92917156479234be1b137e8599f64251386a7c8baee3665845e4a869f693abc434ab8ba4ec312f0bb1786c25e74110d4d95e618cb15ef32cc18f2345cc379c368a1fe7996649d3721c79b1df7251e70d8488695663bcc4e53d525fecb3eac43f8ab4de1ea29174bc478ff2b849fe45c4f9e72328e8b89bbee8ac328e5da5679c9c5166eff07da7e6e979472c33795c264b1108f1f6228d9e610e9ba228f1598ba4ef36188d91e27323659f5ff01)
(k 9 14 0x1e665afc184b53a93a1fe37a8c8f2127b4690a9b045d4a919fe854db048995e7f8cb3054a998ff1fec132cf37d8ff2267fa953210e34bfcaf14557afc21cf731eb21b49d1f6a928e918bb7fb068a9b1822a6265986b2ccfb5fa964a1f6cb12f48e2613a54ac45db05fe9b869c43087f232934c8ff19ea9888ff0ab899feb31e6619fe20e2619c8392855cadee3cd9e9b6089b12b27cf34daac4f8aaa1c9f6591b32d7e15c674dbfc3cd7ec70c73fd32146ff59892a5eff4dc645184fbfd961fecb5f8a32a4b50f73f90ec14dc35627d17e183592fc8f18e479f5862fc31d329b11f2b0b19bbec2aa9b5884da657f1b1628b91b31d7ef322e31cfa47b2e3a2c4a309952d0e19d1b305623047110e479f5469b13d8b84ca1c1f5373910f3d91b2c47532bf7fc047f8c224e849cc8ca2684a3e82237270bf8dc749c9334e636ff8090d21a9b30c10f615565e495190858bd5636555fa16a8765bfc4b842c6cf357aac435fa2bc9779a756212e11f594388733c8f3ec4c2cd0e23c3ee8e734f87f23e7a86c24438fe3988bd15594e93724637c9d1ec30975d90d3f8e61867f47a945d9329993313e25d7641a783fa7c9999d014d8bb176998cbfd8295))))
(br 128
(br 150
(k 9 16 0x11b41c8da0e9313a6390787d1c92a3646d0e4949da38994e443c958e5548f31c35aac2d6be9d83c8c7d8993ed0a0fe63afca3928cb0ca9928c329264fafd6b111f64ed5351e4a1478ca3cc15a8c108f8cc951b41c4ed539296b1120e5ac8d6646d112a6a3c957e33cf311e79d1c8da0f234ac9c095ad8d69911b2acd6b59189311e86c8d1b10d4a97ef316a494b55fc4676af1f683947579474d848bec39952b55f891c1d117b8f329f0782c744650fa3a462664c85fd3d8f238d821527470de4cd4f4289d4cc8e0e15542a644999efb88ae42ee1e3cd539392541d2649493a1ec13cc4ad5307a390f3ec52e4f251ee4ad27a5895937a5cc4a5c9d7eb58888f2aa47c94a5a8e4794731eab110a7a86522acc7aa92747c1e46c32224ce0e6587dc450710acb0fb8887db1e368389131d9611f1146c4dc1c3fb2d6b4b438465228f232c146c8da9699c1d2a49483ccc8898641e6626ccb5ad2ca995754e662d6971b14b88a36fb518b5494a32970715352d46555331b152224935ab2d7eff)
(k 9 13 0x137aa955c1c6c137558da8c55636bf3dc11f338e8a3146bf9389b8c765ac40cb313fd36a30a19d9fe26c8798afe372521e476667991d49e4b050a98e81f4917fc94398bf488bb589531d8d90d1464790b1d08f50839a54851ee358cf1ace68f48c964e24e26c4da8c88932bf8dc7423e66618ff3cc274ff7d956a311252e328f9389b136a303fcc536578cb48afc2a66254d3b9389117f317fa1e3725aead49e87d9673d8291151c4dd3b11e5dd2cc7aca8451e3283ace4a24a4a937331525dc3c18e2228fa5d664a2b32511e4eaeb3d4ac9d865243b90e93c95fec1095799467b8a9c9e0e2c53328cb531c41eb3272bc439535554f48bfe3649442c5c21d9647946b52bc99a1ec31534ee4a46c54d22a3186c14a84aa3ca35ac9cff868c72bc8b89b11f2b87898a6c8f91b0c23d6a23d3a23c47956852755e28c3593a8f11eaf11e83247074890759c9e0b39))
(br 123
(br 134
(k 8 13 0x11730c8b84250ecb1ec9b9791730e729109b97a7c4bd174894a0de52cbe1261aec22e5acbd363d842a6c2130f4d9ec4d972537e8a514aa10bb97a6d820a184ce426c9184aec22529849830f2231d47848ce48baec2965a8bc3c8b96a13749ac4a184c75973b272938aba152711ebb276b5ce64a445398ec4c2d848a8c3ea7c932944986152a84f61431d22e4982e4dea361a44d624c429529f122609530f24b1d122284588a348952609bed63f4b5a3d27394d85c84bc5d2223a48c5d366f21c43a9487887ced22214b52a4abaa6918ea4d9733)
(br 146
(k 9 15 0x3da7cab13ebb14acb133619338489127cbb1225598e4ece6269b1591834515663c4d1d38996296959c57e0a948a725d84ea4448de626446129b32d121564e9c44e956911228494ac14a9ac2c4c128ab1a3b1101eed69b32d626089f39c266e15248c1cc125445e56cb5580af13489829b09dce612266b18eb2d8e7d09f8991d0fa54c4ce21529f212bb1531d888a509f2ed36528753ec4c2952b09608a2a671d26651e970914b67c4c5062614a95226121c484a26233b0852a539899598ec8d228f1475292244483d1c26d61a3cbe1213e2969167a741ec9b2ee8e8f2beab8994b4e423d571d91acc17e912ee220f655d2c5d88f55a964e45d1109b83ccc558a94dc8d86295110bb7ecad330a9274c327d361eca323d57238e8309529ca6cbb10e3f8871fd82ab0fd558912ed3a7b15226d3a63956a30875a9528f8989491f2f0ca4bce626d1f47043b0cd64e4a94d9973327223cc7a3c4c12643a6cce2ac8ea729b3d8752ec772248ea8e9ba6d1e0bbb4a6e932ac8765cec24e521fa6714f43b2ce633ca510e39a4d1e2948f55cae12a1)
(k 8 13 0x12383b0d091458ba222d50f45c8bcae1289bf47ea1242823e230907b889f4839fa88b0e8a09b4998e99136a3126cb23d6b1d414245451872d14b098388792309659095141ed7e659664251ea58894142430e724251d658ab83a4447a4e6188f8489d8bb052b3d0bb6091148911969454ac47cce262845da5b0712ac1176428735f9451ad2a19c7352cbb50bf58620e658b37ea44b109b6187d5ac442d60e658a2b0c47ad622176b50e65db0dfaa18ec644ac91828911371d4ae1210a24ccf14137c8cc39691d84a6c388829f50a504c396a12ab8391d23a184ab4ee1e091a2ca4a58bcb487850a4e3b096589ea14849d49dc3c215860facb2143aa3e131d8884b4c210e9784a84398a14b8a130861444b142c7418673185430f10945e8a828c34cd5922e61d163225cb2a144d9564796705a4a45fab9)))
(br 103
(br 126
(k 8 12 0x48acc41d1741522245822748ea627f98446aed629b1222c4992453624567191e65d82ed1a555193aa6d630d0d6868b59888711b899fe91598b322691176b11762ec9748c6488c3425a612464a42830c1e0b314da24838918d8b128e46cde918e90d24a988de9d2b2a3a1c4c53a47a462621c26c47aee670725235a1b17618c1244b32c458982555229b13146c86cce0e304910a69719e2ebb7fa54828614a9052c50a2c44cd2e4e89758c6de625c2c6aa8511361a2e95131899338bc1522b9)
(br 132
(k 8 14 0x838ae638735f89b41cbf59a44c11fe24427cca8559854994ff4dac44784d97e912a426d524890a5aac64a3ce0b3126208fa2cf6228289f2a4b5266488a943a0e63a6c444b14296a23d22b392a242cd0a5a8a32ecf354879afc1fd45799469b5887fa347fa15830d0f328b119894511eb58e87fa3c9ca8c2ee8a5d3061a4ad2710f1b23c9db1c14643c6c8f349743fa4c9dbfc44cbb3d9825186118eb591ea92ecba0a947a1ca3499ff3314619ca37f89b44ca30755a92254a1d1e26c47bed8f470da1e8c244d3b3ed4b488b12fca38e89b4ed1b44d4b9c94b184a995833d1d075dca64aa120e798175530711e8ec44f3a289ec44b142a0ab9)
(k 9 17 0x31e2628d7f25061a84a911e91928bb838ad9f4adb0e2208f1f4c382ae5e7450b116992a452a20f0d07b4ec95422c427662912ce0b390a323e3282821d4224566993cca322221d420eabb12a6b48a3e4a23ca386ad40d7458c8519acbb3fe4a2ee1a0c78cd1c63c44ff1770d50b045a92a0e29124d11272ff1feb5509132fc4e92249a23455c84a97e2d4a193a4445d225663a9b094d153983851a444e6d69b63c4c0a94da84518a94dac63a2c57626c26d8f1313659ac4bf48bfe4a27c5cbcc58aecb289b99aa4162275429b99ce443ad4c186c6c479e60bb83a369b4296a2d49d2366116a4e89530bfd325c8f3236798f39998e51a6cb95490746cff22e83a37311323fe4b190ff8d87fa629b2ce0e892328b82ee629d838accc63628d07262aac6dfe9507fbec8526636174852660eb94891b18ef324a518c379c3446d47170998f64793292a6cc32e68e4ac5c9371b4982a6565db0c549225dcc4bb072364788cd2c99c6d46ff5087d0754d87513647cf4faa90b39e9465554546cff5fa4448863c944f5f7454d879aa4912d57e890fb30d1e0196967b61c953a3ed8e52cfb7f8b513ac3ada8415247becea4bd3d42ae62216aa10fa24e5d8e7194352a4651722f5944542c308da8d4246cfb26c3f922bb4abfd832d)))
(br 93
(k 9 15 0x9909929536c12c46591e938b1a28489833d9688b96647c4c4dac5fa2224bcb17fa26465137ed1c8dc5c608ff7e84be66ff96c1c6092245e363fc83a2e7fcf65a7eace4a7110713f173889112ea56586093379a5c3f85898238ccdfe25f337982c4ef3361c1ca58f38788399679a4452b065a12f7e9974b948710ba38a4438ac47f94a294b1414dec199c5d370d079c264a8284153f317ea1a4bc58c6c9ebcc889e6849318d86b7e99e2e06f86a7af34b8c324e0e29423e7b090b14f62eff65893892d168e9f0fd5282453b3d4fc5c8da127ea5aff59a242966618733088a3d8623e13479282d63327041d1293c951f0924a8484b51e5725a113258499df6ff1262e9360ba60c354a4750d08f84a0f257fccc24b092e892c25263ed5508f19e13257f896a6486b04fd1827ea127f52ca65e11e295830d11e8d8c33fe6641c30d1f4784c9445dfe1fe61a3e8efd8983fd964c8ceb50a59fe4a1fc9299d6b0908b9ff551267f87fa3c94c24c8ff51d6afd1fac358a8449de643493c253e6184fc24ce27a9f8b92d0c345e7296a4448c24c109b2bde64fa2e2852513f314e8c347cceb228416a4eac62e9b023d093ee7af393a0e424990ceb18babc27a99a3e0ec349861c1d174b44c9423cccb48c2419c9794bf4798f63ccc3187173f845e1b334fb054a085839fa60b0c22ec1529867f1822bdfa284cb15ef30c304b1d4ce9f8bb068a73061b053e41cf357a74284c112593a453e284af4990944c4244fb064b27119b4a7b0761a3e8e41c92c6c267258dce492b044cccb41e1a1f667928919ec24839964f4614c88ca3ccb267075091b32c6193331c1d22495191872921b3360cb4a594b4690724a8c99e8e21a9745c2c6ab0799bf5fe95)
(br 88
(br 153
(k 9 15 0x1092d49d83a36435827ea1c21e362461a49c8da1d3a3f4c13edfe9f1e621c6b24e3646d073f5fe3cc6b3ed3aaf048c36367990d8485153d5551948c35822ab0d7ea5c5196a092bfd46b51462d47b28e4b0906b7fbf50e146b508792c241469d43bf586a11318d8b51848caa51725de62760a0ff5a9e7090ff849844489f3289b994ff3eaa64a30cff15345424619fe2d4912a68a0ca6f3fe12a3109308a29dd524252ef307d5492ec18682d4ce798ff474b250c95190675a82cce53b3113a5ac34474aabfcb2988b52744de4a4beaaff508b55561a61232185422aa7586a5dfa9b086985fa4356a435520ef0d21a8cb1c7e9374356a435529b8e84dd0d4f8770794295cc7499f492a6213f25508b50c2549961a9b03298f25ac882ce5268784b2c8da0e7990d1744648d8690782a15221e642c34489960ce3b92e42a4de705848a320a4a93c1feaa4c60a610d61ad5e46555518cb2ab0d1ad26852322563a959314351979a5dfab9)
(k 9 15 0x22e1ac7d2ce4a41d113cd874507d598ff1567fa1479a752a86ce41867da752a12a9186b049385597259c8cf3444cb4291128acb54861a74618a9214faab4367212b2712ac360c3cbc97e5988727c7da4d969891224d2a2cc4c596599f424d0a955584fdac794e51d7f860d147f92a65a161a4750f28d0708595b2d1110521526f35cc248b843cbc93b0d171365ca126187eae4aaa6e2e7f1224395641cfd61d6cde2730f15e43d722630f4e586fd9181231b92a1b39097c25f62aa751726f142578dc75fe23b1b28b0f21a50ce432c475732f82a1a3eca14e4abcae4b091314361e4c498c3e3655c20ab94bcc4a195bf527291464ad198894531c50966aec64fb92857a74c72e60a4ec9b3ec6189b5a9f7111370718e5cb2c2767a31e625cc161e146a122242ae463849a644f64ef35cc141fd4230c51a1c4993e0ce9327cf34d9864acfb43cdcca26c1f4a14d99c29946fb7f8f33eca163c961232c5aa0aaaa6c26d122752a6b13630e9613c8535c640b5a5afccb439860b5a5bfc9296a9d4dcc4638cb7f8c7848b513a4bdfe614d8a5bfc43a74c761a8452c9e4753155498c14c228c932628c8c345eaa6b42ae5fb47))
(k 9 14 0x10a21ca56594709186fd0957ea64b91054488965972a9109262fd4a87ea947da4a86c2443dfb3144820f0f42cb4a089932e0b0913b87bf57261028d0530ae50a9c8a523cb94343c90f21f0530cc5fa5153118e7fa3a20b0f98b2c65a0e13151c763628c83c161eb9549c47ea0a46e4a415123f4a3868fd2367ea94a35f8fd49484a627da2484a723f5094e6764be670d658bf25a84cbc96a8b0723a4b6ab1b3f44ae0e43d077ec15729111b41c1c4c2cb1874521b394952208a4da8b173ec7fc9492b0c92cbd5216197c74479396593951c34196bf9d8fb97a72146fba3a57258483992e9ccbc8ba767f97e4353123a95a952597984c37ea841fa831fb0f4490f5c91d21eb911b8789930dfb313890f46c83cb428e1b391868b88d414c2fd4884768a9ca8c3fd2afd0ff96a36fb139838478f72322f4b7eb0c1fe61ce546236ff30dfb25508911fe48acc6191730d22952261f6917f83a92a89a3c91a1d86a160854a6c7eae4439863cc25de6a94d830bf48d9fb0f105a28610c2977ebcd733110d51841cf393d1426e0e49de67ec157227c871e63fd31839fb4b21a0f69f1078da8e63391e649507479254e4fb51c9d2a911867fa3215252c3cf38689f10d9c89f93a449b0d64794524e9186b0d2ac123a868f37d8a321a8d982fba2830ae4ff1823da5d2a0ee28c9363a443ed46871521828730a6e4a3048f08343d0ea35a8a3136304fd3d89b51a1ca594b20e30632a59ac89a3b2b9389b09b9cc1c9e8f61a86669d)))))))
(br 134
(br 82
(k 8 13 0xf309f3cd36851064f9e6a10bf2161e4ec4cd2e43ae4bf79a7431c9d90926f154ce2e9f2668a8b5196128765ac44ce2e8a91128494a7a854892714245d0b334553e24e94a2aa123621d0583a161e2932910942cf416243c250b33149464c226d1942a7a94cede6a71566583dced3e2853b32e1ef712f7b87f25c798791ee718ba9c899ee4b60a45d4e45d073fae50a1ac7f1ec8b917839e76309d9e69741e96899299784aa5f158b9177b9c542097a6cdf171e60df4b54d338bc248bbfc4f9ee3dc4f4df174bced96bb)
(k 9 15 0x8089b7b84057e911058b9ee9b5da3465a024edee0818ba4449d1726e670924e405338bbfd7623691122a1136848b2ccc93cf50148ced4e950a125a9b29e2a4ec9b7b851bfe02b520a7b8f74154e4a9013dc3baed7e154854448a9a42ee7688a46262543ee025dafdfe9d10122e45d2245d3e80bdc45d055caed1a32ca713e87bdc7f88dcb573015a8f720aa71eea109b40a46122f72ee231322651bfd3aab1222d4fa0bb4e96a911f57e424b51e64e96b3b4d91b3cc46cf3a2a1c8b9e646cf343c247d20a8c8654b976914a88c9fa7d202b58887fa5427d2b0908759913539f44054e3fc8cced2a91428488654d95543a542ad221bd36244f343ad41f4878abfd96b109ca6c4e67650a227d0a1446369d8854da7c5093b40a22bb898f32ec2c50a5f942b58489da5441d364aaedfe49d1b096c151a414379fe9aa353a2052abb2364d65ef35cb3c0faa72e4297137ba4f110f343a0a1a5465d9012ed732d0cf4591e3d8911ec8f18e9b899110f7357b8f740487a032311e5190f839e73543a853a24480a8c9d1154065a3de2242a6c8099e7ba856a0bb3b90e679ecf341c27d7649d9f7310e8b93927cf341d3a4e4f3808fb679170ef075dcb52ac3))
(br 126
(k 9 13 0x5da6ca72cc25abb7fa74a51fe529153dccf0c28aa9cd233cb115661a76a73b8f72947fac5967d09f13647aec917f8a723d863fcc35a8cf44451d9eff0c28a94ec33e94b190c35d8cf186bb0615891f3b3b89e9febb176a5109408bb465557fac596950ab8799630c913cd3a41515256c32d4a4a954e32c32e2a2d522ab30dee2768d9cc594ee9727688bcd9e33cc319e4ac84a3d568d196950d665a9576b9095a468752d33618c3172a514a971861566190f4504b7990e61d3d3b52ca54e29d4f11729d0f2b2acf313e55c4c4fbfc4acf34390f3cd8e44d4ec38a88ac3c91156444b5496129f0cb4395622e4ad57138c865a1c7b0614da7cab92a949aa6626e46a5b0dee2e43dc95848957fa7c7fa264d5eeab09f23d2ac325e2534f8b9337f87ba0e8bc9441c643fe5e5262f15b19292264a57f4914f1913e538ff5fc94e252d474ed6d28e9dc6451dff2590a9576a1)
(br 130
(k 8 12 0x2950903ce7b275289d3dd87194048488f28a9d61a5433d014684c987194e8cf30cab0a76199e5596493a266b1868f9eae42453a3dc9ea9c9d5289389b99a76321ee58d342c4a5a28b314efb23e133d0914fa752a4f429df65991e9d8089d1ee4e847cf50aa50f72ed1aab5ccec212bb4f99e5285d9cc9d23d8630cbb33e4a4ac61a742acc383aec83b3d7224aab33c8390767ae45c8c72ae83ae53a11e7d9dd2ac380cb47b8f327c8745d258481e68ba42975da9413283a2e8d8092b7baad72cb)
(br 90
(k 9 14 0xbf32c4ea5449d3a32d8e26ccb7f9f44f87d07d53a14cb5884acec4790ea14eccc44c58c246f3fd1106993afcfa4a8ff0ea7d1fe61a7542cf0c35091a19e8f31c32e56ab3e8c322230d4295c4c1f557274ebdc2acfa157114e91132d1a4d89b166479364aa34889429d1627d7f81d4fa4ea858701047a85865c88c9467d2329510e5f93e31e1245c93c64ada5707618fb7fa8488a5e83a3641d1120f651f67525e83a751647956b96782fd3a9f2ac4a97ecf10743946236bf2ad9eb92764d9117d95749e361fca35585fcec5fc6cfb67bfc10ea10cfab9e683a54e6172a3254c2c380cb45c8a6aacb11e6a53e8834ac26dfe6189b3ec0443c5fbce928089d0bf93d3656b9888559869b2fc7fc644d97f0102dbfd3e679869515619c8f678a317e51c06222ad018da5eb99687f92523c95cbd1b438b911643b1de6a527c3e843887639f61228c8b7f83ce568da1c95a3c79a2d72cf0873e9ee0a323e972d0f3439467d67843a8c3aa3d3ac3508439eeab0959f55631cb979c241f56280bfd9715)
(k 8 12 0xff07d8cb0c61ae44047d7f87d255862ec5d9ec8f28c5da031b4bc47946c35ccb426d867f85fbfc9592d19536c38087d97679a56cf2929ea56c35cc4421c7d526265253940499aedfe1ed1b4ac3daecf35c843946ff55890a664461e8729cc70566671943bcc8991399a1e63a3c1d69243d013ce324da8d86a109d8c92a5c92b43d2f46c4a972f33e8b90c79292f5ca165a4ac849fe9b1febf17e10f2d17f37aa83cd1abfa492d959234ac95a46f39eae6221e7211374be12899fc525e6c712f3ce42879133fcfe29ef363db4227492fcfe45c9f0ce3fafd768d12f4b97e878ff10f2b0f68d9e697d3c3ce12bf3fcb5423dc7989b8baec7b8f30de4fc5d774f18e2e65a4ad2f45ca322f339ec245dbfd96a5))))))
(br 127
(br 93
(k 8 13 0x14a4fc8456a32b144c1f54a5893ebf2324a5199da264c498c4e664cd258f85ca545297aa1142284cb52a2c1a492a12bd30d5a8f0571bd4a15a6f15d6244509465255e88d2f5869b05ea6d125097e2644cc644657a8fc252a9fa399c4588296357162574d84695c659bc8b5f91142452d2450a3f194f82c61b3347c34915508ad224b98fc84a48a12b6ab11125435622f51f2852b293fc5c5f8c6267056798644d4b5587f2ac3a93289b0d426585f132849868f2664ca5252e127f5ec1c0995ca6284a33058f8b92747d112ad888bf2242ae4222690a0acf4e85d12198d3d4ab92b4d22265f8bfa4a1a4a9090c3414a4e229f291f49922e42a55088926250a1b292648ca53170892561aa691b59c257a97)
(k 9 16 0x244ad0ee4892922e5ac450556aac2660a29317888cb2ac33a6d7a9f0ab4ba2e5abcc619324f9e6414638993bc0c979096f25cc328aaaa931788848af49f30c2accb4f92f178c89f13e90a5e66525030bf8c92a2ac47b0d4275063d2d0361ab45f88b5c8a5c35562e53231d86f394a7408f619565fa869223cbf8c8509ec286528ba6c50a2ccb1498888b1029b4eb0c32e0e0a09fd1a25e23210fe8fa36a344e92ab29220a7f94a32bd569191428c89d22662990cb5297a45d5a44844a34a5232bd438b30d2ad22e895197f494f82361a98a842aa9b50a64484a35688d1172651b2117aa350d2488a522fe624a4998ca741f58e8b93e4c57a263411425ed25328979c54519566597e196bf8c84aa1c4668f0325d2211f1964dd1e32711478ca628903b8b7314c93320b1f84a32954f88aaf48489b4c97e9522a456227d21229421d1a3ba56530d23ea38979d86b4457e16a8726ca3a2d9621c970d621d968f98435903a3a3e774ac65e612222b414d4fa8944412e5ec36665563f0917a26c88a067da3884cee3f1907725d566594730d2546536598254ef4109752bce1b2956ac42ac96afe32595634c54912a445735512a5f9cc5597f0325d22133311626188b86ca461c6422d2eb90d63dafc2c4ee2c496a22614550e14c9ba77091628b4ba6de612ea323c479332763ac252e7b26a26b1f82882a3d0d948b112247b0e22ab172414d24ed05162bd8c9352670526ab18490513b3497b0d25a8bc7e522c44fd478992da5b0c39a1b1788a6d5acf))
(br 97
(br 136
(k 8 14 0x9d16a338ee21f15438ab7b85dd16327d0fa3489d22ea52cc343e85dd14aa2744e932bd32854cc74ccc56b01080a1a4ae926912b52e0299328818c9190ca8cc354aa7043c0536454fe1dc3ba6d76122f710e469330108723c35a2d32cf5a90f3dccf0811e5e687a9c3f916bb528a329695a1c21e959fc8b25687329645390f45d2b43bcc458a72568781a444787d53aed3ab929691a5624491c044f8b543985ee31c418b22f63245656874e8692324a656a5539354ad130fb2f1ee95c5420d4ea55da845568e5567e9a9291f6a99195553da5c5cad9f613a509ec8fa5c7c3d91e2c68b2314a2e66b132b8794a42066a52ae42967b0936847eb329081279631923e588819ec243ed132da42794184d529a5c5cad88bcf529a5c7c81cbd2b0c7434c22d5354ec4e92ad)
(k 9 15 0x8f97a254b981cc4528775893112b59818456b29b5ec644c4a5cd60612a9996898a6d7b010a5538a55c88ca1a83af51f40c41cfb5ea0d2a48d03434426971f2061ce3efb5689d2f4a51944e90352ae4a591f589eead17a7b8ee955d856af481a5447d034951a2969b5e8a5af51f0d7034ac8e03292521f50d9a886cd5294087dca47db3c528a5568a55c8949dd2abb9689b26a52aec529094a94baca6a4ae525315a2b294ab484a529b3f884a32952b53e4a54f2f02056277a5a8e3e2ec4e8815dc6484a530d2b29ac0440935559095061a244919027ba6c436967da8e52ad0949948ca049d4d8949fc1ce52869dd762329f1ddf6955e94128291af42548315686a2b4153a940eabb3de122ed234ac5c8ce51d2e03351ee3dc955d84ca5441a954e52d2b48d0f2950c5c2ee2e21b2913595c04cf14a568774aaee5a1594a4ff171722c55a4d5294a8ea7720243e62949298ca9e3e1dc95b1cad090a3f353b89d43ae42c4ee274b143a6c949214a50d979638f9151d656a7818b14044be2f0d11f3b9012c62e63ab48090d3b98e955e9410c75e84394e9594d1c5c8879490121f2947c53c566212abb84cd420c52e2a84a433512b2953a9542f30b5294b1274bda5a062954e14aa714f030bb4e89d38af63226223e12565178c8f79490f4ad8f1f26222acf2ecb122e2ed1f4ceb29d8c8bb94af45393147d8e1775994c0d2a14b069a5b1e3f5913f4ceb28188f2c4bb5ec644e92b7d83997629cf7a5d663f290a5b3cbb3dd7a0eb3d52ca2a7aa58fc255a33c8ba0e3baec3f9ee2954e43c398fe3dab58e3bc7c4786b438775d8c721d9e14a9953c0d7305))
(br 103
(br 92
(k 8 14 0x952d48fc5c8a92abb03ed357613b909a5e6a50b54c8799cd152ed1a2a73b11f809e69915a8091b47de623f175da34ee132f34845a81ae9f2347d330181cd45d84d91e793dd5a3ec99a6c8fa652a22e84aac9b21242536ad2ec809e65f25a81a2c46d034351f9a8fb23e9b4aced1a1f73b0f74d91e3ed3147d761373b22de66952ca484a627d8fb569135d8bb1ec94a4223612410349ec774dcce3e465134c6070523e14abb3cc9bab47dd94d22ec4149b25df6ad3d90358c81d542054eb509b2629ea3286a2d4abb08f26d020fe9b52ab65f11)
(k 9 13 0x9512a48e3eb1132a49238fcd4496768f8bb4045da373b47d1a08146a32b11760ee8d80c7d2b290894692a18f2524a9d2563f050b127d4e4c8b17dc44415122b280ac4de20e6f08983c148093f239284bac5057d83998e9545420e63c0647254caf44a86956a1a0fb81a54ad242aba5a5d84d94e6979c36520794dd2409f3cc5e92ad8892f13641ac4638fb53c0c5692abd8c8bf194799f4a38b17993e26494a0d074a91b2ed7f032528285397ef38685fbccfa6913e25ebb3cc9f4daf662a51625291f2ae2e16a929329f11f40d1305988a507d8ba06b109b8baf41f69b4e92f6389f4794781c163213a9b0b526ca54f9770d0ea4c545a3919295767d28a275768926a90859ac90d4487d4b52f8c8691d4a525f172d692ad88c4c8296225d1f51956404b13cc80ca5250f344a02404ef3513d8fa4b054d8a72ac4f0898897e735a89b24a3ce1a6952879c3492a0a891179ac057a3ed1f25a79a941371f8baf445c812c4ee23c1853639c357b351f68f88d08d4daf64a4b4276a9a6e1abd9a90d2f54b2911e51cc77d88f25efb5e84fa949b25a9ea8a45c67a59ce3f0514a13e733a8b10e675aa88fa7c3296b2fa4c455b09))
(br 121
(k 9 14 0x2eca7254ab08fa0701236bb9aa0a8a87740cbb2064be52a74aa648a88cc55054e923564acc6c9d0fa814aac4254b14166651c80ab256512977d858cdd32bd0c729d5a50a1a14f3d21ab188856bec5d9622c50e6394f0d12e6390e4bd4ea19487d9334fb2c09f4accd2ebb13ea714e31d96b18c8bf28e9797ea112e1c47d659030facb5fa749495f5dc9f1f72f4baec5f8d228e3ea668731d96b121a1953e46c8ac352927c45906b1818bf22a7d34894cbc8aa7d42a798a945396a11f8ba24bb468c72669714f8194f45c3dccd968711f45d2f14265ccc466673b4baec1ad0e0fd165087d136812424c62a998531ae528b34a9d4a414a52545d93a7b04aca5432f222448bf4e9768d053c5519406064045dca5434f07da5d3a5d85292182cbd4f3b4cae4349324f53e28417ea1949a54a27ca725267196870ad889964c50d94856c44bda393c3e93d5555a204c74a8a58698434a1a88886a6d7a9758845e6a8d0a14aa6a992c458825c929b13e734aaf6022e50d4a4252b12acee53c3c2954f1b094a95425ecbc5297a444cb3e92d162cb09b99af61a13252afc9550c5d7709)
(k 9 14 0x2c66b013dc5095b1513efb1153dc54d13014393eb521a2ecf75095aa516a5d84fbee3e4351948def1309f8f9767b89f21c97aec21e7694a5ef75081ee5ef756c242ee328085dc348faac25dee5dc66262531f23e514ab156a17bd2439956156897b8a52557629b1f58c64267355889b22439a4453d3b0ef4b9aab50f7b87f1cc771354d94a6f5dc34948b30af3729650aac21e970d9ac061317065c654a4662632d2522445c9f8f91765a544f91f8bab612263291314d903488cb52c653a2767b0cb4aa1d8e09f4ec642744e98eb12ee331309d2c5361628aa8e87a6cbb3d933454b14388f2753f3113e0c79793f257b887464c75889f233175dc257a4a50913e4889f32c6495a8e8793e2ec4392229d3e5da8f3128e5d97b198990f45c4d96a51c98ced7b1f84a24466262cc5e87b94f4b0ea449ccdb1f84ab45a87f469221a44ca128ba357656ae55705))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [] [106, 104] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
