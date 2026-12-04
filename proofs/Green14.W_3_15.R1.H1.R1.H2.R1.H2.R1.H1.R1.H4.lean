import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR112 : Nat := 0x2000000000000000000000000011000000000000000000000000000
def rootB112 : Nat := 0x2e820000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([101, 113, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 119
(br 93
(br 86
(br 95
(br 141
(k 7 10 0xb33e45cc993d9f2ff0b3809fecf1564359e77166505092665e2824d5f2ab28c937f89291a730b52ca8c931224c926b367c9c2b8a32ccde234b30e637a8d9e50490c74868f15064a96be4cf03c6767f2387d2bacd27170993d83da2e660eeab292338f63e4de7fa3546474e52133521285cfc86b3c86a5a50e6a92be526e7)
(br 151
(k 7 11 0x25c488ed2670d1dab94b9ec3fd1613f78a2cb34881d6b30d3944ce1b353b43dbfd2eb111784a02888ed2127cb14e59491d3b57224284982ed212968c6c522289b95fe28c2447362bed1313f3d9823fd2e67cce1a8d0f626b2d368c65989739d162268b21a637f89725a7f21a929ec7f8f64fe268b2228698de299)
(br 161
(k 8 15 0x25c495e2990e5435827ca34419322b288a5cf70b1f225af185872a36122e4f18890b86b9c25c859ec729da8d948f54457220c999f696a5c4ba5a73897939ee1acf22e25b1325a4b4e79fc2c7384298b214d49db952e598737cc26524842d490a8a8b8ea5b0b0679647789a16f55c899a5a9fc4d0f25290a3a5045996c2c7aa4a2c63b177890f4cc7dc9c90a5a998fb4b64f7122e7d9334b6174519eed86a4c07b45a9c51e42969de2639c9f9de164b4c1075c952da39dc90a3a928579aa8ea787839a3472a24832143b692629646d0c14268e739de4eab)
(k 8 12 0x4cd2ecf11251aac49c99a4eff86a342ae261daab879191559087b96c4dfe0ed558f7131fe3fd6225d9f3386d5c3d8f93047b0f6b348917166e71ec8bbc53210948943290969d5461ed330d6784fccf998e784a1f291334fdf6878b33e493b3eaa4ecf942e5b0d10f44cf9a39ce3e62ef14980ef5386c9c43d095098b2b09328e4efb28e51c2c538fb27ea13bc4d57250929330d33e4e133277f887a5b177d87f9e27b1fe4c9563dd4c1fee73da4e5611d1472d9fb9c559265992551d1e163fc12f2d7f9ec4d53b4b9661f6b93c67e931fe5c8939ee1acf0539ecb245925214e53baae2711))))
(br 102
(br 120
(k 8 11 0x11d0e71f26f3feaa7508b3ad1459c9439e1a4850d1fef9aa91d5a94792a6446616879474747f9f72d899498b87cd1c3bc2c86a3ae716317a18b545c36a1a7cb9e360eb87d1c75c5ce792a4c8ba168c9432264222efb236ff28645d662c32f50cef0b968a0c5d0f92a9489889a373d236899332c9338fcb5fe24343464a68939f9d7258792d2433f12f4b497a2ce24ee431324aeb11d9f9f31b868474e33f23a97bac8c8b58ed3606b7)
(br 115
(k 6 9 0x40d0922e84be50b216ad90367833e6afb8c8476932519f358493523f2d7cc6c4b51b8495551535236a58cbfc264cf97a164a52f33e062dc934d45b92685cfc2665af914649b3e370d)
(k 8 12 0x9492f7fc2446d4b010ee3793267c341a61285879c251e19e4cd6f2f86889ce489cbc84bcdfe9726a2148b23d6222c8da4a6f498af1dc3ba2c8d9bd4a434a6c2cff10b92a12cf29ab74185ba6b0d25e96a161168bcb626ff4bc645b885c944bbcc7c9094bade5222e92a4c8ea4296a4ab786852c5e370f11e514ff19e59c6c3291d36a84465fe1f2778d9a52646c4b5f2ff4c8eb1328f23a67c6c848971b63225e42ff12d4cbe56eb5126678f31094668e4b62ecf1f21f2f3938b33e62e93478809f2f31f3178d853a944f64e18e5e9733c4bd4a678cf2a69746d27190da1b54b011622d53245d2612e4ccb65e8dbe5fe237173fc92a6a96a167fa6425e8626c8f26431a5e5e8db3c8b893a5af942e861454b6b3178da4e1afb)))
(br 88
(br 115
(k 6 9 0xfb28659c242ce5297859ca6868db941961214232c25f2464499941fd9e7ca86363e485b3d5678c9449dca8492725267c0e5e49d0b9295913b50e4a2466af91464db3e370d)
(br 120
(k 6 11 0x10baa9945b9d41594b9ee5e5b92f45a370d11d2168bca48b96f21a186f1dcb745e36f510f02a8da7f1de7f132ae8e0de3ed1b49acc4191337926a58b889cfca53e56f25)
(br 125
(k 7 12 0x24af311959a3c7f8e5495e6164b347c9c72a4a4bd1b8699e11b59cd45998267c94e547c5c2942ad424251b32be437956c133e4a305da24292b04a572845a128dbe48bb0447936cf869dc1ff2176867a168ba6b4314d42a6a1d47fb048baacbe1a25297c2497c343790645c85ca97)
(k 8 14 0x23a7aa3e063d5fe84c9c8490342d131b67e40d827710b40e4240e3a50e12970ed3d50d4599e434ed3d51e13f869dc8d0772dcfa9b0fa1b4de9321a8b1da379168f50903434ff19e49d8275a3d060bd47c9c85a0689889b068e4fcc1939dd5640d0b3fc9990b76cfc8bb047fa1a436663fc52a4e068b0ff4365e79c252f1911950e124d45588b479e623d6e23e6b1908f2acb7a192725cb779d551b8e8c126aab2e48ed545351e798b78dc65da27e60ca45bc6c1de7e2268f60aae4a0ee4b89760aac79897242f345ae479a2e5bc6dea46c75a4a25c77a1a36ab1d71713621525849168dade1b0f))))
(br 81
(br 115
(k 7 11 0x4d53d1cb192931d2172524af907785a361f31d0ef2593aac0fa7dc65ca50cab8eae48591d49636f125e20e4e19f2f49e064b525858a11f28d1357c9dc7c9be370d02cc2d1b1f2fb9691b445ca4be1aff)
(br 85
(k 7 11 0x11d2870b24260929848697285f96c4c2875f8990b44e7e2870b25290a4a4965b1315f4490b1bab8928d28ec4c968eb92c2e8e77081a1343212a11da92c36924b5418e90943486a5c5a8f99292584d247d909a09119692ec52c8593152d0d28f11e2fa5d7a305090f6494a1a09f34925a42682c5474ef27)
(k 8 12 0x45c8f3fc6f0adbe4de931fe4264e23e2ecf0932362e45d134cdfe33c859bd1e45ca55ca5c4786f8d85918ceb3e5fe1178d9fef912d3e9214b5fe974989390b96a3c23c47a36971b24e4b89723c8396bfd9eb501f4d2cf4987522e899dc47b3d4246cff1137fa366f29c3ac7fb3cb25ea3d1a3fc45d2759b3d0645c9aa172f0de67a3c85a2e1f54ab90b224cbe50885cfcea41bfd2f190c60491d65e97119728ea92b0492a5af9378971727f9226f5291b18d0b11ef30c13e4de4351746d3331bfd1a1d67c8f93ad1f171fe2e68e3e51e67086c9d337c9dc42d727fa5d26fb2267a86f8e852c5e4a226ff1f63b897ccd2f0b0c57586f5e8eb4986f52c5e5a0f9339bc4694a498b337c5e36f1)))
(br 137
(br 46
(br 120
(k 7 10 0xff4bd2e22c715b845a2f4908b5bcf61ac50b3338ee42c96bfd2e4747b276975b84994a771564b6168ba5c96a528eade862de36f50f61ea770a9aaef98b93f2aef9a39fd261dd5625e3d9ea90cfceb3e56f25)
(k 8 14 0x23c3fd2e8d0f547b3c117214baac7cadc8d9727f8f346cff4c8b31da8f1f27725d2613d7fc84f55b91b4d4ed2371d49422582f555d0426acf868ff23dea2168f234931fe5c8f542d1ecf11eb75a8f31eacf116509dc9296a2ae6d22deab75591d0b3729615ac442ad6b092a697867a2e7f8f71119e4ccbdcb0d1291565c91f3b2af0b2de8fbfe721412bc2c9ab3c94ade8623eab11f5bc623fc7b208868f79bd52f2d28e3b90d4b8ed4749ac349c8ed60a36f514a51dd7255591d49492c345592d868f98dbd56e49490a931d11d5bc6c8eae492ca5e70f1ca1f3619a888d865a242490a5468ff97a2c3ccff62be67a4a53d2168da5ee52367c9595a65f3586859a3c2b94e42d1e99236a528e54d4742c93a8eb3478eb3e4ee931064992d51d1ecf10b529d667aae4afb))
(br 32
(br 75
(k 7 11 0x129242ab242ff242f10932de1e1d45bad5e31d25e879112dd2f1265ba2297a2de30d05bd063a1e2a0d0ca0bce4222e521e2931e294adca0bfe72f515614b2928679c85f6e51562f4f633cea2ad2f156f3378f13d494a3a85d0c7a956f349885bc4f5528993cccf10d62a4c38aac4ca12459ec17b0b479e21ee1a758881f4691d6aab0c448892f869c455c458eb5529e7b889e7210759c94179bd5ff2d)
(k 8 12 0x1e62665efb14aa11e6ab116f114b4fdf6879e28f12655859bccab47897cb59f270f3172b525e294ff79bec49bc4fe29624ccf96ad496bec5ebc51f1708f7a9fe3fc599d67ca4c47b3d6a3fc85a949692176885a3e4a9308f92b3df61ea51e4a1be3b3f3acf924aa57899c242ff0def37d96a78872a245e9ca7aa3c328e28b55a9c22e427a8eb3e44191e45d2d6a15694a371d2a725236f5125a9c361e23c8323a7a86792a2492a3a868a57aa2de2b7))
(k 8 13 0x2ad434bc55bcc3e4c17a849becf159a3c1f7473d5266799c2530f799113cc3e64a768a53d6835f558f30f34961e2e4f1436429310d3ed1250d423d51e2d4e522d1aaba39dc485f61d72d788933b833a86836791f171f25290f798c121a7cd64eb23c2248322ce34321222e42f355a9c3b5561563dcb5fe2e47abc4a9aac5a9f6cf127171ca46494cb43a91f47d05eaff9c9092beab45c3d65acfa18afaad1717286b3c1ee5a1edca19c7b90bfe2225a2b932ff21acf0f1389ee5e23a94c3c94c241cb4352c7dcfd565051d395723953f7fc843d51e484f57f846ad4446871d55cb5e6970de5096a224911f28b558b523a4465ac54b844936529bcb50c578a1a970c5448a545aae42224475259f9253b63656e5aa111eb524222e52075a0ca65a970e23b6365052996aadeab7)))
(br 144
(br 46
(k 8 13 0x46cf316f433fc3b9434bc2c7ac0c3fdf2598b927a56e3eff4b820d9e8d14e5ba2c859724ccf37fa5e96b5045d671b2e4ff498f321285a3e869dc86add56173170ab2e6930b0f38fbfc7fa164ce5f0d4bcb424c468a0d6d4349c5cb78d849ad446926f55c82264a7ad0c3ce4a4b4c17ac7c8da065048da1b155651cab2de1b0f0a2b958a50c94b3cab3fca0a9f1b0e5a091a7cbce7a07f50d32529271b24eab9290b11b2f86bec598935781bd12a51fe9928e93338a52647aa863e64a938b8ab12f42d1744a948590b40ceba38eb8ba4cee2d4c525f0d3d52e11da1c3c7aa7aff23a97c343169a75c0d6ef1)
(k 8 12 0x434ff21b0f0ff4c8a1c5d26fb19e33d722dc49b3dfeb50c22066f448ff4c881a1f471d67cc5d2650c86ccc45c0d6ef1081a1f474988da0686c64fb67903267477f91b1f3330a53e52667d0e2e29257c5c879f677172a779a347d867bee863c50d999094bccf1e2b781878a5b3323278c0dfe45ca4c3c3951afb21e11b0f7a9cab912f45e327da5aff79a5c4ad6e8d884cacfb12e112eb5bc3c116995bc6e8616ea18f74d141a1c245392ec116f1b81887a365907387d0cfb12e46c7de6ab))
(k 8 15 0x2dc859e68f14a72879cd4e54790b5c9fe26b3386a5c8089784a4a42459c6cff4c88f3fd1b5b87ca345b9668b0f94691b3fd0b3cc85acd3246d6e8f2165c9fe9796823eff3f9352032d1e6a9c951e9914584a227c88f96a34495f223e12b7a5ad429a0640d1e1bcee475253fd031170d5b91d4352ef10ff868f95a90d6290929b0112f0d729254344bbb5322447c9668f206599e62b8c6975e80caf3459dc222637f8e6a71e6534c697528469fc2ce2e8f0a631a1a9767bec264a725d43319012370923eff06584a0247dfe63999094445ca7e67c741ec8b1ca97b487f1ed9f0d818424f93fc6cb97984bc3566e7)))))))
(br 121
(br 98
(br 102
(k 7 11 0x265ff150c737c04224a5639ff09040a7d66132ff11a8f22e1f48193a7c27d02b78a8a596f1b194b0a3df2b5142112b711a42542778d849a84a563c3c4954a8483bc6df2fb09998949142c744846a8492a949f18e998a88908d8da7c8aa948da65f2e7)
(br 81
(k 6 11 0x23cff112c708905f44b1c849de36112c78991544d099390949463a665aab07d234b39e8599f3274b5eab5046be67a13f0945c445fe674493349c50c6c93aaceefb)
(br 137
(k 7 10 0xb73fcc711a234f97d992a525a8e92d16f1d12d474fe41a7863c751221f1d08b63cb5eaa1109648469ff3d7d83790c3f91e5323a8b3d61ea726a8aa5a8e9154d5252831d18e22d6f2da787cc9c2053246916a70f23e50229516b79e86d2f4969fc9ea4a5065a5052d8eadc8e91da087196b1d12505354a51d18e5bcb5eaab)
(k 8 12 0x26427aa584b24528a13b852c254efb1014554a4c90140c94c554ee722e638de1bd615a837c25923e4b0c05ce46c1fe9f9394f097d849e2a9f2642962e8884cacc8ba9612c90f9529274f9094454efb1327c91b8a92d4fd1b88b9c132b78d8505f31511b0993aae7a6b11792846ad446b9e2a4fd2745e5a21226a99296032d32892a527d0af29e2a8d22a92af4809272de132da7896c2498c546391e55c951245443d1b49d5652d3493a5229e628d1278aa168bcb5ea0b34cad44d602c910993a2e3b94efb22a80b9e5e45d034745055673c547382368ae78abe4236b325ea5648a5252f97d91b1f32755c267a79))))
(br 92
(k 8 12 0x13349d1711ac703cccd1aa70fa9708d1f4f258c3c29a794f8aea9b193e86d4cc90a6c4bd273592f534f3194684b881479b446d3e7d27e8d86b45a367a2269ea1f1513e73acc26d3d9f849c4d16978ead4938da539134588b468b1116529b45888ad051790a363214a6d22622d631d11d5062658837d051790a361e14a4f9b53d0975584ba147949c744f5134862a242a75291310a2e8ff38c852e8d5abd40ff9ea9ab539cfb9086d8a8529b48a90211599a8d264bd5d4f54a7d8c8930ba42a16ab0a381a271925e2d47d9e8a385b9e3ae514242c7ac4c588c189c551a44ca5a27154456a2c40fac194c4e1e45d0f0c187a3713445f60a525df72f025e9715459ca8dc4c4d62a1cb3112faec54e28885754b2fa69e4408815288f1dcea2eaa5454e53ea8c273154694d52ac632ed)
(br 80
(br 102
(k 7 10 0x11314aaac3c8dc94aa84d662e7819250ed3bc6cc787c748e8c793935949294d62614ac70739ee6b1b0a596bfe9214a31d666524e4fdce7b92c2496a4a47dfe29497a17254758f011feb088ba4f1b08d32a02ff13146932c79694f26c44a9e4b91ec78788d8712658f3112940c95cf15)
(br 118
(k 8 13 0x42c85c9492d3cf511b10aff4f92d3d96f19206466128a88cbee528d91506d294973cc65ff2f07ba4a3a12c494c83b9eb3f46eda0ef3f5b91b137552aaac8ee4dc945b8b61ece285c64a0aba9abd4f249496a2b6126a929dc949293fe82f52e8570ef1b0aeff2aab08a5a4a048a89336a3c52aac23cf59390f49d093954e4a5314fcee7b08a46e3ab720c4c3d966408b74d8fb2acee5042a4b389cb5ea214752367f98c4ba04b38ca8c8a83bcfc81cc436c9d56494558e57dcc6364c44ba6293c65feb1)
(k 8 12 0x1f458d348d13146cfa46b9c45c670bac725e5e2cc4cc2e272d2164b55d10b4b12f4d1e65e1ec8d296a3c2e262347d58c641b62a27f2524b4d1f249e0249e325bcb439d361bd0f146b7a7c76365344bca38092f44ca38ccb5feb51257387928d13968a4a4a7d848a34b425f4951b9e3a2351b31c4b54aa59e4979174ed1a8e885cb51d3c92f1570b1ed1d20c4c2dc99a16c73e8a731d1aa38cb94176163d92d4c92d5588ea1496a3ab518e7f9f4968a78ca35462d45ac74465168d2ba7d588c71f494a3427ec745e161fe7da094145d1b2d10f4b5560b73ecb45bc3d8e8dc7626f5)))
(br 89
(k 8 12 0x11240af4162655157b190fa2c4ca16325465ca4248bcb484a02395258cc9c096794492f40d143786718c4f526519be4f1b5e909203451268bc6d9afb25a1e64aa29174d452cf5258d91306548c648c8fb929f5da4bd1914a49e36639f4227114790b63a25ca25b0b4f43b6528d8a0cb58f137a90914b0166b2406f97d3d276381f5324654ac7729195eb9c334175ce97a3b3d808a38c82067b010f3190baf525e174cd24e79808798c84f9e5eb614793d464f545c9e88c94b8aa053e14b80cf4f513f1947c9e36b5)
(br 83
(k 8 13 0x1927d1823048c9128d64b944f5ce14d33a347fa527d8c88d1cf3d0c97f8ff9e9f431cfb1972827cf297c65daa511d21f150979cf0972a2b3d448fb39c448893caac44b264a324649634267a6b28e022048d25c639ff2f0849050b1312e1ec3ea5d0a0c799c54e546a8c4c4fb448fa31c44d14ff228979cc7f9f69a3048d07b3ece689389e632bd17a3e94a7c87d10226d1a3ea5ca58c8a53e47f91658ca59c4d613352d03095188d27aa09f4f31580ad48984851aa58c84f9e499a2c55a5ca53e56a06ba5c5c93c4d9244c262a53cb1e1ef5)
(k 8 14 0xb13244951947ad50f11958bec2c68e2028ca947fa371507aa33153e51f475a84fe263c99b4764852c951928c9fc4ccd7d99c648f519b2987876ca5f67713f7f889a3e9fa3c478fb1b378891ca7ab059249458bd452ca61eb727e2d63e2d515978cd20244af438ad65a16b1f4bc7d8bd8c88f9f6cd80a068a29476c6458992f5949332662363f3d0b73e96a5292d1bc5746c84ab85ad056e2bc4c3b54a1f5015a9014657b2f232b17fa5c296324bc92a96022c4cd949093ec5e915668e5454fb311ca14aa32c57b190fb2be7d9fc9636e7))))))
(br 91
(br 98
(br 137
(k 7 12 0x44c447fa1a710e2a10bd8a8449ff1b9ea3a4ed1107188c24ff96aac3e5563e63645488cb5feb5094d4e1a273532530d7c824df34f23692a263b0f096a5c25c7b38a444b54a8ba784bad429ce2919e8a4c352d05dbac8486a5a71444518f955c9512f1089968489331117b099e8ab4a51b8e8a126497a229ea5c928554ca261ac925a1e3211172923b2da18f123a96d4e7222c7cad636f5)
(br 102
(k 7 11 0x10d14d99bfc5293225a7ca6494a94af419434cc75d4d2f0f2063ac6d3e4455f281a990140e8a4550f14623d32f98d93d12f2d7fad426656878998d88dc55fe8688943495a7b1581b9c7f8893ae1e23692a461a1132143606f1)
(k 8 13 0x14d4948abfc9994d9591b4ad1792be451636969293e64b09117a1a66125488eb4c94c4948a89a9c348b82255709222ff9585a94a4cb9cab8d92b45c9988b266370d0ab958c92d44fe56aba18ab8dc242648f24e36ff10d475cf033ccf43e4c939e5639c84a5c7896a43509649ce73a98e73ae861f27fad4449fe86bc4758a5c3512c91157fa02e70894f4d64551d1619ebfc96c0509434a6979984bc750d3c428499252a78e89986898c7453c34f2e781cbca29fe3fc55c26362527fa95061562ac7d0be7ca64b5adc6c4c96a424ff3ecad262247728a94cac64a1e294997385aa4c9955c6e8627af118f091ca4ac899694d9ebfc2665a78c36665255527ab9aaae72770f14af181c84429121154f666ff22a7ca971b5a917029a5c832d5ff331325a88955c6e5a113174cd031221750d44c6de2a3)))
(br 80
(k 8 15 0x10f44e4a31cf197d7497a264951b12e4dcbec72d1197f87d588ff4046d5750397d349791b3e92b4669a1e35d2568d91b84a1f4d9288aa32ff11f4ae9a92a36f91fea31ff1308f84a02899018d91326d197fcbe5a3c51b0f98da8c8c880a06e7a294939e3678cbc409e28dc4e3ab508524e36264b52827d8191d16a4b4fb1b5193906386d78ce63a4664b3f23b1b22e4c96a3fc8ba535318f1d18f413ecb626f508ccce1a2631d4cd1712d3ea3b1b51892c356239d192367d18e8d91b96c048aa5aff22a8ec0c2665a40dce4ce330d97b948d88dc65fe4ce1a40c7aa3286c6d4640c10a8accd2587c34ff10d8c90d4961f1b589190a6c6e330d21a25a7328e32ff193039791b4352510a5a8a4a4b0f4b5193690d3b9c421b3f4252d3aa4a42b249f9259688ecb5298dbd626ed)
(br 83
(k 8 11 0x2ac44d927d19244c7ab2424b1387a1582ed2324050d0fac173886b0592e50eb192c123d022270f146e725e519153062719428c9085559931314521287c94879cf15399e512bd1033c8ff8983e9da92ca61e2073d1ea76c84929da7ac4d563fc92af48a909404ff99915486073d739e2a510f758a53ae3228c3c9033d1d71d80889a15ea204a53ac889032029eccd138a9eaff3ead410a895e8ff528a50eb92a524c525869e61e425033fca1c35ce2064364a89648eb2644364a8924aa578822dfe3ad1e790ff51602851f56acd)
(br 90
(k 7 11 0x75c24818243318dbb52d7f9031137fc546d1fe9708f8ea5e7fbace31908597946474f223c43d0b1b66c047fa0623e26264858dbd480a1219a58c3d2f75a06899013d47a9b47aa963646d3348513242e5098a7b111538cd34f213e264cd472d2428d93989bd5fe7d)
(k 8 12 0x232878c143d620c192c4d927d10d87860c3d62264678f5609f49093189a1592ed21a758434ff40cfac96088dc3562e523243e021e264ccc4750f99c6e1a40423b0f75c364a22a32c6438c3478c956245473a1f251ce789924764a0eaf13265f0d4cb3480875868cd39cc99290125f0d2030912f3ad9273c9502434cd0ed4bc64e72028990966b250a232879933312f4b91b73c2466953738cd4359325448c10c14650f99a0689a5c212cd28e3633606e712b46ea63fd0d9992521626435094959ac93eaf4609da9288fa632d2f446d0373931495e2cd448e712f3c9472d146bd14d87b36022064bd11898a9c4cb141c6458a430f1fe494a38d898a7b1581b9cfa2269743c36bc5eaa5)))))
(br 96
(br 98
(br 115
(k 6 11 0x3fd4b1522b5d22215d95a0699c852f21699afe2a8d25e4ac53e22fb266ff908ab2164cdfe9f0ab888637fa657f2d0b1c6e222352b099a3503177c915446073d)
(k 8 15 0x242978f55187a9ee26ff086acca53c8a5898ff51c2c9088aa42978593f0f14621b63146eb3185846f28e5a1be1a9785831a5ca713218d1aa37f84b89749d1b2f21a43444bfd1aa34fbec7f822f3331bfd464b51b21618c7d9be2f0d1333188bccd46ff4c888a344551a96a0411a778b88aa1288a352d93c6c468424e28d2043ed468996bfca490a46c1bc9921489206660e72f7dc9ed222481968911cd1b0d4fafc3ecf23d515a092521689d04fb36884d04fb9e84cc9c89a9c09729e6b5389827e8f43133535fc3c2868594a4efb868991f23fc89a2e2b4128e2fc7793c243b8a1ca51f4b851bfe4efb4685fc2c3c97e8989f3fd472721a88a127710ba1946204a514a7fa228d89a5e5aab))
(br 122
(k 7 10 0x999133e90b5ca944f96225ca72e54b1923627e1a12113f433ca95730f0869e452c4d16768ff43c296430314b1353aac8685725e169e812e99968f6b329e26c90ea3fc7fa174d1feed2429aa162c47fa1e8ca7e6645e370d4291742d1b26651a9a8dbfcfabf)
(br 114
(k 8 12 0xe714e73bec4bd923ecc94d8a35fbfc8ba1611751cb5fe12d7fcc62a08b1f57e20689b254eff88a240fa9b649ce0bd53c5d0b7dc94738a723ca38b8a72a68da7ca59788129467c4c3ea8e0651c51a5c4f89f5eace17192168197e465f6768fb1197dafcda46422e859e43ea5e4214e4bcbe32fb206858ff42e42e75288cc0c96c2c4b642fb11342d4aed55ae4468ab28e8d8c84b87b539f48d6484fd1c5c94f2f25e4bd2f0b14f1724251a5eff7d845cff44a7c3d9f444d564fa1446d36558fb45d123ea357f0d)
(k 8 12 0x29c7f90b089a5e32ff4d9f444d337fa162167d2172d4b8a75592144e1eb90fb588fb338ee0fb8687d8cbfd2e42c42d2f1912585a1227c4fc5e1ac909f4be323284b9961a45c489129f92bec27e4a244818c912e7598739131510a4492f328e70e73ecbcff8ac64649f628dce44d57250f612ec90cafb9793315555c4c26df72f4284fd2d134bd130d53af44a51b7d890a2a9b22abf7f8c92acbf09b29d0a26d7a42ccf3ebee4a0cf1ecfa46c4c25d3653d2c1367d92858c945994f2f32890a5ea742bec54e261e5334dc3c4f8ab3292f46825e5e9b0da59a64a722a46a8cfabf8689f1f444d0342d56878a344d2f07995c45f6a51369e84dbee5e19efb42c52a2aab21667a6e2644d0f4450d21b155fa3572ed))))
(br 81
(br 141
(br 115
(k 7 12 0x7d8fb0d1f6928f94561a22a86c9cff4cb342a52533cfab503ea94bd1f6cd8c88923a2a4bd8a9ca669f6622d4bd0faa59282649137b3437af61a9b0b596a3a86ae41f2bf8e88ca3492a931d25f0d7288549492a244d5258486f86b3c4d63286c559aa1)
(br 99
(k 6 9 0x678674c8cd3d4de08537b34499f47f8cf37a3632a10de4692512d475123bd058aab216234afb1556142e50991f4f6c514262b35febf)
(k 8 11 0xf51ff1911c4d90b59885ace322cde2167193d49b509bc404f94f85ac059e2d48d11aa122a4f5317287b7a9f4264f6c57fafc3787ca7d7e18a52c94ed2d55677040696b35a9011330d5f876a845e93e3bb15562d4a11728c9426f1667c98afb18a21acd26ac54fafe5e2034b1031925a8ca84849323e466a7a2ce5a8ec056abf6794d1ea50a642859a7ad24558a4a7a9f5f93d7db15ff270b3448ee235ea314b31673d1f27716623e96f55a8c50fe2ccdf4f1f27719a58d4f3fd8a8911252966f5788b90499dd8af919a56cf962a2431acdf611a6f0e635a7c38a4c7f83ba7c936291513f5b66a242856a24d8a4050d3159af903ead53eb30929c4a126292a7a7d5a8509bc7fa1b2d24af166b3d7f17)))
(br 151
(br 115
(k 7 10 0x33543090a14098e5cc044f62aff1ca8a8a12e63a284b3868ff334b32e67a3b8cd1727fb951233486cfc7927a80a1b094dc0c404a140859af652395722e4bd13f8cb34e57f89b13f4b4c69913625d66bd0e67fb961afb)
(br 125
(k 7 11 0x6697a5298b2729c4650db5a5c969cb1712e12e9b284b36698a2e4b37294b0b0f10faff5a8b516a5ed150d5988b92eb50b54bbb44ba2ee55c8b93c44ba4f0d24e3947cc252eff62a7c78a1a5c896c9c72bae2e435090899399c4b50939450c9c5c94262a033fb9a5c395123150d7ca9dfe63)
(br 95
(k 7 12 0x12931c638b5335030106f8a8629da9712f154f9093d91706366a5d9f0d142628aad361a234cd0979688d266ab0d141468f73d8abfc16a812e6024b4e53345a93284b15feeb10d67833a66ff3c4509ca4b50966a04b93dc4c3fd425c8ff13faa88bc352596a0486bc59a12eb922af12624bbfd6a12eff3c58a2e41ed32cd0de1bc7b4cb158f0b)
(k 8 13 0x4044c89b5ec347284dc2d4ab921a8590b44c337fb143e99a768cd22e394c54bc342252eff216c74c88f31c63a6d1aa11d685880acc3bac2a140885d1450a0262d851e42c81a169f5c8c518a538a113ec54bd3c5c9154458a89cf45390920250cb4634ba6dfeb518e284c72e60219ea111742a5e1a047ad497678f68111a52b1cff898812e42862e4bc242d4cd4bbfdd61fe2d4e54799c379dcc71da39652285fe334e50faed638e53b5724cd174b4e586a5e17192260fa5a91762a5c6f758cd3160618b0bb18bd10ba68593e489cf48b94e37c351a4351345d0b5eb14f242c92a84bd1253e972a51137f96185b165af1))))
(br 146
(k 8 12 0xe710933d7e8c909738ab17e679570125b0d7587cc3486b9df7270588b52f53eb303ea7de2a517af9b184091e86acc86be64e0c51e696f109f09f78d8e8e27e96fb75c5c34844bc4a12fdf21f2938b8b129486afc86a5a8c9daa111eb56787a9daa131557132322047da3e8e232969bcab0f9478f93ad021f2fb17b2d86889294a0a5aeb55d1cee3d4bf504fb1d7191191063ba8433ec6bf408b52f4c547cb62e0a117ab3a7a04ab112395427310286a6dce07d334df1918aab0cd16649956c5a3afc598a54db9d8f0b)
(br 136
(k 7 11 0x216bd0e785ad43edfec50b575c9c868c57dc5c262e77284b967195e898a25192e54a33c8ba4e8ec04938ff989f48eae56a0f64fd4b85afcf12428bbed8a492322067fad64e18a8ea4cab1fe7b898e52f4768fb96a944c92d7db16165f0e72fdfe395123b47f99e1ff2d3ead459af6322f61a23a42e5ab5096c2d7e7dbb57212d8b8a7cb5ff131e296c2c7fa162b72d8bbed8a75)
(k 8 12 0x39d1918b470ffa78b5126c5a3c4c80a3233542629d7171fe7d9ce1da7d18e8d8cccc39dfe464fb938f94045159a76bec7d9d7198b898c546696a62c84a79eb1d1ea5e9da66c6617631f61cf1d17b198185a98aab16acf2327abfe262d4e73b42e5cf1d3d48ec66173f1f619a5a98afb8b85ab3d1719a5a85aa5cc77abfe262e445e32bd0754d942cd0ff4d8ff55d1751e32b522e3bb1450e822e4ff5a9daf585cb47f8508ff99b9c73c748ea66a3c66061f74733c16b2d7abfe261f64b51d7391d5aae415697a78b53bb14264b596bd41eb1396a3aa107d5c94752d431985850bfd011d6fb08d508eb5cc662ee5)))))
(br 136
(br 95
(k 7 11 0xf70d2e48688d22449d3b4fd4b869f45361a236028554b9425d1a50d3e476023e8935c8f112d7fa37014cad45588dd4c399564563646e1b434f9432cd1313e7d1274fc943fe4e63c245790989a9cf612e42cf631d0c85a0c5aa4c034cb58e891ed57130679683acb61a4b58e45cc78dacd32c5)
(br 137
(k 7 11 0x53af455ad4649f61268f5a853af424d1eb51da3da9632204395925aa3cf1929f41563dcd455c957a32452c65ca890539124b536996484bacc3d9f678a9d7b0d05592ea576842e5a33e3a8f5aae44fce5295fe2d4a5071298ce974983fd2e4a50d3fd4ec912553bc4f64c44c94e7b08b53932a510a3888b4b4f62127b9ea5c9692e0d32d63a2556c5)
(br 144
(k 7 11 0x1e289528715ac94112e54cc343c9e24756ab914e25c895593e25c538ab27a929654a44b24638973ea4a53bc49fa5a4ad03459035390b92b9cf625b0d3fc63c6c4990d818c759904869fe8dcf52b10d648ab3fcc796a2532c5)
(k 8 13 0x2d485b1c5296a86932e70eb29a862d44faf51e11a76a949daf4f6a708f5a90b76ae41f6165284fa3d6a0b58ca7c7b5eacc8193b206ab18aff5389f234236c56496a998b8b32363da948190346d32c5738256819ed4ebd1ce2e4a7166e73da94598ff1f67fa07470eb4f9fea708ca7d671747ad4f33d14a4f92e5c8b53c4e73ed4e4d8f122a529d6b50f675b244c829cfa62a654ae711214e99529d6fb1e214ac56484d94f15172a533d6a29c9973d8ce639cfb14a0976793e8f5aae47d9ce174634bb16864050d10d4bb145ca1a21a9762bc45a8b5202e54354e2d57207b45a9c72a1a9962b9c7688586852b9d8afb818fb07b5e8a507d86a6486a25ca27c7b62b2452b9c8d8cf0bd8c9369f47ad5672f))))
(br 76
(br 141
(br 115
(k 6 9 0x475151037291566cf45a94a6687d49c949d86f3259b0d125435265aafc136cd929492fc92a92cd8e898c54a4b961aa11038e89eb962a1265f0c68192639a261a1271d10249c35f2c5)
(k 8 14 0x1ff13334335426289799ea131497a26b396ad43fcf5af8cd44c52a6c85a027aaccdec916a2859a2429ea62ff7abc4315f2808537fafc9d99e7f99a899014365e1f29f2272d11e1cd3f4b31444d2f9689fa5acd6a276b344ccd19a44d2f599bc8989f6292f59d2d922831325a4fb15562ccff7d89f33c679571324c49840a7d8a7aacd7f270896688a9f252caca5bd4893186d3352614a9323c284c944a7d8a3e4cf0b536a4d7e1927dbb41f5e22973d64bd427d92c50ca7a847d2cfb9ead422c935a82ba4d8abf59c5c97a264359a294476261ff131e65ac55584ed2f86b944950d59bb44250d50b359228444d26c587844d564989359b157ec7))
(br 151
(br 134
(k 8 12 0x5552c3196625d27456aabf26690a4e25ca79fbec7382abc4e73ed4e17c7b1f61ce7d98c732aa24639ce9b50893a7e53896aab159998c4b99e8a8f653c4d7ecd115739f639c448a731ce73289ed648fa9663d25213eb2566115ac8fb39e9223c9796994639667d8a59f71725ce735a2542e5097998e6395661fe632cd7e112a12fc89a5c31d7e4bace5a27cb329c2992d598c6977d8b314e0de8b1ac7b59c0dcec5)
(k 8 15 0x89a8484b24fb2128ab3411a969094552d76c4d0350a02e5067c4d035082eace02b512d80963326128590b59a06c50cd0fb8b9cec57c85a9cf2507b9689f49ca739e4aa18484b542e523a2fe5ac525a5097e4f566b58084059eb518a9689f2ce12c90cd396128bbed1f5307294a399664dc2d421db0b425016488a812e5ab3629db0b5f90922a72a5a8ec050373b1c455da14b0917f153951226a769cb091ca7ca63155084dc7c26cbf5ac547d86b50b960245473c0c3d94e12f093e45fc553e16a5fc56265313e324de7d9ce73212968bf908b525cb0a7a81b9cbf8a98d8aff0ff44d0b5091711744e4a44d038ea856a27a89262a14959af1))
(br 85
(k 6 8 0x294ed3941b5cab114a1ca6d938e563c4c285dabf2264853d44ced52a9c31e169587dc267a18f0b4364249cfb22a7ccac63c2d7e4352711d3e502a710f8690b96b1e26c5)
(k 8 14 0xb53153d44ccd1f28099a62afc2d4cd4f94e1f7013344b6027cb157e530b53891244c858671ee12cd508fb43d13629fc42c2ce5a9cc5df6ed0c93edca226c962836d1d0b27ccf19e7f5a867c259a42d0f11345d6667bedda42c85bb4729da66b24426568b88bbd4f989ad442d177299a76beec28f2168b90b19f13649f622a2ce430b7390f0f659912c93ec42e42e713e27e4e5390f4552d8b90b49dcebf628cf27ca1b9c739ec3252d449133d91e7f17e29ccf6490b7394d9a1663dd2d0f0da5999efb24e1158ba4ea1369175999e3dafddb0d1178992144d4a19ce717f175a844c5c73a2f0d28e8b9cf0f66bc495a1e3e4649e287d1e2621acd19a89b24f167880cadce0675295972c4ccd0a70f0a5acdca14a67a859ac918a335360f2c50a6e559b9c2cd8abf1921ec1f65ab35fbb616c7))))
(br 141
(br 71
(k 8 14 0x899bd0f1623d626ab07fc65da24d132ccf55a85aa4c9f2382cc9b5a94279166b10f1818b559b343d5ff133799c768cd2827a88192719669bc7a89da826f53632ed5087919f1310950b359219a9f33cff206898ff33d264bd666f066acd3f4b5a93d2c45a86d7699f135582c4cd49bfdf727093878a964833612cf13b8999a9350b1c64846a844f4f53c99a9f398454cf22542cd1e27cac52627ab50fb5e8f55a9e443501648a5b24fb9eb3478ac56717)
(k 8 16 0xb5089a4d6aa91ce22ceeab0ab8a9eaa5126638ee2d4234b57cb9d3ec519e6390d3b53e204ed294338fb3ba7c3b9741fe2e6390d739ae5e23a529ca86917769177a98c72a2a76a327d90d73c0d6231c3ba6681b9ca59f640dcecf10f3b92b224778b91952e4e434adc65ce9f66863bfccf18e3d494a629aa82ed3baae26a121e234932264059ac90cd49c3d8e40c7291a4c63a869e41f7358c87da4e4a24e1acd73a6c6788b55855d6b353253e2ae73a7c9b998ff1928ab9c739ec3d9ce678f57f992a90ff435ce9b1fe24a729ea62d351d4364e3fcc914315192cf8b9313149ac35ce9f12518b093ee4e3150d73aace622a63bfccf13586aae2619a62a7c3e9124556317162c71722e5255a99a3fd8a5142fd0d5386b9d26bf))
(k 8 14 0x156a749c5ac5c2ad8a4257a3ad6a22eb522ebd7d8e5324c521611749e32b34f8eb3e50b55ad411759a7df62ce16bda59e40ed5098a12d474d56a9f2f4678e575b24e624ebd1ca5e98ac92166795326d3eb559cbc16b154f90f425154982049350c259e13e1432743d2643d03011430d758b333ca3a2e937db341ea5d3b4cd41887c54f921f0b1f2fb49845c66c664efb59ac43ad9258896acc4b54b72bac54af4b1858728c96692776a84a73d80da791f68e42ceeb516a5e9daa90fa11993becf159ac40da6f6686d1d7195a9154fddaa1498fb086b9552c92d44346d7288c993093ed9a2972b25f613d440c656a1f73f4b5daa16788e9da3d50b36b9493b147698a5a8895ea9d5713)))))))))
(br 89
(br 141
(br 100
(br 102
(k 8 14 0x67a6c4f52591a1c84848e7a957684399caf1224a54b54b3c9cc2e4a7b2121524a99c7b808a14242264a9ec055e2822264b0163bcc22e89579254650d48886995524944fc648ba5e8e9254f51d5e89e9f683015a87d92532c6445d25448db015288092586d847b90d043a0c0449c24da40445d2d372b2b1917a9becae78cf49d9759787bbed9f1919e8bc1d2a8f24a4f90d06567a1b25489011073ec9552b71361d526479414386724c5053e3aa3c504ce875a88f11742cea9324e83893849f67b2823d9417da1d5e2dc9f22455d9e8f28287083b3c83c2e4a21667d5e127d9ece63dcb710e5b8ae2dd17499ef3d22e7bbed16ad)
(br 94
(k 8 13 0x7f16a8726a9c8b5939e29f15e5f8ed7bc2c1f4794f8789fd2b1710113f3d3e862a4c9b4083dcfe9323c9aa1d5a2133d10e3ec654a490b0bec7dc65099a88bc4501969354c5197688f12a4bd1721d5a7f08f8babe1a7517e4bc39cf45fa5e1ccf19e99e6e4044aad44a97e29a8f2b4c19ec264e17e931bc86a7a9f8388f17e9314b2fe16256de15a60984739ea7e2f3b2128395e4fa265f90e4dc8713e9ec5ce62264ac1e72091254fe4793f170613fc1c57901247073fa1e963ccabac6acac2932c28993b45cf3acdbc79c7c79d964f25136394426df2531522b7)
(br 86
(br 61
(k 7 11 0x7340c929eaa92169da4af105747d5e15d1620325424ed3fa1c15ce63d52554862c247992a5fc94fe2fd5f271da7a89b11e73928ed2773d0de5f9e242e9691c94fe2fd5f0711e49889a4d16b723a9a8f54769e4d5f64d44acf494bd457c65daf7)
(k 8 12 0x222ab24acf29e9bbcc96a4a9ad4c90a229a890bcd3bb29354b525a99a412a3a91687116b7868872dced7acbc9b88b24caba7837d3d25a4c742128f24c8b9e8a9a5f3d26b197687312643abc4992a45d354bd0e7f25e8b96e8b868498fe4d50f530f32bd9433d2a5fc2e4a2267ba3c499fc3de928b8e9941e2930c28f24e7899d6a24c37a3d521ee5fa4d5e06f85a3ce612b3714b4dd2a9b0ed7baacfe42c932ac548ab7589e571214f5e697949202a4cb63ab745d5c7683cd273741cb71172dd165d909072de261fc5ba2c495e2935f90342c54cdd07116398f141cff254a82dc8b84cf454a4f2d0893f9f61cc9eaa603250a97dbb50f41))
(br 118
(k 8 12 0x38a644c922892267ba8443a262664226c89c1d5227a92a4492a8492a7a9910792a1aa972839a643de729125a3d8b729a7b94a72a97a9f4494272f7a9bd50d48889a17252429885731e6b0d1357bbd5322bc7f1073fc0c129b0bdcf67350889c1d0d25aa2a72f5549d420432a65eab510e478873dd1623d073f9071223ed2d8e27c7b264679254f9073da168f3994d3d431d330d8187da0f3d0f690c344787b42d322467b83c955295)
(br 134
(k 7 12 0xb730439a644d93e5089f13f2717e9ec1ca5b1c8710939a06b7488b711e5b9f55212f4393c3c90e7322c9789dc2e96c74cb941f67b23d5e4f4839ec8f2dd221cc1cd035ba2d32c522e1cc7fb284f9ce7a8593b0b7170ca83c943fbec8b47897a16c721627a2d3208b97a1c4c8df0b08ba44e69f608929cc7f22c278cf398fb424ff2713d9da170724a1f49e4ed234be4e2650981885a472554b1cf695)
(k 8 14 0x4064ac50c58882d58b11424dae50b73cc9f4beae1326d2027b9f4f6f52a64ed17ab854c0682133012470745c15c809ee96a505b8f72383a022462e7d0f33c6aeb57a867bdc123271539789f60bde32fb0738c89b1ee470716a52891294993e927276734ac25ca3d48b96a1edf71112214b889ec8f5284f8f67322d2b0916a3cc7b4a94a4c9744987f21de62fc8b3d96e1fc2fe127d9cd3e7d62cf49290142d328b9132af0b08b5b9e62a4f74f293173e860932f544541495ca42d11222910f61ef1747a9445dea45a658a0e74b227270f780842d1ef77aaa410e7ba3c43a6603415acb4478a95b844cdea94c84ca845264a206b75087b11eb7548a931d327d728ab27c7b8f72fd3e5ba44979ee5f8bf20684add16996289b2263c4a97ba3c7a98a314f532a656b1d))))))
(br 95
(br 114
(k 8 13 0x175114a8ad549428711193ade7ba7c2249160889284956a8244ff3749c45bdd5aab1167b8a92c458a3a949bd35928a1122ad848875ab3c4d91626d7a2de1376f92c1cc724a7dbdcf620e7bc94b5116b1678a09cc7dc9cc73dc8b5590d16a7dc9c928809fc92a9b6fa0c1c86b1d0f231ee8a83556b5328263cee4e930ad458a09cc32c541ef4139894c95418a9f496901a098430a2a39c252221a56a2c459f552b7)
(br 128
(k 8 15 0xcd31449522bd0b792ab49da2226f4d4f646950c71fcde3d87f2bd0e21ac526e9ea32a0ab4a6a7a35525a0af41aa879ead4c222e56677254754517a5acf4928d59ea3b41938f52d5524646aa84b55045b8de5050e4ed37408dd9b6b15a2b4cd4887a8896ad254d15b454f6d22b424a6fa2b348b9f65664ad55082b50f4506ac5d534bd2343cf56a10eb596843dac354cdb59bc4b56a62a2a0f6559fdab2322a54839a249166ade824d1f625492af4a29aa48e4a7aab6324347aa4aad24a7db54495093d92343926cd508d523b272a515336821bc93b3c931325055a4bd116aa1d6b3f21a2831d434a6a829ea65aa2dca6a548488749d8e996284f90e7313e4389933c8791927155a8849ecb71260bb45505424f5414ab559a79)
(br 142
(k 7 11 0x14254adc4b55219de2991415ba6286a4abd06f4251228d421524fa24a0a44a192b3428c9f449092122de83250fa84c452231cab24c9f18f154cb1427d4619e8b24e934cad4398895e83ea4c78a2d621f56a262a4c1c98a930b4354249c85bc532d50fe5593e378f61fcaf4984c9bd521bc9116e8b15e45a4d9a424a0a138116f29398458933fac44f61a859bde2ad)
(k 8 14 0x3d49196e49b145188cc5439a2b255baf448d0e499154956ecd1ea28daa3049124d8a3ed251114d52548a8d7a1ab17425256686a98a5e96a610d5314bd5190d489412f56b271221f56af1092a448920546435aacdb58b527a86b5451915389aa5baf46ab344d62aad893cec84a4f352dede7b927633ca7ca096156485d064a968f525455a2c7a9e287948439563dbd50d919450b32d8887319e4f90ecd13e56d0f279a9231423c52b3b24e3d62f5b1f2668e643b3ca0a5b0b378a087f8bc9c22e1acd13b8990b9f92594bc52651448e3288cf490bd4536765966ea292345e7b0d27a7aa272d26e3d509938fb7b86adae2f35b893b2dc559ee67cd433cce438ab21a873f8cf379353d5276b1f22dc4f8de438e73584936c6ad))))
(br 90
(br 67
(br 94
(k 6 10 0x1234d9f49522a216a392885a8e327524a8892a23e858959ec4519494e29f0fae51aa28c95409234bd5911f2d2472522e3365e91cf4e301)
(k 8 15 0x1250cf39a07350c28199af325a9a8979aa859ce9681b943e62e979198587cc5d2f42cce4f52527a306333506d19d1e9a9db394f896c2c9ec5c4f4f52e8cd479326acbe023ed0940c2866a3554a76cbc4947d3b6964966e54d3714b4b96c2dca45c406b32f1254b6b30b22e3365e52d2f2972d1cb372429b9e28ccfe166f22e85a4c8cbb41fe963ec4c92f54cd3093999a1a60735568ab14d66beca6a5f4b0f5184b913e6acf6964f5f717084b34ce3fcdde76d2020faa31e6809749ea5a42d2339a644cab58a27c8c9daf32323b60e81b94518e681ab58242c6aa7c4da7a518a16ac044a909629424f602f32128c8b7c055250ab59b4110b5ca323360e4dc85c1cce5853520f5f1f24f62e3b60f4b0c65c617372ad3e4b4979ab3d25e8ba46cd808f529691cf466a7a8f8d655c9de715))
(br 79
(k 8 11 0x334f715a2b430cf52a7f1264f6227d19a0e2a31e293bdc78972953f94d4545ecf49319a6f3e93d4dc9ba4a8c8ab9ed5c9e93766c55036b19a2047d202cd6a82c8fa8151a9449dd62f476a04ce2166f3990b0ea4d5153b4e240b3d4616c2dd2c2dc0c5ec9c8e8fa4f502f17b84655a751f41d7574567a83a059a8f11741ce6306061cc218e703ab8c1a087aa3226e6f2f25a3ed2c4458223b27297174dd0767cf62a41d25093444fa4452b3d13b8189539c657a2033d27a41e3250440cf602d52024da0e24d358ca3d9a79)
(k 8 12 0x1a55a9d2544f52a8995a930de559132773d41d26d5156c107ba6e4a0e29d28c38a6e023cd2abd1328ea025689931815d17170953fc9de63ccad22e798f33ccf478c84f71aa101309d55acd49abc2b4c652ca515e4daf46f858cd19a3362e15e4ebd798e53d4ad080c5e823ccf483c4cf715e79895404ce56b35262969e9e43fc9c8e8797295af755a3c8c8f9338ed8389ec5c85c1e2a1ef49116499334f11e49a47071264ccf63a4bc51b347b840a8e5a2949366c6423e968e89da2c8ea3d9b0711d47883a05aa4c91d0e7538a893264a5a2eaf3d8088cc2c47932f72762566e23e97071ee1fc7bcb5528188ba5a4f571aa4750b4784acf532657283492a7f0f72d8ce3ec953dc7dc4cfe930fb3a95212a734ca3d5acf)))
(br 120
(k 8 11 0x2856ed512a2dd3ac50c54e925355420de8724c1950792a052acd0fa4d62ebd0a9285aa6697a2f4928b79eb54f533c742dd7a19449925438793dd6f636292528c8b9f641e4acf0638b8fb0cb2567a3c0f7b1c1d0d92add9a9113a528368fa4647dcf53acf6a8fb13b172ad8a1466a9e41bcfb412a6fb0a683c5d7a217412726ac5c9a9468ea0f2566a7c4389e90e9345828cfa4ab557a2dc7dcb50d117498f74f96e5b0fe3dc8745aad8a1ec1c55e9321624af791a1c3e94a9f0c22473d45adc45d26859bd9aad)
(br 80
(br 102
(k 7 12 0x4052322e7687b98e93424ed8c88791d4c15a871ec9384891a1c9f3e89f206f32b4df270f3408f6378848d580d6c4549ba474583c2d0ea30914386f3b4f6245014754627c45c748bc05aa45ca2a33254255acf043b56020ae33b3c0717bcd63280832d161a8756884a1de6fb)
(k 8 14 0x41c8ea32839f48e91d80a0f4123225e8786bec8e8f596c5ca0844a8c878b83948cc04d6a33eadc8093a4bc4669a96bcd4a3cc5b9e67d10b96c95ea274132f93d65a751ea7d22697c742474b928919f51da0c044569e4564a4747da0bcdaa21c0af2d43a6421e1621cfa21d324f0b724c8593cfb390fa2468724ce225a934cc9ca09414661209a8724ca5459324bc5654b37c2c85c8cfb1572b1c4e94a27c86946899ef1d7691526c3e9167dc647da7c8a9034569a86c0496a471d6a8a323286b54918859bd464356e4348ca47156a9f44b61a9915928e169aa3a9690b4d632244acc56472525e9a88aa8e6f0911540c91c1e623dc8b25e9aa8e32ed7287b06713dee930678984d5da495f67b7b8fb3b50e912b297925425627b917968ed918f77d9fc494ba9189b21cde76a8c3562e10f452467f929da1aa877daa55acf))
(br 85
(br 99
(k 7 12 0x21a7a94a4aa44354629aa99a58c57b9195052b010f54b54a1525292b250c28b25a996a9255051d1332d628994253a255253d452c65daf3112305221da893d54a1ec86b552a3b53a10d3ca545243ccb61a650f73286d96a2532e5)
(k 8 15 0x9d962314f28f18aeb0f2202a51e448ab59e730e24f58a2c51e27479b144892144b958213644c9458bedaa1752d50484ac55a7f1823ec2453ac11e624a84cf51344af4296121124ebcdf6c525aa09093ed4158ab4fe13a4949acf57a792543fac53e14a54b543fab44e95b090e69967c9c1fdf63cd1624476a24d50949ce4a2be73768e545ab582112e52b415f4dd27569ce4a911da84a027c8e54064a3b55a7f5e84483dbcd4a3ed5a7f27a7295a8b62a1c4f5192b5da25a7f23e4a15afb25a9908f72852cb55a8b6283ed41629da9f10b4652392ab4314f54c9da3b64ae5608929254cb948e93e265caed1f6768969ec969cc7f92ab59ef70e5355520f28cc24ed4e84f17a4c9e44257a76a1c5057a4c89cc654176bdd222447bc0462bcc7b8a52c853e7b0d222f732b944965a1ce8244c876aab516b7))
(k 8 13 0x33c678f32b44f28a5a24d7a30479b36833715a809ca304fe918bd126cd79c9c3543f8e6ad67880ab59a5e8bd33683170cd3150e67845d829521a9eb542df0d495128ca7abd4f8a2a829eb54c512a6ab3602404a6a5a21e7ac513d8b892cf64ebd0578ce43cf52584848a1e02cd798f321a629255ea1c13287ada463151979c9c4665e17a8791bddca790876a89d6299a10ecd24acf488f719a871ee3350f230cd49893a72c53350f170a59527f12a669ce2e1f2913350e27a8cbb5257bb3d5a0c176bdc4ca1c3056243c8dca18a7f0fe57c5c24ccd578c53fc9c4f5093e58a66a1de665)))))))
(br 117
(br 91
(k 8 15 0x28484b24929cb191294752155866c759218a6ac84669ab1d78872ca5371aa66cee3303056b54a18c91d2425163a244bd3962b4110d7291d4a58b0913fa9a762449f2b41cd22e5a5c957e5046686d1cc9da2d5b25788cd3149089723e3ae50e66297a23c7372854cfc7966c95930721a21a1095fd1e2b294b4066d561a78d1d7e2f55725488cd314d59c92f25f2d17e28e8b55c955a334c5055a457a66c959218a972ac62afc1bd8a99232a715a628a1116ab6ad045f8f755c963b131155e90d6a8f76295a21ad58c9153e50d4b54219b251aa3364a9f18b3947416d1649ab5e233484b159317)
(br 133
(br 95
(k 6 10 0x4551d04d93f455e99b250b54fa8c9288ecdcf15a88aa3a96a04ab4358a9913e5a90d62b045153f8e92f16b119684de5b0d2ae4aad)
(k 8 13 0x9d2f42c32f4cb1424d9a24d8aad15a8bb5428c86a4aad037c765ad566a8415ac518a99968ad306121e42b686a3a1cf71827b88f72cde4a1cac12428ea4aada0aac12a55b5455b958221c4192ead09d3794aa312ed566c6445e0e4752d56907045d152d4387d22d2652ab59a41c9094145e5aad629472641424ccb6728e91d14b2d56c5daaf111196a3a19a671ca8f928c125a8aa3ad5263111561aa87a58c106743d4ca33966f254d898c549b8af4450139697250cd9bc760e44466c74a2893212879b855a3c519ca88a1e972512621ce64b89f24d9b2d568e51aa4b5021535150e55c446f72b0424d5a519aacd8cad48ca42444c10ab4b8ba2f5ee66ab65a2d44fd6a62c1c11796a5e264b5377b99aad8e8c141c52d3f41d2f4787d60c65ca2642ac9f5eb043366e55ab44b4e52e8a5b94f241cad4aa3e4ac9))
(br 139
(k 8 14 0xbd1f65acf5192329ca3a22b61475332f16a0a3a1d46897887dce45ac749f28d9a5ec944fc441474b92931435e247448bc58a0df1523ab514b1909fa289f92bc59b070aba7d2a13ebd7d8f92327cce48ca7d6ac10a37c9f63c60e41cea2d4f11274b4cefb1e307438969953d12d32896c7ca78c87d2567afb9c837c1e3a17afb10d4b8bd7d9e289066cb61b1922a8c92578c1d3ed50c535449c652e314bd3545e98a445aa970cd47939498c523286b350e657d849c64929ab0d508871263e50ec50f943926cd0f943b556a35507141a393e5054a49c9444ccd49848c950d1ab2d43b148ea5abd78ab4232cd4bc23d5a668cd08fa0ab5e3257d847ab4c184811f4592ab456af622296c515a66a420fead13ecd78c946696a2129762c760ec9)
(br 85
(k 7 12 0x394c518abf07f7b889a3f254450e49c8b25c93a3e87298971165a91347e1287a1ab424b094363e574539ef4b4e453d5e2618a72a9c72a1e062d4c5a182b443b961b2729b044487e053b964f0d3eca6d51251ef1d5a87bc45ca1ef1d56872a241a4f947626ad629191ee88a1ae51cac5162439eead6089292593c3486a22fb2528e91d8f85ac651d9dc0c29dca56c4daa8f)
(br 79
(k 8 12 0x64c74609aa2d4c93ecf15684a99ab5324f11e26abeccf1f1e25f9f62b481a1a88a4af117afb10278a1abf5191902056a4cafe230117f0d16a928bf8ec1ea7270f13392e17a6abed195393d335210c1336af198188cc0d014444647dc358266a3e4e27a868a76a8529aaa766c646499a5157f1d0790e65ea556a649e21cd7e1e47899d9b2583cec33592464c91153c91540b356a2d53a1931d4552515a83911465eeb5193092322f622fba986497f250ad64c24569090952b4e7115ebec1c50e305074a93a2fd074084a99b1f19af74788f56ad68a3ecb55c919035c643cc560eb503392ebd889278cbedab2f)
(k 8 14 0x8ac059a5ead4bf0a5c94cd80a2284b246297a1ef19669cafb1f6202b532484cb5192128ca22fb40d4c334bd5a9093ecb520546192bd608fb4785a8bd7dc442fcfb294c939c255b4504c8e556c063e908e513d628ad72c7c5f8735a8b55e84c95b1f64c961219266bde322d6b523ca316a5fa662b370fb5e8fb6299a20f25314cd648c92fd1972ca4508569cb075a91315b11465f6d51114759223b0321a445e27dc9c4743e4cf2578c4d5a0ad78c4c44456c851d7896b030f933a1a44e22fb6a88ead492bc4194818eb260e0fb66a3c8c90d0ce47bee4aad23b110569cb27445197d88ebc4b525288bed1981b5423ab54968a3964e32612425253552a58c1e7693))))))
(br 129
(br 125
(k 8 14 0x8c99e4858aad0ab729da276a786b042eaa29ca87568ad89a4215acd13ec50c556b961219b3d047d155b1f8087529c2850ecd13ec505729d922549d67a64a38729f54ec113e13c849cc8b438174551950ec93f88767ab61b2f080a1c7b9ee5e1ec9f39c5e95b2f0f64f9ce27e5f3d62821d1667982ad13e12e5797af427ca31ecf24e9356787f1e429d4797a2d9260a543d9463265ec5868339ef2f13ec11ee478ce4fcf62b456ad65ecf76c4425f35808871ce39ccf978f7232029a93f3042846597b9693270ea21c8b569cb298690d1073d19ead0f651c8c434a3af50e4f83a916e70f245a1d9f2f8884a67ecf25c22c5593c874794644c6099f3d26acd33d1c918b14f4a39fb9ca0945b0a722b49fa6c9e32d5)
(br 85
(br 121
(k 8 14 0x1234a42d55d3693a4c53526a6acdd7b190e516af536884ca55a47d2376a1c4664e43919454ed4b9273b58e31c992228aa32b518eed2f849dea6ab1d422872946453c8d16950d548e3a8a92748dea4246aa2e32b114e16ac14382eaf435b052e0d544a5ce723327212b10c5539325a8c5849e425d8287248ed22a8e8e74e9ca39cd53cad488a2a2d632c12f85051d5e98a795b862c551d282589ab2345cf42d62a2b53d7689389daa8f2c17a89923256ad491a2dab21)
(br 91
(k 7 11 0x3149d1aaa50c58e91d485236aab488a46485ce0f77aab4e52267b8f2c58ea6422c9ea3a796297a0e6913953aa70f5569155e9191ef1d728892027911256a2dab410bd8a98a4a5ca31462c84f78ec24908f60ca369ef1f44d21a08ad5063aed)
(k 8 13 0xf721c22e3244cf78ea3c4c916768f7809ec21dda6299267d0c27d8a1948967873638418e645b3cc713a86a7a39e3ac5a187b9fc871ce43d0d5a29446516952b45683cc7632b514e7690b4756abd2124756ac5478466769d15a72992628f763a65093b44edca09536b959248cf729ee762a2cf71109122d4e465217398e22c8fa52914381ce48a9c9e831cc1c54e8bab90d1158ca1abd26aad3d44f95ac527e9da4693b94f646465454c52d49386d8cb948f9eead478bd2d486912e526e4f52173b144790ead1920f2b52b682f5a1b0460891c351518e3d53e25d5b210f1679ce4b87963c753211da0a3c56a5c8711e4659ee74593d47417a4f5ca8e9e51f190f21e67b012b56ad5)))
(br 133
(k 8 14 0x3947915a4cd54394f53e9da15ac1314dea30cd264d58a90d3b53918e992b44551da7b5646a128a3562a8f84dc466208756d14b9356422b4b9a084bb5443a8e46424a2a4698c449c8cd329314dc566eb51da25cc78691d0e54cc36224847aca47ab1de61214ac3486bd5824852f48d3723a7aca44bc355ac910d1ef1d56890c362218a56c842c5eb1d6abc4565114a5ca0fa5ecc62a13218b3145c4494a42d58689b1ab4f18a53dab218eb9c394b55e8e5568649f45e8b52f68f1511e5a9929cbd49487d9cb9582434e521a72a2c8ead6224541f58ef513b9485aaf55d9bb95e64dc8ecfc4d93a39d464bce49ca2c4b8b2a9b3743ad5ab19)
(br 157
(br 115
(k 7 11 0x6095b0931480a422749e93d67a2e32d5056ca612304d544ca29e62dc9f29d826acf632e51ca1cacf648bd14ec525ee55b82d952cf568a2895394ad9ec646495b298389184d9e6429916e162833959e8b6ac34898bd14ec52d4e216acf2e838af5e62f4e514ec55b8b5097d261ae518ec54c84ec4c5ab3d5a07b4e92f4f14763a644b91eb50435b89967a2dab1d)
(br 140
(k 8 14 0xa114a8333b5449a5c2cb0d18f1d13ee5839e66086799c419263db1c976a9f40ae3db54bd325e64f8c1378f533445b549eb956e31c7a85b9e4976a8d5729f4162d55ba2d27410bd1929586858b3c9f1927b6689f1edca254a52f43db962213af53941ed3abd7983e93af5334e55b827e6abd13a2dcfaf50f64fb9582a719e4f88eb3c9f478cf5698208f174c19eaf5e612e9313749d073c87966a7c22e0e47b3daab51926683392ebd31d2616a33437a74e25155b1d678e55b89eaf5e64358309)
(k 8 16 0x17a4a5630706fa08bd2c5da3d4bd53bccb70d52de1a0ed6699f073ccb729e1eccf45932d591a840cd05e982951ae7a2b59a9f9bc9e120ed67cbc80a7ad5888c119e4fab4f315a4fb564209749a46d58ead48891d4856e3b48b4255a25f111db219b8f53b46086f24d5a5bd04729ea29cb72ab07769ec394c53d56e4bccd126459955b1d948cd12aed3d58e13256a4c4c95acf12a4c9095692160a7c1fe0e48c60a0e88d2d4e4244ab058e7b14e76a128887922d9e1e5cab786b2490a1a8e8cf1ec9ea7e223d50d838c52422b63af521a485ea990ad8e9eb415b88b1239ec440fa9f9e89f27ab75684cb3deb2115a2dca0a267a33cb77ac75aaf1)))
(br 165
(br 145
(k 8 14 0x1611930d0ed638e710ec986a64a288739e1aad18e4b886a029b21a8b73b541adaa6394e67878a2d0e202d510ee527b151ab0d73a8c0c1a09daf74387f378ed3949d1eaf114e4c9db0d1ca80b54d61eaa2a1b2f21ab121ae727ad522286bb54145c1c4b888d3cfe1726aa5ca721cd639c1aa99174ae9729c324cd949728745bcc20c39a454e2b46acf41f5ca6ac64f5a08f722a7a9aa1f5cb414d89eb14f50f158915435ce9793d455ab5d22a465ca7a93d3d475394ad6ad0516b71117b879b340fa872dd92f5202d51292e50e4656ee5a088731c649fe9e10d4398ec976845942f34048690d334c288b254e7b)
(k 8 14 0x21c6ab3c8aa2290a5ee71ce39d0e8b25e4bd9e44497c55217384c97d6e20ee704bb04d543cbcd615af1056d0652c922294b3c86a4294b9c1726aad4948e54461ac943cbd16330a3c44768e5a0872d04b1356d6284f1a3ca56e444589ab351465b95a6aca59e3b50915a116cf768ad4dcb9356421aa336028720ecf8aad42b6428889723e8723eb786b265e15a868b598c448887d1ab0d97c5422d8a868b51f48b6ac84629aa568e5a08e519ead84ca5ce4b2524d46ac459e1ea6ab3de21da7a9cb29252cf2223d58e26cad3d6522b44594f113961b2f6491127264c8418e6b29e1a2f472c362b2f192425ca56ca5ce7b03e97b314f42d94535443ae516b58a8669726aad4c99084a5ca6a9ae32f3))
(br 77
(k 8 14 0xa09e264ca4e71e7370573dc875a911649cf2f1aa2d4c96099a434d5274b53b45bb36c23352217a6f39c458bd334ce25286b2582873586495c838ad5e9aa6f1e65195a873f8ed2ddef2300794bd5c609cb39a0adc4756a2d4c90952c652354f297a0bce3e24c454e53b50994adc9092188a52e79b8d5454a29726a86aa7d019bad476a3a7a8848f2b71ee1ac92223563a868d516abd8ab9e5e354529aac719a72889394796a9820f75bd35392b47aa2ac11e6738f65bb54fa31cd54cd04354fe394c143ad443887aa8aaaf4ea5a875335923ccc950bb6477b)
(k 8 12 0x49ca12dc24c9512a5b1fc6096e819490744453cbcb7868b71da668c17acbd8ec91ea669aa5bbc49c9399a8629ab2109929e271da1911233351471d9f872919405ab41133111aa6284eb567b1d938c7084ab61a21a9972b3ca797b9c789291e66486aadde273c746a8d5678c91ab1d5b90d355cf199f8d51aa3546ac75e24e592b726a9c9613c50d2729ab568ee78983b51d3d4ad9484c95a8706f32ade1ac90c588a2a3949d474c52b68a13256b246488772b3e1a2dc6b27a8693d1950ecf6ab9e5e8b)))))))
(br 125
(br 123
(br 136
(k 8 11 0x5594778afc1fe9652ce654b3c19ead328408cf47d2c11f4b67aa44fbc64ab511e3d91f4f8ad4065e23c4be329ea7c25ceaad09797c065a51497a7e24673a3d74858f64fd2e4abd044973450f74b4f8449724ad74a90c197d2e8e4f5192534b484a5c942f65e9ea4b4556a72ed1538f89f8b8ad979172ac2acf119e3e9f064d4e3e919ec9ccbe7a52cb515af19289913e51e16670fe458e618d2f2f10e51d3ea3246979ee5ac5)
(k 8 13 0x1cb214251914511f358c8ad4058a40460c65ca42c4799e51c65db3915a39642334c532411666b267a2965aad8487530454d1e3b652ad09f60b96324b4b0c9cc51ca62a64324cd47891cd42959a5ed4ce6ad80cbc3c4ed6798a23232ad48b8e5278e6bd1019791367880d2d63058a8291b1bc62ecd47878b144092342ce6bd518a3a7cc528e0e7474faf42ae3252e16e528242ccaed60885a46a507385cdc8c8cf5094510e67d2ccb2919a2334b6791710f2f42d6a1db6114b10e5899e49d1ec31932a3c3f91639aac52d458bbc55b25))
(br 147
(br 121
(k 7 11 0x4b46689d6285b6acf46ac9427a9d305f31308f0f2d59285ea767a28a6ab363f01057ab42567ae5649011ca4a95e51cf5255e821ca356ca44495aab12f9684f8dea34be6a27c51d852f9ea758a1fc0fead2b8b529452a2434ab6c28f12fb0a6a2b54d18b619ea759b0912d5a9134bca315f255e8ab226a5a5ebd28291a52af7285b0b1a6a7b6352c17a448faa7a4a8dab19)
(br 106
(k 7 11 0xf7234bc78a8c98a7a2b65a27b392b44f95a3989f51d1e4a07fb0cb52578c5c5064a3c8bd4e8ad3363f01081478f11b4e5b58a7978919ec9d9479ea3ca389d3954f2f3992f48c379410eabd4f90f47202a751c644991e29e5e1bc8724c9f147499568f0de4393f2f2467b3f827e767b28e8f15a4f8f2608a772cbce639c870aa3cc0462ab42065a3c94760a7d470d)
(k 8 15 0x2421ee26c5276918f127a8f8bb341631766a8c868ae5546d15cc5434e64a4c933432652c519a6287b18b0964c34fe079324e70d4c90d2324b60227d012b61a23286d1c86c0692bd0a786b344a6121bc48a0256a1c9f86b15472f0654656a4bdca47ca722eaf5e89345c5062eaf668e512f72c34bf3153217e9791f4707c93e553961a27e1223cf9a3a5e18af98b9fc2b93e7388f8babd5a0f1a0c5c808bd8ba9c66919a284fb14bd8689f78d1d47251475565e4656a4258a2ac9f314147478caf427ce64651345d1e55ab64a09525c8f739564ed3e2f4b09ce5f19728478f73b163230e68b87328e8f2509551d3e1fc62d6d5551d5a1cdca1ca45d2a7364cbe1ac1)))
(br 159
(k 8 14 0x12f0c13161266bcc85a26354c927889b25e266a3c5fa3285a2613c79a4acd84824e4b131ab0b7899c628f14c8588f72342c86cbd5a0750f6ad96c2c8ca72334a956cbdaa2b4ed212c5354cd79a1c898629ee22609136aa9c88a4a27311628f32b42b673196a92f18b112b45495ad586b9c14e7b9194b3348785886c94298ce3dc45ce19b0b12d48616e779abc8590b628e548c9c86f72c2c8cb9d820ce4795c6297a4790f0b18ae7889011cb0d0877290b39cce47c64859ce19d0f116a8445cf5b29d0b978559da4f59b2112366c047697b1117a66c25e6970b9354629fc5e90d6290d66d1c8090d465caa74385ca1c2e45e99a58c350f4729e460c24b99b09445e61bd5b21c37c8c72a9dce1ec9b92e6f1025c92915b110ea569cb196aa1c5e9ca869290892b50f2d6ab9e16a3)
(k 8 14 0x13f1123e8bce48fa7643511918a323e2e445ce45de72d1119191113f258b9ce3349d2e5e7211098884fc8539395826a8d51aae71ab174790d1aa56c6462845a1d5a2f53f1118a43582334c1222c556c84609114665b390c52f62284c048ca3e56460bb616e5978e50ad90bb40794092c3c95e5abd22e84a42cd22e1032d8cb55e6085bc50ead3047b04966e87859ce4b52519b398ba3c3b4cd18a66cb62ef357888bcc56a8e9c9297288725c7f17a6aa9de71308710e62c443150e79a03093f88710f1953cbc4949c95a79c844f9aa79cb6da4849c8ad92bc68253c5c3789f19a76a1a92a5a6f8b86f4b9093944dcb48f15a734390d17b251825e9ab2d73c2d474b))))
(br 133
(br 123
(k 8 13 0x4e632ad1192d4c55186497e4bb14b58888ca94c545c2bb118cad43a96a2accd4654a116399134bc458b0956cb4968b5908c917e5ac46620f69fc1c4b68f1125ead13f1064ba3d2b398cbb425ac5888c5293234b6421835d09daea5a56a2c9793724e8a4465ab525e156bd326724465aed8cb945e83da844e943197298a28b193155a0739bb147692d5ac641956b31889450995084e943398cb9464b144fe6219a9b9bad60f1d14b5765e8e81f582264c176b251d988a59e25162ead948991434596a3262ead968a13247894656a2c44e5a8ea644751964bb672f5073568e513ead60839a52ad6686520467b346689972b1d42106396968f109258654d849d155d8e8992968729612d368f72cdd6a474499454098f475f86798e1fc736095b570ed08789b96967b282968a99b939272ad09ba68c544cbae5a5a3d5725)
(br 99
(br 118
(k 6 11 0x99051bd65a8cce44cc7483a5a8cb9421e32f311130522264c1728f52329512a52a1de6ab1322663abf1524c8997297e266426687991e1c64b394244cc852ac9)
(br 132
(k 6 9 0x14255cb64a8cc54475325588ec95ce15d3ec9592494294fa8e93b4ebce32e50878891130489bcd56494519332d4757ec50a1325e6cd)
(br 146
(k 7 13 0x12ac9091c4d4b3ea847297e1cb0d7380f295264fae533593211478c8e5434ca111a3bcc4a9414cb9556254d5232336aa915f866ce4a5bcc528954cabc505593eb95431506f6497e2ac3eb2451a8444c79284b0b9cea99728e50f251a9639916a1156a91e672839cbcb0b9c8aafcea996a8792ac4451548a02bf62850a64a31ea8ca45010a3a3ade444a3a5bccc9528f32bcbf3259b2d)
(k 8 12 0x48c4ec647397e255928cc84629aa5292e3559b2d0a1475aaf11561d47d314a5969e23ce323ccd550c54485ca1ca296e564c861a284f18a9314e41bd47378e890c34485aa62c7411d3aa8427c35aa22450d2f3aafd8b2d21a889398e83ac35014465ae51554b58a244e586a6315aea643cc799b47d1824ccb42fd331d62939050bce2a6d4743794b2d0f38a864bce5a146a1326722fcc9609f5ea41cf51b452942405332d146315331d0c979a0e286721471d405322328739c7ab25827d7288cce44554264bcd9b41))))
(br 159
(br 69
(k 8 12 0xf1324479bc4aa4289aac3265f230d55a929649e244e463557e670ad669aa1e6b925a45632d55a9112b466a2ad55f8c135496bccad55888ab5e28708cc543562b4b5a8569bde2434aab5448a3b150871bd2956bc57f07192479323c55a2b4ed4358221c8ca5a936a9191ab1d4043365af31e660b26d232476b041e2f564ab43795643b14246f52b4bfae8ada7b54c21e680b55720ad608f14258a2d4c56495c79a0256a1e22972023cd11628b51e6c58a85fad4ad17ec58e85692a53d8b118691d11d98a0256ad4868a32fe3b4f0892b65a1e7318ad75aae7)
(br 81
(k 7 12 0x204d543b34378ce3550ecf26e6790723a8acdcde22a8ccdc273158c9ea8122aa69da96ae49089bcc62a8095a284ad29a8a9f632d543ad441c424ed8a99a6740822b373799daabf0d5204de9712d4756a2d5095e8671bd3a3951d5c8e52661a23224675a4b95151193a8f637c7490a5a29e6f8ea643e8de4552143ad5aae7)
(k 8 14 0x874841ec874cbc4768875ab34438ad3559a485ce11143ab4d55f90c10947cdcae83907090b550d4c9edce334ad30511264ed0ada194d19b21839217991eb543d2c2c90e304d5378f5075309caad0fac1a08f510d64b949697ed50dec54c8499f4354ea5691f728f579a1d6a072a247d26e75608998392d7995c669826f182839e6877688e90eb510eed0756495637a3c1f5ea3d5da514b91db615e93140476a136166bcc2b8769d57a589265584b3948496b113b50e12ac9334dead22a5f99a909210fa474eabf2028cb356ad5218ad0de21aa4a32d543b94304d52b5ce222ad43d0d2f2321025cce4e58a8d51330d90c1c445095583c9412d5093ab249637a3c56887298ab2e4d62e47aca4d525bce9697)))
(br 165
(br 87
(k 8 15 0xc90b59084b5029492d6aa0e2e25b174b92c265425a99220226592569cc304d52b62e8ba18f12d480925649e51e24ab5324466429492d103298ba5de657084af486a0652436423cd09102b515a9921a8b96860a64a511e8695ac909528d36478e6bd92b9c15a2d54660cdc7299a76ce63219a76ce64218256d0cf316a8b9cea3968c916a6498a66a048b9ce839ce4a9f2868382b51515b4d5aa1276c666e119839462d51f471aaf321a6ac84464bf5545ec0432ab66f090ed39ca12d66ee5928a335484ab473b94f39487aad43c4b562ab4928955aaf4799196a95a2d4a151b344b8b95abb6722e511078ab4aac668e4666ea30c5309323d43ac64ad5aa3c92a32232d5a3bce5a872529ca5a4e5214960e4e52921b214b42fc896295a1857a72c95ce7b)
(br 75
(k 8 13 0x264f32b47995ad50f36a9e49d1e6869dac1099aa9e619af34582d5193e9195e9db390d54a4fa7692989bcd83151238083eb1501888bd8c919768a1c8c28e9f2921a949aa398d543cbe2a2b4ed4344f9562b68215b455a932c510d60932c935642e51553ce2a15b112f425f1947932c9728f34bddb090cd568e51ca79608c92b4d517a7295a6a8bf2b56a84c468616ad50d543a642b287728e52b593290f5314d539532799782d4259d5921ca5a8eac96097788c4c5ea02265ca394c512f4cbd5927947840af4991bc73a1c8c95a45e1a5c9029f519173b4ab2628ca6f3b1296497a408de55c4c7a95a66a1c3d5026699223c815e9176a92de72d)
(k 8 12 0x4ca84f12d467896b548aa5acf5084f91f1913ead25af55a880a04d55f896ce5e3170de24ab547873304a109f60ad440afe2a33cb521abf909314e4ad13e79275e3070e52b5821cc815e99a45c728ad2265b256a8465257285d96b54cd508849257287596a3c50a022f6327aa04729da3165ab91ca4d8a122a5b5ca7d8c95ad55a86a9e4a0862ce62f2d78a1c17321728355825ecc62a2f490b54e586860b9472b544ac34ad212bd928d52f4529ca6aa24729aa21d7a9b11e3d90e304d5379e2ad15a6aafe5ae7)))
(k 8 12 0x84cdce727294bc4649e215ac94188cb044f926c518a56b252e18a6a984b524a86a64629aa86a2dcf2112d7981ed92529cc8c8932965a8b56856a328b6ab34968205ab395046aa2f2d5a92d7892523c47a5244e731922e474f52be72f10cfa18569ea8cd4e2f2d4186f33ccd0de1bd9ea1115336124654f3786f4dad44f92d37bc66e25e455099b899969bc5c91d9b85c8e72f8c9e21e65a9f4b9154251d0b98ece5210ad3959e06f3ed3d176a97b290bd39a42396723550d09b4795ebd8ac943551227467a94bd8c913568cf102bd4dcb5cea3)))))
(br 121
(br 147
(br 85
(k 7 10 0x3d45e98b3d18252deb1316a2f4c5194ad92c441ea79a591d9ec046084b64a895e89d25a89629130f962a1cb156c2415a8cad6223d4d512abd808ad15abd7c8bd15af984a5c8c9eaa68929334b44e5a8e91d46480a6462c253ac7)
(k 8 14 0x4cb1d06192574791522e8aa12b12f484b245a9aa9f3f8952748aa6484abc2bd9250a9c84911425927f3d8354b922a815a8d573a7c3556aa707c93e8113e9d202d55a9fc2e4949727d728b95a8f54e99a42460a74b95e9150bd4ec05aa970a58c92d275cec735d2c48d411419ead63a3944bb5435ad44f5ca6aa9e3231c66a843fad43db264a16a4b9ac5a98a6a9e4928bd8f86aabe32950c99288f15e4bb556acd8091d16a9f8884657a629e42da3273a5464b349b84096d6a649fc183192b42d84eb04d73d5e93d0ca2567b610b671032a4c969936f2ab292dab59a970c939d197298a284c966b1e133b))
(br 99
(k 7 11 0x21d422b68773c5433542649157395b4ee330918a9284399b1580873c5492b951d156ed88c8c848e78a82648b55b165a1cf1518a50cb44965b6132909454336132d4484ee12e535632474c913a3e89da8e9d9087d8ac642966b16cfa2831545cb5eb131164549ccec6a9db4b8c88ece466c251550890a4aa6b944abb492b359307)
(br 87
(k 7 12 0x22dcf3f19b3b28a6a85ab56434b12f1f1ce3345cbb44c92964d0466be44558ae71f205d5acf4cd8aa5ad504f9f273a068a4845ecb53a336524b5016a96e9717076a044cb5536294c5334b93551621cc925ce74067e0ae1ab173f96c7698a66911948ed5c83f202576aa2c445ce839ee9723)
(br 81
(k 7 12 0xa773c4c979191aab539e268b1099789739e269b08ec050742536355424dc9741c45572873556a4551113b0941dcf3f0479726aad4e78a873c9519848d50976ac0473c464629c3556a7f0d54b96c668cd4e97212daa6b8b839d7a2d59a8123290a743dae60e14e5b9ce9d12a8c95a6698b292428aae45096a73b56274b)
(k 8 13 0x43ad4c939c3359273c243562a19255a1c8eadc21d8ae788c8c1aa875a992222872dd571317217315495213569610ec513d8ab55cf071925c91d16a45c8473c560e1165ab345a99a48dab158082ac55cf56156a025cad49ea625e972ed88866c75292b72f28213a4d556ad96c4e12145354b95ac548cc241ab158085ab9e23231aa4b5151bcbe4a4b93556f4385f2d929274b910ed53590945484d049e95a5eb9c5699a5ebe44b5f2d525c5c27b175052329d16274d535c1c45e5a15cb73344485b8caf53a27490a5aad1ca7ab249ea324552d4492d56af5562b47a95ac933652395153b4bd5cc4e9697)))))
(br 137
(br 123
(k 8 14 0x28c25e3a64adc3c54615a9c99a5193b190b6c9678ed2749cbc6467b0972fd6e2fd9e4e45b91a6c15af15f8f1495114e62e19b191eac915a4954a475ea4852522f2d62bc56e28cad0c9789ec7aa32adade468b182314cd3251e23c78a4b07438e5324812747aa4af13d9071925aa3c28672729927b67878b1452845c458b2d3b496a52f50bf28652638cd116ad78c956f4b2523d4b711d7292d629ea990c556a2e72314e515a72bb44b58a2648b729a49a9da1e33d4b58a3b48b729ec394b5315171d888244f1a3a3c23eba93860c65419cdac8e9ca184f156a2c768b75e862cf4ed418bd9c8cf0b6458ff47568b123c76867ab4bd2fe6a88a467b72d2e4aab)
(br 99
(k 8 13 0x78a2ac517e78b549d33462c746689d495ca4be2a247214563b070a32aaa5b557e2748aa2dce4943356f4f2fc938b72fe963149516e8b78d1d060c1919cf1505591145d1e4af119b2d4884c845a65ab218e892adc4798295648ab12a1163f50b5491a7696a5e9912f6488b28e9b73a3c24b159194b4b4a3c55cea372c343264a1258cb3d462fc45aad8246449afc4fe3af12adaa1132d23a96c944b52e2732d326967d12e4544ece52d5599251d1d78a2d6ef51ce8c839d2b0d17ec519e5bb36aa16ecd64897c644bd3251b9dcb09)
(br 147
(k 7 12 0x60a5c73a8c3042b5cf1141d2e11e9493a6ab3ce72b48890992d1d474b0cf56a46434869aaad3957e789231118c90d2b4d55fb3c848d62b49d3559ee7519ec728f5244e5479252125aa3d5a434e530447ab52eab)
(k 8 14 0x4ec648b917ed543cbc338c95385687b64c343155af143c8c4899256847d1e12ab0cd498ad6a8ad425561524959b0d64856b5455a32a3c947ac8d111eb1d78adc88a0e3051191a5e21a750ea3ebd4434f18e8f53c5926b26c4355a434c5282f5648f18ea2d6e2b5112dd560f9919cec108f8ff2d5682b66ac92232d4e62e4242b612c1445ce8f246455cf070f59c8ad324f5ad886a12c54544b682f58fade96970455aabf5b8d57393917f1d51ca3863adb9d362fc53adc848e553b9cf61ec4b8a3b557eb717ecf0b74e8e54e5726aa1b239f8a71e2b712d409074e9aacf2464b5ce3348f2759e9113a6a8e7868458bd60c943b57e73c35078a847c9529436121228b78d1c4b896bc50e8b90921b2d7392d4259ead1e292a2a3049d7c85ca1ca70fa3565a4eadc5096acf7ace44b8d567894c250d73b9696a3))))
(br 123
(k 8 11 0x4e45e95b251569789b18e7b5181ee4aab5682a557250aba0a4b2d0a14d957395bc0422c9b136a3438c509d2b6bae55b88718a728e535adc3956eaba98a2bb4aeb24a59164dad65e26c515164dadc4956eab8e89eb144c51972d745f91d559e32511d3957eed3dc4421c7892566d1e8a285211165a892d7d6176856bc4b512eedbdd1536064bc49d98bd45aa833d13d8885ccf632ed28e286722fce61ca7b638cd244ad78c969707)
(br 131
(k 7 12 0x58c09594b34b7b941eedeed63ce5210d6a399e4e97233d8e1ca9d07b2b5cad51476688b2d55b45534aa94f0d10d2e5ce1cad514172b9d2e0d27ca1ce714e7b57cf64221ac7066ce64a0c953891324d6870b564b9e7a22e8eaf78d2c314c1a094e6786092e6f2c541122355ca80d2cd61cb41264579014ea9cf727)
(br 128
(k 8 15 0x435194445ead54118e31cc254c9431cf615a9716aa35ece44350e435ce17ea93356e39c55cfc992dd2e264739ed5e274b94354619a7298a7b504528ab28c4cafd8a66c958f2d0e76a90d2c22fb5425ce75188b5b8bf116cd28daa9b16e45aae7e12f4b95e99073cbd2e57b548ba1a5c88929c37a5c9eb9c73d65aaa3a5941574929ab0d1aa2864acd0a16ac758f150334bd316c24e9bca71722f53ab5265395185b13a7b2ad5a06b73a3a1ad5597a647385acb696a3115539ee2225c4f52a66897a1941978cf079b09bd465b0af25e8625e5e3389aa7b171413c95e1bd3b4b519ac3c879a1aac2fca12c2794c895a09edab27)
(br 134
(br 81
(k 7 9 0x13f1e28ab1c4547b63875222912b64f5b04ca448ab948a9d58e4446aa235d142455cf259fa6c3b65e889159290639c739ac9796273a9c88a4b474885e8f67f56873a44979626a9cf151ec1ab4f5b84569ed5739adcb4b)
(k 8 12 0xc1354314cf162c10ead52b5173f0ab888972adab2701cd321ce2f279d9270e6c75593f458c724ac9394589f2c10ab72b544b916ada5d0c4c8a71fcc71326495a72a5e963b445532c74d8e715da39da2462b3f1ca39592395aa12f2d485154cb1d172f15a649ce3254e52c64a9c445259fb9d5e0d557a6430592a7939110bfa5a0c48532485ab1d1113052ac91324bdda2b36f92b958e7b122568315225ecb5924bc4bd11a7a2a8b25e9972888d2c35a3e9908ad768e23b3d44522568ad12e4f5e2c524acd12566a6d928b9f94b454d518a991aa13acf66a2a8b18a66c944d888a5e3ed2c8aa2e9e296992849b92b958eb7))
(k 6 11 0x9db564e2b4b724aa3a58c718e314f531e72a31163d52263adc2867d628812adeac11399eb54a38fe52d5e22c28d4b2d63c962af9))))))))))))
(br 95
(br 117
(br 81
(br 114
(k 7 10 0x11b26e44deeab05aa4b378e929474488fa404f742d0636b71ee869378db3c5a890d0525838a111550a04a2a367384840a5df72f050ade4a23741236b528e10ac55b8699bc96025048daba46d5239c95ee21b47236f77dc8c283154866e0d7112831597a46282b741e36ff)
(br 86
(k 7 9 0x53c350b0a786bfc869015ca5e859097faf484925426364b5fe1ed090f6a786b3c868b9216f14368e1f65acb48694778c96220fb86c9c7bc6e6a2424364f4742dfe9f1414768e7b8f710b3bcde1226af71e251d8b277d848d1342e8e7710d3ee8e2850d67c9c50bde4aab)
(br 98
(k 7 12 0x808a724a6f86c8c379e30b10b18e8e4b49518e02425214351542c809ec634c90718d7aff1254547fc250d4892f13f86c8c4c94142c6e022d509109508f30d25e91a36738eadca39ee214990b7849331b1414493242d093dd0b258e8175322f50a48d0b4ac94a0a7e938999bc6e02ab)
(k 8 13 0x244488eb4712342e4a4de370103ee8ec193a7c92915968ff0f942e4acf418952e44665e4be7a446627d0f13ec948da167f8ff3e9732d4f8811fe91a5e33e6e8d1065b93e3fd3242d024451b2d808710a998a927d28483a6e9189f33e367313e5ba1692891a6e59808fa50a0485bc63ab51fe27d0b3fde209f7dc45092ba84c552a3ec9f5c8a3bec8e907a3c261a163aac548508544646a70ff97a37092364d52d25a8dcc5fe1ad02b512f88a36fb80855a44811022ad222171b3dc79429c4398b52163a4192f4893e7d2161f6aba389f5a8792aeaa9592af480a1a436264ddfe42ca0c547d93f19474142815a9f701978ff22a8ca3ab58385b93f0723a4fc348692340c049692d40c2e4a33cb724a436d69f10b929421e32586c7426f0b929312856a7dc0636cd))))
(br 86
(br 57
(k 8 13 0x28735232849099a880a129f2ae3ac905a9f7534f91d67893d0d571111946cc59e91946e6a44521729211cb274ce1aff25614e84a832111684c7497a1f25a190d49484c7666b7212426922dd2f8c94583892a2c43ad5421170141d091e2508872b2b748c958a46ca2a6a72c6497a373d24646ea7257d94539497cd490a228ea4a3fe134310972a4aa1212649254756e485fec51237284fcbc84d0d1b9aa4afbc09349290f4456a4bdf633c97a1c84a0ec9256b721aff9992b1ca86a22fb9190f20e88a1a3c50d87a2c48e1ac112386a22e526e869ff09a198c304e59192d7f8b787933395191925bc951d838a1c9d0724a494fb29e872314e7d92199bfc48d4e25b239285399ade1a1e291d1c48d8249dcaa71ca96ad433d0748e1b25091a5f45608a395c4b922f196bee2241c559074ad1d5b92b7fd0c20f217fcce1355)
(br 65
(k 8 13 0x212ab12d88bfc42e3a96bc405ac46ab2d222e57f91d4b525789f4788852868b559fec524a8990b174ff99913ab93312589d1c85927679ff6b113a399e7fd5ca649c53c8c9ec4c24ec19aa467fcccf642cff48c4dcf185892a434787911222e593dac5490e939334b853c9ec20aa9113e558f6851f4a28a67524e919fe859969355045a9d5614e8525d9e85c4e864ec52e4a99c2c4dc51eab33909378cbfe0f0d)
(br 85
(k 7 12 0xfb1271ed2211b49e1a92a1c93a42929dd0a14ea3c3d0b28e85a14a3a16f14584347dc464a4752584a148b31d0c0f7929ed2218c5390d0a3f863062a9cf72deba61086a3b473dca631a1517231222430d4748494f351ee538ee43c950a46cfe28f2124a9a9c47d98a869848e88ea8347928a73dd479aa149f925a3bc51713)
(k 8 13 0x3fc4292ecf3dc4bc2c8692f42cba6496e40441eab214250d7f90d27e3c443c36d65d324b724286bfca7331253ec57cce1a264fb15e53bfcb926824a7d9fd0e5b87f2bd4f0d14eb99fc8c4c8533c64a25df61ff6f33e8621a99494fb9189196f0d1ca848af25e1aff9998c244855b92529c214a725e6a14f3f88b3d0b266b7869330ce9692e3fa672f25b0b7885396f0d5cc4c43d6e25cf721e1646dfe4345bbc496bfcc63c4871929f02ea1ca70b17278a1ab7042b964286bfe660ff4b90d21aff539ee7b1557f9430f68d892334cb3f86a1ca19197f9720ba3a8cb452665386adc2de1a7f98e461e32f42c50d0b153478690b21a92d1de2870fa62972474c57894786ade268b))))
(br 91
(br 98
(k 6 11 0x246e507340c748691d48cf15a90d3c48a87d9292548d29869258e9cd22a71138494e1bcb521a1ec5d244818ea9ce6a10f94761a992461138ea9d4221480992215158ea2d32ab)
(br 114
(k 8 12 0x86aa49121a5ca5c428a148886aa5165751523a404b91957a854d8911fe9b29ccc4b87d508a1558970fa5361aa94584350a5ad345ac4428602214a186c95372310a2e43eb04b521a5c9091f57a854d8b54b8972123ea15426313e2f4b54d840ad63209f3c90296ad446d0f928b59189199af60225c8b2157224a538a799a1442ae432aa61a182998c148a9c88a5c42486a16869f26621b538d9478892354e4a9b3e84ce126d21248d4154d2f929f49992392c3446d45839338686b29d3384c754273)
(k 8 13 0x22412387a3a433d8e60fa734f853a123ec54194d6212c93ec9491a3684c3536850e6808732144dcce1a1cc4bce686a6c4494338aae4a9122a172808fb15436664350121a8584a5c4392524abd0f131a4689c750a46cff3e84fa3b1909796a3a91c04455fe7d4589f0978e8814cd3f1907543d1d24af94d92e1fe714f9f4548811c53e4d92f010faa689f3e64a3e480cce5a0f28da128514e818ea84e6b504fccca78a82663aa2a2a899891512f475363fcfab58c8399370f1221ac949f5363c5162449f54ce7079284594e5a89b92c8c4b8ff205160b52cc6c814dccc1e52d1371b5a8a72d454c96464c44d90a6b232554b55163a59999ce0208b548854fccc4492242a9c4f95214ca9a76919cd23252661acd)))
(br 96
(k 7 10 0x732bc196aab112326684995628312543c3c3190604d41e6655686a739a7c234874d8ff24e88ae53e26c952642127139a7e4ab507fa1a9157821d2287c354e13246c350942c085a3c352d4c90d46c3d56c50ab879fe266ff83897c1c4bd3e23556fb8c92507b539f622030ccd1aaf1234d837cccfb4aac451e4a24f477daac7d8ff99a7ca199e2c47b0e69f9d913889214cc554e7277fa9e1ae5)
(br 76
(k 7 10 0x22c5591b91c3c444a614e370127c888a983a0c4b48d8c71d5088d0ff97a372d26e26e371d8092342cabb3c67bc4319238d9e29b08125616679e28392ad42d4f19888d9e31d2367fc55422842d4a71b21e1432f83bc64a2843ca9c968833c9169f276859ff0746e1acd10d45881434ff3196a434ff5385768e185ee8b10f4061a8ea1442c6d56c5)
(br 131
(k 8 12 0x1ca66a84809cab519a23ab54d8b541c2c458e6535062d4a76282466629d07155e88aaf46488aa6d7a58cf42850e5e93114f0146d35ca242a766bfc3fdca1feb54185163aa12e43fd119e911232aa9caffa69478ead4e69f24a6297a2859a1cdca0534099333222b510e8b0de83858a71553151a202835ec54a088d2f6aa2843151aa7a6b941e48b11a58b96664eca113b4a506b184c35fe324ff22c22e8e2f5e2212bd7f98c44547868938bd98c54e5021d56670d7fa0ca9a4a54e3a23aa17291914f1d2a725668a74cd47869cd3e8514e888c920c3354e731256687372872a061b339d850c950917a20602335922e5cb33978c52028aa1b330a1669555ec9616048943335794ec514250c4fa033353b3424f435396b29a7921290862942798ad04589435599b95fe7b)
(k 8 12 0x1ca848faa10ff326ae9f1fe4f99e2a4919bccf27dee8b19e7f90b14d80c8e6e2bf237ba6c929f649c394ee45d0c5e98af7298c9395351417bc7626ab1ee438f711a66a1a87508f74d892a127daf4878fb3fe022f51d64b1484a4e494fb7bb955626280a4abd1fe80b350d1f686c9c4063a2f66af74f9cc4055210d5391d4347d92aa5ca27c3e9ca7baa43dcd686abc2ae4b0912e495eefb2764543cc9646a75e88307b91a370127c43486a9c49e1b2554b943d90e4f8831ee5355a12033d1cf739a7c7baadf620272a1c72883469438eaac404e5a9a7620d1d919ec288f24183c9ce869f53af4476025c88318d7a67892a630f17b014380fa7946ce75324b434fad50b11)))))))
(br 125
(br 81
(br 114
(k 7 10 0x93242ff24ae728e7f8c11ec3d9833373c4c5383ac852e9f8ff0e6c10ff739ee672f28e4b85c9aa86cfd337387b07b1a64aab355ef23031a5cc1a59210e725355ef1713e49923153177b963126979fe918a99f9ec398934889e7fa2439b05cf1b)
(br 128
(k 7 10 0x19a8117ab926693bfc25e6617a4c96e4f0d04fceabd12eb50f64bb165b110cd4093f4cc52d477cc9e1a4fca3c9d57251fe4b53d9187b7b90d4953d8bc6c22e1e4a49561a92d8e4e48cf71454c6c7178d92f39cff0e71bec651cf7a6c8c4bc2e66d5)
(br 86
(k 8 14 0x6f1ee1be36850f742aac39a348ca1a929aa3fe3621b1b939430e745355ee29c85a46f7212919ff27a68355ef1321a62c9caf9f9ec9a8ff25b0925a9ac46c20ff629aa355e3114267a3b455cd44b54d2ca6ad58c9270c723127a39cf3f869234d49f06ad1e7e932469fa4eab92a2448d2f24e99bfcf63fd264bc7ba13272167fccd3e970ff629da1fe631be1a2e486c9c3b68225cf67324e43666ff4f84492239a4f251ee93b1556c104be1ae712596c5e9639d0b24cd52ae7e584212ff3c4ab629176acf445de325296a1a9a11ac53c68f0d938739fca1a4e36f9)
(k 8 13 0x1e25c9ab0b18c8688697b254465a7ba4c5ca1a6a8e728c8c6a89321ae7278d53b5fe89125968d525a5ec950d93be43fcc508973b565a76b040f1aaa3688c6442ce79192e7cc342ace71ee461c5f3255e91943473c6c4351b91c959a1117f9ec9362896aaa49d179e90b92be462c441473795763938a725e670d6aa444b4e7859212172d8b87892d6ac5dee4344ba4a6094739dab199987fb9e360d59898af90d5315f2495db1717a1ff636a9db191fe5e860bfd8b091631255e9e662212ffa68d553462d8c2f4f3477c8a3a547fa8ec560c364e9f))))
(br 73
(k 8 14 0x19aaf2ac9984aabe4e51d1787c348796a43d9af10e724ef933ca619f330a739e1a78cfc869e273c9cf60f6af1fe97109429ee1ee9390d739ed5e25af122e849cb2922f0d4b96c448ff4b84bca5ee434f187a7e8b084c9d0faa8f749e5273a1ab44b856a5ca639c56a5c73a2cf64043daf4ed13b4b99e24b139fab5ee17278aa68915a5a92d62a5c2bcf11cd7a2e5da7b87c4415a7b50c51e26f145844cf6a739c2b63297999190e64b44ccf63692ee52dc364e42c85c45ee43445cc49a90a3dcda7c8854d52e5308b29b27202f79d8f7859ee1ed51351cb29ad89a8f294880b54e5336635315a669116ab3dee314b53349ea52ad1622b5122b59e858b8d51aa66cac8699ac910d42b949e81fcda8721a66abe7e6794150ccd7cab5cf1b)
(br 85
(k 7 11 0x182af0539f9ee14e7b43c568569ee2225af16abde2603c55b0b4391353cfca394f0fa1a2c87848b064e24a4b54588c8d0f14d6ac9cf614e306132714ea3c3e86730215cb23399013f84f922729cdce35498b95114d42631117a56a1f35a99cc356be93c8def1b)
(br 77
(k 7 9 0x78a1b330af43e1b25091b3472a1a8573c6c8d84fbdd0f768973dc8d9ee855e92325d6b1112f5392e1fe5c8e69f5a93324af743dda43d1b1ee8dc8cff72b0412f2344e7e21ca711980a5e66445ee4452315348ccf39b9e36d5)
(br 141
(k 5 6 0x33cad99e730fe67c8c2be7b91880b559ef707f899639193333ce6e7)
(k 8 14 0x80ccc66bc444e7e21c9799c3473a965490f428224aa4ab259a2d48bb35e32511214df2919233d83c6273f0ff4b87b129769fe97b6cce5e18c42d2e4fd0f7ca1c4850d4b90f7ca7c44e52869fe25e161fe5c9e3134350f538f17b9ee86ad0e61fe974956a43c2be53096283f94f173fc97c65ca287173fd29495da2b51715a4cd3e9713e13f339790f1fe3949564cccf6a786b04788c125acf5a885cfe1a2bdda21ac12167b102869e26313e73628a91ce3d93c8519e2b4c53dbde4642c3c50e29c5c90b78ab4f73f3de2711111a188991385ab410f4789bc67e50d0b44c5693f117b8a3a2e85d0e1e15aa3c4d0f21f0113513e5394225d5b6133891a9c5093556b9cf625d4129c6099e4bdb65f192623d99e2b49f4b8cf3fc439ff2f276919fe7b53c3666d5))))))
(br 133
(br 81
(br 142
(k 8 13 0x45c542e4a0b168721132889db2d287631234de8a4dcc54c62225b374c5aa2474592bdc24681262c792844a04cf24639d027b2628aa9a9328ea78c74de9a6f6accc6790973862973413b60e212bd0ab42ab45cad463956c58885087a7b33ce71cf3303da850a8a849902a166a2cb5a644b9157399eb510a164ad2859a8a9bdab3f153989250b5316b6a9d060e2834315f5356e2e31cadb9e7e2d74d16a8ba122d4c5a0d6e6e33478a831713178bde9f1b)
(br 128
(k 7 11 0x3d50d2628cb540f6952f5aa4083dc34cd1263daf58f252964de9a31c46cc5ea2b498af64a45cac9255ecde1a04a9bc9398d150d1418ba0e2066f2566c6c0cd40b3e4b0918e25dfe4de362d6222f4628e75e984a918e40b364b2d)
(br 86
(k 7 11 0x8d25a92a7c4299a9324abd1264b90b0d10d94a123b483c36428d88b96bfc2668dca5ea237374ce1a113411121edeb4d3e65af12527689727cbd968789da999ec3a8f14a90abd86ae44a89522d1a0b54965af925d2625d7a2524655590cfd2d4947892e73cccf6d50ed434d525ac51ef253091b1ef25428a0cb5e2ab)
(br 79
(k 6 9 0x62cb50d3b4978e792919454c10cf3050325999378dd3c45582204ab92886a0492bb46e2e4f11cf1b2372d4bc2d483b35032525d8c1cf318a9079095539e5a41c9b83caaa67839cf159988ab9e36ff)
(k 8 12 0x1318a8c7928c741e1a434c7469314652524b2d1f29fc3463c55aa6f25a929191ab3117b258a92d4fc92c561ae719a4ce1a2f64a3e4899685ec1c869aae70af92b1e2a93081115339eed5378cd2f44953199b55ce3dd5624a4b52f4b132334bd789193d437c34738bd254f667c950239c7fa5dab33aaa0c2daaea34bd4662a464c59693f06fa4ccc6aa232d86893126bd0fa810a18aa5ad517aab929190de7aa331525e1be670d232102609ab1786a872d0fa6383cc8d2d6a8bd55c96c61328117af1099968bd2662ac702059a5ec547f926264df0d99c1c2f52d62c44628c76687b41d2d1564b4af63c557b25125998c518a50ccd2596b56aa91)))))
(br 73
(br 141
(k 7 10 0x494b5434f509158b54458f5a1a1aad15a4a98a26483a7ead7a931117336a8f54756af11ce4f8f54c63b1516a2d48ea2d4212b0d2d492a3a64a853216caf2529fa868b56b3413f314562e13f56a2e0e4348b73892aacb163892a3b071923ccc5ee85)
(br 131
(k 7 10 0x45495c848ab1c252f52c715a08975a9314adda354b52b44addb1521a3d50d56bc5173f23a465da49456b56420b578d8ca3a56a1a2e8af71da8c919278f578848ac48aa858e354ed4348aa34469da86ae42f8ff2e50d429294650d78ab516465252430d232388f643532266ab155788aa3363232ad3250121a5eaa63b4bd2b4c227cad46d552f33)
(k 8 13 0x21e7b8669b58f311eef915e4de1e50d8f151ee19aaf639ec7c8851e22e466ca496bc4b6f70f187a7e25296bc5ee8b0e73dabc4263a10a5aae50d909339487d22cb52664596a5916123b5532c265a97a1ab49891526e9fa5ca631c5596b0f21e8b3dc6296a99045cfd2eada1863c3c56bdc1dabd3155e3dcaaa1a62a5ce756cfcf7110e71cf330f956c3c45562c71f216a589b662f727e244ad99a5ca61253c90a8712d495224c50a3e56af7061928fa1b532c715a3e9214752d4c93f25b555aa5c92897455325aabc4852e1d49147490a52ad7885763aa1142b51ee4bab65a15a870f23f87a2e862bc4c51d4852d4c9173f18f0f27e284ad4965a4c52587bdc15af143dee22a9fabd8e2b430a2aaf73cccf6d5)))
(br 85
(k 7 11 0x1112bad510f0f08b6a896d1e4af727ec710f9187bc8daa0c543a268b42463896c65317bbb6220a191c3c52e26f7929ec3b50e2243c55a314c135478ab61e874587b22c6a98283578c51927687b5e98b1118ac1147245162464ad563d0c24a913258e18a8ad049bc96471b)
(br 65
(k 6 10 0x43476a1ac10b5879ef112665787b7bb54a594524a98d2dee1db191da3351657d544699a7687fbb52e334ed7bcc4458f53b5ee7d11657c366707)
(br 137
(k 5 7 0x41c21daa83cfc8392f3310d4c9721164cb5542c71aa4948eb566249492a5a5255d8eb5542f7)
(k 8 14 0xf5435fe49592465154948a9c486a15db071922147d7a8ff5a915495312e50d76b041f4b57fb54b3aaa868c99890d0f598a1b1b07697c7b9890f31e2a67c9532405252622ab15468faf50ce7b8c992af480992cd2623264a2e632ed0c94b89f45c360e3d4ed2d5822448e89780ad4809ee4bae5aa53045b1e5e3dc57a0264cce0e3dd4f4dd3f39c475258398f0143c7a97a22d9ac98d90f1726abdc435324b64a5cb1c354c14b84ccb4b9639ef4b1073b4b54347bb54d28b0f731e4a3b47bbd50d838b56088ebdcc725dab330fa8e8a90e75ab366231e1b1b298cd2f4b53dce71255e87b7691b5ac4416a76d15ee8d8bd334a6bd464bb50d99c1c7a90f325da21d6ac107bac4fa1d45c9428d458a99d48c8e798a028d5ab548723))))))
(br 85
(br 141
(br 132
(k 7 11 0x4f52a1ec5b87342a257a0f644b9525073afc74e756d0c2151a8e89aa9a3699e1cdf325282a687356e6ae556a842b472c9c7399e858e89311542af4ad9a85b9f26099e7310a939dc345189f983350734f87356be48094172c54429372dce71daf87349cc72de760f2949cca324dfec5)
(k 8 12 0xff10a24cff48e2ac7086c75ca21ab9245aa5698ab725a8ea6262bdc6a89510a4ab54bd9888ea148eb5480ab5422e465255431014551d42a845c9134492aa187bc7542d50e54756e50ab4234ad7c88ec4dee2de02c545d042470f091c754245663016a93d26aa111549d0c42893b5cc5ea1fc25546cf10a8aa4c6791d40546215276b868458fe51d2c4047fa7d463fc9c4f87f22cc780c544069a4061a44d0d1ee3a8562a64405ca6a8f50a35e95af9a185895244b9421e809b532d525480af66223a850f78eb944d4e58eb54808737c83f94645be626ad5091d30422d5af92470f2762dc930f2737c863a64952f2a086d2f6c28591c058a33c354957ca450f12ac918b1d1133f8909e33f3e5261cd9ead1cb152a68e9272de7626f5991c061b25))
(br 137
(k 8 13 0x15a6a9bc831da5098a7b12224ad5878d54452524b0f3dd5a7f099888a73d4c560943096a0d324894daac719e8898239460853b064b0f3dca615a72c951114e2864b0f1324a84cc4472c958a50922f73d86a983470e56a89960b1e865b0c588886b9472b15821830d4b4f1455aa2b42b4c9539ec06d7890b0d5689121aad6a8ad3258ab79f94724651e86ad0ed11b0da3b044388aa63430f18ea1b79a3b54568ad6a88962ade1e2843d9f278b141edca1ca649e27b62c44475725084695a6d1ed8ad57ba2c5e8bd2348ab561a454c1424f76291511ac11ce7f33eaa3d486b541c64abd488429aa62a2a96d5c86cfc10aa16a98af78e9094b53f25a1253fd2e12e725a60892b3e132718af7569153b49f947639ce7ac9473c2492bddcaa3)
(k 8 14 0x45cfc444e72714f0f045c05aa928929cc8b88bdc868f508726ddb0d8786393f49d4f0d0c79f8af93c049398e53c3c87bddaa4fc4552d80a1ac710e638872ea7353c3c87bde4a43c87a9d270436ba92cfe02c71194f46acc6ba4f5317689b4ee4af7889ec868c1769161ab0d24f11578bd3551d3fd11083474c953a8f0d63876d6d272deadb1c3b4e621d17471823986095a8745a9e1f431aa6292d394b1a5a21a91285cb2521a7290d56839ab5aa62a2e1e0f5354c5988a9232a0a16034d1aa356bb11031517119d93618b111430f39c95eeb721a4fe22354b78a86a98ab70838ab1cf7ae880a3ac5127869018ab553227e49dab0129a52d27a1c56820a1c9d5a72a3b0d23b1176842c341ab4786cb451d8f153de4aa3)))
(br 81
(br 141
(br 114
(k 8 14 0xff1023eadce70a184b3c225250b786a0e7f9f440ad4d620e8120e8d11acf378f63d20e57e4a27b078b90726ecf849410b799a829b16e7f8ff839ceb5b7907102b708d27e0ee708d2556acfa59cc2b4c529a9aa861252491d364a23a92c1e821266b1ec5b9267fd042de467387f9cf07a0a2ede424430de5b9093d9ac56b3e968512f3d93145d077f8839353e4f511435ce0ea8b28250a143d91d4960e7d5b9074445a91a96c04204738b96e73c359ea903dccc4a91a4f4fb417f99e9b84f682ff8383dbfc936386f2349328224e9e7f08d679414991c2c66b3784091aa1678cf4f8de2e0a99ea4a7d1337fcc43fc347fa3a46a1aa173860bd47104dccd17409195050ab910ac506f4291d4b502a119e358de126464d7315050a314a1848812f4c14d9f56f15)
(br 128
(k 8 12 0x23440932d523ab50ff4689acd08d6a91d5a9255e897d2d41668cf282b79f83e4ba1649546ad4f33123a2e92f3fd17468f933c498a95b99f1d5a867aa55a0de8bd149ba2f152b49b98e5bd341bcb240c75aa11a6f25e7f9ec458de3d902cf24d9aa10639ee5e4dd9e133375b88acde2e14d565ab1524a26e66bd1ec35532cf1aab791c344291a4592731d321332731e5e5052649d254dc989277cdad3e4b4469327b24dfe0e68a99a912642ca1a5ea156ec5)
(br 142
(k 8 13 0x1073e483a1b230de63879839530f35b24b5f7b84ca132721a629eac7979ec41cf99487ac54a2be4f29311256a1a629313e6d6224629eb1541c9a1f24c4f58aad492a1a3e662bd3ca7c4c5e250894a84fa45486a85aa43437ae4969f57a13284a2498c359a334590e7090f250a828562841c73454a9989f4838f17ca2aa127e89a2af522a42b156ab71128a9252b450b3421926b58385acc4ad0fa5e95b257c83554550ebe6b0d5a48bd236ae7f0f12155a2859a9386b9c868b7c354220e84a250d21a84a859a1152c913549f43e513988e744e92a15a8852a543212a114246c355acf)
(k 8 13 0x24af91257caf48ca0e7cb34839827cbd42f56e41d26c503731d33919ce3e48ba6ae749c347f8989f62a13d534faff6a91541cf95e93d1ff191f3316684d7a84cc4484b9c4cc931ae2b178688d1ea4f62a7d13d494facd115494f58b9fe3e5cf4308ab9e0e1f4cd2f5f33122a7c9153e66a7f884b049bbe6d6c512797867c9e6a33c934ce2e45d3573c36c69f04b10d3fa35ce4343d54248d3386a34de41c6abdd2f10799bfc5ea4a1fe1a6ab9cf64cd533fc425113fd8a86dac99b9d3e20eff1f31720e4d50d1e3257cb9d26355251257cd0c8ca1292a848b9ce1cc6f09637b9eae41ce73dc359ead))))
(br 77
(k 7 13 0x49490a4ad513d6a97a3559a76a2b311aa668f776a8439c5e90a1bdaa485154fceab7a5c34aba969f8cf41e66495078a87fa8f570c13553151d6e204d567d2c3fcf733418cd354a38b71bd4e2de670d099cbcfa469336abd523551154b6ae33cb7998b931cd59f878b55ef1d0f73d853d2c839ab337f91522292a0f4b73854e4a7d284ff4347bb559ee5)
(k 8 12 0x39c408ad394836ab3c1ff4b538409ab4b678cf39c6abfe663d496a66ff12f99c349995b96bc4938f599b55220c199a5aff3c4b915b968cf9f9eed5569154b53320e5c9ab3f1e23c5aaf78e8539ee73ccc509726ad6c4b8d5142ff538ff29d0921b2573d2dca7b26639c90b54ff4692639c99bfd23aa8a9455ca2844760e5bae4475eef112673b1c8a8f17b8ad214f17ab56b6434c726215a3eb55437c8d5435832123a3fe6260cced639c8d0a77f8f948c99bfd6e3546aab5cf551fe3546ac35ce2e4f10fad51ce7c9216ac356f471ce39ca77f8e722aff6ab96968b)))
(br 134
(k 6 10 0x10f22c39d2ac718f2f0f66387b9fc4443c4aa5d623d4e510e9790f3da1464a1e9553b0439d16115979caa163b549988508587d1c2c4c10eab96accd16b70e57396f1b)
(br 80
(k 7 10 0xc718f2f1ea4751566881324ff42c6c72915262a4a831b8e91527e8dc74c96693308594c3c929ea5cbdddb0711b25cfa455254b48dc756a3dc9776adc3f88739d162348ea648e8f98a9ca7d638f5394918f12156e67c75eed5)
(br 152
(k 8 14 0x5e8bd588d53c4ff5a9c46a8d5668e55e8d5334bd5b952891ee2f4cd8d91b7f8c97898e335aa950b5968e55e8e5354b58e85bbdddab916a266cd394ed19a72866a9d2a455da3fd6a710b51febd8a8b58e9da85838cd2148dad56e29cbd3b6222d48a972ed6083f849b1cf742a9c2357258a2c458fe7bad5aa590cd394c12de1e3b460b95ee192445ca977f85ec1de224c993058e2dc8516ecd1265ba1e24cb78ead45ab96361ca7f1624cd6e8b1ca49b1ca38b5728b5214f18ebddaa7d)
(k 7 13 0xf508d334bd2d4e22f4cd428cd3b44cd0966929769c4854a88d3b4429e2b57ac1c76c4476b045c8b17a88cc1e6663b541ab418c95d465152366ac75ea266ff222f116a7a9cb1b10e5b8fe2de36475eed59e87ca3a40c6c3260e7cbc44763607a72d2ccd3c5eed528e97952c792860a5c12f0799843927072de1f291114cd2eff22227e99a5c8b83bc43356e30666d5132608c16a92654b1eaa7d)))))))))
(br 99
(br 121
(br 80
(br 69
(k 8 12 0x356334b1732f20e8c8f587a12951f23e41630fa6c65aa2aca72950b41dca46c99c6492a62536330f7a8b116229d0b89aae3a850b17a91d6a90947487a171972a5c146ab629aa4a94a17ca5244851aa6294a4ad2a4b0ab62a8cba173131564c825c2d4a9529a535cab136852ac4fa12b310b7131234b6272b41c89a1e96bd49194646d234cd2b588b19794f50495abb478986b2c4589b45135417449b6a96971946c548092b25612099959fe2a45562cd)
(k 8 12 0x1f48394a39e2a9514e9587d858a92d8a98dc4c5388eb54f50db153eac43563a46d2b8a91558b342dca98991910784b94f55899a21e4b626f503e91af5969cb150b17a9ca6ac66962328ad2c3d5155496f131ea728af3962ab1212cd95a0c1f632233478a91307d9fc5445563090e516f2d8a84e9cab78cd2cd63347d2650907d448c53d5f2931157aa321dc893d5191dccc4662a3d5f253c8922b19089a7bd4fa40d15336126b8d83d515589f43d5526f26616a31aa7c8a3cb61644e3a28c4a9b44558a6a9768214689cb44ad414c51a96c545885b42e271d4c88e9e41ae2a8eb9489a754e12dac92d89b1493b9444e5a8cc5612ab))
(br 98
(k 8 13 0x88a2aa510745abc83a8c44e3a8aa9c46e262bd9a44c9523a52ce6429e51633466abc458f2a741c3c117131128a9f2cd11345a756e2224b4652362a8b5287b106529123c99a20d2b2510e4a90b66a2d5ee721e43dea8088da2a8490996a949d1162264b4b4396f2149929c8dc05092aa2268246c54a68af22b411e57b254a8791ec711ac85a46a0a5a7711d4b532456824b6124752d92a24f55184ecd52d1093e66a2362a1023caf64a1f2992763a1944e9048a9c65b4f16e12a6d2964a4552d22a96b04a545cac7ca125062a9294f21f4922b418e892c9caca831596a2453845a3489a0bd626ab)
(br 92
(k 8 13 0x22a195da41e767b1ca1f5da8b22a14e4ac4458c548aa2dda8d0a70d68b8a82073b3da9c35a2dea49c4ace54b1629322c5786b45c55da2664ec751504ed2d3b5388d11a6093a6b9993b4bd3345bd442e82e513a4593b52d0b72bb52f1923a2c489c75ca7a8b1768ed8d88ea328abb6161271d07d29d1b152662c48e9e54ee506f9988ea427953bd453897439114652a2731d27299a771958bb4f611b152328e91d3cb944e8792c63a46bd43e9193c91950d2a4551958bb5170f20210aa38e87b1338c8a38ec2dcae7)
(br 83
(k 8 14 0x262809ec8b0ed98a3499a9652cbd3d83b5634b458e53548e88576ac4424e53daf6761029d0c13e845516609f5aa215dab10c10f325a5842ac5139daf5061ac5e9ec1bd4a2c52e1eab14184aaf4485da7aac4f73b08abb48abd5628b46c64988970d558a0e32305ea464f50729db4b8ca4a7a9e4928ed8c8a0d2c8e8c190a633b7aac44ee323c8e5464f546a54f62951314a7911a951aa8aa4a4a89dbb6322767d0f246d1deab145c3c35884a2287a54f61094a9ee4a4942349652cd64586b254f71972887c944652524b0f3da55da12b1912b0f44deac91194962280a061db19494f587852c94234d5528d54ec642764e87bd64243d090795e9ab1908ca148d93a1ef55888cc9c3fe4284a2a3b51591a2c4264f2523213ad59881e4f639c96870f4a9150d58cb952513af522a7a93a8ea2e26ab)
(k 8 14 0x6ac64f5192738672167d8c82176d99c65aa2bb197a8e74648d8aa2c08b3ea96320fb1972881a8299c65aa7aa8c4b892a16c94981ee4ae72161aa6f3b4be92c6546bd073932cd8a83db264a1aa9ca4292a9a7b234988fa92b25ea23441e4ac976aa42351645445c943d9164943d9173141bd61e0cb2573876a0c7aa2a929da930ff3d5153b47692d0622af52aaed468d54ba2e32b108310623516f587849823e76937684745a342c4d525916838c8d545484c645e90942d9b2522a66a2dceaf202849412328dc05aa444aec65ca2334d1164ca3484af62a25243c46c568698a2dea3d452c6458992a0887a2b6736d3487a360e2af8a83dd0e12bd928a5c9449e6e1270f42e4a26e938cd9c456160ae7b24e335508d49e2a11548c791ee830f22b0b92d0c45562859114540bf033ca7f0ba1cc5daab)))))
(br 85
(br 98
(br 137
(k 7 11 0x12516e930a7498de45b542dd2645cb45090a48d2d1468dd05121f24bd3cf525c7414c4250e45d0d82117430894990e5ad16536a8a128692a248b5b88b15342a4e370f1aa608792752d4c83046d17dab474583ca6496a2d6e05f1a68e893d5468314e45a3625c9aa5a4b64a8912d44c6d3229c992358213244cb546e5)
(k 8 13 0x495cb0d0f27b88ebddab011ef1124a2554e43582435010f253c8453d2780a55aa404809cb0d20243ce586a5486c85334324a86880d05254390d5048ea66424444e68292c05eeb721a435ca434f78e84464e96a2b4f1ee7780a8c48c90a3b432c982a0896c04e54c8e51ec87b061212195d0c95a02265ca7b1432f8993983c90b013950e539284452596c049c9613d68284a4ae551c2c2945f53602146838a90113a608f28386817cf3213de3a3dcc1538b784c0c10a4ac054621691a54931ca21602a32990f3951d4350114f918a0c2e8649a028510151c55161270f10d4a8775191d4b5ef01069448c13b8790f34328cbee54c84062b4143e131b))
(br 80
(k 8 13 0x8ec4c8ed0489a2c44d4a48c1dcdb13728932941ee6d928953de0224d1386b9636991094e878a268da2dea49492c4c92c8c9c835a362a50d0142c6dcaa313a3d4918f589c9489cb54a4e5152144351d4cc8dcab70914754628e164351d8987badc4aa8e4624628e063d6271da090f4050d22aa30711e44a8ba73496861dd470b122435153c51d1f8f145547130de328e244d2323b4142c6d1645485a272d06f678f732c7491a0643ce5898b119e7923a72c4e36225470d4c88e838a2c9da1c4d4ed5)
(br 74
(k 8 11 0xbd1263d68686a2c369015e94348c934061b2507910ec9a190f216c949bb4868bd538bd929192323cc2dda39491c3481a9d092863950d2f6472521e2a646ed3dc4414d92d0dca0c985c95da22685b2485b944fc729ee4639454b26272515249a027287922c819ed931b86a64869ca21a988e5a1c8dda394f5232ed9c82f9164cb945ea1b018d90120286c8d130bd809cb0b92a8c43de22175d29e225063223222e831342c98c3dea079a0d349d14ebd8082868b89bc48da1e3950f85d348592346e02bd9292121f131354c9013964b1b26b0320253e1e7288525d5d4594e43d1b92c8e1ad5)
(k 8 13 0x2a4c10859b50d60b9444cda434899b5222367b9b552d52021b65aa507ca1b599190b23f237b8d5216a0891214a6c1182185eeb721b1b89af4089c9512bd27444a956e226bd1135ec9489c35830910b7290b3c90b7b87bc8cf64c50d19254890cc50d49a163640c48e17250f785895a3e7b1931b81bd481a3621e85236430d6089319221cf77a8871e61b035bbb4768d5808ed202d5988d50ca7291d395ab2112da5a3646c8db95ab1386a6452901202a51ee47626bd24a80a1a9910d3c9ee3dd194044ec36067b889254344657a1e5da09d64879879ecb18689109d4ed06649edeb031255e89d86c4c89a4a27490c3c64c4c4e9632386d0d8221ab111192a02f71314489d7aa1a3948bab8891170da1c4daaa7))))
(br 81
(br 133
(k 8 14 0x9518a890ed4766207d5e98333264ed86a6c3543eb9582123728d5669f57a3340d66f22d82e54ac645ca02868379dd8a18b1d3c90d6089b7681f572629374129286bb5ca4e4bd1cac1424ed0e576ae44e47ab06824766630612c5968334fabd17a951ca17b0199897b95dab98ca5c3b912354f506f3ba0e7ab16720fabd21a95315228ebc4868cd40457b96320cd44abe4a4351d1193e91999b957223a2f67341265090575679194a515ec9536e708722a41dcab92728eac4fa21c49ae46aa3a48dcab14586aaa4b144c23ad558c642728d35a4a27ea0c756223b415cbd47299a86872c768219ab192c1cde2246a90772ac532a1)
(br 141
(k 7 14 0x434476623961a9b0f644b144a8cd489cb190867c9120c52746a9ea7d7cce43d51597c04e507ac565b1d5b88ad3c66a2b330d533527197f84ca132f4d43e8df1d2728a9532d07d729aa1f563196787296e37c35010c53341f56ed580d047ca1a808ff1d8d5394cd4dccc6a88572a3af71018a91543666136b1b54b192b3e46a121a494b90cd8aa8672112a119e436b69b8e9314550910a8ac35cae7)
(k 8 13 0x25f1925ef1096c756e4252d67a5c84b9c6787521b114968e3d67226a88a5acf23296906ff39c4b59e4b5fe73ce4d63fd2321ae772d2c4bcff8c92f08362adc52e2a1f5397abfde22728ebc422ab1378e543a8646454e5255ce8b1fe5b8ff4252e11acf12241bfc3d51d4b906b78c8ff0cd356662f6728eadde21731d3952511a538f19296439662456323c64a7d1ca6aa4aa128e97a2292c364611696c54e524af925a8e9ca4568f0d425ce9b11d7a90123ab9738d5434f53b54721b01083919ce1f47fa9e329d106738a720e32c1a58b708eccd6f191eef111a508d53b4f23b4a74e88cb54ed11a6ac35823b5ef231aa9c93284b9d3703)))
(br 77
(br 137
(k 8 12 0xcf32448dca1f52e8787d3d592a524a3247d4283eb25821cb0730478b549353af48e9ea86850bdd1b9281f59325478a76a8cd0f13264a950c98dc3532a91ce4348ea9e224551d8389723582b910a48d0f39c973a8739f54a4243ec7412e41c64fb15434609097388da668564c957a1331d4547d10a2462a43d4b19042a44aa9d4c9979330d23a4755317b1941899295e248d15295ce41d0d264bd64c959a304f110d459033eb9c455ce20e46a16a90f32483182971065051d4b9928b07d6495d50c95eab7)
(br 129
(k 7 12 0x64a0e7d0cd3da9c8392e10d3dc1d92ed115669da86a64d50ed649ce24c7b9ed0921eed8888e94b86b243de3a76a1b2324e0e6aaf41ed075383c9ec83c3ddab90b976a1a29e324344a9ea76c2c2f62a869ea76a1e1e4bc90bb43d92b0d12a4654af564b046690147460c5421d827bbd486a2a23a86a85196acccfa21acd4c8bd29473b3612222869e41d61a7ab25dab7)
(k 8 13 0x9922276af483982c925e3052e4461ea514a788a964b3c669aae7212929da26509193251924961eed4a8af41cd566d4c509397893133c5495f0715ec1648a50ee60b2478942879b8a146c64898bd5253cb061e15c808a9649ecd521e3d592c14bccc405723b55217b2515210f5c9534b3dbb622232e519272c342e4a52f5cb4117a669432511a2a592ed839256a846c34395dab91258791972992a56085086a9e4953361aaf0ca254cd64aa53323192788c91ab59142f70996ab366e2a48533464943252124c95576c461e21a991331b494d5335ce93)))
(k 8 13 0x3c4c91aa4793223e1e788d5265ceaf0ce879252948dc55ce434d578ac4768f5435e24550d7390d494ed64aa420ef139d5ec51aa23a72c1c4559a72a644c8972951643cfad558a84879ce4b8f18391522a72a3b07a085348ad655588c3ddab913276895bc51943d4e2327acec629432b5b880a9428656859bc5b94a589f4996a8508f167cac7a887ac61a1ea8cac4f78e895325db3b838b90fa4ca843b5522dd42c919a8490d4cb9e3703)))))
(br 103
(br 81
(br 90
(br 86
(k 8 14 0x23cd507d4e92f47919445216ac0c6a8f94783f94d564fb2721c7645c54c748ea4a96be4a5a6e10ef973d0c548ea42a843b65e4266a153254b5f21849b964a98ea3eda0e749943468ec7393a4d51126af90b254c766e8fab8a191e8d21dff1b10e3993a165aa4bc73875a5c9443cdc1bd532d479ff0b21620c9392e731c68623450e3a92a14b247aac3962280a12968851aa870fa3aa3e4a424aa87d9ec447fa469ac66be1c4851f2859aa4f9267d2364e9aa46485cb5254d51e75a4839a344b937499f439a1424cfa398ea4d66e8f8e834a548b95793a7d06eb)
(k 8 13 0x81274ff356327a9193d52572d2c465ca80872a3b193d50145c0c1e291a3a7d9ea0248d39246354b31d11d81b95018cbac3fe36465d645525246f54661622cab1119ea32eb22a7aa4b0b4184467a336323e64a41e2b1b22a7a881102cd92c2c45d0b445358cbad3e0d283c444f63685c8483847d36172520e48e060ba9d85c65ca2327a8eb46e2a8d08b2ae0620dd6265078dcf475a1611a40c1e36cd80a544551d818ff394a4c763645433503252471d858ff35458a3a22dab03162106ff6a9019789d4dc3c8fab713b238ebac19dfe809cb1b1068e89723cea4949d5352d4088113a6ab950f0b8c876d2c8aa2c3b5ca39c8f8ec6c454e5a6901669238ec2e0e22b2f4749cc4c4c9250fa4ece44ba732d40840ce50125ae543c2deaa1))
(br 96
(k 8 13 0xe53d47fab423d0d56c2c6a87a9aa729f5363d50b3550d4a90d568952b44855aed45412e9b7284dbfd5b0d46c8c969da245554b64aab0f50593ea9485b550627441b554e266d521a35672971ea3ae1a2af0b267036aa0d2a10b5292e7d1ee1167d8590d91a341030b354fa869174b84dccc8b1d71746a54a77288ba548bb94394fa89a1697088a6aeb42d1e42e1a830732248323e4aab56c6440dca40d1b42c4f63285b548d93d8192585b952a42c3ec0c55c448d90b55c955ae7)
(br 88
(k 8 13 0x11f190faf111986b5486b94f508c9ce788e74e8e76a9d44692373b961a3c51314a4693a6ac8dea43466a72266d541c643561649636e708ca3ad54e61623b258dbc4fa9b09b3a844dfe85c648591583a4a830aa41d0b1d6683e8ea9b23a2071d20cfa22f0d3ac65aa226354f18191529e471d7a88e9bceb125848b75661b1b10b46e1ae7098a75ea26e1a7f88d8ac8dcaa10f7394b2758848fa1644f37a86360b272a42f514f1d23655c947f94f0d918156a192c6c8d91b728a192c2485a061bc4950e4f8dc35ce237090fa47c0d071d6426370d1d614e99b55259f8ab7b93311f258d96446e6a52a7e32ad)
(k 7 11 0x13af114a4b88ea1b1b78a6c26cea27e1fe7d276731324697a3b037a89d13a7acb50346dda12f8cbac4765a3b6331b2328aa1a236869f65e4563b2372844c6ceb09b23b199989b10248c96463ae2e6f1d6a71018d8f509e31a6e463ad0346ce58c9f5aaa1))))
(br 117
(br 86
(br 90
(k 7 12 0x27c4250e23288a133d25acd7fa5c49d1f48d0ea71034256e3fd0e445254a91b66a3c3fcce19b556a9011ab11476865393e3346d08528a617b99a9f2551e830ee4191e23c837b9112471911e2264f3b8f7418e7254aaac8893d8d87c91b7dc952a3ec889f73f1018ea123ee22186328f7b83e6031b11b80c74236ff349aa40e3a9ac659a424968fb6ac444cc47cfe4af924a23e728dc762693)
(k 8 14 0x3e93e5391e254b186b0460886ccca791a348089d8ea1a216d50d58b94e9d19af739497c263221b3316f174265a9712386a128c90906384a1b3312f1321a4ca4b232269322625e323952d849ed6ea121a5b8a196f0d0954e91372c654e4ec8dcd48dcdd2d84839bdc8507729e2623deec192aac0e6a54d88f418a3c4c91bdd5629c9726b13236951364f94e29d478988d4ab04a18858dac61a4b50d46425e32b16a93512f192370d66bec2ab0990a264d4857b9172168b9f7194059a08584a6c9312326efb4d8fb49c6c40509334954289354a3c23e02848c146c43c25f6732264aaae4ac9))
(br 92
(k 6 9 0x2164fc44c110a4056e46c85840d3f3d88a3d6b151113053e80c345096a7d8973ee3224c7da6cea4648aa843dd26b53ee564b42d6330322e45e5b0d26a97a2e4b62286bed3ed5)
(br 91
(k 6 10 0x226a52746ac8c48e4a1272b47481b96324ad2380ad41231966a3a86bc48491943666354a527556435e2212e564a6c58a265292d4756a1ed1d3dc84cbcb172889be48cbfc8cc0c44e3a72c35aaa1)
(k 8 13 0x13284a4ae5055a849b9f639448dcb0d4ca6e3610378a548a8f73c453c8e3aa113625ca726e464cd3f46df70d09b27d3a10d509e47da752e14f230975093653ccd0345c65aab10cd4fa3a7c925404e513a3ea7d1d888f90f93ec944fd1e334ce16495a76a5a0dff196a88c849b343ed9b3d8089f19a9ec062b1b27a5754d72c442ae9a27e3607755d34cd4c857083808737da7ca6be50b47c952a0f9475261f28e90b8ca0c6686d7c9198ea4e4a8f12d2371d49a648e92d1067899b251271d3b91540c7b8ce831ee89a4e5640c4e8f23388fa5a2619d9a8319a938cb5542b51f64656a09ebde22fb1f719216888f78cb945893e11392aadcb0d4d844c9ec45f60e652d0625672fb8cb5454c7d8cb94255f611990b550672c354ec1))))
(br 85
(br 123
(k 8 11 0x24a6ac444b64b0b07b769070312d7687b1fe4b132462956e24a8dad52a3048eb54ed5c9ac608a52756e44c55d6b1116a76c6cd54a891b546092344daab53b573310ed202b549a161eaf146606394f54945a92f1916a2d5ea648b52dcb6268f0f54c9032470b44daa42c4296f139288ea64226e58e91356c9464a06ed8da8446d5a0e6ad928ad44d194943dc445c8851fc735691964c6dda1825c8b556c45aafb)
(br 129
(k 8 13 0x5abc44c9da5ac9c869ca5c8b95ab9c529ca29c99135459330d4a83b9ce4290b47a556a2942aa858ead4ed5cc44465f64f5194590d3ec3b9ce8b5096a1154688d11e799e81dd26479e63ab520286bed72d514a465ca76864a74e5868c91134ec65237a88b09e9da795a89a9e5aa9f5cb041dca7398fb3f9434b8a71dc849da6a9f67b46c7dd0c9e0f647a9c2d51ee70ee222b5425ce7f1923b91150d4e3ed092d5ce4f2223d51ea1a5e260ed4e92ec90ed42e868da3223d4388a02b54a87291960a86a7424a19aafb58ab4729da6a8b53945ac74b99e8593244ec745294eb91ea1da9d3d9558e9aaad9085a9ab1921a7a9dac910956a5e26b7)
(k 7 10 0x304d5538d54356f230b14855a23ab916290ab473859012974315ab7918ad1cb111ea3d5922228f728b723c72a5b4356d2e26970ad2d4ed29ce61ec10973ab4b63b4b57aa3c56a229789c9c93879484b1143279183ed723ed5b2149856b9e262dce7458c9212435dab71015a91d76ae42127d93e6e10b0d5bab421b2521aed648569333713d80c9ce75aa54e71b)))
(br 77
(k 8 13 0x25c42486ccd2e39e36cd2561167b92f1972896bd59212a9708f0a57a9ca7d8cbdd5ac11ee1825694a6ac644c8f725daaf1998f71164b9257bcbc7a9ca3961a0cd50c95ef071ca8aa3a8683fa864b1b91ac48691d435aa21b073044352ead08ea2d424bb5666b91092e5ce2dca74243d54e23ced88d2c04ed552d86b265e15b2d21ac960886cb56f334b86aa3a4f25c445dab90ed8396f2311e3d4cd2749ca3a975b8ad3b5723d43eb9583197bc4c6095a6a8d5163334d5318b1354cd29ab46aa2e7e172d50ee4354ec12328697223286b55821196a9ec465aa869db2f56a5e66494d5222445aab9161515593284955a5cc45da6ab05ee02b491b1a02d5918ad39cdc0ff2d435724355ae7060bb5723b491c94cd56bde36fb)
(br 125
(k 8 12 0x9984ec650d819eed50a7888f725ca76aad44b8f714d8cc0daa8690d08586c0d4ec121219a8f9687b4e4d521b4399888a42ed28625d830d356063b4d51116a87347a7deead10325443606ed232d5538929038685094f3340e32d55884664a4b4ed8d901465aaa1222609194cdaaa75a8f73044fc3440cf71ee2213e7960bb49684d6da96ccd038c8a6bde022669f86b55728b12122690c34cd8188cbb5ee21ce745c43929465eeed1173990e89c948bb36363dc3c4f740d2b1126a4c92b495014292d3b4cd265431b09ac6d42d511999919486062229d23cd57b8f721c21d526694d4d489c950a671133fcb27f11e738dab56a434959eeed095869db111134860699876959869d636232ed7bab48990d9990d8188739e367bb557293)
(br 129
(br 69
(k 8 12 0x454f54650d1cab1182264e74991eb5232435ce242f5435e209d3c4e3071199d89f88a3d6a294cd1ea16646594b147632b511966919729ea86b24f15b8b522ae53b49099291bd4274ff7a9cb190e58c89d2469564c3582a71e246497c551d83883a3273a7e361ee66c75196a91b1ea8aa3a3c4e748e1b071ea8683ea7e32d558a849084f53ec1355078a8750d63e91e9f8884fb546aa846087ba7d1d47843a7daab509f60a224ed336aa5e3210b011aa6723a6090d4760ea72de461114fc34888f55bc75e2b9)
(k 7 12 0x2749099a89c3490a26668a73b4aac265247489d55194e8953341ed2f1386cec668ed4ecac4251939d9a3351339e1a76c6c8d90929ced3d8cd44ca108527626212ad66d563a1f4a115b0929e3278adc2b4d54b9e24747d29dceb923aaf91d78883ab44bb548e9aab78c8f10f72d96f1920e1aa5b5bd7c3563a2546aae4ad23e22e7958ad23af10ad1ace62849aab4b71911d5c9424451d56b9e36b5))
(k 0 0 0x0)))))))
(br 91
(br 117
(br 98
(br 85
(k 7 12 0x46ca390f53c8c22b01918e524b0fa5884b9484a071d9e9e48da4624677728505133d8ea8c8690321e86a15092067fdccee3248493256e371d449093fd039e9090e6728a3d0d233bc3cff14e84c0d5b2121e494398a70191bdc10a4b141449663a1ef1d4f59249486a4b230f651cf742c755b13)
(br 120
(k 6 9 0x1470d22681a0f3913d8aa064960e4961a9115e4b53ac924a3354e0eea529c9d13b134587714ca733492c4d270f107a2883a068b29e7a9687b48cf929d178690d28a97c1d0f12645c4e4aad)
(br 100
(k 7 11 0x4be0e9d12f92c04a2a52276421ccb0cbe5a4a439cbe4a25c4bab44b91b39a767b0927220e978484cce64bc044cce70940e5e13293133090774ec0e422729325d038992344c99a46899eca0a66849cdef1d)
(k 8 12 0x44d4e85455032829293a23c774c9314954d12b496a741539cca091d356aa29c5340e9a22b418999a93101a08e5404d64047ca1a8094e66405ee3dc2991d7b9cc898a6938792f25e8b1fe2b6034121a80ccc475ee86c5c475123dd5a4047ba26ad97c265a97056a573344e123dca7919333dc3e696475ee97c244765e7ba647b89d3de46a7399262124cc7486a3b071092130d0de4b53251e132f9b90113228b3f53c36467751a8448dca9682059a574be4a51452e5f2515a4951b72cf44bd2f2d848459146d0ce818a89588d9cd5b2514d33657157c84bcf44792ecd081c8e8a2473d3dd13132cd8da2c3e48166a269327a41ce64ea8e3ab5))))
(br 80
(k 7 12 0x10b1328af7153252124644760e849ae5e41d197bb949690f9281be5a4b5471743d137c85a8f992cb4928e5989f62a12e39ab48aa2e24d6a2754eff16a99c0c3c96289c3c97a06e58c9191271311589c1c37947226935a91999c0c9c923429528395d4c61ef78e93f1e4e51ca58a266f1572514b4dc96d1d471710a24d225191972a9e1ad5)
(br 92
(k 7 11 0x1364650d55b948aa1a4347291387c548a9159990d8bcb52e22691a9d561e48aa4c8791786a15e2bd14d4b50d459261f4434da3ea5a9f25a4841b516b18ca1aad115466823de2ee50a095e42589267bc3d2e2b481a1f4108587a9d56d5)
(br 86
(br 100
(k 7 11 0x5544250e12697898ab0ea3ea3deeb52aa9687fd143fd164d9263fcf747ad6325149988f5acb602cd2663dd09a282ca2c399093dcda8f093898aea92937b9f56a2135515656d1f1320e24d3381a02cd0931cd133e8931cd1ef742c74aa83a88dc1c97c250a9b24cb219a89c6cfa22666a4d1f25)
(k 8 13 0x49a2e5388f16516cd0a74991d4b52247866d552d4f516d511649843a44b244d1e1648f11f0f66c9445ca713345ebe4f6468b66c342aacd232d54961e2424f453d0e3acd090d548ea434345b56062668da4acd8696c0faa5555139692d8688ea428b919436669d23a86883a1b338c93d436468b1458cbdc1649b3a94b2d6690f0fa86c8c3ed0411e737bc5c90a3a40e324b61b336aa5c4788b24e2622c937b896a4b1112f88a335523c8ca4a7d43845926471252ab1d4d8f11fe6ac6516592367f881a6daa809f27d11b3de32404f7929019687ba163a475520e62926d4dc75328f66ad43dc91a267ba164a46c43450e1e8196517211254893a2070d282919394868e5945c4c92a1e22c8f89bddaaab))
(br 83
(k 7 11 0x24abd22a92b34224931cd7a50caaab32566c347288ec4d0f08587c35aa44c21479869310f32544c3c868852ca03235eaac8e93a23a852748793e795e9214744294a275ab1905987c9421e79274913290a2464b0d66bc44e9fe21f1d455aa20e87af4cd19b1d07bc8d4b43daa7d928e511d274e21ccff3eb54388fa23cafa2e9d9fe91a2cb2cd8c88ec8c388f23e51d479237fb3602b5)
(br 134
(k 5 7 0x26556e5113929334b89178af43c6664c88ebc64acd0919983ca4556d5)
(k 8 12 0xd521ecd1ee21592bd109978bd8885ea147ba3e3ab51ca275aa23b3308f8ec959a4b49d1934d25e959cad51ab1d1aa7ba5e40cf78eb356a13ae5162d50489666623ca592b341acf78e89899cda4b497b3442c74b2206793ddcab532c641ee64c948ea2a92cc57a4c499a3b3d22c489e3256a8f132499a83191aa4ccc46488f87c959a8927a28cf72669192521292a15922156a6b5e891a669710a2164ac923aa9a461378ea14b24bc8e9f35347ad59b011256691912287a02cd2464ce5abd4b93d4bc97a4a44d2f98c6c989094467aff0ce8790f3e64a0af1172b04988758c85ecbe027cb3441e3a88a2a444a5c1c8abe64a1b448e064f5fe59206e58cb556a2144bd0a42583251498e889c6cff5ead4236a6c8c5ec9602cd24a41d099e8ff90b95927d)))))))
(br 121
(br 98
(k 8 13 0x25681836c549bbe636b52061a636c919a818cd44e36e719b0f1094554b3c85ac55096682e8f34b0b6cd8791d23a8aa12cd81a0c7c892889849ae962d49bc267a13aa09f28744e1e4553d4760645480a1f2527e8da9709084a2682425254f5f28757aac648839ce6639e3629a41e821f52d73c5492a9af92060daab849f33d3c8ab2465582756a55b046da59a44561ef943847572474f9456530f18224d571b8988a9b4f906d2962a0a595a7b157cb9d9a8b13f46e3a7c94b12345a74ff06b1f67a475ea2727d7cc6d6a113154249ea5a1dd3a5e92d449a4f92065bc939e92d89c7556a3)
(br 102
(k 7 10 0xa51cf1523a43df239e2a3e5153ecc45195e324e78487d14c4494a83bb61f2508eccd1591892a3a8fcdc9fa068f2467cc6d6a1134164c043e5ce3e56a4b83992f0920e7fa1e4ae12af41884c0c84a3647525879cc43d1eaf25a406664ce12974d9293fc23b2d80d14554b58ec0d16ad)
(k 8 15 0x7d0fab52743eb94ed1155a9562ae0687bd4768ed396621f49f4549689095cfae58c90f07fd04fa4b5da9725a539da1da85a0aac46cd621e3e4644860687cdc58bfc588af1b3ead5ea9b0a0aadea282ab39c7d72844d1655c3ddab9056a14892367d4d88dbd4ed898429431b3590720241e4ab501adfe479569743e26f50892b6421528b2969789835a5c56a2c89a6c56aac8aed1ea304819824ba6cfa50b968249408544c8536ed0973e87d9eb9446e7a43d1b89bd48989712eed49642ad34841e4ab503ec853650b95cec90c12d536113331cab94b84f606ab1ca4551d55ae4f22e6261cf4b16a495ce25c9bb9c42ad60240d3320491bfc5ac6cfa9b1365591d73ae546bd)))
(br 129
(br 77
(br 106
(k 8 15 0x56a022c4ad86b9c2cbc41e4c123ca1a388ebd501285ee16266a44509e472a5e3e1b4ad22a8ea328f458589e4c123e971014769247515ae915475caa10b12b926e73ed048e8ae9f6020f260d561a434919bc839136092e7d8c91d0f272c348ca3a9d22a5563a1cb494a61a4756d44e327d5092f15b2329a9fa471d22de33322213c3ea3e718e844cf7a4c754233466dbc2953f394c11e4b222aa69b4a50aec13e859395434720e8aa4c91a831f27a0bd2cd164648e3b338c891b348ea7af711d51a848ea7aae93d7293d2c9e602b5)
(br 102
(k 7 10 0xf10f11d63a39e2a1ce5ac54fb312420dab584864d2483d5483926b58eab4a2a52516762d63a454fa2d45ad145ac563620cc9454a50e215c589b4fab5a6c64a6a1e515924749bcbc4c67a8aa3a4f47d91c6d6b0108ab9e5e326ba246c910f3244e8de45d54a2324fb0799883a2ae7326130d)
(k 8 14 0x7fc84818c9f50d28208594c361eed21a2755621a3ec8d19ae86d1fe7da088aa43412430f76bd4464da2530f768858690f0ae11683193eb941f43eb96321b447d1b9885990bb49d0f798a423dcae5348343d627d7aad421626263215a88b20ea2883c248b444ea9d868ad07b56ca4526271d4848e9371f64331182a28eb0d76846cfb1d25e94c349fa36458fa76a1a877a84e8fb0d0fa3da1dcac911d9989d22a8eaacf12d410b318ea1ac9279332d4559728dd048a9ca5361a2d44c5825b25cfa89899a5c3ead67a6903e99e464cd2e7b1e26496b2f43901101a0aacb527af116a10aab25cb58ec65ee465010e54050b310978c8a7738e54756a7d0f19988353c3546bd)))
(br 85
(k 8 12 0x32c34e53d4b507ba65ea1ee85768f772a84868ed1164bc364243445c748ea3e97898852d48ebb49ca52f57bab49e9da729191cb31485ea2270f394879929d868f521a53b942828f2567952bb572c10f24484294a72c24a08f6ed56843a7447626475ee850658690d4551d449e44351250d0e7b9cd4ebd07bc75424746d23a36d04919294752148eaa4a51d485e244d21a0ab51648c975ab543c6424acad9493b1a44187356b56462b4793263a39c459464b8bf1d21a8aa4212713484f78ed753222c9d10a295171310191a228ebdc2433b19329a193da687b2429ed363a795388ad4c4f62220e2a6922ae709d23c932f8f74bc756a4f49fb24a9cdc7bc7612c5)
(br 69
(br 98
(k 7 10 0xb3b5507330ca0978e99626474f30f0d58999a19a908d589cccca21a9ea6452a9cf2e7111456c24552325e8a395154ec56a7b1123a8ab9d238dad446d298e87729e1a1131d434f225c8da245693b44c364223698a571d7b8f52230d89b24296424a45555b216a89795d9dc85297a91148d1b24288d8c41cec4892156c4e7a4bca74ce1af1)
(k 8 13 0x86bd4e51ea3961b0f1cae71ca8c8ff1f5eab50ca21a657696a129436967d7a94d274434fac172b24112c93c6623252380841cec4294a5ad36321ce41992651cf152161acd28a4ee1aa68a2c64329495554547c7432a0e91c35ce464a1aab212ab1d14397a0e91c35e223b0748d6a11299c65232468ca5c44eaa869264651d99b9c9d92157533a188920f5527e83d0cb244d3b23af747bc488a3a48c9738ad5aa464237133e92f44c9fb36863351325eab1d11da4913aabb43fe328e86d14e7b94bd424665aa8970ca3ac8c2aa268a44d2f7ac3592ad12976836d744fc750d6a91d0ca56ca533077231ca4cdab194b9e2b9))
(k 8 14 0x4e63a9488aca42b50b1d99c4c9b90719a3ca261e4187bb243eb54a10fab92423cb152e16290a5c9e9ea8ccc4b63352115a62a1a769eb133c4908d52b50d3d483bb6270f0fa53a13193dcec2645091356c247ba262434344d3756bb5921cc284ada196d6a334d539456c249911d6295ab573c6c35476a75423fc7297c9b9aa4b5a85092c569427b648cd1331b1e4e5275ce43ce7284ce24266ad46299a7bb2466c3c1325396ac59099ae73990f1ef3f0f733632335ce87cc4316425899b152dcac90a261ab138e844ccc8ea9de211d89cce3218a39542464c541ccc17b1930491a727b4187b0f71972a9e963147ba8636a3))))
(br 85
(br 137
(k 8 12 0x3d4628c588cb47697a628c556c94889ea96887a24ad0bd4d95a50a464ad50c54c8bd284c52b64a30464cc5db1b21e9c8f564972434a0bd484a5a869eac96284ea1296c7c9ca5af756a5c4361e2d5923dd1d27487c35aa3b496836c361e2246d8eb557208ecfe86969647892f0d08929438be46121e9f88f7bbc4b225a8986b555a23a434448e2f156888c35933f2b649c6c528a523a8912d47512972591d4b4c243444c75730f27a9293b273414444bc765a4f452cb444c741c5e2ad6abdd8a8b1723dc8d94112f2d7bc758aa3)
(br 141
(k 8 13 0x11f1ad531aa7ca4c3d901a08c52b5f32310d4d810d0d3ca6c6b9184d9e4768a13159239cff729ace74b172629162d50d2e4c522e46224c522d2620464a24408b272a1a791dab92b47f86b84b14e73d1aa8f90f98a1a21a8b5c91f12691c355a13245c8c56879193094e884dbc56c7c729926b4c9cc9888b448ad7ca4d8b210ed2d51e28426602c5494ed399313e526315250c5809ac3964a5aa6e46f705ec068276885245422149922484cf4f70b522dea184853bc04454f24c87742b958aa3)
(k 8 12 0xb91aaad1aa56c343261a80b1480a1a5c90d4058a56862b248690d62972e521aada5a5c80a1a2f4992d4b921a8ab167a10672c55111aa314e5929330da58b5434b92228696ac590abc404e55c8436968309952e1ae52721de7f0162a8c98a4a4961a454f5434889cb251ca4062a7a95392a1a21aa7137253d88a9eb397cd650e3d429dab3112da1a9a7c8795563a15a8b29daac5132538a76ac36430f0c58e91d575ea3d46acc47a9aa282898eb169a314ad26c4d95a62984e5928e509921682c511d9fb5429c8b6ace453936116ad6293f575396ac96023145396b531255e92562c744f54e5a845ab4b18e68917a574da9b92b5622f7)))
(br 81
(br 141
(k 7 11 0x232929f46697b314343d63a4766286bc4808ff474e53d45e99b019885e9aa7cc047cc741cd82e53ead48e8504fb0772a1a23a8578ae4429122247748a722147d1f3390b2335f301292215237cc743050739b956ac50f99c85913277808451ec84a5a2661a8acbdca10af72472f8e90d4747c89d4760256c8ccce1a6f2327c9ca80a3ab51153d4f99c88121b498090d3de3a0f70d13715729f5aaa1)
(k 8 12 0xf712e2d45ca5e7e12eb93c4d57bc74ada7e23283999153c52d1433f1f33318af78e8f11aa7aae478b141dd191eef56aa86727b099b55ce78841ce51d5a9721eef162a2c9994e508c508b1edfe2f5e26aa9d063550d2e478b168e3c47f9e24e9ab193d4b91eaa116a3349d4b5e2c59cd2c2952e5a87bbc4b52e4739fe7d25a78c357a13928a7492a5af112d7392578c359a1cf5b51c50cfc7885a9f4a19ca8f4b21a7fccc918a178bddaa9b))
(k 8 14 0x49492ca4b919a92bc4454f973a1e3b4b53d531648f966c6c4c52519b1b2e61e5084759b1b2224c5238eb556a24a5ac749d16abd0489645a9b55a48c4ecc63ad578bdc7690646cff5a92d4a48e95b73c6c92a3a96bc50d668cd07119a598c866c947cc551d3e8cd56ad486b9c1641c59a4e94a7ccceaa8e8999f35523d5af16a90d19a7aa248690d7a89d2d48576b05928b1924748696a7ab24d60f5a08c94756a43ad8f54263e4e44a60e2d672430f52e4b59cc7e1e25a769ea86b243fe721930d3b6235b2822d67288c7e963b45ac74f57b9194b4328bd4c4fa4752d5555a50ca48ea2a96bc48a90f76a3ab903acb4c997c349690d64bfe6697))))))
(br 87
(br 117
(br 98
(k 8 14 0x20e9743d2318256c2c569aaa1878ab64687216192539f743107649f7337f8272fb3c55a8706b14daa971aa3c486c855aa73de467b24a24a89395826aaac1f2878ba163fc859fe7b3dc3c50d91a1623cf19c8f192a1d5a11e55be44394755c2421d1b0d6092343c12e539ee470d13d7ca1a7b8a5a3d6b43c5c56c2c45de24b61a4f62a29d6b90bfdaa8313d5a8954f64a4951b12e4951b2365978c855a4dcc943c90a5c4ae2a86a4a28e8b29e42f18390f21e83bc48790b41de28b12187a9daa9313d4362e2b54e22c9b93743c5c4265aff11653c8d4222a42d1e4ea1c1e66e935a90d21c8dbfca5a73177d84764a890e59e9128723a80a72f72468590130a727755886c8cff24a4968e4b50d052be68f25569253ee731725a869124b55b0b2528b94792c1de2a3)
(br 96
(k 8 13 0x11ab912520d0e51ab47d9194956a35506950ad2e622848538a6838f651b9453b5632354b52f4a71026aa54ad928791463da34ab0a653a0e1b4b136558aba18fb09ca3cfb8bad4ab5185a94f1922492846b94d58ca547fab44a895418957288d56c36464f09eab6228482ad7a891f65aa5464ab64a3245593e85885a8e5ab508d20d2ad5041c47c2d0695a59079e93d2b4aea35eee58c92312d4645693723469563548d2b44f90e9541d9c559f6254ad396473d10f3c851ab51a558ad13e23d0e9541d2e1a61)
(k 8 12 0xa0a2e971172d61629d172d5ff1914e8b9354b4468f240cf56b110792d65a162972d4ab3691b1509791856a5e6628487a354e43d2328e2f0d1ee5c886a4b2353841c94b517286bc60e16a9b08d43d4f0d1e245e1a296aea0c4350f29aae4a9527a8891786ae5aa10d8b84191b0d11b0191a9c7d8fb8d90d8b9153e50122f0d918418f23baae4a951f6b95184952ad510e4a886a552621aa791a348ea2e42517968631ee469723a4364647d0d8bbc43d88bc34ff3c5064ad2510e7bc6d2646d1748d46fb56af4202795a92172883b95424942d65a46c8f2468bbc64a87049a3e5a20c7b24c8f8ebdd5ac9)))
(br 121
(br 98
(k 7 10 0x5ec9496c0496896d851a4957b15024e4f177c847956f98acf4495278092d8892d8a92524a96c0492856c965b11044c965a48d0746c569622c52e2a8dc442ae2af99ea1c41d1b9282ad7b258089aad4a2a353d8882da373d2168311b9e9294f51a8b24a9591b24a45cae7aab8aa548393508b49c75f22362568f5aa4c929ec8d8719592b8592983a2e2acd)
(k 8 13 0x83c640b549c1e4251c743d8ab1ee4f011aa02bd15f6e535445a364a5ca05945c85ab3d4a9723955ac111e8d9012b56a224a58fb9988ca75428772b243ee3292972464b9588fb12380a6c6a91ead23223e3ab951853c64808ad30613350e68d9564ad1f152167d90b3ed464553622b4742d57254aaf48a93f2264a485171162ca3647c540f92dc9ec294a37090814a6aa4790729613254a8d54a54942d072523ee36f927a4d53a24cc994a370956883c94aaa4a41dab1d2520d5a59fc9592c5542cd))
(k 8 13 0x1155aa3d7a60887c9460ad58a494892f45e86b66a54b911d83a22336121fd1ead0ad20f1d66a842b456c5d255e8ad23aa166c35471b1252d5aa31582314c141886a42c9162bd1aa83892c1d064644cc343d8954cc9646cd4d8c91072b41c60f2145b144a892a1a956a884d0cc54355acd49841d2a202b54d861568a52b4408818a82896b4b91a6e4abd1724955ac108192925868d5434aac952a20c46932555031d5089514a3d9643dc355acd51c2c28e1a146bd282cd848c509aab632cd9c884a1aad3147c8835682b66723246f915aa551af49390d9fa46cd92856c34568b90f6ad51af4c51f2284f99c9920af2326ca31ec4d632435f29356b36364344192352c9ec6cf6c588841a371106b62cb4628955e8a356c944f62e484a38cb9582fb)))
(br 96
(k 8 12 0x4fc3cd7b0f1573ce322f62a465cb0311b28d3e8787dc45aa14e7dc85cab92062374384852c4ca33ec79935446263e51151ad65a14f13146fb096a2c81d562711728a1ac43f9171322649df685a8e4aad236858f90a1a4ae539c2d031354b6222362af3a5879c4414e5d8ac0e7a1f71b20c1ca9785d0c29e7b0390823c4796d4f031f23ce1e2227cbcc3ee5ae52b6367f15a25a9ec851172a5ca590346eb22253d24aadb79156a8f34450b96a2e26c5)
(br 98
(k 8 13 0xe6992d449a2c4849695ab5a1a5c458928736ac364efb1ca1aa4564a5b87826696e51ca96ab52e1ca96c447ca4a224a56ac3d171304acfce50f69d13a72a64fb15a3951eb513f4ad2a4c6268b889154744ad1d9f92b8aa2c4a61a88bedab03216455112968aa22899fe4e1cc94a2a224ad92d2c2d844c5517138789ec442d48b9fc7422e569ec5606f30e61e6892b4a53f84f2147c93e7327a24e423cce52b6267f4c87314a394f39f8ad7c9fdf64953d13e72a3b3113d4f95944c4792b3d79c548e95af95a8d55bd0b1f70312ba589fc467af315b0b2729e656d5cff130e25693d484ee3ccad43a4d171b)
(k 8 14 0x11d79c3d1b40c216978ea2239493a7e7980ad41132d5187328d134650d9391107b9fc36064450d8dbec44e1e44c426267f04b53584c4cfba1a5c21497a1c0d5a05396e1f1324efb2325ac0daa2e48690d496869516a7db542556a8f10e428fead8d847c948494f0317243d4e3e5154a9cc58892c3d4e3e5092c55a7f12747c96a2a5da09271194ac3d139aa3a977991546cd53e485c9486a363cd1b8cae45291b42df62964a424fb7cab546bd))))))))))
(br 95
(br 125
(br 131
(br 114
(br 73
(k 8 12 0x439ff0910d42c141cc85738859dc647c827bd5fe2669fb9d4721e9fcee3246e2f31042c6e0a4ecff8488519259a9b4b86cac314b91c45793d39b0485739452373d8b94b27b1b15aa0a9a2b6372b0a69cd8b337fc8426e8e2bc57a76a313b458e745d5e611cea3847abe2e54c51c347aae4d59d93e961538da66e711b7cd1c8d8ad28c519a64f2be9717032d9e673b3988db9d472369fc5c7ba673b42c941c63246572232971fdaa13e97868ad13c86cac9e95a86a7ce62b64aa8aa0b4c5689e730e25352a5856557d4e0e35557cac4ba7dff27)
(br 89
(k 8 12 0x5912265152609aa12ed55ea248d9aa7a8ed5348dbf4d55092349e1a4d23ea393e4c497c651e2929ec8e3649d091fb3125e918d325e8f196a9c49f8fd98a322324663e5d1ee8f8f793a7e8a2622c67b238d89da8c9713b49cf6439fc9fa37478691f4fcd307391c6c21cff276aa5448e3ea3856d1ced4f8a5a8a514e621d5293cbce747857d3651cde51d0f238d891dbc9192721e5e7f1624f90f478680f69b91c6cd312f3fc9dab25)
(br 105
(k 7 9 0x17447a1a485735923286a049390a5494b21458a5ca9458b11fa86a8492a1aa931a1c2e9454351a4086aa9ca5a8aaf37898a4a85263472a6162976acf50f171050c7098f884cf47ccc6361ec87938a30b54697aa6a7a7112e45ab642ff)
(br 81
(k 7 12 0x90ae452d930d0b7cce1a5ca36152955245caf4df230a99fa36a58a2a34c717155526668b87ccc6364bc31d2c31cce42ff26221632292ff9087fcc5234861a12345ce3314851910b2524292ae57a4641752b3d49492bf45251a4f4a5c952b0d64b9c9284cd2a733b48ca4a81a283b697190eda5c95215c98327e496974704f9dcce1a45d478d899c85fe9f)
(br 57
(k 8 12 0x48497c3c7fc6c2863723232879238dd1c21e96262ff48e366b121a589f87a9c354b11726aa8a6f91bdc28495588a91532f3d86d1ec54c8d0e3b53e41456c243da470d15b217f91920a90a323edb429cb1b79533d246fd73ccca9a764edee8d892cee6628ea1881326a71b7383894f211210a6be4574acc6a71b21286a43337f8282a6a7b6f51c9f1b0d5378acc94a93d8c7331aa514d53dbde469b10d7f8a77390d19319193214f84393f2f040d150d4fcec84a422c48727e1aff13e2336d468a99eb9e6643432499bb53e4cdcf19099bb53f250c94f8a773886a7a9529c4a94ead7fc86a6eb)
(k 7 13 0xa94cc27bdcaf1365784aabeaa26c95739333dd0a4cd1b0878d972fd54a2c7ba6615f25a989f4fd2128e9d9ff3315e46c9f234d87ba7cff0a98d9ef231ce7f8a127d0a1fa871ece754ccd16532767385c90b1948454c96a625ca97f94b1237b890bfdd6851d633aa4485fe91a5d3624a848ff50e42eb25e4652125f25a9c3c91bdc39c90bfe9610e569624fc344650d50b544354256bfcb94292554ccd1663))))))
(br 134
(br 74
(br 100
(k 7 9 0x10f4ccad1e4928ba56c244ce464789356c6cc11090da46cb2ad499531ec1ee5e85c9d667f0cd25e85d2e42154c11e2399e6660de9f954929e44f9260ab49554dec1938c348d178d93327692d2c594ab270e63fb3612a3)
(br 86
(k 7 12 0x4cc998fe21ca74598c7f88753829e8e9f212ff759cc29c638b8259ee161cd9e22dfed30ea3d93329cde22461047379a43d8de594693342c39d1d3ea30e698a7a52c6f2c4ca4953d0df3178867cf63221237a2519aaacc22dfe578a32767f0af599ea9093c61a58af28c59a167f9393d5451b34ca327643a2caf7890a2d33343d1b26643d1ba9a1c3fe4e9486916662f5484e693)
(k 8 13 0xaf1cc9999e34c8b1aa735386090a633fd8c458a8a4da70b0fe45893428b124d83210933f8934595f4d0e6698cf24c13c6f9fc2d162c4589668f126993f89312699578eb28c264a399a2c4b8b324d160a6bd51cfc959595264b1ba39d469853a66d3438548ed51cc68b162549cc9995997b4d9e031a5c7397a9c4bce6cf094c252e29ce7476192951d3b49c3c25d86236b139860bad664fc7fd8d471479fb0d46354730e6699bc48d62599ec69966873f8d3037b04e6b114639b0c39a1d4e256aa8a322e466f246555fe7b1163da1e6628d2b246aca924fe52fd11634cf651ccc5986f51c9e1691186305664cc62a8e8528e29d4775a4ec1399093052e27e93a4c3fe9658c1bd837193c2c8595558e7658dff331e24c525a5d1d469f)))
(br 92
(k 8 13 0x1fc2153654a2c08b98a4b4b4cd1b232b4cfd7aa3054a360a246a392745429aa2a2a5c452551492a8a8f136851a645b54eb2b0ea5e88733cc328e934292f485ea21ccf34cc311623294a2e76936ac3c3992e12699af454666d54587d518730736aa2c6aa5c1d5255ea8e8e9f12e3f94739828a7557af52610abd1253e9129f518a325ca2a4cacaa2a2aa5a654d5911236d34318b237d444688f3ad143783ea9c439ff3331dec10f3f4ccc63993b266733fc9e75d1d16ad)
(br 83
(k 8 13 0x2f45ed15051422bc8b46b14c10319263dd2d16d518630ce6699268507334d0e10ad31cd9e2a44bcf6971cc39a1586253530736a98a429eb3b51d270f07334daa0e69330d8a214154dea3548c110e49b55169103db0c5ea4d5e304e6234c507946af546c9097126af0de1a50a3ea8d7a037a34aaa30c637b4d521aa8d3c4186ab190d53d92149a241f4c621466b54f624c87399645889121526438ff21d1a6b063468733d90e4999516ad1530eda9c3c889ff332427885f42a4d16314d52b4279d651e1e4152f93a14e69f)
(br 146
(k 8 14 0x264b11164d912a9145b0ab2214a92cea2a10a9398b33f8b12a516284bd51d1c54839b0c93a389b11669aa4399a645a865f0f1165e87b2f55e20493aaabd518d328d231eca3b0d0b21d5255443b34518931478dc14f14db1566166c3116871aa9350a4460861a157a51c2a4f1a3a22285db3324d162672f3b4a910a6aa8451d3350b14e6315469f16623684a848daa4e62cc28566cd3142667b4d926bd578a110244b34489124fb14bd51b24aca9a21e9dd64ca51c4988b4fd344cd0f4507f24e2e24e8f51788931667f13e7328d921fc4269aac947a8dcca6927ac93f51ea37f116652521b4848de890fe7da886d0de84a2469a3687a4e7dac8a5422448511665146499161268b3288508b3a90a8f126651d904428af34cde48d3b51c9f84a26aaad)
(k 8 13 0xd5214751a649a4440895d2cc14689348932af2365794733d1625caf1228b9994761843a15a6a909348992a30e64b92b46d31217210fa42a4d1646d4608b429aa7d316669f0589528b998971fc8b17aa39fa364147fbd43565248cff998ec948518a9335172399866a8c51af4329faa92ce4f5523622ca324e6747488993047e890d5532751428508b5894754bd61e3d4769d4519328d08b28ceabd3044cd164fd274cd2ed524e4cd224cd1ba3a153e105489531b30446cc1599fc33532609520f6cd5997aaf2664c82fbf5ea23690a6493a5efd3aa8d9349)))))
(br 124
(k 8 12 0xff13e3fd5b210ad90bc430d4e4f95b2713229c7525662186af2447f9e2ad9eb3448e8a3148da1ea1126ad948339a72713e56c6c6998652d270f1423352746d2b459884f89356c9e7ad5024d2aad8d856b561e15291152ad15b27948ff46d0f0938d8a5d05fead90bd41ab3d93862d0637050cf30d6a2852224428e738da7cda31469a4ed59e878d2c69946549e33f1220d5b19cd3f2714724e5612661d3522282a39cd3f1b3e82469709256a38a34ac9127cc254c6c24e57275e8126afa58a9a7657a4e7ef112678c9c09f60d1ce62474114139d1d6648d4727d460e74749c6d5b25)
(br 144
(k 8 14 0x469869526451b241ff654aab44c95b45061c3cc9668b95e845b4cb30de649cc3788964a8d5b250c93fd2a192952a4ff13eb93e91a66c1446851d8dfe879432826f48cff56bd49e90ba6a2227c31864cbce74d91b61a1464a8d7a22c999cc535e32f14669c5d0b56828d2ac95148789928d932510e216653fc994594625e85a1ccf59ab59a09f7fa5427cc999a7e1727fa7cc9a69f48c9728d192cd8285b53d409fe9f16669a465545186345d15fead7adec2cd321669924e4a24c49abc399e2b34a839b3449a2cbd538c387849a4aaf2cc4a97aa36484592f4d4f422d1a234e7450e71b12e4f546ff29a3fe7a5ebc53e22c42d1612691a2dea45d2313eff9e9c45e91148c38a4d16a713e8d851a7c9378c955ac5)
(br 139
(k 8 12 0x45cfc459464c59a76824d173f10e49abd5a69d142cc931924fa8e9613e58cb324d5a8b9f85796249ab5a7252529281bd5329a294758e960912b51628c1bd5a8b54ca4b194758d1628294d8d47259f8a49722929ed1ca2cad2a56ca47885152a733c5221ccf156c95a6fd02a67a91152c912a54ab49e95b317a8a12827a8d550a44c9149255eaf115a21c599be8a21cc37aaa5fa515410b5d15272b13e15273618549fd0f4728e087549fe83630a31cd52c913e285223f5922a55af512227c4f9b4648c3a3aa428e8e49a55fa6684f9aa24d63510fe4ad055af1928a384a93e852b251e82a97e99b251474a89127cc954cf60b1b)
(br 149
(br 146
(k 8 15 0x78a141b5113b5e28b116932363b5d6c31fa215da12f5a9f450bb50229a38a4c7bd1c5cbb4da730b5b0a528d9096a8ed7882ea9aa113e499f493b5478bb43254241522cda4827d4d388fab51e2c53b42453632542cd40acc42450bf6a239e6651e36a293329a7e9da56ca5451fa5055982c6d0a09339bb511a5893126c342e4e46cd5668399473dd669f1634591b599a6cf0ad94a22599929378a548d93d5a81cd3ef15699a42c39a7cc948c8d95ec37e84d875d4c67d8d16631923dd3e730cf7bacc939d6c376aa44fd3394a3619c75a2e8a514b946d5324e52ea6a2a3741153297e85393e27c93599e4b532612bd)
(k 8 11 0x4ac6c5095a26cd31268b5e93d4ab54354954fc39cff629ab339ec443157a568a7129398737fa548d9fecd9ec2425555878b32a68a13e61bad0f4ce22ed14917a51d52f1aa8a910a598a754a8448d4eada28589833114ebd0e2b3166a16a8a92f4d5153295c873a5ea3a1691cc430c9350893a288d515522169378ca52afd0b99987fccc3f52a29ab6a550a54c6c5cc9e823fc4ac6c58dfe1fa958daa44ac9e7a292a9292a111a54ae42a52716626553499ea568b05))
(br 94
(br 164
(k 7 11 0x648c387bb4245ab0928a19a28caa9506728c27de28b38ad4b2a15da1094b93345a7dab1908da7d0f98859a8e24cc387a5652fd028e8f191fb55488a3bdc51ae4d546d3e1eca998cd324ca98851da67a3a5ec38784aa8c4d9665199c32abd9325)
(k 8 13 0x10b51c9ec2424531788ad3267a43ca3ab4b97e9db2908b62a9a9892f4c4d5aa8c32aa64cbe7b110f1628a6ad425c3895a8b78d55da0a330e8ecda2813e43d1d6617d2658d86970a3d14a3d56665988742d3b49a2c56b4dab190a98793eaf8ad3249f9d955136699870f146c997955325ce18c7b9d645accd306373a8c4f91b4d99a5482ba447551b0c26cc327a4e8f252aa9891b9e856d153343dda21f4d14e4a8d3a5a673d172489333acf74f8eb34c42a2d5b458891b43ca59ee0e355999655561eed19a24422ce248ab5e33d15a10a27cad78a2c56b4c4cd3e1a55a976a89b1114aa459b458c887ae434c8b4a856a2d73317e9292533328294c3c9994b5661f110655693e43936579a68d89b2b49f75d146189b8d88726c4fd8d0f4589b2b5a630ccd57bf64b53))
(br 89
(k 8 12 0x445191fa3f5ab31262356326d2528ca041cf515063e46e124f439d539ec7e2219256bd421d5a59ca164cf65233449c8756bd4ed10b438974fbf6621ec47c14949e2ed08f61992cd13e21c8b56b5632950935688d9ab4b3344fbc68e27cc90339f58a91122cd409111ee9f23e7b89da2caf49ab44891f339463fb2435696668eb24c8778d1d2a0cec354c943b48cb367e8d893d3478d1c7ba370510b93a36f51273991f49d2ed50a325d2afd13f8ca4aed4f891a8f1b0baa6878c9449ca4faf511f49c67ca4ba49bf448d478c8f746e0acd4887ba4e4a525536362531b3ebd492bf42a67ea592578bb4236958ca0a3c51b92b359349)
(k 7 10 0x21e7a32431a1cc394bb497a8e254b98584aa1c6328ca3a1e64b0e52fd1e28d864c2c19ca364b0e52f524e8f97228f3d8dc147a9922447b15a6334d0e3d4fd3b41da8b3aea66328d3e3349f2221eddb0f09e29c8726cce1da7551d1c3b4ce51b258725)))))))))
(br 141
(br 115
(br 114
(br 81
(k 6 10 0x57c7cd1ca19233acf9a38c13e48697aeba4dbc4f8c39f8e63fcc327d2c9294b1873f3d935495314494321b470fe358af3f75a1448ce64d9febb0449769222523173317e9234c497a4749869f2a9)
(k 8 19 0xa3a1542525528b28e9fa6c0f9304333fd4d564d95b524549357bd4d4b27aa58ad5490b4745c4c2a43ae8e9fa155627d3f4d8a5a8e85266a94584d8bf313e42148d4fb05765307fa6a712e4954f8853f5421ff534d85ca1556494a91fe9b2ad122f89aa7c99a2cf610d3f6a6a11faa926e467c8326df5309fa1925436a685758928ff6292a5ca7c448be92972ab609cc4291e1fa6107f9fa1536095a0a8e9a9355064a855585c92a7b26286a1552c315a27aff5d90d0715d96942bf4a09ff6f292af9354fc9d179882c4a17e95b2717256a1417d0a56aee7e2927309a9c576ad7c86d234fd0b242aac24e39cf52ab10ff38ab58293))
(br 100
(k 7 10 0x27a56b140a342c666a2b475a8e4abd0a388898a5428d2b19a28a110a0f6a388a544aab66a25451af64acd26a2a67aa489f24644af64afd1fa334c54ca2615a5ecc4cf2df239284f99e8f264ad12344a8d2b0d)
(br 93
(k 7 12 0x33460b1448471498c514251c15031710a6097233d6a44531183190fb250da45d3596ae5aa1273f07345e5a17c469ce42c16291130467c5c50973357ea7c2e60a2b53152442ae5faa912149946494354dab917e6224a5c84fae5aa7313256a4d9e10f5358c6a9cca391c348696a4359a09386a658a4b50d0935789343c955af9)
(br 86
(k 7 10 0x5319a13f354350a434f989aac9a8871c49549646434f989a2c4f88c9fb2b4a88996c87869134b44ac3493c9496a6acd7ca4c494eb5e82be7e7b13e8917aeb9a85eabe2e27e7b48c9a857a3bae1a12b0d14793c95f2a3)
(k 8 13 0x1467eaf48299a62a4af9136499132a5162467c9d64f2f5470d1fa335f23f455947250f9519c57a28c4585751c8c4954623532f90ae4c93542bae1a334fd20a304cf7ea54c54649a92b0db1a44306667b8bd1ecf94d8a92f42160a86ac5d6214d526695304f95587c9d7471524a9f275c7c2a4cecf21a7c8215630d172fd4a90d3f5527f618c12421cc85334e28b1aa42a4a5cc34668d54150d3f4b29512d4956a62a1a2659af949cac548674293651d163550d04ac7e6afd3e445daa5a9724a9213e58ac113d46a1a51d6a5ebac7ca2e888b51fa959a8b52e4953e46a92542c368ecf39888b5442bf442a2c5a99e7c846ae44167a953144abf582734989ad7d273fc82cfc3f486a6ad5939fe8916a6a91a7eb045ea1af91355aa1a51d355ebad469f)))))
(br 139
(br 73
(br 124
(k 7 9 0xc52f4cd15a9896d2b652f5414335052d6920bbad9c41c577497acb460932a38c12d6992f9314a9454c6030d1ea6296d5a838d1d015e839d655a2d4bd15e39a4eadb089539451af4b0947acab4de2ece52f4b08bbacab56325)
(k 8 15 0x27a9f2c42555e30d428f0396db2512b0d58a1490a82254b52858643562992a23d6523d53d9093e10e93c968249562ad1463950d4299a16a24abb1cdca66a845e9628516a58a6449501a085924a86a16a658ab4db31086a14bb5697a30d536695372949494869fa8297219a569a64a4352b5124b011fa62a0a9288d8092b3d9f8fd414952f45195a6915e51a347298a5e95a9f10157b0eb6890a1255864f9622f44fa02b516abb176cd4788b1015aabca0962bb4c8cd0595da1caf0af92a034127c4a9ea92ac55ab30733fd5a468fd21439ab53e10ab5142cd61b3c598733fd5a2d4ad2555e2a6adab4729254abf46292b05a08c539472bf5054351a18a72aec8510a5f25aff0e25c8fd4353d4a94b569cc9692d4f60a1b5497e8a3d2482d461b274f90d25af527b0549562c1))
(br 97
(k 7 13 0x26af16a9324296cb3132af15e1127cd1cb68716667859a841e5f2678794095b4c62233e6a9f6a84349567a7d0a730d51ca48a152a17d522d4b112aa94c9fc5085e8baf9a38956787c966b13f85ea24b321e80be55e8f1491c43b8ff25428649cb312f854c14c51224fa02b1b5464922cd152e54492d10d2f6c32521a5e99a57202729fdf2a3)
(br 81
(k 7 11 0x7aa6296be43d5027292a80c8c1ca8d1728090d2f5636a946462f456976d55989110d4ab2446ab4a5b944c91abb608ad262b0b94868bd92c04a4a1a2f4ad92d1c4c91abb7c9bc205f27f85712d2f4fd93bdcbb198449ac398eebb13d93bded69f)
(br 89
(k 7 12 0xad122b11320ea7f4a8d558d3c6a9325f0b14a8b1569cc2b5522b43fb554207f1ce8e751ab013241fd62ad4a8bb2bd326f0ad398348e6ad578d515a6a9ccd3a3880b54788a990ab4fe11e1c5011632548ab4354de995da1c1ea7ea464e33da62f54733c609fa5697af754ce6122531aa0fad55a9cd769f)
(k 8 12 0x264ad7ca1c7ba7c879924fb3c3253221cc939542568648d580a842150ead66891325011013259e851f2ad54c8c0fa1dcda4b0ef274f8812a47f95e8b0b92455a224829b5328791aec224c1ad8f927cd6354ad27dee2443f50aa90852d4d5b69229f678224f9439251257ca1d2246ab444a462b5f2a10de224f921491953449257cab50e67aa4428b96a8d57c87d2e47e9c59e27a7160a7d76731424c8bb3e55e1ac202929b532bb08697a85142d5808a12a5ca5dcc4a58d54cbe50e1f260d1c52d4739b3c7e8896a88792a024952d3f472901445ab3d38aed3ed3)))))
(br 123
(br 145
(k 7 11 0x334808809cc8c87ea1602ab2027ba9af42ce4a3f43daf59207358bf55a93cd42557a1eb5f56c842ba924950a15992a7afd54822c85a0d6c9ed6428cee26d661bd174d101254f62628512a809ed1753b7898935c09cca908ba6a1492839aac5490a7b12ac398bf6be2ce4ee5)
(br 103
(k 6 8 0x25b050b382cac192952360b21296a982cd92cd24a4abf41cd3e2a7131cd66adaf8731fa56ac4c335423d6a6a95a525257ea7e8f35)
(k 8 13 0x20ad50951c4b92b50572b049a89ac4ea61ca9aa4aad58acc2ce5623c60bf5ca56c9324e39acceb9a83f5119885cc15821fb35599cc414e6eba9a7c909257285e8eb45ab445b243ad16e517a2155a4c5fa51a7c394cd255fa56ace6a1cc354e74d12572b049a851c15caeb0bd94a562b5ca254bd334990e6ad9aace8e12a73082a169e4d6264153528b4d39a244f8f53f52a5499a72cc472b049a9ca51ca64142f4cd388bd2b48cb352b3539bac314f5789522f4c513548ab44d55a7ea54e64143892a56cd59ab3a9aac3d6a664935548406a6893ad7a11a4a9124292753085558895487aaa5467772872a446aa22bd04acd5fb3120a4457a215caeb4f83269213e959a891255cafd0f59aa6566c3)))
(br 147
(br 79
(k 8 13 0x12d4954d06d49a3f3529a2f54d92a1a23e6f32486a7e9382856976a305190b0d2cc389b5268fb0e6b5f0d32ce5624cb334dca2a2b0972bb8685198669a2469a1aeb21a82ace6a15b351a6619263e95a1cd7b2524a26449946ad80cb423cc1398a4b55760f2931dd470d7cd1c9ea927c8d3728bd2b66a43486a92f926a96a7a86acc75b0c8ca6a354e5464f5a4b4e8e404d61fb35434f921ab329286b4d772f1491827cd8ce626335262808c52f692f95194153498be42b4f5adcd45190a3e4bb6a8ada3cbb728bb7ad25a6524a4b9496be47c8bd2b6b73517251d6fa49353e4e5add3526ff)
(br 89
(k 7 13 0x2849521a19ac99a895315ca870fe2b4e5948931aa569fe6a20a9ac7c3561a244957e9fc9361d7c338d53f84ab54e63549ea5a99618c1354ad19a56a1abb49d1c3f87f558244a27f3d8d515a5da642b44c53d525aae53fa54de0e7471fc4caed0f2307f4a93224456a6412a62cf5494d50d395927f3d847d1c4a9fd8615a730ce4d50d524e7471fc2b5224caed0f2f)
(k 8 13 0x61af4a3be4518eb4892d3f602334fd3d4ad28e56af66a2b45264649c054786851bfca3a02c37c869a1c7c952c30e630cfeab1823fa4dca7721a3d82a4e54357687698c951880a1a7f10ebb10d64a0217a713d4dea39189aa8f1328ea30c951c8d563947297a4d5f215a6d2f4f969d1d2621c525463890e910a35e99c4a89554b2443871498629727f558fd54b95873f0ff51d565342ecd344895608a12c4ad34df347182a68951c4a3c05f2ff4995f09ac34fdaf9fc930937cd1d872b)))
(br 51
(k 8 15 0x28dcaff0f19a9ca21456bc4bb69a7c27d7a72b0c2ae265184d572fd3d52513d6a9527299a26ca95ea25873f08730d7a4f54972c8c2152a6295a223354957a20282a4a85728254a39aa5abd7885590151af59aeb01ccf15a8c34b53d6a8957e95b354f84690b0524aad186cd15661839d4c9f30e6afd54b3c72a92292d52f4952b456aeca92a6095b6c666aa4b350e0a15a98abb4f8cd618525255d9e29f1e2549413559aab8f84f9864cad4254d261b3412b3d4b59a928871ce6aad0fa568873c542425014c89ebc488a6acd4ab559eb305ab3e4a10f051fef5468469255a98a7324a5a98af116a5098abba685ac94728a95ac045d952f5969014957a4d451b1496c059a0877aca433c8789cd480cb42cc7367c955af9)
(br 67
(k 8 13 0x27cbb13e15af9679cc24df267a2c6987334ce5ad92d3344abf4d52b4216da1ab6d9ac359e0bd3364a6295b351354950ae516942c35d64a4a499a2661a0e645db55b3504cbd4ad5dcb5f30f1d667886a155210d42badca264ad7c8f945850b4cad599fc899262a42a6da4950d75a15863c44a9ca851562da8561aa4b33f8669494953d54c8c2b4853e55313122648cd1d5aa3355ab30d52b5e2668b12f50a93458729520f9b6cd52556a7a86c4c3350d2b5f2931ca5a99a2c5aa3d5322da5156acd764948d16d92d344a9523c4a950cf4405251b50abd09f78bf5a73f)
(br 59
(k 8 12 0x2f5d6a32ec2cd763e42b4b6eb698eb518759f36f1a675c3ce69f1663acb339842bac3ae6b131352b5d67387aac4490d6083d5632d0ad89cd5f293075a7ce61caeb1aa66a1a72a25462cca93f8a11ca8515624566cd0f54caa63ec326a4d455af4e5a69820bd80982569cc8b26a3048572aac405ca4d52d4a692a3758d322c96a8c948e27aa4df2ff1a61a65d8e7354f8699865b54822e4a80a6461b3450932d5135898e6ad598c11019694d3049992ad40e69f92a0250b54cd07392ab5f21524cb3454825a2c735893e950e62859a27cb15db544999a549764949539ab41d5234585b61846aa4b12b49f39a161acf)
(k 7 13 0x9328c399d618651cfcc148c55bae1a9509328e7e1cc9b28dd6bd1565189e24c4f60a4628dd630cab24e7ee50c3478ff0e53f96a66b0d36518969495b66b0f4fd26f91a63fd461762146d69a6c69946c39f9821ea80a4ad328c3c9cc6292d7a8a31cc9386a4a4b48d38aedf234ca309ec052572860a54929c4f27375a7c23c9e30c4aaace62d4c135495284ad3c46a95aab3f87327e5eb3))))))))
(br 106
(br 135
(br 73
(k 8 13 0x4d4bd1ff0d3942acb12f8bd15ae53888b4a9b492a1a49e3213ebb22e62ada249690d39632970f79a93525e1acf0ad388ad368851ee6d2025ca5d7a1fc8b2143b9b4cf304809754cd72978685a95a6d156c10ad36a5dca0f54c4e32d097b5ca4a3a9aa19014c5434fc9df2530f7959ca4f8f721e7e4d443c34428e6bd395121fee50b65d94d93c358225b4725aa6a6a7a91386a03277ca3c4ac770f1a694d7fa7e4e07d869274652d5e9cab91357c8b115dca714b84d53e72cc50117a7293f257b8bd27ea9a549f276408ee972564f9cc7f8ff78a2d4e7b)
(br 97
(k 8 11 0x394e2808e55ca5c9a87325e1a1a68726a86a5d2a19c731a639a1c8696d96a5df2a10ce394fe54d4351ce6ab072cc5354b8974c4cf3e4e6102729fc8486372a5c535025e94d17b31729ce5e0819aa5c449314652ee526af93383f8bd3950b3f2522166b533da9c96a5e4c48f0b598a5af908925c6d7287386cbe8e14e4b59f2f4092d11a3e90b3188853a14f910a8910acf172204794a8fd38a5c1e48fa38b94052567844c95ee0e68f8f9b66a9f)
(br 105
(k 8 12 0xda67a1c3fd0e7b1f2990c67f912678f6ad0f610acf1ed1628e7307ecc519728cf86a150ea1098a1af94382165e8b086a1c81979cd9ea725a98a4a8896353d3b54e6a21cad9ff2724a4966af73d87bcecff098be535a6a2292d1d1e2bb312bb354b4308e65d85dc5d0a4666a2247b9767196dd47c853c9cbb9aa64929010e7259a935495ee4b48bcc5254d5766db587345c988cf1b64a33ce633d0a43486c957687135928f9adc9c3e902428bb2150e93886b3cf939a9e5e9f)
(k 8 13 0x13e970614b99e870a1438f945e1627dee27ca167d0c10d6792e879793b33c9ac5e8622f3b0a78b92c3e54e14253cd59e87a98cf13578a9dfe630f9438a77fc4c21d4245d3b26b531ed2e28498a7dee50c4b881449f32f12b7f9ed4e4353529c50e2e7cad450e2e86ac59e7319e204c649535206860ad29e5e87018281a6a9cc6ff33e1a08b89898a6a87a1a9c678a19cd0e26b2f10f4331ab5f20ff9798caa86db68b694f1986ccc45ce25c8f9939114d4c622e9ab3cf939d0d3ebb116438214f143a2e8609da2d4e93d0c539017bd4cc63e49997614f43214bb45cd62614e2633529b2b7bced47276a3ccc4484acd59e7cd4c539f21f267a9d479a935262bd88d0ce6ab))))
(br 123
(k 8 13 0x1490db250a17ec7c6295b1120a0896090567c96125347ec2c91c14495264958222ccd147ae9ce47094acac25c888fd9ad0d3e1029713f51c96a7a80a4b6b29a7da6404ad27c4c4cf958b14895a14c7e8ada29cd3f430c633ce615a8989a3d160de4885b8095a9512280a0415b354b83e9bd11988fd60a7d471715a0f689ab65a2e5fa47d2b48c96ab496a6a244ad91b14568912b52b3d8919189126a9f11639ab513258484ba8cab0894b62e4f5358fa4a9f038946495233f3d896a44969cd1224c952e52ead8888bcf45593e45d2e2d67f3522e2d67f2523f4d12e26c4890a36aacce2ac731fa9fa5c84a268b3d92527f4d51c8e02bd042a866a4a53d8b92330c2b4b50857ea866b1311e61844903354c4449354b96d47178093d1871f03da843da8cab9ec8e0ae5)
(br 147
(br 89
(k 8 14 0x9f1422f53e60d1c0f6814f8ad478fd39d2b1f11e3d839d1d0b43823e325249aa9236c96134724a29a679dc7d3ed311e4365e2546d2127d292671094368f2f4f88724c47d0e95569094649794984a1a4250e61d1c61c7c93728c52b46707561a3c8ba1691bf4a08892129aa057a85cbe029711382a4a668a19683ca54a1868668672be793da543da86022c40f7234bd629513d8287b8983794c7b86a85ca21c47aacaf90e7b13b51e1a11f478487b85a4d5a7f10e2c4194d397a1d2e18b6b24a44d5a1b54985a3d26314388a4a1b2f3eac43891920a8bc94fab54f885a4c4f8e742d0e6710d4f86534d0f2f1023e87d45c5250129c2cde438655049649a3d32bb17627a5ea045da65ce28e85a5480976993791339c23c2c951327e86f858a4c2dcf013d90510d254f2449194250d3e8d340d1ca0aed3ea3)
(br 114
(k 8 12 0x39c7729c872134d48c899fc3051e29ce73d836a3c7b3f87b50c38a026d4ba4c404a74b87f25d72172975ab0c498e2225562054e21c868da44aac36886cc4fa9f5c8ff29c91926975a8498b94bc35620559cc63539268925cf910e4790d465266d56aec30c84bfcee49492c2497c653e2d6970b561a3c7b0971766d43cbe7e25f1922e7f88797c366208d53ad4a17c84a87b56c2424e76978ad0f2a17fc369ad3)
(br 124
(k 8 11 0x930335226753b0c85949848798090d14e9112a9f40586972be4aed6a1a464b4c12564f8a3c955b0949850a448b8958489186a7c3cc058673043a044c98d4e24491a3431a6556126c510e44d5625b0b499b450d326356847a4c46a7a264a78690d31613434faec84a1a434995d96a1ad131270d10d3c9224bc2d4210d4fcbd4ed325a5261a24c3b92a5e9be4a14e4cc352509524c6fa3d2522244f507f98d32893157625b252550b45d1324b09568952b492d8c56976f507d92c243a8fa51d1a2b56f0f347928934ac353e2b4544ab0d147292ff869258bd8c5166292c2e02a3)
(br 94
(k 7 11 0x14d95c65170f30d0a744a470914d8690184a1612a5ca7c4d6130161a5c8090a4052221a9f245012f84a61a9a880bf6476309f1e61a27c92ab6134d1019fc2cf64b4fd42c4f95b190b93cc3442ccf0113e5693580c252ea309356880a4a6d21a8c909464ce2128c96e5e8914d499ed3e09f9da167b5184bc7d4fd242934d8ca1a436169521ab910e85c052ed3)
(br 134
(k 8 13 0x2aca3126699620aa9351a4455962bb0a3488d3568ad2c4c15dc4c28d221fc848f6a334d5a1b455a257628c55926bb60c9412ec3126a334c37926c1488a334d5a5da9c918a1142d398856aecd328e7f0112e25c859ed462ac48a8cf248c7f1222347b56a8c97849821621ed5a1826f51c2c6190ea70a38093f5355a9369a5430d2e95a0212ec334cbb5381ec51a48b24a8a72545960a444c88925d7260aec91a7f0151a049889329d821833b3fcc34b848931535fe530da8f28e51e2f430e63184bc26672f0738b9fe97b05761e53f0d63b9fe3fcf6254b93c856c94999269584d343fd3222573311224491a3fd4724d2ac15189da5f3f22e7fa5f310614a976538a34bc7b998ad36d3497a4a24d2a53b05a69f)
(k 7 10 0xc109385b4c98896c646292a92c25823fc60925a6c1576464494da495830569822438a5d5aa48fd808891b64b099aa7c538fe27d014b860a9c60881a1a7d762027930492a5a3d5224657680a043fd124b4794b8fd3d5829f5188095aa723280a04b5a4a53919495015da7da717))))))
(br 153
(k 8 13 0xff24a88b9cd314788860c45fe1435dc45ce1763f52f1f0b528651e5e6d9689756c64269fa1c48956c466a9f13e2043fd829f5192f09f45976cf10a669a611131cbd773f43851d3e8b089304a30adb79ed16ff09f982815d8bb27da627c8733d172f538bb2b5470ad5c8a391bfc254ea5da022b59e2450110e0beb931aed0214669a05114fcbd2f0d048c7397a6cab246a33386d1ec97b4d0e19c27d132f080c8dfea35391926a33c0456cbc56a024fcf6a37390115a1171180a1c51c9ac06229f47c80a128685c9e456a026388bfd2ebd1764fd463fc8ca7cab3385dcbd0e10e435832f23e03dc36628b89bfd4e13c670a76087191cbc55919a1a5ebb24630485182738c8c189a8dcee5)
(br 159
(br 81
(k 7 11 0x869132e65a81113a3af448c8597c85c4e8e539bc8ca229da7c4b94e097334ee9118a3aaf48ca7e8e29c9772b0c598911ecbd176e52ce464a45ccb616e721617cc3a3976186378952ba449f247017e8c318c5b1764a5012bd8dcb17)
(br 105
(k 7 11 0x4392ecf13580935a888b25c4ba1e8e1fc970972159e5da7c394fe87b5c5c4388093e72c7d2e7b22630c6190a7895c87a3861c7d2e8f087489173f89f2b4c224438a7cad4b9171369717249532875d92b2229f7e8489114f9768723297222a745de20c337a9c8b986970a73086d429194b8b921ab15da1dcb2f)
(br 93
(k 8 12 0x2169713ee71114365e8b98c4b9372321693040a662f1313619d8a5a92f10d3aa3d6207525a3c9311e875691345c408739d46d0f69305117299130cb4997c3532b328644d231234d90e89cbe1a21c9314e31c8c9a8ad92c4df21bc9f21c5895a26a874cb3c1f5625a93256b9c13e6725c4cb9d36264ad5046543cbd67091662ce22292b385856849ab64af98980b194d0ec6631322b492a1d1eb31495856d5764a2665b138bbc409b59b9e3e2cc232ad59a1e5e13e4398e2e26e4621d1708797a9e26e5)
(k 8 13 0x18c72c8c9325e4656a4344aa85220962dd1c5ec44ada8f1747d3e232a70b69c632b52328f9518bae5cac3043a55ca8089da7c85a1cce30d1e2047d0e2ad40480a3e2e16c4468e9f10ead10e84c0430cbd8ca46e597acc18a56b9c4f91f17ae843522ab2de9922e679269f11739c9656d0b89ab4c224c9f172ad4b9471222ce8f4921a992262270d4cab59a202b309b918ad8986f2028759cbc404ad91a5ee78492f1670b44442d474a972538853349780c8c4299b130a7488a751d3e4d603177e86792659c450b05697a87a3c4c4f9112274756c5de28b))))
(br 105
(k 8 13 0x113212988888e52e52f3b44e5aff014301255fa96cd53e26a9f26478a5b4713e975994712a5c89abf602975e94713e5392ec33fdcb1f13e5985e93efd0992f64a33d5b091f2598599cc59892a253ebbbdcb4ce27c5e92d598f17cd1c424b110992a65667ca1abb1424653e4649528566e5438fd1fa33e132b2130d10d84be47cb954e464fd4248ccd4254b9a39194f95abd3e4aaa12177492e65b0d21a14256cb632e54bcbc3e64a2541c52e1cc7f1bd66ada284f6232f14e25d725ad2a508e551ca45269627cbb297015989f2029967cd5fa27c4f05999ea1299fc978be2d6a12b4e217a4591aad5ca5ca38f92ce962b5e24ba8e5b17)
(br 93
(k 8 13 0x44c265cf1f08126612204892269996cbc12353a272f84859a47471ce28cee2e52e12e6559cbe5b0d05265f0d092a92b3979ff0b47e5a47c4c89986886a8a8d629132655b2f84be4849fe3fc31a4659b9e3e39c18d2eff25a849fe9f97b942127ec8dce147237f9054d484be4e509f26ae7b591eb38f925116ad2522c459a666afd0a3a7c389729729838a4ab34784d494b951cb62f631134adfe73873ace3e0cf3e4e729ea6731ce538f9434e54b98c729f24fa8c438714052e26c8773ace5e2b4f54d4679f223ca359c940e6cf2cd167292960bf433c38a7ce68987127c4ba644c8752655a8f5982e502c12ccf951cb62f4b)
(k 7 11 0x434e5304f92cc3965ea712d86896c4d0b5991372b9c9690b1fd6649492cb5f227c9113efd05729c9ee560c5c1115c8f985cb5fe17b194450d10d1170188bf50908730e32e597840692b30ad38a12f9080d1d664bcf961b963e27cad39459986710da569cab926a186a3a393522e0228c4d572c372bf62e97))))))))
(br 126
(br 134
(br 147
(k 8 13 0x203232467f252a387b919cc0e5429cc35abc479fcda4042355ea70ca29dca4a9fcf61424a94f092bca394ee54bb0c3987b3f83d8db3f578a1c5d0b0b996a136b3952e45d0b60a4c424e5a692d3966215e3b9cb2f918b123446b9446a7d82bb0c339d5e555010f637abe160ad254758b91761a168f1ec569932f3f89913e73a448f122264cb2f5dacc24659b9d5a2e5093053e19a891d48d6492324c858b99aa7c9789f966e79a84292a59cd647010ad1d4eec93d8648c115526771829f2cc2acba95488609bc8090191923649ec8ba4c64b0d4e14e7b1e475126770ea3c8911e66b7112e59c24405223a8794250a515554ac8d7aa3)
(br 139
(k 8 12 0x26aa2acc2c49f2666a96b3c46b041873559abc4f9167292d4bc3fa3c9697680a5c15c6f8593ea3598ad132499f472a344f91aa312a72a5d834b2523965e9a84f962ad598a7a5ead679452344693e4ad269560b4c94a5a24cc39a9474bc9ad0d9e127511a649d25830f10e3f95e3952e0e54b89f2bc72a5cb6530fe3c4cd57a3d262c68f13580a5d661fc43d1d0b33c496a64d626932469ea162b4c994d0c319663250189cbc3190b59858d1d0b89a3d1639433d0b5689727d0a536986193e3d4c9498ec49a1661a3c4a8951d696428b33259a4052e09344d2c97252857295d473f)
(br 115
(k 6 10 0x2ccaf25a95846932a3918cf2cd4b97aec4288791853c8cf648cb39780f7233fa16a903db264624e56cd5787b2cc26caec92530b0ad39427a5485334ae5cc8d473f)
(br 135
(k 8 12 0x21c9714e4bb0c30e624b931a1839a7cc30d24fa249747d1c2a49910ead2987322e864fc2a4954392f533db3c298c147860d4d5621ca723c539ec498e5b5aa623e8e976195312a9fdac54a667b67ca45254e4a50e132a710e34cc353976b20895d99e998458e669b3ece8719e9710e6199e59cf6a79a8bb26c731164b94ecf1095d86d25cb6a86a9b3d16870cf2d8cf398851fc7353895172e54bb0e8e33c45c4c679cc53b0d932f)
(k 8 14 0x12e1dc8b0c697a1ccc2863da1c91a9d162b5a61a6ad12d4d62691c052f3f0e527e9f2f5465b43793e91182459235187b57ccc2266f33d16324af30c899874751cfcee19e17c569b4bb9ec5887b54b3cb39fa2c9f966af16648ccf99aec5d8a172b4d0e12ba2b4c3d8d3449834b0af918c96099f3303db0d5e4cd2307baac4d161ca852b5a61ca7b30c6187b2bb25473f5394739428e8e1d5cb3f18272aec5d93e72b4c888459d68e5d842a1c8d24688af6029b18640516998655d8ad69b3d2f2f)))))
(br 139
(br 92
(k 8 13 0x13e730e54b89560a4c67982d30699173f928931ca8b126bb948931829f08d7aa5e5a25c9313e8b2ec4bb4e6a234930e54bb4ed6530e54b89a9ca970977b95e72982734985693f251cb290e52b5624fcd5164a4438c139527250b142cd577430e54b90124a1b6da80cfc39c3d1611672a5c45b3cc15d8bb2b4e569cbc608fe304e657872a5d862c46099e9f45846b0496b3d768f0e772891b958620272a5d7a4fc4ab053ea3)
(br 120
(k 7 11 0x26a25cb333c5999e4fcd52b490c324d2e678ad59849a44bb27c4b966ad96867a2c8793e959abd4498c33f8b1126ad27d1613e49ab5a6324931a73f448a2a82bb34c51843ab4299da7d5d8b130cff4b49c24d5a1daad3251f3f599631262c5170f2c6bb34d9f25)
(br 71
(k 8 12 0xa591f22e7f3d0871c5ca58e9217713525eb2d166b195e3061e24c3355e45d467f250958a193b967a0873b62638b945d95a49d3e549caf5968af12e6794f59bdc4b967270e23d4a114645ab626506033f9a8a92f45e9270db4b568b154acc27cda24c368ea9f2c5cac12967bb3c6184fb046d2ce4e15a509b50a28cb354cfe4b610bd234e62ec72abd26518809cac34b8f5234ad1464ad2695608a9678cd2f42f4aa494ca17b253aab44fa024d6561747548a55674507b8fead2bd266183d5cac34b8b112572ab44996295608ad678f513f3dc32abe4aad15a162f795a556729)
(k 8 14 0x304a5a4c60b4c738954facc92a4e34c7393eb3b594c33cc125e9627ca12b5ee93d0c8092e698b393cbc4989690172d2d274b88d12646a55822444892a9f2f56617b2591a8c2bd225895229c72ac445aa5ea15e39917230e5619a69721ecf2cc9e893a4b052a2464ba544ad2ab30f72ec8b9192e855088d24c5da1c39e6a34c9372d8434cbb2cccfb19265790f25097599a649453b9576571ee1264ab04cf162b3b58d324a93ace5e12f4b49e8673568e514472a5cb30ad7292ac10f52b5ca5e8912b4e54a95d4729))))
(br 114
(k 8 12 0x27d5a166e727cc34787334cc35ccd43dc8c4a850d251e5c84aaacb991c14166e751e4e192b325f1f0e792c8e8a0f64496691c9d5612b3d14612a51b9e4630d2f27ee759c96530924e162c3a3a5e20a49e6ac309749cf64fd0f2f0a39fa4e26ca322def235c82167f351259f898a6a85a8c8d2755c4c4b85721e4a51cf725e6a30c0db534f83d92e8561cd44f95343887698a70659a8b196a5d872f5c8a9a8f2528e1b47ba26a735558499561ed86b912657461aa4f624d83251269781ed2ab127e95ae451e92a961cc6530f)
(br 94
(br 92
(k 7 12 0x97a4725133459a7351ee1a651917314a67e4953e3dcd395c2c9a93e958af34e3e34c974c428d4e438a33390b1ec32a1c9f4bd567e7bc4449c215473f34c8b98a5a92845c4c4b9a71f9ac041863dca493a8e4bcc52a2249728e97cc498c46aa117312533f928b127c2250e24d2f530a9a2cd3438bbacf3329cf72f10a214da10aa73d88510e794bb0e6b0f)
(k 8 11 0xb334e1689a3cab43c559e225e1e8490f9494749c25e7f1144c6196251c6722d561ec9778c3e62951925594919329859291573187819d570f2aa48e562ad53879ec24f0baaa56b34a827e8e979ce34cb385a3c57885a46917b95387aad13252164d62208b55cd62625e91c4c2ae27351a6879133c4ab9fc46aa22c519164ba5428e7e459a711146699171315649a6b0f988ab54d3125e1ee5219c8b28d573f058a16f755c8c9f9ce4fdee2be4eb392ab442e5a92861c7e6a25a2268f0f0a99abdc85a5ea619caf22c8fa465064e9512b4cd3f88a468510fa9a7f250732a489a46857b833d4e1e1ec672bca393cd55701))
(br 89
(k 8 11 0x12f454a45d9a630c9aaed0e52d2f1f05195d22559e22acf11e2af34d0e1e28730c9f4bd2f3f216518875d92b4fd5e0ca55cfd2ae70a4b26524d50b25b5326a92aae261cc12a73a9aac948953db0c4d52ae78f8731928095aab0ad928ad0574ac05573f9187309539aace71453dc8c153294aa4b0b95bdc4a4f185885bc45093548aad9a2532f48c7a8f1aaa8b0b2172b2122ae2735569290ce47d0939aac85bc52b27)
(br 84
(k 8 17 0x9288f2ae925c89999caf2a6f780c7c405167ba67110cf2ae6693880992ab7bc4c4f8b96189f2ac7bb0e62254c31494966624a98bc4b9a1832c96a68b4b455bdd9f0f216888c3879357ba472b11144d0b7897242c7b98c7bc4d1e17280ccca9843ae66663015a7aa9de263978988a39f46514e4af12e59f0f12d4c6222b6530b19285895a028d1ed732307b5c8879927b1875deab0b78c4d16284479166522219e3e2e60a8d0538097249491c0429ae487993137b91345a148595e2451643c8742c6133a555642c3dc3c4688799d0a2bd2aab051e1f253e892c3deaf104b94e7b8783dd4742c3cceb96184050a42d2aab07d4fae5473f)
(k 7 13 0x1ec49b041ef2339d1424cad2c4da29ce743c39bdcf62bcb10e69360ca43dd1619d361ed6242d2649cd361ae485bc4878732be4e2a6631cc89123399edeeab0b98290a4452a1b493d1445aacb921688bc67e42d0f44662494ad2544a9ccab0734aae58227e2b64eab15b11026d5661a143d9cdee4b97623cf169c7c7b871224ad14339a543de021cd5a1cd2b535584bab57214950a14399269578c3e6a9f)))))))
(br 136
(br 134
(br 153
(k 7 13 0x2ec532b434c97569927b10a568c1214ad4fd1c4b8af22c9f1168515e45ab427d4e4bb068613e568568ad1529533593874595ea7202973d931192c109fc3a5c12a5f988776087718c9f4bd1d46ff0bb2b50143860aec6789fa2caf3db24a2c054e4fc4fb3c4fb0417e7e27d82a310e4498221ca767a2e8e18cad0cd1d5460c6a3305362347527cad45d1c21d23b0945b4c052f2f)
(k 8 13 0x1ff0b96d1c39c628ea97968a714f4390cbc4595e29d821eca32264bb05fe738e712e27cad2ee2e73acc25d1762b065a12a92c5de34b17a43a762265ca5c90a9e5e24aad15af18bb4c2eca3a3862aec6790e8bab6262f4578af3aab5721dc6295a478f6871665193667a5c1167b628b328d5ae78088507b6495a5da1c56a5c565651875597849a4689a2cf655546a713e22d925d8bb4289f24659b24af3d853c9b4ab2546e790845a5427d164ada6850b0ace4a34e5ead28e8b8cf42cc34ba3c4b8ad116c94ad4e7b78cfc4aa022b50e1ed4e27cc3a384fd1ca74adfe4ac14b3dcae420a6852467b28e7e951465d89995b3408b2150f239fab5ceeb))
(br 94
(br 123
(k 7 11 0x428ad4b9669311eab14d498eb55a34a28b52e4c518aad96a4b0b18a9292587a02c31194a925759662022567a51d3b4ce4aeb55851c9572254b378869c949aa4ab347a7c4aa323c58a2ff4522644e5ac54d491c955a12a3c4ab62cf49d82baac8fa7ea7356492d09fa9cd52587892a6aab01cebb199a89f2acb512ec596d4e027b)
(br 139
(k 6 9 0x4055eb325c8089311ec34b859d4c931e29f458c327ca3a025751cfc25d5a51b4c29d8649861a3d1210a9330d2f0f)
(br 135
(k 7 12 0x14e4f8a72e58735097cd5165c95626aff2ace613e53bfcab4292d17280cd46190f2547a243c42bd4cc63c44d52d0af25a386753d4ce627da627c8721233a9d86eb10b458c626aa9bfc9f39896a6aad498f12e48f61a5c558d330c9fae4f10d330e524b473215736726a52d595de4b534385740496a6ab94b9195549788b2bd59a9c949793f4bd861d767a9cd54e7b)
(k 8 13 0x8926629e265982b4c93da9ea73f2661ee7ea32666193f30d4e4fc892cd0eaf1661e33f1134743b4c78895146c51d68e254f12e53e0d39fbc54531429ce64cd73355693526a4cea72d80a5ca29e21e2c940478ab50e254b9172ad096d4e6b014b8a31722e53d78a7c92a8a569e287073568b9172f14f95e8eeb1012ccc39fa6610eb330c30e96999ed5e13eb31ec30e6a9769833a7cc326b2f256928a2cbc9fb0e6a7b75c7c4d499abc27d2f9ab4d124b521131a3a021d48b56ccc3a9014bc9f9ab4d2e04bcbd7280cd450d3e9795596ab497a8dd6ff))))
(br 102
(k 8 13 0x25caf202a30bb62892bc4ff5685f1768095a9733e2e8b1567f9e213f3d99e8b28c39d46eb648a9c961e18697116cf8b81fea7879ec24de2cf1fe7895a53bae569508f92875cac759eec9494478c955cc52a21ccf0f68f1d6ff5693345c4787b55cfe02a90af0ad8bcb68a12256c5d094785195b177892f7581166924c8730e8e2462e8f2ac5d9224ac7b4a95af19f89524ccf2a717091c067e7b0f625535498398f69555ab5eeb3)
(br 118
(k 8 11 0x2d495113255257b91f495e2ad1e2aa84bde2ad1e2959e89f2ec1ede2ad10e8992851a9caa94e24b0f439ed72a923e5d878c3e4a0b2f71e255c7c43c42bdd561ec9f4bde32556c8443d562b495788b94b430e7ef10cf33a38cf48430dd634cc378cfc5c8c378c3d4f2b1666994695869d146988724e7ef1092acc9549bdd5a08f549f478ab4b95d896c64acc961e3047ba1e8f1121a6235ee7356d14458c15d946b90a34aa5aa28b392bc53f17)
(br 98
(k 7 12 0x4d1fe25ce6ad24a3d9824cd0f3c52b2b0c9a6a7a07b3988778ab4a18c1a9c3c226649ed56f70f614ebb60b9d1628c399e2f70e74597651a241c4fa1ce8a2b5e21766756dfe9714539885559fec14fc8409378ab5124f52d0f145ab52e2049f21e9312d40aed823fcf151c5c1f4ad90851c5c3a9769a8bb40cbe5a7892915a40a5c09948cb502bb0ce3dbc67e25a812ac6489f56bc5eeb3)
(br 130
(k 7 10 0x12b27c4ad1e7f9f44cce296c04484fa2049f2a65ab9145484a68a323caf9ecfdd6117a88ab9f88fc5e8b3d7b84ad727d0a98099295cf6669517215647a1e024b45ccfc7393d535ff33958b917280bde2e1cf2b0e760aee428d)
(br 90
(k 8 11 0x95a5427c78a56562648ba057608f7b9d65d80cf430c4d9d65626c3d986950f6a9878a913f47acd7622e95a3c28e66a6ae421d9e4add65987bc869af14f9f43c53e3dc38bc5661325ca7c47932b39a84c9ec78a7c265e2b3908c133c0e733349327b296398f778acd2a23c679d69f0b33ade21ce6687096438eb2cde29954ab4879760e27fab42b52eb921e5d95b174584ccd44d5d6469c47f9f44bd0f45ce634ceb405fead11a2972b4089b908ad9aae53e176712564f84f9028f5d9f44c89926c044f926348e24cab5664943985992c873fd32ad1022266996699479ff0104b9ce7b99ae5532d)
(k 8 14 0x39c194875c87b789530f6f755c845c9e245ce6146f11cc8a428b92ac3dcf64bdd6f19085528c73090cccf755a166a9f15f2bd1e1cc8a1ef5d9a8752ae4213e4578acc2e4af21e75a667b95f35426ba2cc598f630a3c5791651ae6964ccf744c8707bc8556eb4290925eeb23f3319f0f126558f64fbdce64fc9f9ee7b21e97a56eb22e7bacde2950af3d899b3c8727ce62bc679d63dd66994789f15e99a1d721d659a1c27ea7979ec448554fcd375a7de2a9))))))))
(br 146
(br 81
(br 139
(k 8 13 0x2bcc315a728935dcb4a3a7ef70bb1829f5a8f9568f95ec9c3785d32586166ad3b53e3948915ac13e52648cf90f74aacd7a24cc9095569d42bd667c974ed07559af51e2d42eb9442bb4cd09559af503451ca2f6462b5122ecad282e51497695a9f60ae42bd262f586244ad0bd9185f2a67ee57bca4509922c63e6970b0bd7c98747968bb0bb44cc4738bb4facc254ad4fb0431986409614990151cdef993c341264faed120cda0b245d9ee9f5984fb14b516128f4b49ab5f2f1)
(br 115
(k 7 10 0x42d3e3e57680ad49a92924eab7cab4cd12324eb38c83ea44ad0574a52ac98489faacb980af47589da24c19993f13745918b51f455ab44a4fabd8484c66651dd6851292e68f4b89b944b4e52cc56be69617ab315af9938bd30c66976c90892b4bd255932716664c8e7e2769ac9c3c8a72443caf48a59d1dd70d)
(k 8 13 0x1cb09213293c50d21a434c90cebd379093ad3e3ac8c8bd33612244c9868cf3f61d1c8697a404e52527894d48e1aa584aa13292130d9fb24f6066c359272cfd86a717a2f502858bd119426929f09327d6a569095ebe51e2429aa7c75af5721f3137889319b0b2b43ad3f7690166aa46291942c8ca16857695a9f084d7d5af9232858f984af5561ec2b4bda3be4648f62b5f2ab1f2326be27eeb0eaf9a3b0c3b86f59c2c40426653a547784b24f64fd872f1f2599a6255825d824d2a56d348928eb315a4ab04f984a7e1b271da4650b5e8b30b348d478caf52212a5eaad0b5689d93f91af60224f1905eaae4f090b990c2d3e13f42c8c27eab3d93f61c4dcaf7)))
(br 71
(br 147
(br 89
(k 7 13 0x39ca4d1ceb0f91b55a7f0f9589522a5921f46d7282e9c44c93412c712053e7d5a89113e6d34c269ccaf5e8a966913465170f643926af22e3d66a2bdf2990932329f9d85d1bd35979198b92b859b55b61095ad4cd0d2ad2f62e3d4ad2f6168cd148c858ab62ef11523249166849abd7a2aa2bc99969e25517612c4392647579d4544a8a16a3d8452655689da4d0b0f6212c9619471635f499fd2b0d)
(k 8 13 0xc11b53ebb1566306d8b8609b53e21a9f759cc7395642c5761a1b6c3170daafaad771304fad4b6254e53f8e65789f0f18b8ad8690d72cc472869569762ed3f3f3689f17657c345d95ee510a3995ebd448ad25427cda27dda2555b1706d2be2ee529a2559285c358213e809097290d3c55a7316a22e6d56aec4a97a56abdf29305a9b44256af9398395f2b11caab3f838af421ae59f9b44359a729171cb4d0cf3f5ea245e8bd8091772be55e3e50d16ae575b0c3e4bd85886b94bb42d0e434bd394f92570b4984fd7aaf1f286a85860da54b947c86d49a6ab525672a6aad2128caf485d14f1142609761da6d85c353ed3))
(br 123
(k 7 12 0x4ac80a129f0b3898e50569cb4b89acd26304a5a8a78acd091e30f4fd1c568f13350995b3c959ca51d2b47d66e728e59a570b1134499e51d3f2244fb3c4f8fa729da52cbe9778cd755ac1498a5ab44f9536115a2f4e666d144fbc56717)
(k 8 14 0x18df2728bb59bac4d4f912d5156661b95d71f11367a3e578932cd773f25e30e7e1265dcd6a70f0679cc8c92f86a162d4cd10e4cab612b30f9434f13967f135d85b50f1944c8587330e3f2d16656a26f11ca5e98216a56a7c870e6bd599352b59e25a3ead44faf5f309698e513e61c34699135589b4985da4c5d952d34385719d873f15210e9fd4d7a3b553728ab24c5d8e68730e1a89042bb556498ab24e1ac187d1c848b30a12b612e51f22834b72c7dd6e71f22d4cd162ad598cf2cec624c72c4cb31822c59e3b567639688f8ada5accf912624cb395893728c3304b3b1cb55e06d185ca9306d72b0ca3859b3de28b036a1c1b5caaf4989f096769e2871daaf598ed1922b6b33e46d499daf110e1b526e589aee7e1cc4395e9307f9fb0c2ec732bd2661a24282af49b061f17)))
(br 96
(k 8 13 0x9f1ee918a39ee9f4be1232445a7c938bab44fbb47285da7d0b768539cf3311910b0573bad0f22e314e573abc4153e0faa7729dabba9a043e93643d2a43d2643d8a14e7d2c43dd0f3ea4dca7689110945ce69522e729f239a4d5b291364a88111756a54282af8b8ad73b95260815a917729b445d1622c7349ab4395173a95aed4fae40714fc85da24e42c4c215db0f7284d28609b8ca7ce5429b58a1cc575ee1b64eb3117211ee51e4e10af749e2687b9424d139f8afa464ef956aac8784faee5e09b27d772f093879d627d7677a3842cfc67a8f0f15e3244fa151619333399a627d772f5384f926bb0bb4f9ca56cb469926a8c3e2e0e64aac459a647b0c54c8ad48aac12259b15763b5a62b48514e9539a7c69848aeca651d17a190b3da4e4f0d)
(br 86
(br 61
(k 8 14 0xaf0b93c50d48e663c5d63ae3e33c869e32f23f239f89aa1b334fc9ad4c3192921a94b24e76787a1c32523998eb8f85ca1a78864bc6268b126af3ae7e0e6ab15239a52cf2272f87a9c2ae6627f0d578e54d44f92ab92470d75b9c84a462cce52a44892a4ed265719e7394891bac4edca4ed239fc4c99a52257099d8e54ae46735593b78bdc2bc4f926d33ac698fe2cd5e6525e73868394d39995e935c90d2427ca1b2f788673ac59a44135afa45667f10d9a91943431567099d9cd5727)
(br 151
(k 7 13 0x5ec24f110a9f266113a3cfd233684f9cf5313eb913ef10de7344873226f17c844de28739dd68b116116448db0d4c89924472a1a893ac44de2f94389921d9ebb116449d61e2893ad3e27d9ed308784a2e142648bb43c265234c4c90ebb10eaf1760a6873fc9e1ab3)
(br 161
(k 7 10 0x24e87a1c42a7c3e47890f45cc639aa50ebb1324fcf15883c4da7cc5d0e43436ae53e8b1ce2ec8b9f875a150b0771cd9ea3cd61e10aeb2ec7393aac8ba4e3c5ee434f187878c5e7e2a685a2f0f3dd1224ebb7c839bdd9e93)
(k 8 13 0x11311227d9e47d0f45ea673087d4d1267a4c8b93e7594713f1767b4c8f8bb7392d34c788e6af8b87713e737bacca387f1173f7392326b47036a2d5649cfdee0f949bc50f126f71324587c8db1349aec27e7e3c56667b4e2e2ac78a1a9310e73bac49be47893b0fe21d234786ace4e176ab147878f1435539fa4c57893a4d76f915643bac54c3b90e4fd1e1e24e7e24dee69b3c3c63e24c78b4c78abc3f8e6f78b84998a4cc345462ef193aced65313e67859af4cf27e87a1e5221c9f5c89da1e9f7888993326b139fa466d242212852a6915e873aa691246a3aa68572bac2673539875a14734ab3c44e7e93be41fc3f8e6917b87f93acd5667))))
(br 134
(k 7 11 0x9f1162cc7b57b24458f62ac931ee7e22d9e75c3c4288b22eb33292745c18d3f430873699e59cbcfabb1864f95227c30d4ea97583d92661c3cfe22f0f10e8b9cec9459011870f57a54166917590f2ac3da9cfe52c2033f3ad0f50a151639c891ceeb24ef90a639d2721e5eb35db1407b9fa2c91abd9224c7b27ec30fecf0b657cbd178791742c49a460be9321e86e715e4499e458af36cbd76cd)
(k 8 12 0x7cc247c83e576c52d69a6687bacddb0b18a5aa5a668932ec5dacddb1703d9cf05153019992f4fd0b39d175783e50e40505738873e4ed8bcb4539ce44c872be2f215d8e728f137584859e3dbd4cd0a7908cf3ac7ba8bb61f53152429273dcda7a88b49c851f2bb628eb42d131d70f09f7ba6c7ba4e1535387a55da2a43ad9212133d4e1e9566aac768ed54a427c890ad44c66aa0b34958939a94d90bb61e186458a1224cf5db342ec5dd84da34d1234d9e2bcbb59bb62ef1))))))
(br 151
(br 86
(br 134
(k 8 12 0x2168b0ae57a8d0f1473334c51d3343d166991727e875dc4c2a68b28c43aee7e1dc87999595361f0121e21d7669ae4a983dc4de210e3dd4e1e224c126a7f873649ee663e4891f28d265761e29521444b24378f68d5189f69a9c4b8406969fa1cfe21c4bae44ca9cb35d88097253d2c7ca1231583270fe538952e4a714ec593cfd4627c4fc5c42d2a18d729713ea769dac264872e425c7721ccb135d89f12a9710a39a9da6cf)
(br 120
(k 6 8 0x2273d0f627c9527e4baf632534459a73190bb48b869bfe42f522e45cf92f4e21b4aaaf5722f6272d)
(br 92
(k 7 9 0x12743c21497998d387c64549014853e08b9ac057b2d22e5e84ce6a8b1464cd16951334595ebd8cbb42db17908bd0c645a1e020f68b25c4cd1651a7c998635da1e32e52529a90f7290f8b8973052390927519a6f5)
(k 8 12 0x3b493bd49a9ca8bc049092372c243961215f3510ee58c91743cf942487c652a3d51943d2d0f9465ca3e64e396124d434deae596d862651444d525e9f32d0eb22727b0889bad0fa9cd421e2621ea6127399768759b96028f0f9938c51665e9f27144e5a17623546116b159b9c8ba32899bc9ea1e8ca267b23287a668991359a1dca42d1324f177a843b9421dca93c5c93c4c728cfaac3ddb291091a70f4f90f95893a5b1913596c040c6d328c8b9ac257a13187bd475a2617a4f90e8b1ee1f01123a28adc066a9e901a6c25ca0a7459294c4e67a853a2cbb9ac3c9ea6b27146b4a032d7c845a1c27ce625d7621c31a5d161ea72a5da64c54f55546711333993345831a5da615d469526622c4591a4c98d7651a9e42ff))))
(br 96
(k 8 15 0x43c7fa7cb9232849172cc408bb7fa7e5ac513e4ac9f1217fa36324cd213fc99839cacc9a2cf52a4b45dc8427cbb90bfd8a090aed168d256950bb46a7d73051f24f92712734e5af9a39920f97f98cd387bd41eb2d598a2ae5053d62e1a6f590bb41cd3e4648ca26eb09f29e33330f629cc70f458a720a2e6329f5d893a544aac48ca7d6625b1313e46c645d92da5c5d46e51462ecb328e8e18c9f4b81deaa650bb34d3e850a32ce4e8799242bd4166995d8488737faed3ec511a5888d176852253ee5a48bb3947a98a72acc629caa38988d3941cd1a9f5c8a3039ccd4b51a1f4721f171474f9ca18e1e9709f3256627c5549a3fb2547274a887992f5116e509f5d91649cbb399a6850635d8429cd3ec51221166334e1e7284092739b4d3e06f93a8c99a4e7364a554f0d)
(br 76
(br 134
(k 8 12 0x848f2a70cf438952154ec3012b3f5494f0f619fc87850c3d0196a1227c62a450159a5c1dc53b3480a558625566af09f404c632484c06462a49759891404c98988098c85ace9628e9132454c04315222551364a028720297998cf4cc4392e6310f1387a2c7f819b3faa9f4c548884c9d3e4cc48696548539ed9b3f0b3578a7092668a72a9ee7e3149584c9d920792bd0993a5442a964b93f3e4b393b1602a324e2467ca1c975865a29e420ea3e8b332d2445c4c4ba9dda146368c645d244ba2e369171329d9a1fe89a24969164fa5ca4a4e21e12f908b1e6428484b9d48989722e926596acd8abb)
(k 7 12 0x10f4050518a7ac842ee0a226bb62889aa5ea43cc580cb4a49f2908f53b62e1da66a84951f290bd60a84847e5ab50b396b160345089aa4f92ce0243d134259a768d31768bcfceb0f99e8b380c9e0a0a4c2da7271f30f7aa3c82a02316121ead31ea638790542476c3e561d7054c47597651b14f5908919470110951b141166324e54b4e1ef5031b15762ed46cd7cbfc76921262f90a398a559a485eaf1))
(br 100
(k 7 11 0x17ab33ac82a12909318bd144651722e95768b345dea232899ec89a32eb72ca475876a0a95316424252172bfc90a2ef105d9394b49e620ee29cf7330bd3ba13279188d1ca753345e8184551ca5f539ed1a49095395ce102a7618de0a972a12a739cc4c9cf65d9f89985f30e7f4718622d4b08d30cfcf6a70b327d8a29d7a0f637a9c7f27679167094ac9e9b0d)
(br 79
(k 7 11 0x4347f885868b520a729f49aaf5729727e759e27f89a9ca62a24b30bf3fa385ebc42d65a90bfc254bd9aae52f191fe5c905262ed2027ca932d858ed25a7f88576af6320f95e8f962bfe12314629734d1a68492a426028586c9c8684b9f286d2c2bcfdca2d4e53145cbb57717)
(k 8 12 0x10d105315f23fc9186d1c2d4cd4347fb15f24150d54aec7f8cd315057ca2e5349fa5aa929ac586c042132929a214a99f92f0d3d890a9c62a5dfe435210ffb69c5ce1f34b0ae37cfe2ee501de7e3ac368e45c3164f0d808972324fe1ac5029deb3f86aa41124bcb44bc84c68b89720aa689739d4729e1a859fae5cac3226267354fe3225a9fa669739c42895a6c9e1a31462c646193f37889cfcaf0d13f4d52d8c92d4cd270ee739132bcfe1a75a393526ab33e45854d2166ab9091ccd273ae6aff27e29b2399846abc46c264e216599d4c596c360248445e527fb150113f2ce531908525e328bae5cabd))))))
(br 96
(br 161
(br 134
(k 7 11 0x29c2154e8b2ec5d95a9717625e67471d64ccee256eb253335394b4cd2eff049a14979d853662a77f9311772da3c3c5d9261773187c5c25693a3853aac958ee7aa4c53946637f829d76631f258992938b88d07326a141ec77518e65db1421347518811cd26950791cd2a36ae42548539a9d3f27)
(k 8 12 0x24f190ff25612c53b48c8a29724cdff5d0ff49c9d2b0521e73893a169f39d8a49d0f48dea43dda1ea62a04315ce93aac2ed1ab982c8440829e8b217682c49faec9c1feed2b53e3fd2b3128a5cc85ea1725dc842349f518b95dc9e0b17048577172421768d93c158a1b412eff87cb493a2e87c85eaf91533e6522ac51b9e424b49092d4fae449e42ab09749e5aff8789f2c424cb19eca4569da24c819ec862e24693a5490ae60a073205ee7b17293927a395d27aae95ca2aba8d8ba4c49e765753d8ba7c0859da7e4eab0398951c64eaf498735588d5d85795a9315aab2c85c9575d42b9e32e5))
(k 8 15 0x3fc95314ed17249d8a8c851632f71ff274ac1408fa4cb5ea24ec524ef58ca123144ad237ba4e9582acc3fd2e629da0e28d2543dd272ed5627cbb7fb142669f2ed1ab982c8424f0543d8a2543fe1f2d7abe448cff4a9215c893aac54d567f98c3fcb99685cd4cff908c52e6529387b94254ad4b94e4ce8e2433b48c75cac1cc8b2bcb2a8d4e2ecad18a9f4bccdfe4a45d90a770c61cab949a5c2152699a9e1e0932ac6f489624f89f42bd42cd222ec7328d3ec50b127d2227d0a1351ae51760f69372882a353eb9039a4d233d8ad31456be546a707fa7da613f0b598c90ee3993b3fe661be169f5182c9cc61296398ad6993b3e440a7c132559db25464f1467299228cb30549a564f0d))
(br 137
(k 7 11 0x5ccd52339c26a4261a485ca8575aac3d45e86d7296dee212f91099a8ff96af449cf7434b92db952e930299dd9e10a7c9ca775591743890a6a3bbe449cf94862ee549aec738e73fcee48e7e1ee5718c7b92172921395f2938ba8c9da8e4b5332630f7f8f123c78a4dee1f3214fc78bde2e8b)
(br 92
(k 7 14 0x19eed21e116f73962ef526a85867bd62f2126a4d62e0b5aebb490bd44fceb4594643ce6a592f354f9172673522e43e6aed4a8ed2661cc9787cd57a39c4cd2776a6a9f1124d52342aac27e87cd51239cf69372c641ed2a3689090aeb1ccbb12373a2e93a8caa1cea325e5a10aab12e931ce3fd2e7b7288711293126469ed5e10f4721e3d48796bfc9fc5d170d)
(br 83
(k 7 11 0x4c455c841daf1909353b47cb96531712755873b94f99493524ee57fc248b89a9cd3e3fcf119e75aac7f90f49d3f558eb1ede2ed4a8ed07b224e64b8733fd0b355e84f9cc75aadcb191160554690ebb1fe8b318849ca9722c2f48b3dabd2624eab0854fbac99a1e27e4e7b3989990993bfc75b9d470d)
(k 8 13 0x129484a2a527fc2496c3c1ee7b33dea4d53e4d57a24eab1124291ee772c644793539878c85294588951c5c3e65a3e6529087fcb4395fe78cc43b53555c861e4a4ab1564d5fe9f18af90e7949277fb96122ac9a935559fe9f10a43cf79aaf424c9f39b96321124b99f213fc484bda2bc428c7ca4dca0f578cfd4b45ca62e7107ac3c7f8e57c9e317988f71ca768f72bca31ee8b7ac5e520cf3e6523d5e317908949277fb944a4ff93cf6120eb2bbfc3fcf651876a247b49bc44594615e6d33d268f1fe1ec3fe1e93a252645c94c8dee3dcff7599e7327e3fce7759412574d4d472d1e1e4fc39b964eab8c8eb1d627f175195c25ceba3875d55314a5ff331334fd162bd3f51c2c45a7e49cf628e8bc3d274fd1228c87a2df29312e1ec7375b3e1a95))))))))))))
(br 117
(br 131
(br 114
(br 127
(k 8 15 0x14d34ca6ccc5aa7a10f3da0c6c09a9ea845c9f6830510a56831ab69a15e34cf34b0b127ca14695a7313e97a29674ae7a2573d8dc241073b848aaa7e664cc42c265621c9f073a993ea70c1a887b27e92ed93c344045a55b0d9992f20253c9c86cce8a24ea709fa59cf3398c444049525ea1848c5434554c528603539984becf099e846d4c28e9f22ee226d3da9ccc5c94254ce254c8f1426342bb6620c6c50da21c9f3e8b12ecf44682694e8d5086d5c8a9a358b4d0478c76150972eda0c542147d5c8aa9f55a1624ad5a8315ad3063a3a8e1258ca311a2c4c52aaa0ab4e75353841abc1cea6a715e11a73608bd42a6c828a4a7a95738bd2b6aa8b08573a7e6721)
(br 115
(k 8 15 0x90cdc504eb254545cc145aa12456764660a5162245511bea3446e128c8598e651d2e4a0fb7d8a965978495426d0b94f8455b9927da0860c645bce654c6ca0a67158288b28c588a364a0a9522aa92ecf447d1b848b78c859ade4a88ab446d4584a42136489474b0a3a0a164a5049ea062abd062a168284a4a117131cca4a6292a8e362d4c5146494e6a12a68b1d121418e61214c50b5328ef210a5895b3b84851622ad0b38ea864b0d)
(br 91
(br 157
(k 7 12 0x4b90d54a2c5092e4348cae5166312e2d4488e3094f8a2ab4712e5161451ba2c86a7d4e3dc7d2b6b50712e52e50bb42850b251020ae7d0ed220dd0aa7a989f105555528b21a91999cc5a8fa0faa94588cad450c244347da5c95024dd1b14f0d48886cfc9b97286c55090fa928a184c6d0aa307d848a9458399fd22b3)
(k 8 13 0x1731508f50873569731916626c85a9c9445899c34b91425ccc62a26caaa828b21a39a164b471195a92776854c0449d1b9e83a90b3776a848d9f4214fab9a083ea1a8b0e6809722a48586d1e67050ada28a1a56a7495338693125698ad4938399e47198bb486ccc7697a54499a4f614c4fa2448556c96a7111662cc29d227322c9634d4321aa73d93f10d21a734890d4592c62a4a10a9b25ca19ba1a63a383184d1c4e622c7353d0cd307f9b839a84a992aced626e7d0739b89727aa4a627338ad42a4fa3887150bb43c86b4089134cca434609f440a842bb14e6a708124696292a8a864e2444354862d04652850b25a9c7427d6a5495a508a10e6911093190959a5e6e4047d31428e4aa14088b12e630e20d63fc94eda99cc475424255ad32deb34788f1f48ca2a90a2c45ccc50c94399464651545bb5732f))
(k 8 12 0xa92d4a1125649137686491558bb6a68f1093b68669884ab4a92841167176ac4e6202a140d1425d7a283154151976ae44951559818e674524a5ad4ce62a49e9daa1409131cc49552d3212769458facd1e870738d93324aed5c860a6c609434298c999cc60acc92a8e1a1666d234599f48abb4408e745143768ed4cce61213ed052522aed51ae65e304a31424a91a569cc2d44ac268650d461ac489cd671b06d2b47d3991f419194552551ae418361419331824295aa7399461832559c367651c3250a5c9f44c622b5115398939ceb618cb3282879ce8f251723184149a81324868fb1139ccc51c86a3a810fa56c44e6a70f622c7b5c91549c9392a92c348aa32b93188acbd255182e4a18acbc214718accca4a4a4a9723894f273992559bb6a69f))))
(br 134
(br 97
(k 8 13 0x5352521449c6f116b748d54768cd47862a456e424b73b50b2b256a9c3c54e4a21ea7236919b90f14e9f938548d342a9e562449f09f76d4e6705092cfd22117434fd334f82430554a34bd3349387b5499a9529a69a7e8595c444c845ccd372528caab3f48820d0b3350c5193242cfd3f0b09284342a84495373a90aa976888aa49728c1bd22855e822cca1752544aa42ea4a42a845b94e50a649ba459a1bcb71375095e2bd4e8162c742e516514916698a2248d12a9f24a910ba0a66f929d5462a4c510e4b9063c516cd4c81e29f21c8651cfc51c6c3089fb49464686f1cd430910f4fee673a2d0b47)
(br 118
(k 8 14 0xea28e7e26ca35e89593b878ada6d4c2b54e5cd0d334585091d549d49b88f1cc7f22e4aad59adc2a4c639945428a34acea4ed3149c6322c54cad0649d2b21245c655aff1165994610e7912a495274547b5487928d7b55418554f6a92ce3a2a260a0ca313f8ca2c52d3f43acd5b0b0a7a1a664944a92b49d0aa708524a5ca2c495e23ca0a7b1ac862b4c139ccea64ad2720aaaccc2ab338fa561e64f4d7f88acc4304b8afeaa9e5073310651c9c51cfe160798acc478aab3318245516264c1296a2aae853ca7f2b0609cca33ca1e20c7922ca318273aa842ccd3f828732e68b28cb378c968e9f)
(br 146
(k 8 12 0x146475660deb39b8a39be0a116cdaa82bd2a8311659a450e475470f651d557a26459a1c4c8b343d555b0b15a2b48318a3c55ab328d3254cb328e1beaaa35eb9c5484d905555173328c3eacd221223c5175328c1e53251d22b3628a726ca32aa915e88b1cc244a15ae3ad30e64595344484cecfeb356adc88873829552a4d242caac7434c15121ccb3508851175528a5c96e0fa6320d0a519e57a2dcaa8732154578c4422ca30d260a0c609ceaa78d1d5a4441e6229b03c983114d98c42cf242d0560a0c4890b51d115550560acc0ad3062333a994d2ce762b4aaa0ac1a39cc52c42677550f2f14168e85a8d2a9f)
(br 132
(k 6 10 0x8510a628c594adc5395a62885106304e65191959a553f3b1298a8516764ee8e834291f0ba42ca52a10b1d56b9c4597a27a1cc839dc7c45ca52247c99c855a47d3b2428accd3e18c7328a94a1656ff)
(k 8 12 0x12a7b22c9089f8e8958f98c2458a2b49f4aacc8e87fd1d3790825d3f5113ec193a0c3d866c75161cf530a3cc52742890b052a9f3985693149d0a9f419a622a4fcec56bfc5b98a60845982b727d0a27d5b530798e9537f93b73a8cd3bca9c22c255553d89944516911555489945a0c4191955516ad858731554ca2c1335545a0c1335545a4426cf2555166084198d3255457c14f72b0e69591628b37318318734a91721aaab5fe0e6a719a42a6c8b1161728ba39d4398f629d16910f645ab56e2545b9324291121421a652a790ff254e6c108b1e50620e1688bc4408d641a16334ad88c6451d060de83858551e48b08d254e6c17fd548899a2456e3fd1111651486cd255321cc8b2227f90d0a15539a541ceaa8560c153f33)))))
(br 94
(br 146
(k 7 11 0x1f4c5958339f4c5a9a6c4288562a8c4556639d63324516a75551a54428854d91f554b34a85ba2d52254999a62dd66a9a6e6e6516e61a162445ba6c628faa314659a7e828789b30ca373c6c958af1e6a654c7d3144d946b39b862adc53b0e1e254326a69b23a80a9c8e9924fe02a373a047393e80a1e27cf226ca92144d93f151154f9f44dc7e82b9)
(k 8 12 0x11112a8094b13ef18893f4ac56c8464a563fd5b0962cf49589f92f4ae7af10f1a2ae622192878714ac4cd273dd4eaa9594bb40c34254653a158a0a742b143150a25d5b37328712b42d4c398a1428d0ac58d84296b010a621586c540c74326666194e193334a91329c53a244cd3e539c446c794f9929598857ccc4ab0c87a9d8a08b27a216aa6b99bfc4ce9a2d67a818084ce7a1e6629f43c98c05723fc950a9ccdff3110230e1e4cd92c528e27e7ab99089531457d6e619cf1b1525392a39e0230d8a811333b52a29cc362bc41e5da14e8561ae65715))
(br 144
(k 8 12 0x85a4a4a5c839c6cff13eb9a69f44f83e8b230e1e4fdb5728d10929d1b4f8539cc51516655b822de2399668742c88a364457227f1178a7c34c7354835bc51659ade4aad01e27d4fc953205b9873746e0b255485393f33232c31ce859863c53e166a364c952a3c422d6e22dfea74cc27e9f7888b1cca32ce5e85c955acd1fe6195e3254612ac30e28d11aa728c3a8f15194e4cadc3c56ead4593d3351d186952b4568818ea6566c5)
(br 149
(br 74
(k 7 11 0x7f987090f188b344cd094f91119a88ccdce064d34f65350b2919b1161c54444619ff33a687f8c1445cf3319288b0e7b0506320caaa5e9d88f286a6732a6aaa0a51de2b34f8710ad31906992cc66b25ce51d11252c51119994f0525288b35872523e45488ae4598f7544e75312f51e4a1c4b388bc53e27b097f92729a45c548aa4a88b3415229cf329aaa0a7b21293911669c443e529ba1586ed)
(br 84
(k 8 12 0x284a0a7aa6ae49ea8aa6c044a5724467aa68b91734d07d5ba233d8284469a9f1323d8bac327a2369f2869ab79290151d1111e4582ca2c9b9cc8f8087b1cd42b78ead40e6b75a85a94eb7a283c6221f48564a7c8891142ade4aad0e67f82b4e69f1fe7b08b39add6a45480c1666204c94444490145adc99618c907340a2264a7c52ce623c8b59adc21b0e4acd09f4788faaa0a54d922a69f30de24145b878a2d3f61c95122ab294743d91b151534f96e2158725509451e31128a9b8a9a7de3255689f1fe4f9ec45adc3db0d72ed)
(k 8 13 0xe70142a84b929a3c5119e8b94c4a3a233d5362a2042dcfa3690540cf43c4db4d928811871b14739d4e3ab528a8d9453987898c832225b9927392ab48a851d5a732068a2045095a2864a73a985a90b097f88aa84ad142568a192a1456ad5e2223050fa50c9418c8f459313cc5572ed105455120a9a163b490e6a75085ac755a51441ad53314d3251ec3808a3c6ca894276bc441450bb4c947850c16363b439b25e3490e730d428192b3423a99618808399c47d92a053e1255ba6c40a658a24e39c747888b1cd6e3c53f255687d2b447ad41cc8b4895ab71224951250b0d9a2b4a130c2d51e408b578a7ddab3)))
(br 89
(k 8 12 0x549e325202404479e240a7e4a30c9f24e812a63ab511e9395225e871e29f11e7894b54ade4aad040c951da58872dc4951d48b0e4e24a912b5e2c51922dd5a23292a069647529253255489524aad23e9f78bb4103014f8a9284952229f76820522324b0a4552b711e4452a255029f92854c948891147a5586cd13284832ade8a5151b13e4ed6ef192840a8e51de29f2b44793e0de8f4c8e70ba4cb0c9f40c756a46c78c94928818ead60a1029f20a11b3c48a3c4ca915b84a984891e282a0451e0a30a453f2520a1c63a4649fc164ac3669191932554c8ca3b370b5186959fca425632948b730c9f92bc492861d5c4c9963a4951d56d15db49)
(k 8 11 0x1d5010a3a6a7c788a098ca33c65e29ab71e2872a651a7e22ad08b29d0a29e8a1a6b79283dc4c22e1623c2ca2d6ed314223c813ea8c22d42c35ac749e880ad5458882b546b530e3a142aad4c2456e4f88164a8c1ec898eb0e4acd037c04b946a2229b1b4467a27aa4a84479325388f5ac063a28461a548d95347b364b0515525e4fcf62210a8f8e89ea84b9948b727c325e2aa8a1a9a267b1425693e64a8caaa3e3c4b950b0e4aed)))))))
(br 134
(br 146
(br 115
(k 8 14 0x48c0ea539191f4744396f2384a842ad0a27caf479053c50b518e50e51ccc39ba168f12380a644890b809caa350a5420ec251d13a48bb1764fa8e7d4c93f13f1b5089f2ec28d3e7d14727c8bb08a3a4a449da3a28e8ea10a39a92b88a55e2cd061abc61a84508f242927809caab47853a4430ce59ba856e091d84f2bb25651d2b459222cd77052a6618795992d91c0532c509f156915b89120d2d4755526e93a170151af49b848ace3e20c2ad22b328e4e28422ebab0cb6464b51352cbb2365665b277c95951d1b135a3c4c5e96e4c8bb43c8e122a31d226b70ee4588b5b88322c3bacd3228cb34fd1c518fe8f92d89c45e2ad)
(br 147
(br 133
(k 7 11 0x679554ccc343d9c518cf47856c4cd343d4c1a6a92850a34d1e28441aad325552d34d5a519dc23d562451b12ac12369918a2455a8f43880aa4a33041e58a9937acc479463c89128c519e6aa828992f4ad968bd3b4ad698952b5829f)
(k 8 15 0x2ccde146f118242c1459c768e20a20abb395023045dd466a76ddc3f8ef470f19a8c12160a7ca1ea6ab1554b6229a8539eca32229510aad146ed78842c453526695043a89466998242bb60a0c621479419669912d4196621ca739ab482b042eee6a3a388f2ccd328c41a3e5d8dc305062b5a6a79da7c6093f11ed35483d946a9669ca2a4ac95996be55a15a7328c0e68f548ab20d0a3c546692aa4ade24052b829ec56946609a6f94a83a8faa919a76a3c992b4c119a5692aa30a13060a34de2854fb3c4a92212a875491b428ab2e42160a8e9daa14788daa448b149a8912a49f82b353251ca151b0c2ca691ec96a7e765563a151549d49f334c50fe4893b3d844d463a1d46d2153ead788c529651de296ab5f22b2a89d49f1124f9321946f5649dd8522cd1325656148b160ab7))
(br 155
(k 8 13 0x28c3b8f951a6420d3260884957319cd5a8728614e53a9a363e63e57484d548ad4c84c745195d56be646ab0a10d3809caa947848cab4aaa4cd4c8953958223b235193548c8dc748ec24f956b3c55942122ab2bc3ba851e20a9a82ad56468daa441a1442b14cd4c8545299f87539484a44ef2351b0c0f2b34c95a3b51d1a7014786997b0151856d4c808914c98256acd0e24457952669229928c12269d663ead1a68da14ef0b1f25963a042a6cc6474e75334c54b0e1e1e4853344490abd17a752aaaeaa2aca442147384ab4618a184b9646b7)
(br 135
(k 8 14 0x15a5790a54a644d53fbbaa6ab27c95a862ac9f30476ab450d564590699abb3c0428f6a92b66b3f26b436789f959a1c14a8973809e335a99430ee72aa67b203570a89a6ae292a8cfcf77791a1ca193e0f75361889cfd2b20b436786790e6194c4a8ae0ef67439ee46a72860eeab8984292aab27c226a1a56a650d3e33d86870c5254a654c9fa1a9c27d062548520d1319a42d0d56774c853b3cab27d8233c4763e3c626a1aac5cd0618c73a1a7d5b4709b34cc39f8a99164f9cc4fb0e8e2cb3f0633f8ee4d8f145d1e264a54b9591d073a3a470919a4d95942c1686b7)
(k 8 14 0xcd21cb73c42229aa1cb7aa88782c4c428ab4c95a439012b54e08550b94ad5bc8c10a4c9055495a1767722d431d30e460ad7cd54255464fd0a60c16274718212aab568c32ac254adaa8ad969e2b34c8968b378d5d3e1558ea6b3342d2308f26552399354450a969357887b2ac429529991d5c6095a4c9421564fab44fcaf5499a99aaa5a27de3473b955444e5286215359f87caa49aa1473aba5a4d5e2cf12da1c2c1deaa1dc809cb3f1cb673d82b5ca630f67707756be6af2313e5098252c50d2a66d552d3c53252c486875519a5dcb47cbc55b47438a3a7cc318221cab27d5a33c55d060f283a1a7cc34c854b3cc33dd5459d798e8992b5f2176871de8615a5dcfc5490a5d9dcf72304fa166a8e841a64ada3bc54f1f)))))
(br 136
(br 127
(k 6 9 0x13b50d2b0ad808cd116ad41893d0c4055593a8d2a992562ab275188298272c9e86a715a4145e97256cb53e728a2a7c4fb963e105939ec82ade5733)
(br 143
(k 6 9 0x514b588d569234ccf6a71355155a991ca1ec8f4a99ac31454295a44c954c84fdce34d3e850d34fab439d5a1cead27d2a7b53bc41d6aa2aa7b23ca708d5687b3aae68a51c93a7f554a9caed)
(k 8 14 0x27ca92b499254255015495a871dab7226a72666189930e464762747091cfe1651e26243135392d4fd1b0ad96c4d232bb2b4c8a3c6d86e70d3394f633c875696e39556214ad304829ca7d4f90515b130832cd434cde29503dd751b5452a514650ee59cb55b014c83d9469512b554fc7913ed315ae50ab2027b4a8ab21d1a10a549edca14542a573350d3f0517a5690a4a99e244ad5b82a2cd3cccc42b4d3ef1538bd1caa909fa44a96697a72a9c72a56950854193eb91ca5452a5e89566c05862e4bd11246ab45e95a651524f97234d132e6aa7507534d122a247a0cb25c9830509f538f2226ad698a727d828507f28e7e53551554aa2b49f1e50a9514d54b95db27)))
(br 141
(k 8 13 0x10b9b8c52563eb326aa3c4c215e24396e2144abc68e8f89b216870de3baac1f5364cade6f3312b21c774c90a4ad6e12a5cd0c5b95329b5f47cae4e028e6a42a55228e9cb4310a4ccadce095ac895a54e518a91a6a3c728eea31ca1431d0a1a68a1aca44e53ba5685122478fe15e429952b14942a44ee999bb0c9199e11342c3e8e3942774942c3d6e34cb330c5b946608872dd5a73132a6c54254e5588519cab71de3a16e509dd86859b889a144fa5421542e513542ab5cf09)
(br 96
(br 171
(k 7 13 0x89aec2649f998730e695539db2726627c2567b27d2aa793c64254c593893b16ba0bb4cb145164e9553be40eead31443a566e48e260853b92b2312a62be63e1064f11a6d15a27d2a629844de3a948cf9aa161f092869984fa142446d9a8ca2663b42ab42ed32c512776a66e5a482b48d4fccc4c52972bb57213e9924694a3f094cd2a26c99a443990e4cceead2664cd3651b966eff)
(k 8 12 0x13e5942bb49b94e234aa47c53c8ced11a235164f88b27d4eff42ab45c842ae4999da53ab5fee52663fc41a6f054c84cc1414c7340839a44eeff53b1442e6e247098f891c261e26448cf651a9e4e0e68f08b56873539eca3a6e2664ea37fa547f8ee5ba965d82dd663bb1428dfe9593893c1493bfd4e51c82882a9e4685cdc2160a53c9c91a56314e59684aa7ca793bfeba13e5bc9c2de56458aaa0b274fbfe6610f5590f4fd1c3ba6e4394f23043a2c1cd0a9f53bfc29d0e28f0f55877122a77f8892148ea456ec50a3c3d3e1f287a1e460f9439624fd54588a34fc644fa35fe9584827d5a4dd1a5511a28a8d5699490c14568b73e815c777fcdd1ae50995b887568e51dc318ee45c4c3ba0d5617c93a0d3e39487a2c87a46770f29f1130553a15db43))
(br 91
(k 8 13 0x23b131caff14f0f1274f8a7958ff72d841167554887c557a1162a31d82aa453a459a116892858a26ea92e5ca5d11643c9f20b3f22c7fb954e172e56190f27cb12f487a2c87cfc588a4c3c31cdd42e5768b131487c4c26695a3ae5508879dd8a21f695ea9e128513e28c8b3a90509f51916896692b26e93c74318ee45c3d8a990b38991699872a14729cc7fa2d4e154e52148b769131163990aa784ab4425424fd5a264629cb3330c72c1456858a84ad72c266e0772cd22c5061a458a30c4f95aed42cfc629da7908556b4c42b964e2661e5555ea7c314f245cac429234ad3362c044cd0a45891a4e99a15a6ad076a8453ae50a62893a569121276a668556b95fe1caed12972a9cd330c215a66190930e47730f23e8ee214e5132c5268ed30d722443d8ee851e43b884a153e7322d4f430c3264fe26439986c553cae1f4d)
(k 8 14 0x51c87a5aff1214b68e3164618b2d7f85a66b0f27f1f4b527216439cef108396916ffb5a644593548e7e39de222ce539c93dadfea7216555274b5317fccc9d81ceaa26a831ce1e9f0bb87aae8e5bca8a9d1f0ee22d4eab10a5d895319163ba1e462ec8544c2bca39b90f23738589cc4ba8e0ef19a689743a6e26a8573a0c47d2baa91a47e329507c9dc46a2c9faa9cea77fc244dd0fa390f9d8571064aa6e771163da9c42916879184fd0aab7893f214af4de1621e8b232af24e4de62e510e235194a8779b87353c25feed))))))
(br 128
(br 141
(br 114
(k 7 12 0x1668f0915eadc17b3751867987374789bad4bd5b9cc4f96645946a3a6e122c52f56f1524a2ac9f61896a8425b1f6991f6187559a7d6b270479767a2dd1f5e94514647d351aa91411379896eb93144fa840d73326826ccd095098a8da692527f415ea1448952244e646899a4aa0aa5272192513e1cd0e46ad63e50450647254288d08d27e8e11e915b9cc23f41a6a1612ad)
(br 124
(k 7 12 0x10523ac515a5e91562854922b728cad66d041164cc758a5e89ba8c8f8959ba3d9ac30cf0e69fadc95d1cf749d378e8ad1668fa644d94656b365a11a1e42ca36836128a23e62a3682998aad449d1d5a89bc55276289512254add7a28c91aa55a1424de3ab516ec51375baf4a3a6e8fab4e725)
(k 8 13 0xff49c5aa4ab3141ada4ac52831311d2a5275a8619cca0a3b2762856a7c2451ec3089478895b95b416682448562c752d5ed2492827cb792ab44753e4f50eb5939194144fad44f9565bd059a16a4288562c7433485a0a47255e8b5137998a3a0d145690a0852cadcb34dd6b1d16e2dd134cc9ead5422ac872dd67052628f866aacb759c95533f0ff4f88b19e5b9ee2616a5497aff1477f93349447ad6a69f23a0d647ad59a568cd2d5525eadce615a27d6acf0b55497ab769823c815ad4c66aa6b75989919ab716e9398a2dd9a791378a859ad495938a124e9f66a3d872b)))
(br 136
(k 8 12 0x64c945688f8ead4a691e11e875351b0523e4cd255591347b34157255684ac959a27c8711d8fa056ab31339e847a1c810e747c7435a3e3fd2d47a7c584954085d1351eb35a8b511ec90ff3595b34d1e4ccd38fa7c27ce747956b356cd434cb35a8a5ad44ab35862cc43d1625aad4c98649d0f13ebb5aa3ea65348f254ad0ad4f89f30d1eb55c933266cd25ab57fcac14e59b38b5598b32630f155539872714e61a7f1f5589521410b55928d68b1353283da16aa46a9c95a3e93a5e51b0d7208b98a67154b496cac5a8a34fa5f357faf44a9860b5cc4a2cccf647a1c8fa5699d351a2968f2044792a514ff25a9fa8a8f38a356a59c87842a9cc393aac54ca311b555396a4c51f99bfd7a167270f64fc7c4b48d30966ab0a70e2b525642cce62515338fbfca99161848d5aa3d5ae5)
(br 146
(br 71
(k 7 10 0x28c8796ed305bc764e8facc43d1f5a9276285993f272a70f0e759c7d5b3510b26e42ea72d24f1d5a8f71b493c758a24f0b25b1f56be4a0a6a879410e756cd63e314519525d0b92bd86599b447d0f9a859a1cba2cd6ead97b9427cb7698e75985bad4599a69916f0fa982e8da2d63b27335872b)
(k 8 12 0x2a63ab50a93959e3946b41ab4569527297ab70b76291f72850ade5625e426468719e39586213235ea8c2a4a1314ad7291d43d095eade6e731671f2a11f31f1534de3a96acd6a3e48ea5ab3628cd27e54c91a176773af493a16b319a7c9caa1518b3a7eb53342149ba9af47c93372a8466acc5e932508bd394398bd87d4d36c55ba0428d9a24ead2dd663148f92759ab66a0dac513f4b63ead7c84fd0b1f31493acc2158a59adc216621929524e9fa158aa35e856c9c7b825546c52866f2316f0f72aac2ddca1ac0b59aa0d3f1f568b7216850b787a173124e97a166b47d7ab9))
(k 8 14 0x42a332b0aa98a4faf6668cbfc2f4c596856b944ca1461b16570f035a571523ac55e93310b4115b0930dcb231493e59a08b62be4e5468b95e87b1ca2865a3e59a810b366a3a9f096cddf244dca8d1027faf56a2d4c523a8aaf4e56182e91ae526a1acc57faf61223aa90ba2063af90b57cb14628549767a2844f92eb596b94205660c540ad5f21541962a8b16b3f54b342157204f9ac9ba9c5513998815a8e531462bfe12bd5b88f1fe47a34455f214691be47ca6a40ace5a0d659d4ca9a3c59cde3ab501e63a96a05662349b927b5c75f2c54c90f44c25ab38ea645e8b91ce6a47dcb331139e859a57454de3a5247fa6ef99691f2dc8fa267b2268fa1c96a35ca23c3996654a1c87a66519669f10f44d1e7fa666ab52565e859cdc5ebfe6a26b375148fa46ff72c255b2f))))
(br 137
(br 124
(k 8 12 0x2d48a9ca8e98a8d1e2bd0a18298a4d5156689b9e2b53163a9913166827e69cde3aa15a91509b22e2b0f13f22d2f4cc758ab720a72a3a43d1d396622aca323ab7135669358ea658b1b0e59e91d27a951468d0bb5763a9908b46aad8ac1045d0d2f25f0962897d752109bcbe7b097284598ab71e22ad8b5d07b235ce46d9e5bad63a4bc24e994242a50e1ed32b597a3c4fd4e45a12ab282848cf1ec875ac6e6aad0bb1067d1431d5a88d90278d1c5bcac36aeca5c758a0a173a3c5555228c955a88ea3d42cf0e7304daab7289546c4892aab0aaaad22b75e88742c2a7273de96cf060a1c9993b9cb71cf1b1239f91f4fc3fbde964fd765064eab087a387b2cc97a8e8b5bbc55b25)
(br 130
(k 7 12 0x2366091ecf2364f582e71414f478d24b99788ed24959933d8d88da7f3d8881f51669c3c54d1e69c9c93a1f1b043a24b9a1843bc4b93e85da1c4ab251e2dc76a1c23d9aa4b25433f92aa464976608bb478a4cbd25859275592f24acd28e8e95d97b156e3044c982c52d5ceb31194097239c7387b67ad4a311da4a163688873a5421ccf5a94e22d57192e582e5)
(br 132
(k 7 11 0x2b48db142ad8a8a9114bdda950c12650b2acb76292d0ab51e1697c94559cf355689bc2cb71766489acdd5b2f76acc4bc39d92a32de7a2ac32556851663eadc64a8e4a11b2ad92a3156b76285b9cf1b18a314b3928b39aaad5abd12528c46ab68e2ac55c95119191b15b11678508a35ec9446e6aad13556c45ce25c47a84949158d9152166ea327a9b8b121c8d47ab65ee5)
(k 8 12 0x9b9119facc8892556af449d57212364864a15a495daa915abd978ed15a27e45c95daa915a62af56e2429fc7423e975ecb45ecbc8e82f6ab3f76c4616f10ab2d63a46455c75ca1cee5216679295bbb6861ca3366b190a0b157a728b366872a845aa6aad54c763616b1d0ab59bb5210b59eaf4738b3334bd55cd42a68d464ad738ad6793155b962215b21055d05da33cab8ea4285aa431454b34ad5b82658b1d232a5ab556b31668d8ad5c8c52cd56bd0284f7231431d55823e6a949ec548ab50c759e2b4a12f488a8e49d4752e6aab73b964af7))))
(br 140
(br 114
(k 8 11 0x1372769aa46ad26a4de4725050adca310e5bab66f2f11a26e73cd53b1421cd465bcbe7a26f3548ca0a5eb710ae756c6c5589516eb9978b73066e11eb52c242a84b94442e4ab9996a53b064e4dc738a39badc2156f412344ccfa5a8da254a32e86d60cf6370514346ea661842ae447891a4f3d23686c10b7a091a1c4c19ec6e0a1f430d468d25429cfac1102478b2ac32d1434fd0254d1f5d3e88123ced4aad433cb727ce62dd53478458e73320cb355ab622f7)
(br 89
(k 6 10 0x314ed2b43258a25eb756c6c4acc9122cd9b855a3691182c5186952d64f051115a9da55986314ad739274ad6ef71256288727c814456a7686292ac95191d608c90959fbb55b0b)
(k 8 12 0x304ed33451887c956e60b143b61e2adee46c9acbdfead06299a7690b92b25464158214eff1567b993251562870b7891f7fbb55a33c3fcc3a699b1b057d760a669db11058d7433eba99a360ac12120831cc8ba1bb5fead95a545188f368a37691f11f78c3c8fa3621f5347bdc978c12368fada3e0dac128e86ff5a92507b0c342c6ca1a3dee28dfe9566847d5647a36f70a79d96397ab68f820d6a53b3423e127bbb686ff5694328cc11828d16eed0a34ab3446e123c5da22ca725eed7fab642444cd2b497bb476a8a8dc242d4eda9bdc5b84cd83534085ab045ab4ca9bdd1e2dc8d3b572127a69f48d10a618e6cd8dc14399062d47320e0a0f729e867315a83668a5ac6aed0c302aed0ce6b776bfe569f)))
(k 7 9 0x78c3d0b0ad5e9caff27a324c1156ad15a96a3a99598468ff488634bab57a30d1b0b31ee5e918b0aaa8d7fab5cb091ca2ec61b964a2d4bb2cc8ac6c5dc95322649aa3ab529c2ae3a286ff9ec249195685c955a29cad2125aa348ea6446aac85acd82f9))))))
(br 105
(br 131
(br 114
(br 127
(k 8 14 0x143090a14391549ccc24d62568635490d455422847aa42ad15b01a09012c4b3ab431a8612203455045495a50cf62f4b2629e898a7b4b9092f48e12455211ea3d521568569428d80c7c9ea0214309adc8e820a09f5521f54263105435154f55249ca95a8a930d4c12b0d58b1e667b1418f9412629e87127ad64289941426461425488893ca95a9551e4fd1d4c35317ac799a6c569139895b2126b44e5e27b17504a4901a0c2646222ad22645e1286a22908c34b0f53f6625261a2b6228513626d725894111b551ab3d0da4051b4d50c544f60a8893d5062a15a5ea824698d13988a598d6b86aa6668b11f285455266608d54c04b9284ada087d2d43590e1ad27179e83e89326d6b53146c745e631b)
(br 126
(k 8 12 0x15a7b1271b0b991a6c848a0ac4ad285161bd3624c1232f5055a50ade562c4a112350c2424cb750d0424c8750c5e36731333d9234cd1614e6f14e50adc93958b724c509cd1312a50a1e3649450d04934da14087adc26469705ba864a4c4cf17229d090e72550ade3a1ec11f254355a5c87b50adc50a1e5e22c871729b142285165186f33d361729b116a143c94a29aa86c244a95a354b721d4341919010b724d46b917286ac4ac89711a73a2a7a1ce82ad11622d1a5b96324a9e9c5264f52543a862f4b)
(k 8 12 0x4cc8acad1b040ad67a5e95ab712b5689ead60acf031cd599af6aa2dc356aaa0af64a237410c221c9b42953330ad2868309a694108754cce7b230d52b68a3567a22b33459150e2455ab3d15345958499cc50a1e37172362a4a12d423d6b1b5b8b5678438ad08f92a84b55bd2c2e50d4396e8b090a06664351d24b592825aade967b979310f645886a353610aa110d42aa50f3328a5cd0421e372591bd44d854cbcf64f42a516515414f4f75b21238a4a6aa6e46142b716a24449a856f270a11f56ea99583d63ab545c4f51d53543091424a8c7142d51283ca3ca911e63a85ea254b12a44986d5ba84e725a58a312ab113649498d352ab51254269a5253116e49c963aa10cf2dd179883eb3c5e8fa870fab792aa636f9)))
(br 149
(br 126
(k 7 12 0x95589325084ca555f4742c29cc72315e2c4af2cd2a538af2cd320f14aac478a661627aa2a829521456966538b9282d54dd2e466f091a8ea14597a1c420d625094e8511f154ab0c5c95a0e678d15155091742e1a42d8e355f220a85454495f282d1c9e8a8cde1a27a7150c5c415e217caf29aa18ac2d2a186851722152a4c4e2b12bc78ab57a93086a24b921a5cac4992b516096244e6ad5982fa157ab7)
(k 8 11 0xbd17a49612d50a2add6654849885a2c957a136bd22daa2f43799e4a56ea95ac7463966215274a86f33cb754c14679860dea733c936084364e23d52958284788f2de9b252621528f24e998089326449d2639add431d5a8b711e4996f2708322d6ea95e82be466f33cb72a609557c968e930af29d862d4a76786f0df0b16acf498a15bc9daaf919e49a7a19e4986f24e168586892ac42c4fa455434d0fa588f950845b3d2b3d6a89522e2e5871504db0d0b0d5e90d06fa89632521b0b16223d2a2ab0b868af1170b6aa4d5af1))
(br 133
(k 8 13 0x92be48a847bde4abd1f211f255ebf4909217c892be5fa1273fd0a95266a9868d5434f93f45abfd7a45cf9059b5642495f34d2668aa4abd12a929f218645cc5255ebf68e8329a469256a9291f254c95ea11b49df3255e84a9432914b7c97b257e84acfd172a2515514a9233d4f13f693330a17ec942567e10afd9283790e50bd4fd08b58942ff99d561a9104cacc98a4a5caa56a142c76a8b94957a17250b1cb30935caf5fa30c9929693a7eb30a149b1d0d7ac7429654c6c857a9aa152f54151a4fe3a4957a1424cb1c246996aacc10aa39888552e4abd7ec040766f4961a1270d09386bc62e0def5146cf10699125868f59f9ed52262aabf4a58f1a68ffa48ffaac347d4943c527175e85ea42f722e12e1afd2428b9297e9ea4ce1af11558690d90bfd164941326f93bd437bf43f4f54cbc566ad)
(br 141
(k 8 12 0x92be48aa4abd1174a9255ebf47c8a92ccf98288ba55fa3e4b37a87cc957a911318689892af91534d90abd31dfa0a161c34c73e45b87b28e9b61aa5eb0f1255e9311172a4b392a856a13191926c70c398af492942b37e892acc931524c8a95aadc7c87b0dea32a69b54b0deb1d1e27fa1a07b5bbd4ff548ff5e84abf492bc62e16e733d48bbc566ad13f5e8b748d661aa5ebfd8e08d7acc44c42a56f3f2cd6b1d142599aa5a97b257c88a8e6a10d53f5425697a549ac254e643ace2f01)
(br 165
(br 142
(k 6 10 0x84a4a5aaccc71260ad6acfd532cd6ebd0731014c942d559837c5d2324d8e424a9c9449c5d7afd1aa242b7548b7090c8ccf4cb55662de1a63bd445d42495ea45c388fa32c957a495450a15bcdd6af9)
(k 8 13 0x7cc95153d48a8f992af42f64afd1257c87ea1ab12f454c8b909f2b57f9153f5250d57f9eb2124a7ec5c7aa6226e4af9a3a0c117788af285f3256a9473e5ea45c599174a8877c97b257e8a72c2acc95171ea7ec8c12aa32848b84bfc2cc8b0952f64a7b116b797892bf64622c45c25ff5586a442dde23fe1a48cff7a87e9ea6ab3c3d52eb75988bbf48bbc486a4243521aa94584a2eff5e8ff07fc85eaa91ea7e9aa78acc789fabd0fd918b3979ff0d3d8485aa28f258b8d54365ef12421726ac850d91bd486899c364627b0d2c7258bbf48493d8b8aacce1a4bd3d24c86aab3351e42ff45ab41255c845a4a5ad4daabd1fac79188aaf5fe48c5ec95f2117334f52527b1515a4a97a46821d16a16abf62f01))
(br 77
(k 7 10 0x1053d4789fea3c847fb1c3f511618f19788ad540cf558ac05febd2527f8c33fd223049387c34979fe639667c8ff1fe59d1e420fd48a1e8eb0e7f1318e414d50972a63af59093d10f7a96b1d7c87b1bcff24a6abe57a0ff84a44293337ac3e1a494998b96188592af41bce62552ef913329d37496aa4cd3187c35fb23)
(br 69
(k 8 13 0x21ef921f490fd5eab68b90f424fd3c5f2354ff3c6434718643e5e4062e1aa78cbc48a3ac3adcfc92a8a1eaad909053d5254361e12256c36124f486a143e68e977e9093f47eb1c29c6a9faa139952f907ad04ea282f53fd5b21adc8c568c37a915149464fa9ea030512256a02fd8b87d23458942d53d58e05abfeaa831ea3d5fe24a9ea9a36b55e2ad9087fa0d011fead1223c49eaaaff5688abfe026b1157f8ad455e27d5e8ff22a7ac3c549e2910be29369107557fab61b33)
(k 7 11 0x4cbd4ad15b3f31c495228e89094584bfd5a13d7fccd3f80af448a02f90ad0ff7aaa47885caab2f7eaf43fd2a245425550f548ff56c34354f5435fec79990f1ea789fead23a265ea1e325132f556856bc42b65e8ebd67ea90976a953266929873f7e856a5f3330de2bd101354f57f8bd3f646c711d4952f9f88ed147ed04808fd49d233d91be6b67b))))))))
(br 123
(br 122
(k 6 12 0x47cb30ff42d3e1030b5991d27d8ec118e4746391e9f9da4616ea94d4c7808c748e1e23a61a46a919e5baccc78988f31e172523e4ee1e2e4951829f226ad9098ed510b598509254fc2d8efd)
(br 128
(k 8 14 0xbd22e13f355688f45c19f359baa4b35a896a7ab51168b96a61cd57b110c33e46788eb3e5619e36a7ca93e6768f186b95a83daa45bacc9da5624f2b2573b47a7d5a45d2313e4dc7cb309f9596e2833f3e6768f5ec948b89aa7c22e2eb9428a127c27ce6b356861a8463c8c63973174a88ba466b07b4f9371f16e8f2cd7afd24e8e85096b3b8f847d3e5b1ac48cd633c7325d424ed1398a2e2e22e8ea46a1638286771727b230a19ec4df20979984deb6a326e466b0b593a3c2b49f3d93f4dc7d7a22c9b11618d4f17112476627ca4c8f9423f6621cc8ea4b2747a7c11e9f5a89f5692547542cf1f2458ad4f89f5eade56d5)
(k 8 13 0x3dad4ed02a63ab95a84c48f54966b50ff3dcd55b1114242842a847fab66a172639ff3111e63cd52afd0ad988cf3e5422d4bd2541ee461ee96ad598b33e4bd1667cadccf478fd16ead27e91af57242c5092ab111e51af58e27ea92cc1ec8b2cd6ead78c948e85ea42ad16f2b4767a21e8e8951ed74f19282ddf25ec94952e4ad4785b0bd569ec9b8f92112b43d32f90a34c962c71477892b7ea543c516ad9882d917170c6c70ea33cb795a1ef950b5442d2b6084a9664fa85da27c42d3e9589f8eb04598409f53f110955c8b313693a7d1f255a8b51462569f2dd0b47885a3d672510b59a1e1ec9b25c5aace3a494599c447a253f115e82d56f4d0b559a6a4d57b11085a46bd359422dc9f33d0b4792b1e31348d0b59c955b19)))
(br 127
(br 134
(br 106
(k 8 11 0x12343c9da7a27e63150d685977210772de4642e5e9da2622a2ee433b19e5dc8d1322a25e430ba7a2c4f8b728cd652c9db3d1615a20d6243a5c29a7d77171365d88ba4f354bc2b92615b4d35cde96176f91274495b4d13e4dcdc4495b011f24b91f33d5a58a0c1ee9a3e526959dc24569762ecad4593e55d0e2022b5728b5b8a314c6b1627b1469b638830de9b0634bcbc639ecb78f94d5ad0b26e6e2b4a10f6a326c10f01a59762ed828aa2e2733)
(k 8 14 0x2449f10f76a14215721da8550b9448a1e8093b4faf425cd252d3b4ccf64ed3345ab45e825e16bd4f8c77285ea7c5493e45c3c3b47d548ed14942c254222d72e55b89b9acbb1ec176ed424bd31a5c3dadc85a7c5ca2644d6e8b56cbc22c7b4a895266b94d851bd443d270df3358a552223445ac576525372349da1628c7b2165326e66954f83da5485a7c8b92a5c88d89a2d5ac110b486262b498a8a56b962e30426a8580af49ba6a4de8aad09b9b93756b96671126231e5e1dcc79182aa9785cbc4a856976b9a7c8d134593747c4ac8e120e535d2c14e9689aee2e28c9f1dc4289b22cbbaba1c5dc5c22d0b5689f5d86122d09aaa5c569ca3d856ae51345ade66fd))
(br 122
(k 8 13 0x87a64ad46c2ed828ca3e8da7c569164f8ad27d7621e0fb5b4fa644fb0427cf62dd16ad9784c95b313063611ab921e4fa543053e990f64f9310b787d6d1345ab5ab2123621e8da26a15b88b6a87d6088989f8a8a987cbc5ae5a89a422ee1ed50bb98896aa443aee9f1b4c826d3242d3f2f13796b0425a9f2ee9e898bb27e631b5abe49196a1425aadc2dd13459133dab65e0a19ac4dfa1dc9f126439314553f332464b5f216f5315aa6a7e62b58db941f636116a17e9aa0faa327d82c7)
(br 128
(k 8 11 0x26648c3dc7d5ae521245af45691533c7b15a9f45d6a0b54cd3f352b64691722c38ad6a7155e845a348b93345af42349f98a2e25a46cc516ad11a2b59eb572c444b498c5e2a828a9a2f155e84f91aa92b44f98e27ca913ead30ccc56863d353d50c24a294f47e5a54e7a0e256a7c43d4e62b527a4f6631772c6c4544a96b354c4579734d3688b916a12c22862e72ad445e4e8da5446dca2056a10e45c5d425d9e899a628b13ebb2631b24e5363611eb52862af928a9888b50b951a49c4c51717212a591f213273d85bc8d1624c45a357624e7727e36e55694d2668dcf48c909ad9094b89b91cd415d46d344592f3d147559996b3108923662102469369a08f45a248d9ec557ad5)
(br 140
(k 8 12 0xc10858da226089f13eb713ec1908c18bad44c4c14fab416a9f5b84592b2156bb4968da52d1b5681b53eb513d5a89ead53e7d21e4fa7a9512e29b094a83e94f36cc5230fa1ac7dada5d16ad90827cfab10faa16384f88b50cb44b93f3d2b44faee2ed515a4f8972448aa7c4fadc0754bcd4d625c6d3c516ad979172d6224242b7154fad6363c44fc541b52e25e5a7889f8a91587a2c9da1e24e9aa253e26a8956c2454e2a54ca9a6ce2b52464bc5daabd)
(k 8 13 0x46dcaa9046b55325e823622e554845b5431dfb0f22ebb16a44552e53ecc487a2a7298241498a7ae58d872c84b16a9554c43e4e545872a2ca0b1e62b17ea544bd3d829aa4557a45c8b7e8d52f45e9fac7aa8fd1fa9b2a61e45ca95d84393d3dc6c90a2ad511722d2e1628b98bf5cab91da46dca1cb156a84ccd51721e5dbe41da45a1c7b9a81ed62ed98b95faa11317e8fd769379a86ac44f12232d3f62e0a3a2e62fd11a3dc45ca26283262a325c6a911354fa0b778976d598a2e42ad)))))
(br 133
(br 122
(k 8 13 0x47a64ad25b134c44c49ba631d3b94d43c6c25d479784c9826aa1c6ac8c56952305253552a355326f132609aa819388f12249d3e49d2956cbc939274c90f1b12e43bf45095a15b2d2d71d4cb567eb309f6095a25e3e27c3e93e1f48b3b55a97979494c52f1826accc15a9f60bb64e126ad11d50952126775693e7d09f8d8a16ab0ced9bc3411b454dd3228e2033796837ad44f9f64e8f92851b0ca910124a9f93a6eb525a2ecb5cb64e4c66e998d8599f4879374fad5822622ce5a9925a87892a5a9993a85aaf913e8d823d3e49a841f4ed4788f4faa64a1474393e49a85fa1267d22daa10e9523aa327d82c7)
(br 128
(k 7 11 0x9993a6eb512b0d11a28f2d5ac1449e1a08f93a6f2d5a847c6c2d51f275ec9492a62309768790d0bd1b6bb2593b548684593231c8b4393ea14288b1669916663a1aa16a89f2cc4ba6e5162f0d568a2a4b17146c71661955a21d255c9848b98e43a1491a5d2a28c24d5a434c74f85745cc75198431d175193e851099ba3e8ba5d7afd)
(br 118
(k 7 10 0x51c5d95b3f0a17e8bd56cdc8885992aa17e8fd4455af11e22d53e0a998f155ea3e4a494852d62243c0f69597bc55b1912a4dc5489f50c9c2864ea3928af28c9f24a55489a8cea42aa62209544e5e9745c4b89f4bde33713e9793192c9d5a28c9f1374fab5830d)
(k 8 12 0x16a23d7b2515d4c9252429fd554645542d512724ebd9284b5275564abd5181bd254fa55822bca32369392795a85ab0d11b869191030d11d86c6c5163230e1b115e87544c88c7427f338883daf49f97a2f0d5682ccf93ea649523aa11668bab4455464a895588459272b4754245d5b196abc4354438d525533375984aacc5ca8c51caead5e850bc4d5263377c8b94962e12a990fa4b8a3a7f2b4aac48ea8c4c90ea163861c7c284b32ec9f97a1c8f845d3c91a235597a5c25f254fb1c4a90a928acc96aa13e7d95cdc4389f2b4de2e44693f4f8752359eadac84ab0456c6ca349c5e1afd))))
(br 122
(k 8 11 0x3f47e90d6087b434c76adac4590d4d8c7adcbc7e9aa21a8b5b8d56783058e9b1aa63a1a8b97c4c2a5726a8b70b250ae45396f0d14e5bb551621c6a9ed762e460c3537231ca2445391685868f914e13e855bc34c716e23d0d4fd5d820a74d8a745b3c9ba7cc70a9458e51170d42ade5e22ca1116b7045b3cb7868a1265f2a729e428b78f9372aea79aa7c50b1dab3b1474985dcfc919dc48d0a4caa50e10ab92d4a102ba153643aa58647cbb20461cd497cdc4963e608b52649b9f5f3474f83e56a730c372a1447ce62771f3daa56e24c9f2842153e3daa58f1b)
(br 128
(k 8 12 0x1525da656a868b582c6c2c9428a94d98886a84b59ab5429c8b868a95e87b5685bcac2856f239293723c4791ab509f26e6e6391ebd16e4693e47ab62216f332629a8b715b5d14285456668b126618ad678ad5bcac5e95a28427d0b31b59414253514285ab88fab4a127c56adc8fa9e9b3b6a82dcf69f26c2f53e2dd1750909569cc4999e4f88bc348b94d4227c9356a141ee3e14d0a21536a98db9422b3330d7a22cc32b5ca27c4ae622862ac333e6a2929ac348aa862e23446a6c31c874daf430d5e53a54990cf2347b2de1aad11b4387322d86394f65ba8646fd)
(k 8 14 0x33d5b1907b33d5a15250a14ad11695c94458a92b4a19da574d5b821cb742a9c5465646a7caaab5830d132609318d898a85aa424c32dc45ca4a9d2ac1024e76bd2553e2554e4ed271174a94e7329b1550b561af913633cb78d84593222d4e1ca8522d43316a84daf426e464fd2f3d89b29d86e55c8495314aac4a16387b15e45d2f5387b1315366687509749ba569491b8ba4c4d87721e3645d2b3993354d2b8a84cd0e53cbd171428b92b53b0c4589f8d936cf428891428519ead5dcd425e858d92914f2f95adc2dd5a2b4af21d2a1ecb721d422ed4e16246a9cab98e874dc8e1afd)))))))
(br 115
(br 137
(br 123
(br 146
(k 8 11 0xf92cc7c98e3c566c503c4fb5d63b54cd1663e522bd1363e51e335423e4609f2ab62878ad4bd59cac7c966142c76a8f908555b1c57556b362855b1d9a2467ca6c7caaca32cd7b1d12b4a97a256ab7c85ac9d4b2ba24c1f56a8f22e97291260f74b488a5a5aae98516ab14752d163d8b12ae939592b52ca4a4556f159ab42f4a15185751e611425ea15362f26122c4a95b3111e1e6627c88f60b1456a3aa1558126ad1ec2556a8fa5ca458b1c304ad308610f74b45aad66e5)
(k 8 12 0x1112d44863648622c51015a859adc99166ad18e1e28b245671162cb4212a5acd5a2f45595acd3e636404558b356b143d8ad67b3623350b35a842aad8a0c55598f35888ad14649a56484f945ad42ad8e4c4f945b16371d0b5598b528cab60851aa451ad4989f22631d42b0e3613655a3495047d2eba7d1462ad83190b596c044d8851128b55b14116b3498a72cc52d668b55ab622e52429a8bd5692d958bd15a48d7b35808316428b246bd112519234c542c78e93113142a6c4c54e2bb3145aadcad5))
(br 99
(k 8 12 0x122d51aaa1062a4b153e51e046cbe2a334336a646c5636a14c91b236728872648d45c55aa9b23620331237153e53213380cc43160a80c55aa3942ba8d829f2c560aac869ca25511628849170d22a96b15323144ac15824b51549c284998aa130122a0fa8baea5a8ebc5aab319a4b5aa59a2a35496c34459aa8d98315133989824c62ae57f8aa9ca8ea8423a996aacc4ab060a454e52f442515869424557ad58090d08d50b943ea1acd1ca92af5f2a3)
(br 81
(br 141
(k 6 9 0x66c152120ebd23a8aa0b0d22a20e67aa427b3350c560ae520a2d4bd9292526a4ca4a758685ecc44cc3450ad5258e9311153e97b25728b54750d0a127a4e78c955af9)
(k 8 13 0x54b950d21a2a5ca891cac116a78acc434e57f925395f32120a6a95a3e5ca414d53090a3e59b092020fa60bfe4242480a2d25305f218cb32032d2028b12280c261a1293568e2f4951fe7d9ea2c285aa9b2aca7860a04d55390d3561292cedcb1521a32642244c98a8888279f5824f60f211aa83c55ca094a8f2556c244349192c544a55a6083e9428122a8f2ae4ae57c8728bd395ab1516a72cb602475251926a8d55e9e46a8b523a869d46a99a913247cab64a8b17a4955a2b5ab2d78d2c8091524b075e87d4c4929aa8aa0ef1909054062e2ac27b1550b543dae45c956455ab010a5a2e2226290a2e0e6088b4c4a10f613c67459f62aff72ccc2cd1586867c360a26a86a4aad7c82661b113560327))
(k 8 12 0x3c4f922254932c30e5888f992aac13d142cd2f60ef1618bd314889056ab94315ab151fe1cb1180cc4415cac155a2c265f23e4ce6487cad5ca3e4a921a5e8b5828b5265f27f9592b2a4e515af91f241456be532849fd5617b0d095136508fea9958b12d442aa5cb0523a7298a6690539462c750d26ebd3fbe58625292a2b2b1478ac34968ad9aa2a4851572bfc454a995a1a1527d4344f62aa172c14525358e9ca5690da3915234bd4345e96a62c74ad152e53f866d5d1d3944cd1cad49be5171b))))
(br 133
(br 131
(k 7 12 0x2a45aa4abd0950ad8ba4b0d499fc4348a95a7ea1a954991715a991e2b552d66af1fa8aa42a590d262476422b61a938d88d2b51d3f50d1fa8a891252ad78ace7e2d482a2a8d12a23542fd1faad99a2c1fa8a8b98eaa67e092c763699c142565292bf5158b88d47492b36424651d0ff4a6668bbf43253345d2a8cc548dc957a4a48acec94abc8dc961aa3)
(br 128
(k 8 11 0xa316751af4c72ed094cc21aad2f50631d0d4990d2f5463150d2b4868b521a6147abc62b1c5ea8d6727062a6459ad45498f338e8b309963b1459ad65a4fd4b1165db14499462b4c5598931763c95eb328d332786c4427e57c3492b1d261dd1731cbd518790b59ed32bb0f65ea8c4c96a4acbd92abd66475258491724a28450a8e3ac7092cc546bd99b545798e49c9fccd56153314cc8698f235d90d11663cc44c58e8f24e4367e7b49867c5c4292ac725a98a4a91c3435646bd518a58af93c94579d493af45798e31e4e951422ed274cb5566fd)
(br 134
(k 8 12 0x17666cb42bca359c9c678b39685d95e51ace4e0bba196b3da4c45976b32422e63aa39fb5428e2e28d9f1b08b8885d946c72468b48527455aaff1669f94645d5e1314552633d1551c5e3627e8b0b31673f4aa6622f11274fd4628f2b24695cfc989490ad91a56959fd3d161274192b4a92333cb39bd146a8d544cb42ee3e93d2428e8e2cca34f88b5690617c45a0d77314c826f458aa4c4b52949d9e8aa8c0eaada29aa28c95a2d2ab38b8c91934f2aaa2a5a23ea7ace96bb22aa1946598a391b1c5d95964a8f1b15e49931518bb28caf59c9e4afd)
(k 7 11 0x166c7106304d515af159aec66a5a46e2a4cd3f46c6299b1108ea2e7e31c4aa2c5ea8e6628e2ed57882acc7ae92a46b0490a2a2cc9323aa39f8c72546392aa399b54468c766c6e0a2f4444ad96b1456b34156851035d60c14182c52f42ae56adae85f26d0a24cab66c95ef19))))
(br 141
(br 134
(k 8 15 0x42a7d1d394e62b4f123a67c1456be527251252b4957cc242b43d92691a66920a6d55c8d50f9aba7e95a4ca2a7f2320a2ad45438fd64d0e4abb0cf12af99b88d2f4d52b478a0eb90ad67a545e92256cdc33e0a83cf4729928396357e6f158b8d53942466a729357ca2b37123838ad7ca5612151829e31d3948e9ca731e2c92628a8e527c78a559e918acab5f3371922b4c95791d324e54d8e51ca64a54e70719282a62918c93949f0e64da559e2b5f34392a8c495497e84aa8ca1a65f22a44d9fc4aa2c4c8f6af07f2bcb92551e5b8838f6957e8ab0a978a0a7f22d0a5995850932c517af128a33692a8c163a264fd18a6690a1f2774ccdc509e27c9518e9073e4a195c9448d157e925142fd7c91f51e0e954889915ec510754bf4956488528c28c8554b3c58898a5549549235cbf5cac3)
(k 8 14 0x494454a656a573313e398a4a4a9f82899495f2bb1f2c3061b95ee176d52b48ab349ac25fe28c5caec51942e5050a8ca4aee66395868d0c1628a112a36b05cb3d0a12458e26692a448926a49a853ecd82c6419a829fa9f1637eab44f95240c749292ac98b810a9f3ea3b050fa3892a92b36421294c52afd41498c747e87d8e95b257c93d1297ea2a8ea7a8f27a45d097ea3b4323a474c9a0a2e326673119298c957a242b9464475521f4b54253339d248a89b548a1c5d092d48b8b92a53e7d39cf43e9723f52a5a891895a0bf6668bcc44d8b79f450bf4e725729153f445cf966895495fa455255ea449ea4a8a8f92f450972a911657a55fa4944995e9527aa91254f4fa12b3d5093d62a2e0b2b32418b5b48516335f22bc5ca8d7a1fa9ea8531136b954c758707))
(br 97
(k 8 12 0x156f720a1cb117bc64445527297a055a3622e545e62147178ac045e890aa451af4f60f15ea445ea0c5ec0517070c5232e588828e1b257c9098385ea8c99a5a2de2a8b26c2f5464dcdc5e9cab91325b94b51c360228c4aabcb91ca4ac04394c922d3609548a02649caa322e970d7ec8c3e64a888b31cb0d7e9110f91ecb786bf4fe21afd054bf65286862a4b2910a888e259788254a182d152915250bc667074584c8a2a3df2828f917b1516a9980c9480c44a28b19f259a3c7b86bf4256667e90528a4aa1afd5485092a86bf533668314a1a29ec86a64a29262f495aba3e2a21ac508b4cb34bd78c1d5f2b)
(br 93
(br 145
(k 8 12 0x1ab1914e5693242453cbdab0d12f8a862a6496a1229e5e1332d92ab61af915a549464c8fe23485116ad0ea53d0932a668a06543ab464a844bd2daca62a8a664a21c8ba3572324425f2117574187b57a3454a654efd16a3fc86b1532394b92130d5684b61ac50874cad44b61aad928b518ec518b0d15a46b96224d4e509ea6a97a1d5a4c8e546c341429942b1dfa18e59a8c9121a21aa326d725aa04869ca8d102079234c67b28c849172f8698e0f22ac7493ab4fd1b4692832f59a65ab01)
(k 8 14 0x9f15ae53044f88131d321129f6a89f60c141cb11172628b972b044f94328c60a9e2ed582c6418b111cad58a84cc54fd262d515a51a227e84c93e6d13e51a25ab5b8b863cbc3951b1108d72ab4729352353ed51cafd8fc042ae92acd5a15b0d7c8d5266c113f888e529241973634fcb36a84c95653b14b960c7e0a264a70ad7c92535567177e859cbcad1ca21a99628b95a90d56c443966210d45a362a2b566fd15a538814c93e12740a6566046b954e4cd8c7293f3316a4cace3ed58089910d98b542d8a77cbf4729274ce631112d8cb05ff2b))
(k 8 14 0x5ac7e4e11e5711f01047b56035b16a2d51e2d622608f1569fa930f1a588b2668e16a92c546296a4a90d0611c68b2556bc527075791113288a4a093a54a13e9331f6ac148893228493a65ab01126126958087d2663efd638c118a4a8fa5e95a22e61156184b0a8ab547c9c5b9ce032523a31c5e92a8f8bbf5ee15f070c54c84aaf54612596abd5b0d023f2b3952ac70d6af1124c92a17b2525536a319e8b86bf45795314b92af5462d449546bd3f4e619e8b15a25532af07b2455a0af3ac957a4244ca12571258ab3d2aa3868419273584cc9cf60eb154da8c20c9b4a8ad8d27b4cabc8aa2daa28c9939425f2d4cb142652afd14224f1d24f0d262a0bf532d563c04889110e7258c828e4a8118a255fac780bde46b3))))))
(br 123
(br 137
(br 89
(br 85
(k 8 12 0x11d3d4e51355e91d629ca4d59a1eb294755a61822e3ac526af54cc6c186458c39ab3445bb52a1219ea5a9aa2d8a12ac312aed72c445e9093b4576be8b568c3142ed729ea222919db312473d0ca508f257d1735203414abf4629da2559a1199ab34bd48854bb4bd14223ced4ab3478b165609138942cd11257532c58e8931e2499427f1f29a87b0c2229fe961ec7f2da4409671a592d464c21431d233356684fe3b5f06d58d1de28b5681073556985274b43dc8c22d1e0ad48984ed2be8b3dd2dcb25)
(br 141
(k 7 11 0x334ad1ca7a8c123a7cab64a7d07cbc55a8b24a1e31d7aa64349257c8f18e87f17c3c5f25b56ad48e9417e99a11666c758a475ea0ad7cd1c504f1b5abf1d92adc7ea3a24dca4c89aa3acd0937c9199aab44d4f649b964a25a8ea640593496d5a93049b9652888e59a94b8e9ed6acf0f992a6a7aa023d466cd59216a7b22c588e25b9fc5aaa4509264db347abc63a2544a85757d2d549edcac3)
(br 120
(k 6 11 0x16e3d8f54b616ad056ca5eb070ad768ad4756a62c4411f2b1325a99b4711da582d8fe7cd2c8ba3ab5264758606d45ab56f25)
(br 99
(k 4 6 0xc54cc2c8083eb05ea0fac17284abf59a93)
(k 8 13 0x1431272b0cf7e8ed3f53260a6c7e94b8e8ad96c2c474ed60822e433d116a5c760e16b1907b5ac0452e7a9aa5ac5888c53b4389331d13685c44c19ba04394bd23ab5335363d4e53341e5f3251257cad69612d888f57e96c8b296459db618b83b68e22f2d4655b2512d76bd43d8c54c4629eb2d45d4d6e33488aa72d0e54dcdc308ad3f84abf4e5548954959a3e47b5ad2d9e0adaec64f5262fd296314b59bc747aa127e8c588cb4a0a9652e8f2585a3c152ed7a909474ed3d60e2d4768cd64a548cb96223b41f526e5608728cda0d443e51e0938b99e8f1dab7958548ed50adc5e99a5aa3e3a3045a99e8f72d2e4a12547a869316e494cd05aa3cb792d2d272b20e1d4655ba2c2f4ae4952d49c2c92a122a5da42412327a463250c94eda585a9da9516e8b3284596b4b479ed5b29)))))
(br 85
(br 98
(k 7 13 0x18e8516e7f0bd42a8c3c55a24b2b4a82b4c99ec452513d88a4b235e84fd8645c4496a7e91c95ca7b11661848d1b2d4d5aa43d2b2b4e5929b496856c666a10a8b8e863a6b09475aa26a3faf41fca361b948e9cac70858e8859a93572a2e220d595a548795abd31c48cf628d8623ca32163ae592a245b8ad9a88b4ac56cd5aa2971d39451916ad92be44688d1064491a1069929d0b1d6392529dcac1)
(br 152
(k 7 11 0xad11b669da0cea12a5fa8518e76833a84a9668518f145be55b25030e333526b114959a7685766b0f14187be444b1c48dda5455d5a66b2b7ea545683f5172b4a90110f7ea844ab3492ab5f24b44050faebf43051250c7450b358ed507fd2d237ea22355112befd538c123ad523afd11d4b67645c4666215111724abf444b55860f74b12a52d1650bf511768ad2a45c92a7915b2d0da569da474ed2da864ae5)
(k 8 11 0x7ea4a6d33c255fa42e4a7aaa422e6a929aa26b0926aed9faf44666a9688910a30b048ec64cf9293f22292b3c9bb05dae50fd4a9ca4f44a93756cd5aa395413c64af9125768ed48c7ea4b3f548a9c8c9e9fa6aa4a3fcfd7a1257e9016aa24c16386695b3526a9eb55257cc7c19ecd929aa48dfa19a7ac9429735918c99fbf55219b2524a2151291bf49291d4950144b558e33c9a8858eb5476a7e91bf49a9da9f9350df1d3b59e3d64725728488ee45c944248b4955a4abf42b52392b94394ad9a9013967a0ee3c516ad92b55f2a1)))
(br 77
(br 99
(k 5 7 0x2f4eb254ac284c54cc744d5317e9016a87d1fa992bbfc20e8511ac15c8cd394729223fb554293)
(br 149
(k 7 11 0x3f4c1728f16acf51916e4759e52daa78c9467a1633ce28c8b58089aa145ec947cad4ae8f9a5b548c99e7fb96f28f078b34ed3960e3fe362e44a9ca42952ff7e8e521452dcab51fe5ba2dab311e23b55241c42c6c2623dbb5fefd10ad572a848d9aa7f842b556ec5)
(k 8 13 0x1253b430dea30e4a7eaa44956ebd04acc5faf91253b61e11e7fbf476c855224b0f20e91c7448daa9ac057a3f5017c8d53fc6a98251cec222ff354f64951f4b042b5586147254dcb910ad59189baa4a16782866afd0c55ac44d57fdedca630669fb373c4d57c888a4b1d334f510b33e6e5cbf55216f1f042c75016ab157a33d371263f586b905a93e9630d0ad572cfc6a88ec1cfd356161e2a31731117278c1c6291d909f272b547288ec860e396624946acd5f31b6185ebf4215cad517a7a9ca262e57e9aa6f7f87d0e28f3143fd6a7a9aa62c844956a405aa46cd562be56e8b)))
(br 97
(k 8 12 0xe51fa285aaf922f4320e23262b96223244c622e594892bb4f52f492be5e210a40546bd202f9395aa7b2224fe0e475fa285aa3b49faa47ebe48e9fa245ab171fa929253163abd51c2c548a91ec3f4f5549ca7ca8c7288e9cb317ca4ea62f4e516250be4728e5988fd0b578c74e57ca8cef1b18a3164215331728b5394c57c91116ea92845e93172839662a9285f31b3285ac652516a54bd43d52554823aa5467d04b6a6b74cb148da8502142ed1118ead41f56a50c9483bd451942c57884287d51c7487942f53b48e91d8bbf451af451b9572404474e542898c75e2a30f17ca85aa8b)
(br 81
(k 8 13 0x242953e4839f2bd31c2f4c69f8b98ba5c476224b45eb1e4aa917a4b51d1aa894c62e475f23e58ef125a406ba24c6a98e72cc4cf4291717a205ca8ec452e5a43558f3123a92be5e25b0f17c9ca548ee63c6c6a9e2648ff0f58e8f156c853f548ff354f14051d7c8ad0d58e9f423b236a9e2c55e91b19e4964681354918ed96bfdca7b1fe494ed91a5a2f45cb546ab14469aaad1ab01ae9311fe4996e3dc64262932de3a1ab353d6023f593410fd4756e1cad53dc8d0a1bc7b0f5408bd3d572b70e51cafd988fd7cbfd522dc76992569258e91d6acc507051d26ad928b58ebe5e28b0ea5e86acc5fa46463d043e522bd928788f16ac8478a54f91fa7aa4a96aa48c9fa928d53165abd5685eb14ed25af51427abf592354f145c989ea92aa4355253e98abd10a5e9ea285aa62b1e3b0b)
(k 6 9 0x92cac4597b1d24a7e8fd354479ab25958f5488fd29298b5463c963ab124a19ac73e4957e8c73e5aaa108ca4a8f1fa92cc52a41cd510a8f24a4292f435e8f928452d723f5fe3b507788f16acc516ad))))))
(br 97
(br 141
(k 8 15 0x166878b372c4459c14f9092892b34b58e8cd829fa0e7054aace921164f993051729889ba158b1d90821efd94a548eb147e8b53163b31166354bd488b38e8532544a9cd3f257cc1c668c91e2b510a4a93ec590873122c52d41927b83a6acd5990f0ada7d0a8948ca99164fc1c38acd7a2dca31235ea15cb19064bf50a3f53e21f2321e4f862cdd318ec1e421fca30fd64a2c214f3318b9234c48f851d0e4621495085234be4aaa662fd728b714222d52fd23a4f99299098b25327ea5566f51230a327e3a96d4d8a27c5a88d54cc49889b28e46c57282463ecd0c59bc749394128552284bd39c943b94d4f9432d18a5a99b317c84cbe422eb6a14c62e0f6733d41e4814c9493dad44892a4b532c51225a8b754b94105a4c1cf6292912a56ecd13d4b4f6bd1225e8a972923247414abf56701)
(br 133
(k 6 8 0xab27c5ea8c324b92cc6494328d73177e896a05aaf524e4951d5e929495f241451d731d11d5eb564223291262908cd8ca7c769fac92529b9aa2f4a95cc767f07)
(br 145
(k 8 16 0x1ab011ab4341c4cadc40885728812e55212242c6446c057aa31326a8a9728995bd2c255664450720e489cb4508ec1d193d472c06a6599e53f4084ab94f59484f602f920e3f602bd1464ab95aa7b07143e0e1faf51f3074a4e617a72c44f5223011019e8794768a494f594c1d021faf51465bc0427af547643075c89521ef91324ac848e89587bd44d53d4c4d2315312852a1466b4c4c5286b7016aa2c838a91fa51a5448acc8cb94495f27a99652203250bd3963280c44316427cc1d024649097a3f5ca8b5c848466be60f4717b1d404e56aa6c2cdea6299a39480af54611d5e8bd72c6501888f50469357b016a8e50a34a84acd57a72c05faab)
(k 7 12 0x4d9563dc4440adc43d7a2ad3ed527e6790545ce55b8c533427d6a628b766c5c27eb656c9b4b8a9c3cf6bd051a24cf40851a24cf1ece62f4c555b96231904fbc60a43daa3946acd4678c9adc5dfaf511722e5ec448b97afd0bd888bd39451c5daa89ad88ea22c526a1527b2dea71fa68b51faa945e630124a24a62a2c4fa026b119a3929a4a6d7a354459370517b473264307))))
(br 133
(br 122
(k 8 11 0x47491bf4968c9948b98ea8c4a6864b849d1f2546e6223c56ae49523a92a058246cf13546aa5ca088f4f902c113e3c52a40b3d471712d4953e1829f1ee6635442b0556143589ec3265292a3b072322e63a256621da851b4951f64ac14992523292a7c1ec379da5f4285f1ed531d1413b60e60b2546c70fd13f78ab4be4a4fd4184fd5a769fb3111756ca52a1f5172d496a3a99262949da16a5d236998ec1c0fa76a3e6249e3ac108ea3cf19891b96849c5e52ad0938e88bcb55a0fb2922e3ecb592fda4896a3a25b1b25a93a3e8f492965485868e8f93c5e4ab3)
(br 140
(k 8 13 0x64c450702baccab4aab4668b3166755684f97a558c959ab511628ff46c1c57b115acb45a8204e2b531c123add15165aaf6220715e8b39fad60f1d16a0f6b5a68b3b284ab1c96af6222ccc718f3311d499673f83bb426c8fae92b48451895499673fa6885336360cd99b1c99a832183c14609069188f062a7d0b212464cd3ec72661ee46bd4d895a3c4a8cd638915e9634f9212f55b43243070955a92b11e9f56b05263b4b5314ad18e4f92341d7a8551847d24096579368f5a98a5e88f56d748ed2c4acf656b356725)
(k 8 11 0x98be4314ad78c843e51a5e95a3e51166d14a084292718e9b4ad0662fd18a93836d0cb19367d2cc5b52628e95a4cfab90c9b6b1643052924c422d265eae451966c5a089f13759b1426d662e55331146284ad2e526284ad59d256b1d0c72566288863cc45498e51567498ebb43e8a3c8452476d660b2b998f92c6b3963a2cae462f485282a923ac71525064e9f5190548449d3e56be4a09212e60a1ab054de4f2b499370cd4dd1c4ae6f27127a4d2d6725)))
(br 89
(br 141
(k 8 15 0xe5414f519e46447505a4bd56e7d05b9f4cd8c8134fae53144993e95838ab24c39ade03412027e8a2c748ec055a23b0724f016291d415210955593f357aa64808f115b193d43cc05261e480c9c47a6c1c4444f6951030193d4d3e20a8ec9c56a9e4ae4f19091cf51d2f96b13db59ee4f0167ad49390719a81398734d8cd405074990118a66a03475591d48456a02f91163ea3a94b948395a82a3a90a56404c52b5f24a51d0ca0e7073ed05cb6b20283d1d6e3341f36b9388e93ecd232909f2ad2d6a3b94e613e95b348eb9537070b5147938e6ad7cc059e2b4b1c750515a8ecd42c4e62ac7b2dd36e515f83956136bd2b42f47d4db956ef991c9422c912663a588b124b1d499274f89f14582cad3114b8e9271cd3f3d16a6297a668957ed060317)
(br 145
(k 8 11 0x12b0fd48932458732663a41d62cf1421cd2e4c8972a5164654118b0917a394fd2f4ea334bd40c94334bd3964b294dadc849da09183b952b929094a9111da3b68b070f94fe3a41e5725405021cb190cd2d4952af2595c1e520ed4ac1c3352b190c58e907959cb2505747ac54cc058e7b212425820f5a089584c05fa12b018882dc6f630e52b542334448e2bd1faad488fd2b52a730bd488c58e9ca19ab780a6e4aab)
(k 8 12 0xb71825bc5c84a2e12ab5679350aba3a6b255684756a56a7c56aac8e95b176083e99aa2c1418a66c16c294c956f1915a6293223c5691eab0c2668ad39a7c5691923ab54151ecf15a6394b5049f31c5699b4547c5c2f4cda0a0a314ad3368ab79284c9455bc7427d1e2f4952de83177ec04495e226cf12122b4cd92878a8b25769cca096a1cddb534f8a2a521532520250b94c539d04a2c156e1378ead466c242b4cd2d66e82894ad494b35e325296828a9789378ebb59f07)))
(br 85
(br 145
(k 8 14 0x6aa230917d2f4f98ea1f2512a3b423485535254463ac509125622cd6391b28a3163b1118b255e8ae931459da92c45cb1924a324a1255fa18b0543d1b9088d84acc5fa8b0a187c95caf5042b157a728e518a5348572d063618ac70c58eaf4a6916e58895152c63842af4c75389d98c9aa7a959e53f45d74a699a5763a5353d7286b10ac547c8d5eccc0dac73942263abda6a374108faf69b096a87b1ea27e7b66aa412a7b6299a18a6d12acd6ab1cb3a7e16f3f8f8952baa0a158abd0c52769fa85773d8a917a85a08a16ab9496a7e46e96f9929354944d448d05aa92af4e51414ad5210aa9282956384dccd251374172cc44fe129296f1f1414955221495095a0b558e494288db4172a85fb01)
(k 7 11 0x4d2e49518e1aa93959ca355f3010c528eb698842a8e9e7a8f92767fcc4988a951d3e028b1217a92b3e602990ad908a1729f220a7ecd4f94fa561cac133c4058e72cc4f94989f474fd4054725202449822b4d539472c04cf50872a56a7c04a9a2442b058a3fc379cc4a936298ad254e61eb011fa955484da7c7320aa944d34c18f8c533480b95290a972bf66333))
(k 8 12 0x5aa4af92f454b948288ec84a0b950a3f50516f1d1256796ee5549e28b152c71fa17249d8b418e8b94f4505f290b160a49c35d7c39d1c1e5f272cee4a9f0ad4585a98a56cd53e639075e883a468572c64394729ee463956e4c4c123a9dc1d3e48c17c95569920bea972cc44f98e72b05fe3544fcc4a189f93b062ef51054952d7c85ea7c91c5ce62f491c5c9283169a8ba0b950a24667a631724a2f4c52d63a2b4b596be64e3e467a84395424d131a99418bbf456d3e22d1767a3d5301))))))
(br 127
(br 99
(br 93
(k 8 12 0xed334c508166c04629721d5923948aa46a746c344687ca34df1319a808448faa31372325b138689998c8aa5b010a126e0229a7b53c348a89796c4d8a99050c05ca1421f547190a350c059a1f44b60289a642149980a26a36293114999d344c4faa37ac6c729014359a2034d4c51742428c7b46a9c4192d80898cb6264b61a9962c445251a3e891cb4428e3355088d10a72d7446d0b419883dcac9aa62968871be5f1316220d322e4a73d889d2d4f518b9132a797c8e1a2631b0a19ac4deafd11b8a896a8ca78689346c7aa028695b4690d44ccc469ea0bf3386a020de8d89a8c22a6712f91c251aa762899831a354e4552d89b150109185599a9cf60f2aa88996dc546146b5a9b33298a326ca797c35321264bbd4898852644b532651f66291c3562d5)
(br 85
(k 7 10 0x3144c93199c351525a72c4c8c90f27c8d045a3626e58684ce26857a8435334328c879cb2308d8788d29dcb1362b044a841992a7919417a93509910a46a9e1e296a772cc425662325434189bf409b334f8f91cb3128219d32c5898c5212bd212cd8c88accdea3d4e5132c522a96af47cb36031b)
(br 81
(k 8 13 0x414829fa9f3248ab946297a668cd4f84ab35931922a13e469ac4f9ca938b90739496b2666f519a4b440926cd5087b26696a4c96a658a2f6630104552acda08c5354cd848950e24ab25da52495123a495548d2a990aaa7c4552ac997bb44546a98b2dae9da4b52945667438694325e4643ecb6869f10a5251a4ab25ea3d50d11509a4ac36aa3f682434aac551976a7c2561aa08a4a247121a9576b260e5052d4250780c2c0834a91b3950b311d57a22abd334a140853a6d1a4c4325faa10754d8751e47785c348a90196b15321929952c4688d5388d315320d599b94fa9b0bd8088d2f5ca1a460a35928b3183962b3b46c46a623f44ab561a50a2c5762a839314b5aa325fb0b3788b46c7eb0482a5a8aa1a7a92d85a36912168aa5a8dc04254f9354691aa7da5a361831545b952713)
(k 8 13 0x853041cac1438d5235428b1fa244e56a887215527d03eb04fd49842b957a41c91bf4d546a9c8a91a8683ecc50d7e8fd435523147ea1a96b548d50a644284c8eafd355423b5725048ca0309172ed918f528eaa99295c347a9da12b5586c1e6622c6accc99898fd354c1119435012c5aa889fa7b1aa4cc76ae61a304fd7a89189d0c7a8cd80c6c454f57888d22abd12b0daa880bd44ad2afda093349d2b76c1d270b))))
(k 8 13 0x21a98bf42a4f90a7a5b95fa97043667074593321a8b4bc2c31880c8c446032b1317ec4c39c361e15a809ca774ae3610d7e96f2321b332031b45aac3f483a2298c848a9faf91fb1716a41dda538a18bb94648839ab214a86495a6354a2e14e83a8e631ab1772cce2646466c1c13e6e83841a02812564f0d1ea80a0e4064ef910d99a2e1620b492b43f5154162e951099e91798b9454d527c90772c4d1925a4c48b7293108ab251a6acf62f018da8c25daa355ea0b976b044cd4649d2343d2d4cb549982e4a73348d2e8b868d528c6acac5152d5ac6c5ac4df23f42571b5ac0422dfb0d54835483abc8c43ccc999337ebd4246b56a85ac9e3701067a392f137284b946f51730d227111237aa26fd0e54788b4c856cc641c8d2e48d193d50112d485031351b544168a988cd39482a34d59ec6e2ebb))
(br 133
(br 122
(k 8 13 0x24a5a9252d65b270bb4389912a4cbf44cb564f3f04caec1924fa666ea312e2ed0e8b30e7e21caac1c4f8ad3260ea32ec40992979984fad6bb13e204fa204c94ca8e4f0d12e24b1f5d9378a8d541c205465dc945d89951dae4e204c3186d587be4284869aa78a65163f4d54b90f4096627c419676b1275992d89a3c419162b49f2649627d93435d88f25c4689facc8a9e2953a93f591e2478951236b6a9bc47932488854f91623c8ac34f14ab244551a24ec9868c996a054717)
(br 124
(k 8 12 0x3044960efd08b2ed1e51c3425546cd2d446e4a96892cb61aad27e87a6e12ab393a0e2cd0e18659947371672741cead512e80886a5aad4191b0ad3f977275983564f0151893c34cd2d4d56189720c82a1a6ac4c569018d8ad5dacc5aa0e7e84052e45a85aac324a8a9aa838ad8692724a9522e02a3ac9745987f0cf0130e36187074592709993acc6a9fb135d91320327203372027ea0a868b52b64b07519bc1465db54b59286689bc6d255acb6022024bc9d1b08da4a93a553e80a8c25a996aaee1a81)
(k 7 12 0x2b461ae4519170141c5d864c1e3621237ab4c9938ad12a6ac067eb317228e0e22c2b51ea32ec28c8b54b264a51464c96031712e254a951893d55114f84b91651cfc30d525992e51c9e0228d5a25c8b1154695aa3648970b396a463b92f2f12d25a995993f272b2648df175dc34829aa669fa16a4ab345a88b2cd424ab563227c5190a1473720e834cb344b888cac8bb2516236c951a561af1)))
(br 97
(k 7 12 0x1f24d86abe45c9064fbb6570f086ccd36a310d0a8d34d5435e228449529b190da8aa5db2b87882aab2115241572ed20afd20a668a9768cd3f62e33642f10855088554842aa442bc6561fa76aa44aac4b93a84cac506142851e2994fc36668b22e4953d82a1a22ea16a8b345c50c159a095399254f48f09f5cd0cb345c5c4fa1f0d7e8fd0e705142d513113f25a68a98ead44c6028690f4ab35f31b)
(k 8 14 0x236f9102479aa99a36e50495034b7c8a991f4b728cd11727c8bb252b0d13e5492a2c71786bf4668fd4352a828569424de031d5a90d0fab51524fab64af907327aa95a8ad2362e22f374c45a88991f4b50c95f224a8493d8b9cc64a148baa5fae58da8c3b4fd394f10ed40c4e961cb0944c7888f7296a84cae4e494a90931ce7691ad49189148ce6ad26216b316a9ca202b58e865284d50fa8ead42d4fe1944aad4e6ad928cd394b515a6a9257294d4756a7f15a669257296a739b8548e72582be42a73d92892b261a19213e3dced2b45d2325669aa19c1f51e9f5abc48480fead8ed244dd5af90ca8ea46e5928ad0915692a738bbf636b3)))))))))
(br 125
(br 103
(br 86
(br 89
(br 123
(k 8 13 0x2971144c8c94b809844451ea90b525e951174ad14589478da5f358c88bc6c4794539cbe02294b527f2d1364beba45c4dcfd2b4523646cf61465f3588b348d8a58ba264bc648a95ac6e4228a652960d3032a6c2b588813d3a39cd4b527290a6a8344c3aa5632ed12d4be22918654b5238984ace441cb53d2024ad162e25f1127b172621ce6f1b0c9b08a998c4c89a2e5591739c066afd11942cfd41d060c985ca52145c47a5f194a85591e42d232a7354ece626f514b8c8a593d422556a0fe9b26a90a1c90abc3faa4a587b54ca4ca45d352563dad44d4f6589963627e9a8fe44c4b5a98445cca5ab3424c7b1a4caa94789a984cd0ce91236b19fd564bd350a5d15a64bcb132c5ce725)
(br 141
(k 8 12 0x8687f2464ab12021c5255d8a539b349ea1a2846a963694666a1ab35434f992c4c4f5254a8953e43726a7c9cd9a4f47ca7a356333526a265f3258999c0954da26593f8931fc9099a7757848b34b124a4a9132112a4bcb1329a70d24a9abe4e7371262c4fe1fd2a0fe95122194a13fac449b346e09a8f2444dd2547922cd13247922b11a61628f32a54e643449c94cd27a9557c5c6aa4266866c35219b8284feb13364a1ec7c9fc9b0fe37abc7ea4a8c9478690d16b257c9cd2b0727e9b919a39372bca95093726f4526e75254a3c959212d9aac4f91199a9f2d50fe54a845d8fe484a3be5353392f39ad6da0e6c90ce26b2f39ad5073d8769f3472bc3f9474dc96c84f9a59cc253073fc0c7c92f578a5254e6cd26a3b67e0cc63979193e50d1f276c968ebb328f94d44659a4a64a516063f51951d2f2c66a7c9952287)
(br 129
(k 8 11 0x13f45ce713f43913739ec8891321daa2c48c8cad58b91373a3c44c95888a3c4dea22e9fd159a47d1739dfa23e88a32951458c9119e9174666acd050d1e521428cd1e724d67f136a99c0fae70658999d1e133133b8d54ec23c9d3a94b133f8e73d9010ce953986a93c7f0aaca4ca6a99c4aa027343cbc94a8a19b45869456a86aa1ab11aaa2a1acd09d7aa1b214181ec4f398ff290ff0d2a27a9fa4647e9968a6a99c194b51126f39a747a9aa86b4d2b07)
(k 8 11 0x43432a5414b119ba2e45dfacd032c466e8b8f51530d0f67cb360f210ca868654a892aa44ece64216e5e4443dc34498f69d66cfc329ce3d8730cd2d8e73739c324e632a1e5e07ba2842d2f2ec94ca4ec860f4b27e334b18b9ce45c6acfca610f2927e24d9a2da32cfd0ed53389b22e7f13f589122c5227716a21b3f32a1e5e4fc4be1a1632521a9ac4e13470b127e3f69648c4e5b1747aec8ba1a25e425ab35434339fa978831fdab17899174a84be6f0d2529aa1a1fdab0903bcd66e83894a944b4fe52ce7358bbf56213b3f04acbdda92c5c4fa722545727cb19288ba5a7f97cdc42d2f4dce67a8a986c1e42d3))))
(br 84
(br 93
(k 6 9 0x24b214bc1de274705a9ad320a68d57892c8526264495326b27e96a171347c5ce711e3e63646d0d6a881a1ad5738fd43486b551a354ff0f93b6da7fc6c81a3d6a87)
(br 105
(k 6 10 0x242930935cb544d9264d5213992b4fcf7478936a8935c81cc8f64a54f780c94468f697a3646e4223e2209327e2e7323e4aed24a8da0e1ec8d908a78988d9792f24a53c851320e4d92f53a55930d)
(k 8 13 0x17292abc439ce4b98c868b9908a788c0c2753f53c4c3dd2e2754e73090a1a95247013a8f635446d0f0d13a57d543a944929fa6507f21cf76a8873acb5721fc26b0d879d69d0e61fc4f43a0e73c6c246cd3fabd929b0f645d1b7c91b738929ece73283f4ca4351b46cdc4451b7390d6aa1c8d9294b42dc948214e5b1d64f25c6799c4c7ea5a92bdc4b48d86c857241d1b0d589a3646e5af910f9692d8dc0495a66226e78d93f2672d0e71b3de6e26ae73550f1110f3acf78888bbac41d0e51e271b7cc949290f41ce622e83a6e738d91b7f973215a83496532873c6e8a9ac4444c39a3652ed25244d018dbf481a1e1fe7e4cd215781d66f4509e3fa5473cd6370d094c4c738793f758755794741d178dc959293)))
(br 74
(br 105
(k 8 13 0x11740d2f1909f42d6a22e736491b35419cafb39ef2b13b4bce7210b9aec5e332511b4991b9084f184738c91b4bc3f93a2373d39c840d24f4e8e71911742c9592ed10b43c6ac66564a42e5539c9ab1981819ea71917225dfe8d494accbc54dff0790bd417280c7d1b23e9eca6061948d8bbf41373fb58399264d91e8d9de6e11b3ba7caf8b93345c99bfc184ee9b2be0e2bc8525e7353881a66d51358bbf4ac9da3acbd2f0d)
(br 73
(k 8 14 0x9d1250b234c6d6a23d92850f75a8c13ad1b06932bdd0a2328b8f590a06694e93c3242c9391866ab51215cb04648f987a166621488b34d516a668a9a7eab2e50b25758b50695a92564a1410a695ab363610664a74c18199c9b88f8b91921a9e8c13563290c1c544ca53c5e063543e5214d56b5107b24307348e29d8788cc0c6491a328f7210ca46c5dee4646523446b049b88d328f6c91fe81a2e7c8f99aad636730a6338f6484738392b45d217b8929948d222c9758671ec8ba3c95864cee5290c1e060fd434b28d0c292ad49290386b26367f0cd8c8cd41873236cd3296a21a610d239ad53e3f48dc344450d46636cd7387ac5c7ac8439c351a494496964352599c1c92c6df2af)
(br 85
(k 7 12 0x88a872107b88858d0d3a484f933ccc3b94e4e844666899ec486869d4b8a1bfc7cc4c539f250e427333c3c92a2243d3f8c9257c81a4eecd90839a761aeb11e3b866b9cce04f869f33739c6c8da322d4f516b25908429066795bdc2269d09da1a9c86a3288a36e71aaf727887d0d1b286a72026abdce62227b274f74b87a93566b24cf03)
(k 8 12 0x1113b5033244e86781a9c7c8ed9090f86897a76069717512f8c87fac61a88a74f74b843582650f992ad54e7321e1fc83a2e6a93e0643486b049d7586a93c737b81ee06b91357ea1a449553d4d53f5629d07eac62e328b18c8695abdc909178c9fa2c61ac14b811b398bd8c33461838f94accf3322e7c899aa66719b0790c7c45e422d652c5e864acf90b9929eb2183d2c27ce75ccd55e8310d4b8329fe360e6f5355ee4343988cc352f433acd54e87b8658d9fc13e8675a74a18691fe3dcfe1a975c886a5c11b1b39846c352f430ca0c2832361aeb608531cc2e50d308b91ce613aa0c39a355e24b1b274759fc26f1b9091b869cd929b))))
(br 79
(br 88
(k 7 11 0x3e47ac848d9371aa42cbda70d1563988ca5af521225a6d8ca1ad51ef2541925232d569d1c2146a9b50646cd569a94233031ee8193d0640cf72aceb42887a0c41c0cfe1fa5ca1a46509096612326d6aa0d2e286831194e9ee496128ddb47b29ce63546a9fc20cda20cea731069d11746dfa86a15a735)
(k 8 12 0x8ba4c428ab92c448bbb445d264b62212f194b66ab90714188329ce625b1125b35059468ea935c90f40d56b50739b937868ab92b24172939f8738d849cfd1f11b5ac5d2f75825e429313745d0790a0d5e16b3d1074194e45d7321819ac64a063e446ce335324e646c7f4d84d4e70f40c47d218192187a744d65a0eb35135a1c856a97172859f28685c8e71f43d3721f439aabd06871aa465ea156a5a726d23285d764a465da0b2494da93039a168647a0c80a4a4e9aad38b9094445abb4f581839855ad4e250d069bbb48b8d397bd48d8835c95725908559c449cdc69c048c89d23e2e83206274d523d26698d50c28f41ad66af7))
(br 124
(br 49
(k 7 10 0xeb668e69b236a6873ac87326e7f9aaac13b139aa5a4be1a13b437aa5c1c50a0ab3feab2112f2d7a91b05591f1349bae4ac1034a0d2e44ccd558cd45ca1c8481a429ac4c44dd72525a10e851ce4a66c6d26b511f4b8d58b917484cdbf887334ce08799a7f0d25a9090f0f0e717a184d90f0d0911235943b565e135869c50109b5893f16b4743c9636bb)
(k 8 12 0x1132142ac9390bd44d95649c941ce5e8984cc851341913558348b24cc842666b1349ad48185d978ab24e42075258de4f11e5d24e2615f2f0b549c6d0ebb0fe1571b39841c3c9792f7accd2e8188325e8dc4c1552da1bd4214835086548c9576b110daa9316a8710673a9ab550ce57a36519a8af4dd011aaa1a0e5a046d265d9aa656acd044d6b356682c65b6525a4b57625abb978bb4dc5dc4e37358693522701033c4d1b9a93f46e1a96aedaa1072d4bca18993fc83a4d6b211034856a0ce47ce490a6b435dc4dea0e64d821cfe39ad5271b12144d26226935abac418b5498b539abc97a7e11349cfd2fb39ce25b0d2271ba388323c938baee4a6d))
(br 129
(k 8 13 0x19aab1ee66a4c1cd5649cd44b92721095a52d52ac8a23284ac484b348bbde6a28eb13361a45c7a99a672227b41c58d0e428303da870d4188da1a6ac447a8c186ca45a9ce6acd52646c21e5f0d23c41b55760f6739ab1114351dda50d477a94351e1b290f65889d7387f275ab3555c4c438454bd9a2475d6a8438995ab566a44ccd4be1b012264396221c88a53134bca990fa1a5f2176858a5e737a89d6693f1119f9ec6093a42d0c2c4e7074be1aa72365589323d6a226932328f11973aae6a4a480cf4586265ca03357e849a52a6a1443827f19a1ac52f4b849c6d3f2375173cd61a252909a49a9073de527b4bdea2334d09794c34868f78096d2e4498775d91f13b484b9c5090973dd324991f43c056a12647c4c4bac40ef474991ecd8ccd5aa6d)
(k 8 11 0x979fc4e890cdce6d31a650d2f39abc11a730a246a14878f648d0fa1a5e424965e13c3ad5646a147aa5e26c108da6cfe46c3fd5653c3ce61064bce70f25ea1ccd2e1fe9aa6c45c3acd5fa4dd3f6aa5da6b11362ac9346ce624cfe4bd434fca1a5f334b9d620d5ecd093329d61cc9e6992b19a439634341851d2f32ac473a4c329a68f09366869a6d62a19289fa1c8bb3443cbe0251d2f1aa46a369793c3a91e97a366534e26bb)))))))
(br 89
(br 106
(br 93
(k 8 14 0x26ed73f1521e46552cbc278a510346e6a993296747d1b27a7aa32479054a6376d216949324790d8d99418e36d39f85289927ad45c90d4c9034fd4a65112445722a61a4944e53f52c66ced397a1c44d0d5488ca4b2f3354a1172f1190df0d4dc6c868e23c64a426268f5893f16a264ca69cbc434b9466da1729b29492a1a993293d69c6d0e20a7d0f282ae49e843c965a5caa49e9492e5259793d57626212525358ca259aa52269933d1c5c91e44d120f2b52c53e2263c99a890ca3c87d588891959a8b529314f5394b42c2f5968f94067a7910d4f496bd4e6b14cc5c47d2b09b829633f2993f2228bcf454c14ce051194b11e5164fc849950ea52643c887162779fa6e5ee7)
(br 105
(k 8 12 0x9d29d0725a275e33720ea291984847cd45086d4a93b298188f96919494172a98291958888aa50f2d3ad1c9ba2e10ea5264a1087529424c9f47e91747e7a44d1f7aa32953387aa744fd36509eb2d1eafd3ace42567a22c832643b9d49e20a589dca79f879414466069533cac2732f4394e163094345a8f3119b87d20b1f1054786d97c645a93b11136465254f4e64652524b3d43c6e8e27440e7a7926a52ac419cf22247894cfe464e6958ba7c07d9ea7d6a13d3c90f035083f66a9e9e53245c4653da3a2f033f52b01)
(br 129
(k 8 12 0xcf3b08d9cc7f22e1b2f13b94a4626a7919c9d8f86709e4f4cf2311333cd4588795283e99d4220e8b4a8952c5132268393d3b29a3a0c828e74fc4f68f1b13b1f1622567b179a9054251143488d565e9f10533845cde679e83bc143da0b3d509720fa51d2a8b03499d2a9d8c89fc4c8b089a3267a3a75eb3911e3391627ab526a978cd8ca7aa52361173d97a86da39d1f3dc044fdce41c4bdcf3f4584e9dc254f2459114ec1c435164653ae7279052228d9ce83a544aaa41e67a5260a0f19eca505444bbacf194aa744048ca84889458ca568e83b34cf2b)
(k 7 11 0x43cbc4be323c44ac662e3d94f3912f334ee73897911669dce729cb225454c142562284b34cf2b0873099b011458c839d261a1530d9283f89f0d5251996850be525415191358c8953362e679c88396420f3d7893d5494741d9a6795887274286727881b5373741c9e3d9fc8ba0e1e44fa39cd3e2729ea2e3d9fc8ba2c4f68e294998b9cc2567745d16112a5254a3a2ea133b36031b))))
(br 126
(br 74
(k 7 11 0x125839ea8f29246e7a3d478a0b490f1416a73d8f9492373d3d66a67117419564d53d237313ca7c91a220cf3f5792f20f231072794533c7e0620e33c7d1369d548ba0e33882bdcf512381c1d063dd5620e19de31f1724ec4c2049d2e60a15392c1de31769ce44f4ce8d9ee579a61ec48d174bd9b3d26cf301)
(k 8 13 0x25e7ba64a924a5c88db255244cf712f9ca647b976b17a9f45d88da1ac90ea64c055227e7b8c98d91b11b33cfccb2540522cd107163177a85ccd5050f78bbd53e23e91a0a97abc525358fa5e4de5ad31358fa462229f97c0eaa0b144e6a82ae434e2626a91c4deef59ca746997615f4912f43aed1245d0b41d2f7a91b8088da1d2f3dd130d310f1ba48f13267f250a79e8cd47d132271ba48b19ef4546d3f92a244fd0e4e65e20d257b87bce626f5053c0cf734e7220a89d4d4f11229e8732cbd76b9153409565ca3701338488873dda69f14e69897a16d35c889bddeb3911b10ed392889b4c89bddeac92368193527b177bc051ea5))
(br 76
(k 8 14 0x3e51b1a67ba5e2eca3936370108720f213dce241d2a22e5092a9f14b7bc04bb10643887528f725521a68f752c80ac33f46e6a4d1e246e025d9e8f7176a196c941ce364bd0746c64cfd1646d5e2bc44c329cceb1b090c1d063ac0d3b0d04a84f992959ec6e424c40cf3d5556a958885092aaf2268baec90a262562ed32264389599c9f3252b1b12f3290745de22bd42f7928af2ec194c99788b83c0c1432fa393e22caf649771b86bb47ba1612aaf162bb0e678bde2e45caf226d322ef709d90a1b03978d30eda293a86c0c4ae4af722e868a7246834ec860ef5)
(br 71
(br 141
(br 102
(k 7 9 0x8ca727516abb12f52c0425ef7808f7649ec8c949969764c53d12b0d22f2564994136f7186677689d069204ce952946f2b032c467a2949c947a4c1438cd497a9aa2a6a958c813557058081360a9aa2ec922e54549829964a91)
(k 8 13 0x1d469a060cb473993e1fc8b116a925e7364a5436a062c44e4dac93982acf50d06f9c87f24e4a6d548a91cc819010db3d548cc818e69f0a932922b152834ce69c9d49f0959e8889f46525632914ec142562e10f4b7c8a5a5495bde9a2a464a544acd5179e85dc940f6c927ce68187d5dd344e5729d05f30e5621c9fa8e9f698f7193073dcf60a3e45268e7bc64828f78c8f795ae47c9473de570196ad45489ea3286a4b478983a97713494294a99292b5c99c548e7371032a4be39c5c39953078286494aa90bb19d72b5438b94945296a8114a5a9645ca4aa916b357b8339bc4968e9c9e28cb4c928914e994a88ce4653eb510d7890d20f25548a3c351720f5339b252aed))
(k 8 12 0x10d2128c9da19d170b597963297a92b86c0c3b464b3632f717651c9f95337699012a5ee34c5dcfc4065e2a67e2a49e9ce2ef70c39f8c38ba5e2744eae65703828d30eb0313f81a561a414952ec1528744e7ed312f8296a2e4952cc0c4f93153d2f8187895361152599fbddda4bca745cbb2564c50d16b0197c0c1ee624be324fd374be02f766c442a60a4a92f66962538cd2c62e2c4ed13f43ad4cd5d854bb454ad42e92f4fd0ea5255a60daa90789f562f506d9b94b9794712232d2e2e13e6d3c67e184a93c656a512b27278cfd4a54bb4465019f869d1d012c72bae92b23301a589f7881ecdb0154ad41e3350cb3f1e317489178088c97c32a6c82a2f6395b35ef25))
(br 131
(k 8 13 0xcd19a15266cad3b2127a2e490bd53a769190f150c959b4b20a09590b253997b4c90878c9656f70b19da5e0ea64cbc2eced2a09588cad9a2543c52a2d65f110952865e9dca5da0ff0d4846486730e569dca5eb032528699a13d4acadda27cc924a4f55266cac269250b2952e6a73982c6c326363260640c9f2aa754e839bdc9ea7239c6c2ab21a58508df1b9ca760a10e7ba847ba7c7ba3627c8db2696952722e43fa047325690a929da5c156a2d49d25416a4ece60a1864f522a11254f5313f8e6c906794a3298ad52b1b19214992d2d45508a14a8955253a4f42567b294c54552d6af7769390652d52b2125664d2c4e83ad5495868a1119444ce950ea9da2c0c28f458c8255032b92bdc4a840a74953389d254ea07b39a5592515051932548c6d9a71)
(k 7 9 0x8b5a93b3f19a1033ea7d6a1931b19a8186545cfd2a8709d97a0613a6699c66a2c6693aaf9fa9c4353a5a92b4345cad55e2e48ca7a9d0c94593f4ec3606e72364bd1b4653a2a5da202912743c67e956684653d4ab249fc056af7))))))
(br 92
(br 106
(br 134
(k 8 13 0x2675d2668da7ea9253031422668da0e41e56935482a63621d17474d9d425e5a26c9775883b4c2c60e8b16282a5e660b14b91f4741e0683087459a610e9b8da070108898c93459172573f75851e0a0e74797a0e8b25e661cc5260a43aa6364ad2f28f3581a7c9a88ccd429a0f292564ee0f594a8214d3438c14bb0c4d50e4b94e8b97854a4cab29e2627c971064b94e83a2d630f08f0f29f8b8a3a6a97a7c2366f44aa4266d3979478da6d0e12643aa48da569f12f9692b4be7e8da6dce25b0510ab11622668b4dcbd2ebb)
(k 8 13 0x4e4850f71b48ba590b4d09b7ba223de1f5d20a888f74465a20ab50fa8b20282bde724bc22cfa36c46ba4144b60ae75d8808792db2d88841c3d1b147a5cb6326d23e1e436a3ef587a36fd9aa7c9285d1b42e9ee4cc929b50f3f4ae5a1259582edce2adef2ba4cb60a4cd1313f1b0a719c8b32c3c10f1b4f84c5125387cfdfaa9082bac7eb4ca95383d53587a02c30fd80b4c34cb17e87ea0b394d52d40a0d2e106a51122351ea95d84e60a7d2027aa0a8d21625deb2d14a5890152458d8441bd4419a74f4b90553bf5162348291abb2221b66a58d767598c2ba7d3f48d3890729ec643cf77a9cc254b1879d62252b3d5ee831ee2ba7ea547abde8e1f4fd4b6221e4959ab0d3f172027a899c64b0ce4fa4642969722e32f527305468891237ace46995544834d2f1f45dea2eca92ac41a5ccb3520e22e83a0cbb7aca5fb03))
(br 126
(br 129
(k 7 11 0xa91069d1a6a50b141a54988952966a21c975d84a90f0110ebb2f89a93b4f4189787b9ac3c2166b015399442897a468547e8a25e852949f10ea910a8fa5662404738f68308739d4abb0f69f2024193ea79aa2427c41a566212b0f94846906851a6a516d419a6959cc1c47d239c84b94f1f162254794fc5e6a20e2c68e832ee52f5)
(k 8 13 0x23e87a369d0ce25cf69509f9986521ce75d88739c9f8d87b29c9b067898674a9961e43c3289ef722ca723c255138086525487226a7879ec4496d2989330cca679faa44e89f43cbb275ea113698f29b0d34dc04bb08787976a910f2ed622ed010f246d1e5e8b428a3a0f3334c3c6369f27e8d9a70112f34cc11ed367a92983c3d2b0d1011eb0f4b84aa5ca29ea8d4f87b92b0f12a57c042be0a3d5ee9f4994323c19d2aaf12a254b17ac3c16d7aca457c952a1eb254fbdd0624a14f254d51225a9a9cc937ac3c495353291b0120a7a8f225aa4c14f546a7c87a964948519c8f7ba0d1614b4f22446bd4528b199d52655d85da944bc8d5393a4bd071ee6752a2c135a794d07418af33a55a717))
(br 96
(k 8 16 0x4848c91990a7c458908837b9b53e27d2b2509c99c4197d1a01372f5dc852e838834b62e8d15590a751608395a944ae7220622e56818c88197c20e56a520e41d369390a3444499c66ba90a753e4ac52d0395aaa515550f795d36329ca349c8671d64227c831d6329d4ac143dd170f7a6c6427dee8bc84da049906f74f92f4e52b190934a8671ed4341d2f4593f214e84be429f25f1796bd41e6227b85dc4483ce60a15e4ba0c52aec46a4c4e60a8b1257b841d1a41ce52582a7e2e2624beab1112f0ca81aaca4959eb0581bb409b5d89328f194fc151a20c9f4e826e1e5dcbc2061f130bb90c150a1177594741caf25e6681a0c51d074d8c31ed2f0f1031cc97a3a7d2b0d)
(br 131
(k 7 12 0x14d08d84ad366725514a6ce65629a9c93e8d272548834ad164fa76430507ba0b39297254aa2e20c3692a9d81887a14979ff3921e4f96d596729d90bd441636095415271b3f895237054588324c9b7b81173982c6e2e28b290812a68b1181bb43a90a22e3620e062143fc6c78abc255e24cd4542b4c5954542c0e564cca3c6c25622514e3034f84ac944a9747114e205474d92614f4745a161f0d)
(k 8 15 0x11710d4ae8e0f596ad62ebb27e20b0d9b90d73858d2b2b8bbac86b4c3d62e13e8ba16b50fb05152ed95bdc2349d1ee4ad2b4d8290f157012ec4592673cac2ed0151d0e4adce9b868439ef19073bde57252924689fa681848b1ccbb4f87d2355349968a90a995a7d3b0524a27e6a818bb8b8979178299c3695241606495e2f795bb44f8d32ed0e4ae2e27d2b73c351f1b09f369178c921256564852ba6890a6a9f0daa926a3fe2e95a3e5a25cc314b2d096a0c4f94f3395939819f44beaa478f623c81d552a54881cac2373540ec27b4fa760a10a4788b4d9d482a7c46e024ad331cf034184fdd613e7920e06e7202973d89fbac8cc0d1b47a561a46d174fd0329c40e5e2a4bb40e0b2b10e448a99584bcfe1a20b2b43c5392f2f819eddb11)))))
(br 83
(br 96
(k 8 12 0x648b2295fb03111485da40e0a0eb8bc15aa8916a1c44f87122517210e2814e89ec5dab1907d20aed3f62e0eb0cb0f42bb6420d3899335a9f5f32522e227394c51920a53632818184ece5257c88129481a724be1e4152f4fbb447cce34ca9a468b83861c3c9f97a7642f51f29e8ff2564ddd64ce073d1d681903286758cf338ca760a46495a42246073d21e7d28e8784fc860e2d519416729d7a9134ac889174960a4ae32eb13a3e519a6c3daa27a92b4c92c3c94c0dfa9520626681b2458a5f0f7a828e6141ac42c6667321e976a843c97c0c9e650baf51a675a664be07054e90510395a8e2c51683081cbc76c84f240d3382a7c41d439087b89876a6c7b1da8b97c3d0a10b214cc83c0c1cdd669a7c4d926458c324c8b34d0a24c8b8183db0d2f0f0d31cc8b81b252b0d)
(br 90
(k 8 12 0xf99f89f8bbac4253e7cb4c668256567d12b4ab364a8093f09ec5d2b4fbac54b4c418ed4fc0d1e1944acd521133458f120dd657cac76a7a8c94580c0cf711105494f5908f5495f224c909f283578f53b4909f2830f590a4e1e13b41a2ced079274e6484918b194a428345bd6064843ebe481a427cbd50569c1c13a83759a620cf11054f4fb394050f45883a224f633331630f0829f64a45e32eb20a2747d8cb4d3e5490f1d669c9444dd669a1ea1405f2d5)
(br 97
(k 8 12 0x9b87c3440d3e2750d87bd42bd2a1daeb34d0a12a54bacaf66c941e2857684f92b05097c0d3f0d4e891132a92060f6651e5d643d2e57a559b1119a3d44ab36422427cbd454d5f0d87921242f94142165625697a161f0d698d313e9d12a13c674ebb41ce1e46522514cecd10a27c9099d3af581c1c06587cfd524042053af512e43d63579a6958b8d32523d65f0f8690d0a966c048092f3b8919e827a1f4783a5427d3af581bf445d1912a919f84ba847ca74cd21aa908c9cd3a9587887a1c9f93a0f73f54c144fd0f54b34415194ea55d63e43e50d42a849513e7c883c3d2a9d1e28790f86aa5a6d5)
(k 8 14 0xcd889fb3f2227ec3c8687b668cd7ec0c21b077a91724697c35fa4353a52841c1c54a1afd0934aa659aaf21a3d50d3364a4347ac0c48494a430343dea43d032349510681a1e8586842c350366a2c255ea2561a1f286a0d9aaf01ce1e8586b4e0e11634e2e819f49fa2e818f169a54788838b8f14a606f511a3e9ea20e8b4293e07b4aa6c42c1cf587c35fa1cc84a5c4f90d54bac7591725f239f919436663f49a8e70d8787ec5c10b0799842c1e1f0d41a2c2e845cbc4590b0520b173e9fa4d4972a495a0e8586b4daab1))))
(br 80
(br 106
(k 8 12 0x12f0f34c1fd5641c0c4e88321ad34ba544a9193d5254361e25241e330345c51d0781a1f0d41a2c1d65a02abc51725465053e88b34c45c0c9711ba390f40cd346e6a8586a7c40d199ca1e40e021f48127a8cc0cf94188288d91f4741e3280c0c46d07a5a0a89be5262028cc0c406067927254cb44bc8bcf6324bd179288cc0e0a116339a7257c9f53eb51d6339037b880a5c8288f0e2978c85b25e03031a649881d1d0143d0e4152ef920696849c1492be4fa9f5a93d4b52511741e7af92564ae7213c2ea449f226679e8eb3dc95b364b052064b93e9590787c3552c3)
(br 131
(k 7 11 0x3d4cd0cd87c347a845a144a90b0386a7c92a061e30f40c8bcf5067684fbb48dc14a6a2e7cc9526b50a98299a879ee3b50d3d47689d7aa1a9581881bd50d69b0c4a5ea2a4469fe4093b398299a0cd92a0b398b84ec149cbd5f243c82a4aa919287b361aaf)
(br 141
(k 8 12 0x1170ee7ca574d11740e0292b344d8f75584dce52b619175da020ab7c8774de574d3364b0513e5d83ba2ebb10e3b93e1de7e95b0e4aed06994c774f92b10f0f20a9f61949495131c44f94f3f9011c4ef17077388bee75dc343c4ee7ca5645e7a2ee5a22f254259a177257684fac466abc619cebb86a648699a116cd1d49f5884d59a67618d31a63e4cf391057c9ce34c6761cac968c366c048283dc0c49986699b67a2a65a465da9f5a84359a711037699a670935a9da24d036690512528a92c0502cd61c5d768f)
(k 7 11 0x40445da6f927a78b34ed1a6588d35791740d86f520687864b3487b0d5e21444d2eed5dc34789ea7687b9e2b53b44be6e78a1695958578ed5da04618c334d5e3b495b3576f18b82ed13409e2b57c845ac487b3443d9aaf095b362e2573f73aee1a0f94ac9ca57175abac106499b53e58bdc10e7ba7cf92a56ad310544d6a4b5da30d9a11330e5ab53b4498b1a0586cd8baed1f25))))
(k 7 11 0x1eeab11aaf1fa295aabb25a1f27d9284ec844c89d57ccc78a42f713a86c3e0e09e3dc35fa22c8ca7c41d3f4592e25a99d1c89cfd770d6aac48791925f0f3ba0e294d51aa957b827e6f052324de0b390f79193713af782d0c3b53e2761f2f0a54ec1e4220e4bcccd32bc428b1276954bd2f0f2464b8b1a3aee1a15f3721a2ee264e5434be1e7710a4a93a3ea5c57c1df2c1))))))
(br 115
(br 89
(br 106
(br 93
(k 8 15 0x1090de4f89f9fc3424e7e4b93f4ac95c9d3f0502fcfd1f4b92712f1f10d46525404b93c8971525ca6c9982cfcde27e849f53f6b0fd4b5458f9170a58b8f31923e9fa57119e851d5f95a7c1f53d958b99689992cfc5c93f4d8812253e18b2d3f5331f8299ca588cd3e4e24b099f8adbf63e494bd14b92cb53d3c892c2493c6562f310e23286ae4830568cd0e202bd4085316c538cc5c9d439533253ecfcde1354b5023e9131708924a7da097b274fa8c424495633f3781bd473f172794090143484a0a869f4a74c8529dca7448b1294a70a52897c2f838ac5054d9bd161c5270e2eb2029b0795e9325897c5443c8ba5f40ae52e2d48c87586ac429e7a86aa486a2250602ad2224f52d8c89ecfd2780a94809274fe3249caccfe1a15b6d29e23552ba544e57e8e58688926c4d94a6596ae50f2f)
(br 129
(k 7 10 0xce5f20e48d466f2569f1024485892c2f603234bcbc9590d9382792cea4345e983199da3ca38be4343da0e51c644a60e3d9473f3790d46495c448892949e1a4f63347101434fd93886d1e536f4785cc4472c348690d6297b019795c233410b61cb6b3d9194f4cf05939054341e53e2969eb051f11958670df070accaebe44e8ea5a3e5293)
(br 117
(k 7 11 0xa33790e13ca32b86709f0749883b954f3f1199ca564650d7293911149cace560a3c9291913d52d831195839a9e2e1470d93a7c4e62649612888ad2128cb96b61cb6f1cb09444af2f272a292f969ca4bd3a4b4816094527b3f8894b17b49396131f)
(k 8 13 0x226e545d0db78872225a9d49e8f11744d0ba7a5e6f27c11f2d8b9174465e3f50940441509b5901a3b963e970be2726f2725f309524e453cacad212f32787ea5a9ea247d0fa7289f7ea544f8ea56b14414fa8689f112e5968f30da4a8fb6d29c7991f48dca657eae44bdca868951024d529434f2b97e84d52f8ca56123f48fa1c2e90f2f80af52e09b37c8c3961a8ca8e570de10f1972a9c3b8f64384d8f6b937c2d473f12f23286a3e8e416162930940484a03594f49ea5a2e5cb058f919232952124be334920a26a869e602416724650db590197b14828e525f19968e50e58593c799ca657ea1ab92129e8ad395014783f6629ea3247e929579884a1a8095e5ebd4b89f1d5410f23a8fa0fb4937af44f88ca127d2757b5b2328684a9ecde434c11e68095abd4795c3d8ea1ec7ea1b4f2b4de524bd47c2d4727))))
(br 126
(br 93
(k 7 10 0x10516251a1a5cc8c43433a953e4155f1729e9e8a7d15e62e5622050d2e49f51a0b2727a5c8672b68a5894503ed24ceb982c7c4395e2f481a2892ab65214657a049115e89162494aa9950ead1324383aa1d62e586844a1c4486743a95732f)
(br 94
(k 7 11 0x404954345c87726d0225f251471742eba1cab91470114e48e165563e954bcfc8594e14f0d08f21caf170734f91f0b51880c5c2e4ad72a031f4bd2c5188095aa39790108fb7c948093b4be4b0909747946404ad122c997c34ae8f84bd2e172712986895c354f0322e0eb371c55a08972cb57215e52e2f2b246e5929414d457c8d2545c2ae4e399354bc7e02f7)
(k 8 12 0x8092f86aa4246973eae4396067b88f4b89749c732a55e9523e53c9b9788fbce7e4bc24e7e95578a7a3e9720a4aabc404b99aa3e4e24e23c6795a4c1be5ea7818e525e8fc05ee9d081829055c892bdc92ac55a4c445d5a52e0f2511faa92b9291424e92aa8ad4ae4a7525642d117997427c24e232b9e92b92c152a0ad526520af23eb32792c2c5cc7c589325cc8dcac1073508a39290321c2b94f2f24694a8e1a2bc97a4a53a165142868a97cf5ee7315e2254628b017ba3d4a25e8b24eaf0859d51e4fd35434aea308b21c9babcca0eb452033547bdd5ac9)))
(br 134
(k 8 13 0x58a1c5486f29d2ac9206939225543acb6021c495648755daf44e82ea9dca1cc8b0a772a5d8a27e5160693a42e56485f29c938539e487a2a5a90b15769910e14b49caea318a2ba5caf5e815e12a322caf648af2fe8713243c0576ad18a478c92b5162b48f758c904ac9d7a8f064a3e964a8c997ab55e24e7728e4fe029b057a5a4ead1ca12ae59f8ad93b25461059fb145390e21c9b62cbc21e5e09121e7e7726d7aa315e1dc8797ab577250a311622ca39fc0d922bc81a3d3a0879795ebb568970f6af1329089997aec14f3f3d88b97c0d8b11057b2424c9762897abd9321a58912b4c51473784a952e564a8c649ca4861649abc909ca979f86f23caf11e9d1458ba52a3af424d5e9fb15d624451d2f3aa7428c8493d2a4bdcac90c953827a3c6f1d437a2e8ebd12e14f2f2793e0e2791329537b160707)
(br 94
(k 8 12 0x4850909fa4f619a891d842bc4e5b010b92ed4a9a87d1c4b972c642ee32465cac11094645d92e4a994c994880a32f722680c9c7bc0d1ead0bb4842bd012ed5b099a897a4e44d5b0912f44e4f19728af27e971465792e0be972be174b11e858892b5190bb014b8b095b010af1951c9cbb96bcc1c64227e81c6445844a74b9a592f2172c1c13657b794e0a78498516202812e5461224f9094ab04ad0812e4c239a8dd623c4bd1ee5101519847288f80a56737b8a7182eb11e53a163960ea3202849095390985abc80bde962b44f9194dd2ac10b66082dc056a15c72a02f72970b5791f3dd0b39a3c3e8479f5013b8751bc7d56851e9251eba8f8ca8e4e13ea3146811224255a2133f51ca57725)
(br 98
(k 8 14 0x13b051773d08182a432d0f720abb9e845aac7304fc1502bb96c942ed030ce6493ef79e92f27af713f214e84f296970e6bb25e4fa42f7969390a5a7642af13a27e9da2bdc4bc27e0b3f4e89f9ec0cf71113d9089d8c84ccf440cb43393e26e6737a760a46449903051331f1054c92a6f0daaf12a2ee0a4f5ee9f9289d15e4ae7e8f8f73d13e25cbb9f90557cb6222747c97672cf4729772d97b049284bc860a13249c8427e43054e897121496963954eaf139484e2eb0933886f4a8e55393f039ec1c8884e9199ec9c2465225f194ecb55e464e54f443a532d5dbcc4e88fa2297a5e262ec97232af13752d5e8c8eb49df2650979fa4eab4392d4bd194943da5e2ae5a9289d12eab9ac45eead)
(br 114
(k 7 12 0x4f4276470115e2d4af4cc9484a324655ef310b48d2508ca1d732f5192f10f25568b10e2ad0939f632b979aec4655d24e23dd65dc94fa132798479f64b09097a554679c64579d7079eb242324be0a8920e8ca0a1163d905464e72f41cba959e882a2482ae4368ba175231996925132948935cc8449d031cd2a246754b8956484fd2e37ae47b94f51e068f49c64fa1269291f1308f498f755c655ac1)
(k 8 12 0x12712747a8cae88fa5825e75aea3dd62ba8f93abc51a4e23dee1268f12a55a7dd6126953dd5ec106543aec227113e4bb5689f15f2b2ed720f73dcbc8fa5ebb80888cac7506d5c92a9f07ba3caf49ab447880a1c95a3dd6405ee264950ae8f24d5ec31274792a49cba10947bacfa4d426a751f51eeb0af47c9d5ac90b9438874c88727d4656aee4ab524a838f72be22172931272b24a88c056a0af3d94b3ad0347c44579d7074e857c9496901a2cbc5a9424fd2f24b2d5ca8d76256b911e126a9a8b2b07388a0e9f9ea548392b11f88a7d1223e90d557227e81a4f5525e93a07472bb2b162194df398ca758305)))))))
(br 93
(br 86
(br 67
(k 8 13 0xfd3547ea4b1b12d1b497a7eeb6a8b97eaa492844cb451cfdaa29636237353549fc961226aff12e44b56022ac4494b1b7eaf49791b66897c449fc644d67e97c05aa4bc97c6dfb0313d2e62e2e63e2632f11252c7e3611f6a92979d5497a373d84836c5d1f3f48ba3ed51038ba3e3fe472f8091b0de1becf3f08fdadaa49d1f79a373d17253cbe324fc8fa5eeb25a4fe328992b947f88b14e4f978834b857d0ca346c518c681cbd1250d1b0c681cbcda1259fa8c9195f4375c3472a4a81a124951f55884cbdfe50c319472f868289c454dff2d434afa7e8fc9636f9)
(br 102
(k 5 8 0x2228d911465ab0311b0e253cbd1653c8d94e3ae4b3f4bcef0d1fe4b63614f2f46e1af9)
(br 88
(k 7 11 0xe51164bd1f3fdca711aa7fa0c22c971cac110d97a36f93890d1cad54190d20d721072727e9b929bc81897a366d86893c95f245d271ab1f21ab907fa373d434da710a127e9b3698325729fc6a84bb545ea6afd23684b9472be50d3890d0a584b550627e6094a2ad0d7cc9c7ca369fa6e4a77)
(k 8 13 0x3e4529f25ec94458f3808559fe4a50d063cd4e451e65b1f23946d3e5325588d22d7a7101c6468b8687129c4b94eff7291b43431bfdf22467fb943952d7fbe43f95e4b94f0d4c86ac0cf92025c8b6e55284dc9426c976a9ff0115e7fa9c1bd36539c57a0f338abc4c8f3299fc72818dca5eb56025c90386a5c528714050d469dc84a1a17a72a1a7c98dfea72ecbc88871758a511a4352ebd978bd0c13e4e292c6c5ec34b901f602bd3952e52b54de43475aa48da1af913645dd6e53f8f906f389196aa36bd0714e6468db95fea3))))
(br 92
(br 114
(k 7 11 0xa33cd2f8c89f28e4a2144bb560a41425e53e669f9bd4719ae9f444a328d89b466722264a2ac464faa307fa24ea14c8936a7c4be32a56086f4bc20ec2a4c15ab2d02152e44cbd4627d4f3fc3192629305126b1298a751cfc17d2f2f6ac34af903a78f3a58a52156257c44a7c8bd3d4607d2069e9714a890a744a1e5e23e97292a53060afd)
(k 8 13 0x1469f29e4dcb492a5a81806d29a048d0da236ff3aa265ac14fb1446d5213f192242a444a7d4b2d5184492b52a7c4b47f9ad3e8d60c145294653919416064442575d829f44cd391d72b82a349a8a7a5629d2ca38883050244cae0b2d4f81fe8943cb496c1552d50a74492d2bd2e28d8228c4b64a875283062ed5256a54f9354b5311472322e41656a554851a7c5189b97a0a6720ac10fe4f843cbd052fc6e06fd10a236857e89b25a8da5e0be7921e7e13c0ea9b9fbfd4653a045260a225462244d9133f43aa44d4f22574314ca39684167e5f8da7dab0d))
(br 98
(k 8 13 0x206cd4349a87f27c5f868a113e8948cf992c6c8292d729f24b5453fe4222e3ae0a7ca04729f2ab92845c843360a0e244c8444c5e5a8188892a9252c1452c84e519af98d89f0a73f25a2267f1105f9f896c152121d3f4313e1fc9f7c89f2fc6c2245f3f92e515213954f2f86a6429e5e1031711a5294f19207119e87d0ff46b9446956222ab46c8dbfd3e25e7fc654b2d0ab888ab29caf11a9fa183f8bea52bc46a7e373d9087f27c41abca70ee5793f1b3fc4951240cf9b084fa24b28faae0ac10a740c43a7c1e52ebd9e8a508d9ea7c9ec0e2240c97af60250d1b1e44fe864fe36874be1a2249927f0329c4045f4b92d46c8197d254486d235829f82b5496a7a10e66a051b4646ac062e3552f4057a72829e531746df2f3)
(br 80
(k 8 15 0x41481b344f8fe9286d388bf0d049e128dcf5ca524729f33d09e99a89294f9a4872cf4bf1b829053e48ba363eb94cd9293f27ee50da48d472fc6c2159a24aa494e8925cacc8dcb2f86a6425ceb11b46be60a4be1a40c848eb92a370d6688da328d1fe7d0eb928733fe5f0d72a8c7c99a4649ec6dcaf322e46dca4be1a26b174a497a4f0d4b83366b1b26a85a5f0d12f2be97a3e2c4bf358db966224a9ec5d031461959a4bd0b0d27a1cc9b21b4f5189ec3562e59189f20ae511766a16812ac13f2564c6d4afd)
(k 8 14 0xa31323fd4660c14928187193fe5e7d6088d0b5304fb293fd461831979b948c89088197c658210a48ce345798424ca44cbcf30819fa8e4abd13251b3405d398ca55a960247d12fd1fa4144bca39ec45094490517b0992852c5c2356a52b9499a1221ca39faf6021163cd2f72cf43eb04cd0a39f8a34be66bd8cb549292b7e8335326acfe863fc2f48992875c8dab3f518bd214395526683ea5cf95ea8c8492328e7ed52067292e7c8e544a665f0d)))))
(br 97
(br 98
(k 7 10 0x1f22f633351572510e3fc341570d8d9357b90d818f70c99f93f57c34978ab2e4a79fc0cf7110f6759014b9f23e44b6032f495ca3e43fbac1fdcb1b12f1155890a5c435d72510d21ae54bcbd4e990678d905053a14919fc35d625c9e864c365ea78190d12b49c6c66993210a1275f33957c1c1fdf21fcf98d93f41c8dbe55ef3)
(br 92
(k 8 12 0x202950a354cb488a0e1033ad1e3acc13fcac88c052b0507f28d3f07f95c6d2a1d641c443aa57074ec345392e51a1a1424ecbd050cf2b4060620f05065979ee20e6782a748d905339ee8554840cf70122ef304ea3ce61069d3fcad2afd23628e02202a39690108f3ac6c46e8f07868f711e798eb80a8e4a09b8d94731136539472341c14b4ecd602977eaf47585f10d3fa6c436622c482a75d68f8d91748c9fc6426cfe47c6c25e9e1ec9710a4ebae3229d132f08ccfcf644897a7f1975c954612f1979851c644fd475d11951cb58225e829fca313a1fd366d21a26c4d97e373125e4163e4d40bf3f32d8420ea22053524cbf4f8ba5c28cfa4ab042074f4b94646d034dc8dfae5)
(br 80
(k 8 11 0x80a544391e57be441d2515f1b4aa12cd046d26eb9589ec6c4e53d8dc1d5246e0615f2546c8da75f30512e49535578f34048d90757cad2a27e7bc7c4b9ee57a7e51c5c1ed07a49071dd2a51cc92fc6d5227b0727a83a631b20253c8e06fd12e3249d20309518a327eeb92814f2b2467eeb0c95152b0383841d3a32483a749f032464bcf6a32021d5014ea5dfa0f6c9256489dc42891325466f0739599248a3e3629c3260e7ea742b7254d4a91b592cd091bf602264fd0d70795a555f0d)
(k 8 15 0x4dd4575cad0110154a344aa029d27e578eb2bc83a450127e84817e7f1141e06c94a864cfc91c0c03f9eca364cfe064fdd71112b75a07074ec348184ec05522bc8506554a761a305070c18bbcc91c048398258d5f2b4abf497848cfe1a207077c8196224160e7ec355244488bacaf20e92a227ea442767e8491127f07819eec94ab3421afd57883bad06147250af919234bbf60224b092bde6bd23227f1925c3261a4ea244fe7a12e44cfe1a99978f73ac3ad46bd92825e8984d2de612f86a3e7b10d25e2549d9fcf62e4fc98a034b8fa5dfa4c41e72123f054acf47e97a89c9423f452e8a9cf4fa3dc4bcfd035ec6582e5))))
(br 87
(br 98
(k 8 15 0xa712b27b3f3692109f913332f907354ea7c90a3648c4b99a939fc349097a48453a468dce49c97b257c89f0e6c946ceb125a5a4e1a46486c9453a4a24d732172899a2c2353e729cc2ab214e60a45d21272f93967a0e590d2e1a9338c1c23686c950129d1646d0d1ee9b0cd86939336368b298891f27112541dca8711b7cb352624f0d2328693388cf44ebdccd41ab4529ee096a7a81359cc1c4da9320e0a119aec1452e233d4a82e51b82a4c7ba2282a0e2e0a524cea41a2c4f55d49906951062369320c828834665a4467a839ccda0952249e9320d1a9f90809c9748d90a4e0f3d0834e51a9ec15f241c24e0e24c979690746c8420d1a5584acf42ea5a46c85271972b044651622c9eaf48dbe4f22371146445c5c93b944a5458ba36f943827aae9749eb06324d6233324a80a332713d88a331b4a8953e59af3)
(br 92
(k 7 11 0x1052d44ad255a817c53499068d828ad7ea7c256935689320e0a1272b7ea5424c9725f1910bb0c165a28cf712a9356895415fae5236147195683992f199a92f1218cbcd0772895c6d07246418eb51ab61a3cc799473f10151bac28e97071362b52a4fd47239289aa0cf321a8ba5c51cfd071362c50651c8dfabd)
(br 102
(k 7 11 0x92a3286a0c92892af6322a490a261ac9232415521fac928cf38b828c8b92b261aa10226831b424798932965692c4428c83528890c2a549c652a42d1746c4d6c3115484a895494a745c8ca324e830653692746d3f4492e938691746c8d91b96c35f2ad)
(k 8 13 0x8982a4a141839764229632e50175272b4a92572bf420c933f52a12afd13e49c962e09347a37257c917252fd08f49c944989347c65caad0812a5fa2761a485251394693b191124860f0d728a322c9f0eaa913b0d1274fca58ba1227ea3929073cc09f394ea8e32494fd41c2464f9fa8e1ae55091b272fd23692a7ca908da2e46419262249a88992a7d470d56b2430486bf4e621a92c1c4ce4ac124a86bf5064351910786b248cb948ca4b015191923284d849284accd218cd15e60d653a2c9b08dbdd334586b06591bdd36530f6136958dbcc49e1a3ac32ccc86c9d2a21aeb4cc23e4b279ea0c8c91b4943d9d70da59011d70d308830ea8f93a8d5abd))))
(br 98
(k 8 13 0x82a1b3f3e486bac8f84ba7e3223f137c9271f33319a89c0c3fe32eba191327e8b27ef723e44d0d3fbae4aad2167f89e8ad92c4df22427ba7d032062f8f74fb963223ef913f9cc0c46502266819281fe6b39c9d03a1a7e0ac102f5ef358fa4a4fd273ac27e7b038c80cf3f27e33038284fa5d033ac319262527f81cfe1ad509f909161126d2b49d13d4fc844fa2e660f73309eb053f217b82267ac12524f6573f81c4420b3f819f21f2294f94ac7c254f933bfc4fe067c9fe5621d1f3fc7c9fd5a4f52121c869f27f3fdca1ee851fe299110f70581cfc7b896c44ff908409cd212fab6a7b0382b044d6424d60af94fc6c465119989f1fe4e26b113e636f3)
(br 92
(k 8 11 0x2d44851b051057ec0c1e46d2965a2155a46dfae52327e93f868758eb81a3c86a5d2a4ac4ae5b0523e0cef39fbf50d54842d2e2328d93d0f3f12b9390d466068f24e4fe1649d038995f4fc87137378d9fdca4151f4341131b82a3240d2746e1b4727e75a361b4a38c93f49c3fc6e1b350f24492a3dcda4350313139cad1b114fb548f9fe3ad4e4791b44d211faf75489f23d4625a72c6496c348689fa5a72d9e32d5242f30f38fbf52ebd)
(k 8 13 0x11927f0d2543ccda75a849f8f65292e759094641b663118183fcfc93a5c8dbae1a47c49e6b1324f0d25a86c6df2ad081c351f7e8971173f202f721aeb6a89ac7de6206435257593c8f2063f489c95ee21b1b21243a267bc95d6850f346cc24fc9fbf4f310e589ee89c6d0a46e068b11b7c89f3fdd623c6152a8c81a1628679c064e0a54d667433ce323ce3e89a5d5abd17a354bd3951224281a74d539425e667ba06bd8c8b13dd0314a1ee4b295fa2267b947472964abd23628d1392be4929258d925898a344cf78cb955ac1)))))))
(br 105
(br 83
(br 121
(k 8 11 0xad94b951925e2553e12a89294c1959119089f13f310956a8bb4fa95cb1f0f14a9aa255ea172ad13a5ca5297bd64212b4d3542d642f57c9210d592a33470e64650252cbc9791a4eb244be325052f90ae5cb070d54494a0e6ad2e4458c33066ef53b64214d618d55ca244656a4bd72a50d592a3290c1dca30cd50c190bd5f30f1f22ed072955a27b190c19ebe50f10e4d586f16a9254c4a5cf4a38a541e971909d14abb9ebe5ca4c48c89f4bd76a527ac17692f13d5d92f5ca94a48959eb05fb17)
(br 97
(br 131
(k 7 13 0x1452146090a17494a5e6f4886090b2906090b49b5885accbe1e1533f43c548c139cbd1764a542a53a4342b32786a444e8a6a7b2786b252b0524223f21419034359210aa993a952a50d242f987bd45c8948f597a06064ad1712264a1f2f8690f4ac9592b43e5f0d15948c5d2afd1173e40de959fa5f0d48813a6f9e837be60b2724ea995886a5486aa498be61ed5)
(k 8 12 0x13749c888ed609fa4148bbdc7bc3daa670f51ea306569544e1e1fa82a7c6a9fa4b9d660a5427ea3a5dfa44d056ab963e8f10d3564e13b053f4d509ece4fda395e13b3d46486a32d53f45c87d265ab259fb962ea313a54823c5d87bf52a28c5cbf5ca2722748587a543d50d4290f46aa4e56a8a921a50a446aaec0fb3d3d6a21eafd354bee54b84f9929d13112b4d87bd451c3427d1e51bb44f532e5088a329d4f92b43d2a41478c450f54898c3e1a465092330f72b551221a7a9aa9d1da43dea435aa8122e7a92b45dfa3261a4ac3f8df0f6aa55832f))
(br 139
(br 131
(k 6 10 0x1633d0732e6422c5e2ad3545c8c99e85a9ab3d2b64ae5242469494653a3967b0524a3068a2b4c9192e59fc349c89595b2f4168a2c64a495ca2964acada29cc86a4b636090539592fd)
(k 8 13 0x2e50b111e25c9ca88a4aad09f528b159bf43490d5890d4fb045284facdda414ed88872a94eb4445d89f529d7255684fab440c144c53d496a6242ad4fbb5821765ca94112a52553eb314a4ab05fa1ef1f43c415721330525566093d7ed73d3f5826f1fa49cfd82888baca5305ee9f6a99c27d6a5d85ca7aa50c99ea56b31665c8a55da25fa2947e9dab30897e92b768a5395539eaed3213b191cb3d0f795a1e224a572ae4224a539a264f64e14b3d1539ea250ebb6a88cc146ad7492bf41964aed2baa4a8b0d0d59c8a55d945081829ab391aabb10d4ab24de224869aa3dd39324e6954fcf5822ec132e55da5c27c8b6488ca42e55da944a90d4fb055b2f1199ca021d67cce5ca2041f5ca876a83e902d51aae50876aa2572254b50939dd1937b55821ca891da868815aacc4ab05922c4255826f10d2e67e57a4d5aa3))
(k 8 14 0x43cbb12a59b244360ee5059b25ea2cdda7e8bb3261a4347ac3c2561a5cc1dcb5910d5c96613d84c1c4596d3f42ec360eb97288f2cd925d9f486a7a7a9667c8bb28d12394729ea82a1ac983aa47c89289d4f6330772844c34b310d8c8fd4360ee55c8f9435195db543e64a1473f1528f7b8f71832151c3052a7ba3e1e23c8c8a9394f992cfc58c3e0e93222788b5304d5222569fa167056a87ea548120ad560c7c3556a1fa952b48135582f733860a54889fa3052a2ec6a9fab316193a7e54e06c182c7c8fa3288884a4a2b622b513a569fac19dbdd1e23ced434fd2941cd327d14aad13d3d45287d59c651e569090fa56c4452967196aad423e0a729da7ea1a22519435aabb20a3d54a5a84ad038fa1e957e88921ef576881a4273568f521e88a336f4e8951da8586888a329d09595bf50d6ab065e9f))))
(br 87
(br 86
(k 8 13 0x394bd08a46caf1721a928bb2948d1edca25c3da3d7a4dc6f20e7b598a52a442d1237892c1c973daf4d72f17a4c8728eeff0ee4ba0ef346859a24b59e6834f8ff0ef272669fa5e7fc1cf64dd2745d07498ff17b1722e9312f25f377f8a524e2f2d0f6773590d0b944a5c44a945d9523b966991ca8d13a468bd4b9ec929e62e60e24ab95491b3cc4fe4e8bc949290ba2c1d7a932ec84394bd27e6e2cc4be1a4be4abd2167f8b31be5ee583827f254494a9f24a2e67e8394abd13e4052143616b39387741c4f926eb17aa50789fd3eb38ba8c2cceb4f87f92185a2f074988bbf50d13f93a2e45dd649485c3492a1a5d83a4d7241c971e31f20eff12e3b89b1cc4b8fbcc7f8738fa7c258671dc734fc2c3cc7f99d122350b83a4d7a95)
(br 92
(k 8 11 0x20ef520e8bc14b510713983a360a0f621d1b0708d43bcdeaa92cc59886c1d265184992146bd5e6127070674390749c5dfa9510e11317518951b4829174388bc641749f2149a7445d0e5345367e5d49c360e10792a54439b412e83a4e4245c83a4e329d7990f24a97c1ca78939f93983c5dfae51018d92728e4a25c87a1d1788872cbc3952f177e90f3f52524a8cb960e46492cfd1724288a324d62e9708f2549392c1de6bd)
(br 89
(k 7 10 0x3b44ec1622255fa16a51c964e9f0974ca4e19272c6464c344859272872a1ac93fc1cf6192729fa869fcbb43cbc5e92f9b8255497aa1b2f0a596946868bd32495a951f25938435922750d72cbc9c9194950d72a1c6f83c2c5a97a10143af492942a5255fa28421dda5ac95012553227c4057a465015a95c4352564a029cc2d4717)
(k 8 13 0x3fcf30fd4f9ff3725c39495498e564c1c3953245dfa1259f9258bbb4a5395e645cf50fd4962eed0874787751897a4b273da0f0d25e7fa2e46497c947ea4b174391921a4e91b1751b959220276c5c979e6808979e72d7a8f30ef0b41c43c5e4af91467f8b179858c9c7fa5f073d883c9c2055397c65251e683a4b1743b94298ed8d836cd64a49c8bbfde69f5a90745d351028088f46c47c2d1741e4af926a28c35903074ac348790d83bd441e1a8b90725d2afd12724f2512f2f86bb586a1))))
(br 123
(br 89
(k 8 14 0x324255255691954c88a3335525928f11e4645ec1c465255a896c648ca1283c957a8f3a87d3d4fd9c81f67b11153478ed94c65928712f3f4c13f8812e4f1264a78c997bf50f1717a7a8fe1137ab24a523292af51e04a92d89cfd5a514f546476cc4829da7ed25928f3d90717a76c443b51f251ea7ece50f0b1da4955a4450b7e8a524a3f52abd0e24a8eaada28a3203111da485197ab048fa2efd40884c95110952b449d6a52c96124c49aabb2524aad8894916a39a4f258ccbc9f8b54fd0e51cb5cdd4939925414b0bd64f0b101414e68c88c9d430ad6235347905119829eb391272545f8c85f7acbcfd15a20c5f8ca03114e911495e29f)
(br 92
(k 7 11 0x952062ea30a341d2a93206354fd4ab0c7e87aaa5aa2f492a0aa940e0e3f4d50bd40e8f0727217b253d4fd87cbd361019faa4bd083529131751a1c54a0622283a4d0b5ea3c2c22563305206f53f6723f44c62ed58083f4d58b9bc5ea4d5a97)
(k 8 13 0x12f4fc83d1c9f43c819373553ec111ea39869792f14a4667f254fad44947ac1cd50a50db359287d6aa7d6a40c04ecd61ef56aaa43d5aa9710f45daa9f61a84819175190325526192a940c3552524b3b49a16bd4787aa2e9512a42e2680af52e3f452871a2af47aa4a1da3bc844664b17a2b047aa323f5924bc81a6b115aa744b5190e3115ebc49a892bae12027c94db3f083308e2eb8889ac047593d4044dc967f115eb544460624e559a8d549484a333515240d3f4dc44da2128ccd5117587ecac84a221ce33356490f3f5094648cc95036089ec245153d4b444cd66f114644d6230113f96a33255ea3d3ead)))
(br 127
(br 92
(k 8 13 0x93a5ad520ef54143c5279a851d4aa396af44bc51952d59685da0ad54be4e83c347aa0a4bc5293f6ac4e6e9390d4160ee51ca5e88697a7293c8ba69532228b9885497a86c44a390d8091b72b548da2290bce7e4150d242e58384b5ab171aa7aaa50d097cb54abd11ba6917989053d47b07a4beba54a248b97e7e22f054349cc860ee551872a6c728f37a897c3496a1a894c5aaa91e645ce56aa95768712d8b841e428b2429520e4b5aaa98293f20e798a929e83a2d5b217a84bd4aad22279cd42b65a4b62249e02d55e8829ab011aabb2aaa68aacbc8ca5ad59d93325f2d48516ad86889ab456cb46ac046aa0f0515a8392d6ac349c87117456d1f758cf4d8394d7992d20e8b56c85ca97)
(br 86
(k 8 15 0xc92ec3d977351925dc3415dd64c9263d9275db9422289a3697cd4ea25f094b51687885c4e7e44c78982a39b860a8e4e24f0d83af46aa1a53e4245d134bc58a85ca097a0e8b7ac844588d4ac35824a4a9c252144d01089a428931913404a9cdcae49cec58a02224909852a89a2c2ab0d948954be8a2225890d97cdd0127f139692f9a945107a2c3425f3796d5642755ea5c25dda305ea25c9fad49bb065a12741bac1f6024180d2579da0dd652af47a8f586b243d64286911484f54366ec15192712f98a9a6d2128cbac18490a32754baf47aa1ac90ee0ef4d86b052a4fc41bac4ede697a5c86b05629f)
(k 7 13 0x2942648543aa4f31054f88754b5489879cfc4ca7d079091b41dca44d1b243077cad47ca1a48486a553ec1080aa4809eaf92124e6027ab9444dca9b1da3d498a032d7c91328dca8f1f220258cb4ed3d4405ca9aa2f3d8d88ccd51779845e7b01465aa9f5a8f913d84a26e51623e42033f3e4aee547c6c45dda7a90972bcd76a1)))
(br 131
(k 8 13 0x499e60937c9cb4d1e73d50ad4bd05eb9449e170d51ab4438a3a1e5e828bd43479a5e85b9546b9272569ca49d921392a67e81d1d0e0de730fd9c8e59fa1c7292f7a8f9928952e525828bd21c810aec90ad0da95649be1b2785acc3e56a5353d508fd4147a9fb0312a82a1f0d146bd5cb0c3f4d520a7aa1a7ec2d6645cf508d859270d5691709fb550e72c2c94a1a90897c34ea3c4d523d0645c1a632d52170d4aab57a2a47a9fa86a85863d505252fd2428b903485ea0812568a82c5dfb3925e2f52125e37c36163f4a2c362ead22e126a09418f8a997c85eaf30a0c85e60be86c9c24c5f9fc86163f50d4142b68b218b8b6a73050bd2b68b214645886f0be5d43919485030d97b957297)
(br 135
(k 7 11 0x43aec799478d92f47ad43c92ac10d54392a1aa7d3b4479e68da548d8f526e6e4b4ed479ab2f5a9763cc729fa465db1b434d558a842244db066e434d521a4353ac91264793a49cf675ad4929fa4e91786b052a236869ab311eceb13a86b0562ad)
(br 86
(k 7 13 0x19260bb45ecd4b53947587360c94789aa98a1a4fe4a51e6e1829d2367ec34d502da0d4af1a78c125a15c60a0dfb0d3543f4d54954af19d886a0d0118252c964e4f4e5434831aa78c95d6a327e355667592e26ea512d4351b39c9582b127a80a32294c12cceb928c17e84e632ed3f53a4648d9de1a464fd4345994b25789aa95)
(k 8 13 0x5e94a892545e92a5a9c417725255da1c49ea556a99102869274e9e20e2bd2028cad4ae2949d2d4fe434829db393f52585a8c4348910d1cd2244c957a4153a5a84bd1b9ec14fd10264a170d4ab0427a40ad49d2660213a7f14713b119e9e44f56a51d7a872c4e24150d08cd1d0e5293258c948f8fe52501494589dd7646e8f3d3e85e94a8dcf52f06f4c85dc95830517a8728d122ba46e7a405194957b474ab5476a1a39492bb5321e2ed119529f2b5798bb2cdfa24a968f3167019ead5aaa1))))))))
(br 97
(br 83
(br 131
(br 129
(k 8 12 0xb93b47e89186a74bd13a4f448aab2f7e8c127448d15da4c491c35190ce4651148d159a6512243d31768b9285fa4bccd07397a8f0f19a9109e9f86a1488a1e44522648c92ab0f0971e4b298c45da22f4521f297e865234a10cd32955334de50a44469429f07313e5e28e7ec927ea98274c64f07673978326eb29a3c3e1a951114889799c8492f88a444ea7e7a10a51ca49f43c879922448519309accbe1ac50a913e5e54e4245c46c844be430f3382748527c343e53a274a3ce4e71f45c9789d3c91b214f8950cea928d92f5)
(br 117
(k 7 10 0xa928a9f86584a1443d7a90a2ec50bd889190a99fc467a445eed528a9292521e48a5622cd28e2a6561433f488b128e9587848cfe2e257210cd4889146cfe230d087ca69212b2919b1912a5e9522a59b259f8950794ac4466c96561225490b3f49c4a90a58c3e1aed06093a1bd230d9389d909210c12754386c9d3e11e5ccfc5cc8447c5e7227f25284cd28a9fbb65705)
(br 135
(k 7 14 0x7ac8682a4dac2cb490f590a5359b5cfc13d063d52533d4c92a62a48f590a5224aa90fd3b6528c8f710a790d544b364abd17a669eb2119af93386a86acbe1b191497e9da86ca431a527ac852e17a1bd2a4b57dec6691919af9252ed1f290bd498a4294c352e21c949bd5f630b1548f53f42a75192a2256652ed4a8956684ebd4cd908cd0a9a7642f57c92914d5661257cbe1a73)
(k 8 13 0x1eb2141431642cd1fa869427c91f4659a911524a466c952212acd2a592a30c58b92f20a256526f95845dfa95315221177a98a8119ab32a592274bd1464ac494f73f9eb1486a3292b344fc4acae5243646254f512b258bbf4095174de9d1528d7a88d3258a113253149566c86c6af10d489e6435393ce5e5acb31f23149591838b1652828f321ac997dec868cd929291230d4a9194844ebe5252530d62d8d5e254d504ac95da15f2582cac2758b2104fa767a13b3d6a8629ab3d2729d82be44293a15f05958c123d2f4889d3144e982956492f14360c153f0d398335f207748ec66f86a44f30c533642132c511e37a561ac951c9c142648ca9527464b34bda48b18d53f50549552911192c72533a7c66952c99f84693af5314629ea2760a9f13a82b2642f7))))
(br 135
(br 122
(k 7 9 0x2244a87d72a3c7b29ac1098dad3a8b84ea55137cb544b87ba044e90aa9254f63062efd26a7ca6222ea6cd531a589f39498be5171f260c866ef3090c35323c50d21a5c9edfa434976a84aa1aa13569a152f14342666a21b75574ba9d0176ba9d4a95d54b566220486a548693a4352a390869bd2a40b55832f)
(br 140
(k 7 13 0x2f47897694cfceb08f1ed9a4d40cd33cd52e3dcfc10e7bb1d34a5cc57b1109f7684ed0c1e66af15e84ecc5caf31294282f65e8525225caf97a561a252bd08597c35cac121a5e90a2f4e54e89d224973065e4fc3049aaf50a4fd3ae5898e5071448733d94b75a742a67b2db0407a9d9a9174bc3d869ca974a823c7b1c66a9d0f64d52e2746744af59ad5)
(br 68
(k 7 10 0x4c4cb11334ed182173211f33179b944a9ca29ae52552f60c346099225f0d7289f292e52a44f95285255da11e7319ca09061cd5622ef732a1423c37b066e5c8bb559e57a0f28f66c944d60213b3545d1119af917a4d53a44df2e598884cd52f8687d0ba4ac34bd1524ab364ad5)
(k 8 13 0xed13f9c83052b49948d55544a52f9faf4aa92b0309594b9662fd1ca1024250a4ab544aa5f115e9da13f898f24aa5c2149d898f24acc5fb3517a1fa66aa4bd396623944aaf5823b42152abd22ecd75c942549d3cce23353217a4fa06fd3950d42898af41028597bf43b52a5e9caf34b894a62e57c8254b97ea1a1fe4b3f25f033d84a52afd013cca855ec941f45e9948510364a565f0d10d94a621da8592b95829b09acbdfa72839cbc4e8cecd6a872a4a86cbc869255e9ca4a47f4a901335ab4d0957e82ecbdca6acc4f63347699b1122266b55d60e527686a6a727329a9ab35f21aa485cab90ed728559e57b251214c65f0d1aa7e8c986a55832b))))
(br 123
(br 114
(k 7 10 0x11924a275fa4fc896a95f94c4c609720bd3b652c120a94bf48093d82b54f71f139a989ea4ac13f4d59f8fd26ad509e2f53e57b068624a2e4d52fcfd47171ea5149e8ca6ad460a534fd12ed580a42354ac93d408814f4f5a8a5c9e9aa8924a7a8819eb062e4a4b91925c93d40b06332f)
(k 8 13 0x24b3f1fab32230324a7ec5c3566a354fd8b9370c18bd0c495358b878c966e678888bbf44aa0a7ab044462ed5b8a7c3d4989731113f91c15520ed8f9942755e7b2be670e690a228ccbd664448cc14ed3d51f20a19d8a2d7217acbe062744c8eb51b14cd102d50b94b966fd8b8829ea992223ae2ed509d59bf4829ea76b053f390652760a47d177a8951128c93b052068b9394abd4c55189d2324ab343e91a2567a4eb16220659e93a953b4f56092345cb322ef57eb248f866d4e5e16654a749aa4ac54c8c524abd5182cd3b35167177e825e5e91af44d66291c5dab01))
(br 139
(br 126
(k 7 11 0x40c9fa8c4e895274fe2648f27a7a99e062f4cd1e6954fc3cd2a66d8d5eb309792b35a494b808954050d3b8af4fc4d6262e60a65b08cd3543cd5e9520279a743e92a4eb967a3ccbb13f1034b94a6ae57aa5c829aaa49724f4c91495165e4a9961a7a8a32ecbd2564ac1)
(br 121
(k 6 9 0x7ac849c846b94bd90aec3d4fe394bd579660811753af5232e54b88cb94f560d2c2be4a3e58a0973e67a9d305aa2ba9eb042f64a1743c8ca819ebe5cb27)
(br 106
(k 7 11 0x25ebd33460ce44b9e34b08d2f5762ed9a10243a24992344652a82a5c4091aa372cfc4153e9f846cfd464953d13a66cd413a8d4f9024a99b1147bac11a7f518143617ccf4286c30d0e650c951e1dc6727a28ec27f9184f9ca80cf428d43251460a1b0cf51e97c35020feb3072cbcca50a2497a5e6b27)
(k 8 13 0x7299a7f2ec1e4e55eabc66bac047975f2e59e8e5868eb6685d90d3349d649ca8920657acc8093d05dacc35ca9797a649a8cd44a024344492f35205ca3d4e512a2753d435ca89648cd19a5eaed0118a2259ac90fe2f67e2f5d664b964a3e5050ee8cb344f4fa4e91ae59ca8c44864a8e7a4d49aaf44d61a92b3451b15e223244a7d0113a19c9d9eb149a88f9eb342767b05818a312b4ec14bd048a551ecd75c4424a7599492b252a1928f1930d2724f9929d829ea2328112f2e88128697974fb3d1464a457c9e8697c35ca51428dd61944795e8393832a05772513d5163224c3c9468192b957ac1))))
(br 143
(k 8 14 0x1762f4cd75c4426566172e54bbf47a9da4a8b97291112e5dca57ac11d63564e3f4fe578eb12b7eabd0609d93b5493a06fd8089d2067f09d54abd920bd94a0a415dac11019a90394bf48290520b3d3f92e75b55ca7b21229a81325ca9087ed252b1925dc84578815452ee5a582e6a2a29e4a4a8a5cb943d5ca544c92087b2cc97a4a743f4cd394e63d4e53f5022241134d72c04f54ea64252957e8fd728b9828c90fae57ab06072f166729f21aab3182bd20ae509d82be4e63f49ab34bd1aaf929625f094049e85d44c16a23553f7cb952e1014e99ab32564d602bd3e482a3280b955e3f4f924a0f325849fabd0ca648fd5c8fd1f5824250125f195eb9576444599f2cd2124d6227cb5480a32e5758f5394535ea828f5415dac10bb394728e57aa5cc1a3bf6068f060bf5215d86a97a7ec047693d6a9215153d72c664ef3)
(k 7 11 0x6523c519fa9d1054e99a4957a1f2f362901252f34a93d4944abf46292af372c24335663cd255e8c172c6432a0a23d663344ac1512255f2286956086528c970ca7b1ca4a89532ca44a935514ca334959ec8dfa1ecb33043d94619ac9404e54c982774645d8b319a77648b380864a64c172a265f0d))))))
(br 123
(br 89
(br 96
(k 7 11 0x5abb44ac141f48fa5e9d9cbd4172952760a7e841672b9495da12b253244a9054ece5ea7f1264c8bd4887ace52aaf24e278255269d8288ba3e8d9b48da5e8fa75ea1268ba55fa222b9242f5495da1224a913255ea7c4de42466524de4a1fc738f92949505464a60be5ccfc7f2329f338af3d899224951324a9054652e6512eb9978930ea92a546492676a7e36e5)
(k 8 15 0x950c54889564a027f12280abc334ed5092a5255e244970a4b34ed5092a25522335052729fbb52e4f192af0bd928732760a27f19495da9f38c1c1ca972463e29292a031f04fd864e47ea61227f25c50a4a9f9f917a7dfca63944a92273202811cab91013952e1d4fe4fa765e2bc57c04c917a4d8952767a9f092c9cfee58d84bcfc578a14f993498391b2ac25480a863e73152489014e9014a9fc40636489014e89d50abcf62449f8b9a7aa43967e2e4e54065e971721eb392a53a7f07d5c97a24f073d53a9f33bf43c56a3947abc49e314e61ea8091f72bf48fc1c3d67213af5728c5204584be9d80cbd2e12ec50ab3c67a96ad4414e522e88a373d2260217c7346c9e9131141d8a237357aa753e274648a4cb43dcf602b512f4f992f513ae512a4e5014ebf55e99))
(br 92
(br 79
(k 7 11 0x10518b4d20b6d3b4bd0e5369174b9364b51f4948ba3e977a8bd83bf42327e9f49f89d2f64307224a63d44e67f1909d90c1c21d3a4a93f27f1941cfa390c5232e53e86f4e91b76d048ca0ebd2fa8c7297a7e9037a8893f4f58b8729bc938284dcc5075b496af622d507ec5e4a90a324950724a5a92a4c51a9b4642564a27672f52789d1ea8ca22829fa9520a8db684ec14909214ebd4e53b682c1)
(k 8 12 0x2fa152b171ea2262e283390f57e9ab0f9faa441dea6a90509d3b60ef53567280c0c8c93f928891fa92c1e1e80af41366d13a5497dfa27e9b6a88914f8ba06153412f67e5f51b941eb0f1826a9fa51c5d2a28c82a02d5819234fd053d44fe0a7a9daa30929eb0f9fbf496a0a11b3f7a887cfdfad5548759829320a4c5fa9d1fa4fdaa1fb3f60a6c81881c6d17b687d1ea632a495a0a8dca7f06aaa47ec5c414f597c0e723f447e2ed58083d5aaa90d57a8a7b54f57ec5c255fa6aaf61e0fb412428b87d2825d232ed2f4bf2f0fa76b048b832cb60ad523e14cde065a7ca496c4d1747ea21064dcb61e4fc96c3d1f48c9ca5b172fbf5ca97))
(br 98
(k 7 12 0x2644062297080a0e974093a9512f03125439014b946e509d28d114b9111032183a7c32491c04978186a89ac7d3788a5c49622445aa225473f4f92313e87c6c4c895225472572aac4f8f619283a7c2748d9cb9546af22225d016a8eb1e25f101978be9751872a027b20272a8d5e23292c4478a22a32221f45f22e889dd2e4944d52d4bc4512d522211a78c467a92c1d3ebd)
(k 8 13 0x3053a55c3c97a6aa384f8784b8cb3912578c3e7ea90a99cc0c2147f8d891d7d3f5183f89d4bac443d2ea97e81f4ff2360b941e285236d55491b41d6a1da85156b560a7c24a8dad5327e9aa3b47aa0a76a8c3d61ed50638793e202af9192efd125838928ca4aca46485f3392e9d13eab7e9131fa82a8e7520a525fa92a4441dfa929ea3d52f0f20a9f6acfd521ea5f27c8292f15e4fc6dea99078aa4be57a8c17c46d024a946af9181d52b29274814bbf44d55240820a7e9ea752f906a94b87ea053ed58b83b4f551cbc3d9124e4c9404be4fc6c4a5eb070977aa0a80b5606a1))))
(br 87
(br 98
(k 8 13 0x12ebd01930d489dcf626a9f4490112b397c86b122770e5928a19cbe47288d9cbac4899272a262ea313f43894a6af98783952584cfc40440c948ca0292a1d224053a4052ab30a34494d4f5424053a28a8dd650127b6f4abe64e3c44a8a612b1144cfc1e2794885d3353a4aacc4953d40be62ef309d4a84f5424492af93995b1125090d48c94f6284892444891a44a7c4952246af449d21434e6955186f19b0b24c499054f8ac926734acac3c68a9cc5c2756619b2b43d2a0e678a340e71f409263c4de9d4fc849c9393684b8da819e895669451e73d12e37ce53af91e2bd192878468df4d12345268649ac9329a90c2e7e3250f94c34e307)
(br 80
(br 131
(k 7 10 0x95464ed2b61da66d169245d2b23e85a2f494abf48ba328596349ca492b1b8fc143f6723f44acfc326b64ac6e52f51ea3e52b0ba40cf56a45ca97e8a976885acc40c5c3daa59b251224fd273359242495d1464a573f2572735895cfc1c6b254c9e170d)
(k 8 12 0xf924a8092f10f1b8291b7a99a9927e3e636f327e1ec1cd2a26b1b66acd0e0ea829ea3cd2b3f4bbf47c89f4c90d3e50e1eaf31eafd4bc3c414ed12a4bbf53e0ce9192e335053dbf55227b0111996bcd0520278b34828788ca870ca81669354a50b12979a368095d2afd5989d11b2730196885cae4ab57c8990ae5dc6c4a93f2cd9b250b34e92f48d35668b325d2afd86c9c7c8cd4092a3acf91397c9d695112cd9292d12a46c149ea5af511b4ac342ee1acd4c8494cd9ca0281272955188ccb478b344d53d8d823e969fa065af57987719a8f12a56e6a971020ca87669354aacc4151a24a816694646ca34ac8dfb17))
(br 131
(k 7 10 0x4145e9054e99b190ea335132513af501d4ca534383f502c11d645ec68f4191b274de27a9c93932d8c7e99b2b39a549284a9be1a414cd0df0d252f50c1334de959fc2c869ea0f35392892af4e24ad394a9051059bc352527e9ba569ca55d693)
(br 147
(k 7 11 0x21afd10544b0486925434ca9921aa925e728434e280c6e0a7ea7415c72cb54d4c8932763204d9ea643ca7602b50c13ce323f4c186a020f291112328e29392af492a024496a54880bcd3acd101b59014ae3646c37a745e99a8124a8c9257e975e6126829cb3d3f50d4c905232e52f494a36fd1270d6090d20a1f2f3404f24056b3d1094150daacac829fa24e4a26afd4961a651053352549c651e95)
(k 8 12 0x244990bd395124a8774c8cd47cdc394bd488b1a36f34a8b52f4cd0ca5aa551e04d929ea80ad5328709d809ea7e87ea5472cbd820fd4a99a574bd1e79a5c9289516a4ea64fd978a92449d25421a7e9fc934ab043d4952b8f52d49549a66363f4f52030524a46d25325ea4f602b525680af4245018d9fa414fd9ca542d60264b351e23292919494f2bd2022664ab51321753af517a2744ec6dea0cb6346dfa9524a4ab35e717)))))
(br 131
(br 75
(br 92
(k 6 10 0x2a5033d4fd414cf3922e25f3f4e6323f50d28286c164e126c509d829be423d5050f2d51da7eb063e9f1da275eaf31aa7a854d3f5e89535607297e8c554d2f0b12ea9594d1e1b0f)
(k 8 15 0x10b47d2143c8f838ac68f030b21d4913284265ed541448b3512354938b528ecd9f99c8299a9d304fa19a6aa0a8908f488c13553f0d9b905434eb41809f0d3aa0a9d1054eb549e9da82ad48f88f1be4e28e753cc86a467ecd3892349c90a2e79cfc7590d3044649e4fb548f81d1c3f47ed250d93c2c4e8cd1e64fa74e21fa7a903a2dcd6b58d53478aabf58220c7cbcc9f8f993a7dab1f4aacc3e466c648c9f33d6a887c0d19768d506ac9e92b345ca4c0dfa1f3278288bcfc2766294a6f037a894bb4f5414792064fd039c9e63f4f587a75094a9292450f1294be1e9d10a4ac261aa123284894cfe1a1f20de715999e720e2b34892128e8fa547ca0a86c9c465028882cc9e7190893828d54a9473f4f8952d61ec5))
(br 79
(k 8 12 0x12a9120a6a9e2b51196a8d58288f215da86a84828e26a982b90b3286920d6c528443acce211e4ead424d3a478796aacd2a2747a9fa769e5730316a304494f2bd0f29d1d6b55989d27a92af48dad58a125769fb2f12546d6b3d0a98dc154220640cf34709cbae0a935c99cb69f24f6064bc92a8aa6c85054f6563f4d54144bd0521282cf4ed95ad5422553d1db1f0d53b50da3bac2d479a391b3550d47d2b031aa829053f44ec3617275989d254909058da1e51e064bd059393c08d869fac14a8a6ad4799095f54d1f3ad2782cac7a9278284acad03415db415c9cc90a5e8d8bd4364e2429d4367e4149d3b44e9fa769255e9e44850d938504a7270faa99f9bd72a3)
(k 8 12 0x2f47c97a414cd59c6c878938ba1a20a9d21b1b21b0f7c92b08fc16572743d7212acd0ea414ed48c7c7ca1727599cc588b1334a48e67513a6699c4659a3368a91111668733a8731fa7948a55662543569a5159a769294267ab5508a10f53f63f2f10a255fa768a3ca5eab15cc0c76a0a8b8ed81a1a3b505434a690d4153a955c8b521a41449c956a444ed47d229520a86a748891927f118fb3566eb19a4a876a8e7524606324918684ea1aa17c8793cd7aa3)))
(br 135
(br 75
(k 8 14 0xe51cab12a450d477ca7e27a744a89558952fd1ca4092ac11ea464cd3b41f25493f2d9bbd5e62144d8ca2761b3509da7a5478a1af57e90112d53503191fa868957aaa5aaa11ea868cd09555a744e8cebd13f2d88846556954bdaac5032a749099c795ea5a2d481a7e957684ac4447d3b1926aed242f504e97b551134d909ea09f478cb95e609b8184ea6d7a8501e66296af6aa0f2bd1135492f44d7a9d9a994988571fe6a0968f1ec93a52530964199440cf69b4ea54b3879254be4a535194968659a8959494e9e4c432ca42c4db2d4db949c8a8c5d1f9a82765e9f45c26eb2e596bd5fa3d4672327acb4e51764351909f298f6f59f94724cce53c51e5f1972a1c86a327a844cc529465ca952028888bcb5ea254e529abd8c9e5aa242b51aa5aa7c1f49e1f4f22d4bae51ea4c5297e94786a5582b9)
(k 7 10 0xc509d23582b9017e5e76ad47cb55424c4f319c729fa42cbb97a3c449d6d51aa729ea235fa495dac15c9e426485548f95a87e91f6aaa4969dab55089b0715da2440a6af962879a4a7ea229b0d58c8b5395373107f2edaa895ca1c51d17398b916c5c9fc5a8d55ccc4da10a6aaf47f448f509d7abccd57c8b97583fa4e8b9253d492bf50da3ae58295))
(br 98
(k 7 10 0xd593a5a728471de36bb1324b6221772d6aa5c3ce4e818671aa7f8dacc0cf2740daa798bd2d63624d462f50d5dbe44d5255e8bd8d897112bb12eb34c83f9768124a9ec45e60a69ea5e8111a5445f4bc45aa1aa1dc5f88a5d473f)
(br 92
(k 8 12 0x3f44a91ac12363f50e21a7eb04a5a068f4a92d3f52551d1c24aa33cc96a1ac172896a4b3f21a96b05ea4652543497cb5aa2552b1599fbd5fa8104693b61828bb9287289782ce45a97b255185860a9d20a8d11b0d6083052a4b5ca92d2c95c15fa930f25aa4a2729d12ebd5189d2f5e62cc5e92a977e86d1fa5e9e43ca55ab351aa3569e25a7d23482a7632255050fa3691ad5b68931fcbb0a5cd56a829516abae5619d033aca30796aa5d7b11)
(k 8 13 0x3ead4464e244a741aa7d5a97a4bd1b3cc39a3d3a4106aa5d7a25a4b53f46e7a713d458ceb46cce479aa7d222bd5aa1c223050adcd636f54e88c83e9ce4aeb2029e9eb1b40d6a4f5111014648dbd53b356a9350d588cf44f5ab191d62d47d39c957a7904f63686b04d511f95a328f7592713d3d68f1b3987aa1a7eb043cb54fe0714e8f2d51ea5ea1a7eb052e9505dc6e0a40c4150a415771b7a92d24a494da8f0bb92a7a968f19abcc9ec6d6a25c25d2ab37e92d2544bcf4598794bcd40eb5acf4f24ad1daaa1))))))))
(br 93
(br 121
(br 127
(k 8 14 0x4fc8992ead08d4bae4569eaa70a7cb52189a02334ed3d54214a9abb490bd572234d5538c50b97699a62a344f54ed540c5c6a9ea1b58a465da27a5cb5429632ed26a28e5a9eb149691b9ebd62e3b43054e23572f590a7c809aa2e4ad7691722ea32c513043a35722254f217aaa411317479014b8464d68ba7d8a28b19085988a4cbe32ed23284a2e1f6433d0d5408ad243194284fc64f244cd54ebd1135c9135689f28e8727a968a129e631709745e5b137a84488d7aa9cb90adc5d674392e2831753ab6424f425ce2ad0871c512c5056d353d93a9e12e5)
(br 139
(br 83
(k 8 12 0x4bd3d25f450e589ce408d7a9cb4115f3dada5f2127226a92bf539518e5232ed1127cc942368af590d8c578bd3d4f1394459cafd4482e90e8b1e4af5981025ebc55e72cbc459cad552840ca47ac85834b2423d4f2578d51aa7a9fa893e50f0f1667c8e53d476cd45994b255c898b95351ca2955f3d9484fb042cd5e1e58249494486875118a3951a314895ebe68a28c15b3580a4a7a8b33d4f99ed449893d7cb947e8a39eb05ab27)
(k 8 13 0x45ae425a715a83caf4b54783caf47aad6362d45ac95e22047d21c8091243a95aa3d4fd3b4729fa76a7a7ac6c769fa92bc542354f11ab2711a1bca56a896d3de2a31026a9251c5e287628c5354f51192264a7d1ea8d24a294972ce327abb4449eafd5ca7c3b4f23b4a5589494053514b256684b91a7703ba36423d4e20de50be497a964a5d0da7c9122454a3e51e8724a7cb355a3e5252029292946e7a7911b3c55a87092bc54acd0f924abd3c893234f16694d8a18a7117a7698a7ad24788ad294ca19432a3e5f25152125859954a3c45052f929955a2247114a5d2b58a8712d24b3d62847c957a791015295a2b47ca94a18d949495e2cd598fd08f3a8caed2b47e98a7aa3572af))
(k 8 13 0xa09525ec9535050b35674924a66be4485721f2cd808c521d212c692294f92ce4b0b14a5e8a56694e334e550821e4ab32f443b955a1664957a791ca2b5f259a1c59b358b090b9909cb191568087a9ca7140472ae52e173212c4598ad315f2cd938e51ca7cb149f9ca405f2ad14a6299a2167cc9c96b3438d5232bd226fd0bd9784b912bd24eb36a88717a794fcd449e26f91aa97812df32789b947c95a3c5455e9ea465cb2153c7c538c51aa7e9dab943853cc42b47aae50f3f5481e2879f8874584f1e294c4d2ead09727deab91ea305daa79089731418256d0e424c5e225c896aa9d7a2846aa2622697aa94ead08727c56a9e6ac515a4854e8d8a76abd5f30f)))
(br 127
(k 7 11 0x4fae427e0a2f546a70469ca2353f055c89ec5d1951896b34a913d27af98bb955b3921a6685151a875e90d09f8bc157222e8328d4f1103898cbd3952e1c42972d8ba0d0e41433a1c49d175ea8d8a1469f1471116249d470d12e49d334fc157219a479cc91a0c86a4627a451ca878ba8d4ed5056a1c9731843b144fae488a6c4b90ead9982cf0156a1c9791911464b3c8d472f)
(k 8 13 0x97a4617a42606ab48d4f1f0c52848885ea9daa894648494e47ab556132609ab4323d3e0d55ca7e5f0f15a354f22227d16a714345297a2f47d5ac9416a3cc94fa2943ccac3caf5120bd928bd9e9e4b138b541268f92a845aa0a2ce4a3b449692a09f489518e52948d6090550428ec64352d59c6459cadaab94f8b317a24d8a11a935cb048f1255988f4192523d26ad5789f54c88c0cb318211b050b5a2566cd6a85eb0482b553e6711a2cdaa2a646c4459c9410d334ab3f599cad5439032cd3e8f11e11b110f3253567e11b190ee8cc9423632d537a8d4f17)))
(br 87
(br 98
(k 8 11 0x3965e7f9ec54d2f43acc435e2a99294347fc85054690d1caff3da4c3fc25ca72f3dcf63c4979fe45cf14594c7fa2e8321a7888c9965eb34388dbfc9ca364360f1749ab44dcf74d8ff298b5c5d0614c8ba0d4a43cff4dcf7558ff21a7fc1c27895416731749b042f4e591a5e2332f1caab9c81ee432f838a741c8da0ebd09ee512346d2f30921789ddfe4350717b2521a495e2ad1e2c906f14e8724e96e5091528f1438f9498f146ce62ea3)
(br 94
(k 7 11 0xf743c8b8789c527071064950d49b047f9ca80a8c86892993175183de4a891264fa544f94b8bc3582b302533b3dc34e50f64f927258389b41d46b91174182965f0959892c1d2622f2526a9292549aa63620e8ba0c839ec3dd0788a2e935c89dc1d178692f4852d27691a2f0d7884590e530a746a8c469f225b434fa0c4ac51cb6228d90d2373d20f5590a4dfead)
(k 8 13 0x8c92b053b48c8938b9fee50ff27c934ac3412b17498b5394ed4353eb312645d3e27c8389ca4c9ca0e2e27dee8d82824e2f2d03dd1746a4e57055a893434b320e20e2e9f7694b3b50d1566d10641d2651a044353e9572ae422ca3468a73dcf611786a0d3e20f3b3fc496ba5867239525434868f992a3e971749ab44bdee4956a465ca113197689d117828a992bb4849078ca4ae5509172332112f5990724c1d65e8754887897c860ef14f8f127278acca9152930891c5e29f8bc955ac9)))
(br 123
(k 8 11 0x56905609fc60a2244d1146c829ca92b04fe237354463e04895d9b1119b1b47aac8f8c920a76b0458ab4fe192ed09588b34272ed649194959a6920ab147c5c6294a4c88f958a320272a64484caad1194051e0cb114055acd20e7291b8095abd142202a50e695478e5314ed202bd518ed4c8459948f242425194066a7356b250f2f16a41d3d4a84bd6a8f3e95a41447947197289cc6d21147197692f45c8bab423c40cf52a2571912b3d4ec1482b944f60a92bb58240455c949a91f4bd1b9e8ab92c457a9f)
(br 131
(k 8 13 0x1ab1f1aa16265668ed3350564a3c6a99a335924e52e2c4d5539bc3f89494178c94a0d14d58f9212b4a9a8e4455a4452541522cd1aa56af4c911e6ab965e871826a8b135676394a91aa6725cde3f8434f2828d5254ad39562c11da82b251e9329a8894782a1a1bce50732052ab53544a81bd2b3d82a74ad02567f4b8894b8b94b49c4a9bc544914a9e6760f325a3c34928b9435258296aed60878a5413d1e339f48d851ce22ca55e2ad2a651d3d8dc148db949ca3646e3212b1b12af192bb59203cc7e8a4fc4b91f3cb567b1117321131a392b49e770d03cb549e93c957a9f)
(k 7 11 0x3b5826aa7c13ac524aed6084659a676aaac25648a3e4a889251db390ed9c9bd824ac378c19e99b396a8479f53d4147892a2556a3c546ad08f9789128e4a24a918dbb428f253b8255252ba8d5abd1da868bd106ad0895e9e45e87356a564a0a79ea745392b5cad48c925868a79ea560ac120a9692b8688ca7495cb420b474acf44ad2b0d6080f325a3be4518f30d12a51925103a3cf4f3115eb553f17)))))))))
(br 98
(br 115
(br 131
(br 97
(br 87
(k 7 12 0x405f333092be6667b0711ae6679a2c4f6668787ccf5059c889244a122c82a3c958a8275f20e29345cf424cba564d70d0d6bd7884951e8122c9566cac488f95091e23d2a0b2f9255271b092cf51d599154147988164cf440c762e14e8d2549d90835c75153c57a4acacc152947438d1e1aeb)
(k 8 12 0x26c278de0e26f78892bc5e60f13b8de404beb52de668b09521a9d478cd4354e19d36242b52f5170f27e8e8a2c544068b1d2b30d9784a93ab321e37a4c2749e1ae7e5561ea70a7669154352a1e48ea1a9d2785ea74ce8f958b723a164f39ead41272b9ea024f6264aacd16254792568b06b1e5661e572674dc0c28447a757222d1f2427ca1c476062829cc1466c75f28f5a847be44751f0311e8b5bc6c086a0a9547a757223c8aa3a2559249c5c8a81c67a818ec0d6a27a51e3b030cd8e93f82c356e10a4fd230d27a43c12d1b1d90a04429224b8cd4f5053c90d4153a95037c3e424b91d43d3abd538992544bcbc4e89d9f9bc274973890d4cc7c8e8da4552a4749186a3d66eb))
(br 89
(br 117
(k 8 13 0x1271d2428ed049c9e224c87a5c9422ede43872a43474b89524272a6472a5c9f2f04ec84a29e2793b875204515ca86a42994b8e50b54a94f3d0e5a5c950d43c7c8692b9ea4209972a5c72a74c1a59150b1a2e2a4bc5c2f62a8ec0c4c93ae517a8e91d3953b21978952648284ac967a24c998ead43550d3091d4360624a95a55e28b20678a767e6f24a4e62a3245d9e9395144bd463a27319495050f33267b1536915274455e664cf52a4652527b151453cc75ca47c4a53b48a9c489164bc5d2586a3c449161023cc55194a5211031d53840c756a485052c3150932054e9bc74a8a8b0d0d6272b925526474f353cf62e25eacd15210de0f2d5435263550e1e51f4b1033911e6a8d55ea1b1512b4a95a86bc64aaf)
(k 8 13 0x255e2877993c0d59ebce2a24af3789bc9088f899212764d8952e50143cfe169711d908ad296a77882d4a7496972124282ce4538815a90145a4b15092cfcd64f50d21a56c9526434bd4f54ef19584667a0959fcf64af112f496969d8792544595992d2e57157990d495154148ea4b4b24b2185abc8c89dc644bc45219e8d58a8b98e8499ec9b22621a7927497a79ad328b839a766b1ed4e4c511454909294993e9dcf44f91e26d2e44cb927c756a0a744e5ea793c25501a589b35a8e499bc97a26a389153a3d1703))
(br 87
(k 8 12 0x22c929cc868b99090d4a9ca41495395215a886c152115a6b45a4c454a7728810729c5026ac551629c45d21459ca2427b5eccca6081508813253725103171ca17a72a425f1015e95a6b45cccc649447c5441464cf49ec75024ac5c22a8d24b3d4a853a35172112b474ad8b8a59e4a9a8ef192c348a90d456564364a8e886972891729514e8d27642e549bac789aa8e89b92829e2a11e53c54f2bd0a599b333c64a0e34513346ca492bc62a959583ae7a8124a78894a362a9519a92a3a1e4bd11ecd017e9671a2a362a233330e2479ab159ea2e2e474398a5cf5e3257c88f2748ca2a2b64a8727a5162252e4a8aa55caf3)
(k 8 11 0x8ebe52187a2c2672b12599be4e545bcc4ac5a94f210b529e3b13499331455a91d3cc051319a4753d898e5484cd44d6a0e72b44cf2a745845b34879e43c88b66ad5370309b9290f898528fe5923a4ec3d4e4f43c8cd45c5449849a056a48490a7a8153c76064c43bc848ea420f32bbc890a1482a45024f5531e516a713f82aa7258689125c9994e9d09d35a6ca09e244d21328a73ca2d7a4551d11f2523a4549fc6447c967a7926623c9d4593d4748ea74e64944ecccd72f086a3a85499365049bc743cc353229c2ed05334ec85caeb))))
(br 137
(br 89
(br 71
(br 123
(k 7 10 0xa3c643ce3288cf4406962d493c051979845c667213aa722c93a96b588cd43c5199c88bc642962ef17991722e9a9cb4f88cb45b93d4095d0d25592d4f535b7d2de626b4b40e2252c55d3c4893b372e42065a8c9936f9cc749391d394ada591d2d57226d196383e4e5a59e44d95ab54b48ea6a2ac7d22e8f19b78a0bcc9ed1c52cac52a22a3ab5e325)
(k 8 12 0x1f2c14445696f829f3390ad55882ce51185c9c8684b0a5929aa5b42cde49c72983152032d3e879d3d0b4ac9b4c82965a14b199cc2d16c71e656a4a13c80a1627d7497a5c6aa4af1968c11bc569aa609f482882d0e1a991326089ac055ab514195a320eab556c964e264a5bcc95b549ec962a1f4aea5b2b18248c6452cf439535808e51a4c17cab672eb29e354de25c9d4d84a52f45b549ab06de4ac9ca6c2da964da643949d88b0cb525e3c67252e2213695d75aa8ba3899099a18999c9397c9d69d0f24cb04728791b475608368eac156ad526222832229125e88b954f03))
(k 8 12 0x3e42b5e32715a4dd826ac0c43936444569e72d495e2f71562749b22daa3e5033dd3226d6e2749921cab25a78a2a4e4f17ba2de6c70b74b845adc4ebcd8e11d4e916d5819bc6095a5b8809f33921b11938b716cab224454f16a8794ca6d8e1ec2052ea5aac23ab7266724e5e616b35888b9132c73c64a9b7b8264aba18ab434f143ab415af943b04d50de1154dcb4ad4f50ef375c7c7c84ca6c14a4c9be2a8b638670c140a526aa1c3562a8b1f24c95a9775894bac6b13a339ec4e89930cce3ca6c26cad9484c95b698686f6aa2c45a9e072f))
(br 99
(k 8 13 0x8e932b709d5b8669e32d07cd555992aba1ae9f1552a2c608995b81f5828f52a4c0da294c28f5c91d1ef391fe7bb544ea5a7bd3c478851ef3987a2c22c7cc6cf78ea1a9699a294f93ca647b8f9228f73e643255ba6c298c14b86a85f60a350622a3cd121e54a60c3c20d1219c879b4794dc7c3cc6a9e6834a87badd366192879a9e5f458809ca45d3c79a241558209e3fc750d4b469448609f34f206892fa0c0cea50c266a065f3c8814450d4b4cd3fa6d32ab)
(br 97
(k 8 11 0xf912b7c881256067f4d9051ca8e9378ac0c1169b5a86739556f947c6c7ba064e881a6d2e08f81a6c479034da5d6a11a449fc97116728459cb3181a3d5625c4bc0c728f6f753c447b9ca26c8f25e067c9013e503102f7539033e4988e54bc455699053956e52f443d568b988bd156e58a82751622d1e43c4acff1b4dad43f87f3dd16ab09d7ba9df2f31e23c48da1e8b8689ca5e9b1173113645a37158184d99c7f136971e2f70674dc6c9ca1a272638e833ce47bbce7a9d10f4d88f4c8f34e53d4ea2df2b7)
(br 85
(br 69
(k 7 12 0x4e51120a809f33340c79888c0c56c6cf32f856dbd4e7f14a3f87cb04d52067c91b9aab47c9caf32f87124ac10e2abb54529d6b71d67c93572bcd4f0f0f351e36222609aa56d1d4f818a7112569fe1e40c23a4b4494abd27292be4e57b8f31ee4b1d660935339e6411ee79a24e2434968eb9cb96168f)
(k 8 13 0x75c343faf423d117b91b297117fb941ca83538f912da5b951e17a495f34b3f8f943d012b430511a5b952e24b0d24a53af44764a609e61271d4953556be49a8f96087f929314d45aa3de6e575d9c808809f272a3c569fe4e24af14142b672f98789aaf49cbe46092d88b95ee414f907f7ca647290f394ad7cad6362529a87992a9c539fc809012b5f22644d5f2b5495ca8f75d4c294e50aba6e935abe51e0b57c892be4ce2d4c14948da7292be4b68f7b87ca6a22a52983252da3c264b54799e1e0f972a3c79a4af705ea3e4b0f1255e879ad5257cd2c394f9478e54c92511e4dbe56b1b3fcac4b8971fc72d2c850fe9b4c8182812fa5c888be17d5a46d367f08d982818ea0256894a6af915a9ac44176f31d72a3d6a08572ab42761f3913a5693d21f1d40879215cac10e59888160c454f03))
(k 8 12 0x26d3243d4eeb2361534accf0f1398aa3a92c6c92bdd3611b5095a4f53b2f09d29e1e9312b2a6638787923b1b2765e9b75be413b2f75853a7442bdc7ba5d36bd14e13d40a649e8ad4f51eb529d26204a713a3c8f736ad537030d53c4eb7ba023c5e63de424f42b4e32946c20d4a539361c55af10ca82837bce7a9d13d4ea3df22030f0f125e1ea3a7aeb8683c672295ab0f21e9b2a654e7297a9c4463a9e895a7aa738a3e068b)))))
(br 143
(br 89
(k 8 11 0x2024444cb560b2b1822c30592c2c0ada5c04f9918d51aaf11271332d6ac1616971157c87b1326a87992a6e0212d1e533010d53e9274552d4cc16561ab171364aa0b251253c9214b52582a6616c721a6a885a1e2230486ab5f235456a1c8aa5b2f8084458e86a645cb04538fa27d122c32d24e90a5b2b4cb560a1321bd36790f156a5a27f119ea1de6bb045e5af14392a90a1a4953d1e715435f2394564f30d0f24da3ca0ab44abcc5c93a136b5274974788abe52b13ae54c88f21d5b2f80bac24ac7444f6264ad16e2658e39c9492c453613b393c49c9e29b16a2d449d6b3588aade64743984d6c2f3939454b673011615b98305958a5cf48f25a2d55a145545031d16b35798992c28f122ad92c05d6f7)
(br 97
(k 7 12 0xeb8697a728e588a1c4b8b71ca995d8992f5d72f0731fe2a4b9d6950bb9f85baee3644447c6d2b0509507b53b962245c53b953226d6ef714e5589ea050d5d853b951e1ee5d8fe4ca6c3a9ca8f8d87ba6c94a1abb13223d3a3f90d5dcac3951e3dcbb4dc6d6ef91d64552a4044dbdd7a136f77289aa2a951768acf4559354ebdc236bb4d93a4d51555b35f2f3)
(br 93
(k 8 12 0x25e3ae4b0d23a3c4c18ba1a92be4568eb16e56cce5f01048adc45d3ed53068611248adc8d9724f85355b0667050ab3c8495f2a527d0e45c8bbe59af308780842adc43ab482b56822b4729f2b75a84553e63c143ae5e436864550d8dbe44365e438f982c0532414f942c4fceb668f243d0c3e65e1e56f239289ebe42b5f272a1c455f2cd79a6c7f8997c86a95b013e47f9437ccf50e2944ca22ff09992be64231c265335bbe59a2643e666b722ad51f2c182a0c438c1829151fe78c8c6abae1a41480a0a2acccc14f9011aaff5e875a645696f3f1339792350d335b9e456b05f210d8acbc94be497bfdca10f172f44f50e4f4f2f9395e6a7)
(k 8 13 0x1250f96684057a729f29b7bbcceb21e4352e6386092f435a90f31e4a1dc9b2b4ada0a7c90f2b6a6531217f8a49dc6727e0a5051543456c95f29908a99e563fcf722a60c153e2742660a585398ab34ad7cad4445ee7f8b6cae0a495f3338d925101928d553af46a93250e4b0d0264eecda198243cad8d83c9ef0192be5d62228ab34336222548ab3426e7e29e6260bde6a9f101455254a93524b017baf4668a4bdccd9a8951518ebde020ff3d282cd8abe5e6ab))))
(br 128
(br 89
(k 8 13 0x1bc4d8b995a3c23aaf95bcc5792b47b5423dd62ee2e1d7254b45690d2b6b327858c722c88aecaf91a1c869190af15f5993cad1e436224642be4b2740c6397b157990d15f2b4648cc0daa9511e1bc95a3d6e057a3e4f2b8b87592b93a3c9ca4a2be56d585c144748cc951e22c2b64a9ad2c0b69d2d53e0b6ad46475d0d1e57c9de64d51d818ad26c8b15aaf9192524e5064b1d22e274b58e80968f2064eb51ce4a9f08f49492c6438c75e623d5aaf95bdc8a97a4552396a1a22cbb3cc45977033acee17a8ec8c5798e458915dbcc5249d7989d5bbae324752d11d455d635576f323a7991d91bdd034d92726a8ebad0311d4ca74d54355a15a9110d45b24275d6638869ca995d9032ec4367e639ad166f0b5818264e71d7ba3c23cad7b9059c87917a958aabe572f)
(br 83
(k 8 14 0x3e46ac5e8621c3fc4090a46b557a86cbe46bb1325b886a6486ade46c312f4757a8b9f212f7ca2e8b8a91708b4de3af97bbcc79923232ff21a8c882c364b0fa1bac21b114a9351e71d7b83db0c8b29e9b17a8e97253e1abb97c0c48ceb869ca798c340c57bcc79bad2a22ac321a729450e54cc34d58aaec1f3458e9372d246d162a4543947922ed27b86c0e5e22abb08b5bbae0a23b03232103a2be63af31e64145ec951d5bbadef2b)
(br 77
(k 7 12 0x92c2c4d50d9f94f8ac8c88c0c3ac5d98e56c8ca99cb0b9292518f230f695889036ad2c2661e4b43ccac9598e434c796d3e462ec8e9155eaddd643d862ede608b5448ea1a795dd3c436622de462de2ac381cbc1772b87843576992ddd63acd585c1408cb94bd1727fc8c879fe7395addd628a1cc858ecade66191112f27f11a7c7606f7)
(k 8 12 0x99354f318679a16819d7591d7051863fc3e53ef355bdc2ae06206ab31de615703618f9395032bc79a4aab25e81b0dd62bcc740c579ee52c4764e7b42d8e4c48ebe606f330c728f925ee540d6e184992d55625f1961bae868f18e55927455673555e0a52749579abc79adc475e6ab7b8bb444d510d31cff5dade0a11d7590d82adc43daa79a0a3543e63af37baac97b0c4354221ab73560abb3b8f73cc475f21cdca829193e48122deeeb0b5495d617a7cbdc75a2a9579abc8187ba5aa5455e6c70958a86152d0593a1e22cb58188ebcdeeab088c3606125a5a0b2743d037c88b2dca1116ab20a445254aabe2a2544356f0523b2f75b0d1f2b))))
(br 134
(br 89
(k 7 10 0x11e2ec479ab27829112b5e32b16e9785dcfc4eabc64adc22d0ead78c8c0e647c9c9388b25cbb9fb560b0b15a20a8f42d321765bc14af0f24ae0a8f9293f45d274adaaeb13e9fa9e20b2727a82c75214c82fcfc4ae7ea70b79fb0c4794e20a90d0d320be9323d174f8889fa5c909065d9e4479191e5052569e8b6a94f30c394c92b8973585f5da642456e12ec9394bb4ca9e5f03)
(br 83
(k 7 11 0x10f7c8bd06b97b54286999793f43d6ef911a21c43a355a204792456ef191aec7c8b70f65bbc646c31227f8546567324277878ff4ad23568ad13656c8c56c3c78a0b2b92895c3ca1a56ff6abac13e72a166227490a14394e69175897274988ff75b355a22c274e595b0c48e56132972d27ba1aee5e53ca8a7b2b04291abb9f88d255ca45cc42ee869707b6192f08122d767ba7c8e2303)
(k 8 13 0x20b2575adc8183dc0cf94c8f992aac45ce25c89fc14f93ae4abb07b10a3fc6d562856ec31862de062bdd615b2507f559766393e1867b57c4420b0f3fd761228aabaeb57b543fd7661a06b795a0c22c0a69350e4b1b5584baac6a96e8b8186ac5c49c944c90f92aac0e7434c93743d2b92addd622a285f2af1f30f21e45d0f15f2b92bac88c0c578559fc7cabeb62545795650b343e6969ec16563acafa1c6d868f05b9ab2342c6ac0e9e2068daac4de0650cb5cddd6b710643c9f27e879039797e864bcf940e9ebb4c878c8c9aa467c849cfcf982c6d0b1239f8ab20ab787891bc495c155eeb9285bbc492c3c2ed9a176cd7c88b1fcbb82c6c4de364fd3711f4f88c0d869b)))
(br 89
(k 8 12 0xc72ed272430b09cb049cb542756e275aa1bd83277591d242276725767ec1356170524e1735d5b9170734ea9d824ad1d3042e65e95addd64bc45cfc9388b8bbce2223b4f23a6092d79c5c2fa2253de68b0c11ecad5793e2b4bd28f2d286a3d744094a55ce51f2585bdc3067e354ad1bc9f0d59d9d68f8b89fadc79a3d8612b4ed3ac10eb1833bb7a3c2227ba456e4f44fa75833f5393d27a8f1162e49d14e4ed114aa2e7a1747b1168f7bbcc418831165f7bab44f4fa4594e414954f88b55b046093a45847a0cb93c8919f445af441a76421f48b1492f9069d828bd12e3cd173d4ab569f03)
(br 83
(k 7 12 0x12b41417b2b5dbfc2dd86f722e9a925475357b8102836ac5e0a7fbac22f3d998a5304eb17a72cbe1e3951714a609d70f7bbcc2744d50a4893acd3de861769485e9ca859893b5289127a81395d7435b8f726acd19a8514ab72568f1763365613b053dc95a549e92a9ab369e7b888eb4544593b3d11652a46f77984ec84f74142adef1d09d4f8eb4ee6e1e64093aaba7cf58303)
(k 8 14 0xf74fbccb71031eef34faac3951775abc57b0c182b94985c917033cd6e19b030cd528b73548eb053f055d9861ee8299a9f25479a0a304f37bc94484f787a2cc35582be16356067fc845696ecd1aa5b89f0812ae1675a3aaf60c14116ad3cd5e24ac13cd563cd6ef741cac50dee79949818728938b8f745bac3de563ae2e3dd16f35783ec0c81a2a9785bcc4a57bbcd8e4ace51caf32367b9d65319a8292d7ba2d563cc8dc144e8eb9bc0d868f16e6a90f7986a95a206d53ce9ebb1e63ce9eb73e8415035b9e63dd5a6ad248299a7ba0c952062bcbb79d3d163ac8d9d705246f721e2dc4add6af7bbce4a414f32367996ef722279937479375bc0d869b))))))))
(br 117
(br 91
(br 131
(br 114
(k 8 11 0x4752f13a5cd04516b7170a32294b28e3a4948ea8e5e0de7b45c9ed044dcb99ecbc54e4a1034b53c7632a12122e68250852d4f1d5944853b5511d538f392d345c89d11da9a9ce61734b498a59ef1d4dd04f30f12f929450d68dcf452e5f258487ba5ead13b4beca17d372a6a72ecf63224c9d11e3ce7e26c8f1273f3ccf481847d4ce72f1033ca7ea33de3ab523a22f1922f21099a1a371d2f9314249ca631d389191535067a97c544cc8411f53399661bcb525e3fa65471d9b8878b3979cc47532509368127a9792f8ea3e4ac9)
(br 94
(k 6 8 0x54c86c2453892d4c770b9a0a3aa7499e448a7a4f6422462a86bc49984ecde121669710942a8c4090942a6e2a1bc652745b527174263a26ca30854da064ac9)
(k 8 12 0xa59fc6093a6f0fec907f938594749e4959a172590f461b34de504c314a4895b257889ea3a9164cfc9ea3a1ab053c4648ad7891d4baccb2465251671509d59a5e6a98705368324f39ec6464c544f5516ac144668a57c49d2c5a94264d4e72416a31d40c5c19b19a288bcdcf12725695f79c667a3549e99a81192879b62a1aa5902d6db138794b44d9244e32818ec0c568a730c32a825c94d14f1d3ca2e1e1aa275728b25e619aa29cb6aca266ab378eace0a13b0f09745ab5e223b0324a569374cacd932123a4ac95cf586186ad94f1d8c890cac53a7e9088b9875b0dea70df25a8c760a24a912b5e223a7907726ca73ca532113661b346a8a7496a261c161f0d)))
(br 137
(k 8 14 0x10d141545e6f93dc55cde4b8939bc5c4ad4e8190d4f5f25e8f326482d05662d4f309d379e250b562e3e4d54b48dc75ef5f1e67c837ce60a5a905a09052ba41456bc4abb2be64a0ab5ec8c24ab3559ab1d12555be5ee2d4142f78e9f24f4b9829e33923af31724161a1f2ad78c945393a2ecad78942d58bcfc3c516849094156625a26cad27593093c57a2131523ac93c49ca922ec3893af14de7b058189ba844dd5ab51aa2733d9bc141433d5d95af17ccbc828818e9294748ea2e1a2ec4ae82a9a4c812564755a630e24e95a8b7c88cc750d2ac86a3a9307949af48c886bc4ca1f3535a8bd4750d3ca2d4e3c4929153c4b945c34829159788b8ec0c84864a2e2a868f33de3a92af4a0aa22048bb4833c54329425a8633cc76a64548da6f1d30be5370f)
(br 134
(k 8 13 0x532ae0a1f3054c8a13c436c15868f1e2828ab08f1be3b054c81c65247a5d86b327a4fd5a919438c8a5aec2573f9b8a1cfe467739542788bb264598ee9113248b04958ee245667908ea3d663ba74204b226576545193541bceec348cfe0aa718623c47c165623a95c14f15381be5624b4b1be3b0515af159c5c0729ad4343849533e5324647920272d0c809763b9caa12566ac154eff13266a0a30d43286496567918622d2530e8695c14958c3a1b351e50d0510548466a4277a18cd4166e994249095366a0b254d8c30cd1e6a69b0cd4147949d6c92a4266a0b2b040bc642668778288b24a849dc92a629b3cd0d4f0f)
(k 8 14 0x414f70f74d94f0f1863dc7fa0a7ba045760a7795882a7a8ea054f1711e2e65621299a6c828c366a3e6e4f466c7505091a1a56ff43c8b2424760a8153c0c5392b11f3712187a9e1228e0650c9b23aa77bb945c91d5389d29c61a3ca0891539873f828d54750911e2e672275ab058b9ee14a4b93a6b242245924b8a52e49d37d6d0912ef797acc43c7fa1e3fc8da2b0f4d91b24f0543d1ef9091b265e3de1e53af443e5e1370f465eee5a186695a41497a0a66a053619a97c748784ed051d9389d91c14eef910330e5ee515340e5ebd9b8a11ca8f12372915275925a9ac475257c89d729e425f190e70f72bdc0ee9b1028f5ab3443c87a6c8f8d8cd9b91d4ec165628c8c84ed0556cd23a2748f1be56275f30508f8c82ae828f8d8c995bdc378bd64909282849cb194bcbd6701))))
(br 87
(br 131
(br 75
(k 7 12 0x6ac551d0ff3182aa9e9c68e8b4990b598789c44dcee538e229b0f4ab5587210c93fcf607f9aea7093196649b944989da4cff849472b66623b0b10f94d1d870d078d6c6b3185f29c46a3a71498859c4ad15ad52a65394538c756627a9127a82ce49ba3282c7438b258717)
(br 120
(k 7 11 0x46479987251e661835527254acac14579a562a8293a56c5c21e8b30d1a43d3a56c849e83c987554f642234911e6a711a48b0ca092b4dec3178aaf424e4a1599ba1c6f1515666e938b92b0df4743d870d)
(k 8 12 0x1e73d29b2f8c921829bc3256619246c5cc6213174352161cdc3264a24d6a4ad8622e82a0482ae4de4bc1466f72c2c3784f522c959846a3b0549c5c59846c151d8ba425eb0e6e24c5eb0e1f3905ed050e414c92d5264ad863244ee1b192423565705378254de43acc95a2e82a42931421024ac5d0d47b0c90a1a1cb5b54c5e9cb618ba8e6e3cc90a4c90a1ac387c544244161a90cccc62f421d6a11f2564b94f608f8ba345a84e9bcff4691513b194851d49592e52f54647484a664164b0d23a204c992b942361e64c84a38b57fcac538be12a6942d1d12a8d8288123d9213a47a54815ac5d2629c48a3b170ea6f102103251031d49ad4408e547b25674b)))
(br 143
(k 8 12 0x24b0d3944f62e830f916b2f42d0eb321a4ddf2284c9224771f33d92b0c3d96642c7b3fe422964ba467f9edee1dc530f191a9c53aec4961a3fdca7c878c962e8310d4b9925a9e2b343ab412b234d891a35760eef95584ac245a91e2361a2948d1dd56f941885ad566c114e21a8d25cab8487fa6e664951712b0929c4252a9b9190912b84af421c8ca56130d2824ad0d99843c550b9291584be43dc8c9e295379213dc91a3278a54c6284328ee56bc486a7b1943c5d0622e9594e3baf4554ee2365643632953dc21e794a93d4e92b1dd3d50be58609584a5c8ba16f159b54234de918b32f478829de3159ebe4f2202b33944693a3c55a1e3159ebe50e14e4f62f1921e4f6333914e8ba1e4ae331513d5aa4a20e2ef14a9450f98792d80ce5eef3)
(k 8 14 0x609aaff3dc538a77f846b04ad7bc84619253550628c609aa810ff6a9254d44ecf48179d6d4e05d9dc49a3d1ac12b44aa5e82b549792a20deef395c5c126ad14ef3848ad3ce1e2b4c13cc9b91f0b7bb94609e6295aa4943ceb72d4761628c8eb0440b560a4dc6095b1725ef30ad6494b0b30deeb3043b964a5691b3cc2132d5e9caad1e656cadfe03ba8cad9bbe44be32e523a15b35103498ca36b31fe0f6ff5687fa34b94e45a9926179cadef011aa3044dd434191ed58494748e4a21c609aa47a4d4e1054792b53b5586304d510e60841cdd2b6ac2411aada1937233432ba5dcadaaa77f88341447a348295a186f11519ba57054790515af151c9420b2b41919598832ccc34793751b548a8ad26a8f78c6e2f0d)))
(br 89
(br 123
(k 8 13 0x2731340414af342d1e4bc64243071068f4389961c1442c9292f296f99aa5a505370974b8ebcd1e41d8647c84a32651e680a04425199aa2e1e68090172cde5e40517056cdd4b92856cdd4b9abcdf2232f3396168f43ad4233011219bc1e5e2463e4b879c05073f9014648cc244be33171354bd418092f84bcc4b496a3a4deba578cc2d1ec90c1494f3898505e7133f8a0c6c4fe17191533489abce82859f227f35324818ec4d1e3e492c743f9354744e93341808b526b417cbce3eab)
(k 8 13 0x86bc427f0d6a89ca4e8f4fe4b051826a8c13cc4a93ad5379390bb9fc945284bc1502d53cd1f1916a7887caad82212ab3c5aa4050313b4113a4a90eb527b1913d1139ea75f2f179c7c30c3fbcde25a8174f21e63a930ce454cd8b90d9d987050673562e61895275e6f13790b30c9327e2a31d869bc2b4d58ba16205e6102f36193f1872b27a8aa4a409254abccdef110b4398642c475ca9912ac3379173cc8ec2cc3408672026d14b85b94338ba36a5526b51225a90526e89cf4da4944564a61d344bd6a8b9371bd873d4a92524a49682a6bcc5063b0b72b251e4753b2424de06c31aa26e993563b1727622ac915b41474d58b9fc6a9922048ea1a4dd27729be164351761a3c0e266c74d58b9211e30d282e58581d52a6ac64c961c7c45d025e905908877288ac5d2122e909e48ec24e564cbd2f07))
(br 97
(k 8 12 0x2323e5038fb5439455be5172024b942559de3ef70f1479aa102d51028f8c89fc65ee01ee859bb95e66ac64868812551e255ab2b8780f2774caac8b93d7ca8491a322357a4652a2649528487a75f243deed51039b82e92b033de3287bce3ea710d1054aa7486a8c4f54d818cd4f43353d9bc5d023cc81c3c8aa0a4562ec94aad51e17d2923a64a3d0310f81a2e86ae4bd4b89e9ee8125686a2e9508d2461a3cd174a91d27a4bc5d03191173cd024fd7af108f25c959bd2b0511d9084699b290df054a88d27437a5c339e4f75ec3d4f07)
(k 7 11 0x7921a979ab0925e2421e5094db54b38ad8b8c1354f34da1c3cd03368b545d028f8fbfc1aabd1e2f940d562f443d0c44d025e9ee4622a1cb1543a26f906f8c9e303798871aa8c92110ebd56aac2f626f387848df32520ac11e22268182b5448e3e4648c905465028f89856a331351a1c8fa26f38b855c3519233051058689fc36325eb548b9ca5ebcdfea7)))))
(br 121
(br 99
(br 137
(br 85
(k 8 15 0x10924a893d47a88984cdc19a4ea5a9929e4e13a20d1a4dd414d52d44c248b10644a64a73f92d24e929ea96a2b411ee2764e8a8f796b551d04c93b419382664e9c96d4b9bbe4df4f1418489d225661f2495134109d22e5647512b33784b51d378fe4b5174f101a79134128244c94bf3f06aa544ea24de2ed16112f713a2264a13a894cd2c8b4188ea4c2362a52983191394de3af553c3c4c91122aa74695d404f509966c544ccb47aa3682ff)
(k 8 13 0xa714e126a742a2c1bc8b53aec2f56e48d152ccde23a6aacd1e4b5fe23a9d0bd45a9e1e831162ec43d5d8aa5a8b52822cae4389cc1ca537a5e4b5fe454bd47c65461171520e3de3a7a897b955d8ac643d5154586f22d770f53a344991d518a511b154592d04596d04f921e7b94b43c99498991bd471d5b88aa8c4ea6e24c8d296966b1239ca2a2361e8b538cd4b4474be3e51d8785b1c65b4f25a8ea2422e3a96bd44588f96a3a0de8f46c6576a1053d751a5067e234a0af487d751627ed53e4978a52cd2b6a9f35d14acd9281ab175d9662352f45a94244a522e8d14a7d8c94944a8e5af1))
(br 131
(k 7 11 0x14eb78e629d0a8b0de254a7a58a5a9cf60de9bb95464585f0f24a895c75eea715e5c92f3dd4e8b11dad94ea391829cf27b9154aa2e1e8d1252e4a78e92a11a8eb94f942c4696e6b519151ea9d21e9ca2b4d123978a7a588552d397bc74cd45a847b8254f753a348caf4458b38bb368a17a2bc858af38a2d1a9515e52d16a38a8f70a524d2f3dcda1bca17cd344f8a53db364af1)
(br 122
(k 6 10 0x12b081a0e2e53cdc598b31668f14f81a9cff3c8ff2cc4194f37518a711653a865f1911d42e6e458ff4754eab13a558bb1e52f479314bd4f0f)
(br 140
(k 8 14 0x2acff2bc5295f2f14a294ff55845a02929ed5ef70ff1ff674a8b727c2e8f2af1565bbfdee2dc2de964ecc137a8c8794b2823063af737aac519ee28c953dd829f9ba0c879111268597645c3c9a94b17a5935294529770f9784f94a8b1edee2754d22f4b15e2126f52cbc5796e3c47b52bde5645caed04b72f48908d51a966e8f14f8188b2ac8d2948eb061e7f83ca94c122c7b09d93849e9b151aaa58789d7faac469563554a608ff3dd2d2a1063caf448e2e9b9fe8d518bb17a5754d46c54c1176a51ee5e08d52a2c2758252aac468bd2348a3fd2f1ff2ba691d4d52f48c579ff2b4e9edeea70de1e46f13aab9387d20d4624e4762e8f2ca8ea074f22eafa5878a3caf7ba5eb3)
(k 6 10 0xa525f151947748ca710b3bcdc8a85ba0ca79194b2b0f917e9e264ca1354753b274dc91bdd4e1fc4b54193852b34ef3f59859c743c9424fe82952369194f2be3af715e4f9fe1fe7b294ee59b3656ab)))))
(br 91
(br 124
(k 8 14 0x89ab53d46c899094da744ad1b39a063f85d0de3fa7547370cd808a727b230fe4fd761fd665ed062648c9ea7e49683137b92513d3de4a45667232262f4cd8ad063eab03dd1f170cd95c6e02454f7136cd8f8f78392924b1b89823e3694c4c23e4b07a58f551426d9b1515b2519a27f017ba271d91847c6d4b11d8dc4c49d1b8eb34475ea83a8e6eb523a6687bc760e20dea2531509b9f88da6cc62631b13b2945c76270f2524cd071462cdee5d917139e91f8a8519ee13fa6a46f74d8f715b4b45c1c2867a1fc8b56c4e4af1)
(br 114
(k 7 11 0x8da2aff1170708f819038f8475370322e0e40c53c3c3991707a59e487a328f88b839091170710659a0f4b3490f61a1c8c89d474888348ba9d8ca4a4fe3ab51fe445194eb260ea30c988945494c916a3ec760e2e48d97c26e3f2314110a408fb1d4d8834fb044188381acc475255153645c1e32f7)
(br 94
(k 7 14 0x4ae9e53c6496c248ca0e87c9487883c250145592789251471555884cb451a271591864c0481c669a40441cff81c64899ee83a1f25b29a443e3227b1341e121eec92ae02192225571307953947178ad0428cf747d0778a7c519133de1e23f3d28d1325a2268b59bdd571d)
(k 8 13 0x13f83ad441d6a2d47fa0e32f720ecd0ba274da2269d14e4eae4f12290f182b521e41d6a50a063a4c51541c3d5139f887a64a129e2a83a058620eb5106f70f183a8c8390778b353f1701be4b0778883bc48091384aae4e283134049eb24f123e64cad1714147557498d9170aec93c54613e22d1f4b13f2b25aa2895c0636c92324042572d80cfcd242501a088c99c266272d2565067f018eaac89822d571341e4a4952da492d13e56c962ef17bacc20e7fc6417632c39e88fc642e60f4b8e87f93e7acdc4588e9bd3707518479862e4a720d3f1911f1670191899a6cab0b3a2cae331d7b887c545ac7426d6a4a5e30723a5ac059b03))))
(br 97
(br 131
(k 6 10 0x23c28c8b78a7c95abc49e56495f229e3240d9222cbd1334592557cad030af28ca6bde4af9789bc2232b8185abe5037b93f2069b09f7cc2d473711e819137c8f912a66c0d370f)
(br 123
(k 8 10 0x42a253e9b079728794d9033da9c978b52ad3e42d272751b3c55eb320645d0398827e3b377c91b26e9b0feab25ac913e57c65670125a888b38c827cb664ace362022ce22b54649a9ca9f9357cc3d362233f13580acc8ea330326a536024d6824753587be5571f0b92adca1e3254d49e93d22e6aab7c9372e4f12ad661e21e29b7cad472840a6c8b7caac4e888a75562749b78accfe39478956b31415592578be54f13)
(k 7 12 0xa12d4832cc1168f5a97681095a32b35a9e3111128a9ea8f844a2b194a893cd51124ef966c3c14715a58f13e5760f91f27f55c9c8c9921e557030798c8e564aee3e13a2ecf2bd156e50e53d69689c542f69b2ee26f987a9c256a7598254cd95be42756a64ace0229cb312a5b09d7c89d5994e9e90e167194aa0e2e3d61e1e455a2e7296643df28722a24f014555624eb3456323e61e9525a87b363eaf)))
(k 8 15 0x10f190878c887335e2b313666c3c0f98dc3c8ba4af166c7c232894562e4d8809018bb25663e4809dc44acc1e4cd3b8f943ccc2f478be4f2668e53e4b343c94509924f6463e5e208927d9af15991f178fabc4f90e8090345d2f22e72a1c819154fb363e2f4324992d50e4c447cb62ee589bfc729f2245663251316660c64f10d5304b38c846d159244de35f1095a9e23c54a6094f3d62b4b01e5f281a126ba78f1426263d44091a6a9e3133f87acf55f238b8bd1caf522e81881214a311a795ec65137f83fe07231ca7c97a17b033e64645c5351a788992349b91c0c78be67a791668b9ca48cf17ca1c8b97a3c56672c4e3e2f4f517b2f11a0f56aa3516234789aa8b5ec4e1ea7))))
(br 123
(br 97
(br 137
(k 8 13 0x2744d61eb519287a2c51c5c928d555be4275325c91155946e51363555617d46bd1e28388db2532b31561ca51aacf19289b0b54dbe4b38d8809cab50b39ba463965aab27af18885e93d7caadaa7f1364dcf113619233a74f12fcfc518f67f1363d9571f888c93d4408b34e86f5cc760e970f9509925c9e22acf19291d4644eb2492bc44b8feab88923324f54942f53a5c89b2066f40c760e21ebd15680a1ef96aa9c6a9e21fc8b8b93d04da063264c760625c8db244e9251372d48bc5663c478cf4286728dc75f2b7)
(br 131
(k 7 12 0x2228ca3a971e24761623278cf412e7991c76a6bd27241435936f14f8789ad9209b1728b8e99226e1e79918c91370f13a1ab0f4aabc5a9929f8d9390b94bc74c908cd14f137a7e17210d58292527a5364a9f78a1e16a9f13f371370f8d9390b592a0a9f8591d2024f492d163a879e646f9121465168d88ec6488bc45353d0df1d3cc8d3703)
(k 8 13 0x9facc97a9c72abc067819ca9727d3623a87af5033949f53a145e9ca2f4e540cde2f5033954ea311b48dca27ce55384bae44fa44489ca4fa7566b704ba463d9ab4b2ad4e246bd23691b949185a984cd8dbe4246d59bc0d36091d849b97a6491adc4c8ee8c8992dd371b59c042369f16e26f0f8db94519216ac0d363552313748e5e5bc0d4e42c4bc8c6493f1b27e0b94bcfe4632636b759bd429cb34c8a76a853b94f9081489724eacd6e16e8191948e228116629cb3888b35ba7482a06d53d8b51cb2316a919ec992062030312ee54e8b339491a0b035cadc828bd9184056f2341606d54d89f1672317a1376b4f8f64fe471109f3e5062f4f927d364d53d202bd9183da6e06d5558af15b4c4f99b8b52da7c20af980aac5e9ca484215565acd53e4d505819254144f96b3520ab77ca6c13e995a9562dc4f90e9964ace371f)))
(br 85
(k 8 13 0xde15f235188199c91a0d83370835b88ea129b4948360cacb3048e3a852469d60a9c20cb34588ca3b033554ef52061326690a81a6cb38d82be373704ca0c9b5bcae470116e19a1f30130a6ca994cb38d86ac74928d54452541909496027b202125534c3014d8a119a9941ade4616e83101a691d60a6d0923aa729a9a9018e92b4760a9981c7c728a099e3a1671d0b345cb4a326a7a88ca82678eb067222c8ea66364641fd332d23e3f8c1a7c76222d62728328291c050f4e8895ecd41b6732d048506996088344c75aa1368cce52b2de21489a0a331d25ae523a91c3e4b13)
(k 8 13 0x1074f90924aa13c49290a609eb0fa19074dc60c3e660af46b0457c1e4613f052f4b90ff25680c8cf63c53ea71193c5059991941612b781892ae43951f0b1823c5aaff23a4764a3fc9693b9c8aec8e4b0f419252472d47542495e2b789a6c1f2a18da4645d1d42c82c6dea27281c6c918e510946a7c609be6f0b8c82856f1b2228ea4a46525474df0b03da355e4e5013951d37c8e0e0de23c6f859fe91a344690e1f33941cde7f91d4b56ea10a596bc626a30a39196e12591901979ec4964646e02872064950191880da49792c4dae656b708f9ee464ad6e8382885a1c5292d48adde2b3)))
(br 99
(br 129
(br 120
(k 6 8 0x1073554d20e6f22683d448388fa26bb2cdaa7d0f544c7ac1d4610b33ce49159820dab1f44d771725e13566c6497c36221ec9327e0ea7)
(k 8 13 0x10f2ac27c4caacb787c849a8b74be3a791325b84cadd56cd0f65b93e354a726576304d52dd562369913ec1266d5266b74dc144551b558b323a79334a325e9b918cd87c04558d514e6aaac559334dade1e236932ac5d926355565b9945596e97a6e0b13053c764626e1f070c1558b74182ae1e4fb050921e8290f3ca65362571121e24d2b82b054e2dcd51772f0c1559062dc84b04d54dc163e1154dadc4550d4db04d5182a8a9305898c102b8ce9b20e76d545c3b8d5242c14d8c14a907090cd274f621a9313aab27d82a78cbfc4f87923546608558ab41b5455906c141cde3047fa8cb71770f1665bc14fa0c18ca0aa311382aec609aa1be0ab38b89313e87c1c4993e26e1e24c9f82844d0f8ea14414ce44c4fc16ae9d55b054ef5))
(br 93
(k 7 12 0x24699adc99106d507d91a8c356470d25e8d8a391c044156e3c5056a9322644cc4482b55072b05ba5cf113305998d50f282ade462644b64266a0b3344482b55071f10d9194608d3dcae2208d91cbc4cc3dc8d1b0506f1ee46a36aa9c14d193787d5b829c3d2d25a87a6d322ac469f487956998d852c5c9929e221e41f52d7891b4b49b46a943c86b468de267751332d41a8c11a6f97a9dab13)
(k 8 12 0x1130f1a0c1ca6a22429aa608c13e88cb04d58493211ac120ab708ac3d824148325d6e7d20e24d8222a8d0cef16aa9c4143cc348d5383ccb56e9989a6c86a3272a028da9e5388d284509e239501a0c2e0e45488cb446a464ba6d0b1334b5aa88a0c8a9e226e0b471368aa361f49996c040933eb04994ba46e589a8c848693e5323952347c82caca760866cad1f4262240490a0a66cac339054f933266031f8d896a6421a9921aa787896a64a772b04828cd11572cb5331b14e4cc4626ab)))
(k 0 0 0x0))))))
(br 122
(br 105
(br 89
(br 131
(br 103
(k 8 12 0x4ec8498c2c8aa432f2461f65e8e9aa23b4b297234594d264d513a4c8f16ade656a708a9f65e4bd29899162432f48c4e972274a1292996ac769622b2f0a5276924acc48e89d729f33985d3c93916080a66468b23a1f65e7ba58a2c9d151f252ea739858a52b49995ad425431c5a9928fa9b9435646192fd9787d244998ed25211425abe69648c3251da49f231c5a9928f72d2e161f447ab515172479ab4b20b273c65725)
(br 91
(k 7 13 0x23a97845521a78a0c0e5f6b89a468b11d48d2fa488ed25134c88ed2513a08869f49d538832248714a569fe4a47c3953a3dd133ed042a472a463f253d8b94954f1138ecfc398e543cbd174b0fe495121f472a9d3a4c89914e9d2449615189cbc89cfd172b0d64e4fe51e262948f8fe9115a529bc1fd42294a9829f64a0de6b47d331b)
(k 8 13 0xaac0c9b24a3e9257ea1b4b2063ded6564244e563a944352a31e4ac9a59ec202b525f25578202995aabc808528d54c92e56a73785ac6c53c3dabe7a7ea1b4b0b9a0a4a9b43c8c15a8f92902141899fc9283ed06268f528808c992a268f4c83954a4047d44c7364a3c9399249e4ac725e5a92f4cabcf63e53f52472c947322a2936f29295d5e721e3419fc4c4bc95529254750d64c9c4c894c4c9564a5c255925284fe2693a9682c712e4e92a25532af378e5125729b47d1cafd4350f0b)))
(br 123
(k 8 12 0x4eb1d6f1d95a3e1fc8eb3c3d96f1f91c0492a3e2dc7d4751f978ab27c4fa6454d3ec10c7476d697ade564bc2e50e3c59ea31da53a4ac11324bd4e92ade470512a538ab1dacf13e4ad9f2f5687b27c53aad8249c3dc8ca09db1f12948e724a4a51f69a1ce5f2b5bc0c518f615a7f24a8f5584feba92c8d291214e52b5292b4e5014e8c73ed042acf1568992728b4e8fb1d5b84ea642663afd0f62d47d8ec959f1324e2833f8983eb3e9e27ca7a3c4cb3d5a53c1d5934925a8ca52ad12da4a665e4ac64a473108f21cfb1913e478aba78fb1d609491324fcac0fa63cfe831314b94d3dfa2aca3a1c56b3ca3a7c47a8a94cac51d0e6792b52b1e4b0b)
(br 133
(k 8 11 0x25433d1c4ca5c2b56a255014c9aa1bc87928d524ab513a4aa660a4947ca1b4f97c9c92a72294ad524954965e44cee11e7d132fd252d50d5264b51f67211eb5265cb2f43813b139cad411f2f5aab413b314b65e992924a90e23a44e5b5d25b6b4cb5423ca33794a6488f44d2f28e5a82c964ecf095bf429656d59f88ca547e9826ac4e5e0a589cfc44e5a3ecbc395134ad4a25672a94c997bf45589564b06823951f12a21d425d1aa47957471524bc36c9d2a6f12ac91478aa4e4ac97a8c1b59e438de8f968a4b251f7ea964a06f21e724e44ab265ea311f495224eb05dac7)
(k 8 12 0x5da7cab0d5558899f4ed0fa8f9ee5ec7037c4c89a6495a9e4e484486768b07353cac14f3b4aeaa46c8b1fca78286aa2c45cae8313978ab2424ad4b828a5aae274125e4f52f5060a27b1b89bb63eb72c23b453a768a1324aa532144d2f5685689929d3a414c73e91f76ce443542524554f7134e93253864a9cb945cbd6e44d1d29f1f095639164c87913b553254f2f7e833a8463a741ed8e33a549092f51e56232951dc87a7a2c97a9e2569ea554990a3e28e30d549d242574fd9aa3a7989a65aacf))))
(br 83
(br 131
(br 69
(k 7 12 0x404e51ca86ae448b0493087a7a5e3e942478e523d724bc485aa7d6093343d2f63bcc20a97a161a242f912287cbc90c8d1d23a97a470d60872d8443d1d7ca14476064764272d2d6acf1ca5683965e90ab6620ad3965e731294bd1d549f3134791d25e91d84b090a4be9753354fa4ad2327e97d2e1ab7)
(br 77
(k 8 12 0x4eb0c6096af939461aa41032f6199ec7079d7c56b3e563e4a99184296a4e95aa919ec797de4879f22d4c913ac333d2a728c90834eb0d5211ac333d8f3112f548932756a3549788187c0c8ebe58211d4ea04f90279bd3a6aa5419e5e878dea961819e5ec323acf639f4306060c14092b03394469ab217984a50252b1ce567860992811924bd02c71aa2566f2053a18e7964a542050a4caa5871f182648c121e46183151268515a5150a32503230d52157243d824bd5a2b593336788310542c3c25ca34ab25870d)
(br 149
(k 8 13 0x2a6828206a7056789089549d7de72719e47de6af0d5609723248ea82929f20fb216a9bde623a6ad7c57d1d260fa8fa1b2121b055b9cc21a812a65e1327d1528d07d3786f175069d9084693ac711a42a1a264faa9828869bc47c048f91ef323e47a1ac94ab0c4ea3e24c4eb0cfa4bd4230cb50d56096a7d226a17c91f16a639f5134bdca2b48d1865ba742b273979743e91a186c12dd3a42c161a0fa2d542f310d60b3c50a1a9313a1bd0f47d0d25ea139839a850ac34a92c49897ad47c9aac124297b1de621a8290d7c90d10af9bc8c792b047292a53502b5126489324a902af6789d0b511e9d2164ef909d9ea5ee524e23ce62047d214bea95b8215f2990fa4688142a845658e27f1323e9f95f3d0972f40a74264fa4e90a1932f2845f46aa45795f798a90f31564a55866b)
(k 7 10 0x12f474569e7210285873364c3433d2279be45b9e6e519e4cc46b25862432f79b1c9192f7987ecbd1d608c9868f3093569e6c121ac94a8f31e6c927eb75491d294c93cc2056a8eb3c2d49d2a63a4fc4f97addca0c98eb3c8ebcd8f4b))))
(br 121
(k 7 13 0x40c2571d81835ab617656a18acbc9585dbe48eb1c4f62b2b8092181c9c29aaccae022e4a53045f16e730c1abb0c4a545b39acb392b358e51828127cf24aa6c30d1d4089f9084b8bec34aaac7294190aee071f03eb964a3e6461571518f251862ac4b63cc51f16a6184ecc58e21d1647c61cdd37674a95b9787d0bb6a98f31060a6cfa11d4eaae63370c14d8c32357258d5b558c16ac7e430f)
(br 123
(k 8 11 0x2d46ab0495a261aac122e1f2118647d821058fb045b983219d8ad24ab50a5a990f415aab70d5878abd4cd50d555a3e0ac195a7c9aa464963a1865bc7c95a3f23828d512b5ba245b9ab238792330c91ade26a904be1e89b54fd44889bf4d552897a56276ab2769f8fc1426285559862143ece48f9d89b97c3d1360b1c11f55b244fcbd5a4fd2f44d1f5b93b2dc8fc8cc323e4796f1d08f959538fa7c4c47d90a3a13e9b8fcbd8303)
(br 135
(br 151
(k 7 11 0xc744c3053e27d375b89f6396c2de1a27d8e21ac12de268b1825684fa07379895318643cdcc73e8b932467ab44c443d26de2046f226873eb061a9b13a304f94551e4d461a15420e661a149b3e8851827ca2a8f1367d0b730d0aa19b8fd3058e31a20495b2ada19e81bcce45b986a916e4c5865c99f5d6a8aecc4569ab211925c8855b95c6aabe1b2b)
(k 8 12 0x869562559ead226fd08122d9e2ac9f5d88292b2b61b54395562e4ab4355a0f9accdcc729b0d60889c046392386d65fa2729092b234ec4ee422547c99f135089ab3c4fcee1b6b6a94c5589f24289aacb95693113e204c727d571f0a6cac8b408c3639f58231c5c8cf63c4dfa4ec7eb047c87d95c1418f3147e7695c845598628e9db1d9f136a99c186ab182559150f2c13e5872b0d5958ab8f92b27d833b4a91d47c434f960a3f3b1aa2ac9d876ce6a69f13a9cb0d832b8288a982355f2ab89a3c56e464346aa1a6f47e4223aab1ab0d1aa9cbe4112d55daa46a9f248e1a8b8993b1ab234ac3e62695a3c7d1418195290c7c27cd59dc360ab7))
(k 8 12 0x12aab27cb3a420ceab23e26cf12730d1e243374f91d49c47517234ed1311d63841d5e1b2b6789f242ab10523a81558bb61a3c30d3627d760f27717c8291d40a3c9aa42475026755d5e3ec113e48d13678ab33c4ac8c8992a2ed1ec38fbf44360a8984764f0524f13678a09771327aa094130e9b058fadc26d3e1332b618c309b4fb058e23e6b10d60a2c568f14ccad9e0fe12264a04a9394e61ccb72b08f1f50d89a2d6f2f)))))
(br 77
(br 131
(k 8 14 0x25e4951ea919e86a5486846a8dcaaf02fa3464c959e1932517d1934d3ebfd52c721a1bd3a1e68733cfa0ff33d17212470312f678c97fb1c9ea4af9528951414aa06a512a9356b045693d6aa5652c6acae3e47d234adca234874588724c35642549ca6f0d59098ecf10e67a846395967879cacaca8321394df1f0937f90f4ad9f0d99824e563cccf8fa545292643aa42959ec711d49b964ab912624e06192a91ca7c9ee0b2f982a4c7c91b44dcaff25e51bcd1e23e8d24c46926f90f6485e611b217f830c8526e55783eb24f30fa4587d54c8424283405fef924a48c54e37310fb217fb943cd1f0343ad44a83d4e825d1a1aa978fc844b89311a8147c0c2363e4bd1d408a123d26c712a829038e9512674987c35720932c8937ca3d6a40d3f1134fcfa4e879c7d1d48daa9725e28e3a43d2625e7d1134be3a8564b1d52c3)
(br 123
(k 8 12 0x1ee3f0304763f0344daaa911d6aa4a61897a4a45ab4294cf89b564201648f82a2daacf9588fa3ac381ae495823d3ead8192112f47aa44ad1e9f92ad482a1e3fcd5898cf959191aa9ca771f11e4168a6acad3e3fc61c7c8fcbc9ba3e9f2268c889ced2f8ea3e06c111d6792f3b55219f135182949392ae433e26c37e8a90a98f93f33e26c36a91d13e33d564994b251fe0f70f529f423a814d63e89b0c296068e92b8783d93ea58fbb582c7)
(br 127
(k 8 13 0x39476c0d0d2e48c8ed3e62a8684fa644fbb642c112f8aa324e497a6497ab4254794fb043e93f3053ef390ad40ad4fb06422ecb692ac12e6063cdca33c86a5c909dc485829f9990305f819214fb05da132569829f40c8d9e6e55a84347d60ccc29582ed63c7c11fa0c0d0d568573e4cf10322dfa971aa54a1d7610e21e7e1fa9733cef3308d56857234877e852a1daa8b5c86aa2c1ecab25c87a0897a1ddb0309721c77999db0d0fa86be5823949c88d94be4909ca7ca5e8d9033e582875a8a93047e82ca95828b08715d4a549f58f13)
(k 8 12 0x3d9525ccbc5584fcdc17d571f60bb4479fa6a98212a82a145cbf4d50f24a972c18f91f44d31454c111e564677e982b997b0cf30f22b4559268fad52a1052563e670b53052a46c55a3686b060a7718208f97ad45ab04f230cb53052b374f8609332f182571fa21a955684ec143dc4c5ca558277678b90a9618ab0f997a3d6a2958226a7ca5ec167cdd0e1da618439f48ec945494aed0a3d666e899538fb0d0b1b0954be4a25444e6a97ae586fd1da226c320aed4294756d330f692b3c931138ea1a1264f21d3a204934ab0d7225e7d0fb330853687b3ec94415212ca92ed52b058f0f))))
(br 92
(br 131
(k 8 12 0x47cac47e96476162de56e504e94b0b47b1c25cf649a3e28c9721694a4e1a42c4992e7b2563d92f1f152255aa4b9463fc95c2d270d37ccc2be56126af0da3c55ab7548af24c50addca095479429321e7992f42dfaa563c94818a912546d1ee551823d272b0f62568f49b955eb52664748fc848fb1d0dad886aa49d28449b1c4760686a3e3623e5192623b3f47b1d0d85812a9d8689550a4c63a1a24d2a40481a72c70699ca553a8f95b0c3684baa4a54682fa95fa242972dd5a24a8e9dd2b12e4a51d67c0c4bb943fd2f7e91a8eb1d42204b7206729498e939474e589cbc44d8e44e07290a5639cb2514a505055b84aa75872b479291ca94c8c569cb2f21e19e47a5656c319e879ca56cce1a8b)
(br 137
(k 8 12 0x45a5c4b946f71425592e25d2acf097a2dfa29582394459caff25ec351b1c23b25548c36388095aff45adc30dee25dfe30d8e12e9540cc7678c30fd2b50d7fa2d6e83054946c312b91982ab7b87e94660b0d8e05acfcf660a8c44982ab08b7ea5dfe30c87886c8d3f7fa2d6e2744aab5251564ebf42555650b54b7679dc2dd8e33c15ab79faa4e50a55b99e29616c7928528a555bdc7e98225b394bcfd529aaff1fe1d49fab65e23b0fa386aa949d9aa276828ecfdeeb7458c10bb819caff206cf5a84288b4eadc1763f5574781b3c9f93f11a3ac54cf508cf11d4b4eac14eb1d868f)
(k 8 12 0x40c81a850d1e67f9ac818c386c2c79a36294e5858f342ca6395035a90346c254494ea6d0baa32829d63c2d868f10367857bcd8e1ad0343d6e33c50addee3cc485e660b1c87adc4850587861b5606cf0cf49956f73b8c70a3b552f61b3c6786794b2513ac363c2c5b852a5422aa161cbd8ef3092b1e1630cb79790b82c3c378a5305561532514a8b5b8b514a4ac959ef747cac4787b4b96e25c8f528ab0a9468ad3552aaf12179a5c23d524ac943cd2e3ccd5578b772d04de12aab1035599e8f15a72abd6a07755b3cc70778191b19f0b27e9d63a3c5597620d2f206639ca8f859ee79a5c25d524eadd871f)))
(br 86
(br 131
(k 7 11 0xcf21a4a91693085a3a972bd528184bd2e57cce1ac90933951e24d2b40c49b959e1bc931272108f9289d3fe42e557ad40ff130774ec84899ee8220c3da3c899dd6a86889c6cada26495ee7b27e3c5323555311f2f929214bd6a6b5487b21a23e4a6b2822d53a0fb414b91b20ca09ad33217286b2b641878a82ff35c844bce625bdc4a6063c4d52aaff90c4d16b7)
(br 137
(k 7 12 0x2ad8207b819fa8b25a11b392ae9ee511f464b4ca60608b97d261ac91564a92143516c14bbfc609524fd033052e25423d830355bdc23c97a5c132ab9c9de061aa559ac55c7d0d16a8f4a83baac7f91e3fc8f7ea4abb72b3c1ddfe1f46aa0c5a6828f12f47a2c8e9394a59e778191d3b491a767fa5e8b868d54bc970ff4bd17230f747cf6474ee4948b2768eaec496769791f8e9ed1e4752f35cfd52b7)
(k 8 13 0x10b1ff4b2067fc844999e2d52542d3ef7016a9f8d9569587919435fe2dc97ad60640c9f1caa3182678c133d6a9585885aa45ac0dee8f0772d4338ee4364ec14a84ac3d5e40c48c8390c3d6e24e95077908869dd2b0f0b5479aa3564297c0d9e025c0d9e2d49547aac7e855b04ee22ced304938beb547a7c6a887a329f21ea947addef2b1ca206972dcd619e5b93f0f0769dc6aa0d9e20d6f030f6558bb282b735835adc549aabb41bfe4212140d6acf11e3f98211e3d9570f0ef0320690bfd6a9f2823b5929719eaf4a83dc0c2d606ab07b1ad52b71fe23d563b52f958b59da7def1f)))
(br 131
(k 8 15 0x49532af0da549f21b5ca28c27f1d6391d8691d7292746c89ce5f26b13f8694b4fc3b89f397c9ec7c87ea3a9ba026b7294b44c8ecad8f4127e52cd51619f8ff1b7c89eab31b7287ba271d236f94bd8f253e8474d68dbe4202929f480a4afd13d3ec74d6e54cadc23df27288111d9cb948e91d7ca4d9e33c3693a8ebe44ea3ae55791d29a8e9ec49cac8d8a0c4c833dc0c20e9a2968da8c9cc4e3af911b519014941f4a99fc74d6e55bad48d8c9948c98592579857c945f12f138e915126cf2725662aaf12a1ad6ea99591d22d1b1e68e8a323c938591328e3645cfc12a8f22e5e89cad8e2268b2271b12a4591f2b19e479526b819294e4878a38dd3481cf446d3f28f3989c75f23249e9592de5e519c44388f2bcd651cdc4ae7a830a957a1e64a561ac3)
(br 137
(k 8 14 0x4396a3f4819ca975dbfc3550361bdc5a8b5728b59785da3c7c86d72aae4a3e44a5394293b036ab3c1fea33e8cf1fa6aa2d563549fa5ea322a43df23559eab61b1c4e52f3551d23ab530c8ec9492bb67e0839da8297a3a7d27ec3638831dc6d07d8ea6497a3a274831b51d3dad48aa3aed13f4bcf63b89fc6c7b2ed1ec381897b0c19287d665eed86842a645044ece61ec31374a63a4e53ab507f8d8f64ad06359f5f2b7)
(k 8 12 0x394c72dc0daab728e55ba6440d6eed2061f297c3e361464aa5ec785b0c8591b14b0b72887c6c24e9a4e8ff33cbb0b7c879c2d1b81ad44345bd2dfe2de067b83964a79ad616830d56788f63845586c797861b1cb7818b706d295154a88b30e5ec77988f1dc294cf6ab1c6399e42d1f670d531d865bcbe1e0cf55b1c27e4ab50be92a0243d06b77bcac728c36381415b9adca86bfc5a9865bc0e7a264ed2d416f2b81a16c307fb955e30d8e282e55b9ae5e33c678ff3b53eb519e3b92ec32163e8fd19ed523d86c74a8c724ab5156c315230d8e81addef1f))))))))
(br 103
(br 129
(br 89
(br 106
(k 7 10 0x990953396e8b0954e90153d4625e772028e99d172030745a84418670cf4745845a844aa269d6188ea8c8ea2ca587922c9daba0e2f1907b4acce13b2b6388ecbd2b1473390f4f4589523aa123a9d8b879116a112b63a75870514a4e88b2c44fa769223e9920e48d1d3e9334f1424ea6a475219dc5d060c74195645d1c4c94745ce445cad2af1)
(k 8 14 0xe540696b521ac912350872d2d6a3b476ca476b1c31d2b0d6481bd3b052526387bb1cfa22c40a9d3aa118e8e9dac90a1974ed1f6524ead47bbc672a310d4a54611d4e8ed1069d4c92f3e51d478ed474f74b5a8102ed94a1b3b2643b52a868b5949ed9248c91c843dca44584aa66770d78c1c04ccbd92ed3a9050fe9498ea10c750932c93e92f29ab15281ed4ea11da3b482a9e72ab14e264a7489398ebc53ab70912762e2269d5095621aed45c86a8d92394a591d4ca3c7baac3d85d4c89ca3313254d29d5aab4618868fa9924e63a52a5146ad64853e7653ac4919358fa2ea52aa8e917519629d2468b9174f90b9ca55e2fd))
(br 83
(k 8 13 0x23ca309341992c108f22e949fea389b9428cc789cec518c10c79ca8e329188f2723c5234e69ea34bc192e55198f07a59ac899294d63227c83325e213a5cc4c24f139ca0cc98291f26a19e5f138786088189c6489c3e7641c4b8c941c9fa0f1351a048091972a1e20e89a8d929510664b1e967b0c73fd822d442adc2d5fec19c90f83843d0a43d234ec1c434c782b05872b1214767258841ac458bc4c97e84b90719232909068ea1b051fe2561ac948d820a6c3dfec195890a3a8311741bc443572608835a8831e29158c8c3c4fa173154754225495a14b186c3e0e8b2420cf1f23e2641420a853393b135b91948c93c147f88586cac2d4a5ac905294ad33c7c48c4e95b55466424ae0a2747cab51d89ce4436561354f60b592424d4a52760a678fd5d822967911ab11e29511f3266a8ec4dfaab)
(br 92
(k 8 13 0x20a8325c8e89c96f1d8288eb56328b0938e95ab516e554459da5ad0d0d6087b96e8b6a882bb443dda5aab41db39828ab358832ae1ac114255891a84ab61b54ee107053c4609aaab3b4829e2508c155b0c3ba4e7bad51f2b13e0d69723c7fa0e2e5a84bb0460bb5561562ed2ec102eeae775593e4bb548c93512ed582a3d871f105418ad09756aecc211d4d4eead156c1768d51568f6188f11e2ecef434bc23a774991e1ed2f4752ec15ac4c475da7891d4ac8e9ed6a21e91cad8621a90bc49093b868798ec3c50c8d1707)
(k 8 12 0x1294651d6aac49917617546b501dc8345ac4c36a8b53b4474bb5a9da8f0b53b5ee835bcac4b89918ec36a8835bc7c5d9863fd6a192a39791d1db294bc8e88f2756b395b84caac63947339ee4eb0dab132260f148c9683458a321e7b5b8a6be4a5c748ea1e789ec272819da3a8091d72a8c2f92a4551d41a028b5a891a1e8b61c1c52d6a121a5ad486b260e1ec25d8319182c905f9d91d4a4f64e529479feb58991932441cf7949194845bc4cf77fad656296b5094a3cff5a9294e50d64c4c52d6a4359307518ff354b10ee4190f2d6431f23c50e1a6a89ca3c9fb5633135d8f71dc41c7c86a3e7b8be3bc4c484f795a3e1de263dd92990f795a3e121879de26ed0ee5b9ee8f8a9a8e772de2625cb712989a4277a1ad556ad))))
(br 133
(br 89
(br 123
(k 7 10 0x649cca1852ce63249539829393f59241de283082a5b2b92aac8ea4a7e8c915664a2c789927d0e592ad51e0ab96b951d14944e5a8eb2532284ab15e3fad4399173fb255b4b09d3c5252d5462acb55684aebb2d1e31d06755c953323)
(k 8 12 0x566766acb496bf4788959190d2b4d53f65e2321f4d578a46b15d896c5c4b62e6f16a83c8d47570b57295e3965e3c4e523a8aad45096a648c972c9424652ad67292abe0e28c1fb2964c541464abf652f10bb6a91e4955b1231351cb62f4b12951845bc5fa41445976f16a8a1a2c519bc949fc379163f9768f1422ede22b56a87a58b128d01254202d5459dc519fa56a1e473f045d4af105f3e8f16aa847e8fd8b85292aa314a4aa3e4ac9a58d53f47882559325a5c1c12af16acfcde55b1c828d5789925d9053c54632444ca364bf4204a29be0a78b562e28cab0a5a8852d4e73052262b48fa5a0a11ead5192ac9928af28cab0bb21aa350c8cad92af117657946c94c8a5a84952743981cd4b2d92a3c89880c1e9652e5e99113255929184a9ca4e9cc5092a4e9fc2553aafa5ab4414f1379071024b68b25a594991a8d6b27))
(br 77
(k 8 13 0x7e9aab1091cfd2f4bb047b9832b162578b18790f438b1182a325e51abe6e7b87721cf7b5a641dd9243df2729ee284970c2c93548c8798789564b058e1aac71aa2863ec6582f7958649f2971caf731e26192c115a3f4d558982638fc1f297568f71cc7ca5d82192c16394c7c9ca3058ea39b9053c482abc8b20a1f592c7394f91e2396462bd930d83ccc99895878ab20c55a55ee0fb051772d7c84de32c12c423deeab176a1146c97287d20436a946088552aac828ab8992a41d3751b258f25063a1ab93a9323e49539562304304d528e7e83c342ed1e51a0ef913760b94de25cc73dc20e8d63a1ab928d0227e5dc342ad8251b9646c3)
(k 8 12 0x254f90f747b94c70de91a1a44d8ed510512d52dcb1347aec2b31715e5752d8ba1b2f4c88310d78abcf7071788af9bb1e0e3dc37b1c4e478cacee45d2b41a0eaf6ab0c102b57c9ca8b8b131cc32028b9cab524a31d865a8ab45d0d1e435171395aa543de4a06b9bad672e511d6a8c39c92d92b1e2616a4ebe4619930d1235896ae50de5893761b1e0ea30d523dee4ce1a20c63c4c27e2e5aa3d7612d3f53e1fa9f1fa9740c5c8398225aa12729d47b1c9992e116a125c9f638d55dc3586b913e24f25728974a89789833a54479259592589b95ee2d53f25a8cc5c648f749d3f5a8c922647c662e9514a26f1764a7d4625ab125b1310f3bbe44192d589462ac8ba0c96a328f27e7789b9576ad)))
(br 131
(k 8 12 0xf7060b264a1f54ec70908c940d2e2e296b57c8a132423a4fa5ad5ca475053258ea315e2bc9c9173b696c73dd923dd3913a54d455aa4b27828529253e9aac71053d88ba75aaaf24af7788c741428c8eb1d9211e4ea8cf75ad2e263c4409214e9e34b095b55e24bd1d9c89ebc52f4744ade2d5a5abc15e6ba583c5334b458a13c536f723a6a8b59dc9e46b320a7b84bd8e9b87882a0c639f30f0a1143054187ca0e1e8b0830ed63ce60a22d0d31de21494e60ac73e61e9b99855d668b1661665cc8487c3516435469b9187690d37c148a8a116a4eacc275662349d435436378abc8a959485398290525e82ae44291ab178b1c2e53e1eca6a929cc14ed6388aa72a12555e4149ccbc4aa0a8314286ae43c9629b45c3e56c3)
(br 123
(k 8 12 0x202e529a9c9aa92cac50923031d82b987d0d36c30ad1254751eb58b8b52dcad8c8f10a5a6a4a4be72b7828274a19cd6c9107d58adc5b97255c04fd91acc2d4c94a85aab5ca4e58e2858624a6acac359252d51e50b940839ab0daa4764ac7558499ab671f48c861ae61f4324a464ab608b12ad86e51826a88e91d3ea864a28d86c74d84eab4a304196a9d56d2c11f4b48946296c75092707b265223fd2d5628cc31ec55a971d5ac94474c3a5a4631cab64bf46189930d1916e4a4f74b18723508c35589964ce56713)
(k 7 11 0x434e528621e7722ce57eac445c4855a31d37338f863a0c47a7a31e0b4d20a4156e63ce656bb1fa3f9392dc7c9da99b04999cafd4b8609aaa7638729f24b8f99c9fb0f0fd53b1d560a5ce56af927260992950ab6099214f395ab94999aa9c9363f53953b1d4643c5084bcb55a4b53345dfae51aa7eb1d7713)))))
(br 99
(br 121
(br 89
(k 8 14 0x12a485134ea9c5092a485134e9bc162206873f406161625f8b84bd62c327e979527d2822dcfa16e60cfd2f45811e4b85cfd2f61a7626141899bd5649c4052593c543e64b1b0c34067f0b29658946958439466f1fca597c28c7fa5a0e9f1722a2946f858c380cbc8b87f24e6fa788722c5ba5c8e9bc3796e1bdaa7f9f82ea5cad9be5f1350cb41774f89a4253e062acb389693b13a79bc2547d5893a8f2be4e10b44e7293a2a81116538a757a946f2164396242d029797c6424a4ba44a99790724b0b518911fa36a85ca24452e3625a92d2e2e8705d509532f24e97a4aa089127ea111ea996c4cfa1fb1b49d071279286f12d37d2e2f0b2bea588f22c964388b14b85c94a73d9353942e9468f21c8aa2cdf2f52840e2e8a872cbd3f24b2785d748da06504c324e8ac960f4d09fa8e2a4a51b81bb52ac9)
(br 83
(br 135
(k 8 12 0x47ab67b22c3e9565d8bb212b645883a831d0f68394b2515d396b7190a52766a11aab72cc6960ab4ecc47d909e424c8d4588d1e447c1c3ed6cf61aa9d0d552a85569511a508e50fac14183c91b4f0ed9d87c9f4850fb15a7a0d160e53c91a53d074b262465311531da7cec3e8971e4529fe8d98d6cf63e4255fa0ce38a4d1b3155ac4508fa274c1418a5454f9559394d4476723066b4b24b470c18ecec7c91d1f48d1435d8acbd163547d2941e48b90a357713)
(k 7 10 0x20652dfb1712b9c8837ec4c1f26bb18c34e8b172c74455219385252146bfe26474a78f950c4e6eab22a13f37146588c1a5d3e0614b20e770313b90d6c4e982306064c4a5306432b7f8979fe9725e90a4ea50d63fc833eb04a0a5e3951b1589c64959ca4c481bb48d11a52bf62e2067fa552f8c8728a31ec6b22e5e8d25e93a568391a76a562a22a8d11a52bf626c9))
(br 80
(br 137
(k 8 12 0x8f41d3f2ec832ac4751b49915559770f24e3fc54a3e964191d1072d2288f5dc5c5b84ea5c4e91a6aaa5263f51d41d153e546294a0c54f9558fd1f2a09b51d08f968f9a0a35766f08acacf95b87cadd2612d549bc9f96e5f126ff51896bfd0f25a8ecfd767d22a2361e25a970ba468fa8e90f51cff41c55623e487c55560fab12ac7ca943fd3f35a35768b12e41d1504aa2ca3a5a6e4b52f3f2f88acbc7ea6e1ad0b23a46aee5b3f3784b6169728e9fc54bb478a0a6a571f222e2b4710a4748d47aee1ec3)
(k 7 11 0x43c3e5271742cbb05cc565e8b8950bab187a2c5d89fa5c9fd2c9286d5c83a9b52b0f85b0c2375f474d62a4a640d1b13a8e8db0b61825aab87d6425c72be62e23a989f29d3961f4b41cdc3fd56528b911ec39780c39bc2e7e6d2331515e4dd1955a952a106ff116a52331558cac4a50f4e89392739697251871511545c3e9a2c451b9445c3e3b07))
(k 7 10 0xff4bc4c7fa6e8989f2bcffa1a0c5290322e61d0c93c4d2e1da8d8aa3c5d859458999da4691d127253c9ec12a8d1e4b28b839212c44693b132963d917434189d50430e8622cbb89c644e8952768244e328320e495193d91d1254abb49da09e4a091576885cdd2f61a351f0f))))
(br 129
(br 83
(k 8 13 0xc322a3e626ff11a235228ea022cc869ec3da35932f1174993e61897a2e8d435e24ec9b12f3d92f4db0e1e12f46a8c43d8627d0f9d887a565e7b64c1c5d92f3d812a469ee1eb10ab42946a1324aa26eab2262948d97b247fa3a8ba26f10ab898a511a7b588ab4ac3cce23e8eaac55913958ff4192f4fbc44b8b198855a3e9899d4a838a53dc3c0f73552b24f226eab0c383c3d3afd0478fa9327d0644d2b0f6c313e9792a4bc4fc1cf29b8784acde67126912564da7c4986f4ec744ea0e0a3fc93256c31ed2f07d4da9430c7b464fa27c7b2769386a559244d6b2d6ed0ceaa893c7ed74d10d4f9513e63f5712143d1f769faa509f3d83baa73933882a7d1faba7556c1)
(br 89
(k 8 12 0x95a5ea11073690144dfaa524e838c1369fa95113978834064e9d10547a760f6c99784791383cec64cbc325830b1827ba3e44e0a3dd1364ade827d0c97e87e9aaf1324c2304d511d7e9aaf11ab051fa60b24fa3552f13b64c1c2c4fd304d58e8fd305923f4d55dd3cdf170c113ad58c88ecbc12b4d8fcae0a3f4d578844d6ea13040f74f0f71f4bd829564b0c6091729295cbc5b88360c7e0a122b728c97922c125e45c3d8df2f51a5592ed)
(br 77
(k 8 13 0x8799227d2a52b04339aa51880a6e43d1f89a8489b244047cc4d429d3dd6e1061e54b0f2268f96ec96084fc1cd50c929b0f52b06667d1376494625e8714aab14b053256e12a5196ec98391f2164fcdc5294328285c7d0e484f30f0ab2e48395827573414863f0523e5b8fac960bb48a9823f43cb061e18251d2b7ec3c325832f898ed23ca31424eadc8c92e4851b7cb54478ab4f92f8787d64b066e1054dd422a55612b4d3b592850f664bf45489d7cb54508f94eadc26e89a14204969d55992c18f90d086ae65ef10a997b245c8f24ac3e0ec3)
(k 7 12 0x2ec6aa365193b1aa7eaad062dc8f16e83958177417ea951513a5b8ab6aa36f9898fd474b727693839bc13e879c60e1ee835b87fc4c4996f07518830a0bf4a37f9265bc4d767d0fd1f2d52de3e2371513a275aa8dbe62609d5bcac82a6f1b2564e626bb4792f11eb11ad1b83b0c5d90625c83a8c51a547ea94c23050708360c15da047a86371508f4bb044a61a7894111e7b87c1d86b9))))
(br 123
(br 89
(k 7 12 0x3b60ec91823f62e931521cb25202929067d5087d1daa964adcab0c3a589345cc3284a94e60a0f6a492a7d0c20fafd54c5c1ed2aed1524ab0d921871f55c6c5b8932dd1e07da5add42272831825bd2d9223b1728cb77884e4c34eb0557130f12846091ec9a59570b)
(k 8 12 0x8f83c14c911283a84294ee2623063eed4daac294c18b90716e37b2483bc676294c17f8294c1a3a4c7e9aa60bfc43d8278887aba7d50add360a98ec9492a6a96a82fd1498ea6a43d1fa0b54116d53b9363554ea511f282ff53b0557130d5558a322d1e24a52aae261bc8ea2692a4e0e06f3b54a8f10547b044760a78c1c839414966ea35c82bd272b08f5c8768fa9360c3c5ca345cbc43949f5c8fa27c932964aa1095b05daab4dc2c44d1f449056088b23f053c60e262ab05bc3cf14491f27242c3cf183ae4355e23f48fb5556a904a90a7987a0a23e23f3987a744fa1e89889cd63e8555b05362028ec14c921ed523e25e9b87b047899287c1c6aa0e43cab32583135390b24a3565a9ac4c1ac8b21e9b8991385cfc6aa3685cc44e9fa42d538ec1d42c3))
(k 8 14 0x6b8ba66a12ac286ab76a6c3f42c4fab78f8fd5c8356422dcd582cad3620a52b554ebb23e28e0e20e9328d7212ac10af2e6868b20e3250f60bb43250f60a5652e0f331e23b5924b8c983a8d370b096a729aa2e4b535a0bf420cfab75d845516fd5585320e1ad0b4ccbb2f9bc55a2c4493b42d332f8b74b92d4cd0617d767d518234a57eaec508b60d6a5378bb4b8869fb1541d06a35c85ca1446a8cc11466a952325823f4d50a13265a4eadc4b92d64b06827d0a311b071e2fd5c90f1ca970969f54ac96087e93a20cfb415ba2d36394c911b3912664956c10c94688d508fb070c151976d522aa091f4be729abf54f13))))
(br 97
(br 123
(br 89
(k 8 14 0x57c8c44cab1261ed029aa865a0e54e9fc971399f8f6a19191b1f48da8592fd246254b5a28adace97c2ca288b97a0f2325eb510129e4683c153a5588ec4c91c1de2404e525e8fb2464abc2d9569f8da644d91d8587d11327e97c2d2e9d8c8950ea41a760a27d1d13e40891b952ab913e9d07f7293f1b5a89cc4c8da7c8e93b1f5588ea328123e89aac2bd324f882cf52b1b64b043255250897132c972864844d03a5aa5432915250c6cfa26c7ec75394048c8b94064626e269723a4fbc53ab7)
(br 83
(k 7 11 0x23ec148447c3567f1d8289b87aa517042b061ee50c94a89f9ec7e91d43e7e9b54c8c2acd5404c94a82863a80c8c92bc49fa469ac3c839293db25523f41f63a9ab05cb1308f9ec9b9789b5b9052ac55c7455a7ce53258210191a6e0f03)
(k 8 14 0x10f45a1707139496464b6163f43dade3b130d52369f8f82fa8cfd35627350fd354b7358892dc9789c5c1ae0e1418ec1e27030ab50ca12462de7e609ae261824f8a15b9ac4fc6cab8f8416429f1378ec2c78a0a87a461064fa1f21a190350a2e0eb904b61691a8491c16724f92342d0712f138e892bc442ae61e23f01085355431306725dfa42c3c6a98211f55aa4a1306369f9a92f4fd1d09cc6d829f03053f4347e370f1e223e57d3f052724c63b0f8d8459bc4f43e4707123464f19c86ad7c5c9e26acfe3a2acb9236a92368b87c4e4235497a7f394046a9829f27f1326e788809be47072da464609ab052ad3e4a4ab16eb9246d58e85aa64d52de031f8190b43ca308598c6c4761e1bd0f3eb04878fd23a3e9373fb06cf13226858fd2de1e1830b4fd0c173237e8b92d5822d4975bc7dca9b)))
(br 135
(k 8 12 0x4dd1714b9bbe42c4957c84abe63e1cc979ba3d0705bc75f313045a5c9f41851e428b838bb12e8ac5c9fa2a83c0c8a91d4bd354bb951eb91f20ab2e63e8741c768c12d8fe16c7f3c92b374f87c92b1f44ca1a06ab0acc7e067291f27f139a9471774311b1f90ae412b3342e7e2c51948607374b883a872120646c9d7c9ca8711b2e642137609f49d7c89d72ac56e9b0c112ee512a2560644d1f27a742071f27ae53635576484f9262e51ca47e069508d4de424aa7d56a7)
(k 8 14 0x7c8f9192e55d8ed2344fa74950951f285274c155cdc2ac9e5d92f1911a394c14ab26060b65896a64c0c729033e4e55a8f950aec58872a3d76975b84acfc54a2b2b0b196be48ca9c9593f85a36b357c7c5a91f4b85dc7c5da3c27f374096e9f0a1a5d1e25af945506af508a1236c90b581a7c10643d2d4245420d034b5a992af044cbe5ba5889cb6169759903207190bb3e9314551ac953c5c45d2e8192109551915458b9255214bcfc7695e1f29b4bccc11f01254de4bc0c4ae07375a93f153330a71369794c0d9307)))
(br 121
(br 93
(br 83
(k 7 12 0x13e59a074f44c4588f7c9664b88d0fa46d059253d2144e32455132a4e514a5a9aab3a58899aa7f08b6ad3c35566af91c5c91952325ca8c89ad2c54c8c72d6e2e27e420e50d63ec86968b89bfc48d41819f24d41ed92e50d591be67a4d4a93e4e5898ad234b913eab11b1990c7c45d032a456be50e1aa7d1ab31172235ab1f9087d08b6abe445aa6270f)
(k 8 13 0x3e503232648b94ba97170b94388bae5630f07cadc7fa7cd640c4a4ab23e5af91fee558843d2d7c89772ac45796a558d53fd2f21568972426f2471713eb55cc7c22df21432d15b2111ea90b525d5a509154fd1ee57f8a908f5a94155be44767e46df2a15bc4c3c88d5885088521d6af910e58b956e13f2108725e670313e908992d562e508754896ad5cb137f84d4b54fae44f9fe25c5691a875cc844b5f27f9215cac45e48d1f5fe549f31387a6c3250e9085c992874863e4645c87d47ad43cabe2eb3))
(k 7 12 0x58c3c44d3a44dfe1cb413b5179ba5c43d1f819ca43df2ab27e4de068d8e50b115cfb217f89bac49bc85138789f10ee58fad40fae50d69f0d6811fe87a2d6a3950f23f0355a9c9091d27e323b5174b853b9556b9014196cfe269d4b844d3b2755acc22e2640c83b94b35184b92b1db3f54c4c41dca59a8cae40ca72cce516672cf459a568bc4c7294e59a8cd2c9))
(k 0 0 0x0))))))
(br 92
(br 131
(br 105
(br 134
(k 8 15 0x4292b3f2973120a4a8a723c88a0a930f29b14e5b9d68b6acf44697a4ad1426c85a3d2b511ce788bd16e4d95ed53c85b9268508550b556239d0b1fa78ab3174a830de33d085789cf4582a0cac845dd6d5a8878c152f4968a75085356071d046c548535562256c34a84a94e2de954dcc6460b78a9ab4d137595265e0a924a82a15263d892a15373f24b497385892ac32930575c3c07545ac43aa4aa32888bbfc8bbae321aa5d038a5c45a9d0ab111612e75d162e954684994953562850b7458b15384b916b128e2f451ce4bd6e22d6325216496462bc938ba55e2ad04dd2f5186f59a1c938587ec8cad84b9bc8785cbd161ec8b126549aa9b11649b1c48d2f37abc3fcf67583bbfd16b7998ac9e4a192895a67050a2cae0ae71172f539450b175cc44ad4b7e8b7355d75111b42dfa4f53f2c4b775d662ee5)
(br 114
(br 83
(k 7 10 0x42ac4739e6a513a27482a1496b708f9ea3a2856290887b167d82a4c5b89340c95a067f8b859adc7ea1e5e1f48791e27a8197c643ec841f52640c75e68b0529631f7386f43c58c7de69b09d1aa7d5b89ec6449c9424cfb21243057382963e3ec85e62748ca4a8a93d829f62eeb)
(br 146
(k 7 10 0x8f2bc4d83c86f48e825951af41fa8b509462541ecda7ea855e2bca326dceb108f3f6161ce7d2f442bf54648c5e9fb0b578f348d3687136509415788ecc4a11f5ce23ae713675a56f32b231e970b47a4c282875493123c8b1f526166752142825f498fe7d518589b4439f542b7)
(br 90
(k 6 9 0x415214c46aa0a90a6c82a428e885a1d664f49ec849ec1449c7536e72163fe7a15b0b4be325054d24e9ca744391b738f649cf60a146938ea3c42d0e0f656c849592b8ea3d26af)
(br 139
(k 7 12 0x734e9fc4e5153f8be931052563e50abc4e9422dd31285460a7abf1d2c56e7397d271b08fce52f0fd508a59ca0d2e0fd378fd439f4a1518a7a7e7d49c2c25e3e12e795067a2dc9315e8fd16322dc4b92651af46a8713555e5bcf62a049cf56e7d82bac093a79ff391273d28e49cc52f4b89d2f51d3f58e3f4978fe7d242a2a2a8ecc56e8b)
(k 8 18 0xb720a2de3a9304b1bc7ea1d464989cb9c7ea1d670b06f1fe469ca6210f5b2067f12e47c2e5e8b296919368589b9588a96f4b46c4ebad2b2ce4767e95a6e62254b725c7992b0f74b73a6e3e24e2a4951e49d9f98e1ff3f4dd2c2767eeb1ce4156f1b0ad8ca2a8ec2c4aa3a2945ba760b2b4790b13a4ac04485ce23d6eeb59915484ad21e8acc48ca2a8ea84918eb97acc9585ea7b154665e8f45875a368f24e8dc0452d275b82cab43acc2d54bc843c90e518b0adc8f0b724cf222d0ed59ec542de56095966b78d974d59ec142852652d21257055b885bcd471d3ed04508fd12144d163dc1497aa6a0c54fa285361fe770fd414b26f7388abcc2862aff0de1f5fea326c799057fa4d8e28c28c7ea4282a74fa274a67b0be17cfa930ff3da0c4552122a90cc5fe4550587a2d6e454fd1234dc7ca089b8f9855f33)))))
(br 126
(br 139
(k 7 11 0x7f24c4e94249adc498a55983ca0b1f2cca140a9c4153a5085898c6f4a926af10e4951d499464f51d5091d59c6c4b91d12b253e84a53939a5c4a92e838f8c31dc4b94c4aa0d4233c80a1c2bc7f25daa4e52a8113a4ad014a9bca559c2c5b94642d2e45482c74295e251d3f4e60b251aa25c8a9aaa7468cf20d2b82cf4fa4051d0fe97b1c4551a6a88752a9cff508439fc78a166f14a0ce6f4ab3d668b)
(k 8 13 0xd5495012162dc414fad58ed248592f42d1e1372947c1bdce54d4522d2e5bcc66621f2910b4bc7c4d891a6d0b4bcc485a3d860af4dc8c9caa70b21e9f9e64abd0938e84acc5394bcf644d234594e21f294bc8a9014acc49193f85ce58630d2f1464d90f5297a30c196727b216934ad4c30e0a2163a97a174992b1c5b88294259a54bd11e59a942cd42b70954794293928205aa39d4ab3539054544d8a4c152f53926852729d13647af424d8e24c9d47a55872b1233d8cf45849a6c2dccf8ea5e21cb127aa553e468b5388b23b1b11e4bd4f2b21e979132c63a214d523e9591a6d8703))
(br 130
(k 8 13 0x12b469398ea7ae70973ebac25d1a27b333c51513d7fce4fa26c9712e29de225cb77589751dfe7d90a2c25cfa8f87d47e2e1ce26d9f3d1267d0e730d371f0b5578c34ea3e56952564852b1273d4683da1c9729c4e5014394ea30f6739011d53ab73e8952349716ea71ce85a0c2de7e7b13a9b8f88d10e8596443ceb738cf2de9a858834ecad1ea923a10f53c7c539868f468a725685a3d3a2dc5b93313b3967a2c95a3b0b0a524d4d95bc422e72ff3eb1c4a96a2945aa2e33d16951d623cb529495959767a42d153ac2a67f255353d0eba4873bae7b39073cf67f01073a3d4a1ce8f4acacfa25cb58e8e71ce6f1cea507b418eacf1211d7493a85d80add3ab3)
(br 142
(k 7 11 0x9729c8f8989723d7a1264b9f5aa0f68f14b90a4d6a2d46a9e5370309ea04c70a75a89b6ac0cbd3c91721645e2abd5186a96e53c0cc712e1f526bd58853b5422d4eb54c642f314e4985aa3c4fd2e47af447b1c5aace1612e8523c1d56eb326247ab433d5230ccf81ad45392e9883cadd1e24d42d5458a922d2509392986bd1862a526b50cf48449cfd525e8c381b5536f7)
(br 138
(k 8 14 0xa9202205e6d51e6a510e3fcf652a54958c77983ce4aa9256b36a9215a8f34a8f325616eb179a967a6d15210ef35388127ea948546079a9e428b40c95acdaa2a52b0b79093d8bbac0ce25e8e41a2e420a73920e2e63bfca695225ca6a9c3567b4790bcd4a3ccff0f38c9e2a50f352cf47f8c74ade74d4a9f44b8ff14753bce6225c4bde6a73e8f314e790b14b897bcd4e8b8b88f116a7818f36387b3551307b22de687548eb4ac95a6c90a06639ec8f1e6c14aa34a98838ba0242c2556649c5d5e1f4b35b8b711e8b1d44d9265791f2b7888b22e752161067d23d1654e6620e2f3922f017f89326c7b127411371f08b4a88351b1c51adc4f62ea08ff1372f0be4dcfe6226e3e2547927ea33ea5c3d9164da0695a3de6bd)
(k 8 12 0x40d2b3cd01222256321171990ab415e47bce32bd24275830d2e45c85e62f52b80d3475875a0690a2cbd11e955691723f2108b47c0de61d63fe972140c29cb5548f745ab42bc8fa5a072b8888da4e4baf46795e93cac8dc5c1fccf5092b478b533d670380cf40faf39082ec052a3ac2550f01598f3405524846d1e645e02951ce5ba02b32a5aa294b12dc24d4e262f15bc8449a628f8b53c51e950af16a8f4999e5056e23ca98f622e5eb778aa55a2b50f21eeb21661bcc8b84793651a1439e7f75a0c04116f74290b3cc6d2164da151e4e50159c657b25)))))))
(br 97
(br 117
(k 8 14 0xb31464dd0f4aa3c8c9e25361e9f2f44f91e11a8f9e8851e49f162458f29721e538a34fbc57b1526e07990c561e0954852e53bcc12f4f5413c9f4418f28d908974aa7e32d508f958958c88f27de21d423d2b2b738b109d4792e9587c34495152d66e25cb54fd0d8c89f22ab111e49d3ea312e479154953f2f78847a550d08f4a9631513e7b92b2587bb4254fa4683a92ab37685093a49adc2a67ea70b527566868ed27445539afa4d2a8f958b712a8f8085b92e27437cfd4ea914d4e54947a561e4349d25690a1a8d2569084ecad0d47a7e9313d16b4d3e93a1648f4351b1113ab727e14f0f20e564cd274ae1aed07d0e247982ed276560d5a49f6421527d2843c53ab39f92b4cc4aebf3f869bd3f05)
(br 115
(k 7 10 0x4fc5497a86c3c9fa1aa312f8ec0c82895415fa86847ad414f2f4292afd0955153a2850b0d81cac4150d17a678793f518b510a4ac344bd0a4abf6069b09d8e89592b0d13a5492afd0a4c3d2a2dd530539849c1441552fd11ebd339390de10a5ac0cbd47c75471b)
(br 123
(k 8 15 0x2f503050b1e1e930dea319e43acc818b543e3a0f237c860a9f23a79881a429748e5e1aa5acc4a137878a0aa92859e20b2143d1b48d0327e9088cc760691dcc80a36406475b27e90d0cbe284952748ea0a27dab214191d3cc5aa0a91cbc1069d2d4e2cf59a2c1daf39799e3551d416423b5054744158e6f0a92f4b38ea5e7e13f5ac748c9199fbb4fd0972328e9be7e24c3e9be43054fc2c7892e5a878bb4274ea24d0a2151b0563887a1487a5cf15e8f347492a3a9f1e62f63a970b58e9fa8297a6f24a7ea0b0f9f85489f8ead491b5487a724ea3b0590891cf48ca471d1e24749f5a91d91bb6069b)
(br 121
(k 7 11 0xed24e8193e454908bb1d4b845cfd2b12f0376890a5ca340e6eb512e9393d8b8b5045a5d7b1508b4bb56424544abb58e26e071904f52f3f1210bf3f4b84b9f48f45af62a08f5ac444c52e4bd3145a57151524bd8f2576bc417b2520690c548a8a92864aed458b517b2524219c8b5ec5481bb5370f)
(k 8 12 0x12f4ac97a6e1e25495d1646fd12a0f225c9d1e4f6958792b78bb42a5164d94e1239cb1e0a2930346c81a1a41a2c4688a92b4363a6e1e21b1b0f627e570f2462569cc6e0a4148a92a82c361e8b0f229a4ec3d2a133a4c3c8dce41e69aa2a9212a8f9ccae0ac71162927b2722d6928b87c0dda13f0b13e2cc9f33c6c8d92b3d9364fc3c4addb030ce3c90b7e895c147976b1c82882c6d2b7684e60b2b37876a072b91890a0a712422849d4360a8512b82b1d062431543497bf497bb44ad0da6a724bc95bb6930587a2de2cf)))))
(br 103
(k 8 11 0x91a1a414e7928f113b053f4919fa829e30d9991b3b43b656f71257eb1e269b22a8e911475da8c8833f495bb5e229cb522644e7695bb61e4f4fd4348b94e5ac75ce4740f27141bb5190873f54f231334684294a4acc4f216549435db0f10a12b3d12b0d7692343c91a0dfaf145c0c474458df3904acae4af782891bf4869fa6ac0dce23690ce445cac82a1a7e9053f62e4ae4a951259591b4ae2a11781ce5faa57884749f8d92b7ba06a12263de564ad398dc142763dc0d064f91b14b3da54f795bc5da1019ea3b032560a54fc6d2b92895c9c1ecce2953f1b82bc490a5627d2126e91a972b9288f27c95a4e3af70a5cadee0ce378f689cae3610e4f9c4476967b81bb56ab3)
(br 99
(k 8 14 0x11e869bca106f8e9053f4e57f88eadc82853ce5317ebfd37131fe4f90d396669291d20a7539446a7dda4743dd3e809cb1915e4793e37c140b26f9588f4fbc526139474aca92a0b94fa6f1ca970ed4fbc48e92613a6f24dcaa151c2c3b4e549905246e53b56eb307d29e1a2769321e978a7d1646a7237177e82551a7b0434f6954dc3c4aa628883ad161af176c0c22e1e5152528a92c8c92c3e3a43c90a164869af11168d0f6255162868b8c87d28c8327e7b11e3e92a8b78af62a1238ea8424c7b2de8b8e845cc62a1e4a112a3c9ee4b0f0974e88ba5c459139da0d7a093a5dbd5b42c1274b45bde3b197291d28a8d115494f65243cc95170f0b129449d1e59a54f7a48f713b5192a97085d9e827972c64a294d1661851e958c961534a32562a093588794f9f47b8f2a50479eec624e6e1ed669592bc5daf3)
(br 115
(br 89
(k 8 11 0x4fc5aa6c45dfa485ca1fac11e6809cad59fc2c928e54fe763952323a72bce964750d24ae51254791d4953f4b0b54f8df3f85a8c1ed4e3548ea4292b95e62d44d97b250fd4097aa71252d67eb189d4351da5a4e561ab17297251218ead616af119728a33563aa7a2e5393d3944993f1d5ac0c14190a06f314e5ac467a2831909d1063ccf44b9f683217289d23229cb5959398bcf60a354e51ab17869390e560d2c7281cdcb6f13e799cb4b6acf50d15e13f4b3caf64aeb)
(k 7 10 0x3cc1ca938e87b9994f031ca40d3f1ec37a6c92c6d7aa31219e89d8281f6370513da0a671914e097a0cf4fb21728a3354e58690d0f251b944d87951af64aeb12a4cd255e8b516a3951e86a4c728615ea8e1612149ad4bd24a8e849c7642d513d9ca6650e4252c49974a38eb95e64652123290cf42673d8ca42e522e9093a45ce59ec146a9ca12a8f5697b2522e07949d2cf192c35d6af))
(br 117
(br 91
(k 7 12 0x5d43445ab48bb948a9da202e54546a9ca1e68b24d7b2517a72bb4495db0d3cc3c8c8959cb3743e1aa11312ce2a214879e61af109d59a1a1db41728a52753e13e72cf45988b25d3e12f4112f3d729f48b84face4a4ac9f0dee599c35ab05)
(k 8 13 0x9f43d2b0d3b48cb9413f0d4ac14458ed41926b5020e2e8f829173b61a8d10f8886d2428d8a89ea0c0de9b20e3f2108124e7ae58c84f917455cb3d115282a995a2e90a360a20c4f8838bc6449c3c20c37a4e4a27c8314937b96670586b541e5062530d49915495e622f0d10d3d9461e4e31578af421a8aaf45aa0a41656d53785aa3c5ea5c6f85805d9ea9a8129632d50af8aaf5e625caf1417289d8283793b053b56ac108f2bc1e682e58c8a71bc92c344b9f60a20a7d11e15f2b394f32ecf56ad5498e506d2bd063c87d4bb54ed06ac5c3564b0d274de0df4125cfa5387576c14255da1f44c62e539e62af114b92a0a273057688a8219b64b4b2228ccf451cfb056aad53eb3))
(k 6 12 0x3b413f3d8c849d4b8ca1e798eb94578a322a7940d334589b131283253ca2e1e22b410fb1d11587859d2d332d72144cf78ca2c22485a0a6d2e1364cd2145c55e2bd)))))))
(br 137
(br 103
(br 126
(k 8 12 0x31c5da948a94e4b96631cf74d863a5d772308f7b8bb8684abdd6681aac55881d263a2ccc711e5b89d3d89ab055703419032068baa45251a8ba4ac72cd77050ed8198e09716d5303186c753829c2566aed14f31818a73fe1aab1dabb3b87b4c4f7186c713553c35370f1365389b202974a8ad40429e6b0f2ecee083858d69729c42d4abb8b8a523a970d71711e08fa3aaceec314720556a7818952949d08f2d8d6a714e1a481235869b63845d76a52029507b41a7566d3)
(br 118
(k 6 8 0xa4a230d11e95222a905baa636ff1258b911495522d450956b759bdc25d8220ca75685d91da1ab43bb061e12fa4adcc14460b03)
(br 123
(k 6 8 0x2b4738a96996a45c5a9a70380856aa65ad508f2cd0f4ad6a464b51a6a956c9426d521032a51f1112659c6d6a23c26e6b498d30eaa14d8d347aa5ab1d)
(br 127
(k 7 10 0x46c85c451ea90c75b85d9f5825ac5413a4cd1b39609472dcc78d826d3b394f52d09d5489d1f6067b88c1460887a5b3340d5a25b0534e230d0831dd6a4d8a12a49b69827a96c5d06439368116a8baa576d5)
(k 8 13 0x2ce4e69ad42ae4e879a6ad1274e5a6d50c163892a3c63b0454b55a625659d7c34c3e9869d888c760a0e4e14e4a952d3182c7998d587835692a908561c342929ca3a8f619254db1e37050ea24d0a0f6a730e6a0eec112e499391d51f1116557d1f1b5a86194f1108553ab61a4353d1393d88f95a744789ca7a8f61c6c4ea3a9eb060a11d4d4ee2b469c751eb50c146d1d5aa4c8b91d11d47b4d6ab36ac0c8684b94247aec285aa8305da6ca76a888a7442976a4b54ef0d13a4d91e1564dc961a1829323e2e95292929a624a8f2dcd59e91146ca4b561a46d114eaa60a39d0520a770bb20e0b1715a88a2a4460aa727a4e53d60a2a24c8c93d82a2a8f6aad606eb)))))
(br 99
(br 126
(br 105
(k 7 12 0xa37f9bc97a1ca49060969d8eadc8ea462de1e97841a242948d33a6c4e646777f8b72729a8f196bfe9e8b29c539464bd0e2956e2c48729617251123952e3954a305065389511695a95671722a11ea1274da1069d6083bc2d2e4452313b3508588a468728e88a468d0c1878e547a0536c3)
(k 8 11 0x24c1374787a9c474bb82c5c9ca924c5e219c8f2628a897a35829b87b0c42d4a9b84054292cfd1f9192316f1d14e48d36c387bdc27f358b8a55388e883469be4613c92a3a29c8b9788b12e529acb39f9bc4c52a4c54a2c33f8a8a592a3de229ca79252da0c8db0c53aec5e87732947182574bd4e5762a8b87bcc524f1518f15d9234184d8ee8d1370f2724192fa4c144a9311f54af12729a94982852cade29189714af12ee5b4f4590525af126a96a5c4d52d4b93591a0e2e11579a2c9b2ec5888b26e5f0f27225ea5a4c144551a08a6752bc54eff))
(br 121
(k 7 11 0x1e23695d46c54879ce25ca323c3dc41a74a74493f1170f4ba163a0a7295170f146e79291b020ebaff8c8a7ac2ff7888f29e1e8b8aaf41170f8c887d5443eba51d3561c653a39caaa5c20e1f1511e18645d555d87c657a1ef1911ee712e5398628440a9d16116a72849d49c3e3ae5)
(k 8 14 0x11b0a588bc45ba1a2960b030a38e88db0e1a2f45ba222ce4b0d7882753397a3a4be5a4b56ebd0855b8c388c3434c37af672e58084dadd1111e24a8f699360ee6f03bd6e5e7d25a4e44e6b72d3e92d92a3d46a5093a5b5b9783ea756e4944eb0c93a5a4ae72929f51eb314a46820cca8ca56c34eb060ae704dadca35290f9282dd3644a14448b728e47258e842c59b9e4a8f14224a5ea3dcea30879ce938eb05caf70a5828d3868bd8d87d1760eea59ca5a2953b051ce202e7273054e9614e43b93329916a51124b9063b9f65ae52020ee4dbc48312f0196869c0469a0e2a20226d4f8ab4c25cfae772af48097625c8772a230d51825d17551a64d8f140516a5080b4c45a0d7b150d33593625d170d1a64589b96845a94974ec156e21e8d1554e88b46c1426e1f0d12d4352e73b9582ff)))
(br 115
(br 89
(k 8 13 0x40410e1ad2e7d96b4c729e7272024e52d82bac1f4ae35482a3ac13587b53c0c41582a585bc04f16992547460b95ee25cc1355d71f0754960a47493c065e1274e53b055b92d49d0127293a02d325aeb6a8eb799bc3c44065a78d2d462d50539485a8e4e29c7d0fa27272dbd6b2d12b3e92b5ac9c5a8b56a8b59cc0492bc5a6354e509d0939ead47d9385d1f6721023aad4979f65b0524a6ac35d624abd0ab8ead424e3a0b5a5c764ae57b88ea0a7288ca3ac1126796a9f45ea0a475cac314a72a9c8289ec15ca1ec810f23ea4c758ead6068f)
(br 97
(k 7 11 0x2228daa45192b8d90169c3479af49387f23e36809ee79b9479a0a869ca404f3414bd12d3c6230d2027b9e6e5ada5c23af74043f8ee46d1f035a90f23703404f35e92f0499d51f1b40451bdcf372cc45b90d2f4274751f672e5519e2395ef230a393a8f81887a560a27a25ca78ebdc29c5396a8f8ec0c9ec15cac1)
(br 105
(k 8 15 0x1dc26275a54ee15b0d2f4e547c94254ee4151d40452cac5290b75b947295a8ec0d1eb517a72856bac891caa58b90d10d4050abd13353d0ae509ea95ca56a54de1fc3fd4a759bc2f4fe1fe1675c5d06434bd24a529d6e54784cdfe7b15a728569cb2d6aa247fa0ac10e547baceea308f82905818d54961a1f4a320275a74a54957ab71038291d1019ace57a86835ce5ca0e55ece51130475a16ad8ba5c28cad5e8bd2a5aa21486a54e52f64a20282a4295aa480a0ae523a23d4b035aa6c6aa0a1ab0f3acf18684760ac18190d1d70520a75b55523550140dcaa7)
(k 7 11 0x11b519d65484988e9dd467d81b544d9034052325c7ba0292a954624b0d75af425d5a5191d5b9053958247daa07f0da56a3d821fc8f75b9475946294eb7baf64a40c4949aa4af33c91d1d7257baf4568eb7983dc3c86bac879d67f6a842ab43dd0342c7582e5538eb1d70314ae508f8e8791fc909dc8711d40a5c8f72b056aab))))
(br 105
(br 127
(k 8 13 0x2f4ad136d53f43067242d1b356021edca42d061827ec3c5ea1b011fae55586a9fa8b8fd206d541a94a95d8d50c13b8609fa619fccc8889199dfa17672a946d6a90d60a2c6086d6a8e550ad536871056a8d542c1ca8754aecfa10b9f9dc569fa15d4a295aa14a8a95d7b471fa4b5aaf74592d4f4ad06d8097656cfc608878a9ab031aae55aa3c414e522ebd9c8a54d4aa88b45e02e510b22e5a7293386cbd5a2ed0508d56c35824351709d82a2e220f703394569765eccc478bd24621e5ae51ca5dc369e8b052a6aad394d65dc5dfa9706b5e856a0645499a3f05549ec2b55225d7a6b3e84b8d552ce62e2941f49d8293d106529f5aa041b554b177e8835ece48aa0a2a5aa7e8853561b0f1ab011fa8687114b216aab516b7)
(k 8 11 0x10355897bf5863949a8bb3965efd3ae2e03ba2556d5156eb11d559864ed234be1a4bca572bf61ea70a75694a22ebd14ead8e88ea760a2564794f2f117171234bd0a2b4a52757a11d45a9e070f7e84bd662242a65e87a2c87a3daa4bc54c3d3b0575adc5b8a32dcad5296a16e5ea142cd562067f1568f88ad63a1fd1f23c23d130108b45d393f91f2d08f369831d6a8859862ae3ab523ad522e858955592111647aa56ead0874d96623a7f518ad4748eacd6e23ab74ec59c2d1ebd92891a3a85acc48e723563a968a32dcb323e4abd2722172d4f54a2dc9ca8c9ea7245a9daa27ea329c95a3ab392c5dfaf7))
(br 117
(k 7 12 0x1ca156c13cddaf70d555a2e24a8aa7b1f7986ac34ab3cc2a4f615a6ac355679c3c6a9e7175da9c6a84ae0ad53786ac5d1e1e2bd4343cd5678bb47bb541675f24a9cc5dab059f89c822dab3d274ed8195212d0fb5d37b55670597886bb440d564990543516d521a768930f28b5389d22c459da974daf61eb7)
(k 8 13 0xd51fb17156788b54d8fd3b51ea912e5ab95fe046b546abfd172108d528a545983171aa4bd4ab33954e3f4ed1e2224855587baac7bbc4456823dd158ec3d16455272ac7fbc54645c9f94aed1163b5419fc547b9168bc752ebd5bbcc518e55d88bbf4ed5b91522a7689b7eaa426e7e13a8f45af423d16117474db94b709b72a9e1e21e2cde7250b36089ea7ef34bc7428cf343e4abd24a2d5258ea1e23a2ae4b3f79bb417b259184daf61efd13f40d360ef3f55854a071d449820bd22e3a809bc2f40ea9b5aaa63a809fe4629e1ed51562533148cde3063e26e1e1472308951cb460ad4458c14dc3cfe305191830f5389e9da8eb04909378ea322631927f1d87bcc878bd194599f65afd4bb95eec3))))))
(br 128
(br 89
(br 123
(k 7 13 0x41469ad44b51d5ac6c12f4756acf14a5e96ae7959d603cc75562ae56b52f5a72508db94d34393e26ceb73a8c8f93e39d7a2d63af31a647656528a51a7255e92b4bd1f20b1b0c747e822849b929872372adc79a5a294e5494c3918a5c5c92a9649537230bd24aa2a543391ea58bcadce48c95c5da6fd)
(br 115
(k 8 14 0xa541457a161a6774ae4e81ad43ae0a11d4165727256eb40d6a216c7216d318e578b5255a7270f24abae4a8f11d818b591a2e40c8cc2c1f5cb2345e7213e57ad62213eb509f85b9496a94758af85af64aa30ea34ceb8294a4957a4ad2f2071948d1f0f251c95cab709ea56eb4756a15e45d47354957af31358b9864957a09d61c8c2ee5f1f0f251c2dca1355d8a385c948194b4ad8e142675d88351c5d4a18f2b49d232571f23e28caf85c944ae8a34d2b3c92b50c5d2afd1a64961612e7d12e4acfe461472329642d464ad5e284a3255a627a811f4895dc5dfa4751f17642d462849557c942bcd335a1627c9ea95771720a9592b8e895c5e7ab593851c7435a165d86b2ee7b1707d1e423cf3179e8d327a798ead606d5)
(k 6 10 0xb545c495cac733c354875b88b9872334d8e34d9f0323e51911187050977297b2f5bbac5e9aa12f6392f9bbf4d55095612e57af457b56320672968caed3f172bd6af3)))
(br 83
(br 117
(k 6 9 0x13ae72328abfd2715a2f4e55b9e737206868b7729e42f646939fea311f465caf7091a4b3f548b7729114961a0fa4f54d4693a49c9d2161b111ca13ec34eade5705)
(br 121
(k 7 12 0xfd27cbd17a48dfac70d3358f217b1926252e471d7bcac528c72bc3f4f2d31252d4d569bde5634d16294294973594643b54529a621e46fd5dc5c45d1f25e8fc8dfa14f47da62f5cf3125e3de3f238ec0c16a812150345d7663917698205a71725e8fc0cf2354b52f5461a71723e69c0d0f15)
(k 8 16 0x2ec2f4d5112e51ab2361bdc3f49d1fa48d46bd262e561820aa999cfc5acad0d214a310e54ab49f90521e1a4cd3ed50a5958a308da88834095f0d2a646fd04fd0c52cae2e434ad3f63ee55db9c82842bf49e946d513b4ac21503237ec3482aa43f4d58ba3ee5738fd23a47e8a9ea56d51fa21daa8b16a2d64a4fd2b82aa4c77bb4c5184e87942c461a13a2d4f251c444ecbe3a48d117b82dca38ca2e2ee5ee772897c3c30cf251c8c1e48787b3c978f2878bb0f32b888bb8b89ab0c4d65ebb28e4628e3ae722e55c7399e8f22f3d3c92343b4dfb03)))
(br 143
(br 97
(k 7 12 0x12b5597675b9c9aa5c3ad036781e4954dc0d8e4ad0d17af309d9a89b7292b13a698f234d43354abf5ce7b0d367844a7c9b136977bb5418f0b69863c54cf819e624e7f25cc70e5a58fd4e656d373881ad495434e575a3c26c97728a9435051ce7bb953ab7)
(k 8 13 0xc718ecf0b567aac93a7e7b842a82ab4956ef30ad57886a5495a0640c9556ad59eeb16a7284cd3e4db9daa2069296acf10d418ad3f6463f4ad99b9c45dcef34390d45c3ba2e63a8463a1a354fd2b60672a2e971e640d9eb518e21dca234a53ac79a5c52a1cee43536e79788b98eff099a7ce56ab9e0abb0e53d8ab26dfa25c9b6a8c73951e0f6fd0f6d522ef31aa7e8504debd21a8d56abc4b9ce5047ea4a612d4eeab0e7378e79296a9b06fa08772b64a5aa3d2a22e5a9cf1124a8f21a4a89b25dcad512e12ec72a4e54eade0a20a6a8d55ea5c73892af52b40de69b16a1aa929dde649475ad51eab1055489724a8f5eaddeed3))
(br 77
(br 149
(k 7 11 0xff27e75a06e70eb5b98e3ac61c0dcf2f0bb18703738ff0b5889fa40daae7a58eb3cc5bc0cc74365e791fe24aeb67872a4a869fb0f34d8e35475a1f25186fd435ce950cf2ddd631dfe42c88a4b0f10d92badcf0524a8e8c724acfa18729fb0f1ab1d98892a3a853f46999ed5508d320a878cf69a2cb5119798bd69c951ef7)
(k 8 14 0xb70b787b1c2ddd66399e4fdee21a3dd7b0f0af5e98f231ca25acf2be1b0b73c947b9763ad6e3fd8e3ad0b67a2c13e0f31d819cae75dad419f2343dce21ee57bb0c21d0587887b1e06798bb33c8291b1e71522ad55e88ab544fd533550f1b72a1ad31a6395058db1dfe43c1770d3964b0b21e0a35dcb50f3b879aec7e9aad310d37a8e7e2ec394957eb0d8f230d31aa7928e3a2232f2227ec8d87037393323a79cfc8db9439cc38ec0def4f1d62dc7fb4c5196ec7998eb21675b9c3ae7e2370b20aeb86b3c679ce7bb4c10ee769896a1a72b9e16c79289f8ff72a06d35a8f31caf7272456226ac0d8737))
(br 149
(br 71
(k 8 12 0xbb067c0cbb50b0c26eb567a2e7f8d33ac13b115ac0dce2ec75986a12d4819d6e7979ac799d66786aadccf698d33ac729ab2716b0373863c0cbb16a879424eb0e5e3acd31aacf0eb409ca3ad3ee71fa72b1e96791030fd509cef36390309bc956aeb678eb33c50b1c75b9d863acf342c3f51561b1c6a9fa75b9c929ce85b3da6951fe34dce2bcc31115a98692b3c4959e61b9c24e9d61addd70518e16b1d6788c9cec779905758e71258eb3d5613b050d51b5565bc3c9892567c75a6f7)
(k 8 11 0x69adcaf3fc75b3c559262ed3e4e8f314ab71a65db54f2e71e6758eb0ad3f54ae75d8a11d69f61cbc21e69aadce34c93638eb15b0d11669b559e10b33daa79b4ceb57a54738ab42827d76e76a8d313a99bad6f05079a4d8e57879a4da611d7e9aa79b4c4951d569036ab3d56f719e3acbb7f8b7142bb142af1869d738af15e4fb9cff1aacf19e3cd8f4b3c8859e63cdd6af18648c92bad5ee70e77e8fd79b1c568d340daacf4a867bac7599e30cf6e70bb73b5469ade0a40cd33f469b546395ef30d32f8d54499e52addee83))
(k 8 13 0x5195e67c2d0316ec32067b8ff3dd032d8d62bccf1fea385b4c34e2e27e0613f4b0de4fbf58ef310d5799e2bcff519e6eb0c733e160fac78185eb1de6435d62a4216e75596ee50e585b1c39e1a42dca3dd7a39d0b6394c33e3639cff33cc7858e5759f4799d63cc8abfd0b4767e3fdca45606b56984bc2c8a8d70323635606f30b772bad860af24a49546c7738bb31d9f0b08ea328a9f58e1ceb567c0c5796e16b175d845dfa8eb9c3dd7a4be2b1963bcc2b61e20a9aa1b2526a81ad59eeb05dc5c8ab1de643421719879cee575b0e868f))))))
(br 117
(br 83
(k 7 11 0x43ce709aab59e43d6e26aad73d0c4adcf110429ca795b946182792c4a3a18e788923464e72321ec41dad1b2110a46516b1286a36abfc42a4a13a469ac5e9e4a3216221ac854955af129a27d3a4ad0a2574d7285bcac67d0d1913e9d60a4a49d470ff46aec46899c5c20e33274ea7c1ce3c85141a7d3a2968f1fe8546cae22242ff2931711972c9c4dd4390c3c2348388a3210f41a14bfa868d90cadab05)
(br 143
(k 6 11 0x176d52b52eff222609233fd5a25c9b6ab3c7393e56c9434cbb13e2c4956795e832ceae19e832cd1f170ad3055e2b427d1e56a559eed11ec3)
(k 8 13 0x12351c494ed678ed5bc3c9186141666232609dcb776bfc8590587b9c4b5fe43ce792903232ff10567c9d0f76882c9d0f61a3c559a6618ab34cc3728ed568cf2dc87c942b59e20b0f3956eed4d876b3c4795e67c944159ec11ce4b557679177fb55073713e5d9ca9291121725738b72ec4452578a0a9f8bacc8b87710547b0cff059c15822cdaa1254460ac31aabb47c5d3e24725266ff1aa3c636354b12351f17578f11e33d4844e9524fc14222f134d1e5706ac16ae24a88bc488aae8347c5c569aa3564220c6ac3c87c0c88bc52a49442c444d90a27d2a40d3ac12ae2ed062ec468534ad755ed5829dd9e2b482c445793e2cd1ed511e23e22c312a23c26d7657b560b25738791ce50bfc3a90a3b4c322d3a45c1769ac3222edaf84791649b549d578a127c9d2149b99c156f2b)))
(br 115
(br 97
(k 7 12 0x12544443e5e9288388cac72a56478aca14bb4d90f1532b2ec47b95121594da148f67c6c1355150b2f445259184ec46562f45da6c2f49d47cae36f117672895b956e3945651e42cae3613a4acacbb88c0c31e4652c929234bd354292a9b878a8a3653d2f69a157627f1f40d1b1664dc8dca13ae5142468e54ecbc4e9ca48d3142ac45091e23cda284f659a5656fd)
(br 83
(k 7 10 0x15a3fc9fc15aabb0bd355fa10a46bf4235fad55dc8c728d587888a7495a14ad788e51cb1715a878cf2ce2f3b08d21d7628d5b2310298912355672b7eb4c2755a4442eca3a7bf44ea5e51ab4aa2dd118285d8837ea234f1a641482b3e224bcb17ecac2b55643c5f5d8ad67d0d0a07994bf5cb03)
(k 8 13 0x28c819fa10e51a56fd7284f947036aaec72aea429463c55a242ff40daa095a4c7c98cadfad30bb818d35ba2225c27d761ad0b2ed2e1773f39547036a89f4ac519a65db544392648d6ee57eacc1ca9b6395e42d562630b48d4626c3e95b2d246a15d8ad21691b944ac7c1766f8fa1e12b0f2b243b96469b24648e532b6989f4acbb1290fa3cd661626ca325646e5598bb34c5d89526da73f0ab10a9b8d89b5d895a55a6cf12b6993f2bcbb256d36aace0a16669a545189569ab5e3251fa0c744c2d4647c49cada61a6fd1fa82cad764444ae5ad5222f10c734c97abe562a3690a3409132d5dbf56717)))
(br 127
(k 8 11 0x27ce54594e76a6c30656518ed4188aa46fd304a353846b045e91aa7182ed4dc0c888a11f450a148d7eaec56842a0cad5893335455ab425e6645a0e1620a416226acac2b48553aac0d58ca0b4341911356568b81846c1511162fd09741905479334db5576cf072bf4c13550e121aaab4bb4b98e0d55d9ca3552f56a5cc70bb395fa395aa87458d505b9ad0b419f5179b85d8bb2b4f697a5c1adcab713626e5e15a9731cf62b56f3345e3ed3)
(k 8 14 0x81445592842edab2d4644cc4a94325ab8bb8aa57234142e93a4a90a30c958889527cbb7ebc42cce52b52b8b84bd3cbb12aad6791723e59a56e563861a6c6aa9c26d9e1ecc363a5456a560bb6796f1f4acee33d362dd4eb10b7959362b49b0d594cad4f2f878455fb17256c712a42a222edfacf78b4c1272b47c8f88f95b0d6e16ead0b35bb94919238f87295ab797bf54e1871109f97a463c50f21e931e29f5384d52f4dc3c9193548d427892f69cad86fd16e8d8a3246f1416222350f41582ed63853a0c53ab45d95ad309aa24ad53c3c829864296e16641a2cc3256a712b45a56221073521411683a7a55faf10ad878752543aadc4ac45e227cbb4ac9abc497a56b73042ccea9ea571182bb59f03)))))))
(br 128
(br 89
(br 115
(br 106
(br 129
(k 8 12 0x2ec5da1c9513741e968591d5d8b550495959bc28e8b8989d25699638a0d1c519f495a2d7a2771d2272b27a89c9d6a8f10e4652a2949d3c9464743ccad6a5653d0f32b5da7c0a11ca9da0adc5193645af445936b52b88aa125aa6c5ba2e8e10e136a325cdebd3589b22443ab40ee974091550d0eb510e2f8dea50de2fa65772f1077e828a2c799ea120de84a8d5a4f4a327a12b2baea2d4248d1d2848e95d2c3179e9e5322727d2565260f1d135899464d50ead10223c870ba8b388a32568b3e8a11644d62ab4934ae9ca7d3ccf56acf)
(br 147
(k 8 11 0x20b1f09f1bc56a3e3f4b0bb978a327a792555e2124a8894f532a367c8c2966b4b92a1ad4611e579414ed2d8e282874bcae9e51f5dbcc5789ba8c25546ad67937478438de7b0f28f8f90d575090792be1b250508e28756ad6b21131d0d33e93b390f65789969c960b0b13e6795e1bcaf2863d9e69f16a8f04faeccf8bcf4f234c36941495593c93ac70798b9191e64aaf4a84aabc9d13a49855b4d1eb50af23e7b23d8e0de7d5da660b2b1413c88f4e88f33d460f71f0f62549951b3c848754c95d4d4ab5aa3da713)
(br 138
(k 7 11 0xa79e92344d471911e3cd234b8875da24728da4f427f3d91a56bb3c8ae9ca7d1b60a990a08f27d7e87928caf2564acf2bb9ea9444c4da26cf5195e11751916cf6992307d4d9171315e175172b63a844ad9e48d2e19f2344d4620a4f4f32b5791f48c4ca7e1bccf4589f3ccad7647c4dc8c4dc4c2048b3390544d1f2b13fa5887a9867a2c8f95c1da6b5)
(k 8 12 0x8b979472323e2bb231332551a0b0b0b5265a612b3ea658f130958f8c72bcbb95a160995d89ea652e791124ca8cae92e9591cfc4be3a4bd4b2ee562ec5da9e3e25428c794c8cf4ad7457d0646216a312aaf25e5052a0ee8151af45051252e56c727a1e4a321e964d52ad31124c9414f54abb8bbf44d53b8b897264958f852e6b170bd3091d4b8a52b4bd5dcbde60872568b1f05ecdd471d0e65d879256ba11e3795ee5a5c961652c3992e5d85d9bccf2be967903a9769b1ce5e2d4ad6795ea30733792e4bc3992f1f638a0a32bd57a564652e2709))))
(br 86
(k 8 12 0x1572bc89bdd271ca970de45c0c5a92b40ca912595ad5ee277032329696b0b51b3c51a8a116bd9a92a1331372883a4ea32564a1ee4aa7ca92067b92a995ab4c16b2d898969d5462d5ee2273509ac4e5ab52552e07d96ad55206151a949509551c943e8ea8e89592ad64ec90f73956e9d2122552e44d3f458e512b2511f3d91eb569892bdc38ad59eab25689821d2f72aec4595ec94c85d9a7454d434cea34c871a6a39a92afd8b89ac8c44e5a47d761d49528caf64d0c9a8c949e26326065dcbe1222c5e9922970b3ad0e4aabc33c85a46c930885b264ea30a197aee4b0d)
(br 94
(br 71
(k 7 13 0x41c83c4c7ea0e9520e1cb391361bd171520f4b8993908ea4b071cedf4b85a8c22a957982056b159594b85abc3f63e116fd12b258585bd165ace626d31e689a5625c85a8cfa25d861e73d12b2b5ac9c4394620e911152e90e89a0883c4c45a0e4da8ca220f1325472916a38c8799367108b8aa3b075ac0c97889a2ca745e722d481a4f352065aa971d7988bcadfa0afb0cae4af7)
(k 8 14 0x12515f151031c67a40e3a9d2161c4770ea89869025589715f3708b25c91abd1248c344ba4e8190325cba9d97825d3b231024e9572b7b855a5caf13a55d052afd04d481ad4e26b0715a88b224719abdc3ac37c9d0325e6a5d02ea5c8cc0c5ac9e6a954e82d4954bc7c7b92a9f55bcc48e7e2764e25c4b54a72a765e097c247d8aa5c8b89892aac72a75eeb713691a06758954961a49d034e87d21275a2616a92bac9b9ba0492a0689c349d10321292bad024950325b132561a0d2951c53a6f9788ba4b0d0de5aa753e2047ea545a923539c44ee2e204929fb3b1029b91892c1dd649617371fa92c355ea3))
(br 90
(br 131
(k 6 11 0x1251398a93952e4a8f0af619a648d036789fa571515e75c950212a33cd33e953368eb10367a2cd32ec54579a675c951f3d15e69a124fdd62642ea3c819d669a068b1d11d75a0640da69d)
(k 8 14 0x25a49d1e49d3ad31239eb3c174206272d1031d64844d033d678e51034090339c5472a9226cb41de0675a563dceb9bc7495a75332f0e24f52a1ee759dc579ee5d8f76792f414f73892b2b408939a67bb3d5633c48e7a3acee8151864bac85a3ed30af93879255d6698a2956d37bcad1f25206858872547ba1a3e254a39b828c97b0a572d0af27da6455036792b5dcf49526e7d4084cb4c81a56254f6cf55895abc579461373f47cf6d34e88e8cf96bdd2742c61bac9b93d67c0c2555e30dd64f51d81cac89896c4d1f2c3277293749e06475254f51324f0595b4d1f110972765e256eb8f89d5793d256af23e95bac9ea572740d1e4ac4b95eb69d73d24e8a9612268fd24579ef2b96a3d9205f2ecf576f3))
(br 78
(k 8 12 0xeafd2468fb949389ea7f110df39959418fc141554ccbc4cc461a42d132bf2b2572f096a66571182824f2b48d6f414244e646979059394125e9cc1656997292742493d045794193a2484a6ca0847bdd2f8bcadfac710349c999789588814b40cd72f95d144d92f1e6573525e8fa4e918c7223030de5791f2795a55fa11f91bf45794b3dceb8fc4489a4644879959278ccbdca3ac758eb4ae4eb724e57895bae5e49e3f1141e0ac3)
(br 82
(k 8 12 0x11522a8f1ca4e62a4564ac70af958eb1165d1b51e2bd033948f1178aa4aa367854d32828f328e4a815dcf444d0b6790b47c735d888a5f1311182cad8e16e4c92f13689a56b73eb1e828486791e919e6c720b2b3e64b2d14622ea9a8d022ce8b2bc92a2e9fa4ea385883c5cab81885a8d0325745093c2d467ba3d920bb2b25e4392f45d46815d88acbc455131722f0312a504ee1766f33c3dc7caf44892b3d1f4dc8c928fa33c8f1431f0f679a591749c2cc95464c52524a93d052b0b23e5048fd2d2a1768f9cc92a6c35abe5e15e1b51f177bcad8efd)
(k 8 11 0x13685a56c71fa4c8a392c34434c74c9b413d5da64b73f45d9472586892a5e8724cfd21647d361e6569912f95add8e7d1867e8c38684cb0ccf1464bc97aec28e5acf4c92f47d6f0d06f67a3cfaa905191f2744483956479074452567cf60a14e84b246798e31c2aa8c8b64a64455276387934c8b24e4da8d932515e3ae0a256790f245c0d9311868ab33caa89acae82c71164b95e24ca2927a097497a3f3563a85fa95)))))))
(br 123
(br 105
(k 7 10 0x67c1c5588fc8c54a4e9ccad6e9d05bcae2e9a92afd11e22d0945e8a9a8a2c744259f350cf9ac8c6793f177e89596e8f26a4aaae4aad12a2ad0945e6a23c27cb723d224aaae4abd19e1f53e07ba5a069f4e87b5595311d89a06cf4788eb3e0e4ac95b3c93a5626c8791aae4ab5)
(br 103
(k 8 13 0x254a511722f2b47ab46694b05125668c345c7ca2f258d82272d4ca4ae524acd63a849a895c5e0a46c31e4645e36a57e92308fa593d8d8a2ab65717095a3d4b0966b2430c2a6572566861c1488b341b60a66c9491bf52a1fb094954a26b0911d95a472556aacab8f625b2524b079587b11da5c0c5164a8388ec1c3e68eaca5e4768b25a591d41c474cd2dc966f2b47852e267b04792ca595c955627a23d9b054b424d5a4b51d4c92d4bd2547d2c2b49924a8fa591d918e53e66f5723a96a4a33447c9d562231905b47ab48ec1e967b1324151d23b47558a925ecd9b823e3b1722ea3a3b25a5cae36b5)
(br 99
(k 7 12 0x12f52a6e0871cc8ba9a964622695a468fa9495558919cc9ad2ca964bf4ae87b529072a455ce53a2a6991433919255aa6360c9979ecab14ab795c1417d3248ce630d06558ab1417e9564cc8c9787d8d8fd09b3ac955d91add42e512a246fd0779294af3509251255bc7d561e64792f48cf6a52229564848936b741c24b3f4bd6f2b23e578c947c6e0acd)
(k 8 13 0xff2555af425aa0c955651592cd0998284451b4f95611f417989797cb45791e23d1b4f9571d5a84f8712065e205e6b50f39b8b58db24529ca9291b4f81fe4af38faad7a1260b6b54f92555ab452d6a46d5604096d3eb597a3c55992504a71572582adc5168226e8126e28682ab9294125c40a7c4952d97a3a24a7da0a3d6af366bac72a46394bd758255255089564b347eaf48383f93f37798af3dad50209f292af66a843352ac90af27c993c91f0774cabc4ca7c9226f3d4b52515e7b12abd40ad63612a72a5c4d5faa1132134839e4f65b92f41dd627c72adca18dc144d53d798bd40d3e2649a87b9e9c44f5073dc9d5e1d64da26f341d2eb54e82264abd39438a4ab53f43f45e9194a8bd5ad675abce4e2645a933378da7c2d532494cd24a969199aad5e64d4957ec7d56c3))))
(br 117
(k 8 11 0x1a65a99a8f1a6336331116a5ebcc4b95a22ab53c8c9394b5434bd192ad4390d2f4d34aabc6995a5289eb4dca28289aacd33257a22ac311d92aac5495a618a992b259a264a51869d0a746d258e8c3afb360a2f4e52843e93a13af929261a5ca49bd9b0504591ea9669154957ac997adc4951d13e5789347cf56a09347ad48d88f1be4e9d828af21c9595a13b0572adda623c4551ea5047aa64aad11d27f3d4089f8d856c942b86d49cf497c751eb56489d25e2be968124a2756ed324a8a85ac552540b257a13f0504091f3f8289f06f9fa3d93250958c89f23d9227c9d14e8f82b0c4094e438a73788115b1b4f82ba3af311d8f87953a7c4b92ac347ad59b07)
(br 121
(br 99
(k 8 11 0x27eab25e61a84186a12ae6a27eab4aa74969f25592f6487f4dc85cfc9583fcdd4b85a849392d496160972b97b25faa50f24e92a0954bd2e9d8c87f12a1fd3b270a0c4d3a529250bf414acfd5644c4ec9c8daba4e851c9e3a2828926a3ccadfb3708b9790349cf241d2a51c8c9391549e5e57c6542d517624489113159683fcdc294912564a4ae833f5592d11d6aa4b3727e30e2a529aa8913f559262bdaa4bcd552cac9298642d4b07509454552525ea0986225070bb2b92a844b6122264aa512b8a92b27f0792a5592cd)
(k 8 12 0x3351914b8193744636b5206a70b533447c8b4bb56070709ec6c8f2756a24e9d13d8a93d11f4b93ad5aa46c4f56ad5438a5a3c9d27b1b11549d1b5e9276ac652a2844792b8d895a85aab523647b259aaf0a75a85eb245044fd2cad24b198bad51e0c966abe362b5190711239e9f449e968ca7e2eb56aaec4959246c3fc9c9711649c9fc552f13192a35e91512593aac8d8ab1531b3483aab43eaa68261b259ab7))
(br 105
(br 131
(k 7 14 0x1fc639bc5a93d6a8d55e84ca74c7355ca7eabc354bd378bd57843af48992a43a7ad57ec5c0de9d829aa11f255e86382ea55134151e4155e9921c898d523d0ebd7287f1928f132649bcaf24a877ec2c48d3f458274fe6b1ab1313b059589fcf5130a39cd3b058dadc49493cf5aa4756a415314e4284db4d073919f22d4996acf4264a2ab251c9616ad7284752322a9e9e5aa9925464ab5facf)
(k 8 11 0xfd3553f1712345dfa48d176ab1c6a90e4545091722d3ad589adc265ca27a8ec6d6a15647c4c8ba555a27cad11b1ec875aa844f4f2439354f43cd2c8ed5626991168ba55aacf0957e9594151f45d5e12afd093abc93a5a95cfd1f4cb948b8ab27e57a1d4247c6f2848ea4a79029d751d93a57054cb558e3f411e51c955228451a272d4cb944b6364b62211f2b92ad40fb3910f0349d421253e9fb5948d32d512711f37729396a83acdd462720bb2792ad5174aab59f0b))
(br 103
(k 8 14 0x1cb4b48c20b2b48daaaf07fa5a4616ad59d91d1fc57ad4c91ca57c1657270793969626e4641656c705352a72aa4a5378d54149d845cf6324f4d591a0ae5509176481f6972522623d25a5c740fa8f8ec14569272a473415239eb956b1b08dc955a0798da85aa6691b0564ba57ab697255a8b53341233966c9e0a2b4958479325d56ad65a15a398cf2714a4ab1c1474519a51c955a2132d19a52e2f2552b25fa176ad4143f98e9f8a52b64eab1232d72d4c91b8485d9bc438871d5465dc8e4aa10a56a937356ba2568f28c999689525e9fa1c1fc7328e8aaecdc4fd57aec8c578939ece6174711b47343d2c1446d43913175332d56ad5cb0b14a5699a46d2a508a110e51ab63241cae9072471b23241e46d59e8d51aa7112a6107b3987343d2c6ac8d5ae55a814f3544a0ea528a9aab59303)
(k 6 11 0x3342829d558a0a7542d50954e84ad04a0cdc539871f5593712b2b41c41cde539078b9fc61c7c4ac95c2cde0ee95a0e6f29c3bb0e472f509151418aa848f8a72647d97a9592fd)))))))
(br 83
(br 117
(br 94
(k 7 12 0x1e71f1e6ff10d3feaa47cff8aa342759a899ee1f3237f85050ead3ce3eab09ec767e4f9257ba0e41cf38f891cf53513616f539ea0f157fad454cab3d8ff2ace549492c355a2a6c3838f72865ab35135bc3c47c47d419aa3a4261b435684dcff359133ec548ed0d6e1ef1f2263de6f1d455e609ed4dff1513f9bc760e43c8fa7e2b4a357cdc51c348f91f7baae4ae7)
(br 102
(k 7 11 0xf928a8eab423e572509f3fe564f54581c441fe86a07114faec40d4623e87cae224150383b0c8689b8ca4791d4ebe44ec349faa60a474f9434919fe89a2d5619e8b1fe81a7c4750a4551d3cbe445aa56ab7)
(k 8 13 0x89a145150d95c144955286ab487a5613aa315a4ecf44ec160ee5047c95ce23cf34685bcdc8fa7e8104aa4c2eade568f549257c8932ac88a4a8fb9c8290593a1eb772856a543dd1f5327479d148889579c7d3eb520a20a7d508e5528549cad356923103131cb1920a40ce59e8ab2148b8eadc73895b94fa8ec443952b3e4fa26ea98ec947289f09f399fee53891113547c4d1f1454de871d11f4791d9bc9552ad5ab3c49c87a273f4ae2221f030fa9f4154a1ce87a0446be487a3e11eb79f9fea92660fa73a193d819e69f5a8f909aa1e1e47dcf0d21e43cff5a9cea9568a1c151f1118fb9c222e741656ff72aec86892cdd074ac47ce788c352a0b79b9f48d435ca23f11107257115490f49d074fc149592713587cac4fa571f88b953ac3)))
(br 105
(br 131
(k 8 14 0xa2a7a4dd3f8e84eb9c8d4a88ea060654888b9c439aa46c5dcab51e667b1c2b4414e528a756e089add1e5126648c91a66f34689d3550e4997c39696cf5aa2c6188d1aa870f99b9aa935a83f52a3553ac31facf63a6c6a95a11d409cab529a7ea569639423d16409cab51452a55a4e89d7288b2a4813956a33caf6a9ac4dc8f2e8e74091a4559235586959e87ea3b3731c8ea2ad58985a9aab77b833d455aa0419e5b9c56a64a3cc708d28a815ab541f51f8b9ce11ef9618d523f455ba760b2b)
(br 121
(k 7 10 0x1031ab232467c89f31e2b270d531e2a21c9f1155a97d162d443b55771722e0f755b558e7ccdc274204b0a7e2a7cad4f22b463b54fd08d5a98f154a8fd35409f9bc75f2b57bcac569aa4adfa8a864bf4d52d5ef1f)
(k 8 13 0x9d1ce56c36a92b256c37ea542750d5b93b6aa3e2745bc343e87d5a85bd353ad595c144d46196e30c8b2ed41ab87d27672f96a85d96e61cc44a98f1521a63c8c63b3dfb1308f678c333e225b91715ac925691a2e8fb0c262c348d3a30d2ac708545626b733dfb0311711e67c4d6a44d5a1930d394b50c928e6291887a559ead928e527451a26ad12b478a9206460af95a3ca38a89e95b4b226ab15647cad9eb588895a5491a7443aec23c9e91e51c362a4e8a356b25fa22b2b08bab88151c5c8981f60b2b2731367b944ae0abb6a89fcad2328c455338f8b5276570522a869ab135bb9c639234ac95be56e24ab75688ec8c47a4623df3255a93513eb730c91b1dfa1128b042a4e8995a7c29a9ecad3af91f2c312b4fa461f5257cad44d89d55b1daaf7)))
(br 121
(k 8 13 0x7ea048aaa48ba564ae2a475174ad3a45491bdc83a55aa22a8ec0c8ea3ef755af45a81fd6a4ec9c55c4c7fa8c649ce4ad56f75eadc22f1527445d038a92a4eb9c4aaadfa25c3de6e4d53ae70974a91f7baad7a1274e8bd3e5eeab15e45d3a2bca5a5d7b196ab0c648f92bea5c556a22ec913d0cafd73a94ad097a3f0327a32c5e2a7cad68a2f4e747d5613d5ac5c5596a1aca344e2abd7f848d137f89716a46c8d138f89acbd1f73af44f6464652e2949748d6a2f4a51aca311f15f4352a1dcf17089c5c8ac7e46f96aaec3e93a08a974953de56a108cc9d3a07f93a76262471d7baadaa14abb08b2ee46a109d938509fc9f9baac48e6a4bd4ac97e85793b4b44c45832c4d76226bb52e329713a4266e7f94f3fe263e49ba47677baac057458f72f9a884a54849fa93cbe4a20489a245592584916958ab257ac7)
(br 115
(br 93
(k 8 14 0x1119e94697c55fe15e10e4fa24408e643a7aa56ac5e8612f415aae51ca6aa351d22e72bf44b9f2112d543af45e9f24bdcaad8fccc5a89eadd7a25ebd7f88d09b979fa50d46bd26a92ab61a21e459330d03895f2f3596350d46bd6ac8c13315978b58892f7e897b948bbf45ac768616a7295b1123b435591150c214e5b4a463f4998a969a1cbe1b030bd8a87ed14ff356a23fe7e514d5434ff458d5222ff1330d7286aabcff222919ff3f0af8a915728e51cb0d8190d3fe7f2f3584756eb516e4cb94f24347b11172a6472adc728639fb560b2b)
(k 8 12 0x5196e4550d6483dd316aa2aa312e9c82153987a2c45c55aaab5ec4c958728593967a8ec1d1641cad20e89a22e54754623b11558255470d13a4756ab76491510d45c4c8ebdc41e7616b2f4da8c23a97a196e4551d7eaad7b0312b868c98195221aa98284bd474b0ff2b086cbcf6436568d7290f256af3dc88b9457857c961e1ca99446070d24641e0622aaf95bf52a40c22e8187b95a564612b0383bf48393321f2b7cc14e54e8af41c408f7468554e3234e8959fcaf25d2afd0a791597c0d364c489c548693b23a5a8d7ac3))
(k 8 16 0x3950d14a5e83dd3d2b66c44a324648d464ac52c8d9a2660ad55d8bb445071ca33464af62aa3176d5898bd33426d2f45c4e92b26c7b4ab0e1e14a9313ac31771713e61844af4a5274f72f6492747c254cda1915294cf475586f0f214a4e936a0a9f2f649ec1e4a34e8792852ac304ad9e1e8faae46fd81b1c498bd336061fb131aa1fb1f3dc8d564646a98f5f2a663c3c5e8bd2c289a75ca8183951232a743ca558e274c723ee54c848e2e9a9ca9d246c77e843dca639ec9709ea357a1ed8f236ad2c2f5021cb034e90f07d91c158e31d236aa6c39487a46bd88898c4d237e94f47c4d5f31318f236aaad86f712b6186193955c3c728e54fdfea31863253655b1e264650f1ca66b0c2859ac70ad8698e45b2441c2973d83a228b2228ca8c26a30d2d1ead72ad47296e2b6222b52314ac97eaae06cf)))))
(br 103
(br 90
(br 71
(k 8 13 0x4d473a7202dd2d331d9e94b354e79a9b43ac8ec0cd330864bacd31ee9ec0cda256f72568fbac519ee43c0e6a9f1d669a061d669c94c29509bbaca392875cde3a2368fbad0b96836c4c24e364dd4b759ef252963ae6f1d11b47dd685cb532f91d6698d6898eb7b92a2ecd324c8718c6d509031435162249bac4a9132268721675a067336d2c47dd64be1621c7789cb41cdd737226d34cb9423b633248716e961ef2b73a6e25a7fc4c7289bd5cff96c2c44c92a3b07a587d55e6f1b5191342c8991385d2d7644c4d64e24a879f92b47d13729ef4b09ac4d1f28b1172b9c72a6a42e4a24e3b377589520ea31378ebdc4ed1196a6a8ec4da6a9)
(k 7 12 0x34c7c8a372c2c18dcaeb0af7f895699763244d454c74cd75cdd2610af712acd5584fb344fbdc7f86755a55072b0d625d763949f13254aed0e27d9a1cd35494d30d392aad2b1f13d494d5b59ce394a93dc9569892a54a91fe8db9547071264b424d524ddf31d08d5188749b96364b42847151976e57f91d0ef353e4951434cb95561266d0ab2ed32f9099559461328749b95ab13))
(k 8 14 0x14251c2c92889b4c75be44399b033b82aceeeb0e24cb4dca20e899eed354adc47dce8b92545d0f12f86b9c86913559aa47c0cda24e739ac8744c978978990e4bc8773d3c438ab7588773c94358d389c5c4be5612f2f8f98dca25ce72128bc4c9190945e061ab2f739ac396324361e73a1c4361ecd3b87711b22eff91a850f0e545e26d3136e754aec89a161fb136988ea6a86a4c3de6aab0f73355677818a2c0c42d1b519a717434758ab81cd4334a3859a675c953e0a334e1b17127699d7254a886b4c8e89544d36759a69910723642a3d4669c5c23c9ba3e47cfc8d91f2b75c9552c9))
(br 105
(br 137
(k 7 9 0x2ac55af45a992858bd43441d6ae57fa3c729073f50d6488f91eab41c8b99285bfd7a970ff4d8e547881a6daa262e55589aa3d074359212eff116ab28298a3c72c1c3f91e40d3651b557ae70a911d3fcd6bd1170db288eaa56a22cbd435aab7)
(br 123
(k 7 11 0x254559074786d1dc36a3dab030ff4dd1ea911e3565626c889fe7b8f89aa3f1109dcde6a8bc96620c33513579cadd69f1078e88fa569f7eb248393b11f2b4f82d51f1d49552b71373fc929fe4752b27f236a9f53612e5bb560e1aa9727c4f9fe6aa6c4b936214ee84a4aab8f8d511d95a2c4dd1f4b9353551283c2495a9a4667e83c951ebd)
(k 8 13 0x1e6b745c2dc45dca25daabd9bbfc819ca324715e90316ee52f66e1565b9fc2d5d68f2be56e70e781952246e71fe54cd58b84313a6f91addca46c8f3fc479fee50af93a0649d334bb557b071fa5793e21a9f0eb39e1aaf958ff2469892586b9d3612e694793342517434a0a2e39cc33522e46bf44f95f258f8fd3fc5792ed523e0e23d1f13f1b0992355f0715e3ad3e23c8faadcf255a84f9cf25435929506a8c986c8dce3947faa49f10d739fe8bb2425e2e7386a9f50945dfebd9b847992a915246b947f8e52172547af60ea3)))
(br 93
(k 7 10 0xa943a2666c7c4399a8b8f945e262f496be63eb709ac652d5ebfc84a1a21f0d57886c4c5595272a3c2a4e547cbc92a1b0f5b8234b54399b1f7fbac4b4e5918e512397c0daa10e51a5f2325f03868a31234be1e871ca81b56864349f95e445fe1ab03979ae563543197a3b896af431b95fe266bd395aa6b0838b92f0cb4310d3965eff1cad53193f24b435152f2acd53ba1e3ee7)
(k 8 13 0x8b265392a4614648f9ca86a34a1123465fe212639ba0e18e3e43d1f8691e972d492a6a46c50d1f52bfd7a1ef3510f2554b243550d23d4612d848d6ff25a91a5692c35d628c49d1ed57983ce3e89a5c7f226a311f758f37b9472511f7591311f4347d2e23c8f91e972267f4486323f3f40d2243451d0c3fc4c75c7cc3091ee3cd0d23e268b558a3146a11d66b1528f43592e7095a2c9b045b5656f78190d21a5592d43516bd11622e06d58992540c4b5eea91164b84de7e9722d1b8992d324e70854963e22d1eab7baf4a08c922e064f9173244fd2eb5548ab2d5f2cd79897a267bc752540c1ae5e7ba2641c97cae4aa919226ee70856492f2f21cf74d892b9c92b260e324ab43626bd02151e8b558a2a1525116a2c0c23e8a92aa5923244593e47c0cf90eaa95ab35d6b7))))))
(br 89
(br 131
(br 117
(br 146
(br 115
(k 7 13 0x55d4b95aa6272813c67eb50f19fb549791e0f34b6ab946a8829cac13252a5285d27e7d1826d25664a04508f13ed24e51266193e11e5d64a556b3d2924e54b40850d15ca12fa29cc0f28960d2dab1d1ab0d28a1aa9f21c5a864a8c9530a3e962bc3069272a3e7212ac978ab43964215a9b2568a0d6af1aa9f057a24c2254f2205466f19272a1e9614a65146819c833a6c40a8c6ac7c9f0a31c5026aabe2abd)
(br 105
(k 7 12 0x9e8fac911e6ab946aaf410eb52b4bd0bd43b555f17072a64a547872a1a8f3784e55ebd17ae543c2c52e2e2f482d24e5a38a12b456a96a62b4e522472a1c8b14a6f0f72855a529e27f10e284fe2a516d59f8e50ad8ecfd534792b11945d4c6a9bc728f756a3e5eb7)
(br 100
(k 8 11 0x519526f26e3952937cbc549424dd5a7f12a5a99a4fc3ea328299a6f8d89fad44ab343e917147474abb476845242553f8711652aad78a7c548871da5eca454a425e9cb3732852d1538ad4bd4084990e525214fab5e2af2923e94a524a956846c37cfddb7515376c552a12f2e9c4a590252e92549f4a4952ad0de13e6712b939bcfa568338e72f30d0b2ea556a4fc8d8f36f16e7f13b78a971f6681f682f32969bcbc8e92f12b3776c2dca8f)
(k 8 13 0x6a89f56b04cd0ad394fe0af9bbb42be6ed56188710e4fc659aa11522bc9f1bc8f4a81bd861bd3e0de9f86a558224ea104f9b5124f46d4ab045785b9d4de41aa5aa21c48adc3554e6f10637a3c23d2251d429f66c143ce7e7291f1bd4e24ca594b4aaf48292a8ab0c4f4bd8aa96d5578811bc728fa56a1c42cfa1d49556a4c7990252b344c895a0cf34ab0d1e15a4fd864f5aa0de8f3559b190a39be3649daa66c14669022b43c89540b351e0713caf4cd6ad2d3eb50509fd5a2a44f54254b5427e7ab56186f1aaf315a1ab3f79a1cc303c9fc1e4fe61cfd221fd5ab72560ad2c942f39fa2e9d953151a5c5d4e4ee3e07907d166227f9fd2c6f0f283a3a7d9af1))))
(br 134
(k 8 13 0x3fc752b29c50837a754ee52b44f95256869a6e7f508972b6122a54ed51094fa165162e1bc9f0958b88927495539db4b11e3786f53c9e0a1ab172dda6c103796f4b45494a5e2e2165b8951c53eed22a27c38ab68b177888acec9f474789aa4f62a13e7112e45ab68b1709f6a91f56c25cebd082a456e41482adcd54f84f8ad27e8b1906fa48752466e95c142b68af18bb344f55e2bc66a9c5ba449f19a274954f922972428a99a9ba4e838c89d2f4cd788419473aac5212f44c91e957384f9bc13a6f8e91b48cdc474de19a91478a72453f2709f509457390627b5f37cae0ac3)
(br 140
(br 102
(k 7 10 0x21687186325dab716e1ef494852f2f0a4b0c3567aa2c5d2e1aac353c7c4e4c98b8972949d5b844c754e6f2920f237a9d6e0a782ce49c84a94b3f64cf447e925392b458b89fa3f4911541522a71224193f64a55868f0de76a3e30ced4186491f88a3cc30a54463e23cd59ec5c9788347bb52a0b53e89d9bd2a8f1124ab554e9f)
(k 8 13 0x4ea135551412f2ed258664865274898c13ca3d260cac90f738b0cd329d02b51925ac546483267b1718247b0d2a21c9330c9f29a1026b24e7ac90c327c93478d340c756a243551831d4ec147884aad67212ab516af19f9391374896b3f15a5ad244bd1f4b93e45c48cfd1e9564bb442d0e4bca75b8ad0b73ea9c9e95a4f88f49ad58212241a6e7d0719ea3b0911e4bd3b9ea3ab516e27e3625e9ba441d65e9547bb592e50de27ae54389d0937286f29c4aabde629d3f3d09ea054e29c5a8f28f2bd262253f1d6084b87d4fad424e7a4194ea104bbce7a95105a489f20ca79084ba7c25e4ef34aa758627e93097c24e36f12e38a7c4dca11c53ae514269897c252e4fd2f45ab4728e54ea9d6ed5))
(br 86
(k 7 11 0x50445daaf113d5a8cd39cd3a289f3b5e24f4b56ac4413f495a825d2b3d6484bd6ed3728d32d5556ac2434c25e90adda69d121a09da4861337aa8e708b5e93211732d256ed3a283fadce712e1427f23d6ed36a8799ce9908f7b841a3e2693083324cda4a7d6b1d)
(br 80
(k 8 13 0x5ac740ff1d5bb9445e0a4544cc7446e7a8ec25ca23a8acdc4aa0a98c6c4aa2b2976b24524e21bcaf9ba2a27a9515e37a760a45412e6f9badc1be6e78a0a7176b0c1fde645ca7378ed13d8bc54a4c150e454829c5864fb3430e7a2368bcf60a0f38b89f106af1162055ea7959cb3d8a8a59a673a9d291861ca7f5bd04948c32dd13a0d5419a978ff6334d1b8b85baa44fb367e72cc41fc44cfe6f0d33f92f17152398fea75b9374bc4fcdf056186f30c135029f66d263ad5)
(k 8 13 0x21260b945063a0f2bd8ab54455aa72b4c45ccd11b8baf62a72b247699a6abc40dec34e94a17427e929d0ba41aa5aa72c14768bd8a8c9728c11325bb4c66932f16a89eb546a9cb111ce3dd8611ec930c4bb54de354a5a068f498d54fc745398647d0e499172f471354de24d1e46c53a36d54fc556a22abd334ed192e522a097a2d7b15739e2d544cc47688bb34e5908e53b6120d527587218283793ef108b22ecd78b54e50c90e2b509f8bbc57a09f23e2e61b259b150cd7887113e3f91e28d538d9cb1564bb66245c72a2ae72720e2ed8492f39cc327e2a18247a7ce788ad454e2a33586237158b88f1c45191e38c561219b3f23e478e30976b246680e31f4fc456a17a4ad3f1176bc439c455929f5a9da272c111b4fb262e46c4f8dec113ed511549d268f61c167a95))))))
(br 105
(br 133
(k 8 14 0x47482a3b492b48aa3a15acf7ecc47e88f1314e51ee721d7a4bd39678a123a272957ecc47eab5320c94b9bca3a7272a1c4566e3f66241672e721a8ea2a4565e47478bf515989053e4294c94793ae59cb3cfb4f1fa455193e87eb9542414e510e4a53137bf52a11e5791337bf55b410952b5152569cc142559256c35e229419ea51be72950ea3794aad25664c35fb17105395f223ccf233057bad42d44ab942d4e54799e7d1ab0d14a4bc6aa1d5ebd7c87f31c21d6a569274457a52a3c5a94a4ad2156b3dee2845890e4159e9514b48c5192a6f67ab44790e57af44887d5089c94b97b9532c90bd525922be5618e47964a492a739ca95fb25)
(br 141
(k 7 10 0x24a7e90d2dea3c95f2af02b5122b4569ad2a6f0bd9c9928757c5c24a7f4890532411e489fe4aad7892b32489ab5fa26ea79f447d23092641fc3fdbdf32572adc4c9424f4959183e93945d2a324a592c14d57888ea7a98a4ae523a15392a967ac927a58a2e949498e93d64ab5fa474951fa8e9cb311ca284b58e8e512ab53e9fb25435f2cf)
(br 149
(k 8 12 0x38a4a3f4f94952aaf04abf4f125a9c7e84ea1af123e3f84a92cdefd538448fd096f14a9bd5f171451bd4b5784d9bc8f2be8e12a5aa6e3e25f131ccaf162608fd117153c4af6a92d4ee70fe0fea5448734c87f29d3a1fca714729c56bde5e7314a4e94b4fdaa56c4d1626453a742754f3f06f53cbc4c8a12650653c7c96b722a395054e853b94b5b547c9aab5a684c9ca4e9aaa18e8939e249d174ac1473ad43e921456d684b94938b5818952c491a65e2d59e85abdcd53955a1aa56c244a9aaa786823dca2a5aa2656af908f4a55a11e992956af707d5293d095b1a4e7d6abc64acf)
(br 165
(br 61
(k 8 12 0x14149d130ff250e5a0872a46122849154e4b1f18e44c951ef253f92509192adc8ea1a7292a3f44c92ae592b1e3e3c478c955f231259f88ea7e6f24aaf358b523aa0a0b490c9394f248c94394de958fb9c3a97a1d55a7296a0f75e95a11ef75ac741f63afd0872bcd62be3ee5a487f19272a4e8f1fa72b1d2a1caf9153478c986839b958efd3de4b2f0e593a4a27ab527325829253962216e9d355092a67cc963a394b52b4425ca3263a2b5fb490fd4c96a9516a7e8fd4855a192fd72c965ecf)
(br 77
(k 7 11 0x2b52afd39478abc649ca2f50d3f4c997a1c4b8409326b57897a3a0eaa39295d1e23a92cfca4a4b2f23a435ca435921e286a4a7d5691d246e56a9acde23c3c91d41692394ad4a8649ca79929be3ee723a2730547491a3ae53e4fa4546ac7497a461be3afd4c8ad356123f43f592a507d7cb9472b547eab64acf)
(k 8 13 0xc921a6ab942647ca763a569ca1e3052f4fd1930d21ae543c8c578c92b5e21fc2558e474ad3252e6f192877ec5c142fd1fa9d2f672354285fa1f5ee9d8e9920e68693afd1253fbc55a4fd2f1064bcfb1f72adc20464a5491538259f51310d3549639c7d2e07d4b9123952a4b0d59ec4cde2444b9bd0e4f4ad4351d0e6869e26ac955ee70e21cf05529393251d5a92513210f533e64a4e62e957e84892a5b891cf5254c9ccc7728f93f51d11d1f54244891cf53229d254ab95aa1fa733555acf2be12256c951d9f8396628f4fdce4f44a8f156ce478a8f252423f4f1929fe2e51c495cb6f0912b56e2450e7f91851cad394de1d4912b4e55b9cc51d6e7b8b75392c4aa1a4889292a53b550d72a1e5e4643f5ca8ed247e9423951d8cce44743552ae591cf43563a1cc8712b2372cc43c54a5a9aa3563a22e957e8fd72c959e8b)))
(k 8 12 0x19f2723a569ca1ca992d45096aaa9f4e2454324a13ec352b2f1ce67893a752997c4ca3a629e9294767e2b40e671569496ac748ab944895a4f545525cb0d978e71158e8fd9c9cb2f1299e86f23e8e40cfd3951597dae264949c9e27f086c25f27e9ef2f1fa5aa12cf91a2c869925a5092d4f616b2f7396f5acf92064e44e9aa56ca449515949ab2f3794747b9c3f6728aa12456d6cf898cf103424b5a2a72711ca579033f9ee67a549c83fa72f9b79ef251ce7b87e9cc8e9ca86c0e122defd3dca93c42b4bd2555f3992dee469b)))))
(br 115
(br 129
(br 103
(k 7 12 0x3c4d523a949154344e88aa54e627d2e5e7b115339158b8728e538a7447ab4d58489523a8f5a8ad3947e95a9112ab53589d23a991ca4ea9c8a8c98ead413ce54e96a435295689d6ac24f73b09d5a886a75872b252106a59e84652a9d13b41cf5aa2329d2333d728b52329d23252542d58e93122a94a55fa27495a76832764ed2f4e92a752569db961a8b)
(k 8 17 0x8f56ad44793e4ac5424d5a253154abf48aa320de4f9ae6ee5056ad63a252ad7e9091324ed4e06f94cee12950a7424994a895518990f6a74265ee586b248e891155979d61a256fd08fa384f23d2225d930d4a8c11e647cf406f4ec4d431d5ab0c8e8951297e9ca653c4113255164b96a3c92ca38a81e4fb15475ca8f989131379d8c394c5423e26e58c822d3b8c89d4dd124ad2a57047cec9612a519bc30ce24a99d362527893c4a95a6f1154ad064a4f15be264aa3d17470e52b43954b519176f3793e6b09527cd63d88339516a79e8a31e48b1164bb0c4a6c256c2451916a786af44d9131cc973e91327f1923a89ab5161170d2949d2b6121bcb50d626c6b4aa5c4a86f358379c51323295a3a2d7a0de6b23a8b1119ea544793e11f3b45c6582d5))
(br 87
(k 8 13 0xbd538fd67833d16951fb639d878a122564acf4d8868c92b64af1a5c8c2f4ad848295164acf642485ca4eca5a773d8a822edebd3563a354f14ec23c408f24ab557b4b92bcc485ca2f62a78882bf4729ab1d0d61ab156783dad4a53554f3d5083c4d73d568bd053af62b171e25eb0e1a21a5ec84415266a9e33f15a6086b1e57a3c450b54ad67d2e4a0d59ea4a86c8454bf424b3d4359ef113b0baa11e28b9e91786849cfd4b92c552b2b0569ca64c3472c96b2465254364222aa341486c844857a959f91d43472c96970b)
(k 8 12 0xa7087858bd10ed57984e92b2b6193c484569ab1d12b150d55ec95e61fa95859bc394d52127293d2f62a957982b50e649c45e992415153f479af516958590d0fa4e882cf4988e591bf52a246fd56b04395154495a4a90b86af498a464544ac85e6d5a5a5c44d2323ccf4d8c923a86a72788f38aaf4cf24b3f9d8952744f90ead15a7ea1ac911d478789be4612b1511547c95e6bd15a8e9ca4e8929cafd91b3e964542561af121a60886cc4729925ec951e4c50d21b254f8fd474255fa144c972c959f4b03e95a4a9bd8264cfe16a3)))
(br 103
(br 120
(br 149
(k 8 11 0x9ead49ea545354230c950f64aad67b05131a6861a366712a19e368b14e175061bc834aabe7ad5095a2a0a30cb50ce57857a0d16d59eb344159a11699237174ac344450d4a8a8a558e33505136958d82567b057bbb409566ca419d9b51638cd1db4b458b5334ed2544a94b7684f66a444a94a939fc414cd3b6be414de678d85d2944c8bad51aa86a54618f610241a55aacd579472949487da6ad41ee5291b3452c83bbbb5ef25)
(k 8 15 0x3349d294858294fb258dad41ee368591b5aa5446e0a46d9aa120a06552b36321fb231f4a71fb173b52a1f212aa3b36931b9284ea7b0512a52a5282848cce3d94a8bc6e4acd3b5429104ad2c578cd3f50d939ef378594b4ee062748ba1b371318ba546a99a5293776a8424a829da712551e494a152ad6369f28e414fd27a98bb5252c4d5a5894a4e4a52145dac48e7a48e634b819253544653d4a5aa7e9da3b476a561b039d8939f4829fb391214355e3344ec364f5585a0c8d88dc959a0829f637255285243d9f637255a84ee1b0307d5a848d3b1ecce39a428bc959a495da334b2cecb0c961b1b11b86c2d2ac9))
(br 100
(k 8 13 0x4744a9470d1195aa1211b56a4c992928f8e8a4c6c4aad60a46d0b26442d1e4f636b572bdc8d8a90a34f4cd8dc5c8582a4faa58dd24918c728e164f5498db964a49d0312f3eaa4cd8688590b9ba528dd2446e930d14648d5e14ba49fe372556bf47b94b0c772a6e460958ab950924684a721ee96f7958568872569d9ed2b2903fced2a8484acedcb0d8188aa47312473d27a16b3d959058691d0e69f72cdc3967a98c4c4ed52204a98b87f95a1a5855927aac9f5cb2512649495c1486ceeca1224d95c8f19c4d9fc348ae73a99034349b1cd3e4153b1bc95a774b3da5636ed)
(br 90
(k 8 15 0x12315b11113355431d246594d59d91b355239e8508e34527ad58ec648d8d5a58046ed74ba697662e54152a3950522698aab1d50872c9c72c6d1d24e1460b29547d2e367d928af24b271138ea4b1b12111ba6cc5ca46d138e8a32bc284a6a72a93f88f39c6e4b4b56be448d5e52445b95134ae9627529109568a12553b4b819371cb13262951234de7aad04a9ce7a9cc6636ed21624b473963612593a8b2b2564ae4b1b8290b12a92c6cb094584a4b2b918f94747ca46e52a30b2523361249e4b2b9b9194f498a3295bb495c1498a220f63895b452473d8cb94264ca4f531227494e9314651f1d11b44df223b1ba48812948f95c9696f7)
(k 8 13 0x6ac8c4253a4248b6acec274af31e96ed084c752524ae5226eda58e585bdc2569d93893c345195e1fe37255690b4ac86c6daa31c958ad85c9c8e8a392c6dca11d3fc6dda3b4768ed72c7442d5a2b4cd0a94dbb657257b8d514e356271d147a288db364a40e3a42d2572bdc275ee08b28e7a4f64ae58dbb6324344e92f86c242b44763695b341371d8d98ee592bdc52dee434e58d90d474c381bb646a129629e4e3954a1c63214f278688b29cc31fb174a8929db1b136459524ec745490b5293a1fb0b1db1b4ace48d91b2bd2a49d3a0c354c6ddb2b24e91a1621aa945636539234ac3dc6ddae53788b14a4e9626a84ea8cc789d2c3f64a9388c9f4c3495ef0b18e2764e334ed7bcad0606ab0d259589cc96172714527e1a92c6c15272cf495c9636ed2362729bc6d236189ec6dda46c93a72294cd3b6972b92bdd4305))))
(br 99
(k 8 12 0x4642dc6f0df237ea8452a1a25f0d12322a86a132f3d84bcde7b61a55dac927661891a2e957e91730d9a10d91a2e957692b6abc423a29dca41c644a99a4ad07258284890695bb418725489255292acd78852b9452c6442cc38299a1ed0b0f6c376a55922731d186cd0c961a1630d2591bf44991d09b91c956ee550bdc4586f22a2c69ad50a4906b19293127ea5c952aed1da3b52a1aaa503ddbdaa9592b35e21127b092a569ae509561885a44b7a169592b340e58aa5662132e528ccd1ca9592bb59214d37a945892a5354a4853ad514a8e8974eb942c49d0e2e529485a76959c92f8a8c914a6f14a4aabe96ed8c925254207193c69a8ab54a6b942dc997284bcde3fc9d03455ab1d0d58e8c35562a216af1027f22a6f92b3542f3)
(k 8 12 0x7892e48e5e16b494949557a2c918a12d53e9b13178876a3a718c84a9053f543393265e4848e9fa768718ca4a4ad255e1cc8ca7476a0a8ea4b373c53f0b149122a4c94951f2254b337578a12d46494219d6b374fc6c275ca28c8b08322b135ea5e32508bd0a392b343dd1e94bb43f91ee5649152328aaf494a2e7682b4b19fa2cf792b35e249481bb4d509d22ad550925252ed4a8f7216979bad49292924b37668f740ddac90bd274d590a4e3b5217b8b526ebd12e9b92ad581c64a2919768b52f62a13f85a5c4de3303232af6a8af09f5a99af792bc586f3))))))
(br 115
(br 106
(k 8 12 0x1e52d50d3ebd44c28e40ced2e276812b49da64b15dc7c2661645d2b759491c48baa49590b15937c7d2b5da665a2ecd329e549330b9082863a4f97717143252269585461689dadca0aca7caf95c95769993c14848bb8b8af2544c54233d2a5453d4cb94224995187d5888929c58a2c22eb29997aee461464b562bb12d4cb96162645dcf431e96951a6284951f58e1f576b10b1265772f95bf4284f24b8cf4fce5518a4ac5760bea12b43a95a23d062a4b12daa4cbd765244bdca41a843e8e2b11ca9567d3d1623a95d4448e7654656832565267e9793d4bd210cb49a7aec9188b95923476a2256a1a9e65909214752f48c65a4b3d3219f2119f234745dcbc4f8ea2ecfa2eccab10fa44d12bd11e06f23d7b473a93e72a544656251a2697ab61303)
(br 86
(k 8 14 0x1031762ede22273b2271d81a6417a5197657d15e317147819920775886543c7caf5dc2445e8a4a8e50cf89a6489a2e07111095d955394359768b0a96787297d769917a5d99e514a1cd5930981cbc57a565da062dda62bc970915e9234caec4d95e22cbed30c94cc0e5e22c1244893265ad845a135b97aec23f455dc2c45c0d0e0e2bb0833688fa5ebb38b9422da622c91d6c37a0d76755890b29e1c493d6c93cde13230d33a8d39ac5d461e317146819a6cf4abf4648cf29693a16c95187ec8c51c2d5e28c48d466110b4588f51d2da623e4589f51843d2d5ebd758a30b789962d378875d6c4c923450de67a3e42448cb5f247de2b10de67a8c58a5615b9689932d6646425272b32d7ccbd7725)
(br 126
(k 8 12 0x12351d549a8af40d869126a9f1862475518e61cad6249d03518a2cae5e75246818911e6962bc91136c92ee5e15e85c9442cef1724681a174f5189d28c9b1a69f1172b116bb5894b1772f0f29d3292340c9589722ed32ed0f4b15952522494a75259214eaf5dcbd12bd04caec4cb1e561922856f4b4bc5bac5a629298a232f4a6064a4a312ba7a2c93a5623f4b96a645194258c961628d5914f3e986a91250bba2c24eaa116e1c5869d0ea424e2b128a0e232d16120a33aa8465a88929f492a26b29991b9434e3e1eca7a8e4611f1712e57a06c34890307b23e3ed34f8564c793a5292c2c4c8651ed861d45d67c8dca40c8b2bc8195e34e2ebd0a647847abe8f9d6961d494d6d1f97b1e5695)
(k 8 13 0x3ad031d681c145387584af429e06e519e5d92a244bb5e91382845b2467a74aa9225d89b64af42c44e943096787564b9606161555223ac0c53881c752b61c148aa06bd0c329e06e55b833ceb0325661c1463a0631ca333c4f22d929505dcf561045994cf2ee7b590ca5bc6b6488b67889195774981b95332f0a3508c92bc938c978b1c64a3c44cd364a8d2a1a61e475a456e24e7726c7d25546f95ec943e87d4c844c0c0a398d3e067d5489933cc307b61b9417d253c93f458a313279132e5135a799e8b81b252a0c734e5a908c393cac639a693c4c61bac2bcd328c8b6793522695c1586f114e6383a9ca3962699256a70bea7a2d9e44c9796e47a449ba7e264b71ee5ee561c0d3b11))))
(br 117
(k 8 14 0x105574394d58c888b35e21438e8d34fa7488b9488b347296b8eb560aa725a8c848b35e206f4e9ab1d09d5389548a7c1be6ee50a6d7cde41cae0ac31a62b5e20898e9764fb5427d22cd82c943b53e182ed858971aaa1618cd26511232c1232d553c7c112bd16ead6a8d5508954445892ed58c8d521c51abc60a7c4fadda6334b727cad26a15a2b57a9f4ac444a95a23cb70b744a569f13ead66c95e2254478915b8a14fb34334c32c4147b099562915b8cd18266cad3f1b0d26189d0cd3c92e9114b5b8956099b2b4fc44142b73a86f01948954cfe924ed3da8ade3a2be561bc992bd764f52d27b2b4fb560b17)
(br 129
(k 8 14 0x13f2f14e15b0903291250d64459f4feed2564e8174fb2b72a9e5e20a4ad4b97bb63eb714f919a6284d39597630c99648fd21688a55e230490a0a58adc8596282a3c648c94158221cb14156f1f0bb82848adda6414519552ed32751469564cbddac704beaa9d2b5a653c99132ad6492f246b12326482c516d582a274708d9472320a648d569cbe9e264a98fa1c6a95a34d1e25ead3561211eab618c94cc9c588c94c92f47e12b725e23c95adda68c91f4ad2f4460aa77283b90e53cbc2a62225f551caa908797a856e2261fc89a3e5eb756b4c898a72ec8b0e643b1e5e4bc8da554648513142449332f5b8872dd5ac914731e3629cc72a6221ca5499250cbd6f05768908b128e6a29cb782a7420a7da79864454ecd0ed264fd257114f895a9f1164a55e2cf)
(k 7 12 0x4ab04d515a88bc424a4ac6d5a60bb42b52b608ad64bf417a56bc4648defd8b89092aad24a56c5ddaaf1fa64850c95ca27e97a8c4bcde43a3cc176b1c2751e2554612b50a4695394c94c82a5a72b1a6bb6a89195e51976a12acc934d5a4dc72c9c4dd234cb1c4a93a0df1756b4c28c7749c89913a48651f6b2c74c99a2bcd344c57b34a356b25fa1fa65455051fa51b344453e45c990fb1164a55e2cf)))))
(br 105
(br 134
(br 91
(k 7 11 0x2b67b14e8b1264b8eb539032a4f120c2ea9d172113a4252e2a51622ca74251d3fdd648de229c22d1238d1445aa622e468bb949991775b567a2b652537a5a5c479094bb943eaa4a71fe8b979ac0fa8522e9d0f18da56913b850c241fdd71729dca0e64bd547f9d71924697bc516b1)
(k 8 15 0x1fe39a6c48eaa7584aa6caaa2dfe45c2552f233ac4d8eb26d2a24699d5516ff4691742ceb12aff49b047f92342c42e8b171454de4685a2efd3ac1f46f99a124cd0945e964cc4cd2a6f4d890c25177587d8584297c8325516ff4b8fd0f72f42c3b8ea26cde3549b242eb84bfc1e26b3792525527175783c5226b10b41917424d6950eb22d0b2f93d41891a5f0913175a17174aa5c4f4a2a7a954de1212a612164a9b0955162e84875d564aa373af44d94e29cd612e51ccc3586f42547553a856696a33c64a29c4954f1722e2965f4950353a12e70ea26e128bbfd2ac9))
(br 114
(k 8 14 0x8bbfd0927a92a62fd2b2496de6a89ec25fe9b29c5799e505491aa2bc9b7fc84a68a744c6b28eab11468ff222e712a35a2290abd321fe4790b23e32950698ca4aa31aa555ff2149ad442562212ff5184be328488fa5eeb90b5498a2227b1729e8b90a12ff4b88b93d84bfc9089135b555e1f48ca2d2524a9ec251ebd24639de6175fe1c4f348ca9c5e3245d417e895cf5254644652512e4792550c25d6275377e9ae5e1cc6b22d3704cd41ada4c9720cf6458419942f89941d04848fa4c9175535bfc4e93222e972f94e2648b25e9735bae4225c8b13a166ce8fd044588b7f88b75d548f835bfeaa0eeff1cd430908b9ae6e495318d8269ac5f4e9317fbf562b7)
(br 94
(k 8 13 0x73c6c2bcf7499362128bcdd2e6510921345799097ba3c7888b4251e4651d425ce2a47ba442a6623e913478a93c4d68b5b895a3a8c8f1909bc244d7174255e22d3342d170da3ea7a0ea8b45e8b214440d717a2879d15121bc8b58c6448517799d67bc74a4919a68254d319a2c252ed513647442e5367358af29685a5c739097fa6e3e22c9bc251e2a695ccc8b2831daa8859fe972dc28dce5b91b3c48fa09bc3fef23889723e168b98bf44d91b1454fd0a9c83d35458994849fac93f91b354de9b7391b07f3e916651227bb556e0614a994488eb4ab555e257270b742cca8cbdc8590b5188ba9bf51f25)
(br 126
(k 6 9 0x24c5387f9e2b11642767aa49ad6e4ac5c648cf2828bade262dca5059a294b31588e745c9333d2b03)
(k 8 14 0x3de421ee73a6e0654ad4759e23ae7a12eeb29a1c67a1c461aabfca68359c67a29a7198871aabc64244d211b4909ee486268b8191b29c89a2c53917210f71126b9ec4552b716e12f6aaddd61e612ed575ade4208bcbc29eab211ab1375853b55eeb711e5392f11647c4d6e23d2f485e64a442d2b4fd264d916d50459372b97a3deeb5548a709353ad445962b70a75a86b26e5e3245ac6c5aaaa9d16ed589b9c1529d23d0aa289b24c498da2dd169d06f2dc93a481ed6f4954a3d6a06f4dad423d16b76abde071d07f4bde216ed529e5167e53cfe1b65ef1908514e66abcc79cac75c5c4792b53bc52a3cca7256cf0af758a72bc57d4c7b0de3dcbde2c906ac4d210e66a86b47cbdd64ac95b55ee1ac7ba268b1ed171321bd172108f358f60de6b23d172f78add5325)))))
(br 103
(k 8 14 0x7293a5788d60c643dc3c44e3635b9c8684ea37133dc6b7e9132aa86a55dac9119485ca928f76a93d13d4753b13484f71ce39e529b9376a92e5613a394aab549f130834e9aa23288a3a92d2d1ef72628c8b24a5da92a54f639d132968c9ce5f1da44e3a92a3e36296731f273b54d6b510f7c90f728e546442a3472a85ee0e71b12a66abc39632f785a6c2d55239cb57c87fccc09eb54e8b57fd2dca49472ad45aa7c152c97ec5e161fa86b95191f245dcaa11ca495f21ae2ee70fd1db258b87e8fd39d3f2509b27a561ac9073c95f24e54b2a5ca11e952a62e4fad636232e516a8f0e55aa748c88cb956a648e72d51e16a9516ae54e8c914e84b9e1b3b24650886a8a9ec25ce12aed648ed3944a5135493e4a9ac73a328f5ac6e06a3)
(br 91
(br 117
(k 8 12 0x43412e459963a86b9c35a424861af122e4584ba2d031171749492a768bc35e2515190cb1d4941ec8b53a4b0d738879cc3cd17170f13d8e63c5170324a11e7b8eaa56acd12f45c45aa64a233330f139c5c4ce33094b88ca1a729f54240c49666cd267132069b16289a4c3c4cd929261ca6b9991d1c6064ce268b738cd1cc22c8f39c5c978731139fa4e3a88aa424e928893324c8b8c92f44e130314b9292f8493d4be32e55ab5426489a2e84a14a4a0608f89a4c7354ad63a10aa92f5da3c4cd48446d0abd11e46cf123d2621f1b39aa64ac9)
(k 7 11 0x43c8da1ef905f6a8d5898cd4d838a9d13119435622673d89b54524715aade2d4fe9981c662f12745a8ca8f4354ecd45c0c73872a5e6e7f86b26c98a428b788bd4959227cf940c23c9f3fe127b95f2b0b57c8c93c4b5426069b1453fd6a25303739113e5171062d67b2122f2578a2d9af3))
(k 8 13 0x24af9394c923a92909494a786af48ba1a435f2cd12a32478af54645c495470d66c2c212d53c57a1f33d1ab1d22f2566bcc16a739e32595851c744194b4e5ce78c962e3c642222236324e51973a3cff72849c3c42441c5ca73b6964bc64f139e1a46c8494792b5420dda485270d24a8e92524b0986b9c1e6a745e424bdda23eed45e1af15e90945cb52925497aed03594749133217897a46c8f132f154c9592eb))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [] [101, 113, 107] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
