import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3`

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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR112 : Nat := 0x2000000000000000000000000011800000000000000000000000000
def rootB112 : Nat := 0x2e020000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([101, 113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 121
(br 98
(br 123
(k 8 14 0x15e55c24838ff84852c9632232818e90912d8886d80aac26f110614dc067e60ad43056a52d0655c6416a6d88bc66a9f0f68387fa6e4622ca76488494148e028ccd42149aa7f6f44a471d13b2d14a48d0b25256529014ad139fa2d56bd0a78e83da2d2d09fa5a0e3214b2d1171d5091122652c6444d162268b2660288a132d1194acf613e37cdd1344c744ad3f3d8a12329f3690b52c955622283c9422e232d78b1c14a8328c22d1a3da9c5c94ec30a72d483a6a7e32324f114b191015a9e22d44f6964ea0e329f16a78a32c39a90118e23c9f5cc644dc8e3b03136137370f6c7919350a19aa47252830b23a2166a27e4f1be4649683131414ea269289f27f238ec05564d42b64b0714e294ad92c4de2f9)
(br 81
(k 9 14 0x3c4808c18cad488a128aa364cdfeab2224bd338c8a527b3f8dbec4191b5a94b46de227a92a6b1b13a305ff2d12552bc5f627c78c9452e0f15109a5a367dcf52a25a275933f4cc5291960a0e2e62b4b0f523b01456e71b22a2971583bc42953a3063678bed17170c320e32649e222a94bd5072528db25191079ebc51619291c0478cf446cff64c552a3fd0113b9ecdc4ec7fd2cd6276668307b30632b504dc834ecf632f14fc0c3fd3e41cae8296ff96b06924547b53c651a21c992354215f154b5e24544cc75114251312d4ca12ff55b1c1ff15a58758d8229331b22c919ed4252ca09ff1b13e2dc46cfa9f1fe8d9e9eb1515a49e5a4dc39c6e7a2373d888256373d8a9eac15a824a6b8dc051316a2d64e96c4445891a4ef55ac5449d354752d44896a262b0955892c6c3fe7e16a46cf6371115624f3d4b51227c88a347fcb583097dbbc89a2e8492931c9d1159493a4558e8d91892c2491c548e93f9e95b135584ea0e4f6272713a2525589f4ec9e7a1f450ab64b097d83cc941174b56c5c22e7b1313689c55e2f9)
(br 74
(k 8 12 0x27e89a470142488d3449e023e43e55685306129d0e2a088b64a2232612bd20614e5795727226f1246739e3037c87d9ceaf0fb458ab6496b1b08b9fbc430453a2dce78845c1c4fb047b5ac0e2209b30e06b52bc207073056a445568b0ba3da0ea11f61332755be6133d0f985a222e4c78393f1cf110af55be47dc1e4e2f6362d455a475d07b5a9371ed56838ab7ccf464af61214e7d1119fa0e7ccf5e32514225681a3c479728b618f10fe2e4ff8192b4f636b54f8639ec8b1fe78cf4949e263cad4e3c4832562351b23dce235e28b5787fad48db24579258db9c5a88d57bc5362132b0cf1b13d7c889778a13e49e88f24e972595abc44d1253cef0e2af13d88cfe568b1414248b44b1d5715)
(k 9 16 0x20e306129f0ab84bbc13aef5593f1b084bbd175396e20e84a74f14f89f8d9fc45d92739f678873c5d192e47cbc6661deb713f7d9ce9f8da2c5384fcdc3053eb905d4ea9c458814e8c14fa0e3213eb9246a7788c329c5694e8b26e5c94ec11f22e4a78e8a78ca75ce22c9b132c313a9a87d888991ecc140a7d6b0317a63884becc7538919f68d11ac71ce275f6bd578296523ee363e5e2af31c455ce425f6a74584f9cc6193e5bc52ca4b91f2f1378c316a78a7e7e1355aa7e368b1e2c735cbc3e54e4d8a74588b6386094b5d24aaeb1c1e31546be484a4a7d92545516bd57915494a8c742362a4564a2e63a96a2c538b711a45a9e2a2dca78ec0c848af2ad0992896abcab7a81ed1aaf2dc425255792b42d16ab8abbc4948b5b88b558a6c551d14d475432557be411e5cabc95a32a72628ca56ab8a88cabc81a9c8caae3a29c5cabc42d16ab92af424d42284a520292abc81a9e327891b1f29fc74ff1df0b55b1e9646caf2128aa2c5389fa2d562e5253ec92c255ebd0234da448f6af13f23a8957916ab84bbc78a6626e41adc789f6a72ae4e10683c9c7dc24495571505d8abc55ef909d5c85acdd3626c45ae4ef1163fd36835b8e730c33932609ac9b0b21231aa347ca469d4097a7b1e273a2d4f039e9e414e3c4e74fc5c7d91578be4848f98b8e78abbc88a2a2525cd2c4eb9c4960ef13ee2f3f4591126f0927efb0f14c45ac54c12953e22d87170b53f96e52c9fa2d56ef8d846caec5632445e2b92363fe321de8b8aa4a4244fa7e77c6c4b5df0bacaad8e870f65b8f92f5868d8b91423e56ef105ecb6de78aac559df1b458a512645a843c4d645a9c4d52d0de499172b11da0a5a897788d22b417faad8f13))))
(br 122
(br 99
(k 9 13 0x5494a58c545295258c2c618a518652d2cf245c54c6c99a9697c2d0e46d1724c8ba34c3519253fc92a2e49616f958849a3a41a571746c5884751eb161c2e6ea10b33c8ef4388d518b34e83fd4e3fd467d1069d60859cbc7794e972354a166a11de9711a2354e276b3304fa20c8fa387d13b358f6a752c0c4b896a433b41bfd631923228296c9e2a3f6362544aabca0a4a4b5daef859151db1b7faac2370142cff5593f3e4a08959ca4307578af2167c8958a9feab508ff20e25616af528c30fd8aa548aa0e7f9f422c7b3e50b3ea94819274be2aa760846a3ca74844be2a406361495749a92cbe168721612ba6c551a22a8d478c342c49c1d1542a541db1b7fa0ea354b4c46877c2d4a45452869549864687b152c3acc6c18646d2d531743847aa41ec8b5288b46abc25cfa21c8b52acc8ba2aa7978928ed93c2c60a0693c5c1f48b30e9a76c6c22c93a9c4aed2c3a6847aa4b32adda0679caa51b154a91529c27e958aa36c34b452bf42560eed18681a3230e361fa5062a96d6c96a2b4b8ba3546c9)
(br 100
(k 8 13 0x10b1a71546c1a68da565609b28dff151362558651c6e7ea912783949859275589592fa489aa7f2527e97d2696fd1259fc0636b30b39389510ea914b4f4953face3605bca4ffa59f73f14b5996f1b4589fa2a8b22a46d6623502795789fa668b26e2965216e6b22dff4b1297ebec9e89bcf52d4565e3f4fb6192d1133d4551b1b51c5c2dcab8d84b95f331572712f968ab2bcb79ec6e0215f4b4cca58599574b96c6e16ef1295994e187291871b07e984d229cf64a51b618c346d2d0e4c42969bd35871b22aff09b388a73d85069a5d598716189b1ec699cd5b294a91927f290aea793753cff1b1414c62a22ca78c94125298a2a8d8bbfd4703)
(k 9 15 0x1f546a940c236ad29453a76063b44488b56d05ff2124e83a06252a58abe42351d479154f880c550e22a959585692a54c1c418ab4a89ec549ec1d161f53f4553eff90852c843da54a3a6e9fa1c46a2a52a9c4590eb722a1ff159ea429f81ad420e9fad43e69eab458459672f24247df3331f68acfd2e1f7072b63e6960f913d033f7dc5d4646441d154acac83c8485a2a42d3af92164860e4ac95a7f298aaa5a62744853a12a4bc7ca5cfe52b509ec75194853a12b1f0955a9533f94b4c7c87f2326ba5a562c617378189a952297038c836c0e6ea127e4644ad3f5091e4ad2b4b8a9190ff4b59ad490966ab16a2d52a0958a8959fad606255150de4fa253f54b4c4a93e21c4fcfe9522552fb8db0c40e3e85827e5afb8b8ef40e323bc1174b2970390ad481b4c5051790bec7792d13f217d827d06a381c66de1464b5f7170ef4ba4e69c2ca5858a3261a6d0b4b91f2429f69852d954d1369dc856b039b822e322965aef246297498e95952d4755e421474d8cc0c2dc9b81861264c32d53ed313e9089ea8c8b8bbee3612d77c5428c7b3ea5b2107d29e0719116232ef40c8192f214d87d4b4819de40c6429e329bc8546b52368b85192e9514e8b266546369f90bec13e958189f1dc3e8955aa8c4a93efb90b4dfec1)))
(br 94
(br 74
(k 9 15 0x8dbec5a9f6c312e60860c6d16117412d6930925e739863ece70a773c8cca1ee9fc4c55c7c22cd33ed1259c5c10a5f3785d3a8a73d95723a08ab2cc1ecfe1a52ea713f8ba2d9224eb31021c5663dcfc2cc9b738ab3dc8d6b0116a2ca791fe85b266244c56bfe7a48c4f636fb1863dad622505491a64b8ff46d173d84bb4888be7c84789322e7f1346e8226a80c5c9a88d25f559cc7da60ad917018ba364fd2746e3f351338f9338dcc5ce4bca4c245264e9f9171345c25e7f1126a2acaf45c6df6fd0972be465843391e57cac338f645c1da631c5f22c55a362adfec91165588b8db9c4f936558c72e4ff266ab2f84d9bc63bb6762ad16d39889b13f2bc9ba0aace71675587157b4c4d88f579568d0714da0eb50ab378c75396a2228945b260224f4b39c5a8f2d30972bda6b90c939d171b1365a992234b127da6ff039ad4ba3fcce4fcaf34cbe34c8f246677c9134ad16ab9ec546391142c59c24f21ee7b212b115ef99190b237013f515a087b0f2f914b1b13f55a368b13f49d568dabdf62ac7f22c4597242d56af27ea5ab652c6dce18e2e6564dc541c46163c1c7c8b931e0e7e8c727aab20eb98ad043e47a1eca53e5fa26cab429941ed372128aa3c84b1d3e31c7123d5e1270b4547c8f709559e5a608a9fc8b59c6c8a89f966678d90b6996f46d4f22284a2b3f45aac3d87b5394142c7b55b1d9241c49e964ada7151673713f3d847ccef759891cfd2b26e2aab13e27c9187f9fa6cf61367f22c9199caf59c6d6b25)
(br 92
(k 8 15 0x24c9721681a7434d5a40d2315ee734eaa75081a748b3de3229dce22c7ba3c93698499033da9c85b0c8ca2d2e4851327e91bdd56850f2aa87da675525e0f29793a367ba9632ed11d97a2616f1d25e89d550a1a673ce4194f33152bf4698e734d3a23a8ca74a54b87daaafd1ce7dc043ee3719978fb1fe7dc66421573f31ca587dc9c7f9df4b4e9160cac35067e9789cd46395e15efb39c5895e7baac978f27bb4d1e15eab0a5c1d5efb14a2147983b4d264cc89a7e7baac52921838ab1e67efb1565494ad345c941e4a61ac7944831d4e57a3444eaab087b9ea5e462acc714e2429f419568b0d6534853c90744cff4bc7fa5e8545a5c42cf258abe3227a8ca5c98a3e92a5642d4a4fd566b16e578ff47c4967b3f27b2b559e41f5264bac5a715)
(br 86
(k 8 13 0x3f425cea44d1725d4b2d23289cd4579ce2a5924bcf769c94479ee1eec93f84fd033dd36599952e212fb0c14db249aa5ce62069b2069fa5c4d92e24b2d4f9cc81a12978ed495ee8f69cdc45a3a7e9313f51d428d33f4a587f2be4f2d528911a68f22cb306f39c54cbcd67ba6c739a69f9a84f2c445a7caf0b14d916e711e48536c924258b4e4b1b25a53490a2653a2df629c90a6d923ec909ee58a6c3dd2f8ca268b4b95513ea523290bb498bf40ea45a6e5e56cf74fcd5a6ff0f79a8529f247bde4a3fc27cfc9fc4c465139a838cb64af74592d4d448a952e23e7fa7e4f11b09f3f45c4c90a328ea4ab11928ea6a4d632246652471992bdd0aab)
(br 128
(k 9 15 0x4b5573f13a5588f3fe96212892ce7e9708ca5a8b4b956c714a5393a4fc9d5a91b45855cb49d0ff45d2c59cfd2e11697324ab6388b116b318e45a9c1ec3fcfa8b8a87b2328b9aa5e5e5d09fa6cb38d8b0cfcff27f1b4589d3fd2e46453b258e23c5aa751b22c5593a2ce962beab3fe7e9712e29d9255b1e2627c64a9413f157fa363fd1b52a2c5287334d569104fc6cfa2ad1a2cc81916a72ad02b5069a264e4d4b5398a52d6069d0ca2951e27dfe2228d21299a25562253a979e9ac2cdfa34cab23a8dbf50a4b54a26e85444711665591e1528f26e7f9f4719fcb56a50423d1226684a6c8b30ccb2d0a54da97192826189b2253ed311e539662ccd64bd1614ec71414494e9d3db2447523466ce11f48e8285089216469f996a244d16ab11d11d55cfd1e1c48523f3f0f7234d89ea0566b59a89fa3c31d3ed30b323b239a91f7c842a7c8f9faae4af7)
(br 140
(k 9 14 0x12d10776a142765a76d543de6e49cf748d072cdda136c113ab396ad44cd1b7d91b89857bee4211642aac2cd1647ad5ef3510b7ba3623c9193a463dd1b5985793ec783c9455a36235fe14ec73fe4227c34cd69b29e5e31e261363fd1eb50c747bb431dfea758c544b94a14b391c4908ef4ba0e85b2927aa84996e85166838979bad481d563a3042747977d54598ef4bad441982a5968275830352c478b3294a7459093ed2f2f10a10aa79189726ca760c843fd2e5bd4b63c4c4d88b539134b9233053a4294af79a845acc5a95e458f2a592994183219691322653642ed42842ccd0348425e272daa84ec9c4869a8527a7d857bee4f2d5288493346df72f29a47c9f8189f7f9f721060a5e97131a61cc855585f29642a9c61c4d2ef79a83fe7a90a0c9788dc267aef156639fea7045aad2e29d8f138aa246992e819257ba2a1364fb4c2d5364f966f740c4b56a52a5e6e2922d5de97a4249515589ee9b1661e54a3be2a9f8d84bcb14db044fa94971395287bd950a2949f4bbb426c9f6992e25cd39e858c0d1b157f93b49447c549288d8aa9c76907929212c62a9f1163b52e4bc9f69a958e7d)
(k 8 12 0x4bc442ac69b061230e23350559ed0388a9415e5b739a61ceef44e36324d37f8a712e57bbc3fd3f45c4d571514b859130a589cb62229a3ed0b2176933156c709f7388555c6e3a46c13e52bee372f13f31c9f9fe8b559f7137e83cb9cd30b727c9b739a71b0a76489b0833ca7da6ff19269b1c8d9a625cd33c87fc4d16ab8acc42a5f61f2739387969888a0e85b4dee10b7c967271114dbdc2947da16f94f89fc4536d39b8a52127b9ce1e5a67da7c3ee4239cfb589ee9b8d8429520c28b23d4a2134f4ad3ed36382c55efb39cd32d43dc889f2d34f85abdd37370b53ed3e1f6b13dd371b04569e95a229f69b1c5861626e4227e8b8989313e639a68da15622462ce6e79222b5088a6d232d7baace325))))))
(br 118
(br 99
(k 8 12 0x42d0941c11b7ecd5214e88aa16ab52845592b30ff8aa2222aef85aac1fed38aac52b311324296213f54c545488358c1c13f0b5884794b0b54b4c41d52c93e9154450b12b85b4c1952b8aa22f1166c9152588831bd664fcb364c1d2b2520e22a7b46814b257ec5c0f69522dfa5864a256571507b4aa57110958a8a5a4c8b07bb186f1ed669592c1de2b90af4680cf5523ce31524a5548f8a9f43c91e8558827e0f2545421cb18aa35720712e5ff350a73c91e854e9152427b0f6b323c1e52b4ec8d1fed3589f4539de2174d90842c2e92890793d9162ba793dc7ba5ea5a2de20f67925e8b4bae54b19)
(br 92
(k 8 14 0x57c94fd142788ea284f14a9195abdc2d63a1f755889078a852a2c838daa12ae4a4547ea2aa111f495ee19d2e45aac8888ed2e0eb512a8a93d4962225c2ad1621d2e4f8992583bc5673f09892b1b7888dc4c8a91b8ca7dfe4fc4493f1b23699c65f735083a753e152ab22a9f03da55e2b38d87896ab312a4752554aadee0fb9794b7fc6ca59560713ca7c278f24aaade246d117dcfc2ce32788ff55bdd172b0fb46ce642cfb57846525a5bc4b546c1129f9a90792bed4645452c6427e669f9354549793e27c9383c9696f12968d9350cb259fbed171705a94aa37da160f24e95f1916a2264ad555711938a10a35292a54aaca6a6afb0b38c93d88ad63625411761a0ad44b947231468d88b25caf85c662aef)
(k 9 14 0x2364dcb1958ad0ad7fa96429f24aa922e22a9f9583fe7b21425154a8909ed5a11752a2c45d4a8aa7e32b50fa2acaf29d123fc7fcc446cab3c4ff89cfd5a08aa8d4244abc89a4a98a2a8b8b8459365192f2105f225471722a4d883a8e2e4fc7f9ec89a5c89a174990ad49ea4a4551f2128acfcae24a2fcfcff3da1622a57236939ee7b22b0b95aad2a41c44d0794a2aa110794a42ad22a28caf83c95522acaf16a1ed5e1ec536de5755c6c9fa662d4b70953daae36ff098c6d5657c2c116ab2bcf62b493a5f194bc25de42c8c87f95a16f725644e963dcaf113a595e8225ca5902a314256abcf797ca4506264b91f7baac2be0e09ec852b137bbc49a8a38c8a3988a5bf456ad67a26a7b5050b929254f52b1b59b245a87922a47c9ecfd56c913f9ead43f93f08895e7eab4590b42447c55a72b4a885a0e952429ac6445925455a64a842bdc8aa566aa11074a8fb4ad42b54f844d57214a485a2683907a4a844a94212a50cfc46d92285e2559a72b8a89fbc60f2554850bc489aac12aab9fa5c788a9649425a8c94ac6c27447e26a19a878952a19281c65290b252a1e21767aa10e252543195abdd66c3)))
(br 126
(br 92
(k 8 14 0x10316c59cad1b18e25d670b0a99594e4fc9fcae4aab0af8aa162ac8aa3d8612b8aa14a50a12362a4954a8b051c54c161a562e30c958a51b6622967a790ff2374f98a1c4c52b47d8695818a72168db0c8da2f0112a30c8b2bca74692652cf71172f52cac3d8c31ed2a52c958ed31864451f13f1b9a91f42d662373d4bc889258da56561f4a723625656c38193d1433512b69946a50a352c962ee704292b351864bd173f8a86f30d338d91526a8acf49a94a8acbc22e224d62a4d62e959585593f3325681a9d178f812ec39faa461acc528ff4588561b1c4bd4b178983db1ca922ead1564d53e49a54738a34f84f9ac63916a797a964af10a3cc525279258d86588857a7e4cd3f1b2369fc4e6a2372f22285a565622c893044fd166989f51a962efb)
(k 9 16 0x13d14b1713a1073d5290f03052cf65622ea592be48091b39c8f88d9de7eab4a84b96639cd37c93f3ecd398a5434e0613e971ceb39ac053a14e2a50e51c549592b47d137c854cc6364c48728c54cbc95c4de2852aa1ee89aa422c97899eeb39aa7413e59c9d1b9aa569f881a7e95c551747d1b738977d895aada69550b0c0e734e6a9d4491b47c9ba528da3f3d0791956640e6e8dcc446d295293d29e3e2071f1ff151471b98b4c8d89488d27e6e4ecf62efb4a8b33e44d4959489f47d3a12a9f28e36e711b4aa2efb13e13f1b26a11a73a4a7b174ab4d5ac11018a98230480c54226a35688f46cf157a95161258aa844ba2a52c0444d2ead54846d47018182acf673cf50126e559e24d50b8dc94458fe46dee22f3d4bcf78f91750422e3655cd6264fc7f2bc78a8e4aad59b246995689825f355994a8aa5459bdc4ad1d1f3354292a4d52d52861aa4ab0c33e66b611568a9672baac4d4214ea9089aae6a9d13253a945594e6191a1feab4291b1330b13253c4d4aa12161159f91346dff415588b283137886198252c5461c6da695988a911b3dd5255a84a09157890b15661cfca0c54b350a54859151f313789a625e8ba26f14a88ba26f927c93a6ea5c2d42a592855992a9113476aa1ee97c74649a71714264957139aa7413f8d8772264f415591746da69509f25b0b50956494a7a4b2f24b0b64a9602c7))
(br 90
(br 146
(k 9 13 0xa307d52a2a1e2ad9fa2c23d1b2ad4aef10756aa43d93613f9ec549f9ed560812ae7e41e2f3d2b546950ad1f5e25788115af151895938690ad9fa3e7b42e36b312a27a88a54256121fdf627ca913e711f69ba56226d9f92109f3e9424fd1b4acac458a11ce958d947178a83ed53291464589f7bbc60e2ac1f6229ebc52724e19c7f9ec6ca5a3627d1926c9f9966e47c9f5585f1fc9f78bdd66c313520215a38aae233f29423d1b95a43154f9354fd2341c46e2e14e4dac4c327cab95c552a4044790f1148ca507d26c8f9fa571510e0ae8ecfd1f0754b4c41d4618636c54a520e538da5694b2145851b0c569234fd1595aad2a28c36a3aab13f1b62a22e0ec354855a5446d4625f214fdee8713f3e88ad2cf136a2d6646c9fa2c8ca0ea314a83bdc8d878cfd165793f4adee6d0f759895c467e296f783c7493a360f13dc467e28c8b83ab53eb9)
(br 138
(k 9 14 0xff2571b15639c8b8db0c81a0e41dfed31622ba6657b0441e0677a5646c4fbfc958da40c23da69544e3678b0e7aa107d7f92125a51a7b354f92d2367d5987129c11aa33893d5094e3b11a9ed0c52d3d8d89da7ad37f9f6061f44588d4dbfddf19206698b327c8b095b0cfcef55917051a7a4aa7e6a8bb4dfe1414e69e2848f2cc468ba959ec5c13ed39ec0cef8dc0489a02958ab27e324ac4ac1c0d34acae0f611de90c669a0a99ca528728c4f92983a548ca5607fd2d173983c84267038c89f95d7422cef8c9611172183845b0c9f95d34fa25cab25e51d3c285164788b5593f2b1214fc1e3a0da83c0cef20677a567920e8b9de95cbd1327288a9a5b54d83a551a24228c8b77822cd34ac860f4d1de818970f6408faa323a8b9f8ab2969f28ca6a46958d89557846a55a73911b4f92a4689728caf9188122da71112a1464bb0ca53e89f09a9546b067ab9)
(k 9 13 0x9f2ccef2568987fb053e32566146731572713a7f91364a5dde1fe25e6f2144c4f966184731fe9777cf4599de54d8622ad236305fe1a64e9fec18b89713730942a513523eff56b053e1fe85a5c49c4fa5ca34e89b8d89b7fb05de22c8d93aaf28c30bdd2713a55a5d67191231567fcfd5230c9d28222cf6ab599271671b15646d674b12e59cbddf011de4d9133dcb195a0e42d0740c9fc4cb128eaa1eeb345c174be1e44fac453975a7039e89ba7c45a5e40e7a7b8f78f88b2a60ed3569072061f5eeb312981b4c9a8b315a9f9b88b2cc2deaf0394b06321ee40d3a5589b8dacc13b039e8a95189faa5037bb4e021de81a9c17c89a0e6f4590740d1e41d4620ea9116b323f034bb0c4ad5227e9722dde3dc7ba2d66ab121839ee20683ce4839197b9c495a3283b05024066a46d3f1e45693f3ea8c958791f67b2127af788a7d731d)))
(k 9 16 0x11b4f9f33d4489ea7c95be5421524fbfcfa28ca912185aac42d5678acd9222ca70ff8191b3fdde7d13d8d88bb4dfe956092511669a4aa116319058a5ea78c9330c945cbe02192950daa192d342ce02117131568724ab15093345d132d12b539161174ad0769a224cd0760a5488a266210e89a2ca78ca343e52314d83bc495843d3df22c60ed392a024ad0316371276a5a9b21045b069611669d1e175d8c9f58e34c4b92527aaea2e3231c4fa2de22168b16f1718f25699b44b94d10b4f667210c181d76324ac3d93f210a995a434d23295d75e228ca718e819ec41d2b63ac50b699f440d2e638812075d29af1458c72629ec0c4594f2b2daaea7b1769a3572a51035890790824d664dd3e9d051a753ee71034991146c9aa753ed31164f9377ca358225d03126a92428b13e24d5e0b6e7519a6262f134d167514e5886f2a4ef4988b34d6e3bd56850e734c9f81cd57213e3c5172115e11141d3ea3738a31ee9fa2d562545baa5a62bd3f4bc57a569508b83a7c24c9f83aa451895698a8c1ca545c5de2b90f15293f46c3dbc64211b4d9fc3d8f1528ab3c67e8b0fe46cf6348a58ba8d2a46c7f11b52a7e8b14aaf7784bde3075489546c558e778a368b1162eabc8d9e2a359b264aad)))))))
(br 141
(br 81
(br 119
(k 9 15 0x12a768919ff4d72ae41ec9f3fdcac110e27aff3db1422eb74e94a7a91748cff24aa6a942291622e1ab76291533c48e667b93e2756ec52dbc44650d9187dbfd762471522a48e1a8cb95824bc4561b17296ff0c12962e0c1a4cb53d7fbec3f9fe27a86becf631c59439595851d2b30d3ac8d8a454e53b4f122a455632367a347a8ed5c98a2ecf60ed5c98a8791846b14bb1234558a878b8729dab908d7d932c50f6bb7f8f50bb3eb9422532c5232ed5b884a4aad115848ff96846c06464d632e50b32ee32ed67a84569ea406828a8c15047ac5452cfb9f9ef2f25e58896c068227ab93162b23438444eab3206969da88a948bc54445358ab144552d979158bb053e11453d3d3f92399a1c52a2a9f08791a2ac51153f9094b4f545666c12edfe52c4ccfac122a274459f5821ae46c55b8a12548ec05250fa25f2d476025311e5251d247253e9231334b3c52b3d10e458769c51e1e4752054239478c45233fcfb192224760609f9ad2e1248dfead67ad484a821ec898e84458a990ad5dc245c96eed2820c52b57735848c72ddda89202a5a98ed3ec1f65f4958a2656e6b14292bde4617252d4f629ac284895b891282892f9574fd1ebb7f82956e89109729daa12541ee4aad078cf52a23d5ab567aac4c53d7f884ab64a156bb33c2b59eb58e911474232a55d91960beca4a7a88bfc44892a7abb2329ea4aad67c25ca08d1f542bb304a524a19e959ead62a296a4bec5891a4c95abb09945d2558b3e1ae7)
(br 127
(br 114
(k 8 14 0x2e4c518a485734f0bf3152b3d0a2968bb84842ae49faee0b490952e6829083b6c2b99c8a08b99cc16923ecd32fc5fd244856a5fa541a673ce60a90a2ab99ec1c2734f388bf27a94ad52a0a969845a249955cb43ee5248e5a8da4bd45097e54da6282ab152428952e89f5691abf182e74584e9c4b92551112af55a8d31a67125491a0eb97692105ad352a4b48da4bd5f7311575265a22dce3153d4c9214156a4154b34dda293057dc4ca0a720fb5d98a4c57f6d46831e73054e8a0aac2a51abf42491862d055669a645c97e4fd76fba682a4fad311634cfab90fabb2fc27c7b3e92f12a571ecbab59e88d11aa90c5469422e5a67d044aa57262976fb0735b95218cc75da64678a533d5211a4c8e3535dad65b01)
(k 9 14 0x20e276330515aed0c15fbd42e4f5406961eab72357e18df620b3d27ab922b0117ef540c5c5c9394b47acc462a025ccf4b24f50225af541692232988891f67ac51075c8c541e9231462a7633053b453d3db68d32acbfa4bd6422327a8b556b041c4892155abf1195a838d0d565f93f295f6c50ed275e215a4ea86b51e2ed8c8ed3c5f6b99aa7c2d5e22d4e78a8b939dfa0712bad43253a46c145ab163217218b3d5a96c8ab9e2629a98a864e69e710ad64d25eb03226809723e9070a1469094e87bd24fb190fa4ec060a2e428533317e82c4e3192e5da46446c542fcfa4e94946c1426280a65772d6287b9767d17f1725b333b5eac717280864c04b9101469f444d424f57245e02b58a85cc54568855ccc42fcaba0c4dfa1124855b1326a839f6b976846cf5431a60fa5f5f8ad6482ecfaa52245f97d1b490fa27ab527b1746a5b017aaa41f644aad3a41c9fc4417642f19e85c883c5d090f667c856b3d0a8a9e91a96b5909214d5e3317682fe83350e794c1c738f15c98e4d57f317e89aa7ac517f4927e6099f132728bc0431e7290c1e0a2c3172c31340481a2e53dfa52ddb3113e29ab0ad67e19eb5819618bcf62a153210ae1432fad6060bf3d8bb24c7098a2a9f2f8f6bf1215a99282b05ea95))
(br 115
(k 9 14 0xa5ab7172b51507d22ead92bec4ea4a089296933d19e52c942867a1f64a4753d5ca062e2944eb04304849c53a3ec64294fb251828392d4f54a45cfb4eae53e19e468cf4ed245299f2524a294c141ccf8bcf52b050bf2e5f60999dd825fa5464ab64a2248aa84ad186952e42fcb9295f735548bb2e4c12944a4a5416929ec1c5c8cf568b95282bb045ca94cf4ac962efd0bb448bb5095a415724a93d4547ecc507052bf505a485ac74fd988b99ecfcfe4547ec1c52a0eb9098a0efd16a3e91a4ac551db7b051e2b47d88923a9aab49535b048e86b8b9f65aae53e14a3e889ad5433d20b1916a7eab48395a2d67a9567c0c3e9325d9865c8c32e4fe16ac130d1e15a9e9ac16b078eae53e5248e95b312133d09d61c659e0a167d24475724e67b071865299e2e60f1982861cc42fe962e60e678acdbcbb0bf4fcfa4a95b4b60c95fa07f9f9ec890a19796d1c5259faec41eda5865a3f5422b30792ae42c65e24b474fcfe495394f4a547917505474fb044d5232451283891a35820ae42cfcf6bf7db94568fb978fe5f89f2fd571f63ee632f13a4a845a4a4ab255a13d82a325fb0c3fbed733f3d8649869d0c9569d46197e5ca1430d3b051525d8a4becad5f8fb5cb947d986648fb4c5235fa55124f53b10a728c94acc42b2855c92a5689564c960e1f4e518664a3461992958a9350fa58b9422b613e96264a3461a74396123264aad1922350561a559f0d)
(br 125
(k 9 16 0x46c3448b9472a949c8e54364a15b350852b4bf9ab2496a8212a4ebc4bf5066ab92224fcbf9ab1512494c926a1e682b93154a414e52a292a5a88c35829f1765c85db9415b355caa5121765caa45c976e5528bf2e47295a629414d5724345fcd5928918a1ac96a6a751e572a51ea968a5205ca22e1ac14f82b57e6b3dc8ca929890525ac53d6b72105c9933f3a85745c345f90d525721d4d617f6f2b9eee53dcbc578629cb415f858c34acb9486aa67e1522edcb2f1597290d40525324b954cfd0e4fca7842d85515667f0d27ee529f033dc8c7a9257685f1fdfa4fc891ee274ed44a7e6a1f491bd4ed07fa787f9fa5e9529e446de9f9ee11260bd65e225da9f9094f111414fe5dcfc9fc8c5dcbc2a49541c2352ac12785f9dd07224c148d1e1a135869fb470c53d5765acfe434fda3cfc869fa7aa0b4f8187d1dcbf0571fe7e52e5e7b26a9185d9532d3b4ea89246928fd28f2d3ab043b4bb48e7e1f4b9224adbdcbb97959232c12268e5f72b0c6294a324c52b8c51723958b412c4fe2942a51a895d95b41c528fd64d046094ab1141648b1235828f0c9314bba88fda087e9ea86b24c521a314959eb04389eabb468bb304b958cfc2ed122e4c52ed4a4f5832f318b90b9409da4353d495930715a5c98a314bf26a9eab5928908924aad6497227ac92358aa524a2a2a3c34448f5a4831d452b3d1ea56ac615b47b092d3f4adacc94ae13cd314a64d04fec14f8771fc42afc0e5256b67f9897c12b257ea1a27af512afd434af071ea504bb828bf324d386a242560a27a9592844a65ca4f44f7ab058717)
(br 123
(k 8 14 0x14146455ce4769eaa90c97e8c97a84c9cc4ebc60a27c8ea0acf0f7235a8f5123489233dc147a9fa41d2382a14648ab7eaa58f4911920a8ca4eb54f9192cd9e27c2864acf19e5993eb516a6393ec39b8b53b4cf31e460f5ad95b44a7c449194fb3d562acc31fa0f6b559b3c828ad255fa9f5fcd423abf0b58e9eb238380853c516c561afc2a65a8cb3e260fa1cc854e9db1910e5596a30523619daf50bf4ed3e6199f2582c8433d425589930c8d28467aac61afce62e45698a8d19ea11014f99eab0a3a2d566792520f414f8b961afd0a07d1d59ea1088a02cf9b8cf91ad42848967aac2cc80a2d9e19e8b618fd4b5414fafd52e51862329dad4c320a4ed6a61cdd3e246b526a2aeb591b945ac159f03)
(br 129
(k 8 14 0x1766287ac8d862e4bb1092647d72adc48deac35090d186f56485bd043d6465bad408d475eac92bc5c284ae5db0cbf3f1722027ac5c64907789177aadc22626a7b0e961e23f4ad3d59262c5c7aadc4db0e6e5353d4344562ef51925c8f5404f661d3e467f07aad50526283bc62e26d3761a3c464f582901415191314d4d74b16635cdc8293b9bbd56a2b44360a9bbd5922cc2e69e314992d66e83aa623b318b9ade29f20a475011420e3355ac648cc149890d4a8a107fabad6922360323729314644d53a2c50b0d21a5aa55e2cf)
(k 9 17 0x4ee7eab30c30e6ea3b3c679092d4c39b84b552c35fcbc324728a9aae6b199f88694159b4e5e26b196790d82bb4192ab28ec347861c144495ac9186d319230dca4558e12a44d0552ab9f93721aa488aacce59e8953955ad39784495a4aaac548ad59b259e434e5115a3aac648a0c555272b0c2833f54adc1d52554875254995992572b3d7efd061a3c61afc3b6625853d2fc8b8acbe1af1093a73054f8af27e762827f11578a7e2e05a942e59cc148aa0a4ee1af16787683f5013fb26760ed5a9933fa3a7c2d4eda98509925acfe76b709ea827f439014953d4f94221d1a16ef53b56a16e4fc95e2166549fc40952871da7ea024ee4a9f64c5c7ea0a8ea423b5051394c5dab572880ce45a89564cf49e88f2b49564943258bb3e9622e11a6b9d90506b92a673b1e31740899cec7ec5d923f4f1a3a7ca093e2ba8e414868857ebc62ec327a469057e845e1a9520a92a9a9ead5e2cf21a2a5fa0a59f4853591d3fc5dea45c2d67f3b4645ac14214ba7e8fb4172add7e3f4f54342fdeaa928ee508ebd5523d58e4161ac313a4694b505294cdfa4150d28ea7c95e317698b339490a2e1ee1af116ea90f61e30d5babc152c345deabf0b32560a2561a12b3d49446c35da0e24aad50172b3e4707)))))))
(br 89
(br 76
(br 122
(k 8 14 0x85aec4057723176619422168ba5485a2ebb37c140792fa7586f110b3c4819770537822cbb859bc7b0ca2e976870bec3a58ef19caf10ebb91ad44faac4fa769789f8b83dcb6164f477a932f2064354985c14de4144fbdd563dc9e9ee8599c7310b3dcf6af9181f4918193c730be42cde4bc86a5b0b77a2c9ca5a928de4bc9ca5b0b3dabe96c92461ed5e5bc829e3474592d2bd0d048cb5524b4c24b64f49858326172d415234847ecd5ee07b5a8fb495dafc9191f1bc4aa029f8193124ae517e82887a59253243aa4b2d16a4e9770537d2616d3)
(k 9 14 0x3de6a1930917ef711783bc64aad2121422965f9ed5b1d7b93112383c95e212aef08777cb450c7602b50af0ae85a2c26c7b638e645a55922265f8bf1bd235dab45f8af22d9e9578c34618c35a8bf4a838ad44ae7a9592a1a2544fa069aa922f8ab30cbf4acf4619569197e49cf15a94b2523e5f9391ce93017bc14559a6828bf1561ee8b649136997f351a61171321d9254d1708b64c2d7f25568d3224a0976a10d32ad5a22c89aed434915642d2f2ed4221da731292698ab34d5a4ed1742d432512f2ed424f54164c054a0c75089eb04df053c467aac19d0e20aa0c2cde31cf619e85d2c67bc516bf22e979010df3149616d34abf434cc91a6a51029ac1484a0e44d42b51425a9e26981cd6b0542592959e8859e269942a5242b50d33c5fb3516a95989234b448616d3176a114b48616c91ee254cf83bc447c9f42d92217396393f5dc164a177053c4368c2578f1458633987d1d4155169554b261aed21a31c732ee0218e9543501378f70f7929094167a76a5419c73438f63bd035dab496a7b015a8672968b0dec7080cb59e44c80cb497c14de40646bb5091319f01096a47254059ef7079399164950d12a7bc058eef55856a0a8e8ad255fb4912f89cf442dfb250de4fc05a6e5))
(br 86
(k 9 15 0x4245b93ed31234393eb50cf5592f16e97c4c4f94a504de956988922d1326a22d4a92a1d921131d33c9f0c92de4b532832f24b170c9929414ac2d7efd0b733e965d845b2497b4dfa1624ab4c9092ac98584aad421e4a898496967f1cca94ab260eed16a45cb512ac934c5f96a4a8bf5664b238382ed0e4aad449d2ac92920ab94ad52ad311621cab4892abf85bd440c9aa6f09678ed4248b558950e640c7367a1d6a26a529ea8916e55a168b26a929ea2a61a81a1c425da929ea22c45aa61a9564bbc33d7e29685a2d925588583da459e4fafc42d7e4d549678bf45aae4a1fc7b0eaa91162459eab1164f8a94ab25da12acf20654a1c9f2ad6af71ee379252d4bb43845b243dd16bf558f5504ed0909f4953fc944392a5fad53e1162fd23255b837a9445925294fe5fadc779255f8fda0a1c1fd0e2fcd34aa7c7a90792ac62ef1)
(br 96
(k 7 10 0x3bcf70d3216bf9285bafdca3bcd35e8c321c7b887778c3325ea7d5aa6c5f844b4d7a2e4f51727aa056a9f1053d5a63dc3f8be4fbd56a9d08727a9f779ee216c348dea21621c7b91bd497a160c30ba093efd5f86f06550616872169f1239290742d6af56983ea2f0d3dc247079e91786bd5921bc42cde20e6f4f986fd09f61bdc4593d8b83dcf56a0db354e436a0f3d61bd60a95)
(br 91
(k 8 13 0x24abf1255fac44957e69aa41fe4a77a842c5221d4829b444cea369fd4220e7ab24d31ea44c87509a67554bb45885fa455212f415223ac2483bb48297e4d897aa47f439f542e517e1a6894f8d32fc77aad22bd15645ced488fd3b45894127c893d4de76c145ca4a769eaf13f897c1433c82ddd727abc5163c4293413ea2e2464afd24af512244bb5a6a502e5a6fd20eed52941424b12ac3f4fa76b4dca1dad37a92313d504fe4f516808f10ba732de4fa49bc1ecfa2934f504ded306ba49da504769873f78c4c29286a7a7a9fe7e4dede06fb5b0e3e67c0e0a9d)
(k 9 15 0xb50a4d2d235ac945a93b0513b4961a187054e89b30c9f274679864fd356af119e33c9f34c4393ebfa388cced05378495425ab3e46e510b4399e4f885a1c4c4fe43b3c495925aa7e961424ab3e4620a5893e414f14a9427f139829e29d10567a2cdeed1150ed8ca02e55e90d3b436c14f14a8ef3c505232829a678bb54a2e45ca029f07d80a6c81a02829e2955a8a13c476ad4769eec92fc3c4b516ac93fcec4163e1535aa84955fb0c3c53b4756a2d5ca24a952744aed6204c9a9ad60a20a4a9bc5a892c16574b76b3c1be0a6990549482a4abf7b886b245aafc52e72d37a83956a64d2c52dca6f76c2c0ed52bc4fe494f53b5011db0b24af7578911caa11257ba557f23839ec41495378d32fc82949649be16080b24a19b97e69cbc24aa5285a62a454d4d7f0b4386f12af112552b244aafd9e1054e9426f07d54942bf6184393f45a94a11ea50a447aa74a08e50de40d261695558928ea21dcaa117e2fd36494d3122bf4f847c9f216bf48c9556bd0c345ca9a17255f885c95a61564fafc82b0d429520a27cc37889f6988b30cf71e295415569d388a5bb4bb0dec31255c8a5494bb30d422944ae0e33e9295047e7a9d61a8447d4f4be92b937c149d837a758612a82a759ef11253d5221f5420fb4940485c954ac91168f99e20b1f8584eb0c76a7ccf7baac095a5a0b1f10d5269682d3e161127ad242ee7b1397b4c24a9129649d53a0a557a25e378c39aa54e550afcf6fd)))))
(br 97
(br 77
(br 74
(k 7 11 0x40d6b0704f8789d58881b4c7f5a9ec26a19457a5a72819b56a3f432b3c868ca5a9b552990318f4c91fa26a9986995523f50520af54344f8f74163e5f99f2507b2b90f0f5583dcf52bd348aaf498bb56a8501ca8195c3ea74de3fbecd358872a06f71059e8fa4ebd56ac1)
(k 9 16 0xf783b14395ef31135739e227ef125e9fb9e0b0d131869214d5ee34d2383bd43a91a2fd0a3c4fd1765896b053e9053f54240c8190d87bc58a20ad30c542afc5886d548829b5770f7a881ad47d8b14160678a3c628b57a9cab716a6286d14d414dab57aa643de3a26af18689a8fb97a1c5abdc8ea1a9aafdea2d4c918ea182a143ddca0fab17ab041ed427290782883aa4f7152bf7abf49b4913e2d4b1729155e98e0f2b52c6061e2819ea874147aafc27cc719d5627d6a4344397ef5549350a2d4e531434c54a066716a7f36bd53206d829eae513e414da33c0d6e1ca1fe0afb1ca1f56af709f0fee55abd583371522fcf741535508c727e4caa46093550891a1c91bdc48e7ebf54a15ea4349aa84b11210cf50bdd0aa9768f11471fdf67ba7c7a9f648dee1ee8522c9199e0ea95a87ba7c78c358a0b12a61ef53f4588b14fcf62ecb160bec2c4b53d99e60bddca3f43068e30576fb06542982f75ec948e9fa3dcc723f038291d2f4fd3b4e5988182f73ee6abd17a214b59090f9abb441c91d251a4e8c74853576c143dd6a41582e58c85ea1c4e957050ed9aa0a2628d4b5cab186850962ed09abdcf14fad41e562534f75ab947e8a3a14bb7d855a14b57baf64a40c63a064e8e510f035a9b427481ad5a67b98e2d4fe7b22490a0a4856a5897f07162394a693f8ec0d6ac17a9c45a98a2fea62747baf58e31462afd05868cf3ed0f27aa59e454afc9ca46f716b05729230b5729eb371fb4b2473d0e598a962d67a791235abde0701))
(br 79
(k 8 13 0x8f2621e51220b0d47bb44a8f25fa0a324894c869cc45fc551e60bd4559a6828ee7a9174357efd05cbf4f53c92a47ccf82c0c9092a828828fa86bc482a82fd0a1415fa78a2d7f070a67a9315fa0e56c3f57ecf0f27ecc45fc1d0a2d467912ab2fd32286b520a40d6ab960bdc4968e3f87f9899e22ea39ce0e10d51e0e26ab52459e73098ad4da44b4d1e26244b4c5aa0e2d59e7319e449fd3256c1fb3550bdc43482c95a6254fe2fca117e95989b451cf739c1c2fc95698fe891da7e9053f4ed92a1acf42869c14891057a9179290d4957a951fa5a9ca1bd1182ae582fb)
(br 85
(k 9 13 0x39512bd1ca5a9722ec7ba2d8a8d18e2f91687a541c4a94688d5c846b1d4227e5f9b4cf25643d058f85f1dc2f2de579f89d678a127e8b5f9ed2afd1057b8bb7d8b9284951ce7d9de7e2629f8a163a1c6f092bb682829de3e2e4959fa7a8f563a847da561ed237aa547a8bd2268b1eac72548ea1a7aaa4de898788b0869bd5289284398f73f50545a543f5055c94248c39bed054a9dd9e4343d871399513ba3422b354fdfaa104d531a99ec777b87ed0c3699efb105679dc455fb2b39a543f6627a82e59efda1a563f4f789a2d7e8511f4acbe2559e394c717e63a54f643c7a895448fd9f97c7ba8e3f50573afc5f8fd4ab3d160957e9f73f216a09ce31e0b1f21a0cef5548e745afc255fa5a9cacf3ba64769fa69862aec51ce76290f39d2a8b868435192262685bb4429135d8bf8abf4404895dbed7a4c473a171533c428893f5015e8615ab4c92925a9a563ee7ebb29e7393187a2dca8f)
(br 80
(k 8 12 0x44c5d97c7aa0b1f27a4e9fa1077ea152a12b051234dc767dbd49ea2698a9e8fbf6063b43e93af529a4fdda40e2a29a76cfdea852061d66a4f47dc960e1cf3f45d038abf55213f2fbd42162afd63a1c5a8fb5d88ad1c838e78ac5c7a9fa76a2ad34a8c519f053d4fd0f54296a8127a16b1d1fb35898bb829b4828b57a9357ea560651c4150abb1055dbd58e8f0fd9f99e1ef354aca3a9f03378f541495bf49aa2e95cbc40cf50f554bf4bf3f0f55a9728f06f829dacfa58428f55db1c829fa7ac5c474ed3f42fbd50aa98790723a44e2b0312b6797705176fd738a3a2afd115474f5021cd50e37bf50aa90c57888f1e299215ea11b157ec5d7e8b)
(br 84
(k 8 12 0x58a14990e72f9722657e44adc808d37a88510a72a757210d429ca34dea9d1ca086c934dea993e9410ed7ab247a9dab5048e1ef541ccf39a652a3b4f544a1c789ce39e0e1e25aa159e2d45b841d0e7b97c439eecf42bc5723b4769eac921ae710733e1e434fd73a652a0de8521a83886a16264ab9d121614697ccf16a3e912b71ea4344d4cafd4aa6419f254c5ee262929731526292c1c256623c64acf7e9077aa157e8b)
(k 9 14 0x3b4769ec1ca2fe0a7a9be9a5e898bec4fe462a2bf9ac161a0df0515986a7e652d5da8522a435ca7b873cf50d828b57ab047684ace67d8283990d3fbec3f886b3d0739b9cca1fd1a1ec4159e735f9053eca3bd4ed2064f5f64c5da4c5157a905262f5a490528ef53b60e735aa3c0e63fbec3de47054a84351a95728fb2fce517e957a83d5e28b23a728ee41c879ce5f97d16c50bf52dea3d47ac750227a82a3af58189bc049f91d60bd5ca8f0813f881dac47ccf9eb9ce63ec9ec04f540c3db4c3ec2ebd69a0866d20e679767a734789cc3c5353d7ad2ce708f17ccf9e9cf0345a556a3f4f5434224fe3144ddeab547c0c404a5bd4242f578afd6a1ce5fa258a8b2463d582e55ba645a91229e43505838fb7aa1406f175cf3d829fa2d5eac14a89cc14ed0659a88197dca1952afd0f65e8fd1ed8e434fd20f054aa1431c957eb057241c609f43786f38982950b50e242bc69621af11e3353b61e2d50f0894298283c142161af137ae516315051cee512a3f57a20b5951dca31dda7917a63a3441d7a4152a458fd3b505639bc21d05398829ce0639c1be0b031ea89a0ae54592706f959cc37c0d2a0ed38c65015ead43d61e4c5f67384150f86bb44d60a87bd58e21a9a8e6fb20eed5e883c1419e839cdf6415ce6510541c17662f539ad52ab1478c508f2267b0520af50f55a9e23d4fa3c4f544a04738a590b0f39cfa4f4629ea82d24379cf0d47889bc4e71ce3783fb9c819be7b054488698a82bc5728b1ce21c40cda7f22d721ec7aa0b233e8d339c8b21e73a0a6d47b956e9d))))))
(br 105
(br 79
(k 9 17 0x4abf45ac14908b53b63280bfc8b96a12a5691eb52d84ee327aa02b54dc0c7f87140525a3892af4b52b8fe119445255a97e8f0b125a14ad2d8284954295a26a42a070547ad42155abd31bec4ee9e4d63e1ea56cbdf62027ad6c809fc5b95a5f8795ac7dfe2b476c650d17b010bd76c945abd61620a16af57f8854e4569eb2f3fdf75b15a868fd414fb928ff1927fbedea2d4a1256027f282415cf1f9f9ec0f2b5478ad2d4bf4685aab52a2b4b70ed438ed4aad47dac4435f6285fabf428850b52fd0a9b1925b97a42c3cc056a4057e8f17a40c4da1d6a588b10f57fad57e710ed5883f4aeff5fa841fe7da15625fab46489ec056a1faff5fa54da0bf50a149d20238af4588fb5fab438942464f51caa106172a069b3c8a15889a86d72bfd7eb510b928f53f5323d56a3c50b769f6953dcc4215563d552254852bc4352aad648fd3b4f515b4ec156e2144650f351194f49a465213891180b944c5357ea557a0e53f4bd2d842af498b9536ff1524285ea3c852b4b62f4f6fb5fa245f8892557a2f4b53d8a9156c91423d4a11f50e4060a136959b52ab512524a793e9124cd2abd24a3b5424fd2b4aac47e9414c5357fafd0a256950ed63aa449552bf0fa40612255da92af49aa5628f3d21d0525606b54787d1fa769eb2b0768fae57fd6d6f150fb2f5123e92a2d48916aa10bd2c4a4c16327a8fb1e4b14164a7d4287da329292abd0ff40d0b7a90b49430bd60ab54787fc64819faa122a769fa4f55b5260a8920af55b87f254b156a948ea2a22445e7a958285ea24ad09aa56e71d9258b97e957e80765fa55fa8acc45a95b197f84abf50d21a22e7f4352b050aca562f257d861494990954843892b0556606b528e7f9335447597bedeac1)
(br 85
(k 8 12 0x26a959cb472b63b98f1f21a8084ad04504a3257e895434512a5db3f2224aa2656e0a056aeeb254c35da18eada544fcc79dc4c92c15fa4d46396a951525dc844a98f057ac3c5e87ac3c7e9eaaf0b552dca295314aa0a8fa98a7c3487a9ee512b213b8990f5adc3c7a898a55db1f63c2c1425d9255cb949288fa5af4929095ea55fa1125cb949582b9c0b59fc54f51eaed548849097387758cd484d24809015a9db3f5e890d247696a5f16ab92545abd43b898bb456ad67f1314753cee2d49ea667f01728fd2661c49576a14988e580a658eff)
(br 77
(k 8 13 0xf54043d6423c61a72c1c5dc0ca78af2fe0e2735b8787da5476871255f6bd31e5e7b0e5a78e52fe0e4042a6b6f5878fd18e54bd40f6bd2785e9c4959fbee5e871ca394a998899394c77a872a8439562ad17ef51fa31e0a17ea931dea21d4117e82a347b2c5ca4da48b11eab531c4c56a25a98a857e58b94a48ed456323ec58bb4b598af4e22628516a54a643f6622d5eac10bd304ee819bc7d8c9569623957e27a41e62e540d6a7b4a854b1c285762349ea644fe96416729e9ed6ae50872fdca4b53da9af602ff12a548ad15b091ca994957615a4abf44ac9427b5b51cee4de07095e85e9cb314f48aa5424b074552b050875095a4ac0d6ae7)
(br 87
(k 7 11 0xeef541c3f5424c95a4a8a526452ab42554f3f8891629535c1cdf1722a52925768c77a856c3483c5cc737c2c509728695206b83ad52a5eb9c22e76a761a435013b4f554835a2476a3d7ab71224e8fd24aed14a4650d4f67efb5e886a4aed3d58e7b)
(k 9 15 0xfd3d4ed5284de1aed54c2c394bd7f87297aad284f61054544350afb21af14aac42158e2148b87b7fbf5caa124a4fe2a4d53f7a86f1f4fb868fb3fd531537ac2d1e27ef54caa50ebf1255e8bf15a131495da8572ac5423d4ad172811424488d569eae52f54a2b44169280bd450a0424ab144d421c43dc9513568a144b95321f6548e540e3240dea3f5121fb032a4e55ca9410149552f53e91299438404f53db942647b728ff42d7aad10b0f6ff72a844069a7a8bf8587d2d4f527a449eb3f4bc7da1a809eb5342d0ea947aec5897a41c83afdca0fd3b57a895287e9ea2c56b030ed5897ee550873a830521a3b51772ac43e8be529025e8c13b96c4097a5bc851ea80a0b39729ad3a13d7ea0a7ac0c50a024853d20a6d294fa414bb3885aab4d6e54c87aa248183ebd55272a643fce540e324bdea0ed7aaa48a9da7eaf5122065b1177f9ad72a52b6394809eaa9358f12a47a9cd12434fd414378fae55ca74818f53b55227a56cb6451eb2f72a844360654876a844eae5cab1439032f43b56256d7ee50fd5e8b972a943d56a21c3b1db5b72a845e9ca2b6f540c56e0e8fa02e53e88290f3fdea80b94a4a028fa27035a8adb95da9d3d84c5da9d20a415328490520af55ac0c3b5015a87ed050908589bb525568ff3f4ed52af452a2a2061b52da4a02997a8f5928ff40435bd56a3d50d76aa44c88ebd56a76a4a2061b5feb53b6621bced1f4a18a95318c568f5495014c9ae0e4148296c7a9ad4a2329ea625c8b542693730b59faa7071015a9db5b3db951eb7)))))
(br 93
(br 137
(k 9 12 0x2f4e51fa76a0a8b3bc3b57b0f1cabf1325694215aa52828937871478a51f646ab4a113256921529bd161215295a8b1cab50a1778a172bb4f6ff08d54856a42fb528ad1c5422d50f2a6a3becbf4c8a90ed509c51ecf18a52a0a294c51322430f45925294dead7888f0e26288b56a656a1da424ed3dbbca950adc789f68197a728f13ecbd40d222043fd5a8b15a829f6e531d323c4568fb44a34a98fd3fd5a1fefb72afc4fe5ea99153e846a3d721ff311fecf56ad5523947f972b50ed72c1481bc4829e27e9db0f147819537f93f54e5efb52a1c3b68e17a7147846cfd0e4fd3b3fcd64ac789da7fcfc4c9da849feef3d83c4fb9f9155fd1c5a9da224a527844a94b5282ad2fbfd161fee52f44cbbc16aef16abd38a3ca38677f8ad1fe899094722a5abfce28b0e2505355698e2249aa82c51caad9f88f116ada385a9b47da24a5a9a1c660ff459ed151de7fa24a9b3c7f93d4150d3b67e142858a83bd1ca3d8553679142b54a214ad448c52b462a2533210ed7787b226a61f73fa38fd3b446c55fe679c4a6ab)
(br 129
(k 8 13 0x2d448deaf110d3d67e3f50d14af5a7bec2e66286b9c265e233c4cc8d6a45c2354acf7d87ea9499738b716e9b1015ba945a9017298a7aa64f23ece711a2b4a5738f55ad24295f648d6b011ce5aae50f3d09b2655a528cf7d89ea95ce294438ef5b8f52dd4a9b1de628fb48dea995ac84292f52aea7bbe323d5e21ca2343fad5eb492e646395151330d738e51ca9ac345b62ef57dac4739f61ece71cb413ed422c49fad40379b51eb57a98a44a644289e9bc8d4498a1fe6f7aa948f837d048d16fb99edfe91872adcff9f8959f6851f68f67a86923ecfd10f3d07b33d0a47a857305)
(br 145
(k 8 15 0xbd1da2b5f70d202e52027a8ff434fb08943bd55aa9152639ca17a613ec416321fee57a8f5414fb928a6a16027d0ff3ed0a60ae47f9f65eab50e232ff4147288d8bbd4639ca8bc045c90afb44a946294a2acb1868a5638fb4057a4345fbd4869eab7548789f676a1c9a9ea92ac4868bf7a8f192aa4495f6bd56a442fd526383b4f2494f5588ab5fa15caa11da86832bd486a4a2fc46a1dea7d05f7a8fb92ab5524f444a7b4907117df70d07117df64f5fef51f72512d329ea448a19ec05ca20a72c058e990e57a8f539e1a21af1232ff11a5f90f5abd44353239582fba48e53b43fddb31058d25cafb1f67fbd4768bd7dc34e22f47a9f6e528e6797e878f1a7c34c705ebeec33f928f52d482b1c5baf442c341539ea64857fb96029b)
(br 153
(k 8 13 0x115304bd11260a64a4a4a2af214f5dea573844972a52847e9422d532bf67a2c2fc779bdfe1bcbf67a6c429122948563890a2458a34ee27e679ff210ff98a2a3959ebf45aac878ff10ab1485563fcab3ece70ad40519879ce284a9294ad7dcbc738cf39df721458ff2c43c4ed3d5630f13d4c5499087910d56ac59efb4d8869538c9ea1eaa94355b0f11243d4a2b5fe294a90b554ab59efb17a112e54c8891317eab552e74398c2fd162650e1328b2f8a12ac4f542e71ce8bafe2a39c879f673cbc7d9ce3d51f3fd572116e5486f3ed5a4ca1c728ff42872bfd5abf4485faa45cbb41fae754b9454932b505fc3ca9bed52729dead678bf1fefb0c54cb9d8273)
(br 57
(k 9 15 0xcf4db9cfb14973867d1df67720a10d67bee8e4365e465011f7497fa2c52450ae5ce0e2e50e289132c17fcaca597e1fa82cadce28298a240fb254cb042c55acf7dc5c2b5322b44795a4cad4e722aa19785ab3cb72acd65652f1ce97cf47f931858b597d345b91231583413cbbc728fb484e5678e54861633cfd2f467b95ce16a559ce99142679ce2dc99559e5de1630f2fc5fc543ca0a438875fa247397ec10bf5493256b3e2f4310d2f61e105404bf50b95fe264a177817ea172bfcef0f12843bd017fad696558fd14299738872c443cbc5890eff7d91715a54bfd7e6d988a92f4ef152569431715e5598a56943091fe39d7a43d560e25cab50efb1de99448ff1ff053ec116ad7fafc31532e76090d09abed2554bf4ed1fe43dda17292aa5f677ab4265de3fc9ec0552b520a264ad5a97e558a926c929494f61a9973b959f53)
(k 9 15 0x479e4bf1218797e7b10587854bf57e17e829628f1da82a2df6cf13f4db9c9f97a242892fd8e172792c5de41482a247e9ea5e9ca77a34ee2433f1ea829212bc3cef51c5fa0acf458b12f444a7ea3a16e51ea3d562ef47aac0f643cf5057f88924499212b1558f140496a6af50b53c4ed8c8ed86a032f1da24aa531486a4aad78843a6c449829924aa57ac8492a1a24aad7889ac3525769353b4a5305eab11ea8690d132f5a489b2864a2149980c161e21a82c944f5217f9fb3121221dfa2660a8920a26b09568ad7eb3c62a4a7ea0a31532c173867a344150a890a12959e8b0797f852b04852b59e9b1322154a18256a9562224c1738284894cc15217f85c912a528490ab59e7f0ff4d8e74bd0f3fd5a2b51224a80c3c42bfd4a294a9152ad67a1df633c4ca4258aac2b4f58b85289b5a98a4755af10eda9a2ef5908f13b48bbd5623d443c5e0b0f21ea382b61e878b9211164dc1454a1cb167bec58a421424db960a1faa943b9e8663))))))
(br 85
(br 137
(k 9 13 0x2545ecd47d9725fb94c50a9b957e4e8fd54cc421572243251414795a3dbb57a62a947e9da77876a155272b3c99a7e1fb33494ed529091daffad87715a2fd0ae51daa96792b05aa3d4abd0b57f97e11eb567b943b452d1eb567bbdee5b07b9e8ad928cf768c52fcff20acf958b9172fd1da254b97ecfc9fc544a895bb4fd5ca944fd1e474fd3b4eecf5493f2a64a91e3f51d42ae47f8ff8a8ff9fb147683bdbd274fe9243d3fac9093b456ad6a6cf7299c14aa0a564a2948e9fa891ff331ee82814caea17e94b25428a5224414da44905529dd32c710e7f878b14ae10a475e3331925e8fb6295cda0ae18a579dcfc15e7673c3c43cbf17e7b9dbdc595da7e84295b65728b52f4e72a47bd2e6aff988829338ec3ce717f470e59ea0a3ece7505059abfc5ddee1fa72cec7b98a72c7535879654d4b2b95ff311417f9351a482a6b411db1da390d3f47ed047e9e31d99842b243f4ed42af4c52bcfd12404fd3fc878b91ce89192ad7fccc4ee1e494ed18e64bf67e570ee27a958fd4666ac9479de1fb417fbdd4a1013c4fda3afc2e5da3c505505fb3f3bc39535a393599bfe2a8b)
(br 145
(k 8 17 0x2fc8690d5fa542161a7a94aa91fe7daf4678fb5f8f1404f507b9f6e52f50a132f554afccf3395e2f4951f6bf12a4355272b3c56e1a1ca5e9e64b0f39d4c5789d2025ca15ca1eabf202869eeb95487f9ee855e824a857bafc728a9436aecf2b29885ed4c859ef57a485ec2c80b3e862f454b9499c36b70f1523b5355e95b72bfce6771371caf7678acc9426cbd7bd24404ed67d0c7a9015e8a9728f12a61b5b878bd153212ae404a9adb95fe631da9294d4960227b017f85cb94a926a9ea4abd33caf7dcfc43d0a2970f4c9da464a091d4cc045fc95ee4648288572c05fec71599294f50dda3b6b62dc4da655e24a26f0b76a14ad8c585a658e0956498a992dc43eb7211da4961e2830193d2c5aa4a3ee4e42e6f5939876a4aad8f5475255492580a149296aad24a31e5a54892a3ac780a65eeef)
(br 57
(k 9 16 0x11f4fc2c314629c53e405ca31495afd2aff1de4ace518aef7fd0c2bcbf7b8464ad2fedf434ac5fd6e1e3dc5692a5cbb63e424ed4f462bdddf530ada09f62b5da2bc85bbc9a9ca4d54177bfd8a4850d0ada095376bbd9244471116ad2157a0854d5f7530ad9ea6aff5f9333b5413fcef5b85ec2c6297af72171f21640480a54c51dab93243b642b7a9c3c849f6bf0ad72921648e5628629c501101879f6955ebfc1f6c57f87bbec9ec245bbb6a6efa6a240b93153e3ecfd5fbdc429324056eefa98f13ec72899a55523ed7222445afc955ebf5ce3b50d1dabd132324ed42bbe1618a5f97a548bf4acaca6c84596925dca0dbe9ae52563d4ed778b112abf7287dafe6b437fcc4869052f4bf738952f4c51ea31602e57f85c9355058a852dddf151722155a548ed414fd4a89d2d48287fcf5da9510a3b52aad90882a3458a0a9d0ed17efb42ab492a66769534dc54d1df6958685fc3501224429623fc9ec056a951ee4cdfead7284ab24b912aad07fcf4ad4aad5decf)
(k 9 14 0x13f43c73c7c47a1e8b2bc27d3f458629eca557cf45c98eb10adc3de27a85691233cfdf72119262a0243c9f3d8852e4c5448af31d4b052027e96a404ef8484ac3dda2543f52a8b7d87da54af139479254052b42a2e0acf0809eac94a8993ed8a27c6296a2a48564a3c25592629ee6220a7ea146298e991053f50a5c98a153355ebec6397a5cbb5122644a87780c3caf1da4c90aef072ae4bd8c9ea404ef64a3d4a4148290542ad48c972ed67bdc778a5738ff1fea54568e1527f8f513242b14ad77d34549de42482ad5cf3f4563e112ef1ca9094b485de852a41e4b1778ed90cc431e927288777a0a3b46297256bbe42a545616202771da92a02e5152af2422e60a3957e8b678ef394bd23ea385ebf5ce3fc7fbc4e73ee7a950952b4c523af5878ef8493f39df7210ad3b6127dac48f8c93153e0da9510a892964272c144950172880a0a7fad47fbb44d4eefb4a8ed579211e27d90f3fdda7ea5492a027d8e57fc1516cf31d0c53c47d37531fe3c45052a80bfd373f081215ff2b338bd14a19f497eaa48fd4c548a0bfc8eb3d0b2b15a42a7dee638396825f9ea50602ff17ee727a908ff33dee39c7e9caff5fcac486162b47aafdff434587eaf467bec78a2a7eb9c678fd738950ad4aa2dff3d1f63ecf51365052a671eaa91132d7fc8442ac46786398aa5225323fc7e851282a94069a43e3a892025ca947d93695b3d0af7318bd0f14588d54ae4117155e91abf1427a98a808b53d525435e254a64439222951611721435e2ad1ce31d012e54a1733f18e8918e5ca94cf9090b3fcc733d622a50113e639ca7ea023d4fd54cc4568fd5c8fd2a64acf7b8e73fc73cfc638ff39d17151fa869cacf5fa14a733))))
(br 77
(br 129
(k 8 12 0x608ff6297b193c422c6f60c1485a3a8a9fa82b247894232482b04c54cc8c3f4ad649191fac9415821df233243f52a77b9d7b41246508ad64a0a15a465374f5de2b52abd73c2426abd116c1a38c1033a1cf77794f37af646242869fa4d4e24a90d4f5debd73bec29287255ea8e895828f716e1ad154fcdc27def01132956281f5de2c4f738c64428f69507b2de7b015e89f3bcff1fe4f9494396c1c4efc6bdc2d83ccdc478954293d474f25b4f88d2547d37cec3147d7283eac5ea77adc4f94b414957f88a9eb0b77a2d82b5)
(k 9 15 0xbf1fa84a4b490cf27dee76c8433d1616b053dd3ee51422f492b14f55fb1c4fa1a778cf192ef9b9533bc77a161e45442932a95f90d484ef18e3dddf371ee7298e3ddde19ef754c3c5ea1a8a8fd54afca7330e54358a23280a4a5490ab55e8ed43460b944b5febd16a25592434f55faa6a620a72a4af722aff152ed638c71322655256b243e992495cebd1ca7a90d8aa4ac117a4552524b2d60ad5df2316a39c9f629317692507b27d6ac507abfc9f5ab05ca314c111656952c9868b13dc4aa42c923276a02b539d7a15a5ab2439d2a7baf4728f5495920f5968de795ab05de731ee1828b1daa9678a525e152afa9a7c0ef3950e5e99ea6ff0a5458ad54b3e663c4852a43dad44f8f627d5ac5052ab5165a86b0f68394a870f644a54f742852a0e8b19c83bdd52bd1254bc97a2d3e3d521415fec10a560b3cc63fc2b5fe73af489147314c9738f54143d4c5a9c843898ae57fc1c1de72bfea654cfe7b9ec3950d54e8e17e96d4c7b979213bcc52a6e5096d4e42f5415fec113a4a87eafd522543047b4ac356212564a543252b2112b0d2a6ef56b3ce63b460bd4c505fa55623c55f0d090a0aff608855fb944a9ca9284f2fcf742af492a1a1ea86afc76b3d3224acf56aa4868b524aad648853dd7a25aacb952560bbe46fb))
(k 9 15 0x16a2160acf3dd3324a9ea4210a3d9f4ad10a2a51ecf5a8788f64494aad6288518aa507197a42ad608ad0fa808e285112a95e83694a3e9054692156ce4a907e98a5a9c45aab6a6f15c98c979ee15abd13597ae6622e60e1c47d0b53dae59e20a7aad435b145bd4782ae4ad609cc4f9ce2a59e41c6295a3dcbc60c5c2553360b9c5a886b052acf39abc7b878ad47eaa59e0a95ab3e661ecff39e26224c122e4b0a941cc173907438428db073053f531fe979ee7b1174d56a135a9bf552cf39afc8091d11e4ccf542405190f73d3e91d3d43d5eead648b54148927a90ab58239d190f79abec1c56a649f7015e8e73bc6496b2114b5a9357dbdc3041ee7f495ac158a27ac12b480a2a8ed2c26ae53167a4689acf56b1923a869faf10a1a3cc18c94f0b53f4e260d1c388f660bfe570501fb49a3cad398293f20b479abed720ad1be7b191ca524ef7ad2c7e9ea808f5778ff89b242e479a590d3d6422d67a51e26f11123fc9e9733f4e85cd054a256710f2b94f8892e4a567c1431505a49de89b9d6f03))))))))
(br 125
(br 131
(br 92
(k 9 14 0x1a48513e52ad44f946499e44452a2957a7289389321ca39cb9511b2bb43964e4be2e1cb279896d207752568b9bc51a9652fd22e49c34e7e93c6424e4e91851926ed8cce5ca24c24d469527e146f74f89345825e5ed325ef712e28c8b42cfeda7d0a31752a24c6f4f8ff1bc9345a7643050a5bf54610ead14b4994afd0a3528a524d5b21458c32169315e519a62bca310b49b4dfb170c339d2f518a3a695b214a83f5474b11651cfc618e64fcf72165f8f33345cac1167b16aa33e93314aa324d5b214f851926ad09330e7efd09f33d1621d266193f51bb5521528722caf11748ce743a8c998bebf499bb506204ed51a7c28cfa4655a175fa22caf28dda93728f711e49b4c499524cd3e8b09f4191649abd7b251274cd3e43d2752c54ccd5e27c9d18229b274e9cc3050f97a8e51e7e976189f24294c0c42e4e27e667309f6292772a5c4953f4ae964644aa347999abd2625e419274b13b49c3c42921414496a74b215273f12a27ce221c950c637afd5a126bf42ccd0345823516ad2a44bcf6af2664cdfe485274ce169712e5493ac312a0dead99858a7458d34879f8aca9ea5cc49fd34ba93699310ea4ad244a9cb4d1ca3c52a62d44929da4cdfe4392551cff1fe9f39d274b0f24b9473fce74989761a144e890c1498ab27972ac5470d)
(br 146
(k 9 13 0xfd6089f9f56a5e850953335fa2c6792661c3c1c4a11ca369fa9b1ece6304bd16a3f52acf418bd3145ea5526af1ee182a32be2e3d4ed3f5527c8a324c28cfa7eb04d3728c314a57952d35e8bf0f615a5ed2d26af1262f5fa4be12d325f0fa9a3c2bc99a6c42e66935e8f758d3345c99be4e6324b524cc32bd173e6723dc30e570f067cacf9569473309b28cd34392628d873f54ca42c506498c117ee52b472aa4e6214288ca24d335fab432887d4c32ccd7ea9458bf25e9b0953990a9310b49ab421d7e64986a96992312fa5867a2c67a5666730c14a97a8317a2b592d327e4ed539990b45c9fcee96935784f95abf09f24d2a56b0424cf2c504fa458a1d55a4cd274252ac951c3422e58d3345ad59e27ca31524f94645da6ad16a5289f56abd921f2ad0b5459ee9f09549abc53517908af7ca1aa36281fe7e8b1ee1425ab3c56a769f45ccc136cf27e667312a3dce614b216a6ad4595e931264cc793dd3e14149d2e2ea31ea21d1722e934a89356b4d7e24c54c3c54bdcd31ea7b92f93a8d86f1)
(br 134
(k 9 15 0x8f69b0c1eda6af0c327d821dd8aa3116548c334d6225290a4c17b2f3db4d5e1219fb0c3eb044fe429989f93b15462634b0936097a28cb161cfc28cd3a585190a599f842966665844b9533132afc549621219fb0cc1519f457899a5f2120699ca546c5b697c414f5648a325c85274d302367ea37a8d342aa58610a18649a8cfaf516228d1ae5608fd4144c8a913422d52fd4684caa4faf511a2347558952e516228ce522cd354a157e2bc9712e34e4e8f186459334bda6855ed246293a3951a484486068b5e899a069f24c9b11a60992a3568999ccd30c94fa8c828c590a4d5e0e57fa8c3fede3ea6c485ea8292172a4c57af499b3c23e4e28c979fb0d62712769998643cd320657b3d6223445d1aa309f42a0a27c7d215ea4ed0b45d2372ac58225c49abc4592e4ed5e751274cd624ce42855ea0c3052e18264a6c216975e992d304ec0cc13f91669a4c266730e6429e28b4990b22e85a4da6bf5689b30c81a1e6797e12727609cc678935f9fc5f98697159979fe4d893c2d8622e7f5f8a5a4e731fd26d35884db24459a6bf10ac35486099e7311760a0cd313f9493f90a4e4eca4aab0b33e66935783d9fc84a763a93cc509f9983db9cfe2434b4ccae2434b49d3349afc4c91a11aff3187345d3e296ff49b0411a64a1329193219f85793b0d4695)
(k 9 16 0x1e27fc843c4ff90db44253a1872740c1664230e12a3948a37f8b5242a378a547f97e48e121829516ac513d5557a24d8a9d0ad304bf4592e3041273f12733aa8959eb154612ab52f45fab5a6ff9096d2f460cf46097e4bd7a8f18a58441a14979c57a9d8cb94619528b887a4e95116ad5e84f5524fd2abf30c99af62210a4be1e525ee93af44793a23d7ee58cbb42630b12ac393a2e17aa5256818a117e2a5865edd69227f179ea5652fd12a5f87120cd35a8f73f46292b394855e27b171cb191f3274793948d191f32716a61867dbe322bc5192661dbd8b214e82763228d8b217fc146187cc9e0a2172724e81c8d179882fe4ef91466199f0305fa2c54a8e7e11e51b0e07179482d53227caf608a31625d948cf1525195f237884cafcc50ba22cd34cad5ff3d0935f99e31449afde225c4cd7e8b16a5fa8c5a97ed37fab41362d546ff0977fa4c418937fa7d821465f07fdb52671628295829b07b41abc9367897a2e4fefa81146931ef2361a7642f5))))
(br 126
(br 139
(k 9 13 0x2e4bd04fbc4c6bf15e0f15694c8f5f85fc04ad5ea4c2fd3ed307f19d5227c4e9fd72c308b5f84d57e9ea4d5e2bcbf2e546395271ca7acb4434b9569ca4357b355d881a7c5e8ce45878afd3d57a4c4f65ed310d5f9355ca8e7e890fe29d166988f3c54620a9320cd313ea3578af15e8312a56a068b34d7a13e8b25ed302bcec56c95ce69a8d724942b50e51ca492a2651a5ef11294b55b3f9133788b28c8797ae576a5038b94bf14ab994889b9472ae65a256922fc9ba8dea0df290a325692f514624ca5a8e52e586894a6e8d0c35393751b94274baf51027293a275374ac14518a37a9374a52aa59e8c30c3539614f9cc618bf49c3c4fa1e27e968b0e64149541926af0a5186955390d4fb4c569024c92652a0a2657ebb0fa20482a4d2a282930eac95685cb9c409729f52a8e4ac10635f85f98c38a4d7224c53b0c4968649afe1e10632ae447b0c5252a9eca60609539d0c4aa0a930c14aa0d5e0859aa4aa911a2351e49ab482a2697a9576cf)
(br 134
(k 9 15 0x2ed12bd0bb0f28925d7a126894acbf5ca1433c976197e5da645f97643cab17ebb4489544c49afc85b4d2e40d1367ab42359e2fe16255864f4bf24e954fb049f93b0972e55661cfccf89851e6227d821728b67ccc4fc9c679a661956122ad2f5273f5f85da4f4f08761c3c4987f619a73f11387976cf21e33e7e24cab27e4ebfb594c81a1e34e7e2f4c333d2a1769da4c9f17ae71a65dc2c9f8654ab0e960c19bca43066e3052b2b0936097661c9e7a27e4490b60cac42d2661c9d7e08b1d67f2d2065d956678cf25c9d61cd43250f5599f3b26e93c2e268f1032072ba78304bd2b4b994c0c5592664833d5b2d88a6b139f8a5a1c67afc29d8667a5412d3c53ab912aa76199f3506099f294a8974c6273b8784ab0c2e4bf7389512a9d61cd43c8bd3052b3b049a553e578935fc2e4e7b129938b93267e15aa717e9faac5f9828d17e4d57260a7e8e2aca79ec4493156a7c15b273db24276ca2551a495114fb06764c425e268887aa36533f49d8617264cfc3266a4b8b926abf09d9ab24f72773a8c4b95e2f4cf12e39b06664fd0f0a92e61ecf14e87c4c2b5725e8896489f608b9152bf67ccd161128733c4398c424e525d0e10ead67ccc4b9164383bab59f135d8a730453c3c1f5522757226cf553a5c72982bb6187b09743aec889339a9334fd0eb927e3d8754bb0c6188d40a22c10e721e7e13a84c9c4e85756cfcf660b254613ead2aa4a8a325d862fd0eb909f56b2427caf3d89b2bc9f4489526cad524af4cd2ebd24a7a8539bc814a856c95114fb05a72f)
(br 137
(k 8 13 0x55aec97ae422556bf33c7b93ac30a311a930caab5c89a90aab5f8b912e33aad9e25c50972534bc508655c99ca361cfc2ec98ae498b05260b906d32a766b3161947274186654aae59f031352633b87825d72c305310ead1ed2e0e25694c7b45aae7e22c970f64c43dcfd16ab5f861cd42eca925ca58090b56cb49d88b2a6bb5589d6194749e173117e9aaa622cd39fc951e172972a68b17256b4cbb97af44797a608bb28d7e15d7221eb99d8970ad87a2c479358789728e7eb920a28e8b4fc7bd4e6abf2ed56173310b993c14559521953a12e652fd733561893a3e1627ac3177534dc3d8de4d5121ec5da1d5a0ae7b176875fae65ee5)
(k 9 15 0x568ab5f98660a7c4d602bd049a855617f015e8a6aac55a5d7625586e509394894a55566199225e7b5e89525e4aaf58267c945f92a172a5262a4a565226cbf17f5392893c145e93111ea55c825526af24a9f60bdc55895949275cafd2f959294052525ebb252c30c396a4a2cea4a5c4bda695a9652b90b914a4ad2652073938ad2e5ee9f25e24deeaf92b05cb0b0c372861a9d7a2f4b90a530ccf9aa17251723950b33d5b2943894a76496a6ab24b0b1535592b85ae424ae54ae16c1056c0e52cf0ca9290b958a7a568f0ca4d87f959ee52c34a89495342d722533f61aa45592d49616252936085ccb492a625cca586e5252256921573b8093f30d0b92af5ee4a44ad123dcd413542aad7a4a47f54b0c12b4910ac39ab3c252934a92d495294c57b0b5f8bf33c54d7a9b2ec549822a699a6d7a2f576630cf549ca12e44a1c26ea67b5e9cc10ebf728af26d7ad30959eaa772853ae57a4c4aa92a9a8bf729ea9717e4db3d52c397c3c51a0228c874a9922ac4598c9328d722e497a55862b4b921e999312aab997aa66a26ab92aa1614ba95355c93f15352bde032d097214959f9335fcc480a621a6408855ccfeaa4c5372e66b2f5e81869b4acc44acf60614aa74c49ba5e5fab44fd335f87313f036090361a54558c334caacfe5e2a53513f54a149fa66955f9034fcaf82ae65711))))
(br 96
(br 134
(br 151
(k 8 13 0x3292ab199a5caf15e1bc632be667304fab4a714f0f318cf0853c97e9f192af0bf3fd114f98e66192a789a2c1168d2c49933e2652d2717a588af4693333398972a621525316669b17aa731aec3246553a1e1ea4914e5f0bf4b0932714f0f4b82154ebd11a2654ee55db0c2fd5a2b51e1335eab44aac52e494950957fac492aed361ea0fa6f2052ac3538b7c24aa90264c9c56cb44292b334fb4c1e53227ee54685f92e990d32ee5a99a4e84a34c62133f192255034b06b4a93a2749564c9c255925bdfe88ccd3e3949d192951ca8d6183ea5a3d5093087292a629326b0faa74bcfc53921409924b5de84d2c7a98a314959182794e2ba549d4089564c9cf6a3)
(k 9 14 0x10f21f2b09330dca40c679270f4aca4415628589334d3e3949541587271299fa1e30c20c935897e9f939273d441926e50cf4b93e3144cdfe8549c844fe4230c9f24e4f050fa5689324e9f5cafefe530af1fed390877cec77c8e0633d214ac4bc8e7e12a72cec40d267fcc481903215272b14b4aca61e34c69a4c24c98b4d3f0b48c12695588971fd4ec3939ec43c56c0c24e0687b965210a5dc3c58a0b039587ca76931621dcf94ab0c34d7f0b1a685926274951b4c912a36a4d870593a3c40e5241495938408594ac9e7602ca542891ac593a433b4f8954dc127053e52b276185f963271de4a94e94aa33f07d9fb0e46095394c59dc840c68d0ee93948aaa4c9f90ccdfea318624e1e26c5895a9317e9f69885a6c990ad58a4d7624c49abc9b18a5e90a9f1362153e32448afd26ad29891cfd0f2760ad69a7e17273d9132c4bf2261768558af44989334d7e32626ad21224cc956893a4c4fb4d7e954151e126c518648d7e950694988ba7d92ad51c945f85197ead92a0a0f6af13e46a8c46aed8a24c9fa7c24c4a89362a5e7e7b13f4aa8e4225cbf2bc9f1fe4fa8e6633c9327c5767627e9e27c16d2a8298aa79f9ec4de0a8f12a62a8e0711))
(br 122
(k 8 13 0x87c944bebaa6c648ba1e4f6722be8615e69d765f2115a8292f4b5ca1ef0b40e321272509f3695a27c7d9ec9d031865194a498ad5dcb62e1a72d1ca81c643964a2c52f3965b0f26243e4a9e8af126bb96c5ea68f13ea19034e496c860a30c4b5872f87823ea3254e42b64a96a7c49e4a2949f96be44b53661b961625a4b526af40cae9219ea5aa38bcdc3d9263dd0f6188bcc52d4644592f2167893c5d1912652c853e2427cc3c679864fc650b23227ccf908cf91c167212382a1ef9146918a334d4b211471797a741270f45e628c88b8b187be48ba1ee59689314e295365d8ad4999c699ec3ea8c18d334589752d335189b25c9f69cbe42ff)
(br 130
(k 8 12 0x4093f37123818a38ba74e52127b88b34cf79787b9192345d3a48c91a2f39207114be6e9511e4084d98651cdc2be564d8ca294af479b52b250b527d0627cda234e557840a34819b44e51ae5479217f84994f17044a0d0227cdb0313950d061fe7b204a1a7d4f214ec641366d90a0626ca3095579029312f26d2b39a7e6e1bc931033da9c90a4649a8c81852d0d0649d03499469f4e813a9f51977217fb14729172730346845e7249e329f27295067498cf27e9345814d274b25e299bd3f214e9210b290a7c52b965ab9)
(br 114
(k 8 12 0x14d0e21c6168994b1fe49c3eaaad097abca346b149b85fd2e273d26e3fce32d24e20c93578ad5d87d126ad5188128e9fa4e8f8989f15abb15aaf85c9445e7a2fc9b9284d98651c9456d0d2f9b897c3d3d085d352b4994852926ad18627c9385d341bd3e2b52625c97aed4b2d5c92f1760bf4292e9387d35ff210bd978bd928bf3dd2fae8a1c867a125a3c5c519872f1397bc2c51c40cbce23de1753478a72944094abb14ec314e56a4c20497a94f614653a058642c71495274b14e56a5e6f17e7b8c3071244817baf64a9b948a324ca512e5192639d2f52d74518894f8bf48445ce35d0fa42c9526ad1461bd3e2b5261e497aeca352cb57319)
(k 9 14 0x9f45c9493b130818b85f14e6f8185190653a753f19028d3a9f97c2499a062d64294845d5e51a069325e51a7e6f11147176ff8ca2215e3fd621df2fb2c6444513aaab4ea2268f216830934b834e5e89bfd767d226ad5289f15a5cc4445d4a2959e27490ae4519a6ff4f8a533c979469f3fdde25c9b274b7a16a3a3c4b869ac536ff5ec656a2870b39d2f22251c5c8ca22274b90891d52e4cd46ff90a7c7f85c9febb1fea388bbd8b2d1094a88f9689b14d47902445729f29a26e229536845c8422d4e51c5cef3e8a50f9499114f9cc45c57a7e3281049a2c20cda9f8cae58a24e7b9a63dcda8f222b9212950a543d164ac5c459231ccb14d8bb3dd134792a51bbc4983f8de8b12a9311649a7d7321049c26520cb0949d1ef9568bb1174bd4f0f0e24aabc5384be56952b53e13e0f295579cd2621457a044f92f48e12859cd37370b14bd7625f19578244818ca6c1ce32937b897aee1e14e57b24b584ca45791369837ab4b15d8b0c2d1313e6196297a27199391142dee17711879530e753893589f43799242ccaad0ca9584a3d7b25)))))
(br 136
(br 94
(k 9 15 0x4592d4bbfc5552e871566995e0ff52985160939aa24e6295765712daa844d7644d2f2d62a343dd3634c8b5f97612aaaa2449a955e4cd0d22677cb52f0b073578f74fc3694b330f73694b434584dd8b2d0da3acd52e9f15e398874b87313e8929431a5d161fe975d89b25c868e69f69cbc8ca6227eab26c53956892945f93f909197ba7c819219fa1e465eec309726cbb34d0e25c4fd337fa6cc64ccf734d3e2e5872f9a8ab14e4f97c13f32a1d361873f5593e6d085c3d562acd35ca964a4fc5f92e4f84bcd65f3340e1a850ab30d2e5788926e979cc295122bc4990e6d9faa461a5da64f4234c39fc4c30e7f2f5d9258488d2624ab0c96a6a4bafc398c654d351773f698bb29d872f87897cd492a6a34e5aa525c46a5e22c4598c9324ad34fcfdee2948d26a9f27e25e6ac381a3c90844cf509698932262bc9f24ca7212ab3091324d0a8b11e5c8c242b4c1a66b29e5e979f929484aacbc56a022b6524048915d565ccb41534c4e69b07322d5685a1855a167f250a761a5f3587812f3f69cbc4d4959e9358c93f92ca430e7e91aac4be3212f39b167a202972d4c59687327a808858cd744aa0262a5e6b537b82b93e14e5acfd873509f116a79fc36067b)
(br 98
(k 9 14 0x24305234908ef27c818ab7ba94999ef5b0bb7f8ef27d573f9aab4266bf4165624af777836bc5554141ee9f9ec429766d559721ede3259084f987213dc40c16074d0bb448bb529214b88b957211ee12eab3c67e9f1ee242bb25e8b9fbbc499ce4fc0d5a45c9fbbc4fd266193f030fa3fd13215189c87fc852e2bc97a2de33f0ab4e5de54cafaa691bc642f70f19d8f791853ca44fbc67f033dcf44bd2e4493228d4a3dc4b8ab78cfcf60835d946a58b88ba8c529214b8295ff2151ccc3d94a3c66af70b99c8ff0f6b94b8591c47b78cfd3e1431ed1650c7b4baac3dabc242ab4caec97a463d84b9773f7fa8ddf2d07b5784c92f48d46bb968bf2bc4852e9f17625d1657cbc46a5e3fc974fa8e6614e7b28c3da2e0617649c0c57877a26ad4b8ad12e995d94c4b8569b497458995dcbc4f94e126ad2ac89a06a74595e7b10a2448d214a2176ff4488d30c9f4b84bcb5033da8e7f0d)
(br 90
(k 8 14 0x25669a94999eecf27e7b12b55869a7cf6226619a73f47923071619a73f4d9b43ddde09b78956712e6421ec9b2fc42ccf30e1e99cad2b4d2662a4ca3dc4d976699873f14aa32427b3e89f87399b3c3c5ee7b4acf413eab13255aec23d3ed33683c52b3f085d0e1e226f19fc84f63dcbb67ab44a9ee256ab2e64223ccf11f19232b981c142951e51825d32ad12eb9908990f63692e710d37f91e7d1a6ad0da12f3f4ce6ab94f855bdc25d1651ae42e4ad55a564bd1328dfebb7785299e8f1a621cbf7f8ff5193f1949fb4d1f01043aecda4b99ead12e4f883176699b51e25ca551ae5532d22e33dde4a890a5c7b156cf568cf30c7b176549ee1469f1463da2c6d204a99f92b99d8572ed)
(k 9 14 0xbf11e3dae516578c32fcc951cfc2e516578b90ff4492ebf51ccc28e7e4fd521ec44a8d730317e28cf75592d40c7ba06955c8739567faec27e5a12e699ec9f90a06b952c144397e61878afd9e0975f99f331a62357661cfc59868bf4a88530d123c54a24cc328c3c67e7b22e779527ba6612e9f14aef14a51aa67f6113f45e9e4fd7e4fd0f9593f43cf6595cbb4678f1484ef52890a14574b225c7b7890a955f82ca7cef2a4574f12ca55722ecd34849bc0c2fc97aed124b99f330d3978d32ee4212643aee2622cd30f7135f87b51cfc69a5a116bf0bb26e5a26e42759f83d946c92ec2ab3e075517e5d93340c97aec44e7e99afd1617f3369a1417e4862649a2ca39f8a39983d94645b2606951135f97612e4fa8c5d9815a51227d2e67cbe6644e073586877a8c43aa422d5634cab5d9b48788512a4fbc67e3dc4ac3c86aba2e445aad0a1230d12777215e33f5f82548ba1a5f0f0571a68f2aeba28d0a0592aa2c8578cfd927b21e10f45aae42485e222c9f5c8ef5da9424c8b9cca9878bf7b839a4d5e13326552bf1deab5db3e4aad))))
(br 146
(br 81
(k 8 13 0xc59fc3455bbc30cbf42a72e51da56a1aa91612fdca7a872a849517317768e5214958690d1def71728689555cfe465f04a95b2712a6295b3f23256ae43b56f97bc64214b5ccbc84842afcc5558ad10b195ccfdca778192ada5cbc6297e25f4d56c9c3253610b235f896ae4bf212c956cfe1a7b1ca27e96c5dea395761f486a557e126a12ac869e249d5645d3f49d26bf56879143293c4789f41eca73c97e212bf4ac3415e93788f12128ba4d4227e8555ab58af90b99087c9f47718b3d1dead89826ac5789355ca7c73bbe3223c2ecfa628bb324d356bc49688125a76a7e3256ae62ea5)
(br 86
(k 9 17 0x122ab2bc23c8b558f71ee3fa4c8b5f97a4350f39d0b28ea990f23e87171e32f5d823d7e9322e86a7da621ce70b99aa7c438e75ea6c21b3525e634390d73aec44dee273354588c91f355daac4650d4fb4c8695678843522329e25315e465a68f5f8b115e69d4d7a435194a486b9c21cf5486a6738f158c5d76939f857af433aac2ac879fa5ebb919b43f8a113e5593f49bc5161e29357823d1324e7e8b0de49abd7a18c55c4c9349c24e8f49abd7e24c0df1744d1622e979950e9910b4793f439132fd267515624d1e852669392322e939f858c2c4991e55c4d4221d0b2ac23d4bacc365a51d234bc4394749c4c4393f49c5de26d5dbe44d95609f42d7a937b8fe2ac8ba26f12f42ae1e45d1378b244f91778ae5161929357885a5457c5c9f13ebd69877c2c97c3cb908787aac21d215052f8b8b144d21778872c43fc4df2f15da9486a12498bf2be2b94eab8983e4e72f1273f5785f8e6217212fd5e939384fd571342d232269192378b14466520e72355af5ee286732b626a8b53d4c2fc89a9d172f0e654d270b8784fa2686cec1314fc364f0b10b45936434f14f82457a4fd345be3286cfd5f2f699ec24c4986739a5449aa61e10a39aac4fa4dee0955ca4d5e25a908ab23e12ef109439094993f5588bcb51ef924287a664ae7e4ccaacfcca0fe43a649327e8f96c3576cf)
(k 9 16 0x17e8b0cf61845b3c7b5fc3c24c7b5fabc27ac57c99e4854a27ea1294cf76aec5a99226d8a2d5a62d487aa45a9fc7c9ee879cc3d4b536b4d87371de4ae42728b51ee87b0cbf17ebb3684fd165dc4c2d4db099e8b50835da94909cac59686788b43d2ac91ee5495e21e44e7e7b45afc1b4a585aeddaab17607b5fc85da2fcf525e4acbf67bb61e17633d7eed8bbc433d761b4cf3947cb14a624ec322c4dabc62aee5e2fc939cc8b2bcf70d21a27e58a15da1a61e4852a6273f49d7a42d177a88b91772952bf055b9542bb0ed142e55fae434cbab524e2fe1ebd05a9725ea2d3e18c4d57713558a916a4d4ed5ea7da6152bb13ebd4987f1425ab4c45d6a50aed873f3685ecbc5e9ca426ded3069cbc39c2d7af71a6618bd30ca9cbce678c3c25e85ae5ca256b907f5fc352a2acd32bd7a3952b4d56b2710d938e52f61f310b930dda12669afcc34a87f2bc369daa11a6b90b13fb0dca11669a7c34e5e30cd39ab956a54d1330cd30af69c9d7b3f3d92724ef52262a5a6e51ca69b0c2c424cdaa172aec898650afa5a7e79848af0e232aecd3968c31525890b55aecaf12a3c95e54b4e4ebd7c8b517e5c96a63054cb53f7688122658bbca95aaec2e5da20d135abdd9e162f721e43d1657b244588ba2e3224e56b924e25e6722caf87893217137baf427d6a5c84fd0b195eb4d4a8f)))
(br 86
(br 151
(k 9 14 0x1c48798c788bd2be1a2f5ef231f29093d8484b5f3558784baf63218a2129698d7a972be1b330cf578cf99876af4c9192cf87891af5ee7312a5c94e29e1e424324f64c53f197b9091723154f1918a5f9730d052b154f0f319174650b07898e2e29e333f24284864a9c76ae632f707c9cd0e2e45c992733d8bf29cc70fa18f905ebe6ab0f07cd56172117a4f89f44876ae4bd4b8f10534fae54b191f22f4bf0de4fb251221c9f18d2f0d9983dc35330c6438e54d50d3dc3c87a66bf89a2c2f6328482f6322fe12ff9a84c94b212a44b9326794aef3e44b94a44d1e3bd137faf65a1de5ec4c7784bcfd7b1908b8cc85da44c4b96244cf94687144d0e52ca427f194388b52ae4919614f61227ef989bfdca21e8733c968cf848a7878a70ea97172879f98c7c8a725dfe1b48925d0e4d4779959f3312e57a4e9f9722bc43cfd4f230ae11247916333793f4388f21d9f1386aec7c864bd462be43d5925c976a58b87b24213eff9a93d7cb14b0a7ae5848a50f652c84485355ca7c4d572ef0a59489f29572e58c8511ec72a5c4f87b48c72a1296bfd1ac50a24b884a7e630ae31b951a3e4970eb3f43aec4fafc1fe53cfc4fa2d120ae4ecfcf6c986a8c1bd361bd163244fe32bd479274848ca1b3f4f858c341726f58b9442533484c6bd10d5ea7d2e1094ac34e5264c908f2669731884a42ff1724ac34debd21a14629d170d648ff12b0d5ea7d124849527c25d195cb942e6422e632bd5285f885bfcf14f8f54ac8452a6a84857ca5dabd2128c82ba7ebf89852c6572e509715caf5e9132559225caf5cc34f6d3)
(k 9 16 0x3bc9f33c8992314b179689f44e3210f0f1164e93f55c4c8b8a1166273d7cb149da4634caaaa6bb7f8a58b82e54a3dd561645d0b11742d1e19c5091aa327e8f7fc4c8b8bb28c55cfe26c57c84393f48d56bb14ec526251e7e11636a3c9f528a391ae632e51524a85c99e95aa8cf8b931908b52e45ca947b1924d5723dd9e9f12e26ab93d99eef045bdca35cb9632ed0f94f99e3dc91b94f985842d9295153559fe67c861e24251aeccf1fe4f9caa78cbd42f63227e42425f2425de13f5ec65091163bcf72114b16509779215f9fef989881a7f1343c2fd161ec9f538972ec99a1e8b242af17653a673f3dd7b192428c89ba7d230f99fa1eab0bf4b946ff62c266a1355ca7c4f977091762c61e848ff1162acff4b9771311657ae632bd10b4994a4653e44c4bc657a1fe59216a39ff0977b165a25c4bc4c4592e3fd1751b142171347aec89898bfe1ebf141938739fe22d5649a5c479fe5fbe473a167f9ee5249e47090bf49a6e24d3a1ec8ba169327d724d5230bb7797f1342c42d2e2951642ce70f55c845e97e28d4e43c8f11e48556bf8985189fcd512ab27c4fe6a3d8f74ba4c51a95235cc65ca3bce54d5172162fccf8981467b5599f139ec841eca5908cf1eea726ab94f93f2ec87a668b116f707b5cabd7a2ec2ac7b89afc4d51243cf6b972c65da25a90c3c4594717162729ee4b61e252a38b8cf90cdc4d62e27ccf8188b9febf728c52ec4c61ebf7c8ab27c55aec3dafc5a956cf909c44696a0ff3c62f314a5215f91722f2964a55eb43))
(br 81
(k 9 17 0xef4b94b191de54c043e61213f425fe78974618f749cf645d194fa766a2948ca2e3c4a53fe429f212ef96b147f93d8093d3e666172a92ee5a27b014a52d8ba42404c512f3d8488d2946294b29123629869d042cfeba215354ea5ab98cb944e89d908a54a461a75ca49c64a2462be462a962ef50e5948bf2e45ca245ca962e2d44494b1711e3e9122247d2f83d92eb538899cd5729f07b2c499cd572ef27e9493a10f4b5cb9632ed0b0cf45dcb493976a58b85dcb44e9722edff3f05dd84b99fc5d230a52749a89d42ae67f19728c57c8c518b19186f51ea62cdc5d98aff07d1752e4484fdd54a57646224952047fa7c8ba6ae6430511a3d4e52153e4b52122e4fd2c4ec9c0c63a8be89548631dc4b93c524994889e7517e8e13a490f6289d45f3584b93c729243b5ca5f53cfd860b13ecfc82a342251a4384b9d562e55d84fe6a7503dd2ceae51629aa744494d5fa544397e44821e7ee54b94b49c5fa333f3da1572224a91ea8d00e6811de4f3544a744cd3f5fa55921ec96a5c25d3f43872a5d8649c5f8f246cfcf65d05d93d3f43880cfcf7230f925e663e69653561176870f61d50e4fa5c21d768d9fbfc4a93f449270a793cfcf6c962c347f8c509d9fb0df2274b9818f9186f51720e29d6289d3fdeb05909052027cb942ecc37289d3fe0a7725e3e60a1ec3eaec3eb0dca2534748d2f2462768e97be58b3d898ed394395053b4c53b8e53167b232021da535c98aa51764053d07d9eb0dca13b3d62be62e3bc52c5c8b9deff17211e7f972a58b87d14ab94f89d13ab981c145887b5a8fa16a52c5cef5cbb44f89fb0e06f511752a064bc971733f2953ec5050aad7627e91a7586246ab62840bb4529479fa47352465287b2953a855cb963339)
(k 8 14 0x20a768f590abc969db0f1ea768f533d6a62890890bd4ed4b61f530f587bfc7abc57e8b1ea242ed0a987a42f55f83da544c61e3fe42f55ab4c4858a1a64ba74c90e6958291712a4c5530f7a84853af71ee879cc3d912d318a7a94b43e029772b0c3be023e60a1dea176844e7aa109ec4d1e18d137fc05ca4050520b211f24851372bfd8abb0bf3255e4ccaf45844a9d0f13a728651c5624249d0732e89ee553a5d863b4e51097c93d4bb15770d))))))))
(br 133
(br 126
(br 95
(k 9 15 0x3d4952ac5c85ca4dee455a60ab93ab56606755c4c5cb0cb3548931265cb4c7f8d3478f72bd0f55d74a90af30d1e494c35c9410cf4d55c9c948c329a9314d49b4d73154acac598956982cd8295127599a62cd0749ab65215a54c3caf2ed1e4144997669c94496b3155cc5c10a8f10aab80894a2c8504bcc5da2ac52e62ff45d555a2bcaaa5265116ff08abb5a6459868f25222e628aaad2a2cc26d920c2ad49ca454861c9e0e8aa3c59a56a9aae4a45445c945791545bb47b8fe4b95e12a92d2d152668545a4c5492ec304998449a149756b4d72bd0498ff22a8b69d55424957a15e9307bacc9334e6e650a169bfc5784ba85860a192d2d1569a3c4c5257ba1e1be4eab4a92d25416697132bb22e624265b550cfa5847a4cab93849a3cab5dc955af903ec9552214755097624a85558a12644548d509124aaae26045c0512bd1163092760a54468fa4a91557ae441d154aa8526224950934a932af13e27d161f49949a85a61f497888b066e28292b069655927125a5a4ec14989ba5f5d0458f75392d2c3dc9d329559b1c4c55525ea3cb5760994996737638af554499673724a30e8e0fb25a4cb64e45cc32cc59832acd320ca5ccb5869709949860a5566c718e548978f6ad59aec44e6245e5a97a2e960f6952bc22a49662855ea7c4965a45c4c50749c9696ad6989b2ec56b4c19e2ed832d19f55459a63d4654b94c96aab2f0934582be4f49aac1e670d)
(br 130
(k 8 12 0x6991f5592f47d66c7256c3149598ab20e8f8a09be5e4ac37cbd1fa4acd8e25e87d24426931f22a525f3135d893a7425b1f4ae92c7256ab61a842bc50aee2e11e1bd56bb0d32bd2ac17c8bb49c14e4e7bcdcab598a1097cad0759883d2cd31bcaf60a543052a142bb2ae2652cab296939bd6621c9593983a55a6a563c9445c49d4b34e2e9592867c5d0712647a0e57cac116a54088395f2b45d2b259c9174dd2b22e16661c7517838739a6558deb329657390a58b88f9ed2b76cb4116579a7071a67b4a90a2eca592b87a2c3d90ad352c9692b9)
(br 123
(k 8 14 0x253371cb2d16632459b4d5a30c559a641d2b47592ad4290f4b459a85ca063942938795669cac559a683ca52b4920ea4847cb5ca43cab34e56b90ab1870f0ce4ad26d34a8b3156254ed1135d69b1d4b3115669856ca5921526995659b2656156c37291d0be157294ad0497a1ec363bd42958e166b91266193759b1d422849517263a942957af92cc2ce6e2965acf558558f94faf49b9565cacc5e8ae984b3254a09667d528b3295425cb1da725)
(br 137
(k 8 12 0x999870d15231d0d5987faf4b3569d463a94639da2e586e51862a4499164c8deb330d8e31cff1fe2658ea514a3b5fee55da845c87faf472ae4cf4b90d1fe52af4e51ff415d8ff63aac15abd15a8ac352e1524954a932ccab63b243d93183937131a38ab9bdbd1e25cab27652cf6abace3e25cb34dc5992eb908f22c975c966c713a2ec9756c365e2e4bd0e55c8ed14b96a2d7aab17a285f24b5ca2e4a12623965a891caad45aec4b51655b1dfed3)
(br 151
(k 8 12 0x10d43c4048d87af44cd7a12f3386b24324a139b1c4b863d0e1ebb0ea504ed728c77a824ae54c93726e6f52b1d4225d3712f0d06f3e8459bd4ac764acc4050d1ca86bd52e31c970972658eb3648f52572909b5491550b1c95ae61ec31ea98857a5461a844aab4a4a4ab39484a95abd7f85ea7c5eabc1cc794f86543ace6e052cad074ad24528a55092b4acc4598615294152e0f251493e92a57892a94a0a5566f5638445129f0deaf0975e93a2046f4aacc22d2e4aab61a4b496c9461a0e41e4ae512a5793a22d5b0d0fb2b06f458a543c5d72d3)
(k 9 16 0x34d8f2513626d8ef5192274a526476a2439686a163aac558ab868ab07fa2ced55cc512bd20e264a12949d0539b9fe9e132f5132a50dee58f886a2486c1d3e3259eb3052accab0fe931ca9732872b4c98942c327c69ace9e2f4e51664f9570d448d383ae49b87aaccc38f84b58f1f55845e06b929e50e3ebb7384dd8e929eaa51eac10b3a7ae5a618eab10220672bd58224b010d39b925a1bd58ea503eb0c96b1deaa9176ad24a29ea58198e72ae61e21a5cc5440d17554f5396731f176638c7599da6189b973034362b3115a294ad9885cc54e5868d37aca48b9531dab31cac30ed598e561b1c59a8631d093daee3f2d0c32cd8e47d56117a186559aedce0ab56af4e50e5558a17ab1e1e3d5070b33291e5cd3da725a5a1c638c759884af4cf17a42566972bc49499a18cec715e618af3fd8f415581f8ce3d84a525729f28310e378ae56c0d821330363a6c2bd821bd722e498a34988f250d2d8e93092a2c49686339da4ad17675e83dd4d430296b325a1a4d8eab098982654ad7231cf54ad562e495aad1ec38783f95e9313149492abd26c12124255640d16bd129a58972827352e4e2629f262cf81acdce2632b07b28e41e823b19e631521e2ccab30d0222d17529fe2acad2cc99a2eb937ca41bc7b5298621c5c9bd66215152830f558529828aa3c7b4fc948b9310f230c954a6192911f5991f2cd8f311661e507194b363c95824cd1547d1722eaa8f3255cd641ec459868f41e628b85c98eff29e56c34f594856a3d070ca479734f92929167391564f98e4945c9cb394c5667b167078fd2da695))))))
(br 96
(br 122
(k 9 14 0x9b728af2b52a254ad4f9cc8c8734ce5a69bfc4160669c344291220a61d346997f0d4ab1c4bd6687837ace0a2cda620c955aa7412a5fa7da613a9f6184a95f0515ac90de4f93a454b13ddfeb521a63afd3612782837a7da69d25a255925f9a70d09564b1d664d2827293e6387fa7c3bce540dfe9b5a8ef31d0d12a935784944bcb4fa4c52ac712d4bcfa4ac35667910f18f3718f2520a589ee7320a41436cc5194756b034d8af43c4e92a57c14c90f9879ee578951f58ebf499031053792f4b52ec70e58793781ad58624e96a7c415594fc0c2fcf74fab5a68f07b9fe4ea7c47937494fa0fac94152ac749896b94ef1def71417c92d729df0f25a87915465ca19e5613a6777ccc498970fac999b1c536628a872d04a19175d11611e6d5ad3633034d8ff25af904964e49e5a6d4795a9f282127969b64a06112727929b52a25f5d4544591e43cb41ed1e4995343c94fac769a9449d19728da25ab12fdfe464d324e99afd0520a1f52d58d5e1abb)
(k 9 15 0x4643be3222699bfd5aa513e0e269c657a0872ba798ca6ddeb50b926d8e77b145c869966ad09f56a144d93e47847c0cb33e89f13ab35689f5cad42358ec57bc747f8ff3bc2d5fe2ccb577af52a07d2d60663826d6a711f57aff063d74fa2ccff5a88d20cb50b14d9f57aef8c88ca95031765abbd7209b63a06ff13744d1af904b91641a9576ef62c549091116b211ff2d5690f2d477cb496c5424def1d5c873a4c56a6c919cebb0ff4dad58a4a47926e8f17a294fa44c59cbeba4bd4745cb54ce5aef049d5e9213f57a088d9c83799c4799e26e99a95de7d2cc4fb0c5793e4b92941a4ebaf78cb9441e424ac90c1e821cb414e445dcb2db08575399bcac5d8bb8ba4281b9c18f414e51a4ebe58a48413e47c5c8b9cc0c909664e4b929a23ebb378189bc24c363bdc173398e939aeb9633051164f884a3d2a598bd0b54db9439536414bd394b949cac2f5a63966e5ca7c499ca2d42556ae594852d6a9f25572b312b49936186599b60a3157e544a514a4faf5a6c77b84798ec511e954b4628bb56afc2c44aa7d7a20e7d52b4df22f4b5254ad17a14a2c57a8387843d2abd648a52f47323d6a9b12952879879cebb77c941ed2e8ca0a2ecd31764988f4dc0c48515699158ca5a8b1769917e25d362fd16137232fd76126c722c29a7da7337f892afc92b4d051764b95e12ab127da73302ce9a955f825f4bb0a544ad35a7150712360a92cb5f21334d9f425ee5315334bcb422e0699a2a1672f72c640fb034ab25df0d))
(br 86
(br 146
(k 8 14 0x2ac0ab69ad433e1ec94a8bb58cac5da4e14a9387c5c55859a46ab6988f2acb15db94052a161e43d16bd55891abc45aacb36487f2bcab22cb35f81ed1654966bf10f4590f5e9caab5d87722c9f09125557232a6909ca869ec5ea9490acda6ed05287391aae1e57824d572116a33d57131ce33d56b15dbbc678b15d8cf22c4386f21e5a91aed561663ba420ea98a930d2ae5abb0af59884a3c96aecaf49c9d7ef909bacd9e26eb35a8f9252b35f88b2a44991ebd27c94acda621c8f0ce9519e778cf59a445c8b92cce617a77a94b330a2c7c9de4ce1e27c9334e6e8c8cf2fcef91a1556f7)
(k 9 16 0x88c8444d4a4c66684af40b945c654a2f489a2d8a2a48ca26b35abdc2cd6a2d4c584825d8b090b38cad622ef133aa94af9099c4c4252e5dac5de4c469c1c324bf4989f69956262c92fcb945a144d8bd246ef55b1457632988d32ce0eb57bc74aaa1e558972ac59b3c4be3ebb9685dac51329b2f8483bd5669d042edde7fad42ae872d15619f29282b92d42ed0fa1aadde25e83a5cbb20ed37fd56420bb89cb44696a96b1426e44d1e97226e72d4ab77889aec2728b89b4dff558895d12f4ba1d030b348c2d566cfaebde32e517629e8b6992f7785dbbc578ff3e57669cbe5a9392d2ec83a2ca6a5e24caaa2e0ed312d4b956f90919929b4bbbe663252181c3439646a692f599310ab93895879136985ec9d7f558882fd07999a67ba7c64976ef14d4e54914b5d7bacc34cabae8872fd0f12242bdeca43eaabd1721a739598871575d91a0ee58c834d7e9f20ea91eeef2ce3a14a3bd768890f1ca52aee86ab156649194c4a5698a922cef395761164c53ed311672aee5eff908bf0bb91cbc4b895648af22d555fc1c0ff072bd7e5597613f2f69c9c34c25e3269aee5f2186bb48ca06878ef9682ad930f193294a855c3c9710f47956bb588f94cc17645cb5f30f5f84991659cb4729671917e1668b648b35aca5ee12e5fca45f85aa556727252f71274ce5208b5fcce1ad3838af3dd0f067a5cc986ccc4a50d579ee193291930d93acc9589f7288b27c99b261ad3978d30d394acc3958a292e556576871295a822ce32964a5426c729deab6283bd1e9313ed312377aacb364bde72f5))
(br 131
(k 9 14 0x11f01314b905ca2e6272c54435fe3fd72166b972c842cd3a47882a4d722750d082a4d8af990886bd41672f86bb62aaf050ace4645c5cbb60a24a82be64217ef51928285554b4aacd7eed049ae60ae58ab1c2c5214b98e39d5e1da4c8769eab142b1c435da972bd7e31c76c645e95ec91feb521a435ea08b42c3454b1ddabf4d89197ef518e25c5fa161aed61ccc3b5250deaf638ed5c84faf482abd92125285ea435054949f768f5172eda8b1c31cde4c837b1ddaaf5f8bd21a4360af91425f9924e9292756a274a4c3532f55988693b050a954482a761aed61c9c4456a17a2958e4e5cb197688caf494a628c8a5acd72b52325cb942e586c58e8106b3a998f1d1662fd8e91ca5ea1ca39543190b35cad45ea52126bd5c9331274b63afe4a1dab323c5992161a749c97e72a4213a8b27d8612f214e566b924a4be424be9624cc39cb1e0af7059ae5ee18e47be45c98e47bdd7a0855ca4a172bf1528f5abde3a0b973c845a89d598952c4a563823e72c748572f78285a97aff8a84eabc8f3fc809febd11d9c847ce602283157fae42bcbd80941127337fb1dca2bcf93949493ab315e0ba95528a924e8a8faa5928af99986c77a87124a23d872729ea5c5424c97588c924d5e045bd57ea91feb142cce1ad3)
(br 136
(k 9 14 0x3fc2157292bbc4b5259085752b314760610ab90f78ca0225cab23d731d09b8ca025ccb45984291ef755847aad772577ad440e2a22a44e5ab542496a1f2577812eb596c6443e4229aab77c95eebd02658f2d7f8bd24b217b898bde0615e931ce2656abb155909ee4864a2868b4262a12e3d93750d13092665aab77b1481a6677864bbce749d33192116b373c0d2a22c25cbb4ccb4af62c345a84dad5ee226bb30e1a0fabd2d5030ab186975e92d0cf47d756af78c8639865aa5423447af55d9ca6633cff1865aa3e5b1304baa4b5619672f8087babc4752d5352eb512a899137f884a3c7b18e4ba65de44d257baad8ae5136619766388522a3de4629abd30e1e95558b0af5a625448d56852a57e0ab93a6622a8969af45f8d32554ac79890f25b252144b52e59b94394ef4b89f1ecb325ce2b511313947bdd7a5d83d90af763a963248c99afc4491ed31559389f99af61a1565aa32f72565ecb452c3c4b57e43ddf1524e24ebd31c5592f4bbbe5a2fd2b31cef879ed72ed)
(br 76
(k 9 15 0x18e77a42c50953be12176c590831c91bfd772d80b9490a62ed0b363861cdc44df2c750831d76f9628b32ec61976e580c14599f21a661c3d27988af34c72b0cb39c8f934c27c8f72b0c69ace5af51922ee4617e82aec72ace4e2ec76afc779dac917705908af1eac3159525ea72acc62aee5b0d15e49d7e618e541476afd763e4e569857acc87a66bf1da879ce5a9174acb33e60a3b57ebb21e1f257c9d7e39436cc452d6a5fb3cf95d8f969a3ea60f75fbe4579cacf057be57e930f77c81fcf767ad5cac314a72896afdf2d31ca24ebf578ed698ed2d4e57bace6e2ec7914b3ddeab52463dd667cc147a8cf778cf72887a8450b9443c72d2cf77aad49392b7b9f30536d342de679debb508b33bd0119e59847d64daf55a833cbb36bd54a484ef3958b2d07bacc7bbbd6a3bd8a1ef2372c7448cb34a896bbce55d893cac4ac857eed5592317eb309b968b37ba945f852bdcf955b142ec1cc7b77aae461de7ba85660fa584daa17cb94698955f84aaac4aafe622bc9b0791ed2aab2ee46414ab12b4ab4d4a4845552aab2563b92132b4cc914b90834d527d96afd66ed63876b24e74143b57e7399215ef92ce0b271f26797e64ccc22cbb62cb61b25)
(k 8 16 0x76af4e53e4678f95ebdc5fb1c5a9623257a730ef8a94a1ca5ea2c7694a8a9f2af1def74187ca3233c5ea965a22cefa5bde26ab0b1778bd7685abd4ed988bd156e50c7588b1549caf50a95f8e555bb62a3d45087ad2d6ae56784b542e5314bd7caec6395e17b0f398a15d863bd431cbd93bb4f7988c731487956bd0da3ebd422ebf8785e9ca77aad0f2fd76578bf63bb62a3142bd2abf15e7b97ebd7c85ec3c5497af72bc64b1d4a93058b1c8796ae57a81b572868ab72c55da0955fa0ab121296a85f2c312a5a8ed5e8ed43476af662152c739427c955e9424ace554bb62a2d4b92f446465768438dea97ab1d4a1caa91eaa50a90773ca7e8e0f27d2a5261f46552af5f2d3)))))))
(br 129
(br 126
(br 130
(k 7 10 0x8fa7447d3ab711f7faec29c45c4c45c5d3ac103dc7d9e4f52b27b1f61927053a4e6f2b22e61c7d829511d5b87cc5cff2cc639e2879ff2b13d27a7b7fa2f1f5d893cf457cc78acac0f7352d65bcf53b1f61a842ee4e525398e93d0cf539ecbb07b2de7a1ee6ac38f88aa4cb31fe5b88ad3d3e8b23a27c937887b16eb313e73a944f54a8da4a9c9e915499495ba22274a19ab0e56b9)
(br 137
(k 8 13 0x9da56c72dc13b07172ad9d8a73d85c982ff0f2b731e5614160972ff17243452ae4f2b74589928456a1ca0b044adfe8b5d82e6631d08f50cd5074ad870f0ff53a2e2dd110879956f1d45c98bfd160ff45d729322eb363811731569d43fd1fa493b116ff98a95761d447542475728561bc49a8b726ac33feaa4dcc727e4fcc39aa76020a34ecd61a33ca0acc7fa8c4d427bc50d9fa1e7fa2d5ac90794c498c44f91e31d08b4e9e3415b82dcbb98a65417f9358b823e8ebb2629a9359ed2c2e53a23d4253cad86d3)
(k 9 16 0x7fa8315042d45723c478a9dea2e6031d23e03d9ceb772a9e1a2cdeb2918219e9d2956614a8912672a856e29c4dcde3fd1639d4e895e8529fe5b8f64748ecad26a722a8e8b787a2c0ba7b2dc9332b0d733121e73a6621e83ae4136c3699ce87a6f0d1a678a6ef59485dc043c576f58b87896e61a6c2e5822e4f578aee3e136ad0ad186f51865ba6ece4ce6f0d21a6196e5c8b96089bbd6522dccf08b46a82ff0a75eb9cc398c541122e4cb35808639865b967297ac5c8b82dea6ff4d9871fa5a1c0c35ccd461bd5e218656cd495a52e51355694b110b92ed4a30cbb72c5c6088b4dd4b15738c314e61cac52c444683dae54b1547c83c5da73d0c133ca58f695b1c7f8ff608a72e59e8b18e2824cd1ac12f5fe9b8788bbe47b12659b1c3e9168bae5e249d291114a4fa8bae48b84ea9d361fe3fe2b3140453c3516bd29659823cff5396715459298381e54e93222b395b05ce1161cf0f53ca422d7a1668b1067aa0f411cea7608ff5cc547fc7c83c5da629c41e528b26a2624c66a4c65373328a97ad2c0f72950cac9b1725090d43e528ba3e5aca3a3d0795b4c9392926d15446624a52786929838389113d91f2911e88a6b0d95b9d86950ad04ecd62e8ea2b0112931e3a18e9bcec9a8a594d2e2ef503d53253cee4e29c56a2cc394c35922769d4444d69e19f4f7ac742ed4b19f1d16630d9f357ac5de21e25cc7450853916c130d2b1522a4a4b98ec1c14a5999f358ba2a8ec042b48b30e5293c35cea3)))
(br 131
(k 9 15 0x123146f91114a8c3898c35cb9c5c889a2d6e2229f226b75a8b961bc4284d339c7bb253a2135594851b9d721cf31232808c322d72852de3e91644d87555e85b9870f186f718627a5eb0d3a30d72e76284fe562cc9b28e7729166518972cc9f28cf6b919e1ac4f9ec8b08b6193e8123ea61367133e522966199e8b5cbdd6b1d25608f4aaf44db16531505ec067223489af6323163a47d2316b1d0a35a8835b89b60c667a1115aa2f3116e5a9068993914b5acc4e31d11173cad1e1bc8b24648e9a48e7b01141459ce91c2448d4689827ccf5a96f539ec6433d6a4657a464a4a856e28d1362c753a1ce69c5d230f652d171922f1512624cf7276a3a0a2e1ed6a21e932dc1c6969f45c7572e51239e845ad6422dc4db0c5193eb58e852c33e967119e834056a30da71d479234f48b8992a6b530e47311a691c842648b30e1e30da62723de927119e834056a19e22d6f4b43c61b4edf1d4e807d8eac61f3b30c98a3b176394907b37a5447d8667c8c2d45a8e2c32b52a518b530deec908b5b96a2a41c53647ad438a5586d39485a9872345c5ba6633d6a33d868bca4166cf3144dadc4aedac34e84cc8e7a27cd356c85e2f5049ac67623a994cc94b0d92698a3276b310f4dccc87a56c39185ccf4a344422d7220c679f5473b0b72c6770f162848cf51846b05372334dca30c958c599c44a781069d4f99ea326c62a2e673b7888ecec5ea2c4ad6225690a559262a65091299f8a3a7e9595b0dcf0d)
(br 136
(br 149
(k 8 12 0x31430d1a3155d2b5ce30c7b5ab94788c373c342d5ca172e786d642d5728a873c558a3c426cb322c7b4ab9e1b2117a0c347ad4d314e598932cd5ae7728c73c63a186f115167b9e1b1316a698b929422e1aad1865d9824a48d45b14a18d326c8b479613fcf65bad5ce2b4b509f5685a9873f3db15e33d26e6383ead5fe03dad5ff4d6287d11a78d757216e8b30c5ba643058aa78685aa7cc32be4de2a678a74dcb99fb9c39d766288b5c8cf1727b5abfe7b05)
(k 9 16 0xe57f8b567a1f432024f5298684f61ae7988c31ee67ad482a7a869e239e3a25ce762a9e333f08cc149fc35ce39439d2a56c359f2727a27cf12e63223b0127b0d05acfe7a8288f3c5ef190ef23e8f139a9134f50d21a50dcb199489e8ff89c647fb4c7fc3c395fe3151386b9e6239c86a26ad4f46199e4f8789729f16acf51c66668b08325cc91925e8ae8b7f8c52b43c58a5e95d261170d3956e13d4654a5995a8b14656a64878c5396323fe0a434c764a9c26b3d8c889b955ab53d87f905232bd324c5498b9324c53da9c43486b9472bfd8aa321ac746891a1e8ca9c86b9424d4e464c951b14478a322cd35c9e2ad172465e2b58e8c93c5050b569a0a78cf43950d6990d78a0a892b42d67a29c9ead4e582c653f3b10d21b1d0e715a5e94b5d458ff5a987199f88cad47f9cf4f4248cb0e6e062c34e59ba7cff43e66465014f49f9dea321a879deb7918878e52d5df231ca909322f54d4f54f5a8728f34f27d0f23d8684cdc3c4ff43d6f33bd890bfc72adc21e82b04bd09586b2425dfec5539015a9eca78a74985382ba556b31465fe8d1e23dd261e4a35bc74414f120b19418793254f242b59b880d75a69f9da6c98a1a4c473c0473c3427e9db94fa394c546c65461cec52b50d9086989321dcead1cea523215a4c8f66b7392378b146287fc654e585355ca022dce777ad67a17a5acd45ac7433d0219eb52b51ee511e13f56b95fed309fad63a3161af18993d0b9738b57fc645c84cbfd3f62c360abb))
(br 96
(br 161
(k 9 15 0x7b9628f33cfa27d16f508f5b99e28cf74fb9428c9b22dfe26c7ba7ca372a3422d3e14ee5678bd17a62c54f57fa5c7c9ca1f48b9febd23246562266ff4da362a2b458972e58e88ba94b70fa8e93ab11fe9729a47562797ac3c8e8958a87fa2c6d1ee7d11708b51c65fead475eac9028dff199a88bd7428d6e33cf6276b94fcf5ca2322271945936ff8a85b9f45bb14a5ae63a54c1629b28d3ab714b4591ecf45ca388f2b9ee43ca367ceca0917456624de32ff7aad44ad1f4a89f33c29ce247a6ee507b26c8b4e91a22c9b36bfe3226e4eadc7ba7c28c9b29e32ff62849cecbb0ff4aa6e9923a4852a8b11d4788f9ec4f8f6954e9397fa6eb57a84ea9c27e763da56b50b727e3a26b19235fe8b5cc148e9664145c94f1d4984f96c828cf8ea8e7623335232e50a78cc149e8a78c8ad948b508256a9d731d3d8e50795cc7453c142e63ab395853c642b5ca62ca428e3a82ae576e7)
(br 171
(br 93
(k 7 11 0x1cb292e498bfc3ebd41ec8d3ec348e8b98a8ff868ff435eb0f17a6785b87d58c35ea20c4d94a790fa4191aa318713728899ed410fab121a8d7fc642b4b1868ff7ab4c8a8b98e935163291cab907d8abfe32e70a78c8f5479fe264a786873a9d7305)
(k 9 16 0x20cb313e738f54650d1ea1f6321f61a8367a8c464fa44d0d4ca4c538a75b93e20a73a9c678b94f92d862649f59887a34c934c2e5863eb9c41473738ed272b09ecd6322e50d8e93d1631994858a0b1943486cc4466525c867c161b3d939054353d89894a1e1f4f52e52ec38f89348c5b8952e5861ca5cc8d671f20a1ce49cc53d8e849b9c465cac3948937fc4e963d4538a71bd2719031d131d456628687d2d4a78c886b3dea831ea8689d8c91949acc4f5325a8b739d4f139d839ad4e716e6792931d4ec309d31cb94360a649054a5ce93959ec69a2a4f5058e93d4163222a954161e324e704fa0d4719998ff1ce7fcce264c4f54342f96f192323d50d4666a4665229c94b3c9398c3c23256ca61e43494b9dde4cc937fc4e960ff8aa3b3126208352a74ff90882a763af512164a1e4860b0d29a27e1a8e8e59e87aa750d3fc3cae6422e427d06a78294b1ca53b9c4f8f567a0d471903da9dce435055848ec653d5b856c3cff49c4e764544e94f0520ab918621ee55b8e52d59e18aa722a952b5cf2919e4156f0d95a2c91a3231447ad63a23ec51871982898c750511a3d9376196e29c82adca3408a39c53747c648784a947232dcfa49c35ca11631c5aa3e769f24213ab58e90d51d1f82adc4763e29c43ad46f4e91f9b853a3e999f61b23105369373e87923cc78e88f21e9193c6727a6f4eb0dea4ec51a2a7a8c986addde4142f6631516a2f48d8a8b50db3782c642b6825bd6a16b219983d963192fa52537aec84faf5149648a32c6124cede21c6498c18c7790946691ec4cd468d1a6b13e8d349c35fe9b))
(br 156
(k 9 14 0xce3d8b13dd1e652267b98e7f8c322cb5a99c424e1e4f5ce8cb140a7679ff13739171de4f54e45d1f531373707bd74fa22e73a1c9f24d5a9eae632e506292b372e67a099a6dfe9ea545a92345d46c512ab9468932557a4ac7c91373b149b9733d1ca7384dad42c51abd7fc64fb151720b954d6b3d1722d51ead898c716ab9988c505f4298af708f3884b9f4852dc23cfa42a4c9f5cb96331d137958a74dc73c4d8a4f44e92357e7b2b5c93b27c4e91e5ccfc4e972cf08b4e86d46bfc4693a2748d5c8a762a4c3967b178cc14416463dca314f058c882a77194782d59f2116a40882b4cb547c741467d5a89f20a7ba3da611d3ea049d41c648e91e1ec9b23a8b4ec3ea614e16652cecde87a4c53a7c8292a47d0f4eb0d8e08f61cac4860a3e49ea0ab791a6e6e08fa6d6a6d242ad20a699215aa74485a64860a22ca78ca4c5188f1eca312b3d936f78c8bb0ee7b2dc4cd6aa3909f5fef5)
(k 9 13 0xe513a72c141234ee6f1526e1ec678fc167a954c411eb58eab45d94e235465b8475314dadc7ca55218785bc75155a8b51fea71771f82b141865f067ca48f3ead63a1024fa9c29cc34e96a71828a727d8a27c4f57a5a9233ec55de314b50c5276484fab551c545389f2d45aa34e2102a762c15ff1913729ea62b51a2b462ade4214e7b4a84a84dd4d8aa7828971294852ac9243055187d22a29c8b42897214fb190a79196f0f0458fa7b4ab25de1161ed4e26d6e48cb7136c32569358c3c24e93448934ac15cb0d12b20a9b5b88fc14a8a931d277191865b83ec65473740931454418a71f4ad6996b1d16a2d55a2d4da1633b3ec651e14a59cec2561e20a854fa9c4650f9d9f447d2b10244c754e1632b3e91f4552ac3638954152314b98a0b1f0a33ec543e916136f74154e22c3e87b36a6d6a0f240ad47d51c65fe19269a9c8c864cee3a99a2c69992c30cf2dd16314ad2554e3253221495618ec4582c49a524e2852b54e20a856194429cf2255a628c9564822d5a42a9cc38c829d0b1982a4c879a6648a9a9cb1106a38c9f61af5))))
(br 91
(br 166
(k 9 13 0x1def105d6194e09b4e89b3cad5ff1913a7889b1775326222d438cbc56a54c52df32962c7414e79419a62249b2b5e214b879e422c7990946c90c391bc58b0d1a680822d4e794863234e7a4a434e7a22ca78cbfd4a4f44ed4327a90921519f5ff195a8b50ef95861a847fa9e7a0f67cbfd3679116a362c540a786cac4c58a9b3c891c051547509508ad14b2473d62c756a256b127b0111d4267a95a8486ab5a6e50bb8f94130c8aa3eb5948539ec618e55aa6c78aee4622c45bc4214ba4fc9fc65373ea846191622d0ac90fa4083eb3d168a93f8ead5464643e90aa110af1119474f1153299f92972ad562f509b34e3e0f71f5283d9369d3fc72a6e7fcad42242ff47d8a1165394a6289da0c40a9d6a7b14a1f56a62a7e320959ed4e49ce561a744c92349d86c5868911417fa8447a1ab107fd04a726ec35088f3c50d58a147c899204915392b4591f4ad3761b1447d3e58a82a507f9e2772045d9366d9f91669ad5eb05)
(k 9 13 0x2d93719262908a77cbc490b9c8793d808e78481ec8b2ecf44e8679767aa38cb949482d53aa32c6329e833d16f126267ad642f51ea628ff5a890ab22e6830f282a12c2b53e8ff1feb59e8506324d8891f47fa9cf30f136c9202b55ec5428dca146e541827562a108b5c93a798787a98a56ca433d169d6489b22ca98f5949ec8ca1ea5cc51512152d16cf5a89b28c6295a5aca43e85b10a729ed4eb9738b33e4989d458a1426cbb4c916f507b9f88b67ad5e31d1ea3fe3226d27173211fe5ccac2ee3e2e6576d3e91f0cf7ac8459a7e67c653a2ed2b13b1f28208b47b149d7c9ce5d2568fa667a524a714e2cdcab927a7abc63b051237884ebc5f227b01117a58b91033d16a4edce9d51c65ca394629732b1ce5096a9b0b57fc642e42862eff528e762869cdcff5acf46996a959372e422d4eff8c85aa1d36bd8a91913a30e7b1f27a4d977230a52b461a75e21fe8b1864da756a26e295fe7d1164cab41c6521f54a9d69c8448d6a3e867ad4a14ea8dea31450a32e51426496aef03bd425a9eccf51bd42b6262d67a7aca46283d93ac57388ca8dcab916233d3126267d0d6a286ad274a37abc63a4649bb1448de27fa6ef519e9b9197f9727d0b99592148dea0f6cf8ca748c9eb1d1ea89862c4de248dfe1872b23291a6e6e1ca7d0f695a748b5ccf60b39))
(k 9 16 0x12145498c748a8e78e8e7458f12c4475164e91d72ad45a85aa544b96a7d72b0c8aa0a45523475cab913e77b169620aa52d477b143eb95773d0649cf1d45878b14b511d5ca52e55d9dc3147fa2c62986e58a8b5314ef8ea6c1f48b8a8459ee7d17663a34679661ee1edfe7d29c8b5c9869d82833de27fa2c67a756a4fc9f628358f6b0ad45296a2d51ebb0fa33d3ac3314474fa2766a39c73a0c24d869742ae5cb1913a29461a75e214b67a756a1fec94de2a27ec333c468fa4ecec5abfe3208f53b1463a7cc31e25a992cf8e87293ab50a97faec2767e67b0e46f513773923789233c489b9df244c4797222dff199a84b98a3fd77230cf89b9c679174789ec8d179b851b9c739ec8b9ce871169f12b73a4d731972864b14b546467c4c4d976ef2269eca4738cf11ae722622cbd8ca4d0a27d6ab91266489f263175abc63a1eccf192951927889da4ccf3fe32a309f6288ebc445bfd92f708b5d87b6989199e9d19eff5a84c90e28d263daede3217a91913622ca749bc4e721e738b539cc98484f9fe67bdce78ccd433e1e0f713738b539e1224ce70f65db3c4f99ef7126739372969dae53e1354e9ed9ea38cb943fccf8794b12964a2c78aee2e33c7f9925d8baa974967a8c7899eb107b678b522dfef78c8cf3c4b590bd45197613a5cc3c51b245196228d925cbc5262d4c92e53e43cb53259e2cc2d4c94e9e224d72a373c7686ad))))))
(br 137
(br 93
(br 126
(k 9 16 0xab2fc428ff45c69cbd1b0d21a7d17a25f0f34e1a2fcd37f98e23ea521ea0af556890c324cfa25ccf24cab428d3528a9069a965e8b46ae42b4771ec8b4690514af1378f114b2d418a7182ad29278972a5698549468d1fe67a657e404394f63b8f945ab445ae44b6821ec771be12895582958f01434294e5558f186a242152e6788555845bc54a2a487a2e7f8a997a2d1ab9bc9146790d2b65e1edfe21a5494acf142c30e53e6be2f50d3968eab3b82a4a1a3a4c1413e64e8faf95f87aac5487d528a95383da66e550bfe561f2a143429512294f950bfc494ad52bc62e2ac61ae496aa42fcab729153e48946a848b9417fa5ea56396c4b552328e52f4a580867aa4789ca63a94fa39517146548f143d4a7704bda6a58b869a0aa572cf42148d54afd720d352be4848ab969a6bd25a4265e99b9484b1c20b3d4b5ca0ce97b4d4b174490d3fc22dfe54d354be1b0f1fe3fdf22e44cd16ff7294722c1964b538683fb04f98bafc21f411ff2d5e90922df24b5caab22e54499a5e92a2df2f156a1c1a68508b53a345f9a6e55c88d1314492b225a696aad7a31c4555546be48b9317f9a623a52df28b9334b454ddb317fa4d7ee5508a3a2e9799e34c7fc3d2f45c34424379270d116ff8785566692a2de2f913124b2d559a6bd0296ed98a5aff5f84c91a3dbfda6e5569c4126519fc6f15abf8b86f21a5ca5c295730518ebf08952a1ad3978b92fd9eb3)
(br 127
(k 8 13 0x6997f211ca2b5172d1a65fccc45d047ca329e8c7828ef2a482a7a3bca996add6a14f1920254e32b75e88d1f41a47b3ecf4c17292d242e556ce430476a1a99878a3116c18a81ae464ba8c2b5a6378ad11256b4d6e8b0b515ad32feba2b5da436f27b2283da8cb645486939728a728e2a264b596d74234bd8a88b34e1a22e5b3310f4667e8a872973614654996bb4e21e4b5152d314a2f54ec1246a3105639f2415017292d17f0f86a647c92d869caad43cbc6981c6aaad9c905788d33c64215ae51ca12e751a655b955a224b92b54a8b2a227ac5296a717276ab8a54c6a62ca9ea3c5b8f67d099b09c47295245ab67eb59684495ae53c45a8875693d5848b0c54cb1eae33cc1a8cb66711)
(k 9 14 0x4ed2345c4252e5fa460df2d21b234ccbc8c97e19f274fc61cb51e0a743cfd56156bd638a986c442cd5a1ca59a8494ab417f499194987c365e5562211f191ca59a8472a4a88ae492851c95115cc360aed1195e9252dd6a24aad08d97a84468b596919769c51e2b4a19498e26a449353dab42b59f2518b115592f056cee4aab43e1aef12f509014944955663c154a2465f88ea7aa14ccbc4749191e6d50c94c1728ab157014957a16f0f2fc928a76096e8114a508a15fca4264a35fb1c9e8b79c836cf436932bf92aad8a18292af45fa4a21e4ae46a728e5ec586892b950943c72a4a1171d87850d2f45b144be12e5297255fca44257e2ba4d6132f87c3490a124248b9a9214ce3a48dca117352471d396721b48b038cd67f5548c9fa4f4192aad5af90f95096a10ea9769054342c33f2fd661c4b35a87d52c95324143b91e5f9df2522aa890d96cbd4631462b1c498f6b30ea46863a8d8b0d88876a9450ad47c88986b156e16eef11721152ed0a57795325097d563a2949355c4ed4790a964be668b0ab4c85f2acbf498b72a63ba4ce20939e8cd2316cab126bf43cfe4af9076cfeaa62843a2d3316e43d545b90e21d16c59793b4bc43c8c498d35b91d4be62919b44fe5e246467b147a5893246a9a1e7ef910e54d26b392c355af1)))
(br 85
(br 126
(br 99
(k 7 13 0x4acd444cec388255134151d1c5081f24ba15860ce8d53d84ca34cee5ac99425131f0679588b4ed130f0a39293f3dd164944764aa0cc423517152121ee854c9164254689a3afc2628d26af94c9315389910a264a746a8428c6798a5682ff)
(br 105
(k 7 11 0x4ecad08527542f913d4ad2a26af950b0c9a95ac904292a46cec42cd4ff868b28f7354ecc310f4fd3742c7499bfdcab907b0d653ade7e4763eb30ca3b92a21e7f94d122cc215125310e214ee474f937d5ce21bc9121e379fe8b27e7fa3e975690f282619da4d64b3f2229aa771f3d8b9122ad12d5293142a2a895b9475cc3b67e51c4890b3f2bd844892e4c51d42ab496a241125142cad1ebd)
(k 9 15 0x2a46197267b94f905e9ed125689a8a742a12bd14e76ae467afc394bd42ab67e2f499bfc4eb3cee1febd21ac926a54ae6565b25a5488ecdc5fd050a17a9d0a23957e8528233ca6a9998a12545fab46797f251665ea742e48ea6aad4957a3957e850de224a647aa6964fca533cf93385fbe461b943d91ebd15f504f6b317a33d669d0a511d4951f3f5e8ad2248eae4255da9287b50afcc37292530df2852dbdc274505354f53a9561856c35922130d26a0f679989413ba5486a6224eae29e864fcff2a70f2989fa9ced4251e8912d26a96d25ee7292d4d612ad5e8bd23ae52cc5e96625a7b475caed0f743c4690a4acfcb614c72a6a65a5b0c9aa1a10a5319e7f335ca5c47878a2abf99896ae48a88aafd1a326827cccdfe23c64bfc72a6a07ba5b96625987fd2df2bf7b84e84f66a9d2fa843da548f135438e20f6a559871478539ec8d7fae43295a389122f91e3b5fe2b45315a2fa027b15ab723e82bd202388a92154223b4b45447cd4854492506d4793913cf7350e28556b243c64a8288d8a8ed504a3c951da5861848254f74b454a99a882a6a6d1ee7b08f2dcc68942afe7e23a9aaf48ea6ab925a434ff989924b4a9cd45e9cb1d5ca2426b0d5e90d6493b4d5732b26a8e9254c4216be5b21c988b5a15f2715e90d64ab4999313e6d62249abe6a6256f94d5febf87a2c52834afcc34a85ca94951123ba167e2fcff19e7fccc67c9c99a4a8484a93b3561cfe1a12ac314224f354a8348e32556afdf227e7fae49995226b3f1a479a5822e634b4cd3f42afdcaa3)))
(br 136
(k 9 15 0x16c1ed4e0f646a3ab530c3dbb44a95a62c24b73f26a868f116a46bfe7f331124348d39dfe212ef0f62f51aff21a2564a254c52c8242895b91e3dc350af19fa2c9092d1ff3319f27868bf3fc679ff33728c549dde212ed212ef0f646bfe7ea30c57889928dde3144594e4ca35fec71da13f86a14a510aad78851d3f47b960251c72ccc9924272a7eb57fb4c4588b909de25c45ab4bd9a845a944d6025c93556ad45f8c322d7a425de63b165a3147799e59ab433cbf568ef6297a7b27e2559e6297ac3929250f6b32a6bd0c32fccf92c844b572ef7693515d92c8c07b5e91a56d767e23451b0e8e22ea7190cf2fc5aa3e022f4c730d1222cb556861a258b2d72877d5c91d455317a56aa227e8ba995c22ca377844a144d4c539512a30f144a2d7e1933f22472a5d1f470539ec62a2ca3778a92642253142a2d7f5f15a2156a72b3e3af7)
(k 9 15 0x7789d7ca8c0ed90c3de27f8b9315de22abd1338e97e9eb15f28b0ef8e8e57f84bca44fd1687cd45992921f3548cf6ed8488b0a7429334b94643d173524253a6623d0f146bf84890c3d16e50c54b94e26a5bc3d1625c8522e671d7cab45a8e5509723943965b051731d3b9050ef3fd7261b9439602b513f7c9dec59e8c716aef0cf809eee58c87ca94404ff45af433dfe116bd80ad47cc14518ef27ef945b156e2d4ef25a4cdcaff045af66a22e5a19e91c65ca17a59a2c7796f24d7a8517a25ddec58ebdc728e522d7a1ee53a141c5329728c9986f4c93538a2d8af956ce4314ad31c86856b161e63a2c568cf84a8dde2cc4361e4364eed829234742fd2a254a545bb433a7e919de27eef48516ad1a634d6663c144ac45946bf4a851afd8a28c42b4c99a1e4ed1d9fa2d5b0d788639b46994686a5463a944fca39e893b1ca35fb1416f3f4589fa3da6bd0f19f871049cfd2738afc42b3d46ad7c8e50ce4b51d38ad40f6955fbb49e8f95fb144ee7e2f63a3d8c5232bd5289eb14bd7c92d23ab567a3c294c5778e51f2c55f91967a8c4882328f9aa3b3f10a4890f233689fcd44b5cb3b1ca5ec8cf63143daf54a1353d962e50912d946ef6789521c2333548cf69111d5fa2d661c48b17e3150a51c8c2457ef17cab5ef25)))
(br 105
(br 61
(k 8 13 0x3fced172304bf4a87eb0d3a5890912e5f96eed56c3425477518950954eac5862c4a15f8a52756ef917241cfd4e8ad5f87e9f2a516a76a756e2b49d2e44bd5b091f23f53ac31faed4baf45697227e20f6f9789c9fdfeb551876a7f2f15a52d6aff5f80bf97bf572a30f99c89fae5fa9d61b943f67e5ba763f49493a5cb944ebe42153a3b55b0d978f913b212fdfe0f13b5873f1723c56f3b1874b2b878b0c2b56eff2be3f586454f15bdce2ddff4b1825c97e13b0d0a578c856f3b3f85ab0dee8b24e494f19fa3e13a78a4af71e2869cb1f1152033921af18fd6e46272496971f738808ad585fa111769fde33f0ed7e84a95b25222ed78c7e7627e93c14f91db6f272939fab90bd275f3291f2575fa2b49512b49848b4c251576c365eb3)
(br 69
(k 9 15 0xc12e4648a55c982a714ac710a3e5524cafc2ce5e3f4f12fc52b1e0e6f27ea58fd3047ec1d1a18e78bf68221a92cfd4b7c8fd17e7eb1cb92923067b0d17ef121a7e90d2f4bf0a15fb1df35b13a8689ec35fa434bf31de36b97a1c45539444fd528892b5821425c88951ced8e2fcb541c29572fd1075fab4de4bc8394641cc146a8231c5f972e54365f6b4392143456af44a90d4855ac10bd9791aa0ae4549422d5322648d56afc224a10fd428fd60ae54ac727e2fd3f9987cce42951572a1a304bf7ccbc2b54a8a915609f333b58bf2b5152244f47d3f57256a94f920a7ea2ac19da8cc6ff14b3fd5a242ff5a8ad5e84ec144a94656bfd82e70a57c81be82195f2fd4ea5229442a744767e97acd175c89d0fd9fd2c7caa51513b13b2f7e8195059fa669d7ca161a13254a147e8215132f8692f82a743b4fd448fd5ca944fd664952f4762e9088ecfc9fcbe1aad7895b2b73f21a5296a4f62a454c9b0ccc789533b0ad2a56a3e52120b392a54a591155e9f28685e9f286d6e621f2fd4544ec36668504f99a774b7fadc112b905c98e957eb05460bf788aefd5090d10af154878cbcc110d5b8972dcc15c93925c7cbc67a2e656fd20a23a556628506f5cce4f17ec1d3ac3)
(k 9 14 0x7ccfc5ca5cb31fac720e51c8c1524855a634bbfc5e8e53e54e0f99798d464bd66e70a797a0e18e938659fa9c2e50d7e9e2938ed9fa751e13d869ca3f48963cbc3f65f3f51b0c3c63e505fe0897ca1b2f27a662f50d24a86be4b3938495e27f152495f28f21a3e4619db0d47cbc4ca822a5daff9fadc7389fa8d863e56e13a5497ab77f8c339c73a8c789f2b718673a3e4a3fc2757a475667c88eacca53e62eb727e8bb0dfa3e4f148c6392578c5c7891ee726631e828bbfe0f4b09c9fa7f5385c9e27f5187ea9c9715a7eaccde29c7c8fea3182b37382fd06b35b815a6f3facc738dea723c2348f22e7695dfe3fc8f73a8cb73b12231c2b64a82bc5321ad6e45c4dc4eae50d7e8a520a9d7cadcfe30c6f4fc618f973c3c27eb37e89d7cadc769f231dfa3f4c7788fd3c46731d3f35cbd4e3c4f91523e68e3f8fd14a4353af935adc508fd3e68e20e7ea74609f2a735b0d1f2b)))
(br 81
(br 69
(k 9 15 0x22f3f1052d4c99f98e78cbc7ca667b93378d7c2e4b53267e172932debf3b0325fa7cc5c435273b21a27b0e7e1f260c5dde434b930c86b243c5873331e5e1e2b90f6b51928cb05fe5b17221a78bbc2d666ff5ba0c2e50d8296a172932dc44b0c569131722e90c1de24792541cf918e5c849b1cc3508892b592fd9f8f91e25aaddde21c931da509217895c7b0fd2bb1c2256e3db244690d2b5925ab05ff4b1f22750d3f9de1f2c33251e20a4852d72a2ac17f860bfe662247cb043058664a3cef08ac1c892b582ffa5b9c234fd3e5419f88531d413c66630515112609f299072c1cc1456668d7f86352d33738f91733f1736f3c478b9cff3dcf6394f91ee7288976a04769fab91477e8fd9f91599c344850d998c53e5eef1618b914b455727d21a851e2b510d4cde2c55b88d21aad17263a545c8be851423b4fd5c9253f61a639ff1515a03ec95f24860f4b31d8a48498d74fd4552a2671722b0d21a76a3b2142bc526bf)
(br 61
(k 9 15 0x3e4e72fc2759e7fbdc2d49d679ce324e72fc33cb397cf61a27b0d19e9d0cf9ea1ae7060cd61abf0e73f97ef17c8f1182e777c9c2e4f15f9de202e53bcf905c95ae725e5b0d1f2f19789d0ef91bc5ee3c42047889d2b5927797860a559f0d22a86a0a789ce4159e5fbe439e5e2d50539d9e3c57eb30c53b646789ceef938c91ca929dabf12f2da74619253b4af96c97829930d12e5a89782861b957eb99fd6c8a9da45476a24ad2fe1a304bf7c8f9314809dab92fc5abfdca3f45ab946097ef910d6492325d724357eed9f876afcf10c54957e78be47fa5a5a97ee57bcec9f9fe5f89fb04bf7c860b9c5ad7ca9afc7cb3c869074e642ff13a5ca1a485ff3f4a85cc1c2760ecf1825a97e30c83ad53a869733f10553827ae4bf76883b3d6aff728b52473f21a78afc5a8f994876c1cfd4eb3d662dcff14e869dab92467f8e52b5cec11f27fb3ddf4b)
(k 9 15 0x1e264a4c2d4c93c6bec30c99f906b721a3f4f76489524e8124f0d82b3c3c4f9979de4359e7bc8c7c8b9778ad15a914564ee71ce23c395f2bf8b872b9dde18e1f5ca937f867c04186679f67a1ca7d56be4969ca2e45c9f67a31e32ff9c84a59e2b50d73bbc77bc40e7479e27d9e84aa4d7e2fc47b9cf156be64a2fc449415fb1c15aa52cd921268f608c712af95fc5c1f67a5fb0c549024eb3c8b98e262c749bfdfa05ab959f011179e95af920a2353d7295aff1053e4f19ea323e4f156c946493f5b8c9618c332464a059e3042a56eb9112c715ac97fbf47391707e9da7296b531ca5ac5e7a816792148c937fc1cd74b2669f97e3c4a125c7cb144bb0447b24c71da3dcf14552a3c5157c876c55ca22a7d63afd261e2a95b8275f2c123c7ca672f24a5aa96bf7388abe445d92fd0fd3e50d8bccc7e9f23261b3f3dd9e24ae712573d7c172e59c8c97ebfc396027c9fe102c97eb3c7383e58af139c8bb25ff3318a3fd725b891b047fb151a18a5c89cc8526ff33d2e4056a43440a1aed042ab552ff64cfc314c97f8c92d59ef71924692620c977fb1cd627e8f2fc1823b5933f1fa8cb1d1e3dced0952b64af95fa4ce70f94ccc62fcc18b860992894667e2fc499f4a763bfc2c4b57f94b1ff3f2781f5ca7ea1ac1202b54087ea1a3f5ff171fa0eac9869ff3f54892be4fd59b3cb73b)))
(k 9 15 0x7b0c9548b98ad7c3d8c95bd2c3f61abf14317f07498bf3d85295b4b24abf5bbc41326095b0d2e4f14587ea0f3b49839e86f905ebbdcec13f45cc1e96971266784e9ad6e4144ebc43c55abf094ab57e2549d8296acf2125ac8cf615a60b9d2f2703c64aad2d91d2645f99278ab5160244b556d2e5211d5ab053a2d5e27b918648995a9ac5b095296ad12ab594841ddb192d53a7b67bdc7293a2fd074ac829ca8b4c82fd26e56093f093294fe37907a59415fc5c12a872657f2f7eb1c39d1e2756e7b88f41d8e17ef93f4275f259bc42fd676b1f2ad87eaf460c34e52829ebe6f62e5070e55ca1afd3c67e97086cbc41d7a4d5ca7cd4ef62dc3c9ea6a1825b9485e93c8cacd3a142b53e5e2f73d8f13dcc71f23e58e8f1f2b71ca0fe0f73d4ba55f21199aa4abd21e5a89a9025ca5e32e57bb044e942152f125ca19f91731c7c8f9394c78285b9fe2f61328c913a789fc869524157259a5e7a2cc5c96d7efda582a69d50bf4929fae5126a90b73b60a27460b9cbf7c89d2e4bf7e84ebf5e24147c9e3391e3251524e8954d572fd879fc14e6f14e49c3dfac79593f28e9fbdc405022e4f190c1cc11fa4bd821727b27e63b052ab321a7287ca1ac55b90123c2fe7ea5bc56a992025998225e973c425d2b8790f4fe0a4ade2b97e8ed43ce723a76ad45ca1f050fd41572f18392f4fc195f24350b0f04493932d2e7e87bc56e9d0f13dced3e64a3e5251ef1d0939fa1f054544fd66ed83837a74c70ed9fbc452e7e3791e4ae1eb91925c9e2bf7ea842853a25cbf26b0f5c93f4cde20284bf3f7882f9f32b8785cc557efd13a5c8ed27efd78c1d0a2543c67e87c353227e6497e3e61efd17e648b921e8978bb4b55baa516c3)))))
(br 105
(br 131
(br 149
(k 8 12 0x1471ac49672849e2b30f594a1a78a6c2644c9bd7e0fefd21a82a4a8abc5663f492a2af115a3f4f14a9726357c5c2645ea54c61fc962b4953586b22d6617a4ad0423d7b252d536e70b94e8bf5083d65e5fa15521055ca745a902a14787e9eb390854ac54264957aaa406b97bd55258bc536c31497e89ca4e6b0e3217a8a5a2c93a966b928152bd92be492bf6c2242f59481fd5a45a44a926630eb69d868599869d13d52cf25f89d82bf572b71057a8f156839682e715e5fc5c5494227f0d58b0cbe22a72a8472ab461bd4569630d388f517e54962e518ea50fa2bcb138af45f8a994a1a78ab64a3c484c542a515949e325086c3cbf7cb0c61b9c3f95e3f456bc57f174a8c311d2fe9717187050958bbc4255fa728af82b9c394e21fd0f1e2bf3e90f2fd864b2964aa0a7888297e7e8787e9e2ad5fa2d7293)
(br 165
(br 69
(k 8 12 0x7cafc21af58e91d495f2b724a24b3f3c50d90a3ae72822dcbd5ed0d99a32504b5056bd6829308715c4f434f5a987117a60a54ad2e5273390bfc1095bd4cc72e63a31cb90bda0cfe2a414f531c56bc4adadaff2e64217a56c244396f338685ca1c2b48f5eb9c23dceb792cbc264c714a7e9e2b33783fafc3c4feb3438c12cdce5b48ea1a9ea67490fe99ae5255b8b922a2de7a5fccc82a2a254b99ec845fc952717)
(k 9 15 0x2a6bf21ab315e3c5662cd0f2317a7289d8684eacc4751e0fb1d4eb950d7a892aa413af52b68292acde213224253e3a7d5053af52130d0a92951f257cadc274c17c8ad2d5ca2748f5e84f53f4eadc84a4abd8692f4e5311e286d244365e91a550110f2559b9c51a46b38b7242396827d24299095868953f53d5e9cb09a99211ea72a667e2427a8a324e2a28c9386ccd8eff2322544abf51da487ece602043a550597a674986901254729fa9d4345188914b4914a835bbfe7a10e49cfc3f526c707d5292a28c9356bc64b170c1869e21e3214545e9e3251f292c344e9e24cd094961b234381868292cfd262a4b510d9f909496a6bd03c5326b5782b61b2f21b1f37acdce21a6f1ca8ca3e9085566684c34e59193c7a9fa86921243333e9214c85895b0d394a4a7abd84843a54bd04f90b956b530bd5aa32264388feb590cfc29541266933e932c77fa6c7285ab950d7a82831f4eacce5829210e584c9c52943257c88ea82b324a3c4b9a085b8e549ae63b3f738454e53d6822b5325ac8486953505ca63c7dfe3d50d13a5fbe486af42e57e8f9fee50bf2bcd624af13f882a1af18f8b5105496931f2fdeeb311da08f792b1e462f484a4b0d1424957af916a15b0d2f4a4b942c61a958485fa5435b947eaf64b5305cb94bda08e55a89516ee511e5caf64b3f05a96f37d253a4242b5224ac961a3f572b30ea7c84a9727da0932264b1136bd1fa1b4faa592b1e5e7b))
(k 9 13 0xf91ea889f2c316e2049d4350f2f2527c9cae70a921a7ab1cb4aaabd4b8a92b57e153153950d5bbfc789f2445864348ada51997915434fd22af18b90d21b1129aaac54426ab217f89d3c490a2aff738c339c6196e4f1ef0f092adcc735cbca4915aaa7aff15a3f4e54350a4b8ad788e53d43956e4450b0d54afed617cbf1bc3f652495f2b70fd5c8f53f4f16190d3e456bc56f2f24a8ab9c8889ecfd0d8a82b5eb4116e56d5642ffada2c3d6427c8fd5e8a9868af2fd2618e909f2f53f44450a4bcbf51c3586444304b52b5eb210a30c2c10e24aab485aac342d4c1101aaaf51624d8e0bd3892a80a1c939fc55fe9b0ad23a37a64957a97a1870516e57bd5f213ab717e2656eff7292742425cfa2bcc32dca354cce1a43c8ea1b091324b9e32149c72a1a90d3493cf47c9097285cb944bbd64278d048e87fb956a414f5618bd31e4b393d81eb414f52b210f54aa0254e4b39101728f99292586ccc9c9fe27af761a12554f91fe54b94aa8871bd2b0d99856a1af192dec152b530dea5e8c3186f5474bd7c93939c87a1c9e83f89eb59cbfdca4850f4f41f4a9438c137cce1a43452c94c363d6d3723)))
(br 127
(br 145
(k 7 12 0x5abd4f6bf1ea9b2ec2fcb531d3631c39536b50c78cae672a31ea8c8849ca7b28cbb1521bd7a9b97ab45d8f916a84b94f61eaf922a7aaa422ea123e7d9e9ea56b9443af6723d44ea130d0bb97af44c8ad84b969ab720a988c72f63226ca322af97a8b70f69726635a8c25d5abb22a1f46f998bd0fa9584a6e1ac1)
(br 153
(k 8 12 0x9ec44fd1fb5b2234d25a4d5fac11fa608a127d6f150b7729da2fdfa2dd2145cfd8a8fd2b4b522a9eaf42b57ee588cc42d62a3942e4a17297b155b89ec544557e9eaf41128d13ebd2d57ee588c041372f878c72fc0fb3990ad4fd1f24b4534f8f951b062af517e5c82f4c9459768913e31a5d5a262bf28c3a896ae66a72ab62213e979314557ebd2e42f52a5fab46494b22c872ad72a37e93b2ec2b49f5f9636b05894d362c577570f92ed2e0dead4588b4f85713e6f4dcbc569ea27d2a2c24da344993e958aa8d8215a8917755262b2aaa850bb36b9410a8b5487d215460fa56d128b4fc556f0d)
(k 9 15 0x9cc845a96e15c6b609fb150b75e8c14fc640e54369a9f7e9820f563a1ac1172869cafd3d898a0c7b0e5a68e5a0a7d6f1f11951820c6b52c656e09f5b87c9ad470d7ec5c7a8b51424abb41eeb68b0a99f8a36394f45bd62a20a90aa69b0f52b4952e642425ca7b8f8bb16e608ed568ad9aa7cc726e16eeda488b5caf6324845d8d61d4f67cd244855a14956972bba7a2c4855a39422553155bbb45e89b588b14a8e52549f22d5b0986cbc4b62a8f8ad2cf4b47e421da136a38acc48b85aa8e2b0105b98e5aa8e2a8f8294fab72b642f52425e84d4f545c855a1163b5023ec85170fa1f5dac751c66720f52bc55194342328aaf476c351e1db0d16a285dae53d88a9ea274a986d6d16b7090a2dea1da8b2f632176ada2c2ee422ee7eed86ab416af590a665e1172deb596c6427633050bd988639f44fad4bd8cc548fa323e62a2ba1367d9c88b5dd4c8a93226d6a3ea8e42f522a1bc4a9ee421732d177211464a9731510590a2b5d45a2f0d60831def31055946c712abd98c54988ad94846cc43f97649ca52d1f69f0d07b3950d3e9db1f13e1828a9f2a386c5dfa394ad2e48a9cb5b10a72a0b0d17a72c0472a645d8e55b9462fca3468a51f490a0a892fcad4fc5c11ae5152b9988bd8c896a7b3109b2fd3f1580ad6233b)))
(br 123
(k 9 14 0x48c3b5195eaac91c044051991c1498a3230cc77a859ad44fab61218f2b09959cf51909959bd4b982cbc17e32212ad23287ad63a18652b1dea25495ae44a8712556a4f51d5391e4852b4e849cad8ef504ecbd6663a4627e571982b0427c8f55a3e0955894ac72e47cc265e4bd0121f3125ea510963b04f99982d53ec13e4589723c48f4f88f55c149b98e78cbe5613eb52f47889f255565c8a32e58f059d8b913252b1cc32cc35a1c2f4ad949e221d8e9b0bd4d966788b3136a5639ec21eed2958e0eea92cd6a2f55aab0f1599f23b58ea391c942f5862f4a5405310da52c951624c182bd2958e78a7c24a855e96ac34d85caa4c720223b3f9292556af45e96a4d4b54955a9f558bd17a7b0b5618b5599014957a4958e9b24a16b1d27b054963e27f2587aae462b4b926a63cc426a9f5a823d3eb55ec04638934bc31d367b5e8b511ebd07b559e2ad4fc967711166156f99984957a7ccce3a8882acf563cee1e0eda9a7ca5b0caf87719c7ba9aac2ad8e4fcee3e474639730f0f924ac184a7c8ea3e31cb91735387aae56fd)
(k 9 16 0x11104aacd5b254045b982304528c14aace4a4f623051ca3944a61ab7166869cb3d3c84daf44bb941f54e928e584ace5e1259d9ec5e98653936425672f4a8c12dd25182950a749566295cab982bf4455461672556892a6492a76a313a2ed72c18291110d8aa8e0228c2964ac17c82e4b33597624a2b61aa79787f0fe6b51d2c255822e54e16d5e1e4950a5449224e92a5b22d66173055d8ad2ccc12e5473b05d972af9e93d3382b4debb2bc454c13e49ea797cadfb1715a88895929310955ec950d7c82bdcaa316a5e9722561b251cb1180c8c92a1a53486c8c07b5892b52b1e4a0b19dade1b057692317e246e582adc26d0516a54afdcb118087289bb96628092f20a9d86adc30c4eadc5b94f5714e2926f4dcbe1ac17c84855691a540da3c8f6a5a992b54d862544ab96472521a63a724364613a4acac4aad4bb61b0455a1a16515a4e8593ed6ea739496420e54369b3b5f84ec360ab701f27353cac5ba2c7b0a961a6ea60b753cac9b9b81368753b044e856d6d164ac8b53ade1a14ec163cbdea2dc2acce951865bafc2e64a13a2dd5a8b26e1b2f17a7298e274a72b49b868c77a886c551f45cc115647cf6c722e73ae4539372f4a8a4ae60b3b1ce6187c94e675582d916b71498b8c7434faa72ee5e24c2565224d72c30f950932b75f82958f25292b982cadfb0f))))
(br 97
(br 149
(k 9 15 0x44411f27929258aa1af908aa3c88c7c7f9390d5dc142e44ac7c54966bf1727f9388acbd055dbf412a5ca1b0511e173054fbc6be54cb90f94ac34498714fbc57e3c4548ed8a854bb4c5038db68eb578afc456522a61a17c5aafde2e70cf738fd18a4f4ed5abc57f33458548952a5da7ab24494b9455da2844a849d25726f7ec14549055c89323d62f163c1c8397249507868951b45cc4486adc20a94d252a116a12a4c7928b541515117255c864d345fd461b077684e4954ec14e52f414b3c97f4d4156ec5054a560f0d7c82228b5c8284ba1424cb3d7e8b92ad4459f2c54142760f0d1622a62231c8b2a60eed7889d33c919ca678953953f1cb1547c9431d6224c8b54c1c5883962a285f2731fe6e3261ab725a2d5021fe6e12ab54e84ea9d8e3261ac17a850c9494a9c49652b91151ca5e98e7953cbc3e48ab1d4208d5393ac739573050715588b1f55213645aa542116a95cafc1268b9489322c1ed0549a75721328b5487b434608a69e4f6c75387350c8f20a47ca7a197e7b55a55fb0f)
(br 145
(k 8 14 0x7aadc4c50d7ca0247cf1435ea7b2023e5013d50294860cbcb7868b73e44caa5e212a82a5ea763a6c7a9ca3c50188aac4950d789da16ea97aaec2dc5b9529d86862adcc1434264a15d947257c8629ca43e1a0e597c35769910d5dadc5a88aa561a2e50d1dc7f296bf21acf72a8e02e714e598b331cf631d3626c5abc4c705fc152a0ceb35a98a43dcaab928cf2fc495573f0f64d885559dcc7519253d40659aaf63292c244d8951eab34e8e55c91963c15822cca71caa3202789ec4967e49652788e52f58e9b0ed4a9252e4954856a629194949ea4a7b5e90f46487c046797e9fc95caab88bdc7b876a1b332442fdef41518869f3271f25ebdc51b1cf63d50d1e27ca1aa31e2868f93c50d27c3c948f978bdc3dc54a55da82b1d3707)
(k 9 14 0x4aaad2e21cb75dbf417ea3809017ec5c3048cade2e2327acbc638bf788fd5cd0c8c8794497eb7458f512a5fc444a867a0c67d0d7efd55862be4315f2b718a89183191fa60bd57619ccf1e280c446792e33c87a18a915324b775497abf33bf44a9f22544aac5eac10c1728e5262809e4b17cadc808997a97a3d58e264b712a7ab061b2f4dc3c18e7299f258785ac961224b0951892ad42f4e531d370f60819e7caae4b0907aaa4b94595618298ca5370f7e851cdcf1172879e228e328b2628c854b966e6384fb15e29b098a6d3e5ac7e3392e2425eb144290151b95122d4e567aae22f71e2146f15f9ce3b45c929436aabf04ec344bcbf42af5db1909d5e98e869f30f1425c8a124a8aaa5da2ab0d4e84c91742aa5ea06f86ae486afd8a4951714d4287137c856af10a12d4bd92917484bd8a8a122aa9275fae74590d31c90a5222ca386afc63d041c4c710b0d76c644a41c5db535e84abf5f23d4ed63838ca4a6a932f86c3c7aa2a2230f928ed6382fd2f92ad4f5316427c81c52e4593b2f86bc53707)))
(br 93
(br 145
(k 9 13 0x18f2525e4d55b0d2622f602252c125282a3ab76284c94f434a55a0a4a6ca7609320e3092aa9929d5b2f86be40ca2a537254c87cb150d5b91d43454c955af12865b8b75489fadde20faabb061af518a2f4c522e8494e10e48c264aad9492d31456c2484a9c4fc651224ccb55b25868bd17ae514672ae44c9463156f0d8086292556be4488b34c90e0a743ab453add8b0d78b9c0f2bd212e523246642b5a985095ae5a08a91dabd394404f57c85abd5524547396b3d5e87d2b441a645aa6c82a85cab70e526e022a5ea31e32a39c83d91b0d21a25cbf7abe42369226c8ba8ce2294a35cb945692e4d94ebd60825a46c350ea911a425364b50917d2e214972354ebd10d4bb945e86f868b9528ad1ca7d1ca712e52e43484af53621abd53b0476a6252612314e5828c5414a79129eb96021caa925c54a9c3c86f15ce62fc79234c69b86a64489420f2992d50e4345aaf5364550d2a4bd53adc31c4f4fa5aa12e58085488d409ac768a953a029b86a8e5eff)
(br 149
(k 9 16 0x2b4304ad4962e4961af916e6089ea64a78887c966990a55cb062f0514a4ccb38f8a745e5e49445ec659a84609ca59ae60a2644c927175fbf42e5fa1f4bf4b5da7a8fd444b7448ad0ab82bf48698a7aaddf2294f92931733c529f2414f97399f571254b642828ad5f87c9daad679ec869053f45095aeda4860de64a3e4fd3b4e2294c13e54f2f1fa7c9623e642b73185fbf4f50b12fd05a494ef91ea7eb1c2adfab908b9088b82852c44993c87b1fa4c8f956aace611a52bf4929ea991daad31bc68619ebf18292a86b110d58ade66304b91eb250ad788c5494b93cc844955a21aad7c8ad7683e4e3177eafc868ad7892576878d0d257aac4a48813c4c74364a18efd3b5730549c3c4b492bc4739e3157c9251413e55673878a64b72b527210f13192549ac61e43c5b92558a5ea119eb514b4858a3e55a4f622454f915acf92aae12ef1825f8bf48490a0a4bcfd5fd242664222d7e7104c9827990a0aa78792f0e2fd1495893253b04425425aadc56853d35124bcfd7cc3c508bf3894e20b1117efd15aa094e4cd35122dc7897ead1425fbf5f22fc9929d8363398bf4142ae4282adc39562524b982ce43951e82bf43c4e790a0a5fc4526444ad2c4888fd30536bf0789cf3d172bf8899c868e79e96231488aacb590ade66ff)
(k 9 15 0x17e7297b011535e8b972bf418a5eadc92ab45690efd559e2f90c52b5f24f4b980852ae421d3d2e54b017ec5c39c62bc62e39c73a8cb7808c139c4bad52931e1216e25e5f1915a3156ef186bbc3f4c12b50e1eac11dead588cf1db1130454bf57e304558fd8b860bd454bf59ebf298ad1e4f915ab11f2cf0bd3e50e58b9c0b17aab5e317a18ef262f929b0d1fa78a1a1fb314050d7ca1c7c919495e22b61ab15b863bc42b5e3191fa5c98f01043cd55a2b5e219ebf15a877e8ad7688b136795bc365f0f0338e772c554639480a7b15077953729f31f4369627f159e84495aab90d356e16f1508972a5a8ac7c728632de5a8788b43c5291a102ef5aa8e2b011320ca631d55a26c46aaaadab61e116ad5fc365e22aef2f44597a15a6397c3408756cbe1a7ac3c8ab9c485ea3d5ca0b1aba5e51d2446946b986afd824548bbd49797ea98bf8bc7c46aaa4bc2e4a946afe1e1468d11a2357ec14c41467156be65b0d7e93539c15ae55fcc49692d978c53957f0124297860b94c55fc34788a52d45aa2cbd96cf622ff)))
(br 89
(k 9 14 0x3060a7ec9c495f21154ab060a4148aa54b927b277eabc5f9e2738b516a9d24b0d2e467bc4414bf5b9ce4e24a7eb244ea1a5cc142561abf24a5c88ba4b4b678ad2d57ef11e22b50d388fd4550d4a9412d5724fc294ad78d2e4ae75794b0a5255927b15f2bc2e5259ca2a6f828255163e9db5f1724a9bcaf78858bb4869fa76a557e9363c1c415822bc78afe0e41c838c97e8fd9b860c14fd5fd4d3e2743060ab90b58484c9f60b3716a31d927b978ad1098fbf5564944a4ab92ab49289d2e60a495e30767bdc183157c8c718e992dc2e5ca5293a5aa8e0225cab222929ec12a7b638c12652f2f2dc495e2a38689724aaf28c9eaa292bc50924a84851c962a2f52586be413a2561a9957840ad472ae48493224ac94ac349d51c05ce0f13d9fc4db3c4aa124ae4226c7b0b54dc86c6af139728e52544ac25dac723a39683271ea7684055e4baf47ab3d3a1254a9db098685192e57b9457bb57223ee53b58e16a7f13a3b52567a8c869dac70b53b5253d92567abde34b8394b0b5415821255ab0652788e53b58e9b1324254620e992b6962b492c1e561da4ea8cad264f14db3c575ea5e92752d6a1324aafc8389539a85da20ac14e85ec9476a4b074465213a266024aa4b0524ae5262274a58ca4aed63876a4aa522283b25e27b14a5a8bf82a125685aa4b1d16a4fe4a7b88aadef23)
(k 9 12 0x10d1925897ea918ae50f67891d2c44a9eddac70991ee0311125435e21925fa545a8b12fe4ae57a821d8a3d57f437cab4828915f862a4b0d78892b95ea2648aa0aa710e82ce5f2b70ed5c98e4c4f504ab947abe4e7430e53e6869728d5a1cb412425fbe486899d05ca7ca8d6eff18e0c73da54b1878970f53da4a13aa723a971ce870f568972bd0f2b29e91a8ed0c4b8b9878bd3155e125484f2a7639ee223d50d3952516a4e9cb5910d49696790b5ad94f2113245486d2cf290abd6e27f0d2d48ad0c33dfe2d603391da5ac448a98e67c9546ef11d3b4f5878993b5461ca84ac454afcc518a3b4e53684d99c77528c53b4e53db1c0a73f2950a488f62f4f984ab42e8c52d63a3e60a2b612a3929194f4808aecfe4a9e9ec2d662264b5729018291917f31768a918aef0f6bd9ed4c2f64a172a92f56a25c5fa1442b1c494f651bbd8a3152572c7622f7)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [107] [101, 113] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
