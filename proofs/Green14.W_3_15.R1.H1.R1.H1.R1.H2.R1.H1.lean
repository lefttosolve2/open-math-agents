import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1

/-!
# The first red cell after 108 is at 116

Extend the coloring by painting cell 217 red. Assuming there is no red progression
ending at 217 leaves an avoiding coloring on 218 cells. The certificate refutes both
possible colors at 103. Ahmed, Kullmann and Snevily give the value 218 for the full
van der Waerden number W(3,15) in Table 1 of arXiv:1102.5433.

The bit-mask propagation and its soundness proof are due to Michael Siebert. The
first-red bridge is from minimumnz's position-118 proof (PR 90998), and minimumnz's
PR 91850 splits the position-116 case at 103. The extended lane verifier and the
two position-116 certificates were prepared by bdolan02 with Codex (gpt-6.2-astra).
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

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 < x.val ∧ x.val < p)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    exact hmid ⟨x, by omega⟩ hlo hhi

def reject4 (N g r0 r1 r2 r3 r4 height code : Nat) (s : Nat × Nat) : Bool :=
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
    let M4 := tiles (Nat.add g 4) (low N)
    let s4 := advance M4 r4 (splitLanes (Nat.add g 3) M3 s3)
    let clashes := Nat.land (Nat.land s4.1 s4.2) M4
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    let off3 := Nat.shiftLeft 512 (Nat.add g 3)
    let active4 := Nat.lor active3 (Nat.shiftLeft active3 off3)
    Nat.beq (Nat.land (diffuse 9 clashes) active4) active4

lemma reject4_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 r4 height code : Nat}
    {s : Nat × Nat} (hchk : reject4 N g r0 r1 r2 r3 r4 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject4 at hchk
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
  rcases hs3 with ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩
  obtain ⟨j4, hj4_eq, hj4g, hs4_init⟩ :=
    splitLanes_sound hN hj3g ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩ hm3r hm3b hl3r hl3b
  let s4 := advance (tiles (g + 4) (low N)) r4 (splitLanes (g + 3) (tiles (g + 3) (low N)) s3)
  have hs4 : StateOk N (g + 4) j4 c s4 := advance_sound hN hj4g hn r4 _ hs4_init
  rcases hs4 with ⟨fr4', fb4', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s4.1 s4.2) (tiles (g + 4) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  let active4 := Nat.lor active3 (Nat.shiftLeft active3 (Nat.shiftLeft 512 (g + 3)))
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
  have ha4 : Bit active4 (512 * j4) := by
    dsimp only [active4]; rw [tiles_shift_eq]; exact active_step hj4_eq ha3
  have heq : Nat.land (diffuse 9 clashes) active4 = active4 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j4) := by
    have := ha4
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j4)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 4) (low_lt_512 hN) hj4g hxpow).mp hxm)
  have hct : c x = true := fr4' x hxN hxr
  have hcf : c x = false := fb4' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf


def rootR116 : Nat := 0x2000000000000000000000000101000000000000000000000000000
def rootB116 : Nat := 0xfe000000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → 108 < x.val ∧ x.val < 116 := by
  dsimp only [Bit]
  decide +kernel

-- Expand the ranked branch cells into the decision-tree format used by collect.
def cellTable116 : Nat := 0xced6060205d2d8690903d4d5cf080c07d1040114ccd30a120bd0110e0dcbcdc8ca13c7c9c61b161917c5c1151ac4bcc310c0201c1824bac21d1e1f23bd26b9bf2527be2122b42cb02bb6bb2ab5b230ab35b8b32eb728292dac343132b12f38afaea83c3e36a442aa4443a9339dada26a37763d9c9e497e3fa788604c823a3997513ba54862a0a380a158948598404ea6658f926656795e50814a478a89997d5f96865a615d755b787a837b579a905255778b419f5c874663598c6854538e4d6b7f9145939b8d954b844f
def expand116 : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if Nat.beq n 1 then acc else
    if Nat.beq (Nat.land n 1) 0 then
      expand116 fuel (Nat.shiftRight n 1) (Nat.shiftLeft acc 1)
    else
      let q := Nat.shiftRight n 1
      let a := Nat.beq (Nat.land q 1) 0
      let b := Nat.beq (Nat.land q 3) 1
      let rank := if a then Nat.land (Nat.shiftRight q 1) 63 else
        if b then Nat.add 64 (Nat.land (Nat.shiftRight q 2) 63) else
        Nat.add 128 (Nat.land (Nat.shiftRight q 2) 127)
      let p := Nat.land (Nat.shiftRight cellTable116 (Nat.mul 8 rank)) 255
      let tail := Nat.shiftRight q (if a then 7 else if b then 8 else 9)
      expand116 fuel tail (Nat.lor (Nat.shiftLeft acc 9) (Nat.add (Nat.shiftLeft p 1) 1))
lemma pk (g h n : Nat) {s : Nat × Nat}
    (checked : reject4 218 g 3 2 2 2 5 h (expand116 (Nat.shiftLeft 2 g) n 0) s = true := by decide +kernel) :
    ClosedState 218 s := reject4_sound (by decide) checked

set_option maxHeartbeats 0 in
private theorem piece1 : ClosedState 218 (0x2000000000000000000000000901280000000000000000000000000, 0xfe000000000000000000000000000) :=
(br 82
(pk 9 15 0x5366233bd1d25403ed01e46d1231cf59581228d245dd30c01baa96006ea5a03e95f4ccca5aa84bd8820914fd7586d2a453d655ba06dc361088950908555d4f5011d623c30570c2aaea3add5bb8b018f6104b5228061edd622b516c29ea8010c605846a3a426480a2a1a2a8ae22a54444a8e83a02b88aa288a9519325130672a122288a222a89a0cc900c64aaaafa391800c2200d5474b49596811156273b276106faaa0caa8e25e8966ecab0c32897e803b9051061ec155b72014fab53ac75b941c4827f506b54e9015845754060683b0d034ab3d47b4d0c3ea91018fdd526aa9d3b348803155a61f5a25522a2455dca0e265300e56102c2d1e901802f48c230e56b40a320f60a9baa2d78802298051108203810832e5060399c49aa95f489519408abab2b2d01f389333d48161f53f6c7a445ea86a3a347a55429b4c0d00ac33dc8d340278a960f845648c2e92998b3f756d495688355430fa8682a6886fd4b10c395b5052980519048681ec15b65399a463ac1b0d0e22a60c0fc4c38da96a0294c36b582af5110fb6be31063b0e274c0b8841d6882031d0)
(br 126
(pk 8 12 0x4c7b4665b555498c3992b3d77401873d51982646e660666300f751b3aa6c482a8e9d60f9683ad140fd8630c01a6cae2603e5aea11b355d6aa1089ad217e8c1684c09bac8903e348b4b56159baaaa2806dc3755502159836c378f74b9355165a037504098606cf69a0bdc80a67a82f08aa4362084260100f047eca80561755509b54060662a1307b4d0411cdc27b0eac2eb01947690b35684362459427ebacdb01b04b90198303620c3722cc)
(br 78
(pk 7 11 0x2636b02a12130c83dd00630c665d9aa832cd85620ae42648816122c746a107bb222d0d54b1d30cb5d605adb3ae260c31096a4922030c628d54c7621222d376d685665680c6980c0ca454b28404846a2edabacb4418d541b6c01b08c30c3b545064917d2d695155a569f46a16a0eb69440d880c688)
(br 74
(pk 6 9 0x3436b2a5d61355c7f41d6c3168e8abaa950079b0423255d51632a55d5fd12203022c2298c240b4e958562748c955c476004da6c21115b6baae230e54dd018619a6832224461e0c69ee8)
(br 70
(pk 7 12 0x34262c33afcc132260323630ed40baa7b7544c1ec6a82baaa85501c6c3dba8915a8725509831618281355395edd434044812d71176117100a036486638b271b00ac3a91ef55d4b45bbd0e291dc96c1a4663a9681b2d007cea04da6aac32b408428b8106a32112b4191d6f6205a6ab725b22f44748552b6e58669aae48915a861fe8)
(pk 9 14 0x18dea80c676365855b992342830c418d07130527661863925ac3005306628389813187425c9a319a0c2d3141816ec9186736b2a18a0c6482ba9b601de25aca9141ecd414692d055a2aa84c2ac4e8409c019ac88660d4c44cd572684620066b6a43193423119250aa84d6618e4801b24c418aa84cd4816103301aa724393505a73455484c390b92674203d52d210623bdb0b4470b329841eab6c34d572426354619ef54c995fd8620c792db0d5b94198d632ee910065a04cc654921a1a6aa0f6491a6836dd2c04d565610406408db31319ca4792649733905ea580c1c80a390c33d82e48d41ca4aa4c99502855c93191a960d4275c80196da96506ad3d7ea830830d604745489664863a155d5bd28e9430ac41f1aa5a0a63db0c3317120c76cc5c4244061a6032d3109039229925b2b7a0d55551a0c625ea0eb45fcec1895a169882ca926265b2941200e26186b104c6182a48699060a022d84880c2418a0c5409a26221867b38883754ac30c14f793033a8337512a5a1206656ca8fb6a0c555856200cb6041cb2514455482652aaa0ce30211552392d0aa6a8cda6135595841d6bae940c60430ee6ea0aad1b6178f9ba8287270c155a1d4060a1cec5c3014b9b6c1405758c81567612d32f5a61a6169cee72525260146984c75319506302276d330f46d5863726d8c995dc8bb45126a3091018f639906020e772753175cec10b60ee44ad546662a50e7c5033c5e613c00cb4c4e65aa855a0cc39451698aec0cef4c43108a6cd546662730203e324268439311e2124ec6200c728a19988198aa623a612946600662332d0b4e628445548e4))))))

set_option maxHeartbeats 0 in
private theorem piece2 : ClosedState 218 (0x2000000000000000000000000101280000000000000000000000000, 0x8fe000000000000000000000000000) :=
(br 139
(br 131
(pk 8 13 0x4c4743685b3a574c0a648e41daad660538b68a52cf56da5c853056e4f53edb44503694e41d8286f2af723a6b5dc81388bec0e7e4962af51e411e5b686d0cc456dc9117c8635988de48c6b31da221244546c59ac6c0662d694347adcb68a87e01cd506974d51c8ab710894b120d1cbd60288b051d08aac4cacff5b46d35803f9c100d88bcda63c809aaca50742659b6851914665986a79c1390056d1d22dc9365c89b6ab4c765c873a50daab157486859a6d733317260fe9360359835dec26e36b9550)
(br 125
(pk 8 14 0x88fab0cdbba5107f72264aa22d5547fa35d28792d8c151bc8f26b0913515b916796c981b55851ea8d6aa00755821a1826d2685359badab1645aa8ec0d6f2aa22c69b0c4dc480d1d94774d301051f5699ba3aaa8d305779bad5546451248adad3b92241176a5551c8c090ea28990376a9155c11eb321f7ead36d18648accaf0b5f4a480f99048ea96a124980f541b5d603b9350f5b9e18b7450080486b26c6a7af3722121b0eb016d03d142de083c914b5796a86c8b1eada8a2684809d529c3c923aa5aeaa6dd4541669b01aa8155166ba51368ac1e58d51d6030f2031d60389452e422ee8031d68b2cfab3ecd5ee8fb2d48b5559b4c34c7dc8aacb30)
(pk 9 15 0x6d4d723821bed00e068f60186a6259d08397884845050caeb2fb4166cb2a8c10983562192a872f175013f9313a8ec96d309b550a1188c345311d826fe4c4eab3166dbe20eb3490c3e98a2b69cc6aa4b48558d1b4d38d1434a1aea2cdd61d4d31a74a1a6ed2c25869f88f90d6d45358151262174d6ab1a224c48d1aaed7935a285535acd230c1a15575893a4990d7d2abeb0e91a7eb55e9c18d61e48dfd4ef24121c8eb3b556482af49cbc43102aea135926c764b00a18888969b1c3029bb224d98d2c34cb9a922c49aa18c6f4e0e96a10c7c301ac80e9098e13594cea9b03b4de0cc8316e91262b32cd484dbaca175045a9d511662dbbbea01aae033d5753b4d6157b42cdb77536208aa631e4d51d613698190985bf502f94d447446fa845aa8ee6c09265a60cf9723f104c94c55029740d455179359a60cae80b1b758557586d146a46574058d9a63ac5d8d3c9ac01e980c28d553583798244d6028fabb1ada69bac74e8644aa028f315c54c6b4c7474cf70eaa8a31545569b4a2c0062e9ad57a6da124ec838f315ca33c80180bd3698e9aa8219ad57b5347900ad33a8708280aeb4c78b4c698aa4882aeb4c96f5869b68c70e8288abaee41352c112a45f112d9c805698114768b050758be4b4688bcd83a05077cb188)))
(br 144
(br 82
(pk 8 14 0x139c142d348216c0d8628c3a6188a3a63734586190361873b98315ca6f8bceb409a00a2b4e14d42bf9b5104bfcab43566d5a1a9ed444405f11b35685afa56eab058630c99c9f90c30e982c351956496a7d0de5ca8ff60766123320915fe9ad2975a3f6a75a52c6ef49a71221754f6269d3032b0db1155f8131051d86c210d3051cd162e512952b5f5e63a0faf31d052cc30cf942b4e0618825cc47604fa2e9ce041a702ab2120c1a74909aa7ca14f960d86408d38105310d47439a2ed45d1f28561acd4b558310623b022e8c3ad298fa6ac28ab0d546e4af2d05459e885b205546f699a2d307b2b4f6530c98131d9ca8d31a656ca85a153e85a0bb4d552a06f556987b813112b02408fa4082ed34d2e5461a69a3ccad0a9f4)
(br 78
(pk 8 13 0x2627379458112491a92d4a21aa69741281289636ac33e434a17d8501d61c2a8845c0be485511a65a2d5f4513e883dd69c48c3a50aa6db4d8630ed400ec1b4c699fb4382856193574144c342c09cd5be2b303ab30d4d52efac408c839dafc98630e146434fe502f3a221430ed436fa3ace43b28851855986696eb287ba0b6eb1d62850a531f3ba4090969a83a8a0a63b0a0a30a6ba20)
(br 74
(pk 8 12 0x7f68586f1c92acc84d85d5204a30d197aa2169455811abdb5542a6a94d33061879242d2c0ca801f442ac0d28fb6a1b6a58120439b0ed654d31f4a30b2a124857528a069434fd6974503321346dea95f3bc1983031fa4a5810ea9af50c339ad993e260fb69a5a4eca32143aea9a7f2aa04333026a2d1f4b1812d6581aa04f9f132fd6ab83d50c18db0a703e2c1eabb61d30333e201b81a50)
(pk 9 14 0x14d39315530cf29218603daa646ab4d5475550abe3a302350355a8c339809275464c2dc80a6aa4e8e1544793b6d33cc00831d549810522c7d05003525b14b1547604a22493302b52c48b5a8eb0b6ad11555069aafc80baa920e6920d3551dc9f1f98421ae8c08a21690c09f43c7e4427e9aa920bd2428c985a15a942548d4f2493f6175526b5960ab42ba0ea056617634f268892aa790319ce1515a7026a803aa264c546212d04f44ca505408d52d49b54986302122459d892ba1a65a63027d186a524502621ab5ac38549061c2a8c8c7db550b6c19c16da8144501506d3a5055460c70713151b73b1c3306a3048eda48e4312d0c3c999adf1390fb6a0b65736091148182a151451006541c969893232664c54650908ddd1839551d28de21698cc850cec6a9cc0524b6763c88a2496a4fb6c1dc9a6174b7020f2bb098931a6eb0c6e611574b70a9dae6176f3028332c190b676b985b098216c385d1a498370c2f04ec2405875a124d317405a6306c3192c3450d30e72b458131748a628c2c4c2a46a9511604c54a53108f942b0e961522d25672aa13a205a438c9b9b0e15440eaa8c4b46e9e2aa857961a884513bfd1d0ef310c4fd1d3463a09818790e7c766aa366aa350))))
(br 149
(br 89
(pk 8 15 0x1811d05315095bea5a8310a5a0b405316d91854aa6ae4829aad4210d08adf5a1aa6830dbb9d52ac112e4418a6fdb90a20aab35986da05586698eb61a494230c6b1876a2a7d21725a67d83378b4c0e70ad32b41d8569d2e34dd0ad85217241904456f614c1b2d3d65abe9ccc6f4618c331c90cf16307e300a6e817540cfcde82eac4d3b0c4da1cdb4f7067aa336da553182ec687cbea2e1624e61d6d0b341142316d890b1fec1d1662454c4e98e982c6c0abc87d0561b68a9aa33062db1b0ec28615862a988418561ee82e456f5eb5d24e955401b79af4f5de805418a8361ac41d28)
(br 79
(pk 8 15 0xbed496de8c30cd226234c2da1298c7a61440a036d0f6da6a80190cbada0f6db7a0aba1aa6ac2d8c3e466a6645d996dbd0030292b0a4c82b52995974c0190c74c86c7cc9325e82821cc85119a97981575a0c85124b4a63a6433582a144181404456b6658602ea85686e44864cb0eb60b2a9ba8d11924886b26b0050d9ba1b0df3582606746f5aa920a324bd993a7526b0ad418aea82dc824acfa81b1da6406da6f3048dd848b9d1497906bbd3cc0dccde82086e240a24b76122bac853183922e9c26b059190a1a74b1a2937a597902a0a74c87c3bb106024e10569a8406c)
(br 69
(pk 8 12 0x303420ab185f5fe83596b4912406c9268db2cc39314cdcbcc3786b3d5a65a554d060d2909d372aa37b681ad0a157b42896a4a68faaa74cf755284549ca4421aa9ae35d36928c34ce460a145d8d1f343322ab2b1024554590df4bd8d234b1b588d307a5f572133214b992190a75ae418beb682b1246d8aa8091b6f5542af4b4c056b6e6f43ed0aa98bf40180a68829528d1f68554c4019694c4680ad3104d25694c9209345650635a480c8d029a34)
(br 74
(pk 8 15 0x161caa8837328502499ad39c582409072d52877406fa3586b19790d326606c7f4f5b6c599c9e46d9c8f919588a8bd2c7f597224886b59a8f4903d20eaf59f32a0d74a0305cb3f1ae53248db65507b04d5706f24cc0844c893274ee8c944adb9552489931c0a45f2325ca48dd8cde858a88c772aa064f95ca48a5a8ee80db47ad25661ba337ada2ea480d96319b1bd1c3bb6d822f5af9bd990ad098f65a6d133a25abd163a25a15a65acc6406c69d2e8c083732204e941ad026dd51a1992297f332324a90c12144d54beb61437406f250c42fef4e4a6dcaae367f2810824d35475f9c59e63a5b456e4823ecc9297f212173ab5bf2aa123f4063d83984cd1f91d303e256849e6049f212688)
(pk 9 15 0x4e5475aaa532648199299b6312c5b62f64634e61f4aa16be924554ca4409adb93186b31b76aa1a683550f99972ce7aa3687da1618d135aaab604cc39906b2f5b63466d1c98c8155a75add32cd63109a6b09816f88e6d303369c6b0ccb35895811aa73236359231b931935b44c42f64cd7b2542d21b0e6469f8f68336db2c1cd326a9cc32e04c46b99588423ee8b36030b1f8b0d32aded11b6d216da34d86127c47d4c84379d5699924d998287c7b58699a2c6b0d7523258669ccbc800da65a120aad32d7946c42a68b434843d561be80a63027d0a908752c614c481188ed61b7624b19980c63550623580d12550c9619a73212136360069aaa15535a45b320511b2d5eb4c1a481997900c057acb4418fa5ad25eeae4deb3245d0b586187aa5afa0cd742f10a7b7ad68bd1a5f46ac298d8da8fdad1a7a20c604fa0bdb1696a2b80515095e8418e634c16e54b7519819688f3a216daab40ad6a0c74aaa68c60d3c97981f10d28d9998821557b6b4cb134c54aadb90626498a6cc8fd4d1da76aad6a660337596318a30b4552dadf10f2a30)))))
(br 154
(br 123
(pk 7 11 0xda9ceac88b5157614213124c469cc9896830e64bd114c5b4c31cc61eaaed04660d539c295a018dac1018a101ea9aa92007aa6a96c2b2673033690d25ac908a33baa102853311da2c02ea8ce06c33217e410828edd3718618c4f915316d6a9aa18a1456a094d627e906d339d5004056a407e664210e4bd3db0c0bf21f2549c805c7f22120cf9d542845ea8b1a1310)
(pk 9 15 0x6d527f456940deab4c031346a90601934721c84d3557546a8d7b30c3950dc0c4c866222b756e4a526a54f9116b45754864988b5c81b61888cc6abcc440a66a1a88903fdca802ea8aa6c0e69b1506754244063da681320c9921b05665464954dd76e2600ce14955418d6130f3aafb1ce608886b264e403215aad31f20332326bc58152b5362a374d6c90724359992f5542c848fb1937632919909921888b260a2cf22b4066444541b2f564d468803359064ac290a0aea9566186b93bd2c8b204dad0f7d86b0430d96cc834404d67b111b441ea835cc889a8026859958815ad11d5913c8b60a28c55808c32e6f7555455916025cc33808cdea84925e4aa1160392017451ab922ac41b4e947c843f28a0a9b818dd00614394c923426baa09802a4b4c3e51537aa0a36b05032a813d534c642a407550b929a310394c97b3202da04c553900415b5aa0e9b400ea829833236c4cc84c9a20a93aa2234c3d9b406745f28bbb0a3580a13428136990b2338c00ea9345480ea873aa0d7420a75a8a1b1102b4f740d5fb898885980223030dbf713f51321a9bf320a193106d381d2820c4b4fd434e56030fb01441ea9a72a107d4113e516069b45804b76029a1c8d13505491ec458ec1c606c46b415149236c720389112556e420ae5162b44527d4354500cc8c1898f90939b9103dd81e0937220ae4f945819ce14458ddc0c0421cc8fd9c95468844))
(br 159
(br 89
(pk 7 12 0x3f35a530abf5f40ec0d172a52e1422c86aa2798f68234c5b597123b4665503af763d70bfa5c88b318d198da5ceaa54fd0c45755b45a864b915214b57d2118b0c66d236fa839eeb688b36841b0c363745161d0d04e1988ad6e9acd41a8533540c36106221ae95ba1b61806c4410a2cfa3aeb544a61c6c31a8ad29c0e15ea2f9a61e45a35047d506511b6f3fa0a241fa851618)
(pk 9 14 0x4e6b6e7e42754a5fa835da84c031b620db7aa619ea758c305c0db4cb5030dd61a0db650c35da86fb54b0831072ba58cc76a942987e8206ba541da96a58a086e264a9f6045669214e06db5a818683b54c8eb1074aaab5bd0ab99356c42094c5afc9aec532190263121de83e98dea485abb086d518641ee835a8968884311dd234d437635062c4c43e6a4d69a132a83a6a9884c386648b999ac640aa8b311a23ed4b0daa63e302d2aa0c68f09acb424225eaa84310712da625a01f8131682a830d6289ae46a77400dc362c1aea7b4045584c0c808098c7756228544d7271b1121988298e9fa5cc28b31d7690e3b653006c92a76a53088b36184dd47851d6b5298b9758b3428c3b521ca885a9c97686e98ad4d65a0d658c2d0cb52a4b5f9b131267056610cb30863e9890ea60a835eeac4098c4f9a999c90110cc61626255d5418916a88b99aae6cc40a8aa43fd070cc90c44090c843176656262265621d1f4555270c498813189ed327e8422a6a136a874064d5c60b80aaa45159d6fe86a2230dbb6a2e4b6b4ad795d974551dc1a9d7c22374b2d418c4b53acd481ab431cc4b46a4298664c9fdd7e897989fa13fba3112f8502656c29a66196a53384e10ddeaa9acd5b50236a1d6bb41ea8c9ea83584c02a5090ad1135aaee8f201883619fbaa2d5077baa16283553c973a2f255d51aac303630c41ea817698d51f6d4c6f4b48d0418c4))
(br 89
(pk 8 15 0x1a1b5f93eb0c75b0c151f614aa7ceeaa88b314a88111053112a0a168281575b0c38dd6c3056480ad329610aac311237d3161e49aa7385198db1da7319830ed5761b0fd853980196b020a421a88fac22cc41b3c7fa147558605214662b4a70ab31161b2e61b01b61bb40c9f2622a0a39a2c408ebd419851c626db547d43316615c35bf4e6551aa0ab9429da6b814690bfa3a6e454dd191fa56fea8fa8232b2b03588829b6186112048415a65baa95822c443b3152831044c4148b0d6188294c2ada8d053042e361c280baa6d311ba14dd3348eb61988630a05368056e9ac52dd6a253468ad152d5f4c4690c451758a95a1140902620a10969fb5a22b303594c568a8)
(br 134
(pk 9 14 0x181311159cc82a0a991a8ab21a2c3e40a10ca96cc88ee300a03698b18518332b18186a9682a1435015627ccccae0f880c1666301e2c64992c58c8b1852aa2cdb418d61741d10cb141eab6c7ec2caa8cd506655eb06b9529b6c28966ba8d28c74a54999516a4315f999244c4117acb151fd1f6a6116fbfa092a25a5d40c317e97bddc8a0db61a41bc5453588e37d023eefc546465a5309530586359ec1acf15191a264a96660b0c6b350fa6084866f41c9ac2428be6547cf0cc90c02320c9ba6b086548acc874c6c409804999890c02377371b0458c809f6bd0a61237632023909829cc8298bb337af59bb1a58eaa148500487c6d0603e83468c80e83e10e6428d4bac5f618ec680514c15618e80a35850b1dd94c10eeca6044c47d8a98815384d4451a16a4889d3210baeb8d19b215882f88fb1108220a9a98c2e4cf68d0fd30c75b0e340510a53108c4f60d6ab1909b1f456c4c6f4bb220eb29af454d8988ebdd80858988e121e9d88142584d4c1408318e2dc615019a9dd9ac26054020a98de8013580c084d426d50504f018098)
(pk 9 15 0xd6a0ec755da3af57846981ba55a8fd91a8b0cd181792a9720ccd74a4281bb514bd5b9152d4552d35879c1d10034c9ab82030cc95c280f904510ccd62217604821b2e4c90d7621b55dd00640e2cbd3914bc21b551f60c375a0a8aec5cbca17540373285d541052da6a21a622205f66223da37d660762d59bd45b06bb1e9599442cd1699428fd858989b5c842d306bb1a551689d24c90888b4110d4a6422ccc44cd676a5280caa394d7880c447b42a4212c1dc29eced51cd305796a30428d1c642109fb0ab9117aec40869429b4c14146476a6b2d29934690c614709688976eb1aac326c0aaebaf4614214852bc621f7c25a222eaec0aaea14dd85214b5759885a1b086f2385d71b0a2ec3582abaebd185311031a23ac7db5a5989686ef4349d793031dd1d88b598fd34f740aded8817579600ac8c1444028cae8eb18b7422e466b02b4d0ab90326b0143a02844))))))))

set_option maxHeartbeats 0 in
private theorem piece3 : ClosedState 218 (0x20000000000000000000000001010a0000000000000000000000000, 0xfe200000000000000000000000000) :=
(br 78
(br 134
(br 135
(pk 7 14 0x1fd4d90ac48d8ca86c21680e2a9ba7d1aec54b1d1821298acc42b502c398d66a610181d0d7226b6a1502c1d61a19ba0b034dda1a2646084245196a1150c432314712084a4c62401c4831050060a184c4f57b0078b4d64914236d513910a389c896b0add01b7d4482c3d04f8964ae67a89805ad4)
(pk 9 16 0x80fc8c90897525497425c0c093c922c2124da50d6ba3203262bb1e8731ac358c48406a90911241106cbba03212a924c8208c49a418cc726667ab55ece552014643d30cc2918d083b1e98911219a989b2809044fa1ea28064a3211363135ef48208286b26a27521061a1225192462406c94649101d49e85dc69523eda819550738952884069a74828a989c881a9109a7a61e48c2038506b3c40733c9258b489dd00b92429e87a820eb37bb120c3450c9f33366c0bdf75200335b0928c8dd31643227a0c8c23d3a48646247cc6d4812829231218792fa22647770648c64b0c89ba0c4d7632312185660ec89bb2232244416dae90a031ed8306594b165042329b0a00c91098d2247201822b165113ba831916642bed8a8c237621b89b280e601ac415c95d8d8a94d852e6031e91313614f45cd74b610c1fdd08990ec1ab6094646507c060b3619ac830a269fb4a3592be6c7c43249a1aca7e56a12ae8bbe201abbf2326b448fa4ac59623ea0b0dfa0cb0c4880c65123c9541901f01c4ee832390d763231a0663411186fa20c944d5886b194511209618d22efc94d8854641cc7a1480c8464b13ad8426aa8bb3ec2ff118610913251901828f47924636030f2328c82819049220361134d61f6c615860c9d63ac33ba3084aeb0c9ac1a4065bf9086f21e7c4e610ec422be80979b515556134d63a2190a031126b19007223c4))
(br 139
(pk 9 14 0x4d6830191390a24a0b3740d25e90e4322ea44c9311d0188a518b3258d8061d8aa030a7c636b50f36a144158b50c5d291903644190a4654646c0d31c892212244f15992ae934f9b514ae85282e6e9ef17f20abe1a8a446574017911906380c14014a6006ba9abd8c75b0ee07534861289b73310d31b251e41ef04032b11c07f066202f56c4d26cc42cf06c58ab51306523772586998e8f220d4c2f885d79bdbe7e2006322dbadab0472958e1411467e278c29b436fe8692da89f421bcda8295a536c3214a9851730fd44c4310c4c320ca9511a546142889bc1fd01bc676410c3599d2ba2366242fef89483191d2934f429401a687b4125ff426988f14125fa45589aab3f441fd07c26a7618a8b6a6c29e8415d0497309ce22e90a7a4a5ec8a1294b0a19c9420c29a60a12e4a93b48051f58605615921282c52e09ca1505861a63300c27d94428cfe98652237c4066983a03082c3f13f47381202a8f4a080cd067ac880620d4442feaaeb432156d3714d5105814b41f10130638a76388c3e969828946d4125c04fb13bad04f95afab3082dbe20545592a0a88e2a22b64402a8a0841257946a88ad144)
(br 144
(pk 8 12 0x2620b92a544ea4d3ad9733482430d07736d8b57d0842a1cf4624124d2365f83b253d04a3a7c946141a928ea6b2428c2a6a258301d51a582c2a095164252c56a40da9ab9ae86ea0d87a22ec4952693e6a429b0cd351a90619a6f2ba14a835500e6987305429a67eb0ed430fc6150416e0a017c634828a0a230ed7048b92697d041ced57ad688f180a830a6984212a0bc8851a60b13adfc894f1414ec20f4e88450d496a4f268a1439a8d2eb70a4ac7c8a30a6d60c4189af1d68)
(pk 9 16 0x86b0c6635525501608494a045666b23611da5f42c5947d41450516a02ad4851d25289ac1cc07e445511330179517c83d0183d31f9129fa0180a8a51224d2fa008066ec49ae4464d1197901af24e4c711488c199955f30a4759b5102ff10418f782f93e54434f27e4a2549a48234864a535828083a4a512c5a202a287312d2c2acd60a8a32076c4a36b12834d06108143582a2fc9f2db03b632212296a24a16272623c82219d10d33105589c88b1d4cc04120483a8944c20828f57494084fa22b28c9cd9b6480a222a621f241be9884d88d69a58652048fe54614b79b0378907a218bfba050620c9f4222a2d6b5363930c7d3115a9b510e4a23ea14c4559ac17c0b1f7f26256b0c52e17e4c44980c21544c4032b44d988c3194c536235232a3054fa7994634a243258a080c748d890e463033524200d74015b5131904ac3111b464459f2db6216ccc99d487d113ac6e8293683fa7e8c37cfa841b4eb4c30e8aa1213623fa61aa80420b0dfa210c30541528824a106b418fc8cb682a4379695d1525100f011d321a8802899a412b0c66f752044898cdedb411cba448762a351094b12736bc90a6880f76215446ea6d8630dfac5dcc52c2a88c3ad796d81875279ad4126c5afe84dbec95f2b309bea3f7e6263200a03144))))
(br 74
(br 134
(pk 8 15 0xa0e0c757584fa03c288046da0c6bb1019f29199003257ca4474214063b2a16e54a20d61cb2407f19513400e9af15d06b14494d4b4840e9683416a1dac0e7fa28cf23efe868b6c4eb0c3d30a50c48fe868c30a1af74b4f60688609b7e8686b01d0c3d90a1086ca8e4b4018b4029305b62ca5204594910872a915510b22327b1d4f92e60b94e2c952e86c320a7164a97644009743619112832d7d32be553b101b2232017018a4b99f362ea3a83234d2849e5f4a4ba0970a3e86b1121406f2035f4e45cc2204d2b0c2854997d29162837e835c88c9f3621a0c90d157d5dcdbc812ae8c81ad8575e40ef22094b9ca86b5d32c3212ca8915d19019ec308cb290186301b08268a9483bd4c641f3622a0caeb0a660a9e4990946435e49312a79064)
(br 126
(pk 8 12 0x16151fd7d26e00d044342e2c1af742a4a2ccc5a68820084d6be4116929135e40ec4b568b34d7d4156a2c3c80d748603a032949602665b5e22abe46979b13e8947d415280c1740682368cc1ade406c06baf2fa2dbac3e8d24cfeb68ea269edb47902ffd1ade40d67b7914a7912c65fd4195019b4f6022191084232c31e822b10947a550cc45757d6911290ad7c9fada333c54442ae66b0ea03f35a99210f454088a83901b48cc4d0cc4d369f233692557459c28253595af23e4d7bb83c58a83169ab3042129acc3410fa35daa6461bc8)
(br 118
(pk 7 13 0x496557504c9715286407879d10cd84822eb0acd343889a2a8c846561c5b43d110fa83696102554ad0c96b5a3375082f2456894a1ad10821aed444a434752c432a51d94e483c95b0a991107b2a06d28ea20f442554db322b59432aa8824995a236b2a0da4c7ab08b141792d4ca4ada8f23b4126b88024774a0c8)
(br 138
(pk 8 11 0xa6c2b8984061b72476b504358681ee77fa1a16e14e5b4cc2d83b5a35c894e0f22d8c21b220317303696ab92cd8f64cca5c5954553d8062dc2a94a6bc5ecce439648f62a80e6649883266038f59200cc5bf4032666b3df9e901bd2ab9bf91e43caa96bf9085e99d8ad3d329a2a2257d2aadb938b0062f4d67a410f35a1ac35b6deae60306d152ad6a0c06b6979c917a3a8205575e42150441ad791935a7a3a0)
(pk 9 15 0x26b99b0d29c865e42ce96f2434d336321d21a218ddc90640da501c8c16f316b250aa2a3274a0c1c9e72452de567f2026d14421f75fa70cb5a8aa9f21e5665ac95f229487d14a95a7ed2de5449500c01db6a1a887494ac2724a26aa8ca448501bceac317f33c9ec54033f34283b0d83dd101c2a684ac280d552548d8b74429b7327cccb1d6b506aa50c99d1418520e888841c92be969af464f477d101a58bee4409466647a2887b611e5441d018a5b6928cba8a25e9ee46f605b3d806f2104ea60cf48534c9a891d4462413696eaaac236d8fe832f3323c43d94e166c2f2da53f88550f6a183a7e86a8ac7e41ec7cfa5d6c6860cb08c22cc35e4942be20f6208543ac4ac4fd0077512f59bc8822c5d5b6a5aa8419c87a0cae9ed2fe430bcaa804bcf88791448551a569b8987a5043a406c22a0e96141019b4f601a822972b7a8038c34a9a037929068551043226f4a0bd4520d00741568e9411927652d047ca686a08e9414ec5ad2bae8834b33f4f65413407296820943471267d2dda5e484192ba55541d6dcc066038919620ce94138a886852f76255b73019068a04184da555f13d4e9417913e2888271a595452ecd56b44a510661a72cb10b1ca0c653d4db56833aaa0c47fd424c5d6c889d9eb8b09406156b44a418334180d843d7b607c030)))))
(br 70
(br 134
(pk 8 15 0x614e63aa203094527d004529588623cbb1b0031d3512ddb7d0438dbe8f17921e94ed8fa4b0fa8d8e36278a896644ccbe826ff544bb727555075c580caac213061a910c9925063250c37d413a852b5128cbc89615484310d7f2f36261064f4c499013d8617502252312c4c45a94a4584c65886848b09ec04862ea8c00c74f23932404588c8361131899190105444d71660d40639795485105868128c86bc927320167a39f59e412c5121390161ab3294b30f26108439ccc04c584c8460d921caae486be87ccc7920aa1351109923aba46cf171990e2221d1331d3c9f31d5d0)
(br 139
(pk 9 15 0xc28e9cca20325155b402468cc14806624a1540419bc40179399557428a44f1513fd8b0a406f203694320ce95fafa3b1e4145a44a1883424090cc35fc88ba8c7167a3905131064356aea2c4c56a3c922734300cf14159b68a9f60ea0baa9b4e1832ab3d806002da51aa8aa20acda6035d5b42aca4ba3101714494840b5981d05aa855bc82519397918888da78bc811756d9915459d0c0b294df156421e43ba515a228b9979acc004794c8b9f9ad288a29b29558ad058ad916db9811f51d11732c5bf43c89b2119550216d1922c1371b75ad7d6d0424a550544a7d156aa1d6e672131d87a6202e33067230db5a2a8661b855b6d69f31915419d542f790e801988660cc62369084c1d9f35500c2d84ba0f48df05ffa14557d202cad59827ff4622afa59385a66437884cff430eb566aa095d5547b311e4699b505e40d309ba908c95a2adc4849474289e35b7486438908b3510e24aa2ab71859a0f4842ab0f23e8dbd3e26f81cfa8517d390824a32094)
(br 144
(pk 7 12 0x6e4e402c334c1d51699b7f45695a0990a73b528b4c2a8ea883d8d3c43a4792818b6a89e87421251d3946d5412d227a3e53212e4825753d06192b6a0bc8f52b6d42a8ea8e88940993236cca0928791d510ab25226c93d4e664862a4c19564a731c819c)
(pk 9 15 0x43586026512bea08323e90a02aa00e3646b68e85c9ace646c5322a34624643c9332222c69b2fc86439f90130d67a4a32931f219588733392f30eef2226f604c444a10c9458c88c8550468bc8f20ea2ca2528c4444cc88cb6822c6984d9444208824a32085924a005d7e446653636833326b26c3cf4e6624148ad11f515244d60a8a64890eeee4076e1358d135aadc8489ae6426d86aa0ca9b31551864232aa0619a61355b90b955ad035ccfc87b1368530c1d513592fe956214064a136252d85b196e6b644aa8b2104d909886234c314d88d49c8b10829b6d09b2904d13391d41e8898929a8198824aad0c43592889222a6889b25311f469dc9720984365314d889c9e91b2c408a6ca413082c307a6b5125fd3d8b542822632c48551dd8065a849f426c071b0e4c4c60ce641864a12a883584da23189b113183f0c5f4f21a699b18654d8898d49e8033d1d68b05209a26c3550eb6186375084317d58a08334a799085c908cb0c7e9d43220b694830c944432568d355b9ad9122c2411b622e6b644b141108b1410f43dbd9ad4433a2931c8621364a72eba304280d454a1864a227d2b444129ecb60fb23cc49445e648acc0669b0c6b34d8124d90a1acc494322e89b0192c312510bf2b57d0823217bad7d264d7a226cd3250f23ed473584fe61375a34c661e4b65d8cc3ceb5f2253e65b12f960f30b312e6c9296b4a1ac4))))
(br 66
(pk 9 17 0x536723a6b25598ad4498b283edcd5aa91e6226b919e8318954b2875890195a00c514a86bf92188901b28625480c940a87a4b1a80361358e92aac00843ba888754ac01657cba82832b48cc259424b1a8fa369ad3bf175099fa04cd187fea8a6528678915a47888be23305aca513c4d6a23acec1866b6d61228f664b57b0c9050ce2c112599162751a4ad116d64cc8952a1eda59418572ca056a724c9457d4983db2b68287d2b6349ed95f40424b9232ca0881474344ca7b04b9228614e7f2fb124ec2d3dfd0938968c060a08a00c07e522ba3204b897d0d63a07b35accd46469286320c4d216f89ac1ded92834848513925064941402eb6aa43005086472664128ca4c32ac435c880d9212ac4220ae4be952037d154e209464651910b330169b09441eaac066b1b435895989ec04551566b3d808750d67b756e8abc4da0eb5ada1a6e20c515f43ab58027b1c4ea6cd267a0311403066f602d308aa21e80ac21d414d630be8320c9acf456c061ac6d3598b09cbe514442281a72131157b932b02ace45a19bdae9e9921e8232bc900a912674b3d0f4f1c90183397a7b75031c951712d02acb0b069f23291469d1a2be821e26ca1cc3d8a21271d1c4c8a0b955bad6b48899b5ec62ce52b2b49980f5a7acd8ad3d15a7a288ab09a88a22566203a901224d41c9548a52cd6b9b9d68ad02c4c0c4e62665c49556035f200f1619c64cc9ac427d154697d1ac2219626c4030842a4af97d3a825117e414e60032203006388ab9985eca030ca03033aae49c91409264e592ea19711c4488726b892e44a2ab0b28c91914b65b9a9007c)
(br 62
(pk 9 13 0xc2b09cfe6b405cecf246849f34ec1980ea55af110b3d8031d5d8d26c5e8964684f883d9e7c4008680cda6b142035df928844af464a5284e67b2aa2250c65d8d1e201c482d897d0d72a3a52d4454d2825c4974741b4d6321228973313461fa8800c962da91d7d0ba24f460e71b4ab99887919dcde228ab430c6dad39b9b9b6d9b090359e8447cb2dc87b7219657a6760f601ae65ede21200c513909553c83d35bcfcae88d1d15031c9251d173090611d8d5d018bd80600bc8129b1e4b65d02109653da6c551d4d93b366130c23dd10e4c91d0f4c23a0d67bf2f2623446419187e4e424f159bc8489c84a720e427c4131e4f919424141edc8c7e4186738d3da952be854b2e4829f4128f35a56884f40cf24f6e773fa36cc425656992ca0b4a5090aa4c412ab43d3592b44b936c94c4285f43230c686552154059425a654812c6139b2be7c464f890fba04b75423a2cfe607402ca0066b1d027a9002ca120c80d0165688c86b190ca031dc90aa3a46894c91d048033586555c9a9310035200712632b1d01fa582532474ad0cc8d6498d089432406960e8244b21c00cd63a792a45554944)
(br 58
(pk 9 16 0x536daca437331374413130fd5d23095a310e586168a6208773198b98eb7309835be461f1753580cad1d8426e9660ebad6923ad3d89583fc30485988a339904575ad1acad2895b2a066127a349e850b0f25f4ca0a1155104aa0e75220db634873a50196928c950c51a1b1610e4a76b9dc88702b3392064c9990912cfa30b74e4b4aa24cb42d0e4018ed4968ba5a015a4616ebed286592e140e424d2169aec5220c3c93d7d1288988adb96d4c83282a082e0a849ec49dcc48dd513035d412a088a9456aaa2e5408afa3b2b444d102ca82200d6ba836b2d6dcfa9e8119516c20b48252a3487a131a2d076b4198c31a3a0340482fa0733d69112a634941145519b4f8be8ea2202450009ad3b4192a066d2ca3d04b650b634cc4e58467730cb130ce06be895f2d16eac6260ca7391d284400c76241999323610611d8d08b2314a72c233ddad0aa0692b4465246cb7222985a278b5ec20b827192088232a0c0061c8499600cb403e20a073008632bc9555e9ed320245634744c8f45d555ea085b1d658a82f421cf424f605066d20e6163aa2b480ce7a12dbd103abaa20661c848663aa0fcc21c91f31d0db39b98e875b98bbb28b9b9ba8a923f18a82a2147a7cf75af692e82566b255e84874f17d82e61324ba339ec174f4642e55724bd0901441f106b3d1c84c01229737a82348)
(br 82
(br 126
(pk 8 14 0x5948424c413074ad617e88362ba62033f6e6fb3d80c4114a8c83114888330e587c6e6ea1ac82d1833415cf16ab8c40ea6b04f5a692e75a0d630f884fca895a5b8ee645102dc2c27a3c580ccef410f7410ba9d823a88e80c19ae83594fc86908759bcc2c33032baa2096c98cd440cc59bca0fcc359de0baa2076b5d6a242826ea14406ba188fa3587600ced545d066d2fa512b4b62e84575ad1acad15198512b44435ee8)
(br 54
(pk 8 13 0x212ab5acb739b05161f93166c08417e41d4ed86e9850132e469dccc4e4a5833a0f8bc88334621e260a788850563577e4625e8f2721dc5ecc8d67d988286186b952e882648edcb2d685abdbaa44e9254a54418928f161caa08084a8baaabd3d87a6215a737355af4559e465b9919501461ca8b6fa110f9a5ca9e454fa254f25b1f566107e6c3953a584b60d6c207701228cc442547b1f51479ca835ae929ebc83a0abcdcde25fbe40ea44bd277e3732284a1107586345ea067a14575a6c23a388e831551d094f5e45cc660ec6885e9f141034d72aa2084b2a791d23474fa1a7f20abcfc9f41d7d0f6623ea44bd3d8)
(pk 9 15 0x13185b49cbeb2d04138a8cc265043c92cc8111e63494b604b3e992cb9508ef23963a790ba82332dc6841bad88d18e8359ee2cb71a02534d738d07a0a066ba7b735119c41050d2a216d04678d01f065410bcb652c14108c8457d7503e7c829e42085e2d821a8b7616da515f41c8ca41306ba7a43bc8f7f2067098d0b6b93665b412e438a890e19d1a10848e803ecb4b028c2823580bf861310607425951a5b68810c245cf27660dc33b2882289e8d22aba192d187ef539061b2d6ca88812aa16df4662e44195255d08afa3eac42134be8121d104f4664b33f35ede6649832b7e61ddd61e2f2fa4c8e8c1ae929f409d12b438f8fcc76b452cb43be4ac60e984fa13ecbacc0f895077278668e7622253075a5d251f32b44585861f103e330160c41be85fa96115f4468b4d67a1297b359e82af666bc1a7657ba8ea0221672cb0f45cd69c96c655d093cc208a2d310442136934d940d3416db44c91d027098db3894b09d440d7e20201b0ae87a60c1242cf6357b1d6f6021830e8d3f141ad12ae8c9092b594512167275f9e4860d923a2e706ba7a16c745cdd6b413106235441af067a4ec0469216e67641104668a13b07d04648cc4119ae83bf30)))
(pk 9 13 0x1959cd45c6a50b4b1434304c61a194ae9dd0ce2a4d403211128bf24a9c80365068721a71188662b6940674cec438a57910b0932e24b9d6a8de61e21c84bce8cc87dbd0ce4c8cb19c4d28bd89910a38931950942e75b4a331f433265460674a112f4018cd94c34a005742da15d9500cc06a412ad0125b4a21004a2ba006a55a4a9b3199cd2c2d07335a224b9deb2cc95681b922adba18c486b2fe43adce64858c9c58d2fa13a8ae6041c4c2c792e4a23280cab92697d2b400bad6dee5449861ad95b3c406325e7c4bf618d5320b528f983a637366c04175030083bf39939132939ce8839012abe3334266e7613273e2123e285af6b6aa0abe2f30faf10e617326312ea830a5d112a7884aaa89325cc31097907625f45e9a45580bccc83b32256b404803015d002ca498121c9890e735dc4843066cb324b75dcc806739a1732648e83a23e7389c5dc84ca0c61711978b316389438b2948719a0fc41553228aa92a64a298bca64556198b7903aaac3612947919b44198c4f15561a94f9d0819c6ab60e68acaf9318915bad03af25a3e9e2f2a9650ca7951a5800c66ca12c19b2b4dec0b58604b08))))))))

set_option maxHeartbeats 0 in
private theorem piece4 : ClosedState 218 (0x2000000000000000000000000301081000000000000000000000000, 0xfe220000000000000000000000000) :=
(br 130
(pk 9 14 0x161c15d4159808543a8a83684b5cd9663e4321b7a13402589aad41a3ca086bc40d3a8a948f926acc1a80c01ba6f5962977acb08dba809a86a019a4f9b5004d4f11a89b7a02ea1a369e2ba290baaaeaa10a684960a92c216524b0aaf2b32183b14295863edf10086295deae8669ac686616ba2e85d011da33e216ca57694568f195dcc19074b72b6cca5ecd74175543a808c9ad495229037ab2cc29ee814dd1081b9a0336b045a5080e147937562324cd2c669acecbbe20a8ba5a1b0a5b415996d02d6581429136c4c15d018cb01a33639ac1bda10dd01992e9825ee09be00b8dcd0376214ee843e9a888425ad1f66d841015938d82608a90cf210c46e696a6828134a4147986ca25e8a1b1598aae96a1b016209894395254bb52377b59aba62168bbf303b4bf915310997ac44212645574843204c35191288452c67059606f8c80847c10420cae9fa2c9af8ae968ed5d191682ef6969e25a0ae0b6816b2c9b5a05588c1ad1484d0116949824ecd464c1fd6d0659694a8aac0)
(pk 8 14 0x98b6e69840545da1ea69059216d1b52d05660e2021d51108af8c6a09a2a64caca70d200a89041574134145425326f6563498c29e66168d282899286310414543b464053446d3684142d325132d549f216d3553423498c4289bab1b610280e0c1d4f7e6d2014059a30a0889828210119ad5018c67b7a4a017241e806360a11ba101808d459802509bbfb9b5b13075cd336b584ca30be4e94164cad5418475cd05151429b82aa02eac8400782d5304a934ea9ab7a368067eb6a8705553499f8d459226b24412379a0dae241e961f100c003a585e961c114461143e32105352c5943a6150705841348333061e941692e8296b4b4363280851c130716145844a9a028ab8d8))

set_option maxHeartbeats 0 in
private theorem piece5 : ClosedState 218 (0x2000000000000000000000000301080000000000000000000000000, 0xfe221000000000000000000000000) :=
(br 97
(br 143
(pk 8 14 0xd28c84c4bbb06875098973534c1a101868ab50705c62e4018f441317e9a792016132a612819088508566b40b2a7c81602a698ba68420b69884efe49a4125143f9f4c74d840aace89675af90c7e430bc92c0905412d6ea2f4dd90de7360482fc9f216c145ecc4f4251c5d4a1bd0434fc2414d11d4b622088e2918120a2a682ea6a5098bf40d38b4c569aa061288383424a757e9b24aad41885f97e8d3e9998369a808babd364e5061a6726a9a310c403e8801788032b5d43f4d79026269ae1b115c8bd07343698f2f990a66ee9b60a214)
(br 149
(pk 8 14 0x23352026b419d41c8d65e80807826ba506dc1359043d2546b0574435a977644eed659a02a82724a00c2746bd1e46dbd09087826b07766024f23c8ea22f2499c806079123a6420a2f5b5263797b0270414c6f09ad1e4b583921d0e8411358c4299ac54824a3286936d00e8424026847974c093c8c2837ada12049d35d358299b439ad110d63adeb69ad130ae92d600f04249301114eb421ac626c2d694244c295a06ea73425c4087927205d6e841562684830842456888425684dc907b2a1b4c006c602526ad8e994c8642fb0de0a2a46f0241404aa404d604335a08164206b3764325395d8f383a21b70504cd053ad108eaacac0420bad78c6896b56d0d0604ae3a256e8483b22d7434aea083822f4)
(br 155
(pk 8 15 0xd69c9ad56130265cb08c3ba1d42619974059eb344da99e99a130f43d2f58567f26b6dc1041590d6189eb68281d756d890826de90751aca13101b247404cd62eacfe44a823e4741ac06217e4c564d10620a825b325f2128e8b2175847b9bf2da02a847366c6db918fc8e9e48609736f26cdd5c4410f9fd59085f9c9791a42119bf2da790e84a6bb2591e4da1d084146b350261aca1058e8ff9210be421bc824c1595ec7ac7f7c8c1689539a1325a6bc5d41c8e888220c49635218723a1b2726213128ea509ccc4214c4f5420e426198d1218132188887367202c3ec8f19109cb36085560841543033359cacb2c444b134095a601f358976405cd0c27210c)
(pk 9 16 0x82cd46564d672cd09484009ac7d91e0f8488535e60421302450c47d13442c92ae866312b44404798470d6420948622fba907d84213046b5122b43622ea023ec14c2689849ae830040ae10be84c592181af3405061889b423910bf202fa1e96466929892c5d1f4050614272c90e4948315a5361359a620acdf4d322612e23761c9ac2503107b2698750135a0f3409883cdadcee262243342695c107a26d4ce2111ac2cb0deacd26798031b022430d966fb00886f65066686a025983086c45d694395582cc76412d602ea3a8ea1086cfb531100dba80b347209734548be339a4bada0c0405e621766c80ba8721c8424b39593e8eaa19d3cd9c84c75038f3426722313064258c8226e9ac55809ac310d94f25351c80940a6c9c92802428e45dcd011a8c8d96939d0833613cd218981890d0839e425374d647c94c62bd06735b2085656205cd276a19f2530326b59ada09c8ab610ba089674222684c223f34188c28262720106b3126942ea13ae8045a5049a208))))
(br 95
(br 81
(pk 8 16 0x9ac0465f276e6bc4cd1509ee86204dc6590c41b0e48501211883a42620f4e7f2a1211da9af90d5355de68e44d2575cd1420519aeb3b26801269dbbb426312c91e8837e99a0af989850c6cc414fd20c0594108635ce26627a0506c92b298bf4cd1d031051280a6684f76371311027151e34a1cee63a11b75898e91215b1be76b05018829420a0c6b9ba9cdc621df3017c41cc4d051a94a18829e9067323612d2e363e437e1064a13d6e90800fcc48838dd6c17627f2a12504a0507325393e5940232908623a377c5060d4)
(br 65
(pk 8 14 0x3ab624341897346684b281aa6c6c8414194840290e6dd34d16b316515c013e5d4669ebf9218042433402769ac34040328457353c763f225377e4350a80c00c5919448067c886b6214c684067a1eb48f91e82c0723210421fb429a7a78c7ca84a1f1c6c065f8a74d07a89f906389f9151b2096aec42137625b2f12e60389828057bd01c6c0ff1bf93290839fc83dc1673b1806e13d7b0e80b6da0cc4251059be1c4c2f4038d88331411124d3341777e4ca36c25313516c7c8c4161940225134d79a6a00d4266c6e8415d41d250624a3a828751d253506c808033d8d8552379a025b0d4b63a01e4a1680309c18e8049b27369010e8550067bfb4200466808e86a3a5a04a77f300309318e61cc6c9cc04d3423a0aa8301509fa0067a3a0e8)
(br 153
(pk 9 15 0x25b65fded0c497559bea631b250c4a263341d297d418312505d082af51f455bba105310821e6ea8483935935e250eaa0ced0fb23c9734c4d50d79a5697bad0d8e3253115066968726b1bbbd9e98c2883334b4a4090e5f411f9a6b02873db421ac950b5f4c41a81bad0c4f4246a8432b7b2d05a53bbbb2b62ba140cc6263651fcdd1940e98e6c541fe98ddd09a4fb00dc21e6e36721e61c81b8e94bea0cf9028337d78f6564ed4281a18c35f47d9d91a4b422cec806bb63416bee4f64cd284a4638d0346a78d9495f26692a34390d272bb0333935b64940e755f4318348d9a82f5417ba125d54192a3198862720c5942add890837d0d67d292d07d31cd4184190b35e684a639a1e3253165c960fb40a8832b4368339ed0dd8d99af342520eb4e7740ca3d286575594d9c90523bf27d150542d10f85bbf90d55d848473291b0c4c63a2b1a3285a693906b1b890ca031a406469932d1a47d31150a7e4546aaed943c6cbf22addc4c129880d83d506696874121ec2fc8a81cd6be40eecb2a1ec286b196543a1ec2fc8cd1ac)
(pk 9 14 0x121dded2db2d09423d3ec1d8dbcd95f20e596630b46585a1b98ce424f368d8638d85206e933371b016ad1c99a5a5bad86f834681b3a417a7e4180de36aab987222336721b1491b2f63afb047294dba360e9cb6c01ad86b1a006360b3d06c9cf36731301b80f2d390f14188306a5b058da110754752b4449b86fe69ae26db0133b7c46b35406214cd828e98f8c16ac837c7426510b51b1450a06e0b721d86f8ec6c2d2144a0ebcfb6362340b234ad7d856ca0c06cb6ca3d48e862f6d22d09058393365a024a74a2064baa00b9a5aab1b026b985b7550c09bdf2ccdc688d808a1d576c6c1200e341ec280c5400437b475dd8428ab4923f9ed145f619a0273cb4c628416c167b9a6a4a00a0d943b684d42b5473429a0c110dba86ee69aceda13120c6ca0c1a9af37f412c6e96621d48914734d6509c988094f734c4568886c1a9af34443aa360a989c91201835e68c9a87e046b451a18e4508c8442a72062a31bba6cc09ee8d4a111890d87d0a39bba8d8a10177bad5141c4e6814d06411061b0d61ee6809f48531374c46ef68ea8c6cc40b5273186696be8d9418c4289ac354a18c2825075473637423b687c6627a1af7410b931b0297d28495f22be33d0062c8d99e9dacd19654d24311daa356b431086d34273269e83d176129506e731a0593d852d07223aedf4334b5268d83ec47cd5da8c681caee540f45dbe92a84a525286322885bf22b544531ac3d25cd0c5445137544d67218832288a98a24592ac3412868))))
(br 91
(br 139
(pk 8 12 0xdaa8c54d662104761ad3566188259a9acc9f12918c390726b311e39b290ca1224c0d1d2128d54245edf61204de8fe009269aef4e4324c41a92d34d66242993da6985198ced7a1d1f70a1ac2dbee25445686ed0690542a88109c66b054d2108ea88661a7363a336522f4a546d2c9a69ac3105b055462dbecb11d02441317d828d5224c68434cb60a4d642031ce12ca34d9daa83122e214761678fe8b9d5374d5519a4b6439b04333664b4c96621980cc)
(pk 9 15 0x8e869aef7442dcd09052392760a12da1045a04dea0e882db1a5014864634416908aa1aa8e6a6a765082c4238a682ced6989010b284d420ae886609815198d2c997acb63122842d6521b119a686331a1128898b189f9198c610414a882c50a890f1c54487120840926852a39a0a5b76c50bec7c9ac82d2042890d564966bcd2d19272a119b39359dad25da8a24895100dda5942d9d934662d4d6314d021cd32f68359c862d21c59486c4d3073daf9d0c66c4b4c10fb4ed1948496c4b3287b428486a20b392d59b2d4422a5b05008e0aa18fb23fb486240e41916c7dc4a88891ae7637734cb92d3f925942368cc34f6969086d311980e725a6cbb50761aef4430d069bd2257ab2087db126cb25263b4b4d641858b2c4fc96b2fa61cccddeca812992d32d28754c5042a173f2369b631c4c1402695c5a67a92833104b414fa5e96ccd85a1096d0be418b68c67e948cd2d891ac34090a4430e4a57a1a6bed16ab26b0b210c34d60d610cd631ae6148b434d62f65402b2d2dc8c79a104c5b434988cd2935f682db509358694a268ec04aaf88136d09a5a84331213ec10b4c03852907ae87f544f93369465335b54b0b25039d55e8ca435c843853b4))
(br 87
(br 125
(pk 7 10 0xa8d873434a61d53566053cd2d1c8aa6b04a6b0d1341535e687d4185d5de6a8b85061a87a02c079a830d6853d0028313734fde699a3cd34cdda985d45a9845466c179a5a122ed060f472c10d13c418b1956a8357618453cd9506120f3435b34)
(pk 9 14 0x13586b0a09d574a31ba8275cd368ba431472402e6baa0c2d344fb2c48682058482d2e84a08f3053a210f445dd102b9abbf30b10c615afac510a546c25ec350992c510aac272f95d1430a558615d148d496286c574941a8b56159aab34291da97db5952833437bab10294cb47e8b26bba14853296ecb402c3bdd1421bdd58a962c9a85935052c22f92c41cba6688944167d8a11106aa3ba026c4942996220ca94b69d3e1069bb21b6bc4092d1c3421a66b42ba30acc16b058574509857442e0b0ae81a00ccc1d3094f4850e0e6c5c9e8ba7a4a02b9b12ba7bf21a86a4b0a2ba0b250a33909a05006ba7b0bf24b0fe24d8436943839b076153412d343092d9b428259e83a34da577043a1465d4dc9852e4b307f09aeb420a428288561588c1851139a6bc342ea2cc26511883b8dfa200b5171310a1611c27a4b5ec615dc14da101681ac23d02401b0ae86b87e412cd41a8e78215506850f5bbc2da7234c51296d0a5e0b48da1473574943416107ddf902d43d1023da7a2b506942fd2844d69b89a8c1a113bf902d2b6a0b472d312a7baa02b7614a594801aed082c941ec28b52d851a47a688b4699a9c936849417435358470d0821da804969ec2963424bc2335f494621c48301735a65081a4a134a6859a2ada8c11d1e984d59de68cd1a5a65ab5c11dac185615a85a0b5f4074209a03a11a63a6121405928d300c))
(br 93
(pk 9 17 0x1050dbad694da60d6090d0cb5a8305b43cd358272894200f9a6bf1295743459a568a56a40f34b496093e4d63ad683d0a73684846ab2a087a62013bb6570fc88504310a79a5b6a01a7ed969734631f232e6d28da07d4b298e1a10a76a387e48441144355a29853ad1095ab5c915b037980decd53d17a29cecb4f9dccf45a297541eeba2e9440dbcc177202c1b2841853653aa0c32a0c10ca73b359f3c900b9da89f369b065a1062775b6990a020b73624dd455025e6cbbb14c29dec86fb0e1277bb29dedc55b3363f6ca530b4f4adba829d6c6eca6d31fb652985b7b3842985369ced041ac35fac58ced9627e7a6da08342310943dd533754a1c139a66f1087aac93640d358732d35479b2fcc48cd3587a0d09998ba826496a2920cf99ac356ab3032e84494a07c342087f2a121069253269482b214aca2d2550883426a86b219ca8444cae8704f93b7b34b692d65a1699a699936d1a4418507b9b124b144d5a15d0c495956468885c101d287351133018e7fb936a0375e6cacd00b481b931b0d27cd95b5b250e09afc5921a61cac9ae06218d30346b3240dd64a5a4ba427599210f25b45d206ba01e35b24a565169af344188416d304133543826b072d30041b2bc90a5c944aa8ba4490f36da2eaf7db01b149c8c921febc4da174d64102c7ad44a6842d8182da2113c2133b650525dc11f21692652b2bcd421695f1264857e0b34c1225e6cb727c926058040dd64a4510a4590dcb429284)
(br 88
(br 85
(pk 8 12 0x343da5a7a63b100a290a574b6608ba5b150cb636ac6c356378201210933d15004095dd2863bd09a608ec290706025f48dc2ae636c69c6d55830c65a125e8e8b989b0b1b1e8141d074d57a1a6cb5b73aa20c82b31f2c3aa0c2737a6230507b4f956d0a0ed6ba82b7a104eb5a0e4b7b4bd597d1f456814853ded092dbda8816cb4bac20a44df98b60a0c382eb4a332c4a420a89f38bfd0f1754d2901dad0ade8d9de85bc6c7086b614d41312e6ab157e23b705040e4d5313d25ed014c6122a1343283e028ca0aea0887a0a008)
(br 81
(pk 8 13 0x27b930a429a525d3b46499f8ae605596269aa434206e940269536141082dad0bc43e84d21852918b442a508c4a1368286db902861d5cd008497b327c4a4d64cc1d5d9981aa6c2f894841f119b9b236852f506c6ba0232c3dd671d61ac54e444c2ae62fd08177c5d600c2c4826f882a02b2a0988cd2d3586a092848405741d14a680d734d65b6a2af362236eb6113422531065a1d51a6820e5a60e94b1df9150b4c9324)
(pk 9 15 0x96848e98ef7b43456fb7260bb2b51c9476d6c03e9b9b689da6b42868c10350f7d2b61ed6c8300aca8342334c76a5d0d0854a5ced5d46b2f6ba7adf61a63bc3d6d3142b5485ed0c7aa478680fa7b42852b614d3196a5cd1da7b0aa2b52846263258986815aca0dcdd2e08246520f55a65d0948cd6086a3a9b9b211745d998396588be6053da7a5b1c974052de68a165c4824c147aa5a8839328fb5b0a4234cc91ded9da3d1347486145166d747696c20f694240ce596a2cd8ca0eb2ab73626a8849e8ad594b210804aeb2bcc841615c8958dc9d4b50697a3aed02b685df68141d6d34c29e241fd68e9f68499ed2dcd832b0a20bed310ad3699a0b9b0027376c6127e0b15bed2d9e869d08e85edd475b4558461bd03d6dd50ce40c5f9f4ed82e68fb8252295e633782608827adad5185b4a1b11d1835bc25883d7d4281dd04f5b58231802c161568cdb09aac218456f4508e99aea3a1882d9a8e814bd3dad52e088f8502a1c8e982c230853827b72354f4c6b999a630add57505011f57b184c1cd8775d8cd187a69a03b9bd118b68d40d79b297ac1194bdde86b68ce8275b13586cf0460cad0af2c62194d13cdcb2f67be22df0456a0ef5abda69835bf7c544015959a011a21b9bdd866ec7569402df5db5a03414653ec361941a1a8ea6e6d75a27990841f1d100f799765d1e642a845dade69e8d34142869a08c96556d0410e6c1c96d9622fbad1855a01bc4993236ba0aca3cd94652685b329345d6526a142e8ebec282c6997a24f440bad1da5bad9e904853267b1b0e632c49f23d1f7268402948c91d65212b6f6c211bd10)))
(br 92
(br 130
(pk 8 11 0xe6969aa882d6a11165740206f74048eae80a8300b1d5dddb68035d7a606aabadc4888830e89b9b8911039658219c8bf12135d4058ea0086ae90c21a8c122b44361013db12ba0e5f21c90c35d5341da509ac2809747416f6934751bf1055a6e6e24643b47202c610d750ca8df6b3014aacb5598dd2d0d9640d015d64833da05fb50aae858ae848e8432de98d20c6430d0123a034a2309c86a8d35da1566ae351810cf9b50ab4a683aa6c4817005b400869e26a28c341c86848ef693410ec5ba164d7369a16843b509b1200436b42405753757426d68d46d0b427b404a692676eccc9190e8)
(pk 9 15 0x39a134ad3d505569842d304b6b736830d5ad5d1db128310667d683b6275a830d55113469d6a0dd6261d451352e80a1ae16d861a12c6843ac48eb08682a2993b419a86d2b414a6211c75402c6d3430ac4a18dc4f68429a3086da0c8dc488935758da68da50c6d06236ab05b63d30035a610d0da39a12854a5696bea0dfa21658354d2eaec0d403aa391e7aaed2c66114574b4d443dd5d81aa68024d134d5a63a5093e0b4a30d435758dd6c34e84a10982d0521c6c10c051a75ac2baeb7b6b01016df7230d3238500f0ca83a595848d56da7608417798161b1920687283b98017541ea97229812168a26a73a3aa136847614388ec2856c16175840b426efc8160861aa32d410b482808fb6a42d0809050d187a679962caf304d35c1b366be881682d08168d4a509057518594b67096342068d2c2ca20df412a8469f9d5611670a18414a114742b9174d436c2b8fed680be29a0c313ba64feba6e470d3400ae4b9d541cec05835a226ca026438201055a889a1bd35a3a05aca5cc17a58c978a27044cc37a47594724ed2610602e7496e6c24740347404ca02476f600a1dad013ec083d9893196804c1809a46a296b704b49303a9993bad611730fd846d863356848431d68cb5a009db12632d306224b41a528493b3f536158434331d1a86a6928576c5d41c4a1c1365c7c5846dee41b393f3ba611760bcb434b08a21d21706946489b0a0ae3e250c337cca1890be361f2b5c11c5126cdcd68e3e35a70fe4287541461026426a0666cd290b1b528))
(br 125
(pk 7 11 0x9684e6f55a6251b70603fc404c5d5d97bd5052982edaa0a1f53573d51c94c860355d5d81642134cb5101b819c9da3946c14a6103dd88e720e8a60e847768e429a88345d816a20d5753616d5195e6db60c141560b510ead305b6511098f36d839116589d80aac14622724dd90f36d9345d801d569a0ce40887aeb12217da10c24b61e604eab4d06ca1d4b6830284a32a0c1c997046a9c8)
(pk 9 13 0x189352de1a121590a2098a20b2190b440dd748404425595d024623a194441ed0fccc4288c47410d976494c4b605387e13026308720b0a96c2682ceae11ac05aef682af36ca1350988621c83ea2135d726016ba3a183651b66b39106ca28c3284c39098eb9304c16848e82ce4207c3623d7ad744b0ca5d3760b6d384f5620f43d25d0aec6c74b9ba81880343c27c8620680b082180826762e64b17d9584328123a096bac2024359a96a888b2c09ee813ee8595d211961d09422b513616a3087e2ba017f10261cb2ed6162c8adcee865b010022ef68c8b67881694b68120b6be207481daae80585203daa116a4b0340425be45109699aa68285dd5143828d9a96828d5050630c5b4f4e20aa588d9ab543194baa4a5a5dc18f182e9aa6c6f062d129e8d305b1325346dd2b60b69b7418802d35085ada4a50c6c6aa4c269ab4c14c118b8ea8a10505a03428d8010d4644a0842415d454a65a834f93115143a1135a61aa943da1129898c3e8c34258d0906f90263a5086b431b05750c58b0e432f992dc4015d45404dd4310967b4205014b4d55d2e6008284da269bb41e9aad3052d184b998fb60aeae2184ca0a7c1934a10c60aebdb418131946176d065a07a610965bc2304)))))))))

set_option maxHeartbeats 0 in
private theorem piece6 : ClosedState 218 (0x2000000000000000000000020101081000000000000000000000000, 0x2fe220000000000000000000000000) :=
(br 148
(pk 8 15 0x9ac36c494110586c414c8db22d86335769532b50f7c7e42ce084ae6304242db5093da5a55129829aba2a136268ce6725430bad11829a3c9b44562377258644ee59aa2105d6b5669a36d144a56de0a6c4db375466e089b25c9a5cea93594650ab4d9444de0a6eafa8a26d105b7a4993c93b669b46dcd41d510e4edaa32cab54fa2e537c55544173cdd50b961b2da848abe291a686d0167b9224a683ae20b6a6929a125343d127546ae0a696f6d3b1e4aa3687b7bc199224aa96a26e0aea4c0eaabcdc43c5844cd9655a2120f50487a58c92d0c21b76aca533ec3dc95cc2db98812dcd1264cbf6bb32889b6a896822b3328511b696c27d589925abe8)
(br 88
(pk 7 11 0x1615d35b35d30a83e2578a52e44dd2e0c2842d29720e90c297b16c0434deb54355e8498c04e6c06ee90a48923590c529ac4a217499a35e082c492e7e7a42149083d2a5b54f589835e6d2829ba0a29582b24b8841abb4e9214905195b4053e57362196e485f226ccddd21c5becb40284de0fa9682098b214d8214d8)
(pk 9 14 0x135b0acfe4820588cc84d79082b945cce2ca514a9b0d89a2ac4406a0ee82983e30a16e73b6c17414493e6c4b22a0162302ab4a172db22c16a4acc8106c59929162ad8b33694b404f32be209b791e4dd050d96a485a8ab05410db4408cc841b16d8534a85af94a80616125653554b6943c968bab113782aa107b42ded0fba54d86c2d16682a18b4b14114bb14db51760aa6ce11a53452a6b486c0a0ab154d1c629824414db11b4b90519bbacb21993ec61175876b2a3e4c38b4d8490b586a214adbc1412e7aa5a091e4b7c43549460e2c31eaf8f0618b7a89bf561b6ced73042fb6df0c7404121e936c5cc2db9b6c6dd506d4db0f4a0f897262f76e61387668c55861dcad4c5dc9725cb0d97d56a6dc8c91a682d3d1340416aa00274b0fccc975d63b05b194f91505a66329a2aaca1200b592d4c8798aeca0c3f34b1949a32fcfaa4610982f9810c37165b50b54416eb2a6fa351d62996a2682c7ba3690c937596d65430885e941613e7747cee85a375c725da8ddcc6a247e29b328175bb9868e3743328c93c52b25f16c202184a1b0838c296a894c02d26c229992308dbb565689725a2e7d403bac46fc62e59556469be20bd8b2667896a1ea6c5a1b2b6c96a8929be2eb2a817aa82dd507c185361d4d56c01851e426fd5b7c3213d0b50c66dbb4aa5296a86c2288)))

set_option maxHeartbeats 0 in
private theorem piece7 : ClosedState 218 (0x2000000000000000000000020101082000000000000000000000000, 0x2fe221000000000000000000000000) :=
(br 123
(pk 8 12 0x2b3617569e4a2c6cc4a29c3304699c9a4d9e91b5547efc936b585a510ae21d7e565a689850b5dde4c0a6e25948cf9698061088b68f4c3204b6da5ac416199302c1102642ea0ab5390e261a1aac559236999a14dc4c23b50dd4185d4767ab4cdd0587552833014dba88984618c34120ce420e94052d7bac3b22c9d445f2136c2ea220851604088c36cba8c26ca2a0dd7c5b35d061a0ba86d0e5d5876a24e6eb094a186736a22ea8218b41822228ec441a6734a184440086d84477405883cd752c8d3751642105d5b74416d861a08b590c0a48b672045360aeb210c61f5851d61420f74541d447d46185058210582185090584dfa8f5610bac20b64c4581125a4031b46111dd016a50856523a51f74a6d861a08896bbaf50)
(br 87
(pk 9 16 0x26ab34dc124c2aebcc05fb20e495e2c304dacc48921cb0cadeca14f9e09146d02653116102b5b55b6402d86162205dd11d913cd7125093b21a25311229c2812d69b216609cc269b61335344ac0dce94007349b0b6e27541821a0608e6c540534099ac40808c2028b4d824ac808012b69bfd365d50466ee9d654432862684313f242dca8b1b0a041de06498cb3376b4db0b86045cba8a98405b085438c0c28c2ea1f841d283935ca84d613a8c22cca848379ee2adda48091ab952982a7202e045296c2a2b69bfd14cea0b19b3b09b49349b65cc0dacb602cd102c54c24582bf2294d672338192b0309aba186824199a0190f2ad134430d0464a6a4ae9add4857579864c05a24300185598906b69218618726b112196ef3103295a430c5d64c261b7e7e6d9f11b26cb0c7349d11f35d36630d67c456df222b68a9c8ccf966c33184453613113027eacc4099a73b98021b577e48205843b1b7633133010540466808e609214e72a024)
(br 159
(br 63
(pk 7 14 0xb088acd34d603621a6c04cec0431d2af4a1b4c01698bd0195e05702c040a88b0ce4da1ad5634d5612744e4f5a0c161ac028afbd3db919b29f042eb686dc109222c3392184d96a420dee936129d42105dc8b91bc41ecee806c44869b30c81d4809053d277725c843051e77a376120a0215ff2b520ca701c10008f421e08f4028af31d29c8c3389437103f95009f2008f4)
(pk 9 17 0x88caa496e697a21b4e0806e065a23af62b643cd2d3640b59612764d4675b4119222b0f06e6106331a793a20d25ac10e44d809cae4392d0c33979a69a4c99962a9a99a669c9691b2d1a92b134d7a20726ab34d32c01ade4c0368bfb21857103008c20cd15371310764bdec881805866988d9a8369b26ab792185342292a925b7b6ae15510602c8483b57ec4319b70a0c1cc0c026188393b200f0456dd4156a01b2182e696de844a0879dea09bb5d20881de8b42dcd1057b027765b9a0a1e95b05698e2c317b609fb2d2bf347a3e734e256dd414334b43d66c81eecb40f20e2e85b3b7cd2b0e40216b4ce4ade685dc11a7073664c6c448120a02aabada324cdd12d036d60f5b4031a6d900ef43cf26726aa910dbb55002aaa96499a6a1e96bf95d0e58475610586106f3dd7b71137364305fce5c40af3989cd31a662e4c6d919992d330c1cd231ee6305b9b4a71d11b29234d0b334ac3d2b6e3b392365246997b41cd35364cd71005b449d9364cd6ce09725afe737a209e03c75bdb0b85721690805b090607602355d1b574c9a97881bcf71fd7744bd8b44fef59617b1538e882d3d135f2ba21e8868993d1b5819cb4c10600bcc84d7741ac2c66c5d79e48bb0c6b31686a9aeaaa0b5bcd845fbd4d808085fa41893828d69b1c80e106bd2765bc28309b611346a46d3616935b20ee7693808d48a1a8088a2790d7a157247cf46f47206dea0c06ef466174959ee9b5985a0795b3165a4d96ba20674a49f641eecb0378ff7a336591b5ec7989fde88979be610e33052d744b31a4b31e69a02a68))
(br 165
(pk 9 13 0x10515097501cd336163e49b9a12675024a60233b4caa33434fb1c37b9bf201b0dd10950daeb341aba93624c11492d0dbab4c8603494fd387f6543310635a94459aca9b0c6b216f18bb35d10d845d919301498d616c303524cbd80cefd42a6486a435ea160d9924997a9b613343565849b0e2d3602098661ac45f0d3635aac14c0aba80d7b21b68012281a71035bab5256b6ea0d66fe80bed408e6a33dd0c224f3b35d9004da8a0675b1b4d9450164ed2695174455c91692b926b17a2a1c58626d85d6f4040c37aeb0a00971cd6d1dc30db59242fe98452e4968025cb0dead61e80461299c23e6934b7ac21a9301a1b418750b57622e88a1b8bab084dbabf461bd75071c970c4d986f5c7b200dda8093939a46d330c5d85b7b9a2ed5704126415d1dd9a60ad4c969803126f5277360c2895a6d8416d36176d1150162a708)
(br 75
(pk 7 9 0x195b5f082fc93ba52d0eb7bcdb6601b06fec6aca6e3bb0f5363580d8849d83602dadd4548450c55340549ddadc734a5692ae480df4a2d672c24185a4980cd230b841bef40668bd76a016c99c8)
(br 177
(pk 8 12 0x5244767266a131145a3cc864a20f2d4197a6a10cd48a0729b750d9eaa5610c34d334d3a541b7426d29e8a595a044a96e4a76c309b24c363adec04236b361863a6cc31d4041571043b0c618d602ece48e64a8b62ae1297c26b0a561bd4dc49663aeca2440809c801b188171cd3901a724224642109c26b39f592b7a08315390719db0d0a3cd8615b240c28d9750ac4c30d9a729a09b61599d6f5161c33b6d84c7504302fb06da0c4ac0bcc0725860e449c344391e48036224375bd9234d8093614da2c0badaa452b4d82269ad72054866b2148c64d141dd14451d48679a283cc86726adb1a5853475114c26ca2ba99a692369b617509a6b2b79a193614581b75010610113d7b10202420938cdd5ef9d861014039a0e7e66a2360b114)
(pk 9 14 0x11149d9750de4929a84d352766a34a086a0ab84c23560d4c20c369704186fb0dcaf743de941c41b415c869b0884669c968d5344a937d1004619ca6e2dd445b4869a9e0a36319682fd828d8b4c1c58cc0ccd42aba969280d2d4d0042d318023489b8dcabaa46fd03660cab487213069d29ce4d0d23106f56104d01ce50409b4ab3a1a2c2a0a539814adb30b5230936145a6ff435d0d661a662d361b0d60b0156186dc8eb7b39218010d37555835c8f174a32c035863a90d3640d14450f3613901459e9ac4d98b668a36d55043694d08d86d36751669a6b5c80583345d97515b3a85b751d40da29cb0dd4d9750684119ec9b45ef66942b79a03ba319d4357d9d41e8e5d7662630c61881e687a39754d9043a9021b5361aa8058087dacd863591331871109c9fa1a94df6b3acc75208e348ceb1319a3a92b021a2396d4c0b0716693606e06ea23968083ecad88e49f2427f6a1e83411ca67d811c36c275052460a18566fb102fb0d449c66c33b26c7535f640d8d96d45609821300ba268807d41cfcd84fb31861365364d1361b09237d28a9cc0bd63ade96c047ac7f01006d86f4214aa0fa4410c2b345bcd7a1021a0680a2aea06884a1a6d85d51613b413349dae43605727430b60ba54eca180a71186861bbd166fb79ee81374a52843032a02c94fb16a1bc9fe838a0c40b8c287bbb2100d9edaa6c418f31c4)))))))

set_option maxHeartbeats 0 in
private theorem piece8 : ClosedState 218 (0x2000000000000000000000020101080200000000000000000000000, 0x2fe223000000000000000000000000) :=
(br 131
(pk 8 14 0x171855cfe907b27cb68d941aed2e0866aefc86d5df91d0c10b472298940df9b15dddbf76b791282e5741c92b4cf5418843585a0b550161cec249749190844a260aaebb6b3d425d7485fa3d484249532122dad062d630d0634d248411ec44280badbcad6112d7530c32521491fcdcbf6c73574084d6136530e4d64a792e42dcd5d2108a435344814110048424c16928530c2145d90226b1727ec2e084a12a169704598)
(br 163
(pk 9 15 0x129c0d6516a414b990c4f2f42f9e611c2189e209d6945ece59a5a3441175b502923452e6836a2d4513d48f341eb35f65a8135b3d3a4b4cd2d0f3b54511518adb2651ec8052da280445d89b636445142aa0ea401646d32d044fb2c5959a668f5925aced14b988a28b257811358d945918cacd0b40121110501630c44a2b95906b1105455add4384cd34c14ab4a0447db4ce5e6ab7a518da819f381b2c218b42be06cb0862d20616a4ea88a431119a0381820e0d6f640199baa22b68754500335dec28156a22336220582243014fdedc2da89b045f321da8a5096141105017bcc45466bcd1033496c02ca32ef0ac993c9197b532440c44d6fd3a89410c46d514a300b66ca232cba0b0b6f60d65a8b2b09b368c32d491fd5411c4404cecbd11506f436a14fdcd36b29b36a84acd1102c00c152755d5a610b4694668139a10c473469e684511750f9c0d67457a3a88af410ed44564d604e21705a41697b6ab242a0849e08e60af11b5818861294b0a92930f48a12e68b5d1097442d40cb521a06498699cbcd56e6695e8da7cd6606cbd1043b501a49b5057d2928b30365e88096065aa0c3308a5a22839dac8a1b44b5105b47740cc11ddb21d58303093aa5abab51276a19a5a16ab678d95e6da24a0cc31060696a4824841110494059062c96e69acd50e61eeee94195256a26c5b4359358059647bbb0)
(br 67
(pk 8 13 0xaceef44b40fb984a0188a47fc8e40ef7b3917b64c79aefc8aeda2f622dec47fcafe109f25ece414ef60a421140f0569811ee64780f7bd908ba5ec845d03c24e89cb2c75010165eae8233b452e68ac32f65a22e228f3452f6c796e682e81ee5b547eef6727541888a76205fa836f840b110530b445a22985df9bd3cc2d114b445171ee14c472f6d409ff283b89ebbd0727c9a2bfdccf41c8b445c279a27a3cef60a7bb51056996a7a0f6d47166c4ed43f622eb73457188985750c588eb89d50752091fe82882d2411497d8fb1c292233bbd8bd5d16c01377a362ea2c42b9fbb1d11aef6045d4e21bb2112516225a0)
(pk 9 14 0x21253fddafce6c6896b894479146a24197b58b5603c35ed595466696e6fc40f2a36885b7b0521104cdf8828057a8a341995922d59564cdf1f9079cdd6c1682aa9b28251116127449477019a6328b36a0360c3360b41ec8f5ae969c25a1f76a6b0bd02c86d441daaf6a22d46eed7e596e4cd6c803d1307faca1f6211e545c3a25885ba2b207b5658b282866c16a20177b51145b21fb65d1e1336b3b3f20e83f050bd167e73574b43bb677a3365a1ded4d5182e25d2dee43657416e6b8e0ce94183d01ea856dd5e441851d166ce1b17526d43cd1f21a3a9f2ba16da97b068b36bf39a0a04a421690be744e1d10183cfcae8708ed636b08b65cd82fe40ca24929688e4a76213ed6abd99b16c69018baf3c97d9cc1cc0ee4ec9cc0062234ce12120dfafbf13a968b60063edd614f1b50514182bd4b47e8b36a420b5dddb56430d149841fed741adf65a3a82d2111d90835d4ef641ac173404f21459628b821d908345da8fdb5cd6ec55345d4e61f622b904429dab4e76592d1e392c32768b9a0b4a32e79a015a65a78b6f34365b6459462414747f42cdae8816d2e23e5a61e745eb0582dd103c1402c056cfcb8868d89eb10be4))))

set_option maxHeartbeats 0 in
private theorem piece9 : ClosedState 218 (0x2000000000000000000000020101080000000000000000000000000, 0x2fe223200000000000000000000000) :=
(br 87
(br 73
(pk 8 12 0x5f584176322c29d8cff33608b3602008ea83d504c61da841b8ea8fd458976d044133757b61c429a8b88b31627a1a66a6b8ba9e3c33582ee04e4350a7aa239a267b88389ca042a9cba94ed4305c44d0e754c17115051cdddb51b5363930697653426cd9298aac588ac3b9ecb886587620f65b47ebac6d611b2728330585960686190608b092bec45ecbccb90586b0169a207f5f60d0d60aa0dd41a1ac041a94ff67dea820735069405b884541759433589d869ac184a61a59a2405fed8f0043f868012682a534186ba8ea1200b63c020d4a7a2e22d5a214c77050)
(br 65
(br 61
(pk 7 10 0x29a92ebc2b309505642c86b59973fa42fe88585b9b0b008af816d8f9c084911ec587aa5981d82c58dda0095bcd016d9da0bd988e0edf135a490a00c6b1f3edf9cdf13c441f1458900cf55258602dd37da6b1da76aca49c266848)
(pk 9 18 0x39b01e8aca48924a0164a6b4290ac21a7e8eb7d308b3206c434b5a6c7d2d6c29b384b42c9f626e6baacac4c2129ae8660f6c56c550175304b703e305c44a00735d6c236d6744b5c082ab0c6bed60861c2f6c1afb460cb735249409c104dbedb5821070477ed8b720692fb0e2c3026db59acbed03cd3525d567279217c2854c9ba8fc2448170c2e17d8af6b0eb0c371d5066aa78f0f64094d76242a4d6618bfd498fd498cdc1ed8c1d90d0f9cd6d3d05e04b0606114daf1306fb4db0bf4416d1ddb230c4a6b0fda0b48c136c2d040489b81fd70b0815d242b7a39a6aea409b2833b4d7e2958854d1026bb1cd1e88501feae45c9b602c7fcd353649a1ef9a02354d1b2edf16ccf42ac280304fcd0136423c76b1f9248a272f35b20ee690086b9a357453525d566e47e99a4a00524aa7ce69e32d24df312e082d0ee9220734774a1b514b6e209a93fa93061804059ee929a5b0ec23802833063a80aa89a1680934f971134cd2d824010d41202c18d14d4959c9877147f481fd19600b04f981b1710123b849877018059a207e436d6ab92b962c5f7fb059b09c47a136c36b758fd7da28359f77210566eb6184a28bac2682ff6e636bd67ec280580c02aa00602cf75101eea94494d077f22a12f252d7f22d6c3c30190a75ba87e1f2fa20df406be965242cd6537612a61d7c8fac2f9076c21c61431f6bf961135a51721824c077203bf9599445426963f3fb13451758b30a1a1f434b3f9001c2b0a68fa668ea024d01fcd2adae14850350496e26b04))
(br 85
(pk 7 11 0x3639b514961e08830f47206bcc8305b5149c102185b05a8a4e0e6c5b8fe0c203002c382221518204d8704449a0c23ed44b52421e09fa61ddb6800e0e6c4313400e0e6c5b844ed145d6920ae6c04f076455304b51149d976acc147f40983a0207f0408b090c49c12185ad848601145065a054048609451218)
(pk 9 15 0x11dd1810d1da29623894c0b58f4ec85ca4a6824aca6e0893c11d4514d8506a9a10f05b20d4a6e39bd29a0ea22145c7c61c734cd11012432516c2dadec9bb554d0dd94d44207bb4566d54e4c133c165159b3955012a25fa228cdb76773009b6b345113db4a6668da3685b012d2aa680982c4f7501f6d0bb04fc1852986d1b58202c053592da0262794c07db42883e36e085107c922d0944565fc8ee042d8bb81110ecd6147f43524f68883ef57f479e4c07d4706fd0c260fc65a415175816c0827e088b82a11276da9b09a25d41982e3e4b6a211e818863b098208eef33535616d030a601107b38266fc905b60d7da3b1f23ae680b0439eadc8f1d91e3eb39a6ff4f91779a66bb45dfe873f933435992da93f914c032b1f2430c34980976fa531e216aedf4a60bbed1e3b2ed35839ea96ae42e6bbed419c839eada9a26ab361630c818cc8f110a636e8947e460e8fc9aa07de624849b6fc8a67204319b68e6fa0b42db68e61b405363eccdf13b42dd1810ddd8e36243035218139b8235aecb25aacba855750720378aec0699a5b2feb24a03e2444cc9bb66c85b014d6193bd51aa929a5d99a43c1009a489243a0c4a2ec39e6ee866ed524fadda88b1d5555d851495d81a4a09411495ddcd061f640928b5c0868a224c04730bb21e6bedcd440d5298447b813124d53494d68513b78ce642cd5cda8b6466c9a669a90e16154241c9a8868104b76aa154))))
(br 135
(br 88
(pk 8 12 0xa2b6a6cd3411d3e485f92e48529e2da634695ea7cbe80569fc89b66eefc85afea09a372dd1ea5b9ad513626d720ee8e6ee87a49854105d0592c29a63ad06d3185b442b096c20cc20b6c20ba9250d5a4da1f61ec2936249ab4a6c10ac2177b744f4922ec25545a8502b4c64c23d88815ac24930249402e8a49f2bb0907d85610689b611a7f2296159a128201249808330b73426970463073ba2ec3d85034692db08887b0a1ab54bdc29fa1a8248605608)
(br 95
(pk 7 11 0x151e69696d938d94c0941682015b31b0ec7593630c2b0ca6cd8256c88a5bda26c71058c3116158683da168d961f6bacc96984196c49da931a402b4c16cb734d636049f5060f4c31a584171b6987d87a05a0c1c8d734151b3b49b00555364d0bd96bec950a02c94250749416c20ae429b202cb4047557377403a11df5e311b1d2503aaa0f5a45a6696aa861b64)
(pk 9 15 0xa2fcc2b4d87d436f4c4bd41d4d8937d308f3890758adc97202ee8a8a63d457441d96573375f426ff7d4a63685e14c6129804eb1d6532d606106d7f5246194f26344856194f25da68976591a653f10057ab6dc9a7d2591b2d3610d929a04bb2e6046196ca61c83969eca0dbb530ab4a36fa86194cbb01f74106536cae416d4d8653b9bea066ebe811107b25378c7edc801ca73b3ea060d8bb61e49a5d610600e88fb7ec365b0b230e1694e25abe8cdddb9a0c52c34d8503c960861c2aa9a4b529c6c19a5bbb73557d29839f55a85d49418082d9a83a7e94b8213aa57928cdeec16f369207423a0c18fc6cd9c9aaaa15461a0da8484afb78c38dccdaab04d8a3554db0873bb7309b4a6e86a4ad32696a1202b4cd9118186a9c824956a1b4740eaac08081aba094d5a6abd10029aa6c011d64d8ba129bb540ff47c87769928da36a06d306a82d3edd90daf309bfd135a6ab7e8dd01744b67c8aa1aaa8025515525865b9b418babb59804ad82c2ee76175364dfd03a9a4d87220f65765a2e430a8d7523856181a20c5d05c6c741da15c5ba5ada62d6f31d616da614179b1f66090a0b03b1b6907141dcbac7e81aba028305824f93e4242d1465afa58df4390165afa348728319b2d344b4121a587b25a835d82c3adc3304b682fb0ba9a10485d5713b4b7361b1762944d0cdf3107b2d30596c78c178366cb416d88dd1a67e928d3850586c02c1c96b0db20b5870ae238883b90ba9a4d9a661c2b8820b8a970a0d4)))
(br 153
(br 95
(pk 6 8 0x21aa3095d8fa0ebcc9431c09287d024c6ca5e8d551b28482809033655186c6ad305ad307aa316c2deca0c02646518fa83d90)
(br 88
(pk 8 12 0x4774424950ab242015a6358494d64a099465b906aca4086903dd819a4a6994651c9285d0d2516c09637ee17e405f90922cc9421814905b810630dcdb485a26ccd92a0c85753d404ae82e698cb41ed288f2d9a31947d853b614f4927a98d36094d65a0d65296e6885d52d6e416beaab2b34d1da96a02e698c653b4c76a857aa6c68c29e8d56514b6a55cd19ad5b9650692da499b556a928b51982780a8276928496919eaae86a16c142ede96c15d41efda5aac60296c3317a9a1b2d8280fa5a7219b2a6c16c23eab28ba7a224169c8)
(br 99
(pk 9 13 0x2d20b2541aec20f65a61b2d85d86f8616a7eda86c85036830a5a0b408def54b5b20ccb7650630c35167b22d364cd96b675410f640dec9342ec575d2d11cf7ed20fedbb41ef6304aea238cc3842d96ea867b26181df55041982dd50cf7458c4a6a137252c9063a928826b0f315cb64a2ebae14941286a10e1459a260b75586bb02fba185da080b15506b91945b3199b09616d469a94c683041b4d76761996a354ec5ddcd29b263c10ea60c218104f0db4c7569875b52e4555d5dacde30d95e83066d3f8120c408f778ef71b5a80cd765b61bc45989b5b61818c377a9a1669ac305fc39698ccc763063096485ddccc61b41876889c09080eaa9abb5348604134d63445d35cdd98990455d5094d54d1985e0e669a08854d750d5bd4d2d8cb6a20aee06758d30cabb106f703e105dc0c2af6835254286c5502757650618c141cf6839d9418d565208)
(pk 8 12 0x1cd09d12d050da09bb5903a4a2990676ecbd412a69a616c159453711b2552d63a2a0e7646a968298d74a1b4cdd94e1f6d4a54198c34c822e98c153b2517b014a65a9066301aaaba5a3cc6df95d3065a5d05d0d96aecbdaec0afc9bb03ba26a9a9dba84a810b605c410d036301a5afa3cd541ac0b88841f4b7541bda16d946a9c81af305b2d0d8a30dbecea378147032a9a8377a458194b5f4457a04eef441572db1aa68eac0e9a851dc84e883a6a045f4b509d501d3506b473602777030391d0d7d4082455bb22c68ac96b36388b3024b7b4fa28c34e279dc9aa34869da6b1e63e9688ed30a35e8f351869f60473043424b737bb41be44fd06347762ecf9075f5023efcbf41684d28fa1d810129af91a49a6ca0f44f1215d50226f4807fd0))))
(br 159
(br 123
(pk 8 12 0x516d6f726c20ed27f261037fc85da0d373e44dcf7f91934982df91094f270a0e84c0a6831031d0996b26ff30a03622c34b3f9357e4c38216b49c14aabd1e6c264ef775842f67605f2ff0a1a037e42eaa82d7f2df9006061503fda8bdb5490f315c00e1585f2021082c26ed5d584028d3b549015ea830d5b541b4dd434c9a16a0613c2d6ce0a0816da9082c41eae6e94a53a82c04c63dd021cd82c745f6ec0a77b03c05075b6c58cdfc869b5d5490267995421085d6cd84c2195405e6e0613116aa206530)
(br 69
(pk 9 14 0x28b03d1c939d90bf7c9736d60ec89db6847e080990eca0c2cdb3d9418d916792f34914c2d6217988b1105a92637881e3455b1082875b0acdb7e4b3a08d969b4a0866c09c2f649b04921055c82988b49c67b2da369a20d30b6813d2555361856601fa2bdf90798cd76069b42196b13d842b7a8365021490aa1a368298406a49a2858a8379a2aa0ba4a6997640490e6f765bdb02a006079b15059dc9e399ae79aed17240cb737bb4d0cda680de921a11027765a7eef42d0b7764a092c300309052121449851285b03dda68335b425c4b4004b4174164b4a8333484d90b485b6aa62e14923e4833f6aa0200e1430aac285edac958413d85f2095843cc95559a6a8b826e92eb86a24821cd80aa82d16132b2e408a2d360a7bb818754594369885a90152404d55a424a54904eec02e5a931b0da9b05a54b340d490a82479aa82fbb06924954bd9688a4853350483fa48db094d481d48d454b0b760a53004ed00622668082813351245ec164aaab33342d29a0c0f107d4089a88194c226a0116b13d845561002aa6aa902511350997a0b4a66a7e8148194cd4d741026044d492aa001556952a0c4d64cac42d4809aaa2d8492091678b3a8cd035249506027f60faa80c6d2aa250)
(pk 9 16 0x2928bb2d3112d40f24b52ecb58290675076bb419e3a206f215a91230d76c1a0807f8c3306620fc7832edda2ec5d80f157b4069b17622418c330536131877349846d360b5a7aa83391da63418844ace635506769acc12160619a0aed7a3a883da0676a6bed3545a88eaa0c26ffb05db582eca0c0975329ab2138461250590a27841c4ec94bb20931955d4169b21af8464ed6f407da34c9a6b1a20360c6892a06aa0084225610b5033590455077a2136a0360c0080602c9694b5611065aa0c6b851360317a0df6ba2bd0b503213ef842d4244380dd469935d5e60f34d3b421798164a0164a3ec95c4758b5c3fa0d36a224a41866ed1e64301610e6f64b4cb1105ec176b1285a6cdac2d2520c16dae6f5484832bc04ce4aa0780d97b1141dcda60d65e823aa5ea0c1d8842111bde4c144ad51540422faa131034584c3365ec17079281125359a61ac35822fb2d608dec0c0680af726012bb9bb26ad346cb43b86df960ef504063051fc76eaa52d62d3f6ea096975676c185ad293616a065aa6fb53b1082d052110305003053d215a8ca819db0a7a6160968f521754b500606eb2b6a8b5e4fc8608696eec3882dd1cd05b5b272321256630ed7122426389062ab2dcdaf7642327aa1a61c80aeda5214bddac85c26b19329dae68420a2097b6a0776b7bda02c058a6337ab6b930856b0279a0ad915704afd901086955b5def6495d4017b229d3406f0ab6b0eed44a64ed400c1494ed429b224d15841bb561f8cd5014b487aa08183e478b5a983e05a69b508b03fdaed16720ae5ecf75e8570bf9c8b50dbaeca0a2610566dd374b31660986955710)))
(br 75
(pk 9 14 0x2fb9aa3b52ab082db51094c36016abf201305034556185a57ef4869d2ba46d4d8c31c41bf2ba2d56620c01c2b096d74b55dfd03d06a0e0826ed5d5a40282d28c1d8ee8928ab88e2430532db8815710ba0bf95566827b0bf62d6c2128a329aac8ca909805b082d80aa813299841600b2516ad614d7a02e6e8aeb2ec9f2410d851a0934530a62edebec9784b50bbe10362a5ac5194cb62ecb516ed60d853708033d5d15d105a328aaca698ed71d15d255d82ef3429a8d555214abaaa03668032d3348334c51aa85b6a2d8165a96bea309049daaaeb8e694b93e234cb45cb08045a5a8a39180b081696d94298163899ae24dec9aa54a8f24941c54aba8334c7e85b6ababb251c22ef09764a0b6533ec9402c53174070a2aa4daa668a355919c8cdd90535a894b58290b84d60694ac37acdae8418a86be12d0716120f640e907b206f1dd15e9db4aba7b96a065a8cdae8ba4ee97457a26e8653c290a109c22e80ed4016aa0c16b4d9b02a3a0b174b6b50420b1d250b73b38830bed7464c)
(br 99
(br 89
(pk 8 13 0x169ecb098cd22279dac08444b4360ea2c40bc594391061b0d111d7567602a6888ad4b92158695044080a5a1bd502db50d8888106c110070ac29b20d28ea0d96a2aa6c05d5b975019ea8222ec4765062ab0c9b014c3035f586830a16b06ee42d41860df6c32d5510435f69fa78d9587b2107b42dd5b53b4c60ca410d8681a30c7d85ec369d9112d18478ec9542d16c35f68ccc1551fbe30a0c32d81364675b3b582ba1fbe3da5a88139bc4343e908342208a2c210ec)
(pk 9 16 0x5a446d76433d5769342dd5b9026086f64a2d0d82d6c8e8bdbecb436e1757e812b0c6cb084a5ac14b7aa426c9b2425d41ea852d7754109b28369d2e08fa187363ac16987996f5410ac39b2de087996cba04a6bc15d00de427d96d8615e6387d63f8470141ab2d9082c9402cfb79bac07484162e96a0b3cdd60a8425d0b6427db0c280ead5e60b7548445168bb280d90cbde4c6504caa4096dc40a5ad745d0b6fbbb0363eda82511b569acc5edf6238528eed40b06f3ac16015da20d7416fa817116a812776a05c08b569861aec085b5ec161d6d534730440d96f725a8555d5ddac3b05847e10cdc0a7e02c818d82d060661bc3446d346318f11c10e6c04fb2369b831f79a359834d8058882272d9668b5099ac19a68b30b7c2fb61d286ba50033b0bd82c44941b2d61d822c3010cd660946b6df080de08bec945d902020e6e6d319d285e0c62ec264a18c34830c969ec86b0020a9a0eb845d5da05c4075540535e70240a144df6a6624fb4adba8c94dd12efec2800f44f10d6053566c3b909426c613b765066191b359362689a5d4d801c2b086aede8b5d28ea5c9042535acd4a0b62a5c86a4ba29a04cd90982e9adac1486044189b61850e2aa9a6c90ad9077da9bb513b4d9c73438837da8a9f77ac205b213ec140b60a424ecf3a18c9dade89e0941993401554dc0bac85753558426f6814b61260b758adbaa144280d8696d65b0fbb31a2a5186e2354b69a4990881dc9a6334018296d723edaacd872603642b08eda559da90a1270aea0b66adaa69a6eb031969420cb5b0c2883050fb2db0bf45c8aa1a8886c7592b8c28004221bd90280d458))
(br 123
(pk 9 15 0x51617e4347516166ea6aba8ae1d830a6ed62086ef4b6c9da806ee8754994c03bda502d8030860453412d5d47eda86c3b2041a5aba86c36506ea1b29846d46afc92f061a0869667511374da6eb08b3334260df91d06d75f979acc308a67d9d2c221068c3ba7c91230ed436bb1d844c182b88ba8390ec6615506614590236a096d7421cb9b461fae87694de309bb5f959e8c1080a43ab0aac2f91b5d42133415d6361f8346e9b65aa95942a546c30a026cbec06fe823fad905a4223b2ca20436f60165b0e80586804b603a1a0990baf5616c42908aa16c844461115ac33547aa724d00414aaeb4193b013393694c06bcdb4aa7207486106d305a5b210db2a4614c05a68b5c9c6c108e84c02659938d8880edec2a869082aa8d8617f4746e868da618ca837e8e30a0b596d737aa1b0220d8422203486045d0597b08be434b2b0d06b5137fa186f6d4cd88bd65b02215c5fe5806fc85d6105c29d69b6e806fc821cda69634280bcdac77b02d853db503705041a6ebaa332576a19776d40289b75b54980a0d30ac37a0685d8561a56ccb6ea04202b4cf559a6c6e8)
(br 51
(pk 8 11 0x28a1b75b5d9411867233005d94144c6cdae941043439d9419a65a9174a1558618765169b2d67d8aa8b43d66ca166cb0347d8ea6545881217da2d043f5540d0d4a7936aea365630eb131523b02420365b0aaa3810d25a51ac30d2ae4712461b0d458610d458b31121a1b2e61b036308361a723a86a34b08bf23b5b4c0256f643a80d83a6a8130a2c147b26ac11b40453f51d04a1296d34d30d94a0b61b03a6a9a4a0)
(pk 9 15 0x149a2b0aaa2c06938021d4caab10243233f46b0d52815b57507c660315448cd67a4580c00a5b35c8c042064580c7f0d31560616c844590375b5d50b5751d5431558546531a6469b042025ec810d51b0ea601581a8d94cd8010065b0221da8696101d11c958435f6204663180515d1d5842408a66ce88668a833a9522d966a301a453d4b604840414cd7444210261207f41a0a8d449cd7d9d121e13cd20cc20cd140cd155204c1f04a5bcd00c893a99586155170236e042a35204c2151a8db9a02228cda22046a53cdd106ad859514552042aca4d1944a7118767169a13306da00709bec094862aa2d6b1021b5306a53fde88fb0610104d1440a68061ae8843047d94519b54cd5486c2d28f5469014668a651e854eddd0d8634d9430135868e69a8d575004379a04b53aa668b4f52d8120523669029190735751140d8939afb28aea6533744132a4ca76b2ee9872b082e202c1982b29d6e43b13b31aa8aa2aee805750d8546538b3431aa9631efed6169d91460b1020dc8c941afeda512e109deca2ba906668335531a86157d4db810d9450d984cd35155942aeea86c20c2ca4d8ca71810a92345fd19a6ca298d84426a99ba25499405eddd1ac6526c25cd2d1a8f52d2ac0a46229c93607761184)))))))))

set_option maxHeartbeats 0 in
private theorem piece10 : ClosedState 218 (0x2000000000000000000002000101080000000000000000000000000, 0x202fe220000000000000000000000000) :=
(br 135
(br 89
(pk 9 15 0x2c23b0bebdb12620c5b4160536981bd2a5f68dd6d2461ac14622b1a059ba62d662e53752137ba623698831896d0585437512da126d2eb318d1a66d0b6fdecc16d76340b6d0cb23c6d08f8d7886f8b3580207bae8a81b80b04da08a7606e231bc5a6c137157588382c02dd62923429c587965888ba0b1de2cda8502dcedb44304313c54a60a03705d2dc6b680b6d62cf4c442816da4163b6ee361f62a0a8439db6a35fa0f32194b49fb02c016d62c0e70bead3449e988ed919e802b76477306323690ddc9699134d98c8c04c09d37231e84dc8c161e8b9a5c4b6fa826c31153d89b68c6d51b4a5b6ea85f005d2fd46d44ca5ac877bb11353c52137ea7a03a0bda5b5d348a88dc8cb4311483b7d290622a758cd6d9d9e6256da26cda2a7a10a7bda62521b4c5a437434da63692e94800c0d7d8ae34c919ba63230594a34f51deec0f5f6a58a83b290f591e6d489b174c5a6c6bed0e23d7da96058a5988ab6be8e6e7b389046b1602e35b5da149eab275b76369ea9b1d69b5ccac62cd61ac316d89898a83584dfa86586eeca80a35a143d6d3185ee87e2a0545d0d6853b4c4c61bb23f518859156ec91fa805152d9adba7a127ba1a18b69e83cae88627806bee4634cf5699066de99182cb8df43adc6919230f617b4c4066ddd801ee86d31063dadb13b31ba9b0c636c4d2de489dcc1ae4633317ba04de6fa835e68cde4c8cc43106fe86991f6a36621da39325a634be8bb8248c)
(pk 9 15 0x9686d8c68a4fbba6ec245dc8e14377f5f47d82f1648c0586b051e90bd2c5b6d2c0e3ba837482db72400a31059ec4c6b680ec483d2903959d10f6a7b4018d63ef756210ca7ee8cd2182f75f618d88f5743a0d670ac9ac2ed889a5b91806e0bdd5d3ec313d8d06b385f6590a5f7ba6ed233764214f6ddf6bab3292c4cd82c777412331251bb0e82c3ef74b3247ba2218928dd82c1d0587dae9899b05891988d65d00b318d8912b6829251d1a4226ee545b255ba1af7441b17ba4d8e1d131428d610c68297deed8a6c37763fa07647625892373ec42111a9a3eb763486d8ece0aefcdf41d2bb8266ca5fb14b5d253365254805aeb0dac8d74de633652aa5ac10eec8c052d71bb2b934ce9bac15de6c20eb185741652da8d789ac3d2a5d6f11e41514c6b6bcc428292d82e35e203006589f658e6c66c74389498953b20f4a5f66b26e343159a4615374dd82c06432d9884a876589231d058ec10c169f9acf1962109881d058ecb10860b588a9ed428d631198e12d82c4682f549a2d8fb8504305bc8b60d1e15ddd19b1ab21d024da46acc0c1d6d003314280db15d1925235bb0bb1a7a4a065f6b3012109c2bb9a7302b04109e80b2d8860a4f49614117e8e27daea085f0241607b0a251c4))
(br 130
(br 153
(pk 8 15 0x10d157999815d0ba04cc90e761d175834b0d25d267a7eb3d6066557684db026f44caebc830b4bc90cba04deda899e981658cc404def4ce990c0ed4881a9991755f791e52ae9809ddda954c4993a77b23086838fdaaf23e93a58b02791923fd3165ec4d6b11b2a1d69043dd9a474f2175e430acc176a4b34818e2c56c67a066aec08e9091a0a9e92ca95e832b5256056a1234424318d369e83a8cdaeecdd8b36b1301752091166ee56d4d144c1d10dcf5a8a19581212d2e80c2e8c9e25a81618c69685e12c2cd7457d68d2048d0649640856141e98b68aaed2de43a44cbd1d04d8d1508454257060468f4a962aba3285264269135d4d26c4d26d3202c314162c556a10523a9990)
(br 147
(pk 9 15 0x1457915259e9027ada0a7197dbe3ba307c592aa1b61681a2c17477022c8f41d8ee7a2ec4584b4fc541445b2cc44090bda18e3340c0525414c43d1262f8edd735744d8c208ba9842dae8ad0c0377dc8f0ad0e8405427e3b153d117ba5aae815110de2d88b210de17f65f6b065617476548a86fda192421526416d77b40a2a0cd9aa1c10cbed1c88988c10ee4ec54263d08404375d412c06a5d442409ea64e1755d1b5645eae82e0c36ab31d4595d3d15bd2d418d4af43ed473d1528776a4375660f4542ef45d4dd0d13202db7a5d816896c3dc5414b963ae2d3766aa5e844aa18f057460aeaa870f35544dd9aa8aa6cd7466ece8609e6cd7410d0b6cb236782ba091356631150880e6a5cb305e57767424085d6dbd2d824090067b1026dbd2d866b6de84868ba0069a1b6f5262e8a84a9eacda8eabb921ba1ab35da1075013ed7407b1a02e68)
(br 159
(pk 9 15 0x585676a4b04974d222d15a4766432d544c82a62820c7161d426b58cf840b38499d9e2ee47b8a84d05428054c7161fa6c2248e962ce3a0b003a96e1b567a2474b01300a8a2af24b6d825c0cdb8b03a3b0c52323503ddca895335d6d654151b6ba425498812aab51881eb6988aaebc8748a84d258aae81d6900d311502b5226426243696db9262ce47af34eda660a98e2c02ea4c41d218a91379b7a0e402a5e4881909af2a5988b01890883a8ae8a26d9888a932ed5c21962beb59c28c59fa6bd0862c2a10c44547514c43c914e102c84448a8ee88dd8e868841601dfd188bd0f4c63627f4b9054863af2458259e421974b57e88b1d318d8945152a9a25ca2809212d0dc0868a2a2234442155163484818562468b2c1a66c84b41744816c4c68428688a12cc734731a1e56a16bc826d4420625b1a1a10c343cad642854)
(pk 9 13 0x476eac24bb55988a22bcecca414e68991129058e83caf4545d2d4ba11054a4471601c79051e80905086223ca2e68ba4b01025e682814ca4125a0c2b3b5188ae2c91c092c6e82c05852228b9a08b9905345148260a98e2c451404993d00a4d9e49187e2205222b902608e2ca40f455e4c5b64772038a582ae8c599a14a2612cc5b6960a234d10c429c8cf27e844cd7d8a92c028477532520e94a0444874c40a82989326222cc4222045329022c2b345b4b694e622f445658be620317db6ee98b01614e2c167d83a94dc82c918a801050a815a1a460398814c73521d454a7568b8b00ecd26402eaf44b91b67094bece9852508acce2f049ab332421d59eb6d916114a4f5ba18954258532940c59c09a4cb450918aa282eacdbb907a9931356620f4c756b91c8991d0080a1d205661494c8b0b302f747a621d32582ae45503fa166c225537c27aea3acc88121172992657454745b3850210c35c29b1cb345745d2d30856341682c29058b5bcdc86aeb0b4d8c00b610084dae82d8434b8459b0a04344cc083a14c1452708281b720a60b230b336c))))
(br 140
(br 141
(pk 6 13 0x3bad2a96cb4c36f44b3693a9138174d942e5d7a60aca054fd6545ecf0c0d3598a145c4f6403948599a6f18ebb181063750a8d90565e186682d48761efcc07a92692c087267d44a354)
(br 159
(pk 9 14 0x195e9b2d89888b174950b621a264c1092d01ce21a415e14e123595b4c5176242c6cb35725a97435c2851e82b92c6ee0712bb7a60809995ab28ca855891332ba16ae832da8b4962d5c205e082598beb69c8247bd2d7421514023ae699a02b2848658d7d812166eafb0a5c9d28b1538b281511365b175d90ba0a215146af0ee4ebb239198120a2147505d8439ce9853f6e50a03a8a6312c22aea38c8b1162b1a3294b6d5d8d054855cf341f57664654595b01a2a71976963e8b35d75a1469d94c992f32105d8d10cd926456f625b7e66690ada174166274c7f6985481a12e3609b4033a615d8254ae80cad98de831016ba0b5763596c40f01a4a03c5700b2180f0fe01643cd1f4cdf4ce990c10b2a2cc1458b10dea4120baf266f643e98ccf4d15743cc57a91c61145b63a3e9a977a3a61b485455d991325092a64d97559b862640999850160bc68406112bb9a5a3682b7a27e681c42db16531d5226ea0a034851880a0288b122a0b74c61174995d7988681843798a60b63574f4174)
(pk 9 15 0x362eacb2bd3d59bb1484be9988c2ddbe8247d0b5f413aad30280329a849a0061f6d5b622d87dd609680d690a774312d0b405b6d4206bec297d861851d8174b0298e949165a086f23742f062cadafb95050b475bc68b9546968235f65b3b698c67692a22f86d32d1d0631c9e3d51d375830b6d2df6fd8ec0fb42cd7d9b40a9ef8f4475b41430a6d99a6e883a16da87821fb430a42f5d0c3ae3445948cddd068cb73b2d5b5458a59ec0f4c234fc74313335b61a0078d1c3a1226caeb0f1d0b6d1301c2268b2101dbe98b0bac4a2de85a8eb6a15bd45042b0b54dd6cbaf0d760596ce99ee01c2cc4cc483ba21e8f2e2ea52610481634f74b3e919add22584c5143a8a98a2b692c0b00f4c5b4015d45452b51847a02415d59735b266e88a82a0082aca14dd238b4e64c23a8eec87b2e4651d12bd31d713db65a6669b21ec6bc49e8893d023c08a7348d65093c08a430ace24c418c4ba9b7a4540ea40a35957512388f403dd415123a113da9d80a2387d6d868ee6c49b2db1a1b50a031bb93e900b4b31031157550859baba4546e8b37545b4da813320176a253d0fb74c8418bed86d44588b611d250e17f4351400c05b6961a0c23742a38bae6c4874dd7562a210e915850a622dd7d4e30e992c1455a699b28759722af28a0e2ebb2cd5d2502434dd659b6de42519bba166f2c23d3b584799324adcb2a047169eea64cd5d250dbb2ea0db99108f27b9a2845d1db9028a90216d85660acc9c20de0ba2751c6646d8a8c23d0f41611597122a61077440de06224f44c90c37042add204689a4163a14805299d638ee8f48b2102c36d028d65194)))
(br 145
(br 153
(pk 7 10 0xb292cb4c6347f198374d0331f4d98dc9866409eaa11749455021896cd9b5c0903063520263684a1290fbbb3103b0342d97111a63bb22c1980a92d74f6275278dab3341789837d481d2a469a15d0f4742ec0881a1955dddba6d585a4302e097aaa9077561c476542d0f537ea2464d968e8ba0a776fbba50c8c3ed1610ca9ddbeee90a7a622846409687a68d02489a1024)
(br 146
(pk 6 10 0x725f765d41a8a0c5b408b292a34bedcc34ca7531f51d83461fa6cda6c93606f4c75a1811157518895e14d90c0287d09c55ab2e61f8ecdb3763b50c0ecdb04455d58b12a52298)
(br 132
(pk 7 11 0x28b930aea1a5f7a62a044157d26dd47504464698c9db0a4d8cd4d7525d4a7e2a66c2d0b75424b9aa84800863e30d09b04ca925dcc742393b5d0ce07ef10b6e6d182db994dd4259a30fd33052d525cec10c3d85754d69003e9b934826dd534542e4da3a005d61554d3d33c4f60a89b15365ab72098620698a140698ac8a96984c04c)
(br 104
(pk 7 11 0xc2bebaa6c9a74fe9fa0c92ea533e9810f34512b92ba12a9b75e98b959fd18212d65d3b91131adb7217352151729b313a912da6209b75314d190aba63d4649608876fa0669b336a0e7aa267e69a06313f50a8f589eec64190a1897509464190c5b44626639234d0324b09689058d57571226e2110eb1244dc4389b4)
(pk 9 16 0x19935e8564c716e90bc640228b064f6030228702db0b594c3ac2a2be82c26cc14da6808125b9a0132e79b128a2d134c44d9684526cb5b416062da13019c174564ecda822c279255cd8f55510b17c13710c41de9a522d7d193b244a28b54d0268b1541602c713119c778756a099726dec831cd5ab8459a6d728525453e84446516064f7922d702389ec3ae69ce244a70ccf4d2dd5445d548922413731124d04aa8c15cc9bf50da9bc1429b31213536725536704720e7b382390089b891b206f4e24811c4c5a7d27319b1317269f4c0ca80b3350240c48cd31e1b6c229a3c67308a2c037e8444570413064193da87022d6530ea9b193e82c1d99a1319298710c614da74a14713159f0c6d99a06dc99a31111c2b260e856406240c80b6c1c76786d5f4ac85cba49f59356036e41deb2125bd32a421eedd315c4f93f4d83cc2bab0234232388321d94824e9ca869d45ac345b020b30b72448a8e20ca282342711c657560ec0e88c0e4934b7d4c69b44c0153104c02229348604c59898d4507c2da15ccc49b0ef952a81300bdd90d551440c137522a04a84b965318d19f0c798b46c8681296c6ba6194c637646c85a62438d1b2cd9524ac0c4b8d0814e24b6d61209ba92842d8d03b0940839caa2c48025a06ac847ac96c687d88943a109f04b01a91908a653104e84114b6311a444074205b5484b65118131508b9590b3522d0946801a112a1b72e9942b25a2254853336240896d373464d09122cc68)))))
(br 155
(br 85
(pk 8 13 0x1b13d85796d769360e94d4ba610cc5b4598da136631a0c6266d1d0a125311d856caa421a0c7ef8c16a922674883d51891afd18617c582a580d3934c31a90fbba1a75311d8a12918a0d8b0181880a62ea8a36e46132634222228e4a11163a8a62da096229896a1ccc4064a756cdd31fa1880de47e822ca4b2296cc4c76d1420e94f68078629185b1489b452dba80c31074a5d43ad84c4ea04b613365b0a4a1418c716cb46c184b22ca6de576342196a4b3d3099b02862029892d94992e42583b4d92c14f46100a4b651e8f265194961e9886212c15946517634433dc4c8a4)
(br 95
(pk 8 13 0x24b199880a0c7d39216633908b2bcc6721ce661143a3d0afb16504465026d36536489b2ecdc83d4d1176439387aa8503784f65b64ce6ba86a92b640189a15b2ea364673401709ba9aa0b9a428031319d910ad900283d91d4c61cc317d3922942328feec58a0c22d1473b23a0f43a15e633907a04f64d576a8464228ebe94bab76c611ce623611c99166069921b4c22c67b2364860a53673668198263ea4f74a463321d66406fb2026a8520883fda02ca4990cced2932634198139a73731d002757d1b634c74d9397d3c4015083a739a77f0c750ef325f40459850039afa334499c80393cd0)
(pk 9 14 0x724968bb3e2bad16583cf8833197644a620f57406cb850bd01963b50e83999e58a11d5d85797d07884d162eace14c20f109ec8c12e88a3abafa622c90d32368cb13d6429110da532b03df4066311d5a609e3cb6eadc8c4f73d0d99898eba2e434c27aa44ae5741cf5475d91744988b6988cb293c47ddd6d7883dc147a11e053681becb6942311b5b24c8eb6a690d632940ae9883e7b2310c5d7678b21862cf46ca97fa1a673023caeb2c81285746c9c974854d7900d763616499a3601ecc2ec08795d69e0d89e278ecdd48521f26053b6936140fe3dce580b68433982189f03b2890049cb4ca101e08d3218016d1dc62304b264c1d0931215b204b28938d32622ae8ebe9666487a21fc6d1e5b4316c8f2431d61eb698bc8cd7579099796dd998816c61197a2623ab28b0698136d13d84611a6733643113de43ab31a8b0173316d19cacca3d4ca9609e3a0e6333067a6100668ba8334d88bce6f2ebe58b60967d0f532da3cb681dd847a996d6688b068136d0c5b44f1d07360c0d369337ada3a5b84975640f095a4c08988b212334963a0063a155b57734668085d6d311d2e440d0825dee682e1bcf48b03afa498c2226207b9aba621b4cd816da8405f364a6d750eada0ba0e98deb68ba7a364cd09234)))
(br 95
(br 81
(pk 8 12 0x62632e319809147a0df93851bb0100445b76bbb2ebdd33422badf6dd04c09b74cd80f8942130759f640d8fed0ae90a6687aeb11ab26233698d25ff64260e3b2096c4b1dd968623306e0b29fb773222cb1dd81d84c65d466d30db6e8c2eb323ac812c863026185459e88905ba819f0d16033bb0a23565c2cd058012d602ebb2320336575185d5fa1ec28ee1ab9a329c30175d92e4d561392280a6c9360c86b84c65d432d89882debd200bd90ba0b7d3850362508c4ad8aeeb8510a312360234c0fc6585c6eb0a1167d93208b098ba8811f4c5d60321318ad602ea162628b7a8f511610)
(pk 9 15 0x8ed1654a447540cec867aa2041d7d3175bd3d4117e8b31a630a0539aea6c90231126fa633214ba8192911753f45d0cf5414a2c619901b98eeeec8b2471b3d42975354e66c86332050a5d7342647585d4457aba01e243170ad969237ba03ffd0fa22058525322c4405888092996404de816ba0209eaa0a7ab0fa0b498a574064c22ecab28d2fac20eac9843e9e8130b0760416be82516ca04711395451917f7413028fb3ac59818230214dc42eea80742d30b1f1d9c904aca1d1d4a6141919481148e6088ca2a4c07ba1d48362ccb919ba00903abb12c445d09c4f30a6f307419451bc1532ed03717c0480bcc391623b33034214929166eca61a4a5164681bc6a2f279a14943bb0afed04a2917635960a499ddf88a63b79a02665368566a0cea0148d4545817b5b2103ddcc899bd0d1e6265f4c7d408c08649302c1909cd5d64c698b11d35cc416035b66900c1ae59310121a310586105af4818346222caec8e63e98b0ba8734588b5901bb20c82262c2930cc064621fb0a3516d3296d30610bb2bb234bed8984b1610fb626b87a58849ae024b1cdca9ae12811da10810b4c635e342a8e82d35cc634740c5f40d7d03a1a25764e6044))
(br 85
(pk 7 12 0x58515f4c5b5164290a0898b698fea22c7502622cc5e619832aab68da62385e576142182de674c2584b0345f7d2c66476f41f5d35db1bcc07d0d17c63621951622aca2c5091b623d6d31593c822c751466114ca0ea28daca026c4b564345e932b37a1163a0b0e9bcf84f48bc10b21b133104acc8f2ba24c95e12c5321a31450)
(br 75
(pk 7 12 0x4b6c594d7a131113e9b2cdd8e98818daf3601b133e988b3235e845d0989eb9a71305c4557104329e88b2623766bac988264356626a13a602c7486fa5935db46311601716654430b342bd08b1d2da54b23f8956692c2c82c861fc3e82c32ca92ecd899b8204fb112c66deb368b0e161599883981abb337b9ada154879a07710c950c9e4bd99cd509a2321d132ab0a0)
(pk 9 16 0x5766606c4d71d6db06dae212a44c7756d79b62546d8325b3c81b2a7ebea54f47a81a326174cb202cb5f4b2431d07dd916475840ec718c964f5591d24c2c65604d7b9a116b89f4d5f0a1869ab7ede619637668474c0d1af720979b03424dacd84194c446b2ec8650e85afb1aca62156843120447cd284b366b648d652c881185146435bb188f262851f6143412c770a31214623accd6d31003bd1d83d6d07b9a62db83f50ea50936717a8c8dbe23208ada623279217f7a412b823698839fac6514b613095810d7a91bc2059c212ce23ea2c28c48d0692b1b9a5a207c22c89f75825f4f8446febd43ea2b6868166c8030d1888d592d650591963b459568c086409c0b767a85b3225c6b28b165954683292c8125f2c06035d165567f404da632591b4d1811170a194972a58ca8b71a6240840e882659d0936384969528413609540fe656517761a27a45a28454de0459318d458113b1811d064ca4b1321a322ca29886898aca2c6c9a622a6eb22c9881886a2a6465b1115642f1d68b1425c86bc8a17a83bc9b292c5b95468e125b087d46ca8c40ee8ac2620b0264c8c87b23cd08bdd98a55a2188b2fa2644b61cd31103723452a5b9dbc9020b67acd08b3b9504db43105bd4859733171fa88b6112a858620b6149804d2a4c96be82596c6b28bd32ec82d96a68cc632e7632a22ed63a076347d234f4ca4a9543e84732732d10d0b5f51612a23025ac340b3ac05932328a5b206843e94c0b20434228894e7a01184c7160325b9d9880dcf43085afb821a0)))))))))

set_option maxHeartbeats 0 in
private theorem piece11 : ClosedState 218 (0x2000000000000000000020000101080000000000000000000000000, 0x20202fe220000000000000000000000000) :=
(br 135
(br 85
(pk 7 11 0x49406baf3b14d93614016921173dc13589a0f5760d7fb43491e91a3b0627a10f8f068d0fda1c146d4610ec430c3149b11ec29660f5b635645990bbb07259135c634410fbfa8ac35d86c311d836093ba5a58b4d82284874354cc10431a18a2b0f24546e9b449dd0e4b44421aa83adc415588131acf535820689b313ddd5c83db90)
(br 73
(pk 8 13 0x96a6d0beb0e3658fe88d124d40aed9e4cd79d976cd60e26498a49cc4561bea04176930a617c0a4827692636211542fa6202c0d7d0ba9263028d02c66989ec5d8963450bea340d7d0bb56de406a2b0f24a65dbac69a345d8106b0504ac38d102c3fd0a1952929976eb11a089d622b898b0f26141ad2cd3214fd618c33ada74b0d3f1891aec4604fd811560476c30ed0c72429e48c31f69209a86822ecd1954109549c93119afb292187121fe8238430e4c37587175a48221b188bb1d90c126964d1882255218)
(pk 9 16 0x25a4a6a92229a02c090d90fd62c8c988dec4304359a69fa5ef3430c3646758e2eb52943fbebb106c0f7f6961f61e9aff4369183185598dbda03c5990aa12c4c684b27ed0fac871348c038924681a1ade3cd508a598a4b343f5f7772646c3037bb06d31269834b23284f18c5860dd88a15da2840b0c359ac9a98b10d3c66ab907b9348dbb0d86888aca461b0362aeac8b3b3377464dc5d63ac3e98a4eee49631a28445d646937758112a842923ac34b1648926235d894c1f6c3298113586855d59c48ac3186116767a63da1ac05359a74a78c86840d6963191888468bb2b026b8e6c9490bb61a086b0bbc9a6d8631107b5860f23b35768378f31bcf776864f45d6034c95db0d07f423131a6ed234761cc0d28fa3d016931db442207695297588d88eac234761bcf701bd169b8ee8fddd0d685204147a316726b3d09356c24f27a27ada30c7d08f112557b61b4c3d1031123ce4bdb0c0a04395390472682c3f10bdc6c06e4c64c627680de25dbc8c15da4c3692abb0292420aeb03dc1019926684b1a7b3385310d6124509ccfd2a8d60494aed86b291a6c1e92829d6c05aa849325279b31390a65d86fe823948fd3ac5fc8627b9e7a0527ac301a10ff42ee34d13ec9db6e6c0c1cf55279b182608da2ecd4863b0919a3ce6aa90c10d64440864a326f293920067a234)))
(br 145
(pk 9 14 0xb4be8ef74c4e4698c24692cc212dd69238d24ca611c89264d15d5260f3758879b30812d28ec96c2994911a4916586e230a64388ec962c989862592a920764bc123492ba7bf68165d6a18920b0ca9b1d92c671a02c92cd67a9a0260a2563405857096c2024b5f487a237b0c3264b719a27b9a04b71825594586a546b87a0ee344b35d16e1049194771a2c9ea6c26c6f0b20a254a6b6c312612aea342184b1de4c94d44978948ca1321a06e4c7f60c0ef2603095c925a561a64732d0c4618c4f5323aec88149d91acd580f191a2924324c1ad158606b5d81992d0f42512e846d197a2626982d590ec25a29e9829308112b8b0c0b5f534f5d5244a0b14a4d8c3655500a922492ccd258c931851ece291a4869ee9c801a658630db2248f58632893023b4583782a641292d16468ec1da6d341369a4b3100ee044b1a590eb2526b4c1ae6a4684b75a6f2d649586185f49440892ba4a1a89459cd00d843240692451e8d38d0c4e631a48618b21da48473101df2c95c53604c264cc8a56105c291846a34de2fb29618fdd134403da232174d59403d248a58d841a9163624eab24610645f7dc08c264df4651a7923ed66115f72727a26203bc9849c984f1d84c8d5cb0ec)
(br 155
(pk 9 13 0x5a5f4e5d58622f226444c42589a34c073120c30c44316de191b588831144586622f726c304931d53a8836ab05746086ba942ebb22658608622bdc9ac43a89225b1795d8d3d0879b0092198daa5e9cb04c21a8b283bf60764b61c11c9d43cb8b257470c5bc8dd439cc812d073263ce0a6c3d1c812b26b3d0c4b10686b3d13622a0ae86be8eb49d11e423b68c9e8a48fa258f302fb04b24992fac375110811172c76f21a2926bed032c45d40d64f4479045d40d325f726ea221dfac39662ea3acc9f60c481e5a4ecb547919089a612c13c629328c68a49ac3664117500a6984b11751ac1dec811fd83586844f57301165e8a4c1f29c12dda14a4fb434465d4149e9239901a9302191e4c9e88c8816134524b992c12c44d702292cdea2c24992629272cb01d79293a2fa3eb9663728b03e8f472c13a83b5d611e814f1e4cc99a272f27452664c4355298812b89cb04308c435e6c0b0973d109302c2528733260882bac2ea028126218f8c81015aab98527a6bb9b081c9a37a5d3d490cd350e49911c949d1bd359031ac81310f21ade493689a86beb0ea068489fa3fb4106b0a6c43cc089302327a243c939154722ea48491e41624e89a9ee05188a4e4b4c6b0d66a035f40ed24d796e20f47302435961f4c9868c80ec2727eb249cb4966868249aa34e6c985006be8642492124)
(br 85
(pk 9 14 0x4d652b28a3dadb269a609835b76936750221b793d1c3427d81db0bcd283d0da6c162929b9343598b348cea16eb31dac1a13906179218134348c85035d4593106c08a49e8d5d4c11686a3d29476c39262186c1490b3daf18756159820beb0d14e5e622089da238ee9436726ea3b68d6a93272ebe22cee8469c831396d419b222cc98449d56132420dfbb29a4284b09aa1d587640944587321b09b4cba81da6cc4f452b0e57047904a34e44cecbf431187eb3c8594da958630c953d0963282b0e55b40c564961872a13662610fa62cac3551843969b88ebb2115d7648d325d5c4168b361699d536d91fa06bab080c61ac46161c6804d07320a5d7540becb0485b64c141bf430baec8b21cd06fdb100ac10958783324d0e4c6ea3a8ca9a1218c30ba8ec96b3d507580e864594310a4ce0bac2ca9b2921b39292ea9a08549c903998a4baea83a80e844d491987ed08ede086275018650561ca8764b0a1189e8c39509b61188)
(br 75
(pk 9 15 0x2832a4ae2c30dac8ea295879a4cb346219414d1490d8cd0b5f49435871a165160de8b1fa1a651eb0db41b6639a3b756624187509476e2c329586993d459718341bc650526cc46f6d02643495a23b0daed0a0642ec764a7a9b1fabd3ecf5be94825591a29212ca412d764a3b651c9a878e6a34b9b281de4cf6629200c01828af2cc94668283725025715190a24af57fcd0495ebe85d8ef37b4019e8190686dbb6d82e86fad930d81de4fd6018c4076624de580d1906bd149958d03664ba72c593d6682872c30d0190dbd36c0ec9414caa4e06b21e8991de4d5b1641a00c7a9a2c4b526657b311230dbf5fb8513ba15d86806d767692a99c99770afd852cab0d0a0ee6726432e82d1641a3ab0803458b73425595c7058618d86d9364c99be630c64a052e79204b825a4b1367512614c431968ea6698dc4b7f61a08d6c9f63452634b2ea058531644d85afb0a62fd3a928c1fdd1107a21286375c992f343c662188eb9a239c466eab4412d898c28c6e3130e206ba913756a88b1861a4ca4c29c59a6303bfdc299ae23c6608c79a19476b1298b20a0de7a3b4258ef26ca9a7b9985d85225c9164e5c2928e3b29210a71290e3e5c29c764c992465b9c0c0a4990d85388bb1dc29c704c99e8f594be8293e9a2522185d8ec957ad5b28ca06ac92859174343bc9fac646524c063d66503be58)
(br 130
(br 121
(pk 8 14 0x2ba321a921b5c8f20ee161bd76490490d590774ab20b24b65a340d0ec790d0d8451963b49991979228b2ea0c56634251a66add3c69a22dd44a8ca291a12d15b4591e5768a4399a22e4c22888a9ac8ca341b065a66d8221b0d035d6444641b3a92a37a282fc0cddee8164367599491348d0643608b5645993c9491dcc8f5334594605fbd10d03045648b07a22334a08ac32903226a4de9543d1133414a729132127b43d668cbcaa74b50c0b84c83b4d5d92ce592d25d424a8cd4044963c9928ac35d862b25290a9256d244fd46258c311734f5325299b5b19a1837e941e92f04249531119593a86a0c868b32b928a096e30505a3252654221e88872b2c3034223c89a222599b5b05f1a0f4)
(pk 9 13 0x129954561e4a4c1e814cd6d818f3820f70576064d99230f262870419096ba3b45ed0f5e3930bb593d42d14165f68a19345c90f5643b0223b076bb45045791daefb6b6cb19093f1856f34313ec1106822936586c1de4aed8606584797609656c52576353b50c6581b1b530b31a4087a22179be0c3a50d04434249698cc904b5d1da4b35821962292cd09d0c076b34930857f2c459242496cc988ec0c235cd1642d495db18d4081d8ee228b4c91b6232622b30b34d9908b3266b88acc08822721e574760ccf440836430226b93494d0cb5dab6124f23d12436c4ea72c791db081a176c654342d490321adb03ba5612586ae5432c96c34a3ed673245889ae1fa58a94775302d7911476f249046a6f35dcc8092790771de4cab0c258cd3524d18456184d25f0d66124a5a99e8b12a6221a91d284a86c2588bec1903b95c93d4907a22cecf4a5618493512b927a220f4114991725860))
(br 140
(br 65
(pk 8 13 0x5f4768ac39372c995db445dbc84730c7a64cfb0b52634c4328f4944cbcaec2481a2f9686c0d9b630c634bd1b680b5c6923d2505da2ccaa67a12d930f586096922292a4ab21dcc8f5e37907ab326c75b28817132fed88627e8ca0b7af18634a13624e88ec641bb934d9a12a0475eac3604a3b25b0acc7585b1a164b44b0b4812d313963b610053ac258ed9447cdb187b34c198586ffd1862c92845817d9b63360584fb11c12accdd87bda031827b0a4195dfe8592575b083296902c2dd8251db8ccaecd1668c2344641b0d218e2bbcd34c1025ae22ed1476fb01d8)
(pk 9 15 0xe4b2df4b4e4995d9c9cb096225d8251161caa64e5d41a732f30d452ca926644b1e476c20c375950d3491029262fd7587961388c425b0d14774a0622146436248c3f195346326fac3451df6ee8332a622062ea9252db43aeca690a3b1fa1288b0e64e5d41a73229526647625461baca869cc9b242a486c19187e32a68c750771dcab0c9576a30223684bd16985219a68792d1274411d1587dabb02d114b454e5586a3314c92836ccc12f45d618be852618f25a451f44744228e4958556d87823909fb0c12dd702089c6bb72d2744610112d4903786e5a03b952561aeec60f4811e4b48abb0925a990472dd56185d97a1161a2803c8a4a92889c50a40fe87d2d311be0406c111e494451c84bc9beacdd5f618832a59d425598ecc4eae21a8361ae22597583121692391a20aea220ca9b3106596b28fe6688fa214ed92cc3d397aae249751a292eb0edd40c6f42ed94d563d500ef4576ca204c4c315311d11d671e8811751d6b20b524764baa198627d327aa1e73745aa3279a08faa0ee330764a265e4d576c9997a234444249a888723ea8c39350bb793269232c22f2a98))
(pk 9 16 0x2bb2a4ac358b29891a0c604f47ec0b0d62428ea12cb524c7aa0f5f43ae35a6fa30c9a311352796031d43d03b5db2c68e592b0902621949a38d771a3d1f5f60925a4a3b990630240d88d11de4c64e5a4c13d26326eb590379329a1a0c903cb610792d3d116f6fb7d0933449abb064fa3e969efe8451de4c0d065b0e54950a22889e499392511a4b391e855688630a7a491a6e29328e042ae6a98d84b9beb672a22d143d3e6ea9a36cf4364e6b98fd859568b55149228654fa652e6468a366043ae8b4c9b321cd3212c2ca834a138ec834d853272193a9bea2fe8ca1492832eb7b22825077a232eb7bf585f07d7545092b2ea04a924b9507265950fa8a3286bcab0c64d9f1129aaea03146650eb2d7d0e744754d25a490e7a004516327d128fb7d2c4f596be8fa3e9247d2d75b29fa12fb606744a6328284925953456408964a58603b8ee174526647a9a1883212ca902620ccb5d4188c3457d5d8b4813134471768dff168c1402ffa48cf4abfe834f466473095c47d364c4ea25153956198cc5321ccc451ccd82451b2ea60822fa624098969fa096eb7d1c662fd689a23e96e88de1763c9688a4ac2a48c3257e825bac07db234e4b3022fb1c7cb8549d11a20225afaaa03786e5a3ebaf44d101dcab0e051a18c2b5604115f58652189cc24d868d1e4a416a4928fa723c97a4ab0cc68b146930e69310ad918c082d7d3c88a22c328cbb06f7d022435e8))))))))

set_option maxHeartbeats 0 in
private theorem piece12 : ClosedState 218 (0x2000000000000000002000000101080000000000000000000000000, 0x220202fe220000000000000000000000000) :=
(br 85
(br 119
(pk 7 11 0x12501d0936c23d608311149458522482c4b1e91a26f8d8622186da26f543307ddd4d988836d1a630d0622db02262f50aa26cc444545975c685a1e8aa22c21b5d622044a1291125855116149c8c1aac86187411493906988989a8e855aa859459892d9b154741aa626a2206222dd468e82926888)
(br 123
(pk 8 13 0x86c68298a296830b4c3cfa60bb36b759d828652057255d752f61d61b0876b0e96b1299b05d91d005d97514305445d4e28304ba93900baeac0a49274c15d756eb366a4011c4419049439052ea0a098e587320e2c3411c90a2c9cb0d040e4a971b09cee9d536133646c8e8041df4c8d9a63898ec3411a64ed861d4e536626c8020b3b00bd3d5013014ddb0c6b4c25b3638b0d6222cc872eadd0c272d98d6988d9362c9ca0c37733d341fa84d9d42ddd8d74ce98c30a9b018d901015dd5e7330a16d84088c2918281de3413310c2e9828)
(br 127
(pk 9 14 0x4066b4df185f420d1e86333cf4c4051473d310143d31265247211f3d0280a3d1d4e72dca4240cc75741489fb7e178286616e0a02817ae896cd9e6520b7050c76b0d16b0d117230df85e0a1985b8280a05e0a1985b82863050148b91876b0aad7402ac597421829b5d28736136c2214f547d4b179861754dbf694286c4962884dbae088984aa46cd524c23a2a47584134c62a71d480bc66d54907a490c65a0ccf1d0c6c142c8627a30943839b3b6378316ec418fc672092218483d1a97431493505c6cea0b4265d05f689191e63d5067a68110585de1d57513404c3d95d55d0a4098d4c98cb402c1d356d2a7b48626fcfc60bb1ada0a3528d2903939d4ba88ee21b6346c371a9132da5a2c5b470ccf318ce618da30f24c6265b4b40e8dbd217a681ad3664075c634d5b49a549ce1d4d552431531b79835016a7a68d00926586926a330b43406a86c43d11208e2522c9361ad37a7067ac102f4912cd9d89243d4d942393c7833d07f3d508738ccaa1ea8439cb7098a42405e33066290da9b2af6660dc341183629b528baa50ebb26aa91d1770492137c2a919885a11fb429a521cf64c12584db650436a6d0a6cb068426f8d87a3493516952a2e21e2921a54a88962ad0891b88ba1a58b88359ea6df301563421a9fa7ab1a131c1d7c68554d90f536a101524b11363aa48ccd4ba15475741a04ec8a9259c822169d26bc19ea842dc147aed95449198aa720587b1c8da9b217f6c42ab64fd0ff265228e9ba2c856c8c30a0f562a10d62dce59338984490d7da926a1fada7a1eac684a10f4)
(pk 6 10 0x9cc4d0ae5ba234f4666b08a62c1f8c15bbda0b63c687b40169a7a610b4b67bda228313d0067d8f48a16d4c222db8dbb15308a84))))
(br 93
(br 127
(pk 8 13 0x1a93961988e8fb2581e80c1d71409682d6980d811dd4d7493074932d6932eac67985b537488d5d0515c0beecb26ec5ec14b426918169e814149242939c9619688587a5b338d851a325c2ec6b2482048e66684bcc3f9685a2eb6cc85a4ed266d18342ea2d1862057525c5a631246326246d8943285d66db8c26cc3075c505a628634079261ec8c9b1bb3d11d36c9142eb0c92da1551cb1d71126bd89d9acb42d72c7169b349196b96718e15d49b18d19afbe99bb3a616a4c6b4c2584d233103fd8e762c604befa76206f3d11a7a74df7620127afb10312424968d32462d303a131a0783f80959234)
(pk 9 14 0x544660574074382398142489305a175840ea40416c92a10a5f6ba0b2f60b142530298da139aee68cd6a91202cf6242230c448931044fb0e6242da1888be14d03420fe44bf40180f669025a0b42e36edab48e8644c498982230cc4eb0eb0d03d763428574e74374d4be31922296e762a43130d0a40c168405431ea85a107a22c0c16a182d058f468c0e4b89892349d900f45d904ee24f5620f4e2b1114d6320d828c9054908816f09e9648f08b8916777240866bb10262c9527ac38521636a10c3a119010145aaa03414d32a80a390168554045d39f88741c5a6732d1b206942ba2d19343325bb26198c2e8cc6c0e9c82d618880a0318962030aa32ba02d43018d93990b6303c640ca354a1c4c5b5547eccec86d035276403fa74ac316b498b58b491a4ec8d63188a2262aab9803d860c8c31758660c285d41a1c1990b5c60ab13a6b1206030e2d30518244cc96a4b35420f49b46a84b1a12d07a6193b893dcd264b524e22c4b6841ce850a0ea49685896833427a0114a626dcc84c96d08342587ab12da1018e34a668e3075a6e34a529e36d66839d09422d698))
(br 97
(br 127
(pk 8 13 0x10d4981b58b6a6e903b2d0b23a0b4a4967204f4c764308e0fa23e09759a0136d1d71668482193b19e939a74c490c574760b490e3b106355490e95b218aefa0749191e12391240cd247a2680c7455891b46590c241bc6d0903c166bb02411d063814938422359f449174760b410e3b181049618d6044d726e322f361c53443d342583b5213390c5c70204305d6f240bd8411f5374c04c6211ef3a901d811bd2562589524b3cc0b0fe72339881cb1d92d87840b148d40)
(pk 9 15 0x5f4b605c61416258d33946cc4047341bd27f4626180294aa496106b3ba838710580998ba808d48e98b8d362281326c13c05a6004b71b045c9811d310d90a7341d219c5a604f00e6c0eb8ea4c5d5a62d8e291813056985511725120b102ba7a716d4d0b1b8989234d1666480b06f4509b6b048917605c534c41e82bb2205c4c4130f40980ba9114f73117592077cb05a284cb30e329915260522296e24c994c00c096ca9259c85b798298902c283092c11c4b04474b5c407a611c13cc43194291e6d4c4f65824ec84900996938453979c8c1304715df63a626e24412a4e4d6db0c5b6668084d8089bb39225c4c1046210c1792620986626aa823ea6394d32c324166209807161c672f31357f799882a64589aaa02da1cbcc6d30412d3f2d493ec8f047d496d9a26e0a16296d11219136ad9d32d493ec23d35e66b3685b01308a9cd1c93b2b6c27102d80a691e0a66fa62a4e41a91f52206479c9ac2287989e035b8d865a4823d1607b200cec00a682e2067200737d3268450865a27837114278cb13c39076c46f59aea6c82169c64d226bada01c6c0e319975660664d124b40f58d5421aaa680de9b59e0ae80236df6ba082a182a96d6ba0b3a5c100d4db5d4ec61662c76b4d9ab4d3100b1e638fc6a6942d1e25ae59c8f305a92ba7b8de0861b9ca2734c92d64ed544df9a574a324e9b88dfe30a006897d36100b8923391b63ec54db3d80107c91d6c009c9347d9a8))
(br 89
(pk 9 15 0xbee4b0c15d4822898863232d1fa520c415b5b22d148a26cb6829844282bab16408a92ded31ddb9a6c007ba5b183619e208eeec8fd16f34d9074b7da621cb012d8cc1cc965d09622f116c08ecb7444eeec98b68028310a0b075d47518615b2ea2145d411d2d81a1de4c2d8a9b6074b6e38d26c00a9b186144088e48e8cdb40f0f381b0c49f64da621d6da05ac3396936d61825a06c3066d92f6c312679c0c5482b4cb431669362766b611e9166d225a6fd014659acc4f419148d378c03293ade69b0a10a4d628b641d51051da6cd5a36758c3319183d852144989d9327645a550d67583b75c49d31d74a720b42d05512dcee46f50931243b186a3db9200d3af964ba11905014610c9882d828258cc8c14051364105092ba5b3982896e464d8050971234547765a3b030058ebadc5a6091968459306b1175298545945854641c8b43612435163b5501d0644b5906c15469920a3222ea12764117515105ba12cdd31089a622507bab23bb373022d64741773037564c40146432d088e4ec954a9610a765da2d00676c2032492d0e98b880e98809b088b4d563ed8b066d637446a41d88931dd22c44060022393e182cc0301e5488b0832326539d8296800c4686b22f846f6828db12062228d2362416cb5963784c4eef654829860167b98b164ec391265a0a618456b0448f05a865ec16c30089c8)
(br 121
(pk 9 14 0x96e6848286962e3655ec94838d4dd9f441f767092ad77b03d253100c511ac6194ca2134966a22b1bd80a469ad13251020ec0c4c45ac81a3d0b6fa511498c3ee4c34bd8f42ea89882d53250035948e24009623a81164748122726b9d8ac9b4c42c8d3595ec316d0d35906844310bce40067a6b0921544316ded12e4c11065b1035f43a0a025ba469e98c4b68e825092bc1d4d04d35c4832d88621a268aa3acb6206be8298604b760a4580a3882c37d88750259472c305b6538d8836989e9a8020088b0c26b0d9414c44093d388d54dfd128c4618083561a886b134d661b2928074d59495866980cab8308120c7515110508b1da6b241c416eb20476bae596251e98114d123cd4d55cd839469467612535558611a01a6c2802c65550964a04c901982031864086a492eec760711d9ec2962ba234918de7b1a9a0187224c681dae929af1a2a672c495da983d310baeb01aba4ab20a0ec75be96634095255586025f422d26241f4920bab02588b2e492f2c478be8b012f2cd423c5f029019e87a2491e1d7cb5922c7a64d74a42a920ba93022c81df2d949502419022919577764a07d00ba80d09c9ade9291be85911a93930eb1d603933d51028c80519751f43e86a27a482954326ca490501de4d97764a37612025953f3d87b0fa2d8)
(pk 8 11 0x2cb53b2c23222c67962c4256169832810b4c4314de2c8104c17c9b3240662379e8290f69ac31aa9a621a6cb09b9bb26a1345aac0b4c218cb400cc4666a0df621689bd5284a41ecc61d14ec31866a98c7a0065a521ae4e3699b4c1b26b938d83e05a658632d72d8400826d360881a935b08f4cd2d6cb0933308627a33534b4c6d5397b299928351d798c122404033ef061301d007429a6264ea912309ac3d359233583d9ad8542521e9484d89b0c6278e8435534b4094a4e58254b084dab9a335161ca6c1a82d35247464a48494d185362c9f622d2454948b43214924))))))

set_option maxHeartbeats 0 in
private theorem piece13 : ClosedState 218 (0x2000000000000000000000000101080000000000000000000000000, 0x20220202fe220000000000000000000000000) :=
(br 149
(br 89
(pk 9 15 0x2a2c2faf2db0a62cb582cb1fec1d8531d35a1421e4cc980349e4e3410c7d8e85f1a468f369035948cbec030178b5dbec234a601aa6fdf685d8c32d0838161ae80a3f5f774c320587934322605361e494aec4433c74142d014823e96888b90817d8ee4869d0c15248617d41055d718c842b8d7422685d40b0c862ea29684ea6c80b8911a106b11a90a1c4a4ca90fa820a63ba03054baab874f2186ba1b061c288931a1dd0a5310575015c975a102988191cbf4c32a4c5d4270751c8620a09881a99561c8cb4028226b1886d530893d35e68991935906089af163b53024ec9a617435b0c4727173203dcd19088da0cbce4b6808d4c491bc0a8c9891a39618c4618622249186490d632f33205dd1966212793dd314485db2dba72c5f110ec5408849ed60953991e81115413a81ba9852591652635160df321883a2abd03b49a5159902906c1406d9322507ba33b26d310b3b2ba133b2da66ae8e8311d58c1cf34b4b9117931503119dd17219dd1920a2aea926e8c4412482a634b00519064)
(br 121
(br 155
(pk 8 15 0xcc8ea0f4c14490ec86b38babd1b63a8887650f25128307222593581118ac8091d82e68830e48612622358020ec69aca44b6259083621d84a41892aaca4d35801c280929553599a7209477fb41f18f1d89c3310b35331163535d10cc4830329056200be948b253430526b750557d74c28d2554d633cb08611073b246e4c28048cf2c140461a0c64d74059a14aa9ac335a67d053639331a980ec150435825b15d077cb162411f50592aa66822c9c68478ec040246726623b0ef9a0be00cd62a82780c639a4683b0501187fb025c9e68f41de68b141050141da082824c6e4c2829aa0046726aa72d861d664c65660370189e931aa823f6321f46726234)
(br 140
(pk 8 11 0x15d7d256186224928ecf7546199306eab81941bca643586dd206c0d8284ae6141ae1402bac3c928c8478ceec0d8320de08091965251578d18c06163322d03c0a06c25fd8ea644c82b4c012ca4a3b1825b624cde83a4a12864ad8ae5afab12f4437905a5ecc8659ade704b5324a111ba24de8cee86c025c9491d265e444e6e0879249f405c949195243263b1d65648a33c953111906c4a0cac5e465064fa113283b7924a8c51ee8a9a4a8d945d8f25a518440886f493e8)
(pk 9 14 0x9ac246576340664d6d7b3d0636eeb62a97abb5504c14aaaec2c4b49436fda0c5eaaacc1763406cd1d4bd991547494c9314c8c116494c414055289332722a662077721b052e80531a9874d242ea48c80a6ab6c30f382c94d3b6c464c680676de80c2372475188f3823247cc881b1087c25899aaa3202588b2b1028478ca040eacc69684317b9ac10951232ea732f21d39811b7a416924312d79cd0741d8d490e4519c8673556069bc968aa089281d8ca8cc42634cbbc585dbc87546988deaa5200ca8c361d6641be345a327532d1158874a40e94ac843490a329248caa819498bd3c9481d8ec69d4a614652492f524792903259076f2a329092a325c90bb14654c46b6f23902f2c5241bd241904437a4832bb49089cd41e0955c67518b682d5db10e309102e3d27a013312d7d2f5b46d062aa8b174e32d0d97941e09b5ba3b1033204cc474155060218802131906980c94993936809023c97333d23b02008e22a8ec0804e6464dd09554e4a474072aa120124a6353918de04ccab3ea0b3e3319fba581dfee96083cd6080ae275092320b930d8ca20e65b2265646505235745eb6c0ba0c64b3fbed0a40d336c253109ce4f1aa7231bc01422e10440b82a05d6190ec34e05a7388b9018)))
(br 97
(pk 9 15 0x606a47444e4d616f4cd6135530e4d66190602c448c9ade7257424d2f4820c39659aea6055e49254c77112486b1282da9a4a545d4909af343a10920307446a60f21ac6725e575241525575531279613c18e5492722557479016bb632a74e5454c44773cc430a988c8cb3c5a26126e716379c81c87232c54740a82a3a723c8c98f2c0e431a988895242e99630897a5c4046a5e6323088e1a766f582098c3492dc1052f30e8e41ad3584c1fdb6622632cd75ba9864a9bf644e6882c3c99500ec77c9794ade889790d616a4e48535b6180e94e49b4d60860772d492f4f216a49aeb617a32f303a0cdecae4e0a0804aecda36952bb390ba0b79c9358093d72a6b2096b0a85882c26b66b6150dac44988852da1134525ace486aa13486aac11fb2464912624c43c9847635fec1897a12eb5b3590a2bd2b0859a465aef74a8961016d0ca1b4d080e969e6c20bb492d693187212048ba9ad21540d84d4c4a94a52d3181d5531e7525d75a50d2aa048e8a18b20b89313c6abd260b76491568317a82122b4a07456763dc286a13d6823a3f8a90cdd8952915350c83086128239710b41d693905d0483b05d2ced261417ae82620c7ed06125745a6217a134b9a033050483074154195b0928382ba0c40971410b5a4d2aea6c4c10da412bb0895d4d0ea3cae82c21e0826ea0534a722f42d5db48e40eaec552ec)
(pk 9 17 0xca92d8ae8c9ac1446a88d673e69b4f9b0ccd025a619604923aa4836f35e95b16a14a9a06a428d9624c4a531a98812a4f42d51c1a34a9c691214a8a24bd193cc5ecb635446b206a5a60a4443fa880d812ca62074a45dd485134a9594c42dc106b146fb11490cd48518d291760cdeacdd2c3014d603b8d5e8e231e9028b598d48c912921ac64c961869d4a245dfeea512093c66b0d63230cf19ace905f05adb4cc3490c4c9c6d4c05e9fb2b3411a99028d5d51194669246188c09ac28aed763407a22190c4d32ec830c446a7230361d833023b03b810d305a91697461a0e08e4511e335986eb288e9510bb6b19359eaac54b258630c0a46d2e4b54241960624491d5255b0fb19f59afe630e94e9235cf528b3748a31a2b88d5e924193141d292300743334187ed76c30288306c618a31a3b9ec28920ae0782c82a95861e80a1b7ed0252b0c048cfaea428ad7fb0502d518d03a7920574d6327a031860185b630a11283588f451fdb1106d35c8a9d500c28ea7555469b2666838a45500451c9618889d968a40ef13621af26a6c3153618310771235e48c85a2246b618b1bdd496b0c28fe86b177927acbdb0ea4b402c91446b2a45161e4d085a1863282a0b0df792d5369626228c4936c3252b0f24c60b9331a412635cc18a0d9a227b2622235418d2a2d479a0da146fb358532c40bbd9af16bb7d80d61ac519298a498427752d63e9c84d61d8a483586c75fd8358fa634230a6805b9490b17d25a57550c288c425bd9498486f219b2d2694984874300590cd6092293118402f364ac24335acff614424b0c09584c5fb358618ca3eb0bc86500c))))
(br 153
(br 85
(pk 8 15 0x17d1171d49ca6c1d6105342623882d45a48e20a9890614d0a0816aec5d1514bcd0a38d42549c9885e075840eea50966416c26b310543b12694b4c6142ba3187a3a6252150b2622a0b25262074a416a4f0863e10e339a91d2904db08f4c426bad48e94835953a138988e9359fbfb290bdd49522e8ab85240a9c9ac1ad125204416c26ba9147861247ab2751d2905926e9438f84ab61510a4315905bc29222ce175052623bd3a5072d51c29274c114db0b68627a226845098bf43dd5608)
(br 141
(pk 8 14 0x6a6559607f764207f425096ca624ac228cb6fa1d625361aa4a5ac4b020973754621c9ac1d61059b21f5843a631342035bf7347a1f4b474c40e98b8ea69b020474a479bec39074a4c2621e63514654a6073b2b63b9a6185afbbdb0c4a040d0bac1645a3505744d6b226605846606b18b28a9b2c4ca8062096a68147d094d1719aa483ea2e841dc432080b1dce12d35832cd735c0b8744d1224b49736472a136ca34e54688c50266e5423d0795041c9d17e9a20aca3f42d657d942718119b3981089cdcab284bcd047a0f02250ca20e4fe9a2fd99328cd86b20e4be8ca32b84)
(br 93
(pk 9 13 0x15181a1fd75b8d24898325fc4c0d63230ca7923ada612349299ac01ae8bb3919b12d9aea6c3f4647e85342536191a63ba7e9ebcd81e00c1e92a24cd257e8d1e121c498889591126210352cac329bccf18964a3f764e6a50a11d396185a0317b397896992258238de5a7ecec1c87ac3dd90a0eece482e9ae855f192085beb11c24620feabf42eb89856c41abedb30444a0e8704a52d6987eb8d29696b19471e91fb430a389940ef9203651133b4941823968a53586496b28e3298899d96b881d2994ae204b52ca63d389d0bd428694320c83a5263d371804a2c8187afb61a14bd8737b2d1f64b05a1acb5d5247da485d4911262cadacd2d5e8e1495d7507a149e8e175012ca6270ba96b2c1888b2dc12a8a1384c46522cd135f09ec499a122c841c484865411c31241a10820a6289889828)
(pk 9 16 0x3a25aa27a0b25384cd59448359e84f09ec0583a6684f096c058bb02e119753708590908302caba106eb9a014a61211302e2ba3a749ae0381079a123884b9b637d146058da7a012cac17097281710141d5d6525a5102e3d3127efac48ee63405476e23d91b765112451410524a129e4058ec24d54494144d4f494136049d8a26a049353b1499b51810246f650942a0ae4c9a9d841d460465c0b2a2431136049d837c085db8d9502e23b491235149035495191a9672f2208251acbdeed442bc512f7766683b05b28d52544c572376218f292a20bb02ca4941376f2047a89e4926b35816e819502e2248a28920aec09923263b5d6525054f77662fd086718328ca292585d65249655bcd81025b2c51204b6a474a7341984bcd0ba926a6b03ae28328554038984103aaf8a42583aba37a0b6b09c4c9136c26b0c27ae27fb4200b6112d09fab30824d9525272c3b9192054e31c7525d490baf28244c3e96a0a482c03cc4525092c735b006449128329189424594a62189523a62e339b192823928fb79825825d8c394185d988291d415d2254a05a926be122c8904f091602647c271276e2620a5746a06dd35d56c3303a53522392c4488b0a6f75203a53130ac2da9b04d816549cba992528c46f15262e361016c217a4d2185db8ea464359aa48241a83b05a48f4e10))))
(br 157
(pk 9 14 0x3a2a2b3c25a1c78404d43505517c6dac30ab52c5d1df5007d664d0a0e80b3569a689255115863d0762422cab269282092bb1234531492ab0c0a35054b9813f586124d6157240ae98c68e9463f44d1d0581899a622a0c6961d6d10a248aaec2c6988d500b3508a2a0e8a9aa35b400454449eb75063282026ea7108b1d6598ae4c9928ea4cd24b2721d4b3c22963a2d252e64ae10ea7155b4c94384415d19652de6828618e20512494175638b283cb8928e989a0aca323a902ca321c4d5d52430c751161865a530c02ba9c58632b0c12b4c6505415d4c464e71be00445932e8dd31a588518c8c40c8c09988e8888a01045a61026212814692561a6f8fc5e479016258f226dd62426bc6751f4965228d95558654968151f6caaa1945432a2828a98eac63804d8526da09b61d58c3313ec3305228d246a61553102db0aac481574c1d2908a9b31618bb0c21d11606a585a618992c34165054a72959418a88282a3a11c7edc9a634c0322585a74a62c3d22d961dc189e865a90531026c2dd3658444b084d426e98d093611742fd296d004e94a1f18a82a1373b6111212e06a4c436c23f4c244b0e68067e9922a62a306c284c3096a734274a1a6390e912c2458829b933569865b046185254949139aa12d02a28e0596a43b8be2855232a482dd4ea913021458654a04)
(br 121
(br 135
(pk 9 15 0xb89682e24862aee8d462188e30d92844a51106f29964412ace1b5888810d8451115411c882390763af30205963852a827fee048d1b45d9abcb4d7412781205bb191931519fd1bb219e449196c91c72b03036830a0162992b3b649881a8e82cc4ff6d186057d61dae81dae85db8d24370add36653850015ef35e416cf20ec16f23117438d244082ae8e99b950e84787b0b1a25737921c2ba95077d6310582ca282e55241dbc815110eed68d0e32d40c1682c9512dd0f4c4dd1745474948d091a2888a8e45a0ecc55634721930c4939054fd190e329cecb4314900b9500b958924a76dd04981950e8ecc4f583b3106a3a5db8e140761e9682dc22d86a3a0b0ac685d96c40caa34c4708763a6205a22891282cdd5d0581a8e98888762a0bb5535840aa9c2ba0ec3ddd9682c97d4890364a14c954581864818903a3b25350b6ba229eb059042ec764a2d84a49058366a0151d1da2b69885d31070feca8059692a24c5b40d474c425224352d06c0d876228edf5b31502c641c6bb0583625676c906a3a0b1c67241850437a86506074)
(br 130
(pk 9 13 0x564445514655693fd83166873323acc98bfd95309652bd3103a52197c26b8c845458cee8326522f84cab5503b71ba8323a9c245458c822eee4b0c2ac5fc950c4582917f34258e195bdf5c2e6438c1211ecb3d3260b4247192c0c8ed141455566e87bba4ca48293d155d19a2a2f7973292174c9808024a853b90582e2ac31148623b1d0584b14a3a94c27857241326222a0bab1c2290765245c9491b407711156d9c229076bb1c608b0e2646444541d8af2c154a1163844404542194a088ae2d563dbdb0c0e40ed041ce9a222a0a1900e3a384191d828a870802323b151172c458a411151c22214814191da2c5238411155532624622722a9b9eaf4313848b0b6a617c4da98a99a4900cda22e685270f4cf54a5a254f414cc5b40a204c4541e87bbb19950aa2974028332ae59aa2d241c34b2a0a60a62da015193107605310328b45dd03b1172792820)
(pk 9 15 0xc4c0b8b4e6454ba1afade436664b45d2e7a49924772d349012e6f088a54151d1d9890c3963b02234d24e3323acc8d9490f63474110e5d6645945820f8735d4d4c4188e3b23aec8c40c88ba83b15c9a2cca4c5e9b2cd016ba22f75d402aebebb582ac0988b898cc859dd334a634ce1cd75188ea0c8ecc516062eb8b459ebe3cd0711b7a41042494659477fa1c492bdca8151d8eaecef3472dc472d94e200529b8d946a32855d4779601db28418cb0c1746477936505055c54b0bb6525feba47f250c30e232feba4974a9983882c3842a4afa1d88e1c46492ba888ca6261ca871e930e554a102e2651900a22eac31860c8ec540ec5495102e2d30533465192482511751db29a80d8e3c206476ca055f43b00a22ea3b1d05306476ca0764914a13c213993a819651d82dc805894920a0a4760a2a02abbcb050140a772057171b281548c0ec757634e5988e582b285d650817131058d3993f76448ee524ca3234c6998aae3218231b98ee3787601bc66540c8c654028c8ec5726eae91268a1eb328531564d24027b23998d2d2302531713280882ba80e4f5442e64638b0dd18b8e8c918316545833230d30d81d8298ba8eb268a06626ab0dd298e2ea530eb3201102e219094747a1206796bbaa07182b8ba862ea13071810)))
(br 127
(pk 9 14 0xccd4e68e949cba809d28f36d9c812c26c2ad9c4313183946cd46c9cba8c23aea0b0ea1a64dc6cf5d4060e5d624161ac0f5d4b60e5d7d40f556620e46905b0949add44d875491e9a8a42961859ad94838cd6c2491e9484135136d97a85a8b492c92670b0c70d2a484122726523b4db8c0d5c63b1e6196e3022922cb5a6188ade6c0bed6607a1ac1d8ee0b61052da3a6201dc16719021ad975ba9b8cd50216a041d949c622d663ec37dd4a43d0a46a64ca476c23d750e11ab8cb3c901d8ee0b611c6c222c29611eba82d0777505b8491d29662cf2440acd4a1688392c371294a87aea3af0c34c292cdd7847db0cd4036636c8619a6e24084ba96535698cfac751d4c6265b08d988617534d5620432309add469a6d28753105831335f68b1d039753646965491480c14b852432c5f35a2cc4811072594af1aa329847d96c0accd60d686396cb126a20e4b0c204d6b3ad8ab224e1254ca6a194b689204b4b31d864e2735166a6b001b2b4d66035f08a441c9619a614995c232b841de4b0d946123ca402912c247e681d2906b4d2d14af4cd18630cd6414d00a1d2d1946905b0989aca2da59912ea0066b3a89aea7381e98b28d5d4ad94d4ba8a92182910c35ba80c30c61b29d52422cca28cc597a692a908b38c4d17dd5fbaa898b5b29c6329d4d5240ca635238486ea1563ae3350433da9028ea594658952b0c6187d96ea512522d0d6521959614a8aadc619616c2c54a24)
(br 123
(pk 8 12 0x2d2c2caab122a51671cca6cd3045a645b1dc30d44a42a508a9c98b8852ea041b28aa2954194c4751545041ccd08aec88b1d4576471ec81cd17422a364a98a431dda115750ea91a88994da84da508a83afb09b6514899a9698096934ea12c74c91d19a62eadd36d3678cc6150c213106ea36514e50664872ea3091b31f50ea44c08a48ada62dd335d454e319222c76842988332454c60474a118620a0596620ee6230ca13f50222d4ecb0bab74dd188526216989aa733106264b0d44c4e4508a98818b0a89bb423f765b5ba11263bb73368c2ea508c342026cba8419ce84a10c24b8a9293120c2d310c584ca34c89cd50988c915528)
(br 131
(pk 9 14 0x135b0cc8ae2c16a1a6831058229882d6626ccb0a5664d8b30c566a562d3648ed61660b143322a635362f2400e2d2462f86c9186548c8cba9accc64b0e83ec1dcb34d61822b0c7a351484b313d22cf60a6a4247322a735362c4dcd8162a74b838b1b63116662db0db95153faa51f69b07b4a627ea68161168a3acb3101845ea60921888ab365e68c9323f4f59aa20cc6d84d43133539a32d679b53059a483dfd6d8cd458e8642cd8645b2c0c8cc30c4cc8a93622dcfa94ad37e9427edc98ba55c8a925dc9896d342a099150b629055a732188caa19faa2a93d4cb8b35b22259732e222949e91603bd4d17729922822e5517640cc20bef25b64caa6196ca8a8bd50712283bd4d8645b292c11630c8b7148c18d486e95c47a0a8a37d8cbd4a98a82a64a57a8cb2a316fb19898a9cc914652589e7a1424cbec28a2e482d860140acc8e84f1912445bdf2cc3028a33c9b2d5e5891d4d163d036ed1c6266da2c12e452845664f20a0)
(pk 9 14 0x165690515312da2fec55b5fedc30b96d6aa288b2364b22fed26041985d6d72301808226cc454a5fb3d185534914ac2e99ec8c22416ea3d1c87e9496d84f1ee830a2a4e0e8a1293115107822a6a8c223855611a8316d1545164d52a8ab0820cd3116a58764744b65819ea819f5c0c7d82a7d9121331616eb6826cc4551632d93184a4296d1cdda0c7659a20ca4297500a2a63fb186530a115d969b08528622baadd0c212ea5841455d46c84c544dc48194dba8188a89e33032fb1984cf30260d7a68954cb402883051139bb2c218d8400d36310a4c90515311426215232a3087b2224a59632ca50288afb0598b0cdbba0d78b599ba1c69b55b0c6b6d0b3ba0e403b166b02fa09569b09955b5e204daac2f0530c48c3900eab37c6e8535db0c0a3d2f7926b1b43098e2ef638da536003164c5367eee8a1188d20b612de2d363ec6b076a4bdbc87d989eb0cda0e23d188fb2db8d56720e395384d6185fa02df662c33163897b35a6c03862fd0b5966b0))))))))

set_option maxHeartbeats 0 in
private theorem piece14 : ClosedState 218 (0x2000000000000000000000400501200000000000000000000000000, 0xfe080000000000000000000000000) :=
(br 135
(pk 8 17 0x36ad223fd6d00305134f610c84ed9e87b1a084d45dbca2a848dfded3b429ca88dfd4508c298eb4d3da84ed8a51400cf46d4d0f4190d01599564912542a925715427b10b8c1d6abc527e70bec2ef147df0b743cf0dcbadf60e5b4eb592482d8f4b222808e6eb1d65c9b4b2522217636828691bfaeb1a757ba37401818d444115e86b0a8a530ebe12280c3d084c24aa28889d452360286a2889f72af952c42c7b48c61b115649e13d84288fb4f60fee8450f693ba3eda41667ba170c34041a94345066722467a73690e5a4287bab2c53ecf452a2c1ef74f46ea970439844ed19b17bafd26603590399ea2c6d560865459950034991800dd633599334950acc60f054f2cc343049a6a11633599334901b42109689d692fd230)
(pk 9 16 0xfcb0b4bc90d0b1993ab93694801050d2e429b1b848a6d0660d2cc11dd3d8ea05ced598cee83429105ba32c550d231ec50d8da98b9d1665224670d48c82847d2fb05936f143cac8c9d20a1911846b6f941182e6e93a23265a434008c81979dd6d1176ae52d55ae5005763687162a777b4a1e97501cf741a4aea68429751522b8533a2a7b543432917adb11b42b31b65080c3d0a6226dd68273b4a51a9ab5143628d2e40d869d44774dd00c109d77211036e45abc94a2ae4b20915a2961a176d280c00c0d690da548da1265b43a9e80c070e600e84220f5a5669442dd0233250942591111bc23b18453bd39115ca2caf414bace8b33a3ac1035a7173223449dd018fe0108d0881b3a3ac101801a494d4622c469a422fd0f44432a588430d6bafb46449791dada248ccd43c805b470956b306f948a1b419c58de10d119b603436519cadae900353ca0d124350a3d82254ca8926ba219d6801f2b0424108245686a480d7212664d504c11eb8d740043633355e8723d8d101bc81ebce0875391102206a480c0439b93b4e1118e13d3a808e5494101838716366434850d5d1a42d9326ba22480834a6a980c00a02631a449548f602345e4e634469ed8a14391321a9200dacea0061445240d814e3434150a72aa4eb12744d614429ecd4029166a314352ab58ad99113510a22721d64cde8))

set_option maxHeartbeats 0 in
private theorem piece15 : ClosedState 218 (0x2000000000000000000000400101200000000000000000000000000, 0x4fe080000000000000000000000000) :=
(br 91
(br 82
(pk 9 14 0x1c5e1bd4d892ea467a154321a34b941b9306a3b34b97b42aa17126df29e82e9b7ca7a01adb29c8cf406d2a7e94d8b511445a8ccab9429caaf4fd5108bbbf2530d4a601127bb29820ac949ab15653fa03350aa6eca6337580ae5306414a0fe864dd3d891572b22455fe908420a6ab95032ab015ee88037f4f473f9374061983bf249b961a545c3a2053445236c6407e5a21ee887363f9998387e5027a204f48a7caa805cf667f2117e7c464199221b0037bf2326890b729e2aae599822fc873c3f133683061694de15a98852e50c4d7c4bf0f44549a2c658e876937e22a8aa7283449897411ead9bf14583c7e605664b840c062283a0faaca502589232bc40ced35019155eacb604df1e58318978bac1d14445d5ee80c91913bab54981939617e29a01701006ab133f1b5085a6da89b0d6450222eead4c41488b032321510a76a7efc859f94fd96bd1960ec7f14c147f646ab2d8aa2caacb5246aa03b99e26aca6dd1562caaa0fba00c06567e5226b3b0e76a1f34b053f991a6c5ac8ac85aac9881ea8fede974b640cd595640acc4a6864fd5e8c8dd8e976589f3c2b312bd00624149a3c233cb6b1620cf2eec0414bac0abc33332c46204c7f2144e1f919345d620797a2224)
(br 90
(pk 8 13 0xe2daf69ee14e178cb9690f6a1349a605c0d050c9ed0be905c5eca86da1453db8b4cc3846795f2ba01556d20a7b486214b642e95d008992f4a9e514fc829ed3d9a803998a1012f7f4e64d085185a4158b11be617f3001cedc5c2d5b2660395850e2e17f2990e499c8948088129084b30b1f331d34f618c098011c80e1a8280da1815d390a38b3d1667b12232a31f2327b0396934e46f45eccc00b4e446ddec88911a53400d0a8c89d6488c9482190850a880e466396c2ce4431c4d3dfd0f60990c841a6130a67a7ef46ed122523af90264094f68847c8c90d645903299be61eb4a8a6fe8294d17a72354d0bd9107c2610e1310a34c)
(br 78
(br 129
(pk 7 13 0x1b5e1e50d4a6590f6590db080d9cc61064d794a41cc57dd45099caf95bab22a6bb0481232f77e46efc86daa9a90b155d61a45dd98c214d4c5a28741d0d10a6a9a55909646eacf0842ab9183d8231ccc5aaee60bf849589a21ee9ec9198c4602b8eb55a28cd760344d266ab02e0cf75563987491b081d1cc)
(pk 9 15 0x161b5314559458553d90c1ac8819c4a28d419f91667bfc8a50a555143a4ce8406317f22cc23027f2b355031aaacc1b0abf2204c6964626c77230910d14d281b0a717f21196b89529f21daa8f9144355514198cd8899c8845908c8eb313d8dd05f75aac0743014a0eeb114b6190910db106c64148c80eeaac55904659122d9645f10c72808c801198c8148ca2808598aa8a636cd260f6390c4668a8bdd00c8cd177401a73396dc888c454cc24bc88bf23272c1b43e4465c88511b72242245f33316292ab02092f5e41caa84a449119bd0f954c1d5139f91665b2a891591370240acaa63b09988d2424396df88699b722f91ba0334d2204a16959bacb19a490b5e9ec1311449d0a88bd3183e7b284d990b22fc855392290b0ce8be25b08514914c448d44e5155523ba24684842ed557a72be459a280de25b0bb4900c16d1756eb1d61148145215a94d4a18fc876125547450d8acc35310627ca294ca1b11236a530a151b1195df2839a18b311d54218759af08c41da580c5998810a2da4dd2acb55988135313dc8858acd57f407554520cfcacc3e6c464b337465678b1d611733598488c9a8ae02eb135e2cb00231375d631086109bab21ac2c2c9caa98eb61d40c4d8907c460260f81ac8a886422c8d8dba2a6477413311c642fc8b507d34099cc4084cc43c90ff208b223203ba330463565885b2cbd3171844a04f9551d0a2b311ceb102dd08c170e65ec090228a28))
(pk 9 19 0xa69ed5784bd090098c34a846752ba1eae831a91e81cd26047a12729fa7b034a04884449e98e2fe42af44a581072c51a432a50667b8ba13159f9089249882a9c9ac8b2c06ec3f24c90f84248a354f08433c4d71479611a41281125e576074d71469284d646d43cb081c9ad0ccc0fc0c95a8b261a6b20f807cabc501bfcc8ec4007232661ad0cacefc982191254d0933508035509f10e86a3bf35081d815489302127953381b514c230ba5098ace9621c91a972213f13072b30872cc89310f4c4a45b0395589d181f1199eab08370c2dee6f35a8637cde70bc0c60dee6f9bce013a1911076181035a59b0746a2c9ab96a9083d1da96684423c42f55807c4618c5baac7888d070be04f935702167ab35107359103772d84157232e923107c566d84354cf08d5ac80390a7b438ba52aca1d2889311269716d18a2224d418c4dcf9407e45561427a249ecc84ce84f43d3e603c8a67447931722995d8171a499b0792d5660c922c23c86a3b42619168c4efc42fe58a1098f150fcc348e949e2c217b3763024bc585465204d9a70b958ccd4858950cc5cc9234236633350c93291a106942266ab8aa1f121c242984321c660061d83a1235024339106b432282076447280c881ccaef4d5664432fb61995b50663b7ba23034910d46722114a33663335814897bdb06ecb0f1551198cf306256e86a38b18b310aa18e85548a3a0c4875506628466f100c3147c3378902330033180c88128a3a918104525633350280a025b174b60c5e46a7cc19984f1d99a9e431867091841c9cde3c36d8a1248))))
(br 85
(br 139
(pk 7 11 0x1510db128c86293e404520d556524203045168a1d672916228a109d7d30a1b150e46026459885214a8df3ba8b045dd9160237645bc891b5499e554860ac25ba614aaacb0459258f22d5e4a4b24b1b5ca7c8a564976306280f286a3359a2d56000a294814e579b904852148342979e5c16d0227084566395e6da384)
(pk 9 17 0x151010d218289270a488b94b5d606b0a7b47d5611802843851181a98a2c84eb0d80daadba109d610a2c14ab1c70ab30dd0d9f6395244345fc88406de422eee444586e17a43101b1260d86e92818210d6067a7b2c54323018c5519232ac0de2f0da9fa1ebced69618b6823cb4d596c249ee3622c28919880c5ead465c4c84c4f54234e849200d837dbb43acc684fda10447d88b8c15775989e9248a00d83a17687d98de84636286c4ed08564b10870685d246e843acc4f5b400d8311f08fb35d42047821f6228a5887a68b95d6206f249b50dac4295188a48d17e4e35507a9528d3a17e7aa19d07aeb28674249686d7623f68f21ec869a114440fe43623ad3f45709c2709c65888a1b19a14719de0867b2ecc1b1949085d9ca9b0a28c730f2527aa1368439142cb21e87b2b834a276469ada045f90d22c71a1ecb196eb0a19d2132cdd246da38714d4374345cf36d08b8033285211a28b5590b6350c6d8fb23c06866012d4d82d1242435d13db1dd886214178b2220a744f67694a5005d4a53e4440a3d0f566b73a0862c9a272b24385824004342b012b37a219d210d6576e986d0a5648646768468ac66a952958b0374436231c6020365a86cf44710c3ae066a952f4a524675674201362c45fcdc869893408d0acc3d0340d6d42e9705e4042026a0dc2f4f7e40d010f21af7eecd1dd16af93e67515820))
(br 82
(pk 9 17 0xc0b0cc88a247435048ed8fe40a33114a44d440d54a429196528a9306a79154d4121ecd4229a81b829b996d8555ecc8cc788737aaa3c8ac550ace999bd399748913232b99181e98cc88fc8323a666257a33f2b2000e9bfb320a77a4c8bd551e5325514406f3fa113560b941a88a29e8558d9e214a29ebb52b0b4f495044b6063b4ba2c8f46aaa1866447e55a2a948ebcc2d7e4f4068a45535cdc88f32ac4565f6844844d7c51414a2b05ca0200514f5f272ccfb41dbca0333cd8ba630452ece8e501c9e08ba238cb450771e6061a87b35608e135c5d185113b45755808011332a29007260f7461444346143ce89c8cac83794e9024017589045126d9d2db1d6b1a249909adbd1f2b59f202b2ed1763d18b32aa11b98b46880ce85a039d001999f25ddac1ecc803a2ea111a214cce2acdec2ba411850124c2adac89d5bf56add99822c47e59335112550057bf20f7e444b5c9ac811858d9640c803f37a08a24347c94d7a5aba4d13d9dbd85844089a8c555bd0d13bda030083d81a033a3d89d31407b667ca22465a2c4514890935d9e63e4f48acbdd0b53d0348a5accd2c6886e0f4873ca5d0ea56cc9e80401068)
(br 79
(pk 9 15 0x1510198f690d5234ea44303233a9015a61a24933910d2ac1e79645721680ad30da50921155b740695733a9728a934784f58a1aa49ca920354722b925465d6385e470bad26a50a0861422f95e445112a4d4444e856221d0e3a19d166446ec879454c28f230c886cc8077b51f281b65f6821e4ec9900d0564a417fca72a74a472bc88a0a3e66626a4a11154851a6c34141e9e2eac13d9dbca037da522851262ccd688acc1a60a14f280a4cb4c9382350a75187b22c196986c006332353db42276674215a33c1493b40569ccc5b95a486c12449266a31f3db52331488c1486a856618252e50b6a1345461b7214b94f13570829e508acccc0683335266959c2538bdab24e9f23d20c05c5999092bbd8f924e0a660c4db24853dab24244c47740ce6386f146289da1f90b67a2851606d2ba49985349d12440ad30e1c599213a9ef177a18bd986ab6f417e5409ebd089ec0ccd1299ded10a54ca8c86894ce88acf681ec35758505e088b24315888c84783adc8ce085c8c8f91129285d6f426525f6750d5d4090cd4ceac584939850d40d06744a674d445d40887b35ed608249ad68a3037e42b1d79434f16a65794330ad493559bd01b39056a48457b3a3e6a676841585248cede814e8ce88aca4c45908ea768a61ecd4a6ea088843e68414d2744d794264d53b03f91f2628284805789a29911350)
(br 76
(pk 9 16 0xe8e2a8b84a67414ceac8034990803406f382a31244949a8c148f3bb2295a4875a48ab4893a521d5253439790d449819198a95e42cbc8ad59791ba426a0643d35dd9094b288523ccae0881bd95061996984c1a24e0c08e92b2909a6a22534d416de47954a8c00d47da5226d331961b49e5295a95ac98d3a93b5122d9a82129351eb29450c6465b35229ca144331032921558374a528839d1d547910514503616f332106fb418815a61472119814343aa49da4d2d8ed1986598a2bc95215b95e7c401434910d28b74b5a508c07033a9103f109944dd5282832ab04233028f3ca2d952450acf92901f68b7fa9a3f44cc09ede9e573034e4548c9c8f429868120c803a9ed451cc0c34d73fd0f27ac11528b03a58f21e51596a240c3920516f59602199810da50f6474b2a391bb54923314a5566a2a4924892401b2d26d4a4a26a204a21a45948149e9158b2307eab0a9914086bca206a292ed0a6a5244992aa9ed1529224a4c53c20a52611fb41969233351538a320928a2652605461af208883199b32b786a62c868c53518a52b37b3a831731521bba9181ec0de9a85b792e6f2a9018e42b6a41cc086d4891a92a479148035194e04354448ae41251036a28114a44510d9103322206535141ee957da1968ad30b413ed4490a6d5244ac0953730a36acb4908a14da8335a1260429548a349817918a40ca7e2a223b512b8a196a28a3525451b5374f1195580da4a8851490)
(br 73
(pk 8 13 0x101a8d0bae44a43d948c566053312440d494d829fa14feb065454b060424c08f66294ee855888614dc098acc56be43d8131149725eea4a4ba3cc0aac8814ca46a24ca429c12486a7aca705db22408bb526206654949038220684a7632a1d064f9b1a9035660c9530d088fb79c12a4068ed48a66ec66a636d2258dff3d6d98214ed61d829dacdb2a41b0f5f6626eca7f4188fb088538b53d3126459f34232430d10d3d6080cd4e2be4f43cd69a224e8f282862ca899613d39311e46a26d549dbc89b520d79182f220435e7761c94d2449c113a49286c6543369996299e45d045f6b3033f20f5f7626ece464044fb06714d4ad48835e4a90a65249628514939811e4a17598a393c9034253b1418b1a180d39795ed8c2980ca4e8dc824b14)
(br 70
(br 88
(pk 9 16 0x28399293db18921a629a3c28103476a4dd8496e169e40ced6491a2921a3faa8f24087ac52065342c229884815a9e8518154c880dc09e96af22ac898cd2417653293d14433a901b3d05314a9949e84851147293b4f1adaacdf0501415684a40cc0a01c5210d498c8fe402956468bc51fb6342204199acc9239913331e461561ab2d26056a2abc4c4a131103558d899b198943199225ed85e35b0292d659eb154333023e08295b3d0a2d1024f40aaa2a9bf8204b99a4f082ec49e510f047440aa8482a9be1d46742c2cb293c5224cb2ca52228e3aa18927c8a6659482dd4b0a642cd26d4615511bf89762a8d4550929ddfc87986a2d3c92405490a6d406d96c3cb223d8371885ba9ad024599aaa85255090f9a93c90375a4b1449628a229ce409fa2921a628f472793e6078a1e90375e2924496285a093c5767a5a29124bdb0f28b6353c9ca2d92451248a481aaa480a99a496a558c85da48f4513ad2452939983c53fd11fd2605647295413ea6b349629ca58c9308e6a2d153e52486a093e6a4e5da3c97bed64de4a1598223acd42f126e116fc9bb42208da7c982f59854d6667c082ccd5cb156688ff53e52cd2428827f296692394927cb2ea684790a6120fffb51144a93c8c37bb12acd42ccd45279e5123e516d42d58ab5282e0a492091856612aa1ed22550c647caa116c920355691dc99eaa029a514cd43e6a7b68439a1052122660684c4330b614da8335322248530a703512d1a852920a49209146d46a14864)
(pk 8 12 0x1699caaa0e0702067c359a8835558f111966c2037032ec51126169419be732264d744b313a6b221849dc55090cd4840d606154d687c43a510f383e243b2c3c585961020ade526074430f8dee4406d97830f94ca043549d132cf1608a9850c8cc24872926b6350c66d1182552e952aa33318740999eea6101f10650e28a6cdac98a2606a0986aab6309b084491f02489023c84c55b19124ee0bc84e84ad8525aa105b8a522a4553549b1d6d13021bb12604372115ae1c58810d456d11e47b492d812f452149ede983020))
(br 67
(pk 9 15 0xe8b4d2794b262a069400fb714a460ccfc44213d2452a48f4a410a96125027a720a71434d843722f3ca9d4086aa22d69602866b466729163ad4add106a2099e3eb599ac8944323cf28099440fd66aa1235056334cc04c35b141e04b5065d6ab04994d44a5511cbbd84f79065fad676a910cd695a04c65560b3c1bee4479346aa0cc64d41a3391986a3318359a28d64450c2616624a8baed4452b5666562190534518b5253950a18129d8a0c7cac4517580c6ab2033f2f38b592cd14022ac94d44d6d44ac0d687cf4881204a613ecd564ac2bf6743099a50a200fb4a58496933e4499998a21dd3c4a9518d833cda4832cb0ba1b61248491279479e518253433321918550cc862960584b53d10c4cf74e96ebf449ad610d85106c79810db09e2f59446191ad0241aa89424226d84a56155166d4274b6a12d0e409a92a86a331b339c1815516e841a82b5506aaabd60ee879c195031b2ce524258425b9cd084b16952721492c509c89b1c9839dc116982f20acf4666a7908daaa6c1073a521e8433a1593a720ac)
(br 88
(pk 9 14 0x165f69094a2b08c4aa16e2a87742a4b43b021255606c4c20aa30faca51526ab9b05498834643caae0849558100da2aa8a7062a574093cc88a991988493e6a514a41d2ec08294555024790a52449304a6665a7a3cfcaa9022855433959ec216112b5dd284ae94660560ce961014341992419d762a866051266606b61a74aec1a2b46430da86c1a81014335a1b0eb792055b9b042a26a0a0ec0881551023cb0bcf94aaba17794199f2f356dca56c355121a119a6603399033f9a10aac1a649d2d9996cd30c61a64212aa1a8cd24187d633a90243a06c2433a91f2bd84866289f212aa012abe2c206a33c505da4f690cccd1418375a56933305148409ad949d2efcaca40a034c29c14516d0ccc3de138666024f449d28ed4562bc42da19985484b4c2d1e4f472f10f543321d17b61f1eda93c982f2354556c34c251419874d40b7c10d88bc8aaf21d4a684149daba1b99807c2446c249990851c84669358c55c17680b82107da9d2898252791daab4b0d1524e944d149ed1accc1ee0948c529035e70437ca01252c1041b04a694264c64227e0948a9048526090d8ca411ca446e579b0ba4e884d40904ff1ed49291833335124493591818d2424a4149eb1424127b474c1210483dc12918a523cf68f1ed60cccf249124d420cc66084a56ba0f4)
(pk 9 15 0x66596729382630958cd99ae88198d319c08548ae049d09879c1698cc34c660d606874258c69b6634c3446891674460ece840ad541bf213b822dc50aa926b1b206c70456943821d34c670203d9ae0a484c248f44405782f20ccf4c69583c88fd106339a915c493a130925b6313c1ff848402706b4bb09e306c63678343430b184b21491d4b74d89224aa89d249839dc179ad82d29a10c1550992ef40f5e5d6b65464121b3c5c0d2ca82561ab0b443c8ab1b4902b19bc8d47a1b3397904d4834d06a3d6c6605e56c6605e8108524fd85f2b2b64088329a74e439084e6a425a485b3a2a7c39992d244ad1b2664b2568da48fdccd2b46c7df0a043270d16408645d90a49c95268a49cbc8c53cc0b85964303cd0917b454a042432fb6a5844979228f2c2b322c1ab0c881ccac465fb088970cc4312fc10f7361e94620c6a10aac26a331e7069419ae6287e44519c1ae08f3823447f4939351e4c5069e4bda49cbc8f262835e6c43c892f26a052e8723c8aa8a6a56c6a79056f32248ad43954914))))))))))

set_option maxHeartbeats 0 in
private theorem piece16 : ClosedState 218 (0x2000000000000000000002000101200000000000000000000000000, 0x4000fe080000000000000000000000000) :=
(br 118
(br 87
(pk 9 14 0x28ac303b53ad6600675cbda189b4659ce7413f886df13d0f40cc73858db0b29063da14606220a804cb39ee8da1495273dd388759cc39ee85401186a424e485ae7944b0a89d2180754c9dc8a872849bf92217722a7a3a5b5667130409cb93d312e6db92013accf5e20c8b6623a504313d208b32d564e159369e829b9153d09c1b427690b93d1a6e916c5915a981833035d8d0730febb1a1328de151019b5a11ce54e1923ad708e3ad11614ed451e18d5d08d716d80910c3792043e909a1176334270ace34288e3c2fb064a13a9e9ba0057606322a344327a0adc8e1e9e5a5e08cb8690a796848da176b8c609ca330b750f50a0fb11ce6a4c171c98a4291a4eb0f7a46635b46d0a4b91939f291a1b63464e6039a946b88c171c99c632c693ace171b48293d6d285a4550b0e3826d0)
(br 135
(pk 8 14 0x35303ed196282a32dd02a1572014551442a0846dd39ba431918ae7a0bd788a9f6bb1db1a2288a026282c2014541b23022dd69104fb0d10305711d6522b1b0da148a9eee81117b1a5b05428c4661d649c331a449c68a94f6ae636a0c34cd28bd5814b6829698d1d6586823829b40cc3d658ebb616086798e83a32c34218748ded1d65832c45dafb022e221517ba068b60296c6d75854156e802322a7b5d2757a8fdc83ec36f42b6553add2f61435f65b116378153da74028f45d150542c6806a746921c2e34a42f4a4f654dab90e48d396d0f5b4234f5b4741cc2c8592a1a60b8872468a9edeb6ae8e8db96c5c8f616db57252175b5261d0523a0e6f5b50b850525b18b0a190d30dbd39758629dbab149c83939b68eb68e14340f4e7bab907db68)
(br 139
(pk 8 14 0x1a9818a456c5723b04e378053c6e4a1b91f71a450d30189d01456dc90a7d6278b67b8440ce16c5410c52dab90dc1a174819494c8b2347d14a2b48d3c2508da1d005150414fa62324a5262bdb00515b96d0237b5b4a129b90185c94a4c0f7cada19ee85d6d1504102635b4e4698280ad2394452929bcc45a4e347991a2a235b5264b1968209ee6622cc40c19a06235b4f5a617720721d29172522a9328434fd4b27a8f614b94)
(br 143
(pk 8 13 0x2135252859909e2a4ce844c91a737b8a64c29a67121401e550b54af1cabd265a4549cc1452e21d652853a4a404c632132030b1757a4280a3470e6484b30b0291891a72b2e2da0cd08ec3111836de9d30b19118e2520e2db0026359bd3fd04769d23223dd82a7a31664711d87189711de81cda22b8bba047da0f695ce83d6dc5bd06485c50e6c9e9043c5f5d5768b285cca14748c8bd11ee814728033ada5d96c63132da39210da10e750b03423bed3a32c)
(br 147
(pk 9 16 0x404e62b537a1bccc76e4c4696c24bd0dc044dba91f77b13a9149eb3a3b4a46ebd481d4f6af5752b48cf1150d12915f574ba8468adeb686e42d2b5905b02abb32063e9a985f12668674bd6483f957c1a660a67574bb236842a7a264e446f2834ba052747bbd2e83fea6864792377b47b0533a8da111a14dc8a8422a38e16a915332b1fac468adc86e5b0db592261390a6213214d080ceb3a05457752d845cac22e56ea1533285f15e88de506af4ad2a6078b2a10e54bb133904c98ce687a574324f54207f0d3905214d0c69460307afb51842e2cab5486ba07aa32191b7a0e443e90598db53d1cf0c7f8ae230068adee88ba44cbdd1f58b9933031508dbd3d1515cb61a2e837391abd1344a122fa4730721a8b118c510cc5958685614f5029e28472c6430a429bd996d3d12a7350829d08125ece8f6da7a0)
(br 95
(pk 8 13 0x1157582ae4a5461032945b9d5827002b9390020b7a42dcf88b9f501b0e653627aa300a4d90a27feee499bcc3d004749498ee407c91634207f01b91d83b146091468d264c672c9094ec0fe02216c7ab4200827feee40128c011c399396484a360a6e6462c7fb189724c9cb24041480dc9722065329d5d0801054292a06d4214d0bebac2984ae4dd5890ae476b8ac4bd7d8e2b11f664c742216c662eb1337584f590eb09e730d3267a4065618ce42143627dc8d58d58c38b14)
(pk 9 15 0x94ce65222150575136a180b91a2a1aeb0518b7a450db09ed402f7b13b50e239514344e85323a171213ac0a8172c47687a46ec8fa1284bda112ba1e913dc572030e2b91d77240c11750102aeb3a0a0368652ee402f7b72ea0e913f5742027a10eb456d8181d3448d75a2cac34757a247033698c4f0d197a72cb23e8307a1d394e9458515c2780a72808f50a206a7b8e8a2288abd2476a4ae276b4204581acd231ca034e95b320a5160222e2b328471a13ece45c8ac8cc6c969062e9284d32300a1b4b1d4dd450cb4511a1388d373db142ed03684847dd898210c85a4127aba411f05a7b70b03d858723ec24f36917650d88e25e868aa6dc84108d83726e843f5c10239ea6a34a1390fb8d284458ded20650c6a54077207b1a068a8d58a809ea2f6c8d368eb3a993985974286078b2e4312f47423c69eeed72045ed87b1b7201b3d0145dd113d45ecaa34470750169bd0457abb049b74008ae2a726372316b3a129628f443d5c81b113eda5147a9d305716139e83b0e4c63428da239b8606da4e58b0d0730d7d874c84508a87b1a2a23895b9059b5318d392280d8d3481b456919a0670c3938633410d24ca151606b1f488d4e808038b062da8d229eae21177a8ad3030cc8ded88d0d4107bc50934579b49a3690a8d28181a2a1198a218cbe5c52d48d452068a748022b3281ead147b0142d9edef85bd1ab31d54d015d4628c03457b58b7d305b2b41b6ecbdd58aa2c0c3de2875da96a81ab415458180ddaa068d0d17606f4c230)))))))
(br 88
(br 126
(pk 8 14 0x2f29b42332ecccc2304360443728a25d8199021ae46d0130f8f2b2432ceddd0248681991730363610c240acd85fa7eca804b6b0e080a64c9f14acd50118a5cb098aaa2c4ca2f042a5547440d0cce080c60ac24ce0c0d08a92d48a60c0ccb08aac2fd0fac36a3cc3ad4aa8ec0c00181d4814f40ccc6a48a1a0158236b098f28eb0d119d4d522c3adf51a1a230e90d05bc1451ec8d8c6206a27aa92a7b51b550fab381a117562c903636c0916c28a021c0c6953331b5d0aac20291bba3193254ccc6c741d550aa3ac28bb91fb4200a46b6a2f89de4ad547413c7431574f1c9154d5b918ced552e55422b4b4672974)
(br 146
(pk 7 12 0xd0c4cfa2a451eea446f69493a522a674a4ed27404343b71554d3368046723657fa15a8a61698d10d013c8c2db3a275b40427464f434cc2820c745b587a46409f16034641b58554266c2d3e96d13b7318ad3a99591bca274b6520a4e969954699d32b69a0a7413b6833c513a2b8a520a7142ae489d69c1305761e469d49158239274b7fb8a52317ea3f42dfe8)
(pk 9 17 0x1a1c599c1148aa299d01f5867305db1b2bfd01e89d7d0d14808c8d21b7d382a9133e929ed8d12230652c1182faea334130634dfa41205e66767d2254c204cce2e268b1d242f584230ac5962263b5b6fa82227027a62076a444b088234df45474a9409632219186343eba8a9056a71bf46d8e9fa31c5881295515476e4db1231a2a55475842358418f69eb68dac24ba2b2e042ab94ba13fca4688a3b1a63039e50d3618d89b5022b6d130044d6d6165adeaae50cf55147e9551548d7d949eb8905228f465216feb499fb49846a8eb7f8aa976c62a05bc48f1e95d1f6918fb1d3a42a6cc2a28f92149e43d8dd11501e9d46d6101895d0442a468ea2b2c55027c555740668a788cb093c8a3d1bc9266cc5b9e87904aa8d13d8d150dc03406240c603127d234f48a3a8201229346eb0189196523f403121e87a1d1a68b1a3b120483978c6e482465849ca9191a1ec688b122dbea046902803528d890eab92e53716a452a245b681cb6e0b94998c382f2dbca0a5a46d3c637a6667e932b79486ad48db330526a80c49a45b29228295a151528a1d2a91a7bfa228eb68132207429c1899e8451e88ac1266d3c5a90746de9557894b263416c051a6118ba586c49b622c7a85be96d8f4257d2d33bc9d15c1304c1552267be3abc90056487a521a75236fee09488ac989ae62911216ff4a41b705e5741e982d2790eb53aa95d2c330e9417961c178f2802a451aeb00a959aa8b5262d48ed41810)))
(br 85
(pk 9 15 0x17d4551d57683e428c5160f8e8165365eea9da6d310033342148a25221b4c34729cde9b616cb0068b21aab7a230862d6f68421cc91a720934590c241d5098a5ea2e8634c5069c9889d3578a06da98aa10a5ca62d16d16a430a2037a6215396141498b6c290a4d9eeadc82e49b3d22b68e6214f43c86c690d7a39584bd11eb2621c2432d97a721175454b7724881348c67850ed852196c459de0c46d4d868630b230729eb6a74396dbd42d96214f18517a1a93b683d818858c20332537206b369b1ca2b012f3cba210f44e58d345458b91e487236a2911fa23a4a472dc8531be23976a4691bc2dbe23918c483da16d30b36a62d31d09f08b1176389b536849a288ada054c4f538572708094cca6d0a08733220ac04c69c85333a238982399911a7ada63126eba4144ea690a7239ba6c60738a788533243213a6388440d90e45648597a7a054439102af27a00ccc2a685e9ec6eac7423ce828406c0536854d110798d3d0e41a5e9eeac479d4a8458470e4314288fda1a21b7213a2658b684e0858d26de849e60)
(br 97
(br 134
(pk 8 14 0x7f5e537257433174f134c2598b4d920cf04813263534a919b4c318fabdf1061313964f8d2c1d5a64d4daab2460aa88d0981facc40d35d4a4e4a6111522a1306420fa48d89b8865c4e041a7032a5306654e496afa1060260bc90bc3150a418da71b924359e99d12c0ce2839e9e1039e9d189d0e95392435907d0486392b38115082c5acf48541d8393d09bc3a9c91d3839d0a4663eaf4c594e19182e19a369e4f887225aaf88660832689a8381306eaf2258c5baf6f24198a7c9062b39206619f5b4af24c90cc29f2419a5634f065199f2b317920cfc10)
(br 126
(pk 7 9 0x7f70714c252da22c34b30a38118a53c2549e2aa15bc992da034611181225b405e392f202b46c6d291d8a646988121898a52225487b1302730227381149920340624dbe107318ca94d0a4)
(br 142
(pk 8 12 0x2c29a2bcd8085549ac65232404f22e9ec68291b4a604022eaaa4c1904e1a15f1027808817904aa8b57d0d3f1a9a5ac9d29184f92192f28258e340e63478bc873390e47f150016dd1bd29176242a5b02218fa4a57a190520aea4e44405534e6a45264acd4846ce566a464ac839f11ccc90443d6d291d06fe88dfd192682ba37a3a0e77a0f2737e8b20ade55272134e624222d9921ce242a4303915d488857c47370c3ca0567360d3c9794698f844091a630daaba2cb290630b352638970c2a8c60693624a91660445c08)
(pk 9 15 0x536e7a605841717ca63451606e388e81a5d034a615a254a36f46105586a50b2918b522915ac203f590115346062617626116ea522a548c3fab3c10d303b615982a29652dba22a5a61a234c35b9202061c5b6c0875a942c52ad458fd459e262948ac8dfa0e302217f714a784245487adb1a292347af4f0b4d7a2a224d11d5f434fa5c6a474818944fd44580504d8454e28fa21c881a3cd8d84260a70fc5492ef47a1f499f4b4f16a43724740c3e2daf2ba1650431d7260b68dba30e383025488539eeae725122242be2825eab4138b96d2955207f77a796116c540b61af23218430d680c48682341a1cd3a89275b5542aaf4a5b4d86e6a462d48e220ee5b43688d7312172d3c51bae26169982209d32b699cc0b8aa973123846dc15e8f382730856d5556808f5e42ec4982c9b1fe81cf06f4fd5e815bac4d49f49d4edb46eb6de883790db0220c9dddfdc5218555ee2a0c14b04f220ce26d205971268de9e4bd0a51a611b614f6e4c1009737a7a3260804895d3d204f40aae80902409bb3a725e912c2056739d10673e242c794113a73bdc10398d3a99d1e70774eb4317a4690aea738902368b04b96dfd2946de8617513a6efeceb6875688dac3120e4))))
(br 79
(pk 9 16 0x1d1b9113d8528961ad6d0331ae50db1979031d5158ab696c0f6522aea0db12bd0a9e8854882b153daeb696c1741136c6dbd0d1763625e21b8a9e80a9e83df69e864822158d195906eb6f6cede82b394185ecee4cafa405b5d1515a74f4041ce9e47576c688575290469bea7ad2e37b5aa0e915417ade87a8887919e90c20a069750420ee6258adaeb05052286764431862dbd20a028db3a7b6a4bd95875d2c1ccc61784256432e246a98ca43bd123a61776f4b91505c64069eb12bd194de744d0c5e1173aa9d136914ac85050d6d8dd52f8426cc60c4c6c2db12ed788a8b75d070fb4473332ec7aa6a8999aa7ac90290a3ac46da321b97425a245b4510bc2ed1e20a2a7df283d4cdb460c16f4e13d11676ee8db7a2d805153853632c46dafbf5ae97a7ae2489214f162e249a7683b1eb68616d71e2574ed224b9d50eb47e15969a1e8853da565cea885e14d173aa1b7a61747121505709e8bd1926b841a2eb9431c4af4648278bee660c8f1053177a1361b33f110b2e6245584628a9ec2f46766023614dee831bad368513685ed09b42d2c30eeae475eef6af4645c8689b37454b92141434ba7a8)
(br 76
(pk 9 15 0x3a2632b02b27291ada7b1215c944c1cdea0ce50758bc91aa7a39890a8853d9582a056396d8d58db962fe89581bd3d052e3614465c8f3cb726d610954e949b400e7a61b91bada7a3910a46dcea9cc4bc8b65ea0c2d83a5b5d0a9446d8965913bd00a228496ef40f48f79bd17a5e8da627b1281116f4cb890721d3a6f464f422a89961a394ba26ff4a5ccc837e89d390e90a9a214f537f657d20c65712152d9c813331b9831890cfe846257d2337b920dd317f657ba1508ef46768c3c457886bd37446e9bdc91927af4c4af466562a1c8154d811d2f84320b84d94be1023e9e1296117b62423f12e66ac4fe97a23d182d92395dcc2cfe83159cdc4ea82a1ebd2136da8a4b09ecb890637a74b74c513cf1258ed452921ee8629aadb450c7130f45444c316d893de10a9aab9914811db6c2a323ece136ce23e86b2d1623045a29aa1b68a334887312b2113b9c49c491450a4913b475965212be9bdc50b6368737a1e5175577021909865af4315dc086516196e516ced099d213288130e7950260b948b2a5160662c28480a1f6742b390132a391538845315c8)
(br 73
(pk 8 13 0x2dad381e29c4d1790d1f6747e9e57a3ce08527d31206f4530d3c5a9b904f482806c6de850c0d8fe8ec28e90d0eb0481f0c744893b220a8747d9174cea76551530a468721af2cb157a537e610b1a0932c38c0a2e060711da955d531840818ea98cf4a6c6076a4395109b72723a214c19e8ed1da907cc612099f884d853d39bd064883a19d6a9e83a5cea9e98c390e8144d39063769fa9b0a7a1da11723aaa28675130639d6ac2955723a2a4428c8)
(br 70
(pk 9 14 0x3a31b0a7bfa33d3ab6d00a988cc4c18a23f50b90d899c8aa40b0fe8e2cd86d3d15f1a4c44af41ac9873e2cb8901d12e1b88996c3a1a6f272c1e52a9ca550255606e4b603c9cb045602554c5848540846d0fe9eeab241dd576d4aa8541f1984289d30887130630a7ab339031c4ddaf99c834e74e4615984c3b6486648c1dd5d18c62a933f11d33a52226429eb6fede97564959033adeb7a0e6242a33c391a5e064fecac66e93e64bfa41898ceb4ac31447fa3aba4ebc4f5d1ea80521550057e93a5999aa45c9cc4eab08c5308a9883b3a51640c1dd5716586d555d49852c2b30998f1616d295d72c34f24c90da26db717d4f125cc56fb98fd290550c7133dc907b92062dac24badfe3121e8cb1e8b7c4bf465aec485d8903193e7a44c7a1c4e554daf5076a4c52e9e602826548ec0f261432d16c258ff4389e2c2cb25810e8674c22e8243cb0f2975976a408430e583037ea0404aac0ea8e97602b1d04b9d274)
(br 67
(pk 8 13 0x5a7433b931a43fd8750ab13a946a5604f92d19c809d49930a22cc98d999521312b023b58777f7d4c1fa8a9469e79462d48e352e540f4c683a656728b3a6120586342ece9cb1b466f1714493b71810095545f15d0315b79430f8bcae9e6e5096093041d2972b398542c43228db0ab98cde2ea2288a315b461315b4dd78a4646b6a6d154516aa166c2cbf103b731962a98b0a2a3c7f423154853d99f4de895f48caee282e4c5155d51394297294c22cafa564cb3902e7a667e3022567be2bd2043d31c483926641bf43d9587220e74c7da026dd3b7c6141d10e8596192431db0bfa4e9e8e995de9e499dcdeb5712216f460e48737a26683a594bdd17a5d60fe8)
(br 91
(br 106
(pk 8 13 0xb098f8f4e4bb5146d5be24890e491a4f24aa70f25da390b30759682c180a829183b89408da450e5759670c450955488ba3a7c7b50499e4f08da4adb455b92cc60c755445ed048432e86305d52460754197a319cac7204eaa281d6d1fa3336bb439fb413aa3b413aa3472b198fd95aa8c928426138c881377b645ea3547624392284b2452e666d3c4319c8ce85961547596d1891454084505d5094ec6ef68c5054ebb4a1c921ce8d5090e84b551d0d53f475b747aacb7da2c0ed19b066a88ac59d0ebd182f49c245dd2a75423e8a0a1ccede87882ac43a60d14c59cde88a70c74720e9c97a8a347430a910c8ce67e20d51d65a2d54114959c8cd7bba1b51462b68f1ed4ccc1a2877b4218142ddf6739cbb5aa1cbb5aa1cbb5aa05e338910f2b1da70c672b2b61c914)
(pk 9 14 0x16d31611d65aada8a445b50938908eb98a28a291e24bf6ccc77813ca5504f92c77ae8098107a33892244519a4c5d174d13d890aacde81a0e4345459bd6580c7fa7a32bd32c741d115963a4f6242abd115961caa83d2282996230741e8c88acbf104da2b0a4d57c4258cbf10d1633f47497d1a24c5c4ae619674828747588f47ba374628e949e2613c7f42374852238aa89217a4f6677a32231e3722e92b19bd396acc63339612e174bd19198897e98b7a32cb95eea473a13b2b057f08f144bf65611477460a65cac18c659333f7548acb0e81198cff3d62f6852cd13d62f6875d2f46fbbd17a858a801dda6e973d32bbd4186e89020c9e81d6592604e28f249933f181416481a1ede87271354f43ae29183d858c77a0e48a6a9e87506e27e899a0e9652cfdbd6491441e8834768e9d37a7b2b0e42dae899af7f5060839d31d0c88a413375ab7a1aa63b93dbd1427a36d133d028b9bd063dd9dae7221b678b7435220c7b4c6c21d65949c8b64088d54591455268b868b45048236dc899fae2229333909e588c0cb4511f88f604c39789420d3c616661d03ba21fe1422b0b741fd846a98ef4f4a6e4228128a5b075336d81d65aa42d8333d2297a7a0e7c516fb2c98c2847a64d0831f6d0ce87505136dd9653032c66433c442e28eb741d1366a84af61477b615573db0c9a110a3a45290))
(pk 8 13 0xb4d77528af2508ebe843599d1921e5160439dd32c218fb3a4b0577a7210212ab43622544519ad072b21e2cb61a9ed1e794aaa2b18b389012ab02310d17939254aa123a746da39b115431d49f4ed1c95676387527d409527d00fa96131e9f59e4a5e4923014ba18cebd1e48d1e48f23cb0f280a9981302aac262e9055e90d0bd8103fbcb0f2a044a95426041e58794aa62012aa196f28ac10260555c47297afafd893d401ef209390e97b02390f209550cb79c11cf28093139214bd04f79c10bc395de5009316121502c20f209312f4)))))))))))

set_option maxHeartbeats 0 in
private theorem piece17 : ClosedState 218 (0x2000000000000000000010000101200000000000000000000000000, 0x24000fe080000000000000000000000000) :=
(br 97
(pk 9 16 0xb680b09a88aae862b556d30290aeb7743446434520af09f42208b85b63a6b786f462948fa423f8b4314a47d5d03b7b8b0229093617d148533ee2829c68a5f4622c652c2fd902c2d111a718131061dd55e2c3d1c94875291ae88f2498aed41562bb1a86351a68d150ec292e63434b1f48521c71472f2e18dd102534520a6b19491a26846d2316f4a6e45440dc8299cd566a0d51a2ca4ca6e6562a0b194dc848748397915c0f4846acd8c23ccc0a566c670902b3d25a034a61657418c0bec2a68c6861e8acbe8a61638434bd1f4a7f42e604d127684048716a448b14816dca92219390e4c5591094809a6c8f08422d47101050c9b7735a03a53899520a5b0fa62aa5c22994963290a4017595fade8b4ba24563f54d158186a6e41598b2b29dd1633999bd45c9487206e8f0888ad266f507586a4a4130a52629ac6314a6e4b27312ad1408b2fa52aa205a618a73524acb4a439deee83a9494b0bc5484d34810d052b302d1349c2ea0d11a50b0c07d281a3662f49a4e9348738a8118805c24096934913eac8619cc6f16a4d1591f564ff69026dce8899dcb75a21a98b52298931bd11a2b212708480ad87a7d5a4c5a6d286973e2296563d2252b14ba2f2068375a1578b4d0d06c11eccf57b1a27af4c813ec01d36e4762e475f518b5273d3b3010ab02601204d5572a0e40124c3d81313994b2a1f407c468aa4397d593135294ab1d7d46218902b3b331216f11cc0d79548d1e1384e6005f5d565a4347843e8725b03958087d0d58406b7d420702b23e902b23e91b03c21f6063138461354d55862b493604409f4)
(br 91
(br 82
(pk 8 14 0x4c5c6d5e4b2faa98810d9cc3d1f5a22ad201b6a813d15b90d10f415a2b22a1f622c09f6d45ec0ae6fa208ab022ec48b981559cce984f185a685b5512b9d16e26550e23a137a4e5e200ec2354f62638b878a229d33344c146f85419d6215112c50d0d94815d53dc18e2eb0ab293ad741eb0dd674829fd39556a21a21bfa05c04729bd207430f08a5561c784374f5878a93b53ac340e94cbd344044aef462b0c350b39451c4559149d95aaca6f4069043938bb499f284f4b0ed2ac61beb8984e52b6983985801ed9d84e9ce88037a388fac2ab42fb40c35115c50286bc27a175a6fd290c51529fa8331316adb298641bbd2c8fd035ebca533d03eda86ef4451e9c202729a202321e8cde9637a2682af15d63eb0f29d638bad226a1226a553d4d5c50508c713b4)
(br 78
(pk 7 11 0xeee2aa8676aa1142fa6352450636107271d13ea88a5b4df40191112d1308ec1898ec68472aa910c338eab8e04354af0db69c097361ac684508d3697d1d6fa922a722791f45098e45853a5abeea8556113b22130dbb9b0d620c3b5c55919b6c999ea1e58a1a1a6dbc540b8855c8c09cb0820586d4004)
(pk 9 18 0x29b738a0be2958533bfa09302d10dd55d01cc0cefa9aa6886b8567a40273bea003aa9dd103ae3a302256aa35031d0cee2e445218f221a6c330913186b3131c634ce604715506313529c83927687178a7d9109818f22b5244a53929d12661e8296e04005c430fd71459c1b162912234d568584261ac09623a2947604e47d014c51cbeb081d7124439199ab5584eb12343f3207543c942331d10e44488e20a31c1564cd477cd56320461e28f43d26743033b221a1486469d89846dd887d31d531809eaf0891b518a533a030333a6996ad518ad3d5b5028a8aa230031877a72d5056e6276e4a4bd0271a6c202fa0e82a04fb6a910ab1c674040a6a80b4613b7a2d98c391877a7a39f99cc0b6db688b9a53d1c806f404f027adb036cf604542949da19109a05b60a7178a72306318f230f1414b72b1512b00a032b0d0e2959a2527214b2b05bd34cd1c58a881f5391e86a9cce4318e439355a722723c863293064ada6dde9bd39e282d8a8a59d37a0a16c541415634ce418f555474e7465ed09f3d1814dc8ae28e871c0889b0d42050c491b5a1026b182b738a384619c9490b1568585ba188e9027d0e5152201942c2dd0c4970280a6ab4c66c37ba52acc1d28c505285f5876a093020690b914505eb589d84c8a28aa5ed0a5607f46174612e4e6f213409221310bc1d2d2c6189de0ef413732a8b67a7101b773618cf14189ccf54b1c830e178a2eca14ec618f4a44ace584674adda580118635a137736c5003199a86a01048330e586854a6e8ccb11d00319b0cc23c4)))
(br 85
(pk 9 16 0x2039d35b1a45341e8b4e607f30023b515aae55db0df47a84d61f2ae51b0f48db0e545342228d3550d331d0b28720cf5525760d561ae4633d2e61f744c5c455b4249485475004569d911481582ba9ea72274e4a534b2061eace94d2c45194a435274a4e5b796296daf50daa2eb559c80b40424f69698839298da2813a025bc2420721dd508722858551d65d507e441d8625ade835654da10cdb28e40adb4742d3520624c2ed7542ecb4146a85105a5b4c61caa7556fb1aa68b28a837ba1c4540260ffaa6868988a9246acaabe9ad60ca7a8ac9d186ca1840744569d3591092521a7221a6ca1311354c5029a29bea230ac051506b28910569da5859489109b8a329c3a2033b222905632dcd4c116183d290a6743136c61b282ce822196867644352e6741974444c62a4274cb1ce986920ac0fe74141582a1098acaa6e2ab0f514daee4034c45424028a8369a119d3558927a8acb94e82a0a1a78b6a1b1d65088cee2c10d28eb044c5059d3696b2a7ab6ca87301e4a80a1ada12bd16a15045d6b20a96414e8accee2ce42ab54040a80ce8791a22a0a020)
(br 79
(pk 9 16 0x2dba32b1211356505b6538479e5ede102bad32aec0566a9aea331578a34633177063a2a1121c989e9f4e9dd8936c0b64ede8cf2b1da2d9acacba168ed5d41dd0311872aca22633c4c6144d44e97f3b2d30695833e0c7260ce5c556fadc8791f7d6360c3cb8aad913ac0ad56eb4db90756e80e0d4ba3adf674ab189d465ad516298a28e29c35a20653a9aae45ea16b292a32aacdb0fbe1aafd42ac5a951455632953bd94e174b3aea8d506ccc2fe76084d59465064d5ca489e479becd7c42d5e842ab0366a1a92bd516be86203c9dd8d937d0475d055be8db18a09ea68cef6c8ee9e8d51917b221a751eee805b96505333b901129e674a16d286ac305bb97592229244d4b975ac63214842521b6cb72323844a8ad9446b6384651902b7959ad70b08b9610c90b71c0c19898db28835b92d087465a2565a0513439311685a2daec24ea948abaac83c854619c98868332901878a0a2b3a5b958d503594f5650332a1cd032b7d4e6818531f4765a7305a7a38d77522a465059d9588dc845032db21022db1880d45150423082d29d43448f2d693356ea879759521b397143ae467756774276e661041b7a32d080186904ca01716963eba8923cb2ce97e05beafb032c95b4ae10d83e90b840ccc5f6a4d4329ba2a7037dc8ce80b5a9206429deea50b3905b2264e16729205d88b14915697b7929994198ad2a4ce44320c7233a5afa05a0a0cc64140558c4ecceb65a76ce2155ac2d057ad6d341e5ea6acccf21c8ceb46afa0b4199a9692a42c0a5a3861b31ab7d4054eccc40c65b60a97b790cc564ce4436c29c8b2ce8ad0669628c88)
(br 73
(pk 9 17 0x2dac33d4eb2baee65a42d56f33902fe5713bd068b6c1c8749565110a46581dcc1a6caeb9d55ae8ba1a3cce52a81b81d6a8840dfa1cbad0329cac5e98a3a8120431a9b2888543d19457940d0f4e25cb286d5534bd81ba7c60d1fa068729a0e9bb3a03ed3d02ad371432a6861b0dc82fa8f574ce829dce2829247a9ee294bc59d1941432aac38c255a56b14d165159d1d7eae90180f032db037a6490a2923caf5245ca89eacb3a5a00c443ee28e95dceb741181f3a4e93af22d103328d375c8b2f280c551aea87de5a10b9c53d595444939029fec8b29ea1981103a9a8c092b8a44e84e50ff95c50e8a38a0ce272206d94e572e041c942c581194661b031d4e44342d81050330258ca138c0a4848f28f219816296355b5c0902f50fd65ad91081b2c898b5a249d4a232c890c1912401cedcb28d5b913af2bd5d815b2828c4bd81390a292354)
(br 67
(pk 9 15 0xb6b0e5714e24e9cc2c4585b896c5cc1d32cacb6e6ab06a38c2ca58e579d16508aca330a63296e283e94869b0a8aad146a6ed680daeb283ad56faa232e28a5b2a88fa32a8851456292b022e406caaa9a18556e93154426aab28e43ab22742b19554390569aeaca1946400fb439e16148c301e8a4f28f49d394ad9454395943094944140d8cd5a1d68b1b1985ddeea5caca13f652129092ba628f465a91658a49a912b2d656286ae565508b1be82129a11452a14888a295a9c503994e74a4a22a2372a452e6ed3c6420ab5274e43a4a9a33aab254210562a744d13e74293d73a2758544ba0a1d6a2952e86d94328a21c8d375a8aac0652a0809b28cf68223eaa89506c669265353c98a2eb2e28fa61a914aca7d314898cd94d55a24d68653510b2ad73488c21b91e565114ad72b28519156813b57506444a58aa289cc886aed4912b0342c5388e4a9c503389d6b286a06f26ca6a0b66a39122c54094a7200edd910039da53d37657da768ab02b05756509d6585a561c8)
(br 61
(pk 8 14 0x25339e2a4996547d1f52784452b4cada1b7f5f5143aca4bdb6c95de8bdf6bc81fca492169a2daca1bbded1e5d61d8a9849fb590907632147758760ecc529dd07a12290e5e794bd0a401ce9e8c3492911394e5651ab729232b6cf489bac13a72c5291aa92ca4ab2de80ace434ea60ae2c537524fa58d49247eb0db4dda10eb492d61b2854be8fa06d9586626e95249a4803d677722076ca07f4fd6423711b605f13025da5edbfb108dc404bb45908dc4b10e6fa1ba9dd11403c76ca491d612ca462b2fa836948eb0ddec9627e5a1987fa4c499e65ef76520b43300f290a4)
(br 121
(br 88
(pk 8 13 0x23fb0d242573aa4ace56d7913a5a276e4e4a53d1b7b46adccac0fe4c1e926962a9a86d3165550aacac5003e74d6e5943c968525bfa0c349791486672f68d5b94932aa8481e926964a8245ed86c293ba52791ca54d25e452d50442aed024da6a796512b354d09d353c9ab7292556509049f1d2c1e956961b4c4f4caaa6a0aaca9a0a9b2b0fc535731242f4d09d6adc844311521e1218a932902a4806a4bc85949d530ca4127d406d86921232b147a522e7553a65551bb2b650fda8f73aa9d65062da7a3292430d24d4bb62b2354ed16f145cf49c96b0c5b5955432a489227695bbda356e5243d328da62ca2a0)
(pk 9 14 0xb6988fecaaa6a4a8566a7907a3979dd30cbd17ba99e99654445535073020d3667edd7651536c641e8e6c4550f4cba315075cf4ca2a1cee8a21e9945454d9554d4110f472f23f6ebb2aa9a85b1507a39790ca2a110f465153add31107a397909a3f8ad578a6a2a0ea6be31e4e91873a2a9a908124eccc5ec57726be23c8abc51841b25c57df430e76f42a9ace80acd584791873ba37685535650fdb0c7f9d274bdeab2933e93a6f40fe3b020d196f432f4f89aaa583a6a0f6742b196f6c39d355da0fe3a999741d1c674a40fea989e5214803e75e4537a5a7217a0acb4d419c098b283ab29a86aa4bc8a4333286865b911061ca925e42f6635315b55245430e547edd7159aa63492540adaa92134569d24b0fc7ea0c1feee7549d3c753794881b79489ab220560ac31a98ad94d5495d0c39524bc87edd7490d0aea81582b056d549151d88909a2b3527492c3f1fa972183fdb0d25da2dce8b91d1e30da4bc8a9a4bc9dab9bc8d50560ac))
(pk 7 10 0x5a6da6aa20aad35479810244d7991e52043555098a9ab020662b2480955d535425d4925aa54803511981a1279356d69209026441985509872333b557220039d292e8dbca522e414dd454ac36cebecd5e70b029aac0a772dd450fb799d0a4b94ebc8)))))))))

set_option maxHeartbeats 0 in
private theorem piece18 : ClosedState 218 (0x2000000000000000000080000101200000000000000000000000000, 0x124000fe080000000000000000000000000) :=
(br 97
(br 82
(pk 8 13 0x14d8086845135b9b01d49868a4fa04d8c29b194cb1182930d5ceb43cd68cc04f486ab6c606a259e3932902f354d0a5745685218dabe8ec3ea250222f235036e56b245f66af21e4489a81a35375575a02d3088c5291a899f4d680c4852f16aa1a458d10475a3a6575a56b14a4069162ac14562362c0d2e6b7240444d43cf8bcc870350d42bc5b86204541a148886a8bc9013441a6e2ad1c5664ccb9e981ad79035e5c248bc8ad0125ccc540ecf3c90f392315c252eb72405d479034c529003a6c0b88555a568085262f2670fd440e2d662b40616f31162ccc50a8ea2b4d05257d31244d6826829d3826080b2b408835a38c08)
(pk 9 17 0x19dfda181291834a52d1134735cba41d4db92567312b5183988d295603920d25234ea48474261d65685816e76bd94875790eb6a522cd6b4c04629489da6d4886e5802269ed22b9007b3c1147a9244c9007438b46948b9e969045646ef4b161a71b933300e086a40400d48a50514383021af38b387a408b4c9159fe8149f6d5c2ea03469c0e498888391f72644558d91244236ea3abe8ec306e5378bb993606b4116aa5200e137c73604c6eb4c86958a3acafa5ea2440485ecc26cf621b18d4136ea7b0d08813d35a8b55010d8c459fb8b81ad598ad458458ae041981193f4a6301867934f6014343a4064bc08cc1a034dd694144d0504c95f482629414f199a080a10c08d5c24ad35c42684c3aa684d54d2294147e84626dd536b6e71604954c5a9112a86a431107d690ec04c0eb4552e6b716084aa0ace6d2fa120d431f13c4d446ee4c5fa8b042110c58b01acfc57415445fe81598c09a8883f1e7c5460fb220902634fc4d6b6e4911e604660e404121d40567d41cbe8cc0eb4821011c802b35a0cead0e5e4238754d353d78b88541300564218cc139d83cf8d68690e74a33828d988c78ecd54738b12b894ec3f60695e5342ac9ab318a6a9a3c4d4330234da58981069a52acf1528d2fa1a8aa73633106ab411e06340ffc31a1e26b5a910975249952139decc2c612338093103b1a21a90d26498c0f89a8b6e2ad8121f5724cee787e2b2bd8c7234e9f1595ec399e2b31c4dda5be62ac268b1c5e3f3d10719110419a684dfa6ce9746003fce45735a3674a91039ad4120645640d7c776998024275592b4213ac2c12c))
(br 91
(pk 9 15 0x6768586fa513d88104cfb23ca173fa7a1d291a269e2a04764431415a4375a78a7db50030094a0ad3205a61860bd2d3858d23498adae2abe503a414057438b6c0804ce2db020da9bc5b5007b44501f699262188a25cc0b4f5475c5237485d0d0e83100e243b18aab69a28d5e10ab0dd7d203df509c30d8b014ddc569da9d634bb45b15057d428e8f28d454068d31878bfad314c711534cfb00ad351150041a34a287db5316981a66302e23b55fac014762307db51d014050d1d20baa0341133012892b19d040ce40c898aeb4507181204eb09f8128f2881fd147945ce8ea98c0a481ae11480395f4aa92448caf490c6004491878bea2baa0542924607547431e48e52300baa315021a0b230c41d9886ee89a78b6a191f646d4b5591d0aa3a19e8fd40663218a7db5188685120644c4d564c91deac6aa4c24769ab42a51d24cb615605067420681a0a134a2c41d315a8175695d25b01882a9462f482eaf085415633ca4200a3ec8daac9caa22d565a43a6a08405d50942c551d091caa9154742439a106213ca4ace5144268a8595648eac02eaa28086a2a86866068)
(br 85
(pk 8 13 0xe8a88af2facb60d73623c627af360d51663eb5ac052a8ca1b052a872a2c84367afd54a2c4cd88f2e415943444f54594a458533b7ad270118639516021b5ea04cc754292ab4c740620adacaab07b159226987b04b4c1580ac36d6993b9d858f5a4fcad3034f946a0add53594528469a01369fab28dd2aa68551878b6baa02f2b842a353d5346a0782894ce924147a01514b73a79bac0d454eb19431650a87d6de565033e565091967b07b451a881da9ca1aca0f64519417943462291da284e88dcfa8ab8d81d9486d0cdd4d705b137ca62da450a43d8226213602a8f29147de56598835b50861ab53849135b5003ca6a98b6a3ef2b696ada6a4890d57541a8e8858cb9b55f581aa2ce121809b2aa88897727284934b90aa6ab2142aab3753f544d50)
(br 82
(pk 9 15 0x40457a313eaad105a6ed134c7b4221a7ea3c4c4ebb989107a7142e4820cf4642f467213ad3c999b8a464ed862086a8255d6ccc1c40a30c45da05558b9768d30182a0e08c556a0cac1171464adb9208c802ccc30cf792226235444d41a9ca0341ed32479ad3b5e28207b31112461e74796b40a6982bf179ae8891cb0469844061a7033abdecc02c8a2bc4c415bca02f28ca30e74d556d316c078834bad067216e2f50526581a288a40d141ecd7240f3d13bd52acc468c27316e8fbf10c55614c45fa012cbaac92eb94f1e50ca72a2c0ca6698cb0d4774419f8a08f18182932e887d5695634cd7455474a75a1d89e66cc1b3678ab49d1d0502b1d893c4c482608660ea08bda8d6fa88155310edc8312b754b34142c1968aa35bea19062599e2aaa20af96304563300fce8ba2896d2b0662b95804aac098ae7a516912d8770558152b1f4c4d56882bd52e881a2a88cae5116f6a228ab47d5cdec189a8eaa8de8bcd8fe5105f2040afc5341ec54788ad47942a87aa25b204220260554743e954342e407d2aa1257cac12c6a530fdd52680e156060bc14cd4770208b942f954095509bfbe9553501a3512cfd0d64ce9550d62474c495674e21ba03297486b3af50c8ec1d4a66a0a09a3541fd0)
(br 79
(pk 8 11 0xc8e882b4c51698e5050195a0341f50018820bc256853453860a1a5080af5649a20bcad3351241123cf6522d9a885b460683a925234c2b4e81b931534c0a426b911062f2a2e5b90a3ca11353d80ac79ad51b5772ab37404f940acd472d30d31a60afa1b53d31c262f291461869d23ca8826eb394c41884bd55254be92c00f94159ab74ad0144594f6ea4ea2ae428aace503527558250854b639715c3074762a05343ca0c5e4fa651e6b546dd07bdd31801f28)
(br 76
(pk 9 14 0xc0da6c3d105144147882d491419a67727cc0709832c3723ba2fd6851409caad147d6451ac8fa804dd6b4f5faf483f458559eafb0f29d1d44f19cac0509b44547ada8133465604d35d752792f6f5d48958330dcac3aea402bafa6a4246742b5116a7975866e50c301a4eedcd152b172750479415b9f2a28ed4e84d9ded16ca929053299d051a33a288289d2902b359113af2345e796e4b6d399809244d327596e44093a159ac8a8b8419849296180baa6a5d0351a6cb7981a1b7631144919d0acd604435104505033a91922c15848c916124d6b4d5133b535dd06b7b2d86412c45350d47961bc79409f28910906693aa121a82b091a899da9a98835f130c1a91451dcbca880975791eb2b9d00ca414b54492f6f20b72459d0eb0a415163610bd4450668aca5112774ebaa13305a908aca1a8935a0d6e9498a08a2948fd793b675bb520f4)
(br 73
(pk 6 10 0x5867b05354da74a915395f418bef28dd35284b979ad9d04429490159674b79207a82ce8680375f58025d7a4620501814e75ba491f73a4e93b2205356e557a7040)
(br 106
(br 67
(pk 9 15 0x10dc8cee0d14e191415a2e086a9b821e604395e552654515aab7227848b7f8848cbf51e24b1ba5aa2812a9045159b81027a2a8f4c42ea495d48a91a99461e882f280c0cf285105166f21d74554d4794e8566b22013ad55351fe5aa6875b96c4b516633a1154f3b54896a56a44eb651e21faad2a88e2ab748335ae5451720aee54a41558a924a28f5f4c88af366a00a03528335a3ace1aad54334cde450acc2ac27922a94aa2d1790e975829248a48ab5ca050474a099c3558caa8eb28646aa01355865faf45166a7916562ca144d6b404f466aaa307ebd22cd627adc9620a06742cab50bb222aad4cbd204674d5642587dc8a8ab45ab14b27ee8bc9553a28c8bd459c8ad455386ab09b45162854b0e7c184f7404cd4ab146863061335144d68606aab09942aa0e5f5cbd1192e2a1550)
(pk 9 14 0x2cb018ce26a604e9296a60449d5ad1cae909013e8cc7a7d70232681377d405e05f420255757a41d182aaf3021a092f23c9db520e8c678aaa28484e7632182f20e8d4354d719102368c661e606c668f2813096e21205ea92b60ade60516244d507b4315c8199a839492a4c43cc8e0aa8560a102d1050aa6b5b0cfa4049c866711233ac12880b3ad54916a33351585497bf155354d710990ef981505193330463a68c2613aadd26cd2b014048ebeac491cdbb61e66702913b783020ac08549949643079e591056b36cc332a7b604c92049145066030ac052d84835006c3790506693aa016678260821d984c89543519b0428f22550d0939422a90abaa4881667d20ebb319848a86a60b242df54631b0342582067ca55236ba0930431a5be849623ecd6047d58d48e9aac038139fb22125a86466386aba10ab52a883430de6e4059d0426aaa93653063a0662b0516ab90255754a909752494e87513de41413154d6b40cc56147199a9e4122a84cd4c9017543c8d467aa04813aa2a1faaa199c355bca44aa122e5e41ceab0994a2adc5425cfa813fc555e5443519ec626813921e79644158d4159ac88cea203c82a4455351d750721d609226a2b00b3a1a807f8aabc826c6b232815bc8d449051e401b0de421910281bd984812ed024f23c829226a029a824553c554d4c7b9074095902b7912414790909ac379029b375791a842ab1e60416eeaaa10aaa44d43c869164886a30f06b22c9b3093cae8e9c1374))
(pk 7 10 0x74586937303292f65201e52069ba42f50221502edd276e7f707820d4dd3cecef61ab7293d21a15484103290511394510511033c1e5452b48d9a85d0dd6b944b0bd948288a88e52584b1e54444b90503349dd3aea8e535c106a0296d44b96502905c1450790cd25ca0296cd412608)))))))))

set_option maxHeartbeats 0 in
private theorem piece19 : ClosedState 218 (0x2000000000000000000400000101200000000000000000000000000, 0x924000fe080000000000000000000000000) :=
(br 97
(pk 9 15 0x6d685f6a6d342ac8f61ec125a08171792cd4d967258fc42d08b65feb6863091531d07222034e6a6221cde4b20f42694951c70a164f6a6220e6a612614a6458d31b47d7145a48b353e981d10c498534cb48446c84752d0b353e9b76348503669054098f535d5a41343450b0ec56726a41ecb42c9ec63aef840f7c238d92530d381c97131848110c98f2225e48872e31307dc991e1024765a0aa1209b0392b3111c439711c47dc92a9c218f263702b32c8fab23e702b30398dbe6236fb923d90264ded74205c5b474a46f55012532c9160e534232d32c89ae82d80f1a67263092d23495968d626367e3a203b9264bc8158ed48726309a7222e335548490d1542be2d10aac959a481cd93e37b688069cb4c465b3d6349196cf5b246d1188913918aa0acc612db2d83d5233d0f593c307ada325b2e5f604828a80ad0b9239869e4c6f2c21727c5549588dae43d7d88b8ef5525b0916d355e91e0566a791cd484d0a8e3190b223537181b345b42b268e36dbd0577a166391b4743788e220882242a69c824b4f2646220e4b44288becb3eb2a62cb8c088226b0a3c9a2d32ab68699a9e30a137624921e12d004da6fa92710110aa4217a8923eb88a88439f589139a91539800afa92711501548153d8e3211a22a02da5e926921a832708)
(br 121
(pk 9 17 0x1810d11d4da78d11b0ab236e761a692f22ab8d8b003490561ec6b68c90a9bfa1b633092150152454645b1b6328a64991ab2248e85911c6c2a4b8c1a7eb6580f3167232dc60e62b3903d6d8d0491b0a9a3a71800d2a22d2634cb0e63474658491cbe87169a4ea8aa3a6a09298650da3794d54216d81d151965446ea8a86524428a866a6093aa6afe9e432ca8cad60ac77d62ec552d0efac27b6834de48b351aa3a125a63baa421761d90a8d1cc421d8db1a429b6031cc898a809f68ad957632124340d1a69236ce4268ad95a402237201a15236e4551a693aa33398f21a16c2a3c86916348caaa6be372026c4197912c0ac6642002fae11aa7349790ce344216c84469cb6c0ad94650c71a1afa3900292248033b1263400e8c673314b33390670461cd9576249f43946c4151656d950926d195b5aa06a484802fa7187549d56980129842a4f2c8dc638bd4153d9a871a469a1c454d5c646f2b8c395a674c04440f63455b6961ec1ac8c562a056da054324685451656d35957115597ea1a43a0cf28092a0a8ee2e52432aa1ae8b2c55608525546a1aaa8f515b480455350b2bb248e8388ab4d24899b79472aada634c558087a1eac8adec68ba246da6a2a0560243c245869354d1226ac4c56440db1a2a3a0d4569a1222b0928be591809eaaa0d6462bf106a8aac80ac6c88e169be8ab1a16805656d155509032ab13e181a888121adb0b901b0ca362cc9027543412436e4df0c8122ad330c1ec560575425c61ec04a5d408b07a526d00435f4f614ea8aba81c457540a9eca4443a0298)
(br 118
(pk 9 14 0x1b521653e8a429c6a6ceb0a536235f4e6853422b6866c185185a17582a720f4540a81b7d42994a9be9ec65950a51435196fa291a807be9947d1480a22cadb2a157908ad201054a155a262a0caeb45036e725a4018e86d34804518a24343230eb458d2d8d2920f692a191811484540d694591a1cc493d98cea16ca13dc6f24eb0e300434f68d108a9144859525765a198225490b5202e308a52719ab2c255c66a0d5a43ef0a48e355b881d71b0a928ae3198bd151c245ed1cc3e9147b73230694549853506a7a0f66b0a923d17a49126e61414b8c356d0a33da49ac6c50c2838ca684ab05208c2b8aac36697182ccf74a22b4becf407b1ea2b4826c54b21a525423d851488d7d0a8a31f684f70ad275aa616bac59a68450d690062cc68ccc71c404f631a2346d6ea365090b8b6d232461904515a404657d449b90185c90835a794017e8215981ad2da008)
(pk 9 16 0x302427365a48ccd4999523238d4cdf06511b8c221c6a493246923a3188c1d31a3a5b1fd1618d7f65822c19828120a11b2c340bb0511b8811b8dac919f6720741d458145bab05a63019542a60a925a19942030b445e8d963a3503a5ed56196232d6538808dc414e37f5d37b0297b057100d0507692a11d075c61c48dfd118eb88926586835914503182eade824b60231da99f7c30d1c355133c93b41db517ba982c88237d491a771b88711c3f59a814349996c1dd9ea802f08239987766da0f586876b2046fa2d8683ec34864888d14036518681a1d8ca2882c8d094271215c4e6cbe50d808ab0566a1a81b8083565b48920ea49971a3ed2c71c6bac046cbb519250e4e2cd5a42ce34164e7d63402eb1c38d3acd4115c71ab375806c5d8fb45718f57591f1a08a3ec8c6f2ad415b4b2de81b59794aa691c7946a5eb4855211d65019ac9c8e9762cd16284ca42bb1d6234213ad46f11a5f65916afb1a932bd51d03969bd1d77ab1863284cb1a524aada3baa8d80ad942ec925512c65492147da1918d0d728098d1d8cf485b298b109c66014299a45dacc6aa409c8d0152484b600436a47154812530aacad20669243625a2c625a4196a486c403552730435273056b21a5242b1d63284c8555a4d45d8c8376206419d8aec1135092bb3998c2a4e61a444d40db93880175a2822a91d60d085c6c5760078b19088c9045141975a8c014))))

set_option maxHeartbeats 0 in
private theorem piece20 : ClosedState 218 (0x2000000000000000000000000101200000000000000000000000000, 0x4924000fe080000000000000000000000000) :=
(br 145
(br 97
(pk 7 13 0xb0c456a520a6908662d48686af314c492d384b40401527563880b4820687f6541a74ca9a8338980d29436a4713a435c5b635c3798bfa1c654a637809d48c595168de130098abfd1cdc47127d2a16a1328716a72634468c5e9a90d1685afabb14c70f2d1a15753fa39e480bcc0e1549cc3e82f4b8924a50)
(br 91
(pk 8 12 0x169c0fe8eda8b68b12a74ca9ad083a090cc1d2d98d540a6a8ffcb346cb06a22c0a2edcb0d15305a15288b31d29c4f1ca9424e92a5d8ec5abea48e69428c2b8f8c0f14218a0bca45d5509523a37617b474cb64808e15c4540a30ae28b27c71834a106a2809aa8e9a88a2180a3ed487d050d0ddedc58511836f4808077213a0314b0bfa11c089d29fd085fdc5e111868388234d05388a98a2ac1ff69c4713a4049a7a1aa5236aadd38a3f4)
(br 118
(pk 8 14 0x6d545a7a6520ae231769bbac9f6507589522aedf41a9947d3db4a064e94b49c80d6a8654d9eda757ea7501eca101c8c144164742533ac4934bee541c43542eb71808c370656085a90191d0bc434c453565889a4690a5a473005f5a5da4a89529695d8443986ae31103d9ab480422168e26ad2010a5a704052faeb7eb740cb2bac1aaadc71418a0b5203c25a60c55ca72857151031ce55aa12754d4b42d228030d0f645168fb3ad334eac0a9ca9d216a407945a4a8fbc33add1153a4ee880469065b5427ab6b2b8f8ce6044543eb94e1ddb59631c594047d0dc1065195c5141f41524b7ab75151e374845a900ce9e71b0531c6a4070601a0352730f62a432d09480e6619a083d444da124d455a620864e501853aac129e2609d01068)
(br 121
(pk 8 12 0x34a0a93aa5234c061a60209810d252205a70a00dfb0a428a2cae571249c204ce62313404520abc569808c81242b680f686a290e73a950109a0adb4d407744d0732e4a4aa368073362c40b2b4cb46a0a2cb721e9ac2803ba3940404ee4ca3a5a6920baa6ad21d1331a8655509dc9026a1b6741ab8c0aa8e92ada0015102605541b6e544d7f421607f71428814dd9d3d14400ee754156234a69fa028029aeb720a02b136e7c6750510aa2051e251356e52f0522e149d291a8ea3a829fa6990b02e2d3317f4289a98a533a0ead3054900a921502602c0b8b1449205c554389da1feee2aa8870a1456442e2fef09ea40b8ce8209bb8a438504f10aa281710a45ca2dd442cefec085535c506a0ac1413014)
(pk 9 17 0x101919d65a11f4051461795c5964bd16284a97192a6a1ab8aac014265ba1267d2034e236beee83e82d4f08682b85bc2920d0344706a929d18ae2195b5d6169520bc25ae510bba45ca8168d2caaa6a234227487a3023098915ad09f776941b54489aac3ea496a4c2aa4c6a4e8d493708938bc33be5028d0c2826aa1c616540982ed24175604b48a3e80319944453982d58c08a96555b18150ba420684e23a0a1687d42a288a04b2aa84ef6e93547684057aa20654aacb065219160416e2839a89ab8cab9465114812da94e8d41db5429cb451ad4813c343e84c96b5029680d05a516a32b16a4650ae10687eb69ab2a880981550018cf76d4b11560491274aad519d8d0c290206a7498c06a23b220b7020a5a1f4913c556a4b604329683985023ed98b054eac5942605b9ce0522d54b18501ffc545141d81098fa6503f9504c330d68426a8826aaca0660aaa509abdb06b33408125ee44332a16d07811e6299eb021b4d5140981328f1158cc55168339550933951533187e0305493748ba51e2c58280a62e8564a501a8bf60a3c5123c686a4a5007420a5529704140148b851a36d55b886a458030fd44b33c742d506742050aa397100305d5508ccd4376d4b1a11e20ab1910c96a62db4661ada865c62740a6509a23a5ed8c5d8d282dce702917230f1a15282846a2812ccb1810a149548c8a56adc8)))))
(br 148
(br 91
(pk 8 12 0x3a2a3729230cb9c524ea8e862c2f086a545918642b8ac88e9522030ed71545b4331e85369b17131c23ea288c3d03d44b9862cc86e4f08e121784343b2e45534fb0a61a1c514590d1146d193d1d6e13dbd07a708a29b286143431667248636de89d6d076d4a68a28bac42ee8aaeb450ddedcac4294303620d99c907d1d910d16434093021b7258ea822c09a875160d03440b2f56d403faaaa76851558)
(br 97
(pk 7 11 0x342c37d292ccf61ee36316a49232547021b521f475408685519c08e2a31344dad861e2d49f78744b36d0d424b452b2d5f4f456dca4882923d6d6081a78a9b52819d368fb6a257d2dafa1b4d181093929b02204c17181a54adb4102da518b981a52687eb274b6e281b1c46dc53c4c5291248185714d5986c52cea546286862c294b6a68492682b294)
(pk 9 16 0x2d2a3a322f5b94df5a486ef6830ca5f6da455d82f1983ac462d5f4f71ba10c5350dafa4d87d91314eb351a38b0bc3ea3d7858632dcb0c194d5720d37db591369432209384c565b5b922ea870942cb6a0fb6a7b0db2e8c461144ea28a1852298a62b2dad09eadb2a093c2196842252fbe50eb38468e2b69aa6def2b963ea150200d8355a58070abf51569602586ca320f4735c92a2d299d1f4caaa0d3559d0ec0885d5003b9d5f581ce74a49585168851452554f23372638b90ca337363d2a59eb0dc4c1867b1a67adca6969030eb618030f4d5863e96b0c075d66aab0910cae481b965b1a544f54125a601948711d591b6b41c5a6929d2a88d56e9182db10adb3a4abc83a104b965196de945904819c45569ea8019eada36d54819244919791e432b4cc36d950491a6a375dce292342ca289ea510a78b0b035a06604d528606c4c7065810d09302388ec0c8881950f2628ca14658191146b644aa2e656d50920d40ca881bad4526a48200db58ba1350a1c9618c5a9194c559652e4ca1b142fa65598c856dcad5941460684e25692b0342c538819d0c0824b5490b331d0b2aa838b044561a942789265a905194d44a4326dc518b0b52368b6e4ca2b504343e823f51ec7ddca8bc83db69ea512a772a21edf401fa35dfa97228994513d972a1206536d79a2d6be8abc52d4953478b3d62c8d4b55ae619457d16b54455a88656298a3d0f58a33648ca28a2da9725d92b8a046f3656296aa206ea2288da7b2e5ea36bcd14a6d44a98b3d23ca2329ee5631423d8a28da8a4c5492d4)))
(br 151
(br 91
(pk 9 14 0x2d375e2a2a4c75b46acb5bd9517a0a1f54434a106de851050d0ad2e57db1be09588c3a71794165406ccded084a8762a204344699b931e481c922e3aa0a03b95a13883b6b12a1d718510d85bd228e4bd9107da10d2cc760a9def179552bd0de10810da12adab722443b190a26abd850d1ca3e9a3c51db51180a1a327ca229023abf9cb0d4a85145499ca3ac9c883e863a1810d31476d4e50e28aa9c53965c9cc09e202e29baa2b51445145254331d64f140ff31e2f2dc8272543a3b22891712c814b50ee06544098bca5aa4a848a48a290262f2dcad448b896a812d68646a27b0db05716e4511b6bdc5b90c5e5050d216e4193888a0b727121434758a80dbd758293205266a605fa90a21a522a42de96d2300a3ac541471a4a84068535017d422843616561670a0152614bd388)
(br 97
(pk 9 15 0x27369e2d4e49037b7208e12168922d205c7a5e61a2974424868054d751981b490089586924d471d106ca906771075b902c285604b8411c2c082b5eee8c5b6aacf46a4cd7216cc134605a6e3d3e25b71ad61b4cb2972462dce480db90db73d2e25b2a98a62c00d0ae21f80294b0e74044e8926a22e32e43e9ab8c31784926a2217279186fb5ac52de10d41dd094f4aa62cf87a405342725a12462d486d4c245448c2a124d4725b13001ad15a82029d3021ae3fb118b905fc48912b8b7a58d09c40cd8a62d4e4868495695a7da115331d0c09f49209296044db91a30fd67424ac0e2801c53177436f8e04014a834014a97b01c5d6b1411e2b695a54a16b44ac0848199ad097af23c89581c5003e35ac5033a18101440d4fc5819514271811e3038b2a2b58b52046a3c51972a5981b01ad12475950071460dd46607ea3c51972a4a8a3490cb0fd667216607eb316607f027d0474ae23d742a5711e34302528)
(br 121
(pk 8 12 0x6e71555a61200f1662e6702350054909cb61a102d30448561a486d089b640b4dc7a6c41c86964f165197d400c34caaa1b7a5c4cb925503465551d814795c50a195d7d5b6061b461fa80c0d3a5b41718b6d0937a1aaa3a9c7d222c31c0d1100ad34935bd190c7a59c5ba6a9ab0231605c4e5e90b4343880f283b032a55e90fbca7ab689581e90aaf302061a480daa73750a5d5db0113db29a8044a9b4159d710db13c42b6c0945c41cdd4e23aa681fb88920adb5d597d43f0fa2a821ba1cdd7d754910ea227b09da5bd39ba8153a5b5557a156da7a0517169f2c2fa882f22065430eb4119ce14851ba93cad318bca6a2ada03d150827ac314ab2205c5a73a55e9254644288262b8fab0c55b43a4643db0e1430cddf5b58e119465b6c4c31ea3c9c4)
(br 106
(pk 9 17 0x30351adc51ca0882dd206452b6a548d6d454e2a290a8a95b8c11615c7225a98a5ac2a483571d0c2825607168572138e25aac68454e2aa8480a97d6ccc08a00716a62624994ad4165192cc3a8c87d06742b344e04ca1206794eb00ab5dd52acd0a0b379e2ab47d32d0aa98a229d35a8248c098ae514f61a2a74a581712b408c07416e8171452987da4500175b6be8ac1405288a20a32e2b8862c16448a85a68a1853c97251146239142cb5330512b0072218e547887e0a034cc854506699c88f588c14821ce6668e24053a414e60b885a106699c880520823052881fe8d27947d2f6438ccc9807c8833346f20e60b23ca2d2b5d41a62a2ae47d0d2d01a28c2b8b2dfb3d423246b43a71416a6d621684a29215a0aeb52e30411948a16a4069220d5185a583e953bdc89e4335a0a6296385fdd68346fb7565969e4da325e8f3052d19303f65a89a8b3a10daf319c0f8d43cc79996fa1176d5155834051d4b4f219ca8f10ffd6e238a240503fc99633d6ea5afa58c74cb7d0f2c9d486587ea259d08050460a388eacb59ea8f115963196a35a2ceb58a1c49142a296412029694248cec8c02a28b485ad28439a8b8d4c08c506a4b06f774102e3abd32a78c740fd4a4a97273aa00b8b53aa124b938863493985810a95581b1a84428132a5eb2a04651d77b5149859a8355495ac53e83fc89b594fa5ce2a489582849859c972a2196843979305f474ded45258a0d7912b026ac094f523aaa065912a7140ce8428a4c09523a3c92b021a35657529d266ede0819d0c080d49123ca0cc0d695ac51e563b58690b5a034)
(pk 9 14 0x181d688b2945c40aa88dbb5106f594659d54862a8da855bb254152f0b3a98c9230a81b1172dc85a44c04440cf74e52d594a41b0a415141ad08f42888d09c4758a8ea2aa413d144971d48bd8e3a105f298549014d087d75a84069d015240882ce9425203590004e60b8b33c9b915279b168a32c510d19447240d150518571919231eaa462c2d49682ddd17218ea652fa0cd680a5a9224e16a49637d1d32b05c53290b5a7b316e414923c5050fbf1054298375d51f4054297b191496b2478a0a5a10b5ac589846015153a2f753293c866b5ca02a14794aca4335a5ae1714340290a48ca43256834a462c286a8c922d83780b8b25e6d066b4712b5457b2b01aa27d1f43342520a3514905429c8f6149538aa11d42bac0f66b8a2546ae318b520a1a2a0926a3311065950907b3515a82eb74bca563207da13d869d33a01435042a00a1b53b91d7ea044eb5afa4508c8cc030221cd4524227d94aa462a4968fbaa4ade8b5290159444922497265290daeb297d1f4e9bdbeca4f20c6fbbd2f47d949f6f5041b65e8247594925e47d5697b293c9a3a19d15ac52d076fa52144)))))
(br 121
(br 154
(pk 8 14 0x1b9650511190641a1b01369aaa68c9aa0e64d69f50adf555065c40be49a6649b456155c4d3052daaa6a0aa6a0a715b557d4e24c89b3a0261901248440d45fac1256554f256deb4cf5a2c04f540d384d7155a03326ddd8c9a6073320047204c0465b60320312110e45680ca9462b072990261a0200a33d2d349ad1987972892c305407943d595864d00524d5aa2f527546a3eb5445a4b4c2487b0149619a811650ca369ea860278a6869d0c3288b0cf603aa5a1ea9d0569a2bab06e9c5861f4377402bd2c42bbadaab014888a8080d004f62204a178a6a8565e84a166a9a42262f0fab0c2b9900abe6d10a6b329a05974a0cc82a699a44ddb41110594527d1c597d4a9854dd1481369b28cac96200bcac9322d034aa0ac07a4651c9cc4e9c21b65377d21b4)
(br 157
(pk 8 11 0xb4d241754d616b92f5862e8a8019ab96e5ea2e8f23ca1544d5ab5a5683284c45c3d2dd0a2833ada1553ada315c43ee2b880ae2021455428b89a80ca83a728e1068286180c159447d7c61ec49190926b72728345ca494ab70410544920471a0a9228c28a8289ed24e94900acb3a248f1a88ab6b8849ad18acae2da2a0fa02b288fa85c972927b00a9228803b949e92918a52221ba0ada6288ba41b7a6e624aae270808dd059d3d18ae289194854102801b9c5374148517673dcb74b9297720e70aa22ae202b05374132361545c54a10aa33a0294b3a0a028)
(br 160
(pk 8 13 0x5860a7b65699184401119582a088a21901490fa7a80d944401196982481233d2d305471d510b7186ce8e2111c58a1906451853db88a8c82c8a90b71862b89ecdde1991100c8d381710daad4b2a25e7af66ab65295c6b21b60fca56d8143410df55432e4451caa447d5501fb2c7678aaaadd24aa65e40c8ec52ba441c5191c38a391458bd2248a2e323ca350cac52cee9ca2c00afa1949e97aa940498ab2e985013e1656daa832fa892214e6a22ae31ae37ac629ab205c455da7080a3270fac6868145c45635c603f1914ab2015c60440b8c68aac8552480ace7baa3221cc8805a5510a505194dd019458a115900ae2d202673204)
(pk 9 15 0x3d2d3c5190d4138b68087af96f50400a85dd49102e2415c8687de16906555b919ad05fc41161a35266e238813288766a065e54451e5569024100d933a3d502e21241754642ab1296191461565ea0c902e3325ccce4f882e46438c08eac98332f32a2cb8424b612a0aa207fac9ebd578851e5190fa0a7081b0372f2bd0e45cc08c830d4454150a02e30d58ca480a07e190146527946518ae2325cb74b949018db65194194901ee81b6e4360624e46dce80bde8af01856b2b6c040e2db192c833135a590af24545624098bc2db0cb62aa0381ead440487b4d0196d881b189067d61baa22b8a65018028c854c5e138854ff0ec1910a838a2a3209c27802e28c501173ab82925255c5855256920a24657ccd244cd247418e344cc69c14d0dd5db4830c159406a2193c6a27eda4db2a4a8bb1ec490dbd22da40a98a0d7a8a30a935a468d5a62b4c5b9e11c7d5943d8b965248ca491a693720b7a4ce48f551a50b209190caab738b958738e5aa4d1c5b6e1819e5795ea064e9ea2b204c57d40de869320e5660695722881b034b8b36c144d69620786035e60440d28a262c0773ab6b248daab52e661a02252374b999c555e4839176cb03c918aab1e3329baa22e756d6291b53696f50ca39374))))
(br 157
(pk 9 15 0x38b1b6aa2e2b901a0b52fa150da03215254405514ba32dd388ae14445206a2e2cb0cab306dc454f31135d2287db5568545a248a86c1a524b594850cc1a45194d447a6078bd74dc45ebe9ef7401e3e80f0db8ad41f4f32a6f5372d4281fc5a2480c721a9ecbad51957a46beda9cacd09a7ba1b4d30f5db01527940d2861435c2b328832215c4d41441514b61a713b66d124bb2152515c7da2f4e5764d3b4709eacc4f88c38b8650bec34e26a3c61a9a26bb43ed14d43d1c8491edcc8c0f5a7c6103517169828bfd20236d15089564d1a6151405c107b3c693829a01445421688a850a125a4a91ec5a52aca4a08653d915d2248aab40cb2d0f480c028935a04685656616441152c88c248a6843eda94994a10c95b6ab9490d81932a49a6da0ca0a1b44d7467a414232333d81159292cc0697d3da496a8865d1deb686a62d7a28c4985a8817541693adae214aed42fb7108586828a4c2a2aec2215c2d5d9e61aa160296d15763b65a136538be10792ef8414caaee944ec2b8bec06ae30a8a3df8c74014b6384f6ca0f33286c141941524b61a76c35110540f791c25088ac948b52916a52089481e7a751962481a228a2927b358d8b9018e4e95d80c1cc28656d95389d2bb950a13d8e8d4b9a93a576320e20a608a47da13d86866a40a833d206d2cf60ca0a32da227481af5287a4a426c441ae3032d30)
(br 154
(pk 8 12 0x1997db5296985942b21266598bc2711514362524b090b30c549018e7845486b27849db19e200b48ad49b931ac61a1c263b9918485ecd404066e6a4016f434bed4ed4a794d50cc2331415c20376a7b79b46ca45bd09d29392064500a14d090a5be104fe105b1941446a67b8190b9d00db92d4c5b50d8cc28446a62d43685bc611823ea2918a93c30a42d4c010360283645005f673c52d0cc055cd68e9c519e5384ad3e86d0948068632916866320c852790ccc505699e61aaf842b88a856c28887d028)
(pk 9 14 0x10db4e2b8a8c28a865b5384d51a2d1f4547ac8ee635bbbd328e1305725c86a6994e159a460178428da8ab89625921445c5c6ab2682a38cd40fb6aca7bd19ea22def6d6424de60e5c59600a1a834af18ca01065050da53d968c5dc85a834051ec2de31338bc2638d2f6035a0cc3eb88922b7a220ad49b9319c80310574e40f5f5732301aa99047db53d08dc5b51534dc46d8321a0a7139405e1215c6062ddaf84e53f6e12e784708a9b61f6d5145102868513141434e77218ce10a90ae2a22a24972a206794ba50cad85514939b92c83da5166062e524c654893037481ae90cc4c0cb6a0889a703172ca106569205105715587171aacb3f181522d141f41434e632a50028698cf6956d2e4c90647b03499c5e10d2cf75fb1c4540c82868e35201ad07d0ad484456a0f48c9c3597d8320fb6ad20288dc5a9828cb4ce11c617f6d22d4546edab6c1383ec1784857170819b5068b228bec361515f43dde8da02a28052a61ad301a2a0a34db45a8fb6a8b01435a40d35351053d96a06215c5f66e86a48c92d4b52915050147d3282ca89b953746282f08e2fa0159444c6051850dbd291e62b8b16e80a1ada3d84da288262f080968110159445e4e10d1480de10a411291d2a20a85a50dbd1ba3178417940178597860a998c14f66d1461776543161402888345185bd18b0a0c60a7b2dea820c28e2db00a7b00ca7d5266106b4a238e28)))))))

set_option maxHeartbeats 0 in
private theorem piece21 : ClosedState 218 (0x2000000000000000000000000901400000000000000000000000000, 0xfe280000000000000000000000000) :=
(br 95
(br 127
(pk 7 13 0x717a486d627f760e813f282209c441f5846085044645808031c43402d51d39848ed62aed6075064ed0604604c48592ca3490b5ca7afad1325d8fa61472b2d821490625584b4104d560b42119259635a1540c4c2412ca5493e4f91dd892d0238963ea63131d113ed0907438c4fa425023a03109c24150b156d2a0c83eae989d900ca0dac9612e241ea3274aec6419310)
(br 77
(pk 9 16 0xfa8890fea270249204fa14fe41351841fc9f63afc9f303620c60413519960434b0238c0be6262c7e7f5131d3761b68301bf2a32ebe8ad41ae56204d562047762fa1d114b189ce814df2b24bc9a34b18d898452c5f7f41d04c6eefb423735da0311135813490c6dd65b0204467c9f4844909b4858fc908fe4b22644c24412e41321042b3ba11be47df96d8b588af9593eae43c86b4be547022e81119a8c7c86d043b03c04c2a90bacb71a3be04fa12679e28458484f34468db89a0eb42af143bc1a5ae3409823027cc4d65c4092b6e43404dc424316e6b51a4088c02618b256dc8017d629090206c6e2cecec1ded186119f2fa275465914604c85d71a22e34bb3179b5b0c6bdd4ec42377414c46e4b9389ba7189819fcfec09ba10dac29c680daefcb8871789f2b28102e62908)
(br 72
(pk 8 14 0x5a5e6e445467c8eecc06243ba45dc8f91db9d991644b0a345c82372f5098b22d8a210d0a2c07c3a2ed7323f900f04b618d00cec93be8885c884647cbcbf516622a44fd458ff6b203e0e8a83998b2ec628cdd38663623c54246885761780273e5953346732c6731d0013111398a995a568eaadcb08833a86ad5b9610a31463253367e5f45c8038a40cb631465470362004d91d21dd22cb9f9205f228c420107517723ac999ca4343631a3e6c49dec91349e34b18d1232e7f7e49d9cd927cbc8c27a80fe48dedd900971b0808730e6619dbd6324c47ed8c0ae454018a24ede4e66491333c241cc)
(pk 9 16 0xbcb4dca68e6c9044f951fed8c08a24ec1f75c499a3aae80b84f5111333c24b10981081c08733127425be88b0339b25442ec22b094672832ab8a4251c081125b08840472808e50109610a307c818a3309b28b5ac293818215d81151b9602314c272e4808497b519e2a313aa33b6160084bad61bd8c504d84422b4a61eaaa4b8df6c311a6364d1d9187280848130315aa3097d002420586a364e64bf9311caa2a315a76d6f179a70c8a276164b0983e02426b228fc85195b0981f2812fe442d144d56c40d5716e54413298811d75808dc84daa2c79424adb90742428d6d28a318bf28b93122e42984d461d72b24d5b59c47ebac56a882622b1356259282eb0b0397e4f945112886e144241104993db0982a92cc7e486c4c30541208dc84222c2762439a09f218d82100714d55186d84c02832fc6aa8c5aee7c46308426026f114613f39a62a2d9abdea840e2baec7fabd8db0b9fd1d8d13b146761a47484c63648e34d52e4c5230d08d80f394240584c9f1610011d218d01d31405f4850272c24084efb10992bb90b102ee422e48088b085189f8a6a8485d9961313c5b0edad09a24f925c6877a8c628ec6811098d58584e852b224c44ec26b476d462740676026b4259cb92038a51210135189e923ac5dbc596145469213a131a3a28c39ae944519db1a121310b00463f22e84bf945a4f1a58c26b31a35463922e5645ac4f59163fdac8b31a088b256b0dec215d8c52111013611084256a8ee412a242fa54417643aa197aa31547731a20802fa43ba11b0b3e5160244f58973fa42e763e944))))
(br 91
(br 85
(pk 9 15 0x6d477e56476ba6b86590a2c41224c40ef54b3198e99f484508cf5441eae2871556a8c55183e3e8fb13aada42c660e6f4edd2f540ed0652c1f5175838862e304b5dc9066c36486259aaa0792c20aa81e4ac862b0c667eeef689d11c0ede574270677b5d851bd092330477d19dee845d9da394ecb47ca84ed1e41f614e8b4198238cf76941cbe989f24ecfa768e53b5e8425a6afa832d86ee6a849d91d53d40cd87d69491cdc8c3ac35a148cddc96585518a1e24617ab42077541f2dbe62301b88c18d54513509baa319560f8368e83ee25bed3146ab8cec3705d758ec2d809394ec4d9d2160eea96e764d09a0f8630258406e2badb4b43a1f22a5155618f275ba404c75e2b8c88e82e3a4dd9104c333f586a5ea830c8a28e85bcd8d4e31f2a27d1f5f63e474768a5d6d00ba0a244559a58a22e9472227644daba186a2e2da18a0c3e8911d8d53aa5a28513e8620bf951e103e44b089107f54289f22b23ba2f828bed665afd5160d871912c2b3d5028bed971324e8a01f35308b5a287afca8eeba554da9a1223306f743e96475541301224586d7ba8a52803bed4695fadd354331154428a28b33e77545041993a20d4477ba03fba1b01b0a2ab7d8378a05545fcfeba47cb1587c21f2bac30)
(br 89
(pk 8 13 0x1c93525bb46151f94884b912442596620dd2d48b2e161b48230f14a218a949d8ea8a8cda830255436c4eaa0e561746a84ecfc8890c24b91026459662364762a8a3db7a009b46ea8f6e6e4422451449898a2eda8eb6a8a258a09649075b545d6039583bd98b7a30f5f91138a6287282365e7f2c3314f9a896c1b496c5012c323f23a3e544c5b2087640e98e45b240f54d1ea826187f262887c464e45447706613c584ed1b3db8a0cbf9611d1d845a88b3fa084750bc50b461915141031b51d1f628f681dd5368e461258)
(br 137
(pk 8 13 0x49642b36166ae8c69a1139138862a17c8824bf27ce4ae8ba294c6244a2d1664a22576e5eafa197f218e48be067da076bab306c2e8a351c5fd911fa1b3505d79811e60ef5391310681a35646068318a3cc1dc5b151fd224823e9451216c4aefcacac471d50422bac86593ab306dc8415dd91665c8a24383a9844fc9089dd5084460b486467735533747d175e4379d2e4493e8cb79e29f411df58a19a7618c1deaccc6abcccc919d0c9fd21bc8217caf6269a912cbfd0)
(br 81
(pk 7 12 0x48716c4b494db04c6e8465a1b15522169aeab0f9cd2d9d4cc7eacd627498ec47f2df105a0f8dd22c5a0feba5a04ec4b418ac40997409a26ba6e942620d84a62410c41b9d18a825a1b2cc44c893a5a3b5d0913e504b576c7d47431164310916663b102418c89224496d8fa8e86498b09da30dc962157e82b928b0ba5b9a31fa8e80b567620c2fa25528)
(br 129
(pk 8 13 0x474950446f9e989d50518e243625a08c892d0830d44891f92d0dc8421016a22c484b4576dba40a628dab45c0410eeacad65a046b20a6fd51590d98921d56d85a131fbaadb710f97113a132175871b59d610577e44362075b6ae8ec4f5940813a086e02beec2741007968018b451109686e0a2b135451c896a75064ce76097a5046cdca890b411445124674b484374da105bed1f3aa14d060b7da7fa0f5441e1813e83420046ee4d8869f244bb4b165969096c3b6411961b036090b674956505420d3b504e2420d7711b33b0990b1745b010c34cc8775624a36c34e92504a36e267604b3aba30cd9b59098636e74ed324)
(br 145
(pk 8 15 0x25b23421b9d0c4f9ddc9f11623fa68ef15c48fa4f5fd44c094c6c5560d4dd2acf97ddd58989b6026c727fa2756458fea6fa8e91fd37064e86307f11712b94d049ed2c684c424477360fc4a8be46a4ef4d094226f4ec800c240dcc7fb354c26ab080dd44d489f91893baa20ea8bdf2c04633942db2c0fcea766a8c2fd07ce91fd9607c1708c03f177bb9233224b1e566dd6dd8119282d848bec264df584ed06bdaa225310fa6ab25f404e6cbd837e588664d3428baf061dcd845afe3a5d99b1d2ec74aabd42412494b1094584cb5b76d5967026dbb20)
(pk 9 14 0x96fcc4cedcba5c75466b541db14d09faa2ba040ae1f4c40916fb420d88486e3a9a13c02f9bfd1747403c6ddc42d83b790eacd135d035d75e46596c4df50ef174915cbcfead61e45dcd18c24fa0e85bd57101b923624a6312ab1424094d460480d518537dad62c684138901afa24546a2030d38c567475c48e57e80fcea764dfd35173037fd8afe93bba057f5f266df638c9d6481203d501747e75066a93a068a682057e5e67435ec7365c8254111acc35daa18e4874a1205e4c411c64c5f0d2a61a8212d898820a941dc5f0d251d7022c4947d868a60356216ec476134a412f434b344c821ab3632c27a7f23ef360d70dfc9d3069f204a3f3aedd28d5017d5f9005a88ec0fcec463e49df9d5095074a20489f90a2fa1a55988f91af68a57d227b7a64ed8420f68bdd88e84b2c03d51130209624314080b1d5141d4f96241122ed3a72beb96337623a1203d502bf3121293a2ee26044a621040ea883ff2227e756970304e8a20ec4c0be42ee2604509cb62a26282da2ad84eb1171212eeb24e3ac5b185d6823f41f6d284e90d6e8f915795d082120bec8048138900b51c1b096db47607c0c474f9dd4edc8758e35596c70d4799fc8e90c48b1f6254a24c48f23b5afe4b9368f95151dadd618c5db5bac1b1d6311d63e976d617c06bea884a9228b085151c2cbb1745f0c45d7d611e7a40eea316c2880e061fceb01ff542c0dff631790bb5ac89b11dd5cd84e88362f22c4)))))))
(br 89
(br 92
(pk 8 14 0x1819d8ea88273a68b881198a95c455ceecdc40c212c991083558e209813f242108e922d11d510c9a501bd8a242758629331818a88e8421d2854402f2187722adb0d9b9f11c7a7040026d09b44a31471b0e5442ae76c3a20988883074670913bb2133661300428f8e8988c246e76a671024743521c818e8ad8139da98d31b18b3a0b4248744130a7a2f9103ad116294a221e61badc5012441e58ab22e663f28b510908461048d1b96184a06a236424091c54b14517734b613174a294058b379d6dcf882ec2040d7240de61179bad41a8d28025cfa8f909512065090b8ce8513d40979d68033b14481a8b8d0883a504656a0c04b905f2427684831a714930568428de4931958c7991b3564bcc64a4c9d95b72334ad9244b2b58833e41321190)
(br 94
(pk 8 14 0x12d0921ad4e853adf920c7c9033a42206d265ab675e62583cc365696af2833a449893a8310325fc8935124674e65186c9aa88939d4484b6289369352258440862f313f21128c09f9146768308cf1122a26b0285a2409610060444822f910bac0cec84d573a89374895100c08a120fad6a8808d4448b0fab07420a6418094628cd10989141fad686c76798c2408dbad8194c010d89d0118b47f5503295faad2b5573b7894a1ab36a1284066ebf545561b51d680d989f99d08404cb091ae08026a2421230aad3a04676160835b7ae8c50bd616a2145161d62312ea4ec0c7cc4b0ba83e4)
(br 98
(pk 7 12 0x179090114676a340db5260bbaa5ccf940b08b581eac4ceff485d28419c4a58122d441b755273b0626aa4c8124c196dad09ea913aa2275448a8eb4a240d44246b58627550b375e214ca228b0c4ee9ea7cee877d42a0c4a3558d244fcb0ea9aa1a7e43698a8cec1149875a8b16b411227e46951558558)
(br 117
(pk 7 11 0x3cac35a1b818c820b8d44626ac7f8ab9d017006b4a68206c39b7451d694c1b28436190016181a50d9125090429a04a26a207f33b12ea7aa08dd511854512410c2a313ba1b12b356b624a11675af3029d68ebc90a3f914ceb31288f3fd1f2cbf112c32db5445155a162306236944)
(pk 9 18 0x2f3f3b33b035113c1114644b0c0c28b0f250430c0c20e4c0c10674c3758b998a88a2397454436bb06109aae7400e4903005446ce8a888976c993a13325862d4c3035100475c08d151c9f11d13b3acd41b1923aed416a4d6b488676d90d810ad5a4c502607f268be481d6888cb1162ac840ce80b44618f3e9fc98a56a74d9ad09aad8436320844432356e485ee92fa32b19654cdb891d6192e484c3ea1b610607f229888c2a2146122efe46abac906a5ce4e8c8ee62cee685f88c58c221bd8f539617c8da78b682e5cc6eaae248592fa392f5145845d308a2d11180ff10511849d019d88a8f96315d6324448d88881fca889e088a8b2824b0d15104c461131411615104db4314a6147a212498c8f914f1468a4dc4743e4c2649a90aee0586110260088c6c04545f6c21045183b03d115811aa2482546d1096edb1461a8c0aecf9313461645824628a84e0110211196c2221928823c5fd410136e883f242d1625f6620fa308b79fc8931db6181ba82220c0fe442f6640ca3498498c90325889d5618183bf34bfd1b61084236cec658413e060090b5d1d196a31e373408ba3a32d85d4fd1dac202233b0356e908610140c44a53e442025deea4828c09f9512084202c330cec0eb95da68a88519d88f0426ed8da04f741a987f275b88ddedbe46288cf91b606335a628024b46d5a0c945d6c27aa0b08356b7441d2854ba35ae31162b4)))))
(br 85
(pk 8 14 0x3222b615df91ba119345561b512cf94ea84249690da8c5768304c11f504c04fb4418636a115181a5aa0cf5ad7d88acce12d80884c2d5e7268440e17a35a2203658fd705661a35a1b01b217daad82f37c4342163d560ae605e43aa0f3726272a88d52161916eb2c842f24d484dd21a134601b92b93248421cd8221888b690e36216b9108a2f3a2da02c86154dbda1f7e41a74fe5e6e4024758890bd5263c8f2daa27d5d09d840981f5b6061267aaabeb6a88a208a894a16be93afabb03026510448676a88ed39984091551772029b9b30c03f03a556807bc84d79042134a511263684c86a21c40951a5185f4f90c3b9791b3a50673e58604c)
(br 83
(pk 7 9 0x5274544663b53310a31e575d6649760e8f2bb0209504b6c18896a56874bb0675a56dc84208e492c8426d69284b212505692a08c9e6b2106bdf485deca0ea80b62494c42690821146a21b0181ffd0031045d8ad9a40c565d510)
(br 87
(pk 8 14 0xfcf2a8aec36fa3e80796db504432e409e120b0419d6d5d0c35db1344625898489b9326e428a8d05aa275139ac230c0d660b59161bd8a3fb02103a25ce8811915151bacbdc481554df44ac232625395b4967461091259d415d06883a509034a122794e61d0566110585744b14a139a55610aa186f7cafb15496288024b5d0baebe50acb1a103612dca00a0e7555d63743a5155f28146eb510190228febef36aa020ca272dce8a886c65b236aacc5ecc730da3084d441b54745c5c62080cfd6e86cb10824a333a7489d4192813013a2a3e262e318b051d1f10fd33025890a2bbd571105d6075d6f5dc8c9dc90220c08)
(br 99
(pk 8 13 0x2039992a0ac8625aa8e04258774726e5040310671263ca6a95a4ab5d52e4515db508192a0fa8b9d51ca426a87425ea92aef841bac48410a6d8d0804d6903ad1a35b6a177b21b8cd33484b577da30495b2bb04b5a024bb689a35b721b104254104a62222cd05760601b5da16085765ab2898d9c10d52d25ad5d98d060252b2d48421bd81240ed4aded03ba3b35ac9398133884a1362620b76271d585adcc0c095048308765768205dad095adc8095d96a04ecd6ac57f6582b4392dad2540d066cdc8399889694147cbb37aa3a30b00ccd1c9658883428888256c97ba3b3734b5a0c41998872ece8884688)
(pk 9 15 0x101e4808e96905b5030933ccbd91311d78984a11b474b91d1032d41096913685a4eb6deccc1fb90afb9081e88a248de92aea8dc2186f614c5d094842222646064a825598a4100464f32f494c4640b4a3b98b9312d0425a2515b737d618224b24c258bafa1d218823e8458427d844110475b5842a4a0b523831da13a89225ad8630923731b5d6312ac1caa84e88e9896bb90c20265be98854c04f927546da91134adb961688c9b9bd7ac210161122108e83a4eb6a0ce243d18e63d74639851dec8b67442d227226c89bb291366f6b604d6c1690c36d6a0c0951611cc00833958c57a488496ca322494ad28c4ec0f4714752bed0332b09146b5d681d0275b2b75086da3242c1d7509608c45b597b2db030d888319172f5f90bb2b2dad8a74190b024da5ee45662443186e5625c8b09eb230959683a910964507243e45184b6e8913556ce4855087224a832098c14c6d3984c7ac2d2b3997b17b2b7d2998e441e603eda9142d72411f4a60cf6ad60ac88b92d2ab2495968a23684e8b2c6584ce617ba21319074f96580fc504b8a5ec265104b7c8732d21908fa6c848e97ba373920912530b2c5e813a32b196c32210cac6c85a43211f425dec9407c91324b48424745081a12bba8c02f1d1074addcfc45cfc7441dd1087e08011d03c19bcc2ef722e6123ba27898b0840c01498e2092b6e64b81dc86c024261179b0109611342584812a21db125602406944ec04259630112c123200466e402694a202c2d11186168d89f20e80e8b4636e889de884c617e96b62b0c2880cec3a00475864424d860cd84c30))))))))

set_option maxHeartbeats 0 in
private theorem piece22 : ClosedState 218 (0x2000000000000000000000008101400000000000000000000000000, 0x8fe280000000000000000000000000) :=
(br 95
(br 145
(pk 9 14 0xb4c2cb5d4458a5de68cd8daac2d875310980a13068cd99098c44c8bb01198b6377b05b1c736360e96f54334b63626cc82d3985616dd43a96e6c6c0126ab419809258a131b3ea11988852d8083896c6d5626636626290a66a6aad067588d9888c2478a0ac33741da480462aac26124c21686fefc9f2b25682def141653b8de9204056e8033b756284dbb2b059c5098280af30db0517bc5b59d62c78a127155a38e287426f90266284d56eb3745f1d78478b7409ac862b3f204bf9c56698b5408fea693bc50cb084c6add4e22b42818e33a69278a61334b1a68098ebc555005b61915a131902ba93206d84b5b0ee8021c63a5d80676308ad1d09bac5b0501a0ab20b602026022203602c24180105132639a02118ac008139d80e29d4e26483398eabcd03a0a15632036033b0022271cede64e80682acbac9df4dd48d1d612b6409bae3402028)
(pk 9 15 0x7d5c5657b01728e98e0d0be102f94c81bfa925a568b2bd0124ab4011d7e422ad6159990653239525d66206101ad4d9581fb192c2b6075441618fc813ad44844e1ab4e5047f5233115ad2bb41812defb4348b3f22b339ac91a4510ecc664fdb58cc85064adcd41809cc43103715d62c6b5764c98d09079a0a81b0263af1426b59682598ac35a4b1a43a3b1fbaa20dba30cc8084b005073226485c0fc8c48399cd009c5e905192841905509063a687e461999daf67299bf2990e3cd997998830f8ccb94014c86161d68934c943f266cc8e931f989395251a308c20b4a11d880b26426eab1374d9e5094f9dda18cd9bb2025c5a115384e50171430cc80874c556dd19a259cbe3b3921296c0ec689a568924a3133665f662008263481a11207e5c5422b321d06832b10c4833f66734c58d06ad6264c46441e680462a0c64a110604e2f4fe868e223129422a1a0146430ba833f2418e9f9cd55d5518a258cc624715083419e644b03ae278d09c41d95ac333e21cac2a18d03a625a334b438f3667e55a09decb40035ac23203ac3327c9333bf91ca30f2f882c68ea26677f25ec66fc988aa0c0301a568c4a1f9399cb1a1f39aa3dd56cc412d639b1d0a144bc8ad72d08ec9f9d00c9d00cf24382480c73693c82c1420b334))
(br 91
(pk 9 15 0xa4909692ed40b6289b4b320288318da80a34ec93228f2c2c3497a43082d6234bb53439177d20d0e57432604b6642cb4b08a5b53111234c2ed565c2e31ca72397d6c42d132e5f53145a3a4a0a3ca1a3bfb423082cb65316214c16749e2c2ba50b74e230aebac14f753a12b74711d0583e5a872c2bd8de75850c8aad0a61024160163beadd0e4b65305bdd162ab1d7ea2d485a4fd1aaf40dbd51ee9542dd0d55842a82980b352171053205c6cdfa9f66a0219961910eb96e30987ee29d38a5bc21307181010d468c3fc52d18a629c4c4069682e685aacd8c1a9c4a50de5392507425b23084b7b42188c37a0c646d4e5610916b92720b3b5619114323ca01be548c080b342d469911182331113cb8bd20e988637b18a5a309a8e3f23a5a8e83a8103be50d390e98cba61509ba1c9320166946729c87435c4c21201bd22443403ba0b4)
(br 87
(pk 9 17 0x606669456c9713109d44b88ad92287f57b1c4c448cee6a85462942456cd0a22b669c9a851d0c3454424a8e8ea88622409f915e50d5d051e50d11206f2e89a4b7821c8c20ad9a5a2180b25286a36897448a882dc7479405639e5669c467143e5669a80ad092ea8052978685660280b298c22b023692878472e8b09c934ab1c5c651162c2cb8503a11d424c84c33610d12e8da1bcaa273bad274983d2e2074b602c1569046187954417d2e2dd027dd15668aac43458b12ac118264cc49ab241c79544e474730b63a05499893505400a242324544e79575844d71d10cd691ab88555dbd612d54228cd24db50d22cc56e29a3099a9ae3db0554d21df33e40b1341df6e84c21ae51420b50f743086815b8a68f902f35cb4271d104e8ec04b784e1335aa5d3b74ba54d0a5a1c18151a45576845ad2acc566899a056668472d08ccb313201396854439510)
(br 85
(pk 9 15 0x645740745c21a926e10a86a9301ad002e1cd164ad610124c66c099935cdd104cc1d11ca73c2dabb0c1e1d10930a85bc3a25d98c22ec45690f04560bc20132119bc101154e1258d10865b510b48bc514439552db2ddb1264e9b41582bd5060b485e6cc80d6c6ce1499681bcec1261368d6ddb02865988878d42d419031aab4492d016190621126c320c11c85ea40c424c9ce099664a68c5640208481dabaac9c8e3056833248301457a2186b7d5ba7180cce6d407d98311d75676c93676a23e6205b85617502b4d0624c80d692c22ea384849662ac81535751d424ce7945a0e8cb351c83f9a8e439d12cc0ace43936de86d99499c969541d16839418c5ba33182bd17732932d39b559164cd0d5ca32dc2923f90311e8e28a508e2d4864595a2496809089321ad31421217d58aad289b3cbeaa20d484add532c0296cd481f087a9c8737a124b445d379da814009aa0d15b6421802b25bc22aeb425c9db1449ac96bcc2192cf3350a9e2968c3b31986a38da8130)
(br 83
(pk 8 15 0x19d51a155c88611c95650b44e4c23954456c29b0a55800e84f54d3a48949f51c664c420cad09966c2284998901ad4198615ba045c793168212d0b4cd310932cb43996809f49a302124e4c656cb2d464d68734d64c2d56b2c1c98caed44a2a2d7d425591a3ba2b6150b044ad09b0aad0b754d1d224b3424498b36100786834d39f5020c0add308934d219a3124214d09ba8b3b500506057574b8c38c0849324e5846256cc408c26313461fac99a3918491a1310e41181369cb2b404b50aba185968519613014d189255d874845a992514de9050bb014b52d108)
(br 81
(pk 8 11 0xa4909692da9639915b32052d4859cd6a0cc32266426d6808891775b3275808569ca6839b53116a9a39424e58596624c9f28b043994999630664556117ac35a1b6d7585298aa17c8967424e450b07426253c5b4a12b4045642dac22c90d6332c20c2785d40aacd10d0a24c26c22ccc6734a0e4c50278426c2166c6631636116309966c519643f141684f090b8d8a016b258d2849c4a2ed42202c26026d110e28cb1965aa4e2797a227472c0491c94e8)
(br 79
(pk 8 12 0x199ad61856d2a9ea19dd21b686e9c841e696acce81584d8db70b04329dd40aa05207c3e1750e1750439a130288c74aa9b71454d570230c14c26ebc2db18bd2166116e82d21816d71e92ac4e80b0996614dd5230eccd912224e8ed4ba20888191a54d022439b10d53310620eaeb8ce5e49089a10b8c10b88371c3cbc991274862ac285d9121528762441642a5022cd8423a2b4b48483f510ac2bbebaa42c174d181052f4340d25391030b4)
(pk 9 14 0x4b52755775a40e575a08439c9ad4c90c44aecae64310c41b9a17485764c932265273a13c5210762468c4b882371628e218f15c421d08390e624c6d5644594acd2b444a55920c36e2d684c2b4420b01272b2634b344b3a10365ec946d3899aaa4204c9dc5d12846dc5d108413315424ee89c81329e285d32c39ad7986c448aa4e9ce8d281b7a0fd086298bd3a2369423b2192868912032ec092a9321273cada19cc6946295a831994ac21b081917cac8a60e8bbc32342418251d12648909824e84ef66d2ce3a21b341d347343bcac20bae51b71796b45613021d68ac186b7061430484e5408ac261f342312b60ba115a40f24e6068436246b4595d95bbac23976a27474132e83a1cd6acf740dae828da224d46db821cdabd6ad13a896d2d424a8ce605eb12e54ded828f2c2c007029301dd5ad216596c136d40a0ad120bb5001a4e2744c90e5395db44cbf50d15d84f1865673eb032140e4099d396d2a83a9ba23ac0c10f14a3017a42a9ce898a886165d8a896c1f236a8b0fc856388e878fc9887cb6a14612f674e74775b52214684c2ba6e81b423098bd2da4aca1006db5ac2ba1458448d6b09922efa624ad0e4556dad28b0aec283255a4d2241a5589391019eae33a0))))))))

set_option maxHeartbeats 0 in
private theorem piece23 : ClosedState 218 (0x2000000000000000000000020101400000000000000000000000000, 0x88fe280000000000000000000000000) :=
(br 95
(br 139
(pk 9 14 0x2a2d3ea0b4185542d0bba1161774e638ec7ea1f241077e493bd86b7b2f6628b66be20229319cc9a5032642642eaba81d134970a0276c2c0e9ab96420b6d20112475ad80cee1459066d20570a0cc96057322542fe819f992d961b08a351153201007d4ab0663a2943464368b320925ac0467964b09b1812614b6120b24b0ea64090663a9372c493555425c8c6422a4c06c642791a569314bf585925a641d92c25859258c80cc8cb09ec8bd84c1997332d91df90267c81dc509b54b9d909b54bdfa885d50264c808495e1b01982445d9d509a4c04d27da002126aba4c5067b51765960084b85808cc10808020093bb592c05353308a9306ba286e645cba425ba11615b212096124c80f2c0096b25916f4351175425c2c42316d69309ba833751c2e5813759d4ab355c2e597292099da2e640753b0968a22a04)
(br 89
(pk 7 11 0x233f303955948d7a0493212131b2a32ecb1f682199499b2bb12c859180214e64260d828818284dd40dc8cea38d4495215279204813147b3232c612214b64a86b99518eb4293214d47e60640d042b022f399498427d8937548e543150732d9818218100ab32b0317ce3012130690312a590941051f9d90d0eb41037fa20647f22d21a1ca800701034b4f552843b2bb3b46911d90)
(pk 9 16 0x21aaa123bf25194cbd99a5a99268037b9d80c80ca9462d99a4080969df7274986268e93333475460dd590da54640cdc976a3146026925b255d8426298a32099919a12b2bd990320c826640d923492db48078462b48c5194082801190482d0c40ca96d8fd49580243211124b6d23346546408023332408323a8ce29082c4e860b32a0041447210d729bd429972427782e0230a12484440b2a0941497d23300260a4bc18315241253419333b053590924a22428208416d6386c7a420ea8e1d942b3421d9359505a1302658b4801e1110ddc859258298886c599505074d40d81208813b105210942aa684a6a16667140784b59080109b184b46c2598ad3038587400ca8c90af64082440ca72a3205099b216926064cd25908caa892d93e4d2552f63a6a42299d658ec82d0919b2d09908493a077e484b181808765a6462ef542580a5bda39833258c85666d2a4ab5425b2c34eca0c1ff5ad80140125af6fb091a4929084c0b2a047d496387d426408211905e9950e105a9805950d2bb004c581fd950324214c1332026321170802320a0302302f3062c0aadc9b683058852b60394d067e9130175814c211901952ac820a6e512cb90494fa4144182814c65bb0d632125f64b4bca820ae7a88e6cb1e116283084d9213490b025da88813502635013495b01c0409787d42674d28190525fa82882c3ad44b6d20b0195ac1b036d3c22d82d060321449546134a1b2d23ac11811d03642129ae14fd4588484f846a8a6830)))
(br 99
(br 139
(pk 9 15 0x36a33da8bb212ec6cb0a5d1d58b3096cb4508b7a317b6149d94ab3d5a08d171acba83b08bab216e37535637566961b00ca2a4e65b30368a2c68c0c6cc0c36723c6f413630858186cb63c436cba57681326b0b117cc1ce095e04b3565c2b54bd92af7c401e4a5b0e592d8c85099d90b067da32f5401faa5e86bda1c808ccbd1ea229b72852e693d51c6e58d2931c9d6b60e6e475d914a821b01c833a4947df0b97ab0e350ca187f0a72129d34b49fac03788ef44186c7d9166a973b2b29a0e9d4799ca6828c286fa686f9825a59433a4942cbaecb349a0eb25a52587604e514483d221695152603c1b2050b7192cba2c85162ee9ba34a2a4cb924c81a2a4ca20d90b3548a25af485a5454986d16223451672007ac81b43ce6860183def439f1073e2204e40939ed2c8277acd5755d12cc1006ea6090ba1b8dd6d645808dd43f445d54331687aa5b036167546ea2a8a088cb21643712044859cd0c1c882ea0969407812c9b3aa0cce5641d444b2ba0d6b33a50544365174a82830d913aa0e4ebaad10cc5cba96673c3123a9875413a5056614a837b13aa16506287c2bdd59261bb0b81a286c4cf8de822a08426ac90ea8274a090864ccc33114072f4964ec57b48)
(br 145
(pk 9 16 0x2b24a6a834389d6c44c17a474acc02c4db675a180586b25446b682097634117596346c6b5326012c6468b02624f5426050e4d5c1410b5d149eca2a5499b1632e55142b12a3a06c25b2d1563354a82a58da402da6c72a0fe668cb36596826a326e80a326a451d4b905c54098c709305d1d51723b4a2d1e637a542c682d2bb6b2545de6ba45ce4b487219883696da94cd5d9a81339a6b2a0a110044416cad8c0e694d632695d29a29414e9054d35a185cc480296809264ce5466e412c64d42e84ae41d01090d57565c4c0d42b09772359a895065d49417a422e35ac1160a54c17a5430124c014332468bb909ca50504a0a54e04430020a22d04a9a4c4b255020acca4c4439e1134d60469e100b365968b750d293d500599808ac0b1964b1aae97682575059585f4fa8d1968d46c9162088d4fd436ed79a09182ca8ad43364121ae94674395004d6ab581b6b0997504724a92a52ca8b335907a458fa8467aba4170654d5a083866714960a9d9025ac14341760b3bd5e91a4b418f43e916b2c54a008296c0ca82d92c99dad74258a728eb056a1825ecd8d74093aae86cdac24c52e80105a536d6bf51332a11723a1e896b1c654d278a050)
(br 127
(pk 9 14 0x3ea03851128d2cb22970505f6028c8d51d417543557507b7d2853474a720ea05dad2883a581854c7204f6e8af60ea0f6c02c0f846fcc609abbc10cb41d18e81925b4440c3abb0b439a5c141c0c3604616da97504ada0c3ec85a5bb5a31d5da4199a6bd282ea0538475ad888ada0c1680ae936b60976339812c035b26895a50296302505d41b83d32a174570b2332a010e181a502b6c74828c86b01419057515dc604783d21a806a0e970452aeaec14416409034b23e94a81b834315e6408c5d50c418823220c0adbe106442d6504d5d436222ea641925871baca90f01bb56092c1074b9a3900a32ea0894a74a086cab5475e10ec1b38405197508ce1146943aa08888f64c90140511350a59056753bd9a8de0176b26a823208a69ac355262201eba4b026eae90b41c968d541028c81688bad0c35acc208ba02822cd04a5074d5aa82e309535008)
(br 157
(pk 8 11 0x405060a5b810b71481dc8d234417c4ea3262c85511e2035d0507206c4fc51b3050640abb1035945498364b28872bd963b5d120c36214e6c42f4970b17577624ac16a4c3f8970b1c228d2d157a3ed620dfe8e1b5fa828b15985720c0cde8aeea0baa08a3140a34a8b0f651441107b2386e5640ab11760a8520c858b3632d093c55ac28d2e169576721aac36cc458eaf40eaf4e42cdedaba86c5ceca2805190d824d15aa5a97a3353b9357232e481126328a2c4)
(br 79
(pk 8 12 0xe8ba8cdc8284405a1874b0d0664b93c466e4140501419f5e4c142650a08c17c40632cb67ac641921544115918b190515e089e30a0c85441cce6fa82844812c82c2d3436c1a9ac9a015f65b9a16e0481f0836bbaa17b0378a059642d40e161f623c206b0d8c92c05592582ab90447de2c156499091c80fd962a591100a2a6cbc5b479218b1995b2c08ac806e1505a451a513208e650afb2d0993ec)
(pk 9 16 0x3a2b293b50d8bf2a38dd42b356751d53f09ae4171c60a7a9034566c65a282f823c5b8c52823328535a2805818645c8ca2e492baa4c805194565bc7b44aea9aa0cb9515dad28320a4b03981a2af6d40675458c0e07690e406d6f19450878c92c8a3b16aea2f9c70b393540adeadd264191c6eb6bab0bd901c8325eca9c867e62c4e766e43a81b5bce766d4064961c934752c62b855aa2c228c86d2b03398325a44d69b50d2ea10f818ac721b450d905836ba2663a2d5038595354b58a3fb6a06e9614e42b1ba748c829ba52bd419bd7505c1d0c5513023d0d26cd9b3622a65c9230511c368a2580da69d25c88e034360a8a5ca64b101656a997224dd517720294b054504ea8d45c953451af4845a2e0d2840ae40bd21968b459506c96097720a7a835058582212d661dc5d81fda08b039506c12dd4c3103721a2d7d4114590b2650673c2232b068594986c0d8692a334d56425966c6305a5643486b65e49aacd65343961c9aacacca98c8c10d4646cfd673f3c90af0cc1c8cf04c91fb59952f4640ffc25e9fb929a669acac4825ca875a50365ba867ed6403e941c88d046406ee483e2386a1833b9106b6036c3d9453911289da822e4b409258bb2090aa282a5c1020f6567668a78d6fc11632e4e4f57500ab2930fe5cbd5d451158b559858880d70a05a1a2842f0fa8b5455c88854d07b28a932e754f5b1d8acf8cb40f1ee805b9d5164bbe10b27ec2f0fa83ac2b66e4662088551364e11fe0683f50d3aecb642c2d8b48188f72830500942c11d4428a0f66061fc7eb6459b56c8))))))
(br 89
(pk 8 11 0x302029315a574564257456464190a682191225a41d9809192c8ac8f02d9e61aaccc9846148c64737217b3213f2b206f145a2458a1a245845351a5448c6455193060626597a20d59164298fed106b140d9225351aa9037d82c8c8b4298c85135d172c2a0f489165888d90c8c222d25eecb4a0605765c28659fab20264585277b036cb13c0a61aa3150419cac3f20dadf8a0488c904c272b0835199909798910149ab60057a4880a4c822cde6b282159534104c88a4cf38d808093996d95cecd98abe237403e4504335bf517b4ec9909d58367506409550c84b190ac06d0f15848914c848b60c97b91244)
(br 83
(pk 8 14 0x58664455792031b35826d0ce4215037242d67498b26ea4c3cd65676b4110c00c8a4d1b2680dae819b5a0f490bdd374718847ce4432b2b5a4d7a00209046f6a2190a3a24a192f63a4a76819ed9d122b3a192c1cbc20241112173200446f72a0144179899cd8159955d748023ec0a7082cac0dd28202608acca8fbf51d4047cc11c9808cb9500a821975086540ca09224159072b24a6b59aace18c839aa6837b9508820aafe61026b558830d6e1a0c1288dec0880c7e2d63238444af023a23980a9a345d784440479dac059a002cb1919a0a87882221042d25267023349414210e7e64ab20)
(pk 9 15 0x202d2a3cac226644362210daf843aacde8e18230b58d3462c29e6424edd5542104bf520cf5798aa6289630ccced26ab0a1b04de592ce1c585246e425964553695b554199b332665edb7962a93a3cd26aa72f15b6d6392f47248a6b8cb3d0c096da368078ac27362b73a128b39b0912c25b26bd648db0b0ce9a8d8bd0ce321121615eb21363e1bd81b087c20d9935b0a7ad89dbd324116d24cbd1269a4300783643258b2156169445e6db5eb0e84b0483200c740f72c471db22826282236f68332660715079a0294db67488206cacecb566947980915e08559985b5b122721926dc81179a8c940c8325be92d7c24a0cd59959d8245b5b013c20d8f32460ba30798af9504e6f8401a120a631e6824ef44539114b9bc9095199dde87988822488ca081b4182d8cb683ae6a0c2455640a83607b660142620fa8d1112087305386321119ab32a1219036221f613221d8294c2440508822430d879a088272e294e444a8cc29031561401c0d74398da68ba8c828122c9cc085a128c82575052101aa3410c85b334b484204a78a0a02ef73b06820f1414ef44303640cc84e2ca9694c0cce4da18c36727e853334e5e64e96acc2c072f359b59282cdaf443306159c13694a36828bdc5952d55033068c93a6696868ac9cde812320c97a32a504a1a122c85381e2812cc84e68292d66542193b7a1e6337a52ca964362449dca94b2a0e5e6b3f2b1843164c74a93060b0b68da0a1b5646692d2a30e09b56439586f46744361474505ea0192473606830dbec70993748283981fcd56b28204b0cd092dc997bd5081ac9ae56529ea0c9cac3a2c51a2c5298)))))

set_option maxHeartbeats 0 in
private theorem piece24 : ClosedState 218 (0x2000000000000000000000080101400000000000000000000000000, 0x288fe280000000000000000000000000) :=
(br 99
(br 145
(pk 9 15 0x4b4876a6b12b22673411a34730d664e124dab5909ab3353590707aa132618748982e2d8819d0d29cc3d5c747620595a84b95094596339dec0793268d740f398a944bcc4cc09e0fa4e2ed669833266cd74581e709c21cd3218f0da962d58b3b5353845d03ed40ce850f07d9df2b7be17ab8ec4006a48dcd5d0353144c247098da8b138d0f12a131a2ec69525aaf7ca6a16467cce691a2ee289539c4aa4d478f8c6268e24c40c6d5ca352260baa0cc0d5a84bb571b1eae55ca35682db05678ca5e1953572ae5193017cb7b3500f5d0226a9a1cb6345809972a098e1bd86a42ef7c203331bb208027225575964cc898cd834d13b5ec262cce1955d8d0aec611c1522fca8ac22ccd88f264d655760409812ec89045345d8ec64c68729531796540666320e639234140139d9a100312b52ba06bb625466a40414c339dec0d576730dc1cef61ca3509718294c028093b66a83e25deac2d742a475a94482b71998b2050ba72d58d091042b152022b1cb1223748b504a247d9de6a2b19872bdea85d8d2eca9010bb1a5df2b84142a6f7ca0ac350906aeb520ac725480b55d4729cc34016185dd581410729ad4def67b4192269aade6c640673109a7241324cb8911ac2bbc2718055d04733074a9c91d00439199740124c1d354dd560ef6086bb3b6ea356d75640a0816007921766ae2e31d55b005aa64c)
(br 152
(pk 8 14 0x546d694ba1d03795472a02d2a718bb1baa1ca0ba5facd4e3a9356269d268a69c8ba28cd18571a6831718887114b532a73190adc46aae8e501c4c027460706c46a9325a737b18c035763451a4670a048939eaca873822d310399931068cb118d519da8cdc10bb3261e51a3396696808e2564c41d398a9951102ccec439406398055d5902744ede08448e9ccc496389aba3b5688c19ae88d18b32afbb53b6139cdaa1a899351c9a2bbd50a1a0b08c274dc5d62d44109d1357181b1312b9a2a797b6f68992c2545d05956ac61984d1e4ce41dc763a54f440ee64e5106c1f6c44c44969a2d1cab1310149511394)
(pk 9 15 0x564b444d63bb262d576171240f8c46b1418077022319326435748617e5404d8e54620fe03c04988bb022c426947435906310b585cac49a8e412d0436264d44ae5577043558f044c874955d41224744cae835991135895b181081955dd5026c76260899c91d0e4f20ea68bb093cae82ecaa0ec676c278d11a68933820e8121b2a5b1b9a3a6a88dd55d02b99808ad97782264e7d74a1b8347550574a53247201a0851aecee3456ea434605c4656229a0861a51d06238d041da08c5e9e1954107654ca8a905a193b950958171a52869470f4d28d60288b2d54952a13582da5310d7c21883a3517703a2824cae9635233f30b586d48ad4600d5d1d353ca734dc1602c58ea8ac258ac39bcc6a9121bab2a1ccaf28793946435d1d5051e539659348ded1e4e6ed350354a86b0d95390e51bda729c38ab1065622e86e8ce43af94689a9aa798e441d14cb94342898acc4498d49744a98815d420656a6c4b43206a8cba1750512e258c68e4448ef3b41bb60995d0db1891acc9e5d2858b8c32f247435115886b077a9e481b9203724688ea0935c405c48e5a8c34e4008a317616f1adf1208b9a96211868eb1c6823332e561022ea234d01adb16602caf6cd914794a1f49b65ac761a1d41a44988cbb6144c4463941431111ca832a2b0e6f6c216c8dedc915392144340ba5152625a0282c0422495a90d58f088244868a20d344357504518c5412d994cc0d3ac06e48)))
(br 95
(pk 9 15 0x664871437e6261274b8844c0756508ec6800f2c0ed8c4f342502508fe2a4087325b24e9810139db0b8ce98131c06731dc638cc90c45408b0a05c5c603b0939612c0794cd09e0d35841e2c2139d8053e604d8e683205016694a9dfc82d88808bb1ea2313cd1d12d1b56c01399a87af35271d12c1d005c418e68ab076c58496389cd3a130620ec246692fe45a04d898c1dd0c03464b73a085e2f486a08a801e1b58822a02a1a3a0a11e19a02223a0d4440909906286c4742418476c634eb7b7180044b034244088e68ebcc238b479802c20d1903ae392398588e86ecbc83e649133aab0db026e3d27d88999af3b3cb05a309e4190d012d99af3b200d89012e3b1cd2d5507593bd8f20e81a32bb11e5bcd01db8aec5d87486e28a9639b3a795d03a63033f25d9460edc4713e7143ae210e8462874c4b46681bf39af2ba02a3ab1bd3143256f14b128cf9cd31208c56696874a123c1d286c4740d1ea3ae2432a89af61854416088ea220969a554cc95211914628842c23aa2e38d809f4dc604b31654641de58a825808f301bd8018d1432a3212f4632002e273191d7a334611ecf6c1d4e72a3ac140e675c69764d1a9d32a216e3611d16fb464035e60898a83db3a6480bc2230231854432a503546661424fa886819791440195288)
(br 93
(pk 9 14 0x2121b235bc100bc68414f27303896828ba2bfd8ae1034a3260b1a0da879a1e6c479ce8e65e96b8d0af04411e7047988d620105b9b0b3043aab2b30c6d712b6635ec78e2c68552f677343b435b3981e7042ee0bcc097b163609c3238a0a436b13b41104015ec6fcd33675aa0a1a268e296cee6472c8400af79a37ad618a5a0a9d882009f6439a66dee942948171d119015ec4129f6c5585a4880af6108e9695458d288250c8d89634a10d2859d119032211165b9be2c1b892c4106374e8f1504a1068e69224e809ae8b8c08820b645555b21708d18140f262051a79868845ec886aa9c7325188120b8cad9a20dad81cf2c6b68b7420d6d81a96e1606694f350e843cc91f99aac9f65e86c69c38aa11032d4080dd6435020686a4c8d57a82334d646168d8b7842f664e6ba191028591a0ef29ab8d6cda235b5c48f05a4342103658998d2da138ccf460237952240f9419147971634325090a447135469c83224434ba1a913326b9a730e656830bdcd62da82d8d6d20481394d5c4721ce06e3223d41d4cc462b00c010e49135e10120481b15d1c303b11cd8a74c040d405bb20484e259206cbb5709931e7d306b5d910d7920564c4394850b069631a352963432cd73645a2207220cf09d3e5394cdbd28794c539808aa009326b9a469c8f303821226ab20291a0a06c)
(br 91
(pk 9 14 0xe68696ce82421a8e7428e7440a8c067416848760d67544b60089aa2d5009db830622131794841674ba6b0c211a09326b01d1a4c3a5c43418c35d56e9f96ac2e8e863a11229319388a8d5a881aa23a5b50725e2ba68c461c54442d0785f202b84e11daa69301a820ca8809d05562a6489686d89462f43546a33a0ab26029d163530518ec2b6b02806968498c212f424da8b8e810f25e616ae1010cc48d0ce80b8c6a6a9472403355e831acd43e90c9991d80866433e602e01184061d92c5b9d847c04010d7e6024b57b3213754661c8ccaaa2144d421190a3aa550c3ca426aa2411321a718766ad586a16c8199090a85bb10ecb1096a80dbdb11d091cb990b382a6a3b3a4d558258e433267c4c7961624c8085bb10e2026bd29a396f79289ed0eb204243b0505a0eea9a9542403e9aa24486316868354d264c6034e674d64ce483a28cd62fcec64bd17b9d0486341e51b61c6e59fe0a06a4b4c90332395458484d474718e805b8cb65d0dc142420a1c48476a78335768e9a19562ac0175b473306db52e8be3d656722d77b0733ada14605064b793391983cb6ceb240464e645090808660dae2e39d20aeec82093a0ec345d068c21b623b7a120320eded8b68215d03be5909b4352c4a1b11d2d9d09974090721b92189e4c979154190d093e4c616437e4598c4e204de8b4388e96ce98e661b62482e9134090043424f3920b43b324c61a81a7392f204833cb01564590d593f262174)
(br 87
(pk 9 15 0x6066577e735a3244e6850420c49c40682c71d883a049ac8b08bd0df90c856509864410c57f2912ecc1f948813244151dbd64922f906f2f241966a6b304d66bf2c341074464f2c8935c48834467c8c8cd89716129435a0d7405c033913a1582b39359821ace44602ca54ed0891e5395d615138a088210e644cc4869c454649a86b1a9a282c21ac05912e202068086c16682c21f9677d8a13886b6150868a19d1c41d90ec2a2a50db84412841674068081408fc2c218506760afc450a09a80b050e2024130504831dba58af04388cd3589e10a9883594575c40a85a137be1043890ba1aa275b09a270bad1238a886261f58960861a25899354139d1305e2c20862ac2710bd0d1d4156c1264a0e08a182ac2b341082308bb93c20d04ec2057b3c102186e0e886c199ac64993dba118283a2055358690c137a30b041561b10a151613aca5610d708eb0540238a88694a12c2083a50d090a20129584340e4d574a3184c10df182f6c1c472b6a8b0e8aadc402ef62f9a9d20e3d3a2b5ae83468974f938d7415105c7a767242eecc0c75558ab758d1558033218467a7240346675320149d4d7171828544160c8e203a20eaf66a034e464190121b7a3aba64e091e789b2bb2e8bbb345dc9edb86c40addb327e4c11d1767cde974b1355d97a708db126abd64da83487cb04cc40ba5380821d0c20e4b8ae80419175c44df1f99a37109d388c85dac9a9cae8bd10f2406ae9624e874)
(br 97
(br 75
(pk 9 15 0x9ac8bcf362618687a20874305ab24258ded436d05dbccba1082c147182dc50d0dbf6b3f20ebcda215484c148ce470e883318d0458e698e76c612c1d5d286ba79963595d0f30e56606844597ba50d074f318c6d1d034c1553581d71554eb8c0b21bf23a632240dd298ce41c61d207e445fcb898c2c60ec34377a7ec215de17c87097b3b9a73f90e8633cfe40efc9055b08636e2a08c23a097f39a3e45d0d91e19d8a39d902589c8ee88da4e8e8da0ed760efc8287082809239a6d71015911df91852610dcff90f959313903b620740fb1091b1611f31bb102186fcacb14a7d20a3553599272369c3235bb5cec1776b066b73b7ac0375d8bb66c478c8e19105010583327602198f9318662ec91f971146059f2322c72202e2825282c3ccb11d7c954727c922f30cd820c8680d0cb67983e4)
(pk 9 18 0x4d725e672224265c2c00444840449672c10b7f31cb64c99f33991591e2911139b2302218abcc841579b4d5904d150230295ec8a705ae58ee860729ba2e206d87260209598889d2e20c56776110440088e4ccb10922f36d1cc135b52624c1ad7645e61979a1350ca11896633143391999b1b28582959631124414269092c279ac1611cc1262393718bb24414e538c91198e4025d21863f34cd0969139f9839a983900674b7142302f32101b17b23c282ba65d6c0ec0d718c8a303ae3208555d9181102408ea45742ec881b22324e644742242c74f31120f28408e9a3591646d411d61719a2bdf0c0f08dbcc5ec542d388e81d4de5891225b4b604432f434743301a1cf2dee450b0d1eb03c646285b024085a738117a1a3a236220d672b2ba65968bdae9962350c4899a835d26bef46aa19ee134640a4409a86db21091134873747d25a55098f1c085489aa8ab09839ba828132b630aad2a56b21b747d3ca1f874f303a746aa3236b8f298a06dd1f49567899b02244e44ee696d6d0bc50731d5d3e40eb0a0b8c7539aac286042a730c6314863192236c4e2a0bcc0eae841c5c9799e230ae82ae4c8d08cc0))
(pk 8 13 0x674d4e54684e26883ae2a283d204426284a2798a29a2f4e5e6a21aa338c144752603d747ccb6c208ea1a8c3450464358bac3220a83262c8f088c74cac46890746301483286440ee882631d08e210f15742e8aa039322c236887465d835c8b081421610a33b49e284d1d65cc23083a308e9e63275c50618461317aa2c2ba0799631542392686b91610c800792da623a0e922c282508022edec8a0b0d8c1cb0a8836a8aac2880322c282dab1fac1c903288a2da6290b68499b4c52264716f5040103423122737a20d085a1a0d4354d6151c9832423cc710149844b8b2c02002cba53cc5d1974a1cc)))))))

set_option maxHeartbeats 0 in
private theorem piece25 : ClosedState 218 (0x2000000000000000000000000101400000000000000000000000000, 0xa88fe280000000000000000000000000) :=
(br 129
(br 95
(pk 9 15 0x29242320265ca805691519927ca3843400caccf84168cb957286961b59c3a3b581549d0c004b785164089a32e54308ca280a136ab48036b7088545d549822a4c6912c75c0a8c145411606736a8a3d91720a2aa3f0c51830c14518535182ca834d621514d9455c881a2ca9cc16dc92bb2053242d056cdc895d90d3531505b9366e5da0198110b1921019572c25824e90501ed082dd19ba9b3e200a10ecb0a34b41526724ed2d09e366e5d417256308a7bb2b3987c8a805ed29985c24ef49d274ceb27c45ce480861257da430a052d0099d0515405850302101556154f758b3a8018282d2983982802aac20a60480aaa6f2c744ce3464bb49a999e2433273234b405ce63a7b4556103b328d274b9010dd842b1a2c6c202cce3422f64aa9a0c20a14c2b322c632028b9506128a34020c80caa2ce5eac9604b0145626331cc308a64280ed6117b2c2157985555b0819a673b0)
(br 99
(pk 9 14 0x242328b32d95d9263976634049500833a112a3af651527db05a15005020296f0e0caa76d21305dcef5404c29a68e545b496b49f8414c45299169316c2ef081ad2709b28b2d9db4a649514c4549b48bb395a676bb2265d92a2d65bc3326185d35ec7bbc230dd4186dde114445499cb630dbe10ded81b41103620aaed0ff60ddc92d42c692d068992de104596caa7629a4c2288792d21c86de6986c938687f3168860a65b02228b91135905924180a6b01ccc39882b514481416de8bf66474fe985d6112837ef4b09453236e8600f321845314615b3fb1a2d5d2509c5b665cc822a8ecf6b0d744ed84366e8f3b5a8c30ddb2158672e2196238d1db610d84ec299afa684c2dd027a13b5432a990e64c889b2cb110159949af4cba988834110441a6cb4a4fb59232ea622192cb6111382015169306145b4a4f74ea32d03390cb11728935e824bde51261aea7321a025164c91343024e9090541e50d7c221677aa82cb09998699069333b2d38634279680d2989dd0cd67e86b21682c37bca4ef94028ab48996e8a3bb0a726cf6943112691505e11c2c3142709ae3436a9ae93406cfd69288a228c2f29b3ca0d153e5891ac01505843593b8511b460c8cc36c)
(br 131
(pk 8 11 0xe884cca0f0aa62a225c6a65a02a052550705b60a05a420ca88844982a760032b3a425a14499e1413967fbcc104e24aa8a0bf46444932cb9d2d325040ef3a1b32420ae40a30c686d14d526405040d80214e354446e2225c4b44edc89989255467473026267613a83390a27ec6a888d56aab584ede8b56444ca882454c9337b536d1c24abad4611aa29d449329575deae94400868758c8)
(br 135
(pk 8 12 0x40796478484234101b2b3b00b2990e7658c3634464358ab610d8a1ee819ed998e68a277439996b4a9cd33114aa3cd339525485b1a2c84c204fb594ce61088b610544d2ac84999b36b7992622fb410f742fc914505ced6c28ef634236f7745e88a8b9dee87090e7611bcb223a93ed4d0079fe5301f45c540c21b277b486377b5924cfb5264ec932865a94c76e4ed3f6e40cf6cea6612286b594e764ee74214b7d36bdd013984b5b74b596e749d3b44561b5c2f743af560ee8600ea19ba11b2c2a0afc96a552f6d7f475daa30dc0a606a8e7411ff22d7f725460535192a72c8e8cea548a1d176610d8857121558caa6082c25084659d0ca1832bb553444f01e2d8692ec914561150d811a4ca58e80cb84)
(pk 9 15 0x63797848414b554fb3bc1306dcccecd92d58c0472ba0c5ccd0ce44985b3a58f742e4d60a030827482a08b4d606424d6410559336616413174308214c84d6020a99254630d1d37b9524c319ee5a1d24c430efe98e8b43700aa1014055af74234c9ae153bdcea4c18e8455a84a1be6c60d6020b2a488690a4a84ce85acb0630dcec880d50ba45422645c48355d4e54020e927454c672076630d1220a748281384828008660d184043633932445e86c642404df215d0406ed522004d61b6ac21a98282b8bda99ae546358883057090d8d72a327f20d8152a642090506e64d1410aec0a0a76a2aa3051ae1966ba9ca81b2241dd63034d72a51a0ea60b49dbd16ee8dea301096dec0780aa2e4ea802cb426c695327f2004318c36a1b1145754b379dac127ba08ff959ac82f457e51435d4d46068b5069ac22ccac80b24a18092637421da964a9fe8d7621ca83b28a0d8daab19489d32b0184286e866ac050d61b85166418428b9da6aa86d4d9909aaa64a860caaea62140a31c15c902f0c56215b22293323cb212097a709145444d20)))))
(br 131
(br 95
(pk 0 0 0x2)
(br 117
(br 91
(pk 8 14 0x58514240436931aa3186c1a498c9498088932d64e4b905c264242af20ef530100216ec4a614cb5312c43450cea0cd4e3b11fb921ae668210435d8ac9e6541a26567d60cd28f5ac94428fe816761072413aa297f66724265e4b21c544d7f596014c45429f4855fd558532d4c4448094c6a6a9a874953240472354c8134a53d5051542b22953991e42985303544142335a8d556a1061be5186bb108c64b32a36c9941ae44ea0e9464d2cc841aa62ca282a4c11b2cc436930a23b13b1d132cbf9039996598e480ed8ad40bf585dd88469d2742d658760e9a92a359d32ed42468a626b1199201802d5029136baa0d662144c67623518119fa44a0db6020)
(pk 9 15 0x4d664d6b2cb31c93905dc90c2a111658a8b12467222587a5b5343f48338bc8410961310ba73f359508c979192cbd118ac80e7444dc12b6326212ba2e28a004bab211745c73461153340149e49743098e485186c562eb245d392744f19ba2e261184eb056c271185a21d1e67734b4243b011f22a809688a22fc9934201132122b0d3099233fcd0883c236672f92098260d2905b4229c8e6368bb93dbd9fc8cb4d03672d561ca2482f915182bd1c82a33c93965f2c609121d3906232f24e40433104c13582b8901b12528360ad87668a120491202e8a885381b8858f8dc478dc41acd366abb2dc438965fa337e62584fd01602a223554988a5d06b347660a2065351450a20e46f1ad5534224950541298a20b49aea84c103984944b109c18185d35d080d6c3f2012c6842882848725284b08612642786967402aa950820ac205305415282c4d07744cb0d5188d8089da2a8d96004872a0f345f928ff5f619a01184e22b003534551836411741606e0815c641b430320d39294bda9ca80f0d0c861b108a1aa30015d1d08e32cd6a372c646886c48e359053a9869f603bd4e75466d1d1923ae30e44d551c34b2a0644572ca311574cbc1077284c2daba1dc7624095090529b8d280882345c5441893b3980914b1ed879869c49da10e7a20067545541df448311405410e655177e5645186a8428d08348a4ea8ea6226c400aace814c26cce904cb0b4bd5551519a26cb0a4c818c21289d56880d518cbf905351aaeccadb341ffe41bd10501449b084fd96fb047f90cbf90a3a27d893a9b0b2c3086d968182a344343b308))
(pk 9 14 0x2929a3a6ae3eb8521491dc814b93558633084cbf587915b25260bb3571108f2cb0fe6adec2872d46724c868d6c40096cbd0344f79146f22ed880c86a8de4b172d124a84ac9ad14c148c91d29dec307782805d905d8ee471259165261cb918ed474a010c354638ca84ea81d88c2cca848a53924c05109b676d05c5d21cb8ae415c48d624dc4b238f499ac1fd027a0b88ae1d83a3b588159c409c345712658724210a24611d4124c2c98ad4721cdc893a1884215c8c3413d653b2c563a147331aa1d1469f83441610560b92a4c84ac96ce829b63a3966885b2ce478caf3694a7c9ad968a226e43f4d01c93474bb2b632f1a53d6036c7869479bd6096e94033f2e10b6451c654b785ab5506ac1067e4b129969c2412d7f2187e44519064795db13576f24c91647624f98903af90d2d88a1961b1235facd70f9718916516240740d191c65445255c41db1616d1f21c425079d050c9543a00aa9b3a54484678d6f0da28860140d80796f883202452c90311fd6b2114b1aa8d5a2c0c470536e747ac5184f2d3c41d2d1fc84819e4f9047c10504e809094423074844ed44055405a50460b2128a333a16ce81481fc8f974968642d14676f49da282879fd13a02618e4899d9e58b08a12333a21085720b042033a276f464448125a796c8429dbd224)))
(br 121
(br 135
(br 159
(pk 7 11 0xa4a29cca83687da80e23040c15c0c5a8ad74365e8743995818d226895094500487c3ba043455a9cc48e1dd0dbf6103459dde9b4659c9db0794515c0ce4658aa722d734861c9c2bb9ad21cee8690)
(pk 9 14 0x5c79505e5b7a514559e3d291558e30370a32d4a369af4cafc4a9809229228a4290a729ac252d0c899a81f832122faad1312f558161cc4d3c805560169af32261093791e4aa50d36b6aa0f2e3154558c80e6de4aa10cf222bc86c016024349879f19138dd36b0350ee0c4549a4450d26013c8d4010ebc82192fba1bed89305e402ce90586d436d1bb1906c3a5e416489ea62a524416156e87905dc9ba1b0122a911d1b28a320928a82f2a306fb58221586ed0332a7597651872f20b3641ac2fab8d341e6e4052d82c24049725adcea84a9ace82ad40919a988234a4c228482d076ac14360e871a088255802322193b8188610d732d4866ee0bc822aa8082547b3037e2ab035c9146f10d8d909610d806c24f3f203f154d535662d4430dee81aaadaa6a88630f2bca0b6f8aadd2e30035d55848917c5c63b0361c617fa42afc54b6dfd0326ea2ce4850be4350c02cc44606a0bd282da03050e17d43f1bb22191dbea118c7240e93e9a488b6208560081fab21558551d122458127282851888bf2ad86e274aa0ada0d25b858cb458cc1140312515c6d30301b110d4356985075162f50311454d505b41581b788e30dfa8daf1558531180dee89d217d5461272349d632c64229cbce4903056518120b0166afafac54c59c65adcfe815453488a62a52e445a29cbce481586654dd2e6d7f4bd1a9eaa362c10c5ff5fd11766547482805ee86dd22d7d4f51d875fa85345f50))
(pk 9 14 0x161f9419199449cb62229b7a6f4312f489990d5a9c2228134989190d05675311260bed8ecb20aee91db74842d3b293192751a4462b02ba849ba8c4158ea7290848236922879896d3524d140ddc68a0ea8a7884811914016d8911310760a91475190d29300a92d28a93ed88b0d5caf20117617720823a1250fa79426fca085340d728547941911dd0dbb0279472849b46d29437643a5ac8811b49d7461d435e509adde84ca0848960a82a7284d6d54265b505c61d517c48206b8c1504945a569648ec8b03ca0c894ad2064e17935accce2ce487921eb658396580db94cb2c1901389e5668f9410d3890c21862757107109c48750980cabcc06b124d6b28a333281b2c7965a4c1b8731960ade7c4bb3903999498f2732d45a8aec68b690bb2b790d00cca80381b7a3215bc85d15bc8690321a8a1b796585cbcde809a9f4ac6037ba2e6d69422da8ec0515214090a61a1b4105042452468a72224321415812b52e48a0ab50421a19a2c22cc8056915096cbb74b108454996b0b6582094c2434eaa574f69da1ab5419090d0214d3519ea8d5067944996cea06435ca14c16027136a3215dc8935906232f28ab94583a8329908764640bedb880ccc4642b3a8348a88ad5d40ac45d9190456920864b22c9ca121bf238dcba5f2051d4267c99345358141389ed1cc2e40724114777b7b1260bf2a1bc270d81b8b52e49535a2f8b2c09822fcc486835827121a110760d276b60d57b9a120481bf20d8))
(br 135
(br 132
(pk 8 11 0xa2c6848ac2f06623540d02eb63b84ec77da5b3550b357db0d3da1d42ced3e4245495056a3712984806e06c2348da61f50832a53185c6da0a6e20169329808eb348021a185568441853711cac2a1218d090160293038c684802820590c60908f200c6a8d7b104469ada817aad39a2d62f434b5d52872a254d417ab9a17610c04161a02434c16917a04ae82c519dba58adc4cdf926895aee680866aea682eb083542dd1a4)
(pk 9 15 0x1f9458d611589e959b54599f63d6246e8556404b08a81589016708543586cac6de81228e34a76b5a9531e4567291a451845516860397eab02e8be39556434311635c7430023745f08ae355a0e34a19bb0b1a2310b0ab0ec0f8a1a1f280e14c94e88b1bba4aab60b06b1a0b0fd8d55887920b301b263774e5066abc31137432637753a729e4020ce342ca2c6ee86c11c294c004d22b24c1c9aaeb371a42084b58dbd035559090b0bf1a02cb5114566a09118191ada842b0a2b8e34d724d265c2c0ee120ae87b2c4655e480da6a82dd005960362bf5064b27887e820d565ea0081add86cdaab6e817c3639484460091a6ae302b0be01084d684e36a37634343885345ddc98d005c408dc5c60e62b1cae20b5ae348d1471a236f450c6b946a38c69a847ca3940495351a48d45c938c350c28bbb1ae38588c05641350622b1b6b082e3234e9413515807d911a06854f50a91a2a2e81a024229f28eb228f253bd042e51c4d48446ab0631ad2cd65869009faab8d06c2acdd29a3411aaf94e445659885d354c6d42a14b1d8de5c188a2a3948a0b28a631bba1b046351fb1a3499a6a631a3a1c9a4fd234f262fde108d355e92a6a79dd0313555c69ab3305f114471a1faab350))
(br 147
(pk 7 11 0x13535b080a2ac9897a31d563943159166f359059456598b8fd603925a642f4ac6692c959f354c85a12120b086111a6b594565a4c54c47c83771de8ed264c24997b3210ed43601b53a571b08ed4528cbd00457a5313b514295c6768c36ae501212f46238cc4027cb74a550d15ca022748561b5a52c9f2a50d0845a85514729ac368a38d0608a6b550)
(pk 9 16 0x4a71a6b610de5dc83101aacf18918f92cb02ced42a2281a432a5b0363fc040aa8c6fa5d4cf1832ea60d859b54511445b55982db500b3b9a619180921e5185079408734e20690b6ac245114b51e58514d60279acc02ce8824c86849cae1396d4b50d00a1a710904535815044cf29ac0a7082a0a740c2f26b0d0dae9631b5370c4189fc6815318de55e8cbe5391e20cd66ab31c1f80b8871a6594b036ba2ea851a2e86d97eba9d88b51a49609e78aab2ee60c7197eb31c1563431e67cb729e22d566ba1b7ac1f83315a34690c695626e9ca2f86d744b1666a2c40d92631015042435d54a1888ec407662ba2301b4a13a1b72ea0edd6f43a81bd50d22a6203634ea8301b452e8ac216850635ca5284c69342d795b38d0afa7120d98aae80a98ace96f99b34c9727520acc709896ab301c590c48d05010d0d9ca5e86d8d4c120c45427561aa8ad20e849da85514d2196b2352d4621ac0436a7cb06ce5b8c729088ae3a5076931d6166d436d2450c5c693a08232c40a98ead1526350d44f6581ce2370c8216663eac114c62418ccac45eeacc51477da0b32a63318c36c4036c431b13ad6b1663304849ead14c419c15453116a20acc21d14240ccf3216d56436f92a74a71ed0f945294345aaca2acc114c45567a54b1eacb1ab724113200f29ad047243805410900c5288a83b2bd1d4169438c5775c4838415054321034464288c03457411caa6050b2933cc79d4c11691320a62820cc362159035a14e565828d662062cb159ac24dd6241666b126d22c8f20bf23169208081190bf34259286644e80a4343439501716657a44af48314104642d0cc90904410))))))

set_option maxHeartbeats 0 in
private theorem piece26 : ClosedState 218 (0x2000000000000000000000000501020000000000000000000000000, 0xfe680000000000000000000000000) :=
(br 125
(br 156
(pk 8 14 0x584640425545d553c9ea21006423dbd5d2dd2ac6df914f44a59f23ac76a31f5b5361ec694d00cf2094764901a08026b0fb3580b22cf5dd5c8893a416913445ecdcbc9e8e97d1727b02e74be83d0cd155618bc2da9b54c19a6ae64c8088b06664022126446a6196e63eb89a6a6215a6a60e3722a7c929f5e6d583220b6be8646b9289d193b5a4d9690923adcf080dd61e9b25505c6604233131104a65d91d28238d144485ceb6441d94904511123e1b965172caaa030f9190fb65b9796c883b21249444151f507d4196e7863d6edb245883c39d297eb3a6c8c8c119e90363e43ddd90494921b09b1908203250)
(br 93
(pk 7 12 0x129bca29b4352502594648b3da942064a320242021b28c81903d944401410035225d10a31260209697d5c421193a8210119b5ba97b045d4821c5b4d40ca480c3d445f6750dae232033f2518048524aa68dca495462897523440654822c57cd886ec7723763883668dc80c1b0)
(br 79
(pk 8 11 0x465e5758744d11d86b75207f2134970b3d89968e4c931a3936d768244cb684bf97ac2ac2c8ee4549aea65cb758466d8424492e401e4977b61586c604985ed0a925259ed63f5058265da4bb19080f6da13da12c25a68cced0cc04436eb7245184950a9a31461b962c2a6824928edd47082acaf25506a62f0cc956a6d60c21b45faa68aaea10a9b432b619556e424c2883076c24ae2386d6929b0240dcc894993ec29ae524418937237aa8f22a1c6d64a1294a12aac2015b93842695045c8)
(pk 9 13 0xae86c9697d4258c2ca322480ef6f617bab1906432b692e060305b4504969d9e10038517bf2410336119f91a2ca32b179092322d64a6569792060375824b4f087dc50cbf241192e42519410329299113656d1941018b1151b279c182519490329203791325c8920319792c572251a6c4378b606595e40600d3a3c962caf2033899288b2fe8c8f23aa4ec80ca0b2832fcd8bc8417900c41bc9724226c4919211a5344c96b6569792587354df240c0773dd0bd84f019b5e4125a506c42220c238a0069b0a40c62becc83d7999348e7f2094443446524caf28200c6179162ca82b94585c925842480d36e50a5ce968620dec34e088234a6d6e142eec4195a48afb9209603bd8018fb8a837ed4c30de80df232c3d45410253d110c2031a36292d201a6bc8f219505e4b9791902406524069b72f22097a195e7849302554bd16c3d01a4c30f8bc96fe41e406048f212126e4e2d36b16c00d8469611bc1e476c20780c384656d07345852a76496275b234e2b29f5d543172926ca49f515260927d650daca4bf92f4b763f20c83edeb08191152662fe8))))
(br 129
(br 145
(pk 9 16 0x2c20232aba99ea26baa2f86aa094a1aad160ea9b252f64a81d4c4ec2516632f51a81b191d5a41938417e4f5756d89b4d4ef86db03f0cbba1162302f729b1376b172dd095669b3a8dbb5fe8173b4f30181a74dd4173f449fd0dbb5cc95527010ed55010f3556d4cc08d9202f72fd2467a06406a6545f3d88b5ac8986e21f69a8ed2d61bb67cb1f2fb0d5cb45899a49942b0b05f5596b1e6caaa1755610ca99539c0d7b0650940c36094d537449d64aae542072a00654808afcd0e2636c354d9cb59c24f3858093cd17da0078ca25e9baa2c2f9ec125d5160925a74dd5545f1d07ec244a929cfe4ea9250fd4ab03982a4806fc8ab6c5f049bee690d22bda274548602aca4ad26ca28aa8bd5b48096666a9b007e43cd5f350d686ab003f20aad9691d4031949525a4819ea1b69d193bdb030aa6ee0763130125ad208b49693f6552666ccec0c45116835cc8c06e8412a4b4eac4b9a8356704d0181b2a3a86a9b55a2c3aa2f570a0577dbcdab0fb117ea359bb559ae54103ddfcfa92b3a558458863cc4df5024)
(br 155
(pk 9 16 0x109016dc943c64aae0ae4f1154d77254b043db4cc85486cc8618db540ca65e86a9a267931b2b264aa46dcba7b43d18b8d3d1d3cc959ad3a052846631e489195f7342834f09e8ca4910ea6265f67747f40dacb3a27596060f357d95c31a195c31a1941437f642cab1c27a14e346631b6854df4d11167584cb03d10935e8bad20ac26c992ca1a59556e6124fa9379d4cc598c7c80264b2aadcee404e0a1f4c202f31da2497203521bcc955b3929d8fd9ed2b05c3eed630a646985a158464c2c1aca1540a92bd8d0a90df9458531a48d050d2d6533286c0ece86569052a9f224b4f081990bfdb4a4927eb3a0478d548f6c202328ca24eca2a404f6f576b240d27634161d1931bba235b426e7b699940d35f2004d47aceaebeea41a5b5db034d074ced060a08c1424bb634640e93a69037f5699916cc7f246a69b4274031abdee87482c4ea4d11906441b7446db06b617092836ce8d3ba1a7d574b6c21d2929d8286d2dee8dd27637d5d28306abd3988ded07b4dda524f325a986c549f40208f03f93e84a64d276581fc8a919400d4aa98f744d1ac81fc8c92fdb443c5d26996da264d724251b4d44b7b61327f206b3a549fb69493cea7842501023b2c0fe400a6ca912721801a955e58c92eb969a0d664da0e81b84ed3bbf230c28c90155a92f5b42a4f5694d2abb65483352c90873aa9368ab99004692d9a924799289d355e8da6a1b7f71af3690471d16c66064354d0072465218471eb3abb0a0f466429167486f3b7a1d1a5931a1379d1d64cba34b24743313a831a49d418d3baca3743761173274031370c7f8)
(pk 9 15 0x111fae8f090606b4f0894ca54feba5c30511bfa2536c25328d203c206d745480f086786ed0958d9d9686d174363a78434d6324b5304a7eb6c6da74d119166358335203dbba1ed92122651a4e90c34d986928d58970949214dc4873a01a4ae33b520fa11595a47d6949a2f163e44684e0f6d3c24b9945bba194142591b88a95ea2c4586b2595f0ad43454cf76d4c903249c2709680829a2066a4022a404c681c6c3f4e2d10692de836feda78434650d71a4aba708a6129a8647e9068d0d06b251908acc14c69dd1060caa9ad562740ec06a43513b92d65349bd81204a7b75610dbc2185c20a249521aba4a18e678469468d29aed2644ee8b0c692aac0a60d250bb1a4ac270994250c71a1a837a90c2cdeb2b3f40932b481a02e37d468c9725234ca094f66a692fc74f084985234a6630501ad85664aab065b5561ec010901b750185a1831894558eaaa8180c7b0253dace840b1d6560a54c5f93e631c202c6de97eff4b30655638576d2ab76c06414709ed241435d100414ab8b0b97505c0d6daae0a2463a4148d3d033527b0105013d20a2ac46f48486d085dbd326369561ec0454ca806e47b3e42446dcda9d209ed46d6582431848850a6037241a8495d90c7f2124989323419f9e9edf50113b2b1ebc3ed0e6107ea029282506fc8)))
(br 127
(br 68
(pk 8 11 0x46725c4047adb197a4346d9d41e98908654102ba801750baf2da82e2650e3412349d6551903235b44eb2a8c73389a254f68087b0125826908d67b1b7c4ed8507a7b0f612d853567e27b062ea14bd401a9349ec18a08fb519b40090a4f08e3d3410ea7b022d24d3e4ea24b49ecc6ea620624d0e63288948420e94974299d174117971a0b493a1ec04fdb289d65296918252730e253320d27318a4f6a361ec040cc638d83d9b5c43d1e5c5c7a282c23e504042e9d283a2da9d1d60d9c3a214a7bf108ed43080ac26218ba994e13a89b5982ceb3a65b082c21f67705c7b6068e234a49eda260952ea31324f48d6d0d3da9b0ab304316f883d98a6846aa4)
(br 152
(pk 8 13 0xcee0aedc6b72a4a80300682a3950399460eb8cabece71a36888149ccdb831d8184444111210712111097f2016566d04656a32c60f854cac6c060a1ec31892623b853abe89b01a03ed46c009081b1f4f41a0c92c04f6ed6100ec040117505b5f4f634c1064273d05f0772a007832b4911b75217b476d8c34bea48923bed0840c8d2927b4d31236233b4c62c7db0a0b0c6268bb2102c821f422627a650e60d2cd840eca4043280486c604233131175011a804566e246cc42703b21d24124060072b7544f05240c5f52454db6363aa147a30fa27586846b68db533d0)
(br 145
(pk 8 12 0x8c92c06a4f6ed1344901c0c32eac93305e24a80d4dece68d81b992821257b6d50d4824c072435490926b520080392ab06ac2096dae2532a008ca22821661ee54b38502e0ec04c643033490d1a480d3439ba86511290a41d613c4719d1d325db52045d416029a248ab44c52baa480c01194751d80d921941105b0acc7549690df641a803d3d90ca32a4855b0bcc05668d8b3004291ab88f5d4105d746034d12b3cea66ac7159eac11b68654909501a9bdf4d041d81b9cc633a69b206649aaac32cd4368e74a92028753bf9182bb324694dd971066312d04376c14e2c10b7b7c40069b5d0135f0826aa406360554d9ac1cc)
(pk 9 15 0x1e9196d9d41325048f7995e883c86b3d79035ae9e825be61de641eea4049d649e9ac2a7240439ce85df97cd044bd0405a641dceb2505e40d01b1a019506d7141d9c1ce845caa8c4aaac4b2e8fa08da4651f585f61e8680561708c21ee747431b0bec023b4d61f676847660b886912507b435f08950db59f71b921463adf20ef84719d2947bc21b4d67a32f2ba16cf60358430accf6fd80c2afc4642200c05960011195aad13410104273d1989aebc992044b319557c31d632ba033e21c6322f8883626a59133e713175933c89afac20d38822f31c455b888b483d329f47d889f5855306879710c2f3a2d22743232a8da379d103206bee08325b0fba989d657108f860f8558e2e31506911b2bc87a3e9c40a0cc4c143e87634a4a698f4cb42366b08ced5992c1d90e2580b6887df1045e4623ca680886f103b52da8a9010592d35da035469295051ca8c6624b01a03958649d01616c344eb282e881d0d1f435a6aabc90c60de40400e64808cb8dba88d82a327a004))))
(br 133
(pk 9 15 0x4d7a27a45068c8087906405e412a1286863092a53a12288a08b0a2bc8a1452984529810b2d8849cc63097030deafc401549c4c1492a53a1022190109015116569452d9480596ca46213a528a32516266d1462d829614558942452848a3ea296da5930301e04a06da0374dc0f650a306f3dd46531e6d5812db518d96929623c0c1e465b1e97aee8138b336c1617d4607b52c9284f6e904e43693c5b61d28b090192901508b1796581a37a7240ca7b0296e77a403f1a5c9dbea5c8c2a1194b622808417d4569650d88b6d0137a2eeac37ea1949dbd0cbead21b22c1176ce8e9051b446048c2dbe2f2b3588c1691ea09c101b43d23ef0410e847beb520fb1e8ca22528ad23a6f311658faf69720945895a11e6d772e91a4960c42911456912a79b174dc4186c408da5f5943423ea06f7431116f6060346511292da2bd41e5c7a6e32d8052227971e9054b2aa9b6195c44441888457d092e8342c6e554f52e4)
(br 137
(pk 7 12 0x584274535f4760c91aadbe8a531104c41a8b0197d41f5052f21f507d6f7566908ad29d02729515a46885362790774a114a65222e987d6949d4cc476113466422dd54391864d160d822fb13ba2eb7a2092732264a464bc9262a107b48d45932934584982af2498a17d3d86b19084641ebea0bc997531934a0e23a7d148fbea14c935e824)
(br 139
(pk 8 14 0x26b26df505b435f68b0c8b12e9bac127c528491431068282119011d611106c4a5dd3d8ea9a7b01511034143ea082e894db40181afba180b8ab28514d11914a0a620d7db2868b749dd1057901a189ec0d344152507b614241a47941697694aab19419552c42594c40bce846ce8650667705e420b68b1019341da2e945c80a1a22190c506c4320a4445674061633a0300c9092c040c4442911210)
(pk 9 16 0x111359f684f62a3334869655e93a52106d2ca62274a434b2bacc47d94a28620378464cc8a12129998621910514a40a53015558866909b69a9a484275949d349290c92101190eb51821010d2eb311f69229453c8b60964e855d6518eb385f684f62ad20243441106caeb69093eb62d207a02a4b6c656975dac46ce80d0c4d1359e804640ca0d2c5880ad2eb02d244684d883e958494e80229942436220882f2eb2342105db61a5e43ed0a0a286a8c0486d48e328c0d1902a7b19b48bad29908a1a2a43562069cc291076293eb525487ba20e832ca3dd100b0143504a7a2a31a28b658543eda595c622ef514031a545046d22a0541908dc606594b17109152369bb2818b2b8c10745c5b40c72454688a80d8d6d1a4b1658d0d1358ca48680d748d008ebba52d04060a9ec0f41a020a69282031d6e43c834290d49a98490840a028ca484c6804328ace848eac900212aa0534941194247602522c504410125a3cce821294581202498496915104062c5942454150ca5206675970554958a8e2a5809416d6514a1a13485136d0f206a4d887619525a41480a1ad293da1211b72533d505f605ec420e54005f628dd6490eb51b6a1640e260a763d2548a12119013dbb6a440c66030b1018e8b91d67b2c4a6822a4a61048524060c81ad29246d8fe8c6fb09200a5475a8c03042324903455a51a44c369a0)))))))

set_option maxHeartbeats 0 in
private theorem piece27 : ClosedState 218 (0x2000000000000000000000000501002000000000000000000000000, 0xfe6a0000000000000000000000000) :=
(br 125
(br 95
(pk 7 11 0x21a32db918aa91812b3faaa2adecbb7c8db102f308e00427c5547263c98b62b66304a33231c455999ac4d4ed921cb24c606494aa62bedac8471205e6420d47d81553e5a4e1208b3034a0332307653708fbf3ba096c9ad77302720)
(br 87
(pk 8 13 0x5668b0222411f445f20d5c504e5641253406330e466175822cf8894d62e4bd494d5cd26065756440fc8c1cd9efe9a494818e201a4c0b2c06612c66010f5a5030e51f19801c0899aefea06d1963fd7482bf21b5746482712176306642cba0cdd7068612450f5c308ada1ee0fea4c82da105b4a51b725bb19fd035893830b13469788d6822546407042188bf7046d648b2479cc0c22db3c118240ac9cbe404803839bc976d343d20ccf04be1f8a7616eda3870b9234565260ce23c81a50451405c2c1532535d4e2da0e7446b0b7f9998229b4d7834cccd3346b3452464d61681305270b0115949e081159a337ab260822710e5670494d210c71219727183225411d8590652504d41ec2c5b336f5822d881a5590)
(br 127
(pk 8 12 0x2e26a23a23b14c954900734d2105e6b2b30649dccca7e90f9811c1127074439027e706769999220ae8cf4ce801f82254b27c8c98fa646019295070604ba1257fa8495d8092bc859765a975574909201f506b49c101ca855190e40111b0743286049cbcdc2334647ea48247b045d41a5aac81941593535a4d0c660e489e6871d6c1b01bd2ba126083d0d6221a231d6563355856e26384461a1d6872b1662cacdfa35022ea10c8c24fe9abaa142d0d550413575b19c90b16614f5306041add4b3390d22c06aea032b42c0f0726bc9059393584120404d6b32a105659a0f4fd59005b4a9ac8)
(br 83
(pk 8 13 0xf0acd04e44426bec0fe8f9e28ea710461934445c4021ed3bb580800dac45d6e440af524419f4e188e496dd4e22c6722f5025b248930a2d023921ed3b99e280ced78b0224a08c58164fe849110920cc0e2fe8b25354d2404cb0021250566a70b176f4217727b02200a08b3c50fab34129964024090a6cfd04401b588d4f26bd9ab62843020a82353085b61038a9b2128683298391644437fab3104a9fe8d6b30fb79acd9612a5cfe891dc8229353010cc0b2230a026b3d895106a71310b02e9a085b6216e485acf725c8)
(br 143
(pk 8 11 0x52404f69a6b136190e5f6150215e6313455099dc0895cee944d2c73bf581066e084a770b0114ec199c86e94a98890321003dd6ec69d9096aa6313431aec2e86ef4bbb196b04036a62d2a6818630ddcd28599c9084634e088e096348e439691a47d59e2808c67299b698b552a66eb762088ba800dad067539110db4d8398531641893c50247f31409592bd56c67e8c83dfc802aa314f6320c81a0092d6436222bcf906444db05b19110449984bc50d8b216f1536da0f42d64868)
(pk 9 15 0x4652404f6aa9a6693b55813342bd5426e460e684826a1612ef65424d10cc1b19782558122ee456c1ca4cafc10cb9572c1b183f3bd0af49dc81f40554221516693c5716e8096590f0414d541cee80da4c4465848125917b8a0da9967e42ce6cad6c2592b5b097820f401112108e54a98ab723582a2d9e86590c7a390a623eac553e47d01b588d8f16a7ba1d445798a98b75021816d96612ec6aa72c15f15cb08271152c80dc2a0a49d4e408b75d4a518cf5dd208dbdd20e8637483a51c3216d82cf3a99647aacc16388e208bad4d1420dea388a96420fa8238a9a118f9716e9022cd27f2e2dd046a64585339084495932ea64b2101102505a4f9408b24b1c9a4299cb2f1455114661176331484218880d98d276ab2a9e29d4196920929a08c52c69209fd4118a2c84fe809175660424c0fdd6c865a4a078a7e8b30360811a9e2824ac88cade92cc1b1b48550cc499ca69a4694501b854131639346563ec040175103732a25e8841a980b085172a49dc86ddc9c92601b732a720ec36498410d883a50585ca4fd672d6739268083ec4182a93b911a9acc344ad160f60da2c20e578a0d611a98e5809c956e45e81b43ef40222135a400888f622ce408ca8420245cae2806dcd4c02567e6e436d61bc54aa3d420fe9729b0d81ba50734a314865543458b9034bdc511fda980e1729b0d0b4a18221b53950b32a25564cd7e8b2221b4a9ac2adcca8951e6238b7206d4cd606cfb18b72047143772036541ec))))))
(br 129
(pk 9 18 0xd486faaace8e915a1025f589ab73a216422ad23a5c5c208656f32d0a6048b5fc8b41910b48c67088c7604302929bfa16d8c2392a168096638404e533f90b4199aba8925b530fa18d24b554691f41a2481a92532d228092dfd94c08afa2a02f36909379849d4c0d5164b2a01113cc3592a01691a4113cc2595090040ae48692deac8438d04e88409a222fa7c87641dc21280f2f840cff6868980bc22f40145066b193ba37b8b6acd222bea4ce4011cb1f40514aa2f546318431a494e486e21e76a1a389a8bd4984945499c8cb3906b230fa8a9379dcc430e774c5e8f47e5ba15306a21e09c812435157a08a2ae4e594d145c84a1b6aa1077c2b511bc20d03b9d7dd100d0b865afe8252d018d0c610c363406b25b50d8d51870f48680d1278436a65a00445dc827dd0430fba2012cf74129cb47a26a093534ec08da496d654d40d389c272d589723cf63d40d91b890c2a8223ef0e8968b3319685a9162259093ea27496d654630d1c383d3a2157d42d0355424095ea8c1f745542503c98009b76a551028338425b50d858d5908538437a4d13d96808893c21a0c8348de13d812da86ac92bfa7e9c3d21a1edd51601b42b23daa81116624f086f4e08010a61b72aa1165a0348de10d090117ac)
(br 131
(pk 9 15 0x21ba2322a5bf592f48124d762094126b0926b5896213f2a1a34bd1283bf20def90a4852697841286b1911509f608964255295125d30494b534931094aa66849282524809c8550475232b13f40b9a247fa7e822cb35d4d2452d4c5e8ef3ac90d62303b8460c9ac463d964a53105425d2e198e4808e74090516213f3422a38536508ad0c3582bfaa50929554a35b22cd298d4c126d66b0d74a59842e301279de8a121291102ac687f3a92a4490332a02493e5cb04828b1950cc08949ac1b0567592621625282ba2b9cfc80300759003d6c24f940c0e84a6bfd89966a18320afe84159836790fa82b30c4290aa462c88949966badacc2f4f925411f454c4820546b5509b91743465634f40efac2514ba2e86b588bb09395d0ba390965aca928e31d29a51cb2502606ad87d1492a12252083a535253025042546904898bb71836ba0a51324692432a125a1c65b5b359d20e82464940b5f5624a06b68ca8457df931318f58841efc8abe895211ac120eb8c841bec6d4588bb71beac410be8965486bb1277f45a54fc885c252e0a6c31a261f69242229a4a6b0cb0b49536e301d1a928c8258e43588b2c088a4cd291d11024b43e80966089ac040ed8a6c1682242026b094659ac0ebe9084b63520bb7d210fa7ca54849441252486b076c4855209298211c6924208e09548)
(br 133
(pk 9 16 0x3524a139ae282219d93b105423202869d418ce7a5c7d6509c3751d4c95093ba3042fa039a0b1a5c33d38bc418886dd9687a8ebeb88259d2e282ea08c41028fa3eb492cf3454dd64590e466808a5554212c31aaa872473d2057c4e43465506426842acd1623a2a12b97a94206b779a47fa80a72306b2911759580d928a0bf41c2cc1995d0834a125684a123464f41a0824b9a435d3c80f0977a04e52ba1e4697d3929750b408bc8a47125ba64301a74be9490e749d0b4c6020e24be1086f21c3259880f27cb2086127d0e764189d7c43ed0a2ac9885322c0959148520aacba988751da284e04822a5a28dd045d514526e8a40fc72b22c85222ea2a079ba01ca111c4a94c8b2c474a104252d222020b0947d257989533424a672fa4cce9828a112b88e909299cbe94274c944ed0895c4550d081f0f848b110233ae2284ea0088ceb247d09424e124e74091f514041793c36d83cc54f471888157a8935969053598b5312cb6c0a82f860263000e6a06aa70d54024b7a635d622e8861a388d22a2199a5a431c39d3d92a055a5f514042901174291175311623a096c4c424193a3ba1a757d062fa291d47d81b8662db05214f48c86804f45890370c1274827860a43464a1a18ea3ee884a0a1a50acc64023697db5593168b884588ab2017986c0a4041488baa28956d04de8b1251de980942434e210fa60dacbd474d7a097a5c4340a4447d1105342e25300638b490c441290fd41d6e422094b5c4042e8fb6a45110)
(br 137
(pk 9 17 0x63685f44b626bfd0129e9ac82da0e564d74a2098f2452e8aa61a950710b47d55228526b028323c92acb8e8a5462d2c902a85a5589d438d05c4ea08da5c40f67a6b335432a024f43ee8b8b8da43aa288ce839114314564ae85d5d8eda403222b2164443e94acb488e8221ae6ea09486e28395b415287983f83bd1150164a1c6250904a3bea6d71043217a97b718d2cb1d87090c847d88e718a9a4c74d11d10ce98e868a092848ec22c12692942565a43b38c1d9282a24da4596902ad2ea8a858724d2756475110236939919644549bcda342c3884a11024310945799261c98cb68436849b4a2d4c44f3036ea108725a0d2413908449b4a2c8c17ba84e98d54026c62521c8c32cd22c996149ad651424a60ea4c23f2c24c3d694d9355b09444a10899a1303ed81d4a94232ea3a82e2a62a066a61a952565332c54eb43008cadd5140584f9d41d9292a1288b49888dc45888dc4274763bfa083922c42454e4add28e2724b3cc075a61672368a89dfd12a1a3494ab3ab7125495217a83b09f5cd038ac92da5d49d086124103b1d25b44a19d395210415909bd9a08894ad2c92a8f195ed234ac88c44192cb29802e684a4e543b1517b190d29d115652611c2428675c403c10426086d4c2696f424c0b2d29da50321284d8868a9c95b358e2f5fec15c46e301d31155292b5b428ae0b32a6921895188a871593595086b192f06552600ef4474e9ca8c4b47ace9ca8b46f0a5cd150e5652615b21f536672208b21a88acb48d610da47dbcc4a99a2a21d6da4284b208864)
(br 141
(pk 8 12 0x49434a5c63b390462ab4fa855d2b124b5a6c67b1c8348e4bd19a9d6c8795b2b610c36d205242ea0bc918ce4e30e30afd30b20b3511638a099b3a1ac695905d6ec438c75f502c7188c0ed67260b35bab8c1c641cd40eb8c7acecadd41b5c432d5f7ace82df51c2ea7ba51ac047aaa6921c507d4da54f445a08c010166ad2b29224ec821c9269adfa3266b54c1d8ea92d20090bee6808b3559691ad661c505a4210d638a480420bc8ecdaf31532fc64951645590808d234bcc3ed0a0a2b4a74a405515a4049d012a6720f6350837121058d234a747569e1324450d61a92d2659c8958b2532bc9a4824a28e1b90a5c62a5c841b494ac9c81b4309d291559014a094c1575c94542c046d20d3881a75124)
(br 145
(pk 9 15 0x24a6bb1a9248b41935950ec26d2434a6e19c20486d6ce12ad641a80a921a6680f0400bae0dc39d04a869c2d58a4a119a91ab8d24024a8b1292596b969a22c24f08125aa900b2a53a30b3ab50c1602c49d59130a6259489b90564209ab4ac82c494d0587d7119abbb32a1fa7a74e8cdac112471d4be80b4b3417524160b524e40902afad283860ae82d24e100f2d090d02e8ae3202df45da6fbb4903b0d01974dd45980b9a5b2a26c3424921261a294ab861a5276403c15d800e0a26608684818c349271169d234ba98f87b35510f242ed1f390e59208d1fc91ec396499208c1389a179cef1aedc47102707f3d1c82371c27027007e33d0271c48de49c80411f0c06005d2a48b226c34a99cb8f4c26f8b89a33d00d0a863e1e49cbec8c79c8c00ecc327d1527223d181c88c9702748c6d2d1e2e24b247920e5c6460f49238f4c3d59a6849015a785241579c2ae6ea3a7ab0835279b8c7a94cec0779a5201117a4b21c6929bb23340471f16d64875019d816a0e9224841acb4a09888c4f8a18c5560760b0e20b0ab48743ef3404e4db07bfa348023eea48a02188b2d21d8)
(pk 9 15 0x744d7c2321a4a23e9058bca34f4092e564e42cba8f20c86d8de89449aef2c958a82dae83b2543b35e5ba829e58a8e596414ee524128a564242cc69c8b10143525a7056420a348a128c84926bd2c5c4597109468148aacc4c04017595880ab492b8aac4103a3b255d41025077934514808480125a50499f404248041914d05244a5282f240a49420c3525a56416104b3820a42564543483270a0855a40c8ecd4b216425417171aac9aebc21d21b8232387d6d21eada06437a574294352475e90ea3b0f696daba60852e4ac8ab883d8122b7a3903646b23843d82ad272b2038059d47a38b8cb23a0272c4e4344d491e8094346656f426b683823a482649ec04a34e5a49ac49aeb68a95eaeb24015d0bb35aea49620a60de8e9415d09031d490427042a48212ba0137a2ae32b6b5e0b3454c69e610c2ae32b62b9ace105b71de8a8be5186b1763406ebd163422a131abd06b599ee3452c1dd483115590914bea922a7d485718e1093588d2308d16504862a2684925c6062d20b26c7252d4c50a341d84c696f0a56c62a475540ea542982d48e282a195b4101b7ed0424b482f8493295341acf62eaec46aea4c2d0a4a6126d6bbd28382bb014f48d220b8c31a5f500929412f694fd852da2e86353ea719e848e21a454e564059e87a08f840b1c4c9151d39269cb02ae12845477f6343482ce5b8c2186be10c816458ccf603ba9e929052015c4a67474541c22850564a46204b8c5a16a48ba0a82ea4a970953d2310832969a90b43b522983169396d46c036bb521040549669484968608a43d669a4))))))))

set_option maxHeartbeats 0 in
private theorem piece28 : ClosedState 218 (0x2000000000000000000000000501000800000000000000000000000, 0xfe6a2000000000000000000000000) :=
(br 125
(br 86
(pk 7 10 0x26aa3516506494aa62aa8fac2aa386c2096120e96de5022fd0702c612f6ab729bea316043155606154695509455f5b97503f4b0ec0820fe44dba9b773cd0611d4065c9c81fa5bf420db762c58108475a966681f19495c504846122c24147fa095c5a43a208c8856981934490119adb114)
(br 149
(pk 8 13 0x3badbb9193e464fa065b2fbb58799f455697d1470373cd2660372668743bc1f2d4a934b1f898c3673a52812bb010a63e9ec61510023a4a6ddc8d65cb089599dec31f896c2263bd34bd0072a1d07fb403e120b7c57676de8393595b0959504654a2466bb11c4518cca8a216ec52ad225404b13659547da1cd2448ee5a576b182c0dbb91f6a37d2f6d2fa0b6d2ea065493e923b1dce07f444e07f44097e22703722e6639d254d25c8fa1b204)
(pk 9 15 0x21b9569d9492365565002ab336524dc831f89ecf3b9190648309d84a3242a48921cc95f37a40c85244504a81be4514585dd7dde81a4b7720b7da46216cd2f7b2bb216c65d8b14905b0125428bd92fe90458e69280092d56f5e299845857d2d5ec0b5f485b67c9c2422daec1f50a34d8a4dc8fa3eecaec24dc92ca5d90cd25aecb4f92d04616befc8090b524947d12c25eca4a69e20a24ae2a37d94c2985b718fd3dba4a3107a584718c291f48857db0a2fc9043dfc92b51869451ecb45ddc801e929a9428f148a7c892c2d234c0d1403c2ad2b758491d8869d59d6e21d6299cc6cb4a2bac5dd8a4bec7d85b758b1816e2146fb758ab9ab907316fc8a6155d772d206546c23f54ac206546ca2e666a313524c2274952571f91904842033a03282ca7c96242926b91805389eca744bc65545541e2c086c9e58a2a808c9acc541851b28d9398f2c5067e5540400aa9ac00c8121c50cbf21096b25199194a93c21244b2146524aa2cd8d8524aa7cbe813c77e46b7b03e90b6fe441016e11258694e4713d8e17dba8308ab7232592598d840efab0dec18bea37465eac20d632a5e149024908fad210c08898ca8c94f95542d8c72caa12a1566e42a94f14b212453214649733ed3cc5558eb6430ed166063a422c63eb8b09ea62b0babd4e17d82a9ac658a20fd67409464960ec7d1d8)))
(br 129
(pk 9 17 0xa8a4969282c530d0eb6928c6f36e530f6214a6b1364a76bdd043020a325058aa7b81bf4815c9b3da76b487b1a764164282d347cc959dbe6064ab729d7e9faeb055471a01a4beb131094d24b40460a3884253492d02b9c5b60f6ab42fd3a80b23fd9d41180999b06db1cdc4168e2230aafa43ba05047ba12546533d80812254b96954d468d3f51a20e75133180536525a5e643d34d01fc540090ca85a19455468d16cfd8ded0db8d009086ebf42a5d0b7d594860489fc87d2191f4c0a632dc8faba421d6d20b6caeb81092eb51821750cadb12546eb01836d4625596260232635505331f4ee44e86928f553a39ec85adc4e1b882c34804c6321460a0589440809082982eab64032d74250c840c908426ab2aab487484049a7ec6851fc825692107486663882dbaca6207130aa3ed217224b4c2a684b034d1348193475896024a03bb5b48aaa3348042dc2a6fe8054d02169553aa0e3e4f93480313651910b6de65a12c1dc08a6375725305c1a454841694ce59c36521812d6d825be82b96be80c8fa5a430215616849d1d1b28321156d80b70a058d8e87c85bc2aa108d22bb270c0c61096e59284969799ef840ffc20b47653086f60fa5a423496d149a0a1f2c9946c208604532d0e8156907653094501919767e774b902bf4252101502421084a420c855a5e69a0)
(br 145
(pk 9 15 0xb4b296aedf4c4494dc5b055258e83a77be87d16c253e5f4b57614cec33c6cc7dd012aa89539ae805ac423390fabb2d15d7f3a89b86ee9bb5fc26c37744ec2d86eeab6718e375051298871387360a7e64b04af984b2dc2ce4921ed1b29052728331074d14b775060a6360242c5b0b60a8576b2442cf72d148521ec04b69b0925a135d4144a523c70a074c4b69b0030b636620e6391e69b9ec06360e5657b33493b211415d41ec7262b27121409524d416a2050edd42ed3438d3416a274cb6721db05a8814e98080a02dd324763d3254b1708964a9cc6c12ec43be11622d80b0542bee54ed52b88254a4e64a734aba3894462248f4f9a119102bb192845d8c8920492be5030305a1cd76057603db60965d86b1b1ac9192d7b1901032bb40ccb3b65a2f6f5408a600c045531d2899bcc22be8096cb41ac20ecbb3b797b209e46c6317673291da482d03c92334b43617b197640544122885a62a202051f924cf902a489212df405573425059da668c4e458b2c36668943ee680aa8399286e0c6aa0a54494b114554b109408)
(br 149
(pk 8 11 0xa2beecfc8ac088211b6c30bec0d9f6a220853f34b15286d2036d20a508027546c2df91d0360a1898c30836d2144563527f20a6a3b186ee2d6b6c9237d8cff23f4a31f75b13ea18f90ce922559547024a322ad2846db05a92025764a3b8b1892039982894064770025b7d92a365ac95021f64a820d239dec96040957414a8e0554255daa85309bd87cd097234fc89439dec94128a3555d803174e616c0428df45605d37a107d5942bae8d9047d3ba4082951cde9032120202451156c84809175f4b54482d2348c60d2fa1d00fcd7d0)
(pk 9 15 0x7e49595c4764b106d7d24b76c162315ac7d714125841751d831a1008a85180e6828b892ae241589623ae2146e20a5154454f5a474c4226118d2eb1d3100b1d1db1a6e8fa2bba3b09fd6062f580bed046d20ec1dbcb894e845c81203da14fb428451b0bcdcea9020ea8ae449802fb9a2a18fa5ea02467346b18c2981da1b1cdc09cb150fa38a8bec1ebeac456c61ba4108613427ae6bb43ec24f302336c4a25ac242eb4dc9c82c7544790f57d015d895217d27211fb402de43c92a73a11914250d8c08ed2c736d3723a2a4a82ddd48c34dc8e87dc6b344ab48e87d5cb487d51dd156ac16aa0ed141c5d6188aac4411585031154528d9543023d8b1105a5e4617d811b4eebd475ecce1aa8b422fab48ea28e86047b0bad222cd54185f53a815010036b41f569769b208f7464717a98c6e86e51e4806cb5141686496175a4b59416915e422eca177412c5a288aa2988a39ddc988898ddd92c556e6460e2d2469632aa3810e7420971a62c22e8b4519960d8a3098998ae49d8f3aa17436dd849720156496d241e359a115e45d0764b22bc8ba0b12bab0da281c476f220dade4076f3ba6caa8aa4b4a859154579082f52d68220546ca4a29828078924a508e80192a07420968412b2a8c24960e663ea508290951a6d7ba1038fd4f519546530506928c)))))

set_option maxHeartbeats 0 in
private theorem piece29 : ClosedState 218 (0x2000000000000000000000000501000200000000000000000000000, 0xfe6a2800000000000000000000000) :=
(br 125
(pk 9 16 0x52484640676aa3d0af0958e66003252ad8c08c73250b24a82359c8d9415c8251175a9d8c6a1f6b1a2c4090757e31d4096050566f6012a3a2821046744257ea23a20208208e880c207a232021200c25630a30a7241022ea5c80c06c0425639dfa82c6688c80ced542bc255400612bd24c6cb490a0351a5c1411ba40802b20060434ecacd8c1f612590252b4ec65192988d6cf6f50df1049746942d5474a04a8223898031a2022200c237ea8cda3fcec8600d4049444f511fd83481f6ada046da2204a22dae21cc3694c221cc09fd94f1546034b3f2d1b5710b537653b5518f97169104d1b12c829a8ec403643b5693645bf2410f301252aaf4bd399284a1cd72009ed449d894aa5e9eda49dd8d2b117e495ac6ba1a554399b7e6e4032b24b232a8f39b011cb2c64d54c16680125b5a09c46b076e2820845508622fd3c97b2529eec1a944790a64ae283bb0823588881592d7f440acfea95ea48ee4436204ae26a3b54fc60081259105d444089456a5afe846222144445bc8)
(br 99
(pk 8 14 0x5a4d49427398c568a8c2865034a595462daedf604ac1390ca33d509425edaec6c852a24272588482521412c424067aa8213b21012d250d4d6190733551193585a1acd5512d03525190a4d5092981028c0e8808cc8c6ac2ba43523453024363494013458a6514ea85df4ea93f1a4686a02f44a51cc011a86b8155013347343c6409434b4104274604b1094d181c101a4ae20ba4a4302030965d9cc34034d6bb01c2e08468839afb3460346c2828aed65d20c4b1511aff431547e633020650b1a0cb1a1aa20a208285175851050a24302013a302320b13d92e50a06eb34a29425412d6424152a0cca2c465412514464f511504a618a0a43332d021998a21a810424a5a353985203ad8ad8096b008b125a52d2a86b1963414146ca252914414929367301a4568a08)
(br 129
(pk 7 10 0x1d18151fd1989810fe9540420c6551fd190d27120c05a8aa9a8c8116a3ba6a084288c9ec025ac6feb89f6509a4696d2a875fe88e04389b234b6ce91612353c657bc434069fa41fa8223892883550128ea6023020c928)
(br 127
(pk 9 14 0x6759505b725c52b19003389a8b444027066346f346c902ba1def41d8e895fa80d83c10b5c184b295c7d6b602024090d60c08dc5b55622026d40a065b438b6aac446a02417465a074579eb6300ba3f53561905272dae2ba20684218501885337b65b4a60fcb882ac0671c19a81deba03412b671c18c11680338be4c1018e6e2bb037b7ea07155d8c687db69de820e677d2836871b525ac9db15602420eb6a3541008811950426d5c564a5ad80d518c8ba32590656b3e433136d03b1a5b4d51abab2196f18bb59b505db5f181b1a38ac86d1901e944c1dee2fd7486822204771989e88edd281d8085dacb045284dab8e0b24adfa83131e4805190d03464c0e082e1180831c4e4600a341ecc633008595dda81496ae24b13629045f214909cb4d8f04daba18c6d5d236ba18e1464904cd6932cb574092f65309a50fb0979a082acd4ed8ab0f5a497113cec46aba801888ab2d0ef2d1821b4ad24cc24509a41ac36d7260bc51a88fb044f4fb294516d71559f677a083a822d4cd069c8090d51ad4b5410b2bbb5414685d6481a20daf8fd7340ee37b880903422d238faae8fb14a136b8302668695de08395198302590e61cb887ac120425659a19324f4641e96ab31ae24b07275075c7b6420f54475047dda897a0d51602a20048544f3ddb8814d969d8bda8aac11388a264808)
(br 131
(pk 8 12 0x5954747f724c564eb0464eeb6e9234310cdc906237f6b66200203ef6b7d354d6616a2b8a993aaa03a2318ee146234192e0485096823f25eb6e94d91683b01468e85d10427f744a14698ccdf90bbf34246d8fe8bd077fd8d044a9813a3fb1a5eb6c53053b55182ec683bc6804a32a602468044468ac84a28f636f419fd17adbb50514eded4d4a32491a2849680ef4276f4555119b7a6b1fa131a1fa12a21433a0305c1214e60611a39fc809f9212084247a6614c5d217c90406eb05121588222981a22fd8d51146a215546a2091b577823040916637f481bad0444399d110247fa8a426690ad67406e2aa8cdaa21fa42b5288)
(br 119
(pk 9 14 0xa8e8fe98b6b8aac5c9648a08da51a09177fb19048ec21b4845b689df49c4089ab8855316d5d848d41dcb90fc318337205899de118356da18acea87c8894a287dee94bca29b4034147b0c5d620debac89aec15434620bb92c802f57ba10c50bae34f6349ecd40376b1ae2ad968fd3d83eff6c46900ad21afb3d8b5a51c4112a8097a1a1a6d7661a0348dfdb1e91d2008a725fa107e5a4a6e5eaba1e7046d8dc90241b2c833094681129c96d196284a6e45ebec2734140273414f21742f8139ae9174a4b928445a4eb14c02888ccea26148d71a435f60d8b2d586c3efc404a32980db97a96b1a0356a26c45a7a6da196eb16ad2bd28c0d7dd2fa8f3b5ae87e8e96c34886044321d94a0ad21a1243e34590256404e8de82e0356b1a27514aa069ed725ac684ddab4ecc2404c6946aa06904dade84e88c15b55646089a409553480600883f91a4a1f9551482202b4b6aafa80968c1a110440455010d3e48d1a9f2e222692e444abea348193e5c565b4963a5b45201437ea2c8245a82b8b6ac826c110526fa6da00ae2418)
(pk 9 13 0x4a7e545f68acb112a9b41fd462cc21658860787f6906d0dfdd88aa69658cdf13a7c404b35a57a1a1c704518228a2a86a28d5b68240590c840a642228b4206b09b52de841962fa281dae441a10774211642cb11453a6d25882220eeb4dc8bd0ae08da424451268a2d819792197a6b0f2828a219f63577bea1ac222e88e14484141622b234832a190a22a11c83342168eb3586c69a4a37daf45a9ec693611485116903684a1b901ad2cb1f68a0f5230a66bb58d26cf406aac2328405f1a288a8409a178853dd2648681a4686bedb45a8fb6d4d8129b0d0b54d88c0d6538d26d97b3110af110120cb2c115cfe85981c6926213ac0c9082205d584db4f8c46da083e329814e76355b0250406c856469410b242933491a7d8514511598196a2ac8c246a7e824412d5c7f47634088861efec6824116ac42a533444b2a506ae20b3487b0a0b41979b559358de0fdb50)))))))

set_option maxHeartbeats 0 in
private theorem piece30 : ClosedState 218 (0x2000000000000000000000000501000000000000000000000000000, 0xfe6a2a00000000000000000000000) :=
(br 91
(br 129
(pk 9 15 0x135a496f09efb406a8c94117b5542981b7aa33d8555d094e169175a4ebb90e13d88c773f4ab0f565d20643574571ec7cae8ae17c0950a2a45f909dd1d92d1182320c3d96a8fe9c49438928351dfd2ac0080ae24196871369b2e2b90f65aa36b42076bb420d37a0e9ab88edb4041868a602fada80aa4b4a6ea8230bdda8a01aa31d6a3850d169f981ee85b5dfd826c28230bf776471364aa324f70a6eb68f9dd5de97ec1d6e20e894693db696d74f18aa1e92b89ea334d00903db4324eb145261775a7841180c38ae9ecad9727b9996848c7b374656b2e5d644cc7fb020d51aa820c41a8432dafe88cf63efb4fd86da40466cfe9c46dfd2d870b4c288c16c2ad60164a55ddd90d30bba374fd758656d5d3d96c360e87a3b0b2686a8c61aaa7a90b0c7ba6dfa835c27e9bab9b6dfa12787d4076e9d3aa094e1f5853b63d8)
(br 137
(pk 9 13 0x24afa3ada8204ac83d411a2a23ab293710e23dfd05a1d94ab27f83b0763a6a518d29a7a3960a496d21d8e8691d07db6c4c451023812cc409691dfc82db10ee941e5a45a3b162349492d64f5b40ed95c2589941d51b9658729b07623a290b3b6718b26ab12c5e41ddc9723c8ee167a36ae97258dc8b2194779a12bb2161efc9366d025145a3ca683aaa12cbb096b27bf22a9d33d07aa259144b20ed4564e22bfb123fd0fb9b4a3e4620ea8fac543e84b59719e828ac914c43ea2b36943455544745a1ac67343b73424b694461149d190ec2a365455b02514512f7347565062180dc514e8741b9fa079ea89f43db28a2269e9ad0a0c4f4fd9e8480ea88ec0ec254406e450a496baaa6b4501d9aea64789d2a6eb35dc8718b2fb08aa23aba721265d879144b7f5f5b696284f71308b285d63ec761bdd7c21d607441fd7d3b4fb7933506274b6857a02435f6188)
(br 149
(pk 8 14 0xa2e8bea0a944945b48cc2cbac0a545a7e475f7fb91816c661465d992aaa30ccbb0930d2a259146f468a4b4ea8cc5b250ba4a0d6aaba02018a30917b0a10574940a0497a3a1f504f495b4294940a08e7414cd032ba5b253d05457f580836cd60249726b20ed271ee1542a12e4c3b0124a64d02588e92988ca522da9ba6408b2537a6905012e68f4d61505acb4a3f66b0b6ca32fcf4c1647494529372c75b282569310255d552ac1432f2c32fedcb2a614a8a8ee5d2650b6d3721a419328a351d91f4139a1a4b6a27a052a8822eb68a228becb7b208362fb0)
(br 133
(pk 8 12 0x252a28ad23a2a7a6e82c76166710b62bda2cfb405f68ed155179210ced5cd925d1477285b3469b93d41bb7a316e074f236ae8e9cfeec41e658e6d84540270e90b66ee8251e5a6e47456c41b6c575843890b1466b61b9006842e8a8d1551745b65c99ba4e832a335a4e040d24ae2274b594ba1759432a88a989eb4b696c046029d62a988d262da5b758b9014e2418fbbd31029042d75a09639a1b23d883b24a1e929a42a02fa848b62c7d40ad8a8c3a5cbc8f2091dc4c046d2e27ada4b038928830b7347b013481e8aa8a298b685d591ecda3a6117a0c9ac34a887fbada114daba0cd7169e10c3ba2cb75a46cb8a2a88612298a8822f6b89850a2a802e255510)
(pk 9 15 0x5a534f545b4b7f33cc21bcc3a3cc3d824b412d89ac150d624b2872653d8e86129062a2da7a6333d0609f8bc92262de43b10b989e3a07b22863452d09e17bf63b38c0f60942cd945198ed0942f11c2cc6723d0e186798c46e3d89627e9ec1536618d6f11c8f62589fbeb611e9c40fc5471c54151fb52861708230bd46170a056508bbbb252c2871384d6128a27b850259402b86c428eca1416a8b2fe989d645ec8553136471257e914919e928c4cd162ca4b4a4087a4a66b88e17d01410f2ca3281d511575c0ba4620ec9574f416e0646748273f68a5d204b245094d4818b7027a749fb0164a495d2d89acb7208159fd246ebfd0eb1d68255bf4312050584ca1aee5655427584765c83b7ad664772162ba18504769227454760ec17fa0254175b8fa81cb1d92aea0a48f424090d628c25923588149853581509590610555107b2064a46a1d6926b4d8185022994b24b3d07d4125294493590425d8c08d62c91eba22ce10932c58aeb0894229931da2a8bad749311792aa198648ba2aa27b2c9e8da0a09424f40cac906194942525822aeb1f7a2a198f185d65511257b3d5133459668a3650f44551248ba9302b29186579bd025b2d0228b283b924)))))
(br 89
(br 99
(pk 9 13 0x4e66b294d8ad791a4a54445f4329082d65d51f41998b2eadccb9865a50ca048694e881dd1052052dbb6206d203c18502b2945046a91b293e62ed45f48419b2821652c8224fac808c0fc1ed90b1c817e0f6c39046a662a88c159b98d500782ba730a026b43a32d0a9311b2956be916174092ebac3494e8b2a0c59044c597b472289c8b413eca07a2c66236289eec21a810be8a20b2ec6cd6aed443682166c64224c01e33608230bce7041ce085119a086288ce705da2d0bb511a272a28b49c432d612606a888c08ba616b28898eabb6363d421145f447310ad833316511d522fb410e880b34526390854402b2888a2289c98c24c85b1a89c95a28982030a309d129299ac09ffb6519462946b61774545d753c9b288207620bc8a4eb18aeb5185014e89a2f234424a44f652f60d498b1c2827fed94723285d293ad543303c1b163852a8ca1859652ad85d528834c115b0a5b021659484b0455650baca510)
(br 119
(pk 9 15 0x9eda554c77366c02c0d5622c53b663b991b3156a16c4454168494a5ac0fb6a38b3440ceb44413c12bd024930458a0082ce88c6d035e9f3aa2a192635516c048ab3a318f33a335e6173ab9813db7c95a1684dae8802c0d440495a0933675075b2916fa885aef8a20fa94a299dbf536c2dcbb9ea0ba3088235b0234142c4557a200498fc417e4531dbd560828d1c2c46f67c429215a85aa202fc8c1f141055297365de615e006ba81bcc76fd6c6a50474aa2b508581f1b7e3a2227e3b27696314ef11a5260788b0fdb2d106314542e9440611f8969db16a46df4a74602a0662c0c6a2896c140a4ef01856dcde5063b7d023d11032586df4367c55b0d82ebcf8a8a946ca08da4b0a3da8d88c44044d4c5147e77475aec3609ef21763cf896c36407244556047db09db7dcb70842115606942d3c44fc502bf2da1089dedc6ce2f5013f282108ef26fa1cb10451a8fcb68a8678a9d60a8eb119485606223a6f306392da1f6f3c90e3835986888c0cad15a23a2c22ccc527745c444324458a04992f3add1288a813d458a1df731d236710bbad1104f790e973498f116c9d7111d11482b5a03c17507e4ad85b8b74467a8ab389f30b150bb1d8b98ce0649b44d1717a8a2e2c20a2e2119a2222e6d2121d5d81e0da5184855b368b9d818d26313a831a4c63a13b036d19233a27f2368)
(br 92
(pk 7 11 0x7e54437a6cbdd1a459becdd24643187742a5981169012d89d01498c9751b402930fa42159d0f2391376ad2a228d446b1b7246b024116964809e228aeca614d4792fb06951bcc072d2faa2620a35127475d105ad8082201434b25c82eb209305ce80c0888831766486a88222110242bb0447d5a90851519a47d9d044)
(pk 9 16 0x73427e544a6e98fa0a2aeb6a2d4d94190441076e26314c05410d16976bc4824996a534d9046910842fa0aea144513e80a0834a8fcbce460a6d175042fc5440c74b187f2d84daedf6fa43011a2eedc6c0b4842279bec20bed4c1f406958b2d5760449f012c83a5ad8c0789d11ada0debf23880e82bd9b210ce63ed0476f07e45a1cc39c6c85a0ce3a3350bf118ce60c170f51c4bf8d8f51f7b47671f9143f27ea07f2147e442931a81a3cfcb88d117547e455da108f283f27c8118deaf262fcd43082f0b69b0471da4c3a166f224cf26a144868606a6df60a60f5a547e47596225dba62a0f3ed21acc3bcba0cfb63b50486047641af68e343d3622fb7980d6e87208b0808808cc591d68809b559b1e8819222031b2dbe8fa24cc60ccb61b7e5f620e89760e71b85f908dbb5263b546fa930a2bb1f4fd6db96cbeaed440a37d02b73f97ddd208a3030e84dda89320decfa3c5b7e5f4418d8d93e5f774145b63683ba004e8f6bc42a6b042025a8baa3f22a0b3b42139082f3f22c9f459d10da231b5c8a3e20e71b1175034a8fc869c4f359854eb1662edf484821a862231b0841185e1b2328c919e6823c4e439325e60a066f3e183e80d29698b2d4420a82022623a13eb29b0b204acbe4d126c0111c961689db3b424f1c915f90f97d0a351f9ed0a8377980d09151f6027e454d1151929358c648890ec607855a6e561f6cb2d1777311b3c547e49b057e47edcdf5761b820a23e8932744616e21c9fa28fc8))))
(br 99
(br 129
(pk 9 14 0xa8969282c1aa33d8bb10ad20bb91ef742ec365c857004a73b8101b0a60d365a6e442bb374cd5ded5d90879839ed00475a8ee4108d3b37221214e49a068a30d555eec875aec0a145402cd40ed74943505cec0bb5a030a1b0759a82c8100b1a928692d25214d0d44c5d90c34ed84e6500221bcc3404622e1f57490d7601a1ef86c6024e121e9bcc6ff503ec463597611036231ac9bea04601197d444e62ec84004346c9a80c28334d17660aed6321ad4592c06972e10a85d2524c429abaead8c5b09aed2b755264d306061bfd2a70b05bd8ce4135da2e8ae89ec0580b86e40ae7088c10f87d5d382306c630534d51504a42ca3316d76d117435459c2ba04703e1f51c263e925838481eab28a816f545417723cc2106aeb651166a8aaebac15a5a03ea1b10a2ce1214377211631cec40c873784ca195c466b286ce104b01550dea8428b276092146101eab2c1982155019761b65226367340061584162b9ee2f6c603772206e4d55d86185bd3d855084d41acb78404f6210500d2555210e455518252a8a30db9550f6aa056e47b4dc4439612097c21b110bb72c5d152101a85134b405542540ce212d74478ba350685abb035764a094)
(br 145
(pk 9 15 0xb49492a69adecba5d8fba3751c34a7305c05c58d090b096ca919c982398d821f0f4c7d918ed84ee32d6a853cc402ea247aa78cea1ac6c71f6c4c1f5457611014730b364d105014d19620d94374a004329c8c40505ec9f604a6a9bb27ac10671b2365688905760865b1d8ba093645b8da6c46c2d4d0dd666219ba82e82cbb0b663d51dc42d63195230585dd6d88435db11db09e066a98c76f89d200d6bb61382dc60c60c486ba76dc42e82c1460982ca332b784e1218976304335594662db885de191816568b648c5db106e10cca32989688a2d53bd82d9aab30d7b40895bb3836345f080f2d7c241035411982d3847d2de1e98280d0d76433177041a8cd822e8a8285680929ae9784aa0ca08b310704d48d8227515465744b03c1b1ac22cb44b4d8e436e05726b998359683426c19668035525eaba8332e9941d253af546554c5d09ed190096504a6b199a8111d04b3565c4c174d466aed5784ca59b18d6364d45a709832d12d5446f19acf5097c66a0d41d350d49408d1732d035d05a1d35495c5823d0b45d92b64b46a09668ae808692aa9340e8ee042edc66a1a8fa00c740f6506a04bdaa6ca498ca2ed949452129a80d13d643ac4f19abb3530627fede3a99a81b65035425763103c0ea68cc1766a3d1341d354d0182c4780946c6501a6dc83120536c6aa10401a692812dc6ca29014d06a11e9a83b28d40121a529308638cd54429328e4cdc0f68ca0d534064ed455419004644eca426b280c746a0d49406bb0718)
(br 125
(br 85
(pk 8 12 0xecaed44d5c42db9b13a6c41b3e8c103d05f6ba0fa2e84a826a16706c61a974110253744c1d112c58ee53707461425808e76c11109a269f6332d085b96105a887228bac16b10367b1c20586c1ecb54636ed00b3084409b12534544c34a09642fd50757466a0c29a1c683aa333b461289c8d5177ea82fa355827a3b403095c5b6f5f19d4f998e5d9c82088fa8a26a60fa835889ec2ec444df50f2db2e8cd34f9a8dc812ca25a385f6bb115ac090)
(pk 9 14 0x202ba4ae2bb41d1013abc221683a23b020d2e080c0c86c166cfa61474835a9585568608561794d24daa70dae94e432763392062da88f60960b344b6e300b3dd02b18d11905f49eb512a6288547d9ac632de1005a886bbd146f61546605aad13d6e4f61d4dad820e952b17241b84d61e5b7a26881be1384f60964b829a2a9ac6418617869a72049645f1a3cb2d79b268550981276b1c08791ec0daae6c39067967f868aed26326a5b04a1acec644ec644a048c832129a954855949b96120552602d442afadc816a696df67b0363ee0416f87ea6307daab5416df69a094ecf6094164297b7d929a9c7cb110003d15d19795d84f356083dbb567ba6cca55c84a8242a8a0b754a72bb0b9591bc9a30dec52b0d0c0bb0919514104a855109aebb91991bc8411040d9aaf5260470a5517af2ed097aa0753616e5ea1280926d8cf43db4772196e47b066c607ac43d90212aea0aecd681acf042064b00f810961ad4a12f546a16d0430aec0c252b2f70b63b5de90e0322adacd60fb790ff75f0de41d612f55550a2a8d66632cbdc2a882c0babb7d2cde6e612b58cf212c0b3374576f2726a659f3351905541b29ba30682f2f19a87125007f8d05e43c8e8792a8e896095f6ba07b897bc19a8e24085b7b0908278c0f4175c097b05838a88834a1176592cf5bf4ea32c5a30bed7408d44511e745766ae26ab2dc80e84a4b1aa4ae2db3a982bb0f4c60b45d92b4766f4174))
(pk 9 15 0x3a2d253726b2090782b79c80243506b2ca0156435885a0ce564c62362d80a5b107d44452988627217622b22cb29d2254104a82220443519a6dc883310c50416c9451128ca4a228216c76410a20b834a00a1a5bd502e8692c2d045dd882dac628c2e14309824b633642d86b810d1941aa82c8caec395ddc906136a6247723901a72bab2b90497abb1909000c6574052628cbb5e8a3106e451dc855014d5d065467b01951829054f6091d72dc62e8c81d0a506e4dd591102222d96bb8509a288a6bbdd04428ae8eb280cc63600b011d934d401e35054822edc66aeb0dc2506c81fdd88eb03b65792046425017932047589f03533500f3502a0a81d4d059a994c75458e4662102eb350c404b291bd50b702858ca2ed9425c70309aa371bac630b0019886435146f21cc6a40c8d36155b0b29a0d4169a8d8e3414d0089ecca3ad344f819180cc4010574061a4bea7a016f6e420c75b2c0d880ec9502ca20c7199a0aea1280b06004e4343bdd1aa1a9b0b0941d83975c081a1d894048680c74946a8e49438d76e583b811d001e4ee5d64ac1dee50382f246fc61761467303cb01dd5811021cc0aef0451896e30084186ece0800633430ef0450d063340434b2a8ee6a60a1c6724a04b2554de4791fc291fc02ef6524a3c894253c90c292958b12f721484a7b3516d6ce1216e3518179b5edd43d4461a8a45dac9a9622cc0b750fa7b2d216e325ac42161ac960596b33503d82581004))))
(br 92
(pk 9 14 0x92c85a595f50672166844a0e49475bd9284801002233b0281d8c077cb05001b2a8465091a26b4e88c022d5a754436d2e6ca0bc0ca50519ac6d358696531095641613a023b611ac3a64c1a427e436c5445145dc972194c5b4795c943637a1d6c43bb5123359ea68b2828e839b9134b5651daede4da326b20e4875b036b613675b128686218653e894e4368e9cf8a68344198c5cb2a88c3f20476530fc93651337e40e5f5e61a5921811fc428bcc250bb5165b921304cdad9365080f7c822f2311d0bf591d0b23cfcad4b503c6a2c642a25bb5b2879929c83ccb90d11289aaa211337f2046c43a7c9a3b91dd506de98fe40721a8348c32bc8199c98c269cbcc9d650f9510d1e43a65309a26b1a2026b750951b162ede4b903477e409193fc13a831197e39608b96488cc6042bb0907793050051e4d6b2320ca611e4d702b9972ca0d63302184)
(br 90
(pk 8 14 0x735a7e5b5073b42ce4c60e24310bf5b101447a365090027045dfa88544b42886868a0c041401aec5d80a038d8e21ac4a5aaed04ea00c26360468bbec250b10bcdbec741b41d85fa810be829684a41dad561c45101976119c409589946db15ec85fa9641405653165f85e0fa059a25a2242ca095da278351de9711b45d888015d192cc08bd1d022ed17495450450b56e20b6bb0d888fb51002f532ab610b6a2622cac10b10def5446d208caad95b710d27373f2d141d2804d6c833186d007b6faf927683c1083305c6b67316eb23b606d6d07f23b7631631c6b61a9a2024ae2bac10e811c9050b5824186d7120c2d210964abb0441d096220383db073216504a194b6211c4)
(pk 9 14 0xe6b484fcd8dea0c368208682345d325094797170923f502ba847828d8709a203057a802721696abb790060aca41153bd74c2ec03052d06df94181fd2a272589eadd7d8818e9f4a2f3021f8bcde8fa5179f6ae83471bdd2768587b0b3d4230ef793cfc5741e6c3e2ba3c5743c8bb51215a9f77b03c1f506825a8229b0237db5bd0844ddac2de43ab203ec85fa8eace8ad536230b1255e802c6c47a37578c7476c4183b7b0eff21e544538c597e838d8233585979390f3823e85dbcf88fa43b382166d476f4c98d1f90a243b2052d0b36a02f740893eb23a22c591632158fc88d9a2124a023ae5a8d040b6c40a8096cd61dbab411909e0d6416d083625286b7911045960c8f3dada05a12bb216d17476b58fb0d881d8b2828929f7da0787f0863690c588f2126b369d45d517dc2c20c08517dc2c0d668d2b49c935846480b0404e08f9695d9ea8916388daf3613890c2e5e62a64a6828d45f6ca611842d5a5f49bd9dc81a4))))))

set_option maxHeartbeats 0 in
private theorem piece31 : ClosedState 218 (0x2000000000000000000000402101000000000000000000000000000, 0x4fe680000000000000000000000000) :=
(br 154
(br 99
(pk 8 13 0x7345564042129804d41edc6084a6523513494292a8943da09a96a6b5b3042cdad6cad110e3411044d6959b501d4a0a8288b0367b09484e7a5458cc07bb502a024222c1cce4663c8030a1220829ecf20ccf46b725200db9054141c849766a4acc93dda834b9e18ccfd0aa3d94a2b959c83380b48730e6633ac0100526f27b0a326797b339c93246aed654930545dd621cca63a456032b199a8299546ce64e5640988fadeac5c8025324d5b3d0c18e415dc8c8c139b0699390)
(br 87
(pk 8 13 0x12901115519ccd6916ccb30469e115535466680d55cd9119a3db05b46688b4ac8cb1553644c17c848531a7e40a7c27b0199334b905cb10679406e5d3f2115b4b97492b6b9a56ac8be749562b7e46a452d4b5208281995cd59456595b93bd16a04e4530695d3b3e104a36aadd2267377453acdab0450d77591ec354515a0092f0f48930d568894d6cf940888adaab7493a15e0c662f4394d6d1b58244f16748027366f84ad550da9a229c3320222b974da459334729a4a1136625407a62337666ac8da00f4c121c9326b9b5b012728692a0d0d8)
(pk 9 16 0x4d53787971686264453ba1ac604429cd15910aa024c9e88864010f444322668622b53249d6d1c3d332db8a608038b2a0ceae541b4a6334566499088ab0111b90f632314f72b07b1107b5c8539a2b2256c4597ba064456906495ccb6e28a81ec07c44e9b355cec6c6d11994981b53a4eb68da23329304ce68ac895b3d8324af145401111b3e941905823680888369e888022212b9a53210fd3bbd865855808cd687480caeb400495e2808326cfa4640a735a426462fdc20eac9228dbcc00aa89416861d14e36b062204676f45b0e8cb2daf4da2f44555098d8116594c743c7e453024161653016b688822368487493026f42aa6808e86b3622014247b2d83dae89f048c599c90d9aaef6db1b09dc13046dbdcc84c07b6d4d5d4ae653a54c4a4ae6714b44e801259d01c08cae74788f4454ee2cacb4134996d4d1d498f33d111f3c512b55e2a0c01089d312831982507564798ab19c46463998a8302293165264a5ec9407716242ca4c4ea2b4ac912ab00212b2bd9738364e2c64cc5c5cae24d99ab2c82264a2e08c84d1d1834a12134e59dc56d4180a228da4eb6a68886455888694d0560c26b662252a3636ecc4a84f080f2dc6315e6730b50caac40c06b46674da3867414db4cf39011b4a940cdef09c3d36b15aab66801e1e90e51901551c97ada0a18b039de11549a008a908f30564400813c27b2dc50e352a760b093b520ec62b4a0a7157181a162008cf09ec0d56a4c0af0904e9832da2b2221fc224415912c8)))
(br 149
(br 99
(pk 9 14 0x141cdbd14b04f60a1d372db0cef436032037901b28c94f40c6c4327194b0d80f97b44d0511a9a2692983094f6e311a3271851828c9ba1c9e78a0e69667042f450c64a649644d1e566c5765d1dc06f661fec9dc912f1903620cdce080cd342b013040663099aecba028d4d1960484a76ccd76031cc5d010aacb0988c114bbbdad394ba1e736043115936c474dca6ccc20d345c822628ab90b33362cbd98c438d724cd7602bd0dc0086e46848cb5e8ab9abb0043115934e94d0374d04b6a3d03362f3d31a992e4ed5192af45dde80c01b01a8c24bbcb7a0b65284eeb133e9023cded5d88d4d7685d9357439972a3051267fb6cb38b1d2a5c5859c0459c5a961462381a5062db0ec24d67cd22a64021be23165e4042640246d4c94c6c441a6815c5052c6648b1885905c14b918d89260760de4bca21a8c2ca4ee54a58839d66c425723112772052e40a12d882a8b1dac400575e53395865b9626bcdca0469769ec18dc8767682b69253da6e0c18c595d8017951975ca2aa8ef5133964a2e8399e605462ed66003519eaf66604f0df2842931074a799330e8bb25093c66607f1d25079b95dc3d96576aa0aa02a33b44a28c)
(br 91
(pk 8 14 0xf0d8b6c26640366bb46909424f204e68c5596d88cfd0c87b552e9dbca3ce9636c195dcd2d873723ceedb654c15cf6a50b6728496c166e40b8196de6fc88c31b15d0ede5091149d3d1c8da63622add3333d07a057e564c42311615fa458de82bb734e90969689855a8c14627b0933fc0bfb0c4460a33da44499be23025b15d64c5582a4c18d2c4604602fdacb45f9013cacd9d1cbf22f7e56611ac8c980de40108c1422a4ce928ccd2680fcdc8a305d793d809cd103624ae31b6912444662e32d4991aea36d801166e4931d2e9cb1e44a12d898e684d5609c1d87a74cca6e28dba309c09c0474b1575318aa341f18af4b6c83d2c010855ca48e696988392cf2e646ece3165260aab3c63a075670280509bd059498ad4c72c75670458eca98ae2f4c02f8a93015e98)
(pk 9 15 0x5e4a557e46417e901951e682e00a680d80c5d80b4d5199a28ee40a3344467745afc836323046472c48ce080bc11fa695e819e525e11dc0d91202c11ca6f4836c0582eb6ef841c802c1bdb9132399ba226492f0822588b6dbc1e9040ccfcd89624a05605e698a943866426c4b2b93765882409991d01be51d8431028b233211a0c62cd0d7518080106526991642667d609909b12532f84bd067e5646f05ba50b3f37a03b62f9244079792003bb74c00aa88d342426ba4cd334291901e15509394f9458a8eb2e555467289315593744428c45a9a4ccb0d946164cb498a8442642454659837b530127ca2c54e1a584111cd95997ba18a2a1b394913d805e284f0929072e4c9809285a93a980c04a489652624d5b0b4971506e1113325ef2899c5048023aaaa31d8cd146aa1218a4c848ad895b197ef856254cb6c4217f68258832fdf0904008cf0819c9c10c60aa0c882b00233c2065b414488a8)))
(br 164
(br 94
(pk 8 12 0xa49094956a66b5b037c0ab44ccd604431502bb500aad024c604b52988131a52a96b4a176bd390534a22694d0904a08fcb683e22b4a76349434d210b56632c0446c05216e8c4544a165a4aa2aee8818d31a53d08c8b1444a52a6ccc0199821015115455c4a684c98d2928e1a5296544a92a26d694424897a091e4c4315291bc2b25bcb76c55091e4dbf2084054436fec04144c4f45567e4047e22a0a82a0a2cc2101890b4dd557c8230c4f413a539810809a94a5582599311d1504829889c24a9a85e426f9cc084b40485195354505e04c48f3121e6d4861b29802e240496895350d4)
(br 70
(pk 8 13 0x38bc252ab11728b6647e80e0979484991693210aaca516729285c84564512507292630285090559301c7a2961544f45a8cd3301ca60b92cc221ec6d28ac0831a5a56264942a84876046492f2c00c4915dc8869446c08eb97922d48694b904ac81521153019089e622ed4a18929469fc09027ae048104455011e4a50190a04a64a0a5fe90246a884968e9ca369896c238e8fda58e9e61023a938902195c482d2c784424a1669424891d03b094094a4c9288ac962591b4a472a880cd404407166241d908)
(pk 9 17 0x262da7a22518da590ff45901556933567cce4958a8e808aa32a6a72e4881b955052222652ad205692733da511613b90198e406663c43d8d4a9aa8822a88ce7608fc41e48d9c80c01a48393da508892030034923697f42945692030a2ec451ec693225274f48b32304e664956449d9a7e01d0232c81124075a0389413ed42ec95258102d3d294a83d9504f0e4f543006ba1567a2b8de199144991291ada0395929089989d0180416ccca6748f06d99148887088a2b5195808cc00c2836c6cc89d0571b32e10d665cada0045499235b4072b25211337893233e1257c23849de1990a5ca0b667324a4af08039d13a5236cc874ccf752614c5449736292c50852410a498a4af7572927080eb22b4b98122cbf1bb12a2248ac556acf410808a618eb22973349b92ceeaec0303dfd19964da7098b72e159291baa3223e4992525784531fada7b5a21aca2fe47ee651bf252015c4551087320662b990dd495915b04298286d2194c29057e28d1c37259c5829acdb4051fa7b02a22cfc8a2248b4da5cd8a4b1532047c2b24fe2808c8976490)))
(br 129
(br 143
(pk 8 12 0x252233daeb2ca99ee3216859128abe5f12125743210f6b580d1299011150be168dee9a86421fab2059ec0d80d4b1bb8b150544115e9e5085fb08de519e96da195e0241290ba4996da860b497a642e91e762217b47b3ce562c8953599009bb7ab24286434a69288dfa0b07a7c8ba324cde9644c92f488cf69dccc208a95650caf6de501ec461b45444e969b10659edd34315862da4729290aae863a404d21ec46065b4d45404a6a1be92c4422ab0447d2024b41a8cf490b62d206c230)
(pk 9 15 0x82ca4640447d5849829646eac854047a3f5644a234679404a203ed09548a29934501051dd91f9114dbf20822a6a04a3202233d8515db687e8a672808caa8350c92a6aaa374326a1165242aba19a80c738931ffca10441999d66e8322bf232c44c9d4c2fc4804375648a2b4b1d7f241d581d8da2a044556441998e9a59fb12517b614aa056912be90ac72b492803cb64c01de835e5dc8f68208f5d8bfba02faef74a221012f290aae86033d014c723d8821ac28c819054a506a72275b564ac07a69609407ca0ba4a4200eafa7674b015cafa58519221280696cd033f3abe9118f400822b23ad22213e774f4fd23487952637414761434d2133532019e8249082f2f6808691d2837a010643dfec45ca0a1042276aa88d19e5210124c1474de9226d15ec4a58487ca28bf222307b9a3ac5d15ff45905f2451447993450a3bb225974922ab118254d590213549b76104d45f91012f2909aeee8600441351da86f33fc0360cbf43591244e59135214dbd20d465ba15829dd59dd92654fa48a3af57d20823202ab113567597b53e505775ae8e501b255e8426a3aff40c889aa242137ce5a9804109be39556a3bb35195d84a42024640ae3253a1803a18b1064d43600a340609484912104a427b1a06417a55305f91015c14046ed7a6ea8eecd4640a6420be128c8bedb08e960010bf1b93051dd490d45a24be4))
(br 159
(br 84
(pk 8 12 0x526065724e5ccd69c6ba6592cc4133b518a2c176e331117624cac45aa2f68c54b8214c093d2bf044292b99c1c5d284ac0c8d00cb94592a56eec288610aa8941101d9a231728b08a2b325537516e3510e3852542e90a56234f53454465ac488c408da622ad2a25ce262d4dd27666336f6d63a07ff295154811d086da3a1165d26555373611624252f676668184c928490c79408548155090a88f658cb22427e4795d054ba7c9c2d243112069a08644da88b44eb44ac0d6aa8a29d0104b6b03a5079e121ee88cb12067996819ad112a96acb043b5079cd815a8d221ee839988)
(br 99
(pk 8 13 0x4560302cb71aec0eb964a2b6559672c655411126d25d0697940ed534054d039a28cec662ed08d81256c702b508ded4d18b2c87025a6c0f2c13425c0b2c5d88d4d811d72e6724998ba9316bcb31718498e8bd1e8c8cd551d81174043b515542f17a553260655cb1916a06656d5279ac1018cd20626cd60848addd093459952f8899019e45d0189f5a008848317a03ad0e5eadd6ad0112c120ff458ec04cb0fd01a2c50c5f7ec7601bb5ad2b6264204da1fe80e2cc44420544442409884266949da231b133018)
(pk 9 13 0xa294a4c446404a1e699305466446ac6644b50f4e58c80c88242258cf4468e82206e3432bb7902238d0f11a33f22a3b7ae444b3a4092e876ed245976a64cc43adcb3fc566455093150122c147e7f42a8b4880b126da627a06681a240d85431499e9f32272f563f7e4b520667e4c5962a0099a19d98de095bdcd2d56873c10058204ead9a0091f3aad15a08f3405ab1eb3980228ca84dead4818020dda899f924eb6f41119a22bd1b7c5976a07360f88cd29195d15913572202e4c8480222048234359a691bad8b4c70932b655922d2157694a125a4d058756303bab499280824c95060d3c25e9ba21234b494c6c52a109c3137af23484895204c57a11912622f657e41d319dc48122a0d213c2151e4093c8aaba13f20ec09b40ec084b056bad2f1369023a25f68b5e586df900b16128089981bdf90a8eab4add6809f90a8b49a3c894251531598b5568c819bdadadbe402495f981bdad04da889e10f3c2b516b81095684ae1dd8c805ef38302b51020c92881315292a245a8864a2353624c4462a049b46d0cff6965288401c1925f88a85dbd5cc2a026d4541556c940ed47f4a5815a86252fb67b2c69d84ba5fd03a3698e2e2464431d0322bf2027c40469076a23f6968b150db0ab9900e564a5a03274ee94b99fe8afc87efc84e80ef5330066605673194992b020ec19f88085b120b44b324942bf20e74a19a58b18533ad29b13fa00312ab2104abd1b4b42587b6d1b46422311a53494129349581012544af45600693253e4398259212da956e30125a09425263258802da321262a02535b412c)))
(pk 9 15 0x13ddda8a498a688c15b484da5895558acd4f60b4941888cfd9980c005571b3d8316d012d2620d4b61d349b6f4066549795561aa055a02124c5d27ed2c6dc6e6824f298ba7561ecad0b7ca4a7b36fcc62234244cd6be48df95d0115039634062416292532110203cc88d4a9093202a494d34c5d20540484254948407692421290849708c43d8ca4c6806860979404954c91a2afd25ccd368522a78a64b1257094bc2b549298188afc84129a489211545b634c7f4fd6efc866a742b39ecc19f8808065251ada93b58124565306d1d518dfd8aeebd6fd05880b1a33ca26479a8f28086f5582d06687ca2c634008c8a2b1025c6920a9da0801517097b1bc96c44ebce5416e342bd1a52a8943b11d3c362190102a823218a34058c8a505a8819124a6820a4b94129f4a269a065e4761b07b4d045da8c8ed5a2b5e40a0100b8cda81ec6506b7479a4d1cae5a8cd42d6b5e40286c2a22c761384c16b4a2b4693420d894c29845ed1901f2aeaa859873e50c4518d550560294cb5298159ccc4338c1410cd280c95828a5850cc025c683622990b6a530e91541064762d4a61951041191dab442eee08e419087ba2b08b158))))))

set_option maxHeartbeats 0 in
private theorem piece32 : ClosedState 218 (0x2000000000000000000000420101000000000000000000000000000, 0x24fe680000000000000000000000000) :=
(br 99
(br 94
(pk 8 13 0xc0ca8c89694561b6830462e8cac54a1a391b642036644270dae9438e646402426322bd2da852dacc8b49401a3ab1deb366eca755608cd82d880092ea482458ac2ed55c22566565c200c4a06ec603250250f65a4a027080908d38a0d93246ddb0d504c179014c932ba264215df082a64db064d5041ad6ce458823a30135154c92a25494d4009a825d8c2632a59512a03007840db2c00d49326580ba3011622ec0497522edaf85d6076264d24c968086a2e80894b55ec)
(br 85
(pk 8 13 0x53576332d25b11535b3d8128286d2c42f48e10d80a1a0249782159ca1987bf115e0c344a17414792d07a4b621580a52c660513610928cc444ce2c5a86c44f31338b1da12bb250bb254150ce51b2cc7086e1401213ac0f7e22b85598415d14b0bc6660c0301fe1b144a1161694050cd0412acd054308dccace2c0569b05c13d16b8308d642946739873053050ac598226de40bc24cacb6c0470b6c294e767cb7958a6431cc831c2bf63323e0063305a21dcb104)
(pk 9 16 0x1998dccd36b303e0d29626de6b2aa39c59b642102421093b0d257467b6b02680f13958221ec4cf048696549681d99e824c4daccdb0d1d33b7cd64096960686067a5041969372e04961b3c584d29c85da072404976813e62bf2426acde4d4e43cce726c642006f0c8d362a82e127720096b19d28422508439135667bc14ac793519879aae49a8330e44981bc2ab4aea748c94b3a87382c90077a093257424cc6726ed721ff93728b54fa40c7720ecc90062643d26a0649415a98d470dd4252b05506385d424a5c590824dcb3d87b0671331a874b193c2f21541921085361372b02427090801553d98302f085de124d02bd0c652a4f6672f22bce6090aa3d87300e564ac953995fce062c7b305a72ce76616866b70204c1a0c67257819c95f48cb088f6cfe60b4ea60db30523c126c209bd656cd72426010f98cca8268ccd496cb2102e92aede481a069430b2e14818420a2c8632586c1d5eb084cc87b577c2ba257ca12e4672982bb023a1960104b034a32176ba18436f1f5acc598010ddce0ae85df0ae878bac3f5990401b5d1da02baaa85b1825aaac6728855412aed74e440c252b2cc5d12c616586d7459eac40c24198430319aec0cd963206460a6d56056693005a501211ab1e404c1ae8a53995866bb2141949cacb62eb2c453e72a1d5272b42aea468a014941d2c20286626c)))
(br 95
(pk 9 15 0xe684c6555d6364d7909608e44a531622ab790c198eabed452364d25808bb4212c494848391bd8129a0539181889062ec243ac08b09c81ba1c89c82956557844894c03775e632088aaf30d96e44708021281026c629f76bb1760b648c75e6091d6b1a4479a0c7af2348025b032aa23ed04ae351a66860d4ed08ee86cc21a9c75ba1ccb080912986d6f4516c2d848408841181391841bdd18ac2e1b58052ad286c120d2c2f213b94d5904d31406d6850230a931ec2511cf6265268b46c1c27b3d628bb390da061ea68cc0d5037907a9ad98880d1ca68224c84d34e444110c93b4a8a39157f302206aa9ca693a9a049e66e8c923c96140b6c529367c8036b25e172c6410aaa6d293a1d7843222551b3e1090641970848e188ceac86402a68f319590114d3500a4d192c8b5a69c82b2509e6cce47989a7a0ac94229b042cb033edc5bd1144dc51c8e88da6cc530b3600f6c8f2c641206d14628ca8c61064b6c2044b6c23083a0a2749694ab1195808968e5222369b4cd5b2d81de1a04392bcb612b3a4a7aa317a46d361ec080d31aa8e855ed24699a084585ed65d280e61694998)
(br 93
(pk 8 12 0x18191918350672104539d1231139c98d84d972b20d6d36c52f0dad361c206aa80f4cecf31837abd8c111b5bc8257eaf415d7a2ce688c0c19dd8f620c3925a52ac0ac94f98324a065e6673566f5738583d868da131821a4a110f7764a64964023a8086d390e412cc808ac24cbe97986f8958684c75198bd16c35cd590127acd034e53d00842b2530080d267d6b204b326b9a2205c9839089fb15d2e682d337273346c1e805d784530912135cd0259a391041a2984a06fb03d3688809a80d6671566f4d2221f666c0d641c89909bd34903590)
(br 87
(pk 8 13 0x101e19969115af9416c4604433d8b5c08960ec2529c65d4230d02211e33d2065d5d21a044810cfec8604b613a8c8b5b68992549b0bac89641d90d640641564a70340a8a3158cb6eec3d1823b8c8998330259368f6308d2ebf20b6322bf21a045f2308a3817dacc308c27292a4c4b2e8c3f233546c218526408139961111da8c4fcd0934d00be681925558b581a3393826e84bbbe107545bd0879a1cad2c2044532646783b30d2cd848a70b089372d86f43069b599164aef436b2d2b5cc65e6c1eb6e4ad65cc39695cc564d08f1586a36deee92b0ba1b93c3825b195ac3e4646e8c963ddf08c2709462cd85d79625006da250171288a59250327b9a95b68750184a0377593f36b1bb0ab0a2c0e5d534369cabb1330fc8061a4cd5d0d61012c2056d2c21c8c2d2018)
(pk 9 16 0xa2c0ccc89aac9f65e812b3f237aa8045e66a19a0200b2fb4006644526d228de62b56e3606a5b4d85ec8d6c2d8aaf349b689d8f634c8891cd190887b768d2259321319bd0444dacaa89595615922b30cc0312c4c9280889ae4a6963593a903e6d6cb615672b219b5b2d8558c29321ead6b077210a37571823c99c32cc40f0bec51bec3ab8d56708197505719e8e19d842e3799cc1abcc49aac2ac61e907cc724c47e56ab0af023b59c355a3e03fa1ac806f4b845921d59a8ab350d40538ca58b7d22458694b33d8ea109aac8410d034590905126c3ab14a0482f0904308123263a539a18e93d19272c135053ae9c8f409891cd1c8345935028e4050d06b9a1311558ea0e5669a19a4b16c65b40f444da5b0d0c618526da3d84b0985b1904706481011179a8ea6538a87d8b216c646a51b8425a8dc228c2d8c86fc82ac8a8c6435096b3c216786d67cb2c2443459f9012b37b6b1573472f3037e53602bf2668321a2f7347a4b0881b220c20222a391a98e3e1cad560644dcf72b2e516b36d05ce2d530f624db4a7366d243d5a2e13c154f60d443d5b481a96e1479b49930ab0b4a06c888b2fe9415bcd64064b234c8acde8c5b59661584b41dace1316f317b220ba6af620b68258a9b4c5799a85b1b4c53501319bd044c11c9e6b2026112d8256119018092c0092c4d09811015999eda3694a04d662cde624566035580f4640101cad4a0d4da321840407228255f681925eadb421485c50d8004)))))

set_option maxHeartbeats 0 in
private theorem piece33 : ClosedState 218 (0x2000000000000000000000600101000000000000000000000000000, 0x224fe680000000000000000000000000) :=
(br 99
(pk 9 16 0x3729a0a1a2aea91d4c3a504542db114b751d5040880f324c8683dccd88695345acc3aa2d54184cb2656a46cf6114dbce6516006183327b0293792db06926d55032663481445ed3994a3401b2ca46402c68aa34c28cb237329b29284f6f9801a6d55f328460cc94a2c19cad420698ca365ee81ec6951136a1519d2052986914ce63a66704f6030d0d45d80c1439a180a9da8c6a02414b49de4b06256532d1a8258f71343785629185bc252010d26a020762a3570834c2a6aecc1017b5044de10a84d199a975232d2a4c180e0d007069cc76a0c436daec3057672798120070a7b2ee660abbc232c6450f85ca3cc4df99a801535dbca4af9414f6deaec26fcd46bb0193d8ed608d4e5850281a5a4b621ec51c28e12db125410e696f0b6f47430eb43287620343622e27ba41053ba6ec5d25d4b849529068a91aa08be348ac137321a5bc2709c32a1684bc2db4580d1a8ab1add308a1ed6900dba2d13664f6f994834589288b7e82e8991326445161ed43006723b43f6905007ca0a394141a8e67207bcd2d05dd3ab84994d0106aba6ee2cb55983541051d4bd99010d0960d14a8c32ca4045f860ae8296226536c43455421992859d09682d2560316953e125ce586854519680d70984c19580cb126ca1750d29a0aea129ed883d51184ed3521fec32ea49411a5a9a0a1461aba38451a68cc5276b2c970d064609ca9aed60b2d3609b7a017349b4b349332779a550ad8226cdbcd2c4)
(br 97
(br 79
(pk 9 14 0xf08694aac8d571a52c119560884b6b0902955e508be5cb0b7cb1d829c444aea1d44455908e5b584926194687b64cec2256cb5f2ce19ee5610d0c54053a47641c111f62b82bba80d25f1c6a8d2ae505456148a64596b193a83b0a7e5177a0a8a3bd4695449ccc451a68c442a7953414e45554602915e56d4de58551ed3408a4cf9bd4696c5507682dd033caaba98ea11a86da0451642042b2221d8ab45a4e86184761d585523d8dd591da2d930c23b45b69ab0751141d645918476ab117ca03b45fca863e4e51525353d88686d2c98be0498ff4179854a6dc88430acf172b268d5bce150b268093ce86d27c81924d5534185668b6d057558559ab49cb1d0ea128c8beab0426ad245f0c46853066a534440be9315642b588d268e82515e58ec37845969ad0de63cc1a889a42114c798b3cbbd0)
(br 93
(pk 7 11 0x3224b820a56424b7046b4308449834212ddd1111e608d52b1268d23c64ea64a499eb17dcb40c5ec69273a0951270aad557311f42047d23d8eb8b3d9ab5ac1286d4d666ec1210aaea617bd3821eea61265a84c2ac835591edf61c26afbc919286122c7d7d3c300496f4ce99988d2f42409a98)
(br 156
(pk 8 13 0x2524aa30de91843595d0d35e642110ab049b0da93321088f31087f92c5a6d1d6104d1d50cf62582ca4c44842a75054121db0835bd092c6229a0ec5544cac8f46c0ffbd0760d1177a121bf20c8cb79fc83222f73923689319622dbf244c156db9dc80c8222a0ab685ba18a9a4c56d61a0a3bd02bf22f822095e66a8b1120984dddaa6ce5210fbc9e1aac0aad4b5a1b485edaa6d4ba18415180951da85b6a5a89bca2d03335b5591ec150897b8362368acac234b42d3d81a18c26d53606d088446d8868a3159117a10c57a6861a5841deeca98681dfa461155a88d51a68930247546b50321523794a663a11536101a15456d95823cd4bd0f3e5bd0)
(pk 9 14 0x252b3c2ab234d85fe68b988c0c1550c69ba14e23030962d0491a81fac110d447264b0a30842479685a0777bcb45c2ae684abb21396c992c0b4951212622425a54855932281b7b533fd562ce12dd00ec85ba2abd3f687d62f472f563bbd12ec607fde8a9632581d83442056e6569b923a00ee636a0c7c8291a49ba648d3477244cdb32a61bd34d010fcd0d35163a6459c211129d3436de5bd2177a134f660caef4016f7e43b0b69bf260a560f72bc5de8a9d2f840d71d4129631c640ed4b3f68b9a221b52622a1fc809024f34d153e5e112bfd2ac7d8abe121a192f281ddac5caa9d24b436d2696b28612e5b95895aa60cf2a4ea62101a11459a8658c242223a8ec440ed161164293a188835a192808475e111a90f72b2d1a95309c5aa813e7ce8642da0da22e864261fd8b95506e08f9a104bab1130da8a1da8190d6ead6a644c1ddeeaed402319a9f28341244af40de1a588b28cdde1e911623526d0e13d84dfeae4e954f740692c6f08491e2da9858ac8a9531183b1510c28fa5237a1d8e55e8480931f4f0ac4a11d246fd1e7636a9b1060661d51af4555b4d85d97a2ae117a3392f30cfa418c155979904911ece128de654c190a95323622b53093274c609134648b150e5e107c14050a6931c97b5305351de97a2d64bcba99105423ea57a2a45756e58128adab9752489a8b5ad9ecb36229a861529bd2adaac840561aa0956221529a2bcb211070a64ac54d4054))))
(br 95
(pk 9 15 0x1cd910db124e34ff2d85b22bc6053ba02ed1cfc47efc8a91a10be451dd11c4e3450c0b3f456966b1a7c82ac8433430320082c662606627ba033daa1be4152108bf2331a09f43ed297da02724c5184eed1271a81bb4e580821dd95888222e8b25b1a010051a068d3222aa3bbf252c5703389a6bb41ec5105fc821589da7b35086c64a6a00a0213494f64288d294d519ec74b9051f23a2b721c25b239580e9dbf2328a2a7305510d4b0a8034549b2c16cac00a8c0bfc7744505074f19113bf3427096801b264448a89a968b60307437210f92d0588bdbba016151263be3ed15759ba0734cc06d892d4c740a8ef4c0ff14cb61df18154d2d9da030011989f69a805889a68e8a8a60585a769cfe51414377e4074552614c16043da5aa2e1074024e934745a2e413d20a0c8a6028978414f6a8c8acbf582d2e90be426a8cf616fcb2ce12509d2d9588d6c254e60900499c8844a13d12203da32230a7f20693a6a1926642206a22a05b765312b3a0943d928090bda2e52b051284355428080dc04cb014)
(br 91
(br 93
(pk 7 10 0x2539bf2bada176fd1b494065dcccf3112032ef57c21e3f2430064ac8407c744ede80df25d84ab3fb3301c084895939b2411e2d32403395b495564229a881a2300c19b58190d106299fbe214dc2ab13a4bd2bbbd390212f644a61baac3a4150a2243a0ace7e2169280196a53cd4cc51037757a2d99835510a77b23d630)
(br 107
(pk 9 15 0x14de1259e9682d2d908f63ccff5fc94164ed211273b0930de511a973303aaa28cf40a16c217ec888ed45c964741f091ed118591467b5d4ac15561e891552e4f951151d3f647d3001150c9abe505435399687fc8c8726b212b4ecf40bc85760424b937585941d5604b16f010d2d833ca1644704b3340575545b208e89daad17b41d0d0823a831467b0230d15518274b6b60ed6c76d6d0b2f4f95d6dbd24c2d274b43a1cf742efb6b6aa788dbfa2355816ceccc2e88bc8d4d46309441df5835267e8ed2a9daab928a0bd46276237e83db2e566addf9153276563bf21689e0776607c21819210124436353a726bba9eac146760a8a22ac07734af253a3c40423e9d5f0832421ceeac738849dccc0ae2a274f4b667f2e1284067c84ba14cc6d5d9281ee852bbdf900aac1281d5d92b0182894f91ce4a1b46df9557ea6c195d002aaab9d83d80399a567b0662ec473326db30e73d2544fe835958d589b4cc74d98e83dc9150)
(pk 9 15 0x1e55185ed2189244474b29c486e9574308a0183a6a49ccc3cc27e47ce86722ad261226a5a422ac84bb22e42f77b40be9bfa3b449f6ccc4d2d80d8a8860b5a812a4c85330d485d22d5b457f676fec06133b9fd0aa3b620dbda03789cc50ced007b42666268e8d49dcccda1b474120ac7412aa13554743901bc20aab09485d2f3032da094842998d2742e9489f20a3e4140dbf5db220a1d08454d261b2c4f91743633436d08992926128643186ca7db3a39c289dd0943e91c2320cdeaa62c4a67c94e1414c4a129a82c334b544356a537e829809e611404355428fcc2c29aac0bc340686b0b01288a8160160569be23335168f335034959a8b57a2184307c3466aa0166be30a586aa82a0d429d2c3417066cb048283a28c4968b5246ab0d3a4fd3e456f5445ffd0334500584a1b6209a5b6a0d5517a1aa305021aad88cb1da6a0232c5514b1276f4340eb249d95de9fe1a0685a021a9425592b353fcbd65855f88)))
(br 93
(pk 8 12 0x94e69280cb48209306fb412acfd8d5741aa08f9e181f6c6d144215d889f6bae5f0832c45d37d9c208ba6fbe105186ef493147f43454c512caeaa600733254116b68da7ca8b8484da5e842cbf15cc81a08b428c377a165045bba144a19d85111824ae7444b236aec422745da6c34467090441bdccc9589379ba88c183119f683e27097b136ab304e50192c0c85223d8023206be3033ec23ca67d92b5d805f6304fbc94ec40f84f66ec64b1a4479b2c1284e4c140d5a4bb024)
(br 107
(pk 9 13 0x39a8a0222cb7588436274b620c422ed55da33ab1564ec55768c956176422269d47e445847fc8f951fd0eb81a897495996196228b210183cc573ad16a98a8308a349bcc5179fc808a4c05fc9d63cfe416aef0ee90d0c289bab210aacfd11a894b412880b06a4a22cb26ace4c24c05f082bbac65bac1085f4303f65aad1676c1d6b23db2d441bacb1bc84213ac0dc06f45b2064200503304e73a5b07bd09c20d7e803fe93b330023a227b959a8599daa89a037e4dd41bd590ab1045564147221a5587b2d97e04927bd012aa176330b00b16c51c88f6bb00c1781d25bd888612885485aec2fc01f280f6aea4c3696a3660a4d1bbd812909ad0c1ed34cb40e563f6cb135e6169f37abb511967b08acba10dacb0c2cbbd4d3d8352f77a1b17a258471966be216a4d3a206931264783dcacb6757782088167b83502ee8cb5184565e0be60d4bb22820bbdacb2d006b6134b41450cee0854d35dacb2d274b44b14217e83f684d768aa9aed60a669308adb2b49a2c04b8197b33ad9a34d0bb255585b508220587b95a6a8c219688254d34f44d84f9ee9a004554dc4b243a26f289375008681e906ea649d4)
(pk 8 13 0x795a494f62b011a85fa0e0110fb400ba86308405840a3579835510da6a81ba45d8682b268a30a6a420490834ab184b509fd2d04d008c2030a1b45bce860ea02800c05964ada73330b499b0630c8a1451850bac24a42ab12219ed0bd331557a0948522050677464c6db41d958ed0d54597432daf44a420bb2521458530a6327b03245840d661b49a442ec89223d8bb19911223d86c0d8027b65cac864d0562fc359d8551d4cc8606aa27b1193a2f78435d206c375daf69a274f605a28e69a82dd60041614d5479fc81580259ac8)))))))

set_option maxHeartbeats 0 in
private theorem piece34 : ClosedState 218 (0x2000000000000000000000c00101000000000000000000000000000, 0x2224fe680000000000000000000000000) :=
(br 99
(pk 8 14 0x24a4bb59921950242246ac803658e86584c08cc90c8c6599ac2b132c659a8992195024b7842c6471a05b32435bb18986a2270844e91be7dacc04d8c2d095b035652a428bb62088ef0ab301dcb25ac6d8a6868118ec341465d334991165c29c95ba99a9460423a0ee5181a3383d3c2125d15b6d823324abd21184dacad6bab336f8410acc36cb37188d4d0e46fb10b1958d1caec8d4203b1a01acc2edc743430bbc20432b23075c62cc950e848cdb11a91a2b1e9830a325ad46ba2ed76c608dc28c96b1767228c21cd9926537844a99b32220d190990d4dfad96090329a0351826aa8114a874a62554622b08)
(br 95
(pk 8 14 0xe6fcc8fe988622359f10190644646c9199418cac80b0d0624a13190cb044740429c0444962ba09a0d56a50948d0471ab20d004360b106e3a50fb206531a8f59aae8735d22af6fb1485d229449d37c670c88a25a34190a6644432088c82604475e7620a72c474260349991a19d269ca0d0c0eeac46c45f9593961a0e565550644a0c2208b2ee63108985638d3414888efc84b064345903464e6d66d87af20882272e3798894d82b0e9623ac21cbca940458475c616c8f0fb311623a1344c3d11b234362334d1d0630d89d258085b0d40d45ed0982dd89622c9cd884608c7c92343624acb0d1f2cb78872827893abbeb0b61aa684af965a284988a23ed0721a4a019d1633a08c9d117b5844a9ecea66ba0a3193d0)
(br 93
(pk 8 12 0xd0c8cc84bc8baf203c117a32b203266d8ae929e40979f909d0186aa57e91b3a0221966c427437015e87258e0bcaef6d4600a66484a60893b1a4b00703211760f73577e400ccd018b1092d850bb1a7904219e90527b9a22257ed288d9dc917499c14de4928f913b4a60d29330373674957a0492bf66423023117e8c1994d84801d2ce84d8cd591188bf4f5cc8f111ecc45fa17a030a74c8910d9909cd1743bd4ef427637340225004e4a316299e6805b54619b12528b39a4a625d4e913fa5a52a0c515a9e2ba114621955974669288f89b53f7c47ebca771a0c40684c28acb58ad1a2c8bb1a791913610877a9de8c81952c68bd190b362110f64626c)
(br 97
(pk 9 15 0x322cb0d8de5d09620ce480b8ca3a9800b8c0aee6f41cd4c51de80554284c564d7350d4370321559859d8bec53c64197daa6226325fb04663f42c9c98929a8110119a627c84491e68a60e8880901bcaeb0d8d080d0667983b7a33d28251e646c77e4a62693bcdf9304b5e699a03e3b62f9298a34513bcd191844bd9a23e02a3067826a034a1190359a2ec6c0464f60697b8342a3812803793966b0434c25e97a3bf2b138d84609ec1a9295403e02320d2f5b517e40d479f9268020a8eef21aa32846648cbda1d580c30bcc11779a1198c26219dac2c9882535098b197b433a22cea8c9d8c3821a03e918323c8ce84129a9633503bd4ef5468a01068e30dd3a00546aa29c179d872e244694c1a0349464794483342020161a82ff45923c00f2e2446a28291121f906e013e4190d09e12caa6a30f9a1598485f0102ec590d09e126c718e3022426a4b3cf2419753357995b1d002fb5196811b86a306aad8e8350ee7981a321247c68e4ade096b8d0f393cbc11dfa41748d5d38574cb35c2357401e58c65d307a423162125b0b4256e85829b1420e8a965061ae11e634d8176b4fc1362c90c15c79395dc10b30589b0b2e309074a5e128d36166588e84cb36150f0c44c2d09a15982edc612b2024108cf2c2cb8c74a606e168)
(pk 9 13 0x2539b22c31ab30ec08df7f2011101a22fd02eab6b1a0598d008231b295fa4ef68ca28a145f90a5ed091fa63ecc590c445116586c936ac9d6d00e8d8328d80526067e4f53a2301a2890834eb29476aa3a508590ec341688832232cc469ea28962ab0c8d2a6a2429c8fb409608d17b64606191a17684b284019ea28aac3f3221165a4c01608d152218645748a0893b432208dcd01456108d5412ca39d809acb2ed4475309d26d88461681b62118a817192cc0c56b4a144461a2a2ca2c48761145a4e9683eb506beb317e81883e2359ed7892c24c8a0f604f689328c15b0f88cd67c331031f0c6218acc1188b2b2980f80ff0c4bacacc2562c88d9643f0c4ec470731961b24c50ce80a8c26b0988660e8cb2d80832185669be24e83bf14d7688aa501a8a11845cd0161598235576fc91232274d72d2b60d5462b206c2f10f3f2a359b083b1660ad84cb01630fc9f2298cbed608cdf95d611465ae584b5aac815b0bcd46b300d3ed4462128a602c044a8187237ae8ba012b63b2985180401d0e0acc30e0815b08)))))

set_option maxHeartbeats 0 in
private theorem piece35 : ClosedState 218 (0x2000000000000000000000400101000000000000000000000000000, 0xa224fe680000000000000000000000000) :=
(br 133
(br 107
(br 94
(pk 9 12 0x8cccba9ce86da6e8145da1deb685b374f61b40a08db4a3450b35d057f4621468a7af315073ed2fc460a1e20a5cc0601527dd0462a922028d0f67abb7a0177438c240911406352608d4a77ba1765b2848ded0a639bc93bda256341a21ae8015d5d85b0a2a30dfdb59163ec61dd45a2952058622a2307dc0f74168b0dd4fcbf488fd3f5bbab4584686fea288430a296c48d17b42121fe891058451d2d83490acf7405b746d3d11c0989fa2c8c14aa24774093f48190c8d663ec6d452fc7887e8a121685a0a6426d789fb598682159817ba02332ea038eca64a87454028a8da551084323299161b58446348452fc04b634a0626ea3aa857690d248c85160bea918462108096cb5474d00de4454b48532d05b91246a43d9680591dd0ad48173c96a5312a5370af4791da2aec1ec754109b956904fe879e99ec74074a60a7231e5863415859ba00984)
(pk 9 14 0xcc88d0908a88b3beb3043dba996b313a30b6a4c5534c40ef264594e03a8b11c298754d9b3153d8b300454c91d537c200dc8763d8454d8da6206684f7824d013101e8a96d3634f6030aa81a2a5b014fc2f401550a64a94e847a029427501150a614c8da119ed456596ca91465b13a4d791ec042749ac20f46455fa28fea6908db4b02a4aae46191559182a8a768c81945ed2d851f8f6934ed2a85145ed2d81d51f6851dc8d20b6d006a28cf69dab31d08606451ed552181a4f65705361e4a33a4527455a1114510861913ca68a23a0b6d08b820b645035453674de6e422c7545268284594495a126ca9ed8dc894514863a08a2291b01c8a28451085161452d886789b4450d10cfdb5811453096bb9284022d82c22f6b2d56479b110a919910326209e51004245184a44a21b4c445969303d30684452629773142110f656e70667fa043820b67444a214222432a2d244c20c9ec06f46387951974ede554830a8c05b4c1e551152e539404f26580175146a3d20c8bb95394))
(pk 8 15 0x16179b531cd0ac59aee692c694d0f3177742e92d7aaa991ec22cc9322280b8d050b32dd3745f15c374826223544545fddc580c56454d5de8a9c60a8598ae68566685a94cb2622a11b32066a684542733432351418e2d4bed0338d0066ed7664992ec0deea7475a2ee875018cd158d40d746eba8e33a8eb320aa290c319908da1455aac8b511e68150a39b532321dd117c41462468bbba6e8b22bfa0848a1b08bbafb3f4622a5982d8d5944822c8e3456623337434d490fb47e831150bacdc68a915cd318d051a48404cc7036216d8a18d59314da59db121623a26486139d6d831c94d8d80246921d2fb42061b08bdab31a63120224e964c42c98c6a690e6476932cbf58134cd0988bda1cacc6a0732cd89926776aa0b28acb2d445050b4))
(br 135
(br 99
(pk 7 10 0x24ad2429a1ab5353a421bb69b0ac1587bb535311583d0e856588136b1a2c56472c690ca821012ec343512b1b6aba3bf6c1747715866868b424421361a1c91b627b4d6681228c1b908a6146818d4a61a536eb45ed0fb0d5aa2816d0c84d408784668679546eb12a54c84a3214)
(br 95
(pk 8 15 0xc8e69a9082d65133769196405ac8677dfac91ee8f58c8fb2da0c48f743ec04642540dd63a049c6828af8807c691d02ac881908a64501b5bc171339f6a361f77b08b1a29c0df6730108bebb16c6816e740403705d2df6dd064718ca351b05f1928666cb7b6bb3b7c5030131a7696c7ad7606b205b228e30de3564a60e84a328185341c0c320048d12c0cd2348a68378a28e41c88d45ed0d9cc0a3ace3c99cc24c341ce4628485eb1df1ee806ceb03469a14d353b4166a0d822c8c3673028163edc63b4362060d94343211292305a4c114721a212e83214b490ca8b608a2964c225674f484109e88d0ded19a429381811818a329810ca87634bb0f5571b03da16e38d0d184b60)
(br 117
(pk 9 15 0x1cd298d4d51868a8351761bfa2ca8474eb074aa189ed9608d3b0a6a34a837228178a81a55b09fa16909a88f031f6cb12b03a1029a8d2a451463506e05832a36145298298345d99602da503219504da99a9461a9461098546658458d01218d43189610f65a7888c14d968b8128baa80d02fed55028610d0020b35ad93a5a1cfb408968530c868355582da436044f36910b49b4861024a6a315903184d21b05ce81465a15c4881ca88d35b52186c42a10a8059098a4e242c85b1c62fb081686a8c94952116ad24308fa110c4a83643c745aa8c3a2aa8c518f36a5395218690d9690c8590c00b5d0d6ea94b4360d4bd9686c040b40d51968942e8bea340c66c3505b4a4c0105a125a8860223685379546c22f93a0f8b51d10d26085841ed842193a03009ecd1feed58b0163b4f6327280c6312138d473150019d83a0c28a2b3115558298aaac1a02f55034ede5156af741ece5150a317ef40403276021496b0d1481a718421ae5558080600d4515519fbda00495477a322983949674165145662b30ec870cc0f65a82b29aac311981783672f6aaca67590a218348ad8514d556620453591bed57e20362ac311e495390f68a6a9301650801ca8694a8c09051433a22828e56119558081a850e4d40250ca3bdf100d29518f30106404509ac2c8c8416908290c83da2b2c6586841841b1e566c276c1608ac13958484a317c009e4950d0902b5d0d0)
(pk 9 13 0x94b4c690a69a86239cf4fdb37b45a9eca874d5d601b2a5190b035152a1379a1a2371bec1e96a7b0ba510b114d4e37d86d42c3dc17d845e5611b51b0d5d830f292afb6d0aafb05bcb42669082cd494e121e7d86a22708228a1b80b250451082c224489a0bcd2135c9ac80f48461e5f135066909a96a728856ada33487b48611584fb216b20f4aa6123796851676108c28a1d05b68ed5180ded3b7253b05095cd212531284e62d6064376c0bc94730a19d215a89dc9850450d498a8b608526bba135246aa0061ab260e9e866ca9096b2e867310305a86222980cd0aec7d80b2ec2212a6c5a14cb54626d961a103112d0452149aee74cb9186586a32bb05a126596c045859614c0d51bec24cb05414c00d146584422980b49b08882d953b5460b6a6432a0865429843ca3968484b43dd0c30e0a8cb606405928324d518953d2112942a525095999cac29aa3036b090aacd40726006860d405a8c6b7b31718c8036021462f96c220d0c4b303556035c71b2a21004642b0649b14602ab0a5da816e31233946cf21a82c4206e4690ccd26950d0aaa1216e30d308166203614a301b3a1a484d585420b0930f67aa13531184610110b61042021ba6c342e8bba132628e84c3830))))
(br 117
(br 139
(br 107
(pk 8 11 0x39b1a8acb2d88749808348b6193dc498a39d8ce4c3b0105b5296a9af21a4aa16d6ad2064044514421468a5308a5309b432d966d2a1790441d8ebeb697902228d66127430100d9608c44088532355535e547e2224863b4040349853005573b03dd0a6a7415f14d1154b4d1dbabdd2adc62d4768c8085b2842a3a1a535e4ad964e501bdb2cada08da22b0615d54a320354602e9a28c19209d534b98aa32ab01034754d0ce11597da33eb1830a002ba65a8c608d4)
(pk 9 14 0x7963407b48505c311424321b51532aa3a12e4c1366554518312599285e47914c0d51928a61dcb106c59bcc94a550e8426405343546aa0ee2ad557aba105c61b4e57b71ae860d6d7b71806bcae8e30c494f2da2b62025351e57400c05747785d58878beda3b5041d127410cb4159b68395ec34208f2bb7b40c2beb1e2b34d0b3bd8353165bcc32d045ea8d745f0e3002827b5980d193aa8c3c86431791ec4d0d518b35180d2cd044c86de84a4d6287874c60ba4b62718c8760055349e840b80ee02a39d79812e0d88518f22ef4de422bc80425460ee538882c4aa032302b28c940a989a9cb348a2b17a8a1d8d08af2da368599aacaad74334d14331d2f3166dbd0ba05cbdc11e4931117b1a335ac254150c6dc1146158baf31e5e6b98bda152e094b9590c115e48608ae301316d89334e1ba88af5042ac4142b74318d0cac8b21f66ab31460eef756ab018808c9643aa6a08da931105591a2b3115f14555acc28c769a08a33335c31992308c2534ead15c608a14c34170aa2859da8542686a8c46aa16ab305445c34948a5a81aa319a8a021b4238e162ac31892187b6582a14c340d0d4c6d5621516a5188a32cb0d1882d86bda636a1b4b62f6d5a40d51a680818d88b52ad8845cd0149869c70ba12ac0643444068f22b59f8bcc126ba0c4b37981598acdb3590b31a40504ea20802cb0d208c12d73496e9868172ce863361b2cc348ad74c426ba85da14d05406aee6f4c018a37985dcd25acc1b498f5e6dd45ac15b4de90b0078226f88bd15b49881996618e68))
(br 127
(pk 9 13 0x343322b9abbeb0266a321821b7ab319041276c43451de81da9728433d8ccc91c8f2827cc193d9ab94040dbd65b2429434275300b164d4163e6334cd8254b940d8d4de9592b63a1be3b0db4cd4f013fbadad63a2c45197417b942135592a6c402cd466d8d484c34622e82c740d50c06c682aab3509c680166b1a468f5d48cae8951893a6f86866a45484c0c91b3a024275d48d400e541a268c7627ee540989b6353f30d035a90e651963521a908174ba903981634d4a6d88ad0c2c454a6d893a72588e6729aa073a0c92a123343634b4846362130532a4b762153620dae8b60a1c632220f2431d188ba09264245419027262a646621300d5604413008ea1300862135585404e940aaebc8d56418aac2659216132342109cc802cd66487bb2131918ab143191096321603930ab012c84246ac98b480211ab36204462088c40d018d994de5d48a31df284ede81228c5f9d21616c84bd816462646724c431b8c621881251a080b5de506de50508c641b0090c98332137a2a10cbd19e9057a410c01f2bcc95a514b7941f28237b6a44d1d07ec43c93a3a2642476c41b795e4a31900954b96f41cac8acc9a805cc98899136a5cada431d50c19095b6f290c320662adb44101643326a9a0146a08d4882eb0a752395b505c66a15632110a94d99550ab104)
(br 147
(pk 9 13 0x63687b576cb29006746a5e9260ec06a66a2c8361a17c2c92cc418b8c01803baeb32c9d518961aa2b2c0068af10c5968a03e6a43108354bc32c0f837350cc4e80cee67a32f410e66a44d3d9fb1099a9b52548b2669ad4a173b32cb6086020e6621304d3da76f99cb24861654a019908603456a68b321d68a1b61ba92c805c07b50455a993a22cc846cb00d88c22ccb698de81ab2ed46264c0445c3986ee31d81b397da37596622f831ed1d83349753da8ff88152a86bda1776a789524b4d2649989153339b4309e0ce67cc0189a8408ee8a716775bb1c650ced881b85e022ce7ba86590721cac88988aa89046269a1a0459de5826277961a19a03da3b92e360575925974a1bd8354e823ba2caa94ab38361a38ca120613c590bb57460cd484036eb085da2ec84dfa18588d4670033aba4216eb63b4461b0364cd42228e606b22ec843340447759608d1455942bbdd0f7dd1da427dd6c1465324ceb068bb004f73abb425eb046588d421546a2294ca1518)
(pk 8 12 0x252439a0b4306c162cee8dd59a198fe31b7f61d40b9516614d5215c16b300b1693a6facc1ba98590134850eec6f6ac84e9ae0206c04005d5648d5516c0296b1b42b35303666acb481a5354c219da3486d65d44734335d444166546a28de414f3535463adec22b2c66ace86034690de682de4453edc62a515423a808597d9aa28e30dd7b0668086ea4b632c0b0a614e068a11401a92d1968a0a68a22d4829c6dae686ca81f4985911457230900de56d806e682f8cdb374396d8546dc8c2cd49c8a90984308734079604ce41f18879868484c9caca260e49915750692638e06ea590cd1506a0640d14720873427621880c0a0686c0dac439b1598de5822e998f9b0a18c7411bab208cc8b18d096ac41316d86e845344cfac2742188eac59cb34d41a4368a432ac2186a66914))))
(br 127
(br 97
(br 145
(pk 9 16 0x2939a5b5b4d551a4c9b8c44354588805e6f9ec3d92a4d0d4452a6914c296900888c1b54d80d5a89a1bc2718ec70988a4b5a54989b598e8208a4c14d8694ce19575a185aca92c294b655c23b01ae1952d65450a56b3029b35d9c870cedd45ad6d6664d3f590e30349529cd2dc982f07b821106a02e311468a60a190593ec8fe16ec3d2d97611a1b6b5d164ab2d4092de106b262e86858d484e279a3a0c7cd0743144c67421c61ab8d859222d64fb054120496f08263a3842d044d725e6729a0b632d58b1b0aac042ca2c40f5bcd6916d934d46c041361be610df55808ad96f268b0d2c9a6b0430eac24ca405c6ea07194bcc029a2a584327286ef33900679527420200aac1a90cd58e3355db965b01184549bba1859498ec6ae8090d59c1da2d3602c17560d20eed4a4059a81a92c76aa1a6c616d8d4323c8b0bb02d54523963b1a03b0905e10dadc8c035c602cd452f0b083449ead84291933db083a612b61a613a8356110c29e1a50048d394)
(br 96
(pk 9 12 0xd886de8ce490e84234f44d9d5847612749fb56c4d0905a135b4d7998242892d21dd53b1886043c9095d8929a3cbcc33182630e81272e34098d05a929a33b519a5084ca86607cc4c107b2a31090121ae6d0e54953065413a13246d2f45474b58556c613ec245a90c25a43a249e4b184e0ca9923a11a9a9204309f2c31125a408e6d6ca47662007063136c07cc421d662d77a64d3f290a42d49086d20c4f534322498446598a5c1790d3092b1d534340bf080b13ac213783530d1e5937509aeb135cca4004750346787a6940b0902336cc4751c77a63d24ad66062a16d9d426c76135b60893824d555a895148b36b56ff45ada65452ca5e11df4e0a96017754d0f1d0862a11d83171a0a4824335d44d7516b4b9b2a60bcca92b13524b4a1284759514813b30327aa1010f2029a184)
(br 82
(pk 8 14 0x86f4d8c69eac974048eb0de831b08791d0758536033c36b41871848c226d643b1c6610ec1559f59ca674b11b62e58718c82a8c5884de8ac1634b2ad061261921444a4b109310b5a1e32baf31a24d2a01077c91631a795d00a790257637841d0863a17634e5361e8c802230f2321a4a4c20eee31da4c7ef95827283b21819795dfde4828dc624cb18d1d1e49b023935985291a852b51c6523b1d4981a80984309a8523521585d43d2949b2c052d2499ca58b0b4de8ab8435049e62183b6b0a396e33cae88d12cf21e98acbc8fb7188999a131d50df6106ab0b26204f08b54de4d643b1fa29ac8193d79326e30f20a3b0)
(br 75
(pk 9 13 0x363d21b837a6326b06c91766307f275547535e60720ac9aaa39a90e19549027825a0c4467a0c2d26a0e8a84c0c534f54249056391688319284718eaecab673a2f4553a1a60952621bb660b5175b798b1bcd2a1e6954e80b9a3d859885b0f3cd1e989856a2c9896b430689dc29e9a8920ab487ad2037a18ccb6b62ecd204cb5520671a18cc4b4069762ecac68bd1643457d61b8ada0c626b885058434920c5a9882ad202cb4c4690b4c406c28eb4de83195b15a7475b61a4a96d8ba5ac29895b4d6914c740ac61016312d01ab32b0a24e3463719c9fa0503b7a2a0c60ae18718c82e4aac3cd460760b7ac216b05074e919e1ad9e57411b240ee9784df05c04cc4418b5d2f082f2a3c636c42ab6a315863255763428cf513298ab0b22a85a59506a9b59e0824e9453136721c69bad87452a489badacc598)
(pk 9 12 0x2b30bb135311191323576e62d05474b52f454219c86808c2b2cd72464cd456cd6879a126ab188e3798c9a4ca434aa6294980d718c8ab49acee18054ac68a5d59492a2576b62620d44c7188a24341d3572b0ac98221d8222981ae35d8d311246591729a997a2a07415b12ad263a123315580882f26a98a5265a08b8556c7182a3a02c8b4a81abb2b1b7a1246949c121829950925ac29aaea54148d41185658a4291a80b22cc7f43a5761a338239794d294f312449c1393489a58fccf20ede51ac11e4b149e14d60ae84594232f2a191a790f4192c5847674790d3482c12c1a06c6a6a7419791423a7950c641e9888e96384068cbcf094f825d1924aae893469c81dbcc4af52a1e695851a0321dbcb0808b0aac777b430d4a96ac750d6680d3ae6d6ca4c99485580a68561c93466d48c8588ec6d0895357d8355e8321b6b75bdc90010)))))
(br 101
(pk 9 13 0x5b445848556026ae580c14826146d265c0cea00935e77a04be5fecd206c270dc0177b69353266a17b351903dc9a14c4ab0040d290c808297aa33ec3ce74230020aab65811b2c950321af3c36be95d0ee0213b0101b254048d28c55c60ee2fb8cb598c2d63082de5742580ccc1ae4c10974265583d7905aef2c0171a004d4ab00b2a791d8090e0b01a02e96184c430bcae8029380d1dc68f21d0032149ed0530a944d31598aa999829b95ccc5dae8a55503a6a3cc050312a7b031923402028dfa128425b0949666a26ca1045847402721d4041253582ed28466749d18464174b2580d044163c8766203705e4234852534f4c4768c8959da10689d216e3190db58c20346786d6254610580b7080b19a101b6b1952f09067094a0f6929a7a7692d8606f1008b098acc1e534611d821495d8ecf4b58284d31598ed046c6c2309d3b185242dc65b610f2c23b05061126d61ae116b758)
(pk 8 13 0x14969215da682eac31e939bc4d47a3c66a3d246598335d1681a7690cd46092c159cc58d34c64659833a539968a1306b303425a2ed5525884331edb10567318336c4476d4f31337c40f66ab504ec4a91120825a345a290f76a6a22f585a7a9a269929a330c415f2c58acc638b42583409b559ed40ec44d1c7da1d58d0c9a3b6c44d0341158f48af876604ae69082e8c0606963c202437265ac0c58803c12129166d4523911b0567316908c92d4b63425346210f087b588ba425902612084743db26669ece11492b9a23037db2c422c96b690420b233a8b54d9ec5af0451e4c140f6367401b04a1c10184d9d69408b4e6b69883a54955b4422684b616d0b525d0964f66d0f604ac9aa6c26f341ac4b3412f845935b18a502c)))
(pk 9 13 0xccaca4c8553155e868aa896d450611de4c3bab38c258e35d11a81854342204974da70a49092a091eb4a6d8c84044c161234bd1535113563b15b7186a179a35634ca8ba58e5634354941b90f534841a4e5a492c25b4871a1f530253664c08f2a35691c6c26ac3a690265470a490ae47b7507a22fb258699512ca119054cd957d8125090c84528531135490332b9305e65813ca1246f65a28269408e12049d34d848953a70315319498a8697b5b284bd1556c3b254bb0682a6ad26c23b258ee02bfb32c0c8a9660543234acc6cac0f34da0744b3d4d03b0df09c213693630d8cd090e9a98459b262ab0841b90286c3aa69eae8e62490ccd7915bcd4e9e8cd59805a69eb34841ee699a66924e1b9108ec16c20e385ca87a1e6e4367a036da7a610346ac8d95cda1193f4a15904b3d4d59a1a509d18c48a13d8c2aa1508a32498cd9581a6ca624c8428dc653036328a0bb29fcd15960fb0a60886576f216576818f2c214632539518514a171bb77452f940ed85e40dbcaa60a1d3b93d1ab95729d614ee440e55267a096eb3d24845176539516514e13d0cb2195228258c8)))))

set_option maxHeartbeats 0 in
private theorem piece36 : ClosedState 218 (0x2000000000000000000002000101000010000000000000000000000, 0x4004fe680000000000000000000000000) :=
(br 126
(pk 9 15 0x35bcac233fa05caa28fe8b31d784fa8a8b032f22e5ea22caaa476154404b8d4424c76a23b47d4982454eee6984ea2ae6805d5722b7fa69f57d1da58c07fd1449966c997d59b0b68241e584665d5982c066f73440824094a8e5c551fd257a9d3ea2a047bad27a93ed21ead26eb48150d2516625224951608494461a386377454faf68549ec251f45515a46d1ec510dfdc1c9061dd118549c81af22847a432b0370e34289885103465d62888e3443dd90c4c000828a817d30d24c932fad3528a5a9096410ac82c752dbc6d42502329c55cd0a7046d2138210cfd1cc856fe1e089f8a95d18ec638c443051ba9112ea1a123f4621a08425d7249b522dcd113cd1d0fd0fc3144ca91d79e2823c0826913a17a851a6c29e8c968e36235df53d06a8ba732c7da1a5144272cd174452d08555da9a177b4b108c)
(br 146
(pk 9 18 0xd6e6ca8ca0622bed4ae605144a9318e802a35ac3b676a411d48e99d695eecdb6645d8ca6110b3361a91832a99208652674bfd9d316277f4792a73515f4a5264c8c46524d461f484b7f469146b1197d4b6078a39021085e628ced8529453db989eb1eec649fa1ec7d45319183df88423d13a7bc531ba6564ac7ae2948ca32573898847b0ec4ed0be9d3332677a2678bd21f584119187b327b51614a410f293bca1b4c5965547c446c7d61e51a2a27a0a9e984267d26332b14a592be99d2abc5947e8543193b73d32b4ccb616cf27ea8421a10a48599ca884d9c6c99084419de995f694e29f4148f373331b47b99de82eb2f68a20a00b56538a0a7143eb16e4669eca476b6d2dfa18ca5cac34e694a2885943290bda317d11833595152a790a71404217b53329367cbd21b6961b4c5f665cacb6506551957296295144e99584e9490d0e2e2c669682bd714224cc693a7b71469c101fe28f4fd056e7a41407e7a854acf214717b4b487d205d65692142d9a41d9690db7b4f5958883ed9575e4708138f61eb490a45dee2982433c86d7a87b5d32c6ded4cc72b2b6f6e2c0c5eccd441e6e40576a663ea89e8e4150d6dbd5183b7147a1e58bdb2b2d145b402865956d5c96c681ede85bd234635b4f656034e694bea288465794a865452d0fa76dcf9615e41ece5306847d1499a538a2d10a23ede5310b998c8ced29a58f403f9986d3139d13294b0868984e94cd73790)
(br 134
(br 145
(pk 7 11 0x363caca14d0c95d408c4c47e187693ffa4a48fa674226e93a4ea32d4c8c6976123522a221523b02235021e94888a9da48d48459488b1465a9c509935ca44b438d011a90f632db03a4a0df2911751ca2248d48a814ba857a472b28)
(br 170
(pk 7 12 0x49645056431a9b11fa3a652a4b181fda909979a90659d914195046a4149e52a58d4f6c8c69026ac8c68aa1073489951d039c498953222a755163542981a95db17db760c92319ec4b1b5562104079d176c404516a6460f33b62269da48c0d4aea0c6465f6d893a09e1b0c8154519daa4c923b14c89d795dfd12a99bd1d0899910667f4066a61514ed06e2147635030f462188)
(pk 9 13 0xa0c2fed0ec7d63eac855ca017b913f622c9d37332b203b793e8e97d59995497bcaa93d633d482a24454a4620a714f627ccc0756d82e1b3484bf871b21846ea41b662ab98d321bf9a3a66705f49d7d1233a4eb287505e6734fa58b288939c07003a64b10d83175cde1a2827d66ca3e85983375c199253952a54b28b9e9c1183d2fd91099f4dc94a449d91518523f6860394a470413f821d09729772ca29275345c89fc10b39d01c20c9f18301ca677a7b4094c1990c73bd25984ebaacf940d98c48889e5b922cc9949d429235233da112c86e9d1c33a188a8230226606f44af08f261750cb2b3ac17536c742a4c7162aeab6c1333aba42988c618a285931c5832408ca2a7422c28b45d868159d2991692ed48b9fd0f7338201bcb724cb6c2cf95324a81245e4f4036bbc218db683064c2cc98e2c0d18ca92e7546deab0664c60a94db9fd1d614a1a44b987f0a62fd3a86dd2d8b2e54b216677a9311b498e4136e594852e61fccc286dcc885274a7f61704999690c60f04ba1d7078b3d07a62d667492acb33110e8a636d8b2443746aa400c88cb85e4167324aba245e60417686c593226c2c8ee455a1b162e80eea0c4b93a93faaaa1fa623275594ed31154b9aaf238536c6536d7205c9190b33bd237230)))
(br 142
(br 94
(pk 8 13 0x16dd4bedcc270976926a304bc09230c7334c91bd52243223122031b998211548c32ccd1b0846965b988c411f664b48a0966444cc92de8247d4512acb3300941993192895651324a631f41d62646a45a12194e6f21f6a4540498c54bedea29731599590f119c5909486263d0046509050697dbd5aacc4616465050118c2408b0825290905084993182092828487d028124b33c3002fd9324a2271b99252116cb21483b221cea6444529031cc92fcef406c3d27ea4a3ea5215243f68c8349481d26776f3593e6252c6b20e64aa228ca45d89e1b650520f534a7b476a8ea428c2909268f208d94a5a45548d4855293e8ba0394852449124da93d6e6a24a0)
(pk 9 16 0x754f655a4a4c9b93aae632a088d1d6514744148057422d4c89cd741d0a7b636348fa33899591b022592892acb12510a429348cb2b2b89b9fd1b497fd0636bd54104a222550461dec40ebaa09235108c3aa4654a8ff6e47444c2434c6c1ded14e2eb372b0d200d4c89f5471b0290dba31332c38bf151ef45bcb7bd0393a587f14117a452960a27b1a2b131d24c39499b2ca81d95194413db1650c3fa15194fa44cf5264c87a30c4be8a3caa37d196ba2a004ba2a16c2910664554b749cafacb2c5941ed2214bc9ca91990638999328e8c93d32ccc2ba544599028ea04cc8827a3b1a76873323291635320f4d1f480c495657ca0cb6555958e81ee488a4c9e9140d9ea661e9947580ece25931b1045de514865c4b24f441bde50721e87aa2cb104f232b2e56562248c28e664a0cb0f5459574209e44f0cacb9589f14ac512fd7403aaa46a89045dca86590a9a7a4fa8faf28a912f519190bd4108c82b223b6a6447cd7713291ea0894aa4610e79586e40db1790a97d5d5930932b2084523c7955299b915244549333dc911d2e44ed316522215223194ade94b13e5cc3fed2460465b8c9225cc61a9e53e9ca99c9072b352fa7318f37d201da7b532232ba1c8528a811cad214a8ae8511879737522a5f516c628fc42287b454104539d4c8ee603b52fa0721cd490c674568c39832199cb12697d088993c584464ff294b153ed1418e4b90f3204144d4845997d0743aaee8afb13ca34801a919394228ce5baa4004870))
(br 94
(pk 8 13 0x7f625b72aca2503664e1257e6ca167f39d0416dbd444a5e0d642c95a15a1807076029498da656f409274b6e60088213320249450c56f421b50469d37653cee08a84d1179d54932012d92a9115053cea364e9365665c692a756377a5955173004ba4c928684de87b25463410fa4ab284a0848bc802d26a883eb8b32291946dccbea2400ff3293d932a94a85fcc88a520494a6494116d4e9094587ad488948b3220e852654c848e82ad6d8932521b61b157096b3e723520c691a9264)
(br 138
(pk 9 15 0x3aa527ad295fd00a2a8b53130d251f480808ba861513d82a58e0b2c65194a96591b1028a80581dcdf3157a422c75349581f9188824714544500495658d8902596b30a6fdfe9a440922a22347a26c2f49cf2bc8c1e54c94a0478b0a2e64542a953222a00ff17f462bf7044ee0cc8e9caf33303999de865a97283e0749961ad79225d268e2834fd39595e4f329110c52979de97a07b29133e99dbd3dfd792902a8fbc814a403f20872b2609eca49972ab7b300fb2948010b6f27a610a7f704469e823f95323290b13ca912f5057454a934613d4ab43d2a4f1c9793d152b22e9927ac11750444cc994c955c10e9e32acac526479ad2345d41bd993c4a4ca7a1a3ad0f295297fadacb12b9a082946e8a89ca0ee3d36782f27a01f98b6dc49121ac21eb7b3a13bfa7b7b5a1498a822242244ab594412573bd3123b322ccc8ca0a8294e09ca1e4891da94c8b332489fb736d1e474e0aa8579444cf7c72402b2474551d2243dad208fd99ad256b43a6511332650549dc1bd79992645be50d252790a4f2429e806b60db837b328272bc879e510a7a9187a631d50420b2656b434af4)
(pk 9 14 0x1fde93d27d3674b6276f425e9b3b7b1aa1849be91a4ede8ac686485b5eece549983f2a19022ead48c5a9f10e853c2d58548df148c30f8fcc4f983329ada518003ead4a2bec495a09a7b8ad5948c591291642968ab43dc546c5262948c252356a51646fa2e8a41d254ed0fe2644cf465f603d89841e989e5548a932fa1a535e5d46aae97b3a2f5745717541f828e81c9864436c0bd2dd43e868523cb08a82fe662a1e29bf326752b22a264ba521e46dbe8ce1e5f45d6da5f2819fd6e5075d5b1a92a52a00f8b525491b39149c3297ab63538a176a476f2b0b683e468a9d980f94861156d1f75254974c5d11505400f8b635218417c4a180ff147af4b4a6d49c96ff30e57d264d54ee090c2f67534558429266db0a983329509bf310f52e5510d1ccc3f3541182bca99291e9f41d756a6f4d217636527a0531b3d0f408e965bd4f69e933bd0d3da7a0bbf6a67537ab993bca2a52a1ef68c2da03f6d8f46d94b6115d9e09486d1c2a2c51515c1aaed3d4bd44a411290390f4754da93d62c88244c948d5a95534b082930724d2046c34b15d510f82f1ed83ece96d46f88912298bc219e915a9152748aa46036962b827b0db288ed918c874b54)))))))

set_option maxHeartbeats 0 in
private theorem piece37 : ClosedState 218 (0x2000000000000000000002000101000400000000000000000000000, 0x4004fe680010000000000000000000000) :=
(br 134
(br 119
(pk 7 12 0x1dda90988ac5e436cc64489922349088b14159114883106db9103990d8c688b11112ebb23109c913a51b4515313418260edd4260b19de190c69683ac4d4813224edd484d125d224244ce248221a9017aa49d41b6e56440191176264893321112eb22c26ce0a2e0c1d259813750a566821dc6891802db9106175edc4a2cedeb089450108213f12b308995c1152836d84e0)
(pk 9 16 0x1999115a909889e43189036baa19123cae81254c4e057636064120ec1625b36120846419590108981011902122912028b1bad881a9190314512c3ea0948aba95b01e74005b75b0c431a941ba82cc24a90482b3a5343006a48a2a4c506db0522a416110a4f60204a42127b2dc1ae607604530980dcba14e29523b0212e860f7020ec0841c503c24960b21d82b3a7bbd2d8091d21634d884de83cd883a0ee74f65362025c7a5c602641ae8e18c80909c64205e409e93c8812120d88c511a94eba8bd3d84d884452605444327b03b9d048324ac8c4c0b8d88109484a0110576c58b3a4a0219d99aed0336426026c41295323ba1315a1827e918819708fa3bcd9488a0b1430a49d0997506891e83d15752585d89c0a0cc41282c3aa3644cc702162bb02e31300b7ac5466c7455a4899282d5901b8ec4c941684caa117215da3405426895d11319076ea3236c750a48424451df0cf4549d0b77d150c63b1a0485f84c151f4541105464898c8ba40a8e2762176c4743a426745db873a1476216d88154579008c6ea20412a3112ab0248c413100ac4e1aaa4666cc4454094614a0ceaee292b84b105403b48b43a9e874f6418899e80f1b628bb1b76801e362367a1ef6e28b1085a45a13624ee286c9131445099d126055a6448a02fa026c6f7361d2fa1888aea41875d900f8304c12fe9c7a446ba4b7710798961754507a0aceaec085d10c5d81026e1236749489615886400c4c08c8ea408))
(br 146
(br 125
(pk 6 9 0x65464ca1b05f51ec510a9514505147ea7a8137912c017d5536e640c83606bcd14265f406d6d236c3c8c8a828fa8)
(br 95
(pk 9 13 0x5964544b4361d9dabbbb3cc4566c016917409c4c45627ac54960670c4549606db6238d86edf4db01b6d88cb441c4fb401563ea226119ea5a1b51237b4dda88d9ed2597301606a208a13051060a2a18862226c843b24b111f4f31105db4829e24b168698d14648e2a896c682c2902c1d8d82e060ba0b1508b0302a1389f6829ed032e129058dd8137dc4d44327ad44320a8ea2a558988980a3b015534853db1b10f56ba05d21a88360a8a243a2846d464662055233d14b1508736c040090ba85b8a28ad25a0843a14a2b48b4210c446ea0b47d213111ba805418db0d364b5e61a45a22828aa0dd43d1b61a6ac160c506f136656022d0db1480eea1d30b0519ca21a5fb9b00262a2f68c84f15cc6022733f4e6084b437110444add6268b1fb3a76ce8818a9daa30e626d14e773f5028ed0883aa224ca22288bec51085ea3aa224e64798)
(br 85
(pk 9 12 0x129913d65ed2d90c4ee08f382015442af210f0816a8bedff7e8ca3b8d011b6bf421651138421c68118efb47d8362214416ca08784c11b54595e409a2d84fb1d05a26fc5a31183c90d04742eaf7c43ea5422f3bd045511d8d28c79f6989825a1685bed21f891a0fa0232842fa65512df68458fb3d6c67bda9d851144163e8cb1a0a8215e93d7906228fa87e9d017ab2db2610b244b676165b1db2168a228fa0fa0fb662047db2d0960c65a144c5e45a168b6115265a0790bed90622db491029b481f6c46445d8838d85b1117a2385b2d12a430d82a08f291244da220150491174967a2ec259463ecc80a28ab76236d81e45a231228aa24bb8c08a8b1186d2d122f3c243e99d00853f888cd98230b4bb0b08d512d05828a2a0c1608a2311aa28a5a3696af42d3847961288c25b8)
(pk 9 13 0x674a4543f3d45011764422a66f44ecf5140206a288245b98513ea28e87ee2a896a37b4735e8e10b486421d8451d8111190a2c9f651ea28b683b6d058f6bd3668a09e1d4843b65f50210132968a2fb0a2da8ab103b4136a2c3b5f623c52d1d38a5a32fa8c52d196448a046db8a469d23b219e8518d04391228138a2da5a1b80ed74ca1951455050622de503051265cd0611b6c06e443b02223613c6fa1b6830dc88118fbbd51095115e8b48dbd2d5114616f6c2d061b4f60b6a309676844a31f6674444012451547b573818a81e448bc8a84c51450581d91aa222a892a46b6dea0c74de87917544a4b7f486cbda2278b1a5891b730fbed3917e06ef208620e280e2287a8a953c9da55453f4a319637f7d5b67602af22d9e20a3145de408a82858a883254860a922f22ac27e815616288a32e2829ec541e94b68293dad62c4f72bfa12c1ee5414e2808a91a08aca831509cfd08d4b3b773398fd0a852a379798930d154819ccf4f1234e614dfbf53b4913d0105f21be8a9a22a469738d151e4418433463554741509565fd6dc1022525e85246a8ca7b465074a57a2ec7991368))))
(br 162
(pk 9 16 0x98d4b28288c24418232d590971b03e2c5123e8aa0d648908fc5e475246138919c6828308c0d21046421222b1211923711c702e1164217148c8104b8c138a844b2cce5425b45d11ad51f6651447b505b6a04b337adbe33306302448a34696511c692ed51d62a4a8831f666d747a2054911508c12cc8ade88201282837d995903dbe9e2cb338d0fa329324a5be36318c12a8d659988cb40051191a26e66b5d5f55213121fa1a813d6056409318e11f6a4d244fe869663a8435209c1f10b57422654d686aa9aaaa00aa811875a90d0520b2ce806d06b5f76425b28653ee6cc602a64389062afa70d69ea35786830feb40a1c4715538eb4942e88270d062bea1d95a3880efa0fa826edc64441890997d01ad2988a2a8202c688496a088a821e4d28916682f225049128a10425bd51c4ab47992f5a3205434ad190320da0888049698c96431e7631837981678dcc60a0a77064ec3f5685d058430d0095a00e0a090c078a89d0571200eda95182ba066b51256904e24ab2d68482a0c899db6b040364ea0c48838900a83eaba0259d344655a115941507d4119d2d7d44ea0a8e24831a20d844f09949d41841e8acd6bc913c31a0c871256460406e46a7856440c4d88e126574ad2cab670e46049926706041c7463626043ccad6c086489811833a026b654246a406362ec4c8411889591183a2b6a4f254ae8829d2108223d1b28fd899db04448ca91a9408)
(br 142
(br 154
(pk 8 12 0x1a97d1511d2cb20382708309e64e19120510507320af1203624231d02324454850b99051140b044258982c224ec760b089018dcc8089a756520d83288ac4960a44495ea5890832f2d91e40b731280905896108c9ea192266494b6c6fa091465e8aac85d3d1507d451538d5b0c322012dce704ab29cc22b29cc1a4a4463a02a38c245863116595004a70fbab016546cc6cda4d082fa053d0429a7a0522604e1a26faa44328288e55ab07b221f666d744540542599f139d04122c2308824a0a7a3d93212055f42664194f65401c0492ccf0fc4e63c6f1254550accf4c0a4b532227d0024a730)
(br 98
(pk 8 11 0x6a64485a6364318370c95da09667764b0d27a468964692ce6228e99b3c446fa2a0566646077fa0b79960ced088fa23159959f13c4089f63890682195e424724cc090d1e44b7181069650511c6aa848758c60f545e4113cacc08e3567db790245e45574f408f8446a8a28a8129a31a2aa22647db5024c6b2435e8e258d67c4086f21465594253b21b686891aca12a322814ed28c91450547514da08aca121745420becc8a8d115013324bc331ac674bd4e23e92a8d9111b22ca094)
(br 82
(pk 8 12 0x6259634e63df13844539a3651254912d8d115e402499aa7379047c21e57468c6b0f492e8b8319013e59aa83df160fd41cdc754f5515d059510596826587c47d0fa5a457982d092f6361d86989cc92f8b89a3715887a0f594b6688524ad11e3413d650f6b1027b9fa87793b55d442a250a27b2302a3b04b88d9415d71a0f4b61f52220b2828fa1084efb27723013a76a5a4608d94147a1484cfa3e843d24efd5845cc094129b10d8a24ca559414688a2524afd92a5aca234b594d1053324be3318150e611932aa46b285d416505589ebd43d309a22a1492829258d28d2a32f69e6f49d8c232c6a2f2a1e92a48854861159506f5155630a54632ca8)
(pk 9 14 0xc4e37324a02e35244bd444348496af42985843bd04ba95e8121488c8ea40a90322074a496c7d5a47aa2d4b51041888a3515489f923524a073a9912516e0200a1614a28482d6c852a28a3f822852d22e7a31b12a2b22a02aa34b910d5d8b4820ca532451469fc4807fae164587a520e948f58f4a427e3fa2403c3f8ca7bfb118918e28c88910e65af279ca92a28bc82d2966e34d74480a4b426fba90bafbb128815dc5624c83b71b11e8e68b0fb3d588e652c97d40a81b82c3d2892352424ad22172b3984a78c94f48d2647951234b544450942d5909b1f88076b20b246420964c9296f8ac90b0483b25d4803a34d717a85eac82592614e88b4444d83d292d11a9349da688761b92b48edada286904491a9edadc480f832ca91a0ee8949463455640525aa20eec5c40525a4696b2c48d50908df8e26656494b6c7ea07d2a7d420fa8f65989b53ea425158e8c38908130a487d6c428a45e21096809fd54594e62224610d8952221292309829083a1ec150842a08ca5f642021fda5bb0d2a39122808a2d9484356d3ea0cb528b594ec7d88ad249b36121a5aa3edacc8aa1a246a4265d004260b38999613eac828a6b464a264a5a8a6d4fa9280138ec8b51658900dc4accc82266494289324a5b1363590904110a684813ac80ee47522116454710140fa5eb22c90821a90fb23151c42a14909048101646422087a52a3ea9196282210a8e248d4c4b6432cac4858ccfe69aa9144ed94faa888d2d89655a8d589029f57e9ec54a374544267527226948295191882689c4))))
(br 154
(br 95
(pk 9 13 0x9482c6c7455a5b35e8821d888226c80e55286bb9e8bfc18b99e9361149d39de8a9eb2165cc7454441d84c112861279151bb07535a46a8aa3b22098db544c848f511adb0a64949d054c5bd1da5808a184a0ca44d9154d9061100741690e34d88242007f9e2876e21c7a4e3348099c64884fd632b2708a88994d5636448c84b320204b1917619388b25312c46324e8890a81b71559901014f502c41f0c4844dc416196ec41fa8c89d357868338e8c3888c423860a718da6438c6c070580588c1f43415b233a086a80764540710594029298336505a400e328288ea85441253d0c22a045628262ce929b225164f2568c92f0602aa08770ef4bd1e54613116f44cde88f798518b2c24b4c9c24b4d8f5099900b2c494254653418014aa0ec24149471250f2024277a3244c96298e8040046496629c40dbd1d0ba2190b79718f30119021b1874f32c78a01074)
(br 107
(pk 8 13 0x67506d6cad2121688bcc1749457c5001d35763d8f50a62a110f787ed49401eb625174b52e80ed2128039a439308176a5d250da094d02a0a7ad30b17b0b1ee64092d57316e16106108292ca80992d8825f51101d84c95c4a61a58438dabd411f525d580596a08b4b299317c16106ca1a43f71029ab71708146d419828ddcc1a505f476d499015944ab504594b10460b7bea71848955abc84dfa8e2fa91e11e409847d49f00709c4f8108282732015342409cf6162e62246c4d9e984113d082ba0a4a157918a037a12962ca128120a2af2958ca4a074556a4a0f2019580905955a89409ccaa894320942d00828)
(pk 9 14 0x665f406b48a2a4e9a36ad2f2114245504348542cde68a0596ad222816121262a049296309426f4261a1d7aba46350c798a8695a3205bd3e102c74b204c0da0d8c631fb79d8f06d200b59096b204c29f8b061304b306b416b2174179b05366829d02180869e431814258aaba0b1d002436d05d05d8c10c26da0a8292317af315196d9d0167401314ad196d09806a09b464026335ada4482a218ec28eb51241151060cd681b790035a324b14e166d057165e62a076e20b43682f31d37985d058a9d3150430d10c8815086daf32e82648a16b27985d799cb798261e6b467654314e1fb6c2c008263684c30daf6512da388b22478454448c882c20bd884e98416f47115a3312f36d0259222dd0715162246d3fd6f89cd8895d5e88915811828688260cff413044ab28482a0eecb52276506747aacb686d252d1222090610c360afb4108248c4fe83cc36835b7a2eb2620e242ea0a2420debc8b40151841c4ab4129092219115941504f7a2693d4bf06da208fc5a26895a9d1511076220882331f6c071102414e08e88419d89ad822c52b441cefa88804c7d9d05150792278575a232fe89d051d81570994)))
(pk 7 11 0x252a3eb1311a8c34749cc13eda7321bf4fd09425db5d2fd1fada7b304970b36d1d0d1a4898688c78cf1834a98988bb56b3c608de5b4016aff46d42ed4266b7f5eb02b244c12c4fe86b692a7a8c85678c21fd0d2cb845984f88029a3a434898ec44dea2cca9adf589908647e9fb1b0))))))

set_option maxHeartbeats 0 in
private theorem piece38 : ClosedState 218 (0x2000000000000000000002000101002000000000000000000000000, 0x4004fe680410000000000000000000000) :=
(br 142
(br 70
(pk 9 15 0x342ab12c9325f5662a62c5448bccac54f9ae8598df992c0470e839892cc1cc2c4beba84bea0f45444c71642125110441da2c7ae8ea564e5193c315597d4896a2a8b22b8b01599ae4b32c8d2c2750dad24b732174c463cc19dd447b30432ebcc10c2c30dcc47b3052149a312aa020c22519c4200c491226e25d4212575690a9899488811894fa2e713d12e55244e041eb6948e8888dd189002c312688947412a4c0ada49442e4a245b349b31aa92569025693d800b0c4854474420846d3b323e1fc285670c56056088ac1d5a456fa25091b313215e268c490439bc894e1aa8232dd5447ea4552a471159290f49522306dd14481489e481989164962407586a4f392432e88224cb31a5504ada3e8ad02108446d89bdd1790f2208ad2cfda5815693c9a369dab7ebe829056d2f3c30fee4085c97985a04364)
(br 122
(pk 8 14 0x4e712fada8a46ce716b2072b2094f486da93039f53a86115bd0c911a6c94b13eace6c3f456e40ac6cc7266120868422b21522b7d118a9eb3b5cc489e9c846fd7460f4461a447627a4a7889b25043ea4bc31f43d0f5eac21114236c4beb0a28ec3a914253d21b4927fa0721a58446fa0f4a44a229922a7a431869722f20411288213e2433087b7ae8c12bf4c362034318ace6a4f5ea049a5f442da5f42367312fb8b590c9e1acd8b317523d7464369064d0bee2e2412846045921fcc115f5d411a9002eafb5208811b17120f6d244873138b091938b1521df4167e2b2082649ea87e6599e2056aa3921a0ae61a412c2237921b949f403d8605720aa2370c39891924badb096ba2086f282b210e0ef0e4)
(pk 9 15 0x14dc49e8e5b4b4068c84eda021253d15aa43975b9875691cc3ebadab75a415273253d1c8fa23695cdfa813d41c9288cf4ea19022fa230a46484a7a390d2182f87d17d841b62494f4876a1549ac80c8ade81c96ccd7300263e9034b406ad47d4541593a82ab5dda4c24cb561388e81534585e72486007161a74e8c547898bbd1d12674f8b0f7a5e93b296468c22a1a494f486f22ab2083f1293670b0391190fa633baf8807e39c5509096f119c208843f78c1f58504f249a2871118b28a229061484c44658c3a21042587f7c696073a2318eba2253e85d25fd18fa4430f4fd21ac87af105745f46118fa5643e9a2318433d250a823f13c58404fe27504f15591fa25008f5e410f484b8929ccb61a34643f105578c080d00746738ee4a3a039e440364fc94120f465e45b3d8089108613c5230ba88af2db398012d8d118fa4ea5bbe8057524a02fa112580a1c868867a1e47df11545590db45dd06939ecc46220633902273b99c83188a731fc1cc39a28a828390c702720d2fa022a8ab2376b21e6161284a02221b0161663039090c3a2f208213e2fac20c6724a1e2fa7207325391b6fa1c9d263713c5f47d1b67219a288a128e439d492bac4d4225c6da271ba11c43ed0c485724830c2750115091810a889253d751183ed0ac834929e8fa5a30e88c979250319cd4be895b7c31d4671230232590697d025044670c942a5f684ea61096b68d24684ea1a404898d2d082453c726a5a5fa3c8a92dcc44dcc00c6cb4d99736168914950e5a6e752fa3e8a96144c54dcda4c22591b226e71a46d14348aa281cb48cee75204501348)))
(br 148
(pk 9 17 0x342829b3a7b20cc7244c10d0639dc945193828d982e57d1e38392274a410949ed34f9ced0c4e84b1b131d9d01a0492e5481b103b02244159d293da868a1d01a4b8aa58599e4c931e0be8fa0cc9b0af23c9e382f26cfcc1a535831336466364671301dce949ece24a9666305219ecee83cce83b624b03b2488c52c44de29489434863470908a9114a41ab23eb6d68636495af2da0c35be2b3796d45f298b05c01a79034b36d11211d48ad81084d9d189757d01c54115b40ac69f77408da7c48d0fab3611ec4b2475376a475a904aea1382549b4f57421714843d5918a71c109f1048d48ce278a0a90d1504d85e93d958ec69cc087314a7253b5b3c40d8d0c252d1b958800e7adb1bbd256931226294b445414a34f2da0a7164634714c37217382533a7b1035af20901d299d34604a93c5b586b513a302061054250d44ca930c4899c29ee4dc92f95f89e222423a918adb82918ad1227593e2187c726e46d89182da368b96da594e291a610d1d2538a469e9c4843cb0d681a592f47461186b5e744314e24e98d821cde2f233bd04ee2b694de91a43063184c5309d30adb5afab9156f59b08712fa25c51931a2d58de829f1244a7439ce94a54c93c415dcb6c4c695a788ce24375129d4ec9dddc5218fa3b003c48ea56bcdeb08f3f10898d5e8c821149665cb694a355a4e9bb3adb8a1cfd41b4)
(br 136
(pk 9 14 0x1b9d915ad2b49de981718905252e2475291c46de92940d6874c089a1fb1450ce9cdb61391254038375e19d26cab644cfaf998be97d629486cbac8827941d44de9297d00555f499e8c34a06fa1a71670dd429007a666b21a4a79d70414e082474fa1a503899e46c9ce25d6a410f53f3069c1f120ac819dcea48dbe8f13042419d4dcc45b982a9089a399a504665cc6cba92b484e090c36bcaeecc073a9914ecad448976089ac1e087dd1894e855165a802d22a450e75240c5489036bad28a1a6a4930a9913446de2d484c2a3ea2e88a81b04a9d1c7460495c19d0024a4088ba23206da5031a35a06eb40ae2d487d056ebd32b89252755426ce89f65c9424128484e849cc7d1b683a20d808fa01fe89a404241a7d4e3091a274beb88f23a766faaa010a5524ad557ac50)
(br 76
(pk 9 15 0x3d3433b12fa91750e23b25a904250eb76b094e1e2c60e4909e46913616e52304e424a30c485c9d48444b2489b9adc979014a8b2b580831808911540b8826dd494c20c90ac27506b17943ad683a12b8ecba8461a4e8ec26908761d48537827190a098327aa6c84358a54843638a0543b0d3b315b9a94d004ddad10df415c850561290fa1b6fa79017b9ad215b256f0ac82108d520b2146d4deaeb43c765f7746115b90c1b18017d4d0a40dd4bcc54a68a80af8dcd6bc8686ee4ecbc98a052a764460adf4017645edc9ed699382958084282b0948dd37676578a609d42e5e6b404028d73767656526cf040132764f23e90a0ac23e86df8d6b8ec81a33ba1d40410d4eccec159931a72823d90acd92f6b5d456b8808eafa608ad1d766a404964443c329e32123ba5ba5638e243e8af0c846e908e30540dc515094240cda47313269e22ec4c73220e487ca56c3d78b482509c90100243ca5d058911e41b1f404548468ee8a80daeac83349968499683cd6cab4584729ca21c884db6c49295a2110c9426849292b58fd4e494f4b7a58edd48085f4306b4d242451f4c90511a29484288c943e8943d457d14963a92589422423f13d4bf89850cec4bea46a464026db62c6686143adb6c62df460e49091426c48f63639112fa6489a038ada406c7db0743d27474056d20a4e89ddd2162408d360ac20d25164dd1129a90db3e8238a5954c4c10b6c196d8fad9ac8ddd9697d54c88f208d4a7415f17d1f4f16d1c44282ec8ad2c52cd2bd2966d9c2b20689b89569b3baf27a2e4a5c48)
(br 82
(br 166
(pk 9 15 0x2d2529b26dc972851f5e58795161c6b424d15e616bcc16f282509bd168862b17a8221e2821b890434186b5a31241043bd12da234713735a02c281590d1817148c0d2044dfa9284a1a4218485413096638c2c12a6f141a42a088567e30711585561ad017d1eee49d89ddd1500d29408b20af8dc9ed6bc9921ecddc9214bdb93dc90f6429ea96c20213b4b1727b5a1ecdd7946e4885417ab0878d6a29362f69638ecc0d69c25c98aad01190d1f189b981998c21a364414d36cad796d9021918389b9018171590c236482faa5855ad01610905e8540456c11266588262e26e604e57430868322b6f6e455277245442ee895c4854890c7e312fa254db64ad40b2d643242536b99984d95afa029b012c200cec20a778210f820792c1684b046029b891090aaaad051ba71186f5364484a9b429c48d892aaf4f46db8829551f4c1c49eae8e875017d1287112e4eb8aa9ec10764ad9d8082d98b897d56ae455c94e97b5a9d057253a3a8527d0dc4954018915ae241104e244d680baa3f9b2577a26e0de21780ec8f964fa3ce48fa938507d5d851028f8040adcf8d693a42949ba2ad680be8f6324ec930232b6e434ea214)
(pk 8 14 0x175614dd6c4bc96405df4f259154b244b6652149b203123ce8c481a136e62404562b5e4f310a1fc6ca400626b564f30834bf10791d58fc426711e2e211202ba15a140ad6972f21a536524a3ea284612848686cbea084a1221bcc09615b33d0f40dbf6527d0a4d1d97d4489be37260e96290043f292963fdf406c4f0a4fa448544d9f5040920823614db4eebc86eec8a88b144e94b95bd42a788d29b250d215887db51b3ba7d12b8826db2fa62b8861ddad7d0567696364b98991d69a27995beab209b448d2527dc5dd01a68eceed68a5cae25bb3a2e426c))
(br 70
(br 154
(pk 9 16 0x2d24be3d3fb7120c2861f65c4855982b1c4822b1b24d90f8c24284c19ec8ec82252007662b44ce8bb221bf2dcf69104bd5b233e2b6ce093a0ad12aa3c8cf87e422b2e8e8e118715a7441911c40fc568918715a2415a24f241307b612292b62b03aaa522851208c7f2904cba7a3cc3454851b3d95d00d8c26fd52fa5827085008f42dcf609ed922f54d9b222fb24da14d926ce40fe5209974f30dc503d826b7b2246a4f54d948290087e2a6c87d011541a915b0b152795d858498242909b10461618745e7c7642df650a08dc7d91c4c1ec9b27887f0a70f64e9853642df87b2850ac1187f0a29fb26cc4808ca7c482b36722ad590942cbd1e35ab2120e179019156843911649115891158619da189226f40554156e411a942c543b17b72050f35b130bd902468a45121ca6c26a55a5cc4ab442f8b174312025d4de8c9a91db904700474569a2527d0cc4ec840ca67684260e68716428883ec49c9428272044a991bd5ccad2b464040c7c3299d1c9547d012d8a72d01ba924ce45932ce42cce448aa95a153a71652aaa11f4aabdc913a024a1fb8867b8a8447d5b146a1074942184b009ec08d96527d0c82794ea724148025214ea4e4149f4c1ce809299e7b4895b2860484b008cb29151f42a00d4aa82dff752aa2a454fa3f752549839d0189508523ce080462ca455423eaa5557b92067b2ca555423eaa45400a8c66242b42568fa09efb12148fa5bc1052a9550a37d14827948a9547d2f4a42dbc86594e48e47d548a8d9bc96c39890a37d1480faaaf495e49f32d8)
(pk 5 8 0x14dfa9cc4c443d348599cb4992d2083e392609ebd20a6c8c3d215910a6aa2c98bc215e90))
(pk 7 10 0x1d9c9d179891f77421c48694518405f40091233a17d09de0b490c5c843e0b4bc974ad790901984e08c1644c0b952ad79d1015cafa624e5f42a9a26189112726d882db711c9be60860a6eb554db7d40c10be82c2872774f21ed0413792c2aa051a514818aa6945143923d8)))))))

set_option maxHeartbeats 0 in
private theorem piece39 : ClosedState 218 (0x2000000000000000000002000101000000000000000000000000000, 0x4004fe682410000000000000000000000) :=
(br 121
(br 76
(pk 8 14 0x262a31a2a7ab3fb5d03bfb2d80ad14cada36754c23f595b4862282572228f5b794227d5b5b202d6476ac423254259472bcfea2845114562263764f5b565c20da7a320f3ca055a636c40aca11456234f56422b688d6dbf7862b0e7916133c1ba20c07162b3673b36cc1cef64146ca0ac756d8459415b641165148b9d951fd2b4ca4aeab2da8a3fa40c4ab452e671244bf54439696513c91a91217f6b464154be371564023690eb5a15148230561a5eccb1e501a19a58ddd96d8a5a89b2d27a1eb4b6a8ddd9918d511ead31ada4a95a8dfd9583684e2b1a83c50f4330db34ba8fdfea8a2c62e7446a8852277b795143b5a634ad0ebb2533ad2830b7fa1509565395e5c7122746aca8718d89e1408e83c883c5314)
(br 142
(pk 9 13 0x1898d3d6d591d07454799b263d59581851497b53c4388e88a3a255442472ec9b234a8c6b2b688e0b2d90c18f0590c153365b02b7908a8b1d24454564376c02c1eb690cb626f8dfb1d03d8c3cbe2dbd21b4389ca2a5b589c67ed881f82d85e4121e9c21bd661f49521b2845910900ec89302b054a555b47636cb0d50691a46c8eac7299407ac8118adf63515e2728c2f323c223644329b2c2ea8a91377c64422f887d0d1aa52650fac3ca1581a30d8815d43f065146345584572242f29b23296db6967ac90123ac75931163a1651647542e9e891a2b687b368da0a5b3f64d1facadab37a3ae66056d9dd7aa6822a2f24c238d641eb6f287b18455d5b28ac61107612d8ca5b0ca124d6d0c3ca8b0e23298401e515c98c81ba6e1070492aaa12196ec22c8889b2aa1ca2a127eb0a2c3d32d8841d96122ecc212024950932fe84565082dadb09650f60ac6d8b28e53f6c5941e91a2b4d3d30f8f683090a318db0a9148d6d3d4987b21464f41a0da8a9314805e6394e514ec8)
(br 154
(pk 7 10 0x5b4a504f7729a396740aceee9e8696e9b2dd1e6b46794449079674cb4d12a19656b4277606c41397145417641b3e2568fbca822b2f44139714411a534a765e472bece8f2c26502bb52cc6cf89488d143ef28c220ca446630fa355062b148520ade506891949d4184de5790a6776554208f1d9892282815cae24366242a8a0ecaa6a857b379891839d1d3b32a8)
(pk 9 15 0xb6c2fe9ec68a8cce9d33a061e5415682b3148b5a3a456350716967b0c2a34b0dd95e48ba7aa8b0d2c0527b14455b93d86951d5bd42930c687ad69463456960dd3ded4685cf4c4cac0b888d610a3fa8b65104d5b4d89ca8d15acb2a409844165298523f765477582389ab2acb5a22b143b020a51b2b890a5a6f2e087b46f8895cab2fa8a28a23464a2ca0ca8260bc83a528d003ccdc6b4c16132a0851274746df045ee0b08c9b090262f66b4d58929691fa876147d5ba56b286c449bbb35acb8b154502a147f4f636d6194c28a8b0158d41b1622b281134c6a0c05674f57594450e50652c831a637843f4224ef49e8acae348a76b065d077ab290715534bb59420ce6564ad544ad54769ec2c5272a2bc852e57fa7a83038bf469ed3d7893b2b594147914677ebd2a58e9f50ad653cb889d718940883391123b1a083b98d51ddd93d6c444994692932ea8e32214624ad81225026ecec6c8ba4c600517062a6d8c8e2244f4293676676bc8a3e0c88c133c7a365a766527d3c70676118e978e44a27d04656a778a468d3da4388d72bc8718170c68c522c68fd8d4db9f1d90ada45a075c52b2d3c8a232944c55970af43d0c9e3b2aaa211f48ede9224a20afb774556926621504b9d5958eaa93b9d309f31c47554364dd3c764a4f24294987940ade426dcb2851eca89ab0a769861481b04c5eccf58312365aa6c949aaed4291bea7a2083469293d3954504394))))
(br 127
(br 142
(pk 9 16 0x4e71a2b3d3282b84369ef2994650515073ca4a90bca321b836f66253b356a4a9a11d8a80c7b20ae20ec8f9e8e26a9e94ca8a93b6a4761aa7a1da91da34d490e4576c7bb3063a337b2b1f683dcbb08706b19eb63258742ec961f40484462a03a42e2588721a0a476c4950d0444a94a0c46da3b7aa194e5796d510fa21a884ab2848e5792d90e0693d2995d52a476c4288e8e5512179eec045d36d12243a915aeb366c879d488d6d79592241581d29b1a13880b512d4463b0a97d210d3896232ea82a8d25405656d15e50471a0562b220b16411c68684a8ea2b6ab640d7d16273db1585210ea4edb6465159b654950e5b554318ac1590be96a084c7c375d9aa8866480fdd766aa6a8561d766139aa158f18d8eb1bd5025a44fa46fe9ef2b68cb62591441d656d892d063d58936438d498c266ca821521418f867bca655894405096503a5baa03e23d52c755db12096a9354af2d8eda9b107208d947258e4ae6ca32614db0233d958907465159b4143a125d1aadb390143886872b20c9e27b926d01594b11d4cc99e4b88821681f1067a05589cc481d2d1043da94480ab1655083a5a07c4d7102b429e8747e9ef28cb132a063e9956589090027292a020a32fc7d6ca0e41d394e5c93d008284d255962597d3014968)
(pk 9 14 0x2d2ea532a421add9ea9b3a50409c7da9213948341023b2588e88c3b71055395f43486da2698a1b9d043316760621de83981765b4044363cf4db57406d0402952fabbb2d51d05656f649b06721b12442124764541ba102b4d05354328ae0612aca50934a1fd9d91950a746423943d8518e272221244422c457c652910459cc39b0441a0cee0fa431b6c1e82a1d842db388e23b9d04dfee28a446047ea9bca22549e86d39e50522cd82420e7ea521a00a42fee2f29ea6886b301a0f4447d3d4478bca9a0f5441cc36c41e98a11be871e56d7908491e118a8315105b40d037f436a6f95471667fa0153311fe81082846cb629fa62852a38bfa1aaa021797f4f6741f0d0c511ce820e29d5d2748cceab421268873a720eaa58c829953bce4754107b3bc8dc5075d995654109fd0a41b227f4ad711ca02c1ad05282395e5760682ad3463d004f30d13a39536b464568c89565ad09fde6c072ce9c994ad25597f4e2236447ed0ce98cf7245a42087ca0ea0cb5b209a52d52e873e910a7b9222c31c4cf473a9d9768b10f43b62422c487b43e9b21990a7a9a5afa364e674ce811f8f492b0ea464ecac26cca63d518bca107433bd23b89a5415208db31f0dd63ac0bce7220e289e284131913ed1b62a1c58a08ce69b051490a7b4b31696bbf2810a7ac5f5063899e80a28675c4762164636f5438bd615f429068))
(br 123
(pk 9 13 0x1e551452d8282cfdee81b9cc22c6f0363298d8fac487e8c3e2da5b1dc04872cb1880d104c586c4b37d8656d6c81a724510bfa6de9f1349e2285bada8304e20c4498c2b64a142feba44e86b6dfa36c69454598829b232872da623c5b5960486b286242c42b6774c42a4c456d3b21d9da8a731dbec0965ea2bec741f68a1ce760cc1242aca2f6d8c89096308ed14645183223142ed398ddd9f111b083988d3bf5183198a1450e43236f64c742651ab1209162cbb21caa83a22d144b0e81a20f7547653bda284db329433aca36c3673064b1910fd85d5453983bc3199544583d891baa3b20693a318234d85f51badb713b5b242faae9e82f03226c146ed09b6ed9d142717ac2c4832988ad45a644459dfa812085a44722024e66d807e445d16c896d2d3986d98cb5540b6c428ee9b4416d13423285bbb3faa33b0db056d21eaf4fd7483e36515a544b228b09885ab4902410568aa262d21a6f4308e8636a115a401509a4)
(br 117
(pk 9 16 0x98b08ada59447aa17c1f8583182a450a28a65cdbec024d94589329aa429b604328ada4460a2a32d6407c056e8745454f6848762612cf17e9cc28a696c145193b398c7aa05409398d93996c4b6a2654d0865d495218ec5965a168eeed3407737520cb3f5b5dbba6e8eb6589af12a75415fb025121d1b5a48685912028b4e6318a1ddd9549621389ec8740cba439d2e162454a2f68483b0962a0b1d802b0a1c6044628d6c160a0327308ab20a11b2c56d26c9b439d48ec692a4a59cea4560a9ed19016e8a26a8e61eca254c2d2cd9098e81d3656a20f66860674199d18bbb52a20b052a33b0580e250ced4ee8c831b296476ee8c96258b6ea42e75594e24e8caa93f684a674f626f6d8c4c660a9ed150c9b2730959d8103389ec98ced19042b0b14a454155980b173b2e23a78b2a898a2a0660ad3467e2611459474f88ce660e6199c4a593b8a4ab2ccc3759765526cf888d3b2967313b2ba92d0a54410c1f48ca414952a22546de9dd6965288ae280b4509dc91eef464c2e282d550865cb28ac496312057145548c8541152962804ce208f7765a4ed9dc50854115610713776674a276854b98964839f4eceed4e2cefc40b5a45c8aa04ca3882bdda9edc59da280b4a25cf8875c422b14a985a162eeae450cebb77676898632e4b9d5690d539274b657422f46eecd4e294944349da42fad2d840c203857860578682f50)
(br 119
(br 142
(pk 9 13 0x2a2dad25b0582b840f8727b6b0c2c5b2e15054eb114425d45c747d83a0a0e65b2a22a55f6ba3f45b05c903188e8a957d863cb76b3882c22b363a11474957dae830a28e8b7ca2c40b2c4b40ad14b60a0eaaa7606e04b4bcc2c66ce7fa1c6a30874cde7f4216d21551cec1a5aa0136774e70b1722acb06389d48474528dca04a289af11fbea356e4b4e6318cb1505431c4ea52a0e72b134242c4b484e631f0d17e33d045f8c0ebb441fd3ac896d092e9ae737efa8e98ed8998c6ab6d7218d6424227b2121d78802a0aa42432c97528bb19761048b8910895896d1b412ea7a764449b41d5d85905157925dc845a28e820b6b4811b48ac24096448e96dabac2122bd465dab4807cd28b1e8956d39ae8d9398661cf36172428b1d691cc05496cb459fb1144592c3a8a0424b45eacb40f81183ad2398c7c3011b4b69c82b08b05ec84ac4b69cc3a6cb6c63082da1e6d71241224f5b42085415a5b4f4041449e82a8b1b4)
(pk 8 13 0x685073ae2db44c76916e2db0fdd9f1a906663410d5b91d0c614867130b9fdd9f1514596a6645153131d2d01ed48e2a221459131ab2bb521448520e9edac4871555a9124d1146d4d1d0da584cd47d45362104f44ae968309e1a04db53a54b107aae2db13bd20a29297ead23d5a436f4a682933519d8892884d053a4e96d555112c0515898960a534f6367c4259b3e2fb05c1132a613487421d9147d4f537765b67454b67a0a33bfda5823f11fa15791fb62748b61cc8545627af6843ce84eb6f69ed8a5b0b674b490cf45ee28e963ca1b733d18e52968328fa82a1072be9ed10b3a6561a7b4876d510548146d9d0ec4b895f0b098c60415dfd7485a2c504895909031b888f54890))
(pk 9 15 0x4a61717f6a47454ed451c32a423577a2a0233982909ba633b44df53d014153efb4749cfd6f67405476f6748217a3aa2104b305475443ef7544f50a27a62d29a1d023ddd93d454184c4f6e50468af16d1d2dad201a696d3b419a945fd769423d3989d95324544ad09cd721ece8519758542691a6e4e5136a2db8bfbcacb1664b9b30d10c2bc118a9d22a26fa973114751624c378c2bbca2f82e7f5158be29586ef6a2831c4cc4f4119fa8a1886254e2fe8adcb741cc4606514760542344cc411c691579b1b90f43cb0845c501126da395b4c5b9064c5b9fd51d51d152576b13e1b4f5060693a5a3a2d60ad4ea9ab0831505d507437e902867506fd3d8a915dded2260c8826cb6cefedccf4145745a0e6422afd2c6fd10676b6f28b439a569190c7ef4de9ec2d968a32b2d0a5b6cacf63d00a8eb68e96d1d009d090d882a18b6b887128b68b941fd0761d2867654e6227520655236a8c2f69e60cee8a9333d53733fd054b9b585a0b0f50b16c2f96b769c29b6e9093a14c87a7b43fc47b23b4159d2d8ed028021915083d951b9b582c748abf414c84ff6d88954833520110815eef689d051fbe242325170ec8e9856c9da229ce14ed08642a27ad8ca61914451364e62d4d039f4c282ce9baf5958d9b96ef4c2b131f60143342367d7750a6ef68850510bda18c))))))

set_option maxHeartbeats 0 in
private theorem piece40 : ClosedState 218 (0x2000000000000000000010000101002000000000000000000000000, 0x24004fe680000000000000000000000000) :=
(br 82
(br 142
(pk 8 12 0xa0c08c964fb24494f464b2e3072751f47d75d1392c7362470c59cd21692d4121cb4ba4212d5626a1a84a321bd3b28d0590ec340c84302fae21f5c556b21673464378ac2a0e5a4738907f6e8d20ac322249435c6ea2ab583206ce4750c82a3bc3751cb718b5716699a6a8b07db559055d4440a56404458680a929cbeba962f20907a0b3cdd4120499a2b0faea39591c4129cdad6329710e21edac340b2c622b107d0dbc92601efb75790ea220)
(br 138
(pk 7 13 0x18981e91dd1b112b590addd58d1618437a47402de4590643410d6b0808c52915b03b37a791502784b22c69b935e4f306179d90db5ba86e8ac45a6e1375003801dd9d9634dc45569a022268350ab640f02b8ad234586f5d4452348a48828)
(pk 9 15 0x7762765f746565a0368a0200461d1bd9588a0211a4ef4cadf4b443290524cce4a41cc9321ba84adf516148439c8e97d959a2c213afaab4b1d808559c9c45a1c9c469499e4fdb994b451433429c5151d1a22a3211ba22afd0f35ad11db082acaeb499869d97d498aba83c9871466be94852796108ce124f142adf32b5f4260d8c38a3c8fab2790a8843aecbee8c48567400c490419dad263525c518224c861e425411135c98c5359daac1997a333948919a76224d4860266cbd15174ad11351c745352600a1a276f41190f2a5d254ba26e2861d101891515a568ccc5010f266d6eedf404b73b079390ae24048d5229d9634ddf58a71099d83e9e4b24a006764a9a88925150dbd345c66101bd2dfcec95ae85d0163ee88a8d16135f1020be94d2c010498a5212128ac12844db22c9d158594dcc4ec732fef615e0761385dcc3996a4a3e8947d14e2811be93b44d7358c55caec610f5a60ce94d9589f65f0712095c492aebe8123eab422494ad1d8d96de2b4be8d49dbd16913734ec5a21f8838c4f8b064e8cec195a950f746b401091f5055a12a085945d1ad1f40433073822d5685a49be839169041f0823339b981f01fc535690c270c0425257140179c94547d387a32508867cecc181b7489d39b993b2d023ad09a541a2b0d24a1a09a547d1f58a26909ebe8179a8051a2a0e4ad159e80b056438ad1095b637189937865acc50104445f14fa1b1e435728838a13ca268d47d096d8721d8cc3a5d0692511934870fba21f5358426b08)))
(br 134
(pk 9 14 0x705071405f41bc089581128331f4064419dacb10964575a57b790f21a95204240c86c4c17606bdbc809014a8218129a18c5294d4e8c84d14a12fa13b57d829b50665d096460481b19501ab105c40c880cb101c1a496450b1f40440ae968060a8347d09e6ecd6c0a4ba2f825910d5d11319eba0b80567604fa8b09564a4e9315d442ce5357308ab11f426ea0096825014a975e436f419024741904d9d55017d0ea442939d18a7348123a027a314e3e98b7d69314a4910c7f99496b84e5f402660ca4025a3e84fb867d09f5d1747531913e84e12d885537c942271b25f998a523e66322043432c88dcebe94a0854ea0fd56b50028ad22a0b475074a5d4821280c892a8990206e534325165d4c505266c4be8088a0407cb248d48a97d416d8251d9118a52221d0697d02506f67d039c49abe808c4027a93c65a1f62514442081b92a0952274e7b32a0195bb63380d25750fa251b61391a519095250070633d48ad90e2279a4a1f5f34898b7db99a40b09804192918a3203122148cc68eb4a004fa4cf34a504321250df43e89406b64a97546003e921c0fca606003d2828b3e943499f40a4b7a504048e842f06525a258fa251b72a16be95b2b79a5bf3066eed4bee6cc52e6fa42de23adccc5f4271504b221235273b18891f46ddcd7496456240d4a2417495024ab495269f11f339bc4310e7f37591895291244817d4913223e833b9eebea2d4891a90d2fa02fa9366d2fa910f1b9b482c1a4)
(br 138
(pk 9 14 0x3834b021bb22a0ecede82cd682c379a213b29a015d68ad6115bca2c3aec859c581a68b086def48dd0a4344913bb3035adb0f35a190d0e981150a4f3a22975a408a4d9ad4d750d3d4073a4342a276ea5cde2f20844dad79b1a2d8401413766b524d439a93c4d1a53918a2bcb52084340578b528130d6b94542b406c78ba515429c3f18479d98d1618945f48a503955d1d8c29d2b26712113d616d211001557519c4cc33de81d7502c3789d39d9ccc0624092a48a1cf652b529334bd64004e62badd9aaec62200ceeb52bd2f43bcb7d91b330733714ac8daac2d409549d88a73158b4c19493b5181dc57518744771bca02ca508d1502bad61c5d2f88e489e903f1174bfa59227a40fee6559642042767c56458c0436790a9386e63462587a5a4a5f100e75a734a09de43a8165a491a2c5a920439f1b9d4916b4529735286678dce340bcd9a4dd4ef01f1734ec)
(br 142
(pk 9 15 0x534564b9bbba52c6b271529d289d283d09053cc38b48ead2123c5a43ee6d2da964548123642812ce2c10e97d8c1c4769425a40d169008cd75b99284e2a71a0837e44121cf4b912cc2c0fb52689f391a91f577520fb22595582501adc89db0b7222c9a2025b87ff5b3e6a56c089c6c9404a7548882d9a2020946482a534401e24230eaabd1690943bce7121e32499a4b1323520b2d8e80d750098d9683af30ea2a2a6462633bb1d54a529d6760346422088e90b048e8b434f8c882636b98aacd8c17359bd0d1c6d0bb9b6c5410b8dae612012831b5cf262e62a13993b503ed490a0bec192c822ea2a2c4365a3ec0fe5859064698d8090e8d65042c849ac88c843840f2d4242129173750d9690b0902b3e6048ac8564b5b188da0a24b43a9047545110db41450d169e1b103d040a5648b00c6c224131b20b6f843a9b70b09248c0b6c09d4babec1031302bd169253d858723eba808095a7c42764e442f66720733d1111d8d6407363590e2d988c3f085808888c1527339110f41a748696204d29cce90fae34a73091a469548ea73690122869f142ce40e5a4841f0fe1542a10f881ce365a353e6eb23524acfa3e9ba17a5675911121cf8dcf74b3a20d2331b3457520be833ba004d45cd174446e25142d228)
(br 146
(pk 9 13 0x39b5afa139162f145ada6168d86d814b424ac82a94368202cb43842a1a7900828a52a426019162861799152e88019162ac6628f22b1c93b1f5a746160a2a36d1fe118b46c4501244b25a02642910a4840d908425484c52423f45268b4b0c89a98a8a52c2cb61c22a590a4b24e8a94862d494a2884348a491098c86c9cf4645a7847ab492bad126b456caa4ac80d490d80d8cc925ab20923e86d7566d4423ac88010671202084b46286d492a01e50f139a909dcc43869b9bc82b7d1733c982d2faea230925a750f244bea2808d149316d60214b5a2b013d6be952fac517336672d233b11520cda5d4ef49c495b082fa02c35412a48a00cee5614660beb4a086c7e85479ad0d5a5840668afaeb1273854a34028900656629a9a5520066627767d2979cbeaa98b52256731d4e7ea1041a19f82fad1293cb48ad27602aaad8ad8e8c1ad82af41ceb77a4982ace5f5542900645d67611554fa1095439a2e0c28ca5397d55344c109b44714ace60112b89026390087395f4c4af6b42db147523ebd16e16297a4750072bc116933257d202ab9b1822d7d55075a588f8b499e09c402aa067c115b52db71015e23eb4d29562eb096430bc8e23eb4d287e2af45d436dc454a25756744e4009e616345d4011a2d2c34a5588961c9b8c0)
(br 102
(br 154
(pk 8 15 0x3a33a4b821b2202e2a2f4e60249f34268ba3e96c48ab691cc45a29822a93294398f2c2ab050321a1122b4d0e65a0ce368afa2a0b446d1456a4e086cb222af42509c1590bb0d34a3310f83e35b790b41226f6d5b37c2402b48966d426f6d5b307c408c87c1f12682b4d02b4d08a0930667868f10d0aad44d2b655242706944ac25093d793362440d150ae22c50330dc6df515523cd1424efa2d8885dd14e7d99521851469094e4e1912f587043844a12c88680f29c6220e41220caad602d3c20d47086dc54300b0dd284622152e5448121b1b09eb6152b6150053a322d655047a2545df486f2cba6901634da86c27574351f40646d682d2b21c3412a41145cd2c73a1141986d16a493890892096ad2412c41631525a5128a2a43401e50)
(pk 9 14 0x2dbcdd19d1902dc54bd2286e2e11823205d688d968643925706b504254111b2541206b4ad00382fad21291b99c89f407d568200e2a133ed93b2b6441cf4675c604c516982d3220564ae2c0d685a56a4e087b02094f4e302cdda8007160624157ad488112c8819e28923d8d8e26cce457a209973d145790d24cda24eb8b14b9b48933c705a4574afa0b4ad7929745d20e6e7a2b28b0d24a0d89983f31457125ce3424dcd140acc1410df4e28b5f490ac94a07e62b4815ce8333a4e833b9a2b488d83e820e33303c05e528ad34f7447125011821af3024a1a44a123446125da20d1e2336106f4e0845d1016090278219f8260f482c2407319bc67207e7ba2182d213749289d2289d0986e692c090268a6e08129f433f0706029a3c824942692fa201edc082b7a2253b6499284d3bc972d19a4ef36f6e622826d6ddbc115bd1bd0b478d34270210fa20176ced8695b0e6d2fa3c416d204ba6e8b48240986928018103625335a5045a04ced14b98e9f105cec12306824b2a0d20b15b430829a020cdd200e9a6784d2773426725aad95b057441a38ef5044a548096c168ba4a20885430d09a735238808a83a4af14c216f145630d481cce404bb5b0022a2b1c64a314e24a6891b4cdc40f2562b0020ad34f744fa250118a6a8de5210546901002e24a06928fa308731190f330fc7483f2667a3c4e6e644a2be8025cc95b8678c16334504150f36b69d8cd7d408))
(br 98
(br 150
(pk 8 12 0x7458624671a62ce401e048a0e5a53aad06675140ed1487791e4fa42c87595e8b22a74af440a16b35a38ef416636241d815a963813e81fbea4c2a3cc0902258f30200be80d190be34540963502094fa8a8b16a12e684d8eb5e6952d65495287d333d1814e1f881952172a01391ea1c9cec73359087f536c50c2474868d200b086ab4694d0d06709ad0e90d950486086d0cf230a5419c687d09baa296a0cd663400d682e68db750228a3210859ad0f5e456c0ca84d8c2c84d8c79718e58c2038b1d8b2e30f21a45fe8480260d88833048)
(pk 9 17 0x2abd18981150d04ab202748ad11b1b0a2861450694df511c6c42c144a63866c6c7543452c8858830b8d811b0c2e360341527656022a9aaa075175f4940a8766a096c60223ea593098a2a45ac8ad79ac84ae29a8b35a11a9a1b3a44c95ce93a50f3425170d1512a0103e42d7400cad86b4e9d1836242169a43b48d9c4b48821190ed2009d9c0eaa06aa856ac839d99d26ed178142f141aad795d59003714016298a1208ab47d01b5b4d0c84dd95be22d9ed8c0a8233a109c36deccf51d8b258db79a7a8448d568a819daf148d2995a1095b639581716280111611e4f314381890d0082ac518434e1011101a35376bb9a80914e5791e479b5a26628b26a8a0a8088862c08c23080a6866d682be89424a72161b6fb1b38444250971055252363e829b7a2448461284d0e24b1bcc57ca829c3f20885d4bc882792563cc486bc269224d3b309bd32bad44aa8aa4efa84fb2fea7a801fd41213ab405449eb8a2b2b58c1d8fa02164672bad02405898c8d1024668b801151b39dc133c5784839a5efa2b6449ca16dbed836cc1cea257402066138))
(br 94
(pk 9 13 0x2ebea3b8b5273b985fc6c14ce8a825151220512d6c58f16761f8a8023ce37525ac2be74a4b994829164955a709bb5dc14912515a0a11017187998b532220a742511adc4c3b091016b53686033761a2985385ab2ab0a650ea44b223763b25296538340542434274bc3487534a46888a93c510b9d5d3ec694d24d1b0a5b57d291c6069be4a38c2992811d4868d2c2930d5a922858fa089521a5abe8e30d02c2ac8808b752131521a114a4098da2cc1a525e915a25148b225b10b32bad49cd82506dfce45d3a382921a2921dfb9e892c2ef608d867858d109ec6489641709485d6e084a821f391a91abeb847095b91a98995a2288a093e93b439984c9786984adde86d8325387e1368be8dd9be3ecddaef22488b24b8416dbed2a4a1c9ea4a3ff5b09405b6df65995688fa0292e7a9292e52b2053da214ccc94f525b9854929f425998c10929c26d1054cc29812d102ad3b6d995e6df88aa5cec6ab9b11f1636d869419516c94fad100b259142de4149432d15b2b3b1e5049a12c06c66884d217d22612c2c36ee7a232058e80daca082534564744aac8e84a44c94b1c08942a92ab4f5192092a0429812a4920ca04)
(pk 8 13 0x13925f5612cba4554dd18cfd99760260436d647fc7d554dd18cf02634847d4688092656d4889032a204c10986929cc81067a6aa80c08f561348d9e8e0ec62044ac252010fa523072bcd96af612882020c894fa4ac89a6869286e862044ac064a1cc01929837509bdbb1e88057a133e9ad8af0579684539d6e5619dd4140b4ea5f885cacd980aa8c84ac470029ae2ab5b60c051d52b61688398cf7aea5492bbd133d992f38954d9aaba8640b7100a0cf13750aa38c4c953426a163384819eea121d424a184873824)))))))))

set_option maxHeartbeats 0 in
private theorem piece41 : ClosedState 218 (0x2000000000000000000010000101000010000000000000000000000, 0x24004fe682000000000000000000000000) :=
(br 134
(pk 8 12 0x67495b72a3aa5910032352176272272aa44cd4f9155e6850e445593e15646c8ca86e5498d9414bca9414e2a04e52672263a912f6d80a5563156529554814ca90836e465552025f80bf912d31d28345481252ca0526092a0f2a54a5099105589349334d1aa4b23523b4a7688240965a576951044698db683224491376d486d9e8e61b7235362120ca3aa363a33646258562358d9525298d84db2e6db042ca44cf46ab989a14d2c0882211189815450cb2a4555169538a1a8938aaa04b53222f9e89786820f2ae98d8414bca2a645ca72a698cb98)
(br 138
(pk 7 10 0x31a9b3bca721b7944ecae25fa4ccf714141cde8ea945ee286a9ea57129204a4d2854e288904ae733093829b03748295455196e6898324ad9432ba2e94b4d0e89a72ceb2b48c3fa693145382f215a4ab2ce9a55a62a88894d354)
(br 142
(pk 8 12 0xb6e89ea6f8a344a04a0a2620f6876c4194249a06f292a129ffca448e812413d0eb8926904e98926824bdc4824890499ba3bad28a5db6dab59036da594b20b0126346d6322565252a79089dccf452490c67a4fb561103a35650caa21c922eb12a92589869128dba9655580b31c191c8d2ca423e91244c96a4b60b08119446d2890735203ac60ca42d2fa2ed162422c6c08a2968b589209123ed4a288449691a5d5ba0a49655a444d244a9a4d13d6db498c093188998c15c615134055294852d2b8904ad27a75155ac1cdd6a41fe7a1e924ea18cf52b229736d8)
(pk 9 14 0x755d6b555251b01644942d16d2b0498c453d4442744cc53e68d953231bed8085f8632698a8a228d3234a0561052fa25090922083ef51f4a425910db5991194a9a23edf444cc75bf3490c1f9a48398aa052d3d7e6d219bba8b525205b98692e9485dd4d698c020a052d2fa4227449692eaa84ae74ba52085f6a4d1291a2d2ad0eb23521a4a148281b018dd8c31d6831d6848256504a14d29a4155612acb3a0189224252dad0790d050041b19404b40a71507d674548fa2509054d232a2aa8b404fa028364a96848a90917449adf50502414aa3142425091535a02aa05034127d09d29051902c971ea4b2b5b898317a3130a9915d252b6e315b2564404b409164b494bd05a12ba18252120a63ed9db0d32a26a4449ad4126d0c68bc84a4ac8c08484a51690b2121e4b5f402ba016bbb309afa025261b6b373d10c6d1690fb7d173ad49552a554e35103d7ae8948d14095aaa927af698b14ba27a520ac58cae9533908d05394e5611c8942d097964704612a4e654010a4e4c11f54481344f7b595b46d257fae9367d2da1cada72958a99410e08656298b2be5ed2546d999c83d1f79544ca194))))

set_option maxHeartbeats 0 in
private theorem piece42 : ClosedState 218 (0x2000000000000000000010000101000080000000000000000000000, 0x24004fe682010000000000000000000000) :=
(br 138
(pk 9 14 0x1c54d05f14ad4b24994a5ce9b4b159292d03b52512913bf113ee50c22a5210948a20bf500b07437d913b27416577a2a7287b83690c6ca03bb22a6a98ca44cdb495b6b0636e0c4ee577a1e8040dca65414fe9a22d366a4a4049151dd0731c8d2a3e3b9ab63ec4ecf5e273257c33982c9e76b1ab520228cecf4899e9494b0271a40a36a8ccc274ec0712b9ddccba2ec4cf409c1a499d482495923b3034a68b080b93acb52e5895e81a51185fa7d9c8d5a9711d0e4956551112c27114489951458465309a29a93aae23a057e23b0225602c3d20b9a0439d9555e9cadad20ca2bf131256a2791cb3a511d001892aa89640eb09ce0a149e7940e7158d3b20c62755c41673028a4ea9cc2aac86921f1d9e10561cb6852ec8019d895e913aa63368dab22a8a2929d9743f14a05307e371d96aa740bc49d519674a26c86371d9364d9490ca42133114862290365675f60a145aad201477c20a240ca8688961388)
(br 134
(pk 9 15 0x1dd9d91012d210763ef065d8c8ca19177fb2154832908fa29c5592d021336a6447603330c6169081b908c529062fa9117642ca1db53223b653e836168647d22794b4c4b998836488e565124e6224e7f305e0cee65a152fac591148b98cc6227644048596940994b5b68cdf0323ecb6c495021be0d037b129d959013295854b6ca54fd2916447db63be92c46b8c82c22605e96060772a58ec8d56509b8ba9668a4630c7c1d48a43f7832921652a762356a40dd4b2825336a4b16d86fad41a190582d0dd4805f07aa4300d908e521c5190138a7d098257d829c5592db1255760e83b021ae212d5669426084644ac0865b5628130c6db3d7d1296333a991d5013ca0e7b3135b09cc450c59a51aa57a48a991017d4c8913aa0a642129f4b565266d5551133dc51283aca769943dd92c766949476443ea0476f2c8892915514aaa44aa477a41096afa65085945ce267b8a1ce97da622d597341094bd5268cc312d4cd3191a91aa734ec6a9cd2714a90f4ed3998d4c880e98b480cccd89b19115322354e7222a69562730)
(br 146
(pk 9 15 0x19dcdd101ed5e855c248ac90b244b5a616a2fb0edadae67e80b0ba193b07647fb6162a5b61f6a4d232e2eac04558285afb0c52dfd06d3dd9c18e895e0c85874d9394af16763980238e0c9d9ca72abd18958a9f6c1ccc38f49da4ac31d29c9c65474cac0583ed176183e93d38c2c145de29484afb7948916c78cf4e2b27688f9e996572a38895c4933006569100ff19c9d2fbc5294a839053f19c88f8723b5cc714a99b53220a17f695416e294cfb0bc3e90ac96228f681dbeac988512d847fb4731f62df68c5292d1f445217dd907d1a4c5f59486165b059912d344461a207c2d644606833ea6a3ab52cb12103188d8bb9a8857d6f5114453dda09e0282303e1722a2689da9d8bb7d5104f578a18aca4898a921d85dbef1594d43282bb491036fa52be8c585b28650585a881754744b43a6294968925a1a20232188cb6a290a4b46880c8aa92a18d2db48a02f55768c52948a287d91451a90848aa8d96d89d101cdae83a18bc6c524714b544218ecb988a6a0a714b41a5f714c2689884e1a1e8c5e551b58488baa3a22bca1f4538a5a045fd314d45a3087391a9c5512d0694496895c4ac968c568d2c10e8fe67be30e4d7e289998b523e8f189ede90bea4cd8b99682b2a644b7b41de287d451098a8ad1869b98ccc4277d0393109df42ec7ce4554277da8a0cc17873a2c5066119dae32313d2017d4a25141883e22e6c0ce571202c5173a5a28d202ba934f8f6b8c491241c56881ee8b68e6318ca76b685d8995b686610745b4c4ab6d82560ba20ce8f284cc339e3da32368e26d225952a349ee890e0e5f5a267865f10baa3a23e8)
(br 142
(pk 9 16 0x2db126b9b3bd517e3a3c574338bf0ca719524439e6e885e4892aca34566c432a446965051528bae44068a3a22a7a084711192da83e9087d71b508f942cc8e69a8344f5456457c6162824d1507151150549406b3415621c84b22e5512d491510a3a22ae2591d83ae5b5825712c8aa489282c7db28d6761ca4a4a928fb10424f43b62fa3eac8f115b35b60bafab1689a27a1374456263278dd22a9d2152a9a22bca36c1562195f491e502bd16945d9f110b3d2d16c930519a0a1d194b1136167b4a21ccd2d386922c642b25a01b8eb960eec8765b032cab4da8134b6a0d25004f28296b4a0b7ab0fbcae25ab4934452484bcab56971018f35b7220ab15a9a2127a8202ac5331a6165b650329f43dd1d5b8822f56289aadb3dd14134cec328e20a11b8f445a872ca70caf6519444cf7e6d268b8c2a01756e322d11501cc46e3db15e3be880945208dc5c64a108d5a543d712896273a2ba48893a252da81d71a5b5690a53995039b8d2da8392546d9e9ce8dcc2c525674468823398e4399c4b21eac475c472b3a20a5a9817a2688b9b6f3745a4f43a0788939ac9681df10134b6210f88a5923621196aca7a3eac46cf892e7219a48fa1c924741ebb48a1ccf493a3620cd3dd1290739111a164a449a2e3a596c55cd5968a314bd11288bd1147441ccf74449134f74433626446991b517640be80b0e712924ec9d9e8)
(br 150
(pk 9 13 0x19dd101bd9140cce543a6c8ed1296caa966aecae80ac084dd93d33ef4d202e6692f7a0e4e2029eb484a165e8241eb36f460cf7c733fd023748cb2a4ab3e3004617f6894e672650e466b2b6c098570d06339259981c86339d90726524734b6b74b252c5f6216ca9a39e660261cd33098a9099955b12be5652500bc95943959537d5f4c5894319c80af52d04a723e9e8e44ab2da896d60a2c9f634828fb0973472b5207f4cdb516a52d206b8cd502bd14d61d98110833cbea2243b051280ad2164f76604056919b333c6c4958e814068c876f268c34e0fc608c342ec4904c2308772611865b595097156ce61a49406842c21d45c4827c401b2ad20b0bc180492e6e66002d4469790fbcae25a84c45a9056c81304bcbea612d4e6129a066b6ee7a217966d46ac881b910630509d54cc5d962fb4cc24d5ed811ccea502266d12a4d2bb0e7aa0eea8b99e8e7eb4b7d8f9b44a592c88551555b5d86d98dc4462c9cbc4788cc73a20f4e238e8ead8928a84cd73b112229813981cace8a2b547d036d4943c4970d014d5b10e8)
(pk 9 14 0x1d96de888e7487842a489c7843de159069c198c31b896557089398b200ce8a9ae1091260fc642b2388a9e889225c58a4e9e8a83d0c6e27a1e8919dc51d0993b06e2599ab25a1a80ccc0372502309ad4838a2c716a512b32a19b2a2e63ef29ece98a13092d28a44e28c5098e5c56d9d9d85e4a0d22294c5d9086d314f4732d604b32a13ba2022a2b3d3c6bd6a912ba12a88cd4dbdad85a3d07a9a2a73acb48a9de8e5211c77a691836d0481d71ad8c2958231ce2d24734d7f42d5484c1ca692bc5350dd64a20c23b00de844a969a39717d5a57a82084da5f8f44d1f44adaa20538a5a6a0980a05c370e895cd25009b5415e8c493484f4c228b0b146d1a4e5c54d448fa6d5118bc301041c52d9d9a83e03b1f79426909a9e85a7a1e8a3ca7afa7986a68ae9226b8a02a9172e2811b4c8b88fa2962a8cec146779aa59285de539410d88d14dc50512b0f29627ab08890ec14347d611458495642c8c216f560d014019d39a562ec4904c78e808f067a25ec4c202f894e81add983f19ecce7403e89274f45d890e5c5f595f0d840144ac2195c484e3253a494eb12b1d82a2478a887d715175814288ec00a8869121971414543d259d4a89d0dc10b4aa8aa288))))))

set_option maxHeartbeats 0 in
private theorem piece43 : ClosedState 218 (0x2000000000000000000010000101000000000000000000000000000, 0x24004fe682090000000000000000000000) :=
(br 82
(br 101
(pk 8 13 0x24a62d27ae3194517155a6e881b2eb3a339cb063a5ec5597f7b9db0606979e58375d04b2b5e52a2e8ab15a6f888269104f70613674f4725cc9d5cc3d38ce93a2ad37145b1a7b44617504a2230e9ad2b431150934934a2ca1b682ca1b29af35a004bb513ede8fd8ac5ca6aaa899eab1946595e8c149fa331a401559d85da8b28c8ad3f6ca1279bd16c629840ad35d6b4c51a576fa174054556150bb411e42ece47a453f67a95aa83d38b28)
(pk 9 14 0x65744c62785d4349ab29d31d012aaa2788d45565094019d55dd2ae5674a661acec9416c0a060253bd966ee912ea28a05c2177fb9d35024a2ca3c7033a328946b8a274d734449abaf08811a4d4091aa06793f61372ca274d4d95cb28659d09502e21a84aca63121a1b590a4b51043b6a110eb9a0229a74895684814989cb499a3ae690512690626a6c9aa4f142b46569e93108f7403e762d6620a08c878018908ce851c4846742d81214e288bf481349c82209204c451dd690c4e135012cb480a734c5a474e49553d1082fa08c3d09f106b1b79b96013a22e915461d506978ab13167411274478a7d6985da800411be9a86eb488df44efe8ba838a02314c510714224a274e41184d8a3476625d6748a3a609ba5a49a286d0c08a10ceb489d452e8093415624c4e47736b9933134ea3a2e535d4721c86404084c424b955ba5340c49d349b2ea33b48962af170618a348e889d4117459456d293310745dadb903169007753a6e86cad00674b544bdaeaa8449a83189364653169358dbb4449cca242175226eb4aedf41181e27456b46dc2cbd008ba82ad5589da8c8ab4010eb5af3122d84b46de60216c7993b0b0980fc513b1a424e258451694ec440b404195699aeb1382022b4e4124e8631251390721d8))
(br 85
(br 142
(pk 9 15 0x1251584cabb485a4f4d8ae8f55a9947d176b2921a3a6c43d110e4e7630a508ba8cd91a9b11d0166b1b08612c792d0d409958d8536b133aac81510b8d969a85b71a960c63a3d16c75291d0db1d4d991a97535058710132aea24da85949350a555d41aa93ea5909b5177a2ca0891b18ce9318956531a361e9d4a99165509c446ca9346a62b497985f6d941161a5ac65791a8cd2915756e9abe10929535245f4a236524e4f4c61cc4d0685272f2268b47d28848d549296558d643a8a80fb28956515400908ad252a46f3716e1e8c141fd34364b418d948205a4ae852dd8525cea8f58ad25e4950c79aa39488b8c248cf9e9480a5a0a445c6124d975e1016a23552446f3746cf96c2d16c03d9f2d9db1b2ea9a288b9d549144cd169d45105dc856b26ee691b0762a5ac5470dc81ae3194542900fcd7d4914ba88594c6e2612445a29767fac8cfa48920b722f551024e12c82b497985ac8d959b5065792a8e86ca4acda82945d887d451aa9252cab2066ea8a03eca12a0fb23ba423a88ed5c21b6ca350476a5589a1094ee84654969a85b650925bbbdd05aa2b29a9482c94ee9d4114523282888a9440d28ee835510896644844887a512ce6c48a8c4c6cdd3841413014b243ba044b1858)
(br 94
(br 79
(pk 8 13 0x64774bf2d8d9496432c6ca48595b75ad1f6e10f2aac1174a484a90da884230807a0ec2e1288c382a88aad92d2163d1540bc24ec052d8d8554ec75e111e895a9d187d4468aca0ab9d096089488f443e997a61d64a29676b65a1d93b304f5c75a3b6ad2d1135694242fb1c4f4891b7c24ea6a360a445e44fd2e08c73a1d747a608a8d9a34afad59c63e90b856402909b210beeea9412767046a02e0f6c15c2f74b41ea5b5af32fc05f928a9ad5531aec02c6e0642c2546c361f487663604b16c46366a0956579c142c129a9c2f26c8aa052dcec4416bb71b0)
(br 70
(pk 7 13 0x2eb22522381f6c1464d64ca5514bb22a437c2110262a8142911859a223f52c9c613620afd2ec859166c43a053d56223093ea23ed8280a6280ab2e97d8546c848ad85976fa142aa6fc8c4c44cf9c880f130422922652ce9482b6497d1ad85a015a48e83b76c14052275a93ea5486c1ea96d109f65492a653db04874490a4491d0a4740ac149d293bddbd102921244)
(br 61
(pk 9 16 0xbefc437bb5a9232829b6c5922a2365d5f46d8a3820a137653e85254ca415d47d1f493b279194d6540a5e4ba27cb31b0fa49d9194d9c0d977544523a98c247584c0acdb0a4fa9156a4bc806ca5d694dd24597b432bc8fa54ca59774eb4a1f4797d3284855194a70479951545b0a4fa91197741616921b0794ec05a551068a4750d15b4b223a889641e9d5d629d6a50852fa09a896ee816a887d9154ab5e44882cd55256968ad49796c814470a3b20230deeb6df484ad709ab21652c849f510875653182ab4b51f6d42214e89688870c8bc852b2a88847d14944558ad3a2a6fa53ab34413d962c14e8f0813b5093b2a23cacd682d19776db0d7088a291347667fb2926923c85249d91f4ca1feca8a14925e414b288849796c8fa6508606cb4a7aad0b3badb2a94a2b18a71510a3949f4cb4a92124dd6d94a2b60b2840f67ba132959428fbb8a52a89f4ca11fdd0994aa229067eee294aa27d32831d2b29bb8a21773236a200fd9949f492b2d91947d2904c2924b28ca3e9482614925946503722cbbb4a52852a9258b6c40b51079e10b252823282d28aa24d68719499409d14a40d1f764511d7039165c50e4933af085929b5195147d1154401f22527dad0b252fa3e92414be8fb22249947503d9f57d65f4142924459a524457d66d7c256db6244591d92228eb25249384fa653c565f452709162c94924e122c03d9f57e9564dd295ba2bf4ab26e94a126e8a3d2ac9baa20b0f1a559375441614ab26ec88)
(pk 8 13 0x11181f22eb0bd9a4c518e48dd48a5944ec735237597370b07f0e6a4521694b3aca08acb3b4990b09050297d01293b275056505a21652ebea2227449f52d3a40a6d80acb1b0c549347b5822ab583094a44ca8a24d6b14add915391757d099c2651114a14dabe86545550250b790faad4985ee81d70391651c88aca42f754aca223e8c5247b4452921652791685240e4594442d1159485e6ca4bdc98c51a7f191511488a5204948527936722ca42de796114a42919617baf22885191228fa78c8ee9d4a42294812293c922ca39216f2ba02714292459445d4cda8ee8286c1854a0fea3ba0ac58b5dd5283514417ba0ac596816ee80e15279299505222b28885204a4b2ab7363f80a447d424bca885b5a5b46cc52060aca2b2b41e4))))
(br 121
(pk 9 14 0x1d94d49b90de50ea13827ab3630218bb3d591640ad65761a03442609ef8ccfc1825c160e60a67705d7b6e5d6c528683d55ae82a8e88ccd97272dcb0a2c041d425f452b08481a0022b49e50d03495288726319c861de4eae42d2931c8873edba83e88b22728bb11929ca4ac8680ac513916f887d75b5451fc088b3ba7252da8148881aad498f194969d69704340935ab2930aec7820e704c1145d206d29caa222f743ef2e2825e5063757d1494ab20bfd06dbe80b3c5d496970406df47d03f1fc85167e842fd0363a92acd2a243ed280d983118ad152704248ebaa02f74d50568a934bda0934a1ab1824d275694b98fa8aea0eb3b82529c31ee09828a0929678ce6936315812d1853220c6ea537a14749390a4b9529c8fa1cd6e740acea18dd4b7221b6921ca89822bed86cce4e60acea730eb2229faadd2860ad25e6e5345985d29c9bbda13412d2fa96706137d4d5c1c6cdb11c0c0052da6dc9ab0b0e65c89a11e0cc19caf3729a42fa5b6308ca3ee2dea686114594c2aa1298a4a6512aca6a0d81ebb17609576858042a8149da53d29c1848e83292aca25b509a5da29e3d9948052e79534ab6092aca5113484ea3b797042af667a71028c133d55221e8726aa494b281e60f6c350c64d19895448)
(pk 8 13 0x34203235295e118ab213646a756c4898e562924aa2efc7634a3a9201a7a5a94b3a1d590838a244d991a9750d808f436ce4c61c2ad1188204a4f4d688d4b820b36ae2ed2b496068eb6a528536aeab2e201a3a7c61b4a923a1482b26962920461a922b14a06852eb6a126b5d54b83e3058015d2fa9c9cc49398599549014e95556808a9240abe5f574aef1401ed00254fab2888e95dfccf988c5684de5f511093ea23014f535526366dc2f47db073118399531b12f07d204a94aed83c10e5f5394d3045d8))))
(br 94
(br 95
(br 117
(pk 9 13 0x1019dadbafa96c44db0940f9d8377b41db6c1cccc33ec89db296cbf8daee0782ea664cd03134ea1cc674d76c2ffb6079b3bd84cd2f2d974e91345f96bcc1b8886c91b752dceeb66a329a8f4bdd8c56cd7460e74600f259747f2f60b04a4b224dda1899b676ced95b67d856c6d98b29a80b898326a16c48d92d3d6326a11331357196c1cf460780c4a4e379c50863dded2aa843ded2695aeaaa6d86c36cb4ca0f86c1c60f899f08ea6e85fdb3b1554276a8474096f6624b05962eaf236dc6016db719135283a14dd4b4260e848a589bec3607d85f4aa18983401e1a3a868260d94aa1898fdbad6ce20d2269da50ea4b02dd32769401efb25ce85b3516ce81266d8a26bad744b1178982c531d53aa231431f5b2b760b12c22e258b616bac4f14053757d84c45c5b296c43ec2f2d9a85a0dc2d877143ad76747ae751310329eef684c39f8875098a41badd504852ce84ccaad8dbd53175a1b61088f77b4a51f6bb098895a26d8ce873a105acf9481b9e616c5d96ec4a1286661f6ea5246f754202e08f754a26f6c4c3950821dd397d2865a5b15b1b6620a6a836baad13b4244eb413284b109ba8620d80b2d848b4cdce93a8585b0d849e6036139b0b5e4f30)
(pk 9 14 0xd680aaeeaed63f5c507536c05dd491d4b71b0b4a515825a5f59d266caad8db090ea221db882497f1b294bddd04d4a16c5d94de514a3d50a3baa5026c4260d8b20eac9aac479d884c1e610ec84c1a2aee80a3ae06a206ce77d007be8fa6c8154455510a32984a6ba8678ade4653554407c560a0f3aa5b20451dd5296c24f028584d75092514ae361104560482b051281186c2f258b6c9a8fa836c6115994813e807eabcc2c04ca3022048a22089034503c1b2885aa21285e296204c26c4a6217eb8a31404a6d8908b1145625331425bd92c3b6253810fb1469449589f612c2616c2431405f4a774ea0a4e813d9dd1c31d9082b9685a0a5463b0202c6c9dee8d58925b1b1c8a3551ab8588455a8c24351105194d94261a89aebeb5b0a8283b14208d84a4dd457a803e041240d08819694a684603c650981d4d0902503cb7d5d414049f7430094d2db10f508afa42025b8d969760bb2d4fdb624c004b451bc8651181829e42d1022ec))
(br 107
(pk 9 12 0x67406468484b66c969cc2976475c98d111755290825a57d2d0152d84511c5559d47dd929c287667605a425b0835b1c95e4cc150d0bbd1112164c10d0e2ac811a509814e4444451105b8aa20d714fa229cc40cb4a722224a92a0408c447d9085f421104b8a629224a94ce49502512b6a20462201e2510d084529c884411889cc01e65244b64acd14da52dd902875050078aa2822096540f7dfa8b414c241680975a5c105ed8f418fb60a3125b101d390ee0a0623ba24a128051d18a3a2274a635ccf47331d108b688318d8e8d54418cf49f0a2306949f655d801911764dd1021a118bec13484b63713310d400c896e26122bb8dc4c0a323130eb8a6a3145d41ddc599808d41f1b21d7147407563e65886a3d37485765a40c44d824ba29e4375154653910735d835914a90844cc427c8abb1e4)
(br 99
(pk 8 13 0x1ad75f50508f08c22cece8a68555d80f0ae8048093402ca8f2bbd104a023a57602d102405540a2682b640280825375757643c2650056414aaf51a30b0030b053c92b052c62d0470385bc8b495a08d103c40e16179da2e6bb216558c08cb484107646579304a5c15daa909b20500554b405136061268bc90b16c8b0470309195e404a0636c04c6aa2d5d0942ef45642165023128482f02b4166c05545d8aa0595316f21043618d542ef44e408f4412347670535d44b9cc04a25d4db17b12ea289122ac4988a3bacd8ac1e5477574314091302ba1746202a8ee8427ad28c5dd5d51f507589093645a12284d484045a4494c250e713b2113022112a4b130209b12d16a04d2d881696a5a4b12411f5345184a12328)
(pk 9 15 0x32aca4a139319410d7011d2ef98e164ea674a0c499b6ca62ac4e80c0a45e74a2c614cd43522605226a0de08569a801094ec8d0cec890b7d6f6b616c276f291890b75a1a2233a36c26f5760bb14653099995a06de62421ae9693a5e96a660b3a0a31200f81bd28832024d1092501c10c644c0d28bd6dc08bb204c44e80c0d2de9686d86a1a9764ed47758256a0412d6ba94c24012584e8096ba8298488935010e70214503820062605c382351433b034a07951a0653091441ac0c8784461c228c4845659d01059d96cbf5583d4b46d97f3b2b7231b039d282984c1181fa26128c45e061314600f51a0640e843202406b69456318ea5312273076aa0c45309c8903ad007e88c244989aa3600aae085fc6c2ec855408e06ba28de69449803d035d4ec5195b3bdd055583e0be1d636020a1e70401076fa60bc8b9bce89038d87935858911754644eb790dd18c4cd4608c8019dadfaf68446d97f022942d39c6c8d94efa032fa43089c1d9236ea2b4b55b7d0a2aa111032984b6dfa4eab411a4e2428968f228de5d5855a16c485109498299a2631201ef224ef613a5a03db9984c56cd1750953414298a329bb630535d54a121d865011d4354d32a8c3280ccc3a80489c1755529584972b404a3075b98d46ddcf54e699d682dd115a1194256ba8089534531845340cdd3916994c1090ec05741b6121477577f4608482c18928c12dd11749a36d947555188943d1cc))))
(pk 9 13 0x1019d95d98171628a25a45190a5256581758812f6056415673253673371276c1933e95571074ecf75720a267bac1c48c19ba99853b22a721226ba95616c8975c11562d085553472294472612be875554d094dd388abbaab06842ab74ac8754d064a51199b060ab661164764b4321a0aa7902b4de579b9891c619154775676cac7998a4a3a86a33810aa795d5690317526b416e45512882f24486dcb647285616395e46626b907233332a8126b554f27292a19791b3129af2750b4c72a1ce54c1127aa45ddc17683a86a28ab8d8dd0d0a29af24ecb43293b96e82517524e77472aa83924d1404d2e0a6863d54949845172c2921b655a362adc8d549b94d1d2e8285d49bce0c025260c653122a8948d94855b909de54dd9c1b90e43a4a79011ec84a46f452b6c0a3c607b28a7647d450bb7ded1dad9c118355ecd946c868c5d912aca4a23a50221288f14e2206f46c949690a4c5d0051102b4d49351982ea8a2927542488e951478f645d9294a127554a8a1b2f2124db94913bad491444aea8498c9da486a8ea4c5d0931a4c2ec26e0812635d0a25dd88d5314989b936c16b222628e0ee404d298c3a18d7312a1263650091253414f23c6a2650))))

set_option maxHeartbeats 0 in
private theorem piece44 : ClosedState 218 (0x2000000000000000000080000101000400000000000000000000000, 0x124004fe680000000000000000000000000) :=
(br 146
(pk 9 18 0x6a6b4c7324b16ce41cac92c026222343e366585380a161563ec740fd5400aa9de95822ea87d6c46c10e33fd432a288fe8261a47d45d911ada367eb164c8880810cce2c26011b242e646294a288bf4217acac546f06c84c46288098888a56a4c2e64e55bc5de9ea364f220eca660fcc806af49901c5ced6ef4641a63643a6c1c8f27ac2c191e42632c5a6c6888e2c28c64e586a136888822b2a0ec8ab098c8a223344858be2341c4415b6409e2e74177118898b7d806c15bc8d5561d4044400e2c0694441c5295d1d3555bac6ac75eafa4fb1cbbd1564e8e9ec0e892d24c8fad36a634b3d8d118c4e89b65697916ad2b359027594268b0b11b68149427d519145068889484c99055458ad33248b66ab1d43487edac597f1a2448d1c926212347d99454984c234726294aae34722222ecdb5da07a2fe644686911e2c6e8c892224a652607aa6350e426d948429026fa22d5908b3758512921350651f6d7f63476329a2429105622b2c891a069949115229b252e2d3652651f4068a34644543476428cecc4277e9fafb005947d9733109da262c06523ed94523287e4201fa8668c3fc580c88fb9114bf5063a2913298b0180407a44d952c3100e2e4462c0f35610cee6714013ec09f1603a34d89b264033a48700699f13465cc3f99291f78365148ca31732fa00d837d8a1be8018d9338b292cc3ef06315252299353a84d827a2238b6501764745145434474c51164595a3430c8fb1a468561919445560a7141a6583a28e44a51a6a344520ee89ac68469a8)
(br 154
(br 95
(pk 7 12 0x38a52227f97b0b1d00b1d51804e64ab5a3a1aa2baa897061544ae2220fa0b3842a5684e66f49b551f45525c48a3094326aaab88487938802aa99f562d8301c323d40d31aaa6409991e45b264244b16c4400c230966484243a130962d80e0c4d0121a42c45c606debc87184c620d24203b18749a2692c017d0960fb32222104c45d9011e46921d904511310)
(br 99
(pk 8 13 0x1ad85ecbd665c425c184c316133c9336a3c8123a6a71f2c4ed375415936d958ca5158e41592b99bd1740554f2c186acb0e4c19a803ace88552c6426ae1258fa38cca2c0cb14551d364692985a6bb62304e04e4a086c64d06a4a9a82f368d8c3b71209c68ccda8c599799b24cb645d2585a6bb610d8fd4346d4052d6c7a2e262897aa217a26a98a44e89a8e928bd0d18aeb013a283323a12da8a5b518a99350829b8aeb259ec34476d4b19324a1a212e862b4474259a20a235d2865a84bd5264350b110)
(pk 9 16 0x252d3220aca79008796d68ad4112521196362c5b44656c72623456b7a0589d99c5110eef4128e88ac46888a034214e842208c441403cc502923422234474041d802ab09a43322231474d468bc81dc50118a4cbe9ab480c6d65e64ecb7049c2c430950f047d118a6844d68443bc9934569049a4a1300822b480eed3602413226b4221d808094e888ad09c4b0401b5c485ab4e083bd1c9848098241dc1d10e5e0b4869094d625b7060293175a2123c5c4b21ce76057838d936563d4aa133c48d80eb2b300812913d077d6c622444220e29c7441d95a13085342659b89a4c18889d89a12f313bc517b5a834a59026336b1fa0ae2b482836e103be9048b206c4d6dd2dfb68db830daaa1054a7b0265ad6da434812ba3ab1c8cecad0c610eb546e1034556b2a96ad3620e92256e0e6dc442d639d8c1c998c710035b834138a6f090b073f50b739ca36d71063c13042e86e8c8810c35a53a4d91122348ba3a9142eb410f0746b4d21cbad21656bc84c6625b40ee2471345c5c60345523384e345801114d9c4798cc48ac7789162c2c5fa084ee24070540ba6c2c848970312204da2e2344140455b45b84a4c3d893090d25ba081a1e5a6f4209274301389bd0d22c6d353cb0627454d208ec4c5104d435014d5a4010d034c5089a84565ad098caa88901123431205c05691115008b496c046224e06b3089029a20ad22d476b30fa19005271256a86243cd6a243559312a689a10936915a1a5d22684967a2ed6d9b01ba27092dd62184e82b28d425844691531028235ae89c20ac1465798)))
(br 142
(pk 8 12 0x5b45683334b0a3222a234ec559a208e44144ec25e264533a28212c6c3b0cae905a888a62c267ad678304199255d34f486892c6f4aa61d85a94bc828c8aac46ca1a31ad3ea0ca32a364444b28892299d13e8e49b3d5c6a2590b3c18519165344ca32888fa9105722a28afad18d11aca15054692515858778d00511cec071643d15c5815d1812a07f405151a2d28b328d90b99166ed8a28a2e929ea32a28887d4504a64994152faf0b4881055a7a41a4899122b2812ca4d26451659145f52ac689140595223650264d026ca02b28)
(br 134
(pk 7 10 0xcee2e462567821940a511951426221a4a43ecc96a453f5f5441a9109664f601ccc48c68918d122b3c1c08871226648e0443016c4a198e0ecc719499253da86114c1fda505d9428c889b224ece952c4c880405c59c4c887ea6c8a649d99459884)
(pk 9 13 0x1a515e2c14f5a644ed5e9db09650d226eb436b58089f32065792a96a56cce89227901155249610322b3fd234d1993c8d16a82305edb4c6a6843a232c09c11a36985848133b0aa490bf15626b4373b25840c88ad3d64491892d74499adb186c1faaae2f1007915984a48ab6647a92ccde922d14910322156243664922cc1b812b4389289d0511b4b28ecf68588d3b49718b319eee606412ca689820f92f91689e84cc41fd01eb412e4bb2c195b320a788f4418c07007097fd5501803e0d15033226682492448b6a4c8f2820460aca7d126055a9a2d44199d1252b436126b7641360a5501bc43289b05099918399094085225316118cb128b02add506911a280288f4444a48130276c4d8ac46caf28a221b4adfd52c644cb4da87ec4cc9286878d2e64167d289650db1209ffd6d99891ec4236625e260ca5321a0a4c121348683692ffb33123da094b1f674a0ccfcfc4f11120465282d2349335a321145994983e23f5540660e64842900745448639ec2cfa5076421990d04c8680449ad62815a0cce89535a6a046f51c44722a35a7d228ad137f554554cc94047db9db4c6c8851450d30b1a369099123628a2de922088d21e93a1311dec2d15321b4adb49db6908ac838a9fd24a7395b067948e9cc00a7b8b3d446ca0cf8582a08dfa36a9e2309b4867829c462c27730827a3527613e1311b482088da404c46220)))))

set_option maxHeartbeats 0 in
private theorem piece45 : ClosedState 218 (0x2000000000000000000080000101000010000000000000000000000, 0x124004fe680400000000000000000000000) :=
(br 97
(br 90
(pk 7 11 0x704a5262dde8c86892d281bd9dec08f20ba1af302128480dc09f79440c88810e6a4a41a72c69284b250ba8183ba37aabd983e4cc729280d25757e9237a791cabd2e843a12925908734982575050c65d4d029dd113946ea8d03394)
(pk 9 15 0x16d3189251dbd15429925d0e5931f4751410494247523e21747472f2788cd1a32474c99a8860ee3a9102a0a7ea6cf17d792443d23424ba268e9e426eb575e567e2c1fd07d0669a090c612225d435747e9aaf42092fe8683622c7dfd04aea121f4863a1735af392dd39344ba1aa4c9a227a64634087155652268c54089b1b55d6884fd0874bdd5fbe21d24cfa724a588d05740abd9c6cad305044121534c6460481a51106809d13eac5a42701aa52e54a14d8de7022210902223469239044d1e98d413c436d2121054a34fccbd8a892550474a43e08482ac14057ed888da53fcf40969403c0806c8bcae9e6e5236f412ba8482c08e945595af20c64aeafd0911b22245e60458df4d1d69f44cf2635e57425c8b96136620d795d0419179102222a4a44431810c62ed6bc86a8c3e92441911edf42272629e58d1bd11b3141757db5244a592836f1112eb2262e445488ac46911a6d14128ea26c34942418c25d6b464ba87d284a4ba1a4a3eba80dbac8875366930467521c26c36b5e492ea09425245d0bb5afa728135a284a41a4a91175054aea024a521dd6b5745d0e483d3e35a0d998dd4243b2d83aae839318cf2e882632e8cf024416489bc119a0f490836026b68631869408bb5b8b817902575210463e86d6a0c61b0934af40d2526604ab48dbad6be8cc198fa23dd04a135b21043631a85cd68fa4245c58ad2e6b55699e2c1998a18c96847ccf621198341ec43630cc55105d494663a5f4250d14aea4b7b22728c58424a64ae8))
(pk 9 16 0x747767797f6341576b68297e90b92928bb3b181a52514e53922e282ea8f28ab571a126b7a41d15a937206d3151e5c9fd104085e54d31516d252e4253a516f2a502751150a2723f6964401ee4558c8a59113bfa3b1a60a34e9bd9982e60c8808d054a52ae4693931107b42ea0f6989b3a574b6819c518d1cd28320c8f249124c54515161ab8cbd10494a54d3d064153a53517735be205b49c68375a027b91b31be0446933c9b9ad295fa209ecad3563724d9a4f16a50d9a0fe8335a064fda519918175dad5a826dc95a00e9b7276a08820474a335a0d13426c60ef468d11a52d06f61b2d4f56cc2402b48a5ad391ea149ee77044ed2c092c7ee288dc911a7bcba5fd810c98ed14ba2a0450f6016ccb9d5498d1d55174af918681a0335a2690b6610b6627797f4d2396b46451062da4bc494797f53504c94109109476b32af9411251e5fd4102559802e2c23251d201c31e56d515182dc6020ba20aec8816320c992a358c518e91a3f8429eda405a8875244d36a930a7b1a81ed24850443a491d537ca42b333d360601ac9092d30a12ed4349093450c8f2ce82872908c93a3490a48282179535b442528927b04d28a9ad091098a5200bca3f61795b5569a00e10893035a04d6b15622a6b754334d026db79727043079450ceccf9534840c603a86307964410b4bca7b2b441a5c6f283bf2b689215e00e52e3717945107bdbcaa904d93edbca42821ca728))

set_option maxHeartbeats 0 in
private theorem piece46 : ClosedState 218 (0x2000000000000000000080000101000000400000000000000000000, 0x124004fe680410000000000000000000000) :=
(br 97
(br 142
(pk 9 15 0x189d12575e18a8160d209e2138a83984e097e90db10166a148e859f0d16058f5a9859a2df4d43d7a404fa4348b42fc78607662d16059d6f61a0ebc3718ede4fa1ea00e2c84aea1a138ae70dc62b8a58220b2440b23623854d84b8b325dc400e0ee17a423059360970dfa43478e4ce2e587b6a037a4599eda8e90356a11290fb6a3b8d3491b498452449b1d84125911572ae8ede464e4cc98ec1af885ef307a5d17435c23b17a068cf483b4d8b57df1599be0e59234464fa3be55582ac193f536810541645d4d10fb7df1b558f28792441557e2053021f5e4239220ae4c68489aea4a02d7212b4444128ace5e3b243012344d526222684848bc825f1d1f486ac78434fc34dc282bd902b26ca9c29c5933869b0ac4d85628fc321dd419ee672365e77317315f33dc50b6264c21c338c3f490e19e2b26c15936390176206ac7845efa43563c22a6e2ab215930e65789b8505619e9b850567490e70d370a0ac4d8561c8ae163aecc867a2f63d1753747ca06707a9ba30924cd9a4c10c5612790889375398d98ab85875d9de97b51c3f04dc289b5325c1f52622b50fc3cf2f887e0239a89126c)
(br 154
(pk 9 14 0xa6eb40626144421b368b3bc04724334ec559d879e5c4f89fb9202fe25ac49f16b3b5844b24358510e36b37d1cb24de609322494355476c42ea477a01622c21250131b24355982ea18090d02e1f5a5260044412f8b2704c60fb6a149b24ae203cb929a0d4d10921e08ad71859bcc20c49a808660a9c61e82868fa64f0c090172744021ea6801c2b0cc7d89addd199631fa116acad79d1714980d79819c48c50115e5026c2c6c3fd1f10a714e1a24ba00ee3a26a70d9232786959e24ae240771192ad715504be25e2b1e0c07ebaf23c992f160cb9adc97935004b1f8a2c0b912793c43f004c515291174b9410aac04e24070a5c4d6d8d0429c04629e2838bc31504aad2b4b992b89098e9f53b15a13b1acc0264a0cc27d97f1412513b60e247494fe24ecd41c786a1813c10f455cae777426c5326b41d498132b456b9c9bd822649c5e264dee17140566cee6b726f6089e4c515290858da4c87324a5d6e49c415148930574b710475a026712e726f75a5683b3a13388ad62ce885b9f890e04604ce274cae7776b419c8985ad49ac8c5219480ac873bd981266eb40d568c9bdd689dd6856130b9ad79c924c0189032c50574b89c18e9e5ba08549c497b398c52915b0ae3a22e5e724019d9e79289015c4be9e6b2089c5151590c4984eee8)
(br 166
(pk 9 13 0x29bad01891d81715567920c97a85629e479f159834c107dfa03e05c7d49feacc04f8d8c58c3519598666284c04ac821255992fc36b0345581a0141e1f281f785a4451a5e2449286ae824b13147610715a413ca64aa6068c8fa06d8962522e6b465e62724fd00624aa1a02b7989dd3c534008d52613416b21d8f3e2f35e80179e48350778b11303a2125d911220b80d588438b5305415910531794075e862aac4282e8a08a801912139420e2d2e662bc3a18008a827d37f42b4f5c5a1ab4b1251fa9b12978ec6294f2a861f4958ae248d894e9430ec998ac629cc491b121bb5a2b79891f62401365e5263e826009e4c56935158262293a537a325931d8423ec4815a0ecacc1b3e64d2b442029a4a009b4a6a9f5a0e4ad4d0849476082b3ad129096c1d80d8cc02e89a35a00928)
(pk 9 13 0x4469bad0111dd2257add1e41f59ee805d1f099e2b3a5804c3509aac59bcfc41f5278258cbd5986925291d12ec42ec2ad61a0c60db10faf249852b2084949f0d0fa2200912539371967741662e92dcfc49f52dc607d02497260d1f4c9f1718f13776426fb12110115af2320e4011575b0a0d314267213a2c2752f3d83b09dc5c98ad21556538a06d881b017123471058a5cac144107eb49425629c3f1711e2125d0e2521c78607cfd293c41586806b404d16b41572c4fe24d001052510497864f81fa9badb5bcacc17034b21a8cc7d4509642868c622acde422496156ba5810929f784068a41be50ab85712968c681d9eb278670d3408966b40ad04e2b31b282711735a9be3a2f23c9824cc0715bc80ac81894d1d015851bbb38ba22cc99d2c540ae2468d6905433d0170a4ddad79d170acc00e4a74f60d725a30fc088429b6cbe98a0ae2b48d952cf72b1545cd6bcacf8423a21d80e0abe100222abc913601fd41ed364d55879e8a37121261aaafc48a2ce07847aa69262f48991e8821912af9448c261575a1326c221084d3626c0515a168609b569c8))))
(br 127
(pk 9 17 0x794c54416e319919eb4b74c06e3607d2f4d09a7b1ebd31a2e3157aa69c80ed56fa35e907d146222f8208caebc9e8c964cf43ef885f1a58c3919e8f8611ac90cc9159b243b076f21a446220bed7932612cf31f6d4e7a61d8178791d83b07511a6cf6d2c91b2e25220acc0a06b4a7442a6b88ab692b44d1904c558035a2b110822b4d0429a2b04dfd84c52f3035e57aa37981a745f4c53e844d181fe87ef22081fbc8f232ea7e282208f23cd686a10a075a32fc47f2083f8cf0fc9612c274822b03fad0a8963a61504273d88ba5fa84f94b958cbd43d4667746568a2233148408c34761353a26c462b13e1afa7ea880d208fb41c9790d2cc2e8f6109fb5120b4996107240adc40534512864eb888ca40291a2369c1f884d21083a30fb08c177b04ba09a208d367ba5bf47610992f1690bd566784fbf44d1a8a24220ae869390bc21c8c29145e4415d2108555b8bd4667413e52d06e6388e20adc54726e3005288049d099cb861782928bcc46b4e289a42016131fb4d852968e284d93eed10aab3d09b69f10cc1364242aac840afc414b4aa98ba8e8881d4d84b13512ea234c744119b2ea9a08c510973b0a85912aa627507468988ec4aaba82141d8d1d86e230015515446c8988ac7b35097350d57aca3282b118e219fe8d1316915ec8767a78a8ac41ea89abcc366f4f13503a5d15835cb0023482b315115f5829d04f41d4464d57da40d22411a89fa209a8)
(pk 9 14 0x4c5479456c4e33d8ab351fa834bf545827c4d55b8c64b297355cab1945541df5562b162ab03755c68558faab1c62ac769be20165b0b37a82dc638c2739046b4b2854572245afe00b35a989e08b355fc431c61d88a0e9edea199228bb22a08a3211644567a19cec9d87a6cbd44484f6637a5c407516b210c72c41051534956409f4761a414567a0271a2348ae50a7cbfa9b728579017a0ab46451106149d1d4571455ad1d22bbaa2428285551d58ed27774cf391725688b5a9dd9bd5cc64ec8291d5535798002eaaff2aad6886e40a715542298b8929274a4c915452b468f9556b443720538aaa112414eaa89b5a569d3fbe5555151dc876af4a2148a9762422c8ec82bf7312d5aad4402e2d9bb131a2a3b164a41482aa3eb430555110a82f5057da2277707ea14a345405547942ad6945565ca14ed3f7bb3a7a64aa917c42e79554298910a6ece9e992ad2e624220fcab15626fefa796e5448551053720aee45cf2c2a0621556bd0a875e579ad1f50435328c829d94295474dcb4a8f295a448ae34741563544217951bea365a426468a85cf286b2621557ca0a82b3a79506149d2afba568528222b2ec82b41791b20ae247eaad053a322e794dda58acd9a18038894e9e8)))

set_option maxHeartbeats 0 in
private theorem piece47 : ClosedState 218 (0x2000000000000000000080000101000000000000000000000000000, 0x124004fe680410400000000000000000000) :=
(br 76
(br 121
(pk 9 17 0x2622b6911c8c6f888a251508b32fa217331b2147a6cbb685297d6464ae53e88b74c28fad2e148b247b20f52301422b12508b3b910cc7187646c8a16728d4d9b951e51baa3ca1d4964664590480a1210b334a9a4a05726364d09a72a892fa82a7911a9ad264848b7021446aa4bab4a69288ec7f3058cc91511a9331672195d1b3918720ebb332d2137ae5245724ec2f043b7a034245597e010f35ae2b2b501204892d223b1b8812008f5726ad6b2439ad2b51272bcdcb8812e313a237102e48299c414bc9a44b02b4d9969b9488493494b0a0235524999d3488fd4394744eccd282b8803c2c5c8097e2213455e2d1413423a514885994dc923672bc8050470b1a63a5f1c91c523fd003a884da533cf5a4bd0abe1b880a38fe8d9eaec8082f69055bc94bf501787ed3aad9096949d1a75425a5003330cfe202b99a531b64044d014e51d033ca9a9d0d826d4c9697b7ca1c4693d264558ddd9d9a5f5a51e54589d21621c8c68bd91043c6b166923415c8a6696b42658329457db69c148d14347238d4d04e8292f1ae2094d94c84b82b4eb884db991c6a6493b26080bd6b8a5629642d282e7ac10ab3d8d075c4221d92b2b4b252b88990fe36742b6cc4825853c4560ac3205863a58dc5c8c3fc4f9192302b04b4a2b18b1582b0a61f8ae755a8a2750a62f673bca0ad0ab90c68b4a1473ac9275e4c91469f85f4bd9fed44288ac2ad4a19e8b4a0c68a038fdce8253b27512a5367fb03e9674dda5a865cd2c52e751200e01f734b374a58ec01c33d16940704501c05f03228d98ae749d6cb490a18e95245637425a51478b559aa15b649d79224)
(br 97
(br 142
(pk 7 11 0x8aea5f4444a1a494461263bd2c6f31e65f90c218913521693044a5f5e12d49104d898c1f4460249847025391f5230236495d645a45969025c65487d75a944a94dd891230221637929b1189a02b21f62444e2df4f52a44d398929f50d7d41ed2854710f426764a0960e83b39899107b2278c6c8870c888de4c4846ea225525c824)
(br 154
(pk 8 15 0x94cee2fa84b420a06485c5c92682242ab076589644da2809ce929f684ad55dc80ad35a42563c506a3040d259d05add0e86f43241ca6d0bea1e7646909bdb110b850ad1143c043cde8cdb212403220167406eb40616944d856f5236334d863d9073aee33d9033d90c7b3524910a0cf64852467404ba44ec8d22a222594a095a424c77a9384310b31cea36008ad260e585c28115a8fbcb5234a282272808a800f0eb53782852157248f090d08a11d9ea62f2c2b66e6a45402a4b0ad906ad3b22475209485366a50b6411f50429b05856a6d1485a57184a2426b880f2b00ae96e452935bb12247848a62a284a43c2150220b02b4d364d62657521353b2a4e426a24)
(pk 9 14 0x1e91592d28683626c8485f50d2fa130090a6c2b7849602e8fd2ae417b233a3c6b4d67604a3f4a152a57d2766a0373a274a7177474a9f2825b11d050b2004961694a12b485b30dc48173843b1231a210d3661b4481b8100d25a12b5031a0c743227d37433dcc4802c89c21db1efa912b44a5090a538bca1d20474b11d16401d9057088c0dd2fb90958b8904d39891ed283d266731322069928d13606c8c684b62f206339a5448f7d446c88d212134e4999cc4860ec80b4a6cc909bb9ad097a54cc21c90508a64909286ceed68ccd462808ad199a8c515011c298e9457e212d91b31be2003a6ec4d9388e1a6aac03b88d9aad4bf50125000a6c2680d2c4894346913f641c4293d052c11362bad8deef881d82425091a5141237517e7823d0435a7da9045109bbb2020aeb69452b14a515829281b27414978d2340560a4e8533b4343296148521724934080d31a6c4d254da84ad13606cc74b4362ca17d4889bc9366e4268cc563ece8f324833158928d90e9b1c20aeb5146cee8)))
(pk 8 16 0x2d2632209492162bc188f9696fa0ecb53d69610bca6a92415f290a08e1796174a10a898a14886c61d09b15e0c843aec8d97571910480a528adc64402bc182ba8005d64443fb49d926ca97d8586c94b949242d4833048569d0250b15b940af07ea217949d13e26ba9cf220942e15f338963d90cc294912552336c8fd94c2c962d963211109204c1a93ca729aaa92441285fa964923a7f72285c281285e510bfa12d19e8525282e0569d13e7ee441221b1aaca4a5918a1d081cf2221d1c8cb1e4c0b8488ebb3220968e86e1a48a182b0993ad5491d22b9127491048874743156a1d0842f28ec847402e2131474a40566322a2047cb4aa21d2027db8850a94e3ca08c)))
(br 97
(br 70
(br 154
(pk 9 15 0x674f742aa4a29704c52b60212b3522578bbd2c85b963f560c6094826d107426a5ca3484309a125076f061641f57d17a00defa8ba1cd488985bce10f06f308383067dcaae2c508aa2302b7991f1ad5984bbb8905680acf08f17124f0b3e96439de6b21e6b26cc0984a121a42fc7641f5721ac89e92e88c478d8f44dd92b8829c3f31306304431992804d6bcfc5641f5a4256912b49d6bcdb3f10221df887d8985094c519a36f30b1dce2d48f5c5011f6240d2fa13ca42c2509bd798432450b4984200d6bccd1858f304b25bd0121d24cd9c1d1690931922b18f35a128024af23e863693d25c18ad8483d1930b8501959a27cf44f3558070959080973c3ad15a6a54973c3ad62d480092839853d8581f0ab2534bc43bce21a9df127a1eb8692910ab6923e1a485c985cade767db2b439798f9bcb8b443912cc562520738b1e6d4b2256b23bdb1e6b5a2249ad697a1c808887d628081d1c8042906b86890e7c5c56787a22d433c2c02f4a213869b0bc842106b8b07b8b85d2d682de45ea7d2c6923869b0b7224d4a7e185b8ab5a0aa032b89ade2cad489e21250c4d84c48910d7446204bcc348490e0ec26cf6424a529286849a4b517302556b44a1c8ccc6188b9adb1e2d5426154c9551542145821959c8cdf58a2a928c93519835ad0aa4b12a1bc4326b552895a873126a568cc00d695a3e894f6aa04d43244)
(pk 9 14 0x4c456d24be3222a04f4964163e83d09d9ad849ec811f6dc474b887df10824a7a6b223c4f1812f4a925110f2e2217264605423be9791c2206974475cb0b942c9695f311b885abe825118fb6a0e62717227d3a6444a7a87b4a156925071a50ac8c7ae8d649410489250911808fc694a51c647e32b46c1729b40993021a82385a531e492c55d1cac0ac07b6043e0aa9a7247b3b1921eb4b24761c7441b3c55401551a31b9212ce9a424c9036d20a4021b225aeb524912b40d79a48f41dbc81d8ab71d181c92440d80c8802c8e06743d43b4d8e905d114b87e2109fba24a06d89027a803b8e892c09648d9d364b5c8ab47eac86cb1016c4372269053d13852260992421361a8792908b58527b0069431b48e4811eca51582f6da70402034710d902ad259e6f213a0ba3609a20560bdb01bd348bd1c4364a347d533250024e84c42e8c6d2e48ec0910425099dbd1035a037e2d37291748f23504f791ad0c691a6e4356488214e48e8964e92ec601a4bd3622ac9179a115af24969031b49284fe97d1f42dccf492441e647253a408fa79a49225cc0d686f04c582b221b14b224e95a2bf1275928b4907b31415d2c0bce884b3d04be2f2d10f238b458a4ed09ed5b8114b82305364f9ede4526492ec81497724509ee660))
(br 142
(pk 8 11 0x4c62b69258592ce42184839092183ef8b6639244a92525809413925115f41c866451b272eb42a934a2b945cea43ab4d0f0e440ce2284be85c90b1bc9757d110942711862ce6242a073138b290822a9a5041ce2e255278c8dc30b732636441a192eb1211d4844aa4d28a056d30bd99288f761f41c84dcde613c19df44108c013e8fa122a4942404a092c88a87d2e623cd819c6639346ede6c1c928d9c975d1f984a0b172dd9107352fa34a28694d92654c69128a0211b4de4c483989c5c89f464a0854a932506963aded64154d282118c9d1410a9ca342446f2c0eca449252441a1cc4e2dd2710)
(pk 9 14 0x7f4c7929bc1850ceb64a11b850db481992803dc8f10d10b338d09a5096236adaf6122913a8b4210e8645040fa34ece092848fa0cdd426d433a0ce2b04b9d1d99e88a49481055a90f61588b8213b256a6c4e8662b6cbaae6e609982b19bcbceb7748b912412f4941aced376b257ba2253699ba441090135a30575e6f412344095d1b233694d9262284bac48327446459a6c84190d260a6f24a5f30f6baf2048d25256943923d848a5d17508da6f255a09043f4bce8812f309668bc80fcd9c9d139856e88c19ee4f22f6f256d14009ceccc11675bba1284aab07223a9048ac52833894519c478d21ea2ced4a34e0860b488c2744450114a9df0c3dad012f2ad52879d9c480ae571272b35b4b0350093b5535ad0a507e1302f5a1b3e9893942882208460ce240b8aa39851829bad550987a1207e34e4a28c9212514ae5287247b29487c91ec2494349b3318486784aa99276c5387a52c4de482a141721569c33862acec69449431205c9104f6157932be1af60f664ac8)))
(br 121
(br 79
(pk 8 13 0x988ada524d706729caa2e3353cc09aa3cae3791ec469744971828e522c7420929cae30dde40748551e571a6bb42402d46124d5c623425a52094a92366e547948a37547c63645046448ea4b225932445356e526243a98d2694945b08a3d91b4913524944604925f503aa6f2c2e2d0cad0c9b372251e6e6b42adc8498571d6d280a122875bea0a8286cde81415829aaf42a792e4825681429d979858aa0a276e556240f63662456348ac461c9928a792a94a8a2282be5a512696b495c491230694f6156c921634f57a1a2cc89e212f2fa88449a5042f179c9f29249d8aa6914692e339471a4d2807710aa294560b1b2311a2527415828949d098)
(pk 9 14 0xc6988ada537c6e5236a1ed54f2ba1e43dd960c07c1788fb670ccf3d81ecf1edd908e42c3abd3c983859eb86768ec889d9e8858a29bcb228583b22175e7c47b03a6a489144df1ed0f4920f8f160e164510a9a7b92232dc0832259fa127244703cb216067ca78aa8e539719dbe2063ed11b896db3097a5c902718b511aa9393f30c911d298ba50c1f68488f947b42db30a2a535526943b724c92e75624a228f2a69c84569458147c5a516448b0ed890664484c2688e14f695a59243ae8ec0963880f92691fb8a3c69456c921c3880eb2015fa4fb143212726560be0476daa3a077b6552560ae9415b2f52500af54cca5051287a42d2f8de83a33043d23a2ac64e21042ae21e973034a0574b134b0a50c7ba85a51db0a1590a188ad25e576c636517b44f0c192c2ec63b07b147d62e43b4d1caf3e23e922f36a1af697a365d4940a8a01772dd51073ba511aa929a4aea23b1f4c2d98321475d9a4c462c61278375a50215352726e5b35a8727a859ea3b4e7c58b106b60f6922a9242688e152424f4859eece944ec3d251cbe2121e8486cba829c4f4c11562b05712056ea920a29415ea0ea73a4c2849b213820560a7b0e579b91ec12851f4956a62929ec0a556e45a8930a12719c876364f7040ac15e4395f674c53c852ab726c96a5cb2816498510b2209493c842528af640ac11f885eebb28a932456302bedd9304a30ebb2748ac94cfd900ad56294566ef69d27158863a5c1158b96e9d22bed9d8d9056ab364))
(br 85
(pk 9 17 0x13115c8bcb2ae9c25d194e53d8efc6d452df442de5c660fd4258b54911f4dc69a1c69aed8494b2962b8a5a5a6812485e53dc6d04eafa10bed268b53d92c09d5134463be981603dbd5243aecb5526d40b118a91d84d3d82592e98d96a9ec3d89aea73c88ac2985fcd26142c62225d88118512562729ec66109c68512754976372c798160ce1421c04356b856c95a2ec2c00c2b645d085f4961166cba1d3fb91729ec5642f06d1c2856a492c0d388e14250b49086c6291b322091483415aab060a1fc881360a7b0d19490a49ea7284d2312444f3212a4a92125860e86530b02602f0a710aa6cb5bbe5906fa2c59c3e711b2139c4852105c0ac9b55023852129025ea6c9480644422b04d8560a551fbd194889ca130887624889538a307430996619aa45601785388569443cdf14b59c89d3007091fa520d05c59a49aaa93650a420b815936330afc88f7ca2b01285e0da3f9ea90a7cc16e42c589043431580bf4c62c4811c2849aab485a49e9ca3b3d021d194b94293144da94560a8949367c44e82b7151016444ec88fdc284884a4c50569d29b1827f0764a1073c290f494852056ab713649da1304976c8f5c88f7420492c6a3661fc285654e142b2142b037223d81fc88f6488f67e88cc74b0a15aa93a26c9f3a4e915a883e214d9c28561ed22d185618fa644123aeaa48a4d991136a19d14b439d05f821434355075d90ad82748ad820ad0a5500457b2426cfa46cc882563305544d823d92918cb313615d28d989056c11ec)
(pk 6 9 0x2622be54d5178c8848f884934396160e9fa234d51c286885e505660cc70baa3a42b0560d21487940ae97947128c88a15290bca43da7a9e80ae9794e57114a9172908)))))

set_option maxHeartbeats 0 in
private theorem piece48 : ClosedState 218 (0x2000000000000000000400000101002000000000000000000000000, 0x924004fe680000000000000000000000000) :=
(br 131
(pk 9 15 0x484a73426545a268898c54be86d110c822731f47d7115d4cec440496874a6e30011b406a7e20a6e33c73442d4c44398db191238566b6c6688b8ea438c746ce48cd0995717498c2b03a2d71248a92589a925ae20bc1a8960e62352c9490332ae581495094d85626d1a24863e184ca8c8325488992da032a21474ca84b8cc91244904ca9524b1d3a36d951342b1b65424ec8132a548884191a11eb6acae8fb151a815a686618ce41cb68da68965f47dbe8a99115e684f8896f60e51b3507a6a150d92c71bc87192ce60d8ad8722331b6cb611304eb3ebab0229cc2412ccd196d92d298b09694220e626cba98892c0db0169b1b0108d80913366271b1902c4d710e47452f08db39318b965bec0e45542269e91a089286c4dc63206c118acdb036388adf654c7de680214e68e90b4a8d9cc2698ce41cc7d8ac91a28745a508561b7ac546684a325b1596b13629424349456dbcd336428c79adb36436f4415911274553122e22b42923cd05668c2a69c873e2469cc6698d65b65ae23c638928db008b2db1186d863712e7234d1c812aceac7145ca8491f6a6b24588b334d9b9d12e7e2db689e821535c47a725981a38da81a59390631b636441af2066442254c7442a6c89cbc87a088343a46ce7c41cf8e2cc591b220d09b721cc720bd10)
(br 123
(br 145
(pk 8 14 0x1cdb52596b8cb22085f176d23b4dcb238c3ac9ac8893ece9b4934b4026db126985bc4b4169c626dd5f670833aceea9a8934809455a6a5c4ea246a470f0d042aca552e2410047180a2b53222b08217c560acdd3daa51b38646591a86a20bec24ec96a6dab8409ed420897b5708ea26daba8411688a9b59dd6915c1a6a439b68445aaceeb4aa6348e63480adad20ace6d20daea0ae7752731265488c1c5b6d475c6230230549474052ac29099560576a159d964a9098b539919660e56523074ea1cacda88c25151a469b51d89ba97186d2529039da93752368944470ed47626cda130a809a2422348adb21ccd49786d91e203ce1b68a8f1098)
(pk 9 14 0x6d50567378672ea007752962f8a41b072d24a6595325449c32531824b4963a9c485434b687525cd1cacdc70a07939116e3490497d929e614129ec791c645226a79a5ab2269430b8b1b6138716d391188a5a16ac81cc2a962a1b48d6d712d0e88a6c9cc590e407854d1b5c446228258536b8d2c196dab20dae2b2458cd5914a139ab2e238dd58b78845158730a158694542f3564ea10ae34d0156915a2966167a8eb0a139241cc2875851107222a4fa7532a6da220fb1c4e4f34938c1590ac9e6e6c04686251735b26c82b52c954cea137528aeae3246a37ac1c809b88ac918aea4cd335c7521ea2b36c4b8a2c1d455c4846e2163439a82eae31a8071b7eb112125a2a476e592c364e713520c67264ae87220e498dc216e0191213a6ac85982a725984985e122ccd692d250d4168d4b26696ac928147112d6d93098891c7524af32a7e26592c3ec262c86a820af3029691cba95905d9122148d504548e839255915850ac458eae3896d2902706d8929f50159c604dd4da05613a50546d15448d125cd1535dd852ea3843241758906d7115558753989209e22a14e7182a0ace5a564395c204f84538975294ea44853415282a0ad0c2fac86336a49639724f5e6f255204b9b52ebc304c15b88350e45752691b4ea0159b5233eb0451c9c342830ab206553336a494693507214d53423b17f74097346d8))
(br 137
(pk 8 13 0x4962735b4d4862279012b21d042db3516a4b8878cc6122d7107ac6c63f19c82c84b88369ea6889674566f5021ac96c298c0efc60d8f5110fba9968e39042d0e5c55446164460891a133cc42ac9cdc4319cb24109e8e3091b27adb31849c97108da4e4c086973425c4494df18248e61438f4c56b254f56469cc13eb23ab8c24e4d643b059d405e6f93404ac8767b06a3d10697f45971a2c231660ec34e9a48a509cdf51516449854d072b3625308cd59260d27b7a8ad9a42f37a60b3b28502b62d2b21d058e7d4164138b2d23572c38b8d35246a16437532a6216c5253432713a48f7760294da0ac8a692b1112b28aadb265d0a67a29734ead218c04db616e210c97e1075a5226a510a922ab3ab0b29a384e114c)
(br 127
(br 94
(pk 9 16 0xc4b69aeee444295366760b427a674cbd150d19074e9190ba7a0c75322723a0c8121a0b425c59312485c5933d43474cbd0d090ba46e44d557bb594ecd9ad8a901002048e8a9c4798426b632d377a3346ab0f5b186a49623983a44c046a04ee19663adcc5427a5ac83a70cadd4993a9f5073269226aa90846a5cdb72209150731d1226a2a64457bb25a6873269a83192e375b0b18eb137104dea0193b7155854f51e87bea268a8cee20196dd2845c3258a50e535536d805a6fabf4898d2718423bd3b1750092d7104bb188e1d93b71226220b62202364633d44474a4588ec6c55134d818c2402437a4c638c54151db12c40eb8c1385afb0e31189874b1791d032588821a32ba7a0494a7b7a80adb2182a718e349174572c8211935015d5c66a1b67a0d5c23ad2854a58429aea03f548cf5131660b37c3c4cf3512c350e63f9aec80104e78c7f353d0961e8f604e27c158498d630d7760c9133180e46a98a8d1968492429691e300b8c46dc6a6f3350f50a4f198c07a36fd36059e82d13668ca416a9bcc168481fce40580a4c136590593b2a6ab012632d7164c162904c1483a5b2a364d4b1a6e5a297094a590b4e1cefc474d18ac9b113d1a6c2b02c21c447b2d009f469b0ad532d1731a85254f466a78a3e5a19ee92586a18cf1e8c166a4989b0acf13c4566d216528498cb5c4348b327622f435622e7ea2a2c7628b2d042fc524d1b8bd45607b488066313456244d7769b3b1b22e9622b3184de81c9480b3d4d113034140559164)
(br 82
(pk 9 14 0x9ec48a8e90c9abad989179218b26a5e81af20d416f279969f349841f13d4442e868cb8c4d016b11c7634d29f504d1d1f61488841190991175e44d3c9226a9a19b2415bde138c095d174091e434095928c10849a90f24591745a21f086926f4e8c7423415694d91355ea4c588eb6459087227215ec8ea93015132c4559c8570b2440cc8b95e4c9af44d468487613444a4b11d043b1e1044d42ac44110e624a565543443f5711730864d5d17411755503b626b81684acbcc034861a4a44446e22c8b2e20ed89620496856499ca43082b2e30346426f4e8dc4074f32d037007462435c63af884c2a4ec15105d644f6064190c7c30d89718c8c9410a936048e22a2936623c91119216f92431923d9d21a23e13c4df0e8e291a569b0890df1082ea2f7c3890d718c82086e480688e2489bd10406c48c882339226f9410a6c23624b43a9485a52130)
(pk 9 14 0x22b3d4d690905d1ec8591272216d222306a12421dc4986691024b41cea4456b9139069218896456c44ec55ecec7f306a1e30bf99a44191073520ccd2a90e4c6134a1beb2c842712c8b25a421522232528d30b58c1cea6942404d8d64d986909008137bd99d2799537b7ac29c712139ca9675644c44348c608b4813520342574436910b953c926025a48588fc654eda68364e6ea426a17b89f3497164cf41c8029a2a535a48f80b150e4e52e9e891a9a100a69ca7222626021a4f4860b22a38c24c7521a912f2138223501b1b11ba9a13886a924200992d20c713a91925d083482c8d891502450867a939224f4693d026baaada44668913c9f9c2c42077e4b4b44227931b712487b520f48df8f25c4248319cd4dcdb623033ba88fc4e1842321ca5d1a6f425d48c98dca9738982ea47e8167ce17a207352ea2e6d221534e7d747631da91e6b20b63a7a3cc799ab9400ec6d20f873a5039f6c7a5ba56042b3d31254ec41e8889b18ee21662427e908274c48e30979044f232484745995bc9a83a42de4d4ba074e985bc926941e4d400cf4253610bd449090ab129238f890804cac1d23672b312ab398e875e18c908654d44d8c7918f51189076c412505121aaa0f6009ec2242ea16442509d72400e25924254908399cc4d8c764b01ec69e4a13c727a694344d868ec5883459e19a9c678c6a1082439893181cf0dc7c90c93d4dae8490088d9cac9090513ea085d41a126d6426a326426a0423ab486dad2402c466f8031cfd4919c2210e77339a903390d4dea7a87ac9f9831d4c07130e401c4c39113319e90b8c35bb0c96220aa7d40f43d918)))
(pk 7 10 0x74427139a92ea1b434e2331385812469e1a50a8a509cd754911a248db1a291d01549d9751d5c70b029750566d1d8340ca0853410a409f0d4e6d0835218be0554a0cd4e688c4c8982b18c6598c07c29d4888ace40a9c810e6ba82b2a69a0178734567a2a02b69594d02a1ea0829d4e688866908ac240e68a1e90bc2b26a82750862cd05e404486722c41911469cccd1cccd498)))))

set_option maxHeartbeats 0 in
private theorem piece49 : ClosedState 218 (0x2000000000000000000400000101000000000000000000000000000, 0x924004fe682000000000000000000000000) :=
(br 121
(br 140
(pk 8 13 0x17525cd958935014491d350fa36ca9a9cafa004560a7b1aa929b4a015a4828d5494da508401734f62a350f4232138c151b42b7d14dab1a706118923ee6a48da8a0ade403415b612da7a668d2fa49094771a194fa0aee8461288c6bdba128c9e83b7d119163a368e378e9452a2df43e8ee68918d0fa8b6d8f3d336c1973414f655b6468480192947ba0a22a128646d9551fde900a72a88abf6c4eb0511507adb8d4a91331cac082912a030071b5cc690f776db1a0b620a415c682892d24ab48cd29195891a4a129446d98e360400df3226635d0a228b6c68ed88d405395146a0568b1af1244dd095b465220ac64cd04b6a7b7a8ad1b032299a8ad0a5100b146351466a30130a03f01c2851e685601ccc6680a7d458)
(br 85
(br 135
(pk 9 14 0x2cadb1a0b2d876541c8a964c5baf733d32421c1acad4cab38809e502b792afa8e866ee9691b05226631aa929555049159ea28d4f6212d5742d9233dbc44645a28f5d18a5fae8c94ed845235176466edf1033397645d150728bb272ec90c2e8a8059ab94f4b503d46128e585214718d15851d2260b369ea6800eda36aac02c86351d6d1ab449c65aac87638cd47282c061445350722a2548a0b07b1ab2da2b1371873f8c0565ad936514cd2d22652d15c6d58d46d1df5b105421845d58ec718d56a0ed293421b6c4c395b514d9254d456730430d4561651635f516afc4824ed4741d87d6d62c66c68adeb68ba3a225b445968952551a22c685e2a2bd51ab07fb2a58fa19f9be223153860a0da0a6cf888c0c68b551d02a058761ccda728acd4390566b5319a468e8af8cb5086e79ec254d457e20)
(pk 9 15 0x49484f5352456d95d1d5132d92323427644396214e68482ae356654b5bcc6d0a52a10ec455c2708d52476c570b355b71a7ce26336266492202a486be80b5905666c6f89de60dc4148022b162e22a297187549668118ad2694e7ab0220d194856cba9c935aa1c893ab650ca22c4594a51dd521849164711554d561679b12045230563644d734588eb6c4c1678c161b61a44cc6e21c4090d16459498ede975b403b090d0e272b3425949aea7a44ec43187d58c4c72155b474e46ab2808c56930b0d3196d344696a1ecd56a2ec37645891a7a8592a6a7290b629a921a0e21a36644131b18f542cba8e424e0dd5c46da260b68c16c35c4269c646b6c633d090e24a9942444b69ec6d88cd8d0e6540d336478409318d97591234498d2687b1a009621315a48ea6db345d0d02fd456c07cd034561c405597d0f61cfd4574b0b21a458261176a0d7d01b0a42b5405217d590d0a80249854295901e584580a482c916d5ba9b2068a94bab8c246e9946559124b6295b641d9459d91162c916fa044559516360caeaab049668a809b2888aa482343c56cddd27ca419a10a2d259a042b2069c39ab3ba6588e348d1d4b10e56456d91180d0fa2b2159dd004cdd2a2cb36a165b6ea11670c541a1d735244690a4c0d58ac8396de9658cddd119088d9ba16d4d1459052b24202b1044e41188b165e6d44336457da1ca34d58d1b22b212345abea4bc96596d9117b211527dbd9dd0560e90c5ef0c76343511a3be3052ea3363624dba9ac823052ea2303915b65d4384f43d8))
(br 135
(br 99
(pk 8 13 0x115a6f2c8e14a583a7b60ec79a013501b8d40dc5188b267b1931d9e8e37d0084ece68b2aa31032a10e8c6a337d4d7460470b1da72c2d2c0ec6d88a801153d8398eb13c7a3987a3990b1ae3e54d177263572a518e8955c87401a6c8f8643f89a816ee3350590e42443ccc137958f3503a1cf89a8ba3377576167a9c644ee6aa3a6a9e48daaa2daa3a16278e36ca6a8063288c059a8d58db91d0c7e3c1b36ed983953363a30671873b9219198b191c8cb711d0e323113b99299612996006ca42b90640b1d09a6cc6f29eee88b4d85885b8897dd09564c768bda1021cce5747964b2a8c0e774630)
(pk 9 16 0x18d6515758ad8f226e31ca5b6db1e1815b751304fb587ebadb66679d2c0ad1431ec8b1f5458b564e305971a54879208b950abab1d16ec82820e3b6216bcce51c66a70ae5c30b76438b69e96cd4b9a4c7574224051502d0252cd655ca9d83a2a058430c86a3a9a0086f086191dee521454f666e324f9416dc6395c69104b6ae5154b918fc67bb29a8935438cf4b411b2d643562b4a19a7a11ead141cfd6364f43d16515f6f62424e46242b920749164ccd151db178d672e87184b6a3a9501636de9c889dced40b2c41e96c4896544a90c1db12ce3b150ba2a1d67192a48d1554f671be9c3053e8d41d88c7edcf65b4159b6d63c5b5b200c732e6931d14678856931b4cd151df1d2c15c88913ac25b51d016459ab118482b074151d6d4d056854d810e53ac0412b68eb943d94aa58e8da368ea6fadcc10c2782c02b944515fe86642ae7b2120130a429caca2ada121d3cc040ac8bba3f5b465e4090067903f096d0746d0910c38b6a69e9925abd9a809392a8f21ce14854d0483d6d3dc8dda9a1146a4292a6801950aa2b3f4da4a84b2feb6b5406b986d71050199182c16e692da8da36d2c2aab6449a804da64b6b2fe90c111c4d46448d546c9cd1b3540619651330d734dae34b55016a60c8398acf4ca103fa736589a2c002da06597f445376013288acb9a226a0a954d96d05c900be31b0c6e23749d87a6acb6d6685600aa624c060438c597d24c71cd2f5e22a117d74c046a0566a334cd896d0))
(br 120
(pk 8 13 0x1256d9535550b5c4469e8ed88a8162ca6eac0b5cb1c4d473cd2c41dcd21d88ab83014aa9c866c6b6c24c63992244ee6b25abd1c43d3067ab171049351d751ab6a5d12a6a092db53d01a9b31a7a6359950e8a81c47455b68996a1cc00baaa8e83ca544931868096a46cdb39fcd7412a7a390f4745a1c813cd4975553911b190c6bd23565b6c40c92aeb5b06d956ca29c4713a8e8723a36635c492b23baa01935524e772e236ce634717908d1d046ac8ea2dba16b9638bac1ce68)
(br 145
(pk 9 13 0x14d49055d0d252c8eb810a8351d0a4251588e379401e51ea3bb10cd1d351aa3a931ecea2ec2246c4cf420475f45d9a896e305923494567acd3290a7a321b4f476c595c41500571898b16511644cc79b833d0f4d9011e8cda9b8a94f1e0c337067a050f40a6a82a0b133d013158c913712c82a8eb28fa5a020a0125aca102ca1d026cb623a0e525334b494c61206a2a8f6027a05d5064b6aab291654018d169d49509634f4246525405d4d40225216de22bc691a22be801c29ee2d4a354f49323b978c073d549752dae8b944ee6254d949e512a4ae29304698f55247a7689446063d549094d98db66dd3a8058d6d9d96831eab6fb63343ab6b36e652490c6922509439eaa4a4c354c692033ca958100b49ec9245216928cd0464b0b1a7a711d0d98d31873234c6db9d8e436cf400c739519081858dd58cd8daeeca0c6db0327101013cd7515226653547d2c4963594b4149698c24b29c204d273626054ab9a6d652e40f495c636e632254e610232a58536e46125da33636ea0992be21b40358c)
(pk 8 13 0x1c9156d8d093de5122498ec22aa8e9e3b293394653941594251900242a4c0b8c68b2234f53502b50f6364e64d46dba8a1d524e6229132905319e86e23649122490291b1e90b6b1a927a124255d56ce22ea49ea6b8c068ad924d939dc9720a354c693331481495658d0c85ca49cc3a9cd26e68a090490067a1ccf4e210a4a93ab621027a9aed0191a73023498d998124b9d9248284c0c79a0adb652ec68751509893aa5b718034b125710d0a9ebe3651941b7033337c1aa0aea0292248db7139c389cc94046ea710d2c8725884ce31a1c495032a0738d23416260e8cd6d82895c48111c68683d8d0751d2504b63eb1a1d0730263d365b7e23d0f43b8311adb3d2492800c3a9252254))))))
(br 85
(br 117
(pk 7 12 0xd48ad9484dd9e90f846bda3b0bd86a1e9a96c669a8cd1d059ac6cea58c6815b18d1c6351c7620d637bb1d43d79a6843ed00b1b1b2ea6a9a0a82c631e83d3190c6d943623a1a95335594544200bac6c5b03ae29a5b11b11bb10a9a8ab050db3916ec42a0b00b2265b12acae13511aca35cd6df1894ec0ade25085aa10567a435d49ac40b2f62ac24f32e9db858056519a5aa2328)
(br 101
(pk 7 11 0x4852457b26a168ec6c9aa68ba7a05326c6931261365bda76851498d5e60105808b2805d7a6e30d43a65a9ecf534da24c6c7a9e924570b0730f47309ce980b3d6d79219560f69a2190bed088a21aa4a88441cdb594f515d284474c2ca21b47b492160892d1605146da23b5bcc5b1941edea1ecdaf22d6fa0a6d42c493da161e8a37d17ce4050f63e9c8)
(br 145
(pk 9 14 0x524565a9a6a221ef68874bc1cdc7b68d8ed8435d5d85b351db09fa4cd6a9cc47cc6f111d63039fa8c1a688cf4f5096ca10c77da0e616c160aa53a7c2719d24b469cc4d76c118685db19e846bf8f986a9b6315246ec5d5c6e2a91a8a9b8c08f55c5da6ce48d48986a2205831ea90cb5830976c70ba89674ed4e305aa436577844d33414b4262c5c65a1db42720958c1ef0837e98750517389f68490cd94d2c4d9715acd5714d27dd3a985ad94240d19a36f6574f46ab890cd1daf243a194e3334d571b57a96bd196c2f26c38cd590f598cd1fc0a2e9f375d9715acd4ba355c56b2df4c4a8b6e319a9a338741be6a8e96ce600cc9469cfb6194cd1d1aa9b4a4d9832588673104ede8c6c8b4e30a4f6555609027341679ac8289cbb42db8dd438ccd0575d94a9e38da34588dfaae22c8b21be11364e4e665802ea254e5b4e60aada8d872017d0cb1a6ae58482d81a0a3b38c1d1c4e4c7236ea3a8ea022371f4c02872234d8098)
(pk 9 13 0x1b5493d9a90cb4ed87a234d10ca31041dd5013da43cdba67b9e8741fc74134f409fc40303b0a71d513b85d558c15b54c68d859217ebda2b1c4560ac46167b637830560afa66ae0e36f982688c45d4791667a351d4edb8bee1586fb3409fb42b047dad5104ed158e22b052db9a43411e8aa3baa074551d0d6a86a11b28950e83e12c098de6d88d4742a8ee0c0c79a3ae699ad92179bea3aea89c6c164f44aea85dac9e8466a8f4cd1d254659509597106ba3111182cb84044a416db9a1dc98f585497187578ec42c9d52458b688d54512a90b71ba88c4d8e59a2c817c1552124f63b059e84612c599a88c26e119eb63b1850ac42cb6c4c1b28d4589a85911d886802dd4b10d2d66a06952fa7b7aaec2d85894b69c8e99a04a6d5b2179ad504be13b7c22301aa92d693db5d5d8052d87323415b4e10a31d8))))
(br 94
(pk 9 13 0x323537b3d011cc0509c6d3438aed882a2b2462c4743752a69d416c68ba636c839d2df4020acdb712271b11b5cf54109e8080b3b714d063824b18d0e8b4158fb2d9e808d4359dc6804898d913d1c6c2c474750966afaa171073f58cd8e83b1a7d1eb45c7416b1004caba07d8816f2582c641d8082d82c048d3361d004cb1d12c655db100b12c45cff018d8c632ec4341e8d4b1898e8346d96b2585417c2582c3b0b60b013d08611b126ada1682ec4024b486c4a509d880ad96941348456e244c0a0f2a26a2b5182d0acf4448e9a854dd9a8f566ba0a307413224d412cb621680228a94c60ae2056ca12a5212437b7520a0458ad4515d2158aadea06589b109c9ba46d4ac115aacbd459106d496092985d28cf5589126a2dc99c6e76a1332e86809213516c6f8a16175ab6a2d5c4b1a5e114abb1a0a2bb6a1a80a12c46a60435124b485120e9099345908892c449897101c8d812e34a3a63042353b44d3d9c4417aface30)
(pk 9 14 0x16de5c93d7919999745b156823ed04b30b61ecd57a324d2d83191afd19484741591791220a004c6ea0508cbdf0c461b331d47402d137f544f6343a746426a011d0a23d2f6a221118c83d084d51a3a1447a5ed44423d146a23d084d4513d0e87a209ebc86c8d0c80aca0e88c35f46554c0d0a8f21a0f634211189565892588ac455b10932cb53187db8fd36205e74d8817d4c05eea24417c43532d732d4327d8527312aa25888ba208a25546872351684c48c68adb26aca02b515d0f4c90a49623120ec4aaea804b2364457525b0509604d282818f64e7131d91f71112a90741fd51c86ad48e80cb603e23073588ca137b05cdb6737e87439ea9fa3a769ab527319209c4c72909cc568571f6874ed0633dd9014231d7683a9aa917bf115a14ed0cc15a14f515a1416a21d20b5d98d44bdf88aca906415a14638985dd4904a97d00b3d2a49565b189d53180915f885a8adaae210412fb5afb60936a73159fa7d9e87406ae9cc8431908c9d52104210968ad74318e640ae82b3848518f5724f49d816a49cc56d53f61604ed9982b0c7120921166788ac0944974d5318480eae8bb2490bca7b318427371809763206404510c6e301e18880f45d8680ba912a9263b15a9fb339191b0ccb10e666398b535656d687d4a49929212576ba409084232a8c1cc84488084b4909b8df29092acb53622d60c69bca7a11875d4396267a4cc269cdca0c7cb220a3d0149191bf6269a08d9cf95523a073898))))

set_option maxHeartbeats 0 in
private theorem piece50 : ClosedState 218 (0x2000000000000000000000002101000000000000000000000000000, 0x4924004fe680000000000000000000000000) :=
(br 154
(br 94
(br 140
(pk 8 10 0x49664f7e2f203c7b9a82dd87051e44d1b7c5c75b7b090e90582a44e0c1679b8c0f706121c4e404fa8282c74e0e940b01471829b60a82885fa9c5e20a537d4443d802ab8d9e8218487a14c26560af5003dea24e0fd442e9298793d814299a8026a268280135ad7994dc2012650a612cabdd683500f3d812352100a927b7888c84539c3991e47185a6af6ad277823d7460a44477ab3a60abea69082469314530ca8a7b79111ea11b8c089b7620540456b288a48e199110c529f55d00709cf6da0da22713c4997d708da4cbcb8d340a4)
(pk 9 13 0x105ad4985ec866649599012ca4dd197317633833b3067335043cec2c92b9908c5474134654511118c9ea0c812323684c0119306230b425991909bddad560da133cc362166a01950110a8023214c246ae23064213a522a9a7a1fc2c1ec1306664342ae163981f1101111aae458303514b5076e23d4511412b562119514f6098c822ab023090f425992d0fb32d36a06911b298c450f38c0a5345484088fb6a2a1a07e25c0ada88452b88aad4b509c8cfa0261092a68fa1a149329a2224e770b2e6134a49d8270853524d5545d01003827b06b1b09293950524a15010711501f07066a94b2d4b5157d124fa0a813e199a501c0706e3056855a5220a5a4462a1ce4e82694230d49589ad9afa871350d203220940674ad108897156cd45296a935b32c188d4a1a6669452e0c14b4a68e873320ecc89d250247d9969a527469094aa14ce871c5299d2104670cc82a9299358582d49666944dad5971860e94855b2a3569d2b47d2111bc65280ed2b21b612055a4170495971c2c1e4ad49384533a376d6b446869208c3488c4427447b6528a0a514384467a8))
(br 70
(pk 8 12 0x3330a4a834a71719c808d6a4ac85ad2966b5c602905126d56694090150422ad31454440d715045aac8d90549693d04ae219ad0b949ad0e24b6ab27ac910c49044c524815bea0e280495b40142501416da5805314d504150c87a6b22498219e47901190864ec9db92909c4a94017040260dc4940a44969852511f52d4150942c155a3d0d93d05215d024b50860a71b50bbdc9720ac14b642ba1e6e54b3d881dc9433d494250156400dcd68c80a8221505c64a0440a6c8280a42bbab0827b0824bea6a0d979b9ad1640acd4ad717a8e5b9c5296d5521065f515aca32aa589c2023213ada3b0daaa1045602c5350945ac298ae30a056020a7667414f5a4242e58a3c828d20a02014558910808281eee4440414015c48)
(br 82
(pk 8 14 0x1d90525997115064f472909c4549d0ca2a8a020b9ad655d85ab892cc848bb9d0ca315c4a6748a32ce82a6ef0c4852708e35a35456d2bb2b6545cca94cbb12abb411283d949282ae57335a024a27455720998a00cedcaa92a0aeb4b9552b429a2d68cb2ae59d27420b88424ac511172099c4d9dc88d6b14a40574b216f75a214c95a21128131e9c415942e665049565ad384e55510a9399ad128ad0263d38b4895f4ccdcc4ab4050a772aa0ad0a8244802ab725265950ad950641415912522088494aac513312ad2527429dc85685e531401b9ad1040a71226544126706822b7ccfa79224c5dcc4833ee62442e24199059214ee6257a0ad0a82028afc4948aabd9d183411591268e24a4555e8a8ac2e4)
(pk 9 14 0x9cf66e526b665c4f1acb540586595ad5280290a4ea82eb5db0d21a0a674043d5a4597105a4c4c42924f2950476a110a943a5ab61c612e293aa13acb8319292248b5857959024712559118058fa42315c48454ab299d070eec4ca823a187a8845238f0c88ab291fa6a8ad26b4144612aca330ca24d284c1456e48084adcb2d68852511825710a59d19c141604db62fc945cad6644ae641583394144cdcc2660868e503c14056d233ccb064a0c6a1833a49944931825210ab15ce828d3324a1280835b913b72ca99014543b07a4ee0f043c76664941725c4091c727a4b260d283e82e4849adb902e481b01724554a3229862a2c49a4648335b722b7760041724b493190aa62eec4a281d2e47a08d764ae23e8280bd15f45259245a34914812b88147db50a55a0ada766abb92093282fa2508260e0ec616f165d80100626564a330ba56b2e5682b90f3c20e90a44929f4ad79c10c1a5992524daac80a1a47b10455928a4144ce487b26764967452ce8565c9e3d9255d8fa6a81f6afa3064a7a9d5687aad0961481b29f4293e8d97d35547ad1e85bc0cf4b9206aa0679d2b4))))
(br 148
(br 146
(pk 7 10 0x1c551d98dc19e873f19e8329231a2a2b02a2b02b2d8d0f47090acdaca19e8159129394db322256637d6d200b91041650a97228b2ecb6aee541ce34f22d43dd98dc1ac81582b915a849159cc48c565355846ec9225abeec90a27d411b483ded15aca2e4)
(pk 9 15 0xdce2a8fad8c0c6a567614b650d7549a328828191d8bacf5c6ae8759b362082cbeb4b10210b2865ad6d9501bf6121ab76728cac46a80ed439dab88b54d01ee2073268a28b4dc9c6863d9003c93c6552c7d76419918a5fa87359064415899624d68adaa031920964398035919e905c064360a3ab1ae29587300c15a6c0840a0a24568d1cd8b2461332024645d19045519180c32da16634299035b3259018a591cc8c80345845817eb5d1eb105aa031b4ad1c47635450202ca20ccc9b6b4a20165140885c54125994d1599208fa49d049c3329a9d0322bf49d22a4882a10c688f8565da2c89534340f565c24d0324a7082bc3225246902532453203811f0b4c68d48d4ca54205c634854a13333ac904605674920e9325b5b2a5284ceb2413416f21e86d95ad12a32235586c8427b1a95034e13da58d4ca5429424f4a68a1242d5c4948476738ea681b7f71a2b423384f4f203523494519012a0926b7d41e94a6564351c6861b2e2db81898d996d3064c8e72a27484a59918b129d1296a431a14b03333a8a1dc9039ce8e81f1a16c44cc7631a9523418c9d1463674652d45111cea261eb6c6879207d62b1a44c62b289635b6640a784e10dbb545816d990c9902431a14c8d1578a7326ceb48b48d0561ea8c682b102b50574a8292408838a6a9a22991b664bb1e86623665e312902e5097772a10c518d09b8b1b325126476c692b3599236641c53667048d1db5039b6d143b032a003e0e549408a2916983018))
(br 160
(br 94
(pk 8 13 0x1dd514955459b37be21e464b23891a2ab322489ab557148c9105b48d96901faab4a763a0e9ea912464a889a86a2188acbb22accf0f4042b525056ab22c8c865951145022f21e46654315a595c31a5a1f4844eecca445141591132914683788a2948089482902622d287ac92c32964070b20dc5859150d2425914a0adb7101cb56571914590922bd1dacb602660b2a889a4997a096500b8cf68693a10b49dab222b4b29f465468d5b4a8b2828ac8ad3a2d594fa2b0098886a29234507de25ad9412e5aac8346491a28df8924870f6acc68e9691581c6d5b703531f49d11307c600eb2205b603f0801cd9206460db52d47d452c8558ac17b6a268c34ca220c802ce84da315009b293e9d858199d0b4519d44e3618b1bc2124)
(br 88
(pk 7 10 0x18541c5a5eaca9db7b491335d64c886093faa4d1e3c3e91c307c9f4cce94d1ca9a036964a05491d2468c97b12864051949a5d5c8eb42975a7482b8bca154218d91bc45a86a485349288922494aa2b291a4a6fcc124b549a1a343d8d0420d37544c7d276851197089481211bb8a42288)
(pk 9 14 0x9ce15c6349604f421558b20ae2c88a27a408146dc0cea946afb7954428a68514d05f220332a4b7b5920472a282d2501e0654408db2889b53251e415991a54479017146454068a9237694a1a4a1ea8b4d2c40923289baa2637696a6d8a27a4a1531464409bbb2a3e33d8d4a8ab22c86b248c85b8ac86cd2f3d09c0390c22c279181e80e93c4584e02f21ca7c8a46dda4827d64317876697d4c218661602f8d02242ca0fa67f6892d21e8924eaadc4a50994716710c6720a322b5a516b5aa5045a4528ac1707b68a69123450bc49145140fcf569e10889436d65e30e6d44eb8eaec81433c9606545a108db089a4146ca6467250070b40982c8d8236c342fce76732073db246649820b0b493547121f18b25a8636db88e36baa0d95582fa826744e90a8b145118ab5258d9d0e42424842b8c692c0a4d730ece3084f5b22cdab8c04da8936a057c702038a3932e801e067459b50ab3d44cc701fd0c57811ab364c71ab8149144f513e5049812c8abe2708f49925812ca4c09205549224ac8694985929e8a2a3788353944981ad2507e3207459049e5447287b4aa2b5490a31a315066493d3aa00a24a08146635ab2d42434296d5c6b31a00092854644cd28a51582a49ee96013658d364b54913a0ae23892ec8073db945a9b273db42c306641413128f269053880ac151a4eb8c6c2cf58a00a65236718d014)))
(br 166
(br 94
(pk 8 14 0x7754455261695fa88d356e2930b234049528631c0a5a03f01a49ebc24906522d214cf5d1c2c38c2c02ce9e8ac68a515221b66914b2c00d76524afb5741a5da349080d262d3c6b22c63415c5650ad65490192a248329231504a574544c9b49d10813a569f501971490a505c171f127c0bc0816306827a950169a082cbe206497d582e02e147d5940182e4612305ec84eccef44a1b66371d50e24cd94e232c2d04105b64acb5a0696e9256a48e12b594713d456c125c1889b28a24cd4f9d60928257111249027c22bf5097651a421b1298c14cc4c38c0e082d2534ed13a31c4fd5b2ab86d8ad0ab15e29acca54942509d712509471206762489224)
(pk 9 13 0x80ee7552414864652c8c410c994858d06eb70462c29351547634ad0f6a52559554c54089d89391a535b3c1651c85e82f8aad2661b62434b28a156b5941a1b682bb33026a4c8e970564318a2195888205e9462933c94102f5a62c4941bd0d14b5a320d9a0a4b15440ca4d2d6824e9449126b5572084282a4a0d2f05330334a1b41d230f424919ea6ea343d19e546842031a18a2b1be29a5ec8c14f2848c41c5bd5d01f6b191461d0a22a709ec19a19a80694666d50a3ea929b4a52d2e664cc0a94a93239994b13ac920694841a1ba0a7b2b36c68bb31451e531506d7137a002c8c32058b989719981998ed88020cf3a720958101a52aa40ccf2c165146481190322aa8eadc7942b5965404e5206541084d94520d2a3ab4d8d1d0bb2ad5a26b88654d2eeb4fdd68e13960d6836fc6b76664419908213324c8bd0995acb2a320c8e302e1082e21095b32375462657d5226a2340764b4798e2c502bcb8a022988d011ab71d90c94300acb3a7a0a8fb3a7bda11a2a7ac50c5417d9d3d0ca299d89003ab1c22ad3321b644be86404cca42a0e292cc8a8349d1acad3427c1d05697324e87aa8e29285410929a41e8a8d955b892a6f2a89928d2761647cc8ca6499289e8c34a889b1be200a7b5a78871898185bc48a27494314f4d534150d787e26fa660cfb40))
(br 172
(pk 9 13 0x1cddd9d0988b280b0b150541ea8c680a63193066280329c50692101949240109e8c3d7a9e3c1b29446528d0c60e95135108632f694829248d4a5519180c226a22890c06f19db014ad492119514440852576294a5053dd5c12932821c432307b9d31825951a3042594ad654906dda8018c8071b6408690923216dec85a94c1560aa2ad190653a08b286674a406db92155b2f8a28a491a56113163445591b2d2bb1230100c8a0a71251c52963ae2434b28aa58ad28e2889451c8a2aa032ec56b2ca91464194dd9d3d5155f69a402aadb31a6516bda08887b404d958a00f14845309c32ca9444ad54223276445945aa20566402316343490aef64ab09c44c89b654456b2ec84c4401b217d544441560a2b0ca2de208822ca191c242d2869083702058d0922c9c98c240fd44469ece801fb448e3473334e887092a2b5087d98a628f68b9d5c115e4cd56491ba42ab1eaa2222120486c4156212e75526066391845296cc655a13fad246329088b2b020cb333155606d6c44a51ba527b8a0143d19468)
(pk 9 19 0xf8f3774840652d224aa8c188b282ad5d0e3434603eaa2050260a650bb49f565824915541cd26b5ea08808a422aab6406d4527d7640a2c822e32205645b234c8914457115a93ea59050054171914a50273aa50536d15511545187f3a4e95a9d2b5249d15c5044a5961d8c514a42e343b52a60b82b9924132c47b025169b5037c8dc1da826719760426daa04b44e9282c8282e13451cc04c098176d80d05259d8926d9a45201b71818d89768a841950520b1a05514ba0692cc924288821a4bea3d8ec0294b0506f3d7acae0c3d451650532571814105459b505c1469fb8949252a52c14098e22a52209c652c14099a371156d85952c130e6e22a718b22cda8e3029129646a8b88159420869c53a5ac4aca6809526b6c5cb134143b830226612d121496a0895810a371514901aa5897491eb65a4b885200ce94982ba56892ba3c873719d1456a9a346033a2218eb401e5a5212c9d0ac39cf60a13524f6ad801ad12d0260a493a2ac56827b1a991291332250d7061459438c690d881b51150a254d34a201422cb3a1031a421084a5ceaa490c8c0dc2a0903ad1155a4692aca136143ff575836b2aa872c5014224ce744594425e82e21525040348541c525f5a5a64288a40da5b547214d626ef6829ea48a194c4ccf521c58d0342ac426e90f69e86ded4cc441c80a1a068ab15e29a909d60965438908373204484b103733127ec21ad004))))))

set_option maxHeartbeats 0 in
private theorem piece51 : ClosedState 218 (0x2000000000000000400000000101000000000000000000000000000, 0x4924024fe680000000000000000000000000) :=
(br 88
(pk 9 14 0x342420b43e994b9427e544df9470e7486191049621913d569305a4e52e648c6f9ea6a7461c6940dd6f1885993184d287434d2873291caa5b1033c16955024c6818d5b10bd3422e9446c17cc9523a156869b8d98230682a1a7582d50bfd505d2406a493a50c0bce8ce60e49aa630919d0541319d72a0109a36d0417064171832092c20e0cc98cd29a016542a73417fa1e8150314a1333837a254e107b9d2905153ab8a3a0d3aa4d46c09a599cd18a16666d56215255054a62924b5599321a2a0e84ddab490cca482564fa12706db0f408fd5f48536f5452cc9ec3248654920248667347354c439684c98f041253208d4fa88f551b8180589c6e8606b8420bd51aaca1a48416927a87b7ad8e642266434649080521e5c169236024b0990d25492548688910e4bcec4a1a644da18680ba2c10a834a7b04a64d549c508d68a900729c599318490369788d94a4913568ba08d29ecf5add52ace71b0a9084da5ad2a49ec6a9ea23108cd0521952d2e87b3212148b252e189b32104f72abd9931899024c7322a07434540235ac995a125312a20fa88cac7b990f41d1ed3236cf609890d0f4b18039ecbf4e94809c1acd683180880a032a1b63380380e0d522c8)
(br 94
(br 97
(pk 9 15 0xb88894cee0ad400d6a48a7fdbcc3846a82254d5a418c376a05341ad60cc5157080a2b227ad68ad09613b52105df47a8f782386b6d68b015254d636c130424b416da801a91506359da969c216da952218e9e296f09520208505c61f81518a2a20ba6b4209ede434740a2a7e2d2093f6b69de0863c10b304f5b00784da8fd16e73c6c09c44b68a86e28c99acecbf01074b7ee37d183174091564c84d474bbe4d35021358d802721643a1eb6f882c24f23ccc18282d75e4098d879ae8d4236048286dac2101c103d6b62203c0585822590e9e20bb69b6128586de9a5be61ce0b3cc4452c7402848a8f2142424b098292a5a0a60bb6c3404e4639805c89a84c091643b490a53dcee08d24882c0ace9eef5820a0263486bf491049523b9104f48910487b290082604c052109cacea946d9d274f5157494852950f5340706276b9bc43d8694304e08d6dacf464cad2984dc606c15e870b798be718093d01b749c6f3012d6096bd3d01a2b8a808a6eb67b54a243464ca4021b087aa4d27ed6d9316a13a52155490b1108435b64e54b3009d2a74555a6db584dbd5ed5a911f5b4840d4)
(br 93
(pk 8 14 0x80b2a084e086b5a06de75a5e81170d6a24a1569226a2d79f08adc115a225a81a1612cf30d429d6c8828139328c35099e60c912ca22488d5044e94f6dc455996131e865098f420da8842129bd828911a96a60df6825212ba95b885d6d0926af385a5668e3609604f4c3585fa87991222e12b5c40a4eb88887a528297b050b4fdb4b8deeb452ab09312d5a56c4443eb4426f8d474b86b47a2f75a224492c9d0555821710cb21712d24cd4960d4ad9aa4822e7fb8d6a240fee24b0e238d6a2422eafda846b438d6a24ad95aba259125688a4c2cd42d524961044212d950449b50ab2941108ed8ae420884241f5051243eeb4456a4488882129d7893b4b221496a050d15a22b52259441f51162f4c2bbac0f64ead4)
(pk 9 14 0x94b4a690f8c7f056c9a3053d02660c24fd07f0924822798220900487f6ba6ccf4c1ae8bf0247ec444212e3d30920ede82109059a88d88811b12f40b1d048c52d413575a683a0e8429a014ea2654aebd40fdc47583b53ea22415d04101bd08816ba13401710826a0935a02230bbd9a89580a3220c484dd571d185d259e682208630d8c1fec475441d52e92cf300ae2191c4961307d96ac84cbdad45d059e69b9a8084d426d51ea222c84844093c6124bbd80b217ea1110b2d024694d05210d1a8827b06af321d18117a83b526c8024b76c8414111fb25daaa42188ad40a76c5744822b50976aa9086420ab11db15d129d9ea62969a80c4ea46a974399080a890962275f2d522a4826a096227b0848220884a991053d018de0c840349db880b5534531ea5ec8714109427a09822e21b1a9fa7084ef6530045302a5688c2d46e31905b0d821014649783162420edc4a67a8415e8c87dc5210d009d30bbd03434908093414fda3618bea1a0189814448118928694241613bd82cd3b4304c4e8ec70b6d697b9d1744b054)))
(br 82
(pk 9 14 0xa6c86640787820d4121a394d654050e88911990d852900b14fa829254a7f6cb00af2b48156a0465556ca148520690e64e426cc9c815c0d9b283327a630921c8be8bd2f6447e8cf860fb064300fc8983b585d7d0d23335175e45ef8623923a58337c60c89010e99202c10e833e19c804fd216ba60c956589ad1a9935b7b68c0cc23a9c2c00794c191074a7141aaac461caf27b835d7d0c9012eb287171ae839274f5f4226a32474a4148330a5a4f44412e26160d57600bca1a424ad6b88c800865e44c9ed68684e084d464dec167989a78e088c34431c40a95ae2ab192711c6d4a67486b2132b3350482295023c35a8905e4401e172a0d2e374c2aeb7f610948d65408da4a41486baa056444270c48422b8a46a4e8227b3210b329b1bfd5d3cc69f1648e4f1257fb8af3210e912ffd3d1c5a407e4ac46b4b5156235a1ca829a95d68ad1155ca9c81a44414caa08444262e484ca6b484cfd199e8bdf4a0d2fc4660d01a3c583c518341a584125712ad713a6761574b411c441a5e0c39536b4643b0d4678a12bad7195dd8050aba5a08412559627a4ad7111a5604c628e504e9104f75439044)
(br 97
(br 76
(pk 8 13 0x1d99535913ced4226ac8f21111122105042ad2b524145a8492c70d297b421100342420a1de528648d281202c2ea40904484d5ca488e3ca067434a21c4d9085da189fccd53a0ece80d9d49e4464a94a5015c627d315006a2609ad0630d6909bd13b42050246909bd246a48613a721cd48245a82b4d01b188812632181eb042629467011c8483900828558280c2c3889da10990d0d13244641adb0900932414346d82e4215b057cc02b8813215372656f242cbb8dac87446cd41e9cd8fe68dae609c3184869f99632244460e4cae56b41a4f5361929b119429587312229b035b1d4826f0487241469b1a49e81a5774a1108ddac84d785420a0c9a7f134a884210f5763247bea23930333d6e632484696d8)
(pk 9 14 0x29ad343fa7b1ea8792198c19ed3b5b1e30a0bd281ce0b43214ab430bb852ad0eb60141fca4130f69104aabb621426d4c620ec9c242e95f3390bb21291a9ea2208444a4c5798d426c23123664505666a44cd40400ae804dab88826a0dc630bb2135166d5c41135049c10d4f3a909bb5215d047ea520f6089ec045dfa948f5391c343b13a60682b0109ad2169307a121a304260d2e81a02955833f4c73a3b5b31486096c9558501fca6750a4dd0819ec9aa48f40ad42421768725e4035e6f2c91e4245a97ba1198a6945d910833ad91982b3516a11ad85224d40a6750a4dd0819ec9a9e9240acf4a1c90f30d794e96a3ce0831e0fa67404cfa12088fab6b2284259ec54c96924e8489d0133eb63d95b07424c50239d390e44b2a6730abb492566c9364e8e9685a12c1fce42522f527474b412c33cf609d9ad89101d90e44e80aa83a1c84a452b17be9c1a0ced6fd4ed82b911433a7b1c2713c68504418538441d9e10d806442142b285c278aee156446365c40a0ac33e156446056f26c93664c2c391a8487b0470a826cae94e069044d8282b3d1c41fe74a435f5158b20b0f22b0961593b82c50967b0d7d4562c8f27b024c1ce9486a2b6c8f22b01314d0a140da106713410563c765a4270486176927d198430dae848d089218ce48742c5ef2656b45d0e694231920ae56635ecd9f4a0b6dc512210690e40212349829b6921c91e82c32484125294392125d8a5319ec13642d2bbc91fb92143922ac444ed0e48c9c14da852b0489b2149069c1d9ed86626c19ecde812f0424f6d9033d90))
(pk 9 14 0xa6f29ee74866302149d93d0dcad1aa0815fa8c5357993a0880f4c651ea9b3d0573b821a846217d2830a214fdf0e28c502d6b2d868f2124476484d5047188226c15ea2310bea6296a4bad1ce16a1076c60169b1194a3bb22c44dcf6b190810d0828674a36504d5762e86e016261aa904d81694f50d18a0a821ad91c435e120873e128441592596b15323b2820ac14f4ca7a9e8098f610be82a6cb1e1047b29790a0a496722b58a089edea9b11c0c18a7b7d0295509b50757636487046a048f444056ca008730121fdec8292ca1458a10542866a189b493545693db0a515811ec8289b49356142b49ed8528ac6c829160ac150a4eb55824d82322f54dd4870e288ca10adf4388245d88f65c446d408a6c0a5a926d61362293aa4a9486ac28565290e0a0ac7ef65c6d55a08c8884a45a9494242ab76c0d1aa93424217f6c0689b2a47495292104da8677940cf4a2b00a099b24252956a866490456a71c51aa92e2a12a4749529210158ce4ef29824d98311ecc88874693133880924b8852137aa92430bc0bc951ab0a15828a5158d991a902524d1a4d687a24d68520ac149d6aa4d09082476485a6f55246a96d24528ac10d8f64a492429b2ab76de26a93608a496a78ecaeed4a4119110948a121014870434002420a3d08c4430613832a2440be45a3c9015ecfa504042095b82aa00963db2d4c14daa8f524842854a26d542eff75baaa58907a43d53b6112c5249d5a95a3dd92c5249d6c9e3d53d56849246ce8e749d13674d0906b44e9487baae26095baa58f6d36508)))))

set_option maxHeartbeats 0 in
private theorem piece52 : ClosedState 218 (0x2000000000000000000000000101000000000000000000000000000, 0x4004924024fe680000000000000000000000000) :=
(br 148
(br 134
(br 97
(pk 8 13 0x674c63a039995ba1aa968638aa086fa52e93e7937a2580de8762121646680e6656cb4168529a7b499176212c01873858dc5003d896800e665b9a1332d12b9a01c291f3045dcd0901bb648a044d01c28e800c2f8503a2180399a68e826b8c6a861d2862148564a4a5951d8d01d958d081b1a5951482a02566948274e48822ce4cac2098313a521b1246042a408496820e28161082cc9191e341a5294a6867b12a10a6b24127b668c926882b21a02ca5058cc1709b1680e02e26949929be90121f88dc4f67e79215484a9209e395414d80dc93484d889200c2433431c4f64e6d28d0aaf999a12914092c6c8)
(pk 9 14 0x101cec2949ee284cd4f911d2bcc506902c5007a525e5522104914d07c8d16a0eabcd072a545200fca24f94b9e6b0427e345a42290ab21487954a40d2812b230626ab6322210333c7629aaa490b445ca94b1d410a258d282c2105d342969a0fd0423713ed555887b0e9e3951d411ca9b12714f62458a421075451a1a68210c713ed913d084cda507bdb331634b2a91137b49b669920ecaad40cfb4e69a0cdf19ea6ae6412c5355463fcddb144a5c12d55063a1889d0c9db65831176a46e445191829c4e558a1364674e639d46a45da507ab11ec89aa8c53d94ce8093d3f60fcb53d9484213fb048cec6aa45a44c693d82582628d29b235233043e3b11e9fbb122c760910a559d07b198138a2cb140b17663f19ef6963db492a4211567421d8916e106e7476e743d0e7fbe99d02f0fd56156423a6140bf653615625948c146fc66a6cced3c6633d58f6c60a3618e44129268c921ce4412926cda3558e96cc7b27534f7958a1eca714742b6e50c65310f07220e829b8f28429ee48e75211639d489a18fc67baa9a076c755da9a1629ac952a89da0a702e90f473364334ded0))
(br 122
(pk 8 12 0xe2b6cca6d0705e207f94134a44504411e61ab5024558ad1aa99d282998e511a09eb4e8532aab12c8d132425282a992bc2069ea829a088ed121a2862ca0ce8e10925c999340d09c9f11920064252e53d42504fa2088d1190f29ea822cb84341ea6909c43994c7afd4b2e125610f29ea82708920381ad11951136a1a9514a7aa086a6c568b222ad2d4994dc981ad0aa18f2606942a99302525dd94cc048aa34fa888136a2d6041e88cca680eb35a0ab158161a4a534e54d0d001cab945accec9084cb8a6848568e23b1b6b329a1a4e821286da038994d254994d5d0b46de5084994da084872b68)
(br 126
(pk 8 12 0xe2a0ccf286de625c0d149821a120d4a4ad80e6d85208db794d43ad5801b6f04f1b948d60bc4f60d696dbcaf30a415e6983ca39416a90a52a72b68a8f18a851e511b686956423c652db414b6f8d562cc4b8681a6081a231c33242a7f4e0868b587e0d41ad2e2452e242a046dad3ca44cc869c15d82c48de21a7299499549321a448ca22d22381b26521486d213365495104841a124443664a316664d24c8821b3382babb011b488be52d6144365474847288c8b01810843336bc91d033665043487820221a5944829951328212395b446432693e1160a4)
(pk 9 14 0xd2b8e68ae665491ad9509302236d53583fdce840c882d01e760654523060426c4c7830488f618c27b76ab112a811436d8db2a89b5399489243d8aa219322b4e8e9498ed4c192a268b4c123676d4a40ace6929a298494d0db44cc76239ea85a82b4d2eed4634901793a4d89d4c74082cb9b5a7b44824d2c56ad2b4562b65426c65e866c0b2d8f8e261236d8b5488cb1b6a1b2db41cd3dc1cc8ee6d0999d8773686d3d99b590c66220e511e0d747ef06cb2e830467321943d993493244dab8b266520665c456244ca8d3864446298420866457e246ce811bc68b950bb39c8b11608ed5c38a6290c0ee7665b4206643448888a61c457e2399e8da554c8daca19e5c52671446c8b578a2649d8d39ea9744de5089c6d9433324c83aca19441cd3d89e0db40da7b4b919918ab33a1646519823a5b24c9e1863d2c1eb48ac1f01f23677941a98b4b911991219b3b32914d11b99132236bc508dc5e148884628ac15b947199c59546bcc66eec66a6a46761b596b44223536678a0e7ca135e220e2cc8cd36976b0729af8d2c0d5b51a0f66565bb192104a908cd99489ea895aa25314b51f1832888f199469eb144d60df3196343d4ca34))))
(br 88
(pk 9 16 0x111a6d261504af22e0675a680d2d4c16db490fd4420d3b604b251244d341664f50c69302f3d436d5908a50d11b89faeac416d9e836d04e47bf33ac7a908411083431c4cf5aa36f54f417da89980aa510834d53d0cb2a8302f52d4e5110d0c882dac11538a831b0b53d8e5c5f50bc36d26ad442888242d20840d697d10c361d6fa1928863e18c886fa1defb521f4991ea22511321b0a825ad0fc138cc12e98262daacc1ea098f26121a410a838b4b6940fd4b200707edb092b2eb2d52a29526d63451306d4a32a0a2322102d563871464304f1d0a09082b6c34a1bac97ca0eb136db0d5ad162868b18a7a245d74a0ad4c0d2047b0d9969014758a5a1e0cc90b4b347d9632a9111618ec735db2211636c05f053472121686321408c118d8726c10c8c1654b205963134a8e53422d46344ce286de4e8c0a1a50fb41d0141650c7b1656206b6c0a13682dacaab4a98b326307210c28c60a3d6dea8990d091ca46c1435f422db79a0d7335aa40b29f61ecc6850d013c281a5298f36640707333059909eb6f26051b13326c6c58a6607342d4a6a2891ca2ac4242a0e2fad2daaed01b4b6ae08f5044e55660a69230fc0b0a2427bda7d31475d2e74a409c16066a0becf782ad94af47ada82a069ec120148583ea0b0b549d52640682b48eb911a7d428485b73b2a44e864b2463d855ceccc8d92344c4b9233a320d2d054899023dcecc8a23ee652a1b7130332086276268f57d51b1aa3d627335ba9348490db560b344c)
(br 94
(br 166
(pk 9 16 0x6867665c4843b0d58b8c2087b2900af4ad90a4583122b30d8d3846d809083d254a5f6122ac62949685f1a7b04220c68e218283320b4cdb62558a7b0429ae3321a0984eda413830e228c8a54520c6db4199f109009c8454226aac198ee3621f331e6471083329b314541a4a8e29a433228820ccf8ae8952a677aa09b99410dc1093d892191c63249174c5e1f59d819164fbc12eb68c13869415ea10acdea1a95021810d3ed663a062a09e94b051a1aa68f5e1210a46a254841a8251290f1a09e84929506b59657053a318486424e09ec12ca33ecc1493d81e4b1e32a5d2b70285983812e8f160eb72a0bb322b8560ac89a74999515c65746099b09c11e41d8fb9d22cf180b82e25b327da5404c84164d1444bb2d681efc6547acab286927666ca0c7e399b888451194710262bf599e1a195e12295651cc2accab52256f0ca89922cc1519548d6a9656968e125f6595433d59543398c3867d94040866444d46b428d68718115aab0654122a7321b82245e3234ada181b2a254558ad0667e6dae21535a1458b533389269f35d1124ceec0534109224eb894ca932ba10626678325c0f7140cca8413d148e31302620e0f04f666b61df3699856dc6642673b32950d18cfc13d0819d448)
(br 178
(pk 9 16 0x34243325309f1393065a18d1b0191826d8805aca443b491032ab10963fb4624636c40a54d88d6361e849b19534a682802ca9a70422e46a24087654950532a531a427a62696c23441c53dc4c340a93212e2150a5990931b892cb404cc1712d034349220b2a1db8c080d8e31a2d6c4b10903c1c5464634c55a953222b1a39226810eb035b62a46c1609c295c644560ba316e738ad5536de2edbec4c91a0a16d4c4f065ec95ad3043426d0d5263ed826486876bd31bc22ff652153b525813955585589815f8829c0d68b24dd5a06c4606a406c083de0f885a7a84f4deb346020532b3a5a43831f7ea02504608c7db391f6122c6161a706420935a427dac8b25ad88751642084958106bec08d88a9ad810413dcc8686c764ab047d888ad49c10f5d1bec252a3acc1bec24bf9512a06c1a56c5a84e65f642126b43b4b2c8292265664cb5af52b43afb0b39931f89f61aa50ddb99022fb09c88f753087472a520899101a25dd64d913144275a921b2a5f62441434165493a5a1a54895017d70401426b20b8164abec7a8687bf104da0accf5b64320499adbc7260d71436c3487322b01528643321ec299e81a6385990ccc0dac5d1d092952d4a712a3810084558ad0666c78a6eca9ad3508438cceee262453754ba01f135a357dca844c892a6b4840e31b226a4eca9132a69b331b09d01422cb5a9d950d62402ca4289088d1cd48)
(pk 9 12 0x1a17dcec88c836345a2ac26264f65a3b09856e0409aacd1a163992aca149695254b6dc4d62691089c8b8a464cbc86568c51919d8b4299508313091325ae235c00ca89921058cc883b55b84408c93612e54d45a00d4820a74543b191686854c4de409c0090cec8aac73183132360a45b6c36cf43ae4544341d98a48a887702314216955d88dbb122648c6ce97b9d06991246f753130bd89b4189cc908fb3d95002420d84252c567dfa86df53d4f52199add48881a05f52350920a010a27d88859b6c8667043d0da1092d321562b419921014a81bb19432a6b4d5c4113330363084015554817a4499813cc912bd6704189b8cc8a4213d1109d53ccf1d80a6407cad87b83211133307b83a18858e31319992867d82e1b752024cc489d2199008fb2e608cebece4a4ad9a844d4f1b45121694a81a4c95302210d66625a32458289064)))
(br 160
(br 82
(pk 9 16 0xa6d95065465b6e91ca3ae328c7223764a580a115a98b3283530dc1007f485fb481a39504d5a5d232e55ab1eaa2ab6ac640827b0456a069cccf4ad682e30e565a083a30665042432394f69a649e472a8907879219099918994110ae3ca42ab268e3512946c12e8b52ed452d042b132ab52e667354ff649839aa693003b48299555d0c629ecb48d041c5b9d2cf6d27884588619e51834b2ce641479714643d05c2c0a4e1c51b2ab71911174f8b065fb4895e4815d452af3083131cbd38321868646928d0b4dd184ac5668fc41485a3e9a3cfab0c908444a408b4b8628816544cae82803d24a8532a3a227891b8a3492b3aad42c1d210827b8369c52f7c3749d64fa86b58d1ba4c98dcc8958cb4ba98c99583b7280acb5b2a315ca08b29a439e50827b8369218ebe55d1d21b22e51aa5d32636d50c6538ba64b8bcdcd0b1747637a31824ab549dca92a68ce6647185aecca446a86735485aea74c1f2ae8e8040e36aca9959022cb5a9d056e5286d25ac8606473ca1c595a444ad00667a4e54d07b325d25532e52e8833232b48)
(pk 9 14 0x9ce6615c60407b1568ac54c2b3152bd38d0ba127d14b6a1360a1aefe08423d7a56a0ac34c1365c5b76a42088acd40d287521562b4e87e0202bf100aabc5015d2b898c0736ed403415ea1c51f01b18d98883898c673909a19c8f81a0ab588d8571e5210a714422958bc21e89b15dad2924951b6936a014633d134f4528adc404929a0bc04fc5230bc0a922489182f275c7559433ee63bc04ce436414dbb54921015b140565205ca26c14843411859947adaa486c9a0bd3fa58047b524c9a4892a908525c616a934302242b8a96d4510de50a515b8eca498d345480a631b6631352202e0a469205e7aa490c44328346d93ae3ca95650131b2e2db15aeed41ce0815805650d30ae2428242d24071336a317d4f5a3288824203507c451f53d44a48a5f114a1efa84dc4f0527d4420d051321edcfd61620882113c523f53d878cc67a82084127aa486c10a48a59d71e54c8698cf3009b28881a0560ae27b76cc148d24e11c767b6026ca3048524092e60adc4140402b29bb4893a7a557111b7189d4d4318a38933d30a838213782528ad3ac105682e21c79418d3673e3209927a295c43445eb591230e45ee15c48382137932910fb5a086820868a59d7102b04c853d249644dc6d9252ce9c81582642f290e2945c47aba4c5491d626e26633d1d67a1d2076a0f5056a1cccc52ceb8826720560a99b8da8057224ec0cf50bc5390d1b89d2e2488))
(pk 9 15 0xb6a6d07166794e47fbcc19d0c1af0ccc60f0848e13906bca0b6afd479852ab9501d45a86151ec06cce08486439e52e8ac7283a8b953bc72a6852328ca420500af551c5e5fd93472a2c7090e2cccec051e50d1d0532b4364870e290842a0e2ccccc5697c304d52ce59d1aeae560527b351f603665cb3a0a21bcb3a73a34d95811639466741b2ab7141c192e7a739af0bf9d2e8eb48029741f113217a3056bc99391f7cbc2095e4e8f941c9a3c90a3cbe30501456b282d4c0860452e535468cb3a3147434050827b83a19480a73a26257ca332455a8d01f4dd1c6cc8143c59919f0c1ae480cc05193dad07a107067b321b9b190e50d0e382d51de359511268e64567a710ef00654950cf9d81f0e303335a2118a104f6647145f285e02950e735e1a93262d0e64f57884d5156b17944ef15444afc786133433ae2420b520761ab171801c6dd0c86b63380d0c80b9433072484d65410a38ecc0b6c35e61d2b4432ae30a5c10102b38cb601557130ab0574b03827aa8662ca805609c34a1a1309137437a87ac2936422b01082a9436d63d5361a08d85a105c847ae2835440402b71a50124a6855a6f2804d4524e1491eaa227685c7952a65324a571e54ab2838aaf9453839501b663d971136d5c91ab52285c44226ce27edc4569a5db14d9392867470d28571428d28684deb634b07aa6c0e75db88ad3bca29544a1216da48135c456a24e94aa22ac84108ae949d60ca925360e22b386942a06d08e1a51c4569d034)))))

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 103
(br 105
(br 119
piece1
piece2)
(br 101
piece3
(br 117
(br 96
piece4
piece5)
(br 125
(br 96
piece6
(br 97
piece7
(br 93
piece8
piece9)))
(br 133
piece10
(br 137
piece11
(br 145
piece12
piece13)))))))
(br 105
(br 130
(br 118
piece14
piece15)
(br 133
piece16
(br 136
piece17
(br 139
piece18
(br 142
piece19
piece20)))))
(br 106
(br 119
piece21
(br 123
piece22
(br 125
piece23
(br 127
piece24
piece25))))
(br 118
(br 101
piece26
(br 97
piece27
(br 95
piece28
(br 93
piece29
piece30))))
(br 130
(br 121
piece31
(br 125
piece32
(br 129
piece33
(br 131
piece34
piece35))))
(br 133
(br 88
piece36
(br 94
piece37
(br 97
piece38
piece39)))
(br 136
(br 97
piece40
(br 88
piece41
(br 91
piece42
piece43)))
(br 139
(br 94
piece44
(br 88
piece45
(br 82
piece46
piece47)))
(br 142
(br 97
piece48
piece49)
(br 121
piece50
(br 154
piece51
piece52)))))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid h3 h15
