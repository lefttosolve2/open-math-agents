import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H1`

Proves hypothesis `H1` of `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1` by extending to `218` sites with `217` set to
`false` and refuting via 512-bit-lane SIMD unit propagation (`force3Fast` / `force15` / `advance`),
lane compaction (`compact`), 2-free 15-AP hybrid auto-splitting (`two15` + `firstBit` + `stepTier` +
`stepPrio` / `probeClose`), and palette-compressed subtree encoding (`collect4` / `reject4`), checked by
`decide +kernel`.
-/

namespace OMA.W315Cert

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change (a ^^^ b).testBit i = true ↔ _
  rw [Nat.testBit_xor]
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  unfold joinBits
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  unfold joinBits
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

private lemma one_lt_512 : 1 < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ,
          show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq, bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := Nat.lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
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
  rw [Nat.shiftLeft_eq, Nat.one_mul]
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

private lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

private lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

private def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

private def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_cases hex : ∃ t < 15, c (a + t * d) = true
  · exact hex
  · exfalso
    apply hn
    refine ⟨false, a, d, hd, hbound, ?_⟩
    intro t _
    cases hc : c (a + t.val * d) with
    | false => rfl
    | true => exact False.elim (hex ⟨t.val, t.isLt, hc⟩)

private lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

private lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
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
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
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
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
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
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

private def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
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
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

private abbrev State := Nat × Nat

private def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

private def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

private def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

private lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

private lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2 ^ n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq] at h
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2 ^ n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private lemma diffuse_bit_of (n m i x : Nat) (hx : x < 2 ^ n) (hb : Bit m (i + x)) :
    Bit (diffuse n m) i := by
  induction n generalizing i x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simpa [diffuse] using hb
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq, bit_or]
    by_cases hlt : x < 2 ^ n
    · exact Or.inl (ih i x hlt hb)
    · right
      rw [bit_down]
      have hx' : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
      exact ih (i + 2 ^ n) (x - 2 ^ n) hx' (by rwa [show i + 2 ^ n + (x - 2 ^ n) = i + x by omega])

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

private lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

-- Bit-parallel 2-free 15-AP detector + priority-tier first-bit selector
private def two15d (d ok b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let b1 := Nat.shiftRight b d
  let ok1 := Nat.shiftRight ok d
  let z2 := Nat.land b b1
  let o2 := Nat.lor (Nat.land b ok1) (Nat.land ok b1)
  let t2 := Nat.land ok ok1
  let b_2 := Nat.shiftRight b d2
  let ok_2 := Nat.shiftRight ok d2
  let z3 := Nat.land z2 b_2
  let o3 := Nat.lor (Nat.land z2 ok_2) (Nat.land o2 b_2)
  let t3 := Nat.lor (Nat.land o2 ok_2) (Nat.land t2 b_2)
  let z2_2 := Nat.shiftRight z2 d2
  let o2_2 := Nat.shiftRight o2 d2
  let t2_2 := Nat.shiftRight t2 d2
  let z4 := Nat.land z2 z2_2
  let o4 := Nat.lor (Nat.land z2 o2_2) (Nat.land o2 z2_2)
  let t4 := Nat.lor (Nat.lor (Nat.land z2 t2_2) (Nat.land o2 o2_2)) (Nat.land t2 z2_2)
  let z3_4 := Nat.shiftRight z3 d4
  let o3_4 := Nat.shiftRight o3 d4
  let t3_4 := Nat.shiftRight t3 d4
  let z7 := Nat.land z4 z3_4
  let o7 := Nat.lor (Nat.land z4 o3_4) (Nat.land o4 z3_4)
  let t7 := Nat.lor (Nat.lor (Nat.land z4 t3_4) (Nat.land o4 o3_4)) (Nat.land t4 z3_4)
  let z4_4 := Nat.shiftRight z4 d4
  let o4_4 := Nat.shiftRight o4 d4
  let t4_4 := Nat.shiftRight t4 d4
  let z8 := Nat.land z4 z4_4
  let o8 := Nat.lor (Nat.land z4 o4_4) (Nat.land o4 z4_4)
  let t8 := Nat.lor (Nat.lor (Nat.land z4 t4_4) (Nat.land o4 o4_4)) (Nat.land t4 z4_4)
  let t15 := Nat.lor (Nat.lor (Nat.land z8 (Nat.shiftRight t7 d8)) (Nat.land o8 (Nat.shiftRight o7 d8)))
                     (Nat.land t8 (Nat.shiftRight z7 d8))
  let s1 := Nat.lor t15 (Nat.shiftLeft t15 d)
  let s2 := Nat.lor s1 (Nat.shiftLeft s1 d2)
  let s4 := Nat.lor s2 (Nat.shiftLeft s2 d4)
  Nat.lor s4 (Nat.shiftLeft s4 (Nat.mul 7 d))

private def spreadUp (M : Nat) : Nat → Nat → Nat
  | 0, m => Nat.land m M
  | n + 1, m =>
    let v := spreadUp M n m
    Nat.land (Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 1 n))) M

private lemma masked_spreadUp {g : Nat} (n m : Nat) :
    Masked 218 g (spreadUp (tiles g (low 218)) n m) := by
  cases n <;> exact masked_and_M le_rfl

private lemma spreadUp_at {g j : Nat} (hj : j < 2 ^ g) (n : Nat) (hn : n ≤ 8) (m : Nat) :
    ∀ x < 218, AtBit j (spreadUp (tiles g (low 218)) n m) x ↔
      ∃ y ≤ x, x < y + 2 ^ n ∧ AtBit j m y := by
  induction n with
  | zero =>
    intro x hx
    unfold spreadUp
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, Nat.pow_zero]
    constructor
    · intro h; exact ⟨x, Nat.le_refl _, by omega, h⟩
    · rintro ⟨y, h1, h2, hy⟩
      have hxy : y = x := by omega
      subst hxy
      exact hy
  | succ n ih =>
    intro x hx
    have ih' := ih (by omega)
    unfold spreadUp
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, bit_or, diffuse_shift_eq]
    have hk294 : 2 ^ n ≤ 294 := by
      have : 2 ^ n ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans this (by decide)
    constructor
    · rintro (h1 | h2)
      · obtain ⟨y, hy1, hy2, hmy⟩ := (ih' x hx).mp h1
        exact ⟨y, hy1, by rw [Nat.pow_succ]; omega, hmy⟩
      · obtain ⟨hle, hv⟩ := rawL_at (N := 218) le_rfl hj hx hk294 (masked_spreadUp n m) h2
        have hsub : x - 2 ^ n < 218 := Nat.lt_of_le_of_lt (Nat.sub_le x (2 ^ n)) hx
        obtain ⟨y, hy1, hy2, hmy⟩ := (ih' (x - 2 ^ n) hsub).mp hv
        exact ⟨y, by omega, by rw [Nat.pow_succ]; omega, hmy⟩
    · rintro ⟨y, hy1, hy2, hmy⟩
      by_cases hlt : x < y + 2 ^ n
      · exact Or.inl ((ih' x hx).mpr ⟨y, hy1, hlt, hmy⟩)
      · right
        rw [bit_up]
        refine ⟨by omega, ?_⟩
        rw [show 512 * j + x - 2 ^ n = 512 * j + (x - 2 ^ n) by omega]
        exact (ih' (x - 2 ^ n) (by omega)).mpr ⟨y, by omega, by rw [Nat.pow_succ] at hy2; omega, hmy⟩

private lemma spreadUp8_at {g j m x : Nat} (hj : j < 2 ^ g) (hx : x < 218) :
    AtBit j (spreadUp (tiles g (low 218)) 8 m) x ↔ ∃ y ≤ x, AtBit j m y := by
  have h := spreadUp_at hj 8 (by decide) m x hx
  constructor
  · intro hb; obtain ⟨y, hy, _, hmy⟩ := h.mp hb; exact ⟨y, hy, hmy⟩
  · rintro ⟨y, hy, hmy⟩; exact h.mpr ⟨y, hy, by omega, hmy⟩

private def firstBit (M m : Nat) : Nat :=
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  Nat.land m1 (Nat.xor M above)

private lemma firstBit_spec {g j m : Nat} (hj : j < 2 ^ g) :
    let fb := firstBit (tiles g (low 218)) m
    Masked 218 g fb ∧
    ((∃ p < 218, ∀ x < 512, AtBit j fb x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j fb x)) := by
  let M := tiles g (low 218)
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  let fb := Nat.land m1 (Nat.xor M above)
  have hmfb : Masked 218 g fb := masked_and_left (masked_and_M le_rfl)
  refine ⟨hmfb, ?_⟩
  have hfb_at : ∀ x < 218, AtBit j fb x ↔ AtBit j m1 x ∧ ∀ y < x, ¬ AtBit j m1 y := by
    intro x hx
    have hM : Bit M (512 * j + x) := (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    change Bit (Nat.land m1 (Nat.xor M above)) (512 * j + x) ↔ _
    rw [bit_and, bit_xor]
    simp only [hM, true_iff]
    constructor
    · rintro ⟨hm1x, hna⟩
      refine ⟨hm1x, fun y hy hmy => hna ?_⟩
      apply bit_and.mpr
      refine ⟨?_, hM⟩
      rw [bit_up]
      refine ⟨by omega, ?_⟩
      rw [show 512 * j + x - 1 = 512 * j + (x - 1) by omega]
      exact (spreadUp8_at hj (by omega)).mpr ⟨y, by omega, hmy⟩
    · rintro ⟨hm1x, hnone⟩
      refine ⟨hm1x, fun ha => ?_⟩
      have hsh : AtBit j (Nat.shiftLeft (spreadUp M 8 m1) 1) x := (bit_and.mp ha).1
      obtain ⟨h1x, hv⟩ := rawL_at (N := 218) le_rfl hj hx (by decide) (masked_spreadUp 8 m1) hsh
      obtain ⟨y, hy, hmy⟩ := (spreadUp8_at hj (by omega)).mp hv
      exact hnone y (by omega) hmy
  by_cases hex : ∃ p < 218, AtBit j fb p
  · left
    obtain ⟨p, hp, hfbp⟩ := hex
    obtain ⟨hmp, hminp⟩ := (hfb_at p hp).mp hfbp
    refine ⟨p, hp, fun x hx => ?_⟩
    constructor
    · intro hfbx
      have hx218 : x < 218 := by
        by_contra hge
        exact hmfb j x hj (by omega) hx hfbx
      obtain ⟨hmx, hminx⟩ := (hfb_at x hx218).mp hfbx
      by_cases hlt : x < p
      · exact False.elim (hminp x hlt hmx)
      · by_cases hgt : p < x
        · exact False.elim (hminx p hgt hmp)
        · omega
    · rintro rfl; exact hfbp
  · right
    intro x hx hfbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmfb j x hj (by omega) hx hfbx
    exact hex ⟨x, hx218, hfbx⟩

private def RootOnly (g m : Nat) : Prop :=
  ∀ k, m.testBit k = true → k % 512 = 0 ∧ k / 512 < 2 ^ g

private lemma rootOnly_tiles1 (g : Nat) : RootOnly g (tiles g 1) := by
  intro k hk
  by_cases hlt : k / 512 < 2 ^ g
  · have hdiv : 512 * (k / 512) + k % 512 = k := Nat.div_add_mod k 512
    have hb : Bit (tiles g 1) (512 * (k / 512) + k % 512) := by rwa [hdiv]
    have h1 := (tile_bit g (m := 1) one_lt_512 hlt (Nat.mod_lt k (by decide))).mp hb
    have hx0 : k % 512 = 0 := by
      by_contra hne
      have hb1 : (1 : Nat) < 2 ^ (k % 512) := Nat.one_lt_two_pow hne
      have hfalse : (1 : Nat).testBit (k % 512) = false := Nat.testBit_lt_two_pow hb1
      rw [Bit, hfalse] at h1
      exact Bool.noConfusion h1
    exact ⟨hx0, hlt⟩
  · have hge : 512 * 2 ^ g ≤ k := by omega
    have hbound := Nat.lt_of_lt_of_le (tiles_bound g (m := 1) one_lt_512) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    rw [Nat.testBit_lt_two_pow hbound] at hk
    exact Bool.noConfusion hk

private lemma shift_root_bit {g hit p j x : Nat} (hr : RootOnly g hit) (hp : p < 218) (hx : x < 512) :
    AtBit j (Nat.shiftLeft hit p) x ↔ x = p ∧ AtBit j hit 0 := by
  change Bit (Nat.shiftLeft hit p) (512 * j + x) ↔ _
  rw [bit_up]
  constructor
  · rintro ⟨hle, hb⟩
    obtain ⟨hmod, _⟩ := hr (512 * j + x - p) hb
    have hxp : x = p := by omega
    subst hxp
    exact ⟨rfl, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨by omega, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩

private def PrioInv (N g j : Nat) (st : Nat × Nat) : Prop :=
  Masked N g st.1 ∧
  RootOnly g st.2 ∧
  ((∃ p < N, ∀ x < 512, AtBit j st.1 x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j st.1 x)) ∧
  (AtBit j st.2 0 → ∀ x < 512, ¬ AtBit j st.1 x)

private def stepPrio (undec p : Nat) (st : Nat × Nat) : Nat × Nat :=
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  (Nat.lor st.1 (Nat.shiftLeft hit p), Nat.xor st.2 hit)

private lemma stepPrio_inv {g j undec p : Nat} {st : Nat × Nat} (hp : p < 218)
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepPrio undec p st) := by
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  have hrhit : RootOnly g hit := fun k hk => hr2 k (bit_and.mp hk).2
  have hm_shift : Masked 218 g (Nat.shiftLeft hit p) := by
    intro j' x hj' hlo hhi hb
    obtain ⟨rfl, _⟩ := (shift_root_bit hrhit hp hhi).mp hb
    omega
  refine ⟨masked_or hm1 hm_shift, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hit) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hit k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · by_cases hhit : AtBit j hit 0
    · left
      have havail : AtBit j st.2 0 := (bit_and.mp hhit).2
      have hemp := hdisj havail
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp x hx ha)
        · exact ((shift_root_bit hrhit hp hx).mp hb).1
      · rintro rfl
        exact Or.inr ((shift_root_bit hrhit hp hx).mpr ⟨rfl, hhit⟩)
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = q
        rw [bit_or]
        have hns : ¬ AtBit j (Nat.shiftLeft hit p) x := fun hs => hhit ((shift_root_bit hrhit hp hx).mp hs).2
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hns hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
        rcases bit_or.mp hb with ha | hb
        · exact hemp x hx ha
        · exact hhit ((shift_root_bit hrhit hp hx).mp hb).2
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hit) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hit 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hit 0 := hav.mp h2
    change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hs
    · exact hdisj h2 x hx ha
    · exact hnh ((shift_root_bit hrhit hp hx).mp hs).2

private def stepTier (M cand : Nat) (st : Nat × Nat) : Nat × Nat :=
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  (Nat.lor st.1 hit, Nat.xor st.2 hitRoot)

private lemma stepTier_inv {g j cand : Nat} {st : Nat × Nat} (hj : j < 2 ^ g)
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepTier (tiles g (low 218)) cand st) := by
  let M := tiles g (low 218)
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  obtain ⟨hmhit, hhit_spec⟩ := firstBit_spec (g := g) (j := j) (m := Nat.land cand availM) hj
  have hit_imp_avail : ∀ x < 512, AtBit j hit x → AtBit j st.2 0 := by
    intro x hx hbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmhit j x hj (by omega) hx hbx
    have hca : AtBit j (Nat.land cand availM) x := (bit_and.mp (bit_and.mp hbx).1).1
    have hav : AtBit j availM x := (bit_and.mp hca).2
    obtain ⟨y, hyx, hy2⟩ := (spreadUp8_at hj hx218).mp hav
    obtain ⟨hmod, _⟩ := hr2 (512 * j + y) hy2
    have hy0 : y = 0 := by omega
    rwa [hy0] at hy2
  have hroot_iff : AtBit j hitRoot 0 ↔ (∃ p < 218, AtBit j hit p) := by
    constructor
    · intro hr0
      obtain ⟨hdif, hav⟩ := bit_and.mp hr0
      obtain ⟨x, hx, hbx⟩ := diffuse_bit 9 hit (512 * j + 0) hdif
      have hbx' : AtBit j hit x := by simpa [AtBit, Nat.add_assoc] using hbx
      have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbx'
      exact ⟨x, hx218, hbx'⟩
    · rintro ⟨p, hp, hbp⟩
      apply bit_and.mpr
      refine ⟨?_, hit_imp_avail p (by omega) hbp⟩
      exact diffuse_bit_of 9 hit (512 * j + 0) p (by omega) (by simpa [AtBit, Nat.add_assoc] using hbp)
  refine ⟨masked_or hm1 hmhit, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hitRoot) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hitRoot k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · rcases hhit_spec with ⟨p, hp, hpiff⟩ | hemp_hit
    · left
      have hbp : AtBit j hit p := (hpiff p (by omega)).mpr rfl
      have hemp1 := hdisj (hit_imp_avail p (by omega) hbp)
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp1 x hx ha)
        · exact (hpiff x hx).mp hb
      · rintro rfl; exact Or.inr hbp
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp1
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = q
        rw [bit_or]
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hemp_hit x hx hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
        exact (bit_or.mp hb).elim (hemp1 x hx) (hemp_hit x hx)
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hitRoot) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hitRoot 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hitRoot 0 := hav.mp h2
    change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hbh
    · exact hdisj h2 x hx ha
    · have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbh
      exact hnh (hroot_iff.mpr ⟨x, hx218, hbh⟩)

private def coreMask : Nat := Nat.shiftLeft (low 61) 84
private def midMask : Nat := Nat.shiftLeft (low 99) 64
private def prioPts : List Nat :=
  [140, 134, 75, 92, 144, 155, 87, 84, 83, 147, 150, 77,
   69, 80, 152, 143, 132, 138, 78, 73, 153, 72, 129, 141]

private def pickHybrid (g M : Nat) (s : State) : Nat :=
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  let st0 := (0, tiles g 1)
  let st1 := stepTier M (Nat.land in2 coreM) st0
  let st2 := stepTier M (Nat.land in2 midM) st1
  let st3 := stepTier M in2 st2
  let st4 := prioPts.foldl (fun st p => stepPrio undec p st) st3
  let st5 := stepTier M (Nat.land undec midM) st4
  let st6 := stepTier M undec st5
  st6.1

private lemma pickHybrid_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickHybrid g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  unfold pickHybrid
  dsimp only
  let M := tiles g (low 218)
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  have h0 : PrioInv 218 g j (0, tiles g 1) := by
    refine ⟨fun _ _ _ _ _ h => by simp [AtBit, Bit] at h, rootOnly_tiles1 g,
      Or.inr (fun _ _ h => by simp [AtBit, Bit] at h), fun _ _ _ h => by simp [AtBit, Bit] at h⟩
  have h1 := stepTier_inv hj (cand := Nat.land in2 coreM) h0
  have h2 := stepTier_inv hj (cand := Nat.land in2 midM) h1
  have h3 := stepTier_inv hj (cand := in2) h2
  have hfold : ∀ (xs : List Nat) (u : Nat) (st : Nat × Nat), (∀ p ∈ xs, p < 218) → PrioInv 218 g j st →
      PrioInv 218 g j (xs.foldl (fun acc p => stepPrio u p acc) st) := by
    intro xs u
    induction xs with
    | nil => intro st _ hst; exact hst
    | cons p rest ih =>
      intro st hmem hst
      exact ih _ (fun q hq => hmem q (List.mem_cons_of_mem p hq))
        (stepPrio_inv (hmem p (List.mem_cons_self ..)) hst)
  have hall : ∀ p ∈ prioPts, p < 218 := by decide
  have h4 := hfold prioPts undec _ hall h3
  have h5 := stepTier_inv hj (cand := Nat.land undec midM) h4
  have h6 := stepTier_inv hj (cand := undec) h5
  exact ⟨h6.1, h6.2.2.1⟩

private lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

private lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (Nat.lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (Nat.lt_of_lt_of_le hj1 hsz) hlo hhi hb1

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

private def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 218)
    let bj := Nat.land s.2 (low 218)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

private lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 218 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 218 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 218 ≤ 218 := le_rfl
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 218)
      let bj := Nat.land s.2 (low 218)
      have hvr : Fact 218 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 218 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 218)) (Nat.land s.2 (low 218))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall ⟨k, hk⟩)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 218 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rw [diffuse_shift_eq]; omega)
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', Nat.lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 218 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

private def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 218)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 218)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 13 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickHybrid gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

private lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 13 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        have hjfg : jf < 2 ^ gf := Nat.lt_of_lt_of_le hjf hfsz
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickHybrid_spec (g := gf) (j := jf) hjfg sf
        let pm := pickHybrid gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 218 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 218 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 218 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 218 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 218 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 218 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

private def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

private def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

private lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 218 c j (z.red, z.blue) := by
  have hN : 218 ≤ 218 := le_rfl
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

private def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

private def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

private lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

private def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

private lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 218 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 218)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 218))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

private lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩


private def initR : Nat := 0x11020000000000000000000000000
private def initB : Nat := 0x200000000000000000000000000e000000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro r hp0 hp1 hp2 hp3 hnoRed hnoBlue
  by_contra hnoEnd
  let c : Nat → Bool := fun i => if hi : i < 217 then r ⟨i, hi⟩ else false
  have hc_lt : ∀ i (hi : i < 217), c i = r ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hc_ofNat : ∀ i (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    have heq : Fin.ofNat 217 i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [heq, hc_lt i hi]
  have hnoGoal : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hmono⟩
    cases b with
    | true =>
      simp only [ite_true] at hbd hmono
      have ha2d : a + 2 * d < 217 := by
        by_cases h217 : a + 2 * d = 217
        · have hc217 : c 217 = true := by
            have := hmono ⟨2, by decide⟩ (by decide)
            rwa [h217] at this
          have : c 217 = false := dif_neg (by decide)
          rw [this] at hc217; exact Bool.noConfusion hc217
        · omega
      apply hnoRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha2d
      intro t
      have ht2 : t.val ≤ 2 := by omega
      have hlt : a + t.val * d < 217 := by
        have := Nat.mul_le_mul_right d ht2; omega
      rw [← hc_ofNat _ hlt]
      exact hmono ⟨t.val, by omega⟩ ht2
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbd hmono
      by_cases hlt : a + 14 * d < 217
      · apply hnoBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
        intro t
        have ht14 : t.val ≤ 14 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht14; omega
        rw [← hc_ofNat _ hi]
        exact hmono t ht14
      · have heq : a + 14 * d = 217 := by omega
        apply hnoEnd
        refine ⟨⟨d, by omega⟩, hd, ?_⟩
        intro t
        have ht13 : t.val ≤ 13 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht13; omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          rw [Nat.sub_mul]
          have := Nat.mul_le_mul_right d (show t.val ≤ 14 by omega)
          omega
        rw [hidx, ← hc_ofNat _ hi]
        exact hmono ⟨t.val, by omega⟩ (by omega)
  apply h c hnoGoal
  constructor
  · intro x hx hh
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 112 ∨ i.val = 101 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 112 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 101 (by decide)]
      exact hp3
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 112) ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x25afb72cae2bb04d382f272ea7aca235a6333a86a187a467a9363247428844663b9caa3f398c62769d6b9ba069a3718f633da5963e5b4837843c8185414079835c89614972555f95984b829a7d7e6a8094648a8b755460928e9e5390595d9f574393994e4c8d7c517a524546784a565897914f50
private def palNc0 : Nat := 0x2c35334dabacaf3aa2b0a967a14727a72eaea4399c44aa663236a6713b87a5423d3f6b889d4840613ca07660417983629b69858e94a3758f846a98953e5b8963595f8a377d49965d8092648b9a817e9952784c5c53729e55938286434e7c9f7a8d5751548c454b58464f9756504a9091

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d r1 r2 : Nat) {st : State} (h : reject0 d r1 r2 st = true := by decide +kernel) : Impossible st :=
  of_leaf0 h

private theorem k (d g r1 r2 height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g r1 r2 height code st = true := by decide +kernel) : Impossible st :=
  of_check4 h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x4080011020000000000000000000000000, 0x200000000000000000000000000e000000000000000000000000000) :=
  (s 125 (s 147 (k 5 8 2 5 15 0x1c90dba3059af800fa47bfda5ff8e687f2d96696f4c960e2b1dd99a3bce97ed3a1645bbf6ceb981d53a549e5311a2348b4291b57ba63bb57b363b8de42f462a036e7f4b739d934cc774668f4bf2f16a97b2e4c1501ae140d2010fde980df6e274c76f5d3364ec7663dba4cd564a83d1ad6fb719d37298cd0194f42bc9eb273ba82ddd8eada43f29c073a057cb459d65ce352cd17d7d9a0df98663bdee0cc777e62afc22d198a92d25f90d49f0d3245d367b72bc63e10ad6cdcb263fd2c1e16b9dda4dd199cb9fe96fb78237c5ca26fc339a73c46973fb5ce66b6e75ae7326623749198cd49a3b6c77939b982d46deb92b56a4f462366a0e7378787d1ad33459e17c94ee097e6492134d07d350610edb4da933a6c3) (k 5 9 4 5 19 0x126cde7ca3c570807eb7d6a0c0e0ac0b9825150607a6749b9e9732a6a954d8ee9807c2e92f4bac2bb5ea1dd984a7a8e937d061dbaf44e184da18580dd6937e0ab619c2e71d954159ad51e11731e7e9838d742631c0dac375a1a0c33071e0de34422e58fa4448483c678a042bc4d36a1c69a12c9e674f2a74d668575b48682857a315639d30ca1f8661b15e3d93b7db4d444a072b60fa149f9667a6e9f18d34c36c3ce0648b41a2b5b2707eb5c3866eb6d721e01375543aac0c2be144c56043a3c4e98af0f069374f1355707770a02c14e372a45eb3c9bddc4f89aa4e199b1334759b8306763ddae236db88dde7dcc26ed71a0560309a7cc55dbc2a45ae122d472aa42630f0bcaf169f153a7e31df041f4741d9b2dfe71c0691f468582ab01aefd966e977eb8c8b47c9f23a64adb5b6e0dc6d5c3bcae4c7e5c6e60c04cf73a3f735b0471c0e20add24433f51d0d0906034abb411ba65ab0af4fc09995dca539d36188dc381d550e15a539258593e28d86162315739883ba73be979767dda52d2a5d6739aed7bddee965dba0540d66c3335a6b4a9cd76315eeee9da775dba0d3c20660ae9f2d088a87b047f29665ce868529232ddc52871ab2daadce546d739dca99720763d2a2a40fce7e5e575b44f64bf3cbe89826cbe17c32e69f1b9a2ddc2a5988d55268b314856295268599b4f850370ca932bce67451c53)) (s 132 (k 5 9 3 5 19 0x1ae91da96b469f6c133db3ce46b7791bc590e07c36e73b20e14c6fa4df4f0a12f0d72c3a00a97e8d060b85ded43d1111bd141d272a2ba1a34e1ce6ec81ae4020e043a8ecde21afb5a15d083590d23ed31a24fc92438fd0d9e58e06bce29c0d9e41c2905ca6813780b04c56c7734d535f9a6739c562d51cf31ac5681d4837acdca8a01731bd51cd835684df31dd836d8eec0eb9231ba34182dcd00198a6fcd96f0d025a2dbda61b5622d227b3d29a64342f53c3456cf3a5bd41cc6bc554d34a3116a52307b6999e74cd868dfc9b537b190e066b649db92d0a64aa5c369247b64cd86833a68c177da35db2adf1b6fd434c39c0cc3ab780de1cf76c8731aed5c6da27a922d5b544f39be14bffbccc6c726834dabbadc5b95aacf36adf244a6eab3cf936ff2258e09a0c149bb3c69b4ce0ed4f9605cdd2526d424dd6d883b52136d5be069714e3261d959e74cd336b8aba6194863b5cea6c5d4cec68325a7b4b24cec6bc61c0db3af34643f2c1408c722e8df442025043dad4d8696d3a67ccae230e99aa81ce9759660e2b4e829ae4eb8604127037d694db4d04e884bb84eb8a70d1725b7dda8860b65cef827e5ae636f08a097240b340e711eb82f1209b0e56d679c13598b6692ba1a0ca681c572f3a25fac3ae5d20a00f698adebc2ad428033e28c562a59e1651da6357b5127741ce24ae961703a691fa547fe20f475346f15a83d2663b5305cb1c5cd3bc4c4e3ed56b3cdf6d0e27bcd06fb680667bef331ed310fc4c6bddad5c6b17e357148ee2b1de4a69e3d7a2d466c34265952ef4d4c9674b2ea1229964c50f898b0ccacd1ada33b52e492cb293d190eab) (s 118 (k 5 9 3 5 18 0x156d4616097c9a44df6db7a8c038dbcb407793e2a80cc6740ac9585a6de19c1dee0a575b6692aa3665e276b304e5963bdb0b0becf818c124c1640fcb01ad7cb1d6b537cdf733b37c2c078dd7dbc70a35fc4fb6b5e719c63485a085570a7cd22edfe56dbaf8db884361ecca3b57c2a16606b2596ea098fb50b4615c3090edf9a4e1e120d76815b7de647eb68b7b617219d6dde5d2db97299f9e2b8403c5b6dcb9559929304b1d399931facd723a1f55e276068e1629ddb05dc30d4982446e9e030c820ce99d6291a62b6546bda6726e7cc52d483e1750b01a3073a6ab60ba1ee0c94995743bdb71639cc01ce883c4b680e14ebb6f4340f2e68b53803f782cecfa610f21d5725e2d3ef85ab7297c8eb8b1542cc281556f80c83e178b485578b48026868301e67fb8720bd56a4a68f6c431c7f52431af5375acf05f788396759acdbfec7e58b0082ad419d375bcc24b3f8ae150c06a311e4d4da7c16789d38f881672d16f3504dd6a776043b1f8d9a3bfc17c8874370f4e50eb6b4df21d3e5a75fcb3e30cc6f9bafb9c3871f0daec1ac47966c5aab06a2930776dd7ef221ab5238d36e8dd3f9643aafab) (s 139 (k 5 9 3 5 19 0xe531b0dc49dd72d766aa47ad5ffd33978937661771dba4389286ef738fe16402ae7b8785b8d06d85927f3499eb3b8eef30f01ca4e3e3424e868339543950490cc2b2b5c851f3319ad3bd56acdd662459b0cf2b148a49be2749e570c373ad398a449bdc5245f0ce56f2b861bc652b3acc763c4803e48da243308f971d760900757dd278b51f52795a4db9fe8254efa4c26e0c3c06a43accbc4be54be17c9d1c374ce9c4b9f3f4825a9861f8212fc45f73851549c33cae76e1e07eef0e7219f5779a8fc207916570f0c5456ff75b4a9c3dde2a158116d168beef375b48b52675f9789c4ef3f1a17c30d695ee86a6779a11c7795230f2bc5a6985480d15ef5bccdc4ea97de68471b03ad194a11c77921f5755fa6ffeecc3e09178a552c31a6e959b95d26a981d635acdaa21e293321a092bc5374b8e76b72fddb559793029f950f33c086f98a0a3e5ae61a0ce9f2dd3ee7ef9e516724e56cb9336bd6f4f8db40f38db5ee77a5d2d38fd56d7ccf733a6dceb7b7ffeee637b6cd65773b67cb7b8dc9bea368b7a907dae1580d56f5049daf44ba976baed7ee5cef4bc4cd00e19c27c91abceda0d97fa9f6df2c8775dcaed9add74c574f0af07ed96ae062ce10525ba60b8316751b0c80ea69ba4cd6f52939af39c53) (s 83 (s 188 (k 5 9 2 5 19 0x6c2933d9b243afa814150804b658ec931424f949bd8f7071c1294987e8683ba24aa7fb870e34568ea3b63fbac3b33e991505e616ec01ecd43d113299f66c006f1d071370b11c3bc85c286715aa466b56a421d5a28250ee239b6d86e0306cc81b6a24da8436075f97cb51987da3a93d8ec610a930b119a44be2516e7c971a67cbd6699c3c06759968b4ef42e26db1146b47f276df2c9c0123df03e36f6680926d38e759c1a674965f410d81d6099e21229ceab2c21f5755b6633d42cef6f559fca935db2b7aa7124d403ae4be0f6c75664bcb38ad2e562f1a0b70cf57b2d7bb4b3ad33a9358a6e35b35188067c363ba2d510debb2d80e7aae1d2d6a74b6699984dc2ef6a28d38acca0f06cb54f0179e670f01170e83a1aa46b01c53c5424005b5427445ca64861ca271665cad1bed54fa1074b54b90fa8940f8b906fc27e684eab25a259128d8af7d98de4b7d8431deb0208342e4b) (s 174 (k 5 9 3 5 18 0x40d838d4aa1321294bf688cde530b6c6df66a981fcc49928969fa6a5e4cd72ddc6711f864b04a1dac968315daf27f53b365aa715f2e74f4d1917d25579e1719eabad96ebf4682365aa31529df4f1285d798ac0db3c75e505cbf306438a7b36297d90ba305d075350e437258dc7ca61d03c9031e9e8e5aa2060340be0ea6dd70f86b376085f06162b596ff315b94ecc1587857463629af3baeaf7a8d134b7bb5d400f4995c27080fc3448f04527c59969982ffdd52d43dfc9b196ada971b21eaf2828c9681ea4c39fab51aaa6c77614069a3ede841341c0d7c80c688accf6661d73c0db1a0fd598d4d80271325f4800eec66f538a643f2e36d11491b5afc4dcd827e97a6e34270a8a9b959cd0b92d19ea1148cccf6c1239b038d8d78adb509a2c1371ac31241c0db6f035ab7efd44342d55a9522de1b661cc0fea19bfce26ca30876519f819e545c2f800d18ccfd58684df6fb7525974cb5383bd33d5e8e96df6e9b24e4b15427efa48a699a190eab) (k 5 8 4 5 16 0x312dc6bed997c54397a2deadaf45b6cec7649eaa5acc8e6562a7cd81334ce8d60cc6ad093b58133b4eb5210c7fc5a38660b84b3556d8d483426270b0194d81b8598e968aa1347855585765d31ff103394aa72bea94c26dbb5657e5e25cf00c68b0dd4997996c009a2d92899788ea6085e644bb6d31b1c267acf527c6ab2f9ced746fb429f6bed21d80d31dbd3056bd09a371b87c2e138404c0675ae78f0a1ed21dd92480ca1441a8ccb0e3e276c8d059a4dbce736195c645be2e5751b6aeb7b2ccab21ed31fba6368b72ade36b279cf1066c109d476cbaedada4c2dddbee18ea65830cd13adee1629c0f9a2603b6714cd6be4445324d8f16a89600cca46c572ffb9f138586faaef681da9a2a0d490358684eb6c372540e731559343981460cb301b65b2a36ce739645339a0726290cb6ae4b))) (s 76 (k 5 9 3 5 16 0x10beb85bb166dd2042cf6a30882863463b8a48b442996dc041856e15b365a2cc464bd5c8d35b77b70f5f5364f0949eba33aeab0db6435ba33bc1c2c987ce161778758802f336005303a30a6933523b0cb09b87a2a77c20261413c2c8d5e25f63b3db8543409a36a12af38502ec04843ba8d92a933afcb0c81c106e47baecb00b258e30426191a62cef68aaf2a85b890f91cef68135c8530a11a650f811dd3204c282de59d5ea649c53ccae53b86d38da361a2f5ec9993ac542a864c81be7e8e39b6d83a28309b858a483aa4f460c22e16b3859b1d98662bc77c503d0c33400ea399bacf66b0cb6897992660c0a6fb45b17fd5384fcc530cc46a171a465f9cd0599cd42e340ac492696fc83217eacb6a930279592a130812832daecdb23da9be2a105bbad11af391a4783aa48e35c304a0dc714c36dd20764cd52752020c247ce06b673be92134521a08a685c6688bdd481dee8c3b41783ddb6f4cc86736820fcbe5121174398cd153ae29c4fab4690fe1579ddf61835a1319b4116a9321d57893ad4e0c214f0c66bad5e0d740bf78c925fbb44734c0609c49d68cc1225cf8744cc180addd8f54474229332e26a1eb69522be64d8192a6831a02d16a3afcf9700dee269c2499a90cbea4538fd4d55f2d0634df681df9d41354990d8eeef899831b287852f2fc522f3e201342795dd3) (k 5 8 3 5 19 0x443bc64cb0f92acb0f49c6052370f122708360feeb4413aca304c0f34f704e2cca509b7cbb500634f921b62b71a2f243b8d318d98d328a0d794b8de9c0dd776b9ccb526ea8bfdc6996d739978305c144e3681236f9200108f70928dc6d38d74e3458fe9ac3268c6a267381a731ae46fb389c782408e3c5b17933cb12f996a6b92bd0704c1c6b49a73cc89fd26dc6d52e7d2e9ba4f076097a714e1703b321b4d75cafd234e2410a3615d66b0ea6947ea6d8fd78be57e5a393429a73ccb4d2a7edc86f9f1cc928cc18ec5c9164a5cdc683e1a1cc08791a14fde6680f49c4ccbabc6a1f010eab)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x80411020000000000000000000000000, 0x200000000000000000000400000e000000000000000000000000000) :=
  (s 74 (k 5 9 3 5 18 0x46b317af3b5ac715b9419ba598de9ead96e45d302dcb9158b74d35731ad946b144375dcd40457430da334c6975969ae5ed30f46d98da5b9d40bc8db6f04f8bc519fc8df23734e665ae4431ed77d04ce31ad2e57f22736e763fda55ac9a796d02eef8c369f946eef4dc6e37cfb5c8d7efd5236e6997b5c5ca7fb9c63db24151494db68175a126e391a9ce871b680975bf1367da26f94e66c1186ec7a319cd224cd20c4567d2fc84b492436cf633ba8c618674e074b65c4e2439bd4c75a4db1cc8aa925d0dd1fa8adb23f31ceb6d7e7d504da90385bd4c5c2d4b25e669f50679638fcefbb9dea98d60b6b821f1ad1533489b53a9a9eb0266a737ab39b6699b6489d1342c16db5b48885de6c4d7bcd9381c2bc62c098305c9980d3bc982018acf6fb7b1dd5c2db3a3079e8c36c1fc805d178b49a5a3a183113074fcb2cf9377a4e9fc5de9c2d8235096b738964de9e3ccb2a73b5bc555bb176d57d2217d3508c3f6b6c9b8c06b97a32cd1f49e277db32ddecfe0463c26669d1bf442ba46f6a3f37a2632fb743f459ec6768f1392dc6bf1e84fe51b6cf0cfd93c4d8674e569d3ca16d569c5c987dc64972dd40eb7c974341d648b810ad12c661b269a6e6a2cd19c0d7be66f4d7ac4361b68835baef7cb1de4ebe7000cf4eb94e63eb36ccd644c09aed4be1967d5ea5fedece5cf183e43cc1f6f67d43cc673ea43e5f56efb158a63ae4cf3a582a6d9739d00f636929b65ce64834c3137b1d73a2de6e9309b6bf9601f59e35bbc1cd3086f1716cf7441ad9ac1e88f4cb0734c21b65c5b3dd106b75dd39bcd19fd1187a35cebcea1e56f6f9077ab1b2d9c89a53a1a4c30fd51ce235abb1e91765d9a2afd575da69bbcdcad7220da0c47c3) (s 86 (k 5 8 2 5 14 0xb2e8355bdc79f8d8bdce5cc323cb182cd6040c14e84201b6b5eb13358f3b9b658088be31a398ff3b19d72b5d7d9ff286cd767f1bbef97c0edbcff2ebdb0b98158a2f5367f201a31dba76cd189364ae433034ab1ecd31cd6e4c311a3dc36f9e885b817cb48f85a14c7681d6ba39ad4a23d962f81b0c89d29774db35ca40a860ce4bd49d00fa4ea719f248bf259ba3e05364fc2e16dd06d8ff99a76f8e6efba5a83459e2d22eec35b2c2cec4139abce892ce05b4d7ad8651de4b0dbdcb8b69b37f968d9745bf8e0bd56885139b506d7ad06829864cf8d368c6debc5be2099576db6f00b71d97506b5fbdd2bb13ce8623) (s 80 (k 5 8 3 5 15 0x4a5a9ef14f722b2fb6ee94aec1973599827d48b4433cb38782de1bd7354b6c15ff89fa6c794131a226677b4efbdb34b43be99ded86f878568bdb87e6787a32b8586f014513c6eb59545108b675d8ce6a866f6c9a2e63fdb5b642e59d8a6b8db4405f2b38b2e37fcc6fb7b966936f0b40d9aecf8ddc2d342ce69e64050f4756efb99b71853b5c93e359ebb5e27cb493f14f7f29979916fd5d160343bb894bd64b789893b58ae3e1790f38bcd7497cfb71ad872969315a0d9bfab16799feecc64ded9ad36f8c2db67fbb32db635b64d67af1def8e6b26dd8e09b0d5680ebd10ae5b684cd1ad8ba5ba9ebc59c0e8959838512b22729ea0afa49ae196660ce4b) (s 92 (k 5 8 3 5 14 0x393a2cf6b5eace7584db3bdf6b5c685e375b3dd16ce05b4d7ac09a2f94ad7a02026cac3126f36cf14f7c3e1970fda79781745b4da2e5aa4aa633679b782ddfecee58d735acd12f35db52ad95dd1b80ec329130da25e6bce7b739494e644d87495cf722b2fb676133adf38c77a65d18d573a2ccb64c2cacbfcc09d668bba72b5ce29f2fd5cec1e809d14d319bc348b7349afab0ce5f4706629851419d25696c22665a26791772cd6e8f497e03c37f7aee342e4b) (k 5 9 3 5 16 0x325df08e39256bb842defa8ed1fa9aee03c3eda663d96b8fd77a8ea970135f8ee3b3402bbad0ebccdb702f8977ed71ebaa78c02642933b7d5257b678aa5deaa3745c28551c19e56096a0246ba5af5973d4ccd3e2892ed3b75f3ba3009ad7ae173ab4da15f848d30fb335357dc27e209a8d6657304b56f590d14bde3474f69e6ad742f84e5efd4ed41361a930dac7dbdb2858a4494701c0db6e1fdde0fe588c0b748cd19fb710f52fa9f281c13a5b0771ccdb511a6d4220da6dda53bcd11ff37ae950f4cd2a1671b1ac67a87c179c917f4fc4c56f1209558d760bcd7a66f22fcd22bca47cf242702c6b4da1b429dabb74a017e085bd754ed513a6e246bde3475dc293556027dbce9036c8802060538575b9a2289df673ab81f9659aac398b324e9d1c2f846d02eefaa93c34bbfe8aab6a64b615e685e04e875e71f35b6e200bcf371ecd0a52443f85b99b37936c9bb6dba5bc9c7c47340592d02f3ce09c0ca6c02aed1d809e68493ae14e368114fd680b8510b38daa9d7aa0ae8a200bb042ea9ba4eb8428c0aa253328099ad0e798d7335982066b320106f52bde033017c70da9fcf969d724f9ce939b24168d7e59f0d46b8a582e234a02e85d537dbe402e0dd66f00475de79bd763)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0xc0011020000000000000000000000000, 0x200000000000000000000400040e000000000000000000000000000) :=
  (s 139 (k 5 8 3 5 17 0x1035ef1222f2a140cf13e0e80c46609855274a6722033cb21aae0c3f819e03510afc089bde74cc6b9f0fe5acd63d56ca31a80a41bbb0520ddd9439ac06f1eb7b85b3359ba7a7216e1fc19982f0f2a1b648bc9734c36853816f70b7bc6825dc76ef753de248c7630eb2e71a29a34f066305ad4acb82264b5823383e2f4cef34eb913e1e1f48b833cb21a561941a837a9a5f89f1356cf12755cccbf4f96f36ef052901bb653bb666a8644ce9d475180b3791379b519180b55385f02269580ecba47ccd4acc3b6cc1bb28d18113cad8b04917049174afd209227e58248bfa83351b2b95864f9db355af7cd2566341ac77be0955a4da39006e4b42bf951d81022674d07c98a75b4bbe51ad5efd59514d26c3766600cb0f97a9d5a8d605ceab34d1c0eb5c940e5cf4ba4752e6901cd74372bf2c0b) (s 132 (k 5 6 2 4 10 0x51b355344f82e354921a0da49d76ccc69b48bbdf44957bc68c72a45dd8434af331412f536dbd4da669425a0d13f328424c8683aa) (s 83 (k 5 8 3 5 15 0x4c8569c1bb90c909d60efdc12f5a922992a5022cc0905671459ba81fd22cdf998d8af7972665bca9bc3aa7ca8cc4994d159e7c579854180de1b8cc3af555615e0f336de4bc5712f4b62b85497760116e9ad8777d16f0b6dbb93cd73d2f01b299f2b45806148340a474531bd62cc19de51bcdcdf6c22619b1e81c897903ff3126c119e272baa16e5e0cc0b027082ec02f840cc52074bfab85f6cd625ea3a2cc1bc5312d16d24173eb349cddbe6d776ce29b9049a2d3ad4685202f7055e38e2bfa62ba8dc21f331d4d03c148fedfa80cd0b1672a6734f519759ea3975482f354656bb35b84c899ad1239fd36b2e5de6c56b2e7bd3c2779addd40580e4b) (k 5 9 3 5 17 0xd6c9e8c727592453f259b84d99245372f2400ce9267f92cd63ccff2726b36b759692453127894a76230b9fab66982c4da1405c2895a00678902cf6a3301d522d8afa1d615eb3214e83261aad7668f0431266a01e914bc9d312d36d652b22e2400994102489b4898b392e76dd77ab4beb845fd2441262b7af9dbe3464ed3ae44c59e248ba30070c50b9bac2d77c27ad06bd1d983125265604ea6f87212c57126937afca8af8992f1817899272a9dfcf49fca90cbaa92d1f6f279d329a9dce804c89cadad026d99ac8ba666f12629c195833abef9f67d1222fd244120a669a66248981301a6d0005c2919d0f09a67d2ec4adf34bf5f28ec4ae13a3b136c1fc8198b321a3e47dc8817c88af2156dcb7b34c0983314d53b3c5af94ae9825df36cc291998ea698d123b334bad13c482ceb88cef29348be7c229af2819a0c944bd4d75b75f9a002e7560c92c9616bd6a402605d4d01be385f3d48438515fe62a31bbcdc6eb36cfd5ef16c2dc1b814d37cbb0d205b0dd54843b8edc76699001c96d903d19c90a613d7c35ef59ba35274479b141acca6690a5b9921a337618c099a4cf44452067f2d4965d7bd0625de6d6d96dd2f58645bf566932f061cea6f554df392c57126ecf15e926d2ff3ccf13c2cce1553167992ae2dc16c1fc92b21fcdfe3a7cbc1846379a55e939495a0c19e24962b802e013ab060168b43224fa8d25c1678dd5d68b375ae603d2233a1ad3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x80011060000000000000000000000000, 0x200000000000000000000404040e000000000000000000000000000) :=
  (s 140 (k 5 9 3 5 18 0x1336798414051bf9861ee297bf46d7c3f27dbedf4fcce8f86de43489a0fd45263b9a7ac01e78cdfea3ca2fe7499a7c58ed31da722d98fc6981ee43457fb94f5ce84d6b6ca171ce468f01a2e69c96cb6a90b5efa9a8782a731ac79a2f969d96e974598745fff4c3e2869d9e6719cfbb74b451ae96cf742411a9a0daa6b59a7479d79c02b79a922fcde31db6771d18ecd779ba9b379165a6b5c2dd2221e68a453479ba5d16630270b436e16147bc6886d77f6fc473af246f1e9cf0a07e40379204e8993d35f9edc499ed92652bda7381f8dbbd39c310eecd38dc100bc9516166324edfbb48fe1b7f16eb68a1447e5c3b780dd1d14918ca6bbff14469cd074325acbfcd1406ade0368b73986c06adee76a684d95a89c651da84f0b16ea106b4b7e1ad5adf2ea980d4ee843ddc69316b41b55fcf5ca73a1c2d7ae890649d1a525ef5e6d4a5ae3e9a3c0cfd1d07e37dbef79a93e48b787f75bb8a1d2479c13a4db06b71b578f7d5099c11945bbf52a2809719a6a69f7024d63cf33c25bc11050d56d1734cc6c3b9b390ac96af3f59a827397268917a95ef4ab6bf702ed98a64c5ae16f530d2d1f97c92ce8e2f6f6dad423f4a88e6d0fcb479245a7341987412bd9268b8ba9ab796687b544e349a80d3e61a6b86daa6458eda9b45b0f8661d13e1748fbecc09c9228b65b807eef535f50f3451593ec93494fcfa96b41a75b5a1643) (k 5 9 3 5 17 0xdda27ca25a34e5a0d77c8a71a983cbeaf323ceb2f46a45ccf8a30f129c8a390531db5368be1c28a61acb29dc805c19f8d6a30466b5ca91f2b44f7e8e1ad6d73344ba5183308be6d1225019ed21684e26ce66bea9ccdfd4b5a2d15a45c1935fa7ab42c36f1f00922037c70dcb7dbedc4f4495fd539f1f6b456cb9c8ab9cab9d57875b7469cda8efd4669d87e58ede3c95a833950044c9225b5a1695c2de3c96ed1a2565c355a4de25e664b912993c1e76cc8749c2fe9caea3ae537ad292cdd7343a3fd56925c204cc6bde45d8739f3a33b66a36a6e116935d3332df2c731a24d2853e4779b32f77dbad02fa97ae5997b2a5644c53b5a30798edbcd6ab5c8ba8d1e1f3466d3f4ad7f3e920c9200d923cae1f3ca01a05f860d2b15a47a67d598c9699e0994934bbef2b251a653ad34c939ac799a5c994768f064d1a72b95a779121f0258f7596abad39e25e41dcac463ce922721836884727b5bad0db24c868338a60b48fd238fd5206ed1aed5a5e0364a8e71faa406a966f313b2d555a6f32e76b194278dc80ccadcbf523b031a94594a06749f044c4b42d06db74a77eed4d6f972cc683a50629e94186ccafd4102603220a8ae0cf6bbe0a2045c60d698735498da679664eb72fea01aa6d8650a67ca79c1844f2d526770035a774a1b2d8ae693bf92f7d532bea026f35ef6a75eca832bde0961973f975e65835ae96e5e9467bdb9790772f4a0aee885f9017b2ee5e24c79e6501a779c3f39b0128089e2d654195a509619e3a0c1ed6d941bd7ad3349dfb580daefe7ade9d665d6733994aeb9d580e26f5453a2eeb))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x80011020004000000000000000000000, 0x200000000000000000000404040e040000000000000000000000000) :=
  (s 98 (k 5 8 3 5 15 0x14ce78e8539e3bd319c377dba48475f2ce5abc764e0939e272c8b89ae404349ae4e33c5e3a169351162311bb7d16a4799ab971e233f9ea78a39e8c127497d15cd35a75c7a2e168f7ba33a726b22d16bd745bc345b8cf669162369b4b47cd08dada6b272be2f529c1e61b43990d72f46c3a9b0b5a969bad7189e73e72e607f25aa7bdadfe1279d0b9cb579cc74b3406f14e6b8506511268879b525625a2a7255c8d5a2d1773548d3639b05af53674bc683ceaa4b) (s 122 (k 5 9 3 5 16 0x64f733a0e88cc4f94b3713c323aad2a3d7e10461c5306625de296166fb75208c1979f6fa392f32e7aac3e662ba3186e344b3513c972b53586f992c68e89993ceb82a7315ba7c271bbf7cb11ad30e62b73275aa4e8122dee849e3e595c53e54664b839586635c70a538e74466534ebea46b92c47837380cdabbce80d166ec13e243cb322746767d0ee0cf07e931a85fa5c715c4b60d34189911c3304d14746b92d6bbcb9eeb40e7471c2b37098adaaeb690bcfd046e3444e74f06a73844fe5d8d36f97ad4545b7d973867401c104e8ce548ff2f50a7d34dbe41cc198289716f63d39598d06796fb7030f3f329ce6b0cd97f28368575abfd86de28e78358bc49576cb794636db6719c6232510ece29d0d36e126dc226dc93e44724bbcb3952e151368cee57d9e561ce15c6e860e329b5594d4e7a5791394d12fcba1f8e96dba5de172b31b35e0dc6c13d6c573a2d3b0e1e8b3a3a9bc32cf073e0efba19b7d8e2b4debf0addc532cc576e6c3f5f5ee6ec455adf3eae73a0569b54609f0034674311e38e80a46765dee03313de406cb7b6c51ab6cd769b71e3cce36fb2a45735af9ce62cf1e5625ed60b686f7313de4a378d46f83ac1ab413908a78b430689f87634e70b0c51bd5cab51f845354f1ceb7cdd75f369b28df8fcba52ad75ffdb7bdf188df255f1ec27b4d9dba9a2dec09f78fa046091edde6f255bbade36e968f68209edb61987c7401689f87bcdc7cb4bcb74c59e2d2e755c2aab0d3d57ebf374764e0e3bc8713983115dbdcd29e21824c054e8686686c3009173cae8b) (k 5 9 4 5 17 0x3bf5854d0c837262560c5706e44cc8b3c735c3479b052c9c3c288b11b24d18b3a9b4cf769125795896836982cc4b9ec9f1a6d92d2bbccf2f369b9cd339ac33a75dbb7f950ddff0a17e930765ddaf3b48be9dd2bdbea6c97060b3a2f2b7273913ed95df1245db6695c4db66f334cd665867591756b98614537c53bafc690d3edfebb798a19668e24fd76f77f823dfc643761cd6699aaee150ac735bab48b14e8d743cac16c379be29e2e83ae8b31b858a6170a8b29a440fd309a2149be8ba1c976375b93d2260ae5893edbe1862adc730e9a67a785a1ce29f2d6b4458efde3e1113b3d17535069377eb9c7e999a536913060b372dab358563b9e2495873ddbe7c5313e1d6eb745b86699ef32db97f8799a568cc16f374bc19b969b7c83b80dcce135aa66e4c87a97d2433ef585f79e2d30fb9c68a6d962a7f7c279930fc05ae99faa30a9f431bfccd6987dceb5bcda2c59d8e862341b0dece74daf231b47b4d11d0f12eb659a2dda9ac8749ccc5299ed04bc8e89ce925850f3)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x80011020000000000000000000000000, 0x200000000000000000000404040e040004000000000000000000000) :=
  (s 98 (s 150 (k 5 8 3 5 13 0x4e7ce3b5eba1e75e2e2a1660d6d2a56236be1e3d36d56990d7e6e129c6a8d799a88f0bc1af4ca32fb3227526f87086b8ff98ed36e4dd5a687c73d1b65452916e37819f88530ddb3d4c8ba5da9216f70b32e6bcdafc14bd68aa4c49ce78e7374876c93c2c47ab46f659a0c88f6b9c8f38b7da87e1356290e7a3619a52691623e9c7070b9cce7f9c73475926f144ca65c9964c58f0bc5b13549d8e1b3305bea95f0b8a02f74939e3120670f9261b43354c36b170b70b527568d874592d52e0b09a7591a61ea4acf0dc7534a7e418e3ea45a073acf2e2917c5b55385af5a16d938fdd6318f37505a24b1c244d14c033a2c14a118a659074c81996d7bc968f7f4b5e7a0138df5f76af36ce8dc6b5d4d721cd53e822bafd6b6d12e0089b2dd665a654697ebadc80cc83beb71b22fcd756d5813) (s 158 (k 5 8 3 5 14 0x29ae350b24d5ea350b1efc365da72c2c12841b50f8e7a3d4d2edfc32da54765508e26aded4b37842a163cc4990c138404e4abf68969375bf1294e190da69dfc730ef1fc759b185b33a2d0681c92b5456364e13cec9e1d59960939a5f8931cd2fcbcc42d767d1ae4996fd01cdcb65baed8cc879813acd8456a1e18dcb0f0411e6d414f46bdfc453468c6e5db6d7b6cba33371a4310e35ac76b4d024aeb5a17259cd1635f6a9ccd3accaadcb94f6d10c671a43eac95aa8a4bf029e061f38c49846e374d2f1f08cbb147ba4e3ee97263ce6990d4e6a75388b40b0f5ae2ccb45b87ad5561ce16bf1974e94dda9cc36cd324b8f86b44977c09aa6e705ba534f0bdad87cb4088b27e8ddbb05be72e742dd6a7745ae761f0fd2b7b657bfd2fb99db2e3daea0063b76bc2c4b) (k 5 9 4 5 18 0x22270db5545d5f44fb5ea53915c4514250f4cd8c7982436b0f69b5b94d6b98cf0c3681351a3cdd345f56436ab0f63903da7b49364350949bd665e205c475e650977f894de65b58ad9db673215b6746756437512d6b3dabdcc9b33989bb4ccbc6db640ae36d902e257592d56d5b4d95eaea689732c88201385a4c79bc4a9223dae69cb399ab5d46812a84c4608c66c5732eacd4d4464abddcbab3da7b40e4c53a3047d465dd3352e01e6bd5f28918f25337b688fa8099972cc39b4db6d742ced59cb36711cb334e8b2c3ad5a23b7d12d3508edb7334b69b7f05ce736396605dacedbef6d9f6a32c5cdfe774da6b8d01c508604ed4956b92dd7d315d4709c9fde63db1c2ddad7de56d5ae5cba603220656fe14dff87cc4b14967d9a9383a5af01ab5db6e76adf67464b3118670f24f0e699edaa3e2f21b90d04a8b40714ba6e98a5b6e8beacd71bf3423db16bc2d26293128cc47937aba5a05e49d6896eebe49eacf6cd3c58fb5dd4b3c4d111f9648dc138918725cab5c45802774ccb71964b214de6efd69ac3ba720f715ab5a1eb356f6a2cd9f102f75af34e4531da637dbc7a2110a73539b0f6b0cb1d15adcb9aea6d4d02f2583586b587026c5770d5c6d13b1f6b02cb6e3772d4ade24ce6e321b9d51647a9b75efb06d4235a27d3c52e9e339c913134563ba461d6e4c3c48308bad41c5db75c4e998a63db86659b3a30887581301b75e59a95bc3824ec9da8575221626b35b92c30ea6cdee996f637229132c35ae4b32c6b))) (s 122 (s 78 (k 5 8 2 5 15 0xc6c5783a90e6e06014e3692d0a6a45a7094d9e653706857c19d354fd711ce3460e044e6a401a070af00e6cd02b8115221811ecf6e06020a3674cd60e9cee9c2d7224e8ad827f5c36e5362cd53bb881c2a935a74359aef813940e60d1699e6c61a66569d7421383029c965364f05e1834cc05e30e2982853c70e91f88cf09cdab01b3dd0b80877ebbb1efa9b242cd0f0262b587d7162935ac12c5f98a6a90eed5420fc009c983877a1c96ae29aad8d39aac1d8a46f0dc745d0d5270e4c0e46a92050c129c5e330154943a2c15a6f0da6f2a57ae453f0aa8cc47f95583f04e6e28b61a27372bf25870379b2b63be51abe1e0f6b) (s 62 (k 5 9 3 5 17 0x3a46691f597c94f769958b28be9a44d976623a1b24cf19b5411b0c08ef9efac91eef9921911c8d9af55b0dabc2ef327dcd12c52234a304e3de134af60d61b5f558532516f57ce67bb9128b72e79eab4aed616bcdfa604451b89f23b85e8bab6cf8fcb4adc6d951a081ed12f2ea6b9dcaabc72cca68972c813aef9946e02eb88ccbb8e9ed51bb0d999c2e8ac16b6cdafcf6a5309cb31ade655429926d17661f997622a30a6d594d7a759c2f54f2bc186d38fb56ed15a2cdd68f675a55fbad88f769ed5a51796a35cbeae96d46d2c65a562b4d40674b5d553b8f77f824bce2bd4768f0115cebcb16743617a4accb9575bddd29eceb271fbe5f61a2f3e9be49ca1b95e69bb1dab11dd329e88cc8136db6dc830970a41d4e50d26f517fc49f86c619c6c9693740e2c2ffde44b7e60e574ef461b5795c0cf6c9728b214e9f561fd1adadceb41d701bb588cb315fc42f572cea689ddf724eb8133db84b5aa817112ba78b75abf2c46ed7a3edb99a18120795a93) (s 70 (k 5 9 3 5 16 0x3d7fbbb138637aaa9bdf237c82961b17e47b63842070b44b01bd5e3699c2d81542cf866b7ca2863407535dfbe5c30028ce78b7f257b654e68ca67c9ebe0ef405d19f4f7690cccb0f6a778e657fcf46c1f07d3166ec31a7b64bfbe16c17fbf8d24fc118bb6661dd1bfde07837933cde8c588c1225db76bb90dd8b4e86eb4fbbb333551ce46b0d045bed2211a3256936c3af32bb026ed505bccde3af329e66abe9c73548d6fa2330db0713c9117535d9daec124b55c05a6d5ea48f79e3e8614047889c80f749395f5411eb02779ca3b1e6a52299a880202d8a6640c465aecd37d89b10fae2c765ed8a779bc1867af4601d0a339781c1914c4b14e303aa54d56a4c7e69cbddb36ab5dba569c96b588d2ee2341995de7cf082c5354c0f1e5625fe6011edba948a60df6f1f477705a8cd6a8669cac396687858270ec4c311ed6a924c71856d5f9916e5cc1ef354f9ec523459c3eada6c57b9e986f1d4d0c9f229612988faadb789039932d1e681b56ab394f075961e1649abef8ea3a75ad7960405bf5f28c5e646b02d3bf6b25ce794e1a577985b87bd70b6ab7bb56d368f0305c3f83172b54def83ea026ed9e6d74a3b3cae8b) (k 5 9 4 5 17 0x21b7993c496bf1b27d56c49b712b7bbf50bf2aad8887caeff14d1eb2d592ad79492f12d9a1ad0137ad3285e41eeaf1cab6ed58fa98faa21a8dba1a74930ee374e0b3ca06daa29ef11960ca2db220eba7053144dacc24c2332eaa87cb4964e956ef07b84b7d88f6b7ae5443a68bc192b28a6c8fbc465937579b912d57835ef20858248fe5b5759ca0b0d6cfd42b407597bf098ad0389058b4e8653406995d00e9315cd86475f55e7c6d5ed12e0e59cd354957ef90b7b68a4ebd5756d58d13689f1cedbd543ac813be64b56b9d764f83a32c138555b0da9a6f5c6413e4d5d72a896df7d36a17909169daf5f076272ccaaaf9827031551c69a6434ad92cdcf6f179e40e578b8cd2ae6ce3cd36aeb6cf785be9b5ea70389936ed669e0ea6e2586efa16c700983136c6539ba46685779e2dd8144e7e457e14c278f1f2345815ad39a6fb7289c29ae98e7944e5d374a97811df289cc277ce8669d00cc3cad3211ca88be7794dbc595e79cd36af96acd5e667c8daa55723576f84a3b34e745d4df157d1a0cdb206dc2e86cca2c26826df65c11c8dacc0e1e0df6d51381b49b669364d361ed7eacde7bd50f6ea599d026d8cdaaa3acd0277cd6b7af2b)))) (s 138 (k 5 9 4 5 19 0x3240975c19a6aab56711bcd96550c25f8354a5f6daeb64c4d0dae54cedb07363c56d1117a65713ba8d63c76f1cc6c301aecea92b45be09f52c525df7538595a5730276321bad77ed33b6db6e876dda2e56db69a6835df51e8b2bb57211c9bb4c45b14d0933a930fe0ae61b6e996463fe2db643d4ed7aa6e3d4d4ddaed554f2b16749165332f10ed77be11dc66306db0341dfe4b409e56eb6a8e3accb733db69e4d345aa1eda0b56da7988c1209da626fccb39a7e36bb91259744ce17ba50e56ad6e321d8c4ae3b804ac7e0a1017602445d56a40b8ed9af0137e992cd531b70f12dc775ccd455e08e6896b819ae4ae4f3baf96ded3af71b4db62f93582446ab4475ccb068a0712d0aaaa9927536a6d24fcd324b8e87136b875e8b62d556bad4cda25aae64b78e9b6c40eaaf99ed33ea9c990dd3a9aa9e7235d245f12be67b6e82595d530da436ad920444168e04e4a69917678d46da0b43be67b45fa7c08d926da4b0f6b5734e6bd4d7764f1ef9b510c23b9cee6d0529c6ad92b4d55cc4b31a560af348f9984515d226dcd4e10ddfa23a660348805c06d17b4d8b45a4786d0a604618a28338a64a631660cd2168b2e990b5be20d76675ccb07e97601181d711e8d6a12ddf256081777c14b8fa2e0ea685712eeb0e6f5a8dcbc9bf3c0e3cdb6db2a0dc3f069b4b680c4f35818b3db247459b9be5f012d16df79ad16f98331a56aa040a3522c51eb77ef9f1462d56925169128b3a69b40b8378a6e41cc7bb7dee3ee1152b0e18c59aaf9f45355963ad5249bf2de6bb8e1f6d9ae83668e3f2dab0db15deb3db3dca6df34bf33a38e27b8ca687331dd68ba35c2568ba35c2565358a018c27431e0240b99d6bb18d3) (s 130 (s 74 (k 5 8 3 5 17 0x62f29a76b9c6daee1ceebe07659ded55aee20ab41039a0d5c87324ed635d339c8f7c412439c6d9676db62f123c96fe912f74e3203406dd30e6036ebb8d66b70022d1271496623adeede2712547407546a0df6918e3b9a07a8fce60f43e134eebce6721ce7334e59d73c4d72ebef32c8f01c134e6b5da2701b5cc068911680d3b9d0b285d55d3d1a59e1a0d027552cc6bb66e955126f34c1ed42e723ce19a6cdb341b73bed40d0ad7b077ae1812e9cd38c897deea3669e6d12fca04e4a59b276b8b8ada1dd371bcd55e10139b264b8986d5e30eaa16ed216095ac6bb1a0d01f37390dc49cd626bbd1f344cf128bacc27b5836cff67dc5c63da0576745f8d66897020f39ccdf39a2cd699ec711712675c2f40c6a83c8d45af41cf86d0d8b92d2b) (s 62 (k 5 8 3 4 14 0x1093097d474d3e78a57301911722933b13d74b46bcaff269c3eeb3ad95974635db6952bc5cae878a1b7cbcf14a1bd1164be96168b58fbad1b0e95c6e565347bea1eb051af0624d18069452dd913d6835789c1afd229cbe284441a24c066a748ccc67342be01bc66f17a89186fc7aeeb026ca34c3e96d73d35dd2b31e20dd9469dbc9049910e98b92d948824c4a4d7bed75d3bec8cefba038a6ed12dfcc4e247b6036b7603489bd76db59bb444a6623) (k 5 9 3 5 15 0x212d798d9631739c3cc6b178384ae44bc532bbee63a6032782c404f050db6c7b6c67b705d734e5bb276af9cb49b6c790d12e4dd61ddf56baa709813baf2b14b16b75cbf381f97e6b76661368fa2f93492c1249d7233326f8334d87096209b7c1db47d29a663ba013a1b87dd557bef34c1a568e1ec52784dba013a66f580df3cceaac5bb1494b52fca33c8d7ad262d48298219ec50d94cf8780de18258b222918745917636ad006dd3a1a0da2d46f9ec75bd9618dcdb35d2b01f2a5e8ccc604f76c1e56a93b3d292ef22d7a2c3d08c699f2ef3498a461d1d8b92c56917c4d171f8992a1b16a359395db7c4e1e34961ed000cc6dd712b31a4d7db435aa53aa2eeb058aeb6b6ac18adbafa963a93aa2667986d63e0b6ed8a2f12b5e8a599445e86aabb74938c3dad8b11b8d66d5300aec91231f86b375237879d258fb5ea56b0db432c817a13cc1299da4cd16b4c32c917ca05752497a36af0af43aa763edb6c01b5dd2b7dac1db94efd34dd2a78ca45a4a9e2674f06aa489e0db6eecdc71b4abc72cf7b6794c2272446273a1f244e33587836b62cd34076d1057a0c9a134e4b95ae94e2578375b6015c17ed5669a300998f5215f835609622c89304cf7b512783a5a4f891a75853bbe9a56f6a66e034670e8b6522cb35aba0081d0fc0b5813bac6b))) (k 5 8 4 5 16 0x34d725e4884db0bf4b4ebbac112723cd13dafbaedb779baba6c96a1e71d9342cf03c0359ac1edba71baa59c1375ad6ed4e51ece63fda41f34c718c59f6b1be6ba9a2df132b75fa8d9b733b5d73f1dd78a05c80f310c40933ce58b9cb1f34c768571aec72cd92e5b5e4b916e258cf6cfedc05a9ca1b9e0912c8f8368f3aec588c268100fb5e48c9c9eda2da66799dab67e3bae92bb53bb011c909764842d3a3de6481294cd3a47dee55813e4e31aae78b48ee2168d6c391b75d168c1f6b3da49e3a53ba60b5b2cad6271e17634ad52a912f15cb54f877eed393124ae94196dd26cc9365b3a625096632cf1f0a01075c61f54def75a35879541af4682428ccf46db3caf9ed0a79116cc763edb5368b64e0dac930aeffdae46cedb9cc33049d1d176362f2b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0xc11020000000000000000000000000, 0x200000000000000000000008000e000000000000000000000000000) :=
  (s 129 (k 5 9 3 5 15 0xdf395ea35269b2b6a8c59f5763433d597305a75a0dc9a3cf074558b39448e4ed2e7611346f7c45cc66902af0de0757491ce17f99b2f930854c46cae2a879b3ce75262e36b53418c934374720468e70b6f4d064b74186ea097c96e810bc30d54ce6435a685ecdc5f6ed9a19164ac7813f2e2ba365b9a47e906fb9ea93d7a18ba8edf7da31ed5f5be5e88fd020820e467367857f51706b17c9cb48f7a91b6746c5c0b9a63d0e70b51b2bcb88331bed3da21b25c95d4a26b530549a45a0f160861a8fb50651be1a5bb411e048e38d853e1d1508b8e0107766916010a376fb42c078de54e759a6d82c019ad23d421c529348f84eb41b1157cbe32e699458bc2c523c245a841b9314e2da1b4901a568311ed7a34b69174b3923eefe5cc86f90e6714e47e24341fada7abd9e21a163346697722793479eaa75e173f055853e52bc7985fa877ce002da47d333275b77b950e43854405988eab) (s 125 (k 5 9 2 5 16 0x15bd938b0059cb90a07f57e28de681d458cd81586d43dafd63993857136afa6cdf3f7d6e86f459f0aac7a03e1b2403e547a355a5cc4abb18588da6b2d176ae5f1fbec7270ae26ee6cb318b0de8fb1b10cdfa51f0dd87c3abea9c93ddcd9e8c1b3c41b7adef721945e385ec758f0bcac54fb8831b0dd442b1fac2afe58cf46f81884aa258c17ea1d2d856d23d86968d56f738799e3f49a4ab58639de28f0ba1a035ba2b51b36a2ad36e45b051232ae0ba4db72ef79b2c52a5f92dcd11605153859600e1abee8d46559a5926b4a9e8ee669ae6bb4c11cd6bd72cf32c92aecba5c052ad8b51d13d6d97633af07ae5e6b4ba39df461fc1f254c5c2db2d77d71b041e8f4c7697d6992beca0745a0d5ee69b3c438640a26b381a099eee381bacc9257f2d8e060355bf7b8d23f464b586a3e5039add2744cdaa35a7e3) (s 134 (k 5 9 3 5 17 0x4ce4dd291827399de6ce5c9b0cfc6237ab35be71cf1e0bc27cf56bb646bb4eb3252a8cc72b7b877d1377360a6c7b233ae01482d122a5ce0f7ce972a75129b2a349b679294417c92a5af50b6e6759b2998a68fd4eb2c7373a5b67d2da8cf952ca945a275c170cfcbc8e8b7a675e2a23c519443dc4688df381fd6f638eb6e7a35ce4115f2a738d9e6f9faf9e148266335a2140d7f368f3ada3e4b7eeb789a3314f928cd8bb51b924d985683759a0490c0685f04c6bae209d5c0e0b0cfcdbadc1e76c339bc06c171a409dc46de6c76639668addd2b0547e3b180da2ce2278fcdc4e6cf56d1e0872d7cf2daa3e26e0684629809bf590ed6af391faa3734f95166ce19ad3e51f85c16d34d222cbdbec969a7c2bb77a2510cd186f630bf18ed6e49d0e35c05229ce7e186e36421f4b39addf38859d755fe7122edb721fc31f9c8cb7a47b86ae192dd19ade1b8cf33a504d160ff404f33999a6971a9e8e17ef9e72d4e791b8fcc66d82e353919ad23fd6867cba27e7c382d54d6a1ff404c55fbc8ef6f6dc6673e1e811de492088b181bb7d04e5682bd7c1db508fa242867e325ba7bd790871593f831fe66ba908f59a34fb5ab6a189a7e7c3e4c4df2d0b75b4b99a79ea5e9c1f9b4d6a6a20679a8e98e2353d19d77b7f274045cc475603) (s 131 (k 5 8 3 4 14 0xd986f2746c86b5e9f8c158babd10ebe51e75170c9c351f90ac5bb8f311bd5bad310c64b712ba203035105e37360be4b733ac14db852f26dfd99a74b4ee6b68863f1d8c126b52a968de04a660567dd3d10b9ced93aad31d96a20b85d26528ffb34b438df37dda847a891ee4cb970c67592dfbc587971c0db3f6863f180df2c4cc21ea720ffce962a0391eab1e1358a0f2e74304191c1e5b4c1d764c4699dced4fdc2681cd845f0f55154ba2ef72e18d999ad0eec762f47aa6ddab86e965b609a786d21c0c09f978a136c85dc68b76f925b2e39c4d4879277cb6d4cd372e6eb46b419d6337d5d5999077893ccf9f297355b6786e478d7c3f57ae0fd23da9fde690a669e1f8eab) (k 5 9 3 5 19 0x3d4f3b93aed9f289299f2d374a23c421ed26931f590eabc2ecf37835d7af134cccf95b2bad31fac0d0b5c14f9a0c556bd525eddcc10d0bada65f9377f7ccb349a83af169f28bf2f13d592cb76ee6996e644ae0b65ba06e6759e5286b5b9b4c49aadb4d56b7ee7b4a2f96d1ebb72bf251ded22e97eb70749ba79815adf9287e939ac552f650a81d11b9d0d33a8fc763c5a64b2a5c2e64c7cb8b31e7579b5e6e730aebcf6f8d940ba247690fa98e7cfd5033e685da6cf83f54095ceadd6ebf07b3d7971b64c7e301a2817f0ca34c5231cb118c3327c498d16eb6ebeb54fc83567bd18a54bd9f274498d463b6a30b026d9744f2b1dbf45e52d9e3c21d561b495eb6241441b7af82b9a51bc7b37af75f3ecdead0b91a349ceeb70306a8738595d128c7209b260973813251ac1f1d13b1ea6a8570bb55ba6abe5765a24ab65f85d7bf7803167b9f004c9eb72abe0fe792b786f7a0d1ad0b7491c6beb85709c81e1516a7ef2220ec62304c1e158358724018d999e6d68732b25ead8b3cb9d0b31bbc6266e85a3b5be5f431fea1de090344b56856b48604fcb367793bc92957b618212a47cae0c88580cd36555ce3656c93be1bd8f26c2d9fd400e1546578d8ff3f9cafcb106cc46cf7a6fe7a1c79b93)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x811060000000000000000000000000, 0x200000000000000000000008040e000000000000000000000000000) :=
  (s 91 (k 5 9 3 5 18 0xc5a6b54e3b759c1689bbd299175da5b44b2aa2c552fb4dd4a372f9db07930c99edeae8aeb34edd7fe5de2119b2455abb22ac062a84b6529ed1efe5e55a0be2cc6873849a684e1eecb31be1ab849f3c224d3653b0ff7187980db5c540055da75b9827afca1618d1a5d77983e880370abbce94fdf6986849a6ca761eecb5e6f92a34ca9fe5c6c668d70add9e6e8a8d32a6e3789d2bcc95bbb4dae4a7fe351c169bcad71b19bc066da6ec6dd656eb764bb91c5364d5783f4911cb1f49062ba4d4df235d564b9da02eb1e3d69cd56f345ead0b2a2bacd34725b45956cacb058f391d8cb69c6aa49c8fa61aa947d2c06b6d83f48abba552bfc996d660ee61b531513e96eb2db07d1502af07c9f3f4d24d1b6e3ea039956d5f975bdba43bdd2a0b45e6db76641eaa54da9d968b57804b52a394383c5253fa165957ab0e1fd7363b2e2992df2ea355568d4d820e4b15b2096b04be3905e106b7dbc5d028d92465536adcb) (s 145 (k 5 9 3 5 16 0xe9a7c4641ee69f08fa75aa95e3e4e4eb41a134b01bc7c1d09a385b3ddf9ca8cb281e97d7fb4bf71fbb4c58d0e7a5d8da1f25c18c190da1c972f92ca35fb4fe8e2e818feb0270b3ca5a65fab686a29b31872d4cb956ca55f6965b5392f4aba39b9e6fb9e679ef331b8d068643fadc6d6df3fb77a6978be4dc6e375a0ee1ad180d4bc73a5b5d0d0645cad9a42de2c38d58aaa25629990d99b434bb9a35408bb1ad5c502b5525a45aa74b2e6f4839cd1357aa2aa0ee690c8f8cad76a5d72e41e69daa1e97f5c8ed74897db917e2d7488a86434c7e438e6c8ed3242aec117863b22ea6bd79cc8f4ba2a5bbf6a86630db438f7e529338f4ef41c7839502e4ad484f56e345667c7f2e97a3f2e12e7b1e434c1a4340035cf221254808b1593987e74339a44cbe430dc2d0ecb0416aad29dd023c55eb91c531227f55d38e8b848a91e55d13cdf1ed749f572d1273629c67023332669eafd41914cd7855b57c3) (s 125 (k 5 8 3 5 15 0x3a6c9da69333bda6c9e0badb0514e838dca54db3cd62454f4fb4de614ebe5fbdc6e8e0ac6d3489d8d3e21c79d8d22496208b51ea9d1a6d87de46a5f3475d2541f7b2c79c8db29a8c89714d29f4dc3f432e1e934f9a38e7e5d348bf25a847c9b18e459658ae07ae46636ce440bc8b55af7b332f55b7562cb2ae19b341bf7ddeabf7e841f8f168b7cce4d4ad00732b09a341a654bd96cbf1c52ebe52ae5bd23fcb5b5ae4188d6a8185d6dd3e2988de19564949b95c29d7850bc38a58e8b) (s 95 (k 5 8 2 5 15 0x116b5ebb6cfa4c16579de5b755b9c539db535b9f8f8913a7059bf14168ceb682dcc79b0ed277f85c9d783182c322d55afa4b86a7e7b34e897f0accd86bb68f07ddf747c582db4c770c8ba2ce68ed22cf68b7baeb46be13658f2881c1a2f9f537da63f60447b7392431fa7347f097617d2bcd786d22ef9953d5d9ad792891905bb26c774e3d1f16c9bbd9255ced75a8cecb6666cc8fa618457b4a1cb6d0e22e5918db9d295facce6bd714b5039f14cdc3d06c366e1347535835100778c99d0357233672a8721b40c70a43a2f4b) (s 135 (k 5 8 3 5 15 0x8cc974e0270718e9a126ac38f9b2f9707417cb07e72b7b059cc1d90d0e0cd13ca86b6db5cf5e186e56e9c767bd2d46d8ff38e2e7a75a77e9a4b4ef91e14162954e53bfee0fde982e00260bd20c123d2db9b2b0cbd1eaf00265faa06898cbd06734c68f32516e81abe182f46346b07c0c6a0e461b6c7a1b644b330d95be4aadc1daadc660b6ac7e1af3e49f7ce48e39d966cc131983e0120e71b5af478f01af0e533ab04c005a663ccc609218ed33a2f5f04263b40699331491ef49b619391a0d5261d6ae1c0b5e3da4c20e00f3b49832765a534602a456d3e74c33198df103038cc6f24c6f5e3496d360b6c91cf1728eb41e091d2b6d31d9cef25dd29f0e8b) (k 5 9 3 5 16 0x39717c1b3bca128fa521b6b82be06ced58e2de9925f577b6d7f8f53d6fa113bfc515edadca39add6f56896be9682d9aee845fed667130f48c98f321b07b51b715a2e769d23740c399a87f2713569655a0d71a176873a5e2d13c7ddf71dc1d59b3a4d2413a2884f7491edd6ecb6a572dfe504844e49b37a6397bd463cd13bc88896a36673546b943d16558a41f15e1523d2984d618f744b77639560b489dad4ae441ee55352a8303d6a334c2d4025c8deef71f2ae8b44f771da15d138c70fc10941d13d70965a2cf96c1e55e72fb689ea1264957d4cd9c8f2bb48f79bc73a5c15b359531db41548be57e6e29307c8d4693788c3bc45446661d2ae76aaa73903cd8edced3a7b5ebb5c8c1e7b5ebb5d83bb5ea2f5a8f8fd5d5b5df1e4348688ca9bed61c78f1eb4e78b4cf87e8de282dc639e3c79231a367335bbf2f86ee3ce94abbc902a19e9f7224ee4364775b21b27119b3d2ec6e170a0b923f4675a5ebeb6bbe3e3307e82be6b29ed0d2e482af5c8c46f1dc745d8e922a64cabe2d138299351d2473378915363a24efd53bd86dcc56028cab9db67891bbead9e55cb9b1f2695086f50a88351a3324c1eb46a41a63426d0f3aab4fac5990bc89cc84ad5957c931bc5d8c97866cdcb))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x4000811020000000000000000000000000, 0x200000000000000000000008040e040000000000000000000000000) :=
  (s 139 (k 5 9 2 5 18 0x3734b0de071cf323d00ba5a33f581a0174b608349b69f9bf1165e52b806b73750dc1dcd64a2de6bf69f322d2fc7eba739a97a017ed6feafa54ee7793bebadb5b7c6a5d5eafad44af4b3af6b8cfde99e1e0c1e96d6afdc20c9592d8e7a3f521ad5fb9a341b122d952e11e29d1a0cc62354fdcaf311b94f06a5e393bf46a30b91e57194be042ae6483cf2bb9e077bb8d12f8db7481c2c17b5fb8c15418df357db5faf12bd1232a4178a529eb36020f0bdcf771a25e75c6502913729b4359a2a458513b9889ae3e18cd40a5239dbf58590dda14933d1c33b18cdf5267436860a4dcce14feb1486d4ac3723c8403192c07e78d05b9d82f5322dc7c37da443374be29cc24c78cdd5cfd5e8f557be2d3ac5a9cd16ffadd0cd4bdca0e46031545a37b03ebc6da44db48b3f6eadce0ba18cd151dd9b20f91f25a9d5a354daf4f25cd79233c81e4b4b77a33ae36fe5c7f963aad31e852d56e971295b264bad275a0f0bd6eb5ed44e0d7fc8d0152dc629f56a31da0f03a638d84313ee8f87e5e64a6d97b7de0f5b67e600a380dc5c47b724705d6f7efb2fe7d591c3354fdf65eafbc9fbcc353919d75b4eb06e57836b778d53e7b3e91e7580d16a7712ff282cd9c335b2b5c6ab6c697524852f186213c2eabb51ae24e184aaada8dc8d2a68f062ea68bc7adac38664314f1d0677920ae4d71b53f3152dfeac8eefb85b0c288afdc280369a434bf2e9632dcd55ce8a6139e7305c5289e53459c67ab4e705ae64998f715f9f1c075b6b681f04e6883b2cbab4b81c53) (s 125 (k 5 9 2 5 17 0x59f454f9acdeef37f9cf8f99db83a6b82c170bd26336cb86de1f9e4a28e37cf23498e6cb92db2ef472f274dee4f3c96b342cd3979f7c1ea775ce968514ef36789f3b498ecb6f97382ca9a66793475aae0ff39a7a4d3e30e2b8aa724eb37cb3323d2d6695761c1777dadf953a6e0d4ad6690dc6c0fcb4b1cf2d83df9b0cebb1ea7729ec17cbf592d91c337237349a7cd39165e4bd5db90ae5f2bb015c2d9ffb90a54cf85cb105d8f45907b72cfa2b0481dcc2b119b3b3ef50446d22d0e734421f06935eb9374543d0e07fb50faa54eef7d7b35ebc9e85ea4abddf6e905c8bf2c6fa55e3bbb0c3a4588d23f98623cfbbb319e8f738743df951d73c8be1864f8193e4f3d5bbe824a7e45856fcf922bc5f242f43916d4e47d360b92e67eb7b05f939cf68fcf1365bdcced3f177b04ed2594df26a1e6b819a7ca4efb6475725a95f9697d35ebc88e17e2a21634ceb01acd1cf8d1a3c178bd46ef7259cdc65ed0de977ba11ff5e2d33a1f49fac06f4c72878e48bb2675fed21f96f7ebce6a6e7f5bf019c3aeb7b0cc558acfbf4cbd828762d2725c2668041723c5ee6750f3ae143dd98adb6c1d8df530069a9917a3d565ac3d2616a3) (s 132 (k 5 8 3 5 14 0x32d2157d28a9d7358264e54d6c53464af8dd3624b3ccd55f49b1d6d8a7537cbb5dbe4c957d8cad6614ea6c273b91156c972be3e66ab64f69be3c9a75eb342c92d3607cbe3cb69bddf47948731ae93274b358d7a4eefb3b429b01bd969cd6a0d7491bcc6a135e695daa17d1b3cb3e516daac6b3cdf74188cb699f53536869de64c06bf312d2e816d1cff777e30d07e5cadb3f934d8a18d0b53a9b1f2c531ae060a8397cb39b558355e5cb146a3f246c339a05eb6c8d0b21b73a5ada63b08372bd5460ac37ca3afcb92b4c1e8c1cc37f1da60fb15b72b3af868572da8341b0ccf925e1556a3) (s 153 (s 91 (k 5 7 2 5 11 0x316f9ea30f8b7cff551e21ccc62018a356aa1c8254d81e3e599501ccc78069826364ed5b08a213c5adca1b0c25bbc51916bb6132623a539ad401f9714356ae4b7c077826fb68703418e67ba0aa8a55f429ca470e2649e7881e7bd5637d73f8685723a1e26b6ab34dce91af2581cc6b) (s 73 (k 5 7 3 5 14 0x3f26a83a532e79703342a4603872b151ab190df2556239554f1fe45481301f2cd719e6695bed21a61191b1769bafa53578719a0f464911a75a3c2e287b4b6cad8220c68f6f821b96898d17273ab0763738c817f1a30b8bb18cd30e2867b687295369aec60d35d8c2eb6dce29c0fa691f4af0cd11f98026dcfc95351964db691629a4af32dad551b454b3ac11ae89a01c41c8fcb) (k 5 9 3 5 17 0x18c32cfb0a4795ed264ac33e64b35070279701a350762d192aa8d7a5cd9f5e294f66f65bc5daec46d30abf8d83b14d637b5e30d151427859e4dbfadaef8f95a4795341b9613426b9d3854d6695286df30dae584cce86193630a4e567922f9edcad99dc0d3262e5b9f176354b9e99e2b198db049206dc06d8ca6e7c5df6cd6d0d25139b751c5aa599b97a35728a871a7c5d8ed76d372a6b91d0dc4eb3606d63b77321b1f28de14d9e3ece69df0a6ced76ccd16ee8ddf68108afbe7b6d766cf8b14a9cf36bb6e2ed508cdd70fd1c0d995335755235757d0278e6bf2c32873035632a4e292502a1f2c8d7835a4c72a7b4f1fe4118a98f2cd98a7000d53d0796bc064fe086c319a6ce1f0d43fd70d26dca5cd1335b0f869cd918521c86c8fad4645d560343712eb6dcbd58cd25c1bb8f83b49a9cf3db9c531cc8e1c37eae6f9637d1aa747d232394391a4e948f4a47c1a02596e67c08287e7d0d8cb537db4383cad9211d49b150d41f934cd0fadf6d8ff796a1c25c5f80bb53fdb8cf476bd7aa5a9c8f8bb5301343b90feff201aa78284c96a973043e1838c2659f56c5aaf5ed4822287375a9de36b537610e07f9a38706bc7cbf9701c8e6cf50f82af01cdc2f0a18cf07639d85818d35341917ebe4fa25a107fa1ce0c09e670e1932f74c5f2fad9fc2b41c8cf6cb1198fd1ff9170d96661b8cf9f65a642a32bcdabe55571c0c332c460d7c37e603))) (s 146 (k 5 9 2 5 16 0xb9dae470c9310906e7e2a42a23aaf1cacd6a9dcf264edd239ea4dcd19e4dbbfe972a67795a5443e499ad92f3586750f4dcf9678c9826b454808dcbc9a474447559ed43c96af45b2ce9b9f34b61e5d8f7cfcadb9daf6cbe6a2b8598d2a79cdd2fc71a85c93519d629d6e134eb48e7e5266cb5d7968c92373bee9f772b1fbb26b3250d2dbadecb1a6c66b0f52474135992abf1b6566f57a8c7dfc7992ae3952752960a13cce8c3d07959b3d4e1e76bd7de18fcfe1a8c7ee03759c33cca31478cf70e725ebf9ea0c7806983b901a45c331ca8d098e472aaa7b53cb318247f0d268d0d8fc066b90ee1c842d16f9eab2198db3fc32df2cdcac1dfae9213537cea4b99c2aea3a9f57a36c82e5e08703ccfad6e3d30bca6f9e60999877331cc2fa19adea11e4386a108f351fb7da931fea42b6a7a3beee5395e77d72b727e723b4ddfcb9a0c07935afcefe23b9d4de5c39a640469ea507e7bed7e6a7486990ce6e916d41a99eee4438e70301c53) (k 5 9 4 5 17 0x2ed39aa729a45fc1ac353d57624bada8d5f5f8d471a9373d3cf2dc0a714ff22ad4cf69ed6a78c81ee7af8515217ced6b936a645a28d05787d18be6b9e2df9ae4abc8ebf49d4d05c6350c762bf425e9663d7eed4aaf1707fc97e7d5c943a1069a9853c50f8301aedd4e6789e5e6435cbc59d598daa119b3bc926ab3e496bb544ed726943226e57e5aed3e7cb45bf8c93390ceab3acf363d3bdb9c5326ea1e5b74b0a54de2c8a41e7d5321cc6b88d4f723415bc4f0778ce33c4f2ccd0cc4815aa37e7d40c1321eb72f34c9f83b5592e0fccd5968d32b6a70986124ebe014e2756d9966710f39bc36cc0cc68538a6bccd43834079a54ea5eed1a78a1382464f284e26877404d9084434d4f9215effa4b88bc5d9e0ef19e277e66466b40994f5eb9b08b763f335cac76895f56aafdd2fea21856033da07221ad008cd48de8247840455bc97e49f400d4b35b67f3e11e1403a3099857497244d1bd019375a65eab2dee8021cd91da6cf2173b7122614c07259e6f312a1ce378a2cdcf20ee2956cc59559f0d5b98ad4ee65f33b274252ce6a0ea806233da470508f9ddf6efb4d8ec07d5824a4bf58cd02655db5a35a0dcb15a6671b9559e73bcadb1fb73f2fd64ff5f2fb5b90f7a7199e756935ce960f5725a9e8c0675e674f4232efb4ea6b2ae1b77275a5b73d4e07a22d461d473a5b2c767221377f5c8fefcb01ee5f692e81d6d53dbbf9047e414e29daedab))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x811020004000000000000000000000, 0x200000000000000000000408040e040000000000000000000000000) :=
  (s 132 (k 5 9 3 5 16 0x227188981a24860b4d9f791133e7b27df65c2993b1aed9eea36f99011b9c64b937ca8c8fd1a354683278b2d9324c93b2f2bf5fbcc8a50b4dcf964c36dafd668574c53c6bb1c8f16e42a89ad564e7447e8caf46daf7a9c94aec10da6a57d536645e851b6244f146a59cd1ed8b496e2de2fd7448e99d8b27e09754e8d3ad5a4cd845a88151a79d97b59e556d96f97afbcb3d94fba96c97bf8a6a869d596a50cdf25354f4278d546b1cc8b26a322f16494dcfbd835b2b4b9f8b2e078a45fa4f11274c7742f991f0046e97a331dd7547521241fbadd4b6ea8e6b18ecd12b23dd6915f047136966b2e6d08f11a234afe236c9d9eeb6c33fee0b65bdd20b9a6c86f951d9669f5a6627b4ecdf7423c428cc9d574b8b6d9a572cab51b9be4299b299d87cce79bf8d54869e8b586dcda685301a7cb2f0a5cd46f9927836765da4c15e24c15c36916f999be3d2f43052fcbc52896c114bccc176a59664f5ba7dd3d345a434809fca0bb52c9bed7a714fd7c9459731b49be116f6b26eb323fca032db251bd33afd4821146d832725ee46fe95ec9248b4f2fcc9d8e73bc3392c51bc834d9602b2e3d5f311f8de4cd3b1f96e861e726eb35075c9116e9b3f3b90e4689a6e29f9cbb2c70b4c76936f95e367ced32675e8d0b) (s 125 (k 5 9 4 5 17 0x44dba857299b859c99176dd72e2364c52ef248adf0a38a351c9cd751db6cfc19fc22725a45a8a1b71cb8925753506e57536884bcdbbc4aa9b35dd788093f1267e1536dd7e0ced26d11150db895d2910a3f6dd3ef69bc699cd6ab21f86c23fc9730c6145a38a656e4e022c922d26bd3e9a55e8b9255e888ba198dfeec921b6daaf35e8d94d6aed4ae5843f586fe5a144d7eb0dd44d391f8d3490e6875d8c69e245ef681fc7cbe28b8a42c9badc30583b25baaddf934321aa9169582d33d023e19b26320391a3bee9b3b5edd7ee99508cf66f01cce86dc51d8ff36dfa672b7700a2c7893714e956ec072973225160982a6f62f8c95afa3d522cd988d4b8cd91f234127210eebbdc93e12e7cb20a379b193e656236c417190ac8b55a47e6f48f11b45a5d93d1c0c54ac28d9e51e7cc46d37ca01f1a69738a683756ce34cf875e20156c2d9e01c3a146e4e28e5acd9beeb4bbcd521013e8b0075e3a9b6bdb39def4e2685e4b14e47f36d70ceb3b90d9a342ecb) (s 139 (k 5 8 3 5 13 0x1eb5b447a5a0068912669ebe52e7237575b6624e4364ab9339ca9b1c81cfcb1498ebbc4a16ef8667c448900cc6f99a03c069933499726755acdade8033fd1b1190580d119d024cec70be5ea6744bdf852314f970db632466198377fe2f46259ad10e4f2b95a5ab5e7803b4d6fc069713649a65282527aac665b4d361e75324aff7caeb768aa4ec7968995fee35d7af39bb086d3448c90326453) (s 146 (k 5 8 2 5 17 0x266f9d088f06cfa3f5f3f1f43cb0512a5a63d0abcfad7a6073a532e2463f2df3fc85110bc5d0e4d0d54a71723fae9416a9f4331d8df279f1d572471a55c28934285cc9606652ba5d3ceb6e763d26f20d3059d6851b964b0df8ee7a67b6b57f57e743ccf0f44166abb61b98eabc829c3c603467998542ec42e2e7f908c86b9fe5bcf32bb439b51d7c926edc73cf8159700233e5010dd28818d11a537263995b0781e1305a77bf0b2b91c272fe3da8c76983eab55b07f966350bd1af421ba343c14c60f9649aafc66cc169b2f685257c6623738235e8a40e663cb0cc9f81a80ed3e46ceb6ff1d9a5f8d221b128c325b210b21ba990f395b85cf4e214733a81c53) (s 135 (k 5 8 2 5 16 0x46548a69abf393b8dd2d46b5635e189080b556a9ad552bfcde293bb1b9f2f2c73552bff148dd803dcdaf40213adba7e119321a34c29e33b5a0dcd5d5b5db6dadfb730a7aa55cb6847c7b5973e5a877a0f4c1b1b73d2dd5f28cee828190ee1991b8da1e9603bfec17bbc65c681dda8d9a17976ae58a0b6d99c64e684e04e9965fe6ecb181eb37db9aff2691b69bdb1698737db3482dabc491732bc7bd361a138d43d39334398d6eb4d40f7a75b6d925e0f72358e8664e072ae49bed69b89f334dec6a5aaff77609ec01643) (k 5 9 4 5 17 0x96ebfc00f83dd52bc72aa749aa1cb2dae7f96f2988af99181e5b5cb1a7ab21d68138d4b95b5430d7b69bbd172460922d0e342603aa1198f6462d3335aa388c60b60fbdbfcfeb7263a39a60f0aa382d3123e2c69d8e1556a2670ba44252d3056aceb65ab5fc664f546bc205be509c01f542ba138d03d46934c7e21aeb96d1a7aa84c06e588c7255d46244f9b6bb5907b525614fd748c1d6b91adf3a5b8b4abc7299916a3aaf149b18ec609d1607a0b6b1e45f8019279606d7a1664ca6e82020f2eb9bbd98320174634cd7d640d382f8bc49242994d61bed90141de99722c0743b1c97a90cc8f0ad2a7e6e65f2b14aa3d8d546f9200c96ee4c8345a71b60bf1a1117c9e3ccf67c56201a168c52d42982f8f01a35e9264e87e5dd7096a35ba82f78cbfde598084355e5c5df7700907383cd496896c1609dd7f79edf82d3ba59a39e2e0fb1817096a5aeeb7780574033009278f82ec6a58ad7af85e366975b71b8567bd5a5e3d6bc15d6f56cf7a3b4f00bc86c16ab519e3f2cd526d37f2eaa334dd0803de08cc992786e9c8bcadbb6dc49a7f1c5b52d33ca82dbc527e045fac739261f91f1fa321a078d3cb82f2b366192e42b8ea85327a5f2c72f2929e50a3721a440792d2999e2eeb4d7c92bc404977434e17c889429774e874995bc4a662344fcb6bb426a4d5b93))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x811020000000000000000000000000, 0x200000000000000000000408040e040004000000000000000000000) :=
  (s 78 (s 122 (k 5 8 2 5 13 0x1520b820b19a1b70773c7e01f2a0a47693ca4db180469254b180c27ea07909cba725da5c01d19d0e97ef0a23014d9b9febc44e60ff33b3cdf807ca91b57cb67bbed28ce8b5489ef209b5fdd04703d1a41160743e516e64725e41c39b4d7027a4dd20664a2ed6f823d3eea5b149c29fe6eb82da2f2b8a6ca278115cd3a7797ed9b1ce44970a6cc93ca278114ee996f51fae2791c5729b25daed0b) (k 5 9 4 5 16 0x64c52722772dd32cbed9b5ab85bb45094dae89c9c2a67d745f6d936db867d410e9518f37ca30321911d8f7c7b79ed3da5fbc2f6492d28e4f16a75a45b59a87f2a53b4b0f428daf96c4d20f8a6da053b4a17558f34ad32d44b7e94845bdbcd8e5f96c16114f1374775fa9df4420d8494a7268a1fb5a389a14aa518f3b4b978a79582509479b006bf7127ae8ae734c94ac071411b5514f5abc299a4868fae13ca85eea19aadaa4a690ef4ad0b859bcc68350bd5e15f94b885a8c799a6fbee38eeb50bd5079a281d1980db6f2decbb4ce298ed43fe90bce6898b36623d4fd500e61774c5079d10d75af96e07bac7375e8e0368b166e4c56e1793853ea1753359a5b982dae00c926cc730dca9a3f554a3daf46ed313f0405a71fcefcd66c042ba8c79db761ba84a84de76a6dd344536834a77b5eed29c3cf87c91dfdceaa31140a745d8d4ba9b534d9b5870b6b508f294993bcca15a737efdad2b9c8b3726390a14d050a2338a417cb218690303dae1766eed1cdbf3ebe014a2ec6c94bd7be8fbe97690fe01401b2415efa36bb1c52eb1a77904f996d6a018ed11b45d8e28d353b9aa5e2246c9d100c68434cb6d10ede1e8dfa0ed11a542dca01233014fe8330b4cc1681cf96bb84dd374e50f342c76db7a64f774b8be7f9c6714d09993)) (s 142 (k 5 9 4 5 17 0x696a706974c9e9416e19165511ba52cb0e78355a8c9215bf4844584db2013c751d34d1e7e5d2dc0f8523792449b3d198cc6c503bc1046e969cc70a0d0e1580735af45e5a13160340696d6ad92c1c7e58ad1cc9e8c6adc28f5305dc3a401f1c9467b43bea5c695fd729b71f7a1b1f385e344f8b26236c99cdf6b8c3f9b782d12f5f848a003f2f320473f1fa485a3c1dade1ba10a09d4d83f069150d5345b8d8bbae88f3c571eea378a796434c318764b36396a350b69ae54355b511cadbadb8d21ee9e04c292a7dc078e8797e36f3b91bf925c314dcb0e64b746021a1cc3c17c36c7f4b42b0e412d37db2b706d5d2c57a2c56c57b001ca87bb50b71c0c0b85a6c02d3f0f510cabf78579464b33824287391a142ead141395ad4f869b386c9e07b96b9448f7538e4f4c99a5c530e6eae7c9e6ba4d48a7438182da7872b60885bcd85a2cec9d6cb06a164b40fe1c5304a3304e8bafcb6ac06a84afae3973d0a07a09335e4ec598dbeea7d154f06d3402372def15154d827ea1dde988d0ef4523b5e1b25cb8ac9d0db1ea3372a1f964dde3e8073f213483f7ca5c8d98f4bffe4b3df966cc7325e8c63bc50a318398ad4650e06631a7491083547135d48b55be1af11a322835e15d55848fad4755daba41237bfc8f744374cdd529c6fdea3d015c8c12e301aad62e063556e1769b2437cc76936be11614d4663751ec4db1bbadf36bd8ad4c68f351a8d1da24d5b312b1eee8d1ef54d8b131e8e3374076be4b3dba771a168dada8f342f85a8571da85df3cdad7b121f8ce29a13) (s 122 (s 70 (k 5 8 3 5 16 0x2a68130e234b985e276fb929c6e074b77c9232b6e0ed3dbba5229fe79303427afa86ff0f69ce180e870993b0f232925874363c92f79258785e220f690d13da1de467368764f2f0799d1d4d4ae0b4d9ded01f9006a57f501d0f86034d8237cb75a1c25b434a9600ec1a81762ebe5bc5381c16cba30f1aef9196c9de8c365614362ed6d5fea1bfae2700f43e1f8dbda31892bcef6a324a2924f67c5e8d0e61bd4e5b60db6d893704a1c0d69f28922bd4d11d4dcad13664d604505f8ce6e1e16068445b4ddd9c301b56d37f20754f97d586dd65d7c6829f55e3e85a7bcc93556093d514edb69361b9f256e8063378e8caad2bc740902d54f9714f2ba2ea69de7c764803acd8ee9c2a79350bc05a6b378f222bc95aed0b) (k 5 9 3 5 15 0xdcf5e2555d46f1e87c08278c08a6354f1305c78276abd974179bd661d14f8f65af99b1d4daac8709ebec853f4a87c510bbd2f3bcd56e4d5b24a312c57428dbe5ad31cb2f1e29f9266cb8f656ad0b15a27ba62d79aa48e8472e36d0e255b458b7aaff24711af5d8d977399b656ab2fa886d06ab4da26d481143351f923c13cb5a6cb7aac9cba5239c6da3935f405bd5709f2516396734f5255fbeed5792377ca14964315a87bd7194c851eb62f26cf87bc835f27a16cb44ecb519b964a8deabbe77903fe59689f2485f939756ca248c118adf1e668b9a69582d21ad485f972bdf6365ad7b2d9705e3bbe66c9d0b57c6ae0d4767d21af7a1f609b76b2138f7df3d1f91b384a84ddba6cb6ebb560b569d95adb51a7e5c53cce891af7c9c4bf5a5404af38647e514e8bcac26aa7af13e49970692b7434ba6237aa59be6fbe0356df7ecf6337a9e9d41b711b45e574b444b60fa3030b5ba68c1f04b34669360ff07b7afba6f35ab0f959b3f2e131a6cc06d16036492b136657e3aadd6fdf4b6076b95f22fe0ee3b0747072ced70f74d5207ba09fc496eb60e5de945982f5f74f55ab2b366e5b25cac9e78130f0b704f73682aa735e0b3353ab2e060a14c16a9723b658e030fe5a8d51a9cd782dcd4f9d5c0d13e414e59a2d93a214c3a93cbcae29873)) (s 98 (s 158 (k 5 7 3 5 15 0x25a5b586e7b6d23b5086c8fefe0e7a95568df11223166a5026f1dcf45a300625daf4009d4bd5abf9fef39b5b58694e1b6df0e5f5c46164ad5f46e4f6bcdb045364ecae301c38b0dcba96d725b27161a36b95a29dda3d65b6f8d5b6d9a10eab1e689714a15b7b9320ead7aa7a35f89f705ab4ea9a8daad221da7927dd15a754c129ddeb9a6ab669958f345dced64b35cfb8f392d0b) (k 5 9 4 5 17 0x12a6a2cbcc2319a534c63dee9cacbc4a6901114d964e60075361203b3d6885a284e5f57f9bbcc01d56d9ed5d7b656bdd63340f25a172abde1ba256b88e29a26ef11b5b9226d9f55d4db3ee3bfcead54c6c4e5925b354dea26bdf0423c4146c96d2fb6cf42f8ba149dad79c266faae96ff2a84ea2abb9655d5e10c687b4639a72cea6d97ed5f3f5e13289c8453da30e9f1d3fcea8d446ff7b9765de44f935cbeac72b5c7b8e47bdd6d008a12dfbdcbb2dd6de659a41b51a272114c36e131397d5dd3359572b2e12cac229fe5cbeae59873c9b5dce6cb755c2744e4f53bdd4680a642db6d9b7464b311c2e5c719a85ce50f09b47e1cb31a60921a6df0fe0e5a65ef60c7b27860b68a1991ed4a944238a70b09939862e2691f4729edd28be180e5546cac8c26744bb41a072fdd910beadc74b77ccd7ee53509d9acc79b64dbce5c996d85b34c79ea61724f36bd2e13bad92e5f6bb552390169de85d90f37286645fe672f5d358785853e914a7f335c4f31db84e46d539188d938107885ba5ef60534c68a05fc21751db9df53dcb6b829d8edaa72322df6e2de24f239b4f0977be49b1f09bb71b9a1e7245e6a35db6dfa639751a09b2f852b646a5b90d9d25ab16d52996c7ac7988e954e4901a1397c4a2b93c7c77596d1e65b5949bee239b4f0baab4d546d31edb6568e3aa71347924d148bed952c4093367a311ba960d54b5eb1e714f2b)) (s 106 (k 5 9 3 5 15 0x4ad962e721b6864725c6fd736f62c1375f23bd7638db696678f51eb26eaf76aeeb44b9723d51b2c5c2d6abaee9cd7a5b05c7b5214305ec88897eb9dde436858cc7a2cb1c7ee60f460950fab33f96ab876a6cd1cc70a47316319af7ee40ed5dd7c324db67276dbade69addbed343b1cb3edb0545c7e649b4f287d5b16e3bc99dd697733b96a51366b88d13ccef502e982c51cf96765bcdea0298ba76a27ea4b3bdac583534d894726aba6e059f5639c7e828038a5d61ce16b5f2a0b8379a910ed50f7ac56b92cf0216e0c56b163993a1331eaebbe7090da03848093f1e47dfa50d8b6ac0d42503a16e309a0b5efd0c5b549e57cb0572c39fa82d23e86d583ef69b03dad2b9c94dbeee0a6df7b3d4fa306e3668e1abaa671956f83db15ae8b6cc59458e6cfb5e660f852ae4d9c35639daf1a2cd9b24dbc5331eade66ba4d86ea21695772717d1d8f6b62f2b) (k 5 9 4 5 15 0x1468b116dd6c4b35287b52f21dd4258b15b54c4b1774e301ded4522c843715b8780d827c2063b6eb8ed966a315b752de12e301cabb076de7a9917236ef24ed3391a7cb2d479598c56d2d1d56eba1a141e735c2526c16f93ac8894ed37782df25be519c79a8ef6dd00c36dd683a8106cec6490efdb532e32182a5736596eb48f236590331c28cd50e6ab8d29928836744c5a294d4a5d6fd69321988b1dd45331b094af442e1eef26ed539521c2629d3346f6d9a70904fd553cae1314e9861b99a5780bc8d1c5d973372a2ba7066dd6d485ba390d5aad5a25e695a1f2699a541a6f99a669e563cd890b65aa14a8c7cfe5e66dbe6545963cc46ed722fc2d5d9fd598e9305fd6b9dde036dbeb5c46c59375efbbce30edabecf21de6ef62ef9cb785aa5ed4c78126dd1b18b74e062be6a94a3a4d9a3636b8a136d16a35554e612bcd4fc955e2bafcb3184d30c5cd3beef2daa662cf8d9cd9b91d6df268bde269170dc26af7313942f46c8dc8a3bae28f5e56135a96769b55eab09ac5b4db4b17eb77fd63f7d4d528efbe55537ac936176d9f6b92bdaf5578f3b24cbde4dbb4bdec439aadd2c485e0be6434afd64fa052a484c8ca6c537af000db231be0b82325b3c79d5669ca95b77ed709618229b163345b81d1b812ebe395a26db226ea2995f56d9a5b65cfbdd31e663c5edde5021c9b408f3f2c39e6456df6ed659ad715bd4ea6dd7ca15b75c8f47a2726eb65994231676c04aad13f971cc6d3738faa90f46a4c26986e0477ac56e9f86ed12fe5f74dbfcb318250bb182a7d1c08bbe36a92cc9bbbb679eed2bdb3157d7cfc5d934231f9775b8d4b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0xc000011020000000000000000000000000, 0x200000000000000000000008080e000000000000000000000000000) :=
  (s 97 (s 74 (k 5 9 3 5 17 0x1c37c6a728fe446e7ce2d55e98eddce0d3ba1792d6b521c668de87e5ae554c68594dc6e5745b2fa5c1c77b65f4fa18342766e34698f4261b64b6f5209d0d1af3253d9c8563c33f94131acce66b28df8b8278319c8d33f90dec99ead29e8f6dc997638be1ad5f071e1cc07a13a482fa21cfcad1a29f8315ae917d8d6fccb762b67237cb39cf376e1528899f562e939ca832b1edee31f891b982edf545de4f2a68cd768f712ec98adfe3f72dfb8c269504fe4dfcf4cf1e65badf7b6efdd495582db77ef59266e37a6b5ca6f6f830e8f3649964cc33479d1f258eb77df2ea365cdad52346c92dc3d138b25dd4f337df95ae3a9b335daa048a980467c3b1e8278fca1532cedea301b05c8dce755391bc86adea4d130de6f508b739c159ef199875c012a5d990d7a2d09f6868eeca9ed72a049376b29ebf1b9a33aa0ad269f256a8c0195821efe4bb8052c2be1ac7a11482aa360340833b3cf89606b52497c370fc34b90d34cc5986ce49153e471d51c6a180dda29ea13171609f24e6f4618eddaf2903d26f97636b9251723) (k 5 9 2 5 20 0x59a2b457aa487b87a65bae6cf702fa72ad5dd383311b549d0da1bb4c6bc66b59e64f0a6ea199220da2dc678a04a4590a337c0a57cd32878ad0ee630641bda68b6cb91acd9250f39c364e87a264f830a64ddced491d96cdb99cc669993ed78b19ff1b6b33dcc9306b79aa90539cf0d936ba18235eac2b49bb7bac960ce473953e4b2994da1df364bb286ed79ee05b7cad4c8d01725ad7ab6338360b7b2de1a336dae7b2d73d19853fa6a347c8c7ee56f0a706af034d6ee537e96fa48a32e3adb08cca8935cfa600f7285eab1aed28c2a3a54b02d6eb242ce961d19d9287d37188f9354846bca3b6dc429ec280d6b993cc62b5d825fc8c5e3c3659e2499f240efc5bf532392783c4e1fd461d16e1d68c7f8d3361e38741ac5d0cb3876143868ceb6cb3284b5351b526659cd5bd08b324d19e3544936948d6f571007b262b41a65b8ee6dd1a96f4e39c26b0f1a1c139af260c1234f52c0992971e5d26d1c87b2361a3362ed2d4dbc6ba2b1d5649e1f519c5663f2f86ba98fc4ba56be082b71707fcb3c006e303d14cbe1a35e0ee6f5236f1600a8d903ccbcb54f0d1b852876503e1b8721b2414c368574660b571ad26ac3ad72a8de56cbfb5f0d728c3bc13b5b37c509e9839196d2dad596d8dab7b968521a996d15ab922fd8ee5255f385bb3e1175725bb3e07eed36b93acc65b46b61d13)) (s 139 (k 5 8 3 4 14 0x1134b146b76b89643ade81d160b29be3254025c0e940f5232dd44946891fca890292dddd947c2c1de9e5916f65a5c974bb9ac7ccd97f4f6123b9aa4ceb1516f626acbd2686dce86bf7c4ea73e1e73dac96002500f3a1bc76065aedb3ef73acb7219b4c1768c86b1dac581040b9de970356f90148e09f51d32c064cd668246b1a1650f608765d0bd48a38ca66a3779d22de974b77e5ede1952667a8435db6481c5608d74583f970218968e1fee35d6a9739013e9693332ce983e78a70799508344c366409834133640b7eabcc8c5dd9325d67d50758160a8433c99c93) (s 91 (k 5 9 3 5 19 0x54e387f207353d5234c160984d6a213cc9ab1e2359b24a322ea93737da0cd071b4d54703869976e65090cb060d6a99498c4fb876a0164343bacd8181edb4cea5c133cc28cc69ee5a884f539928f89ea3f903980df3da9ae4ebc13e572d06893754c9744eb36dc069a9a6ecb69b40f59acca0e5a8e069373269b58635b8de1a15d18f8f681a6da3e0c39b31d548f235e897cdd21cd08d4f328569ad3a75ca3664f943d12c6848261349be340e16f4ebe73cf06408266381b00b698d79825bfca29cca4f5c9d37501ba8331aee9acd266225db874c166fa480d2a664f97c807a8e4b55a8ee93eda1e0db2d4d72358335db47f2465040aa423535e1aa9f173cc98d603bcdad66a046accd731cc0690fc2f12d8293afa44b9503a33c5ccd1740258ae0e866639b0266599ee37a0476ba04613359ba990358501725ae5b325a976bb0436a378da15691ae4b02c06c9fcb48c13315762304bac8adb6ea352ee9b574976233d6a1c9bf972b034db099bcb84cc19a6d2e09ea38ca1047441e679a498ecd6957d260ed2c9bbb253cc5074e52741db1df1245af36209983301aec35af5f0f5e7cf32cc9980ecbe1b476a1bf46a0e888903aa547d48cd546fc506ecc669929e4f52d66f93666f066fb576a33e501e99ae4b81c21992e89c5751dbbfdb014599d196bb312e0b) (s 145 (k 5 9 3 5 21 0xd7cb8a499c964d23e2b9f03c16bdb21e7b21274f4b15b3da84836c7783c1e05e16ecf66c1e8f848b41687c5aac1f0a5307c238d8d082a5969604e322a058ed267d35af14a0f02777546e4cf26ea4cbbfa8a1bf3249d75503c4919e97e5d0df3f17ee04c18d2e477e578d6d7f2a3ceca8697c9c6e57adf716b341bc52cd53c483b9a6f26335cc73b3f854937173437e629148e6daf81ad78d38b45ba5b5341be49ba32f28ddfbc17c9b2d8b91832066c97354664b1dc280905b8c1d571a9205c90dab0daf45562f46cd23991cc6e083dc70331ea37a27aa4c3a0d7dcd08271b8d5226d5188418d1ad137e6ab643c84bb335467a4f87cb75e44104d0c89268a48e64b678b7b051ce4724d1274e136ba4f4b51a1967f6a30d058a89e3cc9508a565bb3548929224e9c901394817968582a971b1df050819cda5acce84005c2c1c1302d738006931abbfeda63ad218c69f24e3356674f6a7048ef197efa5834ce65f9d0d072a798e1336bd0a574b426098aba4610d8a92c0bf270744c5753a472eb24dc091337db1cb1640c069d0980434df6b3172d58a9377635efcd0af379fc9c71fbc817a5897a91572eab21ea6ab53a972ee9466ba902cc98d669d45b2cfaf6cc13555cae7e9c094c13a66831ac447d136f9634e5499c7ae74b426bb6f6d6efab133de4b9d23be6707836dbed1999cd921d28779bcc8b71aec1fcad9c1605ead47f26daf7fbde6266eb40b11de740f4da0ce081026e76cd734b6d77059599655d45afdfd99d1782b7dba2d0ad7923157e3d339ba4a180da8ec52e6e9c1717c321b8d6b) (s 103 (k 5 9 3 4 14 0x25805de68abd9f4f9ede4915dcc2cf92336e6aaddd76933762ad95af921359536b24edf99a1b731daddd124cc49d8ed39aace50767976edfe5995244acf4e5bb88fcb3fa65e0edd44baed4662a4cec77a584da3ad5aa70c75aee13659268eddff6c1e96f8b04314953ba9ad76c278765d47b5e7344d257695381b6d9bf96b73f2ed337ea4a9a8df24b1792b9edcfcbb5e97745b9c0cc9d6d7f54a34666b57cd29e9365ecfb1dd39c0dd9c163b41655c18c18cd52635c4b59e50f2362a4d64b2dcf6bd654625dd3b37cda9cd826e91aec99576c7f6411cf4c9417182a0826a44c8d6b5a24bbfe70f35e962a634fc2e93934560aea6b518a47759fc28a9c8f55b9ed60ced754bba4d3a40a3e59acc9878fdb3fc1efdce6d9fc1823d3359962f6c8a3b5dc8e569579a752e0851be6c1867dbc5c16fb6cf41d4881d66b3235685ea90d8395332d52ae64c26e2d565452f01d283518ad654ba02ad92c1c150764e6b5ae4b) (s 151 (k 5 9 4 5 15 0x4d9ac05930eb7524d19e580d93bb3a957d9ad0785abb7bb386eb99caeb5423974e7207db331abc5bd36bb3e2d66e57e184b48b72bd05a26d257cdd5d6484f6b35689b495f315967c5f534da05db2ecc03a3df23a05ae6b81ee6d305ed2ed0bcab3b16b4daedc084a8731816be2f722b51974bccb5baed629025d3164bbb16b25dac9769b64a4985c5f5321ef1e0f14ad60b12930ad76095bc1dafa9b337180dc3a0f3c570a4f91a28a5cb1502e4bb8d527a6d720f6ba4a1f0a4b5ad36a1dd994f60f463b0e9c3aad7690db5f952aa548768cf3849c5f97fcb24bac775b45bcb1195b5499d7aae5e4e4b1da7c1be98eb4d3475ee4144b75eaf324752634b5d94e5490674c9363a8b904224d418d707db2c7ee59167d5c00b2c8106aeb926c3c4da89ea40cdd70f05b6d04e736db79dc0cde4705ed7abb9abe957ba62a55f6b7582e466a04e7204cb54b9cd5e041ae99891cff7106a45ae4b2595ea5bc0b923a6d95bf85e7a96f02c5785d724d0b) (k 5 9 4 5 17 0x4cc892eec928bf9217ed68b536bb20bc502ba6ad16bb116f17178f3157ae2b65f91bb0e8b58ad44874a2cd115afcc5815ed735ded767a40b923272984c162a840664a74df3b5896aa8dcf957ddbd1947bdd23ca2a89081ae8d10d0ff921a872188c1ddf42f1240dd9dad01da74e32e42507b50f2c233027d365205e840ed6e3e07dab514b0eea4ecbaea230600d32d0992418a7f4da1a0c56b7f839ca37ea5583a0266aa57f80a4cb6ed3812c87445af07a0c5bee6f0838320b84f5e24b7c24799d3b4ed79641f6382fdad0b758a6cadf04e33ab5e4ad63c2663b6e7165e9e1156fc1ddced2f974faab105a3314eebfda84786e2ab79f0c7b05f0177b08ce06037f6b57521875c8f2d0989dbefda65988f6b01b44d86dced6b365aedf163f4669dcd473e65ee96bdf2e4c462d75981a8425d92d8e765be486ab6bf91c93a4dafdaf7496ff286432a4de6c14b7f844dcead76b5c97c362f2ee098bcbb9960ef32e7626e68ddf324e0bc9a875a23ae66f4ef24b4d481c8de9addca77e5ed69920faf36f920377c88cc976edf44c66d665b80fc9bd975991420b14907f98d48390dad8794acc1f2495e57a740d3a873164c37ac0c48f6bf2ed2f99124f576ac92356868cec7a0c5581d6f4820c99ce432bdc99de76867991a935ad96c9d4804f4b0594da6fd31cce906de40b327692e60932ed204ba72b1c969a986df6f172382dc6dafe0ba8f32321bede294949ad725b6d1ce88ef3d12fd8b7fca091cd62b54920b9ed685953)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x8000011020000004000000000000000000, 0x200000000000000000000408080e000000000000000000000000000) :=
  (s 126 (s 139 (k 5 6 2 5 9 0x293a36db6c7db33375f2ef356df6b51b397659eed3b6ff82ea703cba80b856bd678e6cd56ddecc9b3d2eefba4e72943a30f96be686ed314d992d7310311a5dd8a86f8c48c4ecb) (k 5 9 3 5 18 0x134564f39b3ff0dd6f1d6b71ee58f40b5c2f25c026f5965f204e060975a0c13e496bf481345ae465075226d021513c488ce49c38ca2d921ace36648fd68b746e0b8019813e2d9468eb0740b5e251bf9659b7c4416e04df980d46817cae8bf95a410f1eb91e4dc0b5c1479f0ce6ad07874f2f68d980d5ae3cedb4762c06a2d02e07800bca828dc06ea6cfcbbcd72df7552d9263345b986efdb44b8105ba001a334da2df2805ed2d739bbc7b4b8f95af0205a624ea646cdd9e962b27b4aed7678902e0df06e500b06b3c3dca0dd9ad3e2fd204b5f737fd6e3b74a096e1060b60bbf781ad60b66fb6e3cfc817ca6f7ca9725b5a16f34b9a4e475ae10f018833c3e2f921cc544f76e6b0792d6bf4813b7bc8a8968cf150f024b5a6eb414ab8b7b64d6f972497b5a2acd5a65dfc390d0ad62d1448bbf8b660543d2799cda55e4f054a6b58f05782573a416d91da44d469b712724c46a52e97585b8ad127573405d2d289f2454ef2634f826e68cf336c2ee6b4bbc97797dafcea94ba4deb9787ca2b489c8f3935ed6c305abb45bdb279840cc9d8793d21648bb6ded2c5cf3b4b0c27f993b0f27259134707093e17dcf97b5967020d5593d498b9e779f26ecc3245d8493dc81fa80b045bd304f2cdd7f0b0b7b61770125a336dafdd4925d6f06cbc92df8086a16ecf156f76597a10f0d198936268cdfb9a53af0702ea5a5f2edf37a930ca98666f63825698242f02f034a6a3412c3dbe6f32d26247c85e8b586f952e9224d89a2d0bd4bb2b7c9746093e4ea569a2de3c386a651ccc340c0980c26df388137897cea6334e94aebb2a1e61e6f176cc0996dce651e681733ecf1d3b5e993b31266cecb)) (s 102 (k 5 7 2 5 14 0xeb4122cc4fb1e91ee95ed3ab7c9e9422e25eaae56b6a72d9365f4f3524e042e462a8413e490f62516ae96b5b248905c3dae6becc9e835182dd2982d06097d582596c770ae8b36a1e05cf68500a6e626b1e633723ee4d2bb2706d67b4aba518efcb4c93690bd4e960902e0372ecb) (s 86 (k 5 9 3 5 16 0x13345bf1fa4278c752bc9092c7d369bdb6dbf1bb4dc4bf48f349b47edf69e094ec735de4794b446b5e72ec2ee21c8e31eecf0d3a29bc7c969977f4fa52994f7b9b582d2ee6cd2c7bab47ad6680c4765d5a4675254f8f5ce978db24df6ec62b56f6a72609c6fdb61ae034892cc36f1e43d7a92e30c79d3389a8bd694e50b3658ee9a97cb95fa8fdd6b5fbd62b9636f3347df6f141214f50b4c32d31edea6ab85db89772ee9b2b9eaa599876cbf7c53df74062dd86456fd197cc68f56a61d34d7dbb5e8334b3b765bfcc9346bd0f6dcadb6b4d523dfc5b945a4f565b7188e738b6bf16f6cc6f925bb9b2fb765b11b5b54774e594b6cbf74a2ec7a9dbed64fd27395db45b530d3275c5bc64f9b5ad7394a70ef39ce54a6a36168d742b1ed72351b51992f56fb1210ece4935816b37383dfb0034d8ec42065f6f1124b35ae8b4efaac32e5f92a588d3e7811c64eb830e86fb7c44ec246d442eb69d2cb9d70a2f6b8cb97dbc784ce36d97a0f4266e633430a91da5869b58fc34a7134b999beddb604ad7722811c3a972f74edb09372ecb) (s 78 (k 5 7 4 4 13 0x1d99ca17a569dbdc9861344e95f6ace2b596adfc2ce94dcbb3036b9ac69e0f709b4062e6fbd9651d9dc9bb46839d666958f523cdc93ca67c9666de271e4b352d96d1c12b5a900d0613332fb253ad269f62e3370bec4d2d808d1dbf296334eb324e134e32f362eb5e0ecce586cce196deccdf7dba1afdee9a779ccf381de7068b77631305baef0f6b42c0b) (k 5 9 3 5 17 0xc4a666bb3ba696a516b88c78a5b2d11af5a5726756036a375317c4d9ea326e65b2d12c16d9e060af49916ccc12fc34db57d6d92c4885b128d32b2b039f29c04c0b69a95d1266d394de6b37df6b2d099aaa5cfb2c69f66af6a43e73947bed27442c66c9de8c362dd274c1da76c2a539d738605d0de3d9e8405b3d08e5c650fc12370ea96af86059968b6cfa4912673b2d08678f146b92cfebc78e911a5365a945292c14cf166a509897f94213c4d42634daef3d56997bfe44804ea34e8b35a68ff11ca767fa4ad339e2f7bb332ed287e0e534db4ea3b5c32f26e66eaeab02f36d1cd68171165a573da24adaa3f202f12aec79bc46d63cb1cb39a6334c0ed1a1254bb2c9284b4eaf0c3d7d59aeed11b91d6937b2fa8cb35422959e0af12b931efead134524e9127734f9b73f2077efa589d26c0d8e5a91976ac40261deb947ba64fcdeb490302ee9c6416bdfd5a25132412724cb44b32c0908902893ece0c7bbd7d92d754996bc02605cb30e60b76846a338e25c654825a911b9296d8bedde7566dd6c5baa45b8976dd9cdb39c8b311cb3e5a719c967ba6a5a65d374c5ba66c713666dd70a02e94e48b24ccb28445c1825d1213e4d002ec991b0425a64e534ae5946e4cd96896f5f56cb6d827ee49925fe76b826bbad2d9b9e034184cee98227c9392554bab5cb15b047456db32ed4e306d34db46a38dd5d28906869d12780274ab432eb6d9e95da72ac55579beac56d8e59e254e25d953c157332bced8d95b95df0e23b6d816e3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x8000011020004000000000000000000000, 0x200000000000000000000408080e040000004000000000000000000) :=
  (s 114 (k 5 9 3 5 19 0x1d36eb49e33c7ead2bdc9deb7e2e5b6bd77e18c06c8c29b2a5755b25c9f768d731b0d94049d32b59d028ec0cb8d8e6c248b76e442da6db7c985bf8cf170906fa93a8e4c038ce685056ad673786d6eb75e58b5e79db6c775f15bdce46b901a27b92e9cb1c6635c0ef6479c03eeb6a26c9685df330ead77e31c289dfc69a7ec8e431a95c29ecd63da9ebe29196f52bf1ee471e31b6cbb0cbc5b5e910b7644d93d910fbceb92df6537c634bca332e696aa7474dd518039cf2a774241bc4e47a91ea56be1b6ffc1c8414d299274ef3a60b46ffcce50bbedd0df18d0b9a5ded46eec01e33b5aa42d6abedb6d1beb2727f6f9eb0a91e56a366bbccb32e5f31196f78f8e09f05c6b4966a1ee349f2556f1674dbe36b8d1a7e35f9a66d3ad4f1609a8ef3c9fa64184b42c86e918dbe6e35ae56a29731a620ccabb36dbb5a4d1cff716f6a92d0b7ce30d3ab9c67ccf069723066c9d20d775a062d342c2336dac5e09985364b929406e35c8579ccd6e470c3046bf8bbc09934a54f6b06efda1af0f8d19e96db56f3a2a2842fcb) (s 124 (k 5 8 3 4 14 0xdb22a3e791e6eb1595f0f251a2471fa4cbcf3c5bbc9112d6833a6edb60b8b38af49974265cf1e4f97a475b4fc709814d730751e47924db0fc60be575d82e35db4feac7306e44a6664dcb3590bb587c3481431b7cef23c96ef9d3f6b367974a2de1f08a94df6c9dc49605d27288988cb263ca6f06634d1d228d6a4ca6639b05ae4bf4b50c6eacd7a4f405a136b1da4981f431dc720bbb39c9a76f3bccc671cd848d0b) (s 129 (k 5 8 2 5 14 0x2116e07bacd74b51924326ab75e68b91946490c9b92f9aa78f9390d03e6a3bd05add76a3ba171921a07d8924d67c6191272c7c919668c10b720007e6d4646d73c59993b5b485239e2ae5e9b0ca6d0c69e33eda95f8a686b24a181f8cd74993e900fb034ef988e368d0cb92d6a1a0dba9826a41a61a214a18168b48bf75e682de2b758a8ee1b40f71bb59318659a1cd7033cd258f2e49d6b49e2c9df28b7c2a6795af140f8a91c7342c924c558ae6f2cdd7351a157222d33582cc997029833) (k 5 9 3 5 15 0x2d0a1e52b81492f9c039ba407c9739bf9d2f6bf2effb1c72628cdf265da68d34a61b6480352924f17fb4da941afe239f4dceffcfa317a35c6a8926c5e289c605b4d3262740f2402da6a5729aa3b2c88e5cad32ee7bb305ae7f8b3eb6a71286adcd36a8c0bdac467902d21a927e096796610a60585679ba84906e73d4e6ba485f4465ee8d6ebb9f8be6634b8ea25bea4648377cb2eead12fd373266b24b1fa2daaecbc55bd36a50298178ba853d20d30aef379fa6e9a041bb4d57538beeb3bb2702e6b0660b76acf55e095ca6a8ecf72fd3f5d2bd3746eec326bb74f453af8bd7e71cc16d6fea36566a15ed3a5804e63384198162345be7bbcc8e567d0d0a4568b51589c9f99b02805f978345a5f899ab24a2d73243e427a9dd69ae2694d29d9a675adda2547290ee62cf1a09389a37f3a6e6deaa07c93a2d16a2d26156d72c5ae6ea33b5906e53b47cbadcd7e5aed027226466cf244afb4898aee681745bae6d756e675e141310b6b9ae068b6cf3206d466cb2de6ace35da6b92cb4a6993bff2758ce0257d5a74c86cd49302c137bfca1af0854a8565f271884f6bbcd83200d02c12fb5ebd6eb7d2cd4257d5be4e4ecb72c46c3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x8000011020000000000000000000000000, 0x200000000000000000000408080e040004004000000000000000000) :=
  (s 98 (s 79 (k 5 7 2 4 13 0x1d995e5c7cf5f2cd694cd4f3d405dedbae4b952da05c48876949262233d481ee524d95f6cd67407d264fd2626a539e2d53dae951988d09b9dfc01724dd6c551b986d7203ec08dc2ec42c9d7b5e2b13174662358fc28cb1f8405c93c6623d57279b5b4c9cd328d605a8d96e29918a783d7736b74855a44eadcb927896efe126c172ac4e488cccb) (s 144 (k 5 7 2 4 12 0x1c9dcc9e8e04d3c6b63d72e75260f402cd31dd167952a266e24c4cf31902357d946fb4e3d2d6bc566e8b7b3279cad77cd92c45e6e3e18ad15a63b59b470215114480945e96ea4c019b1eb35a3a959f6315cf127663343bdd7359667b46b864e64ea9198cd0ef75ed659d65cf2de8f7646058d7193272585399ac5dd4496b31a0403c49d9c93165969e0e31292dad0b) (k 5 9 3 5 19 0xe4a2be5b83c627a4b5a102d0a6ea2dcb98a95e6bb26a0266a5dfb3343da141ae6b92ef6ea5c61c01a14c4ba4971946f7175ec765459ed4622ead027255bd163deb37aba2d88029344004b522d7ab478970e1e3e4641dca01fb4943ced2504b75da93c9613755d9c901342f7224e9767b91246614da6b9228b2921595817741485dba510fc5e66512bde589ad78b7785352cf6f1db2b5a5782620524945be5ce34ea2dcb974df3d52ce4b6ccb0b2140e6d971896bcd668d6105729a04c538b57b9053a1bac9e378577a72ac99c896636db9dc98a7d10d7c39cd100e3e146ee903eea4b0a7aac527d13139194d012dcc8135e92b8d6e9bcfe512b8071c86ce33f9fb5180199b135ae12edeb6f3189b5baadf5b40fda91c9779db3d93abb39202685df351a64bb8d2df394a2178b94c55e3974da5b7cd78e35acd7af522def434ca34d963d6919bb1b9866fbaf12b953d2cf2e5740319ae56903f92158911985399b05d98db7286aa9b87621604f8684d5adf26493a671719916b42ed2856a4cdc829c96ab66f33ea5ebdcdd70e659ecc10578dab598cb2c44aeec42cc9de616f5e25b7cf5e2cbad90d4afa4b7a92f9baaf3718960cd66a31ceb34a6a3302ee8f215d681bd25165824fd2a3327a40b80dd9da8575a96f74bdb5cc1264d19896f36822d1c49d9c928b65623cae6e9b5f054414e55af42d06dae512a85e240744b5e2bd2e6a1735ff343626e492ccb))) (s 78 (s 122 (k 5 9 3 5 19 0xc6fe55204e1ad307acc6d87bd3692fde85996516212ee72f585735f64b3c3a2667d99be494806aa03c1d70a6c9f5a6c5aee42ceebde5cee464d540be577cf520b50b53212b9d16b5268f268744c5b27869b6b7ab5e4e8494e8829a642918c4d9341c490a6adf6fb01d0d95a898d3e7e139d29d37af048d5af84e4ed637d4e14edaa2d8be4cf75dbe44af2523cda2c0ab2f82dadd9d30a6535c6a970a7d3762dfb48596473a4ba6f662161b4b73161446313a50af5bfecdbec078cc16cd5aad057628e751d32ea593754a8999a6d0aec4a1827ebe516fa004ef988f193c16a9eb7a2c2d20fc8f06c4d53b9c0c4f934393a318bcda17803ae6a8cf0f77d9be8699392c29dad5293ad7264e1cc09833d485762b50ae8534ee6bb13949f2271d823a2a1b29664fa20a7c199d6d8db77d624d7f4c3994c1a6dc676739f664f467d329a1cf28c3fcd1d6839690a68404ccb85b2589930d19c936666b5937776c9e16b96c3e1b2cd2392753ff6ed30d8b6516e87ade04c38bce86a3273b35e9d9a3307bb4929dd285bf7a0dec124df38cd5ecd13af70e6c351a274c89f4f4e604e869edd200ea6e49ddc50c2903) (k 5 9 3 5 15 0x76a85ef0076d9c46eb46b4e6f37391e65340954ece7b6ce63ba9af1aaf673195dd7409f961b32cbaedd1894002429a67aa5a58bb1735a8d16e61880994dc48b752313d20124b0663359536937c594c9ad8b31038ac56810cfd9c249e0462e07a603251698fd354c5982d8c6999385ae416e1356f62f7587758b8b79aa4dd6c5e375138c5dca6b937c953d25d305bb4b9dab6d82ddac6dcd76389b77c4dda7978a6a33d4ede9b499a5032c4ec60cdf778f3d6e271bf4cee9635e7db4f22deabb15d136da699279df351ea6e6c9f67ba5ad8bc2478d404c83a39fbe1a693bd764c9a5b160cc06873105a4df6a6bb1b4d62f457b76b463162352d73a470a463679ae72b6914839a0d5ae15d4f0253364cdfe9a3b072c069335285a45f5a6aad15324c4e8a798215ce6c8f2804d261441ced9ee64986e569ee60b85668933522743462f5226313a66c5acdeda8cdc90bb79acf681e6f44102624ff345c93c66fa55a789725f767bcd783c66f0ce89361933baccb)) (s 82 (s 126 (k 5 8 3 4 14 0x3f375f90a231d925a2e931e14a2ef25c45b359cd5a59604ec7a7c63e4fc4a9361c2d0ae25c214aa0bd13426b848d701a075a70b8d8809c22c759ad4b49a590a7a492c5369f70fb72b057c21662583311b2a6c25d98d52dc3cdba51e8b6bd0d0ef97cd5b362c151b77a8ba1b83a1b434468cea1bf4f3b653b5230ecb32c16817b8c3d83b8cd1ac8af066ff7718179cdc655d5126bdff9cd24b30eb9f06241ccb3b58586be334483998c59847549659edfee2decaebb25cffdd8ae368a2df0739feec53581703) (k 5 9 3 5 18 0x21335e6f31aa78145d26ce04e4b00934d4ae242375ac7d893edbb54d2e96fcd82288398b701b75e581dc66c071b17db40b88daaa2cb6cb0476594d33c90cd9ae66b1f3c11d8d29a258fa4df25bd272b53d1493bae36d8f5db932eb12fabd1aa7cbdc624db3dba378782a9fa72f70634cdf25bfa76fcad8bb6eb859b75f2af9090aec4bcd470963f0033103c0e6a5fe65935dc07146d874e5762ba61370ee97db91b6a764a10b79bf1273c47db83c8dda48363db556226eb5feb6dbfb5e539a795da42b873d4817aa71b4daa6cd90adaaeb6d8e59da72bd5156f812cb2852009e567b54b8ec4e30e4a812dbfc70a50ef9d27f375ff32dedb734dc7e44a8bf2c305aec0279587179a8eb6aad9653da6ad214db20e775f129b834da9402795ee72ffcdf35e38c19daad7fcaf34caadadd950327dd09298a47ba43d9a6ab7cc7babceb77b5d2bb3ada3dfbe25776013cad36da8d7026178053e066a5776013cac39f8d30d6df82f936b9fe6f9e1f6fbfa9fef75d62edb6bcdc62395b436eb68d1eda37a9f13cbd56eba672b0e69cff23db2fe1aa7765d7d1b958735e6a90dfa7093f0455d0c9c00ca90dfaaa7324de578dc7c0be0966e3818166341ba309bd0dcbc52e311b34e86b0d14579a61b82c86d52874485fcd934b436ace61b5aa83a56bd4c934592f29f6d3ee27c91674f0274b437674c14853132cf9682c930576795dada85329b83ae78817baee047a40e605fa7b6bb7465304bdcc966345b340356bc166d7623029f052c48b6ad22d5a704c3a5a24cbc3925d4689013b30274343bdb7e8bbad934b4db850b6bf751a142ede4945b244709d74660e868f691b34e86d0dba72c0e6c302f1c39cda2d935bf50c352133b2ccb)) (s 114 (k 5 9 3 5 17 0xf3356dc66ad329bc4ecade1cecb3ce558cb355cb68df7297cd78a706016d5f655697047970dc7993285a61f9a6e1f3e46465cf27dc082c3cd961cd6b35a078ad05a54c569d657f8e012a9c2d03dabd1b8c91b00f32704e733c1638d0b5265b413658d34529a1ce137cd146e8984e06c06c5649d0afc6b964ed7daf29971150bf2d56f82e0d18bf650bcb066537280c4232f06898bd121cc2bca9f7024d7e39ed42e56e829f6dca0ee15d79a8d068575ae1df569ed22641d8232233b66b342b877baccb6db05f069d31dbf5d7894c0ba1e0cdc60f66f32526eb751b9a83af2982d8e734ebd17a495266ac2469f846614c068d70200da69e44fa5024568ce33e36bd2e128b735085f9663cc99c16f0c66c9f2867e0fcd7251dca7590ef23c396d7ee2b6469cca250c73359bccd83e66d0e09f930a799cc837320ef2399a0dcf33493c97e4d89ce64e4dd33d5292cc8e0373291c5769f27619382e2b5d865e2966d94a76baa77b62b6f763339384f6fbd5730eb33ca60931f94d342e5264be26d32e8782d4da64fc9c133cf130e6978edf99326d348beea649ce5714ccf32639a6d9f3f15e679118ad32c39b0d8b) (s 106 (k 5 9 3 5 15 0xab1b64e149ae8584dbdb29866bde73e5e2443add3324e72b8a66734c135992dd68b05a042371eed05b20f9d664b19be5471262b4f294c461cd874366b9ed101cecf45b75d24cb94bf0704605a35963b30098596db2a489f4405dd796b58adf202217599aee3966bb826dcf08301f799592136e7935eebe1b572931abcc1265cd7a426c5e8cd136382530265b5c5258679666040a455163364f4073a1ddc30cf6a17098bc29c960342b877711b7880dd18535696b99e5c0e66b7cf71e55336dae7bda1cfcf558bc198b312cc68902b095e53290ac423371bc7cd2093916f64f40e6d439b25f55198169b43bcd04e94d87c95addb05c96f1302d162c92535863344e47d127a58733da63a1a2851780d63b50160997b1c970315a794a71529dad36d9e2c713916e79b2ef9ea62f32382ad942dcc6d960cccaa9a2cad32f67b15f394cdf944dfb6c2dc86e3299d9500668b8ca6f646598c1267cb00699eeb4ca66fd7add950460c3264dd1ed5b6a3b94f68a82cbc8539a7e9e27959259325e372f11fd37180d8ac0b0dbfcd9a41a09cf20783) (s 70 (k 5 9 3 5 15 0x2cc3a44628da0b404e192e7412625b545e5ba7ebdf02f9212d1a67620260cc06f5e037890402f4dcc6837af62e074370ff3d8f47c91edf2f2fd942cf375fae09d8613540863d16c5e4dbdb2b959edcbc59d4d474b936db75dda8470d77165109066b9d7a2ddacae1167d4de6e2666f05c47e5e0c4fab7bb32835d4e0a7f6956826d4b247312d569538b578e03d291a4df0de8d69e6b5dae5f1545e0f320378fc1b256b30ebb7c3e56ade8b68b0e592e37a58cd42c0996da1ab4048739e492e9492d261ec3767b78f71b24034e74381816b374f4202e0368665f972ba5a036db87345b2dff9d530603638ea4c61db74388dc8943cce1c068cfd5787730979b0c49f6db6ca36b96cfb6d1e2b020268c06204d7250e4b15a4c8aa2d8b59ae403499db601b99c2425accf0e884b72b672a2344ff2e053331ea636adf6dda2f112f45e342c1baa2d61d131775a90cb) (k 5 9 4 5 18 0x1899263b319324d4cf6fa579a7b5309ad5a93b519be4ed5ebb5332d4521f7f11cc4bcce9f43aced724b97e248c3c9b47a5096d04e30c46bb75da8cd28bcd2c09c0ca6ce4dba354a301ac4c280156f812e8b149acc3a68c027e5e642f926cdd33532619cac080ccc6d2e5ed5d704653516b31872328f36c98e04ccb39a252b6a2792eca98ff672fcc4b8bb9a9dfc829d280d134381e0d133fc90f09a7b50bbe6ab483fa7817922dfe347bbfca662c4729e71a90b327234c81ce66c9d0fa2b5c3e6bcf5e30eabacd64e9c2dfe19e9b4837f3cb9664b63b92daa615d810db3e88099aad659ca7e464d54cfaa39a41d16dd919fe52cd36d658e04d66f8dcb66bf2ab3261cf062b4cba17267b9939197c1b1641d6291afb44be4c8d91b8ce38b581325a4dfc18f75a684616c4db64c11c6d8647dca0b09bf7ca1993bcde48b5b31eee0c4978ab466d00272401a4ba77dd4efe405fb2ecf1b96ed92664c39c0cf6a13a6c76eb81fb4ceb81fb4decfc6e9daa1d0db3eeb03f69b122360ae33d10bc815e2703f69bc7ecd93b7c9287e5d2cd764d5332f0ec90ae5350b2cb12a90f2cfd2a9d6bad165a6ce8f98530661357bf6508977a9a5c674b8dfe84bbb677ff1db64759968b5576bc3811d2358ead3ec9dad87e598fd264c5fb3e4e66c710bc4c8dd205789f6fe3a00e53db9cda1f962b4cbc1aae9013a262e46e1cd3ef454d953059dc74d4a37b7a18339b279cddac834d6058b77a8c722f81e71b6212edb67937511676535e6b75a2598e0715c13)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x800011020800000000000000000000000, 0x200000000000000000000808080e000000000000000000000000000) :=
  (s 114 (s 79 (k 5 7 2 5 12 0x3ae0f76bd3c87a9c0db824316cc266b9d9a53f4e693a94fc87137d7969b09a0b1775c1743bc99c09d592ace0b0267b6b305b24cf434bf1ae48f7966126f395556134ab06334afdab1bc4d8b9cf9d93ddcab41aa7932938c7cba77798b0e7a3) (k 5 9 3 5 16 0x1637036de3d031ea95f5592552578d28f05aaf8c08e71521ec1e74635533d8dc1b8d178f20afaadf980e7287314a676667b53bdaf686198ad19ede164d78a9066aba21878b4e70c1364cc7763496d93b1b64c192de39660f3a50cc6fcdc6796ee57e9fc067b9a731dd5745b8d23b1eb5abadce6bd7822f0a95863b5cc103286632cf1e8f07d8eb2e0c419ad339d7b499c19ced05f9ca6f7674e3c17e28b34ead18f23b529641570679329e8268b71bc0e8c769360bc8a198c95a922820c0645838036d973ad55140e246341e355a3360f2ae13aae3aaf1bab9d5854943ca55601073667a3d26b982a3c176a2d20db3d7255b92eac357d5b45eb430a91a0c07badecbbd77e16d4e6b994c170937fc7430c95e0ef23c198f636c260bb508b3a7095be0b9cd5a6a644acb269b4c7badf13a72901c1331e937f045bd3648548cc614d868b761a55b1f0b5a81dd86997826a5d6b840bce569e3663a9931ced96e432249576117ce69d56e472aeab51a57f249a6cd3a645a41319ef133c9c7c39b17a309b8cea5ee8bc40e68c76851d3c3d349ba7c4d178d26e9e0bb2643d2209f8776dae39db34e87bb62fd5a25cad97ea38fd165b4335bb4a6e604e18bf68e6b856675aa9c7c3b96d5671364b700b954d39198d920ca1ac551d2ae1be8c9347b90e9e274afa6e0cd38df586d338a0650e0bd56eefc24faeb37e382ac68159add5b67b12597f1b8c91b7710eeb006758924db3e76ad3da756e744aa03f1a0f4b)) (s 99 (k 5 8 3 5 18 0xb5a07b9c76a2bf22ba532e05d164371345c139cd5ab39b033666b45f4e6ac7c04e6234bf3ab735db7dbd3aed82f8b85128db876202d99b0c15a44cf2a2192adebb69bb57349507761a8da2b23264207aa54c581608d712c10ee891ecb36edb41945c57a5a24782086e91cdf5b5185b973d8b5d162d16eb4ff691f4acb1e09311a2dec8c988d239cdbaeb7ad289c7e347ba40c61b58bd2eb9dd456035491c68e4f86b1e73689dad6dbe4d8fd2c3686d526d596d2da64ffbb243bc1139e9eab67857a776ad57d8435f807a24e64381f0d3aa251cac5a796d63d49a3367897ee4eb751e4e0b61ab3) (s 79 (k 5 9 3 5 14 0x6d4c92ff4b2bee6dad33b11b36e0af5b9b5a5857d961a0545880cc510fc1625e6a42ae0b61bb4bdcaf1107b7219aedda1e66ac5dd58be939e3c6e7b4179afe68959a248825ff345c57744902fd5066a640a92d366a676aca6b9f44fd50655c17435db07aed10ccdd7f6c56c5f660f8609719a2372db24b636b1375726aa237382e55bbf736cb7786655c6d21d4bc2bc798cd10336083bf81a49b2ad5231fba62fc6fb7fa693339495e3ccebd18aa65f304c1b3dcf2e51355a6e1567b9e83fcb30cb126f941f932c473b4c7baddc9f2d9d8b98f746b32e65b6c7bb5da8430da836e6ab3962f57dd18571b7548beaaacdc8e5ed7b38591a0d56e5ceaca996418521886e1493a57a99c291e8981b26de0f4c76659564cc9ba5c4ef89d6e1915e20875ed8dbe4ea92a53ffdaccde760c6c4c4fd9d6f576c166b60c8a80989d0eb304a240d21b13a45bad71e5120e52656404bc0e6c9daf1275e8f962fd5a740599767985ffa1e97e3) (s 84 (k 5 8 2 5 14 0x6258bed094e44ad5cbaaf12b0a25f4bb5397398dbc7973329cb93267434d9b5559564375b134af32d8bbad6aed5202993725b634cb89ed744e36f1762f03b3c7a1b4391d4e9aa35c989953be70b479cf0e7255fc6c5f57838d0bfc66cd178e0ca2f8b22ed1ff257b9e070ec6d178ce806c921ff9fd905eaba5d50aa3c130a715b278f7e72bf731db7930af0495e0912607a28adc7abb7930af72f0d5aadf065dd6b70c7a7432655f6d6eee910bb4abaedb1d85765b974adb68715cedb3c4b0a729dad26830cd5e4b57c1ed47360f7ced615891b328ed1cc771fcb8c16fcc48b2e76a0daf473b53f31180f16db7ea2e41f396a118942c8a01596dd3f0d5a9ceb343f1b1385e3c06ab9f8f51aab6615e04f1eaac4fc745dab52d6d0ed6968704c96c8a0abe30e614c0b) (s 124 (k 5 8 2 4 16 0x33c9d1f024badb3e2b02a58a49b6decf72cab1640f12d473cd44bf8c1365caf717f600beed9772f1c57334cb3191d9365ccf179ada3d69e371ca5986b8ca3b53558bfc093338d3bab5a9c99ad4e958bd10f1ab6b8e8ba321d13356ee24d3ed3ae7833a385edb7d53980e1bad021a7b8d1dcd6aed5e9b2fa5d9e0539be08de2fabce4a9809ce9ed478f4f4b21c2442bd2ae034b0a50fc683) (s 64 (k 5 7 3 5 14 0x10b45d32d5e148f5595ee911ed6e981a24e85aa244b99ed74f5590cab72e0699fc83cb574f8d3ac98e30486777bd9e6305abe2635dd39add7e475790ed6950cbdcd1266782655e2db1ba711a47bf38705d16acc954bb1066af28d74f784aa5ea365c3bfb3e3720da9368e64c469360f29be3a2c0bba) (k 5 9 3 5 17 0x16716cad6cd5379ff349a35da998ca6b140d2e609f1a0f46adad83fa98b2e2b36da44878bf6b25b75e93274a8302cf3893238fcbe863d86b0d71c67fb8975af4a072b5ab8da47f5a9616e86965996ef66b93266381a8a078ae56f11cb2db07520166426586a6eb6bfd5a2e6691ef66cd7e707c500d26eb7059663317fa660f7202f4bb4ced73c78dcc29ced0a6941e33d31c0322cc8790be18afc7aa15c99a0cab052619787d9dab101e4c4e7eaa7e2c4980473646d414d9207ed6967378e440ccbd8980f01a0c472b4ef3a3d78236d9650c87b075270f47af1e1a1c0d627a5a2402486917b38e63ba1ac4a1a732a61b746972cbf32dd3b57263b0a22e17aed5ced9cf8e36803a7435bb9d68d337ddbb952c9e97091f0e974341a64d8008f0fed30ce479ac0df9d2e4de3ca8935b9b9099b6d33c08ad89b53041b2677ead83f5619d5c3a5cd875e8f56c8d898fd560f3850ae73a731e3aae069f0af89a65b17a533d57c157a5eb255d55b9e97aab436744e0e5d6412b4b2366234b8c4c868ae9675c1786038ad72b97a74360fb5a15d0cb77b0d951d2bf88d72d8bb243f55d264c2ac79a300acc49c3634aba8d36fa4e593139dcdfe39e24c46e9423bfb3f82717bfde999a76c7643ba1b7bb2be26d97b5e2000b2620e7257995562315155624d02e0b94ed0168fd5c06dae63b7170320f0a23c32fcd072339b8baef59706035c22e2f3a63b6288f6ab1af923e0f567ab159536dac517aad5675ce1127c307bbf02af03507178a817e361bb4eb23f155d1643)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x800011020000080000000000000000000, 0x200000000000000000000808080e000800000000000000000000000) :=
  (s 130 (s 153 (k 5 9 3 5 20 0x7516c3da0b8f74876b7c6c13a267b78eb5c5fb4a9b8ec681159929c61ad1666829cfe999fab9c69c9396330ccabe384d923a957a39dadc854e5fec8804cb2e7b54e6cb719b0deae860a14d17504e16a718698e89c2706b8c87bc7fa809cc6b61a090f8ebb59ba120272ab461b5e698e876348eac526b933d1329ba2ea09badd2771af0368a84a2413432d80b414a184d527d48902ba81aacc2804c36d50d74cc9b7936fb392a8f6f1c8f34e320912f8c5a7e1cd9190ca6c132ac128944f1362d890159b0d83fd68eda475262c39c2a972db0922655b4c5b8e134a959ed4bdc9889cab16ac65b487e548e2d15635a26c155135e7add360e78f2099acc66fdea4de7b3457793e828a4d5a246673933a10937e384877d3e0450e11286b9112362e49f98571c8855e60a0443cdaa5ece3e42f039ca98c09ba93758b89b54e26a72aa407345a84c6b7acd592358d04b0486cab317a990d2f6cdb01381b3234acc6c9b4f534be96d7362d94809e24b2e2b) (k 5 9 3 5 17 0x3644bd11558564a71926d9729215373abef3750edc49c335dab5d069aef389b5cc49f52b106ed6ab5565365d131049ca4fbd8f539ced7a6546e649926acee6d944ad1cf1261b7409f6b249539f7524e19f0d1692ee4436bc7ab1db2e8f113c520db28bdb9c9219c8fe6e31575acd954f0cd56db73399741b65c5fc986f5cb3dcbea75ae4db988748764ff66e8d12ddcbf69ef778912c766cca7a6df124f33e2e84a592acd39b676ba11931788e67a58930268975bbdeb964dcd26b321586873eb6231634fcfcd96e46b44f24d46eb415e6e79268fc069a2fd224c6aabc0e6c5e4ddee20ab248d624c99f6616cf6e6a9724af36b2706e4a9d6ec4227d9c21973ce6f53bf33b9c244a19d96dce73c7d2c1fba6499f355ba7d63a82703663bc5a3c36ab37aeb9e3355b39c0daf22836e1deb35c15cea7b963f81865faca9b28304d16817a0f42a0736afa1a0a66a84f72acd69c2558a7b0daee7ca2fab35b87be6f97e1add39b0d2bf0faecd09a371aedd06b2759f0feb8dabdee6bd64dee6e1ee2f27a5a8dc0ec55b355bbcc89c2b8c4c49f8cd3d7bf036c85cb1f034bea52b734f220535a6eb5cf8a65b7481abdea93824c415186e5363fb1be3a8c39d3c28b4fa81cecb05054e6eba3dc9b7fad08d5bcdd6fe73dafb6c8ab3673b58f9daa4c2824d59a675baed7a7f7fcd020cff4b5ace6ad15e846eea36b21ec108833d26fa385d21049bad262b04bad156c4ceb)) (s 125 (k 5 9 3 5 19 0xbb65489ee5cb17b7bfb3ed8ec8ffaf48b7b17b1313c0a98bc783bdae39117367d64abcfbf0290f129f0d5254e7f275bc57434488d25a55977b28ad76a81e7a30acd62b935c19a45f7a01e7c9f5fae2b91864b6f514767d894d17a3c9b81cfc1a4452f870cf11a20db223e88034351a418578315f35cc73bcd5b8f777bd81a745fe4d374825737963c479a96c95db6ddfbe1be80aecb549502f2e65593354c54a864494b0333dce062e570396a9a3db77efc1231a765ee700911385ba3905f8dd7e4c3352ec66b81c9826cffa704c0e18196ee6c2a58f56d9ed3c02e7691a605195705a4d1bf130cb4b6fa505e2bbcc0fc9ba7dd1a52b32e6698115e2d254bcbbc56a40a02ee34de6f578117b16842262bc7ff0bbb2d47486a3d5427abc7a5e34dc99a7b20badc72b79530ae0b6685f04a32e6558652f2ee692e0b28bb1c978bd6eea00b41b0962f051a76cc17078c96eab425adccd8e37ea094724a59a6cf7ed057e6e356bc1a3c4bfb243d101a98e5f8b484db986d7af69817a99b315b0c04c16e96afa35228cab3ae76e90d6d835aa5c915351a55d062db351b5ce52e2dbf57a5b03259daccd2b92c142fc197335b5cb3f96c1302a6cb8aee697705c1c64bb8b20981745c645807b2d9628d23caba0ecbde0971b61947eae0ed56a654cab3af1daf4d692748b973d6745334398ddb6eb97d24a6e951b9fe10765a2f1d699517599f06bf17b56baf18b52f93c9a1e8bce10f965d21b51b51c97fb7e8f40bf86a3676973450e6051c16746b8dfc6059add6fa4a1a0b07856b32e763d0be36c166ccb31356b07656f07afc5a8e6845195623) (s 100 (k 5 8 4 4 18 0xadb1ff2d46e164f85126acd13a74a8aca6ab72665b54f823ad02dd48621082340a4a14d9159f3b4fde47824514d3e5300b42173666e35f26c7af73506f443fa4a6e37f75c9ad824576cd8690d4b470b8310c35f295b85e62b784375cab347095e62196dc64ca9780425649b8daa439218842333f19a4bb9b3ce07e270597d5888f06910ae8d0996dc4d9eacfef2c956b3d064372e9576f1de924a311f5d92c90e4162b259165b5c2f3949c7db2a4f039d068ed257f667deb4adc9367a05a72d32624b21957292daa5bd21132431adb227852ae499367a1de899a250e3575c93) (s 140 (k 5 9 3 5 17 0x60d227396609b8e5a2d1be1b8815a0b648a711cb305b24727c9ab17a035b891da7b235bd1f34392cb275a5634cd6e90bcd7350a114483b2e66a52e8f6c909974f5ccd7034fab8db22d6c10c635d0864c87b1c9ae979906bd7d61988d083fcbd0ffc8bb45406b29a44760d0ff469a0cc923f55e2aaf72177f9ae83c3512b09a4dd46631553e2f822ed6c3710435cc968d78e352cd6e8361add3e0f6e6a226a96836175bb11c99a61907b1169b99a6017335a6b539b8905ca2c99957636c6d92ed2ae2b5c9e6efd9aed921a785841b314be0b73e2694d7a918e6d7e2b24f0f598d38e099d13d5dcfd13364a2578c78d133b1ba54505c3341a74a372090df2f59334551a63fc811eb89a8382d2bb4d1fca144cd12a0d9e8d72bc64a73e4fd5118e0773433f58345d1359a67fbd154b2af1ab3) (s 120 (k 5 9 3 5 18 0x6aa1c58842ee39c5c6e4471f0e53343a4d82166237cfed5189dc88725b9bd442627722f0c513de785d1ac41f72e2dd41f023a8df05dd4697743be5468964311e0dbaf475a82e087d5fbf810dc98d3f551a5cf12c5c568116b0cc16e4cb305892aec412d169c7cb988fc2134ac1c5a2ccf6f57b3c75bcd2e3e686b50444f55689585d238b3f1c57aac42efaa5dfc60a37825c65350639da38524f825188c0beda203ba5f896ee5c8ae17c687781b1017eba1ce1910c279a684cb6a171cc5643eaf544bf82af89116b893f9d1c1189f24a9bc82cd9d8f649f589ba6d7987716a1089e276cb213c765deae0be5a2e436468d89b73c4ad2172c90f898b60b726d9421ed0ef8a1cc174dab21abcf5b5ddd24f922d7fb689ca3bb28d831439b1375a1433439c16a32aca6fd21721af5dabefe4f140ed284e96cb7839cde3ca98302c39fe616fbbf791621bb4c58dcea3bbc63dc9a8219570b05c16221c56494a25e835c6daedf36b88fc3666090c897fbcb9b70a9b2d0a60b42f12117ecb7dfc08ee4e89ae433738b7e9ce4d47ceb7cf8de9d2c37e616ff9387d82fc717ab5e89ce87e3606d4621df24e6c164ca1fb38842477342faaf734c3e55b8f21faf13e198f44fc49732af89d6e6a34683b2c177b92897f054e36956b4c3b838a311be05bc576b77b91758f409790dc9bcd23fde14c4a0c8b9a7c65cec6fd0cdd17921b178b56903eac8bbd41dfef33e294bdf47118b99a5b4ab0db6ce067b61449e25889695731fd61b6063fd0bfef0270c87690bcb255d41564a1b74624d0765ab3) (k 5 7 3 4 12 0x64faa5f443bcc99ed11aa5b25e6e37c1c344c8e0bbfee2686f03c625b2528a7be68f12e4b2ae9ad814482596bb64e9352fa270e8bbaeb664604ad26d15135dbe4867c584dfdbe4e1b87f29d900271b42b9d1a7c6f4d16a5e19867230e6b4f9a5a2e4b8ac26c6d6a156c4824fb1e92fcb7af463c8b3ad2a27e428c4e464b7dbf27e9e9f8d93079b194936cce1ab3))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x8000110a0000000000000000000000000, 0x200000000000000000000808080e000800080000000000000000000) :=
  (s 129 (k 5 8 3 5 16 0x3aab28e998080ab462ab586da3bd1a835f7b132a0e3235f7f8d23c29a96631c91c96a00a017145de116eade2bc679528a1ac554e2cc553db341b77f59a03e61532aeab3cfdf135061b5789414ec769d2af0447505dc768d3bc9722b79a0702ed6d8c5447d903fed82d554655fde692ef08802c14abc11778af143957616bdacd3a47de7de142ef6b6094dc6f87efd0432ae1fbf411e2bf1a2783b114d5a1ada807c5105cc0b49a24fbc2834dcb) (s 125 (k 5 7 3 5 15 0x2544152b0925403fbfd7efbdd8b74cfb2ea60721e2262b54c1e5cd06d77406cbdd4584daef6189669adae6800bfca1ecb11e2d2e410f198e425aa81e88c9f27c13d8ec46dd76da476a23fa2fb016cb8eecd9dbedd2830705957c379a678d016cf74d70cba2e668d3833c4633dd2e167a1c4be4fd2b3acf1ddbb8de0a4aafd493a5f041957e3) (k 5 9 4 5 18 0x84c5e04a345b9914b94cf704a1d6b2ac481374ef378797dc4d431192815906d5e44dde6cddd78e7cd12acbaf1887ae327c03db6a27c625c0c93f7eaf1e94e849a0da3db356609a3e2b62de6d1ea46912eeb72e3c1baaf725621cc1e7405c4d5669cc6bc4c1e741b57837c1e74acd268520f820f12cab32c55957959c5d1ee506c1e028bd2867634eb4e74a87152af568b71ab3b1c65140e4b40e65f5853c71b40fa7ea09b6701f7aad64e37867d5c36cc128705aadd5a67897a286704f1c3c753ceb566390604dd1aa60f1afc319acdf071e0f79ab4f19962598cc7bc7878e7cc1aa71c6b53c80edd5e39f304973faf56cf6dacca2121f3d53a2e605be5127dc694b85b0cd3d1715dd42b53ef4ce9f851633533a31271b43967b27ef41c5775e3aceadd1c1f7b69b9f3ab5dbc7b9bc766640eb49b81acb929d7d5e3a5a5c3be969720b02c669125e8ba38acabaad869a6db4cd32d53158255990f9247814a658d634acab71a034b4333c086835f26a3a35a7a1cbe3faf86ad40c26b504dbe6eae31ae190c14b691f96d7ee332e978954678d7831268a04345503c683588c468706befc5fbcb6fb13b80a1c161b512f4d13f7e8cebc3ef1eddd12033276f5559127e37dbc5d3855ea8b26789373b0d5aba0d6abdc56436ff21a63076590f86558291dc76746896ef192a127c3bdb678b0a829e312dcb)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x800011020008000000000000000000000, 0x200000000000000000000808080e080800080000000000000000000) :=
  (s 97 (k 5 8 4 5 15 0x42d93ad61dab7682d9e60b6f991f335f99afdf454305bc7e0e73399efbdd4596ab67bd336666355b45e0028971065e1d5345e7b813330595a07c38167932cab71fa99c28169e42ba26082c77a0e32ad59a2b97281daf32cd6b34412e1583a22ab5a25cae04a66305a154455631a7eacdfc6d11550d5426956e37532f27d154cd4481368b21a47e5776bf158ffe9b9e390cb33eac77b5956d4d09ccdaaf2106f11399a744719422b00a2a73140545dad4201351c8ab6660a9de069918e5375d640b115902aa7831ad72ac15e9b0ea2f5630d30e8d27364cad9e50b4f16a7c4e4757d12f4517ab1c60325b5c26ec94a763b5b45c0846857de691af94eeef45c56ace5e5b1db572afc6d72b2b6b800935c95e242069d6088824d16f1f5cd3999643) (s 91 (k 5 8 3 5 17 0x25b2b2b7df8b0505e2e2fa2cc61933b11378abe0334e52676223e1265f1352ed6cd7be55709a4599e16b379184d5e353426135a954c1b9c0a99677cc1753095aa659cd3ac99ea91c8adeb0da61a8d34049cc296b9022af1e3c019c4b95b3f8f72d06a965e3d99c9e89ead53c8faa2e5fba9f23020c932b365e2b8529916c2699c26c8c798d60faf1f1cd5235f0d30a5caa920df691e872acd689b5759048fd532d4b75b07a714fd58e655ab384ae52815299ef19625a7f921f8ce7e60391caab35bd8d0a6e64c248106b80e06ab129b9789c4d8fd399254a28070985b67b849138cd33424a9570599743) (s 67 (s 145 (k 5 8 2 5 14 0x849dfcb053cfc3130d61b85bacf5328ce58ab50abd6a34548ff058f0f281081fb1524dc9381b078f206c56ccc1a22131b3d06e58961b501a71367407ba4cbb9bbdcca89990b23588eefaadc49d699d29536ae0b81a1e20c57efaaed273646b335a7423d2a0febc56aeeb4c73841d5096fa992ab79da2c2e5963c4da9b7efb7dc17eccab29ed1f44e68bd73c6a341688c790cc93036b9e361b6ff103c86663bb490db7fd738bca8e9d16c9e3c787933a10d8cb2931a12c6b31da7cd99dab0d0213efb3a294f53324f3661564ddb5c63a2a811e5323b5a6362d06c3395e823a5241b1e67415b3d0b50126dab1ad4b) (k 5 9 3 5 17 0x428235c92ccfeb5cdd10d2a43753ee8cbb4dff619d5705a0dfbf43add6f0792ef3775785267b5b8ddda63ffa64df694fc1b056aa78d7667d77a13371bb5fd739b3cc8259660b68ab3a6492a926897a2d550eddacd695186907d6f2228ec6e441b67327193cb337db8dc93e35b11aa2d23d6381a45d6b6b21b2b9ed50ee58af57dae86232c9dea2ce1358b6b6c92bd351bb7c8226178a88dcbdc993fac16f6d92cb323e492ccf6b41a2b65b9625a53054a329d732b2f5689e94bdfa6dfae52a55912c40a951c855c16cb772159299e610397d6b4f8b6580350932e54c62ae5ba956d5b2c0d0ac4872652a45d459623c6ce436fbe233e6365a9689e3e0757d572655ed66a17b4d1c9975931a97abc7913ef850acab5666cf1b233354af2674b1582c1ff4acc780ba98590be3361931ce886f0a6771acde6c17698625f1993ef3b21da64d29dd3cd85b2c9505ab3c7eeaab32ae8963d1eeb09b9e4d69f0a9c27e9f8f725449bacde6bf3dcd72f76f36c426d9dbff8f36705997abaa35ae4fbd9306c178feb55acb4d36cb7c1936665555a24999b53ba521989cd6eb713a57d015c502d86e148361b852978359b9338aae7e36b65dca25a88639238d325fc8d3be7599a695ce48ea4e3d54bc158b2552b2eea2b09b7952dc1936da17a1bc0fae134818c6bc5325515674e8b)) (s 61 (k 5 9 3 5 16 0x39121c8943354c0e32bde06aad09ef1fee943bd5f75cf54f57cdd579f1623e513edf44c86df14b9cd874aed821279326ab7da13ddf76a915598feeef6a3736d97d50791036dbfc49f1665b0d2bc48c40e738ff1ff82d221a893b5daa215580af8b119b32dea9f7de89697ae06e737b77daedc9ab9b959930cb1c972d4b74853c6b61a55dd5578986f63dc164dd2ac4a6e5acd7a02f57cdc25865d223c1f2bdf55f5ab31492d5e0d7af46b8d4b1dee083fe8ab7cdffc9710e267b5ee5ce335cf55cc3d7b9fadbc6b3c89f154bfa41e2eab8e015674d478b0d4aeec5e7001688e88234d688db2623539eb3fa8491779bf5e243f12be18dd509954a5d6eb1232c5573bddb4d79b6ccd9c166582d9dac50346b13c33261b36bb530d45a0d7b1a61c70933e2914ab1ada6b853eabee52f8a9a18deb6551f5cd383e846833a7458e6d7fab6bf7196408f5e2d8f62bc521a34caaca0b3a21ae5c26a896ef069eb51fd330ef920f8cef772e323f8af3af940bd13a9563b5c84b866eaac12e956a35e6cae25486fad0266ce554959e4e0b79ae5fe6b864b28ac87b8956043accb95a77b0d72d1469a804c76bd286eae712e56569062af07035481e8b6b031367407d8c7e95634d4b56e0352fdce4bf6275d9eea30d6a973d55ad57d374e3341f8dc55e1938ea909b2d7c8168283d6231c9a88e12347212d96b9da8099e468d4559268ba2603) (s 121 (k 5 8 3 5 16 0x9698fc29b6a1cc12e04c7649f523566b60abab0038f15c8724bbe2aae72037233f26d63c0f5ccd02e24e349b4d77174c6958c36eb81c76b37a2e66936e3feb44b90f04b4add543ab370251624c91231d8e4487234f8b866bce578aabb31afaa99a34f58ab12d6073d51ad9e49f1552c09ab7573de4c735635bab9d39547aef9f281f176b03d7988efba97cf7c469638c937d3bd031af232040df39a25edb76893136cb72d06d5c66f897b333da24a2b4c295b9ec91aeef711d8c699ad12725f76db5379608d4b3daa474c4b97d5de40e49166d605b8cf6b2817a2718ab56acc68876bca63d510e361ae7251206c8c772a8911f16d5b96434268d3d6695638f6ba27191a7224acda2ec7b40469320d71a0689ab008c7627d25aa36da9c751268b4482321c0d12c97703) (s 55 (k 5 9 4 5 18 0x5dbf5cf689794ed6c5e0953863bfad17c7ad33ec0136274b8308b44d99d9346ab467e8353b950cfb15588cefd699c36997609776bb41aa0cfb0dceb2ade2867f2b156bbdda67d5373bddc160bb424476a74ed36d12ef9cd12f5ced2938f06f127354def628115d2993858bd06b98a31fce7076559d395a60e756998dcb9dab6b45ad43472d135509b192fde74e0f61bd5bcdc3fda9d392396a30febde7b596f9dcfdbd138d15962b564a4abea9cce44b6e76a72fa98ad5e27d2fd47dd38de947a3256a188bd5929dac68051956153970361b7507eac5517d54b7c64406a8f7d545f2a0482ecb44c5e0464e535dfa8896464126e93efe7dca72a8490595665b27072b254a8cb64ab7b1ed5ab9744eb3f97485e559736bb572c466cd86bdec35ab4525b51f1aee4959a5e9c20c96a8e70da97b3724cf58d2f2e791dce838aeb3ddd6a89a27ce64c4b79aac3cb9dea2bba450da34e883b5098970b5c95975334ebbd309acd51db3026937bb8122fc1a3ca5eef1598efd6812bbc5e74e8b053ba4d94d33219e7bbd0d66b9e471a35325a0514cced23483e9bb560a4b579aad3383c96af772d5700a91e4715b8cabb1bd5ea3a959944df5b51b8675c41b6ff0211ec7bbdeb895bcdc103bfed7732e2b1e0939c95f2c23b31d70f4dfb689365b5cdc75913d14d2e313605bd72a9de89b50975cf9e5afe989b49be5cb531dba90f438e56bd683452a256b77136079931198f426daee98c98519e9f3666492ae5204dc763dde11f4d804debe1b0788ba457a8ac69b129603) (k 5 8 3 5 13 0x2512ba6cf9201244b4533d45d6db4e8a70af2012ebd6569b97446af86b17d20a260d53d9863452bfe887637e939ab359b4759a43b51a66e2b44c007a1b50c6fb41b07dfdbd93474aa423d91c01b8c668cd8e10e53fb6f91cf438ff30a25e18b592b56ccce984d23dad31d8327bcd691dc7a35ceeb3c1a10e32f586f48b0f06b0def9e280eace069cdf6b2a7365a65e53a0d9b33857188aae8b)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x800011020000000000000000000000000, 0x200000000000000000000808080e080808080000000000000000000) :=
  (s 91 (s 105 (k 5 9 4 5 17 0x1292bfc2f4d4f0eed493c674f81e8daae55634cf52c7fb475ac1a0c320e605e0fd305c26a964343be0c0f6ad52e4244b6f9045af124deea8b0db07c909e1ce543bcacd3d5b4bd77e13351e6d64e94d7bcbd731fe90734af66bd089452793146bcd72b912539934a8da3cc6ee34c76cc0e645a9683496a5e73419c00e6b48348af6a56a5fa56a09c566325a4c05bd582d63c76da52b0ef8366998d4bfcc93894e4dccbb4d002ec4cc1a271d8d42e783202fd2ecb5ad452c27c7a8dd66ad165c0ac730dcb80a03322276b4f9c56f5fed72ba1af8d1cb2b9fa644b9866a28bb396dba7266b5284799305a2352f543bad51171c684d06664e0457090ef0962a5b7dc384de9ae5470922665e3eaa0c99e54170199647bb0cf3c40ff4c8a99df67205a045a60c1a08c92658643bf8c0b5c85fb941a64cd54fb98205774cf2179aa8ed76b5ae60b41a4ca2cab1acf2148b68b8c9569441b4782d01a96ea395221ddabd78e68356b8015b45973668a7c0f9e55193be6e3616bd28325d98e6168d68b64675856b9c278cc470e2c564c8cc96f98bdc8050cd4ab2fd03d5a2b646aaf4d5709a4d32e8b68b0ac19a25ebe0b5c3b978370fcbf5817836d4464de494bb48d7de63726e495ae0590d92448d046e5e0de2b2e55d0d4683) (s 75 (k 5 9 4 5 16 0x792a42f293272a2639e241c0d022b3b58260b53d750e3546b321bf7ca599d16cb61e2c26c3128899aab14725c64479b59699b52b375a510825b0d6ae3992a8f953aa2ad79c664fc48965c69f5c6688ccfd367a1196d8cc01375a82a8ab1e673476bd735227440b447f5b8d7488d06d17833cf17ba4a01384e686ee1b5d9aab0d4bf66b8cd461357b91392d868f186dbedd5c9466a44cab1afa68add41f0c9217dd6f7376b949b25c24d506a3b5abb60f41e13e2ff36b46b423d7e7fb971075911c6a64b4fa87f66ac455078ef5cf92f8b2274319a1dc72acc48668a896ac15a94f8bf4c96b7b5cc3529bd38dacb5798cd2a57389aa7d3c7d0c86fd683ade9a559a2689f525372ed68ad41b67ef022b3bab1a2d71b04dc2bfeb45a85c38ccf05ad66f806baac2be58636d5182d7ae4582de3f19f4dd6bd73c83acd99ca6d64b2ac5695e1dcc0d755daf54e75f7e910db2e3f9b9a0d4a6ab59295b252f5e725d8c87a79f5bc5e1325b179132481ea386e6922e47e2f48f51c964b568a35a8f5c56a8c39fad1e67580f1867deb9b1fca61b9d7d6dce520332d4b) (s 100 (k 5 7 3 5 12 0x86fafa4882ff5e1a2bbae28f198cd15d5c53d9392f86ccdb2490c64ced6d504730599c9edb7ced7fa9918d4b826084d6bcc4968b466fd6cc047975a4b09be32ace691e5932cce63d9dacccf3e315a55b56a5bd3e4a710eeb1504f13252f061366865f26c5727e0ecbad5671455b24cb5cced2dfe7f4174ed2a2dd803ae1f1bd395a614e47af24b52c6b) (k 5 9 3 5 15 0x41b45dabc01a79719bab489439ef45ec6a136aeb5b57a62f1a60f92b7d295e4b7eb566d58361bcac3700a3c6e3bd00f4e87035abcabd76ac16f800f5c882b71be6d7a6a3a196ef6685f63d6ae55b93d2683786cf2ac386469c1651d1a357c1e42249743b5952bda9aab5307e3e2d06aa871af192651d2f4262b7c016ab6f888075612de2e2b40b51956a910bb754b7e47946eb04019573cc26fd30d5a2ad798d6b371205e87cd3e13392637539edb5aa4ca2fba1913f50eeac1bd16b56f4c140fa5af3cdaa97ab7de32d595aa87e4f9a558e6094b267035afc1ef37223d6e368f83f1c254fcc71ad5813e2ccb05a2797dcd976afa4831bed15d5bfe8e45f08f5ea8dfc0947e1a51fc0342276ab3694ebb7ddae137a6e5ee5afd202fab6f80845e8689f387783d081ad5bd332d39faead23c68a5d8d9daa5c13d9a35ee4cf7efa58354adf24f5f1faf93569d6a3e522764fa69f7c6fab78979c0948372a0c837816321a5f97be3006fcf569f77253852d7b917ee37b0014f95bc45a66704d56a9e3591683539c96cb4b682d1e63b4c83bf1159d8dde4f7e2164cb1acf3742a4cdc869fd62b6d6956ccc83a5b6c9f4f17c197831da073e1a8d740facfc62590d4e10d26ea35ca894a85e6b9b2d152bd4c56a8c8b3e7ca97af72db77a5076b5497e08b01f2436803ac72b5d59e332d4b7a66b097a7a4ab69406e434d93048acd26b5401ec2f36ca5077d512d9315996a582d0501990ad3efe9018f3a21af133deb02663)))) (s 99 (s 73 (k 5 8 3 4 15 0xa58a739803b0db1d2e8d8a126e64b07c500ccb0210fb45b9e699ff70e2a4476ec03bcddc9c6c451674c72f78e6cf33c4699cf99ad21e88edbb80f04566b40eeded447ff4d3d8fda6c336e6e5828f33576f8411c2ea23f6e7e3e66eb4dbd8fc6ffe9c218c15ceadec6236d4db83339ac7986fbf012d81b7372c2be3c36af06f61a67b910e56186b496e130a067db43baf0831962dd360d0866384f37b3d58abf799fb95e6eb84c1f239e15b7335c5f22b3a11b62f1cab3b7d9e62fc260362e32eb6c690dc39689356e6f37d68932a01c57bb66bfe5122c0e7fce144af735a67ccc28ab94f370a6ee3973ecb21d0566240503acf0db211ecb6ac1bd3) (k 5 9 5 5 15 0xacb56bfa05c6ff4a0b7e851ecd3ae7c0ad66964bf78c2cd03519c59c034435e02d1c156b2fda6d76edcf248c6644f73f7e06a54b8d86d05a81bd3019ab9e15acd70700e9f42b4ebfdef7c0c6659a0e75581bd351bf34cd66cf5a2b2469b5ef6db21abc6e391fda8ed387fa7a70bb37c998ef56bd0ebdab97e465b1d8791bf33664b0735fae172c3b148f36ddfce69374977ccd8681c15ce3fb84ebc8c66a385ceeb03526172fdad769550a2fdc660ee00e39c0ccde998d36985bcb323c61cd2fd853d694c3683097590ce1b487f7e0b4e1df9e6d039835c1a74c2936bac12d0d9ca407a3c1c3835f894dd68f9480d29835adc663d25fb9cc8e80b5490bad76bd0ef7c39aa786d1a625a521362571aee5ab3ebb1a471a39e94c1b56c9fce04a76975d19b31cb11b22b2c98c7385c9ba7cc7fa8d2b82d92d59632cd0d05915d293a784e0689f2484a96ac5180d3680455af6b936bf32cc9006ab553a3fa367ccd57ef7545b75aafdea5c17d4214665bd64b586b0db3e2b75b5f99312516f35eb91ef6c11a9a8c354615a3366c3576f37515cc3692e6e7375024f36c5eac32653dd141a980cd48e61d9c0f8b)) (s 75 (s 97 (k 5 8 3 5 16 0x10babe4e6496f936e237ef34e0c4b844707e84c81d56957bddc96334fb937f4957d1e9c1c97ccf8b5cf1e3c83ce8d71bba60bfc93311ead16e972fcc6707c454cd40fa8ff298d6b92ff2addcb1b9240f7282d26ad49655a8da6d5411d5adf9bf7ad2b734c56031cd56d9b1c962b60a8b69aadc9855aa56a0f12d66d9ea8470983ccb2272ad5e525dfebd0c5293ac1a4d53b5754f132af947944d068d60b5d82325ab7bcddae94e2fadd5a894c1f11cb05ae79e648c67ced695e34a22cdc6ff7b96d9c2fe97deacec6cb59bade492bfebc1ab488cde48431aaac2b) (s 89 (k 5 9 4 4 19 0xcdd1938fe50bc86af34a61bd93cbb951d2c6b31f21972c26e9dbb956a4238b3676b5c8955bb334a755ae46b9d719bcde570b8d7723a603cdb07c64e985031c8d9f1ffb54eb9f4a8fd215f16e95e281044d29b5669d4da1bb327d39ba6d56617706873dce17eafa1cc77669d123260eca984ff30df40eff97e9dbede9d8d3cc96a344ac68aee0b22619c1e833ccfbc258b52ff28475a4332cf2c79700b71a1404243b76b2ac937a5325cda6856f933ef35676b6e9a944c56cf73ee192ac7697341a8c5fbf43a71f3b6768bef9844e8bc1b79d319aeb75024432da99e276b5c8435661b4fbcf77241811299c36a0d4b41aa78131694d369d7f74a187688b6b1e74d326a258882f8b21abdc13a674a34c91306e6a9159ca5585443026a4258d52ee8d506159b381a0a962b4c9dd2add624db7c26c68353c242f83f09c7e4f457e17913366191538ce7d8226f44a634c8bf56e3a529f2c32dfee90ae524cc26bb401b3c6c3359d961df36c37266d75911a45ab30cb7000f3cda25bd3b9a875c9739ee69d2641397f35768565588d52eb33953ff987762c6fa2348b260d3e2f4b) (s 84 (k 5 7 3 5 13 0x5afdf46f1f335f9e2a34a329e238b3615ef72fdd2835bd6ca95dd8473cd1e5465b8d15e9c68d7a592b9d92e2a8af695c53a29d1cdb978469b8b5a0442ab7e76367b810f748ff403e18ad93243b8ab7182d0ee54179d3d955b8dc9a6ca200fcf46ecdfa6e31a7095ee71a297c5bae9d133df068d349a0588d1227350ac19cadb3e140ba2db6e9c18a5e9683) (s 92 (k 5 8 3 5 16 0x20eb93591c03a2a1de9298d1e4f2fcd946831f651a4f34a7ea87e3c0743d5abc7ee734c32138b7bd46dd251efa5a22286b4045e2a0719a69daf7b8458bc9883046955eb4a6ca9cc86b91af098495ed08f5b2e8d99d163348b80655186488aacc24ee177a68b179908980e3264ba5191637d039d3183f94f1932751134a725aaa1cc82353991efb5fb88e43b8cab19a6719a67f23f30446e335384d2fdc243ba2546f4fc93932226db4dba5249a6990335670b5e9c5986d9b8aa34a50c12fca7e27a68d93c899b00645aab70ab8bfc94bf59c019113d9a6cf66e314e44c1ea9df9fa68f4dba007c5ca4ebead3acd995ef66e378e2f75528d8d6f5a964342b56a1c47477da19a1956ab17bd34d84e99b0b6c134e5b5eb31ccf8b5db8deb367f8e6f4c4688dc53179f85de78cd99b5b0dde58c2b52f4b) (k 5 9 3 5 16 0x1d2a4a71ffba403d33593fd22b419057bbe6516c9325d00f8b6485e5ffe2d2c77ae79f106857b341bb7ea80c7982d7522dd5ab7a55a2765518d3924976b5eb97e1fc43d74fd73a7c58cf71e26fced47b9d38f21ba59564971a5bbe240d0bc87fec72e1479ec018971cff695e15a834062b6af7a51bf330e9875e9910d9eac30299719c6639e0d70f425ba4ab651a01d4497c5c2348340e2b5463cc1685645aedb38925e35df234acec9d2000bf57115ae48f5cb8ea8aba2c868b6a57b64808ca2df21d730d987adb6987d96f982d30fb53d7d371f168b5ef1a3820fce76ed34dda7c80e79e0d0e7391cc736dbae4f6b89fd0e360b5cbd2036ac8bf9a14d342fc217efe6910517ec67a5d0c9691e14ae242321af3547f5c168168ddac008c18d58df42af8aa19be623fdadb4c3e3db8b2bcfc21e80638c9536a5730f88ec27269890dde67cb26f5b8dc67288e4ae0b416d714764f42736bf4d1e14c992f76d0ec7e98a1bca80645fae138ff5d0f4d1678347513910d6158334b52d060b6a9b6b570ee8b609e964343bb37d1be648db639ca40fb0ccd49eb95a4995a5ce192743524196d9489ea1b6b728b59b17a0367c7b640929bd61343bacd8ad1681ec20c8b04e91645a2ff22eb3477ff4e2cc36ccd12941b8c864bc94a51d98f5ba56b1acb6b820fb5cfc7ca40f5445b263bd0d2d07b3793c5ad655a93))))) (s 83 (s 105 (k 5 7 2 5 13 0x757bde6b9f8923c57037523bab9f0683c41be13eb94a1fe817068332ff857b951a2d31eff1a9038cfd68b5073923d97bbf930abb1aa5f1745e344d5f14c9b6d64bd07068a371a03faec6e264e0645927a80f321254f85a27c1b2d9e433573d0c6906a9559241cabd7034a71983a049a25ec6c5fb58b89945e138b5c95f24438a8afc871530af4b) (k 5 9 3 5 19 0x154851e79404dcab649374a2052c554a48cb602532526ec4e4bcda07c320a2b4ecb5c69172e73df17a217666cb488a0abbaec8d725e3279d6032de917e226eac61a159e5283c82a2d72136813732655c25c6932e97d6a58e5889492f730196d1ec4bdfbcd051e64df999e5498815f160b71927a8c73c495de99f334c0423d793d16c17b364f2a3ac0663c1b47b8850bd89e94ad710795b4deb9d5d4f45f591ec942ee340f03e2e06ab08691e882b42fb1d950ab85928af568d7ca4dc69b1349b43405fa5b5371aa7a27ee2b688c7a0322f49c6b8db69169db6c97c5a0c66b87a8521a8315b8dde875f5916a794c9e99d1d1719d017e96a5ead538e5eb9d694f6be492619d953c17a324f37e3de84cf1275ed726148f53e97d6a59963921b076200f4b92196261962e2b407ecc49b8d8382b2d019161993f8f54a8d89a4da017e96d4ed4d2e3956af540c95e245b64b9e7135c7c44582c9f8b279d7b364fb9ba3e2c168e4580f49060a1ddc2ab9e4f426aca8ec65cf43418ad1035e925372f14affa62f8dfb244d5fb2c941e0f11ff97e1ac7284623577daa435e33648658b83311ecc16f67198af719c5d9392d96d1e1348e34c4d86b3734c471a1522d478b8a17956cb54bc05fb25ac961ac4c864a8471faa0f8bd1ce5fb8fe517792bc245e8048e4a8305a0109c96f4eab)) (k 5 8 6 5 15 0x660f27e2e1e860b47f2774da3ff4ef41eb39b55d2b5717ed0c8b22fab4eb91ea3b57ef1cb9adb7d84591d49b24eba77c1e360c9c92943e2febb9a45c169b08bfb70ce3034045e335daa20f556a21d86c0f011305bd9c1d02bd9b38bf27f973f68924386f51e74e1eee4963f099d7e2f4b11a4705a2b48fc7e1715bccc07032da473ae6dc96c9e337c60322dd24722959ae9b6488703c1e4d148e0c43e248f0330eeded583fae6f3936e395ee5c11a25feb0f7b5ccc72074a6132bdd8d4a38e6e44e7fa98643e0dae878b2936ee08e83b1b033a7a5bd335b6ff3af531fa6d4da49b621ad2e72c4c2b0503ea9d3d9b979560fadd4cdea1991ec453ce7d76f86556740af198af76b722bf5e130cca9d312ea9667370cf37b9d83b6b6e739c200f4b7a7a3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x80000011020800000000000000000000000, 0x200000000000000000000888080e000000000000000000000000000) :=
  (s 125 (k 5 9 3 5 18 0x21e3cc74a72bf2548381a5c64aac887fccd7819162bd2a6601e46b6d7e333627c31ced556448540bcac570b7b88f47c94ce9fc9d2647d5ab8eddef39d934c8969e0cf7227916734888ff9cb2e47d7ee2a4583399a8730c1123dee4bbc5ff911e73d2ed6d71865e214989c8c936b23adf8a4e30165e204be9b87952a88fac370d454a4f472b955cc2e1c3329e83707895c0587978854a96c4ff2c5f0e43bb5b5b523d87f739c3321da590d738a985a22e1257b1697a4aaf561d2511a62bc46045a4d4381795ba44743bbe98fc8fe48339db6b807e9156045a9663dd6e008f0608f0bec907798a7ed32e0a77bc0d6acad4999907798a788dcacab24db762d15211b958d3d1a0d03e845abe06d73627c30acb6897e459fe517045b2dd79ffc9c6c126722c2b0556e0e052e9695e33c04489ed58d3dda6c41e57eac0ce82c68d39340831615a243093c52715ee7f25c41b508ce9c0dc3eeaabd70fb1a5caad5bba40bb1b44d88ccd164698ee369b2ef7e783b49d0abfad71a9b6daac86e9d3c8a6bf06ae4d9791a3810f020c32740047ba589898acd34b52cd6e9ec41dee52dbb568cb385fed2de8eeeb6b332bce9b0e66bf05979b2689d7fcb54d189c8ed36bfce0330bb4d534600699d6fb78b4f29c753360837f0fc87d3c8be4cd7b60dfcbf61715305380f2a8731a591743ac9c7c469f2b078da6322ce9e4f50e37d81e9e45793afa7e2ec56069e75d939533e0627d36d837ffc95ed3f3717eec853d25a71b02d3ceb7db9dca7b7fb61a7ca95384af714c4f46aa538e9a0173a02045b1387e3) (k 5 8 4 5 17 0x1b2671ae43f2a44053d31a257911b365ad08715a0d63817449570745986340acd46f80dba36464b95c69a38acc6c128d3ac0bd2659d0d7f2f866f1b7abc50cc75922ecb53f94360ccc233e0a27f35696004d240d709bdde441f57df1996e386ca894ac3873f0320fe4f8e86834599fdc9b69d69ce8b170b2b6081caadabbc8081f2d24fd66cb6aeafcba6eb649fa50e1366adc7099413c1ccdabeb2c321d8d32615e7494ab5ac9746a4cc6f820c0c6dd18d2bc19d0d060582a25a8abe0e1486e5fe0c634e94ce493034f96e1c0b71926c68d049b0ae10d76e5fa215db958f02b55c3f078d0625c93))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x80020011020000000000000000000000000, 0x200000000000000000000888080e000800000000000000000000000) :=
  (s 87 (s 102 (k 5 7 2 5 11 0x48f251271c71f8cb5f690f58ccf948f6389cedb2ff439e2cd985a277be4f7efdee54758e5efd1fdc72f7e0e2fa6b13f1dd66b65628433339a979276abdaf290d2bc2333654bf29ef31a4a74b4080a4ab12249f2cb8e78ff1bd6d483) (s 86 (k 5 8 2 4 15 0x6de3df8c04ac84364ecafce16c73b25ef72f2650fc36dfa6a3456a39bf589165e9ce5dfc50f02ab5efc4da9c61e334db406fa9cf15f9fd311d6f756f333895e288d5457e53b0390d53c48d6eb3ce27335aa78df8ac5a5324cf72ee4b70ff1aad2afeb05ef90cb0dd4b2ab3eef7860a4ebf1f5d289764c8b9523dea1e2d39ca07def62b6a6a2cd1252b2ec567be40b14dca47b6b4ed70be69d23e3857b365c74afb4da262f5a73cc324c6511aed3aec7db5f295ab76da05bcd028acb2a7dc62adc64374f11295ecd8c794980c9b35a22fa6d91ebb1b83f3615fd69c7a3) (s 74 (k 5 8 2 5 14 0xbc84d38db539394ab41b1584dd6fe7d2fc565ce9a00093b34c8b7e54add42f3ab1a642f2ae76e571ab52ad8bb9c2c5d867399b675a59793794b9d6569c56a588d44a2ade57a5619850178aacc47eb6cbfd2deea6cceb87aba505e59b29a3afb915a53c5b3a244b36eb7621ab1a974b66975d9605e7cc52b8f07b34d2b09a006b32cd253dc2254f3fcb8d958b5b8d58d59a26d89b4cf45ef31d0d71a5715d73) (k 5 9 4 5 18 0x2d426b511354d4982dc4d8ccd818c36f1637aae618ec5d7112269a643dbb522be70b61b3cc88f62c1b18b159d662b54eed8a23cc7545592db56a5568b166984cb31cd352ed6cf2162bdeeab1c12058ac02b4ecf1b6169b58653d9e25e8d8d8ab9dd1970aa5db698ecedb4b82ceb245a0f855a974abc466b9168b17815303d005b8d1ecd9ff06cf01ba9ad2b81159375d243b866f7a1b57fe5877c9acab09b5deaa1f175930724c3ae692a7e6b4619974901779a54e179d570058cb8e95dbac46df7636211c2c5c87ee986655e8d22a4d9ee92b5ce8c40b352c36b37c0a9dda278a66694d15abd5aa6b664280d4b61a7364ee02bf0c302c6bf566ec12f8bdd373b093dca768d8aaa4641d592b9a576465a3f5e52cdc8365392f52c3baa36f8735ab9db6c5a28dcaeb7be79ae2b09b14299ac065b9305a61fb25c7d484624958b25295ecbaa635dcbce9e691ea5f29978a65cb54baa643687d04daef8a233a32e79d8c2682dee7ad5bd2bc33c23e23a30195e29966e1b729eb31a2e08d13dde2b4416dbec6f949733ae570ff9b97b8b61e302d17176bef0ef87c665e2c2d5e6091697e88aeeb7ae7689ce99b926569f3f5f1aa893de62f9a564b5d6c3d6ca2348f5e7d6c400949a7f9a561a90f6f2bdc89d733c2eec445fe579aad32fd589e3d0e3a48cd66633679b5746eb1a4a7f3c38ddf2c8c68df0cf89a45af3438cab84b37fa62e8aa7dd3f34a7824e9c6619118d86ee4c2680faae635a13)))) (s 103 (k 5 9 2 5 18 0x520fe5fc47b84dd8b372b11d94bd4691146cd7640cfd395a24468b1ea4418a1fd35ceb254f2b15aee238672331a67ab0abf3bdcd6e5654d339467ab2b9d5465d36592ef7f4dffc2b2ad064cc8fbf7be58bf5a474ccadc3d9986fb676d98b49a37cdf5cb182bcda8dcedda2934accb1cd476bba56474705b67cdb362e2bbcb51395b5d9da5c22bb37c95361d50177509ae032c31edb53b981bfeb460634eebbedea3b65cb9baab24ec58e469a2d3646606b41c968be64b55bf5958834d833a9216d061a4f58adca1121838ccb7ca39dfb823f4a3b4fb995817e94595c2e0c4aec4979b457b85feb000ccac69b2b059a65b2c8066db418f7b081c57e90e3acf771e5e0b6ff8acab05109de66c8eb688d2d0785c2edfd9636d98e758f34d8f0728ede33addeac9ca709e160a9c533de32339699978abcfb243fac72298ab9e95794d840ed48e234f05c30d07e3) (s 79 (s 93 (k 5 8 2 5 14 0x3352f11edf06c37922bdb37551a74b14acb13594234e8620623dc640118decb6ca89c73c7cd256bce9383d11a893fe992ef0ba6d05aa364bb53a615c4d1aebdfeb65b230512e3257a3b9a638041cd68e8f582d4bdd2b5ce8e3a53a32dded95c984f2bfcc5754c8b54d8114aaced3f515a6d32c96e5702c93a84e52b4745a190d34cb57fa1cc83074cab31ba78e662ceb058a76a8d5aca65c626a52cb6e576232d16ab9c60e0d306ce55933) (s 105 (k 5 7 2 4 12 0x66e83035d56957aaaaf295e6d47ae53691a65443e9a6c39a33fd065eedb5edd6545e62346fe1f88635e290448b7eabff2c690f478a416b7a5264b6517928d75658c48c6928d38971b2ae06c36ce558b7fd61af5c56fb5c9532bd88f447b75bbfcb9e6657fd2f369b3d1ca46fe48d0d0ab21e29704683) (k 5 9 3 5 18 0x356fd306d6dbdd8aefb3f45bb0dbb3529d6dcdb778bf6dcd2c882fd23ffd72923c934a7e8ba5b178189c3335a6b74fce7c94a7f9626bb5a9f59d777dadcf7ee6b77e503d72324f654656258e7426e33c1faedb9cc430ef33b4bb309e96a36dfe54d49e6dc1fe8eb7f953eb1cf64db9508376799a2db3ca6cabc7035a8d4228d427338b5e317ebea95956340ad3327aa84973288a35daa972ac68d4d97a973dce153c5aae6868b4cebd1ca95fd3385f4b5daa2939df4f6e6132248e9349b2c88334175be96bb74b4683529e576b8403ff284c4615d0f16a9ecb632841ae6bb6e877b6eb8c73674cfd165eb8174efb0d6658b3f335eebfe6dbee3a4acd7aca8358178a85d6fb4b51d57bc81afeb35a479a0d383a527831321a40d2bc55262c0f7254ae3862d59db77f3b4e39f9aa60a59eaf3581659fbc18192a934ae2b24c9dc0bf46fe4bb0bdad93e822ce869f2b4d91ca6ab1ad0725e2eb306e0ee52875a6a96a72ac5835078ce768ad4e6b2b76ca440a5fbfa79b60e53d4195ee871350fecc32b34e8c7ff4f07a5f8af7a323e97fd17085ffd5b738ebd1de58f255aee441fb3d2c5fa378bf7068ba7526c4fa6e9febf1ca91c96fdea461a55c493354e3843309582ab71a0b339ab4aeea5597255362ff3b4eca8d1546dc7ea86b32dd30317e98b566699aca52ae0d3b191f55b8d3ef62b2c32fb52bb055b4d12560f753bb812a4d8c69c67c596734ab5a41933))) (k 5 9 4 5 18 0xc580aa37d63f0bf17a5d645690c56d055b1d518bc099f0a9daf9c9532e4b81e53e56211767ebe2b16961597ffd719f254bb132a97aacc38ca69cd1dcdf5a075d36e9637d15fa77f380f09c291ea38523e56af08fc6615c2e9f874531c056653c2cd28372b5ca5e43078f22c3e038c86bdf551b5e949a66cf7afae0030086aceb375548a67aa69b642e3d785d67469361191e76bf03bab7b2fe6ab71664a97d8d49a968914d9f74a5c1096e1291ebb4e1ee34c9a4b8c4c87022b1ce14079bf7e13cd62f6b85d93de6f3708f9d1305ad5794bfe6d8eea1344fe6cdf54a0886592dd25f15b13654a33d58a4c6b94d776ae94aca977441d9e47396eb4a7d619f671f55c38f7c0daae27dd357830b81691be880b72f267d64348985c0b18d31cc64efca7c5caeceead217a862ea5f291d4bfd557eb489d36cd1b194a9e6d585713769632f3a51e1655f2745a70b0bda6e285ea7c8f1747b94bec61623148a6b77b9dce8d66d0fd3858572b4cfb044f2b2484d53da82903833eb8bdce16330af73672264ced30b8ce1546759a7668de5cb1d259bfad2ffe32cfe92ffb931ac2b14dd05e24a392d09ba432e07fbc4e14bdcd57a3c61bfede215fe2e95eec2b53eefb97a9d29c8c16e902a8b268b57e8cebdcb5073b5e2adf68acb548a5b52ab6b82cd45615d26b355a8e4b28e8d7e3c2f85b87e3c8b29e1605aad9efa7ae6368973dc8b45d123a6d0ce925eb8cd47ea5de7b98d1a76ab912aa22f19913ddb8cc11c06e03922ba466b79b8568d95485dc685474d669f0d6ef7c5eb528ec9c97c5a0d6b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x80000011020000000000000000000000000, 0x20000000000000000000088a080e000800000000000000000000000) :=
  (s 105 (s 87 (k 5 7 3 5 14 0x217aacf052ac8be892a12716ab7aacfd1a4b6a98290d018b2b1c2d45078a43167cb7c6c73b080ab5664b679509759bac57ef30791ae5c3e113a533a02ac11ae498a84b870bda6b9f5fe7e965dcf7544995665933bcc4d227b913e2817bf0017aa6c565a28d78ca5669ea1177588d53c768d311ae47aec7ab44e83948b146c5e6cb2db33569f011791311b6321a53) (k 5 9 3 5 19 0x18c92ac1f059e94e498bf582eb52f4cad8ba4a6b9129260b648d37793249950ad84930924bb7ef24d16e965fb0ad1693316ab059952e529242a0ada6b4d4a67b649e13e2da6ee4c9678965b6cf7d1964de494614d86a96102876e106bf1e144ce322dc4f926193226e6371b7d93229c894ecb3da95cca4af3c5a66ef257518558f3690d6c85724c54bfe37e124bbacf3758952e6fc79332ad6ba562c605ea0cf03e8d387853072963c49b9560b394a57c4d9d960b55ba9c2ac6f5ca64f4a02d0af8cc2f5035e27db8ad0262b709f1e235464311a23529c910d29b8dc2b8ad0789105fa37662b7d3439daf7c5ff59cd6517fa2b70bf7f47e49cd981321b8a87c6e5f9b6a1ec177e2e4b15a9788249041b664f8a5270129ad7b37175977c833abea5e64a14b6ca5e0c3280648ae4f9212602530a60b499913054bcd87936fb992c59ae46f6a7dea42392b913317a90e4c84103da63c26a9305fb92c9895e2c9ee416644ef227c93548171a2a4abd57305795204cb86ce33f7a923265a509996d7bc809f24ecb15a678d016ab14aa9a2d923618d86d649bfd6a421d8ca7b87981af14695eff5806bacb8eebb5ee51918d83c735da7424ec4ac932583a907be2d055e64d84ba96e57bf334c8e60782ff6659332ac769b1868dfe24b25d115aad56f6bd26655c92e906c3)) (s 130 (s 113 (k 5 8 2 5 14 0x297bde69cdcaf858a6b98312f57aaeb84811cd50f798c2ed468f504e46a77aac1fb19594bfe05f09fa7bb81792c2ca723a591a4cc086b0a6293218d8202f56ebcdbc7fadb4f73ca64cf36a892d6bbbe9f765bc5a7112f5aac1f5bdbbc735b905bd773dcda9cfabbad268518905d170643687a3e6e1625db7556f3e67b678b67fc50e640c256a3616e53c6b863b1d2d7308a2cbb9e90dbfd94de665593354b14258f5e6ab7168be3e5fedbb9cd22f0bd5bbc08996441eb91b0d53d9c261dd750b98d7ac29913) (s 117 (k 5 9 3 5 14 0x1e68d014bf69bcd62fd6904cdbec20298c86574af36e57e2426b5c642be119d3299c5d9091b8798d2ba5ac5e9374b28d4005c5d8a60717a179bca62952ae18de6a96130d82667c603d74341b9fd53298d614f6682a668979bca7034c8ab9db61a64a25e6cc643729f59e72ba13a1aa4641ad6b454ceb3abec90a7639acd1769e5389a34c72c592eed62ced9cdc5de57c4993eb1ad873b40126e778a9ea36b99f3a1b6ff126ab52f326f34aff6ff5afad96b37039f7c2fb6990c3b73b9daa379b852b99f382f87631cf1f94c2e63546cb81942bb1308c664d26299da24c27a45ac721474b578148535d2d5e00e6637c570c63926efd25ea4c865b712b4fac4316c391af7d5709be2a884e66d9ebb98d86b1719bbea912f9a6acaee433270ecbc4e256bc5a39b7de2799b4d4be6b96b9379e26ff656b5e532ce26069981a321ae30721126781823985e93c0edce3e1511264cc6c3b4f1bce26c1624cc68973e617c306ec16b3bbad24dc231ddc8371c4bcd6b1ed5493bc6bc2c1445db85978ab8504b44f9f7995d4c498cdc283f7949727b4b1b0cab) (k 5 8 3 5 15 0x85b634b8ed94e575cd64248be9356e53867859a48f9531fdbff29a802689d2f17dd1d6435d7efb265bbd37bb3daf7fd78ee6d90b7bc33af936ff13f92f590d31a21eb02f075f5e730beaa544c61719ecf5719b6bb718d4a487c394dd6aebfd3b9de05ea9d01ea455e8c36f678fa3b9bcd3ae0a47a4cd99e44f5630d21aadda0d0696690cf22798d2b3ce9158a4c59e509a4d9bd5bca90d170ef5b91ad86b0db8d99317aec0aea598f732bf7b122f766434ad26a64692fb6d49320df6ce2b29aa5b16b351586978832213226134ef0619dea46eb7453e6a4d89cb71586c5e2c800f414ec74b60b4b90d31c144ce934e723579c4e2850dca2f1c673f0ecd6694d95b7df2dfef29e930bcdb9dc4e94b43bf36c8dee7e2d39ce6b49b05db76ff6d307a6cf19f361a8aad595d228e96a565356999302e4b))) (s 100 (k 5 9 3 5 17 0x72c8de4e53e6eb32a0be86db4eb8ac93c719bf4e3a9c0b8a85b679569c974e4b1c4186dd3fd68bfdcc730fad3e16ab74fc302d13a78bd6bdd7a4cd984d2ffe508817d1e168777a657180c3ce876a9e041370f71bd3a90d00a8d7235ae368d49f972be1764beedb5548b6dbc5b6d5522c2b6ead5cd7691bd036d1abe7c434db6d22d866fbe29a6f2b91359a0d0be468d48ec8c4c29bad8ea1e4a4785dc769adfaf29c25998d1172368ecb599af311c34a78b8765bbd53aa1dc19867b8a0ab02d6b6cb2f33b1f36c7578ec9b315cbec15605b0e49fa496fd50e3a130419ae35c3c253c724b78684deac68a0c80f7266ca675ca131ced1087cc5a43d55bed3420d68394cde79b668406708de0c760b36c94d620df35c5f75c92171817f10a977666937cd2d2ef0cc03654e7cd6b7c837a1a440c51853c9aa0542925d6994d9bfaba83e6c302d169adde328d73452d1500162b5b7443345a0ccc9d8e4b) (s 140 (k 5 9 4 5 16 0x295a71cb55982bdea47398448a41539be72a0a4605e93367aa7435c46ad3011b749ccb20dc448c0b9270857a3828f7720131db6b7d60b21c3dc66b93867b91a1b046c34d903e1c4d02e6b5cbc1f4391a0574b7c4d61e166983d7bdf744e6ce46905e437727c371c2779ed65aac7afe800f3ecf1cd998c46a9e235c8c5c24d86304fd5ae05d7eb5e65c1db136a99b3298d78e7716424c794223d60941bf4d2f7ca8c4688e269d683d54a36265ef65b9ff16531e64335b6fb2ba85bc280ce4694c769d61f44e46c374a05eefb415057ad7690c6b878aa47ab1a83619294d53ed7b9432633586358a4188365a81eb918259599dadfac8129c7d2f8dab4d4b2538fee609b0c8baf5f541820cc63cc99a2d79a1429a334818d32bdc838d29a56fb50e1479b348a3495b0c9b8282cd0add7d2b61a531a66b7f36441c66eb31d66d0c6b4596180c1aef3a5d6981b107231515de78bd765b6dc605c375d97f99678b73e2a0d946aebdb60515a22c820e19be4580523545934630662ba5efbb4186cb50ec75a919675bad055863431a578a0916cb2759a3798d06c9cc1169585352f1636b1f0a84e86837221ae46534a68d345a0df421331ee61509b8cd694d2668b1922d2f4a6838c937baeb802e0664c126f44e4b) (k 5 9 4 5 16 0xf4ed750b352f42e090a26e978d3c49372ac26c91d864d7217f0f08331ee84e1109baa419a9625acd6cd979e08d9ab314e806f15a3678322f821e220c2245e3c8291a0d0645fe91e7858ed26694c16a5fcb52f06297441eeacf9b5de68166f067159add625e45e49d5c97e9dae25cc9d985b5de06b956db46ba05212572cb12e46da67bd542b8bdd98e582b78aa5b3f4f03499b3bce29789e13d0ac2e39b3227ebeb0ce04a5efc469a0c212c12d98a027846cecb81b69dfbcf685715e205cd98334a723713b5c998f7851ae25c931506f1784dd3ee5980cc0bf1bc4448ca02ac57bf4c4067a50e558f32670a6c3c833449988d03cc3decb71994a76c74189724e3297dc74cf93506979a46b8b313c165fa20d2f8ac89de652e45ad942983381a297be06e0c39b2ca4d9b2cf74ac2c2598eb7bbc5083b2cd3f7e50d37982d56c3312c72a736619c56bec85306605a5391e567b56aebd7e6ad6137874b5b3b4c4ba90f3267b9767cb037ab0c912368172fd98f799c312ff6a971fc079a53a5a543dd59aa850ede2c0be12278715d27af4be2959440216428590bd2ba1a4bad868b392fe6adfebccb1a14f87b922e2a558f33da39120ae15cad9f0346b8d5d7c3d5b19e679c956a1a40d1afccf39c30a1134a63352f10cb4099992706cb44fba02699e3d6b927ead952c1a778d34aca6e9702cf6f31b24785322725c8d73242b42b45b6ff45a4ce668b42be2c9798b9c24a72b596cf74ad018e92c89e6d6513e49c9013f9b87f1fb922727bb334dd45eac6c8b1880b112793349eed12e8033c7864c77ccda7e0af6ca5f4412d50a4be2b22e1b44f02e06dd62129f0dc603)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x11028000000000000000000000000, 0x200000000000000000008888080e000000000000000000000000000) :=
  (s 121 (s 140 (k 5 8 3 4 14 0x43279b0183b40e6b64bc2709ad9daf7fd2de3c4bd098ed1a725a375f3665965a341e60ccf992596dd66d03c19b91b8645aef6ee6fb7db429a5e2079fa70b2edeae59e910f5992cb5da37825eb1e2b33ad96c1076a919d0b11b34c3bda6c338d399a6dd323cc8700468f0768edebcea69cb365b9dee9b347b29ac7ba56cb47bb2db66a422b8234a9aac926bcadeb11ae355d4c9f183cc6b6581643c566a3) (k 5 9 3 5 17 0x16ae444fba519c799ae5e02f32a958572aa3eae16a253b36e2b7ab3490726695e2842ecb5cbbd62b40653de4a84fab11a2dcc3652b8611e2b126ecc14d32cbef9433f87289b6a35dbc1cf3bc1377fc23700715b29d3b298196da633a5ed321e5ebb0319d0eb23e9033a8cf9ded3be332decb6d7100a1196b53e275351e57035ebc0d0add86350f906146031e6393efa93a31cc815b2d57421a90d48ebdcf3735bbd85e6401b93c546fad96e2c3ad86d3168a33a7034ef1aedb6b9fc914795fad12eb3d7b7ffcd95aaf24b7db0d41f33676596715bd0b61aa73ae64c56b2f529bad04f61b4dd68ec92ce9da50b2beaf17caa6cf647d5fcd96a33a64ab4564ed7be0596859b302e1c2e7981a24cc6caf534a23dc6a11e4c744c0615a6d0129ebc11ab4c64e1991ecbf4ebf069934ac769e47b8732b047b8700744ceb6cb66cb526c2a6d99af2b81b20c1376490fe531f5703632639064c06a3baf924b87b29c79e2e12f47617ec2f1daa32cbd73bedff79762d71e59250576af4a3cadc6dbff0877d247bc6508b4ec82b65a3dd4771d21c78ed25ca43fdb7fa56f4c2f8cbd73acb2244a3cd460354e9e14e3d6bddf70bad7179e5484be4fd40a2e295a426a43ccf998e5275949991b8d2fccb7af5212c32f42fd1580dc7ea3b406db411e60b567cc7698de2ed6c969eb9d784c46805a0354be35f6b65bd3eda63479d96cd33c5f1b4ce4289a1169f6d65a31ff62d3b2327c585689e2c7efd7b51ddbd3bcc4372fc1e6d7ae543e36569c0d6bd66d9795b82dd8ed5af77dcaec9a8d0b05c0d971a2c8d81b310886193e0e508cf822b360d305cda179f0d863d490e899644f2cb93426e5833)) (s 129 (k 5 9 4 5 17 0x292e473cb205c55658f02566598bcb2b360780e9fe6021300d009cb3c81f89926a34ce4a0fff60718b42113b495665a2d28fade07dd58ca98df4d6d7795e76e3719cc371b6ff69be5d8643476f1f0583be668f33599f335350e2d33582d9699e278f3b1a75db2c7996acc8985361a55ef3cc61b84de9ecd5a2afcc61a28f1e07d6d2a56654d86c515f63999f3b4efde2cac9e6eb59a8de6625a379f8acd4ab85146cd5e7ea4153d610c96a9ab3b044d0bbc872096bb56a79bd6536f308b31d94d368972bdd804c33ad16b1dc6f3187172ac782da878d9e51275156accf99a8716b8f15695ec5a98bcc82cd599133679b4d6527ce53293efc5f332acb2ecbac7263b16e3fcaf7312f65ac465ca78b90e05d3f3948ed31a12a8090eb97485d8f52f323945053e5b5c13cd315bad4eed432757e485735663c22c89eab9e02df63019e40e2c22e0cedabdd6a08ab348ed45318b21c3f54cf3e30d09b2d32644cf37922cf28583312db2c78b38b990a6b0da829c4b1fc4eb2378532ad59a2535599243b8e5efe2d69ad30de2ff7f2bd6894d3272cf37a65c4b32cb285c2d1639605c0d03dd6a3) (s 133 (k 5 9 3 5 17 0x31a65892395719b1b52d0f38b88f1beb73e00c44abccd9e44c2a2b94d371619f73d5fca56ed7f251d96542598d6bd4f8a0be133d068333aeebe4b863ef394f598d7bef6b16a3b9af7fd79073c48311e075ead23d81f351997cd9ec480cfc837b054a3e2f32a420747cb1aa30e705e2f77367b99a2cca77ad90399e4a72a4399d7db448ab8914947658168c5e4716e5b4a7bf40921827eaa9bd6793bedb8825a24e221c0ecb1cdcd320973cb53c4ed03b9061c0c726461ca24da8359571b79540d74b696d96247ac0b25addec88fc953d83506bbfe89141f073542044e43d763567eb7956b9963b419d641b9dd851d6d5ae0c16f5a2479b982e56f930b59fd5dcf5ef7067f565655804bf490f49f3f48731c91ee9ef6560c5e27c863c1c2cb25338d0f38aeb27469aa73e71759058236487c5b64ebe507329c7c29e99e75f296dcad46a56582ea48769cbec0d28e0b02ef223b5d5ce31c8885fd6207de6a9fcd43f810e444dd2d8651eb8db3cea2bd13ae1decbd4992d1c097c44be16b3e7990f294b556a1605c0f93635c2f0cb448b32f91b174a37a2546ca238dae186520759d2ec6acdd9cab285e742de2b35328381775936f7be3860cf4bde846c90c4512c16dbac2b9531a05dd28f8b0c95e2c0c95e2cba6b473ee9ababeaa549c2e98922fcc8976372f10a3475b87729d17913cca854f17f3e2b4db759d684b2d1225d12c38bee879c93) (k 5 9 4 5 14 0x566cfb60922f79a67162650989693526c378bcabcac37329b7780c2b44c2e4bac08ebccdde0729a43f25fb700613d519ff92ef5a6a3a4f9fa795735d20a00f92072dad415ca6e0d2f92bb429f2407c5e1381a2bd31c54f4fe58bc07e59f3455581bd21217cf8a12722cf1e4a0433bcb91b4c03ec654c5fa4344983077a7950c07a5c8d7be5235a25bbeb00b0a615d8d73ee9b20783aaf589799bac8b84cfbbdef91a75deff20163414d460cc173aa90faf3cdb2688f0a00c96182e1b2cab6ceb763d2f2eb3a50ac39825b8c70a00f21e799b1a4785007953b4cbb2e2b44a25188f3399ee3acb1eb2d7d28f0c614d178684c1c3c190c36a3d6259134571b6ff222821f4dd3f0f2b4837df032390f52a7884cabd48ed8251a9763755695930d8b12bb9c191da44c0647c8d0ad2d96f360f4b7697dce538297d5089a165b70625864abe9e3b48ba1715bb3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x11820000000000000000000000000, 0x200000000000000000008888080e008000000000000000000000000) :=
  (s 129 (s 145 (k 5 8 4 5 15 0x977d87ddc98a7267f501073b3ee1704385cc9446f57ba42649d6e7c9a61c6665942ee5cb355bbceaa1bd7816834bbba993337296759ba6e3ece17f381e2973ce5eb79ae7f881d0d222936232e768779a4b146b13c6a58a5ef62ece10296b24853d084d2bfcf853ee6aa659d71cfbce17f18173b58bc2133274ac78514f255bde866853d084d06b4d52dc6e936b32e86905bc93a192fd8b752967be27d70b1dfb24381e04da14c0b1ae869116ffa7575dafdcd21116bdc817d6358e588178e749e8d8ad747d01faa05b435c0c32a48af5e0e35e0cd2540ad2e44b534a9669daea3619d2f67b1cf6706c54ce26432acd66ba95abd4ab8c6a54cba911695ca9522fd09017039cf152f1f84f4823752a21ba42fc26934683) (s 130 (k 5 8 4 5 16 0x29486c6d522d3055ac49fcdf184cb2b455906ab4c780ab5a564368eb58424c89ee56b82ad63c3aefbbcc4be688b9d2add7da94ad3b5da25daadde96e41fd197df07cabe9139139b18ced068771cb507169dd36897783b65a52a526994273962cc7654f36dada8c07951d6d34f9ee62889eb361aada502c1420119049d8622a367f344bd27f2978922b122271358f5a94b9737fad131cd201d70aa5c9606846230836fba66f6f33bbd35d50d6e2efae4cf9b1305de31150d097f4f8ff254a7897656935b2ca46b4ac8986d3a767b2d58f399b2b5e395a654ceb2ca0d4bd89698ed19d83b8b99a239e66c4cf9853) (k 5 9 4 5 18 0xa494f4e85bd19de0ef56d77f95220da4ae55c9d4ec6edf4a34e59adb1e8f57ef622eff9726bce93e1c8e9eae925590d968cd02c4846ebd4550354c9e7314a4c92f5811a6ce9b42ff19a4899d3a88e6ba5b097881e39375852a6e443b9eeae5633a18326ea6481eb3bcd544ddacd52f322de84f0fa243a9bcc8e7924942f3e173a50bce8f935ed655f5029970c9f0b9867c17712dae94942f3e75782e664aac0bfda179f0af060f0bb892967973ade85c09d2f365864cd3edeea6b1acc401044b1b1385ac517813dfb9552e7b932635baa920ceba4d5be2f6c89e598acf9d831867aa6f7203725b0dc0baac669e40b75b581889bef6c50281664c6bd52c917002f6059ce60227e0cbf6d7271b44b418cd13cab912f06684dcb0a6699bcb845e93e76572f3415e136b8543d57d9c48567447bae85e47dbcb9c28de41cfd534c00af6b9acaba5358ac48c9f502b9e65c4b26e70a99ade5b2cdbcafb05cc49f30773ea8c9856799a83b9f5424dd360eb02f9716478a5ddc7334c863452eee441a97a4d56a5f097272349302c605aadb390bdb675e69781213158a41a8772d96d8cc98648955f92e3df63ead2982e2506bcdc21138b5a6796ac797474d53d5c0f23d56eb07b19b3))) (s 125 (s 124 (k 5 7 2 5 12 0x113078891a5cc3d4849824bea884c19926681c4bd0b8f314d90053e107bea6581c11996892e01eea2700658f32b2593d9212e78a260be4e8d0bdc9f7c64e858337dac38611b341865428d2e084bd09b964a4ae5aa40eeb03010fd6e93042705e5421796d9ef69f51a245817b9669d2ea24fa2808de1c29718705867801cb995a0cab) (s 134 (k 5 9 3 5 15 0x23c10e8a5f1b58e835268a1fb295c8cc7ba9bddcde39e5711bc3aca6d819b7fda59c9fbf1e9a974dacdff6e97236e77fd96edde4f35b0cebe57dac2817ee26ecdb7fbd79db94f4b3642b0d49c8db7f92d61c8ca9a6de00b05f885e6e0c8224c24ebe83ad86dcd12740de0b4fb3ec1ec32a7c993f049b27d1a17eb2706ea924c8f41d70be3626278415a6d63b110b15c4118b0a808d4759fa9d3624d31670ac5c14ebda7746c4b4e967b2ccdc8158eee14a376ff89b95b0d49aaa1f411f13599a7b2216093aec3b9efa487b8df2997b2cdeed9b85773dd6433627239da49d66f27627234e9a275f86fcd476906ee8f08e68a7c6b3fcc7189fcd2281bd31fefa50f7e49f0aef6e356b088bc6617ead5497ed490b67f2cb37b5c15eb2477923f0b5192d43cc6e06ae010dc1e94ed38e30cc85210f470c06db54f63bf30a1e39b01562c1f6629c8872b7b8b5c3a01598f42f5065a585ca54b9278f406b6245062b2706e230773436c8e810c36f1e0705e284dc6d378a67b953511ccb68de83066940436029b2e63b5ba9ca943f1e93) (k 5 9 3 5 17 0x7c9decb40b2fc6eb4084a5705d8f194c16e4f1adc2cd528fe726be4dce5530aff255d43d609d27e3c8e865c9b972c335acf015b931366accd5d6b974adf6d9684d1277f83a6811b2df49f901f0ccb054cf0c0b3542049b744d8d59a26dbafc726690bf0b58cd884ef2778178c3751a75996b42346fe9af5f1e02250674c3383946e9ea3a74d47e361a2041b58fe3adb6734eb930650df1856294509d658b31aa5d886b39a14e5fd6a2467f2cec683c556e2cd4743119a767b85ee5f941ba255cebc7abab58fb4e8626840cc94bba4d9afc615c578366ff38178375b5bf53b1f57d9a2e5244e9415951f393858a5fb221282b3afd6da772b102a75cc77aa168d8815f67b2159d6195241779c2d4763adb6505f34ebd48287b0e19a46989e4d9a41a8f0879f6576cd0b7ae41153d4bd05b9d69364ec5e6fd4e377a3730ad3369f16266df317ac8ce815eb276e16a306653d638538d31fea74674639530dee9d8f853a30d96d910b51dcd1be16b16a4c0c4c570bf1a4dd3d141e3277aeccb36552675c118f78f7bf0616f9324547ab6b7611196ea43ac47c3366fb5ebd5f636f9ecffc5e13b3ee9e428ed28795a478c3616c4d9ba5ead5085e534dba4af193bf30af15afb3ea7742dc68e180d4b))) (s 133 (k 5 9 3 5 18 0xac701bc5e893a04dc2f82b3e5f00942917cc894f000b74e2ad303fd3078f15990d86810ed75b7d9d31481fe332df35cc2e7c1556f65c3ab84eeb7cf54a6f7bac56765f64bbe8d3ee879d22f5659767b21a24ebe8d2204a169b64795801a15b3d59b2c9f2f0175a8cc69f01e58262d00d2b386eb067ab979f7d5625929316ebb4edbff28c6e72e9da7405b3566a3b1fe48bb656bdb196b9d8fb34b58881138acc6e4d5af84f1a8d6bd8875dd665a97a956e947561e0d5ea03d069f06b2875d59f576c81ee378b28acf54a9848acebd9ec860b795e9a662f4a1f771a75f33d203399bd7f0c2518e6bb9de396c9d7eb7eb0b566e34e985c22b32c4998db5d0db753c16c4a5a54b3e081baad21c578c55d6093eea326a0d0670c0d3680519d63901e3ea5666360fd5b7fab353d8fb364ea75e519655c4db064438d36d3bc8f57e2fd6d34cf1be0923487037a85b797bc6887c365c2e56d562db3d6980bcd8d06acc476354e44b1bdc01e39582a11f7326db9580105483bbc2a72a3ed30d6598d10d5d8ef863b4c1f7cdbc7a801e2232bd649d1397a9e008e1c16f93203c19753365b872cb55a07a9f2b102c1c987c8e1c7bcc4565474c4b) (s 137 (k 5 9 3 5 18 0x19fbf97cf35f2dce1d110b99664e1791338d90bf6980ec6da7ceb9f3ef0ab1bf523ea0194a372638fdf95e3a9b7da0d86785f7bd78ec6e97b4c75d26cf4ceaccba522e54aaf1cf9bf789331a45cf879b4de2e16fef35b0455ce859b8d0ae84737e82ba2c9ce885b11c982eacf70ae84831a3268b697a794d3c5429a13730af5373d6e7d5929def5fc6a1fa527c214b909769da9d24596f4ed3858cc2b44a24e9a270b226036c929d3c2d0c4f5a1c23ea639e054b13919e72a9927c6e5f82f0c8b3eaa1a8cab72ed4eff0cae7e5d5518d763d554b13b4a9c290bcace8cb5afe5ee31301dd7eb7998f955cf7a79414ad2d0f9aadc3ba4ab522a7a7da79bfde3941966efeddf19b0d63f29f10a91e76993ebc044d0b39ab439af5f99eb02f3ceb089ead0cc13551adeb071b46936d54d6e42ac29d6643d751a54e2696788691afeba4c11c60cd32752c8056e9329ef59ca4ac89b132c8df878e5a740e63981c65639c3ad342c56cb0ebb4abaad569d7de65e938ae5260061f14cff5bd7f9a443c722b794a1fac9db87b1bc83ea0bdb275fdf137b2cb6585f15e0e478a2a84151ad5a44c1908adcb1cc8dc1e5617d0d29f642bb2db7b98568fb32782d56bcd103c666837a8ab93b801aad1dbdcf4e3b72855859968a41142f5bf42135db67aed2a6a30fb5e85782f424dd2c964e07dda2155e9e96ab0567980a615a0dcb354bea885d468f7b26ad24185e2acb569f656b990f9c17491dba780c556985e2aa3d1a1639327c85653af327ad76c56a923c515674c4b) (k 5 7 4 4 13 0x6242ffbd2fe501f7e00bf26b9f470bce84990c33add81170cfd1d767a1cc8234560f7e2509d248ba2993ae4312715b2d653a795896542596a30cf1d0f7201b2d94f1d0b22625f570c50e60fbc9a43c5193256084d142fd5ba54e74010ee9427658f3844ffac175827ef103ddc963)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x110a0000000000000000000000000, 0x200000000000000000008888080e808000000000000000000000000) :=
  (s 125 (s 129 (k 5 9 3 5 17 0x7cd244fba22669067094bdc9c01e3a4bbf8067640f49f1830a9828b7ba258cd57c20334a813592a5e5cc89c5693404d570d255cd244c520ccb9e4ddef5c0da55d40b34a726acde69a407e9f14b0e1321db7458b4a51b2e17f010b6ec5378a66a0969a3849591332f111d265ba566e870b7a3666df087e9bbc85bc71ea5d31ce42d302280359530c82a5fe98e7df006b2a634ec74a001962031212b5d2c383bee47784369739e6952b7d2299e71ce06e960b59a60f632a74b6dbb8fc74c64cb0bba9e76946ab002f1738dff2ea398ed1a018a15da674ba66b9a6a4813cf69c252b51956f3668b967c3e8df37d476eb0d310b9833f5625879a6580fb2e92e7601815bcd6a5503700214605a0d2392a1e0dca9eaa9c9694aac40ca99241bd92cf71cf123b52d70b71a55d8645e0d2097be48bc3389a35e12ac094767d2bc094e442e581e090331123f4d800db60f6a2a6a96117913f5a8ca31e092d683) (s 134 (k 5 9 4 5 15 0xe94049eef85da70f1515c2ee368e159fc53dce99c162a2922fbbf8d882b7509c676d812fce5387abd5227f24182636a0eea39f73bbed9ec6ee48f26e88382645e2d37ba4521c38343b0f5abeea862bc35afb3a563af7b07e912cf1f80cc136b040cc411533c5010e708765906763b41a262fd5a87caeeb91fa64efb6cfe45f26cf2ac8e79e3691a7e902edb609e498e22fb9e1615ba4832355875240fe629aa0e68d56101609c5cf3df0b5aa5ee695dc77e6a8ccfe33cec9f9f931cc185eadee05f57d82e46b40a24636c75c69ac99b71b6bd7251207ebc1c4590d4e6c1c70d067ccc6d8f7b98ef389b57db1f80d4657858a605d77a9014773155ac0f6dd5ab3c9b8330aeb6c7743a71836d8236d825d31cb968f9f830db03a1cad8ee7cc38a91ed5e0f473ec3f498f0b9dbcb75bb7073799d3db999fb6d3ceb6f7315e928eed6b91fa6e88742e0b55a0ae5e6707c5ee6915571971876a3185c3a7a2b518c2f9383418387af086677842db6c3f1953) (k 5 9 4 5 18 0x34db262e936d369c22a76739ae4ca769c82ed30462f5993da539c178444fb2e5cf9b4d22f9c31fb12e6c5e2b67b6dddf6cf8b62b5a7d98bec3532a7d93e7e349a0057f2b569978f0682348f3e456f7fa6c2b302c2fd480ed51d64d800b87cf87099f147de1b3b9607546bdf85d70cb2a7e3bbead772b27cd44663237b05e9f03ee6a47913c619f730bbbead770c68d14757de4d9e8654e0b8ceb7624a7b991e09d4f33007cf26a8fd22932c6854c96d73f9a00fb9a6cee42a6a107e39aeafb6ddaefecfce6a950c23e5691ebc51cad3047ad10f878d9e1234c1484566b40ba1cad7be01a91ed5fa40b69aaced46bb4d9e6833185857f5a260ff067aad8ad1aae41cbe65cbea8338acd693312a417957465fa62f1a20dc6a267a0f6655c563b9f3f1cd7e920e5ed691fc9cb9b156f8ed20ce2b95ae371b901ae4fc126f8e12e4b2c9469a0c2bc18edbaca8498f022473e4639db0445fc38f5696f8c8665fa40b849171db37833f1a906f07aad0aa6e3cc46dd657c1268511f77fadb7f3855c19f8ecbb483702d0625fa4946f7ab1da5698f5584592cd5784a3fcbadc2d55ecb3e665a2679f75005e2f8b3b0d516972ec592b00be4e85a28b933e7e2cb0c83702d0623))) (s 133 (k 5 9 3 5 16 0x1a81fbb8e4d70fb3df708b3503ee8a8978f84296a2aec5d473eef098cdbc78072cd7caef66b87e8b3d916158ed44e166a87f8e76f9c5215b4daeee5c7b5b2c2fb9a270963fdc85767b22c898a41bd93a5d30a9751da67059566348b4e15ab5869e0be9ba7abec6176bd62224b8dd868eb3c382cabb1a9c83de6a9f9b7b986d82caf6298e624c0b25fac029b5cc4ece9e0b2adcbbeee2ee3d3257b22f5ee615a7b1be3acdf7c95c29753b5dc3f490dbe19f8691fe3885f53b5c8312cf98a837ba8bc5367cad04f73512367834802b02cc68f14e2bc02bbad4b1503ee9d6d76d9a6ea4640bd89d97a4c94c03e29d7538780f72a67718f9d643bbc46e53702d47059568344779d1bd453c2c11f3b2c1067e952e05dd5ac1156837a997df731bc5a0c4b91f67e82f84b075b0592d9655de42687325baf6ddabedb97f00a2a4232facb6d775a19e24c0b71a65f781e0a452026d37321bd89b66cff73449e9ecfaa2c9c1655b968350e4b65ad3d397bcd06ea0066575da4029ed7ad7c15903302d4bcc95e233ae526479b1407aabaf96e80753cd6a36f2cfe20ef82f72e4c4cab3cd9f6cfae3ecd9fe460385aaf5367f22d4977012351c278be10d6a83b8a91c5b991abb3d9d6059adb0cec45b4ef02f1bda77c1655997b98017d8e4b) (s 129 (s 140 (k 5 8 2 4 14 0x2c6cd70555e25f0c634e154f62aa3101d2b5b8ed6864a8b4e2f72c4ed244ecc1c0f522a7437498450fc02450d6b21f2f51904daa5f019a697a6509c6a5f2cb702deb840f52f50acd489c3ddf5254fdb95e35523ae4186a31365f485653d6219e00eb53c79bcd60d485a8798c2e9262fcc4f5214d4b28ea9ed460e0c992a1f55ad635f2f112ad65926693489079ad23f42d3e3ed334e45acc342e421a9683) (s 130 (k 5 8 3 5 14 0xf3756df5a6cff19bbdd3331b161f56fc2322563979bc4ac5a90d932533319ad217fd210c31a578956ec595361af3768c5f654985898a7e1256758e6031312adc460ab4cd68920986ee46b9af7864c2ecb31c908d46b1a53331ca5486f8cf670af9fd3073b5eb61a5354b65c2cc68ade37d0b4e1d831380a421a568a4a1ccc37662b49a9de16a530d554824d59b1644d86f652ba4ab7822a7d97e76679c4d61ac4b67b4e1b6ee44ad47d9def35d9e6287ee95ed0ebdcb0daf93582264d2b5aff3a132c485fd0214d5bf2b9782c1e2471899aa1e016b12655ea4cbc1e24cda034740cd71037a0a7d212d32d56a34ca1fa095ebfc8d61456eca8c0c39c35dcc8c2a96b3ac0b) (k 5 9 4 5 16 0x2f2336cbe83ace641d2ee55f69ab7cdefb72a1d21e2ba5a2421b1de0ebc3497721833cdb37c0a4c0c2d89ca6b5eb464ceb29bd7a8c0b9506fd537f2a9e04a332315d7334d223a886c4a456e44df3f487c4d372ee43248b3ea56f136182dd4ba58af5267b4a1e43d490fa41ab76c8b77c90d4b8a226b9bae9255c56efea32ef15892eef9425185757d37142cc98162ae76055cbbfa54f726641daadc0a520ce6bd5b4e2a1ed9f5159a2db7ea016a32523cbbf81dbe9da71ddf287566f902d474a54c5489b0d8a99aa7ed3401956e5c02ceb1dbe92eea58109311cccabaaf96bcd4aff2978b22b5cab18feaf16a1310d0c9bad1e64b270a4cd938dec445ad20d86c530d8a1bdc2b9db255e464cf17a5fb05485346b62803921a2e0fc954a2ac7133b9a0c8b3ccf705f6e24cabc8627b9538edea7b4c75f73df66dcfe16a341f67bee6759e44881150e4ce296b2aca699fb285fae1ee3b4c2a16e106a78cd4bf36bde45e840b515dd679c2f67dc21164a87b13d4c0cf3f35c75457857634b2e342b5b4247b3429a8c73ab6dc5967f4a2ad1426c8ecfe233ac0b0196d21a95aa9e439e1334ad78bf78214e926462d59be4ce4069c2a833d258b56e498ee490af3cd5b9a68ed5379a699c168b13456babe9d2d4de24ee835e4d8085b5d2bf33789321957d92af8579538932ca9cebc1a97fafd147a2f3ab5d1a0b551b2e40cc9c224056bd68eb45462302dcb))) (k 5 9 4 5 16 0x196ce73506c8d3883cc9141e45f2bb6444018a54e0ccc6a7f648bb0f1696eae1663a4e24c78962f074b7cf53ecfbf9806312643abe830a6f8c52a4ecf8f46eb71200e11208219f329aadd6988a783cdf580b0f1bae34c64312675d8e668f67ac3aadf3a93810c4b88b2ccbc49f70a8c8234eac89828283cba52ae534ce7cccb06625f289734d299669f380f977994e503e834853f198d4b9dacde10a7c106f861f299e0306f5e654fccd5597e76241dd64be7e578a515f2c19c6db194aa038543a92a81e182784630ae10649c57cb3ca9e2463807cc79a281cce0c89dae00683bacd3e3686834abb0cce13612250e39ca44618d6ab60fccd976a9353b89339a337b720b22637d12e94a9f2e01d60a25c064372c66eacf7d5ee62433a906b2fb8381095ac0689b5ec160cf169675bc160c3cc77bdc93449f8cf9c64ce34a58aa412ea44344e0e76ced53eeb19c4d8519d96e3e790935ad26d962589d260b805bd62fa4b5b0ceb32cab))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u26 : Impossible (0x11020800000000000000000000000, 0x200000000000000000008888080e888000000000000000000000000) :=
  (s 133 (k 5 8 4 5 17 0x765f9270bc33edcabf8e9616cf056a379a821639204fb5c18567ced58929126201225e2f0221a2c130e422fb4dd6c5ec8ab3ac18daa441b66295843f5e074a1d48f753ad4073e2c60f7b4872d6198d1208356688a90d5bdd596558a91caaf695f647784d226acc479b5af3bcf8895607e0e3255c8f46468bcb4ce34f96816547cc4b3a7299398d7212ecfb2711e2f58984d58ee54c94484116fb7f6b9c898815c8d26f6741cdb3d9519bc8d86a349b97fcd2a308ae8967dc60081a8316db1ab75b6c8ced3b5ccce96ea44ffcc2a6d3518374bf79a10c2b849d7bdc2cc26b57bdec7741cb325a475260a75d884bf6ab4d69d5265461956e94159ae68a6d2ae5992d110596233af6b) (s 125 (k 5 9 4 5 17 0xb98cc64c7c14bfcbf7c181f7247c0d262d73b7d42b91b1354a1749f6e55ff6d07e48ceba4d22d6e63bb4b131261ea656db7d688782498fcec6f82666ef09c698f5f9826af42ce681d0b376db486f8c984bb85c2fb9c2c2b13a542ca9c73858be9ce8db5fbfed26ccc01f0f72e73517e8ced9955d0c1385ad62a47b5acc99a33b0be8f79f1f666bf0c1207c2ce85582dad31ea689871d41b864990f8c677e9a8da0c4bd4b102656eb80f6ebbc25b499c1331ed9331ae60b9646fef4e164d0784a591751d664ed5cbd31dfc73f351b2cb3371ced854f1ddd033c2a788dcdaed0645864997bf1dfae4a91cfd25bf02c388a8d9254999b1391ae4aba6da1d9b3d91fd95ac6f7d92a2d5bec6fa54ecf64a9a6dc2bbd9169b588b58563b4cb07a74d04b78954626fc6677bdd394f4e9b10896bb91b0d46e9eca8c89b6ba799e337498eecfee925afcc122c1d2e06a1615ccd90a4261cde6e4407f9a4485e4da2667e15afd40ed4ca9c0de3a16840a30aee6f37220392daa626737376128ecf71cdd6c247a0ce6d5669d0c9330cc8ca9a905616ab22d2c865923d5780a5a1799d68e9042a600645aed9af6931ad696c491aa5ea863a19615fe2cf7881d89542bd1dc45bd7ecf0c2b42d4bacd5ebb4183c41c291dc637bb10af18e683c22ad76d5eb7a650bd4aedd2d06a588c33099bcc8b77b922dbe64e00aff06563baa1059e6e5785ee90bc58578851924af3293b8d2bf86037e7881ecffb939b6388b754202b42f076991a74d059c798f8d094f94f50cbb235d0879ca7c735aedb39908ce6dbe5a84a6769b774282c933574ddf4b2da60ebb530b85d25a2a655b0ceb) (k 5 9 4 5 14 0xeba912f178110fb217c9c33a7e8c4b31b842a15cf357adf43c20add42f29a17a90ab82d269f346a381b035abaad503d99ea95e07c4d12456430ce5007245e5b42ba1017833afb3876cb0eb6d9e47705362f1e20c4b29a5799317c201e895055d759ea5db84c4b51f67d6cf84b132ac3255c499d7e329a17ea6cbab2bf5588eb4a807421be8932194d4229b228313c1de428a6c1f65d5b13b337c8d8715d299fb36b58b8022df8c086ab85c1267ad371d8d8bc784781d820fd48ee10b159385312c8994d44a9cf883f552d128a7dfc18e89d5b4db251ad54952ae705940cf120cb1e325a2497b1640791a47b3c19e4f19f3c4820ad6a7f642824ec64ac70a30d9ad3223b2ceb32e17c1701be20c0419614f9523c86033e78b48f3e29c019d4fa55380419131e6a95281b24dcb16035498a2ea930a5fa467ea7a0fc749aa81a804bcd30ca7b67b11694b3ac16295a274a8322775caa7793c0d81a25ee50e47c01e60335ba63953a5239299c79c0dbad89daeb739b83660573cb57b566745d89820d138561b04d6907134abb7086c3bbe8291607dcf8c3986270354829e814ad271f690e82f12b454d86658a8a8a916c54b7779b4499d141917759d7594491e88259e6055f568cb81a2591607b5a2ea46b4a25a0c29a0db23cb371232f1d1787c0f2944b9964352a571b133e655933)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u27 : Impossible (0x11020000000000000000000000000, 0x200000000000000000008888080e888800000000000000000000000) :=
  (s 91 (s 143 (k 5 9 4 5 20 0x113273a14e0c170ec3ab44b124f693ae06b0f07cda3e0c53a30d882352727690be8bda606d264675fd6c2eb35f5e3c8c1f485f5e6ae35082b06625fe66bab7bcb1210a944644f51a97e2916a5de479d7971599502ab749ab5c56633e79fd7a28bc89fd98ad492b5ef2b03c5f6f1b5e99172aa323a1347f65c4ad7bb284d9a0d645c8f1f2ebde66fd1168580e12bdd4ff4c56a344bd53122de9863dc99ea895ab334ab78a2ad88e9e2d5744c7c34ab56ef92be2bf595bb5d46a5d56a36ef2aa2689641559c132cc2dda2b37494e9bd2bc8558d70d528990d1a72a220f426e5b0d1a353c8f31692eeff72b44909179352f13b43bd86872d68d6bcf154fe24f7f25508ba66c34b6f1f345e49f029602153dc86b4acc669f272ef12ff2546d4fc5fbcd32356655eacb26f75b63853b5f2ba10f34acc9bb60f72d09ee58808eec6ca7ad355bbe8d6cb234a566c59978a0b45d08b59e5299e5780c217af34acb2671de8d6f465a976335c5ae7d5197964d288db35cd6864780e0b95052272d1860073d0ad76ab5cf4282d6b99b80cb8873c27b37a1e3412d699e479d6d3c9e7dbe7019dde9aed6c9da94cdebd3eb55eae737bd31cba1b2b0d59b8d1ab480cd6d8c8f52d0725e295fe98064e58735abdd523c2a81a244865b0e2b4529b8d4233c02da671a7a36ffe67cb7324cd91d7b171e18c5263f60d5a13b51e19e66a13b8ec9c39bd7aa0cf0e78666b89fd848d090625b2d0755af33dc909de52f7acf28312ed7a67c5725c93) (s 151 (k 5 9 3 5 18 0x1893ae07b90ab90115629ebd36c1625c2612c3bced5fc4f5d8b9576a9b439fed0184e084bf1e4dda59e0705f2ed47419b4246ab50b8d0c60c84183374db7fbcd3878960df5401d596e9f39d7df6344e1c0ec355324c26e5763fd58fc624c1038e4c78d4b32c1b7ff529f19b2d96dbfde825fc629401364f83f82fac198f381be73ae6e035708f7d13b3ccfce038b1cf5204252fe406a58e46b31a3648742557b99a1c89033c553c480723bac99a4dae717c23219e296a1935825ccd85a2dd28e99a4cb5670372b8b18698d8896a5e84dcb5ca17aad5638add56896a983e9bb2d4ad58e5a0d1c4cd33ccd7606775a35aaa0ce98237b8d7ee83f248eaaac9265facadbbd9d6279be2619e2b52f375afb6e7645d563348ba8587cccb53ab3cdc6d5ec5c49a500dd2653cace2f72fe547a78495c8ed3b09168352f9726dd0abd54d30be568df57e100dd237c8dd3842ccd22dcc9cad318361b3346bc356a9ce50eb6bf75ad06e5957db609aff4f519eb4d14bfaff067163de844025d8d43a11cb92669dcfed9ee3d81bcadacf31ec45d336cad33a7eb4ddd6b56d95a685da78bb07a51a25cb002d19688de7960c4eb2b4ed68b70037b575b7035ee368683f5b810eb5b962ad9b1bd445995bec9bb7dc18d7f53b56a79156461ced739e0615581669dc8120e3235d12946fabc2252c0946df75e48e944fb3e91ea598c06cb7aa48d9bee0c02eabbae4b) (k 5 9 4 5 17 0x2d5582ab5bed43e332ca1cb7b2b589bad32205ac26b56ac0ac73ccde9bed2c8deac32794e26a54701569a906c3dca4d12595861ad45783399e254fc26f4cb6fd470af81a57e0d86b0db5db13b36352f29f6668424d20faed5da74cc0938e157abf5cdf1589d8d8665a267daf58973b98bdf126333cb771379be11eb8e729c6d61c8fd6f3234cf0e6d435a03a66953dc695603bac57bd453c8f44ebd50e5cb11a2870e5138a6cb01543d9923eb1e6043358428544c8aeb19aa78e696a57088c79dd58cb287987afb374fecbd30bf292307080a1056f5c14272ca78306694e12e52400378115b92d40fc4f560deebecaa46f40e793354c7173cdf29ead7a216d7038560ccab9260a135cb1dea17550357904dce6ec8b5bec696632bcd2b49a0cee6a1f44cbf74a872bc0aaa520b44e05c910b052be48632cd8fb261a8afb065d65168f3f4b9f5437d6f4a9236276341805246ad59ccd869f7b1a04b7b500fd688d4aa2deac6a1a217e991fa600d0c75415bd3f5be992056b5d0f05a07ab076956643a60a55e069932bd86f1019810d1cbdcade19fbe4e6189d8cf334c45c95f62df7d92bec03399daf6df7a6ff654ccbca793579635cfa26b92a0232da6a5f0289d932df6b0d12605752358bd8d39ccec6d85ee97d102b19d9a536d811d12a8cb19b0e4b))) (s 143 (s 83 (s 121 (k 5 8 2 5 14 0x7a62ae895458fe3385933d237ce486f475e29441030c72779301bb6487839ae14bf548ee4ee84998d1c98ebdfdb0efae2560c8a72297caabddf8e74acef3840cd96abe17d291b3d4906e4c47892556bb9330671942148d30fa010909b97d5897d933f66a8875b506755cde1a446936b9d92e7d916fd4c8e9b4f8ab4a827b801a56694103ba8acd3021954ae020e28c9a287d93168b756641d7afab05d27c51a6d4ad4b852f5ee6b608684e4b) (s 117 (k 5 7 2 5 13 0xbe961abcd9982e0ed4abe4b887e905527b705a9897218a707c58ff71861d73e36b8ca7657a64674966a60d5c20c860b3322c0fcb278ed65b25a578405c14ed5354c26c9f63459064e17024c76ede4b426fd0d6a4b1a971357bc37a25d6c4e732474bbed0ba3afb4dcc66d57b1b7c26cfb463626c3) (k 5 9 3 5 17 0x186877b3c7864c35986a1cecf148f372057599ae12c5c7245a978d13070344b814b668460abf0986b979532d87d95029d53a2199613479a96c3478651342b14cd71370622068f0c84b61b271e193172252e79a5759c3da8fc220392dd6edc7a7338f5953ee8eb626bb4ebfdf84c461f2a17a9b8eb30b6ca4786565dd5b3046f4469d126bfae06e0e520dc7865ec52e06897b4e06896089a4407c2e53f7d56c35cbca996c3ecca6091e562751b1232fb37df1e6a5a5754f54e8a984bb42b05cbdca6b1488c1321fba9eefb2033f475b1352d55878b044c90ce9ea80ec73b60bd2fcd4fe9ba0bdfbc244b01da48e85a64ebb0d06cb46760fcc715ff9729a8d61a63b19c7ce469158fceb6bdcb91476073952684a21aa0cd709eb361aca2a3fbca10e16ab7da6192b304b84b2d72c1559a28d46daa60a834230c72a41bde8d509b86663355bc516fd97d98cf646441fdf6f64c8654d0b4ccedc2ea589396d1a708a78919fcb54faac5297ed6e445a654f055665b700eedaea7d560ae5b0d9ee95b5bf335b542f028bb83209685ddf47fafcd81d1323c13d0bd9a37cf15bd564916e24e5a0d464b55bb2d53c1b5524ae79cad115954f6b61ac35e8c395562967cc946f1cc8d78d465a2cb6ec373e156a5b0daa6d71555a644bd246f52c1faadf8987b98aaaccb849ad52ec6c4f43ad504299bccfac90ed98a62fa4c5e258b31cd773523d51a9de70b4ad86ceda662cbda95993b063db5fc13e71264c4df2db61726b567ab1595729bae06d84a148964b5cf54e5a13d4bd7cda27d023d13c9aa97ed15c9ea8e408b4180e4b))) (s 125 (k 5 9 4 5 16 0xd35a6a5f9484c7691e2b1491e299199637d05a67204582d7ae89f64cfac90eb2ac5182d23c77ac4e89cd7698aba34ead057e031debf1898a4d991e15fa9d15eaaf21a8698846fb7265cdae69421fad0c462348f021344e16cde20cbc19289e6a92d366f21f2e2b822d124311a1385a4725b6629f3dd4d7822b14c33f2378a509bd10b177f9ac730b6cff273a9662332d8623666d5755b55d29eb34b8d1219966352a6a89897ca493293b13e9b8b2305a75b560f2d537af46b8d95c50c769d48faf8a65b0e1689cdbc265a2d8f158740864b273e31709aa0dec5e76fdf6435b05a8f14a663616d811a8366b9c6f4327f8188f1b30ab80322d4b69b747495dd3f7851b3d1a6dc4ea1f9a2d0c46cf705b35eaa9e18a582d6dbf79b31188dba12c8b89b63e93b4d9ca94c4a55cb22ee6932f7fb914d8910d8683) (k 5 9 4 5 16 0xb491e5388815cb49d570864a2741ab7acc08aee89267b64abf53e42578f329ef115f82cb49ac7a1da4880e64c4e2bd1a67b2d54bec867b6d33c769f3d501c569340ee45590c133d697c09a67bee959a9a98cab4268931ef5e3c4ac7699f2b7ac7699cc9db752f34cb169e50833cd8ab4c33aaa13eaca9c6aa47b9223dcd923708312e49b4daa048fa578f9925784246c4f06c9ce9693e296e911a8ecfb67d0a2ac062435a17b66cf6c1b849b2dcb864f4a7c006772b3ea1771c0eacc6c9dc9c156258cd861bd28d28c8bbac99a38136cd62445b1991b2d1a00cc6e4dc22d342d96b96259e4f3271c917dcd369533cad76ad96e5f54c4c33f7885678c074a9eac11d12cb36769dd6f2773c012e0d1c0e79d26b12297cd60fcb3dcfaa11b11c9cafd23d4c8f9593a165e0289dd6c344f74e4b1a53))) (k 5 9 4 5 19 0x4ac5e932365be5554649b5b2c94e94a7892b6cb711d8c9324c79e4d23dd2e423a230d21d9f61c998dc55e737d26d847d13ebc175a5344d640fba6ac782a57812b31c89f7384f5354a350faac6624ecf0cb5eac02d29925aac89243858bd915724cd988d1e257b3edcd8e69cd02258be702f052f1be59fadf1eb2e2adb7f97086ab50767dd1d1dc521580e14bfd6f17b251c771481df3b462615d8c7692719d9fe1b3dd47332e468d5ad7bea97bbc7d1dc76bcd21c25477dda6e230acd9a972923a8a205e20dbba81e6f111dc7719783e9b6314a3df6724a9ccb7e6d36134b6169bf0074b958b58aeb519178b45f96d9213fda9797721c21535e374a9f44b1d244196c4f3691f9b40fba519962d23c80ed51fad130acd48f7b4aff95800fba51db3bced10cac988466cfebd5a9c9ae5953fd6072c91e335abf571a17af1abc4dbed71c003dafdfaa43ffa8e6395bc731cc67723753a37d11ab95aa57dd78e3666a37e7aa199adb8fb42806db606c73c0429233b25accd468592d9affc95b624f2b669b33dc8ded431f5cad3037e0e06e688848e6a409aa4178b76b3b4e002cf7fe6a6c591cdc69902cd5e7beed9ef1c6ae95d821b138606e374e75332dae0a39b9de2b2dea66544da71cc26aa78999017e348f419b32ae12406f7ca9f3515e2a1340ea290ac5295fb3f4d9486a5e2dcc208ec639f18ed1da4353f02a706a96a32516eadec8466cd96eff671ccb0474b35997d91cb573a3f096bf199e0d19da8dd27352bb0cb506dcf09f6a0fe4036655b0f6b)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 127 (s 134 u0 (s 118 u1 (s 126 u2 (s 102 u3 (s 86 u4 u5))))) (s 119 (s 118 u6 (s 102 u7 (s 134 u8 (s 86 u9 u10)))) (s 135 (s 134 u11 (s 74 u12 (s 102 (k 5 9 4 5 20 0x11a002f9aa50a46679ea322665b503891a63420bdb26490679ad29a256f2623046c97260577588de5b75ca50ee4c55c93588daed694de0d580d7ae321ced42bad110d4f217f022694cf28ccb3b5a139ca32eb84a0d4a70990688cf1b9b231dab5f09bd56a12a459dd657b5a0c4b35c50e52509d24c7491024837a4a66b1529720e6b912ee362fb6eb9769f9acc6a994b90d6cc339106ca7dd2ba139276a34f4d90e63ddbc8d33220f112e6305a84d19a2de5724de6347bb904694c552bf889b249ae26c97126e5bed13927007335419826765a27ce344df15bc4bc93bad86b9470365c894e2acb6cd95d70984b3312dae8b066f3239e6a4cd19633cc3359cd5380b2fd20711a2ced867b28ac66c8f270c0f7e6746be4b4c364b9924d9c9b0eeb9583c496bfa5a2406091cd926a394b7331ef316f4e4a4299e45bd2db2df980c6919b2d54daf0de869c82cf530b5af1668bc7ad7356aedba3ccc60ccb6a13b698d1980d7a29ad4c17007319a097a8e789d754f1b9ecf34676dcda85a83acc6e4b2d29813e1b6a85d1017ec872c4a499d90cdb37cae4976e0e859913b0ca8ccc629625d7aad487bd213d5d9a61f8e7164366bc572744f4836180d724d31c3fae0e8cf62e8c908f41a40c76ca1654eb225b574a369abdc2ab235d16036e806b59e652bdd08599e6931485a0c66a7119f666f32766d7f045b6d36742cf52e4832272a4cbafb2e7d8e88d6548999614e4b) (s 86 u13 u14)))) (s 131 (s 95 u15 (s 79 u16 (s 103 u17 (s 87 u18 u19)))) (s 139 (s 95 u20 (s 125 u21 u22)) (s 99 u23 (s 107 u24 (s 103 u25 (s 95 u26 u27)))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
