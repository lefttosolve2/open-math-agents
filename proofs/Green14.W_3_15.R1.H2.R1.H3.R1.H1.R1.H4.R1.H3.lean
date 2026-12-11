import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H3`

Proves hypothesis `H3` of `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x11800000000000000000000000000
private def initB : Nat := 0x200000000000000000000000002e020000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro r hp0 hp1 hp2 hp3 hp4 hp5 hnoRed hnoBlue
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
        i.val = 108 ∨ i.val = 112 ∨ i.val = 107 := by decide +kernel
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
      rw [hc_ofNat 107 (by decide)]
      exact hp5
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 112) ∨ i.val = 101 ∨ i.val = 113 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2 | h3
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 101 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 113 (by decide)]
      exact hp4
    ·
      dsimp only at h3; subst h3
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x5129b0adab2daa2734a6a22fb731a3482e2b3a5d818ca49b9d35698e93323f3b378f5733385b8d9ca1a03686a5a9393c8794416159584b96405356634d50737d98994c67899a626485774349809e825e9f7c8a5c904454767e463e7a7b5583915f84955a88478b424e4f4a977860723d527f4592
private def palNc0 : Nat := 0xb73a51aeab292f48a335272d372e3baa3f31a433819d3c8fa032a6933638949c40418d5d8e695ba9a5619ba15743395987677396649a4d773e637d7656494c8444628558539889608a9f46837c889e9980957a7b508291474b787e8c724e558654904f5f427f3d8b5a5e5245974a925c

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
private theorem u0 : Impossible (0x2011804000000000000000000000000, 0x200000000000000000000000002e020000000000000000000000000) :=
  (s 129 (k 5 8 2 5 15 0x1a54eb415e522783003034b9d1691d6b06216b4c56c7760834776adde91787773ba821933a4b6536c5ec4f4d16d9029ed3c5365f7b20ed2cc8c1a629903236a5715d3309b14dc62db3ab15d3f4abc5106c872341ac4699bc864ce54d6ddedcd1a8515d33c4b9f0577c021b151107b5a225d36a895e9916644b22ea89c7b348f4dabb5e88b2a7392c916dcd8bc513d83a4080a65c566b5169b3bac87a319adcc418f5c284cdabdbb78310715b3365b694ac92addce64734d325a56a22b355513cb9825c654f54a90c25abd2b34973baca3bb7d5ea366897d0283cc661905a7dd7ebee84833482c1c78f4f4645b4dd14ad35ebe8c8b34b84adb9fb3) (s 99 (k 5 8 2 5 14 0x3aa8939640814ee6caa73f660bb5a525478040aed903e520e118d6df0ff6688ed9a3548f6b442955b7a709529ecf52edea942c051868de991789a6ebd047a532a73a4b9367132683dad6ba48e44f74a3452b853d9a23caad1c2da3eef9243b288c333577d5f034e7ab6a8389b57917e2923daccb04ede47ea54e94ec04d9db9bd633466adea083d66b35dd78b67be77ace9120d32683ead171a3ba4c7b5be50795ca738820f85dae4b05b2127ccb9cd33dd761f54ee6abbadc92adfa46ab1232f14f46a02181355a61f7e1ad3323acd9ca5664b36eb5aff6992b146d95be92a322eb315fd8b7993119a5f6851b9e525337a8a4b77fad59b2d8a11db44fd1aacdb9a5649db3e96bd631d5675373923260cc2b) (s 123 (k 5 7 2 5 12 0xdc9571065ca65c412bf1b9acd44c982e14b1c7395acc91024147712e556e21e8837cb1591654f46f926e978264fb7973e51dbf449f0ec259276a3025b9d8ed7ababb97d6e4cbd96a106ab6086cf106230ad87cb142066bcd2af096e7b92af3911d8fd815ab334ee5e82b4ac5689f2f32e6b) (s 81 (k 5 8 3 5 15 0x23eaf7d6f61525cd96d56b5a92e2d5d7e97a66449b3eef3b7c4c98b354c6d8ac41902b9e2f92f120992dc6d5e04eeb04ddf8a3cc32a972eefaacd6284b8190e10c9964abde4116734c8868892c89ea8859b6d0ee02d486d0dc70a8aaed42b72cb3a424ee75593dafd61580d13ccb94dd654f46cb717196dccb8876ef5c6d948b3c3d96c08db62cbc2fac09a4d93ea4868c2f554a71b2d3255725924c0124b29b9a6d3269ca3b55a51e8e7d499770b5b4d326ab8c4200a057759135575abd2b8db1b40be52330cc6d027179504b1672352843d1a64995dd057f9cbcb21c11eadd65432e6b) (k 5 9 4 5 19 0x1ad34e5efdd86a8bfc8727dada6ba5fb90dad69e3277a42416dd62076ddebcfb31590f460913c39f9420a6d7246b5e689e15d50526bb1ece6284b701792c8fe511cfdac860364e146cce456ed78cb1f289615913a502e454517bab9fd902f15d14910f468ce4bc0db3f28961786db399c2f0daccd098759fe3d05e4c21fe4c02de505fe62bbba11129e2f12efc221e8d9227f10cec705cf0bc8644b266358e40d6e3275a1574a63b5cec087a3225f37672a63673e5ea9860366ba7de77c4b1eefd9b37a53acc9e198135c5744f57fbe337dff60694f478a57e52aec3c4952066a2cacfb64a9cd6e96e66301aa7d18a43999913aced7621b71286193175b9860267350aeb1db25e5364062b654c6cd3908e2a8b5592ccb94a534e2cdd22702fabab35bcd7aeeb94b9e4792e72434c8599ab979585765da6049f09720bd9929bbc8b85ecc719b179f286dbbdeb9e7b90bd06b0e0193328493059fe6e941163b60f6a54f536ae7acde6d93c568b38acc6d3d1bb341e35487048fba61826af34b041cd7736b73b75daf443b8eac58a9026cc34c710eeadc7e703e5bbf66b731daa046c39cb95dedc09ac0473580db4ded10c30263b68bf0ce50ac490a6b328af1439acb7acfe3e0bdd54735aa50a4691010448c76edf888e28836198e99c240bc966dd0ede001765a2dd2aafc249715a2c50b79e384a0be13940a6f401a6c2662365ae795e4243bd0988bd2af71d249895b2dbdb3cc67f40972c9815dd6e9b3f981aecd6578ac48cb21a73)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x6011800000000000000000000000000, 0x200000000000000000000000002e024000000000000000000000000) :=
  (s 99 (k 5 9 3 5 16 0x524b2a3054eb49cd52b4d152ba26ef6e7b344c1043f6087c0a3b5943fd8bcc47e344cf37d72ef7adaf1dac3d3939f6fe3e18d55976e0f7699e294fd94276d27aba1c5ad73b68f395ee33f31dde99e2eaceb3264b4ba3aff1b57acfb3cf5b78b5ad59e6d82c636d975cadae5ed7b74a36d1089d29e79304a9cb31a25690ed6808775e29cc232502db0be7422f3da78c5e60afa0e592af73215f4107033c9910b96dc7d9f8d38eccb6e129d86c314fb4a618d331b50990fab2e61342ba8adb8f93de624a09465a85d388353ba13aba06331a5b6b9d0f66ea4b687c3a4d2d22d559d16d2cd575a0a6695a51d739dae4eca1f1645acd33910b695f03568c988d86e2679891124711c93fdaa78292117796e759438cde2f155aadd64115294d56ed3f628c269374b9cf1c88843bacc6db7222a89782a1fe60969d5951e57b9904679566ecd96cd70c2b) (k 5 9 3 5 18 0xcb6bb90d9ad2b9add38666bf66736bbd109f5b486cd7a147c38556a1e8b0e619f6f73509f894c85e689cb6cd1d66fb156b3343d67d80b33f1d17c347590b5dba04a75dd8efe0813339a94a36bb4e91fb2478af868faab9b8c26fedf1a6d6af7790c3264d5a25d735ce4a9e2eadf1b5782a3c8b86d98281a11b3072a2adb77a2a427c1d9baedef37478d73441991eac0f5b77d3ed79aae839b75d2cb3421d4f371fed5bf88488bd4cdfa475e45bc89c2b3ae75b44fadbe395a73646eac335e723679d737199196d77566244cdf729bece0f442cecb5a769ce2f76553e104fe1d772c89fa036e8518666fd1ecd735c0e68e8b4efb30e10de6d77badada990d22a2dfc13d3691f5dfa959f8da25d25e455dd068aca0d4ac87433ad66a1f409e6b57ba53f3e3dd56597d9f146d56eec22f44d075c3755cbb36e7755cd1506a53e2d113546fceacb21cba1375ca5750830db1cff6f1c86933dad192dda7e60ca1c283506d16f9a650f864371ba98d501421d25070e8f8fd50f1f4e45badb275a64dd6499540c86c1e1696d0c8b86ecc59e16294e3b741a4dc29dbd0c5263aba4ccd5a050f355ecdf9c265ca869ea51e94cd2bcc8bdfc9acb165d67618bdce6cf3bad070365a8352758656be302ea89798a5dba0b49d6634a6895075e9baa2fd9f8cf3d5343cbf30afdbe7924cd1ef7dd02f32ca87afa9d9a13bcbe5040ef344818524f5604a70b42151d996d72b3e18642bddd9c0eeb21b2dd2861654428f376873502b6ab5e694cb24dd088268744bdc64896f59b84efda9a2f321c3f986777c0da3ab08b34872072434cb734af72ae96873767eceb9973))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x2011800004000000000000000000000, 0x200000000000000000000000402e024000000000000000000000000) :=
  (s 146 (k 5 9 3 5 16 0x2d6cfd3eaa1e8f0271f8999de4ef4e02dd3ace33ace542cb7d2b502597c319aa781a0eb3a05f76f0e07b7b5a59ff6e4cbe60aa1d98cd93a841aed34dc73ac870aeb487747ae4888dd08ebf1973c7dba71d6c9fc3802945b27951c7a37eb8574e74918f950ebd18252bb50327414fc72b77f9629cd5c39f8a4ba6867c4d19fb822f8745f8c523c06c97c73ad942ad4a9a99ae17ea30b3650a71cf2cb4180e1789f94a4661b743573ce8663b3be74b8a1f8eb3e1865ab930869cd928cc5d9f841d2e862e16d826ef96a7f93ca9721f125685159a330dbd7e4d6aeace66e948927ab68bb5b2f56ab18b42ed6148b2a01e51d6aad5f1a4a56c5ee48967b552f59886759175410e26aa579142c9cea59d7774bc1b278e4527814b2d0615b0c9692d43856ecac99e145404a49e42b3afd967a72d4a8cf0a92759062002753b32e684d26eed9ae05e02b3e50ae6b) (k 5 9 3 5 17 0x4cc2d3a4e5d2f6a5319aa746d162a69fc380830dbac3243a73d87484e5359db2fcadb38ae195762bc3321ea6dbe13878cb9b2d16e152933d295874c525b2dd55395347a9819160365ad46556695b9baea8a2d15d77596d16f4be1aa4858026397660db2fa8ed6e1322d6691feb733ded981795a2c95a2c91f2d16e03589e8e4be51619f2b06a9fea2badb8cb34ae191654e11611e9b68be04e69322995bf310bd1b6b3514d0749914a83dad16a2d30c830ad123f9bf2ed67591006e172a7e48b0265664d87fb6c3f8403e13095b6dddbf54ad2e008acb6f82ee2901fb339aedd8bb595ea6ae2cc2cd30dca80321b31cb8559ab2401b31856df1b04036656748ec342313b3ada39d23b0f56b803eaf4b14b1e5b62b94b125083b3ea5531150369b5ce8992d64fb3e532e77d776cf41b1e682b7ca1ef8ccc52c7fda745cd09e5655d277245c509eecb5a279d76b6c556eb4d303669d80a645dd21b7faf63d992dfdb67fa1968301d2648d8eb52babc66a1000485108acceb61dad2a58d3c2a0d10afc403a556516889a07561d69c61eada3f8fc4ccc18d4ed3a073a54422226559ea6d118f59b95a0d868893330ad69b9da79beac3325b6ce191df27483f0b9e1a74bdc09912130cc6d81f2d8a92e548b018264ed4c1453a19bdd964877a7aa41de42b65a5a03c6ec6a65b6d7476a87aaf0b6e65b72f04b97eb62b2f92c89736494d4cb6de48b9299a4b75bdaed3e1e8e26d03bff6a334a769aaf0b326e3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x2011800000000000000000000000000, 0x200000000000000000000000402e024004000000000000000000000) :=
  (s 90 (s 74 (k 5 9 3 5 16 0xb67a516d8afa1b94bf72db14f0b6f7ca64bdcc24c3a2faebf95f2b8117f0e539796d72c098e70b98dcdea5e038ae4b759ee1b6dbc6d01a6569c3392a2c49eaf0a3e68bdcca11e556130c82c7379ae43cc528792273d857bd5da761b03d67452fc95a0bcdd8761b1ade2696b9b8d90ab688834d0437891add0e09da6d241b76e14b3432b4f55a9d86e1c4d1704f29bcd35c9fea6e6e4b68bdf6d9283b2c089c04bb392ed6d5f9ea81792767a901e1715acda2d47e25a967f5a1afcad827e9925170976f544041b8ae6889337aeeb95b47dde04b50aeb645b747932fb66368fc4b9794db2cb47b900da91cfc9dada80ed4b998d6a4e5693901a13b5caf79d2a6299a64c91d973903970eb95b6a3cecbf6b0c9e653a2fd395c03512bddaf9762d35cb53bae2b59b478f771b45f44b92e6d402603559aa21b080314c1490b9c972cf95c6967e2f26017923ac76dab9e15eaa1775dad17f7685695c2d62fcb1b64ac36c442e8bb5d4b575e06d16604d2a47ca85c5fa05dea46ecd8623) (s 92 (k 5 9 3 5 15 0x6636c0e36e57848db69c2fa934779427e99240c8b65b05243af0c525f2d7a4ae15392253eef6dc7eebe8913a257744e909fb947479d54972c8ae55970f61a95d09d732a56d4ac8b1da54aef95b9c2eeb62b92d29cb753af678aa46bbd2f0d29967c31e3b6fbf25c39268e8b6e6094afc215bbbd72366bd135db4f97b995b7ed7a872dbe2cbae586e8bb4d776591cef2b37cbaf7ae70f54b7e18f322d947bb738feb68f92f669c4a72c3361fa9b47a2f26dccac76fb7c78fe41ef1c41ecd5ae668bffa8edc7baedecbd9e168ed78fe41ef1c3ad9539dac775c8f342e2b55a3b638bcc76eb7a24573933fcd93f0a2bda729d6ef49518dc73c25387c65755dd6cb4731dd0f5a0ff7d9864ebdaf1fed4ae29bca533ad09fedf075a3749444a63364fd4a325bc7811cd96a17f0dcd069c1cccdf245399be5e2a471b6d501d596fb5d9867dbb163cea6f50e64ba9ac7d16dcf4623) (s 80 (k 5 6 2 5 10 0x11b58f35127cfd33ad0bbedf1c2b1fa314ec377673749aec7aeb9ea9114da3fa8465b72ba23d5d6eb236e9f9d4d7cb9729622a7a394aade2c3294c73c4942625373ae75b6ef4a69b45d0f1b53) (k 5 9 3 5 17 0x976552ba269bcc95cacc368fc21ad876b6d86659fdeb6a93c26dce1387a515317e89f557965a66d7a9e04cf0b3261963da787fb6b9e8d44e16c976f527aa60c9e8eeb75266d1716875b2e1eddd80658ff64307241fa2cac4b84d33427094ee157943a8f1ba43a225ed78953dd216434895c26ee174213d45861933c4cb9ad7ee54f53c321a44eb8c73ac76a843931b6d30d58992c5625c92b6bd2f84afcceb42734e958bd6dc3e19d976eb2b331944484bcdbbdc1694650941bade958f23849d72cfd3c3f6b3089b2d61e167375b9863aa22133260976e850c0dac776e44ef2e59077dbd6d619ad6a7c332bac79bcd3aaee99b3d29a9dac5e93452acdd8c5b2dcad86f368bf335b8954ffa23b34c9676be522f61d97235168b9a4241d1e3b3428ae0644baf0ba94da22bcd5698cd259f65a3dea8c37b91ef948a6c31ce531f12398eed4ecbf1993d5b77c24ebf690db0dc5597fb48ac345272eb42e56bab1da895ed661d8a31d68c7fb22848999531db47992e89baec32e5cf14512db6bf361a137ae94996a4c3a1e64b6d6e8338ff72c79bd68df345031aed1e9b6cf3ac7bf8c72ec26e39d1b2c5706729fa5f0eb42739324b0b6bb7404ded2873ac79da8f7f1950b99678f6b15d96a31cfa57670c79e8c36d9e035dbc8de16adcb2d0b1e7e36a6599cbd32cddf3951828f7658a765b2d162990c5a163b4d311f35d26a1ecaecc79829362cd8d1ed45341ca615018f6be2d4ae2df2f7d2c97440462d384cd76bf799a677cb163b669bd61b58ba1ecb67b71598f33ad8623)))) (s 94 (s 74 (k 5 9 4 5 16 0xa5b1b45bab34f8a41b17dd6d470ff203968b34a92df3759182781d01b24e0a065b44fb204b1795890965917dad9ef6cc09da756b810584bd9495ecb9c9654e1477f59fb269ef4cb6b3ec544f55ea06f3436b276a0866c10ceecf7abcce6959fad7bf2f45d9cf30ad96fa5dbe9604367aad4b5b679d9b2d0bf69078cad66e54c69cf7324758b32ac36fad42c14af213b325a2fbb22b7ac69bc0da2b8de9ef4f3678cb55d322b11acb6e371401cb11a8314e9336a6e9c24efb557d322fd591600695cad9e69e3dd7ae06809ef69aa9ef59ad4d2febfc93305abe9915825cbbcde6bf66982d06d51b341b553cd0615be4533cc5254e1c6f24870bd09abb5ea9302f1cd8a5dbf73d2c532a45b85bb5d285e2d8d3e838acb9dd7694a71a61b1cd900d8ae9cde98bd1cc61d4ada98f6cf2096a6191661b4eb0ce897bafba7aaeb01a5b7176558a6ed7aac30ff12c9603261fe2657b262eef6986226cb52b1edcf359a793668ca53986709cf059ce7126715f6f1c8d8e7e29a996d7664b6d42b0cc16ec4ae14c3fc404e69b2a114487600c8ede6fb69364fea762b394cf30adf6b2d0ad40666f628ac53a19723604da9e0d8bef32cbbce5d12cdb2ed285144e6ec16629bbf66c8b1336c48c8d813d28124ec4ad95ab85053a66891afc446e17a0dbe0d7dad09ca3348378ca2265b0eb05a6fc40bd42120883a5b275179426ecc87b632e623) (s 146 (k 5 8 3 5 15 0xa4d378da7545f8e3f325a854df8be54bec78cad26df17c49bf347e61b50f561de34a526136c66932698a5684b669b5a132998e26ab7c6c13675a4dd96a1734c2ba1a84d4d8b7ac73e7e295b64744ce2626d349b89f72865d4f60eb95aa313659d216ca4c6ae94748cd59a2ab4eb62eac7e78f8c7c1737a23214fe0eb95b62468c69aad908426e8a8e72f5cd847a2d167a37663cdd3756741bc785335bf342be268378ba4da6e87ae5e9d8f463b6a6d8f6be1b638fc5536ce17b165c26714ee6c8a7d9dc76f127319b0a15aadf1a2d9d468588dd1e2d5f1c596d8c2b6a117f9a2b20a0b341ae4f367f09ae0b6420eaa677db2cd89e76a847991e139cd8fd88a6ff7afc858e4b36369f118d384594dd19d603) (s 92 (k 5 8 3 5 14 0x5a64f220513e295368bf25e13cdb3ce185e2925f4d5209662d04be204d5e6cdacc6ecd23f6be23ad5939a5fbe069d6c5a03015d8f5506e53128fe847893b52aca2f698f66c937386293bc69242492eeccaca9cad1a1d44db4fe53874fa6667d56aec598dda16f959562376f2cf1f2b0fe87763d3442b99b9487adb4cceb9ca7323e66d5f0ab3449233ad2b94a2d1136b9617b4d51d3314ed7c699f0c96f16f4d4eeb) (k 5 9 3 5 17 0xb6ed9c4bf1d96b2d31f6d8e05e2ccacab0cd73aa037365a192e6b930d4cc92b4c94395bd44368615dd6cb7ce43649c968b4ea4f12b49df352a04fd68936e516c06817b4ec73122a735d964f9a5e490cb95146d379b9108baa1e9a0ddaf2b948b8d75e988d43ed7eb40bd0cac2bbae2bfbc538f86bab02bb32cf9b5a6b13b4f967c9e1385928da8b17c514e268a58b8afae8b6a9874bc4d173b501d7b3628793451eafd0b2a392edb59905e13127eb53698c2dd6d74f424385cd3c26db7eb92d927e579fe70fe1b14d3a2ddad22ec8dbcefa6639d9b2b418b59c9179fd63943d306905adc96934cceb1e6a3326c34d3e394ab4c49b0bb4ec8d4adf980d1fc6cb2d2730a3b4e9a7cd69b30bdbec69b528c6db7c6b59e59f1e5205d722ccc78f37b50bf6b62c13a595fd609cbc7394eb6c2cb34ae1c532a729e3eade3dfee526089c3b5c6dc469bb32b65b0368745b941a3d7d720badbb5c9229e35b74635fa6a0aa13287abc7937d5d1bb3420f3bac8b19a843612de20573455a358ab0cd664d32a76b7780d82a5a839a326a32da8c76f0bf785e34db6d916d7663441bed2a4d7b017c2cd71e6d713478a394fd0f2eb42683af27a77f0de620d331442c2f9db27d1a15e8da107af107b5a132998d1dbe26a1d8815a1052cc14a10ebbe493c51b114fbcce158d36c9de802f5088b3b2cf2dcc58980db2dd9e5669d3f875927c9937c95734f0b8676951d20daa42fbade17b2cddec70b4a77d80bf456ec5287b2d66d47798634ad0854c17415749bb7a1226a1c2bbda7599351b178cd2288a169cdeb)))) (s 118 (k 5 9 4 5 20 0x5cd37d60ee76fa454e9d4e83f0790221ed6892083ae489a7375fbd13ab39130ae2691fc5c1ba6c9d6b5f6479a136ce172da9cfaf6046b7f8cb9ea8cd23c4bd392d5bc76f13e984db4e91625a132db45fb4cf461d619fdb84d96cf71becfa6ab4776559e54b188d6bf1ad35c89e6a84878f6c0ad4715f7b6d1e5df4b55ec7c7ea4336312c7357a1016c0565b479d0d82f2534d4645f65b6867a879f174a53479a8c46cb4af25bd5f4d33cb945f8c6982508d9760572a25e2c3686d5eefe2f4f878a2b2da7993f5056b342bafe2c7267cf1cfc678c465b7c12d13f16693a4ae8ba4d1e27fcc2f1c46561362f027f91004eae1025d615fed13dd51fd4044265cc7285dcb2f9229bb3447a4ecd068a58f1665725c354b9e04cf227bcad775baf9c5945ad321aab0d79b95299639725dad6e689ad22ffb355be3d5b2d2fa643d30ca443c772cf8d46235395943a174e055930cc92c9d885ca7d990746bfb2464311f2d6576e432bca9996f97263d19e7b51a6accd2cb5f6b1e8c0ac5394fc6256a67857b31cd5e23605169cd2b1fe85f65fceedcd6b3ee7912d6c5791a3da41cac3741b25825439e23c2657b3e2fdb6a2087c49cc59ee46844b4cd32dbe2cf2249e4381b45436cf9db65fd96790d09e34799e34c47b92a675e223dba72d6e518bfda74a79a6adb18b826d36d7d9a9c46520bd9b24a7fa08927691a29fe8ecd945bfd0a9917eb74fb5118291d098a6cba285f8ecfd5adcd255f6703b5a54f0fa5b74bd968755fdb61b2ae49cb33c17d967fe5b434afd2fddc956f908b952874445dd603) (s 142 (k 5 7 3 5 12 0x7dba194cf9e78c53b5a285e34ff699eab5a9b335bdf6b3156d3fd29ee588299d02d0ac0663468a9a7c35d98f5f2db5ab5d98b7953d2d331c9afb9dc906f0bd0dd2ca980c4b19be29375b28b78d3c255bd473f195b70bd89a77403aacaf) (s 126 (k 5 9 3 5 17 0xd3453e51b1245b11a849a655c4f79acdf7234d4641d023a49bf858a9d9c53978d76628cb6ad728ecf728e8139a7b9aac16a171a3314715ea7c65f8974b9797d8e268964a7b2abc26b5aadf0d9dbd46e912667848a17f8cbd66bb3c7abd4b29adbbfc7b563aa5a6cad5d99ad7a586db3c2f425668be51578027ad32db6143334ce12954bed65f00a98cd9e7de17d8ef26762d4af314ab33228c69bd6ca340bcd5a8cccb8ab56f1e5df35e309b1b47982fed32d0b8f7bc984e32dda0a056b58d36628c4771d22fe126bcaad340a7ef37a5dbc095bf7d17c2645be5b5dc6895eb26993394ef372b8422dcd32a62945c84572f2e7c0da9d6dd3f80a425a77d99b36caf731eddcf45a2633606568372bd8604665fedf3d2fb0eb462cd478e5e6136d3fd29ea88f67b9acc14eb3b4bbdd8cb4475c79aa779b65c0da9aad55ad4d6959aadaeffb7c66cd322cd535c3ad52a9b2ff6b139615d8de6c5f5dc66b57321a6cb649cbf20b0c6d9e34cad1669aa35f428ec40e535b51606d4eebaac077932fcda7d4e256aa732d39dd76c93867f8e159a63cbe4966adfe2ebd4adf3ddd9810b6e5765a54fc57f4c958a31185603596b2dd2de82b420ef5ab8b0768bff52349a6d952e037f9b978c0ac16a135adf6babb0d98b3c6b4cd6cfeb4f544a1ad4d5ce63c82d96bad77726a6b4c3baf7d13568865b673bad16b79ad4d3903149b357d88c83e3eddd99972ae4d4e7317e30eb4e08c1446fb146940a0a5516d0bc8be8b21460b559968354d3e54d96eb607a254cf33602f372c40b301b250be8a216d51b5494e6e5c35cd177d675d996753178081f55d611cb476fa26d4e26b2da2de10e6c0c59e1643) (k 5 8 5 5 15 0x89a6a9ce73424fd415e1f6db2de0bd2ac7396769d2e5ed10458291c17ebcaf1cd66eb712475aca71c827158cd7beb284e9ea80e594d6b19b6b6dbc3df5993b5d3c52b5a67eb75a45d57fb6b9644728b7a13fda8413f8c798d3659afbdd2f5ef6d334a2d6ccee3ad5cc3e191aeec8ac8e43446f97e03cc8bc2c17402f53575c86596b9f9322dc689ec51f24658f3b5ada871a4cd43d90eb22c152b05e2ea6a71ccd68f293496a621d32d075b7cbed6334c9286be881d5603))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x20011800000200000000000000000000, 0x200000000000000000000000202e020000000000000000000000000) :=
  (s 134 (s 96 (k 5 8 3 5 14 0x313c453697077cdaa6194aeabecc2dc1c4342f6ab079335502755dd3a1d6de59278919a49f9a8aca6d46ecb29a44fb3c3477efcb52bdd6eaaf36e023d5173318ed92aae281f66d4cb812abf502032a887028723dcd3329bb62b873952a9635e343cc48aba17de21acaba2df74af3023f34155c35b6cbf23955ef25c09359cd9a0de813aac8614c7691e942b91cb98ed338de407b9d63b46f0da43aad69821dea877b82042dcadbc2cd8108601d8a7aba74bee952cb859b0210d544b7e6db43b8942d0bd0b5798125bead1755dcd114429f30d71da7d7c2cd9cd026430a7cb049b60a8b95b4fde10598e875b71b497a3) (s 100 (k 5 7 3 5 12 0x9954852705bbf7a0fd7ef904db47e5fab5e494efa341e2ab81aa9d1aa4ce8bb30ad52fdf6b12c87b8de2bd1e8c57dafae93b9d6e2483e1a33fae457d1c8c398233659d099a178cd5a754959a9577519b4cda9644063b5acb83350add9fd60913daf70eecf46a0d1a2104b319b25d1967b31d091dcd93fd35be315327be6840e8df3245e55028ca1482f07eab4f1d1643) (k 5 9 4 5 17 0x86ebd5f0a158bf4323dfea0b2ce95369e8e93bb7ef91bb746a934c14ea3abdc1409d570f1321ba6069034f853e5d188c3996746f8449f4ee6eb7d21b7846f3ac398925064c3a75dedca91d8e56d9e4ffbcd5783b77963a2e13ac54856749f4d41d1e57b046f2a20246ce571b167cf3633cc0a165b19a447e0df4866ce4614f1ba6a54c8fdb52906a1679b3c6f3aeb323b185689a109b3c5a6431c2836ca8f3ab2d9b02f60d977799905b759939d0669ba910cb364b43b9a90d969812ca9e8d96c3aded6dd31ae93479d68f8b01d7f536db31bc11bfe9f2d05fbe894b21824694f22b1990c886e0dfbda849ded3bd286f04b563cc522b84e92242a32d5251bb1dadb3e89287bed127ebaafb3cb47b75443f18a8ad57c5825f9adf45c7769ab8510c4b5a629338de54e924e1328dea37893e98f055abef9aaafc6098c8971a3188e2ff26714a2d1bc89079955775d367f5dadd71a2ce333ae148688e6b0e6e4f06d5fe34ceec19bcdd1994dd699d2a4babe47636cbf27951d295825b6ed6e404d33649d6634a71923e1c86837fa210c3ad56abe22d33488ff07a67d66c9b272f54cf0badeab4ae729583fdaf5bb2bf6dedb63464972303e8805319d73415e0d4a95919d0ad9bfd6992315a7588d5467616c3a728b0a6aab9b2d20859e69fe6f9abe768577fd4a705d657998e32470e00a2e868a4b4466b76bc9ceb542b6cb6084f725be496c33f4c962029be608ce2b68ba1e8fcb))) (s 124 (k 5 8 2 5 15 0xb348f1784dc3e15560e1eb41e609931229b57a8c496ab1ed45b560514d82f8425a97891e109ab5f0a2b1e72a64fd6ab120a96357bb7b28cdd6997425859d86e644b431e7cb17f28d7594bd19854e6866555eac1f865417a214a50c651b1d18cda1ee42f3395396097e5d6d82e632fe064a4e5f83450bf2fe5a3c53726b9c2f2c0c8138456098218cbeb854fcb455241dabe58246437e5b0fab10be9a7515dc843d0af8332dc6dae2af495bcc804c2b11873) (s 126 (k 5 8 3 5 14 0x2d712ef8b406b476789c2d489c39a815a8354b7b987678c9603055a09b0b74e61d9fe64b01a6d8da14fd64e63aa6160c2d76724b4c86e5a2e52a543b3c485eaa45adb6d00fe96598d14ad1d9aa64b72fc68a07a3df38b2746a90af79fa40f84e4319a70fd25a6eccd217ef7d4ad3aa58dc2c063cac6bfc80b3eb968340f4b87e203721b324e1f45a4545a6ece06ad7d3dd995d736da1ca7c07ac9772487292b5b93ac80d9365fd62b5689b7ce9b74e5cfe915bcb814f07590a2ae8cc09d561980e8bada1de16b5765adc0b45bd304c94cc06e45190d0ef6c2c870b3aac1221c566b5ab651ae8571acb2fcf23aa5499e64311e1703) (s 114 (k 5 9 3 5 18 0x2260ec97248b23a5045cedc581f0df2c49582d7a52cbc76a9f56cbd222ea6c53d26d03b92c6d96a3c5eb869703967aad7ceedf60392559acda1d8ea6933e24ae09e2db74070f77b24ae9699764c13a1a65fbbd64cbc50959704f5c332bb9b29fe7f567e957f4afe077228e07eb61997ead565b74ac09aedb3dabacbad87cd3fcd1254918e52bf003bf028ebb2d86af316ff386697eb61895c480ee451a5116634534bf312667060d5a654e55f90abca1892c6e00054fc5976340792d259a2e6da3f6d31bfcd88c72ced36ba80a5f9ca4a998d22cb2030e092cb91d64c4065c1dd8dba614891cefd35a75972eb4fafd4007247a5d6d75b1873e6c0c0e9924f92746759ec868f3e98a799b9351b0dacf155072cfbf4a3a8df3adfd343fae1e66e4ef7a478cf8b6cb5a62b75264c48060a995a71921af59169557834add9a2ff732f4781f9a7d4b6db5b77098262bcaf56b2bd7f2767048be07c361b95c8feb4cb80d4bbdb936428f406f46b297720814df991d8aefdd96ef75e755930149ba5645e16c982eede5295b2dc3b57994bc09acd751e32fac53001cd5456db6ed93c8ae862b68bea59b682f78245703ccded96f4580780c62b40f812be18ada2fbb30e17dabc3945f349b776785c677bc0aa4298d2807e445d17b3655e9921dcab851f824b2f9659c8c56af7c8c677c897e1958e40e14b903bf028c6459d7e90528c57b7e516560ad23c2bd9b67911d98a5f84780d2b1dbc20e43740508bc2d7244f90389383b24c7541da01d895d1623) (s 118 (k 5 8 2 4 14 0xd1e198ce47c050dd9c90a64fa4d1e27322281e4bb2f7254fc76b4154d407f9a5a17979f101c8bd1aa2408c1716c725b968b044348f76654f47b9f0cb64e47459490f47d65ce1938ad9391cb9e071b2d53e488fe169f1287270c154064a32a439aa74e9ccb9fe61b9950421be89d7bd178341be1f895c32399292741bf5e8cc3b597a74c51b2850868378b01e2e4e065953cacaf1150cf0422d969924b01913) (s 122 (k 5 8 3 5 15 0x2933fae150cc68adc2a3a2a9eb4dd9a50a44ff55aea28b14d1dd9f0c870bc56db3384b430ecc5698da2dd82394bf7cc99d462b5968ad2cdddeec7150f86635dba9eea45953d182547d5244e95646378745f8cd6b93bded3f6ef6edc94960bf738754e1692d9695d73cc98d73f9657b4ead3c879c568a194a52d2767558cd19ab4c4bc4fde69c3c8c39824c083267343bd57928f8932a77269b707e43af8ede3345b1db94c7917e25c07304f1c3b107e3d04b45d39937261703) (s 130 (k 5 8 4 5 18 0x8b8423d70803b3e0bb75bd834987f182664cb25951c281c4be1be5f0d066b55951bcfc553936ccb90dccd2dfadcbaad96b915293c3f3c96cf512b15b6d22feb7a12e16e264c8bb24d52a1cbf5118f97c31e78e649b643715efc5c30cc873f93963cc7bbc75cd0c28cb4a989603d1b2d13f2db7c67f58b5cbc59699ea93b569d7ea094e5f654173b2b4ddbc0f94cf540bc288aedd69d7e65b434ac69569a71dbc0f29c572976e0a94a1cbd513e115940b3b4fdc059fb678403d09670a077120e945b6f863ced6bb7924a09b17bb781d570364f0bb3ebe5b45ca70b12c874a69767c1c9ca48fa36b896be2fddc9bafd06d761ad12c8f15e160ba7b1b5795ed18edc944bf2f560bdb635acb746404b01d73) (k 5 9 3 5 16 0xc5cbe375c070b68ea0a847bd72c97a3a9b07259591eb3419ad038724ff1f292ab7b6d25c6dd1c6dcae67a06571d350210e4b2278b5977bc9754f5b27912575ced60663493a679125702a96a47a1f647be8f862b40257b5de05739e127c1029a8c204e5f03d6df3d6916ee3fc24b023d5d35c99e4f025ac0f19cac3c722e169ab9616edbbc32cfc976bc7026f5a3a9af4c360f25caef30a20cc9ce6cf04fd25761a14d472c905e1358fde05ee129853198e51b804af0bcc3a0ad4400a5d32276b2ccaf3912c877b44b722930ecc165cb246eb71817bd1468315b0a59fe04005975343bd4d12febb5220ee75ca53b87147a32a7e59640166b23ddf9c0cd78f02d7840ca7178f086595592debc7c56348986415f9a895b00492c7be8d16523dcc903b51e4b0b32ce1c021ecdb0c6b1591321b8b479d281e7a3f2c53899f03b5023930889e278f042973c8804c96b25466590ed70f05b2785246b93aea69928ea6810a9e8c87a7547a519fe30e623))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x200011800000200000000000000000000, 0x200000000000000000000002202e020000000000000000000000000) :=
  (s 126 (k 5 8 3 5 16 0x635dbc8d83811162085d6825fe50b8d1c8a354d31e875679534c1421fe5460371a0039e239d8a92ecbb3c3d0843d3e954093d6635c82405d2e9e041ccb24106d8f52f7c1d46e4a12aecc066cebfb7ca7d2b430cb71d807366d9d1aecdcb80566b59a446a8dd6a9eb69a27ad64a2405b8dd4d16540e17265a05e51b1060a87dac3997375255a45e43b1b8dfe96b91aec01970942680d685c72d4b) (s 134 (k 5 8 2 5 16 0x216b37a16b4e9d10acb1d99992e8b6aaba48776c8f3aacccb31592e88eb0c89fe4aa342b7c885cf68e74ee72585d11d6f93a51614959f6d31331bc46a6419c1113edb43daaad2b2daeb85b3095992435a0d400cc3e86a5c6d724a31b758d2f441d324b5540e4f2a7f9a569bb385bd9d1b3369aedc4ff074ccb6542fe44769a258cd0e62b6cfa62ae16635d9a2ccdab34e16fe38d28d07f73c3fb3b504ac92e865cf92b5c3315f8b0037b25dbcede10ca2c4bb542e00868a325bb0399b3) (s 86 (k 5 8 2 5 14 0xddbca59f22e82ab506ba3c5d3a82e15305b97d152d05a9474fc9db813b3e9b2cfa95c9659d28f825c674b495c284b546cb6abb5739d5558d191635ea6c6d7760ad9ab149e2e178bc3a9b0ce040a85c52f03c5e3c17a7ed1695ecd406ba5c2070ecd4adc6ecdabb1b5475696271f244f25723b3b519a55d29dad0a6033664b5c865a2d05a25dadf7d06597385b45a06927c49ce04766658a95f880695b73) (s 142 (k 5 8 3 5 15 0xc3599194a766234e8b7f8c21e69982eecaadaffcb53b78678e205aedf720b4af6fc42726b58d65b78969aab792916a586568341da47e16d5896cb47be5691668bd552d950b683dfe8ca3dc480365461b7bda2ec645d4d8a1ee958de039235b6fdab32a83bb524039bb368a498b22190f323f968371cad3c5acca3f56db9662b76674d6bcdab5ebba5ccd6d670ba58aeb4df9a2d86e65c912ec5d26d766ccc95db8f74adabb1a1b4b874a2e4ad297af1d9bd70a3cc20ab13f31591829b71a5ee544a7f92205bbde4a8bb4b97a301b8d93add0a9f681bef3a1912d8689e84871a2f76ad888b69ac4d366b52c725cd96d9f4f92b69a44fcb) (s 122 (k 5 8 3 5 14 0xafed542bdecf43fa68f85b8c9598acc7343479cedaae5b9a6db6db49b43e4f1b0978ced1e73b595e989785e36116b9de90f931e64a25b3322da6d57a1350b9e2b1ee195212d13d32aed57a13b5498b749904f166744e3a6097c3c4f9eea74dc97ddc6ce713e2b0b5caf72c9965ca2e06936786ab4f8896bd072f4478e54b82744d9a29ee3b569f14b31e6134ebd3ea3df2b5c7b93682715ce6c69aad30cc5704eabd5e10c3af995a413957a61625a56c35ebd1e769295fdc943c3da6db5db9ee7af5d7947cdb5bb474fb2cba95752e530dca8bce06ca69b6c1362b81ab36cc1dc1131605973371bd8dbe727c4a53a7da5753736df2b759f2b4fb5e76360eacd2969bb3) (k 5 9 3 5 19 0xb911a458e57265bd23a0958b25a19173425dab9da6c138e63586f0dd9d247bd549665d2a1c69a188d3a7a1916c91a11ed348bc973495c561994ca74b2a41e535473bb3b4ecf790e78bddba56f5ea4e6cf3362b129db8256f7af2a2c0982d9ce925725ea81d0a560baedc2d59c33cb92c107be2f10b32f7020f7faf20194e2b65ac34b2ecdc788f7c1ab5b3305a6b74e6c76744cc0caed81c8dc828940335be5965ce1b5cf04d698960992a2c2cc967ed24ce8b74a4dc0984eab22c6b159af3f17c88bc6a6d1dc7e4634ef36025e9eaab323f1549e1f4525e4e17afc93664792d1c8f71f94b31e7091d69cea936ee146a936e74a7f2257ee69a94e991cdbaad0dc794d94d874a7f25536f41c63ce2b4cad7108dc3f8887d3d28c5fba791de8dbd774784790a1b8c269117253e4a7c95ad3cbaaeeb7cbe62f2a6f95672981f262f36f6362f9ae49df7733433662f96578ae5207b6eb1325c94371c35ddb380ce83451e343cb1e62352f11aace0bdad7675ddb6d15f0bf2415582d94b1597f4d354749a5367a95650f0b05ac484d96c315ef12b29b05c7315f0bd9b156ddd99d312c8ba1b5ffb651cb224359025aff8e6ab3231b8a74e810e2bafe9a9d3a02b4199d2d11ab48add9ad6cb58986cd60b2df09426d96fc34aa1f976a39b2d05e4bc9e394b51e715e292f9365a95158960372d4b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x200000011800000200000000000000000000, 0x200000000000000000000022202e020000000000000000000000000) :=
  (s 115 (k 5 8 2 5 15 0xd975fbd6a2f00a5992e7130786e55b260ba96b953db98ac1f04bae8bb51bc86dd74714d00054f38d157a58a8f7348135a29e64458ad838ad00c923aa8731da00b8a37240fd6e6bf30f00b5acd5418016919d8720d6559e476a0c65139df387aced164351c5035596e3dcc9c352c46c9c5726d909ae328edb710b7b8148737278404c89b24c683112e6a9b380cab521fe85712d700f42e0969931a03ec97321d8d2e11154cb02624880932c461cc0b) (s 119 (k 5 8 4 5 14 0x4a34653a5562b456b915224ccd410f2d558a80e74980ca689f4188e99960b0286817ca6676b6eb5b209d559b13d1d3ccf2467fa47a1933535b60cede9a422e86b5dace49385f9250c7636538c7adaa0771dbbde9a9999648f114b57b87305e8eeeef27b16436e8cf01b8f59d3c5e924cbf27cddf87a0f2c9d3d27a35cbbd3a1b8e1ca521adae9e428359a4404c49f5d8d00b341b813cb6a108b4039c2644391d8f729a6b9c49b4fe50f14c775a0d03b9f320cc481c10a3c57be28d37eb456ba50e739219d30ac72b78a568698e56f0a01c2c49b41b856b5e587052d5e1667645d02926f93ccf32d9c2ecf7c9fa6d922a1b13d355561351815e50a039eef7b0d039d1efbaf33857dc77bd4a7f9d3a1b8d2b) (s 127 (s 74 (k 5 8 2 4 13 0x1345225fcae8b9e6d52e4cc192df7e3c31f3ebc38669674948dfa461ebd4dd6e3d5ae575d8bdeb020dfcbc0498674b0e1455e29e60e54c1be42bbae79ccd73d9365fd2242f51b2b0de0e359b05f860e8b09b870a3a6ebe7b5616f95e45f05ca975a97198cc322f72fb3c35cea5ab2ad2cf207f251a24a8e9e2d5ab8c54baccbecc5fa58b17bd637fab8c26ac46c177bd7345a9604c5bff801278b17cb1efbad2b) (k 5 9 3 5 18 0x67b7dd98bdd92f4f93235bccde1b7bb6661ef06c953dab0b8771d0cf0ca84ae7e65a849c3fc890a992fe60771913c3f52a714edb71981c0bbb33542ff2f33f7877aa1ee877aab1e0fd479db361ba7b4dfcb53e19e74f5054de99676e3f534a9dd74b5cf85b45a9fa912719d52a655dd00e96bd7a3a5a009254e5305ee9eff56af0a329547bd00e068801212b57c37e63dd515505cd36304b9353d368f74db03826ad36b90ab022a42f7200126b34f245ae36c95a7e669b0fd96c656bd722ddc6df903dc953bac69b4d5ee49474b963d30dacc2526ecc19df0d3aecdf896faad2619ca03b91e9a97a34b3ee5deba2d52e4c5e6e359b675bfea14078a0cf2da9368730ad53c4eab7baa81e6cceb245986f0a3f287980d957bb8da991750012c6b8c269d7d03cc5219d1873e4e15b709b6dfca8bca46079387ada91d2eabc1a26c6bd7bff966d9b57c9a7c59025b32c83136b8f0456f5a25cbe289209e96958d729b61a62f474bfac54d36c5ac79e2dde591af568849e360ab01966026dc380348f3060d70b7a69976519f8f70645635ca6cb71bd7890a44fd3b0892bfdd09be59bb387e66a3eaab69b82dbb652a58f4c79e2098becb80f7ce4bbb920ec36c70de9b8dab64df7260cfc32a4d3967678bcaaf06cad4c92012b0e7e3)) (s 123 (k 5 8 3 5 15 0xb6ff7bfc5b49762e93567a90cf1ca983b7a64bd5212c93c18290ea235bfdfcc3d92f43283b9dea4333dd49ea7f924f06c4d3243dbe7247af6a55ff9d0dc7fdaf7f9a924983aa7a79db75e49a723d8b6bdc5ba7a3566639ca650624c1b1972e9fb3ce73bcd130c63add9af84cd5331a588dbaf24d3a73f354e9fac4703ff9dba331c8e76e650b11a9cd4615e6dd3b285699fbf7385ab3c6ed862fbcfc8d6a92a7835a7b98cef77e61e8fca21faacd56657b9c5b0fc10cf1eca5b9715a246968d487a5eaeaab30e7a942f19a2e184d0da8cc6b22e32e7b5f3a32c0d6f596d2a7053ca95b9cddef599cfe0792a64b2ddf9e0e73ea430e056233a759c6e930b3fc435daf0d73873a58f93c4d1a67c1239e0882664b9a3de8eb88d7bcc7e39254d1054d2b) (k 5 9 3 5 21 0x286c916be2d9205ea3569ce42fa1ab4ff9a16b369717f75818a5b246817fa778c4aa2d3661576bca178d6f5d96d932e17ab046cf7c4c985ed96a6d9deee456655c65ab893c5b75d9d2c0f32cc6d94201f4356b8d7635f319baf7bf2e5e9218c2bfcdd2d3d1be766655e0cb68122a97191bd26e1c2bc62b4bbe042699c390cabec8106f7ace9f4d8cddf60af326a6c9f270d495a65dedadcfcabf072361ad7e1eb369bbd04bbd00fc94f6489722cd6d6625fcab9093d5bbfa8f17cb32e72e726ea8c4a168973571e110fcb560f634db070e649f19162daa411e447e00be05cc8fbb4add0b83f99b0583f6265797324993f33c92f48f6a4de783d19a91fee7ebc62ecb9933d4ae7789b3f48279cc135e60ba46a7034a72b67c4ce5f98972ba1ab1248d4da8c71c8d03e12971912e458d6499e70d6a603c68995ad5817c1d60f1913f8688309805997193283b5ec92bc379564902f06ccc926a076615ed4d4e57c9ab13077cc31b93dda9bccabc1ad38cfcd8388c6fa0a0d7bf2c5e217bc0c49a6d322ee0e0d4a0e55acd94c0ea905c46291e24e544fa5872ac6be9b73fc06791017c0e9d8f477ecdfb6d6e91ccdc7c27d91b313998d6bf06a344e6375b81e24e5354f59d34ae8b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x11800000200000000000000000000, 0x200000000000000000020022202e020000000000000000000000000) :=
  (s 137 (s 126 (k 5 9 3 5 17 0x97a6a1e5cc052e6fc97e81c8935018d299660f2b57cd2b307fbb9ee4afe89e7824aa64a6ae4e07a4d0f25ae5ef9853e1a07b3e0e4b5a9335abeb3c4b939998e464be216a96b91a77e10de134c94ac60305c20c80c4b11a2485878ed01bac5f87d2406a590d69cadd6e8347b3577a2d5f375800756013572e02ad765b33451c648f76c80a7735126390a303aadd4ed2a6d5d4b0b6484d9bc09a9b3315a0520b9c64ebb3a7dd2d734e4e862a6953aac5e25a962b40bce5cce986477fa434a0e5497ee44157d8d400ce8623455c9f289d6691f749b9079831cb11a83749a6c0d35608d32c089486db5580381f64723425de91cf7220a185307ce84b5a4bb0a3973a70accc77ba46497106b4e556f2e2291e05d50f92476cd56690e65c02e1691e5429b300723c18af803c0da67df22c6cd6b5b6dc3a27eb5beab155bf13ca34feb12c46e9ee91a45689c2dfdea3e1a67468689054180dd678a4b4c15d3e3055af0674218208d60817cb35a8d9a6e20d12a3719b93448de3dd2180cb81cc2b) (s 134 (k 5 8 3 5 16 0x52599876a29765d305d0c88636a8acf38df6b4a8440e7e465f80ad36f24c485b78f434c99968e24af751dc4c4b6cb755d1cca0b92ed225e02d396f722f05bc5da9b5035a6c561cf291d6eed2e4e33e5d680dc2b92663466ad08729dbd69e59a91049dd64b29a67e37bbd94322aab95a6c2e604eb3e7010f100fa6536ab1bc46fd0a825f2c3f5e0f2f9340c83999339b69db67477a224d12dadfaae13f2ba32e0b31caf10f7f51ee0333c8825cc6f9f09d22474f7732f06999bf1265b9643f221a6ce5b3589053a7cd257110865824ce679730e623) (s 118 (k 5 7 2 5 13 0x99a3ceda09340987364e95de644529ba64a15b71bd0864e48a598d7c92ec4876a13138601331d8f7ce84b3c89c0c98f94f00ee04e4b8da641496d5afc61cd569fa80d8b11f4d6c97385ba5af0fc9718242b80c124bf5a66b649b60b81bac1e9b5001332527cdd7c484fd6fa5cf81642395866dca0f9bafc65b61c1a3875ee94031ae8b) (s 86 (k 5 7 3 5 11 0xb121887d244b6dbf521cb8325cc423a615eaced0a6eb234a206a5a64f47d788a988c2b62c13236369d336749e495ed0a46ab3c1acd25c6c1530095bc4604d005735c2d439072222111affdf301813d17598ae27f3ed6900af839accb4cc9f6a59f22fe59a5ce8028cbd94ed82c66c178219ba59526b14c1e298104e3e18d743) (s 78 (k 5 7 2 5 13 0xe48f7ae52a190d47264dd254d07cb69826115321f963914da507e5b7335021abf39cb37412b719cd6e9324264b4992f358d32cc5f378a4cb0210d4bb498db1c122d0273b58967987bc52b5fca6ba562c7274c898bc4bdc2a2f72a1c13860bf003c1c7341c7ab540a41604a2c6b) (s 70 (k 5 8 3 5 13 0x1399ee3dd05a6a6bd1936e38c7317b9e4bdbbe8e34d05ab10a4cbaf00991304c17867a850130492c32790b69b7a31c12ebf4b739afcb05a64fddf3e7f16112bf33541cd799f5b85c5f3790f3684d31d2636e0e896a6b45bbc9568c9d0c69a9689674cbf9f25fa70b5609cd72366be9c98b61ab7a96434c3975a6662bab20b90d31e0d3263eb7af76e57522cfd882e61ef19b05f098b22edba670272a4b05eebc9df6a3f2a170b10d3a2c6b) (k 5 9 3 5 19 0x76803542ed9f1ad789bbcc8096b0a970995d6e38ca2a49b78604c638c6b21f6500dea92523daed0e22eb70a331b215284802bb3129c169226b74913155eee547fa4c724c543b1eaab174c55faa620ccbf2c940ef40c34c4bca2314830cf52c954f1ac878a37da586a0dc5d621464dbb5f4bdef962c8b09b37b176d354262dc6399a227962309b3788da2fd6f908d22e86f5758a9b7cccd7db60bdd197637fbc17ba72c12077a82e37dd50d5719adea8710d352f0699e3933dc765d5185f333791073f4c4635e666f7accf8a1864cbbacd6e94bb6dda493b431a0edfa10b537a2bd644720257bb92656a099cd31d0c0835b252bad32ba8b488e7375b8c72a90661e6bf5704543f2cc684d51c53582a0367d982ee4606fa1d514b41a8168c94a7e796d21fd864afc4e332e2b1e6098d1ad6df103db049569936e94101ad610f31ae8338a2b8e56b4c80c969b81c72b5a65eb06136c7295c0e5350b05bc522863cdc7a9f38d2d46b0503b8e8e2a8411a07a1964cb52fd2378e5098d1eb51aa7e80d67e9a81a639227bb46bc668396237064dbb4a0ac929a6c69bd0f3f2cc9da40eb40cb4fa89c5b63936136d6fb480ec64b3792dacad7218b220f39c9b7acdf77ee8414c599111c7d9c38b76c05e95cde8b5082f90c591148b9e5b73))))))) (s 145 (k 5 9 4 5 20 0x3a4a68d393a52d5484ed4e97ac8868b4c7699091373af87dc5fe34b4bbe046624ea5344634ccad763b44868655bb91a13a9ad4a7e291371ef0218c46fa8d7a4452582a81afe26838230ae56f244e602b29be446ed421a270ac09b97291bc2690770e2f9cbd51c6a2968d397466ace4680f946f6e0968a02769770085da8431202e168772065caab7b0cf794d501c11aa8ad11817359b324f2b734dae4e391b00080b5c745b4db62bff7dc16a739506516ec30960c3332d501eade1240db058100b1cd6fc9927ba0d3d505a0a0cd9983c4dbc84e6a951c52735accef9eab169415521223ae605fef95d78431ab49a278d65354b05a8ca2fb73b672a6a0472c6847c35c80b05a94de8e9a1324997727681f020b92011e98868499ad69d1639dae23482970aed3703f79c80f1b2487b4d79fcd1ca93aa6d9c5e3b5ea545e9117a99d570b02f160bbd64cf2fa05f94898b51b036e7e07d963482ccf8af4d5744504c3815ba6efe5ccef8e69eb15f1c401321cd59b5b5c76933338abf30b02f49c88bf3b4f44ddca0834cd690d1a72e06e4e86899c810ded43cc828120e26ddae4c7182f9e743381f993a497c9126d3555efbbe4bcb8406e309beb5ef6c816c5e59d04615913) (s 149 (k 5 8 3 5 17 0x1a7dde52dd1aa42b6e52d22d4f259a0268ba73a1660bc908b356e6a7d7774e8de4804d09b24cf69ae38da75cc62c97d398afd91edb3240211e36f8d9367c90ab9a6cf90874f7374c9332cf367c10178344e248683628e350e9c3d16dfbdcf7d225e6b07e9464f3afd0cd5492545cd480b8ce10963406e96ff0471da0c7194d51891d7b8ec1c8fc941b8311e8ccbc5c7ee9ccb01a13b9a591dc37905f3e9a85a7336c115fea659a8ef4af9afe78fdde4d1960dd29cc29c0cd2996be925590f791b4071096e169e2734940b755160c00cab09ac4e0fc8601356ccda9d17899f07a55619d48b7c8df3ea8179be3039856298513c91d3718136a2268ac346991f19f10321a35fcf15ba435a9496998055f255b80c3a922857c4058cd2bc0b84d743) (s 93 (k 5 6 2 4 14 0x159d2a725926cfa6eb733f6706f7b8d36ebc9ccd2938211381f2c5356cdc24519e08f5e9155de61d151a69725fe5ea48aa0623496affa0d1b265fc6fc01833c9975605605d0e0b) (k 5 9 4 5 20 0x327d5711b6b988156b54f4fcc82c92ca2fdd3f32464c5262344f27d5331be446f31e96df7c90e0f527e98ad58e3d3e5d144b8d62a34f1d0d2a7a5d0d32ee9bdfc17e9666f5ca4c296970f14cb86dd4a93700caae79861376eb82f4b92d7205ee6ff0c6d9a5b67c835a57b0a59ffb6df7a7da0c4954dd51c3c868a1cc6b53878024e1f2cf961863bac8699f868c970581623716af3560adbee14a4f1c683ce782982e35c49ea499a9d1f1dc754c8ba1b2d5692402d9ed5955d13e97a755f4f8cd508b827a9bbe86fe0f44deeea97bd91e9644a4dd3b5c8695246bdea855b25ef8c991162a071190f578000b36703aeeb4dfe7718bef36286f7e4ce368be62339b24e8bc3599a0eb76eb6f967a38991a294cc6597ef535fbf833c9369a2a0d99a4db3e48cdf7814c698b4cf337798b65f0d76917434519d73d6261435e3982cea11e823a12311ae24eccf50a74369c0d79e8d1552f43870313e9b74c46d1f98d368e33b5cd1f0313a7e85374b373667f476f0e96d262b81d0f69af3c9b33589b3775a6ceb76e346939bdcbc2bdf0d4a74726705d161b53241f82793deaa9ba5bbbde099721b0cd3e6688d59c961b408f44599416e90bd49a9c3d8613d539260c976a3de553555ea6c166cf16f678e8bc71a48eb77735889991f74f73fd1ad4f01b346b5795e502f06ea6ced6178734678909068046cadda0f16cad31a671701f83f53a64ce0b1da006fbc943a2ed3d67643cd9703750dbe33cf9c01964acba5e400d4b221a6491ee542705adce6b69b5faa8b8f9a7f830ebccd978da31b0660cf26cc0baa745ad3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x200000011800020000000000000000000000, 0x200000000000000000000000202e020000200000000000000000000) :=
  (s 86 (k 5 8 3 5 16 0x5e49bf1f95ca191267347b11e25c1997f53175c3a63993837054ef7c467d6391cd736abee4906e4cf1a53aca37ccecf3c6896a62be6433cc8d94af732016d444eb8c49364bab41973c4f5fd9e219f2f2aca6e5155736abc95ec72e10d735df46d4c19391c1481d3bca1eb6a2d21b148c19f64923bafb90d8b4619ea25ebc89b157296b97ebeb8d5a5371caaf785bc7b712b85a61fc6402bfd2d02fab39b02d59bb17ecc118f2b4743a27a25524926ed98167392eacab49b4b7875779924af4317837cacd46e94e2e80ab75f56af1449f578b794191371ac307177189c5b8341b1615d8dce0e50f81a815acd7225e94fb3ea99cac882350ccd5628230f479120759217dc11257249c65df068ccb) (s 74 (k 5 9 3 5 18 0x4481291956d1be168901e659aa509c13a589361b2abcda8eaf7d706bb5ea9f0c62e9fb59a78a7d50ebc032c6bb3dea3abb519bed82774a5b665519b8eb37dc0efb5cf623a66589344f55ad63f0695c8e8b054f9c8d644f50a4635608de8b50271abca73904bd571ab41ac7aa4cb52f946f95af55c6ac5673818b52f939dd28cb928e6b35ef1beb69aa0d38d5acd306996837d466a5c96538ad068a8d31e62dd33d0fc5595ee9415592ee97b56351370170cbf1816ab5398f5e298ee9cd6704f92a45df36b50e8e346661b92d432d72e0cbc624c19ca81ed4c57922ec50b5289c1ccb7124adab71fe40febd29afc1b0d8bf06896095240ae7d4356a4df8be9ba97c0c5a971b4c375ed4f0bbcf247fa74d0c5a2f573cc2f09b6bfbce56731c953a5b03af56779bcdaeef3959cd26b1e54e79e0dd67bd1f95f9a7ec0aae89d2d79d64297bd72e959facf3ead1369f9e22d955e775d598da9866db567d26b26b3a075a5a674303d8098246fb728b5f4617ebf7dcd21d35e8b106d43ad5ac19c56bb75be6d5a2de0119bcd72ae76cc7317b11400251e29359bed5a008ce56b3ef99e724c46a5acd3aeb373b9d7c1458a72b32cab) (s 76 (k 5 8 2 5 16 0x72a789e8953d472b44fc21aca6b974079518e5c639e6ef42bdc065ce3c1275b79bd8d7a635a5456b58e4ab95fa91228fe94b5ceddd56b9198a72ad6bd2cd6efe3f8af1cb8c496b46be5ca0e5b9991cf8a35c53bcc6d326252da6da7abb4a5674d0b424c687988c1bb1cfa2de2347b9771dab5a2b78d6a4a38cb31682590d8a2d0d72515ae5c8a71926db16e37ae33b95efe0bbfd3355212c95d42b1ac0b9cee56f32f07299629d168f3bcd6d9ae4d8b9b9346ad371aa4afea7bcf9f883cc16db90631b34faf71d8d5acc9badad1e1732cbd169b914b2cb91686582c045a94d985ddf2b4ef2e4d2b6551bd58e755c65cc2b048241387b65a7db2daeeb9fe515c835d8d53d296cfab6a64dd5a963718886937edbf563b6dbc0ebd8879e0dab) (k 5 9 3 5 19 0x31afcbee29e27a18e02f225e028d11ce8c98e344df763bedb2e8ca638cb2e7d1c253853747c4eb3b9b6ee427acdafd294b8adaab6b718b738d0ed1511bd1f3958935ae12d47a4adacdc646995abce6497e7b91269425cedd38e5a848d4baeadd6a566ad50351c4d5bdcf7b426bd6cb5cc6b6cade59d1cb732edba3b44719ca7ca53e25acd788e34624e7237ee4499972569a14b12e29d1619c4b50cea5d5c27af95b17b17518d298e6e7fa5e339cce9c2d8db9bb39bd169cad21b97d110dcbe8879f9c6b61837509a01a98b24812d29756158a78be86396744f01afc489fe879bd28d06a0dfac52a433d07a14e030401377883cfd7e98d6e5c9ad6b34328cae3535ad4fd45f4b406a5ccda2ca32c4b91a289d1e24c8ac13bd7137e31e12b46414c952c4b8a655ca47bced2ac886b4e8b7a647bcf35a57351bcab7a6479e570b500f70daa7fd3a2c49ced524a65b66f43df1224c26ad71ef5ccb244dabb4e9c98c349b679d0c2254b95aa457a640ec2fb893a2cb2379540ae644b4953d60d1ed5a8cf224dc95e246a6134ab95e440acc8f279b66f5ca379557331a6424cad4b0cad76ac4b66783442d06a56b0e46da44f894aed58f371937c4b518e497e38f46596a6aefb595e9b5ec4a58e63317b134356e312f0b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x200000011802000000000000000000000000, 0x200000000000000000000000202e020020200000000000000000000) :=
  (s 74 (k 5 9 3 5 21 0x9c89ec1d5ce4ddd54b475b5ce83a2ed65b8de191cbe518142dc6ad98096624a5dd0a8571f8aab7f994d1dd867a949e9624ef6b9f883375e2f1733650a73ad473fa6ae12240714e05acabc9b7df7a054d703edd348f4e3c294b02ec6799243924aa4ab9d650516886d0014a5d70d9dcd167d342f405351981fd9ba5192ad79c1289e8dce4b7a29ca1caf7fccf9a5032dde82fe25a62d56b9f6746ef348720e556be2260a7898fc18bc184d4aeea17a26b6d16b5a0c9874c36a0be7239cf2bd7977b65954e7adbc38b1ad168b73656d01a6c91d972916feaf5a560b68bfa52d16aad96f63656af62999a5ce14839c95fd1917cb1cf7cfe9ab11a1405dcd21d2b70655833442ae6b260f7cfa8a8495b616b57d413448abc50a1271cf4b85a2dc26956d5db7fbdad3eeb98929fb0b4f9c2d36649a7fd739667b6168b395b5cecb9194d51bd5926b994d3660b7ceebb9aa7fa9566b449ddf516c37126f321f95e167e37fb9b33e516893c9b301a240c73ea54fe2d19c678f12be674d0ba54041f1cc65ab01ad4aa522678b45be72168d1e992f51bd5685f1608b7d4a9e03d180d1be49d6490401ac5fcc06d66c72a4c33038bc724da2f11a97748ab9522967cbe00dae45f034aba6adc60354f6aba2e785831ddaf96e24192eef95ac4e24c922c1135c0b59a3df7da6b74f9234dcd37da41f2cc3996b2aeb26ddea168b303cd3a7d652be6e1b42a39b562a34ae40dfa20f9217a5119df3f2f4cab067e3) (s 84 (k 5 8 3 5 19 0x22458c5c4cc0638d9533cb9631a2aeb2f4d495f83b3c29d769a95d1451add63ce16d9ea8af6187bc89f0e4cff2578b1e9d14d302cd22479ba02abeb6d144d3a6392bc6b99a0ec72b44f66603c48f76cbd3263658f5583f59ae3c066cc7aeb3a0d472dccf6d93909312b1dadabecbde70ec427a3eeb53ebcdcabcf3d488f4bb1956b58674f0c9f716191299a46b0609a3d13e6ccd19a5a74b3b457443b49b8c16146d2bb142d8ee39db278325c4df9a133a5a228f4abae21e6790726ab045b6e6694d896b3da598145826898be2e0e47a7630daf91e61b6699375e6cd37afa78a70ef44af999ed16255160cdab44b55f746f123558feb) (s 80 (k 5 7 4 5 14 0x6c99ef585db024d5955ed2a567e469f7a232c327c6afd5c855a0f726de9fac580dcbd8bcb04b9fb355ee50f8e6393659c188352e962ff2aabac36d9c18eb14a49442dc90352bb33e26ae1476d9da999b90abae75b68f95a2ce15023783c663243bf273d732a357f9739518bd52a61ece55e8db217f159e89af7521cd90adc8558d3d4893) (k 5 9 4 5 19 0xf6b97a231606cb1cab04c0d91c738806b5710ed22c0302cf2c4c31a58c9249fac02a556d8fcaf2e5cc3725f9926ab71f10d7036af71ad4b1fa9ed01a0c0b71a2dca952f5f930d0ba57be28db48fb3fd6c72e71335b5b7cfe2679c2f3215d2d5e0b54878d649abeb9f1799251e74cb5939a70b1aef3ad7b1517450b46f9866aa534cd89ebae6e31caa62bbd2c60bd0f76c91e22c6e315c3c06a17c5b0e158e34c999247b924b9d6d360d7964903c1235a3ccc7287b1f5f9e15a8d1bcb367a2d5ca5bc06b6af8b15adafc93d17967b716f0cf68d729963f30da9b6dbab10bae6d59ed3a0de2a87c2d2675cdeb7183305cda7446687d293385bd34996592689b332c81fc5dad4aed3487e5442c07d920eb9e980343e96cf8cd13aee7c66713436b570a6b64e8580cf6bd70adf6be54ab9824d9b33d66359ed43eb6c85ee57d8bcea548f8558910b019e48bb630ac699aa9e07f93578d53f2a05a6c1691e6264bf0ca9e942c937ed9a2e57158d3d1a5b69135216396bfc89992b5e3cc55e9cad13d6e335a6b6c65415a2772079f7d2f3432f73bc12557194a6b33992fd77a60341ee47ba3f593298234aac05629051e6f471bf364b836f79a2126c9b3e122dc5a0370858b30ce13170a6b64e43929a00a2ac52f5b0c4bcc9e44b166647360db3fd67462e72e439e674b798ae27b19d3fcc2db3a10b3b2df3dc5cc04675c627aa2c32d78911363badc73b6029fab4cdd5e6a33ae516ccf93a519a2d1279a2eb96b44f46e2cc290b75a3d9980cd295f010f699b834e9e55f54514ef22c2aae3158d86798c81c59c64a80ec18b8c8cf556d334a21f2af4dc6d5e17a3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x200000011800002000000000000000000000, 0x200000000000000000000000202e022020200000000000000000000) :=
  (s 86 (k 5 9 3 5 20 0x8b6af0eed5e4cb1e67884bdc83793f6517ab3bc73467d69405aaded84dfc7ee311be5755e4d34f986abdc6a912df2fb6db824af705acc102415968e7876a7134495796226b776c30e8b7020914224eba80bd936cae9406f95bc99271c9d3b1a4d8025623b18d60b57acdf5119a51861d8a7a88ec98b36da24cd397d0cd284c5d8cd24d857c6a8e86d9795a2629be5280823e26c335967df6495873a5a7444f386b961c8baa4d1be4dce116b262ccf34009890c37a997631230e9d00026b3f79d3c4b9a88daac9e2dc6293e1e8d1c9d36a597e9a076a1d149b96e3aa5043ecc2e33c81f40fba5c8c069d3b1a37c515fe6a423f1353d1826cea3789e2eb314877f3793a4f2b62c17abc77d67264f75f8b52e698543e2965f0d51f5719d95b93b1b63549e5f6cee4acaed02624859e75bbfaf7225dc37008042336a908674ca3a00cbbae06f16e9c312b46644d46c1e490275110590983e86490240d81bf58b362e4345905eb3e1e8d17d8c1753845ff796270a9317ee8d2e4e8cd29aed33ec5d7d1aa5ec88cd53fc45aa4ec80354b0c86ab6cf04fcd941753fcdefcceccb1ac5ccfbc166137efa1a33c1fe45b890f26bf5a882d8b5cb70a86a64d7804d4f94f305a7dd8a88a415e14359a63d2f36f1c882dd722422013c5a62a80b6e424ab3cd0ecb7da57a0a84265da467ec5c2b1c68ab51e5683) (s 74 (k 5 9 4 5 19 0x1511a358dde6b97ab83d5526a581332f5ce6eb1511b6dc46bd393fd58f1419b57ca835eb1bc55e846bb45bdb7ec8b3d6c7ec588d11aef5a960d9f550bbac26a3958b9b8f542e725df00336ae3988d11b1cf2ee8d552a5e2bd7a58ad581315cf1a29f396ac9b68374e5dd3381a8d5c730668e5ef485a9bad30eb13472b5cbd305ad4f298cf4d54bb110f74f32f4e16a71cd0b8ac46fa8d14f9c8d6d40cf554fc5bada8e885d56d9f1a97f53de27fa86ebb1ce545a6eb42d87c9b4e739c98682f569f4120c13877213a64ab9f3f513a29f3b2713698a48316799e216e44027670501ac4b9d1dc87b73aeb90f4ed22c02656d442ca6972d26b50273066b4b9f8c680cc0bbca1c0e344ce37a64865e6e8c8fe8b9827afa004521a60cee6a1ec841d8eec4de8d9cad1cbde80375ac34cfe5c6c1a9a17698cb5e5de39c244e052dc9345e869764494aecb88d874b6a52723fab1b8d13d9d268a6ce5d742ed62f71803a624d16bd2cbc6549a207bd6d49903c48d4a5f59d04b71b20f6ab0d8d9b1c171930fde48762320ecd1cffa1660a8de0843651bb660b73c696b7cc77d1b75fd78f073916e241eecd2c68b566d55b37a48cc3aa3069bd54f1eaeb61b6681f397b233b6cb53cadc6e9f22ea48f4c69836746fa372bd4fa44017a00674cab) (s 98 (k 5 8 2 5 14 0x34a8d0cb548316f19abc09b8751bc6180bbab8f7245d822dfbf1825a0d999ad55ac960fcc76a8c477b7ef9e687a1bf7d5117a004ec6dd477c63e77245eeb7e7d34768d7a2ab71a168b810ca8bc3a9c1f74b2c170c91c8dfc59a0712cc16f5752f65c8ef3a2de5b891576a24b73c2ed66c005fd78b47225d608972d56036af02db99582e3716f6bd6216f9356847d4c72f7b1f26d5661b7095d8f534326a97dda4df127a68c9668f5752feb95d96db75be01af8c4ae33c14bee6cb05a07f02a18d2dd5768dee4c57133de34d2be663911ebd74230daed6db95c09c9a8d30da0c7244cab18a997e6f0b8cd19fd6499c9139c8d351833) (s 90 (k 5 7 3 4 14 0x51cd9d8609c6f6540d8d4e1261d7e0d6448562f94d4dcb504714d162f84a4d221d3dcc77aa519931174dc3493652debc5ae5cf6f0726a6d5a164922d3e3bc2a8c8bf0a51be16be29c334f30d2a3a5bac89c872659d90a12806d08a647b8d4af0e56f5b0de9bad12edc24e8de4499b8dde9e344b7043f38e714051bc88e5db6986e99da6eb2cebf1cf75a44f455687a2ddec603) (s 94 (k 5 8 2 5 15 0x1a9d491645db3bd70a037a88b857af4b69b2b50b59acde5244a36b77a4859539afca24c9a831acf3cb6791e54e72dcd130fa2b7009817f9dc81624ec7f5d6740fd9a45817e5ea127ab67b9568b6c529b3b9a87cbcc62cd8806c8dbac35637ae462a2a4780b4816047ab1da599a570a3b7ce85c4d30c4d90779d3da6c5727c3dc7265f4a94cc69e55fd68377367667d72b4064580d8a1566e59de2f1c42cc9acd2adeb51c3e9a3f54245eed42a3c57f5a2d4a39500f7225ca80bb8ed972913e5cadebbaefbb67a64e48fb2e165be4d62ed4ca7259723b4f55d68367839da116077a518e49ba8b3a5623) (k 5 9 4 5 17 0x8b5113f5a1e0afb4a31575f9b9742ec6a9606668a254f726cc066b5f130d7bc461df6f16b7e5076b1ea4b7b7365acd86e8f77adf8972712de23ac91341475c845f42d62378b22c4980d548d37365bd7e754ce6ebd9b6527fac38d643d46ec587d1b644f1dfe869ad655da5a6917067aad35e9e835aa469d6468e4226b5f6446fd5d1560831b9893c68993dd716d5f66fbb35fe8ab46b73d0880c6ac49d91af810b8b02c16b775bd52859ad9a028582b595603b1f0d53c6fb9b671bf062a0dc699ad5afaecd81ac57b640f6af07d91a7e30db35ff2b5b55a468b7a2d25cf4ec60ae5ce885f171943ca84ba66322fb8526da0c0755a24468dfa5632a09a891ad3e2869b33eb7c897521af13548b9d9c8b6da8ee4888dd01d36a337851a7f5e2d1aef4c0bb4aa41ba3631a6cc7acf3a7fdf676635625c394443ae4dd1bed319e1b570a45f0d19c3dd06f6299f672bdcdd089ad64966e2ad40cd339df1963051bcabfadc9eabd2244f81733cd9cd6ef8516e20ab22eb9e24fc644158eea943c6f220934dbe0abaa4180d1254d7f65eb752acee618496795b3c2bc480cfebb4e572aaab3c2cf704e88caf04e52960cd6b1a6a3))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x200000011800000000000000000000000000, 0x200000000000000000000000202e022022200000000000000000000) :=
  (s 93 (s 82 (k 5 9 3 5 17 0x3268e44a5af3426936d06a5714d88d15eb221f329b8c83c2d0efbc2d1cf698e0253167192bff5e4bd16e74d0e4ce499ed5c711bc5aa54b8cf162f0ca9033ef69802cee9a933da7936f15c29b7e1a1e7347ea266b923fafa08926ff31e9d6f1660f9ae7333df8f43e4dcdb3d656df62253318b3ba705c2d9785c66d37141bb306b94892064ac30e0d129c252923352215a2be2f993059c2f9dab69a998a320334cd8d83d689167508ee9f66f3db4777acb3d39b2c6b15a83758034776c4c06dd7d6596c31a0ced2b3cbdec347bfd3578a6c05a4cc16a0fb3254ced5ce6c15a2cd29c57f911a45b5f0aadc05d7c58ad6bf86034d2d7f67cbe656ee5406d8e520ce1418543bbccad733b664995b2e88ace15288006a5d73ec9a7b3f574cd31cc6b09afcd84cd157e30be69c91a65af11534060a0cfad29c64924952b664db5608266d4eb6e2d22ff0561f3a9d0d25dacd59a2a74f3845be0fb769d0d990b7abb17aa573386ae08bf5b786ccd072b4ce2379b90ff6833b449d795a6325fa259b83006fde3c2ac41a4398cef076a9718bb5fb247b19dd7189a538495291ab8e1523212622479594d6bda6de72a89d3eecc5e45deefd9b3dc553eea645d5be15eb2676a49f7e7d743acd322fe2a3b5635926162ed7837b1e33da31d11c0cb143ea2ca9e6cd07c3bcccd7bcaf6799a73358857f36582aa1b0c926cea3c8295333a27736c4815b0553cc920ce870b998bc199ac8caa9f75ccf207f2d295a7dec3f4f84719a63d74fd4e4e459438afb254893cb132bd8ae171679eaea9f6bed2bdd0b1c86ae06d35120de43502ab1aa99c5709f19bc2b7f12c7c5aa5524594d6af8645de147cac89bd3) (s 86 (k 5 9 3 5 17 0xa9d1a0cd980b6468957dc7955633dce2b1888c166ad4d1166d34f68b2e9c2db58634d4c960bb1db4cc61b5abe7036b579a193f2a3f26b9d6d66e7443f46e4d73d971dfe8e93c06794fb24c0da083332f922cf59f0ef39dcb31cf26917a074f06a8daee74e14191cf98657cdf683785aa5ad992345b436b9a17c580d36752343c1acd1271d13d5d724bbce5f3ecd520fd41b92f56b45bb4b1c45f565569b45f62de1ab10b3a7834d5c71f92acd0b55a83666934f6b3108e9f244bcf0c76912f4391e567936fc918c83cec2b3e7cd73a7d12870d9ff474167a92be81b76da3b841f3e1ba7fd1d059b13d4c570f3b052775f9309527c96267dfd36dd36d6ee868bedfaf2695702f39d31668cd268b7f38d1d751a2dccbcecc31a27ce9b46b6143cae8699fd92645e6cf922ceb9a536dbc5d73cc24d0b66a345bf52b3f19a705b7d2a39b3c6a2ab3166359a45bb0c36dd7e1b3dd0d8ac36f0eb9e0d01a35ca7c6c046012b) (k 5 9 3 5 18 0x153e7b001a34a4d42acceb6a17c5d6db289b4cfe91de1295d6705a5a92358f5c4af82299a6b2e1244bae26c774aec74aec68375251b69b3b6cf30dc5239a16e395ad7c661e67d1b3f2ed225e966b8d607e934d3ee34d5f1643476c9fcb94991b8f5c4d26eb4d21c2dacb42f0477f543c8dab1238c19e670f4203eaf1202416bf3dafc4c3b4e1fc55789333147afa61f1306273448b7ea2ae16935ac4fab88c865ab50fb155b646f32e654b558f301b6b74bfcd5e55b09a605b64af616784affb931f521e0c26371c78b34048f314690b3a755bd7bb6ef43dd6a5f0b53897c73066598ee0dc56ef42e963bf31cf4a51bb1a5355ae7328543d05de94f4c78cce9528d6e1fd666f510f8acb371ceab6ae96c36756e96f5ab66bfd10aabf5b1956036af01a85d81acd2d5fd7e3bcc777c8f373a57b4ddedc6c8932aaad0f3482e31ab180ca6da6ef4a7ae4c6664348bdada1b37e242d5694dd3e3b9d089d7019965fbc26cae72355b17b71ce4491b031eea0daefccc7bb23067e5f64d5b32c6e58e731dc19a9755e4dbe7d1f92378b45a4cc3d57b9ae71439c3a48aad0bd5a046e53705a5b79d7ae398290d7aeab52f939583335b41ea2f31236bbd0e2df3536895cf55ea86a5b331ac56ce51d22c8555ca7894b00333daa4ccfc356536aaa6d8c18cca56650e3ff200c6f923f4a8e04cac89f26c3e078cf108f4806c5703f024c9249967f7e908dc5a37a376a60db2e78b14bca6aaadb2a7e53332ad6b))) (s 105 (s 79 (k 5 9 2 5 18 0x3168e2c43f008d84577d9166b42352ba921774e13d971d33860adaa59971133c56aa6f094a7398a0b0d6f5783e284f5e23a57a39e9bf07cd9cab07c5ccf4b45a51bdaa8f834e2dfe353477af391054b1c66bbf5216e3b5a879510e4ae598a53361c26c056f1e58f8bbaca6c2d0da05c2633d58b04714c86b9d84244a29c259b7ae12e0a887b5bfa2596536eb1e759aefc1ced5c2d66bbc073d336cfd28fd58324ef577383715b1f16b5c8e9616e84c757bdce037065cd2e3994d29b4785b24eac877b351bb9f0473b382dd2fd4f473b042eebbceed0670bf2c6e744b0c592321e0d35b238a26d31154cf82246b8b6b390d8fe2168e835b6d8c599e56bf1835215e9277689f433648e32f4d99fd7b354f73a1ecc35bc7972c74c41bc3559bc56d348bfaca6d6d66e34a66b5e26bbb9d38a7d338356492bf99214836127ab11905190d5205a542394b1feb1eea82bc06a82bf4b8c9b72a8ac06de5198d0464354d3721c42dc0b9db17d77e0e7e1a87c64595dfa9e980d21a8dabc2f46d6ea3e270859c2cdf0b8bf1b6b91920f36793d0fab068986b8d5eed1eda7cf775b559560b5182395cac0b6c36438bbd5016eb80cb21873) (k 5 9 3 5 18 0xacdd37bd6559ddf559543e7d7de728c669619dfce99066690eeb5090650e1ead0b85a3991ad0ea5534ed34658fc6a9da480662addc796746528df235ac546855a53c19270e2b4ffae62af79f34bf15af1225791c3556462ccc66b6291ddce5ca56bc78e71aeb2b78d3ecd8f194d23e29864dd63f8d8a6d3e20e78c9e76c7773833b184c0a8971646492a1a32ce61cc874aab6ab063073eedb00cf1bd74315a05c431d574f7215b438523a96e33664cd16e772be8f83c0dbae87e28736a6c957d58ed46f7457b254b367ebb5f4940b33cf5e940b458c330eed716e22e98e036abe202cf2c7c1f78705680e06b5234e6ea57991270fc527f51e5842cb367c542c150f7a581e533e20524d0ed6d6fde83de8b4a6b584da51e6134399ed73b56a32cf1e8f035f967461570d3f71981d4b3dae76ac13422f7ac4b876bd9e597ae2b4d6ed315a3bb21dd6639d162b5460cc6b85b8598bf88d6a531aca9a892f5f46a53b9b2742e7901466b616a531bc709764af5d087760ce1a252d2e379e703499250ae68f373c091897b90e75ceb6c9d396b8deb88587795821209605aa6fba26c7eb95f8987715c58143120ad2ac428d1287a27eb12d8643d26e90ede107f2fb9a43dde7f3298eeee99677290e0e131e9354991268ba10bd7b4d0fadaddcc35ef487e20375e6281e61bd21d74462d7b933c2679fd694d73477a32122e6298bed7c0d5bd3f1b33)) (s 77 (k 5 9 3 4 19 0x56a2d32ee76bc8b148988a84785d2af78242a570e7e5d9f7152e8c43cf744af82c08e30ba43556211db34da47e23ce0d89b0fd24789c394186d8e49b352c12ee24f868354ee70e1ad36382e1055b3a108d8674c5b6f95b883df0b11fc04e5982d9a23d26ad36c10c9e164370fa523c430eeb2264369955897761da4af04d82f74d39824d36cd6f4e60c13875af18d344bd10690f2ba2e6894ef57bad0e1734acd8a4eb60f6bfd255e0c0bf4c26c30c321ec1ee358f74ed7596ca9ddd6e863e0d2f26daeb2febc9ac5d4999866a4937d7c986f3d1a2dc3b0f262e8373374f0741743a2e3369b17c0e7e4e3768c44186a399a6dd1695fffbd0cc5f246f9fef04f98292d485695f9922c735190496a5bcd16c118f4ecbbdc93fcd1ba2d3e293249920ba1e16aa1dd38eb7cb61b9de861613609635be0c17115b81bb1b0c16d9d8eab6c60fc695aaea4abd491d4b8f55b1e302f94884eabe72efc4058734ca37be270499d31670a05e167982db38b305a2dfc6b34122cd46c759a6dc16a50b305befa441c081731def961cdb287f16091ef5354906792efa922d4a79810e6ef7d38b3c2c26b6d16ef401a49bfa2d5d335b4b14c06a33c4df362709d2e4797bdcd7a7d370f567897aeeaa9e9de6c17863674b6cb52b37aeac322cbee85e79b3bceaf76bc8b0fa9ac3b5af421e5ad66439c550db3f4beeab3b479e17e4c252f5a56e305aac2552d29068af16091bfe730fc5a43f2bd87bc9a9404f49c6506e32c91ff45c613cd99d73) (k 5 9 4 5 18 0xb237ce5b99d7c2739ad8a3d30ed2e76109d670fcbc4b08a4af89e18735cc2bced7a2b679d3e8bc6fa045e2e204f0cb01bedb4c8d19fdaeef32f3c3ea977a22dcfc9600279b17992c9164ad5b9cf233fc9ba4dcfa20100d4b59a0c65f3d948f9e0f30e38cb3b90e6d45cf15cc50314533b4e56f4f18bf1787946cf1247f9630018d5dcd6bfeb0f65f2de9a0d7a4f70181296ccd16e7725de95212ec1d90f516ee72f77c25c6cdc6a37a3d29b13872f1cd28bfeb7ec41cd19c8e3304935199d3d5b3c6f1d762e1a936cbc7de9016e920b25b01c17fa66dbf041c9d3b9d9b132990bd9ae37e7361b2cddde2a20db18e6afa61674a904c56997c917f9ad86c9439bcfcac7d9b1e3c7df2493e846cd89c29d7ddb05cafef9a23a78fbacd2ef381a4d49dd3849535b82ef280defef9960c58aec14e88574d8be6da3ef0af1d149dcdfeec544c5f36c0cd2077074ee764bb43a1b34664bc9c1dccdccdb6c88e584de48f391b9fc36d7a61a8d8c9565401d67862d62c39d73d1f260b9233fb9b2b87e8d54e9b13e48cf4576a40cb1fa73a5295e15df272f6c4e468cd39ccd45b87a561962e94c352b69e660b367090107363148d16e97a3ccd44e68e6e851ff514c07e419e3c521d18c34e24d4eec5231510c9759e7214b053275b4734803a70ab5561e0f6441dab056241d939cb12581785e8de98b3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x200011800000000000000000000000000, 0x200000000000000000020000202e020000200000000000000000000) :=
  (s 91 (s 130 (k 5 9 3 5 16 0x356b9f6ded68ee7d13cbd5a1b47bad6aff7a228fca8645f8dde511968f61bb347429671cc1305c132ce8e3cdb8d5e65458df2067c941d1ef6d16cc876a5076ade85b5026ad3414ae5d6ff2067995a13371e14562bcbb9bffba649f938e62b05fcbd4d25d24929663ccc68123bb0d1e7e7acd72e8451f4d1db0492726f363b93371c56acf568eac79ae5d68b5956c347bed6cd813c1efb44582fd7ab95448bd16e934634b4c1772b45adf69b722f56a91ab42789f2ec84d526d5965696dd5845a2d22f2cac29927c94bca48f6a8264a75d86e336be2ab77c935a2f15ed7945483a1be7ca718d5ca457799162b2dd485544c998964ae7d13c8a8a6d2b5351e80585a84f186ba312cf367f2504dd53f968e12a3212d060319a47f0cc9378555a6cc684bcc8aa17939304bdadd7c8ebe5e4b5db5a0f32e5c98e483cbd2d6efc56bb5a033966637cf92c0b) (s 88 (k 5 7 3 5 9 0x3f2b78ad128a5bc09d286406134c839d8d223a996e36e6ab56fa9a007ba8d76e151c88e3bad76d104d227a66413457b287cb372659266e331a25b56ea6b48f858ae37d337532e5982d0da8cef8d4a2c0b) (s 137 (k 5 8 2 4 14 0x21361ed36e4482f24199285b27720a6334cf72673400cd32d0715f973b728940ae734bb8041b90b6c1248cf6a61dd93e936e44867e5aed36e64e36e6e371506e4c4b8f1866171ad6c370a8f0c5628eeb47103bd533fc89fd9d3fefa1eaab331aa36806b3657598736e353c40e41d6af8b930e665d0d4466eb34a0732e6634c68eedcfc6ea5695391b916b2adb355c569776a1532be120c0e7892c0b) (k 5 9 3 5 17 0x3521b52b860dff92e4d28aeb2cf9781a3577d91cd4b3444b6ae56198932a26ac2aec6ad7752648c0b2c81186d1117434aba54023c12eb44f4b31b45e04336ace691f091e54d878926ea08fd25ab480e8a6975cac3036ad28995673656896d79a9aed64a259161b56bfa353a300e68951900db998d25c1b5899777a22d4c0b5e76953a67694166cf41be579c82ca1fe6c8c4b6a6596aeb4939316b31ad7870cb91ab443cd683372e4a2fd6ade892f43cc388330ead48ca3b35ca3a3cf130d92b5e441c8e72099b8e2b0da97c33f345759502817f9020268f521162a1b436a8d850c8f0da45959cc227961963e967354bd100eeb5da3791e2ab5f5a5fe668d9e5ea91fa4a5c6f3201b73d503947428b53b56ba001e9655c28acb72a4396d91ed72b44b25465bd17964ccb20cc0b5e72a0c3a3916f00c93cad63cd523b401b7dad8619038f1abcaed3575aea68dea3585165534c4b35b1bc45ae9225d0d2660cf2e56c2d43620c7689673ccad35289929335184dd9b77aed1ac8845e64098cd363128b37331a25830548fbab4dc66e64ce483682da2e49eb71c574ceb247c91b0abb1c16cd0cda3ab08fd200a32ccb7a391ee3bac15c9aa6dcc9066a4ccd428e4a9a6de68ca890794c3682d22195056457f936e446e74cfcb3db02f6a50c9c1139a6ee1cfd26c35ca68d06f4cfcb05b67456905e5cb73da6de8b12ea3a94ccd8967441cc0b45e96350ee33db41a9b8da252165b84ddb6eedc613312c5fa4b84f870f5a0f30e2f79db4201f341b8effbd5eb73958d56684a265526d4f59bedc749acd56fb4d4c954ef4cd6bf318b47230d8be380dd86ed6241c41b8f29b57c3)))) (s 126 (s 130 (k 5 7 3 5 13 0x6a89e85c17568eac7263344faac2c368d7a4ab3eced623414e9a132dab4c871588d79bb9d6757ee6c763d73e896cde6c364e191a9ec7b51aab8adc9ca4168b89e84dc8b4d6bb9ab5e4bb7194abd87d96e3016c2157462bacdd3f5f3278adb96ce899a6d77bb70a8840a7b796dc245417b6057922a2d3e9aa7aa43ad346e5c6d7216603) (s 137 (k 5 7 4 5 13 0x84f6f4d42f7815e56d9f4481aed8480322e20e864b42be268f010723dadc6ed36f065573ee5c0ae34d3287c27c87b60bfcb94f3a1f4dd3e0a78db5b6906c29d5391ad5ccb52a75ae06e4e869aab0b9034263340392925ced600b33a749d3e0065b9f2db5fcd72a6f35d335ec3f6bd72cf9ca459996d6f9d3e486971a759f332f1a10b92b74faafaadcf0bd2dd75fd13c85afc06ed3910b2a6b5ad3) (k 5 9 4 5 17 0x92a7257a25d2dd40b725a427aadde184ba59a97109ad3a4d0ea47033a739bb5816c32ca16eda1afce86d6845afcddff96e6e50c0a6d9d19cd5180ed7b67ef19305b0db4e925499ada642ca9c0c320775aab3d58059aa179c49ab867795a16dda31a55deb022e65b5af0285a7fd100c48cba26ebb7bcd6c93740d4163d68e9ce6ed605b0d3234ecfb0de882c81b7f85a7899e3409b14c2867a902d5884de6c054d169f04dcfd32374b02fa2a62c15866034ca37dbd927b60370f6d13dad064a4adce9fb44c99a8d324261cd79a53d4ed7267982d5a82fd69ed0e7db708684cfd205b5324f82ce19c2bb50a8e7cee9cb87aa1944d86d1724c3301a54e07a1d3a82d3c36b543351ae5cada2701699cd3ee6cd3e36e9f44dac66e861f895e49b3c46865a1379b4507822da144180ff2d902e6bd1630995993a16de00f98cd41a036a6b4e96e1e021b98d9262ceb36734e959c4dbd061b536b250034ce6c3b5a839b4b54fd59f716617091a64ce01cd9275f2502726dce9a134c9f24baad7bbc92423964b4fbc9380b4ecf643753255d3ef7aa40953674361927c016785ca91c792bb5f895b0742634db31b40b36e035a903f4c1e8894dc9fa5cff4b9f25cadbaf169521944fd344f35a9ab2060301a47dbd0939425676f02c4b6ca57b2fe3ac81f24d43201ea60eb5d8da26b4e2b))) (s 86 (k 5 9 3 5 17 0x55b05dde088c778252647ae508069e4b01b2de572f4a1641352726c6f9796293a2d2ec6e5ec4a5ca9d8dcbc84268b0274a95f2b7215e532b579c0fa926c5e95cf2a904f920b58855f9315e53e492953ea62d49a6d4af94c545917cb4e98a47a53170b5756617f4a394c83153cae4b1ad1a4f2d727958250425d5070b93caf164fa1a45cd70ca9ee436d53b4a1c29a30db27d0ed728d9d0db62e54bc96d7a2061b4168b874358b4ae2bf2c3274c53a23e6b0bbca5f894206da3ea50b96f85c36dd58a4c8b19abb5c684866c582654332c4aecf619c24bd79e9e192ee8de5a99d1c70cc865b4efc3f8b5dae4c334bdb70fa19d6c354963d40a472665f6da3d260ba91c9b53653a5ed4af25b682609a2ebbaa4dc7c36ac32c792e64b9b50f874700b5d2a4e0934e19c0d63d285dceb86529c1b0eba13c4a1c280b5a9e8dd21fa290fb594dcc8533613312d768e6ab3ab1ae3dcb1772e4c3e68930d9b292853362e5ab6a685e2472d7b91c41329b4472e492e6a4ccb0499e6c72f2aeb34ec691754edfe3b1853b5ac85333d95a8c5a0c06dce5295f888f5555a18d2568d1da9b2d06a2e7b9affa151c6aab048b319b69a46e134bed245b53930df3277a562ce529b62b90eab555efc0b9cb315c3c9b9d0b367d0dbc006d567ab4a894cd5cfecd164ac8715aadd3c5b96d2e65b4d9b532bddb55e9f58d5662deb28732e842d4f8725b25578b474b494f6d50b990c99f2477f6dfb243426d45ce9da883a2c0b) (s 131 (k 5 9 3 5 16 0x114200c16bd26dba0107a3c52660a844dfcf1c9d373a65c13735a85a361c248f42c2e12d413d09f16e4eb449ec02d42e0b7464580c6b04a4d4be2b9da7de53398bcb6f9312e9fa74a2da5653509e0685c81e978b7d25b5cf15c0f14a68378af92c4c06e77a7c7413e8b695f0f932b569b2f0f337ca22566b72961a07548db010bbee89fc704f1714e19b573b656c33d9ae7d57e73b50ba2fe66199b395d3c00d775c2b5eb5c550998d3a2535fc596d6563cd845aa62b65423d6c34c82d93ee507e350e94d6b29a5936685ad7d543ad0e68b64986684d26c310fa339a599af65362545339af4d26bd64cdc6b936ec4b5c98e7f2e97c8c6e871caf916d719b379a85c72e10fa31ac06dce76ae6198b7ac90551a03342f1d2d1a35a235ebc56bc12d32678d7244ff06cda843b9a478a30d09c280d4da6cc684b254262b4df810bad180eebb5791c5bb5437ecc13274e74167ab44f6a20b4ea98a9376a61e036d7b4fbc2e9f3a22d331a033a0d12be2c0b) (s 136 (k 5 9 3 5 16 0x2da6def68336f23d8da1a344210d460b8484539175dd2114035cb9d0ed41b5e8aac06a5c225d9a329331678798df198dd380d32c991e1213238171903f6b4024790b934228d4683742f18d7b96e70b128da3b5334ede45c692b55e07ce968beddca84b46fc4953dbd465723612a71591759f4d966352885edfe253c346b949ba75a2170bb793073a3b4d232a62cd86aa8583482ad8c950b0a719e600d3ac1980db3b0e9287d8aac9509065c25ab93665c948b35cb12563b418a5994658808346c1ca0c9955c2c542ad10106c984391edf834d234c2b8ed8bcd60f23063938466c8c18844cc14192a4a6cf6b2620fa9472348f9231e6bc319a6a85d4d3291c57a3419a8daadbc1406a5e8fcb34d2cb71ad87ad73c56b32910d8b84b7f2c06ad1bca8f5d2f97aeee56f95665153d49376947980df2e59a9645ead5c9539a659fe11fa5abc364b132b6e6abb7ad1769d6fb48fa3264ad05bb7967468325ae4c069deb4f324cd0bbdb55e7bd03325ba246eed21d61bce0f3d4a8e980c2cd5604848ce42e805fe43d535a7d42a993391c56e3) (s 134 (k 5 7 3 4 14 0x682741303fac5c6929966134cd2915e678729c5be5c8be0a5b8d71a83485df334ccea468443dae32e4e9691daf1a42609521bc1237a90b38ae9b5eb80d42dab01ac04879ca78547ea886735a9f1749aa223e3514b8f8407693bc8f6a2132e72510ae359136b05e5e51591ff3e5c2d946c29a3ccc9f6fe20af55ca69d74ac59f73) (s 142 (k 5 7 3 5 12 0x18a6ca5860d673589dc73b1f0bb7b171ac7991e2bf5e2ede59dbc76b8d0b26ec13b9b7aa76fe21e634f150ffee21d73b13825ed6239d49896d586da4d2747b5b93cbfcb939e93ddf46a9304a1731ae33ae6691efde92a5e99e8c6b8cf9667412ffb9b1603) (k 5 9 4 5 17 0xe5162769b6c1df5ce1325d8d655b001691287731ca939a6391ca93967d647ea76f51a3a89954c58bf6fb1afc421eea3a526755a3abb9a4d8bf53d4c592d94ed795a9394cd63582d86e0b48faa60b7b44b6b52f035c91f2dd2b8be938b8ca63923e684b2a7e584745549b1e1eef04bffaed71af4ee75590c560b9ad53b85279365a39b2fffb91acb3f57ff1a1adb0e06a9effac3966a931a94f2abbbc5d5645c0d538f7c5c955f97ab00694b2dfb8ace2b84d6a93c9c50f7aeedf6a3d5603bad26f1f1726d39794d926e8289b6d01aa77114fa6dbf52ce39b6d82f3cf2edb7ea59d568e9debe529e126d848a65b6fbf34fe9941314fca5bdf6b5edf7d8b953ccf9335be4fcf6b12c8b25be5f32f4f2eb9bed93db223eb3793527ab7db54d3fa98a7e4e098960305723aab05995046ddfdb72b72d269b71a89bfdc4f926a956645aacdf4346ba275379304d2b05a340b7b9ee5cf826038ad4b05b26de876a51d8680d567436f7e6abe5b7a81a6e45db045dba70493371b9232441b68e84a444e3724b38e65367bd96524108facab7625031ae7826a4e1dff4e8e9c6633686a9f6979f11172cc79ea55b8d14904e3ba556e8ce944d2a2b55a3c4266354fd28bedb5edda4208750faaee3a1be5d4be1e3c7b6f9f3e4c6569a3a322c96ad059ea6fbee37c9a57537ab59bf951d0db6d14e34271ef3e5e49ae66a8996db6c59f2645b6d1e0512b827c9d0a7424ed71f1e89a97afa9b66ac22ea6b9756a4c4b2daf5dc09e236b7f15c0dab))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x800011a00000000000000000000000000, 0x200000000000000000020020202e020000200000000000000000000) :=
  (s 134 (k 5 9 3 5 15 0x350411de79325a7ea2ab4025af4ce2ccd680d23d8e29059d7ea74bde15ef23f4d1cd9d5caa0d93d8c1fa4eb16614cd23de14878068e5a6d74d04ae29e93e0b39467f344752a1e164cf8b6dbf5337aa00b325a55b1d162bc1e790af03aaf1fbd7c08212d92791631e29a110d39d2528b5d5557284dfe6ff48385e9e0cc6b04ae1426759338b701bd788d0217e325a4b4ab638ed2bd8e5c8afdb52b95e5352935e1759a25f3ab952b9190cf2e932e2c4b4268abddcb3bdaf5401668f2dd77dbf4419d6aa4ce86994219e2896a2e77266432e60340e47849736b99ef324a22510ceb24db779b0443c1e27088e4ceab35f4f5f4059e0da3e1133427166a97bad19e91f07d5b24efc1434109b1c1bdd27d58781b7029873a48327add96d61c5c3b851f30712d16009fb4f06d776009749a278d06bcf96285356bd6ec046446e598d0af490ee834dbb5dc9b6804189705b33) (s 86 (k 5 8 3 5 15 0x124b695ebcd92c5c4f59d5035b244a8b433862cf28e68962703ed4e6e5c8d86f7b4e93885b0e46f0cf2d435f560bab56959e61ba678373f4a701639003c8d63f086783ead32d7a5614e3699ce6f0ce6ee509ccd1acab666736299243366b943a119b9cd66e6c05a634a1195196eb78f2939a03079549a481d39a108655a6d865b779b87008f85ee94ccf8bd42988ccb81826022bde099b9d133ab8724d372b968be530ef7a870a61e0655a28414c3b804b33e3b5743) (s 94 (k 5 8 3 5 15 0x6ae17aae1244b72f2ae1badb315e2676dac5d022db2478f3c78aef854262fd227fa7c8a3439cd13db2a381ead5a6559e45980c36e1f2a292fe5b44d081324fa816957f99237359b0d96348175bd6f37afc74f1ce80cc68354f439cc0ec2d0f371d4a69e022a877590f9414eb8211c8a6baa96447ac5f170b3787f4ab51f81a65342bde4af1628efba57dd10fc00d26d826eaa9cc14ce6c51b4d0a60b6168d353a73abc48f7f1a1623) (s 126 (k 5 8 3 5 14 0x9698d0a0d3a5a4c0cb295ceb3485069a294a54ae0cacfd0184bb558194f79b677b9cd23b57573923c80640c29bcdb6e35348a520743c1ad6aa0bedbc85321a4debd0b1a70933a7ed1de6852071913f5635c06a395a533f5635f000d05cee14c069cc5476ad0021aaad08d12c19971b2bdd36c9ee90371af3647d58d7455ef6b917ab8649c06a3426ea872cade2449fada62b014f2a25a0d79caa9cb6c012f2ba57e432336dc4bca460eeab484c06e5b33) (k 5 9 3 5 18 0x34d80b49bad1a688750192d96fe4358e6db44bb6e59039908c87c3557e63e41ee25c381ba908bc434d7ae6ba4b1ee93bcd6811c29f169c0481e940e9c32d73439a518d305060344049b0cb6da3de39c33592643706ac4077a2025a1352e123cad1dc6d34690acc8199e4b7d31903f8f2634f164f84cce1c0a1a8eeb1c81c4fac9710bf83638ee9b9b656bb9d391b709693598d0da0c41b9d26b851f0f56d0ea0a3704a1729ab1de70e1b5c685f8db2b5e28e595a4e78ead6834eb23b44bab06eaa217bfadb79a4ad16dbe2a9e9683392775d5c8d09ae6b7f6b90e0f1fceea84e426449b9c741af359b25e6f055efc34ae968b24de3c904b5cc335a72d99b573906fd950b49ce9247a3f1669a380d33a5742e46ca8265bd0eab34b701323420a6b5c22ce2f06134a6c8cd2dc066135084c12c26e07e78c9f01310b4cb0d6da0c8202257d96bf4b864ce86e3bda61fbe1de847593c50ef422538cdd717291e54773ba0a035db6d83ac4b0a6dc01ce5e85b47bf8f8972d7a8f56b5505ee4dd1e56ee4ee4b5ae5e8168514b0184d7382da7d53784f31e7020a068536da0cc924401068c5ef5896ccc6b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x11a00000000000000000000000000, 0x2000000000000000000200a0202e020000200000000000000000000) :=
  (s 91 (k 5 9 4 5 18 0x9b455794cdf6f30c657ba91e21d406ea05a96bb5eb51b37d8dc5a66f5a571340f83c1e503f69dae100e05a42299b9667ec9873f0657ced4ac3f8dba49ae7ed3c09499a94f1ea816634515cb440986eb3c154d2b86d582549d9c1bd6bb658f78dfc1196f8555df3599cb02d4bf5c2f8adfa5df76b7e295bd45676ce5412cc8a4f522799dcb6ae554b03d7ca67e25273dd4cf05817359f35c9aa92062b404978c1e79aafa963a8527f58af85aeeb54ad2f39589ac79551c57f7c0d1beef61bc7e081ad60902e09818735da25a962875abbd4976af77541c0c0744d72cbc752c5519af1678638775b5659aaeeb45ea883e3a6d82ea461aa4d1bf2076b6a9c7022e4a9ca6886202f7aa19365bad8645b66d60f4ab583f69aed1be99c57d9824b129b3b44105e0e76e9d4b7ad138344b813b6a0cc70b50fb36e8ce24d06c9f4e04e898ad81caa6dd66e43cd8ee9e88be3e2aa6d996e629204e02565342ba32dcc78c52804bc1b4df021f47058174314a1705a85d4b9532d138b1799723e49878be7c7c2eb52a1fad82f2455f15182724c781437aef7b0af3c24551e2fcc26c9e78a747881ce86ced8165d104b99a634262b626807afcd907342e142fbf881debbb20c00d46c912d8655f2d2e57a671363a27c7b57b7950bdafca1114cfa165b71061cf894bd2a4a9b3fd1f9f9419966705b2fad214c67c2ac4b02cf37b5c6c02afeb8cad081e6a7c1a59438285f8cf3f7a8d8765d50549c81296b425e09af2b) (s 86 (s 127 (k 5 9 3 5 16 0xa68de996bccbc30f990d125b7c552f29318d62c0262ac51439867d931ca6c8a8e0598ac1ee289c975dd8272f81124b6d6f5741c16c32bdf265ca88b8c27a437be7c725e56898ae255bcb6cf56d978db71260378f2a6c322cc8932c47c35f8ba78d7578b5e5443ea74645fa46fcae098af501088368b08fd19edb5a25c52d59508ba9bd584f4b96b768331f2d01b9454dc0d497c31495e8e06db6f57dcd39a95d56cd8615b4cce0364fa5ac7d015090ada77363994cc7c3e544f3319e85701f2ab3c1ea613a0c7c580d5c9f259e2796d9c70c6544355a77de5c98b712657f37396b4c3bf4aacb974df2c4726f9312415f6d304cc964bbb8537db69d3bfe9aa9de5cd5497e77f32ab34856144194deae290db55c2f7d431e8e0b02d57eb69a7850950e147ce5e870a49654e4fd78babfac8f4703) (s 139 (k 5 7 3 5 11 0x5b4f91b74f51d5daa90296bf5c2dd3829ce47498ee0a77d123b2c193c86989202f0b454e68da9a43700a3166cb8765da21a2d270e9c8e79b70b01b9587d123b2e528ed01f2b20a35555eaf2909957634b8b95121963baa857c3c8ecb1180dc397146272f4265582b299f4b453665372b02ccb) (s 133 (k 5 8 3 5 15 0x497a5c0a2aa8cab042f4ca1624cf689c4bfe4afa7e8b3c1829b7015608b3218260be111ec59b189d2b1f9417a701383e5102431aa7c64a4bf067e50ffee60836037eb490fc1baf17a314a71af022add3f0941564372cf2c40b7775127ea272af158fc0d5a84794a9198910ed98e47fbd446e256bbdce2d97f04392ee661cb42689700112d594e9636cb7bed0cdaf12002196dda102bf2bc1ae402097e2c6b61a64d5b279108ed5e6e8050b126278946e8427a2d893d5ac413c268be63705c55a2fc33462cf864aaca7d6a632e7a90d1a2ee766badd2c4767db2f6b8c724e86fe446ca6382c49964c904676ade6daab7c1c2496a1139b4e138331f2df4a0aac86559b00b) (k 5 9 3 5 17 0x22d2bc679269c28caf945a26cac77023d20ae0b14e96cde3a29a6a259623aa60b1fc59fc12b93c5267f4ae4c6234daa462f44d16cfb45bf5b0cfa6a17a7c3c7fa17a1372c9bb0c424244e434ac09daa289d2b51b04e467e5219566cc921b58bc5724280239560455fbe1546c58565358bae4c68a54c554e46a342f6be142f24b9fc087e18b4ad9384473667ccb6d7740f2acca958e841ab5eb1d09b4c815e64f9e08462e958e841a84810344ec90b598282032195eb97cb0d8baa777de0e487b1f4b44d6e4198e40abde767dfcb97fdcc896d6ff480b51b65896250995e630ad14e6c9e46a108056c582c465a566ccaea69f01026429405974b61a8b15325bca449cc6b15404387e36ebe579b6a7363904005b8d426392d41f82a55a1b70f2a02c875364b79853a52bc27e00b7f8d4ce6b6588ca6ed645a4d63fa62f2a6099e0b0729a511f0e4b05f4d8604a8c9d5305b282cad61bd4c998c0bd18b3)))) (s 126 (s 139 (k 5 8 3 5 12 0x23242c03057b0a0cea70a63fad1468aa35875af44245ba7391c289d6f05b434ee461cd6a37aa83248e9ccd2073efb5bcd03a27af3e08e296bbaf57e88faa7cca8c8b341b58cde1a67ea6de011989785bada76c921e6b96160087590622586b4008e8b44beac1569f680d2b91d87644bcad09ee49486e36442e5feb11a438af7235d08e4b1ab5ee46b9910c46d90a02ddaeb287726bb5cb8b1eb91750883dc8b12982d0a764f26a53381445aadacd2877e393b1de457b95a1799a23e6d87d162bcadc9c8c06a3) (s 127 (k 5 7 3 5 12 0x365d3540ccac09d913c76d90184751f2ad635c2b4418471e0d79ac2c9335e9cbe696bc2726caca25d06f9341e397dd417eb07fa42b7201689d3ed9f951e821b0e0681e69d3d462ad9a260487a7dea5d54590ebc1ea35ca4e689605c1603) (s 137 (k 5 8 3 4 20 0x58d8bc26b246bb9147d5e2b4e491de74f32587e6b94769915b93ae14cdd209e43dac4680ddadc8b5ad31daf535c18a6c75087b6686acd92afdeedde7d5442a18d2c098e5c55ba7bd59f106634febb9b1dfeacea9aad4428958db0fdceb39535135be5c835ad7034effab3ca547599077d518d108582635630f56ce54100580cf6c0d1dfe974481b85a3361f8a60c52733718e5098a60c1fd93740e85b26c9de71bb1d520391b8d11b1588dfac46d9772e68c6430adf6d0daa617f2d17eadc6c803f120c0be46240b56456e342f72cc684cc6ea8d79adefd5adf83) (k 5 9 3 5 18 0xb6bdedde4a1205f49a8c69b50bad3e70fdbd80d75a6936c97b8354f476a936c979d502ba268adc1005dcb8c81f12e0521325d1f2bd30c1acf970ce8b4ff0dac70023aa605f0db219dcb36639149b2c9f52d7f6bd6202e9acf90d482b749b3526c34680545c46e9f44866f342f6134c5a95536485ebb5698a9003a978cd424005f54d8b72cb2a5c6bb65afc6d98d76017ad1cb19b6bff23664949e2c066957925a66c72f4b11b09267042a17b962375ae78a53905816085eb473c064b95d2807b9331aab9eb7ad7c19f331a0b1dc8c67dcb3a792cc6fa7464b76f4a0aa77918cdd198c0b166b374f6a24e1e2300134004dd3f08462913b5ff4a3b66a94e29f0bc9f8d13fe6c3ff4bcc174f8362455490ce6e9f076cc720db381a271a7e4d86081052acd8952adfc9bafa888610c151db3f5d3e0688d57d7ebb66c3426736c6b56f519a5a63a26135095bf118d7ea675669f8911dd66348f0dfe6d0d89bd442e9f78cc0239ac46a17614fd0196d54db303a96d9bdab5d2dd2c96e9808e481fee3c0198f14e0367f1ded90c6c35a0edd3a9f0b1e5245fe5990f01a28f21364d0990d5287e9d08c7448516b09a03c1b96caa956e94d7b8a742f781a07acd90f1243121589424b284f46ca2dd3998e1285d398302fab)))) (s 96 (k 5 9 4 5 16 0x6e66b91e4154b3b99a228f322e498623650411e6c36e7a99e0108e01948ba9a01cb55bc8108e35e39b7046a5c6d13c8f1002564bc5e20866ce1397c5e1b4794fd3a2652dd6a37da0b747c47365559cd34263a910c4735c4d1e11ff4c765205349693146f99ae521e8d8623dc91e26fd116ab58b88d1200352c599654ee4e2ca23d948f00e332eab1348329c06c953e2f58645dd6ea47a974319ae45afdc19a6331a47c9b0791d099a747135c84beaef2092a18f524711e561b4e88677b5ff6d5591853e3c076d959a64c23ed6a992fc29bfa4876bd0a717b5a3166b920ea0347bf3471a61faac86a4aaaa2ccd34c26f05c4d26e3ccc7c5ea4ce4dd8ee4cd307990ef01d0c0b5c99d36ae6a9d132da95b2851cb45f4c833a513355f9ba4eaba4d72d6ba523699fa80789257b5b872603e7195c9167b594c7dcdbc0bde0b34521a74543850b2279e216ab48635c72947a10d1a8dc89368b3f71ce9c4b426aa2485c0beadd5736dd583cd86f738e8580d21a9c36e871d0dab) (k 5 9 4 5 18 0x449905e4774d265b88d0a4e47321ea89301b9587720d6b5aa80f121780d6233ba7ab4a789238532c8d68fc6abe328990a7d7cdeaae504e024dd6d6429e34cd821a31664b6a698ea8299bcebab62d87a93635314272b8e739c7784d372123d2c06e518dde653152a71df1323b2c9375b8d72f923c59ba42f7485f23366563342a419cd87cf12d78c69a79c6bb8c4b0c0756a32ca9f8b0453f578624f544b88d1ae6b72dce46e135ad568dee143aa9f6356835fd66a82a997d12002d42ff404e688715ae44be978f1dc94f0dae7aca147790b4f01f3ea15ebd09c8d5a9adab2cc771ae65c79aa32f835d68b84755ebeb3a7cc6bb93c7aad71cc269d699ebcc9583def24342624cb337f5e7c2e3a7af3e78dab31bc4e9bc8b29be53935ac6b21a8b4924996714470aff2392af65a171cc93279c82a08e7942185eac426e33553c92678539324b8f7285c142b1eed3079a9e34d4623067d972f81efa513893f38ae9f1435c16c393fbc78a31cc771a8521ed9fe71a42fa8b6e0ca1be045305b678d79e04d37af1b0844582e43487ce4448c7982d06f4a3cf86e3dc80da0458a62b8f0477901b8762d1e6d26e3c6e6f5d4d55bf788d2fafb5bf7a83a16773459a7fdf8a65c8ba1e2757ff01a5cc8fbfe88d8b1cd57949971672372bf5eadeb42c1d2ebeffb15f288f2c88d8b1dae75da23bc8d6f5ee7f23b6cb2a7031badd10316723618a538c78459e7718e42f19a94ccf55d4a33600d058f0adb3e771b65465983a97632da3453d4f8b8d848c06a975a778b732724638d10d16ec7012345d3809231d5225fc76302e4b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x11800200000000000000000000000, 0x200000000000000000020020202e220000200000000000000000000) :=
  (s 126 (s 137 (k 5 9 3 5 17 0x159aa25ba5671bc2b0380dbccd728c83b380dbab2ca36efbadf2d32682ab149a70635f8cd22c3a6c9adc1a85816db44688d5d0a8aa0f4b440805fd6159177ef43fe4c9f8d868a993a785f93a673a595e2204a6ab71837cd28d418534cf2da38120c19e0fb2c117a80f9a253bfeb1703d5814c55131d10f864a19d67b58fe096fa926ea835cd5a81e8385b2c87c3c2a1fc1f3a1c540d4014eabe563fa408200f6da05c44d78ce9233429f5833575be32abea9a1ae26907f596389792a58facf681f3514f06e179af626f3aaad0615b8d43cf79bd99f666ffaf85e06d92c7f81d5ef04839bce846658738cd1e7221f98d76eff350a41d1acc360c0ee2be0cbc4d22ff520feb0afd265ef28752ebfbddf68598de892cd71670301aa43bbed4387715a2381a65cb32c52c9648832c2ac9964198d35194742f5a366abbcd8a4eacf7a1d9351c2df1bac7e6814f036c991078e93a90a057eb85e5375d5629ca58e1439e9b2763f40a3bdb05eeacbd8fdb6a0e86b4664d6e9d2abdc68d188a364c0c385354e1d49538732693c7ab0afd384e9aa58cf42977f53e9193a1c2dee2f35bdde5388d0bf4b56635ad79b5c6a915b8344fab07e8899a11633c39d7f6fbd12429147038c9d309bcb4695834c18ad4ae7598d8213) (k 5 9 3 5 22 0xb56641ee5d983d69030db65c7f0a6ff66acce0fa1d3f6547f6636c9dafcc6a162cc66aed82fae94799354bfcd82febf19a70b01b17bed9a7f7823cd462b62168bf55e4d5180f94fbd073e17a1105f29f7322b3ab162d643754d9a13cdaeb4fbdd3d9bfdcf974166036894205cf7535d6a8c870261271a6930285f68b12598337e107715a4ce29dd305aa9bac60568ce0b2516e4a7cd69bcd83d09d8eda663a7e88d254c572a030e517c9a0b6eb851066b45d89c0a18ff4d6b3344082bf1fca5e72f5cc999d66c5698cf9c2d838d3a4f988d0add36dd8bd1781bc42150199395953a426ace869b70a02c46c00da3fb902942d168731fe8ad1ffc836684d798ad3e0518fab3dabc8a86ff93a28a55e714231562ea40eea9f1d3f407b5cc5063b1e9ad51c0c59a534c9a56ff034e57ce80b3e7c27a6234298167b7abd3f44e14c52a4c3bcd68d9c48eb5935798a3924cbe13ab41a2f563302de6d1c6b15bd9f1b656b81c16a36ce340b4f6db75650e562b8a49bf0b14ed9ab132800774eab74dd7066bb683242a81f3b5b37877aaead59dc0a6e5dad14c1de140e83f4e9e54d1ae5f8d468d62a693279ce9d24e81df0b818b3d583f24b3a15ce934e1bbed0a09dc698566058771275684f062932f45adb802db61f3da4cd4eb796db0fe00188faf11aa91da4dfdaabcf6d8e6bb671421083360e7c862b1def5e7cb1e8f311a8f09c6a9f6af24590f4b5f9c0c69080372c26ed3f7b1ea0e0e2cd4b)) (s 86 (s 137 (k 5 9 3 5 17 0x2e6485b686c300984f0c7cb62a1bf092c09f0dd2ec4860324602b25ae028cbcf096853832f3cca7c5d583d962e41bd602159f00b227a1d13be4ebc251f58e109caff058cf14cbc9f1cd86906d640b5b3d8b85fd5c341f2486c1497e306482f8093437257e50acc785f951d5d25590c4ad8609578605ebb41521162481be52b91e0431f53e6c750dee6958d601de3fa803a01dd0d9d30b09fa4c989e96cf565e7b9997c5b05c967b60b8685e09bdcc44a78facb9218c0b1661352973833e330562f6e61278e344f7fff53a293302ce36d7ea22567c664d35dbdcf9aa5c59d7f688959f0c33119a4db0dcb84e787362fa4e1345c0c05e48c48608ca82ccf885a3042c9e5476c9692a7e7faf1ecf1acf6c13735267346fcda937f8359536e18d26d9e936cfc26db56b16e953c11857234f6f974b4a9e10ce0352ac3f59afbfeb0584c4605cd72a33f2a38f29ad48b78065ef305b1ff287fcf8ccbb8e4bf4be7eb950cbe660b92e53a919dab05b9971aed9e33ff5b270598c0b048b2ca08cee361be9417cce98c5baadc1cd7cb4a82deb3b85ca905c17e1cedd4d9793810465e76ab392d686bf4db7d28611093a1e3f50705c11344f8f3224a182a96ee44c1f19f369b65fc27d769bbcaca1fcbc218ed58bb3306e3714a0e4713799210fe34b1482d245777b906443ae26f33189588c0be5be40429e0f983853c42afb74a15ecfa4a0f7984d9487e5a5e74b83f060560b9cd998776cfc6784ac47426bc5a8713fa727527b9f6789231381684ccb) (s 89 (k 5 5 4 5 9 0x12270481f35a8d22653686924889334326059d75971bcd32e241381eacc19b3ab) (s 145 (k 5 8 2 5 15 0xaf80db2402e96f0faf61a5354988308a8dff2670ad86c993c6bc6e37b909c6497037c61f88460a70cbd9f5897f93905837f93965c91586302c59d4d0216e2a4a37a53c1d5b56bb65447cb5bf8afb5cb004734c069f119bed454a783af21bd9da52660f9856437995bfd4dd706f6cff22dcf9b599e0699736e736cf1662302e6b95b3ca689da8f98b156fd1b2b3c0f9f8c669b780279accb5cf77a1ac5dca0998849f374b9f449601371b23bb82a574ca570674358e3475a676b74f82662a0b45b4b56993565d3a1a8ceab31b300bb1e99733c57ca45c246a0743) (s 133 (k 5 8 2 5 13 0x524a7c749935264b50020574c9519c168984c9acd21b34e160758b3048baed16665f19e615aad06ee3e1c24a05c4ed4dc2270345b89cc01749c9ac2abc6525197ce440d42c6b8da8b35f09d2ad62725a07d0a48570350b3267c9af8b04192acdfa579fa4c7441bd144e2dc5224f8689d3f0a064932fa1dbaec482c0b15b6fc57b60a4460535a53878e8724e3749bd5cc41e8302c161b8b4cbc918b88c298a549cd783) (k 5 9 3 5 15 0x2f685fc4f9318176a14814de8a6590f6b3e44d528b35a3364e538e4904cbba7099bd19a93dda17f2917029ae2dd3830a67ccf6cdee90a0166ced5c2adb6feb14c89b527f5fe22e03e774d898af1e14e872b37a27ce8a0599ed4bb529a931cd67cdd215ceb8fe044cf6a8d6666bc79a83c13ee238784c56a3787258ac9517b4cd005d73bdd375d1815997c00598e8705da719bc48a4c43173a2e58bc16150d72a5c55269d0a990d82924d623027592a24d3ef0455c2bf536740e845c30cb321b037c617321d3d525e3d79dde0bde66c9208c0b54fa55805b0b9a69b864492eb36bf81ac4d1bd0d15f262614c7fb6bab36bfba78d32e2425d93719a7189a3374d966a43ec839d21a6c4af4bc5cd374d9ff36d76858362614c478ac5d1ba4d0a725b242b9d0188e502bf0e942bf16e9b1ef0d13e694d49c0ee6e6d25fe502b959bcd3f5a53bda243a69c21a078a9979117f946680b80b943fd08b116582dc60af240b928017b0db64ff9a270bded02c450d0ab6de6d32f433e62dd048acffe5feee6d5e61b02774ed6cf3e05ee9b3ce9fac9e44e348bf98a4c8f9c920685e04cd6c87c4a774ef685e74a8eaf12989119a93468f0a804e15c0d261d314d002f0b1c1e1c9629024908bf5b2e4c0ad5b7f929ead3a605dd31fecb2b399f9af085274d388ce0b318b3))))) (s 91 (k 5 8 3 5 15 0xedf07dc26b802f8b259176c9926f042fe26ae86a964944a33250a6b402cf98a569c7e4dbb85a560130a538bc3ba6c4c16b6da6ea52ce4829d0dcb17ee667bcc9e6c074bf7728004de889fe60e67bd66584d67ccf6e9e447281e7da5cb4b95142b328afeb41a2dfc5bfde3f461b33b0d23fdfebbe0456f59ed8aa6e616ba1c2e96e6ab0c494dc422428c8c7c47cc0b82ce6810102e6f0db4c4c81e637ae469926f24f8cd669a80b1486d3381737b0cf9e66c72a972a9eb58d6f36eff1e0df3ccf84059138d33c136f3da443cc3699c09b80a30c26c0e8695acd62f0c9be56864356f32d5939325612d1cc95975a928e3324628fca44dc68f8126291230d49b25e150d15eb067b9f26b61da50037f3dd2443390d1185ec302f2b) (s 96 (k 5 8 2 5 15 0x357298f091564dd6a3f2eaf92447c02e92e79113b9ed7eea3f3ed29dc96badda3e6c302e6b55a6951b515f660110c9b24475f2981f1dd6ed2ad03a8c8b1ae66bf7dbd411f34db668858d16c8f3278f10cde28a78f29930b6736cb4a23e2934c46c3ecf15552966e3c005306178be1ab5e552bdad86fb65429a77daf2c0b166b923c42d076a083f0423978f9f35b246f471da7e7039a85f275a02ab02c59a972b253437a302694f75ee47ba9f6ae8a847b0e17d2c3319373867062536b00058aa052e8659e3f68578f2c81e84fab75a037b981eac3e7793a1135059eef2c53f150dab) (s 136 (k 5 8 3 5 17 0xb5b6b646a925b1caaf68990fdfcb5585f794e64c42f96af0bcd3b5c8cd277c891b841ef9374c98ad5615833f2cd6d87c4fc9baaa42ec1a5081835f8cd698dfbf3bd52536ba48276b7a18dcbd16ad34f31fd615bade1d7aa4cb85fe32b1db604ff416685d4d3e11714a132f220def5c8d861b512615316f1b78651139583ca943121ad724c8a52874fa0cec96d56dccac56127593169a67932c3aeeb574bead0bb4da68733cbb4c5799b67910cbf9136deb06629cbfa86f121902d1be87234238cb265fcf1238a61916406d37b1ee529905967eae9c2fc21d98f822446576364e51822e2346f223d60932f3265ccb2fa1c8d460be780e5cbf9538e58b088280aa70620e07881de869bad93d8abc66a724e33419f9605ce540d78e20ccd884d4b) (k 5 9 4 5 16 0x854a428569ce21ed74913cb951270b978cdcbdf985eab7ca9b8531ad6b25ab5b944e33b1b642b8f3e2d12d56729a34d43cfc66a29439ad4afe309a743a7e62cf73c780d7a20d8af9585644dc6d9d2e514b8bbf4bab226f4290a2d2cf8ef399ae3c5af9c3ac59c4d0db14de85b90d7af23ae6b61ba6055ea7ee46bb4b738cb86e6132da65e495443478a741b73fa7cb58d6f91a22210cbb8f15b9bd643648a79a66f31ae46ce57fb8b305a1ad72b1dea96f9521b34c9b38c06c051828afe871b54f6e256f5c57a52bb9d50276dd7ac69de4cbcb1ef1ae5528a922858f5cfca348b35da95ed7b96ef1415a89ae53e34efb202fc0c9b7089f97cadc462b4a064491a84cf8b7893a5222104b8d00d7a9ae37f8e32b5f28f904db5ef4afc6d92519304825683fbb1d404f28fec53694d7ea4566369f6e44cdafcb02c768d006bed93913b481454d61588d7cd30680405b05cd6b59a9a8b1f9c1fd2e52372bea26113b499213f0e31db29cae0364b9f239ad67b5eb05a2c1e6a7a8f73237ab0209a6dc134ff26756f58a4dbe54d713628ef21b35ca52b16635a663ba883a90b729a3ddb6ad604a354bcae556f09aa3f16b4cf4acf996d1ee1b46bbf1464348ba10b265e4835ad7e3ab1261363ba88391356d33464e4859717b78b4a0d684ead155aa3c67cdab11833))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x20011800000000000000000000000000, 0x200000000000000000020020202e220200200000000000000000000) :=
  (s 97 (k 5 9 4 5 17 0x52ef756264c67933e559ef9b94c4f59c270f2ad1a8da9aa404646351b15f8656a354946e56a3787996a118335c99c8f072b5ca96090488d73fdc1264ef6ede3cc818c0bc2c103e53b7b8df1852d65655c0d21a542bf8e0cd93f96c38499f47e156f1d569564392d3254a344e04d16b7e14e1d176582fd3a50f11fe4abd5bcf00759033c817a3db9c5344f0481e32bf69b6ff685b26968336b31c24040dc9daac5f5bbd1e17ab9de53c781e479a42de89971a3a2e12e083d0ca38ea0794d703788c19820414b6ef4c2e52f9cae986b486a58168ab51a67f2ef34ffcef7921c63a2d46c57a3ef20ce12030bd19d66a77f1ee0d71519ed033a9a378247d0a58cda48f38b551181785b2aaced11233adadf275e32aef9c93d5befdb47f5d7621d709d640d2cd64f1cbee7565ee44f2e4a91f55865cdac96d9f576bdca28d71343b10c4b01ad52457b49467a4b23adf3a5c4dc074ecbf8cab4cfe519be6d30de9902ceb24bd6979c815739f3901a15f39700bf211833acede4cb3f11f2e3f263a2dd25e781d7a443850678e4ba4b9e048dce88eb971c4c335bb5c29e3a2e69d4ef15b03dcf243a1b0c61924c825ed61b5d4997ce1249219d6e32cede2403b5ee770a1e71263fa25a43dac0017859f33c99e4f22bcc9094c63b649cf458cd465a856023204a3c4b8609087c324dad8c5363db273b4c4958e14fbe51532afc7193e6e446c91275cad93d59563b76f01a30b1ad069dfc4d5bc3669d9e27a9a54ec6c9b077c0d23ed48cabeda47955cdb3d968b62aacc4785b6db055e4f986e004745b0d8b) (s 69 (s 96 (k 5 8 3 5 16 0x1c9d0670dbd7a9346ef419b94beebf32e4a912f6b0d7e65cead4982b9eca1cce553ed21c0ec77c933f7346f4b63f4dba7527d7987548854abce06f4d39daff7c0c67814217c8678027e4c53207901caf0026d6c4eebd969b486d1c369d186f24ebdac6681654c4ee9a8de4f57038e4b486f4cf9e39dd16e23bf12c51d46e63ce69cd72a3699f640f2a219d345a9351b98fb89df1247c919f6b366aaa1c137ddaa1f9b5d0f13c70da058d60ed3a0c61b74fa959da2d14eac3251992da3de9d338447a8dc39b0dea2300783d1c16a94ee33de3a2dc388c39a8dda6c6db27a67b4dacf387f5e14cc062573403a91f68f4e68cec10c66d9fcb7b88dd39a9614f06d5f0b4298777cc9ccf02831cf6fa4c3709d760a9470d902f053daf2b) (s 131 (k 5 8 3 5 15 0x1e6cf839f089169ed0a6c5e084669b3b17b3e14a684670ed7d22571502ba68c82cc3bf42a49826e933c8fa9446633b8a68b6dbe43db177d19de0da8db13118530e619db1fe908e07c015b0ce4a123f674357c365b3eebb1715a51856e970588fc7ab01168109fd2fb519853468b499873a4c5734a3795d0bdccf0a7234e7e582a371562fd495c9ba8cd1c16cbc78074f16c678f024bf2dc62b75be04e06db3bad8a7d4e0f07ce0b58bc11f03bf82677358bc305b168ee992d4e4cdc2f8ced185375ba77a6c38499e01ed810cc887305a71ca731ace6c02acf29dec8f8618bd25398a4bf0e68ce90588ce69adb1d9ad9e7c6279dd0ef630e8348705a0deae99ba70798c0bbeeb2cb3653a31785650e70588d1793279974c02f867913b28f1944be1a9603) (s 126 (k 5 8 2 5 16 0x18caa9fe8398522d30ff80ef1413b1e990ee94db68772609ecfabc72c86735f20b53b933423315b74d89d3f7c6a80e70598d9607eb53367acdb3f2778d2cc8602bcad868b270a0e6b3341be76a9039fd391f307cbd2fd0174be372b2ebba34041df532464fadc8c615aaa91677a8634e62b60f7239a23ab4502f460b35feacf15ba34e40c0639d593f1685fa00b82d527ccf6d6fd8baa594eb82cc7a9d3cc817be608c795e2d2e6b70618c4f56e9ee592d02faba4b287733c0908047385a1491d9f03c1dac0b3b8d06117fa88754eb428b99cd93ca9e734f8d18702fd7e6a9717e853b2d390362019d3) (s 86 (k 5 9 3 5 15 0x5aa92e7e15ecf62054845d5ca93472592dfa026e358bb29d71c1005cd76d36705a8d7107c9ea4a19afac1319aa4f173fe6fcde395ef5294d49c172dcbca5e091b852bf7e9f4c13afef1f0293aa615fa60b90d527433e76926e9c1563fab96c3592233da77a93a7dc3966ca14ba56ec92e7f0d2f32eb707358205f5753408c786d3bc96fd67cf327dd3935a64cb866d32e6405ae48bcc81355b59f2fc6e0cf9dd3bc9f76562ec8969a58e5c00c59a626e07c9b784423e68cc86eb33380099178db6cab587885fe59f3ba6a4edbb67325c91197060192c334d9726017d475a8dea22c9a8c62496c922753b27d6337a999ba661f99ac563b4ec9f69d22d89c11469358f35c1663c4e6e9f348dec76bb693b5d274f61b35e0cf9dcd93d93137390b99b87318cd52775fd48a8317939664f6462f7fb05b219e0b64e1a930a765c0df6ef02bfa6092543f4f57599389f122702ccf3240c87b5bf21ed97046336426c53a5312a79aaac28e29696cb33c0363268723daff2a5cc28de105fe6084b44755e9779b168be7ea64f1c8a30ed7e6d295fee9ea549b13a4d7ee870c8688acee031817659eda4d9781b6b0e6b0af2b) (k 5 9 3 5 16 0x126dd7b3d89d3e15406c971856936ebd9fa37cc9ce85ccb25de544b8f006a3f545a9cc96a8ce130f9fcd3bee6e5f75fa815c0b2f46ad14e56c5b0cb32dd4848934cfa04e8a57fd054d8629262a729b02afe5a2773c387aa1b261b7a986d3bfe8c6c93a6f984dd34619f47058167b6affa0972007e5abc86df7372fea056a9d1d9fb962fcb8c81f7265e5967b1796a335dbe26edea38793519a3f572804371c29d12d32693409d9eeb58b99c530ccad8b64b24c9a2953e5c0d6788f36e968946e17ed10cf9b0e4789e103478738e4bbdadb3ce990e6690b3d880ea3cda17932cedb58bdd7ca0be018d14ef91a29f762ead326762f75ecfd1b0d0b92f32a342ff1a7df0774f95cf321f7ccf2d46799ba7c35279903cf905e65f30583caf12e09685ea3cb92d46a72332a25ec6b7ded03c49e3c190dc6ee52562b09a64ce9971c77b40bcb11833))))) (s 85 (s 126 (k 5 8 2 4 13 0x4cc27af11a66c497eba7c244795fcd83fd2e7c959c876137cfab499a3978c06a36cfc9f1e0c15459c499205e361d9351be365867fad76c8ef38006970419a6a55e4acfc4fafd74b72d199f345bdfe9e6b59409e5316ebcc45afed9ed76d9c192ce144b4bfaf722579524b3add2346724d925c49bd4c5e931b0e9387f4a2dfad8643509ce927df286f6dae348e1cc0bd03965466e34388dc8ea4ed62690fee711c9bd93acd9fa41ce0b0a1ed0e41f95b0ceb) (k 5 9 2 5 16 0x1098efa7a8dcb17097aedb487e14d39be576e530f72344780ceb4c9f794f9e04dd243cfc0a5e572a4d823e79435e67328ccfbfa97139fa727fb9927c4758166b5ceeb4b9b2cb18fb3e0e5277f977b46b11833d59007a5559671424326a645801971c78b54414b1c9f3ceeb4eb1c90ff27ea9fe186f06b2a7346641d4e470eb91fe518cb67b17e93ac4ef963e4682a76361b2a771dbabd22643431f63d45a043bb2ceb9392f58eca6c96e54ec7e5f64cbc278793d65f2016382ec7b6527424e605c97036ce250360fdda14ecb5074f59af06a97b1fc8dd307e56eb97aa4e9d5e0ba4c2b0c8593351deb1c822b1c688895d289f27b0525853b1f652f7190ed8b45cc9d2c71f345e4dff4574363bba7db4c10eecbe5acfd92c7e2b914876c5a568b993a5d73e643db1d24d498e6f2c79d3a98e47fe3ba4fb4bcb1ee93a7bcea7334869d3b3cf974ec7795c2d97ac90ec2994d71a04e1ac5e0db3c7077e94ea976fd6c374e335da00e8fb40597025d321b804cea4e481718d74f47059d6a9cce33ac90d1f2dca13b5392a6cf034eb6192dd2da52efb4c635ea4ce05a2ee4285452735de70994a5c899f33daeae396f3745b5be271998ecfae5c4c1aed4bef3b458c644d76e8e49e648b9025ed0d2a7c9e267423d4d9f9275c967b58ba4d82cc79ddb3829d7a362d19873)) (s 65 (k 5 9 3 4 17 0x18b27e16ed22e9931239c8994d02e68ef3dac555d16e77c5c5afdb1f2422695a2d84f902e97b2617347ce07e93e1d33650dac336982cefc78b0febd46f1e74e81f3c5c9a359130ff262c99ccd525afec7bd5aedc3cabafa1445349648a94992d1705b268f0600744f2a61600b0b9267586676d1e5370f9e7b4149277ced2e70127951a7af1bd56de54f12f8785d281d76c938745b17a31551ba303970a6de468470d86ca072e2e7886f89a0046c3b5a7b52986ca033a4002e476b48ff4ab55e654baa02b355867c9e4ab30c81384339a6ab58fe0478dedb4831c46b952ef6b5637de39f28a090911b540df9d4d34a960389ac7aa95a4d93cdb85e99dcc8605e16b980c3769df0781714b4ca58b46c257b805c8e4b49a69c3d840e76b17eef134800a292b1d9b34dbe13264bdc9649c0c8814d0b06369f2060587d26cba111d880749b2e856798655a73) (s 73 (s 96 (k 5 8 3 4 13 0xad504cb9b9de9847cadac36c771221b04c16e36ed5e6aa4de39986c5707a239db3544200bb1e93a50119e18cd1ad80a8ac1315603b61bc7330d8ab0d163d26334e964d8b5561ba5c6b65d2ebcb1c0d0ef872606db19f3850ee19c1faf7d1c93be72a07c0d4bd56c0c39aed83a1fb58cd05b2301ec82ae8a0832a4f4725f36f5ea5a765e1de54bd52b1ac1d3b0d8b4674a8b4930c30fa1635c7729a8dcd203d19a5f99e727f7982e56f76ab4332346fc5e63b6af30d8ad657e5568cc0b19afb44f14fe809863dd8e65056ab41ac37db242ac14ae0a58d7549790904b971911827b9c9186e9412e7d1724808cc0b21a7381afc75b935f9b58d6eb6e8378cd7e78c1202c56d4d1035c21dc4b863fd85bd4cc32f762e1982c0bd182edea9d1b0ceb) (k 5 9 4 5 17 0x32195acd418474db1cc5444d75fda2c398674bdeee9b7bb077a3954ab3e27c61995527a304c9e8810ef45c4c121df458f068cd558fe5894659076b240b4bb8d9103a0c3f2b1f136b040f34f9ef7b647546643019d3350efc5c94662b418479a93ba60e85f268b1abe62ba5f928cc3b932c7833e679b3e1c321946633772073a764cf9c160a25da8f3a3da3c8d5f704124f0c68866a471ab1f1039e0e94cb8b15b6b487e1de8f21d85cf9c8874f69d7e6877be7a301a2d7e028edfa9165a8b54aec6cbe31215bea4ce174745b0d8b20e8772ab4c9fe59a68f150e6190e2f7d248c0fa36583c3beedb2fe7d0559d315b08147715ab545950d7b9101de6bc1a54a344e003994d0e155add268c91d8d1e0d2681e8c13864061df322248ab6bf9b44eb634da8c91e8d867594d74a8839874d9aadb3d429321eaad467e189a16eb034782efc4a9420629b0fa6db610e36d73f229f969b748cbf58ed9a6cafc6114d326190b018e74172fcfe230e81ec3bda0fb984380ec10b0610e8b25aa9467274263a92845bd36cb93f974a0c21c96a964a1ee9918ef73bcd18f94f8669564d765ea46684c715100362d52c755a233584c72d7714f074aa9b3d074666435d19e90ee8fedb3cfac06a942aa6190c39de5cfb503b1363c56b0c1faa972b59db22100d16b0c8655a73)) (k 5 9 4 5 16 0xe49f77cb1fc3162a9cf40cd33d170debd8e341943f4be8fd7c664ca74d8be4ab74ccd19643dd250cf9c274cc99e8887643d3e7793ef63b3bd89dd3b4ab73ae79a3c88e37cb3b8918bb53e6e7f577963f79e64880b7d68b05d07452e4f7331f2559a73b5daa3c24b9d5badc05df88e99f362743513d79d34ee4bcc17b9a7709ba7ebc95818ca6950e9b17ea8963973abb5a194d29a47e1cd1d33e6a4d19bab1f26d97d21f3cc8ad619d6eb51488a9b2ec7a70af68a444a6c32e0edc1f576b6a8cf48aa44638778a1d74335608b7cbcca374e7a351a77890770671fd9c19d3b4fab108877dd328ea773e39ea3489e73c4b8d48a778165580e9b0db2ee919bc405b51d743f546e4351ba73d1e170582e2d639d03982dd30bbfee95674861992b1b1ce8fb69869e2c1f2acf8f086fcc2db6e0dea0b3bd06832f355e1e8b707e45cc4e1fea0cdf9fa837f191056c533bb0de816f73afb4ed7234e73b733f4d069d7904b74cd28cdcb44a304a18ac1ac9489f8a9a270592ea68133ba370e71361b89516c362d2b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x11802000000000000000000000000, 0x200000000000000000020022202e220200200000000000000000000) :=
  (s 123 (k 5 9 3 5 16 0x3cd6e3de7c24a93d553c5fae85e73e3d5a35ad46469a57d47b6a98b5f9d5e672b09be441333561ba2c9585ee9bce8c5509d92b38c91c699eddcb8ccb118ed11e78c9912ab36e4abbd77342f9a10dc78a1477fd797a98c80c13b4e3cfcae86d532b1401d3bcab76532d48ebc514b0c68689588d542ff037e962be9b3c97a17f52577ff6191763948a58bbd65b493e45a2c27cacb11e9193cdda638d39c90d11b1d73e59cd0a61c1c67b58fe5b5d531da334efaa70dfa6fa990890615996572392c66803ee5b773b5916090760a6b8cd1e6459de83768f9b0ce6c4d7e2b313c0d6ef2403b0d791275267a08b71ced00ea85c6897916aa2352d94c16d4af66ede35dbb92d8270eaba51f3c575427d5b578583a9a2edc42fa4f5d7f47fe17932736bbb2e61487ce49c6983ee03e5ab7a65ab7539be30ad2de6bd78992c52a588f9ba7bd1f75201d5339b03648b7b0007cc2118a6bba34e6b4beae52b789e8d8f3d87cf9972730b157396b09b3c21857f96e5ad973260309a137c10c2680f07959568b5010e247b28783cd64e95daec930dc038d31a04beac36e55973484c128f53f38602a1c9825b9ce691e6b8b55d1e9b08301f0dd5b6e8de6a1305cee15f8b1a6ead7a25aac70a0cb3c687dcb855f8ce6cf30f9926f0783c069d59176bd2641f236a99f311a004689311a23f2f095b0e8b) (s 131 (k 5 9 4 5 18 0x10943e96a92c74f172a582e7f29232ec9834c8efcaf2656b9bdceec71b38c9e54aeb05b5bf33e2890060ccbaa60a27f37d2ee95bcf3e333c880983cafc6d2b51b3a6ef7e9b20299969961642aea99d67939a24c13cdb6d9300222e1626d9ea8ab04ed9dabf3a665706b5a12578612ce1b629b8cd20cd46f1c8fa6312ccbcc99ee7552ad84af90966cf944baa956735ab2561bcd71a04d6f44419a933f0c2cb35b3d0b92b0d0e3b6c9878266c4c36b570f3287324a9ad12619e948922fb38302ceb82cf224ebe462d7fc67f73d554278afde73cdb44c5f15fb4cd32c963f35a8db13c1b96eb15ec83bf74e52548dd40f2a29aa7cd7d59d724f8692be749f640f613564e0b26f8bb5dd30785099e3f6eb86db2f4982db3d881b60b0a1d754e120525358bd6202d61814d5aeed7ad3749d1099c1eaa57890d5ab4cb0e13e79ad5598000baa68325eed02ba6499b4d13e66f8c2b82d05a0313c2bed08e85a3355ec99f0cf1b03cb534d52c4b07ce059e5a6f8cf22580d06e59f3248921419e344b539e134c1242b9d71754d3257e567cd068936647d5c79170b55cebc71e25d32e7c171ed59970a579e44b35ceef4d58a785a3e1baa4931d3ece63dd3273ebfe14d099ade6d763bd43c8e7424cd2f435affd3ece64973f28f9853e2d4b29a253b78f2db23b024e144b996958d3) (s 133 (k 5 8 3 5 14 0x553bc269de3429babc2eb3e624c53a4744b469b56434ef92e349af9361fa7df434f49de2a7cdabc5cccd795d32ebdcefd53e6d588c19a65c7250b65f0e0f6a1624e4b21aa47c1525a878d320a932e77a90d7a7e9df05a131580adcfbb8dabc2f16eac938da8a07c51c6f9c79a8d01b51d68ab59932da672db959737489eb57b4ce2341843f18a5862b00064a6772cf9821342b61a5b6d980d4ba5749f70ac96c1f2402d336701e0cab) (s 137 (k 5 8 2 5 14 0x11a37bdea344f70658acde658a6781046f1eb4146535a162305c9e85e75e640f33ecb821a497ab05d122374837ccf9a65d2f931ba609896836670b64b9f014ef41178823814d7858af54690edcfbdfeac16bb6cfea587df217f8c1e932db61f9af14bb7a8bcf4bca6e709f6e9b5ad48d46987476ed6038a52cf775f07cc86159d6c9c0991232c66c9cebc9a999a761fc0e47cef982a928ba65a6a100b8a12df38bf66bb909603f521e8d35c1a12d68b442bd27c4a17640aecbc4be4c196c90ae522bf45ce5935ac804d358a60c15fbe6c9b330705b4df3ad325a6f8ec369b4abba6d76c431836ca91500ecc30e59f341b24b884f9aa45c12fc52d57adb1ad729c610d826db5ed5741d4b0d9f37cd2a2633e6e5e2628079ed7af56e759ea96b3db3c2185634cab) (k 5 9 3 5 19 0x250541b117b9dea34afb2e96e0dbe6d3506e58a578d350709f057cd1d7058292e43efbb9e7941a305c0c96fb929d70495925e8d447d35769adcfcd863f39a6d758f3ce66b8960341b8d44b64a997306d41592d1ffdafec90925e8feb3d7380b319332aff257c9633466b86ae6b0be1ba42503d53e31241a24540b29b3593366643486b5ef50559b249735cb5ef4fce32d52dcc0de6bac13c188351aa96adebc6ccc15ef3292f668d77e59f6fd9a35f8b95718cd40fc12de6f081b7b8219b30b61db5af02a5b05fb8d7816d735fe59234e6984011a291aec44139c9da373a9f5aee47dc8da85c0a5b87893cd9209e1590744f01f882acd90ff2d923d30998cd664cdf1b566364a9655d53b504c037660d6f792b379ac10649196436dbbd0ac011ce688ccc7fb07dd616d58912b2c99e2b1cb2ce699f75927f3fcea366d82361908c19e6557680ea58124b7573ad3650ea58119992536f812f888b56b96eeb04e6b11b2de3264c0848d94b40a6bc2ff24bb7851477c7b5e9863c0a54b4429ef37cf35835ace6a3e7c18a75225e8dca12d33dacc6d9c252c07ca8dd005fe94380f942f42b3f111bdedaa41ad79b7f32c2af845e79b54bfca37406312fd419e8d8e033c63370b21956e59f3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x11800020000000000000000000000, 0x200000000000000000020022202e222200200000000000000000000) :=
  (s 133 (s 86 (k 5 8 2 5 16 0x23d5a319dcbbb024987fc60c86f02183769c0850dc1c17895a51b34c19b179a735c90749721bd6587c40ca57150a1b1878269e24afc4d172bc882732605aa9702b74b1712d79b2f700f0a2ef1340fc1d2d551afe2753771b08059564358f35b51b30681f878251ba2816c322625059d6a37d4c19399b97bad03c2b0629219564b95f8b148781ab927e9aff91fd2b9668808433a4cd7462b32ef4923e16e8550a4d361970ebd50ae7404c815e430de2e40c3fe0af70cf07d98db3486624e3453bcb88b6cbf173a78206987f0e830ad8b) (k 5 9 4 5 17 0x36782f764b55dfc06984df54eebddf6a52336acb2e043d724dd57ba304ba039ae311a2362ca6a9ec91ac72f4c315029552c4b9cb2619a45c62dc7f964b0a2d8304d8f44ea0bf5cef74c9a14cb834c49c5309bc4fa6a8f7038d71b5f68571a64385a9cf583d8906c3149b21264d92a589719c42b0feab7524ae145bd133c668985634c16b0e66a95b7448d333e5310117314ad11fd32461e0ec9a6dc1b090025a33c4b17194e719120be2689cb98d309b83919562ac788d12709d3c540bc4c532ad93dc1af24c1b05e8b08d262c72e391c978342f9cb8db854258a28871ad35604a91e3812ea356b5649a2cb243b5a25c9287218165cf15788112e72145b563f70a75a820ffae25c8167c7c405e0f1454fe087cb72f11c4ba82e61913c4875865ef0220d4e2053902adb8b584d2bcb29921893c1fa98ac905bd19ce433acc556f466bcf72b4aa237a6e094130cade24123acf324d4b1a60cc96f17e21afd9c1a75817d932e551c3c81df69b019850ef260f31ae96d9e5e24d721af6c7da1411e0caf41b59e29e6fc2e253571b6695bd2d9a652ad79e1fd2d45cc0ba48d7acbf32bc4e00094b21da81e5dcd89b546812e34120b3bc89d24c935c4d23cef62d86aa9dd36c11d645cb277c64864c063171b58bbf76adc60b489c28d52e36dafc6fe4d8a9ab12f0b)) (s 137 (k 5 9 3 5 17 0x11441d706f099be4ee585ba8170bc26cd6641ced5891913fc1d3f581f8d93d7fdc68138b89056632ac1719459a85f8ce2e1ddd3a9525a2acc84b667ea47d223a7f9eb0c7c37d489dccc0aedb25780c2c06c9ab26a3517781591129b33251a1df06ccf7699f87a2ed5b3add4ba215a8b3dd86002fd6e2902e67e945adfc9c5ff0415e0cab4da5dc0f226d3415982702e57582f8ab14e935b8be01a6dadd070ade3330665d9683b5b5fc2613a4f1f5a4cad777fa076b6bf5e25727154aa2e3254652799ae5b333571b661257ba3effb23782f7a2ec903de7ab3341df399ad936e0445d46c14926bc2fd419ced5e01e19126a360a4935e24cb120e743528559174ab95e17d46e88dff5a267b817404361b8d01856758edc3af10e0e161f98e5d67521351be270f15ff128cc3baf3728662465234afa6af7156e410439749c1ba4c670779286e25233a7237d7069d311877f591a5783982f9419ab8e47258ff4c3b7df43f8c1a35fd2bd64c7f61d89d243b9704bc1d32ac2b62e93001237a813e325ba42f40e90be7217a0e2b72319ae0c19b662bfa833a2f1a2f81f2f342baa6f9b2ea71281faa1d2bbaa054a9c493243b206781c6c51cb0acc6558d3) (k 5 9 5 5 16 0x94f203b664f599048315a823323053ca95aed4924d1579a7771a57c170344c6d5503e1855a224f069b448e3f5b22bda93be288926a5fa95f07fa4183c285592a969ccd9e2a778275a15f460dd64e9dc3691dd629c1674ccb3cb87da33a4e934ab32cf26cc0789b1ee73c15ff06bffa5d3980d6eabff8339acd53f119f82470399b9df0124b9c9cc634e8bcda33f564648b06ea1dd4bd38713d177344ea5eb45e8f79ae61bbf30f23579d1e0aa59d38ca6d8c912b3d188d11b97aa68852763b4991e9198f143b9509d959365cc657a978a2722c2b62c56a77253ae6f25a0dd98f592dc3c668d016b1c19847598c968aa70e819b321277a703988c0f11a7433b301bbd7235d6c8d984a9c151a68b24c0b92c8982de3facde24338139db45a768d74b556280ddc133e1acd123d017249b38789d0cb2501af305a4ded7b22c7e0abcd89f2519f734e66b48febde924cdf6d17a7d33748bcc56e125726675c175fdbee8c6daf43acee9dc28d3749bad8bd92f5c8d79e2df785b9de6f4e754e49f663227cd7296da05996fb796460a6486740cc4986d44995314f2e48d4634e8bd51a48dd1c17e2769bd60445c612e53f16053c082329ae9d2fb45efcae58534a3a9ad2024c09eae339bc7e1d808e4699a2cfdf1938d375a65b8123a06745e2937b9a15837351aea714b0fd5c72392d36c4d70a44cc10254d10a5c8cb37ded5486f1af0cc1853c2c96a372bd1b60874e02b32755ee13519d24eb042b9201305cf86e24654587362d2b)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x11800000000000000000000000000, 0x200000000000000000020022202e222220200000000000000000000) :=
  (s 137 (s 85 (s 99 (k 5 8 2 4 15 0x155d235a84cce47f5908f1cf26a336f3ae46ba7cf7489605ba907dc86bfacd54f5520fb90d6a331937646d8c2714b78889a07fadb3892d60c7334c5706733d2dd6c72c738799adee9daecb09a87bae269d6eb55b781056269df63d92625833c4f901bbe514f9996d6eae9c2f6d96b20ebd73cfc58feb9dbd579ee6fb63bade243fb26eade25d374fb2e6764c2689267eb3a3190c268af487f47417da8fed7d58c2fa15e176b5beb363f41085321d9351956999c9dfe58aa8f52f9d263de9b9a6580160911a958df24374b2ae4b) (s 69 (k 5 9 4 5 17 0x6a9f782f3f01ad94f97991260f13ef6912f65e3bdfa98b84d9f35a16235da228093944f0a93307ccd516870583c749b93908cff533cc60581314cf43b2d72ddc6b1b5dc102b73a846c5a8d3ef3c59b13419c5352a0fb9929359a23f498fcb61a62f22762f5214b2f073587320ea124d51d2f73eb9cda6f4bf3bcfb6c9ed36951335fbc55462bfadfe9416f3701701f2ccfeda99eee8433fea62ef16f7742aa6c5e26bba64c09fa58ef5c2686a354bb2e4b3dae9c1d34b2eeb85cb0bae5f5ea46361728f82987e69d50736e5e6c35e77a90f6273cebfb67a859ebdc56a11d7e0c9eab1f8c1665d4814186475577bf1ac4f0bbf7871b9aed3207772319f3055da0421df1f538713053b503e17c665a64c9a9596036ca4db6f6183988f14a241c02cb9f6d3e6a457f058e4c3b1dfea0bd2e13e067a14afdaadfade7e345ff046352b2fd28b65dd6f3796c8d1bdaf7edae5b17a90a59735e0cab4575a4d1239a2957d7a58ad2bde93257bd00fc9479963f02ae447202bad49b2c755b05fcb9afb22575db3a657854fcaebb67f2d2feb84b88e1e58fe5f5dd73963f0518ad3ef3c04c79735c160f1fc3ae17707e0c11e664b33c0b025643be4d6cc1605f82af17b5463f87af53603707f76b0a50dd54b15b399e6b358bd7ef2f04d765b33) (k 5 9 4 5 16 0x7e6e8af1093689c0d3c9959eff2943f98998ff374f36ce2189e0cf26c15b79decf8f59b4d13db13152becf674d66a97122d9fcb3c99d87826b6c8205cd113e50ee75e143b916d67973cd4a9d4c605828a27122acf32afc6d9e2c1e535d8eecfbeb659e46bc5ed9f54338167972ca6c2877f2e6b82d86857da63f2f97697da6382096e1520d87ce9f90333502113d796c625358738554f8f1374b3df65b2f36d779bacf0ae3eec68912f19ba810d1d79a626e964e0d2ee9cb2ad19ba54bfacde6381a89c2dfdea348396e91a0259c39b1d14e98384edf6701957ea673a724c80844e4f130e60b5b31dd458fc21623d267cdf27402ea22e64a5999ad1363f4631088bb796b7754bee88add63b24e88c4d6eea96379bcb5bbaa127737f63b89a45b78aee4765c149789749ed7e67b46bf4c9623cb066c92381e67a281f67d0c63a25a97c95711c918027d444d93c9027d54048359a62bfd0aacd026c31502361f0e9cd61cd06993c5e5b9234c823da1ad26e177ef3e6837ef9e67b646a97ced6858ad66cf0261cd86db4b995675da7668c9b869b025e4f33e4067ab058cdd2ee7f04276952c339c6bf499791a9582a1fa5fe69d765b0d26dafef204e0819e96eff92a7635571f972584d44ade37d8e95130564d19e37cbde5cfd3f7fa6cb54a8f86a32cfeb696d99d61cf5345d16db772c86c3f4d97a1be9da326758cdb180cab85e207755f0e315a77a52e5c88783d43fc603e9a8414b3cf2e7fe6c817a824b3efb76186bb19e48fe3c1fe456d8e96cbb21cc88ebf2ef3276da55d2545252f22b3903ac14abf130e64b77bd510b6188d8b))) (k 5 7 4 4 11 0x192bcf3855bf29b9dc4f6134af9afe685910f265c8a86396389c163d8ea545a251abd1c2f74432ac4695fe4471208d6b44cd0658f8921b1318c5b2618c5e6bd09a023ac170bf47858b95d3fabd1416830e783)) (s 133 (s 85 (s 86 (k 5 8 3 4 14 0x1eb49c7cfb509cb7da55f2675319d6489d8c491254c7ddb75c28439ab3aad9c12a389986ec9ba8073d9235fcdb3b0eb24089c266b466794489c886b49ac7e04364a538f4963f164089c266bb4d9e4bf03ae9ea7d94ac8be852767d0a684bce162703cf773005f266b82ceb049e5166bb267b58e5c6a2a84cd685443ad958e25cab9335a33927cb6773d8f835cf21a2dd1d3f5cf9ad868970611344f57b4f512be4947ec88cf07f69c64d365338264675c27071311da79690ed2f71b8d42d8bace572109864a258694e1005c21ae54be9ff583f59acf9a2de6ff5d5effeb9527a7d64828d566b82dd3d5dca0fb4f73abd9029b1683) (k 5 9 3 5 15 0xf6c90f6dee21f92579a77408ddf2142771562ec76f4f1bad2eae89d275105d3b4ce50f74d3982dd1f9f7b4af7ea675a93c9aa4c6c9f8c44ba73620a6b99ca96e904c16047bc46b1113326f3549d264dabb4e96437094f92f04f082c0bcce01a0d4f026e507b29c9bbe599311b82398af91d25edced235ec1d79e05aed4be40d11c6b8282d8f0624c460cd72c7bd377b48882327e344ec7b0c869ad43917bad46b9acc9c22ef40922fc18b71e2917f5ac423f3ebbb8b67b23fa4c6f5c2d298c8b1ac148f638063c1472340023d221aa58bb1d32e5e0f80935c89792e6444d882c0b92f14cfd68e3353cc082dd858e6fc5388eeb98b5f656976e224c4a564c2990eb365c5768a061f3da84830dbf4937abc7008453379bf793086bcd6682a4e08c6091d8b61aa506fdf631260d972c08b9fe7e952c4d520a93bae1374f52e14c69aa7f27dd49851b2a5e0b72e93359d0d2d5bad1a79cb805e0ff2c7a53efe1cb49a04e43423348a81391d2c70580cab)) (s 73 (k 5 9 4 5 19 0x2b2c77573ee8a039859f735a4774a8c390343bb0d8b5cd3705c9f90eacea95cee3367b84b111373b5e62b44bc01ca68730b608ce49ae68f2a0e0907682d5e7b481bb420dc4c4ca6dcee49ae69bf141675865d4ef61865083803e5e51045820452f0b62f478a928a498f0ca1064eaa98f0e6c315ac7a0d6af0bf2458f15a24c06f47b4b855929292892ab470f065333e64a6cc86795513816161942f2c123cadced2b3b89095060352d39e64954769055180f884b173cafd5c2c73428f9222c95d6d1695d578d4d6a62f812a9fb3e32197364a9f426666cd14fe179a53ecd170f88ebd5ecc97b9db11293bc6d12ec4034db47a5530e832849cc320311838cd6aaa76af0b7db84b639eeb698c41181cab52c3279c7aba1603f0b58d385c224f1784e8b1eae8b3f1349b1689b5fba43b931d21dd6a0685e1f5cf2bf8ad81c8f26d1e796a23b089a8535873557e2d724c1689cf0cb9f8c0ee4c61d28779ad8bbe639e135e807763828ee043bcd37e4d6837ab92e9e8b2ce9d9579c8c0b3ac56c7795faff425d1204d864a61f063f389a01b6987d4689351a0ce8b15ec1dc988a4f56eb987d1204bad0b21a738518d34b1c61db0c4e97694c24cd546f8f7da9cc122762e1e1a24a6932c705dd516c912f2592481253980c2caba61fea00d3d8f73ba732ad13408e9c0663955aa2ad0818b58d3551cd1c1da03068e6e3914c184b62b8328f15ca4fb335fe8048e146b8151e54a92be46100f46492be88e8168aeb5add2493ef85fa5b5ba2b9019dd0c97ab9e64759951cdd1603053bec0161cd0783) (k 5 9 5 5 17 0x13c9527ac0c92bd33cd17939d39227b466c4f928dde883c5b5e87341a8cde844f147fa37f71b87b525d349aaac5c6f69593b3c81ec38187a22071199ad41ae5b32359ad58582dbae85871720ce49725c6044d558f8049c251bfabd32aec7617d15a0545a102dd1912e6d11123ff566c4d9549dcdd6e5364e44d2b9cc87dad7e16f4d79a731dad7d0c3dd6b17b1ec3a4d2b4611f93e372cd6d1f867924b929f0bcc8737a9ad543be17e4ab7ac7c3f744a16c5e1823618ad043bc930e1487f63d4dac4de9830dc492bc2c899f345a7789e9f07742a50674176e4d3bea92bc46fd0459254bc2ed6af24a8e06ba6ab3a0e7e5e663294e5f0c1c2e46b5552bf2d72736ebb96a5ed295e16e31210d23fc84027c565d325a8cd4bdaf907082cd1db45b566070234ad86c59a4495439e249be21581dfcbf9a778774c833e2eefa7de152b44f85cdd6bd375b6266a5280733aeb27797089b0c1b00c2e42d1ec371a2d63ce97374f26c2759e539b1324d11120f168e7b739a2d7e27372e2691ed7c2518ade12049a866fc119a585d62483414a664c899cd43b139c928ddf845e8cf295c810de2cef29a65d39817859cd3cb17618ed1fd0d9339b85e8ba1a43b72fb3e743a2539816eb5abc1c16795db058345b55fa58f092e6bb609123d8f52466894aeab1220aa5c0669ccc3b27423bd72b94562e0a4ee9e244e95a0deae69b2705e16a3348376cd1e0c2ac1ad74beb58ac60c21875a3af18d3))) (k 5 9 5 5 16 0x3946bf2badafd4f6e0d79a1a7ad8b75f5ac47252356496e69623456598af8326f59f321a93468dcdef227991a3a6dbed7adb7c25fedd26567b29ad7997addfad01a7acf9a2d9ae611302d7691d42edf065b50d796284d4553c6887141a7196a23e0dd2a0ebcb62cd4b9e47dcf6991900b2262391a34249c99c89aa76f0231dc290d7e449c253367c70e84dce9b988d8b9c88d3dbb589089f2ead6e6c46397116de61004f2d2690d558ee3e0c5c8e72f374932dcc55efe488f48c6c5e658f0563e7315b7394d776a3fc911b1604632260ce4b21aa48230d5251c5409ab6491ccb61a8be5e09acf9be44e07a2d9f259deb912e27cd24a933aeb3a4382333e644dd24348bb55b344b97a47dc927df94c998e5245f488a4bb4b03256684813b4b7792c46c5873c506125e973599a9e889bad82f826bf562f696e7cb39066631005aed824de44454af81eb702186c92e257e181abebc67ccd40893ace738cfc6b5ec4e49b33)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 121 (s 98 u0 (s 122 u1 (s 86 u2 u3))) (s 81 (s 125 u4 (s 129 u5 (s 141 u6 u7))) (s 141 (s 89 u8 (s 97 u9 (s 85 u10 u11))) (s 129 u12 (s 105 (s 131 u13 u14) (s 93 u15 (s 125 u16 (s 97 u17 (s 89 u18 u19)))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
