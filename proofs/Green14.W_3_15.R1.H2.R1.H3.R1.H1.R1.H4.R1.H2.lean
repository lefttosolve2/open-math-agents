import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2`

Proves hypothesis `H2` of `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x31000000000000000000000000000
private def initB : Nat := 0x200000000000000000000000000e020000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro r hp0 hp1 hp2 hp3 hp4 hnoRed hnoBlue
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
        i.val = 108 ∨ i.val = 112 ∨ i.val = 113 := by decide +kernel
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
      rw [hc_ofNat 113 (by decide)]
      exact hp4
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 112) ∨ i.val = 101 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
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
      exact dif_neg (by decide)


private def palCh0 : Nat := 0xb531a2a99d9b2d2a2526945ca34a5e62a1a5ae3527a066a42f8c983039aa3a3b862c7e6aa6994e3260909c50965a3f9e8f57692e558e85487a939f404d639533389a3658975461794b913c6b845f6442518182928d89525349754483464c787c803e5d4137877f77474373888a4f7b7d59458b3d
private def palNc0 : Nat := 0x1ea29d2731a9a19b302fa54aa4352666a3a03a393bae98622c9c5e8faa6a994ea67e2e5c3f32334d7a9548963c60854169385875409a3679868c9f9e6b5a8991847861936381503752496444828e9077469242885d7f7c573e978a8d4c54554373837d8051475f877b8b4b53594f453d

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
private theorem u0 : Impossible (0x310000c0000000000000000000000, 0x200000000000000000000000000e020000000000000000000000000) :=
  (s 94 (k 5 8 3 4 15 0x214c80366b9973128a592f0d72c5ccb86df3c169725a27789c8a2912bd552fc5c2b307e970971b8d2bd47d521d84262424af92e1b8d83c77a55e28a5e96e9061264b5238ce9ba506be56f621567923b1149a969952fc08986de38324f719d634f36fe64b349a4ebc4b9c699a5af4e1d71522e23ae4be182d42e8755a27a7286a962695b971b796c7cb5c767d25b875e099043ba45b91331af9ee534cf24c77b24069d60b536af79926ebf49acda6d28f803ae0874d89eae9117e536d7f7088b32f29ea7d3c5954ad5bcf8a4ca69160cf94bb9d049a9c743ceed524a7bba9d36be4783) (s 86 (k 5 8 3 5 14 0x4a4cb9a41ba8c3faa7022e5c619e1a928da2f23eb266b9738379499741aa3fae1327d1229c39e60ca81d4729ca193fbe572a808f519c8b30199141d38f12546194f062b17f0c86835c2a57992489cf5ca93c18967b41abe536bde86bf7e007226211fd3cafdcf9c5099c97395c8b79267793d784cc48199ad0391dc6c9e4cc4b52ece86c9ebc26e240cccb41b24f1badf88404a998ed26e41c7d28c33c38af4b649de69f19b4dd52e593712e1497e336c9af2481bb83cc101b92b8cd368b6c9ddc6ba27d99e51f295b62b29a698689bb8d12c19ad77b5c9b6b7734ed935aff3418a5acf8b5029326a926e2569f148971645c8d2b) (s 84 (k 5 7 3 5 13 0xdf5fbcf08e35274ca9133378334a79eac64cb4a20dd0c9bba8dee97ef47266a4c67e91629e6341bd8d2c4bc70af4da0ddc1375e76dd79b35c49aa508bcdd935e56c346f11b94ece32a776ea4f06ebc018e7ba5320cc08e951af34ceaaf715a65cca66a5ca64ba57c0d6e96442acd5caabaa549893060a501145d2f794825c54d3274372e13839aceb) (s 124 (k 5 9 3 5 18 0x17920b91ad76907e782926efce06b5745ab35a41f6a17392d494311b74834dac4c668d62efaa9cc06d706fbc97359a35d2e64cdf9d8d2acd42ee4ac3699e71ab91a6bc5eedbfff4d02753ee78b5cc6f79bc5ebbd8c46a8dd980d25c41fce5771bff9c9744dd588d5e79fc7576623549e0c768ed9ac76957c206fcdae357b9a2ed95e65cc92d9e045ca57855fd1337e6299aed5c46b576ac9636b116fea6ad399074bbc25526c9a6d4ff9fa5abb6db6df256b8df34b6fbcd6bc69a9e736cf17422ad066bcc99d8f5f84bf2ad69f22dd916b4af3b7ecd0309967f1350847b789c70424278bd5f8bbbe2973d66ece4b31b8cc3ee2d6ecc9db9734e3671579d3099a93cacd6b5761a37c0d621a6f129cec6973a26db473b35e4ba8169778a6ccc76d17227959ad2ef97b530704f2bb542533ec3f35dae97e71def3496ab66b9495f1420eb54960ccae46b645bc9e54a4b194d4aeb5f8b549f365a53529dcd3e7a5b66534121419c492d46a9322d79b6dcce7635ba4fcd541be978db1ace69c9795d63a938a5338543e2c8ecfc49ad41c6d367436cc9e129c3612ede6de6de6ea47991b95ce46d12c643ddb14534b777ff73d862669924509902228dcb11a64a1941b7abe5a1b6a9c1229e0ceb) (s 129 (k 5 9 4 5 14 0x1099a65acb589c535db1412ed4ef25df7235de4bb9a8d6fcddbb6dbcfe508432e78a25d8ba732660d772e0779c81ceb90e09d132bea778523cab70da2f4c5acf80a97919236973126ecc54950824d7337bf315a2b449bf26fac956b59f099ce68bdb209e5629aefb92e7b9b7e94618dcf2bbd27e6a132e6fcddb86d8bf9bcd23265aad20ebb08b4a19310499ed0dae335b7dcc32df993311b79a2e43826bcf5589941b729f98d734acdfae89d4daaefcf6300db3dc994cfb2fde5370343ba112ba88ad7988deca7371b6385a95cf91586d5bdf24332cabcdb55ca96bd9754f327131ae7b7eab309335aa7b81aebcba6b926eb9b8fd50b9cd3355115cd67586d0e1a7cadb6cb68ec4127aa7ca3c6589871a9cede6f650926e5c4a6b5474507aad7c1189af31aedd781a5c2064c4680d4150ef79b9370db472e19300a16b54f9dc1f3cae920def3043a70b41beabb3a18ff79b9d73ced3f3fe4c9d7381a7421dbf7cf05c2bb742744d53b4aeff9bad14219a48f042a073211e0aa9cf3e486d0e0d7e4d5533aa64cc14a2f0d6c77d65338ae150be5ed970435cc13b05cdc6b9f166b15fa8ac19344a28ceb92d969d02d12f04a1b122bded2af036925cdd99d1566aa9aaf6e2378be192d9f99d0dbae45c96236e9c435ba7116be562f5599783) (k 5 9 3 5 18 0x4e5c113ca726aa5b8220930cc9f8952714c4a9fe4b58ac9f3424cbe81931a7c34a68d72a77a8f32ddeb6b3701a882744f128932f3594d9bdc6e5a8d506540d5446d12f71fce5467666a2db92ed67825ee3eeb54ceb71bd597e643880eb82783b4d27d8b4e2d46c108b35b1a8ba5e76b616cd732f14d66892df5bf6a9eab0d498d7b2ea97712934fdd22f41b5472d46dd75266444bcc19c662835f86ebc0c965d69409734e9decb689e529314c25f9a9289ab794a7edceb72feb84b91d794ca419af3149a6cbf1aa3b144db6bb7d5904cf2b89a35eb35a70b739b8d977c4e16aa133d58aceb2af5540b7022e5c7196bd68cba2a3faf5642f72ac54a94691715040da82ab85b67dd759a655ccb944f8725ee45681771ee4aba1ac5c8b5cb9ccab264c4d0556eac44ee537c58dd468cb5acd2a0d543b316d27a92478382e14116f74d782a37194d71a34dc8c9a0d92823241a2e9912eb5f2b22fc60b72bb119234dc86d1a6ab62469d7126e5e50b301a8ba718a8a8935ae0fd5a39d46a0618d3cdab5dcec113adcb32735aae0d910599173e7dc91e64e6b2adb2c3979539d832fe93af395ae75cd7d911a4de0874df2c356a9699d6a4eb7b44c69be4d6c84e13752153e9a25f2fa230cabac88d26f04caed7148e3b22cceb1a6db689c56a594d2aaa15a26a34cb8648b61f6446c13149100a2ee35cb3a62b6141d715f0d73aa0351740dd11e9971ad3d555beccc936933502de2b454be26698456a588db3956bcc92419933cd16cad42edc4e78b406bc56e277ba5278cdd4bbd505446d0f2969dadadb94b171faa173619d689a104f0643))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x31000480000000000000000000000, 0x200000000000000000000000000e020040000000000000000000000) :=
  (s 62 (k 5 8 3 5 14 0x21b1b4b7f43dda87f2f1590db2e0cf288b6284847409ceb6a1f1a1ab1d36364fc190c49c7594383ac5665cb1eab565711b07a91074a3699c2ec6a9d271b1331a8b62b29659a755943a9a2ae5d1c4b56eab7407aa05f2da1dd76b1b613e420c51b71baa9ee1ca293990c103da894c7633e641d06f9401ac5ec651dda35eacba4e76344ae88583e6f984dd603549670283e48c4e129dc86a434d09c4d1ef6dc8691d8944c57d58b90866c1ab25b9ac59972271d368f3dce0dcbaaca691eeaac2beab7c2e7924357ce1f2472ec88b4afb6e50fb826c64a57dc747999352cf282c3ae1f2473d8e53419a5669c3fbab5f6094a7627ab77e35837362d52a434dc723) (s 83 (k 5 8 3 5 17 0xb6bed0bc1b993b34c8172b57f9593e3f72036e986d06f15e345a24cbac1ef04eab65067966a0dc0869e968b68e5deea668378ac4c67c593de25320ed5fe157798910ecc6b33a2d95ab5ae5629d3040cd5bbe59935521aadd3e4f0da0cf103dd93de8fadb27d0dbbc102b75822524ffcb1755f92ad1cb6d165c6ae19bac69f2db231779a478068a8b3ce3b83e37572064b1a615ccd2a796d5b8ff2c9f1e4842e624fb4eb8acf3f3e2913cb6aec78901ba5e341c645dd3ec386bee8b765b6c9c7fe6c603717cf75be3726237cf45a51dbcdf8c79dedf3a2c1634f4b2da35dc60384d57855226254b1a6e4ca5cb4b563cd6b65b27eab93cb3269cc87ac256c9d971eeb40f3df035f63adb47d86bfb6d9703ccd5a6add6a01d16b5516951ce79be58f4ae66e32dac7b5f47866cbb5e4332723) (s 139 (k 5 8 3 4 14 0x254aa49cbcaea70339e959295745e23cd5265dcfaaa5b1e3c56db2db2c6c6b44306f982197e3e912d177262d92d545ece2455be60983b4e1e0879d8d23d056dd5679b109c3e1245b2192e1cf99ad22fdde41098d34da092215653548e4ca68d324ab7823e48740c0f3048269bc964a6783079ab6fcbb4a50b15bd006c9c7e67964d5b8ab56432cb51a917ca72b3a0258ac27a6dd3798afb729de0d492ac723) (s 146 (k 5 9 3 5 17 0x56c8d5893e1477c69cf140b55a3d098a85a2c9779a3ce8f0e057294be0889135c7815b6ace12b5d94e58d4bc1b9f315ef1ff35ab71856caadd2975d0dd6ffee425feb71279ea93bd6729c248f919ad4591b8c86a90221a17b8f28c4f96f9d08c5cbbbeda22b36572ed5d8f12acc4c73c4dd334c574796d3e51e0cf13479ad0db0de8b20e8adb1dab6c199e55bf2722de9b13cd56ce42c9d12b550bcf92583729a05e0f2a05fe991b16e3aa29a87d815a0422b3d587ccd4cbc1557c334ec25891931d8cd6850164919b27857e1c7134ab85e75886695615a6daaccb8519a5590d6a22e4783de7ea6a2c09a7de43e7c6ad92b4da67ed3d3067ea6b50805c2fa96d1e664f68694456669b2c09acd020308980d252bfc754b7ed7e52f622bc78859a9f39260be7c755cb4f99ad327c3fcab7b097c285f624bc0137d215acd91b1613536e0cb68331a7c1c653b) (k 5 9 3 4 17 0x195cba50989c354cf0cd52bd3c434f4b94b12ea860cb6c84cd77e2b3dbf096818c1bd3a2e66a538de1e93d1d6c7715ee72486854ca3aec8a78382749a0598ef42ea79e1dc6f1e89ab32c9a625bbdb986d42fd6d1302b356da6706b920980d1eec545e0bf65f6f96cb6ab6265cc06b172084c930bacfcbfa92eaae2d57cb9934b82e63599aad932238d35a4389b75a7365caf05dd2436238e4516f9ae211f24b04ce9c6428569354c4b10cd6eba2d968ac77a6512c6e4c548eadb064f06f36d4dab0db20ebba6789b64bcf069c242faa90341e745a2ddfec88b15eea79bad0e777d9e45252d58f3c0adb554249fe455c4d3c3695f14e1a6d33df9e799079b151356743676d77accf3c56278b57f910dabba5552d22be4a52b4d262d59e0d35f2e137405f2d6a211aff3d89907264ac40da994cc73ce78c2a427289b0d7ae557b7cf17c821b1299d17ab77e264f7a31720d5ba467f6be4dceec75a0791ab30da84d5b7895f6c56f29a3d06a132196d626d4548c75368118b2a0aeebf49555f196a6d5e0f79c33)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x31000084000000000000000000000, 0x200000000000000000000000000e020440000000000000000000000) :=
  (s 84 (k 5 8 2 4 13 0x89038371491727555ade6c93eb951e6b4d8e76ddd6ad1f1ab3ae16b50c6f9eb5e2c8c6b2c8b74d32b2f373b46b7495304cf2a3b790d4c964eb4d5a0c79ae754f8a019c92d6d5e437cb1ac15a3bc1ba0c5699eb991b916986bcca7a3b5cf14a4e228c558f3e6c78da7dd0714d121ad4e1509b91146c9f1e8a35bb4481d68dcdc629ba10e5e5e2d2b22fd7d5c7c43272304b9d4963796b7e033248d470b501a62f60c7b8c53e78f386bc4db833e63b700a7cfc1c382248308b45e3993aadcb) (s 79 (k 5 8 2 4 14 0x1a6c45a29a26e38481ec8e769b94f0f42393cb158a6562a2a64ca67934e5324e9562ae8d135e38db9cace5c6d5d56e97afe4a4646bd11dae479f266919db739c81cc855d68c1ab719e7cbb82c865c6dcd0a2b3e6eb7dbd6e3ee6dd3223f52f6f2bedc3243d12d9b0a7764dc6198a4552fe4e3952ae63ce2abcf6fac52714fd31583578e3aaf29ce6a8a6b9cf999351a2b0c0e7038df43ff39de72b58b22fd5cf1e1930ca2e3163ed53f59caf2d9043ac71e61ee36fd3f672b5bb019914723) (s 89 (k 5 8 3 5 15 0x325b7c453753e6aae791bedca301dd626ae78ff27caccc06e3659cd12a6af301d936532723e4ed764af2460719b24938ed26f9c71d0cf9ab3fcc17a02aacc6fa77f2fa9d3b2f9593f58cd04cd361ab391da9ad35ae3d2fac2b15b60a9d7cb43aaf964fd947048cf925ba52f470714d11e6bccad177be139ec9925e0f187e5b73f50272dc23a86f4f9c9c6a5ef4fae158b926c92af04c9cae4342b32313eb9ce0dc644c4e5771ac4fd8ea64de9c31571bede0f8ad942f62493d2c568edca7edd168ab7782b5df268664d86a3) (k 5 9 3 5 18 0x46df2564a5ab348de5b5cb29ac91e60c866c9527290399186ca8a0dc0a89a323fad471b68bc5158a902abdab22f92634d915ad684a36cbca4c98345e29237eb867371c8d59a051357927d11c7558ed51a64c8a46d59a618419d88362b1da058ed03c9ee341b27997b2e9b5c1a6bff74527d6c40384857e289ce51fa0196e91a8d52880d76ea4fc0f362fa5ad950b9e7897253b248b64e0df2dc6c96e3e0a4e354ec06b55cbf0c58ad54daffd8076243394993225cf9eb35d8a4d6b421e65b72bd2a76aaae46b5ec9c3fa8e47f593314b71a8cb87f7abced3ae24d46844474d34e8f6b0c2986817e62b51c53448ad73e49992087ba926d364559f54805fd6a348b64d132a73e4a451b0d1c2e4f8dab5ac57bfcf21db51b52327ebe3c5265d472369a69a8b0f3a41a3ccbfeb0ca861aa536b90f720ee6fd9b833c2c768f75212d635bb81333322af331ad46eed1ade58ed526c35acd3f7a6d738cd8ad4714ea6f1fd40e7d39ebce534d432816f1e640bf2835b7341bd47381c66f280f2864d472326673473aa3ba54b08ac3d6b45b14c76a8d6e63b54723b5f2ef284445b629dab2fd6c102d63b78f5123ee7298a23e7a916b429491705cf34ad96c662905da8199b00994f6d17066a37db579a42b8ae1319fbe89ad45279b8d165bf4a3eabc466714c2e3275b2adfc993de96b8f98d61906ea93e6bc8a3ad023645179258ed8aee986689b95e714619a73bdd78af44aafac998edf48378ae2fe544d5217c530caaf95138a1334af4b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x31004080000000000000000000000, 0x200000000000000000000000000e020444000000000000000000000) :=
  (s 134 (k 5 9 2 5 17 0x1d36b8f6da60b7e67b7cfedab50599749a4946f3edf7143270ea3b05d48c5b8de197b8d56f63bcc132064b94e3b72ad0b559be497faa75d59812132b94f0dcae52acc866358bcfe282694d5da12b50a6db3566a322d92d26b7607dcf9f05ecd684b94b5fede064f0b619e716c673498a3ec90ca7e63416933c2e06866c72921a829fe477cf323e45b61b7f9be4ab64cc2d59be5ab72d9690d5bef8a365a5352f30a302634652522de151e4aace470a45d22f86564360907d57f5aa52ffcd735bd5997acd23f879e9443dda07565b651b5bbc7cfe2ecbc6789b9c1324f9e9449aef35a17abe7fe4985ca2822561b4c641463378193eac4691f7982d48954f2525e6643540eee0bd6703576a9d081c4ac66977ae297050c32013c486b70248c26adeb4d5528ad52a5c5e2a77066aad2d77a5f6d4a7582dcba88b2123c76b79813556d7ee5adc8b34c33b266941ac45cf6882d65b6bb9832696d34c9a4ac20a39ac6b) (s 129 (k 5 9 3 5 15 0x3679bc505459a509bb6d123b331b47a515925ee66f6cc53f351a8aacc4993759afdc48eccf6cded98ac9234f72c5d320982d32f6f9530accedf78d5351f8a9a4d6691a725e1699211364f8262a641a6cb6ab1523acd52d5459daf812e65ee4d54b4a927359d67b66f7efabe754c179ac4988d8e530b6f8d56aad2e71535c978a45f203b63992eb393c16c13d5cccdb6d3f1c5a6ac93cc688d4ee24df855f8d06c112f55a9782dce725d0da1a24f1b196a47b62b324d76bb31b95b97e2d793d76a7721a0ccabf1e2b5e4f2aaaf737b4eb7e45e1373bad792f94bbed19e0cec34d754c6bc525fe5eab62975ea90cd559d9250d4ebaae4a55fcfcaf4de71b669aa735d541304ae66baa788b5de4866a84e6b4571799ae64c698931514f32a3a67cd019aadc3d393b66bf314684127249af132ee069c96c36cb64ebb5b37c13b6e9d762229bdb264521a624c54699dde6e979926b92feb) (s 124 (k 5 9 3 5 16 0x57e9285cbca73426a906145b52a556e166ac3fae195b2e395f5bb6569bacdeb58d67356942ad2afa7109e563bde619187d21094d335f98b5e250b55b858a812471187f5959331264914d8df900b4398df9a4d637b554d24f564992e4435e56edee3be40b64bf0bffd726b3db29eaf2b4a1337e63ddbccdeecda95955b55f19acd9bddbb6719ad316e8978e7f7767e7199566b37aded4d1b4d35cce0d5d4635aa46f21e7acf779e037fa0adab549250b31aa3b5a0dd7369f2afae66bbb3acc7319957c06bd9a64e615e0219d64169171361f0d24e27dd9fd64931b8c2beb235f0ccb4f89ded026d5e5725f2d95d66531bc831152db4ab22ca6fdf3cb3ce48f676e0d72309b3913f9edda6ddc36e1032c63592d66c745cd623469a90b90519d6a9606587f54e43804c06f5e55da6f77da92c1bf8d52e348be357b44bc52e9813eb0aca6a8c82a44bf963ddb5b27344e03f92e57269dacd75a6ccc380b4061ea08735c13) (s 119 (k 5 8 3 5 12 0x166d4d3bd829306eb95e20d73f87e58a6eb90d20b484440a52d06902270cab35948b350048cdae569b5c947535c82b718371490b4f132bf0ab17da70fda29dfd146856387258ac9e2b04d3691385e5c675e674a914e772ed3eddce19739172ab5b0d8b85a43688eb264124bb265d4e67b0e8d64a4cae413aaf16e6952b36a1556e544331a60828ca68d72379a4586973c30be9e560b4484dce6a826ea4e080b64b0afeb) (k 5 9 3 5 18 0xdcd974c80714d1a41fba125e5499376ca931998da1b6db19c9795b64e8d2edc8b710d335c9635926564aab9a45e1e5a88273379686c971465d0d56f04027ca34b4dcf71d45b64fc9cfa37d8c40a51c934c9979ae9932e55bab9f3432ea361d66a8ef65b74c365a3591737dcdf0835c9968dee454d838d8b156e2b74a0654762082973eafe9a65fc4971594dbccd634f261f0ef2c79129aa65b942499321b04626a38c85774e3facb3676e22f9699fbe72e30afc11331de7cfe55fd03e0ef3f90cee41669f63d7f978ae7e1764210eb1a6db15953c645a65426d2216663a6d6fc59ab5426704f2d8737fd72b4d8bfa6b1ec3aadb3959a8d2aace8484d36d9e76cd7ab37d8018a5162b15ac3ca6a3eda57a891a97896386dd6e45d34e80188a5f9457c3eda51bd233bd6e490dbac8a60ebac5a635c26b6dac7f0f2f0b64ef745a759ed5af85cdec5e3ecb5eab66ffa5aeace1235c8c52b5e558795a64022c5ccd60a5fd21359ac3dbacd01a8dc6435554d802cbfebe08fd030f68d3c6b17e38dbf7e56e3a9b35d4e0dd79b4d76efdd89c9922de28ef1a22c86a8b5a5583314f2946dd56b96ec4ba23f56e07fcd8c680b0b15ae7f0224e62b72b51b27800268471d4d3bd82f39ac8698d45d9bc315a0cf0b8662bc0c8097b4584df799ac2db7ff0f12a5eef06785b96d9066a997694523e1699ca22d820e16d96206116c99a8db3e33526c3f2f6b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x31000080000000000000000000000, 0x200000000000000000000000000e024444000000000000000000000) :=
  (s 78 (s 122 (k 5 8 4 5 14 0x36977561de1b4e9c6d26e5ca2f1eadd347e498f6b0e026bbc2d63973302409e4e385dd30494ec64f26616c3daca6ea499a97d1b1b449916856acded706e3eac399592cde234811685d7f974933de947b90b3492e64cf5b609663524790e49d34b20cf03d2e99d7a9d4d252ba1d17a8ee31b65f38590c6be5ba78aad7066833e799ccc9769d078bb6799f6ec4c18a489f6d00c320a31eed1f95a7e24c634e9549f3c629a0c2b) (s 134 (k 5 8 3 5 16 0x2ed20aca3cfbed5530dabe0b2cd5f83d4c6566c9473b66b376f20d5d9752bbd026c72d9d24fba86ae199d78d8f3edec368fa1558d7c34aba6dcbed9a5396abfad86b525fc173833efea7dd28a3f5822a557e9b655796c3c8ebd08690d7a664caf52628a803189e5a21b64ad9a8c85526d4dbe3e99a639e0fabf5ea4a5578748a6bcc7de16abf2ccbe6abacf9747e672b22d953dcd66ef784c485d67e34976c5e9c028e72b64e3d13e6bb74b321536a7034fbb564107f96ae521a49bbfe1745c33a1a75f019fd48fb95a745b0c52c11a3fcb5ce0eab254bd7383dad36e55248f8af1da7448c447c33cb8da2583d481d4664eadd2aba440c9c0f9f520e6b) (k 5 9 3 5 16 0xa9f70a3aa6e2378e8e97ca9b61884b4d5895e578908234957623a41be73bee9a8d61e968a052c6994dd3e554615f5e2d364f62d2dd3c583086d1f535050da6a77b0633e6f9422489702e97aad02fe0b9b8d1f62d38ba9b87f6d61e979586dca164bb90718128da6e283fa0acb3d34f9f5f73c1f9e2c049e5645e0e2b9adda5db4f83242e9f6619e1619419ad539d74dd53036e9ed42da9bb5c50eb41b9bdc6673e09b4080cfab09bf5b8d249f341e562347ffe4e26a506b6cbb8dcbc2b8b5063b5bafb4ab5dcc5d7407cf4b29a4443cc897833c9d28b8e91748b032e56a3abdac92d7f5e7425ea50fa5ae7cb6ba886e4de984de384d5a6c709b8dda924e33b4135a9e56c46ed637b1c65a95cc16c9337c1ecd09297d73566735414d5a77321b64a0c625d582d66eacdacd227ed55624ed3d4d36ab4b44896535ebb8dae39e5e1348699e8b185376b89830eb29aa464aabcf9dfbed7f5ce4b315f6bc6e93270ce33197182d3e3a6ab326c3a1a246233ba99721f5719d221a1c55eae28634535b8cf0b02d32106f2270ebdda00e990d0634dd4fbf5664b204cd2b5d8b12f94a6d174087cae7e1b973f571431da45418a4c926762433dafd365da9a979126a356bfb269f6d1666b6c51e1372bb531f6d51c3361c0d0e64b9912e63a187e0609a6b6bbd84af07bb597e27ccb9cd3e57ee236dff81a4b6add4fbe509645e0ed7f8d5ac02fc396380385ad7c9350eb48f0ef47d92cd6e6196eec345ac49268b70ea33184d22fa0a49d7a5e679554efdafab06c372ff260756cc4b39adcb2bced68b53ba8eac86e4e6b))) (s 82 (s 62 (k 5 9 3 5 15 0xc482589fafd3a4892a9bba58a68e4c9383727a789dbd6bef649176369894f1255ad289ccabf198d5bd73b595fb95bc3857bd13b8ed26e5c4a22feb89b8d5abaee162adae0be809e56a9dce2d3352f4f4a2bd56fd04d727aa7b48928874cde9cadd4a56d102ad79bad16e4a9de39745a6c07687744a13acc708695b967cd12e4cbc5e49a7fd6fdc48a3456a771272ab79ad21a125489d539cdc7cd6a72a9933b0e8f75f9dc635b54cb99562a81c846a174af2a7cea9af31a6bb48bc17df0a24a5ea56f55bb5e0c95569f34a2568ad2a4f99ad427ab4192c4d46bcd52a9167ea2a473e794b4e7295bd35275b538dc3ee24ea7dcf68ac90f9b9086eb61087dc4b5a7d348eb5a9c18301027536d334d685fae721d532525a1f2dc201ad3daf526b4cb84ade1c3e284210e1340d9b0c268ad71f4b4f57efe27537e88b60891c036d22ba724c94fbad197a5a8db4a97c1ae57b8ed23a1152a40e6e59f34ae6b) (k 5 9 3 5 16 0x3d6b3ac91a6ae57e4659ada3d09632ad46b934698f485225a126b0dac7a5115e635dc3ca3ae5b0c19ad5069fd2383d468d4d59b0dc0358a4527356b725adb2e5b7bbe51bb8d655c50b9ab32b81bddf01ada38715982628549ccd6de7578b5d712f8db9421a55af36bcaf1207d035aacdb8631276624d9257b246b72c37484d71cd6bceb257ead726bcac4692a2b5deddaf2b35ae4d922aaa9587e3746b5af2b9adb2e7d24fbad0d6a35430d7989320ed1cc392ed1acd5c9c0d9bd6f8658d5bc6bfacadf99333db378aede0cc26cde6b35bce199ed9beb3b3547a57892cd1e39b5e8da29bcc62b05a5616a96205b35ef372d76d1cc2f7353ef3453db084ff8d93e211d9d161366f5e0edc2d9546f3727499be6b9ad32c76c53b1a9798c56ef8cdb2bc267858cd5212e57b8d5e645bcad86bb5784340f2ac76adee49acd4d6b85e7ab35ff3ace5e6b45a5eecd06092be69cf6ce57f5be52a738cf52ecd52bcc966b720ed64cdedb5cbf6dd32af0bfadaf06a4e06a5e60d68dfb59012d5253e6095a2df0cc26c97222dfdcdcb549ad22dcfec98121ad02f3c55a0eebb077bb58ef509c5c096f948b5dd3a1bb7b2e16c77e35e177105bb584d2eeac5ac49fd60920a93e64ab5a0f2bf1a1dc8843081690a499c8616caa0814edcb81ac78334f20837268acbaa35fd6561b547b7de44b3521d6458d342819b1697891a520108bc1bd3)) (s 66 (k 5 9 3 5 17 0x111aeea806b9b3e4c9d40541fcac34b7276a64713358e2a8382db24bfc6ffc21dab1f4b93ef327a35c83fd48754d73878e3f74acebcac4a56bbc121dd501b334f83ee844389779d4d8e1bf250fd4fdcab76c333272bc5c2b1c94eb22f4b2b7cc334b73c5d3f4ef22f063cc576ad6a0d2d13979b12b9e6a8de80d5b2e5ed66a87cbd28958a48f924de544351a436af3e55311a4107a5a8d51a34c0e91f6859d174c2a4a2516ea3599b851a518725b672f4a54772f61b91ad1f57c28332b1af32342a679118fd595d53cc967286b7e64cf53872cb85af35a274b5c9f79a4ae668338852c34b51a24558aa522baa64a4980f4597a5146b9d2954dc6e2d530b6564ce78135127cf2f4acd8bb62b92ceb74866a3651dcbf332087629c3c6baa390ccc5996d1ae2378f91a53c5e2c5b4d6b639ae06f96a346a4694b4e8d322f172f4a36418833e63cd79fa8ac7305ce2922da9946938a5049f6bcb9a0a13c83b5943c83acd9be406912d72026ca6b990a8e8ef48e7ce410ef0bb64621335035dad049336f12f521d3ec83a7dd2f8ef82d32079c333ac523dc323bfce759b571b307884c76833eac102dda14b54790e01c2b9ecd4bc6ba02a98d173c4f0ac9563c21a0f32ebd4a95ae398f76bb971fbfa8163cf3322533821fd79594d42317ca1fee159cafbbc626e5dc767967ca3af1573658aa0cb27589689d2dc9bd3) (s 106 (k 5 9 3 5 16 0x9b5e9f95543b10eb72cc69f743c2a1c2a463cc7699c16ab20b34c9efc1afa5c0db0690ae42114410f3a2ca68774abb33423b7b65e48e4ccd48f646923a93c6352f69528fb3a13b32622589e2937e5a01d9a8cb9e2d95159d182c552f174b7064c5a26e64301a67b9ad93260086a33adc9ca50bd03cb976a06d3a35079a73c5b3d8895f96a00262212c7699bd08c5d6b3ac76aacd1dee96a63cd59fe49beab53c5abc29d3b66ac519b339af5e19d43dd03e837750c3f56620c168f7bcebd3f9b058b7487a35bf9d735678a53b1413217374d1e8461e158c068f3090bb5ea93f021146793ccd3c089c29ef05ab3766637184af4e1549eed020f3c548735498cf181a437a774e068f73da63eaf32b9ca6166b7939ce9864e0a15c7ab579f2546699bd4978a4e36f1155aa8c79b0ed9e375d225df855be454fbd84e78b73a66367b492e0d78acd95b98c6ea9c2ab70db5cb192b73d21e7d34769a7899e44bcd7dccafbc2b9d8c530430f923733e2576ac42e70bfcb6ed37a98be0cd695fe8836ff318c5cc06b8cae43519d795f65554bdb3468e4ded8bce15abb0a394ff155bb57418f375b602d766634a3663478d4cfbb67c13719eb53426a08ba4dcc6ef373c2ba2c8682d7ae691e76cf66bd704b8c18ecc86b3701aac7668321aeded8c3cac4b) (k 5 9 4 5 16 0x5a91057b258de7be149d0963622b781b75c53ed4d3d2806d70b86bdb6e9c70577231af558b88d6cb821b115994dd3eab970a6cd13319ba54dc798d755a260f21aa4a84e6b8dae15bc8cd9e26e8796186d216350993331a6376b3e0076478b85f71ab3c6ab917cb3b798b4a17ba63459aa90c32664a629fec079ae641f12b6e609a3ed646134f9d8df21ffaa0f28f21a840182340dc568310935933022d795e2aa7ab6059e27b782b5aa716c9dcdb1b875bc5c09d4e4c0688b91b291f875c8f315a0cf4aab445825c787b72f9e60526a3508e38ad2a29acf6bf7d5cbf168649b16ea8d039824dcd3748b7d07d916fc906bb48375cc926b4a72cf98961b6c68d789ca2d06d567634b835a53749ad2e6a916e31f3e6d763486e0c0ada61afd882c2692ade44d879580d09a7b4fbb8d6794d52848293d001896a3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x31000004080000000000000000000, 0x200000000000000000000000000e020080000000000000000000000) :=
  (s 95 (s 117 (k 5 7 2 5 13 0x536322b24be6e5fdec9821e709abe32d785e537a995381b246f607de6daecabc3773c2e4d2a61973e4949d4e077964df30a926c5c2cdcaf4ad73e07a37cf4a9277de1648a3466fb6493405aa496fe952e3cd8b52e96481962e1365c12272ae0992c3275e884e293adcb29b834356ccef9d2d45f2c4e392afdb04f64d15e84fa1ab02ccb) (s 75 (k 5 7 3 4 12 0x9b7d3f5a9f7b58e29f9b0cca7bacd4bf675bd83c9057a9d6d1ffd5f47fff4fc6fcde6752d775b6af5956eca76c3f5b0ac079cce9477ac39214efd6d733352c479340f83b83dbece17ebb68f381814bb1ec6db2d56a9619adf8ad3362d860345b1edf2068b6bf927ab649149475f49814b35ae058c3d1c2e0e7cdd349aa5d4b44f9d6f58f031ded9f8bb6bfb059a33) (s 124 (k 5 7 3 5 11 0xe36b7fcc63a30a6a3272c7abdf2b1c59d8e36d53efc0195230dc63dd1eeeb375a75fcbb3fa6cf9b5998979b7c3cd05d3412618640b702346b7af7e815afde0f7d9ccef9951f3858df4eb850459764c8b) (k 5 9 2 5 16 0x48d5ce1d93e5fd5488764cdc6d348f808cfa5266659420065ee59f48f3e0df67d23e8b01b331ded3764d1f94eb6b1d8a48e403718973b7738c05d4c1620c08880f8a2c15fdaf2f73425178bb4ed6c3e3b6f7656f264383bb30067cfb3e5d096a438d3a4cc2badbea23b0e7b7458ff6e2db69bad83a960371b574933dd692fe8fbe60f8c8feda1c63fe9688a45b8c572bb328fdc87701e8d72cdccf0456d17e3c406fb3e268cf94c6eddee75a296b57d745d26d7dbc3349a4bf11de7151667580d873903b4d1ee8c617354bb8a2c559803a66a5d8eafa47f9cb6f80e70acdc7ba30cb69aa5cac930c851af3a21d15af1202e073b54b76b1f8148a375fdc2dc757dabef8eafac3c08118a1e43752cf28760a7c65aff202e06034a3f84a7b8e323de46b140d196a51d1bdd2f730cca6d87e06fb2998e1c75be322e127451f84e16e3da603618aa8c7af80784580d0281d25c61fdd0d7ef14b2674cd7255c542b9566f2ae3fa66b489055e66e6594d1e0735575ba039a064f9f81870292e371a891e64b4a3f94f4d4ba6739d3e0a4b8e038d52eb7745da937a273f76db76484cd79821de9f3d31bed3f416e2ea7dbcf69c0c76f936beedf3ea3bd5fc9a372c15063ce9776b8ea6e8feb2da23b294dc788d3ef063b497eab57247bf14fb4662cd169b4fb02848f752e26b5ef4e46af3a21e5c6f588c16b9e489b5692452d12cde487be0806595f70e7b4afb7cccbd9a37a7ab951de8e34db8752c55ef28ebdf6594c2fb4b6bbb5ee76423a4dafde845ed3a521fd10cf6561b2c1d83151248a5a2e301d3385a2b430231d93)))) (s 105 (k 5 8 3 5 12 0x38d8e3931fe43cfcdb0a3be4d59b325bb963fcb030d1325d29763c417fbc777a1e783cb49f294d1ce0e19f4d3a31fe58346537030d17d4a368aa4dcb71966734455b73fd2e96bd06cd345d232e4b95839edd3e6bc96bcdc6aa5358ffa71a932592d5dd30ec78b476a383f272d93a18201e7a4eab0563f85215a64b5fc9e8f33b5da20d3e4f32e73018396e395c0692aebc91b8372f4982c971d816185ef15853) (s 100 (k 5 8 3 5 16 0xf6439853270994166276555addd863b636e8c399178d2dfac054d72c585e29132e4bf5b17e3ccc8912658f344af3d2c5693700cdc1416565374299d10170d951e3b48ba540a61365afdd9bd934980e1bad070374d8da3c0986148e9c1479fa47847eb22b4b7daa5ca8b73007fac39d8cb2748dec680460731da1c6582e9668c4a5856a3c9a040aa1872a9b5e688e1ddb4a0e5c0c2b326e94519f91ed0e7c919725a45b7334ba429b2b73b2669d03d0d2e8b9f25458158dd364f6f393268c51fe51d263dd720e8dcb920e60b77b239f2507d241f0c157324523a584a6d79d2d63a2830ac1e4d6a2ae8361be8bc98fd30dc682ba269995a55c2b3184d8bc1b8a0e67f5e0de1dad63d738188c6d370e67dad62c2b2c8ad41b75b6600ccf9a20cf6fd7f93bec83ba0e1c96e3) (k 5 9 4 5 18 0x15a1df81cd52e030a4a1e144952e05168bd5cc83b8644e610fe196d52d8403a67916f4fbf28493dd2c5828f3f1a2d33a170d9261869b58f60a5fa74fe54a8cfa6fb360734294b7a8aed44e1dd46e1f478842ccbca6a348f9cc6d954be8909e8c421660281275c6a14a98e7ff34be362f6075edb7a38262c150f9c856a5dd0051816736f215ae7ef051e779d2c39a4d7bc154e636182a1f7902fa42056a58654f2354e63fcef1f6e8cb3e5a17c3b1ae4c2cd920acb6acde660b489a4d5239775f5826d62b43cc70fd324440da15c0dc68a60b8592e29e26e54c12153055157d42cc02f43579add980ae2b62e72c487b4d1a63c2b52d838df377e916b9504a1c3d4397e992c928c93c2992d0ad17524ce9bd8d51acd12e1992142591cf146c3220c76c941f4988c815c53726e9f2e273083f21fddee4ca2e5446858a89cb21cc93456442deb7dae7bd38e4941a13c9a87887ca938619f25018d2df6dcd9a0921645a24c38fc60b8ba4e574e85c0b55349b00909b2b5fa47ad070345b87925efa5427a785acb54d074c4685fe5f6bd1abbad220fcb054b82817a43aef4693490ee9414c9b33048265588a371cdebc9c6d58aa1c56a96f87ba74da9cb6e6892af930a3ef5837cb3af49f103c9e9ab15a2c4615cb365a3eeb816785d26d1e616cb64f6228df8e5707b11821476ae7a6447478d79679def6df4814ed59851d42eaa23a226795c8d39b459248bb83b6e750b64acf34d853ec9d656736c9edd1519a264d46630c8ab324b34c258be0d9a0dd3014af2e35584c0e72e334a966cca6fd2ab549f8379b27ef34d8533015e13))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x31000804000000000000000000000, 0x200000000000000000000000000e020080080000000000000000000) :=
  (s 139 (s 124 (k 5 8 2 5 14 0x9b7cbea18bfe86fa39b3cdcd92a3527c913c5e37d1ce8ec6fb24d926cd49d5ed6b14d026e297a6efdce726c7aeefcb4a34500f93e7d96ab68e658588ca7a2734dddc026d9eff565a8d36fd58c59dadd5bcdc79aade65178a093925db8ddc2364d3527f345bd8e3ca53c3d76e1f65d923677ccf26c4aea4acdb96934cbe2cf681f0a2bf89255bc9f2c08e5aad8ae7b5cb526e37daa465b0c6c72c1636857c29e561b3639fbb6c61e6c92e69d0d1ef258ddd9abdf0b36293b1edf323f59b36d86cd8e5f1629b3c6c03aa8e7d9dd1c6b9785daaf77256f391ac0b5ac488b) (s 75 (k 5 7 2 5 16 0x1a99cea8f7f2f560e0c5e739c18e44ea5f2746bd7a3ee7cb4574122bde23b2f9689f458db2e48eef286627d053b02d36faa93e899da679b8dadc94d00c05f21e7f42973e8f262fc9399cc568aa4e68a5e8d6afac188fd2f404258e47b8e47be1399ce60451a68a6935cb9a7ac0d0c5f969301e4de679e335cfa5e66bce0b07d233) (k 5 9 3 5 17 0x1392ae4b73b933b92c92d169370cf739609293c9ae5aa6cfa0ebe4dcc321901d8f96ed7a2f480da681e8ac76393e6ab5498ed6a2a1163971eaead8ed56a93f4916058974cf26af7b3c6690d42726cb71d4d03c8bfab278a53db2dce0e52075366884b222fe9b99f076b901eb581364d24fbb86ad73e7b86e767a2d6aa1d829ef771536767fcd3601e876349baf77b49506f4daf580c4b166f9a9b14bdc76d47f8f6a1e7a4d29f274bf66c3f445bdc0d647d79bb4e73692bded06b362b30394f46ff501ade096fdc76b64fb943c9a074556f4096d9ec0f852cdb9ce4eff9bedcb7f0b63b7037de3fc88b6e765824783d91afd578acd6b25a3bf1bfe508f22ead6dcc0b31964ab91f0156d175276aa5dcf403cf1fbf0fa9469a04c79c16ab604ad8a63407b295af5b1eab607d496e364fcda1fa72b5cd9eea450cc2ca94cf561be1eb9b3ea9abfaa52a62cc5fbb5ec86364c0867d110139cf65af2a533a5a079ae04c0b8494dda6519ebc1f679294cc6a8d36e3454c069b5a69153384a5302e46f919244b5b5617c9a9bcceabd97eab59fd5bc4a07c9bdbd4e482ce19aa24458135e72b529ea940270dfe9f6aed2a7035db15cd11578044a29352edba2b699ccc534dccbc20ad06424d90392f06911929315b2b7998ad32c79fcdc20037f645b983a03f8b2c8fa00c1b304c016e5e0d738f0cec5f9623))) (s 127 (k 5 9 3 5 16 0x4b741d7a57835de4ab9cd5114feb54d9e3414d76b37fbd6f75751ad0216a91a41a3989b789e9d4d47dcc769a4a9f4458a68af7a5789a24026f4d69fa448bc19bf7a31e9a564359bfcd7ab240cb2699efb2f648582fdd76bde95d8c16187cc86cf379396a6f5cdd88c9f8d8cb3761b6bbee6a31e7a4dd4c9887baf00feb56ba27ebda52b49b50f37da9467bd179850c8f5bad42e7563d707c018d7aaa108c80a7346bb1ba107531dd829d297ee6058979355807fae92868b65e4db499159c33849d71b449a906335ef5ae0a95a2a30c9d8e5982772a5c66a90c884418d7ed03ad4331e673519a6d4a21c698bbbe8f77da14abd8215c7a3399fcd62feb82e568372cd5119cb72cad7d26cb04bcd36cb7d241f26833c1b8d5af05134a9d57a44a0949a518bb4d13d78a417d765da6151eb837b4eb752e644667b519f5a56a94bf16c518bdca5714d3e02639a669366ba5019af38af56daff5b9ed54813abdb295702eb4facf6f37b4c939bb17d3327e954d3fd03d325ac5a27999ad29fc53527ab5f84b4cbb17148af56d3754d5ff26bf34a79ddd245305bcce06ca354f901adabebd335aa4f0fbd481b3332ec694fc0fc234bdf97fee55fd401e6911f8fe41be5ef320e76bb650262deefd4e17b81584f5ee6d8b4694055fc2c3dced4055fbbd80f737c1dfe11b3a2c9b14d99c331e623) (s 133 (k 5 9 3 5 19 0xeb7df2cd67c09dcdd5d4080684d260a0703c4ba496d21f8aec9fb33a0641400639632d019a3340ba0639c9e60be9b678b32be84f59837b8b0e3ad6202cc6dcc8b05ab96ad66f4d5a7a4e129482c112f068e5ab05ba4f144b060b6660b44a59d360b16373818ff406f168a4581e69d03e8629a0eb78f23c7f19fb805e537545a2bb09c44eab5e2879a4dd74f2cc33c7d1c892b0bebcdde61482ecba5b5fb371bed0c8909a1679dee7509d18ed0eeeaccf49a2ab74a71e07078fa198c73c7870af21000967cd723dc6ffda674bd946f82dcbe9ae7c97d614326c9d0ab397dafcdf6d9ec4f62dc12db599f1fc45a7a4d544b07ce0b3382cafb2df26ab38f0198ec7e34f80df269933da0dcf84585867e8cb9ed166158e4cbacd828194f59ba141e3932ccb8644a067b48b4a5f3d1b4fffa23fc6993b3d8177350fe53da4bbb5b2023d7faa7dced7aff577b42166734088b0678df680d8045bdc49734ddab7a6fb579a507311bad75be62933dcd3277334d8e02c039249be5f3add2be26eb40e043dcd23cd26791ddd5c1ee695be4c7c59a7ca07191cc938057d1bc068177aeabb98cdb2c5fa3babffc7c0018b3879b94fe166762cfb1dfb80c32e2c01c16a3) (s 115 (k 5 8 3 4 14 0x7a715f22ce98049662916e0412f93a49671e04e7a56ea94620b55ab89e809e0fd335e1126b772dcec9e2cf6d31cf22d2f19a67b8d9a7830667b5d6e93b2ef11ef7ae25fa891e5ce632a704c5c4d7cf33cae3e86c9ee445a0d924926d0a75b78936f1f54267aa85dced6ad08dcb4aed3c7d500f41d50b14812d75b40b82adfbc92623b063faeb6817b9ae7c9382b4f938d56ef424a4f102ff5a6dfa02f2402d6b15aa432458ef57f1632a93c447d604e090bb00cbdab79cd02032a98def9aab283c18e5ded83c18e3409fd7b9c5cb7ce93d1f16a35e856bf783d2beb1beb568c16f979232a92a8a364dfa76dc3d896f23793799b96458f3) (s 151 (k 5 9 3 4 16 0xc9adcd541aa66bc90460ba5dca087b82c248bc1c6d25da722324131614e4d509c198e7756d5703753da7b46bc9af58f71180f5eb89e59bad3181128398ef636f77a18a49758e318e6aace9348f148f7d198d99e21cf8bb48f7c02b757cb524338819b4d2bc34cded70f7d18a5e84f84ed7b1c0c11faf969359abcc29034180d16c1ec0e6cf77027193fda4dfb80dd2b7dba7b3c24c9e9364c9fc7f11bbc16615239361931ce92e7ae94bcabdbed06fa153034a418241bb100dda40c3988c2bd54207a99edb3dd2c900bd3046db44e45991d6d37a18705ee6a4cb93047d4e56d13d77514ce5742ca93c195396669025a57b8edd1c0e2b84fcda2f69e35f97347775739bdcc09896bb40e15a4cc6f7723cf7c1c895387b5daf507a5d1f530cc93118f3f4e0d8af4ec7e4dd38f328e8f7d3d0d22f0663051efaa14eb56f11e3e0660810a847dbe62722d2b2da02c9c7991f6f13888b82c0b) (s 145 (k 5 9 3 5 19 0xfb728ade15ab5a42f8b71bbf95e666dcef2eb5ebbbe89fd4f25dc0d6898389f6eff178f38b05b14e3bc8733e69301ad4dc4222d6a41cb3abede45b873fcc5037fa71f8d9cde65e57ef8b4acf6c646bef627198c47a2dc7be0802b5474b4cbd906abfb018fc034e5b8f27a3f90e3577fe2cafb5fa19c16038da2bf09dc5e2a72c5a4fd5cf96739d618dcfcb1b40e15a4e067341bdd8afd12e407b2705e4d4ab2fa3b2e92eb74b8f7e3f468b6d700926036c9c7c168a8ad7e912a0a9253b665aed528b93b21e82dcdd65faa0ed760371e178b7714a138dacdebf71feae30e0aa1319a1c5ac068b4cf0457bd604a67a38ecb22d130761bb5d4130a7a4525d29b3c9be4daef5faa5651aafa0cdc60fd511b54e820724ddb8bfb2e64ddb8bf3263efd6e9317f3932739fafa4da75fb05b8ff9cd7ec4f7e37e992698afa8c5ddec521413e8ff45ba27bbbdfe6bf754febf2bc72c19b8c074bab7deaff9b44f40d99825cf32e2bd17f926f2edc05accc19b8c2bb1b2dd687b45b837b20adb5db333daa9c9daa58b05aec07eaf422dcf8588c141601904b34f1693c5a8a64f4026a3e37a0d1d4c776a9a48f38a13e8f71283d6e32693b57a4b39cc974ac66e8fb9bedfa92e6329b39e3d2b4534ef161c31916c91ef9c54de56beb4ac723dc3fae47a8ae13d5de87bbd3323edc1c0c474b6bff9a07b20f7c064d1690fc2bb3ee6d860f7c064fd66988da6f13888b82c0b) (k 5 9 4 5 15 0x5e45bf701bc0f5c7b347e616ec777dee385e9a5bb43872cf8b457f04e3066b4e72e7b50ef5fd71833151e29e062315c479c5c0d1e3885ef14170bc76989efd6c535712015ec5528c0823d917934c637b6a363cf8fc9bf7b138c55f6b160de6ee5f5f1705e4d4a14d724ae98e7500cf182c6bf0def8fc46ffc4e3683189c645fb32be80a2be41ec26d73e194b4a2cc068b632d5d16e32cab09864c54c99b5995fd03b8c1a064dab15f6fd403992c7a4fb23c42e8934eb5eac7180ff6adf8589f466fb303b73cdbd4b1c167956ee7afef538f70dccc68b1798448378047d70804f777b23eb9d00fec143bce56bc2833719a59bc9344ced7245ecce077cd53a105241be0306982dc75fb118cd1ee57d45a22cb44882a60cdf6f245f0332aff641bc16d3c9a39b45a2097655ee683773ead0b1c5e175fbd53caed2a7c5f6749f7b8ec7b34ac2b29e89e0fa2122e08f6c1711976e2d52a2d41e3a33da8b528648188fa990d856accba2c64cbb578411ad5f30ac0b)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x3100000c000000000000000000000, 0x200000000000000000000000000e020880080000000000000000000) :=
  (s 67 (k 5 9 3 5 17 0x8996e25a963f8a0b29a05d4879aade2ea4a9537afe9c18a48fd60882f06ad357f52a6166314896c986fc7c55afac93f445a570ee599f402f016ba5b2c466443cfc76983ec909a91502e6329f9176570b1ae1e53d6f8fde64c87a45c06d5e4ad6bf9ba5c768178169f4552769d12313533a634aa25b9046bb41344c6f0cd33e16aa1ffd4b16e4118d233518256fb0bb40ba85becfef9967a4c2f57eb1abca52de94b4f8966436c1d79e5138db445ac9a94c7988debd1a25a44ccb359a63c1b2c82f06f1d2b29b44c209c69198264bcf4fd138ed41d2d72c09a3354a690ed2fa232c79f97634a9137ef14d811c1625091230798e6c0f154eba5627a2795de58f5a85bf7f908125aa2456c358ff215e1e4c4327ca2b4cc0c0c454e59d6d10d365944e3f1013c1ac58b689c352d19033fa33dea5164c32c79b24b22289cad1eea4f1ae5cb34acf3936c8e9e4d34d8d61e4b68bda56b51ce4eb8d45f392a76a541e6d4f28c7a3) (k 5 9 3 5 17 0x8a45d49868f732e10499fe3d4a9794c281b49bbabedca6c4d262449bca33c2d4817766178df6a96c423c268a5913de9c92aa88a6b35c19c454dfe7831a84f49a538717b225d53f93b305f274592df3ddb9d38aec51364e2e0b6ed472d18a49bc178b0b40b9330c96ff0a8bd27d96a28c228de77019d52c470b74abc05c57cb34ea31c68cc784d13178670b46933e70a69dfbf018df295d2bb6f0b85c6b59a9473fd709e930a765967cf05f26a68475b87f842253552ce972ce8c544f95e13a489ec8b598d46ef136f97830bd87105ce5cfa3e72444b5cfd192754694d692b3e5d79349367e1e16c33def2b859f325b6795f44eeb65b531fe91725b65a1364f1eb50382e5cfe3a56336060f56f1d4fdc8131e70a9ec5e17a35c89cc5a48b8653249158dd8c372b99e49b18f345badd19b0db4d874ab4eff76a0f3d27e385b855a880aaae0476cca3a274c89f0b566f355b9d1123cf49f972cd26e559dc6aa5257c98a7f3e4d2b8bfb9ea8f1c60db1e0d4a1e78f24f276346b8eb6ade9452cab456231aedefd8b91306d97c792294af0d3826dbc53c76355c3c36d8c3db88385bbdf06873c9d8119e7c68dc72ce5755d9966cbb725bb8c4bb4b1e954b84a7be5062043b6a2ce5368e8781e7f9a27a7f995fbc46addefab4e9e8e00f34a70c5178e4c29a4deb))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x31000004000000000000000000000, 0x200000000000000000000000000e020888080000000000000000000) :=
  (s 83 (s 94 (k 5 9 3 5 16 0x12a5903e8f95d86c4261408f249d54b4764c322c9dbe5c19bb03364d98b5b0da0e7d10ab8d02deb12cb6b263b91fcea8ba0f5bb68a810f628f5bad9188e30c856af53b844d8457e4f154bd551eecd133e3347f0d7af398e64bfcf97c00b8ccf7553a6070cb13d26dcc72fb7498adbddc7c9b936860816c31ce90e94bd186d3a71af58240693f180d1efe5d8d369de9b60ea474cb3ca15ae9f29d149a64ef5daa5ce9946d769de085f40b3a6d4fc60fddee946e51feb5e849d28d964c6f935da51b7dba149a9a933a615964abc8d83b97134efbbcb254df2e5b1793786c1f46a40c37d2c79fad723aa292eab4cb2b50e98bf7ebb572da55bde0f7d27e58df6037176f77ba3ae8909a6d3bd09e5d16a1195a9fd3440bf8d0c4f2e25b5205c08a7eb47b8a67daf418d9d7d26f588f26c1debb2d81e6f3406d20f8bc37ae49dc3fc6d079c73ada6c79b1dd4838791ee65c040c1b2d208026158359fa8cc4f44a7da959b4cf62d480a39e57408d969bd1ea92ffa8e78f1f6df6f26884a473f1b53549b115cf65d75c3e4f628e77dad340eb6b128b898574be5ec45e3dc131de26b5372f474b91aa3f278f23bda6f1946ed7cfa5db3e078983f08eff40272363bb1782976b89d9875d9628c98af375b6c6f31e7436b31b23b83f4de9bd765d83da786098eea90283b0a6725ded81c386f37e1e3879bb130ed31b70b00658f3f2dab) (s 74 (k 5 8 4 5 16 0xc4c2436d900604ff2d4051b2785e8cf9e3d6ad7d2b579a036af7903ff372d7975da74f81407c674b2c092b8670066cbc27eb3983e72b4e7315acdc1f4c31268a54c06fdf07e2617ebe67890e7081e14494694a1d2f88a12d1bac7783f126515f0e1f3f030dcb19a378f9070639f8179d6d35adcec987d74f17531ad04f498d13fc68d69e67432fc6b962ce181c404c07b96203b775503d8ed4cf01a03b2614228b6576f4a2bd8be0b2bee1ea5cf3f1be43a694c72c5ec6a60fb9d2c07bb6ce94b2dd2078532ec9b0e1c6df9b6401c391f14d87f2dac5fa9f90e9bb146f974a9f0006c951c372bd0aa517f0cd363ceab) (k 5 9 3 5 21 0x1aec1c93a7c0826491eedccc681d880c8a5186d539b3726e6299578c4e5acd0db578166c321e694ef2940a699c2e6370915ad7c9fc92429fe40edccb68577251d56e4fc9576231b57de5b8d4158f30a25389a0dcc9cf31a3ce12147ad6bd5c26ad5773d8bbae79f2d01552067eab4bb5cb8a317cbab1cdcfc203749ab4febd1a94e1b241b8172b9349a94d6a069370bb9055cfc25d7098c87019b88db57e13b2c156f4a3572dc99aac0b0c9b3f5fa8af0992deb8cb916809ebc8c979b0f558f6da6579abdeb360648be75de80f44943235056aa2df6bc0829ef65834dcc894e005c972b35c140e15579f0cb5e7a5d287114cbd075d52bdcab516d40af752f081798d4aee4b2d86b8d22fb9361a94c0b4da75da8d9b240e77b248b51755de77957ad49fa37ea29eaaf332353d715d242b93e36583f032d94d90752de9d2d4dadc423b3bcbd61bdea3b701da4a3f87dea00ceb81619d3aea5ce88b0e77cf6acd9d282edd4b0beca940b4a66341be10eba11f2d45e5972a1bd73d78ece56c6030543d609d77a03ec0d26a6bc02eab1e6232da5b47985186ab74ca8c16c9b70290402ee6ab749b45bed752b2e542b29be702c46fb64872ede2b0536a50cb5202fbbacdb4833dca9033c8eb816235ad2b35a0bdebc8a619b3bb1ef31af78d00d6b1cc50299e409c140de8b76bf07af86bb71efb93bdcb5e5801d56395e45728ebade5ee7c35d8037af8690e7af1e5a2a9753e01a7fb884d6b28eb9150128cbceab02c4b))) (s 89 (s 115 (k 5 8 3 5 15 0x2d30c9375a65ba74b83a5f2823b2da7aa6dd96bb765ba7e9301e0daab2e76924881b4cbca6034c9292c36679d6e1cc5bbcfcb4a29a4c46f34d364d24e8f2719d2d2692fd894fff2f28478b42875d8f0b9dac49dab7d106fc1badecb3ac8bbb5c4e6cec1ed3c89f69b8f9215a4d47c965a9374f01a4dd3d408f49a4d5db2dca3f79aac296cdd20bc5b2d119d61763a24ed8ce0c6695762e4919e3feb4c92fedb89c030dc7432dacdf4fc1b2cd25667b6bf05230b6c37abeb37e66b049c5b8a275358955a8e161ba2c377144f26d567b516af866e3c9a2c3771e5dacb7aad2c464b40432cc17cb9a74cfc2e855763c9a25ce5880be90cd6219ac3d21e6174ff05f243b4eb6dd30b21a3dda999609d0c719ae7bd7f21e793d73ee92fd1f5c935ac0b) (k 5 9 5 5 16 0x60dbdaf922c79b131d180d975c9904755c2d74c5fa41aec8298578dabe588ddd365f17b5e22e6afca22665c58cdabe96e56fb58bcb61a37348807162009babb38f8bc2b6e7c9a24b316e16696ef87448f1e68fd7a434e963c9708eabd4884ce1f7314221e6c37ebc27958cd32f8b74b0ac0b2da44e5be342bd5fbd8889f17a469d66f166b176119be672cb78bdaee81935a618cd25b74f06ab3026a33ce4db26155e53a6af0a7f9c2f2cc5b85dcd0261627eb1aaaca6f17025565605e4763bb5296f252bcb30b72d92cb84e59e595f4cfb26e518e7a2d92cc9d2d22e46b9f6dec6c36733cdcf20ee7079e93aae16d5f651901853b501a5d1b9f3a1a28cc3c7bb65cd36522f1add4d37f1d55894cd9a20466f69d208d46fd769a26eb486c33e24a68d57a405fe62f3be102d26a5365aaecb51f0d16af691beeb0b45b621b03cf49f3e4c4e7913c9a47c911d2d18bceab1dab7e57aabddf20733de99f325b895e0133e3e57b8ad73c89d56b4a31da279605719c9a8dd798a78f57f9614c39ce46f08e6ef41422d8cd0e969b71a5195ee16d1c9768b6bf02f69da68f928dc2e1996775da44f4b659a4eab6e66b59383469374ec32250c06a34922cd735fbabefdf1df801359a0a14ca1bdb0dbb8670bcb17696fcefb65f3c9ba761d0cd3a128695e5b2ab51d968b2ca26ad33ebfe0413da58fc0c3051a268c97f5d57c364fb5b7795309e579b5d227ca4a6b5fb0d478358f5e7a5e8d4f28cff52af1404d93a4f3d798187a302e92214fe963f4bd44e9432e182c0b8517ab9900c0a86c9c3e0d4af4fda1c79133da04feba5ba7b4fd6b35cb62db9856e3)) (s 85 (s 119 (k 5 9 3 5 17 0x1396bdebb30046b5395279052ab56c76748f3779be70b72c6b26fd6141bdaed32fd95acaf7c5be52bcb3c669dabfb294e58e3a39a529679ee4c34f978bcaf645d2648d267938bd26e1ec29ef639ccf79662e1657b59b8b48b8ed32c19c8d9ef631bdf17ea0b7146f717a40ce19658fc679ea7df399cd134a390998377d32c47835d960a6e0de72cdc6dced472a590749869b7206dc2c1aa5f9345daf45f12945e68aeb7544eaa14a6e5ead124b64a536b9a61e7099ee45eaf057b511fd4295e322ccc8049272fc98e4a9b5e8baad5e78364b1e2667b933ef10e5bb3066fb5b6b96f3442538a1b3c1a07a0e364e122ddaf44ed42894ec70900438439f08f37269351f65480996f5455b4a10dc1a69b21a03d21a75afb12cd76b9ed2dcd4232c616e5fe6d712a4d47836a8c99ed63e074b45dc8e371ba588de6c2dc36353452608526e78e7cb8df5b996546d52aa099c244744ef6912f68f384dd6904396c992eabfac0b) (k 5 9 4 5 18 0xdabe8375da75ff3ccd1839da60aa915ff316b8a3938ae768f311c65c9a4f26b5e209ba6d4be59a013a4eaf78b793a5e5837ba5ba5e58ccf8b4506f146c54f774ae3384d26936a8eb932e966b9375a3df0988d46cb5e984baff5a7a2a6df2767fd3cb3a5ba4dd6fd5d7bdb4dc47f3c81e9e3b62b74c64ebbd2f328e953a1b0c1de81e39951a9c64d9a4f16d7efa01780d5ced23c4cc79bed5a4db2ceafe9588c0b52d956f25be7d13f561ac5e9c6beb72dde80539da0b45c28dcc06851286ca1aed02c47a5bedd26f9d1c9a211d2a911f64989c0bc4be408b374d52e588db9cb35dbdc96377a0646c3da2702ec7cd69a23a2ef913cb3067a44afc6eaca0cd499379d12397d744e73440a391bba4d03a8c140b49b43d2f92fde68eb4dc5865c9f24d1ac5b8d74e0d0a12edc6b936e7835c805eeda1c561922e935cb8a03749ba5a5623bcf240b8c9b287a4ed5af4a7534a974b4e57dbdc47ae694ee49e01181f1348fe3baa8f3413bcfe7f96a6099251149b96dcfd6335b68baa681182d21a236e39743966e364bd346d539f158f1936acc7a68be5078669dc5f0888a65af14b128ce2b04cff3f456754867b95572a0dc5265c93d2f16b1e6235516e2a4cea6837460f1ea4846fb7e9f6da419933654c94770ae983311ad695a65e856d12548deaec5b2479bd2b34ce1eebbc28ec77aaf27730b72f55c68dab7575f2659d2604f5ef69941eb6c3363c79a3451e29659061658b1cc96e308ea6d3a7449588e59873)) (s 93 (k 5 9 4 5 16 0x3a6f4d63f97001214d768e489d2b1c06a9d4c0cd6e961e0a4bb0525d57b666f913ec68de4ce59f5c5a4df5d1d2d81b0d4ba18244602775a7dc28079dacddd317f734add70f004436efb709da8d72bd6022bc4ba80c1988d4be4f1f07e49304033c0c50c307f2366093277043d74b41962eb61aa6c56deeef5a9752e0b51bed8195ccfa9a0cf169b3fac5a35158529649a587aa6a68df15b73ece1f4361a29782e1edc96604fb2978e468472c01d80e7eb77de46b36266554e00997584ef26ce0b45af44c4ce518865c254e7b7bba1336695ced9db858e439e3f5f8740daf5e2de7df975da826f3efc22fdd61b70f6e3d665e53c57db85a81bc8bac745c3f4bbaf09d6d0df94f7a9912f3afcb1c57bee327ef4bf4873ac5c976d1583cd86166cc4619ca19e2745cad4b73b36eeb942f879b3567ca7434c4344f87b70cba5727ac3cd9b13967d9eda53bda37712d323904a3243c566c428eb56a585cb305bb89763f1aa52ff3f96d15d2568f53756a95f9fa9a2c5b75a568d8757d4bc09f0d63f95ef5f254c78f4f4251d6e05db77aed566c328e8173aec35e86bdcca602eacc7988e1c5967149dbca84c79897694da67817920f30db25f1223fad93f4c91e645a6d7cd5e52fc444e5c930d2bdcb1e8a45bd74cd145371a25e4bb5a9b1c32e0153459db4ce8879e97e3464bf77f3a5e7b51adfacd63e97030e08d46d34efb552ec7e8dc6a17d38d09763d1bc7b8312ba5d2e958fc0ab603d096ab52bd22230c06fd74903dbf4768f7fa55ed80131fe9111c2eb8dce63cf003149aad6381351a2ba70ffe445ea63cdf6c93f1db75c88e0d9be8d2274b2432f462352c0b) (k 5 9 3 5 16 0x56dadd3cc66777213daa6417498851c2fb406d90f7de7a4deb0a253d9a05e4cdb17b9ff94aee96ef0401a81e7a4d9696ec3dead409477423aaeb6a969ff22ae59d7cae7d0c73a00b74f2d93260e559e16aadcf12cb6b5474c86e93d1e4df1c252b9467ac472cca7bc2c6a8d95c982bdf949404cb6bb72829556e44449ef0a60dd56d69ac329ba5a53f188c368f77bfc050f203c39e39f164796efa7fa01a81e755b9349d8fb68b773c44b7249371015e59a5ba444257bc9ba403b295b26e75b74bd9ff4bf6c9348478587374b80e6a403a70b52c572965d0ed45bb9e7419c3db9b5c99756a57a060c11cb7c5be34469348fd27a58978c191a271252c1b21206c847b4df6f9c92c1688873f1a4f954f17e81f85d2978e59b73451d269911ae45b91f447937cb030dd6cb7465bf0c79f8f0bd4df74662dadb65e1296bb44f2dc4bc743b182bed52d7941f6bd2e81da3107bbd7a4c92e7c2d5e0371ef142ac311c3278f34b9555e668f0c7baab97a4eab1da095033c70e29457c9faee14986235563dd79ebcd263b49689e4bd2c15e9b93519f3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x40031000000004000000000000000000, 0x200000000000000000000000000e020084000000000000000000000) :=
  (s 95 (s 145 (k 5 8 2 5 16 0x1f6f7755b80c7eb02cb426a75289b5f8f325decdb66ab70b1d7567c912426fb4268965663072b35d4681f03162051b07f007e12920bddda8b7466ccc462b63bab78509c1912de2f0734d1c2db7fb50f725a2df07e91e40c8b2bea1152e7e23e110e44f612a45f64b859e0c268f3d329bd5cbba56e12c768f7cac530cb5fd6e41c0fd4ce55c57892b15b3c814710b3bbeb9e24926d734c07091ee24435098a43b69accdc7f956fbb70684d4bedda64c1531a5333118a4e98a09bddced2a866ccd0b0af9287b2e6b97a161e89c225ca580df1d5e1180d36e0350b4268951a5915dd5ec7fb02d9ccecb3db08b381d5f246a16d97d463bda3ff3221e9ed16e2366615d9f649d9f18ff59bd5fd040cf69b71241b5fafa89354b96e301ad3) (s 127 (k 5 6 2 4 9 0xd44f2055cf69edcbd46fd60c1266b248e6959eda7edaed6e65a2d2529ded2ae19a3096f163cd1307e270077ef737892bd5b674173479b9129ad3) (k 5 9 4 5 16 0x2ed5ae434c2d38b19ac5e3c7e6429a986f9faaf91cf8f19b29b1e60b58bd1e2846566e2a3fbb5fd011b8d21b958a44b01c4df1e37161980f56b109f5990dd1fa58af8b4fab1525fe805f003218e7e989151619821dd982cc479921f95e95448585724c56e2a5315fd7e5ae8ab5f8b054688d69d59ed17d0c0ee2dcb255d89c68a2fdea77cb18560cf7681fd24c2bcd47ff458cd2a1615762018560bacd48775a70cf52aec47340f2ac59a920a3867533dab4163ed20a3b5df57a93da54e6856d16fb44baf51a52f9c0d93fb499fa4062dff6950c6946da847c860266b2a927492a2edb5dad00fd4336138bf5a0b711857b40cfd217f5424b82f2145bed2ae5582d0dadd8ed6bdc82ded76edcd4a980d29033539b634e6355b2e5425d29b166582b266f1e5aec16c7fc454d896b8254942c218cf707f8b6cf89d11daede6ad71e257d5b02d82ce16dbfcf895e0b2cb29443be7fb4b26b48764bfc1d8daec0b651074136ce630b05104ba9385d66d8b168778054c061340e631a7f9f305b63a9f57ec8665a8d1245ab5c80900166abe9ec8ceccb2aee692e73e4b9695fa87008868110de2ebf66463eac8b0491f9992e0ccef3454c465fed06ec42b52a49cd31db5375b9e6c77033992872c7e3ce5374347827cce7742d087cb013789e30ba5e274dc7dd2cd2d7765df346c1d8b5a76b6b3f659b45b996732aa4c094dea6c2816fb942e69ead5a4b18b55bb58ed9ae5574d17ebe2cc6d9f5999448d895d154d6a2533cf17925eff6fa4e0dbec6b32231aadbefe2dc8d7d9399ac7385b7cbec95ee9f16fb792ecd46e5a33))) (s 99 (s 145 (k 5 8 2 5 15 0x1eb47bbedaeef34eba9b96498e397b543957cdb29b1e635d92157a8ef33a8e99777dfa5496ece939bcd8b3a7ef572a5d372e077b5cfb628d03cd6d97db70b66734c0689fcf8dafc571b7d9d19785c25296c85040fab5db099e70f321abdb3301a53ad7fcc81d96b4d12a346c4d72f2acbdcfd311118f46aad126ab5cb11913a9bfdda9e739bd5073e2734ca8c524b50b12722025a8792d43ce9f56232bc1bcd84ef0cbd0f33662912f92259586d66e85d5f7af0292684cf6d9f569aad924731515666b5d14888989355b546cad301a6741879d76a6cf12a34e3967b676e121d96897031e77941ae425dab93427536382b478d4ef29cf0603) (k 5 9 4 5 15 0x35285a96269911e55acd0c78315cf229be26f1dcff2c54f9a6689281b5cf51a55c7845f140ef9d960b48a6f3e5aa7293e59ed22ce412687cc7334e4d4f9e7c72d390332c074b5932e537272f9aec43ce9a8b0332e2aa63582d55b29979ea66fce779c1dd3a9b9df07d7d36f949b1ead332e4873539a9bbcd8a381daa72ef05a635135b968ced4c8d6a6f1729906997c94cb90ab72fcb5cee419eadb3d07134cded167298a8e5c0c89e2d39ae9e08c3a7964973d0a92e7b939af0bb51a43c06b9ee4d39e2d43dc8f5834b4ab3ccd7b7e1a134ca67288442dc995c25c8a321ea5cf79a1c2124f9448cb35d62e70b422d3b57a39a85d3894ce686d11a51c8abfdb7b5899170d96bf72a13d0ba25eb4e00e12ec0080968036624a381f56e91ee24a52be958b32e975be6dfbf8845fd9bed467c58a73ba8d16e45f4690c498f08b45c6d774f86fc4d9759555e9f08c5695651d11e6b03ead7374d69ead51a23bc82d13c0655d5a646be4fd7ca0710639274b4072d07501e43577b165d75bda2c5508b48e54d86eb4281db74cb4a7d943ec5d6063a2af9307e4a3351fa6f3b7ce382dcaa49f278f3222eb431b97e3)) (s 97 (k 5 9 3 5 18 0xebe765a01cc9324bde81f429325cc7e3027162b66fafedcd92789b2b3e2525ed7751af7ac4aee79c2c598244f96117e3a0233c91e204ff3a06e64943a28562b44b44e5f536681815a56c34b6f93f4e5e1524c0fa4ed3318e44f300c6e6e344b911456917a3a9a4382b21b28b12925ed4c6d9edf86725a3c4a7c5c4d56e4269c305a75c936c2e02d3a7ea35e56bb784907b8b168f581305c5026159248bf2343cd8886957e9ce60c146fa45812e8b4fc67b5568132a62555a735a162b1dc2ba55f06737ab8b1cb15a9455bc3ce73b5120302e547341418b312c1c205b9ea439c2dca1aedee425e800b3b3ed931cb7341ae445464054858f37dbc72a219a9aed30094f3dad013b7039da6d4a80964f95b9a0c82d381ea5c422de19a956f6cd66e49270b43bab05be2250cf87ab5abe512d166543388de3c79e8c5710ac6699f4774cf6b94d68372b1166db6291dc79b266bdf2d98247884f00130db99f8db6f9c6200ecb40e2cc1fefa96a71dfc6c938ad360b95882ae496a94d8f381829d1a886a3) (s 96 (k 5 8 3 5 14 0x5ab703bdde6c3ee6a97f9dc4a8f1692ba5e341af79f16b8f3461cec6b933c0f0eee0f279da70d9110f2b4f0b35ba4ac22016c95af43f1daf9d5844d198df6b92d4439e4912ee49592de3ab08863454620d2ad69f8c92491678b8d15151954d16df6b5c7964df6ad2a6a72f7eecc3ca7597c5e8d0b1eedd312d4d3989e10356bb1604e556e1c72f39e3b4aa873555a67cd06ca8464ca6d242417cd54174b69a7dc0b7daf5873e499c89a8c66a843cf9437723cf4956cf5a7c56dd8200d0703) (k 5 9 4 5 19 0x29d0e48bfdf28a9a2d0d22ca886c90cb8d8191216d0b1a34029f1dd7e9a2d9307f055fac4dd0e5db009ad314f9fc8b6f9e288c110df3427db7cf57f02e54b4cf3a7c186d1bc0996d394ef2551cc2bd1d9a2b2e06c9f3b2c0c863cd96c9c6a73c4e0c2c96912c857464943ff2e30279582f1f7dd23f0d07974340f20a3bcfdec4e70acc749e3aae8c16e9d19e6dd3c93b9ba739b7402eb703e1b759078e9f7bdd226c8dbae069906654c336ff8a30dde6d34468269e21942ce6873cda67ad3194de3c5b10134751dafd49d67a0d6071370f1087813f2010cc06ad705d3c8779dacfd462ae3dd3af3c94de720761063cd5406ef37dac404d196d41c7791b2345bf50ab2a5d3feeaa270bed2834ca17c1a9a2be50e22468b7ea5d32adebc1c24461077254649325aca65f0d1367edacb85a042eb30dc5823223825e3954934c9f742466f94ef7b6e9916f9c3f8bf1aa99c39c942d052792859041c3d19edc20eed345823b0e09695e8585759d24b3701fcf56e25197db24c736a64931bfc6a0be0ac6cea6b42a7ad90bfcd82cee9df77abd67ee854ba4e70355150ad14a9cd065b70906866e21d4ee74d0b026e5cb315f1634968cb0345bfac1f4b8aea30aed7cee354663156bd92076608c145b897db4af66f6b5c8582701ad30bd56132d9ba299f37f909c066395f02b5144fa1698573b6cbb1873a1b4931e254b4fd32dd159bd80e7a33da679b25bb37a4d8dcb6cb66ab8feec45711a1659d3a1edcacf1cc0558c020d73f1541d649d1b272be29f0ad3e100c399ed5385e53db085c5321b93)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x4000031000000004000000000000000000, 0x200000000000000000000004000e020084000000000000000000000) :=
  (s 96 (k 5 9 3 5 15 0x66476a91f3956a1b7951ae05c8c66b1d18a5a3acd0474ea365f63548ef9a250bfb97705966f35a9cb87a9600d98327953e7fde08058cde3e9fab8e6734f8db46bb50dbc8c528781aa7a17a705324246f19b677acd8a5c8d127cd99caa1fb6b338f42c195b2cd92334c9f68f9cf35a61b496e6d02e8c82e2681746716c2470aa375ebf460ac7b1c28d7854e0260a39ad009d8f63bc4d5a717a342d09d0d19b0cfa6540c47a5004d1fbfd27dc09c5c8d2be562e7dd41ade1991e403de7dec6814bccd930d3e283664b78f8ab3d0b05e6d9763607348bcdba5e8c398ed0005d842a5ccd7ab2e4f690eec4cd3d5ca84d61b928f1689e53658cd2a53d80cd84b0f46a00623d94fe9fab35b2b99e2f4b46658a78680b2d39a0ec6e102f560a0bbcf88aacb1eef11542a352c14cb42e07b9da11a3523cee33d33c0fafe8d0cf19a04c07ab62fd2466c20b5ca323d1ee73bd97466a801c1799329169b2fc7b7386c2d7eb5903d1ee4afb87f0dfc100765f8f8001d2a1182a352fc695fd6683006a78281c7681665e9683afeeb3d6bf1dbe30698cd0ef648cb5e3d87a315b298bf48cbcdb9bf9089e6729b01bcc43c323a7ea8e1982eb10e290392e91f16397ef27e62d360a5d8eab) (s 106 (k 5 9 3 5 15 0x502528a4098d1012a9d4b64817c1a164be784aa81ea381c2a51a7c4d73366f8004def4aa7e170cd96e6df7f27b3779a811ca8e4098d3eb42ef2b4bc8510cc744d5646df62a2930c8e3362bce63f52cf8e082ba5a49b4d51bfbe130fa5de70ccd30c7211a165b67980800d6bdb90911a140d072ce54d6b0c945b9cd3e0138acf680853db77b7e18e1580b3444e8404e19c2c0d23e0f6f96780b32c11678d80e7709aadf702645b4d43c736351bb9460b3020a63ba71739598f068e3834a524631452d37ce0d17ed002cacd8030a567c5820a17937a5ac7018b3951044c3728afa8301faaf02b0270347bbd2a8d4004db6a9603440b040b8f4668be4064351c8e53c40ac15ba1c8193256e62048d37c0292fc469e1a16ea6921efd71e64d1ab394a130521e051c6d238cd42dd74e43f16ff48483cdb35a386d943ccbe01eea10abb0d18851c0fab) (s 131 (k 5 9 3 5 18 0x21a0f9e43fc8d4a8de4342cf36defbbad9d959bc10eba8c864b6a477ab2b1b036676a5cf56e1e47b1c34342e89d668e04adc386735b635555558e6acef90b6fb828733a64374ee54342d169a53987192c93a68590c33e276a737a41d2d43df78602434fe465812072ce26c0b4d24cfa502603a4c0b2d18737dbb04610fcbdadd6c8c097134d4bc47b4434db993b51fd4336810d98928c6688d8eeacef8741a42e7255b0f39a736c7674e26997a1a0e1334735468c86559b456a1197c9cbdeaf93464f73e381f57db758442c4641fa1d2a7f18cf489b8a086aae792e8e174433e62afb7027d60359a8b74fc5fd111550e7365fc86b3382b91ac11a14f97b58962b696970d341364a7303d922dd396ea0351b5b803b250630456f901f6b12d07136eb69e18c1c90f2dc963691f4739d3e73a3f198f53b5d8f53c7c0b2fa7eaeab) (s 136 (k 5 8 3 5 16 0xb6c2659892142632b5c68a7f14178b1a0d5afecd3fd44f22e153e19ca54fe2c06fcdd26792ddfe4bf976a070ae8905744635d5eb99185417a253e7c11571211f9fdf3e19b0cf692dd6777d8ac86ee6abdad2fc6036461d7357ab2eff49addf9783609e3ea0ae2cc7d986112e8863401599f3e110b0c91f0cf5e2fb6d5fc50c5c8dfd5b5896d350614039484de2418535604e3267a22278f03d8abc2b8c9821be40e0bd6081642460bd5e650b51a2416c6025be291c66d8c6680c16d47c8b8fc27eaac5a0a50bab16855b8511a111097233dbd5993) (s 141 (k 5 8 4 5 15 0xc6a2f7810966936759163f00e95946c2192ce5f981d57009f2c2af6b31b979a4d9f57992adcad7eda37af9a574a64d0baccdf29d1f91f1121ee5978b93faed799f65be2004c3aacc609f3fa48721765f0238cc972a00e47ebb59a89fab2b01a6493ca447b46cc166f270e00d938704637dc3ed6633cc9f6bd6075fb4259ed9a09a633265784a242c6ba50e6d2771a795287080eddacd99e417ce1ceac4b34cdfe407fa81f432b6da07a502757d023266ced4d22bf1cc6cfb3a706b9e564307686decb91b5797d3e01eb97c25b27e2cd6af36b8264a5e2c2a93c16d0ad23a30cfea55d56c39481c39ca44a14abef5271201e2d4afc763) (k 5 9 5 5 18 0x1199afdc6bed51ced42680d69df286c77c184d607c454999db16b8bf51927c1871eb69ac2565b8e689e8c86db656a9aae9ea483c1aa7c3315aede52075531bf3d192de3cce634ab61d57492be3257d5394dac77d6297a50ce06c30494900e0b3adc034ad18570877210482d2cdf53a9c216ec1680137301c1fd78f16e074af1a55f6658fe1580b32aec609cac22a8705ba55aecd45bc66198227e540e899988e4773668d359e934911b6d2a4a66615d1301b697e41c466cdd349abc1c291d8d543957c81198d16a2d838b355c023eafb3450b835357f8d5606034e022df328302e488c09aac2edeafca19b1cf0663daf33845502e4cfd7d49995e10ab65ca318668b25be34204ad0b1acd285f32ecc208e4e15d7609e4e27ce64f84c2b0c89e4e6ce964e39d03d941fab099b10662969b086199382daee8c02ea12c1709a174a8483ec3a29857e6dcf20712fcbdae16c9c28c6f66a36d4e958547e6bc1d640f4bb4ddfab9ca70c6c34d6c7eccf33b7b705989614135d8670a11d574b07a5027d307d104951cc2689e6cbedb5305a20cd4be59a73a59aef3b79b7414aa02b4205b0cadcc640f9e5fed13c42705b867ea72ddcf89c467166347c8ab850bfc304628eaba594f5613a5a2664e8679129649d2facd971f57d039032f4664acc77f2c5f3f8b82f168a64e4d233bcfd72af3e69860a57f78ef2dfc6aa1cd3a3396a9d8755d8dcb))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x4000000031000000004000000000000000000, 0x200000000000000000000404000e020084000000000000000000000) :=
  (s 102 (k 5 9 3 5 19 0x29752192a8c2b893ae2e1c872dd7245ca7b57d1f06c425ed6192a14acda190d47acb34512e4719a3c530e2b5f8071481371f90640e14c6ba1901a4d71e40bbb9a22e77991a8a001019abeb387fa026078a4f38e70fab8f2c5dc267fb239d0f87998a28d26866f36e36399de19e674333208664c522b4068a3404f836d1601f840d10210d02d26d9664f32a3d1dd20d1c3c461eaff024ab6785755e3e8966833c95e3446f07e019a35fe85b81d419347e523b1f2da3d5ea06bae513a602af71aa371a8cc6bbe48ff5c170a4b6822d01c1f6b496f53dac59c37cdf723f8986eb99d1a6ea9cc06ed0134de2f3247f130c4770b322bb4db1ed391924669150eb35d11a3f4dd670ecb614c56d5fd5398a6e36c7414783b9bc42befdeb9e2c3fd316d62b6bf711d759814d38755ae409913dcf122b0f76d8e1afc7a0d56dbebe51d45e48bfd78962f87a37543b1c8bb65b1375e240b45ab9b1a821f0d1e380ddbc811362fcb01a45e537494a7734dd9e400a8619e391252c580dc66307d51864c322334813a68b32a66e0ab48a41864c8430cfd0b22f1251c0c9673178928e0f24ef2205845ef3a3f1f6d022d754f960b6060ef7a55fc5f715b07c0658d3548d7fe316e30ad946ac1ac50f3634670b65d8bc5903bdbc79179d86c0f1027f5bcd25fe647d39b1644d562835418868e34ccf3f845eb7b65206fa103f2ef217d9017845838d78d8c16f931113d192e16aa62b4ed2642cc26b373a11394e80ab1828ac2906e9f7b362c48b0cba1e0f36a4d49a046a644d66c0e942845cab62a583f40d34c8d7962b7078b671a21f0d0b) (s 94 (s 138 (k 5 8 2 5 16 0x46497a9b0dcb07c9893d2a1788530a4670583e7f65d7440cde3c10b36db04b4ccb02110bf5db81c872973b5bbcc2b897429476aaad87835db1dd56ce4b6cf1cff980db3c9d11214e3e67b682d3c6044e78a95e17c30b1d0e2beee66b3e0c29a560350ffefe36fbf9192f4627391a97a33f80946273ba6736182c22e5ee19c9253f42d06e48765acc83aedc5bb65599399a6ba60902614cf3c724a3109927c634dd7c19d7221859f6bac8841d5769e225be343d2692df1a01185763d44a730da8046d36b3fd5ca7b1592d9a685aadba0b381913) (s 124 (k 5 8 3 5 12 0xf9def2979a29b12dfed159ef457dbb0edb6ed4d3ef3779df75f93dd298a6fe9a20c9a455874d6b0d19f4ff99277bfd714fb4db6ecd38a55ae22b8ff4d76b57fce399ad03c019d0337c4a50b2c119f4c4729faedcd1214d5b53d4ed67ff315a28cb0efd78a63e06ec98f7518aa736c1f3e1eb325a88333b6f9f3855f6dab59a89b0ee06f3770467d3beeb57c5a73c0e92b4dfa7144b6fb24b0c0db564b59bd5f6c694b7fd0d9e0866af799e50f3e71f59e2ff724a3c30373cf8bbeeef7549a7ec37bb77805d539db7c91fc57db9e734f159be07669636ac1853) (k 5 9 3 5 17 0x91ba77cef70af13098bf0fd180d43e7bbe7798570911a0373c8ff9e240b9663b871cf237cfa629c70923a0326d350bf9b0cf5b54fe60b679e46cb2948be39e8d33e9bede46aaf993485641ab81a732db0773f0a5c6796c4e7737bbacdc0dc73d182c0226d4df24486f0bc0c9d66c75de8222708192de2eabc5abf929f3162138d81b67f1dcde1c3322b9b64b6fdf66dad7c56ebc2a9c0e33010ef9f1836733d148c8b7285f178acdeae69b166763b69aab6d6bf3ba8188f122c9259f2f648ac88b253f8a40dc68938b42c8984d428ee3342bf831f1d190582dba1534f006690d02eefb075a00ccbb28db81faa41d59d5a26c7adbaf93c7e9cc6c335bf4c74f67a164f581378ed590cb29c838cdce71c1814c89aa7588bc5a281dab0ad06e246bf54d174e93787f4c1804cb6a6607c269b8c69a0daa06835785d655625b2cd972da59a518dab2c9ddedf2c762e2df220669a6c62063755d5361be98e6c356bb0a8de776fb4d3852a5ed62e9555c720699a6cf55d53fe6ab5cf29b1df15571ae8ab921926c755c4daa6a74378d5aad23c96e110b1a28ce3e369174333be45636cf3020b0b995f6182c021d30199172673ca1763d3e08ea765dba0b361c30a77583))) (s 62 (k 5 9 3 5 20 0x2af915f59fee4c9ac534086aad6af0b7503a139bcd9c240fb4d6601cde25a247fced6dcc3c3229aa645d3988dca2308ea356513558480d9ee5cc24200f6b04c937aa8ce9bcaaeb8a58c1225df14519a770f8a70d4eea26f2ab38734ca89bcaacfc901ed643726ab45e28ab45df80a7caa7fce168ae17e7353e684560d33544c0c125424edb5d33cd9d00dee35543ba1049a287742553bad3984d60e3689e34668d01dde134a700bbdc805a8d298edf1093a71e81b72572735e1ecae711379b74278366bc19d02731225a2e9433a0459bc4b51f576b6e9e46dc4857ea8e0346b6285a8dc04e413a309a8cc86090ee42cbb1d1399afdeb354f1721338a63dd56726d446daee16df685b6bbb2c062cc55786dd72258136daac2e1b06a16de614f896698c6db4868934af17210dbceb56259937cb90494735c8e534733b1214a15fc768b3122703010ed47096e6ab81092943c0e088965aa89d9b8666bc7109d2a573e20d894bd5bcd8e45eb40cb0c39910d9a2d45a638db135c74791df7473e698ebd0eadc82b70f5ca32cbb34fc4ac96957232495073b18a99ff341aa46d923e039301e0d9ca33005def8a3fc8ad9c57f93422e4664f368efc230b66cdae367e669bb3b6d1cfd0cf990c29acda49f086a0122e0c5ec38615fa906f36ab9561adea647e737896d9cc8b70cb0c29a4de3c869a7539882ddb5e4cd691ec992d51f81aef96254311a2dd4fc44415e8844f43b55e6fa20d6db48fd9b6c3e789621180db3c7c1a44cab663a543bcdaa5b62ee235f9df60a694c5260268973544baeab) (s 54 (k 5 9 3 5 20 0x12b2cd1588580d425015d1c950b866b40e6b8094e996da248de639fa1a3e9c19091a3ffe64377bf5215bb06c840b3021548c19bd788f9f06cc15a432a3e63585314f532d1e4737e6429896ca1dc84de937866cf53c9018d6df759a78ee4c92e7e2338554d1a216b933f0c3950573675663526a801b930cd175e6d644c068d7a2e3b4a97d829a53accde67c5a3cde25daa66289cd45bf77b917fccd699b3d39a16d991a9ca1c248985744c7681c16adbcf834e66dde074e6e4c52ea14ea858d094d7d5c2d0a4212559bdc914e46a71d66f12c6b91e36ae7f035cde6cc15c5171ae94cd7af551cc2da89d5430bcc6d652839bb2c16bac9d1eaf064b640f77ab81a387f20e66a44c6b8da676e573cf41768de1ccafb81897e37c8dd7af5180cd879ac8b6a1e64d37dca87cc6bf5ebe89c321853aa7eb81d5e781d83a55cd917dfbcd45ee8ab14d9aff3c522e87d1771a01c986d8ae94dab12e28b857a36466c1a6491a36e242984ef08b36e7b46f1485e054312e47cb4b285dd59739b4386f339a60ebef158a3a278ddf237c1b3c573a6423f8312f6b9add4d4a999adeb8e73a38ae521505c0e66a52570505818d73b59bd0d69e66b98f5482af6a7debbdf31ac5ba21f9e50f8282192d918de6e25d591314957be45f37a2dcdb1590faca849c81cc29bf3) (k 5 9 4 5 16 0x2a957e6fb521a63364df75890677e8b92afcdf478a1b31291b64db897568e1f44e5f819b1b4e4335539acd67bdd755be7082aafac8d669bca72fde68f8d9a3f57c38cf030378138cd66b2d4aae8664c9255d673269b34f1e69d0cd953356c886cd8334d36fcc0614ea6c863af799b779561435aad2986541aea66bbacd989c3d400dfe79d338590f77b97109fe54685d13f5b15c883b4ab0900cc9c366fc2de2d9f5203225d6e4f468d092b1086ceae926714813c68b9b12be4a8cc854ac0ce81e25c8f06ea66b149569bf0b775a92acf815e8d94d97eaa332639c957ea64e0a87a993d121c3b30c6ebccc3fd15635f269383abe19e42a8be2548a8f875644c29aa927f945f1ba69348b3c2d54e6b31be7d4c6a056c562587c37c927418cf9e324c1614fe6e12cd019aaf3051ad0de6b419acf068cf75866e986cd62582d8a0459877c1b231db05857558ed10eef12f14fd134cd82212d72ff4ca8568e0006ed18226134c117e02cc6dcf2898d37cd97de0862af96db3be4c00dc9e8d30434abf4b54f6bbafd710bd439e4fb599b05b6700e4c4bfa9af3297c112df396da266bfc1be46cde15c2135a6b95ae24ea17d13859182892d3ab819cd0ab7ea1f9b4afea7e675984bab227991a8be6f2afa0e614cd48fa4cdebc91c9076c835a835af1503c4c5f89ea167c3c4857faf66f5f37e3d4bcf6bc42bd120b49be3aadf9bb3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x31000000004000000000000000000, 0x200000000000000000400404000e020084000000000000000000000) :=
  (s 106 (s 130 (k 5 7 4 5 13 0xbca2b8c16c0d72cb449cd2d6c576926ed34c9ad342d068a914912b34ec171a43c49045689922d35481743b0fabbcde487570bde15c285b931cbf7848b303ce60013b4bf79ae4cd56df6a2260b751a04d860bf7e51da4cc09c568366837e5257d9125063c528e471b40b892493fae6487c394d065a479a624c311ac447c0a3d211aa74223c284b4da6897b5a75b9391e34063) (s 140 (k 5 9 2 5 16 0x3e506bf14ee4dd2790191e59c2d03d4e4b40f53c16e9d3a83e31f46e851c321f2cb77202dd1b0d3c944bc3341afce2febc6639ce0da3e97392ae4716739e2db69ad3256d6a7e6bc21a881c10570b7cebb6dbe65e9c8fc40825d57d65b95355a24f46bc86775d25c6d75ac77a77ef0355bf5e95f98934e8b85ebfb0c126bcc1f17c983be78b52c954b07d7c96381d468168ce4a96f40a4351c8ef317a9f8b53254d7903952270f178e440b5ea58fdca90311d2d452ae2c5a456130bc5b8a24f8ebc11c332522190d2637ef4b4a9fd68582a882e12a859ade55391305f0b4db6bac1381a536db2accd6ba8dc182d7ef032123c4829d08d0a1bb2d2da45fe982dd3bf3e2c14a436419a030a7e703966831da6734c85da55c16d7feeb3f381a0cd243c70e44322163b50f92e4a641630d18ae2cd317c0d462b4cf2c3499e5984e296682e1351c42c126b35f9f0fab) (k 5 8 4 5 18 0x14365b92d7e79924b9f4956bd096eeb769d63fd3126e923a52f2670272066e9056842425e2bc1a9482e0dc88a9ba51d212ee946efce537290af4b02202734b5af5038ad79bcdcbcd3617faf69b4fff7ca5af0794da7f974e5395916fcf16f6d31c3751aa3dbeb38b91af7dd10e625b8cd33b93b4e99e1b8ad0228e2e4769ead87a37aad369e2e19230668b8238ad42e091f600c409c8c8b69b27f015893d9a4c820577f975e59b2d79a05df92ce068b6c59eca5096e0b40ba57560cca9e0c95e6c3bcdef82473b0d0c7725b6ed537adc98e58f8305263974ce0ca98e50ed350f69a63f18e70eac43a12d009de4039c0b8d6ba0aef38a05def1ad90dd094e4624d8ba1b8356c77b0d69ce780b69edce76db7af66c77ba41754e37ed3bfdcb374f09e73b4d5782f832a6e905b4fff72a67b62bc0fcfeb))) (s 122 (k 5 9 3 5 18 0x634e821b21dc8e60c69d2475414e33336049ef9e8c1329aa766c304c6b2d9a6634a2aeae5247ca0ae24e434ed5756134d8ecc13d7ed0ad91d5603adfb84d36ee4826d59ad0aee4f593e5093d6934fbc80acc6edf75ca95eedc4bbf2ab95e2d23a820d72da25e080ce541224ddba65fb9d655ba5d3543ae088ce698a85709a7591c7219c428edde9f9d572361429b2d3af407086658cd93d50574666a25ddbb530c8bb198d12e740966e2514548350685e7b4c735e255d56ab6d303f2ecf13f30695154a40465f892ff6814e958f55957233dae755b036db838aa5108455f5665d25b6f5615cd88e08a4a91a0d42fb3c90c86d9a64ccd3aece6f35b378130624d668973acc6ab4849eabc8ab3512f7591635c2a1c16856297e233418c96824af0e709040c31cc5e5503eaef30772788915e54abdb68d319a8cf9235f880cd33334cb88ab358ae07b5913d9bb7c1c187350eb5d4b6dbc7a9fece57922dcc673569813950581912331595e2eabd2dd7ea89926789b2e80ac1d6fcccb74937aaf042a62b65ccbdb6504c169d7d5fadc6fecda3b2d33c82677b4cb136e6df675d5361a566438b902b23e7334f884f32a354d571248d0bb3a42b44b87761aadb3d829759b475379282cb65482f038ac86dd719acdf4a49ccbcfe46c5fe6790a699b21a7b9d3cc557195a609eae9fb24bcfe46fe266cba8699e4299d6fcd12edee8c690d919f12bd212655a53) (s 130 (s 131 (k 5 8 2 5 16 0x2d5f9cef81eb39a35da6cbf531d281dabb6f9fe08285c91ecac6d41cdc990da388d7ce1643f00404506759b1b5ef23c5e74e821744d12c765b9de89158576daec1ae45db48e08d732c599e7b2438aed69a449b0d182b9dd801325ac71658a0a331d573b7083bc39dc49c9179873816434c8833da7b62859a30dcc91474e3317b06ad46cb7cb8510225ab1a219a8b749a6c9ae45d0ff69178a8e993a23922f8182629268b128962b3a609c58ae8685f574b6a778225f5799ba1decc21f6db2ed59825fb6cffa7ec027cb6dd7ad5681c0b90b2127e5ae618c720d344bbf0cb84a2d55b0cbbdd3e01a1190134660f6b) (s 136 (k 5 8 4 5 15 0x4ba435c16893dcb9c9bad095051ec30c4ba268f606998c32cb5c68d1c6bc6ea0a8cd6c6aa07826158e6821744cb680352ac77a0d7e7676a0e6e4f52b340ed4159a9a89fea19d8f06c0ed2e335a2ee4b3da44be012c8b1ca17a95af1464c72c72a28c558e437198973aa272b6dc189663919edd4b8f76b822f187116a0d15182d13d01ed7270365a346ad113e888b45309e20498d78d0d0bab350c81dc9a2dfeeac33dd6234ce79b1e66bf50e32e433e8dbac49000e72a3cce3d7df3060910a752036a5a7e37e6ecd32259915fd7ea1d66efaa33e64684b019cdbbc3225c4baa76912e3499be3b3ed013c5375e0df9933d4b90171f93d78f8c70704f6b) (k 5 9 3 5 17 0x31a7545e961317e66ec32cd766f59cd568172a2e586c1fd396c3a4de6bc52d706673b0ead77a3aa2754c43b619a9192e3f77a8aca99df9689db6e142daf1a98cc6d0e6a5f4027890ea61b8d26817f2c5689e327cd550bf5dacab49a54c08fa5893f5f52bec9b80ee15c722daf68b0c84afcdeb2b049b36512eab70625c8f53b59a456cf3605311a10bb503ccff64a480978230d186381a0965b2e436187368d7c7d5d876db1d58756be656bc0dd215f28860be039d52adaee23746ecf39ea746f306fdf06e0cdb9dedb6f5864ce1dc57ac433e2897b933e289783dac32796014cd8ca25def4f83ffe618e461370e1c42f32192af7695615c66740349a1b70b26e746321928005a55dd78c498d73936e14c0e404e07fe9e6e9e69ea62b8c91e4fb434f0133d4bb37efc9ccbf772704dab22c168d2f82a15b2dfc9df041a65443461ad1ae24949d70452ef3742c9573952d714ad1322386624ff2d447aa826c374a9f2bca1df47a36f3f6db89d1795d3b6d826f59ce2b94c642a2f5a29709abdc634d12075293873c033462a9001b5db769359e216ebac8093f5b5fbd70982629c6e69860d31904c2c4bd56c332c735c217cd4a3721c4e5261c7193391d1699ca84bbd48d878ee496bf38260f6b45a4bfdce0efd7d9864ef63fedcbf9f0cb01873a4ab00e136eb4af191763))) (s 138 (s 96 (k 5 8 3 5 13 0xf215c5ba45dba4555389a147e675be52fd20ef69227ab62adbf29023f35a72a87dd40deb7cdde1449bb350f0af749ce89eb72699ea6df8b62be3e0d43f95070339b24c96cb7449df75c178a26eba279f4b24d285796e85c855e5b3cd96872dd06a5d2cb7eac69da5ef43d1b1d67cef52cd1a4997e7dcf303ba10f9dd697bad7e160771499d02d3f3e974943c06a1e959cd053bbd25f2cc26bcd42d05d7e3edb7544e38d305ac105f74e6b0f65aef8614c46f9c6977a8c898e6efc6ebeb47b6bb77a0a639baf8755893) (s 121 (k 5 9 4 5 18 0x2e48e39abc2bb92c62342bd9c471e8f8b439da9702bd9c864a478173370f212decfe331a643bc178653da641cd4a1ba0dabee9e5240ef05e05988c2b2504e5f47e2d54c6db77078e198243ba4dfae1e31662349ba90afe320dcfab548d19bc0d965508c97ab8198d7a7220d16fcb4bc0af623eae32043385613ba518e6eac7a2006d9de6c37d659f8ac7624cb6a70b6b33b1ff8d5a5030231a72cfa90759d551add98f37b2660e74e99370496d0a7741a3f73ce2b4b7da2fb3e024dd9da64bbe79964cc46416837e9181962d69bd744d0692e17bca2ecddc9d4df100068d01386c848c0b34512e54d556996d53f845784c168e53849c2faac36eb1cc06b9349be7b4d1097b101331a97dd3fca5fe322127537d3e3b4dd1ebb48d7e68543ae14f06f376862b98a4dea705c3c70bab8b12e89fc6ea834e0d396685a28a56b98ea63c49e00619424c2120d19ac5a32598a6ebf2e928791097c5b83fa0273912f536f760ccf391025c4aeb86ce8116e9009396755c394e38328bc0c9692dfa42cc5aa1e8911cb319ebb79a5d634f6b) (k 5 9 4 5 20 0xe9c2e148576e4af585e636a89c2ad3d3a4a7a510ea849ca4e6bf36fbaf07d409c5b751cd14bf4969ba54f82e2ecdec7a2c93a157361b44359a25a5e555f4d53c398974af72d2afb55d6d06c33abc692dc16bf7b0d84e186f2df0814e1c5fb6d948b3ccd0cc69eb49b2df08a7a1693539f4da5bc5e2df18702bc1d264fb5294ac1be900de2fb4a20f467ca6b443e359fbca5d99d093ba3cd8fe4e8507c515309ccdc015e18036a9072cd4b15bc5d3225cf9d530e69d8f332be567e2f8d8ed9990d855a72411a142db7feb842f96e7b65b80f96c6e4e16e6c9fc2355a96137cfa58938c89d0a3224eb363b3346687d36c784d06bdf0957125572cf06c582d9276de3f882df0e4b45d2b4648d170f2745e2f35d19c25166981382d46b4d0afe567e2e69eaf16e1cf990c16b92a6e179660dd42bbacb3c38932a48d868b2cadb9575e1f6b84cb77cb5053c387305a97a3026e9e24dd3e434fc645e0d86f240c992537fb7c82b980e06706d67c35a674202c569cd96fe5c119086658ad31b65e8dd3c87aac96643c3d26cf09a2c21f97ecd06d5f7584bc8833a1513449842fa073133e180719ef50058ee9c646bca6df26741a7ead167ece492cfc7490ae8573445110f82cd686d3ee24dc815e89158cdc38d2ceea15d0b0e34d0a1f344f5721a1c16623966a5d8f4e690e6945ea68d372628a50f21853aa0e2337caada2eabe52cf086341b583654c824eab44897725d632ccf9b0d14573431ac1f57c3))) (s 102 (k 5 9 4 5 19 0x1435af55bc7d2cef15d8f4cbdd29e99753ae0599d326289b5fe44bb4342f1950ae6106844334f57c355b7ce3e96822c6992d19bc3855a11ef933f0ba61cd3c190743274ec33e4554b4553b1eda7c8b6ab5cf55f6bc6afc6f9e97190cd1c018ee95681c86d359904b1b0c69f8daa6dfd34cfc1a9878362ff3c7c510eaf6e99c3e81afe465b0f199fbfcb568d7b8eda68ac6affaf00d6df9a235fca69de40bc67ebf2cced0d795fae571f11602fab469886df9a8de1a5bb02ec14b03a69faa1ffd5e10dc646b635ed3e5cd301a233489972faabadaa65bbd053026881e670429bae1c6bb55f56a439c3a17e0698e656abfae28e9f0e548956b0c926575b72fcc66fe6fbf0461994d31a7e5f9fcf0febb1b4de2edb6e991eab586b933a1013d0a415ab78fe5a678f4c9178ed71f2362b7e6334890f05e218f0bab430159d3fac898374b35870d329942c8bf21aee6f9f5435f7cdd6ab70b6eb62effa6ea192ac0373e0222673235f8785913cc3004ea9ed6f9abf4e7370be44c16e2972a64f0bb4402715824402e098dcfeb6884cba8676014ce0422c54ce80c9b0e724577e27c8c6046db65fba326b4cb6cb7a2227c828c7a5b1624e962996e9ccf05ea49ad5d822c699cdd38a42b69468de85d0debcebbf731913faff361bcfc4cf7becea0069cef916fdf6338476ebd1992ab3da673279624dd3a78605f298c856834274d1d1320198d720b8fab1a6c5953) (k 5 9 4 5 16 0x2a78ec38fd239bf9d391f87348ad268c75d9dd7ed699d082934f8f6b74b8ccd73a71e2bf2c924489135cd5f89bc76856e95a6e28133ed6368a26f2c10de2dabc88ecdf9e26d2c3868d9f47a534f12ace38e6eb47a494c6992e355c2e822d3319d1c798c6844ce6bb716c74b3c6aebf3bc7ad29d8d8e71e340afeb1eeaed027d767fbad782c0d64c927348ba53b1acdeb1a42dbeccb9c88ebcd37cb8f067ead6755ccd9af69d6615c667305e6587b4a32daf7b4d1a7a5838854331c9d0e40f634785be503c373382440ac99f96c5c260bdb7c8f8be93a7e242f4a41706695e65a82692a16608998dc6f92cd08954c49b973e9293f3b1cad9f2a05a531a62912e2912e44d06c1129fd7791017dd1cd1a60b7a9d9a381f2da75cd3556ea67f2c9b89322ef53f7bec35ce6e57c8b7975504d8b25bafc0cee2423f46c704915caa674f529a60bf783e83044dd3b9d6fa4fdf4645e251334d60d7489c0e141e7d2ce6ba67ba0d4b4a634f11ae87c4a96b2808dd40f850302bdd28ceccb84ef13235d062a67321a6ef633d32d86438589a0c828cf9093251a6e325226997e0d78180dd5d68ae8c98d9daaef709ea6437cb5196eacb5a886e740c2007007a305294a44c560ba168fab62cd3d3586344ca6469ba4cf757461cd319a2b619b4d1a6ab7881991399bc465094c8d321ccd32606981f100e6681e8756c5e0e59953))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x31004000000000000000000000000, 0x200000000000000000000000000e020084004000000000000000000) :=
  (s 81 (s 127 (k 5 8 2 5 16 0x59b8de93ca58f51852ed0a7c0f32784a116b856d358f4a05fa5f2c112b3cc9d0976aed867f415ee42928358f32da44eb9cad5bc893994a1453321a68c1585527f54fdb8fbf79e68360854d8b2c8b79bc6929428a60b58b8ad2b86850727bb8d9cdc6e7371a79c162986717b1ea10b1ef32e29158e4cf4aee3b71d9e6a4d36890a995f72b8eee2f4c5bd8f2230cab05b0c93a10a69bc2546c58a413a332c79acd0ae390a217c321a65170b0bee695f2386e8b57adec334a568f84b3) (s 79 (k 5 9 3 5 20 0x17925ba445c4d15d385996199da67f112be9afb579fa497e278cf10ef134ac8b04d15f7d1c8d26994cd8a69ac5824cf1e7a315a67df2e87845e2de48829e961ccd7469d3748d6d514f48a5aaabba22f578bcdfa4bc723bcb2d5ea871ebc609f2e1e847abafcb99bf7e3c5dcadfa34d8b2278bab35eeda3ed6c9eb91a2d1cc8d6829a56e99a393252b5e28f86d8fe3245c674b33eaa56ab64f1931ad0b301b6bf0dfadea31be812de1cbaf46c313ebde84609694f6aff5cb5b1fdde1bdb0e4763d63e255f5ca519e96b029ceda29da855cc082bc5bada6d8fc6feb780466928e0b71b25199a4520bbd16457e4bfbeeab6ab92e6b2cfb029cffad96ddf74e6780e8869ecda1378d08b222e699aad95a4bfb1dcadcfd09167ece4e4368aaf31b0fd35ff86e9b60874f4397e745d3376c9cc6c5e2bd5d78e9c00e42b51b8f16f9e0bd6ee6321a85ced45d39d343deb2c9de4b4ef726a36ca54f2f885092e0e614d66bedd3b831d57c3) (k 5 9 3 5 17 0x20d928201e87ad7a46f91853964f65b664f0af574bd9a4494421e518e5f1f57df1ae5f1f638cb65b20499e15873e0690bd0b1e6793ce9d298e40e14df6b653265a5615c640f85a725ba3c879daa566782a5e2deaf0a69315865ab01b8dd0942df0b61c8f12441dd0b64d1e178e42f324ad53402fd2c161b8d46b970a0ef6ca93158474126581f643cd0be188d32e78a5460b676bd0f5a5358644aad4016e3c490d4ee05a168ac7460de0744ef1bf0b9198eb207d07481500adce0ae21f3f470d0b474383c95f5198cd60073268dc2b3451ee0e8dc35723966ab576df09325a666992ed3335cb77edec7b8fdf3ed7783846fb716cd7724ad78b586578b4e76f01cf9ebca7d8ed16787aed627bc6a46997ad1b35a28d3c3c52452332c076b40521b56b89e16b0019605de5eaf2f575e2d55b6cd2b9499eab6e9e2d9aec3f2d19aad448b4cc0da2b5227ae47949580d639cd72ce688fcbb2c96a531c184b4e6f0cabbceb1d8bd54502ec9cb25a9df95ab0bdca1507ac732c42634f46a165644f6b1ce2d5ad3263c6b927ca45dbd1679c9debba46729f4d3f72bc5293f293b0f5626a91ef25b1dc6b91e51960339b94a00b39a7376f515c46f63d23d8723b2c5215c89ba5bbcb246957b2c3d84ddd921442f72ddc6f73df8bc546fa4cb7eb14b163cae72913ba58a4f9e68b67bba5d3c7f53afd5cd09b8e72ab6ebc9739ae0822605aad5a9eea30ae0b))) (s 79 (s 131 (k 5 8 3 5 13 0xaa3913e8c69f964d570b12f9c5eb344ec30a74ac7d90a88c2c3244fcb65c679d1c56536692b0a7d594d1dd8c1bc880a15c8f70a1cb21b95f4f5cb73b9a8c65d1a8d16851438ce998eb68a8d203d7b5867404d01c5156dbba33af8ed00e6b5c82f515cb00b6cb9491d78a38dc982ddeaf150a7e096e5751c16a4d9c3d406d7af2a2bc225dc4561ecb546534149729016e35c6f5de61729dad71e56c99a5524b13b71ff2e04f7db7e2b2a529ac4682f977ae2f0a674d0b) (s 121 (k 5 7 2 4 13 0x15ab5c148b45d03461a942b015a8cf42678b957da81a9196994ca338562febd2634651d42567d46a1049b0d33b7f660854c7265c0e1217e515760a58172b3982d56c7e0419ca51fc4ee986b79ac1d49681598a562dae573bc1393121784e56dd0d746d7e54c3cb947c97994ace6e2b5e06239b05a17a161654eebeb9c85e8435d4b69bf47b5cbf629193f5c4f983455f161b16e3) (s 87 (k 5 5 3 4 8 0x2e728bc354acf6f865a95cd7f453dc5dce170cdb3f5a96a366f524be468ffeeb8546e3) (s 106 (k 5 8 3 5 15 0x1db56b8e48a2b5bec7ba02a4ba9cc737f4d5bcc5ac37450ad96a831cd713468672a8af4bbc8240b328ab5bcf9eb7ec5d6f4597ce6bfa5bd66c12069508e62be4df85b2e5146636196d95a17996e953c577b42a6ff1ee747032db05829d00d322ce0ef6680e6fc2fb233a6f01bc5d8653ecb37a005a67eb4a7aec6b374c94ec036580e46a2b3ada946a5f2970e9bce1a74cdd93378d099d172a57933b36b64c092b163d72aaa2c2a619a8f35bd59d477ebe8a7e85bc1b26d5c2a8d5e60a345e8febf6b1e092b11a3a75e00d566d0e94b5be1395a8e46b36580904e5723e1b47e5664084609d7a2826a0a3b94d5e6d7aef2c5856e3) (k 5 9 4 5 19 0x8a5412dfab7d9e7b1c59fe6bbf9f0503c6735c120539c85699f66e347ca0a156f0aea81a67cfdad1fad2f163a6658e5b8d15a326c772b57b95602196a8e198676b0c9656f0af1c169688734fd1ca4cf299673982e15b8c07e982e4c73d1f797ac101b75fda112301a20af0005c4d1a39f191a3f3a3dc72cc14b2f523c22d6d5b168cadd6b1ccdc5915d8f59b8b14f01b05956b7a4d0a8be14ab11d8d0be0986966b3b4afa25e7a207b40342f01b6431b8d56081666dc703951d8d9a35a2e2e7466ff4558794c52e723c1ce5382c16c2a3d1ad6d965bf5a36582dc18d8b3da8c8640e1a3de0b29a3c3a4adb2b356f3ac49a32db03506ff3c263029b8dcb1afb35b8e96346b852e0d7d356c9da4ed5e70519baf47fa4ab1ae1476e891813568a8ad545ca46b7db3595fd00d46bd08d1ada92b5ad169664eace0919ce664e9c12135558e5d0f32050ba2460971b572cd934c26f1b4068cde558ad9be42f394f8c46a574971c11a7476c978c5a90070608f49588d2ac6ba52ef6409718384dab0a68ab7a2938aab70caf15bcb24679152e7040a7431556e43d1592f1814e768de66fbc5bc29231acc78b57d0bac8be565b37a330b420532dd1b2d51b93))))) (s 87 (s 121 (k 5 8 3 5 18 0xb209caf1826eb040ae9549543855fd6234c26f892da695f25c331a59423b73a596ac2c97159d9965974372c7394c44bd96c2813be46db2b5bc795430b77ecc32236268e19e429eaebeb9ccb14b1278b768c024c6d3c5ae4c72bc920a39256c9052b7674c26dd506239665a73c523d183b55be51d71198d827e7284ff49b5cb826b3550a12705ea927cbd06329b478ed123b792caff3140ab7ec52eb7ae1609a5605c243608f5aed11759254a59fa58ffa31b2448c902e14e1a56e39cd321fa5a7c132e5b2d4ccad96559e4289b42995fd70592d0a0cde1a331e13) (k 5 9 4 5 16 0x4ba27ea7bdf6c10170b4382729b03ab1eed6fed327cd3e9816a3bcf5f04e103def354e6c9f3f4781e63bd03c96bd7058b36a1fa92660f7dac2d4959e65cbcf810f8fb227ea4eef5d2e8c86b9fa268445535d96a34cba910dc3fa9c8b9a2b9d4a59b4d91bf5bdf742350bc1305b5c2e62f77ae6179588de1a56aacde0bdd18e539456f744346ba9df83856e53b72e0b59b0734c5189ac7253d5663dc7fa443fdaa6e48ce0b854afe813bdd88a1efcaba5638cf3746a75d59bedcad29470c4714cf2145b4a768a8dc2b7984dada4c14df2db3c29441747c2ddfe7567bb42fec8f00f56749f385137c25d7bccb6ab2ebeb72d338b4af68347f7edea2312897777f8cc692fe8f85badcfa50e2d51f74c58562321b94c9f3cb99a6b98f79cab731cb19244b9e2f7688f1a56d9f23af5b9cb87d588db3c124decf0485e09b2cb9b9799b2e1853248514ba1c285fd956f400b25a6405b1c33e8ecb52eca72cf4afb38c13d2fd7078ed121374aeeb05dac513a3752bdaa5c49f5b1417ab629f939127695bc3925e93c4cb6d92d32aff3f5f9e1c97a12b7add58817d65db956b2e72d5c0fb25676b0a233c916958adc685eac02feb2dac40e2b20592d109a37ac79a53)) (s 85 (s 121 (k 5 7 3 5 17 0x1522754fa4589cdb9d720fa116d04ee040c4acc20dc0ea73acee07c9325e0cc5387897fad897699ec94e60c4bd8be8696b9cb77a0ebc7a2df183381baf9eb8239cf2d10c964b7311ace0605c167b6c3bf5b1377e3e0f52c568732c8d3cad235ed3258335269bd5d8becd4d11a4d93dcbd367899cb2922fb0308fb2e375988a18334ad16d0f4b166371a2e13) (k 5 9 4 5 18 0x1147265dedbee4bf2ad0341a37a2bd6ccc08a6b77051bd864cf75be619e2d99815aee60fa3f214b9e64eb98ed29a65866fbc271bc91970305f233f36c0d99a8d02c463cdd632cc138d6639632bde95dcbd2cdeafe0465f1156b77649775af8b4ac15b2959966e2cc46292bdc6cd7e48ba35add5d68f1e737c0ed6c5f8483aed1adafa378b621960ac55966f74ec33d886b6e6bb59b8a59ba65980f90988c2943d2fc62916fa376bb134b876bb134f66f25bed92f598a9ad2d6b71a0ac5b8dda50c529473e06c531e6aba166eb229b169703518ed7be58cb5993535d6895ce5bbe96a0a6aad2ee0cd2fd24a6d95daddd69ba4c2ed2e725b37841ba5fa484e00d7535b237cd314ddffb294c72979834de1169c09662958b669b8d9ca53d9a97cb1cb92f16c0c9763926690842743aa69b7c94d1ea2b760a04ca68a64faa2a6632c94d7e719026cb6ea8753dcb72401e8450a9cb3afefb29feddcca7343d2d8b718a9ad734a94977ae0f31cc1d6b4f81af7b2996292efa4b5ad079a531cadea2b829fad2e58c5a964b53bb56a9a75dbd5745cb2e9c0124d4da23c55a06e9592d13bdf2148aba574df78e2178157b72fae944ee43cd29eaa870d78a80e95c396c993c49d97aeaa9609fd6c5aa4a916a97481ab4e4ad30751b2592ed56eb696b4fb35ba684c4759a59e2128b72e29bac6457b5de812ecb76236531932eb9b7345b84634abfe0b9ad6e369646dd55f2925ddf3ae7e0474ba515e964f7e39665e92e316e38cad6d7518d7058a857ba25a274bf5440f3b6ec9e97c6479b9635de5d5ced7cb3f4b9cb2597e65515d5f6183cc46c5873)) (s 95 (k 5 8 3 5 18 0xf34ef4be06d8dda7647ad2bce50b9ab9664b942f655cd76a81dbf4aa55b0c5744d4562329b0790764f61973d55da4484f7689eb9abc4e143b33ca8aeffce4b85eb4ac6b2c8142da1c2c5304cd02744d7d710a68f12f5e5a66b01d05ac868264680d6b25bf41feaf0cb66645ea950f7b9b4ffb1cb795e4495bed462f331a9798d1e78e6b85faf547be8c470f5ebb64f1e233327aa97b2a320bd1999ca33326a36c8cd62c86b9fd7a8dc63598c26b3087ad7816aa0368d3dcd6f026e7ab5457c03208c46881cad7add824e984d0665965ae7b443da21189038b56fd13ecd2e6031af32880c4e134146bfa02dab22c12ddc0f45b65c6dee171471b5f680e94790795694a04714f2b) (s 89 (k 5 9 3 5 18 0xc5b8df69d7cf0a38c12e3cf24e172cb770271917e5aace7207925c7559266b0190d45cf55c670ba1dd649a0e7824ccd6148262a07885afcba4cfe185edf0e66cbe927371cd663412ede0f8daedf18e5f0fe6b8e8e14c6b4a45036b1e94039d05205e8c1207ade6ae0466a97e8710a599bc46c971b17c0068370f0213c5315c480c06c0d11c5362789daee3649a4d32ebbb8d19b15f83118d9a70ad366644c2e09cedc3c4f5cc4e1f99ae62732f96c2897a7f8dfd8823c3f29ced249a774b93f66c9e7455926a9641e785ee62b6bd734e6035db8977e2de57a5e8c04e8c1479f002e86c974533d6f8acf6a30aba7ee1f6b6bfbacefc432d8b4be135f4d29b24c59b5c5f24d92e3ff59a67b6649ed3ae6d902dc63586d03d96a7364b0464d7b7e2d82f08dec46666346fbab66acd2c86ddf6fd8a6aee94e635852a9c743f1a2d661724f8db57d1614ec81f64ace09cb0b62b85a9ce168f5601694f3305d568b9a72b976c816b5c2db38a75bdd3f45cdda9adb22cc068b30b6cc93f38ff4e8036a8ef02c2f86093bec849d661df6445b25ad3add9c57aa25ca6c57e70227321a05c160a2f8a6b375639ec5b4e09c6359a64ad869aafc8cb413e7ead6643449a7301aacf3f09adc2d61286a3) (k 5 9 2 5 21 0x1274f74cb2ebca0cddebb74e5cd8e948ba5ecd72377e5ea4de9c1bc0bbbdb2ddf2b6cd2cd0dee9394eef05cac46c745bb98a777e572dde14dce522dd6231ad29a58a4a6bd3771bf2b1ca571abad2bf1c337b1d2976e97e751a234a06a371aa702bbf2976a2df3b8d51ddf94142e7a58a6efca4ad4bbc95e945dc40df4b5bbd022ef7c244095232c6bcad1a7c45d52c7fa62def560d52daefbb514cfc25734522fbf30bf188d152426aaa5e02576251dd70582ddfcf41548b1e789966b5d6d2e11ec70eea052478a8de65a0d539d7f3dc70dd40e2bc06b0ce2669c1399bc751b2d0eee141a5470cb9b0d96d1c8f54cd70d1689c92a371a5614c93e5f2f65ae7153271e28a351ae3546c311b931585af3a49ea473c1372f2cfab6c8edc3d8675635081c518e5af50235da27626e5eb2271c865bb88a2c72193aeb89cd6b1dacb6cb727635869d763409eb4e524efae09c9692de67c329a8e9477ae445b0019b91d75cb2e9589a533cb91680b8a9178522eb7b25c9b17e324e8d62fcb9a85a2462e0a30190df3bd3a5d255a510df2e59d0cf2a138d93bd6b1aeeb01a2722e79bae1c3408bdd52cdfe78daddd89e7021968b681131ad6bcaf6b)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x4000000031000400000000000000000000000, 0x200000000000000000000000000e024084004000000000000000000) :=
  (s 81 (k 5 9 3 5 18 0x13050b85aae8ed7431324f8aa41a655b84dba12b6e146271b4b96aadeebadadc2ef6ce86caedd06134d6d0d55ce836ad322ad58572991a35bacedb356e6b75b6da5aacdc6ef3553123f9c771aed578bd8e730af1a65cc298cf0649dde5b73cff2d469d53b705854ef5463b9a35887a63b9a43d2bda9b2beed3d1c8c8b6eaea2fb3593c33dda1b70bb219e90ff09d98d334d576cd599ad5eec09acbe7aa3186dd3d0e1497f23b665ccd3b270a55a3c84e66b78e34e1a3c6dd123aadab75ace95e646afd4c6c168cdd72845d18537c60084a6e188d6a1afa319ad4e30a674d95b8e7423ee1521326c62fea05f8f5329b6e5ce10a3e5d7a3553eee0563ba731515ca7cc24e8c69b56e4d102da5ac480201b4d3e4bfc222e03d46bd9683456b0a649a392edec3066465b220e33e6699ef8314864a80f9c3446bb138f466b51b831d4f98d5efa6eb34e2d55f4cb2ad122688afb688e399e141c3392afe99cf947e2c123ca3b936f5a22e36b551c369953ec2db84089c78e1ec5dc83fd62e21064036b91b98b3f19a75b86573489823385589355884e492b19b75a19a34571c8ceb) (s 71 (s 123 (k 5 8 3 4 15 0x9497e7358be481d8527d9b101698d0a1365d0f85c25e87358b4e7a3d481d88855b5143dd716630438608614cf25923d822fb321c8f52998390f53a901a290ccb54fb33e66b58b826cb9652897e2341a297d110e66b031f2883e2042b67118bafc69375ba9013254592a6d3a6ab68a4b81e6d33ca8d4a9b458adba15a74c36b5f45c0d3274b5b27dd28bbee4406634d578fb9a2dd6867c0c16da8538b92f075bd7e1578a62c2b) (k 5 9 4 5 21 0x3378e45d9709838519a45f86894ad125dc4b0614d86db3823096f02270a919772258267dd7c5a64cf3376bc2e0445a33075592d0a1cd5a0e75342924d26b6d5268bc7956b7a141615ea76f2dbc5ea48b42250a69378f251222d860d524459bee8cde9c8e3257d1357a95ef4bacd84b6afffb7b857eb342f13b78708e8574459cd0a05e934eaebe2fc65b4280dfb6eb733f978b466337876aa9ae7d47a69343bc9d1bf0c19f355fca73aa350ad49c1184aaa274190d3af0d1615ee70885c24ebaad16179024f1fca57f5341a7399a6cd5235d8aeb227e994da96a6236c716fed40b464805b1c28d5df8b03779d4601773a2d36c2d29a5cda9bcd28fdf7d38d5ca46b674de990d426a5ceb339a036af61e13d480daac281438ad6dbd4c3bc2cc418572b42feaf83b301b57a27ab8560599709842b123542e4783819ed525cd1e254564a4b444c6bf09c913a904b0a45533a5a072db45bf3949026f453b5af121186d2dd8b344f570d12d7a532db75c0e12093164c8f742445ee50e140b50e5bb83bed80bb54974c3438df6ca47e2c9f1679e0c5fe6a370291b2c1f722c0e6433e62b5b6d66f8a8f4a328cd1fd96e61a4d62090ad26e9415873658391f43fe9cac8fee48c321ad74b202f4646d83b330485fb94661cd869120e8344df62db59b2a71789e1d674a85cc1e37da8ce3c56f52075b78765e2d5c0b65a3d970775a17a3)) (s 95 (k 5 8 3 4 13 0x9682d83c33d87c61b378bc1b4d923011b77a4903d1ea4b690dc78addf6680da2c069d6230bea374ac1a047aff2d8e3b2d174e948ae3c04369aedc2fb1a096252674ca7a473ad59c5369b77f56e6cb523a0a2d948fb7980809a1e968821f2d1390a3c98259b1a6d1eacc0637d24fa1e0a831ae90e8f25c8fb4d526acce9bd3f4d370e41e19c575d839651377f0e08cf90ce18619e64f4759a8d05a27d38421b8e115365976b658ad5c46833e107a7a344f64693ae0b57d164322dab) (s 79 (k 5 8 3 5 16 0x392b7d2447bb6fb964a9badc2fd971d1f495667368f11e17e320eb9e8fd4b175503e8b8a6fb4dbbd33e60e24c6adcd681e8ae38aeb348b00e8b0afb3fc2c94ed94e8d874cd689e0342609d1c1c08a3f116f916a3ceb22ed1e3fbd530aa3bb6805d1f4b47d911385af4d9996712597a723797cbef3599570cc845b3a6cb15ed8b35c31e45ba3c069ceb315cf2033be1dda1b70be1910ef4e1d30a70a890e6d7299d5b917d3b811d3e1d574b7402f0aaf94298abd0f9a123267e1295c7a116b934e77582a560fcfe539159b109eed3ae8ba7e157817cb84d89a667689d989ce1b13ed4ef3ccf30a77e1b1147c6b1d34180dda0a44f88232702da4bfabeed33a8ae06c1f41f028cb4e759aac2745a2693335899d3b505e1b10cf4d6946d899ad0e67582f845e87cca3b1504c785745b8dab) (s 83 (k 5 9 3 5 16 0x40df04415018575da15e4f1a41cd99df74b37cb96d71973a5a34b5f2125e984cc6a2b78130b32f47ab8983b735da85e0f1ee5db8330955a2d0ad183ad016e17caddfc614e3a2cb6b9e36a13577651674152dfaedb2675d961b6f7af5d2994f4051f6564dd6c1dc2eda3e4f0aea9b989166e90b02d7680e0442c9b22bdd12fc3851f0da4bf75a44e8ffcbd72e6d4fc6eb44be946ae545dc160ee28b0ac54bb927529c90182cc226ec3af018d11a45c97e003fb8718d9263ace985309aaa85e24c98932457ca6ce0684cd5dbc5e0c22e94aac462b4a95f922ed1765a33cb8d29e29df456788f9b47c245b0a1d3c5e4c0c07c379accfca1f0cc06f73a3cd6cb10f4ed48be13606ad7c1d9b335407f368f49bddce991f439a2180311839b70f684f259644d39d25cf05c479b7da1b28e679f56a63c8ef7d8a37fcc4df74a36f35cf14051defb3530add696d22659019a632724b247f019a6bed8a965e9c111239a7381826a95f05978904efe188c29f2f289eb21563b8391315b83b5b14790a68b4b6798702b718d3aca500989ca1c22ef4c08411ded83a52f6b10411371f8eb36405aae38b8197aa95f80b3f4e658b6044d52dac4cb688ccb75bc00b81e8dab) (k 5 9 4 5 16 0x75bb7d2ede1ccc5ab721347d575981d66320729e81089d16e411f2f8d6e117abd169177a78e0a8b5ad55c127ceab05aa81edc7180cc775b2b5e84721e76f3e68a2c4bd5e4f26e96bc4bd16f31f25ebe03e7e349b75e20680f44605fa8576efd5a4d6ee6371e20e2744560e1e65e5384dde240582910d983c7623bf084727475b412235635f005371873c503c18f5dd6f9dc719627a01e1275f5097ca23d6abf175ed6c4e12444a42ddd59e260ec4fc6c1f14068f160e99308411ad3d3220734cddf696495cdaf0a07781a05def456a561dc91ce48dcff2acd89fafa58b3190dba09ef974ce5305893ce3998048add67c524dbb86d315c02e8b71aae25f6ef1bb812b3b2a2d769120f6a0771b1382c2ba5bc296913c54a78b85f0f34cccf1776b57138d770b3a70f9e2997391a75d086ce46d2d46fa3ea75a35d3aef4e1f662fc21130571d17885336596cb67c50c6c50898970b4a7e335ce35b19e81733dc3b375a4433d99d1f8372f5c883429b8c2bd0dc5f2733a66c8a2b369a9defb42927df8a4c6947bb7bad0b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x4000031000400000000000000000000000, 0x200000000000000000400000000e024084004000000000000000000) :=
  (s 83 (s 106 (k 5 8 2 5 12 0x24b3acc5fb79f7e4501393be6d7f17f129e34c94cbda756b8114fe10cdf38734e771ca96b5f17a305a04b4b05bc82d01855ced5bc8457e334edc759639ef7b48973cce8f7b2e9d6ffccf109e57f785cc96a3b0c4229eb598d7a66745a933489ca3e0d96f386cb78458e992d94f36bc165365fe4465cc93a27b2d5a6504a434c96d3a2328db5f09733ad951bed98d2df81153926af6acdcb7e458a378aa78d3f4d67f7bccdbdaa7c15c6e78ecc1c3e7845b52745ead06ef35af91c2a7eae1605bd703) (k 5 9 3 5 17 0x1d35bfa3cc156acc874f16d3572a7297be7b957c66b083f404dd2da9fd301b281f33430739825deb2ccacd0ac80d9904c4bf3bceb2076656609895e6da9953c74ea4c4736469d4b8bd5026d5cab7d389af5e45903c8c46a732ade9eed83d501d89e8eaf4bef24d5fe99298d33e07a9aacabe1e2f500fb4323de74f1a75c019ef42ee2454cabe393af57fad5f0d5eb4a5bde034d3791d8634e855b0589406b65cccbd5f3bd32aec65b4b89de3317a9f47ba97302cd8caca498ac1428cba2cd9f4dabc66eba74e0979da3882bea70192a65d174a84aa8266c6a654d368d0b6c56a7bd28f2ad299aed0ebadf5903bb1554b9e7137f344231aeb500e954563bccf3735b5d82dfa55ef3307f120a7639a1f286013b02ceb32a39da6a94ace9d668b22ddff5abcadacc9cc87a579d7a27619694cb60e07e2c8e95089ccd804ef36f4ea3bade5438c34713469a265fcb84ebd156446f3faf51d8e604d8b85e4c1fb952e0e15a280c283d2909c26de562bb56a4369b32f4694ed3edf330ced30c8aeabe6f3432a434eb6eed0bc23d1f821ba7ce0492f3375fa6fc5cb75d36e3340b3a73c94d8663804cc681d8820cb81f0dab)) (s 81 (k 5 8 3 5 13 0x55f4e8ee6bf0a85784d6266219aab0e095184fbb42be1406134afa661709aef67de3f19b4aef9cf466a953b73be0ca60923d8909b0d7297a50e6f0ca9eb87c8355ad87438ce11cdd1b139e7c96391e0886b011b29f11f8fd4c2d7a632437e9950e68def570bb66d5a32dbcde535edabddb1a84743d5b6ddaa5619eaf9d4adbb568d899d309b2ba0fbd0e14c72b2b0ce12542c61b8dd1c8f54a3e00c19fc1c699e468f161f8ceb) (k 5 9 3 5 17 0x55bc9275e29e3a039b615039c1317e542ed7b2b8d7ac4753addae8b61b61db6ed47a3100ef3a193adab87aa29b13a4964e98fb595f40802d74312c26ecdeac26f5f47cca576260bd7d1e16b133a66ce099ad75b9c3af4382e4bd78a09f47578dd6e1ff9a1c156433c3f1c13a4d9663d4df786f44bb74f4335a3c1c56e8f574f14fc705aa7c54fa5a9990cc3699fa37a61cc2bf4c2dd624f9e7e8543a76cc32c7ea2acb260ab166dbfd78e00d8b85a3e780026eb3c833f4ce9db7a4d6f60a86134e9957c3a5b8b3cf1623d410d874e96d2d86759b6fa3a2de9d64e959a2cb34b53bd1fbccd4eb22c26870b2c38262e16e6d32f57c36ae96d1eb37cf00eba582866b9d552e068fab852da3cc30e2990c3375fb0d497bfca9324d4e86ab733956fe9951658867e9fab9205b9c27d7c4a9e8cb2c4366121990deace9bd3a5a7e916c54b67ab3868a8a8a29bbcdf4ca8d5c8699e47c4d21bf4f864962ed9e8cb6f530db668c474321ac486e59ead86e8d29aac3013d5433114e090bf5a54bfee0061576b6447126ae2689f1348607853a6da64a2c8f09976e056d5b1608bf40e27a0d4c1a055b55a6009f4e5913c330ae16bd02d0d0bb1b0df44f7c5e8169cd59bc33a2c8659319b1e994d0581c0d83f81185f036b2cdf96c99175903e15998364e07cb7dfc0108c87597bec95885bcd3ab2f33446c38a723)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x31000400000000000000000000000, 0x200000000000000000400400000e024084004000000000000000000) :=
  (s 92 (s 81 (k 5 8 2 5 14 0x1982e24cb44b52fcfd5e9c91a7142cc062358fc064d57c8c7c252cb8dd1b665ccab45b6dc97cb0a99aa47a78d0975cedbaf3e568d391ac7a6f6db0efb2d43b0f3c6835bacbad2be99858a8325824684f083b1a238e6d5daed265c6079ad46f89132bfcb07c90fb484d1b3da91f2cd54b7123f5bbc0f6af19d6db65642e6a8d58d76db2762ca9864cf95ac5db78a12dd6a4d3233519b13d3e1a3) (s 106 (k 5 8 2 4 13 0x154f03fc428566210bd38ddfabc56ee47d11bdf233a61e983bcd83b165459064ecddeb83990a6b577a71b569b59884bae8aff841d08f5b11b9b2c1c0803447b4df072323e980ac540a0fc1868fe69dfa10988d062b8dd12f59d32e1de86b0793a97ebac0eed3793d9375bbcf466971a2787a4234482c2856c595096430da1574c3e52c4423de83e4fa8d3934ced2648e647bca08cc11f7288cd0b) (k 5 9 3 5 16 0x4d99ba5a303257c51a4cb819f112223bf9232468b652230e74b1dee9121c33cd6c8ca9e8d96b1f0ac7fd3b2eb374501db3a582f4bb5a2bb78be46b572ac9cd0b95b945480d969d3119534489f6a97289c666890e6d211d32ac89aae711469b57faeb343207a736806ca45d4e674cabe1b2da6f9cc6ee903c7391b798939cd164fab588cba67e356805cc6223729a70cbc40b2ca724759065a40bd4d1e9c9180e39b5354a70b97350e0b8dfc0c678300f04c33a4c820970a1e8f12de759438365d67ce7cd104c17609779b6a654c8baf43922f956b0de64093867c324528eef7d148d998e4b889860d6c73a922d9568e6032aed2d5fd438dc6ae658300f75bd3c4c91531c7284dae020bbadbac464982e191211b288f20a8974936765f560aa7f803db811d03c4fb58281f94f3e24f6c96e3ead89ccdc1b9aa5e662c320b4094dd958bbaac95381f04cc1fc819bd3c4b13ad62026ab45c30754bd354b160395b82ebff4e1c962b6b68331c911883b1d273e5a1911817342ad07b9ea85a3e920392f331dcab44d64b7e79667033e2a5abd2e84e61dd86a962331b4dd0edcfb374e37a7086da3e4f719130acb287cc88c321525faa1cab050f8b458365b0d13f150764233e3d3e51389e45c8dab))) (s 128 (s 81 (k 5 9 3 5 16 0x32b1001934eeac32ee6a8c9cc15e55b567cb7cf540ac286c4bac87a55f31a35be1b751ce8e5dc299a40fa055f31b4029a0dd63be124681e29b8d0a649d1ac8b91f6daf4c271cee3b74a9b61b44c66e9bf36212655d46a8ec824d0c4bc930deb356220baed2dbad85b1adc8d93d3254c2bd477b68b321fa4dc8d759c68345d1c736acd6e8c27ae8e8fee5dccf14d133990bb8915374e327620e70b8672b273023c64ec32ae32236871933ed313bad96853c668e576f3157c6b177c2e927d0e35f7acab41b95fbcc55f28e86dc3c418cc96ce16c132a66993a0448d7f0b6eb6db6d58e6f69276c3625def6a2af1638d20bb5153249262e412eb5b7ee6956ce656e1b75b82f67de66767ac49c977b754aa860f9706c9c13044ba0db0dbd6a4c299d344a4d3e0d3c3f229bab10fbcad3ae14f171b7cd26b8d8e65cfc7258cdba7139699e8730234cf75999a2d21fb521c92cdd898b329a4bf439811f8ff6d962a1d4b1a61358b9254a867cd88abba4485755a578d02ba1d4bc5c7b4334190c44b110bcd3952215f240c32fc6a4ceb) (s 95 (k 5 8 2 5 14 0x1558392bc28433512d86f57828ee59122a789578581574362f53a94513da9c7387aa0e45e0ab25844b2a62b4b6d1e54dabe774ab41bd379a67da20b3ed214421bf1114ad7a7335f9bcd41b4dce9970ab7ac06b77dda84118511748745e28e4e9a2d176360694ee81d10b01a2b008a799d086ace29c2846e30d0180d83b8c5118561dd8e10e46c772af136988792ca98b051385f0ef76aec3678f5a0c83d3ec990f2eb70b635f9e7444722dab) (s 106 (k 5 8 2 5 16 0x1556f3e11f73e779b1de4f6271c10569356f3e11c1553e7a50638c4614ea0ae86a9f3b4d52e26d0c3f405f990a0a6e38262623406d166ac453586b7d9395d6b33b1f9e459c0c2b099e5e9d6c8f3e5deb0a1660cf86817e983d91d6c1ce9c132dacdd69181652b48ba579d6ecc19a2592ade984ea3af79de494a6a60588c116e1b4401365a05c4bbd6c340e09d384b985334e96639cf704d0c2b6dba371a0e182051292956778570ac26aa47ca71b68f02cc78a64e30875d12c40db432e77b4f34cceb9a67004c411a04e286f5ab10b) (s 66 (k 5 7 3 5 13 0x5a69bb2d377e3171deea93493e39c720590e26c1369a23429856d341b9240b69a67817b48b7da8eef4e26857e1b138cc88392fb6a1f6b8e2b489912e48344d3aca6ec32e269d016559abb066833dcbf10f1364f1a31320e3b6ec8d0bda9dd7d868d391b1cd8b2c966f3ad4ca3106de9953) (k 5 9 3 5 17 0x99f1b992a6e38235bb5d6768f310dc870b6beca4b570ade9c6137abc15dfb92aca903418ac17122af84d1ccd2aec3c4b6986206d12794c185b4b6b330109d0046d7666583039a4d6ee670a82c168b30abbae6d235c1854d26c961ce92c5d969d70ae636e6e32dae7cca4d31d133341a5912566719d32192a66ab4251fb5c257a6d5bc145d9f938b0663906f895349b25b8d061b4e8935c685913ccb174015ee912edfc6d8ffb3e1e8599130fda67813d08cc68533e00f8689d0e41950b444ec42014ce9956db515f8038c95e1b696a0c4b8574efa6f75b0a674e4be1ea4e84785745baf72e71af4916e0cc12234ce9414db6a1e1cdabac8b09ad4a5b95fe5ea70575b16a4e168cd12f75b8e4a459d70a725ae4d69248ae99d7c3536833c5bba170f73070a62d066b7c6f1fc61423c4f022eac16d87f3b2d5938f4219b61d764d0cb92e1e64c88b0a70dd2aff101865584d49a2ccaf15a62c3f34e2d52178b730fc71a11ad5e154aa941d50460b65699685a305619af56c5953a1a6d9235b84228f2501d015bd47394dc26040a2df490f49f015ad0100d174fd5798a6dd3a1b538e62362692e33b66734e981d83c77525a60e5b419dd304ea1f79d16a912cb8d4ca9d6775807b2c4d7accb063b1d5998dcc6d67c0845bb5a23a0d6c2b2cc7741956aa45a8f6af6ddc2d3c1afe285e8b708228f2e20cb24c5af69a980d133c1afea4b8d4e8775bd3))))) (s 68 (k 5 9 3 5 17 0x668174dd39960c900b2bd4dabc77c2e90465d6a4d2bd2802996a52313ba27864575b2da94daf59b54fce4429118b92fa6fb38e45e7d3e951466537cfc382cd6a260a87b943c215a53253e5570d4bea25a1b50fe51ad1c41c26eb1281aed1ad1c43d5767d8641d36a9615f2b1644cab65f0a7adfd4279ad8218d52943953c89072ae4906aa8404951f303f0843048370502c2b0482856091390e4714d9685032e8d536ad20604e209a0cecf74b15df9c0d35a436648650ee85e0833246170cd336df4218da9b6df4e665d9f6ebc3019e11d42ffda4b5998974b73ba10872311d25320790e432d8aed51df18fce96c802433d1fcd7e5d7b6e927c6f58bd92c802d8385011e6b57ee65b54b32d39a656bf119f7c83ee60f25d2813c260dd35735d2eb254e0e9953c2b24c1f460902605e242f4e0d746ba15a72b9dad71bdce19c5c1e562bbd60cc26a905843f056ae9cf144637d42e5599c8d06f4e16dfe85f8ee96bd15ced36d3e44e39925f8e7227d392c1626c365b110b4521dcd4aec5f5d1639b5319aa901b1eea335d9913bad49d6f4e6db325bae53076dbeb6b76e386753565b4cba9839e08076a87cc8571b5cf7b74b6a76c4a68a0cd294d6fce9476ad19160a9ddd8db60f81dd1c560a0a65b4dd1744e7acdb6c1d49c68960d7db2e8199132a6e952228544a97c32583f0fda73787136d71176e9c0d074b0cc89d2f0eacab858219e142b955bcc6179532e432f0d6e65a321c2b5f2adcc160b0b993338382d4dba32241ec98ad54c0c4743696a1353c88b5a0e298d3) (s 140 (s 50 (k 5 8 2 5 12 0x9b53335ca9e39dfc669a666ba939502f4c4ccd32a644d3335d3335fe9c2a4d9a725f0d36de74bbbcd03912eb2a709d714fbdf04fa63943a26ef3054d491cd8b49a87ed40acb1645ee6f13085ab7eb3d9c465e8ff68ef746c2b2046c41a965b733ade061b419b9cb6b9e141e3d2cafa8760a59534a65b65656913624186d73a57d54ae0422779b0da95c88299258b09da7326cacd0ac9d683e1d64a9f443b1725b56934c21e2364872a4ca8d4c4e142820ad768114fe083549a341c53) (k 5 9 4 5 16 0x72733a358535b7d49925ab94e31aa96f24ab6334512725db76dba93fa74344bb4d0bd09a04bde6d06a0dbcdc13c2ea735db8973c5bcfe160554f5635b8276cef3a95d1295d76876edb6bb70fea1adb5654e549681ccb44a9f6df12424dbbb2db077c4854e4929da41d3e910cabaed12384629322c96a0d4ae043054d1261f8a4c89a0d15e212f25f0c299cd49a8cc66f1c922371bdb641c0c89aa548c5e43019a8352fb2b7ea8b0499244eb50cc123c9c8bc6ecad2a6a481a0de2f46935834d6268362bcf0463d2e2990db6e2474a0d11c33c4d1e96bdec4e159bf328f63068e613b90e4053b2e98d4e5e6e574b85aee529dc93b2b62b4e3d78cfb6de74abe144e10f7aba11eb52c93a589341957ab50fd40b7dd4ac6ab48b5dbc98e60d9c8833615000eaf272b64d2985331b3ddd5d6c65cd140a7a3342536543a57b09ceeb526bb6384b7f369faa3f773f0c36b9d29dadf2cac720299a74dbcd7cdbe34976dc15aa6f9716bb7e789b3a51fbf2669e56e1516f1d28e39165bc4ed57f225d6993b864d9c736ae4beda9415b632225e3ee607e5d4df3a30ca0bdcb6df6490cb87fb60644c08f9a4ad480a63348be2dafe6b912c6935299920d4b2ae164f8cac8ec6aaa504c4f869270fc6cb7e7255bdc6fe9dfbca8571265474f926712f292ad3990e119a45f874bc424b3e90f4d3e940ae55af378bc2d7655a9769de21268d0714ceb)) (k 5 8 4 5 17 0x3aa37bbd32ddd8ea535d2bc2e90465dec5a97ccad057366af901b8e48fe0433650c36857319a4ebd00015cd307f0d5f1cf295c1af2268384c8c95d3c30bbef29b2c2b824cb85f794d96d5d8e12c5c96eb63d23f9f0a479243f578f56f51940cf9c320eaad82fce4b25c30da8cec78a315782320b4a75350f99f1e3e119c2876240c89c2c1d8b49ab7e29049be16b626bb773675bc878f7295c890341a968a8ddd7736352e465594db39a7ca3f59d124d744c0d4f924a0a6d3653b377869ae3689def3ccab6da95bd78997e3910d9c53)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x4000031000000000000000000000000000, 0x200000000000000000000000000e024484004000000000000000000) :=
  (s 96 (k 5 9 3 5 18 0x10d53c1f2b6cbab540b8cab381a952933e2b1ad060b8d1d598a23418d46ddbc44225b1ad659b314814ab0b2ec70d949d88cab7881be4f0463d553f449e0a8f365ad929411d7632cc237ab1a9e2ece95590585663592d5e4ec4567aab493bac0dab8d685fcdfee5194bcf7952af61b380b59509ce406a102b729c2420a6ee3615d1a4f356293a2cd819db1fc9c09945b5d6f544f6accdd9dac9cbbc3078565b773035202d59d0da2ae7724e3590d366d4f73c7b1f861faa795672505233cab73e70a346c4268a97502997033ad074a69d14d71b5629721a9ce8f25b271be768deac93a0cd90342bea30d4e068de236ceacceb51c5361b2b84a3f9bb788b2d9619004fce11a61a7405f51968381aeaa5fe406d73110741d28120be5b0782ae08918570a8b293964441e15a38b15df75abc5193b321ad5c698a35c466ce06c2e801e16a81f094bb291dcd6af0a15824f9816838a6d5ba832cf496ae8303ec8069d1f94741a3ec877460fb7d0e94f807a0ec21375a4d042661028dd6f9702adbc7ccdd2eb98883a1f160417035990751856136540f65fa6876a6cac342b2a755c13952cc8e3bc3b51c42dab8250fd5b22c6558268944142c9d887442e52a0ef11638a61b5ab9642bb104deb) (s 106 (s 95 (k 5 9 2 5 18 0x1977257d8d13b9166a08708570b0983d7301ad5da96f6e17745b07ae683e533e6fe57aff8ac1da9cd6f21fa81e89541586432591b6ceb2d5d73b1d649bbd48d5e78dd97685dcb6d736a685c26068977bcab91abce068e6b80485b536cb528b11d2c72e3f2b87b6ae0d7186f73418f76b963e5a21eead643518275ea8588d9a3b8cf6affccefb4c0045ae68b25decae3e53dfe177c3da8cc6359e48696fe0ec349ba1705c2d339500b321d66d93de548f647588c56bf2874346f107c31c2d81b71d82da9a8cd9c0d826bd59073e529f2870b0721a7cc122c0b99a53acb0a13ed125fe9c3957ea032ef091ab221a030ab2573b1bade3cf845873c91f25fcd44b99e6b9c0db98250b1cb5e74fdd19cb70bb55928b5c8a6068a94143301c6d4ae942feaf004461ad86296c0ab11a260ac87cabedf19be640b61e04645dc66e707044590c949719ae64f2105d6416a777676bacb678331c2c1ed8db706795670b4e88733649a8f2b) (k 5 9 4 5 15 0xa524e2a8ebbf2d6ae25fe714ebb578a7588cd300ef21a0ef2d44e1d0900dc0b4e521e566385a09de16b5712d1235e2271a3dbc0c2886754cad0b81b7dc2fa38a68fa0ca88de9ce96e16f47cace8d6128b8190db2ac238261be803c4b051bc8e6c35ba04ba192be66fd0358931352ef2a7fac1cc8178a40ba19842e161a9cd58746dc4986da77698d77abe826635bd4ae111c2959cb40b4e204ba2d86be40841d6c376bbad0da2ce488358bd832f0b470f85a9cc876a05a10d62463f192aab5784bb7b0a790f5dbd8f1bd641f2634ab7e1080305ef06eb573dcc6d1605896b360f4ac3d4c1e6bc017a9b1e106b41ad6a3568c32b05103c5cbd46a8c4fe1d2d065a66b1a1932e5ea34b99a5e69a6f56e1ec52dcda699625c0db23432f8aa3349737225c0f86831da278d50303b7396d8eba1388d30304f0f2b42fab)) (s 78 (k 5 8 3 5 16 0x1a902e38d1043cf214f92198c136e85cba930c3fa0508c58d469b76ac8b5ccd63764809c170db689e77ba9b0c71ff5bd35cdad33997493004ce6d1e8a07eb358d6d91bccec592984241ed60a1cb82086d1861b4798550e2aa52166287492cde7ce84b6ac8b51b40c7289e6039a8d13cc6d6ea610b39b4a02db1b3d485033518209760330241b290de9baf1e4569f3a833ed7eba18fe1065940f4a085e2c79210d8b876a938dc86fd709a4bfd135dfeb6c74cc6590eed992e84c4b34c9e79567a94265c42ce68940f121ea50be3b525c009a432e20f87d588d04cff5b05f844a8d01f5625c2b0d418de8962414918b0aeab) (s 102 (s 76 (k 5 8 4 5 16 0x2ae121e4c85a878550e335df6a06ed116ce69162ada0c83b79f3a4ded5c9eae3acdf3fc4df61d32d80b347fbadf5b9b864d1204dcbb2ef9467c9cbb653395b1455890eb09b17814a99f0ae5957f724ceabc2510b4bb9095faf71ad3bac852accb11a00d243f0a5ccf72f4aa723b1c0d202b4a8c9a008f48499723f9bb7f0d6a21ad68309b1cfefe56dc323ddf291956c1694d11d726b2085d1619d2dc0455d49184b40988749b95156c96b5f69ee757921579a2adc35c2104d780e56f57925d760733abc90ab60b59bb5655dd375ff29ac99d674abe559960950116ff5be9c6705b906723b8e93742c8b09a1350ed79b3f5a85f0f2b) (k 5 9 4 5 15 0x10b5909bd7d0de8a3cc8151f17a683ecdb28e6993a739406f431a021b67172ec996c9d9f2d1ec430eb48f5523b676384c3ab139e4cc15cfc59bd975d9437a6d4c2b85ab9d5b72e30da5e1fab16034503d8c514ca5f166ba18161359bbd72beed18a1b57b2d936764bd334b172742ea21aa9dfd96a689e1aa91eabb58298e86f36c755bab57456ae5cd924cc2b12c950adb9a46bf35e17698ac126af0a67a61d6e5d650f79216dc73a87622775635364bb0eba1b653bdaa929ed99d3e1e275db2e79d763449176d8759d1e99b334cde5561f14ffd04d9bca996c8ab6742b66f650390e12c55b640f0a2ad9d197636c80b1eb6c36f99bca9d990decfd24a6b2a3a7c3f4d3794dab449992019cade3d90aeb77d654cab72a25caafb477fa3537a795ca75616462ce06f5e14ccc8a269d56f4abfd6f5c97d6088be740790919164bb5c3cac9235e6b55cfb20a6a7993adf2b78576546d64921e577fd66fbb4071eb996d42e23878e0328864a64d066cdab)) (s 66 (k 5 8 3 5 14 0xcc972c8e89473f271adb3271bec196c344eca45d241b86d4005f578a1916645b5b0dc60df7cfda679aa30a9e5ead6af457db766c42b4880994744ea5c8de9ae468d61c8dcf721b3cbcdecd1ade998d4037a26831fc25379b9e735bd6f92554c8c8be4584debd0fc385b27b04ab78074192322d7998d0619eab63b5a7467833abb1e99f616f41b5f0d2ae137e8abbb3d9b810033880b0b14fd2964b4d419eb77c883027237a79592488269d36524fb2916ea995c327b16b27c5d525167337453391f2e5603f4d1f6f9bd2b3ca124f0404c8b5e7cb4a75e569d7b5ad6283083e193ae478bc207e56bf9f954b5afb2a36b9195c3c4075127fcaf36ba801b5a0de99b3) (k 5 9 3 5 16 0xf275dd86dc48956f8523adedcaae16d50966c1ad972f3658e179387d66dbec6f9062093ea7ab1accb0580591cd7cc082993a965cccc87ced795a264e0ed66cde9d8744fca3631d46f568443653959ae376a49e7687312e5205cd98d7c98ce548d8f636da27e5211cddbf66cf2a8143e5723b1d2a1fd7ecd3a13f8886e555157231accbfce77ecc56136c7cab7c9ec1a68645c34941e7ed7c3468feb64ed5c6b9da136c60993a03a1accb754506b365648fce471364e800fd5ed31799e189729dae5b016fd2cee3584d070156b650f86866fb810998d645ea76b8795cd6c37ebee729832c2df7ddea0210ecdf702216f941ed72b4136df39dafd12d1190c19ad8fc769ae1ec377e441c8d86f9e152c8210ed6a20cc6af00b14ebfdb0c6ae35c4dca35761accc76d8e26c0d6679df000c466373be8c6bb73626866b1db53bbeeb179a0e47635aba2487f59db6ebcb0dca7d6c72ef3535e4f36678a05d8a16daeec3b77999c9d950603ead537c023b3172f66fd58d0667b9d0d7e52d4d7883dac4bd5bf918ee57f4de6a978e6a942f8a8393c35c5aef3b5af3366f4deb))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x31040000000000000000000000000, 0x200000000000000000000400000e024484004000000000000000000) :=
  (s 80 (s 131 (k 5 8 2 5 16 0x217b6b0eef74b06bce887eb46fb9c9ef25a667b916d2c8ba4792619b36cc25c4490d87d592a4d42e35e66d3307f5e565323268559abde8902e12e72590351ae0b42dd681e235b2d93ae14c9d98178311a6ae343fa4b8e9b53d9ad476605c966a75eab31aacee8a6c50ab411374b774cb77c241c3196e76902e0b01f0d24fa77b5a75b64b9c5745b8780c8663c695ebf96043db26cc49a90757092278961ccd16fd7b039a35b5233f543cc5d67344ae9010f6b) (s 126 (k 5 8 3 5 12 0x1e9952bc10680b36a723ecbd172d2a4f7829735a65442e53aa84d92662340654736eb5a6835098ccefc349837fd713354195321a2656da9022f1fb7494c55f9e052e7712296b5e97a99bf3be0a9a55f2af4cf57d6b536aa2e16bd95a9a8ff6e9596ad2e7d9a6e54dd855c24ab964a86b9251fa26ae3989194af3a3560d94af76604ec6a1f0b5f7b46b5aeebdaef3392ae05f4df295b8119f2f179a22f6bb491fea8ce46c366ae9c62a43e541a5e24e98979aedce9ee48fd214dfd67392663) (k 5 9 3 5 18 0x52c24a8b7850534b09a4094c9e3705b2423ed4739ae544bc70abd9b37b5126f9689bca82de984cc964fd40394993478a4e4b204b6bc3f882422aee8d5d33782fd64b3782fd635bb6c3374633ce7392a126358e7d6b991c6681f08130c73b5dde88723d523f5653469695bf07b5b56459a7c67763bcd2bfc853e5351cc8ba34d1995f73967e0f11291e18fa33584b8c31252c28e6cded42358e25aad7c1603060f0a9064db20798c46bb74506c8cbb80dda12deb89a6702e56ad0d72913c2b420a156659e4bb8961d8e6112bf6b9489002af1c24d83405645482f142c8bb192dd47016e38b75e73c5aa7f5f9428a98c280fb37efcee5b706eceef89a5dd1adfb733992e0c29a93b4e0fa5bc29af61aa72542e0fcca9d864a63b20a72582828d6f18db449c730ba35fc642639b6d126dcc2bcad68df75bef65b5ca6f0392ca9897a7d4866256fd5a45bf160e06e789d9ed74fd5a050e681379a842507a6693493e345dc4a39c16535324ab78940f053395126c32ac89a2d039b0a69667bc6d03816178391c264ee7eae86b29476ef659c2dab07272e7134a8688ddc08dddb6401de40110176583939afad13e0d36a9e8c1a685c172943a10d753dc1edcee346135ca95ea0049d0a959bb842b22d365e249c28c3c190d069cd0a4726b12f4806cd75cc9707e912cd689d18ad23d1867ae78b5c81102e64f69a55f17059670f93de78f41a2d21e930e14107f12178331c53))) (s 128 (k 5 9 3 5 16 0x30ba35f7249b71f3ae890f07712b3dec6d9fe82b3aa91a12654fb271b3dc861b4f343821668f75a17894490c2ba26eb5aef36515ff38cb1ecdcae899e767567552382cd5e6d150b3ee893d8c94420d59fe7196720c92eea721433cc65efb211904185379a5c23c667bc315d6b41dd70461bacf723f1e949586b58a857a5d8778ef7a240ec7eafb22dcd5f22cf4829d1c2b15a592263934c39167054342d86b0d61b6d021280c9400b37a7c372807423df6c35c67456301a27d9ae5850142f202ceefa43f5ccf361d0e4625b649bd1daac12a0ce6c1364886abd4317a27a30d62c0f0b54e84b19111e572fe957e6d426a28625b267bd5f47b12f225a15d7b5c2d26637753adf227a123ccd1f993ad464b37bad03c85891ca7a9936c22f6590a0a356623573c76185cdf398af40ef18e970e9a8e09c4d4e1327bb267bd1673746c91ad3dd8fb5e181c94bbe1f439aeebd9b77f572893e448b9c92728799a3a171dc313e511e951d1a78ee2abea2e6a3b525cdcba89b15e69c35cb2e7d9aa2776e633c4c8da1a8bcba786c1c1733ac86eb14b2c2990d4529a45d8a7990d821d37185663) (s 68 (k 5 8 4 4 15 0x3a7330de55d491360fa455e2837c124b558161f8a52dd7d9c4a1f031af54c55720ab6da87a0f490f49e6952eb09af7c287ed59774734871412de99a66f7a3adcadd2d528ea64a69f137bd347d48ec799e1a55dceb9b7c64ef21a0cd6689bca4ab685865e82dd5bd94818e79b2a9c819c99ab375b07bdbe722ff5b0b521c12134364a8cf6ccf78c9727854c068c1503d821dd228639c9579271f2633582f148685dd64953c81aebb7babaed47a79990847348735896e592df7aaf4a15d67371bac16ef5bdab22fb34700adc940f3deeb33a170c72e9318a1775d94e4c9cb810d4ac7eb714a9877dd32a43313cd6fbbe298d3) (k 5 9 4 5 16 0x84b2442d41fa5c95abadae8759dbd322387920349ad5f0cb6dc69eec5bcd5283e29a0e32c50a935070e86bb7aa56e5b55bdd6e5b150d3314cc70b682024a9e14e09aa8790c324c510e897ab61b782216b95ae0b49bc743e967358f0cd8e17cb8655b5926d8f98bd696b62ad9c941361b6dd1afa2da0d4e6b2a566890a663852ad273542c8ba55f41ecd2ac19f3f09a637b54ad62501bcb905d2eaea88e086fb14340c30a799a1a10eacc15af43acd6bd3943366890af13c118a7b05b53988f48be08c6eab8d748b6736a5e4542b266aced6950d998dcb3a6eb20d5060b27b18df0415ac4316ddebd2ca6d73b347498b2ac4b74f0f20a6e34d99e652c33cb12d6c94760c6f37ca2f0c932a965c16ea4929c79c3dd6e31c2c57b1973a5924de8c559bdf3e5b0c53b87f326e19ed6c520f86d9fa7190dd6c9e334311b27b19e6aba0e32ccb1aa7b191ec8018d59c65d6fd48d88db7cf715933db8438222fc2908ad0739dbc845e1903990b9c9ec63592b10ce0da669d4613fb0d9bc8b79ef434d94e9e78e24395b40c046c14ce53b6c99754c32ab7deca6b8acd9925872429034386da085f6bbceed4926f358e637a205c8dd6c9c28695190e5265d162eab2582c4b72cd315dcb810d36eb48790c33cb24d9c843ad417a5c924ea1f86c4d972d93c1880649226daac36396d5f654f4e06d34a0cd9c1229a82182de5ac39582f48f307e90531c91d6b59a69f3a4a91ec959c8ec6ab37a91f26c72cab6b6cb64c69b335566e5f2608ac44b975e04e922c3c874321ac5e084007c3d503ec6c962e167bc51b20914cc634ceb))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x31400000000000000000000000000, 0x200000000000000000000400000e064484004000000000000000000) :=
  (s 95 (s 89 (k 5 8 3 5 13 0x7923c2a8cef446bd334fe08e74fb2d4b61e4eb366eb5abb65a84cfb32474c127dc7ba55635a3ca5f04a375b04954cef2bcceb1ae142ba535a9c70d49bc939635d16b91eea973a3daa5ce9865495cd228366bfc8d3d18a40ac9869d1a99623f4a8de9af32b31b8c3a171d71b88d93ed9b66b37493df98cdb3459331ae1c6f2b67b89d44364a1399e4a9ac2e6cacb6bb3c81117259ad4ef44f4dd9ae5d6da4cb19b87eb08b92ed9e578362) (s 124 (k 5 8 3 5 12 0x47f274e5ab7d59bed35a768aa99375c9ae31a983a8eae7e9d37a2deb5cbd345aa006970d70ffa21d8ceb1adb355e7bbdf395390ea191edde11df990f70aa9b9e7585355a25e6a485b7b9cb4460de0688466f4cf6a37527697be9fa814f920932acb6f5194adce02dee65c46655838b15a25c72e3dce1d5825f8b1daab70b9229361a4d1ce067e1d5731db80b9e6d33d56b8d808c72143ab2e544322f2b) (k 5 9 4 5 19 0x8a17ab795418edb1c3eae24f6ae16d16736b6a1c284784f5a3096d9ceb2639311b677c932cb0a709ded567ead02e945eeaccd98e60ea54de569371260e26e1e69c52583798734cf954b461563588d7a150ad72e119278e5491834e8b5c90d02ebcdb6e0d1681781aaa3352019e69b8d2d2fc2293c46bd78321aa5957958a4d72b3601c0bdef5368d36252ca7bc5e0ec95268cd463945a35a2d03f2b1cc1ffbdb3bb93147e903a8d723d4f3b194d03811deacfceed9ef9c726f59528811c9d05305c86cd47cae5deac7b370e15ec0d7bb636e338481d449779526f47569c3a3148abcac466a0b0434dc9d706a75da39e669b747393ad7883d1a4357998d7aa2f286b87fd1d763a513aad2ae1f516639c395603a23dbfdce9479597361de50f6257b26a8750f79314b727f973b96f9ba1f2138cc98f372834f5af31da67b31a6c900f99a340f639cc9eab2793279db2cb49aa3ea3ac472a77bd4cd4241658aa302b41a8ae2e6a333ad7963b5af507525ee543594d263e42875bd28e0b8ad18a6c9d3e5d38d35e7a46be9dc9c0d1a72302a60e66c94cd8ae08ef6a562e4a90595ead6f4eb14af31a0ed2ef64e4f76e5709c61304983166031da35e48ef523d4ab5654fce1e4f1da35e48eb01fa54a4b02f099d3395ecb0ca92349b9d08ec2254ecef36a1ae1395d170b6576bd9029f25f96364b7a1acebe297726eb354f2e3d6e4ebfa35c9b8d51794d953e557915c11d6a3f4da94d2a6c322c3ae6cff4ca7fdde82f946bc2e0f969b8d611d26ec75bd36a8ec7a5808dc9c2c7cad4b2ad934dca8ef852bc4ea1eb62c8659b5b226001674baaa5d332a62e4a8d6aca9bd3))) (s 89 (k 5 9 4 5 17 0xd1aea442e7d5156a006ac66b7525ded4ef1ad6b11f5359b0d27de6b578fd1817635d6d788a42e6b5fab93b549b7cd8b36e1f94bb993727d535f270fb5a995265c4e6b7f64bba6d02dc9e8c12379b0468533e68b4f99582b976ce502b9deb59f1464363a4d32f99c1910d294f50ae8dcf9d0db324b378f1611347a8f98351b2d34a8f953bc52cdd3db9bad3228dc990f863b6b25dfafcaef323486e4ef2092a3932b02c96a9c96e1d2829de6c6817d7e57c5d0dc3b2d1a6935299f1d698d167145ddc98942d94ac5989c4977166e4cf995f0d0bece1e0436051d38959a75c131a6f91a516e495d141519acef72d36c275ba48877dd634d16d3749472c6945892d64b62f05aa5f736069e8c16c09768ba1a05d0d51892172bf78ac36adf69db6e14b1ea9051a12939af128de68a6e7325a3ec969c4dd39537a61b4926581f3b5460b58f1a564ef264968362b21e96e4c168924f4efa7a3095864b587160419a15dd22c74bd087637c8b7ec90d46335e885b93ecbad239d60b679a3bcbbb108e14e12ee77931388575a4d6526f85f2dd75902635ad783f18edb64d799a8dd2889f4d0249e748b78fa517d9e492ef64430a6e922232ce8425e31db278cd46113ec81f833490d468929a230ad48e4e0b) (s 93 (k 5 9 3 5 17 0x2edbcfd043a25799ad9a72e07a122b97a0a34034a5f8069faa7a8e8510e5dbc8d5619f77a500b41be7cf2b37857b0a34daf3799fcd16ed96cd9ef17616d981e245ff84a59d6336036549d8ed1a0ecfa0a658a66b43a2d1ca0d4ac745acd528015f950e35d0cb9b0d330d1500afd377b1c28f9457af7597359a4cd14cf7268d1a6c4e86d77117786dae131c98d28bf186d03d439749a34f468d099f2a9dcbd15011a97a59ad1a0a3de595263943e1c5345a9629a3a042d2b6ce9c28ddcc6f926f7bd068b3481111a14b02e142d95869377a3d50d4f05ef41af304e9c0f7cd375e3ded97bd4b35af78140d068b4354bb14d62b6ce054cfc7458972a74c08e77a572fb29df280e3736635e95cb3a6eb71b93744afca1d70a783a1fe66a2907a9b6fa90a5d63352f24534698179a43b5f92b549a97337019e6cd19336526ef4e06aae539a5aed983a96968aca24cd335b0c168d753e6979a44515bd6e4c52d56b8cbafd2056a65b9704e1d96fbb97378d64ce56544f2e3971a9ad38991ab1a095959bcc9872a95816f5d16d91bc4680f7cfc481f4dbe43726296e4e84aa0ec68d5e74d1a6535cbf8d94c9cbd081e966b24679b0a6cd7a8c8ae5994d6d91bcd8bcc56d462272e9368624d876a45eebafc1aea5af3e887af59918a574a6947159d643) (s 97 (k 5 8 3 4 15 0xebcaa77268b5cea342bf585b5dee3f25fa6d70b9c588d02e45c30acad0b51bdc2e39d090695b654f4b97a9dc615ef379cac76b9c9265e8cbba0d87b9439a59beb13b8115334d04115c1fd7284682b1e546e74a8411b936ca0d860934c57c334e13d41765a15d658f105b5b915b930a2395b8c7689f94c99a4bbb0ca8e5c16682be56a316edb1e90b21d47549077bd888b40a6f7a38fd24dca9e8497be6b21d2911ef2628fb2a754b13441606835e6caf7e2fa52829e80b460e445637371b640a183856d963bd6434573b266b51d17634c6d915180168b8c7692cd059ad184d60cafef2d039905f7e443bad21a12371f51b678703cac4b) (k 5 9 4 5 18 0xeb3374fe5a3a56c4dd42b4cf77f9b845cd8e6a5df0f9495a0d46a16c9649d3fcc1307f96ce0d89f2698343bf020c63a071af9b4e84bc927304b8f2b218902e9eca23e553c0f652e6c7c503c4bb1bad3a53e481b76bc924b3dbb40da5dc99a589084260b6763e0d4703416b8e95469349baab8ae7a5ba409439c47b92ca8ec0e6bba0d8124dcdf3875185379b83d6af38ba7cb4afef7932a9d77c4bde4c02d408e0bf4b15111768fc50a69cc9bc30df3fc89d8b7ac861596536cd6658ae3bcb558c0876a977c9d79b64badaf5829df4af58162329a535f804d408d15b2c29ccd93c4815f884281bb893e066be5c1bd28168370ec4e350f5ca94d71a9382ef694d6bcea95eb82cd33dfcb813de399521fa133e01141d6238af1284324245b951abbd754bd759b35bb3b2e1aeeeb4af43199c26cf81d6d42663489bd6c35e9d6dd766b766031cc1d0805896037cbf0d0a21046b37cb813733bf52499bcd315f970211b2b737ac8683157bc725dd396585731a5dde9063ddc614db66034bb9336cad7358acd4c845595a785bd6f42182de4c2dc67c9266f35c22a9016f5c172340b99194ab35266f379bd3387d922e8423fe51471588c06bb0bbcad5a2177ad0fd972eb6813def41189685b932cbad128dd294c4dd61a38d77278d469e950a0dbae34d36b9714d1655a53124daae095264dff8e5c1615ccd1c9d20f1ae095e743eca9ef348b993866a15c722382dc9a174a64e5b27a9179aaa852c554979cb41473357967d1924c8a4bce4e8cd681623619654ec7af0469b3805745427c9518d3350af9712a4c768d2099b20705c38b340a6a341de7473d2b41a53)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x31000040000000000000000000000, 0x200000000000000000000400000e464484004000000000000000000) :=
  (s 146 (s 62 (k 5 9 3 5 18 0x2237126cd060a572221d6aeb154af6b71011582272e755826cd0e09b2e84ba1da6aae8112c9357df3337dea8479b556ab31c56bb4d3a6cf3d0ead2b44f248bad705b1359b34d92e6d99ef4c33b08bf0b00089e2ac3153388d495ee1a53536cd1f2f5b5d9b82e7a344ec0078515dab17a095c8eae9375a8c14a2d02b494d4873baec761d44cf38c8b36bc043c87ca1e4456237529a94d0ebb50bdb24695c6632a362257f562f754331ca60b225973946077c4f8d565357fae7a28f03edb2734d83e6e35ce66800e1baca4b9d8f5489d25c51c548ac6445a699aaa3d8e04412c59e6416b9038c99e345af9244f84266f84c8cd84592d93dedc1a16bb1e3673e76b54937b6780938c99664e66d86aea3e38d878d9e07d2de6946ee2cf2382d5607d232b71e45bb1fc68c1261f1c74715a075137951e7468cb1d2457afa55acb9d9113acc0d73e822eac1aaf8715bad8777229b42232b73b62a85eb76234cb4658e46ebd5a5643) (k 5 9 3 5 19 0x1c94aeb44dc46dd3b3d54ee6792f12bb6cb6a4df22763b67b21dc4b19a95f66a853546a15ad705be43ba861b8a1c2a52113792d552ed4eb224a4dde4cf19b134ca1ee0a6b5325ad90e79942dc6333194d1bc46a17b2d3682412ecd131644cc6f6a92da9e295697e6d9126ec1bec63391cad93c13aaece4fa3a51a9a0d4eed58cd063dd93e53236c8f9ad51c99ced1249752d51f12d5937524f30aeead1e6b4ef59ba1279b6e899e3321af35cf10972631f5676f1e17adf05de6c30e16d66af1278deb2237ab5a2664335a25d4825d66ba714341a5413dd6ab937520af56b495a0d4ee1505a11adb1b13d4d5e5df5494bbd5725a91069b6f364ece1688d767aa4ce87aa2b4335bc301a2b4abddbff2c7aa9dfd6d50a947113904f8762ae35893b5a37890a44bab149a8df54d48b5933c6663acc9e79a393304c9ea46a7a9a3da4ab8de2424c9549e3391e0d06d1faf41b47422d6edc52edc2fa3b1053232677976fd43dd0af322b476e0569cc66f5e0b5a9d78005467230c873c4977021376cbb30cbf315b9c92fc6eb49eae86d57c36cf9e151d5c27cdc63598d068de6c76e0d5792938de4cc150e1c76eebd5ca44b9a66bc963597331a9cea35ab5e9c3cd093a1b3492c6b31b0e138d05bf1eeec7f139467231af54d9c267688d76e4bba3ad623538edf195585705cadcee5418fb54e4cea11264f838422e7e9f48c7e286b5263324b5e9c84f025da2dcae0c8c125fad79925cd5a70a9e2c6dca48e9742d65cc9990ce9f65d8792e6636eb33924bbe327a92cb31b75b0fb2edd4825a2b4fee2a5def2b4ccc070266a421b93)) (s 96 (k 5 8 3 5 16 0xc48e723f1b54626d4b41b35d0fd4a256464c8ca1e475173618292d226631cfde5b54bd1a879846665220b1af0b6094b161a893bda9a5a96391cb502b82c69a65e848797a522965b652f5c16e4cab844bc6428c7a5b98bf8b8f00f267718adaef67bd79f4b727791515d2ecb7a1516e2ac334e9634c93d932226c59ef5e3d2e999d72596d43c9ea483c90afb475045d41bb14b0e4a85e4b43996d51e28c76af4208e54385cd07a5be43b83492271932d06799189df322f37564832e6c3148a6e90b15acc0f4aefe536683bce25bba86a62683149bd0c2b82ce696d82d1bc2e96e096b891ba5cf6598d79f2d578245e5b5d64233223ca1e430d49a3274292fa92b) (s 131 (k 5 8 3 5 17 0xacc5e477ab9ed9d4f13f56f9f4b8a44b0cf986d31a509f6e44c3c3d578913e3225d872b712e4e2beae9289505cd12435c98d12f57f50d39202e6706800f993a6a370e35a8a0c3fdbd79f2abd46bb214813ce6638c8969502127cea3a12f5f6dd3bc8e1cdc9c5735fa9e72b95b29bce64c5f4b44b0fb315983c973a68b751bf95512eecf079ccc6a3702571503ab59a4b8a75edf883bf2d41e97f91a31e0d868b7f5765573af48d2c31a755ba6cf15b6f9d700470e6b9551662be22b61d5b93fc8d7e5888382e4b) (s 121 (k 5 8 3 5 14 0xa9228225bc7a2d22cc75bd7e19c6996d99b820fbcb0d060a635e78a22931e0f11a655ba8863de406e5228ab21fa8962a87901197acd43c850d2bac91e2c0efe066a16a3d7f6e1e4b7198fab54c1e94a7b52bd07a9c80d3853533f478f061b5bb8de8b4abf38a60f4a51dab1c4b9b32b8257dd2527321e565352fe55188d7bea68d655b6d538d7ca99b9455acd26e57d11892f352c56bf17b8d2063b4af4a21d0d321b5461fc779f0c0866399abc7bcaf84dd66af78edbad870af78aff257a77218edca12c970ff4631db9495a0d6b84c29c8755e4812a30181cd668cd22c1de419ad725c24abb07ca968cacbdf2b0086392daccc630b75488d46b592f5655b93) (s 76 (k 5 9 3 4 15 0x106e2ede08836098cd969d35e6837f2edff9273e4979592e377ceb592b091897a4e95778593831c6967325bd79f2bbda645a1c719cedb771d26fe77024e4b0cf9c4b957aa4df36893fcbd6091cc572b738c33125c9e159ba16995bed64662c31d14661cefbb8df280eb4d4e6d0efc49a735e315f64ebe549641d4ad06956435e6d93522e9d37ac7205e36ff30f6399d1167a90273592c863f5428132ac49a8d708504834bbb4dbedc27596bb84df3918ad04c61ce1409c978322c9508fbb648e85d5b6d26e24c6e74eaaa626735ab9d24f41b00192d99c2c70e7b348310e472976f0474b53a1a4dcd44981f19c118e569d208883110638b4e771222e6bccd1c94c7f96a44dda7d523422ac4998d8208d2bcc884e34b8996dc7e9825cce04e56db65e6b33a609ccd0e14291b5392f066370027c9aa86aa5d2c302137760935afd4ab813ab9afb3f9954e6195bc87a6e3f83266e976624cab35327a88e5387e22566a27b501e1cc629dfe1d7ece0c87a5bb5556b82e4bcaccb) (k 5 9 4 5 18 0x9574eae9f14a5cd72a478252635d36ca5798336da412966a565713e51243353d06833d22ad66d1dc8a7f8f555e22d0ef21c8ea91988d8a1af82ab9df69d86e24d33652a7dc49956a354fa491ecb2a6b2511bcae421a970434d2949b0cd2473e552378ce96944b27a4daeea979c964a6961c1182daea434cd1d88234c6155588d3a3511e46bccd44b98d7a526ea5de4b820e54bc27198e64f1ca933a6b5ecdb0eb54f7a1bb4b21d37ae478381a1deef41a1df1b97208437270b8252bcc56efb5fe3e63cd72a1dda6f93d619219572b4a88f1588dbe1b0548725ca52bd23af28cb25a6ac307d9ab4aff2acd9eca6cd0eb61df2cb9382b5d57e5ef92c39e5ef12048d7cb9af3350563955331a1d65481a77b2dc19ad5e65dcc66b27e30a97c0566f5c5adc990f92c774e8dbbe6bf55279b64bfafce1fc8ab2a10c399ab1106c9f27b3f2ba4cdf77b93f1d2707b2782e1be925fd5ee4f5cdb38039b8f5b0cc71ecd06b6469d0d421d179e327c1df321c2e3c7c093df3b2c9439559b439a9e2e468cc7fa471da4731f294dc1af2d4499508eb59a9aaf3c64ad239b0e994d7ac195246c334b1ce868b3580b77e185e63b4abc4d48f0461e0c188f1257d59e64fd5993afc74305ea62580ee535cbf8e0876bde7427d257be0b1c30567b2e462abdec3a6afde799a9d35ef2b4ebe0debd5ad92a1a60b699bf73ae5367d51ada3a3237487370bcedbb9b579d332ba4c2c8f3bfeb6eb7832a496436ac8b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x31000000000000000000000000000, 0x200000000000000000000400000e4644c4004000000000000000000) :=
  (s 82 (s 96 (k 5 8 4 4 16 0xe75be5454877dbc56d8daf1c0d02e8cb01dd4697a6d22dcb44fe73e21e8553a66e9555522c8782d576baa634ceb648e73378974b052ea9951c986decd0c2f4265a75401bb8e491781a0c164bb17a081e6b509b92d3ad8bb901687ca831a7ca242af4b74e2a8caf920770aea976a50cd68310695ba9d1f7e5aad73549c8380ccfedb658250e1c2277952e63709d4ebba779624668677b0de3fa947b23ee4cdcb467b5be509aae4c26d0f96855fe9244ccab25cd299699ee9126e16b468361af3d505a1ba97c9cf74208d0f034994dd73b981851535e77dda511c2b7d83af472c13153b88eb2045cd06e4e1b55143406a1b50533aced47e989dd497472ceb3ca30fb877222269ff7b6fbee5c0dc9ed66b61f4ee7dc3bc3dc3ee1dd6974d4895bd3) (s 92 (k 5 9 3 5 16 0x4cddbc32e7a0dbcf204637a759d83adfb5d945b99ad1276b6154999f0a245412605a0d26e9cd8b09bc3a5a5d3ef6b29d6c330ab24d6b9513adeaa6321e9d2c39b6dc3fcecb707b5aa99c3bea7cb6be1cd61357992aaa1f4ba59af024ca6351aa086b5829d3243b98cf9b257867f9fe0f84a6caca07232e064936f6b40b79a9cc09a6d46649dc88d069d6ab35fc8ef72ed2e7c93aca339af6b7a603bc89c988952f1c4f5c896b24caad70a0c39b67ceb7a2d0ac4bf5a75049bd78c365a3922f936780e4a24abca65e76d84759b25a40a34467588ddcc1c19e5b968c7a7034469177a1f0880b64d51e81995619e39163775b6db5e230f21de48f5dcb8e3cd3ae6bdad730912d15705b56e95cbd399a544752eb28be3500b48e47fa58bd1850afa56843848fd2e6b4db8c0a2ac39aa8775a5244b3e7091e76fa48fec44e7e582df2e67ed0f9ba48ea3bc91fdb823340b32dd6f9e44d928cf0b65b35c96e0c82d113d3c7b5a2d9ae0b35d09ad196890ef860863dac154bde48fc5d3681675ad68348ff48c7e78a4c39cde693e791de69c2c6e193ad49956c32dbb457c1763) (s 93 (k 5 9 3 5 17 0x7274ab87a2aca0eb395b29d619d9ee746083b7b619d31ca8bf5120cff1995bb3ecbd6a6db3f0eb6ac899651225f19eaa5ccfa2c469d603ecd373beabbf1ab62d86aa44bf65d825ccb22cae8ac6bb01bae40bf1b55edb19d399d635aa99c38db7cec40e4f3454bbd5161985ace0c36fd6b9d2fc619a3c87a962e1c52cebb1fad13f73af5749d78e319234a2c97140a187a47580d8b8c99d091933bf3a4b535502097ecbf739a5deb394266ec12665e57458e56026e24758d71933a11133a1279a6d454bb9634a2c56e1373ce592192a9675d8e6bc57bd94ebac810502a575943bd66c54e5ea94ee83018e409386c6ac899642f02ecb0cd44b9d113c4407703a51163596db5dac26b10c416c96aa3c86a5635e65b5d203653533b961b74f3183c7d74b3ad16b500d3cc657e32da94a364a6d73ceb5e1a9dec407946b03e8bf1a87a360335f2c2d5aa46bcaf6b05e503e68ce2933c32c5e97e3c4837d2daf72cad78033f4b81827c9a0c769eda49535a19d286b42f94fb9562e728d0011c2477f6ff5265e95c28425a97c951a0321ee5b9b46b5b48325b9d16e93afc62354bb1bd3) (k 5 9 4 5 16 0x5abdd46c1099a5c245dca0b5cb9428e8d194319ab911913a4b8b1ba5128b459f0e10ee806b5cb9f810a1bcdc145639ac92072ca01ad966a868a97a3ec65598d92cb4725626f952e4a7cd36f96e5890ebe552e458335a67a8d22e2b7b3876a5567cca32dd9ce70eac1bc86d0e1f3f9651131202e32e78d14ba0d4dbe3c1ba708f9e475d8cc6591bfd5cfa181feae7fd6534daf582c685ba90df1b0da3b2d52357a389719752ee6a35e175b4cfac897e3dab1603b5a1cf331e0e768d55271cf65c3cbb90770faa1ad398304d51cf36719502bc76a03d85231791a7dd450dcb12ceb8da37a1f19b4e0ccf2231e573586db2d499e03211976e2419366c339bca259f7e4e168cd41e44f25ae78e44f3630e8645c384f5ea75c28d7338900ccf39a4355b75f11184a5f526c3adcb466b9a39644b1552f57f918d87637536fcb47b1a67d846e63aace6e56a35526cd0869a2496a87aa3896ea85c0c89af3b5a3a005d8d4eb25c33cf3070bae7d0cd6d374da1dd680b51bfd78c5335e6bf272cc6eb4dc87aa5d4ee5896758648bbe69bbcd20f9fe635d33dc126dcb42e56b0d72c4ba2f12378ed6bd13433663bd4037d042f2ba1b399e64b4ebb51bf2b654e43e7a1d842d869deeaa312f06f4f6b)))) (s 78 (s 122 (k 5 8 3 5 13 0x44f2087a00cacb9c418ce6c5433d247114df522ce0644c736d9af1a13dd50b75319168902f4b245186dca402cd684b488c7cbe93a6437a688321888338995aa4699644f4103fcbb32f1a72ea789878cd3aba1b652f016dd12dab22c1423163d4a141fafe4dd3c4bde4106f4f6b7ce36725a35e66d6e538b20644d12f4e49b5e2b35462422e2b569b463f2437a7d5b93855ce968c3c816deebb7b10d9e276febe068168381a261f2f67dca0c0bb23e72b5363917bd3a907a3c5dbcf81b4d988d54b8ead064b4c6a381a5c43e9e9463143c1615a53) (k 5 9 4 5 17 0x6a7112c1cad12477b2c75f2e27422e9f278ffaf2b2541b6d13e3bb2f1e87a039a49faf75a998912bada0dd096de269529b9476f3674d5896635abfe6d998f2b09b0b4cf9dd69f4c56e6d337e41ed20cc4f85b27b118c8153c1f56c34ab917c98754dd29d6da7fa9cfba01393212a0e956f976a83d660e45f51e51572652e73eafd39c7a41ed79989b0947ef3f65b3709a036a62bb5f875ed5897ca67d670b365e74e9abd9663a4f5724ab655c86e4f73871bd86916a4933cee0e5e34167c34568c580d00f4cce83519212f97e0e1fa916958c74ea93b346ba18375c14590f9406bd76acafd40f458964bc78ad171ea3a649223ad17c759b4c00db0cf876b35c16eb7318911771d6da25b2ad696a78c62ec3560f1419de9325c0824dd5a88b44897c3f52f5da4d9f244acbe1924c58f2bdac973275942592e1d8f459a58c2baaef3d4890e70b509d4790e715dad162e706ab5e981e76bd3070ca6a11eb9258b51ed62b4c9a5b0debf176fa5ebf698b41a75c301e64b2c5c7745c075b5625f284d66f87a2d6200debb0d3ae1b407c3eaf07a038f497a76598c924922f81d478a0a81e9a0daa50d8af861cf2baf4eac86e4e6b)) (s 70 (s 122 (k 5 8 2 5 18 0x24bb90f4af11ca8974925a5cc4fdac16da27970ab93d57a9be011d8096197ecd41a75897236dac20a4f558d6ca2787751ac7804335b3b1c522922eb56c3e1ab78de95e562b608524bb2e11c52d405c64cf0240db3df13879ac30189723d4a8d63d0c564f95234e84bb1ed70c224d5d093825afa563d0f6b366db48bf97b1094b94325a489635f5799cbe52258de85b6d6db64c492dc99174a23587698bd809c8651b01a23629e0412d6be4873d4adf55a8d4ad1343628aaf6c1c1834dc9aa7720503366568906eb7d576354bd52859b0312f6b227634bbd975e4a67a32f92316e27d275257a96b7e962b6b3f892e627de5cb9ae562354aa48949ee5cb8333903ead46dd304cf2241c189c41ed7eb29a4e2dc09bd3) (s 126 (k 5 9 3 5 18 0x1a6c9f6a3bca50e55db04f69a2dfda2124e27a5354537cc12cdc6809b109ed4c56e96d09e559d74de55b2437cfd4d097a63650b0e56f44bfd296d941ca8334aed60373cef9f38041be7c50e1a8352c86968b5096ac91b50f3dab5f73352662fd3a2dfc36c9d8d8e15623b0a913e83541e6d020b3d9a874ac4b355afb34499dcd6b3756fc4d025643919a89e4e1c20810a8683100b313fab61ab401b1dc771cd5a42774e26d30c6dd345b623bfd6758ef4abf8c1ee8c6c9274f156f9031f3a09ec53b45a5e4c1ac469b04b8e8350b81354957d58645fa745ace69e64655f65ab11fad6af2b4ab3ccd64901b1ce9804c43520f6bcacb32770f9f38734be5a6090af3cfd351a83639817166b9d2c4bc1b64afa6acce16ae470976073850684e1b307221ab376a0e66ad46360f800723167a93606ddae7902621b0061b7864cbaeb371615694e4a8faba1ac5c06b5656c34aaafa04220b321ed92d3ce00a7df8d12fcd35553119a964d7abb2666496ae86913e4ee569c1f9307e180d07b584db5a2741b36c3e245a655b64e6f57166df5990b4cab66643359a865269626b573554e930cc47ab4d6d374a317a3250ad566ed57cc1f184d32cc6cd3656b52d07a5b93) (k 5 8 4 5 14 0x173e36fd2b4a5f2ba5f4dc3d8674b7f514d18f9d31ba25c99956d68fed63ad621d20dcab6bb1bac3092e6c34a748ad2a61aae04ac08b5f50aaa52bdac8b0c8650bcca0f6fe1e5629458b43a3435ca2b6d5268fc8b9e68b1e4545c8d1eaf0f75d2bd804da0d445c276fe1e5625b6db1deb000f6189e0b1c8ae93a586df1b5e6439998ae93e7ed7a9ebc39b403e1de75668d2a98aedefce933b5cfb5f0d66de67e49116d5b93))) (s 66 (k 5 9 4 5 19 0x6c91f62142b6da2df6a0862add547b10cf2205e5993ec635f0d6219e37d88c83754916f36c6b5f66c10749bb2902522df0d1ae4bec9d645c8f5426c1d0645f970fdbc82de45f579580d721a81a47f5e34fcc96c0d657c8be09321bec4d62bd7da4736a4b9222e4d3e35b4c0556fcceb12c134923f13431283cadad66ede95d5acd23e848e4b09a64e4b94a92c12fcceb367abc9cadae4f650a26679dbe43815dbe430e4fb1966ce59dbe0989f248b65659761336f127e645b9309a22cffcc9ea3acff24f6260a35cc6ed1e446fc3ac8ba07839f2b8ea5ccf204235489cb92392d0708d77e13714b841a7a549615f660faad29aab6446ca458ad2df8a5cf079a427e36b09ab442ee792972c838ca835e7d58ad5480f0157f5766c5134a30ed6a604d4a6a47a93db9ca6257d9bced6a98eef9a66958d6416f54cd2054b9d68550695e2b370efb40902c102418966a1790f506b443eacc681ed9d78ed02d976bf4c0df4e8f0b35a1b4c5a6a590e4795b252f1214b24eb9d10c4a464a0b3594d4e391d74a0cdbd79a0ed6fd054a3bb584d5ae39a5e4ccacd9c27423507798498a702ef26cd6b3c873d5139f14f6a20eacf02b1b0d02e5c0045d2e01764c4ef3c31203d2bcf57e93668335b6dd5e55716c742353dafa4d9933caf6bc5005c072b10a366b6b480bd5ebd8960111a90573b7875e2a1cecb12dc9bd3) (k 5 9 3 4 16 0x312193399112ab8474cea0b9964d699110c64cc6b449ed53bb30067cc905ad52b79966749bade458d6e994982665c7a6234c2d590158f2bf5cbeab32d36dbdf602c82937e4659359d73f2b645f65acfc55b3526fc0188d0294a821b2ca90c06f4eb6a175cbd10bc8e52058291f799bc0818e5d5743444be2479a8842dceb547d5b0d12e1dc8657029a5ac33d4e26c8937e36d926c37598b74f8dc32ee6825f9917697a7231ad468e7e76a977a5b3f533cb9ad01e234576b8690ff1961b2e2948d68876312d46edf8ad78ba93c8b33ccde8c31d3136a56e5b2496c8e9bb08ba1b0d41b2313e5689f14e7ced22d6b1ac13027c9c5be902636bca7a70a6744e1fe409cac1284c1825b5d8cd982ab0176beac9dc3970435ca438e7dac1637ab146cacb54d962badb57d6db262141738504c518bbd92b38cfcd82d131970d52b1ad07294be0a5301e6ab3b259fb5d6d93a110f2344b49ecb119b3b522570b8378104d2223046ab7939655ba8d8765c2c71395dc6f362d14bb1a53)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 91 (s 90 u0 (s 94 u1 (s 86 u2 (s 98 u3 u4)))) (s 86 (s 79 u5 (s 95 u6 (s 87 u7 u8))) (s 74 (s 126 u9 (s 134 u10 (s 146 u11 u12))) (s 98 u13 (s 94 (s 146 u14 (s 134 u15 u16)) (s 134 u17 (s 102 u18 (s 106 u19 (s 90 u20 u21)))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
