import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1`

Proves hypothesis `H1` of `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x201000080000000000000000000000
private def initB : Nat := 0x20000000000000000000000001fe000000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
        i.val = 108 ∨ i.val = 117 ∨ i.val = 91 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 117 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 91 (by decide)]
      exact hp3
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 117) ∨ i.val = 217 := by decide +kernel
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


private def palCh0 : Nat := 0x2d22282034292fa8b8337730a9ae7a8c31a72e579db0af2c3532a35c76aa98363d4b6b82885ea4a2596538a544795f62587c5aa652679a3f8a3b7f9e3a99a0435d789b8054699f836a94963784936049a13c4f569c51904d61485039554081918b647b95429747854c53668d3e89874692458e4e
private def palNc0 : Nat := 0xb528a8b22922579d2e2f3d77317aaeafa32cb03536a93f6b65433299a267383aa7aa495d79a5a45ea6448c7651526037393b8862597c84834b617b3c7f694d8a9e9a8098589ca0785493a19f5f6a4f9481825596645c8d425a48668b505647853e954c46979b53904091894587928e4e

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
private theorem u0 : Impossible (0x4000601000880000000000000000000000, 0x20000000000000000000000001fe000000000000000000000000000) :=
  (s 137 (k 5 7 3 5 13 0xca2cb2b67645965e9bee05e425b2d806395b87b2d02e8e4b4c623aafb2604fd983f36f0c56808eaf68cfd3aaa368bbef05e4637da37c0e19cdc2befe425cad16fa91bf8a2988e520590dd44f52c3e051389ae547aed1389357b4bd31670b6a9aa536698cd018109699e1d96e36570f72a2eca899b3) (s 149 (k 5 8 4 5 15 0xc40e24e93caf0800eeab3a25933e9e0d7203dd090e7499a320de6736e11a9c2e59170cee74396acb2cd9fad8184be02758279b4d12fae6c91b5735a1dd59f16736eb9806e6b51aa3d301a711d1c53960466cbb9faf9c3bee9bad42f19cd2e4b3f9abb769f9dcbdad76bd76a3955e436cf8a2f315a548a9e61954bd78d52878d374a1eb43e7a2478939a340a2f3a1b8d2a624480482c33ecc8635e28dc76ed788d655d448d6d23369864dbf5372d4b) (s 135 (k 5 8 2 5 13 0x2dba5378bbd2f383c64478982c96eb76a557be59688df29dad46d9f048cd884dbbfee9ebb46985a357af06b1c97119ee4b9b59edb48d6bb44f048ce00eee332916dbd1e69bc538b966a9dfee56b5326dd0d328c1aecaf7d26cf0dbac59559f344e1f44f645bfbaaaed3437afb3c4aa0a62bd71b74cc692eeef8a1a72325a08d6d232cb8252edbab4bad0e89c4b07cf7cdf352f0fb5d5f1a3344d5f457de568d782f13b47df2a847a1f3158d643) (k 5 9 4 5 18 0x1b6b2e162782459ba92e6f9136cfad4eab21ba9b7c11797199b5effafce246357727a0d10e26cf351a4752e498b31db13566a1d890412d2f89ae4162bb4936666a524c39e2a525e26977be744e7205cd6f90d6d1fa7966ef2e7136a6bb576df37a6231daf972e3354f4e0b64d12db013578ce97c5fd2d472a2c86b361027055b5d69b3e1ad5f8b1a21a8d56392968c92644f3399baf9681ce98cdba43d46e8eaf59a6cfc9b69d77a467ab7f9a80719a67b6db77c132188e86b4d2a60da0219ac4d678378b33df2d8185b9d67c504f4b09a6abdf33a5b33dcb114b07c2910e89bcd9dadb477ed4aaef47cef7a17d16b3bada6d573efac650a7e474de6bad1dd866ef6215086a59cf43acf312f2ba4bb36bd613e5b69f9278cf1495214560973ae2e0106dd2878f2d65449e812d92070bd4bccba846ce6906d69e166a140c5efbb4405764d170b71fbe60edf885c4d72ce6af77221e81add7c051d592491ac876f9be685ed60d2da1b71fbe3537242f02338aecb5cc2a9f5984ba20cdba0211badcce96736cf224205f1076bd7834b98972b40ec421a00284b20d9cdbe09fa5441185f16b97a0e40ce6aed02c4fccd9e0440eb972e899004635c267b4e850a5dc4ba05d090625d1266e650b72e1ad4f33c5e97b5bae0e28594ca4e9a0ba62346743))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x4000201000880000000000000000000000, 0x20000000000000000000000005fe000000000000000000000000000) :=
  (s 136 (s 90 (k 5 8 3 5 14 0x7b74e4ba4127ab753a9c3df77bfee47e3988f819ec53d5efb646c6f3641f74fd3caeb8b827597ac25144cf6ead90a1954696e378667b476904c9689f8da6e93d2d451fa646cbe9d248858ee8c5188c5680e199eefba19b3c58a304e972d125f3d2704e88b4dd556eb7543893dcc6588f2f4f475971cb379bab6ff0678b018f751967b29f3ba1e3d0d269aa4780c02d69f561b5d449e0f1ae2af304573c8fd6ed38d27e38afd6c23c86b6f56922b126f3569c1319b751469b8501a74e29060f1c6d6c21fe66e243e8c4b) (s 86 (k 5 8 3 5 16 0xfb74b9cd39b84d461b466cf1447392799be3004c7391b59bfdc8d18dab6ebd66f4e0b9ed42c9483617ace97c2df990f45b5dff694f500aa10bc4a9fd4a239badf2e49a0f15eba1fe5e97e78cc52bfe1632ab3ef837d32de399250b926334d3fd370614cf695ff1979b4b95187db7688985db68b331cfca49e31ebb2ec773da859ed83807e653649a8e473371b92c936a25b2de08a7ea2e64b3371982649a0f470ba5c584499bc347267fabde4f46447ad4ad3bede17882dc88237a6a769d16f0d571cf9130a6ead7d1f1cd2f4461ca55566e9ecb21dcadd2113dbb5362f36a9c950f04c97882dd33dd5ed1e1643) (k 5 9 3 5 20 0xb2ea115e69e1b8a4dbc4b0ce76ae5459ed11b7fb7a7aaa301c644e159cb07d4cd38be73271b97b4dad5f931cfc92dd0b92e5ed3d5a9b5477fdeaf8ba980d1255e8c56a9fa404b17e4a8e4e2ec1384c0641b75b859cd0dbc0076abb4af641989aa54f50e586d03e978ae89e34db33749a805eae886996ea9f1827ab01ca68987f2ee59568df9a270bae78ae1f065dd6851afb5a8834797f354ff4a8e39b13d2eddfadf7265a22babe9aa97d517b1344c50c76ef32f18e7462b5078372e86cb35546d906296198e6d782ed92ad3dd4397e35db3cd1ead1ea4a1077b50ba00e597560392633d0cfde77a9b66ebad20619d8134baf2689c86bd796e39f2cd3e3992f67e93063996e85a33a7437aaebe4dd733c412956fcf06eb5e27bae85b8c96956427ac241f6d71f5f40ff4ab7e79250b8ae46f1ccb0eb36fffc5d8456e580fe681fcf6ca1669f6c99ee5ee74655f4d94d37ee273d5b17bd68a8f56b0cafba3afe114fcc5384c386299ec13d59258477c57ae2b99ba3926c4e86dd20dae464b646a288cc9869134cf1e481cd36b893a959759ead800cd3a2f6a131243b42fafc9d180f17734350be9c56652b25fabc1b9634cafbe109d6db7ea73b94b7f065b8dbad66b80ad1e2cad22fc7c8e917f1ab4166236a7a9bfff5e652dc4827bac9b48998db4ea1e23dce92c9a9e37603de44f27a374cb7ea52826f4ed32ded3065a9e9d1f1cd2ec3b4ed66c533e2bc9c8d826c586d25e99452d352c2c13abf5c69d5f58456e580f368156d16f65337235f3e0d4dd56b907c36cd7d5abdad711fadbafa97f344bdd47742f1da8f612196f4cd68f8e6970cd1361ee6efe098adcb51a21bab92e33532d8b62643))) (s 130 (s 76 (k 5 9 4 5 18 0x59f4f903113a6845a659ae655dc1da483465698d216391bf6b08041326e9923357be1a43dcd9106d529b706342adf560beded865c36937fab32ea681c176b94bdf4432c6bc77b4596489ccd2cf86db6eaf7a65999f05b6dd5e7aace91df3238cc0a18b0cf77b67819bbda1057b67ed64bb11e660a32f4ef6df3b3e3227be1138ac7ba74a6026f977956d990ecb285ed13f67bd16dfe3050666395a27a5bf899bede0ad3679d323641bf491d8ad98cdf6fb4ccccb31b4754cb3c10f1a3e0a8333a272b6af054aeca1a6f83872c3ccdf331e344d479945e9f576c825e984da2f6995017c0d6d782f8795d19b658f05fb679f9e3486c4c96affb92ad9960fabf263959ac721d827821304bbb51ad10ff52af618db09bfdf3367bd713abee91138086f14a9a1354acde26aad5aab5e09734e086c729cf1d4d0b119a6e93b8cd6af072a7469a0705198285ca90fccb1a2e76b05faa92659d139816d3586e502fa07c0b4fc2739e45633426b004e36c136cc8779901879921634cd6686b77bd0d304b9ed77fb) (s 146 (k 5 8 3 4 16 0x1725795019af5c818e486b500cebabd9a434cf223dbeae88c5ed47ba70ebb5138165f44e0485eff605df3ad036a1342f2603b503c56e30532737ab822d3f175a6d26f85567e1f1059ac0dcbdc2c56d3ea7d3dccb7f0e321bf5dc626ffa4bb4e1d228f9da76d9858abd7537f6a17b66d34db845425c22a6d3f276580e92b5c86da74e857b71e3626bb6b688c0869ac69a9ccc9996d9def0957f79d787f4abfe206e365b6bd5c0627eb6d361ed9eae04100d4b7db4dd3864bb5ef34a174234d5ef6fd5eafacce0988f07a69827c92ef75f4c0be4e1fe98d454e5227027180c3684d502d9c79db32f59d6358a4a8d933d4beba6d32ee3019d233) (s 96 (k 5 7 2 5 12 0x4792a40319a093ef648af064aa4fb48f1f7427e69b4fba1493eae8308ebedda7a7c039bfb536f933ae837bda76ebe51c62326ebd208fba08ac06881f0689ccb327235cfd743c9bbd7e0d69d93eed9da775df6c9d69b8e08eb) (k 5 9 3 5 16 0x1b297d0d11b29e52b43d4b5ca57d7b5a54d6998db5967f5d558841bb53c8ee666f90da85e950da68091ad30443f05c128743d6905c8363194b81ae70ecb0a8342c26b17549d649314401b4decc773af4b5a72352f552ada598de9b4c6ac4d8e6c165b953bafab91b2cbbd0b120341b65d25d66fcda6c9391a8798df2723759da92eb7d2d78fcdb324d9992da91ec0ea5d4d07236e9f2037efb9de2f1a6e9724fc70a1267a90f418752ee8c9a3d5ee27bafbdf96af713dd742c064903c5723d48cff07fc9c3f1365a27ce66a9cd4128175350aef70db4f8c6ea11d0dea4ee54c929c8ad5205dfec9375c93a35bc6b4d6675b8c1497a275203ef75499ec3e510b05abd100f9861a8d9b87bffbd7fcd06eb77e72381ae24e2703a243f27c67b66a13f18392629dda5d78261eef7cbe6eb76cdee0377baf301f240f920f365d666600493af8342c69c2b9c93e6a21d3af04e06927e148f6b0436e3d2c66b88eeac42c1889a3deb3ac121b5c497611cd58f477dad42c1c5635c0d7396609c8d91abced849f019644ea5336ef0db5cd0126f96dd7525ef6c1ade0c56dfed64ad21b6cc6b7e32c9dfb91a7b9ae78e4293cd8220dd6e5717ee50078e2b42f6b31bbdd0a1578a7d0d2d72a3b5abcf4f536ca5ec5acd3d99be57835ad6e978cd07d36ab8bb095a0ed3ea70d72a305c4a0d2df8b2ab50492dfd5ef5f9354852ff7fcfa699c380e3f6ab5e7935c82e1192abbfdbf391b65f3679d3477b81cc8ccd48c6d1e94f484c74345eafe6f0ed5ebe4df7f93bce0847b5864caef82aeddf14fb6ef8acbd8aef07a58d315b579111589c9c1a160b2a07de684bcd068b72256d3ee5c051a6d5b57fb94a9fd4a359e9724ccb)))) (s 124 (s 146 (k 5 7 3 4 14 0x119f2b488cc6f0ccff69f115a3a7eac3ba25896f528bcb346fc5f3497e271acb35996e7cf16bb9d229c59665f6589e6b0fab01b0d20fbad6582d3eae72b5fc196c4e16e6deae887903f2363962566e168bb531db45d8664fa6b5533030df0bc5d66cfd21f7acd9f9cea9a2f02c9935762b2cb9ba8de391bfd6f16d4d4639a3e918625ae6abc52822076c9d6f9aae5c12ecb94812abe0f6f9a8f0b) (k 5 9 3 5 19 0xc9c5b1c9660414f6dc1e1193349a589fa407825692d0f098193d5bbdcbbd53004a8c4b7e68915b295a2733d95579cc156b832cc68c866b8ca62c4e7d9b3cb9a8df3f89d6c738cc1ed5f8b4b5ce6d318589b34a555ed2fa637acb5195f6dff4c75b1cd862acdd1749d02ee335e6ed20c18d4a37ca310e0c61bf39da69ab8278064cb34490f418637cb53605464d06813c67a3acb0d96604b4a9da6a57bb4cf7035b5a5e2dc1efd0135e68c7e629eaf57dc4ddd1edc4d7595c4a5981176a732bff325cae042eefcf47e331bc5473ee1489b8cba13810ce8340965d56897ef556bd4e608534ad0684e41ba712f2627b2e28ca5e3fd3a25f55fcdf9e5c15a409e2da1a5a8ed27dc28a95014bcdf0fb3bb74942f3767d1c9f30a3f33db8dc9680e6955d5f52a8f3cc54cba3361c8da69f76ae07ac9f71e7575a78d2ac25f971933d118f6fd4af29967c6ede3425b1009f8d4a054678a62af4a1acc99332c99f92646ba32acc6cb3d357af3cbca00c53bdc789c1bd68293a20d19931a72b6af5e25594a6af4ad3ca57992d4664bb61a35d5e653519dd32c9274836171e69b25a7933ddd2af9e6e4833825b859a6cc6e81ede1eea68d7579c28a67b1eda3b8da8db3d1998e56d52cf85a95a8f4c67f98d0460a69b52178d2e36fb5f88ccc7a5b4d8ee2785241893f6ccf6b83da49b5e7db5fbe97b34c68c55abf64f9e9233e1a24f29cc286346b02c76d5f6dddaf22afb2f54f3fcef895eac8e18112dabe52ccda6c8d8715d4d61a35adbe84ae52948cc96c7746697d5be5151b0c5f3c831a6d96f97a678f95e7dcfb2418d3787bedb9cedb559658771b12ceb)) (s 133 (s 146 (k 5 8 2 4 14 0x3544bdf74512e7425bd226f56192510d8de59328a325abacdae6b69de41b41a690a773d4a0fab34dae432d5ccb8b1a27e9951d8757a37da2dde9abd071964076d7075a3311f2756b570b7899a7c322c85be4eaf4b46196af41c7e5f65839f883325d7867bd701bada3b0326193ae0b54e91eb56bd7d30c89fddd12830dae92bdf8ce865ba5abb071e27c68647ffe4de9c0c9ba6792d01b81fea0f41d756c4cd2e3a98b) (k 5 9 3 5 19 0xb4a2bcc888ed0e473f6df0a6a4cb5e76922603c49569960a303174503f657bf919097b5826466416098deae073208c182e66d01fef56a189fcd03f241bb5193c18cd19a69b75b64d8bdac16a58287a33f5a879a473e23f212cd2a780d3212f6b926837b2a2af5e75366091a44fdad06b300905e3341b2dea001213c15aaf72512fb6907ed7e9f1e89718d740ba1196c4d7305cd229d1adc100ba1313b501c161b5784a8780f6b4649331ba42cadbdcb8f99fc5a4f16ed6636268134b82df9f8d8689e0631f887067a536dffc9b74743c0d06ec93220fb9c93f48ef48bbd326b16ccda6de7ee9a869b6e3587f6a7a79358bd263b4d23911da6d46c2d82fe769c6644c7689f85d0cb9e2d6a44d13d1fa4cd205e26c1669d3eab19d0deb19b5494d357bd5033c9bd35f9d5ec95e68361db74c9e8275cc1653733b4ca6ed7b3db37f4cad7a7a4cb2b9d279dd34d1cca6b9b24ac2f66a33a650ff9c2d25b04f4f5ca2e97b6cf4ccb4db15bf34e64b44fd5a2cbe7ab447aac5f6b8826b53d2d46c99210d7e797b8cc4e26b27c9b278b5e7a5d5e8f32bdd8ef58b5eb6fc246136cf6c645b719dabfdf4d0a09e89a5c5a1c7699ed3d39ecd6a69f4426dc2f7ca8531ddd0c93b2cb6c1c1390f74b8a621231bc7b5087e591ffdce5eec37a0666b17e97a5c6908d39e93d5a271289ba5f0b4b518a7d2836b3b89bbac85e812465908f4bab3acb3178b72212f5381c224ad31a073208c9b72b60ad2e315ba3da1ddb3304995f7d4e1f9922e1b40f859962b4eb97352e3c1a06b05b2dac4759d13c15af733c58eede68de5464da7a5d0cd20752d1579d58d3)) (s 127 (k 5 9 3 5 16 0x18ae913c01963963f05efa5d5c28cd669ad9198d7caf159a6d267c335ab48ac157bf577b428efd2d49c6534584b4e9023394f147273546a50c123ff93f0d79e5f489f6596eadb276fbdca330389affb5ab91c52ab85b47b4ef55ced7beedf626da3f1755c936513d94ebb9fb28ccebd2c46034cf82f08d1c7eb46b0e5971a1e6bb4124130198d33c0d12f27e199307d975cc6cd2d9b9f544f041acb22746675c16c37ce6427eb50968106f1756a912e13739bd38719e48b6db28dda99e47227cb0499e739f17e5ddf70ea35ce741a715344105e67789978fa0d4f567ba32af797d227a42a0cc6e4cb7fa8d61b27fe64cf6755a25a8a6a0c7373b5cad392623d1eadabcd6af3b5e81e821e2557af3cbea6a9fd30da1348379b7e9b2597c7f5d79828a6baf85376fd3d2e060b55cb6afcdbede02f3e182e96e9b4f9d32991abd9e26062371df74546ff2364a0f470d2eaed515e113b98ed42f1a27464b64ba0ccb626eb33519ee629e9a43541daab3aad122769a12096c5789e1be595d453795ba1a43b11a375d9659f8d2f56c933add62f7a7582fd902684f5e1072412f6b) (k 5 9 4 5 16 0x76de264f93e4e0c1ca15ffcbb248ff89fc50389793c1f27cbe6de2f47e5baf5fc9e3c8f4e5d2bcdd649edc8755e4cd37c95e5560d8980ddc9f30a03086b377a2619f820f6b69a21b68f6d57c2df3878b35295d6d7ad45962d63baedf84bcc12144ae86edfa5ae54779b3afd36565df655fa4f5eadce1367a3285306d5eeaa8b61f2787d995b55a8f19ead20fc1eb68e68ba4f97d65979b6e9d93e6144af0b74ed39680c4b6b6503bed0a1d63586519c932cea81d1990d19a25b110f2c9d6bcda6e4eb7dab4f9a564cf5754ebcdb475ae6b747d5ec7568778af2df676996803c2e72b5cd3e07466fb4ef35a21f01e81ac8623d5be50dd03375f86cb4c68581e66b9f8989b2a9dfb99ff4f1194f16a1f6fd5f3a3315b9a557ffd65d39638d66cb7d1ba8d675badfa23354cee31a21c17c9ddab4f92640065b0db7fd97e4f730ff1cbe7245da2cc6be9b7dcef2ae5a39ad6853e003320c910c9ebf6e7f3c167e982f345efc49cc162c21cedbae6535c0f6932723d5eadc787da38de036ef1bcc9c00c5280c99d7560e73edd57db997c50066db6e077867298d70b676a6d21d090646355b2f0bd5eaf466acb60bc267b42e73479db7c2268a2cec8076bdbe39dea56a0f41d7b58d3))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x4400201000080000000000000000000000, 0x20000000000000000000000001fe000800000000000000000000000) :=
  (s 107 (s 88 (k 5 7 3 5 14 0x3a89f0e0339a959b870a79d48288b3af9a6de18e942f0f49dae53539851d723718282758283744e8c16475cdebbfe95e018e85c320049864129c466758a7ce778538acd68b7c1f11e0415d49c24af6c95e84c2949ca3645449e110d4260322e969b712e84ca48db287800aea4a4f4173) (s 76 (k 5 7 2 5 18 0x33487ed348705e6a7e34132e59f812f4b5ef503358684d76b566b67bb9313895a7e258093bda866a042773f2243399b85fb35c9131bc0f16865821312233a5ac7c6cbeac4773d2e27253839385c6a6ab6dda6ad3518adb74270e33e921b0ca9825e8b8059b1133c638658bc37ea12675158e796ad7321f74049b39b3cdb6926ae0e67874c9233f8ad869c6dab9139963355ab4fe6f5867c783) (s 90 (k 5 8 2 4 13 0x136f714ec24f193ae9cda6833861b993c00d958e0a8c068900e0c7ac8977ba1a237848e96b1c19fa4e95c8268aa77a0a95ea04a5723e4f3139b8c473b5aa191fcd45c69cec6b2a707377b4511b8d13d79d361a0dbbd8a2373ced039d374a0ca6f3351da4d831deafb4c66b993a73f9bd78395b1ac143d00c1805b4d44c84678b6cf03eb207f8d164614c538036e0066d3429e361a722b) (k 5 9 3 5 16 0x232734fac5684d94d56825f0a2b4e626ce1acf2e05492a74cc4ef781bd4e0825f16b1d09c5665956cbcca49cdd3d18fc74a770a22d06b4fb24754eb3f2e046599354c5e0467f85279930678e4489b632d4d06e9665f334da67da14d43dd8db5698930c90fdc8679b6f8d09c8d94e6971e90983324971e89bbf5d0867f9ed4af2d30a619e5be32e19eab4af292d34212715b1355a84e986e8495d4d25ff1179dad2a5772beaf74a2e6734bba2d17491270debc38d16d7a82912765ea70b1998d5da95bf38ae4719eafa9d4f53fe6a922f8942ed5d4c9215da9d9e335492429aed0a333763f341d4dc49963986e63489f4cc6d9e54e36250f675b6cf5ee4456723578448bc4617c314a991669c4e9d7b541eb3d4a901699b8c21f4db67f0acdc1456a4f5347e07f5367b8552f2a15e154f61f73f18ac75084ce98cd91e04ba2509bd72355377832058886f2b759e5c08cb666397668313ef17be62c371181173c5a3f337ca1659537da8990d5ca4e9cb6e9f50935daf4192e2f334e06d09f871c2e0fde9ab897426281710298cde0c38ac860324ee2799e323ca6a9deb4f4a91a6d93ea62995e1f6e23866ca804f8599365075603b1aedd38a0129c51dcd09034d2e391864d2a321aecc9267893419936dab379b91fe0e9bed2bfc9f98e323e91feb83b6561c576b838298aa341bd29763442d75254f734258d53c188346783)))) (s 89 (s 135 (k 5 8 2 5 15 0x97ab95e3f7c660ef38ab8def9d6506e96458a7dbf1719af9befc491a0dd1e337c90f1adfdff6864588de6b2cf376a1f6414c06cab922c8313c5efadc6caf3520cc4d4b44a171223369a8cd18d456d34d60ea58e50f5a49d19e37dd7643771eceeb95b89dce3391905c907c411635c97e91e23028a4d56fde876cc9e14f3e87e70f9fd394dd255c8e3207fbd7365917a9527e364f5269e8981c11114bdac336798dfaf12a5a338bfafdfeaa5faa9ff593b4afd74f2149bfd3ceb6d0da99cdeafeb83f93bb06b1e70e668d0f0b23cc27558d3) (s 79 (k 5 8 3 5 14 0x45cee34c2f25e56c9702aaf8429019cd5fce33d62f83de21572312e799393ec589d6d93de4009354a37da7c351b85c6804fcd09cad42e3390fa649e359e71da70afcc7983274da43e2e0414ecb91a0e646778f4093acf9e1843538a5a6d43d19e8a5bc4626ab7c1127e0034264364f8ca931ac2684d21e3d173469a9079913c559b0df2bbb5a33076236b9c4c0bf69f7355a15f234609355626176b4c93d4835da80070378bc5cfb8931e67b74f3db3cd9497e43739f138614c8b) (k 5 9 3 5 16 0x1eda642f5109f669be1369b73f6aa2ecfbffd6d93813f7c25af81a1cd17b4e1685af5474cc8b65bda24f6879a6785dd285e8b16524f34df09917c33da79b2221a6ac1dfac9ea40a6ab6dd2bc0bc7c10d2261347370d42e3799259e0e22e4bc4b0d22e2409a80799573cdaef9d6db3c595b6cf2292f12637488bd5567a36b94910d35270e09f66cfd2c5227097cdce3a7640a0b0b244fe6891d48b853cdcec2844d0993f66ba17f7d040584a45ed3a2e92d409105903c2e1a00882cdaed402330aed7688fd484dfe65971d5eb6893b2d09e373fb9eff7aaecf45f490eb7f73f5045d1667bb6e853d5a878836db614867eddd468792267916703751ee35f75da2170a092cb2523f4273daedbbc08f93ed64f01478d31ae0988ee6df1f345bcd1abee14fdd1a2e498e52be10b8a8c0a00cc873588cf6224d8814f18a555c08cb254f6a47cb5fbb17d1a0d96e3c1a1a765ba72facc4449857a923c813cad51a07babfd817a9dae99913b524a3303f9789bea34f02e33b5dcda1a79288f53b5d16a3716a16273cbf7a0a34be06c1aef77fa96fe14b6b1aa67e96a1e693a7861591665cac8d3231026b17320b6f170bd6d95b5588c0811a77fba5ac5dd4c8c9f93b2fab))) (s 101 (s 79 (k 5 7 2 5 12 0x79b8dfd3493af7cc86343ce835e4e8c499a9aa963cecb95a08f1d9bcd1a644effbc18f73d04a98655d76f24c499e6483cc8b556391f235498733c81e4a4e79e1fa72b8d731bae37c1a34d481ced68d7adb24c899afd791ae36503e886645e0d86d73cfb350b79a8a85b15324bd9aec860cfec9831ad56e5067b75f06ab597a9b4f99f3453a41b1278c06ab65241bc7b5853) (k 5 9 3 5 16 0xa1a3dde6f0cc486a0a3cc18877ad9a0b0cc9374e55c9e37a25fca8f1850f3e638cd70e547dbd7833e60933aff6b9df6a171e4383c50b066a592f4480acb2343b9819de1e19890e99aa64cfd4d988faeb1d9c3341f26131c32359e4e8698eac19576ebe1ec69d3baffadd0c9ea4db5e6424823a1b8833f1b8c0709c3d7795b9fe158d86e03064aa1092474c71834906f82b9bd7492286e8952c16e778dd315f0212e9fa4ea480de09a0f6b35aca3365985007f9ba06793b4f92cce199dfeb424b851e9098576b4cfd46b5d9dd765aec86e2b4abfcc3a704d07c9c4ab209d321b9ad0ac79f25c90419bb5f96d972addd3d51ae80894bc1fe42f003df0506d78b47bc13de7e4db926e9a5b8795b9ea99b1857629da783f1dd7337382b047265709a44eeb6da54c5a2371cadb328f586dc8fe9e0a4b9c96cd549719dc903fc9b3e18a4a80cc161b9b30a0baaf8e670da4c0f0897704319d3b1b0df0b68d88305ce6b78f75a015748733a7d5e8d069d1adc513e0eb99278ffcbcf1d17eb45b2ceb051b2d4887f9b9d8ae461ccd8efdc519160c05c1c44ca6ae6f8e4ee1f08b24eb77670e49e871e0dd53ad193d8d1a6033cf1e86bb31b8a622f060be3a65d6434280e33dc1a16243479eccf6af712783da600dc629dbaf0403dd6f5a906b)) (s 83 (s 79 (k 5 8 2 4 14 0x27db2ea37a65961c95aec2be99d86436c85814d5469f0c86a3188e41a1546419d5629d6e811285c69c1ed2bd8825eab3e7891616fc8f2aa31a98cd05e1d90c6d344b8def2b2566ae13926ecd368cd32e998725e9f0cfa678e76a17c2018d38ce2fc13af64c5683305aacafbc361be5abb0b2c5aa31bd6a5de518aa63a4fa98fd78ba57a8cfc9b70f07659e2f93b1a649adff17b3debc4ef919e3365f061d974cf134fb96ede0b2fffe4b2c29e53) (k 5 9 4 5 19 0x2a953f2eca66055a3427d19d316eb13d9afb5f6b97acd956caba7425c069f38cda769803ba655d453e667b11b8c520b74c9720c161387a4e8c26e1ea6e8c89e3768fbe70bc8d330c7f4ce989f579ddc87a44067e97667c71ea913898792419964b0dc2ba0d2a629d344ef65a03719ac1f0aeb8cb9f6b248df8aa70a1d33c852ebd4a0c97663551ca37351aca98aa88c99d8674c94cea9d2d7384e39cb68fe1c10b1c68a77a300129df836b41e2f933359e2c46e14ccf7e9a3e0973ebc3c1fa7365afdccec3b2ec6d6a790c644a3842b555531bd6ab568848a4401aad05f67857585332d1fbf02ad96092a78a4444a3c12633a78918c55af3eceeb72794c56a0dbfd9160d73a1e8306a9aa1deef0a9ab426b37dae36b1a52d148931ab573a1309a57829b01a7ed000a137da24dd28063e437134371c1fe6af0f24ff19d91b7a1b3c1a0d73fadba7105fa9d721ae3d2c6bdaba7c314d9e1cb5a54e292ab45d30e9a00e4979bdf243079aa134b92e9214f076b64fc1493a634f68cbbaef85e5c7f0b4ff4e0c4dbedc228d2bd9299384cf46416396014aaccea0e0725de6f283dac9fb47f07a221a66352f53c5c56d949355abcc47be2f8ab759f6db8752da6f8e33641c32c86dd6fb4a855b0e96dff7f9b54a58655ecbae7baa3dd239c4d98df2683153a7accd68fd4e1191c7a9a3c485bf8e1d3f4891061575a9926e4c1d6dd6793fbc93efb3d121cc47558f770ec719a2dae6dfedf3e4ecb7ce9073314314897721f7d53ef24d38a9767f9461519e3314d87492ae134e8c6dd783d501853e1ae5724ffa182e307275d16c37ebcb8cdd67658cd21be3abd1929d6fa5ae7866351e2e1ca8e834fab)) (s 92 (k 5 9 3 5 16 0xb1b246a4515c3ea0384c57ccc1d0d6a210d7ea14e14e21309a37877221a71b4cf2933f4fea9268374f7ac69293dbacda59e2cd2ccf8512fd59e76848cc31c6d12f822baacd5ef8db179d0f99aa91d9c26ef3a05327ee5e766d22f1a68386158a6eb152453b9a1374b22fd377d2d4198cd70a48fdee699fc332d3799e9645c246fd3faa298e46a1389b35c1c918ce9f268f3573dd5970b05d56997a79170ff731856a374bb793ca952e0b37584d6a516d7736dacc823a665c246a93cdc6b7688f539dd166b77a9acd8170bcdf06cb4eb850d3da32f4b2ceb7922ce0f6b72741a663703f598f3b547c1679dad2ccb348055bad3835b43452413e19e50f8dd6a3b70a0d3b9da6f874cc7ab25cfb88d42e67a73bcbb37c8f3018a34d56ef79d5284c8fa34ce99660bef2928deeb07b4498cc931a136dc05715913bdb89d6fc7a271ded3a7193eec22b0dac4738a8f7ccfbcc1771d977abb138a42643a4e1d1bda62b2ae99ec4d49f2692fdc36897aad382cfd32b7f924d3844c394378f0bd58f37a74e1f68c6a106d371842142770a47bc5eaf2685833) (k 5 9 4 5 17 0x537a8ecf5da740668d7c51ae1b46bb90e98a647de2b71b4eb77cb46924693a6e28644e531484bd0d38669bec797670ca6df629aece1dfee19fadf7e368a5d98d2337ff7af699e6fb3abb3867430adf294c34a9e1413ed46390efd1a5a8c66ae473fcceb46807bb0c5a1deb9561ded485a3339a747261b548878a72b58152322b920672b4ef39a458aa13401374b15a4434c2fb076ae69b6684d1babed927e9b3f051e4573f926d77672b6170769dc920eb3c124edbb55e6438379a7998d3fda43f54b534268ce9dcf6e6a737592754c4f186e1b6c9c2456ab921d3419130db5bf86e3b9c23a525e15cbe93d7634eb8d3a183c402151488ceb19a334f9c2b93d18d2abfcd1fb35bb2f649126ab5d9f0c54ebbe693c371f570346f82fa089f43aee0cb15a044666264bbd09341857898cca51b8d0933af035eb3ae146be2b7c02b9e8d39deab9d969c19a9c7a6084c56087590c7275c23a334498d3523303d79374b9dcbc131265b53d1be53813489f4d7a31a0c19e38a54f933b759a5f0b8de37a81b996e362430ff3557ce13b2719439005d19903331bed1bfb9d89a7e3a564ec6b973273a00ac8b51993))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x40002010000c0000000000000000000000, 0x20000000000000000000004001fe000800000000000000000000000) :=
  (s 107 (k 5 8 3 5 17 0x2e56bf82611026e1fcf6234d11bc79291fccc4df9f8361acd63828268fce1a6e6bf2449fd60921a455cedce1add61b56bf841a73502319a7dc0999059398d83d6b9ca70580d0591ee77334d093b80f1ee5c057b5c534526e4454a8b668b55f28d96ae44f8b09a23446a0e79b930bda5279b64857fd32a7344ed729ce27166dcfe8fe9bc4deb94bde44927c159ca7aff5d26c5acd70a93a653733baca2deb54f50480bb4d08fc8a75689fbd38a9066d6c5a4f56e17338cc56c3548508d63d951fd585325b47a2e9394ca9572ae4f0b468ffa55c2eb3a4d8614519b3d5b2962c5d61baf3e2dd519b882bfeb4d4613ff49cd36a6895ce97d19ac56558283f6e9a5e2819c6d92ef415ed6a3586975228c0b) (s 101 (s 88 (k 5 8 3 5 13 0x6ad0e597aea85729a2c1e66b923f89041cd8767728761c53bdb09420a38fa69a7cf80c00ec4199ef87ab4dba24399648b8a6248fc487344f77ae1b361c3c56da44db6833be704d56f8ece12b2b9ead96730446b9f4835bed1bdd9ea833b233d8a596ed219a27c7b996704d96a1ed387b206797d51bb4d46d066615ca87348c1d9dd311e248a2815b90e709d27b90ef1461b93dceb790cb75d0659b9ee66b77e37664914dc6eb70f7e12acc56b288deb0ac1863) (k 5 9 3 5 18 0x3683729af42701de479892134fdd633506537225e8c568d055871f297451a2b6864a636025ba7c61454fb2b9a3f08d4d49ead6aec01b8f19375c97f4cd6547845ce5862b62869f44ee6d36bc82623828549c21dc97a34f47893e1266b9d3c194ddda6988f6125ba455077505da75359f6a4d351b9166542301a75fb283526a354bea8731a1568f8bd9b74142b756b0c19ee479cedfccd3c1828771a68f52d45276ce19eac12efd20ad1c58e96a654e36a86a09e55e698d6034ab13f7ce459952822f868d30c368b7dda4cc8f5cfb7b6073f2c96e8f16eb1f69a6bbde2d53c4d6e560d355bbf8d039c162a3ce66265bf8f6623749584b341edf81aedbbc057d9ea8d634ff335f868b30e6235cdcf4e9e53c6de7ee9c30498b661dd1ed548a0d654dc68cd7151a6793ae826ba85262b345054f0b14cd70ee035431c68f96387311ea51517a979b3192b0ca9f56190cfd735d422f27eb5145cac509fa1514c2c12ac7aecbfc917f927ebb76a6792ae8fe611355aadc4f0b80a7576349fe87ba12c59ee4af16224b7f84c3cc5eacd029e282bb3880aec19d8504b723530e79b458adee7a8b54ea98b0cd53533596f99f044f8260ee6b86449b0f499b3)) (s 119 (k 5 9 4 4 16 0x1129dc5807824398cd06094641b8968e33d4e303c1244b9c1b2b8c39f962abdc16b3647b658719e2ea456171b548b17981e0cd89e34732ec464c9715aae68d4eb22cd9247812ab9327120625655e2d94ac395bd72f14458b139de75cb8962e5da9c2d31a8d52c965cade455a31891caae329dfaf1221b0ca9c2d22556199d562b04f1f8d1d590b04f8fd2c13158332503c8ab3b47562775067bd3e28c36586358248bdb9ad663efaaecc6b12e4b09b7931b05530c0728ac356180661368ec00f0e0376cb1e470cf8b25e9a7ca8c4edbc7f32b3b97fe3f9854c198961613539471eeb0d9355a2aab0f0887d58a9cd23c452371ce4f80c23e8f28eac4561de6eb689acda7304a8c583588ff39cba27735723b3c5a69ff13443a2c24f7672351bc49cc00787306aab92862389b27a31866019ed64bd13827ab8cc56d4e4f24f9aa5abab3c6e4d52c78668b51ac4a34a0db148cf4b1564864afcd89b0c1992d63d876d63f3359d62fc9a9b092dc8259b3) (k 5 9 4 5 17 0x6a85fd971a0899cdd511c11128fb227840b2a28d3044726540ce174b0f082853606cca6853542be0f408c72a7a3b1457f5a559539572e2c39ba494a32aca62a75e6b82fd789b72af57e8db85322625f243b8ad120ad2afe8c62c9c8801abdd181ceb3ae26b8164bd3382897eb5c566e6b95153a1a8dd6325c95ce525798c592afdee6d73160163bd54d579df9319a1f2449a70e9bd073067aa2a74f542b2af59ebd56b574e0b179873e18af65581c0282fb3478d303ad5e1bb80e623226b9e0a3758e3c5a3e9e45be459c65f20ba583345d242557c2056639573d9f190bc8b02d4664f337c223ae837239bd5d615eaaff4f2b89f4eba0e1a8df8949e57321a6f16e4dabc4f0e9f94e298cd32ee40e7c936783cce99c88aa3334c58a93a6801a3c432711b92a706bca7d99a0975a3a4a9af54ba46ab3e9caad44d33a775d5953fcb57164d00695345b2e9c33f957ca6034d820e69b22b91efd315f59f56e3e4c57230492d0c4fabe7ba5cf776a5a654c126cc8fb47d5eaa6cc39b13553ee148dbf5c837170b5d31588d3a635865ab8508e9b6470c36725b6488a1b20ce33145248f6b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x4000201000080000000000000000000000, 0x20000000000000000000004001fe000840000000000000000000000) :=
  (s 80 (s 106 (k 5 9 3 5 16 0x1329c3cbd78de607352fd4c98a636c25e8ce65438da2c7ae1a978a736ca29431a116530ae36a9f9406769522654b1245c6e9b24ed52643b2acace53521a674e46eed12566c51580d64d93d4b53da22c89dae576cbbb03bc0e6999338b345cf1524c3254165910db2a4d4682e913ee6f2a858a8f371e245975e262b6045cf38db95c26e2d9e453a1b148d52e40c6c2b343574b22d47aa2732a66a9114b0499f33423a6592e31e5315a8a15d430139a489e53c4e520fd9a9dcd26269d1664ce98af44110abb4c4e5d324a1f4c33db8f1254d552e12c4ac0a52d0afb0f29c564b95dab91aa518f5835808926a912283af151963ab249a6592f48c61864c643f1dcd12e2cda5c884e6a012d5f6ab2acd3c427351d4cf6a84556304e62cf19162953ab1161a1f83585d6093eed46582539c8f49e2dac953b595bc2098922c5159134426e3e3a1b1693aceadd2eb2148af16b57fa56ea37ea86233da25e278759519168b85fce0371bc9e1234e0bdc8d0464371695159058344685ad086bb352e1a3cd498666b89c87889351b9451ba4c8b31973) (k 5 9 4 5 17 0xb515a0504d66e93062922e2a75f4987701ccf319b8d8646947d2c0b326f9c381767b2ac5e6478d3ca6837282a94318b9d46a31d01e53d9b35f9303161931a7a943df244920d24e4464c39e2dc1a64f9227e5029b24c9d982704ce481cd56cb74ad2fab44bca453c5a3b03ae03d35bf95867893143ca634e09ea48fd5a65e4fe039fae9703e52298cd14d70066b4722fc02b298d37c8d0eb9972668cc188cc6d7770d9308789c69b6606d1d8bc719a3b042c0b44e9d913b9c557ba8d26f4730233a61cfb2c49b7b2859d302cc9e2758f34120770219b15fb2603988c4bd1b0ddefcb5e90ce0bc28d72efa442d7681f6b3de2fa1ba4c3989689aa73c57650a44b98d3ca7b58ae31c0a634d26e454b9e93ab44ea586d3b5c01783287f9d27f915bac790aec047a10b3db83d4e7e301235cc9d7343ae68bad5694ca3b4cfa3d2d4794ef692e53d25674bb939cc910f45acee939cd5604f57b95ba98439e625b2ae54647b2b244bb535c91f65f5d26ebf51d745d2e0cce69cfd5472a4787069d0f9357d5efce3c322f93270655e9565b2749b0df20cd20a5f8b348b260933cc8f5266899a739deee049fd68a4dd66a1308fbc8d46633c89f8b80b332654c17399b469473a774796a7d1d7ba9a62a17832af81a72532b60f6463abd29462cdacae4a2c19a34d18a5f644687076c53a3e17a87216a160a1e15732a73ce32670a65712b5822b7f543c93a1424e00539e715e2d37b58ac2b80da08cc069ed1a68c2268c570446be6679ab3166999a28d5dac468efc46b56278a43d19daedf8b60623669990b0369174282c80106998cb9a93)) (s 120 (s 98 (k 5 7 3 4 10 0x22e9709bd4cd2bb7a9b8c0f84e2786df7220936a75bd33f49c89cd411ec4c5408a7606374acb154ae937d826e56d6b92a2a73c1e9e458ac37127ed1e605a69e4588de3ca8492312ff2a901a8de3c4b21953) (k 5 9 5 5 20 0x2a68ba26099e44f79d55bd4d0f2a68990cb153cfb6cb0b99b325aa59968982eca5dd021f0436f3b60ba1016a5faecd120f34e1775c833f5105dd0f91cb3daf106ea341bc8a264b6093cd69a33cb65b3b7a960c02f56f6db6e43d4cb75a17752b3f48f4d66aed22f49e7acdbee438aca6851d679832099b3eac62bb6db6e99c8869973a1b3c8af233db0c13d2f15c1988f76f9fb50c977592f8c919011aa7688ba26eb756d1185d6cf2142ef44f2ca68d08654c067b74f232688ed76f22d76a9016d9939708f6522118d3ca69b536c53c10455a342e69b653074e4532521b7de2875e55072cd330ce79fa8571a17301d4dd0f45c91e342ef492ef45eca79a17825bed6e9defd5d524bd4cab10db2b9c4dd5fcb0260c66d1753a7209a96a4c6691feba5ea65f5183af6451f4d84df723f69c6d223a644ed4ebd93c6bd00ba119e234460a1fe463b9a75ed489c570cfd5b690db9ffd19ec47ea63967d45ce66f50ed2aea996fa3d262b2443a914b0664b4abee9b21535142710b25ee1108f36309a04d11a74c188788e19daf4884e61c92cdb6b648bf531f7089ea679665cfd4cf14a5e65f97998fd5c8d89ead3db5df4bead62655a32582ec364b913d25cd8e64d8ef83da91c4d82f7361bad239e8f56a061a99727b34abe55e8c866cd1589a6b4d41a16b350fa009bad25726432a7a95269b34fa226235498b85279a980e943feb8aecb69aa4636c82e81adaed966436282885ed6db70b8e6f9d091b3cb2cc28d49e374d1a5e36e1f59230a105c5dad5e76b5772734ce69560b1dd86e972b45cb8a5ca84351dac5e81b6e93552e7ab63b9b751e536b22c4b)) (s 105 (k 5 9 4 5 19 0x6a85e87a722b550f6cad24b04cb7f5be339a2358783446448a42d6994faa474434c9c2856dd3c531f4b4fa254adcf4c5b8721997306a1eab56904c5ba6d01a05d135271b4e6f8d32a5c0a89cf26689e089bbe3d6c3380a4c96cf04cd73195391e2469e53bac069d78a4007e254d1488b4d103c0691ca9f8cc69039aeb52b2265331b1dd0f8cf9640abf572331b05e0ff5c5bd42442826e97188cd314605ba93bdb04d567f24470167334528790b4db111629acedd6f299b7cb319532e64bd402de798a45bfa9139ef0b25e1459d56586d226445ccd9b648f6ca930e71401c2f6d322a7ea6ccd377c578f93497190dc57e63cf1304eaa6e737a90980c7389f1d43ce9b9967340e638db0dfc6aad38acb9b133cc1783c56f5e6ce17123cbb8b3f5267eb4b4d99130e313b48165385bbd882dc38b3609ea04658b70e6978961aa4422cd9c3d50e4e586446392d4b6cc245c99236cf8ca68264e63d23243a96d930442e763738ca838a74cb10fc055e6681744c87a4195ba1e3b7c6f350f929665cd4986d99b337c73ce1823a69b8f08f924b339a046c43e09e32e6a403dae7327ce64f34d1e4f0ae730732848f20e64c4c8987331aeb57bc93e48ed5e643c4eb9724bf392a0c0b59a21d16e8392eb343bc509994d16e4384ca2923a214d5188e1de717cae57de210b37898b3ec8170b440128e18a0e714526a3498bb6d9ce44bba459ce547c5de44bce546659171b614bb8b315a41332420832261345bdae1d7b91391acd16ee9fbc8991799a661729a458b7d552016a336637dc4e291e3cdb69974ce733c8db44e2b79a85046c817f5a85f8d668778a3e66483dac4b) (s 85 (s 89 (k 5 7 3 4 12 0x2225d4464ce2ce326762267eb346afa5fab2690d2f44c5a2acc0ba5ba4b5d2111930519be4ab75c9b238c955fe6a55351a94aad5d2b2763b74faa64598c06e224d7255a318b2a6eb723a878046e55c418d58a4c9bad34aa59aac13d52bd18accd9a30733ead5632ee549e6d6a15116248549884ccc68592890cee9826b4e1329ce0f386eb49c89312e4b) (k 5 9 4 5 17 0x9b5369162bc91181c36a1c99838746b9049cdee663acb93ec8f75862380b4d73396a09780634cf5621c874f49a640fbcd056393bda83d5c9bac307b655c38637cc90721a1ab04759eac2becb11e93395ce9a66133f29c3d58573340fa00347bb0cc4079a03dbde4cbfc9b3fc99fd4c8b849f774cd345c6102232e4f41f26013341ae4d1e9312ca69146dedaedc5f663153293cc84fd12ca6bb712e9b9cfa98ce92c7ab34f5c99663a6ad712e259162b499e93e4e0858a4162fd53e90ce042a45c96f9561b3d552615a962aa40358be9339a0358bb4d8a00e132799e004b81a4fb991d17ceadee61cf56990a9c91331ee8ad42ccb8962d2af463360f34163a4586756296a4c19da89fc9ade88ccbba8976932e89976a68c11979a755e907341b57a301265e13418197467d734ca69151cd227a3303f1927fc64498becc6a31615381a6743d1bb914949be44b8b30eab4133b934992f5654c1716ce21512d27c354b22d49197ce90732211b1369a27805269b2dfab64c57626975261ab0d9a6d0a01a278c7f4a7204c94ceb43e683a1a674670946e4a499a7f3459c3333b6d11a163372bb93845fa4a2f98b61a4ccb92ed6a1c196b449f6d2ae27b6debd89a16f92ae6cebf2803c5a8732f41572304e0e83aaa8e489c252631301b476274b5780a349e500bcdaa316d173286aa9c62d52236ab98d79aa78faaea9d399734897626c36221953c5a2344ba8814356293a4a1f2762e54d35a6e93552a6c5ab0d9d13)) (s 75 (s 89 (k 5 8 2 5 16 0x31d2eb360f0a02c4e931322c9691e4106244fa8afc481c69eaad7c4ff5702aae4b4ca2b627db54b367bb6a8d857fa90d12e79ccd62654d9254d21b76cff79da7df230930a22e080a4b047b3d70ccb3e1b036b8bea1121318a0b92e56b4d2a0069b69a87acdca6ab4c9c9055c6c11aeb37ef2674cca9ecd267ded49af79126b92af56e524f1a2961442e6950d2c4c59cadb66949ebcdac8b01bb5b9dbe4b2533d89a9331e276f04eb8c5bb5e17d53188e73b982e52279dba5c9863e1a445c96b9bcbd35c95fa5c4605e267325cf149e245985f55f9e90d9ab3) (k 5 9 3 5 17 0x1b24b90fe0548b93c5589c50a6b17eacd8b93ced75c9962b7b9c362e3698c89d8d5658d93c68630af1606147f969ac5e325f3bb1e62c9f4dadcf4534d5c9fac966c5664b6d817db8d6c32ce6f570266b17725d7f2366c5b67597941faf4d93d07a339b0f49e6d7a721afe6a99566992fa5de8f695e83567d349374f39a5dd327a0d8b0ada69b7d2fab4d841864b7bbe9530aba90c6a312c3219e19246855eabe4dc7cabe93227e74947886dba09d32258adeaef225ccbd26c35cd249959ff223f1d2e1c02d89eadd3c0f82e57568969c92d8b042f56664f26a1f2be3a5c4b9c89ee4e1d3c869752ca15753716a1ca9a462ca6a9e8e9361c967343864ed224c952f36f2649e936da04a39ca9f15e1f01cf9247d26c315a5431b13155260cdd26705e3d5e61ba917834460704bde25865582aac82d93a5e7263b261d2588f9ab673dcd8645c96d983d56b0d53188e46c1e14458d37cf71d6e36d9a661363979204588d31b0c1260884f62ca9832b25d40b72220ca9a4bfec5634f564e936184d43a8dd2e2c22c68accd9b262949cf3)) (s 70 (s 145 (k 5 9 3 5 16 0x18b5b6c0ecb88d126a78ad2232683456c1e9224f694b7ccd752327560cd1d3c57abd9394df24dfa94bf5326a3c5b8b4498b6c9fd78b539ed1e699d79903bc51f98edebff21dc88c9e536b86ea218b80ebcf2c9d6e344e0733275594df52a3f33c9914aab4ae7339b2ea5ca60e9cca7259b246737a83327e2d82cf231f8668e0673401924f796a1508b6480d1893e1b6cfbdd60adbc0ca6e537cfde242a6c96da03eaec98adfcda87741896537b9cc40897ac0734ca6dd14d41e57b512f6b9e619e49cdb27f5c2a54f195a99cdfae69e2d12dad414d4e655dea7a62e6ce89be44f15c268ad22e79acd8ae54ca759de3eaad7e9c7c2f56bcd36f3041b3627135a6e1fde8c725a6deae896268992d199cda2f041099eac3284eb60bea32cc992837900329099354ad3d19cd59b59a6bf566bb992f440d868973670ed625e93) (k 5 9 4 5 19 0x1abb4024f8b7f323d26035abca8b3800344e65143bb34f0d56ae23a2e6689e1b8565076a93dac1ca5d73cf16c10f68b35609f0e368d11865c65ab89716408af54a6af0d9c3d222d4bb481650f6a7149d130db3ddc9c40cc1f8a4bd5f2e1dac3bc6d4005d6d31a1cdc91411de66b892f2d4f68586cef26c7485390d31524cf9eaed3b322c4bbc870368770212e69464d36a68b9c59c04e19311b34166075d691019ecc06db386769120b1c789a0a50339bd5bad8aea5b5a0d86e8c651daa5d1106ce488a5b531266343ba9e4481c8d69b231677912e2cd27d429d72ea5b5dd7556d1d4bab484cec6c9e20a88339a0f32c6b531262c22ff21cdac88eb4190de13a1114b52773b35a27ae9339a33628834a99173cc2ad6ea00b049b523652278953e4293c1dbb3c5a27e6d3273cda41a1ce721c8a08d92a4d4a469925355ff854c46872282351aa7a93ee755a0d0ef273db348a49633c5b6912ea5a937ad1506f1f7cf17d6e179a48df88378fd1a31d9e5d4d8a32dd49705b4de3ed7b230719c5047794a8ca9744526a3dca90452d15ffac1573939114b4c8b24fcc73a032789c4c0ecbc2cbe2eb167f36122ca7b5cf3ea1a663)) (k 5 8 3 5 16 0x1aa071241a54b34c855e5b9f9355d66c57a30ccf7dadd5c08cf6a0c39fa992add18edd3bf098445cb5418976b1401aad19a8b8cb88009a35a0a6ebfabecf4e457dde3c99e46d15fba2da6d9933b4d993b9a45a746654ce691197f552ce6c3a38a12d18a374e4ccdef1fec85abcd18459737a7c94d8a2a2254867c5c0f571ead2e23391b13cdb91ad33169721c261243586f4a7c570930894fdac9287f5f6f093332ce6ed400ac4b8ca1e54e22f122e725fe5887368982eb5b3259968cbced6a5a93)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x10000a01000080000000000000000000000, 0x20000000000000000000040001fe000000000000000000000000000) :=
  (s 86 (s 146 (k 5 8 3 5 17 0x189563d49e14eb1474c30c316d418ad5eaafc1724b51ac7def5ebb0e3994d0adc83cc944f5b712549a64525e0f7581976f2ce6b9ac1ca824c076aede2935c87a24d4056b5d2cd7165acd7165568993dd27cfc74403e8afd08fb833f35c2a093bda41f1eea3158a0b30aceb857a5a6228dbe1377cba9736aeeb83faab1d6302e56af2e1f0e9eba1ac32212603638bb5ebb2e953ac9d133be28c96193dc95cf440c12f5eeb8549f4358ec4c59b564bdbbe4f2a32b53c499e76f63cdaf7a8d2a6a30c97018b3669a881fa9573145d14055edbb03ba7ea159724093d1a278e21785e2e111181240ed554c73081da8478555a244450e03f1ea8f74007756ae56e165ce6b) (k 5 9 3 5 18 0x25c2fb2bd34aff999b041e71cf1626a8dd6af9c9714624e06f309b8ad22febf2f1496cb3a8acfa96f34ed1aa8867e920dc4d42f2567d535fcd2efe396cf79bc8dd5a315a87f94716f99a5590917cb8e4d68af5e39e3c8ef568f2b29a4b639358670befea56286adf6cdf336ffa85c333db7df237f9567d58ced3af5f921942d166fea7e5fe5afc094ef3723acc1eb355fc186a1eb7aed9ac56e5f456a56f5e5be7cf7a4ae26d5d8fac9988d324b5eb95758beb565b0b824e06f133bc136b99b57e2e46cf2e6abba689739a67b686db6f175b14aaf0588f6d8cf6b0febe0b4d56bcf6dd761a8f19d67ca39a44b467ed7b00491ede986d6a1cba4f9a2b0c8f60926f8ceba75596d2e6fcf94798341385d1799fd6fcf06e4d2adf5c732bf19ed2df80d43b0dbaf07aa4a65806ae47535494ec3542b25fbfc65c22e4babeb53ea6819fbe4f11b004bed29663a5a543fd785d2d6669ac7f97d7d425fd4cee927d55c0dabe4babf3904425cd58bc5269e1f52b6b61fa489c0d2737152989e992d1268324e1f6899c24cc54a62263d38416dbf9787d43c0c498d6eab69a25f39e3f4a51739ac09c2872cf79b674a44e97ab75b5c05a27f2e1375fd68b511b1ab33561d2b50abb65eba8dfa0afcb12647df06a870cd508fef5fc1f311ba72f1f77ca0d8b9acd5dbb01666b85dc6793172bb9c662ab7cade9e272beb11a8ceb)) (s 90 (k 5 9 4 5 16 0xd973a09a52c72cbfe689833848ffe945c764e6b468bced72e0cc2b1daeb6c9e7a2d6a18026c4fe6c372ad83571ba26c854eb9aad96ec4d52e4d8b448a9f733d80f570f6522d15602ad5e331cb17cae5988d1d9ae491b2cd0d6f66b924ed36e86b7c582d020acd703589f9e2ecf033b27f911c2440d06615d6586bd78544feb1dbe9067e99afd227b3dced2be8d646c9cd75b45f59e748d6e4755fe4e688d19a23d8364f8b0c8afc3375bfcd77ce033901590d69a27ef210378f8e3168b5ef29aa34e356ad8d822d23f130cf0c4689fbe06d4dc67c7d118b215b42f23ee497f5bda3f89e5fd6235a6c340f25034031619c6f85c38b35aaa98142d61ead8f8710472cd59926c824fca7375b35e5b82c71e7155597a22d325b0ce79e235aaf16ed1314b17012cd52c762f148672311a9c160e4489ca277358ec5d189780b260cc179a7dea99cd4e68936b563d9ed14bc03d3b278d971ac0af34070cc1967c5cd7895a60cbe9458acc4eb9167d3164b6b20ce400c2beadd68373e3918ba28471dd06d86f75dc1837bcb5344956fcedeb50ceb9ba414472454d56a2c9455295ec19a243b8ed4ae6b6272a27baf8b15b242b72b68b6c1d30cd575189e06ecd93b8d8b5679367922ef2a311c6aa2c7109b4d066c5a26ce29fac09f56e98cc9db344e69c6ca55eeb23bc4b486317ba3e78bda22172622d6a6e38e7b34fbbd39e06e332a00d46ecd91c658b83392c87e3) (k 5 9 3 5 16 0x22708780372f1e4f359b57ad7f0e4d76d9e6bc03adbafb5e94e388ad597a2d43d8ed7c8fab450e7271bbd3e2e46fe78b35ebdfbcb7823d3a5bcc6bc547ba97d494d8ba4c703ba8b46b64b85b42c56cb31505b35ad4b032d7e5e94feb0caa6d72a6b62267e9f56a73463e9bc7816a5c8d75afdf2b478b23eafcb44f9e0f4da039cb0d61b130d63cb98f305d3e782cc6e9620ca1fa38f32857be26d8fc705dacb734c335dab4c0603515a7aa87dd1f771e38e7358cd54dd365966e965122801c0d62e8697059f31390cf46f15d77495feb85ce6a45bf6390b58623beed5e63e639169b5643626537d344d4f35218a8f1aa39d5aed1aea9723432a78f36188d53c4b98c934952c33c7ad365ead46b113361a4314c1251739ad7689723ea73ea204dd3497712669ba9ad69b57eb85b13026caca076219ed76b5e3cc265c1a24b8b5c28f30224b8b5f16735e836f77905c6ac78cae92e6630dab590d69c26788e07c05b7efc3b16e7739588e59828af05a01aedca90235a6acd868b705a2dc88c78f30da2ddab7cc270bf33eb65226f4630cab30252cb68378552d36f160e4686569f79012723647df8331aedc48372e428372e47311c5da41b97086b5e3958e8a159f8e4b)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0xa01400080000000000000000000000, 0x20000000000000000000140001fe000000000000000000000000000) :=
  (s 140 (k 5 8 4 5 13 0x59f1a37816f459827bb7496b828d715e678859a3f8875d9f4b3fce927557bd2927335d87784d2e7bb55367b1ac0b85a03419ee46b90441cc466b608c691e5b6ab90cb9da44e4b788bb91723446b31df743804c056aed43bf781dd473c52984d3db5cee8464b9b4b981ec348924c8b89a2b42b918967b44f64a8cc0a600de2a25f8d933c63d8118b05e8df03590e1465bfe26c1622cbb04a33195a38c8df2d88417731b263ba8d2a62e028c8b5da47fa89fc904a391e532c9df6b7c7b9e6e9437816f55bdfef9c0ee5902ccf6f3608121cdea2b29b97bf128d46b680b2cd64899670b694017634cf9d8625a8d25b0598f8013) (s 138 (k 5 8 3 5 16 0xa41b971a69565f840342faa0611f42a47b92e7f5c287214c7c5ad335b89cbe010f66837a3b50c717e39533c33a7f0c0c3c4bd18c139781356a5ae40f618902b1fe176344be2669094a3cd2e624feb65e628d970f03319cd7a1ec676acc99adec95315b65c632cd4b75012ee9ba9a65591d14d345199e17ee376d841eb51a44cc37893530c3cf0351979582d12f0a4583f5aaf0c304950090ed5c0c26a1e45ed7670a8f132e891eeafb6ce152bb521cc8b68908f60a879157dc6ddb06b643bb1eb53aaf76d8e0ee050a2b6c766b6e3763221015fadb70621cb9e16690bcb98798dac4b85b758f6f334482599af3d9a6547316dbf3e4d3a4571f8385b8fd86ae3d958eccc47534186b4ebb802d126788e22266387a5b2ccca9b1613483a73bdd107c41d6a34a6b57da667e312c6b) (s 124 (k 5 8 3 5 17 0x6a3464125da6404b10d78ee46b32cb247c60625d28b04bc05ac0b41b94049658f15a6d7e0b72a5af82a46f5e7cb1df29f17736fb152f38fca40d53cb6349a9bcd42ebb5a9e5395e2d8b04d8ec54e637f2993910029725cc86ca641e31f733dcb8b5b57d68abb7bb9d35762ec7b0312c8b1c8e41999f53787ead534039701c00cd6bc505d1dc878d21e306e75e2e5013e3c56f32018d7e906d579abe1fe100d596dca10818e6474d2ae93eca90675e5896a34db69f1d6473f580d6aca7e2470b457ac5ad7f05cc13c316e1c46a53c5a03819aa53ef82ec6e1d680ad7db6e3f8b40fccadd99ef8b3263974b1daf419d0cd6bd798cdce578b6ebb53c722f3afdc8b81a658b12c18380de3d79b10d663) (k 5 9 4 5 16 0x55f401adc3fb519e466b5ef0662b606857ea74fd48f00c6075cf2f1f0311bcbc5c1783254a6a969bf5c28a489b176904c76903bd64332cc982892e7900f0e717f4cb2b6fb6558c8b9821aed302bc5b2aed7ad94c7f588d6982af7a4b2de20e20d22645c862d326703b110d9536f17493043118d7eaa348f2270b2dadb6cc8b02c56e24169d3c0bcc568ad7e7951cd06b1feb438ad8ee5445fac8e0787d83b2ddee176b85a18aa8da6dde066d22533b5bd6ca7463fac4765dcab39292bb7b1b07ac3377f74b0c88c64312df387dc7d0fe19387b12d10f182f95884749f1054ba4c3cbc841e970f04a17648316883cad524311bd61b60e49df105a3a527b49033f49944684ed383c2f163d18af8482618d6cb6b907e5f6921ad66946ebd9fc4a550990d12ee0912c2906c97da2391b56a3acecd74e6d6ab3763f8986c963daf519a7c41efcc11eeb45cd1a25da51427e06b21816f9e20e6f996478393dbc4ef8831cdf7a084f2b9dabdcb2d590ff692f4c86b9af5b5ab91a2f11062e20cd3209290d2f3c21657bf13ebc8d978f218b128e191036ad86835f8592181663ac97754ccd63cb9817593ef55cb6db74afa8382d80637ebda2ae2d869920f37eb26ee07eb6e730ae2cb998fd3cb05fa609a9e2ad72d6fc5825a8dc2821ad8b0513c440d4645e53))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x400000a01000080000000000000000000000, 0x20000000000000000000140001fe400000000000000000000000000) :=
  (s 120 (k 5 9 3 5 18 0x9bc45ee9562b3b97b1581dabce86c355529aa4ebaad66e9f0bfe7ad75596f6d96be5fcb22b57205950c4b7b6cb4e6b3ac974f37813e2e9325e401d5373f9a3ad2813668e68333bc00d6f4d95565bbd0eb4a727480ba5a5d23ad2914d59f2c53af61ab4caf45ae706ebeb5acdc114fafb5d20eeb95ad699d7f5be6c16d871bd70eb2db95c87acf6831cbbaa280c32a13831d06675cd6058667b830333dcd6833c192bad061d64bb5f59591216b5e5335ba346c97d0d992ec57413ee8d34db571695bac2d5e2d714b18332dac725b87d6a8672c0e7232e31369bf7877e4ab00ba57af2a04acfaa26bde8af5fa80b7c8731daf5ca9ccd4a724c172bfd751edfbc39f266f02f2b41ddf509f38ce1257aebe4c4db8fab3559a02e09acdbbee360fe69533adf2a0eb18f5d76f57ca0594eaa3a80662b5ebed7a331bf7c4d0afbfa916b12ab0e723c1a45897b90ca2f5655a24eb15b1358dc13a87dd625aaa53a81e19bd39f475bac9d5335956a94a6f5c5364a51148b2a643) (s 140 (k 5 7 3 5 13 0x1ed7a1523e928cf6b9735ba4426b02d52c019bf69ebb491f494714f105abdc850ca6cdf0b8ad655f13d58a073868b5af8ae042b6ebf8d8848a3d5719af361e1f6abd6f68f0e714216359bc5d6f927d5f2ba7eb15a0487909af86ade1cb1b90143f6be5ebd668770271c0df1b5c2b306b3ac969f77aa59269c8af890ee04e4d29933) (s 80 (k 5 9 4 5 15 0x1324dd324dd0839a668ec39456856f35a73454e9321950f86631984cc5ba55d9669b669ab3e153ba7f90da9cf132e977ba1242167cecb0dee24e92eb53becdb07cd0bd19d34ca1ecbd5baf6581530e01371fa82d6620d30de80261374756f943de6c7762c9335b0d95b63a186d2e66393d430c87b91ab267ca4dc7254c8625b2924780991f50a982933e4dac0d5be087cc6fe1b7a993312c062b73ba8302b73bd0f12af3de28c3b5bda64c95c9b56835c94a1cc08f997129a2dfcf56cb499baf5f2a944ce29e2b84a8e31e8b40bd2f0e76cf78a1174313e8f6318a7afe2ddb35cf186490195344cdec34abb84e6899aff901ba0a9812e37395e763dad20e675eed7a53fe76bb02cf543cc84a079526b71e175cf745372f2135929131705924abcdfeab5a56736280305af5e950be4d43f47232b8b4551f298ca21d5356734cbc509335e36345a548a2737214dcbf46d76bd2af031da94c5008ba1e53) (s 128 (k 5 9 3 5 17 0x992a0232e5c24ec3019eaf92ed06625e5313aab8cde42c33bad94d0e2568d545825cae2fd092568b73f4e56602d5616cd7fad381cf2b85a5ace8178a54cc9d6740faceb172a60cc3695e47d2af63fa12e867598d452a61c31b87f0ef14918ad5ef958ad32f3c900cd183558cd06d509653696c570e48c7bb95f81570e19329a1c9e7d90055c380cc56997b5f1896759cd0e3e61285896295ee4019cf079b0c13f7c0c5b61f6a56b4c93ac4bc2bada2b747cc00f42b5863c3be79c4d09b63058eb49a76ac37c983a4a00195794054bc46d84bec9b1755ac5e699d69b6cb892cfa3800cf03b936c0b10b7a039ade1941e60a01e0ada10a5703c5b1e6d4a167a3326eaec69a3cf2b32e9b1e8d32f0304fd795e34c937f206e90b17ecd7b51263cd895592d84b7785ef6ded41d0c79750d1f290b557662c0ac4b05a7dc284f952bcb4d93a379ac4cb9ad7083705a879041c5d7434cb2bc26932721dca897b891e1f52f7043626637943924d0f2394869b4598870a87cd38c4f280324dd7965ff62bc2dc38738660a54126736cbf12d30db15ca84339b64719d63356f02438ad918f376950d68734e664c332dc14ee6b50635b8579a07a0cc9ded85b1f9576a9a7314a55c7ec30ec9e8e14a9ca543e7ac12d14fba6d6238d6fc683139cd20302cb9cd60b40fa5af582d43e89024c31664f4fbdd328908ed16d57b1ed0e056edd6c9f41d090b019f2973624ac12041513601d7e5ca664cb8e9fbe730312d06b118ec523aad92b78739689e0c648316f0e7f3c5a2579b3af9499d8e17e93961930ac4eea6b04d1e55c5990dab) (k 5 9 4 5 16 0x4d22cbe837e0418ef15caee968477f8f8b1491e99a391eb5d0d5a0e30ee7b073aeeab922d69fafd66304b37b6d8bc5dc63ae26ad0e4b83cfa31ba8739acc982337e8c64593648f5ee35af6f319c8bd9997ea41af302c3720d5787143d309b0dfeb8196d850ffad1687730f4f6b12e1690c13941df1245e77408a856b13b5424de6156e77c574b3afc7c5e2b4d31b085a1dca875aa61d38b7539816549aeb35494b5f0be19fae69ab326f985a1c7132f5ce6fd78363e268e63b54aa067e243bd0818d750e1dd2b6b9ad96fd19e8921e9972e0978670a65cc37036ac97e8eb12c0982d2a5d7c189a41fd1adf8983e77689f598c56c3783bed0ee0465cd74b73d2a2d55f6206bb53355e56d59d1934ca65f3f5e5ec4d5a64cba65c93c2a6c431c0dbae61f20cf5d86987feb83c316b79a0a3c057aff4cc2e43329a41b81f64a681657ec32e6b3a12c6ba6537fe446ad663f6e4329a1dd2bb6c7156fd687ad6636b266a9548b0e85ce3ccb56d2a3719935db77ed0a76b2b20293af338cc4b33b6da5b9900f1ca6ae6b159045877533da547358a990f6f14d6e43aeafa2360ee2862360fc4c365338126b7235654cd301afa027e2452006036ab85eab78bf61d7d93a61b5c5365b04458cb51e22dbade9c8f35c974f39cdabff03ac83657dc669c81cdb18b3e8cbe2c523933ed466e8f038e6b1ce9ee70aaaf4360b51ba8541350b331b69aeb7d7958e77215c11adba719a997ecfd4542b85a3e87c372f82f16b6e12811695896d6b5e53)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0xa01000080000000000000000000000, 0x20000000000000000004140001fe400000000000000000000000000) :=
  (s 124 (s 146 (k 5 8 2 5 15 0x76893176499395ced62abc718b052a38eb8a0514f2bdcdae2f70064ca6897432aea37e481c48c9b0c6b01b6751e72c993dcc773ee94c4c939b7d68615a5096a36841fabd4c9a6d626035ad962bb0db045e33cf191be4457d3ee8e32d41be4116c5fafad8cb2e74e62c9a2f3fda7dcaf25e57d4bc19b13f5e3c5751f71e00f546feaf51bfaa8f6312ceb855094534978715d475e2ad751934555aa099d4643e72c6268a04a3547d403ecd64d32560d8c4b9aed72b9a416b93ae6c4891e32b93a222d4e25fd5a261ba2d2e2d332d8994d74ad6644963b125fd580e1275e2894d357689327ec0c8b8519bf534ff6906126c39ccd26a102fa20dfe568e82b51d64e980b312dab26e99f35c4f3231c738debb80c1ee825efd107c29ab12d46099731a00ebe5b1eb5733d28e4c4b22f0b) (s 122 (k 5 8 3 5 14 0xd2d7d5f4188d3a7c54dec505be6abc26abdf286c782d06f9d5f0331ae6ced43bd880b98d2bf6aab98f8663416fd1ad6a027631caf711b1dec7c5c14064d57b1d67651a2e092f362c8b95ac7d66c79374b1c9240ed555cf0c6836c6d0ec6c7384af6282c4ac6d2cd6d58132261b0d25ac3abd63dc6606cbc9bb0d02763c51cc7781d2826d9c73cbd2d7267cdec20b5192bac87ee4457b24c9b0fd5818460d7082457f998d7e72341a4ce66a772e16ed18a80ff6f97d3897358aa30175438012e6b6af140bdcdd2e15ebc70afabe99e82f301c59d77b70b9555704e0f8fd264f96b5c4d829bc53798efa4bf35da459571360b4b62d2b) (k 5 9 3 5 18 0x3af5e24f5e5bf25298ab0d25dd2dd6d201a05f29172de3bb1267c9a6c9eafd231a648bfad69c4d4a3cd4aec592a1f479625e296d62d1639f570455fa812cd30cc58af976b341530dea61b4b62fc775dd28cd576ab5b75fd24ad1586c5f97564b7af63c4b3ac178f82e4f09ade6f1e75b0f4b5e87d157f532d75b55b2dd2d87f982ed38b05818d37a371907abd1894d33c2afc7ec1e0979f16ec7cbae1e8995663e5f5b004f0e63ddc3fa31a976cd703b6956634af960f948cb6fdf6c3aad75a8cc06ab7b383838964cd7355daf825ca070eb6981f1232db6b9c6783baee8822ae9528074b0c8025a8fcb85be5057c6a58465a74b049574ab0fb60e5877c81e674fabd8c8ce5705824b7cabdf166361b9ddf22aaf3055ad2e062b57fe2c8b09b072531d5f60728cc99fd664e32d5eabc73888ffcd573182d4ac6b1ca577ce935ec4c0699eaa94c12891e6cb35b531344cd3a4af9672ab4d13e33afab7ca8d81a75e769226183dda3cccff9cbcd7ab3afd685258699cbdc9fae57cd3e63ea4a686af14c6e918c1589a3ab9ac94abac385855ebc31fa9d393c2cc9957516d4d20def35ef806ba8441fde2f7e4c526bc6c475ba992b2e4d298d659adccc04d2b1e6bfaeb7b62abe4e5f9b4c6ab55d8b0ac9225f3815ccda7679d127c2e3b06b99a3a51bceb45bddc8fa4563a220e86cb6b3bd58d028d30f36b0505c9ad2b456628a0f96182696a1ceaab5163f566ec598d45acc62acf9920febc2dd335a774c022dd4166b419d0d16499b5625813))) (s 94 (k 5 9 4 5 16 0x6775afb3daa5647fa871148ffaed29449d6bed52b22c3864c56fae5734614bf5f50e19625f965b54f85b95a724c64de6f300f3212d8b09a75f8f449f78c9938fc6a36c728d9a318af935a6240790d16b014f104d14a90f361a260f55a64719269ca962535badd744bf31a9c8d9acc6c9cbd7904a372f8212fdcd06891336ac52895a63906f35c59d605aa5af3a11abc4a6bc99da54f3a22645ae609c5a506db344b044cd6d571b32f2699ef5f4a6fddac5b5557161cc09f6695ebe075a75a5709b7c6b25c1bcd5d74a9937590d16bd762d2b5ad16e9cea732444971125ccad785582778372e2731ce83a4bc06f773a01f6499cd643c5293bc24898c9306f6c2add4e9a9ebcd6c5816b935ac5d652bb5ed9df2fdc96c93b3d8d618f33a89b25d80301539cd6cad58130e7d5d974e92ff2638cf5d40b6125f292f41a61f92e07a8c952833439cab932c78ec22664c9438a348989645b1639060270fed52386e1ded456c8d093b48b50a5da99e608f3260364fa176e802c884b026a350847c882f0b) (s 127 (k 5 8 3 5 14 0x11b65dfa566c35695ba5757ea27a950d8e7d09f03f5dbd29e7ab382dcd650f2be04b5ad9297812f129f5655f291764af323c46f9325688b910382bbea504d5be06c78cdd39d31fcbeafb27569c3cd60b52845f96b6f739e58e0ef95bdc905b16c36780b52b09bdcc3fc712a7903fac9999344f9cb2bcd1c2df2db2adc6b6becfdf03afe48de753ccd41bc824bd0d6e4d29ae6d2f9c39a8f361b12964b52904f376b56643dbbf0f97f5655d8df3e061f41ae9f39babed7619edc69b74ecb87ae623426bb089bedb1b8dc9964e8e30e94ace09ad199664d32cb46b8566f34b003d6bfeba58195657f97c8f3f2d16a2dbae26fd1920797ae6af0a3ae83cbc1a2d6cb33a9a8b499832b9c272aeb348c63a19781a15f96cb57be57940f4709b1f99fd28d469d995966b37e55dcd66f41ed625813) (s 100 (k 5 9 3 5 14 0x56487d2d74c98d2199e16c1c26b1605ae58f03c163c8991664e14548b12ce93334992392d83cd31664f72474a3af192e44a52260e06ec7c138a1569935a5327936e84b21b13250f449d6979ad62d926b7590cab61f568923a2be58bacd6683f910cc9f2756af3a62e1d6f074cd66fc88625b2416a81b59fcafac66b5f674af2cc991699fbfcab2400b82c99c3c5434fa9b42c6adff357a30d6ab3c1ec525746d597a25afd075a8d8ba53ee6b5fbff28829d9a56bb42fdef348b44fc4b57b0c5a8d174e5590cc691d582903e870aa15b98d21c7355e3c4690e16816a30bccbd186e128cc316893bdd50b27eeb3284bba1a6ad9688db4dc5b160dace90d8a669dff5f56c96202d2b61ce51234a341a87d1840b5cf757dbc39ae51035d19575b43359e89f37fbd2cbd8b6a02d1257ae546f4c382d149bb91aa16780be06b850bf38259f3aae234469379a6c91665459c3ccdf1896d6ecf06d292fe7354f8b852bec10cd25781e4c82d939788e1ee546a65a318b1cf1e40886a64267f59731ce77d6fff1552f6ae2d898781d26f6705a278d47721a31d4bbd29104bc47b8d6f36ce8c6ad8b615bd13cb967f2d4645e53) (s 133 (s 146 (k 5 8 2 5 13 0x6bc93268b47357726e043ac022ead5eedb5b744769902625952244f35a09455dab5e6a15d77b52a71e53b5baeaf2be48372e1939225ce7aa324dff2acda9ce60635fe56864ea1cb64798964929a15cad772e3568358f718d759b41ac4f34ab65a25c064b97649936ad55cf75d5c0d122cdd6acc8cdc994f2b4a669649d25370eb518e46be66e569e6bca6491e1de075dba712fabf2d169a5cbe4d3265404d7394e0b) (s 138 (k 5 8 3 5 14 0x2d6af7148df75b9daf07f93db35f8e1a2f49f1a06f72649d42a2ea5a532c8cd06e5b740d6e4fd20dfc4d675ce5af24b9732266576360bf5ca826bce9fa6e37ed34d9ade7e3995aa5aa0b4198d62f3cc6e5fe20b718a927c5779a5331ac4a36018c14cb35727a33261b578e956feb54b9275c3222a920d71f96f3449b98183a9aa46471c16f354fdad2889e287f2e3327a32adb28b6eb804a65e690f15e5967097303ecdb7cce98db66ccd76db7550664cae775032bbce8e429450b67a36afcbc1357e9196ccfcbd1fa46a1cbccbb92977bcd2b9e3351a0b488a3667d9a9b55a565fe5c3a088b88350e44d5c0d29bed35066ec2e457a66f41e0dac4b) (k 5 9 4 5 15 0x5b5931cc16cb8336f5a4315bf17978363ba53ab0c99e0887e2f3d5224cb7079669c6e90fd0e4425a5362d728722f3d72c5c165b41395b1f0e1cb6bf79261734b9c6f8731a032da8712d869962fcbeae33d4c91e0becaf0bad780abd28c68b879acb6b37a1674ce541556c59333268ba3ab9255a0d6a3e5c9a2f9756c59d77dd91a8b78fea61912f3149561b74f53850ab9362d16a2dba771f12fd4cee44527cc7c1df1ff9454527de0efd6af6c5fa78f22512b6b42fb67f913f0b62f2bd1f251944b3bad63af356fc9b2f19de76716271c993598e2b3719649f36bc12d4c784a65f0b2572795b1694eb200aa769975243e5f6b50f5e133455e116691c9975241910978341b447235fc932ee41e7f9c2d1894c141a1c591282505a456ce8316abc7b12568b4b985e8fcb4554c25394360bddb20abcd189425e5ab304c6a57ea9415f17b59ae53f7f4bf32b464c6289be9bad1dd88b702a77f49737a7a735c56ab44e26a772aa3af73526556e4e88c6d6da1b71b91ae7c2de56bb57b82dc22adf9e9705e53))) (k 5 7 4 5 16 0x5ce575ce10c6dbef2bab331a95c148797594ae075639c1a32fa5a2dfebcbda51ba507964d74e2ef08d6410bceb9d997563f11a549c7e795a66b3694d93979657b89253d18b7646d97a225312f2fab81b87d197ed28c0982d4afe560b2e5dd703b72cc84e6294efb5a8ca64cf168d1de594a67b44b0264588dcbd669056699204ce5691ec08d2cbf3b1a5a8f2bd655528f596d26604e0b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x42010000a0000000000000000000000, 0x20000000000000000000040009fe000000000000000000000000000) :=
  (s 139 (s 120 (k 5 7 2 5 14 0x2cb9f27f6dda522acf324e7e5f40ea455de76bd00af24f4593f68abadd98f1cbe2808af32eebbb7d1399b2484b499a64f9a8599775a16bbcf11e56ab7f4473d3843119ed5bd36c9625a653227c9779955ac86a3) (s 85 (k 5 8 3 4 13 0x181d4a670cf794640f94ab96d31cd394a2fdf93fb1c631581cbf7e4eec758dcb17ec8eae829b8b301a2c4a01bc5ea97fbc25ad61b64e7c0b7deae13a664971ab5d053375def340aec767b15ec9e040b648a894e532de66919db972a8de559b937d6b166fcc06a1f44e16c8dba81b8d53c038ef69cd7efb4f1c0feabf782fe6e73a674bdb5f98562465957cb27d3155ce64aa692bc87254cf9509bf321a3c80fdf0815d656f3489622c6a3) (k 5 9 3 5 16 0x229cb2151900f794a19169daaf2f6c5f224b6ccf3dac46aa76980d21e0dfe20de2723466099cb6b9d6915a978a373268ef267117592b57a52260ef89c335daea3550fa606d4185e25f0d11ae7e5a4df0eef8d0ba66d6e349be7b5999043d19c56b352f21a1ff21a43b18ce343fe6059856c920a10775927666c970414a1796e858a50fbaef28cdb327a375a69ce931487f8bdae2398ede3c98959ae5f058a50ba8f7215e8d06937e792cf0834e9e06696fc8f1f351b67a5afcf6bd3259c16837c26d3e74b4c4b34acd7562b0dba30accb5adb2e7b16652f825ac8fa7dc9325f5901a33f1b0a2392ed2b7f8d1125db6d103a374543c484eb5e0d7213c96438cd655925c8c1a583d6bc523d87dace13427435f9454c6a725a8e36b9e8de494bbcde469458327a32b7e27d043bca96631ac944f1a85ab78d34775b3506db7e5804fe789c4e13b0a371daf557f8432239e62954ffca572d591ced80335352ac26ab5371d2a9d59a363acf5bd8ad06b9d6fbe3f362e0b39b056c18d83f41a032612adec35cb16669b6e93639adf89326058572b3dc5203ba9512e66ccde5058b6664dbac9300b69ed70b59b6d901ae4b49ae771a03320ac969349ba146342eb257a1196a58f3))) (s 135 (s 120 (k 5 6 2 5 10 0x55ada8be580e0f657945a6e34c864ba0b6be57883d195be6ff0d331ba7aabdf3c9e8864b64f1a48c47836c808200b) (s 106 (k 5 7 2 5 11 0x62e5f2b0dd6aa259aca8f301c36710b7ed72a94e79aae2b164c95e3d965e4c72d55ca06a582d464ae13c1edf35aa481ee9cb11be79511bc6d11036af160ec4a5e128e5e17b1dde31ad476b6c899c1fcd3555e7674c82dbef45b96036ce0403479b56e5cbae74a7973e8bf21190c0695725ecd711fad9a2666b88c069531aeb6cad4c8d34276a4b8133d8d6e592d2dae35f9a2a381b5723) (k 5 9 4 5 19 0x4e703f9dce6adf35e0c981f4a5cdacf0caeb764dbea456f1a5192d1a373c2504e0443d4c8cd2b7957aa4d941090791e373751a4512c8dadd8e590d90ec2a7cb34fca526d90ea02ed695008f357bf354089b70951aaa821f52d679acd95826da8ea8da20870ba39aea9856e35fb9049a47f19275cfae6bdf103ca8259e516e9fc50b518cccb6f9643119ede258a51a6e7965b9fd78a54e1aace54628e4796597281f1149e2735f9a9388c592d212c1ac1fab261bfa5bdc8ab4af166e3c1addb378f1d516d534a51c879b07d390d49d4d1eedcde6a2d1e69c9b6cdfa882500b7cf26c77fd3a40e944709b2ed69905e4319bf5e4c5c9917f8e90334b81a219ed83f95976ce93e4dcf93eb4adcb44b39df09c2ce6c74b6cd29cb6e56546f1137d99e4deaf36a528dd9a32cc8ca980c069d701b97f53a9aa780f469bc416af26f1668d28cdcb691fabcb02dd4b6c1d98334677d421bad2675966fe42966ef447816fbcadd48f59666f405b964acb5468f96affa7aafbe6a937d9ba8d192a13caf94cf46337b55bdb9e590c4669439304f2dac5c2736e9f6ab4188dd6166b01951538cb3745f3d4655d46ecdee6a3744cbf2c87199a5389ca903526735c8324fd53bf1abf12168cce68a5cb326734cf2ae46d592d1a3da3cde6ede05d25011c67bd42663942e47d6a0ceed695753cae29f3297e6058d1249f215d0f06869acd65b9795685c6b6b72d968f76a2c8d32c80466a4d4b))) (s 120 (k 5 6 3 4 10 0x332f7b2df725bfcde9cb75f2cca8ee6c57501e06e7de56681f8691f2a8b80e588cc6e9c0bb2db28b89de2e433ca5f6975bfcef843a2d1709d5150372d92871a12c151605913) (s 95 (k 5 9 2 5 17 0xf371f64f136a66e8b05e8b356a315adaa31f95c4d64b163c5e6634d58fcbd4695458ed7af46c90bd2a5496ce4006948ac5e8f1cbd8952acdc7e5a2812b6b371bfd16d3ac936f12a3daeb7b47ca7cb3481d780b468c5b330c90e0b65aa9b3c101ef4acf1267e5337ada45e8b7a21ce56f1cf8ea19769d2fa833443cd1d9d460b9ee6f13ce47d04c32f69527b689ce747e14b1d16eb4143c9b8d2c7e5a5619166d775b041a95ccd7fbc643ea81f26b7be326ed556fc96bd28fab464b47cadd2ae60e8c8765b97aa078e5cb94a1eb78205e2458832583d6fc8e937d9ba802fc7959654fd58c1cdac1795ccd21c87f8d5bfd83e4f197fdcadcb8ced19ba816f658cccd57ccc1795817a3d5e49131a7335085b39f0b2a07dbedab2517eb370becf02c6954f122ca3f94cf66705d6d6639e9590c47881da80fcbed5ef5da476936dd556b9f519bdd10c89b26af6490eb30444d931dea90404b1a8d49daf6a86689e47adeb30841605a3a5a3ce6444060896a371be7d0fdc9895d9dc69269ba9f2bf382a34464365a4d8828f3891275f8e37cbbf0636e362bf3ced26ff87180f4765953) (s 85 (k 5 8 3 4 14 0x27b6ff39afcea82f557ee997ee3bd25cfdc294795a132dae4aa54e4a56b7510472339b597ee84c294f2ae5e8ecf1db2966fe405dad75accdd6d73104b598078cd03e49985451bd65684c979275d480babea9f2f622a699ea04cb72ef2a7202341b2df203e05a40f4a4581e395d5b96c965bfde0f4a11d518947a32565a87a51cf92ae600944bea2676371ab9f2e03f7450aeffba7a60267b3780e7bf3b18b3) (s 105 (k 5 9 2 5 14 0x18b889f03c5464a4cd32a09905ea937bfee0ff0904040a05b1de0859a8d4990df1abd78102b35122521a564b05a9096dfb95c6487208bc962311a74cee33afbd1705b9dc8fb2583fcc91f4673be699450a51a9484e8bfe644effae74ae0b7ef25c03bfe88dcee23b452dd99669bac97a4fd11c9cf469922f5900a34a52ec74bc4e46e375daa53c60fe485dd6a2e1354f13da760066a6a159969b48f2052075af1c5769eaf2e16981e8ecb72e7319446b32d014014767351bd0f4a01734d2dfad4769118e7739fc1094e7e2a8c0765953e5bf374e43a523f17794ae22a48ea94aec71372fd52da9ce6991b44776d083765a2852901c9416ccd96dbff55f98559eea42cfc539d8fcb85a8a49d82ed22972ec83bb666cb7ce84da74580d0059b3d9497cb482b2c514738251e648bb8d8bc2acbeac1d232ea52c0b) (k 5 9 4 5 16 0xb9ccea56aa950447db9cd41190a2d96db6c265ea3e070dd2900273e6a33adb6df4cb1613daf8783d0c8672b8ac97ab41aa72bebd783fe270f12a1e832a12b8784f1443d01353b1aaa2fde7403a33a27895ff494c4a7e2c9eb5db285a3324c549e55f9ed6cb25758a7aad9278ca910e55c216d3b9b6301daed705b6303a37d1d968b17e11f207a53f3fda97d16a35f38482c9804c6afadd7353833b39b839fba1302e7349c3ffd75bd42e9cd2b5493e0adcad3461feb7b84d09a8ec6b943fc51fc04f9923e347d530acf39547b13379ca8c8497593c88c0b33bfb4cba2d52e7f0d2ba4a2b372173be1b47b1250119ba8c2705913fda33d6ae5b91dbcc884f2b64dce648ce2dcd4d0843b489d0facb9ea3c625a3b2d144f4b4f2ccf825e21cbea02e49338566f399e705a8166b5c2c1ee368f2a2562943e0fb6dba933abb49f77043b56a0a53bcd10fb5bad09a8e1532543ee4992b46649d73d8946a1f5b887558c5834ed51ba96736736067e0420a8e5a2e7ab346f091a6036cb9eb4997a19ea8f09d2708b4d473c08478b9e47df1e344213518158ed395009484082e1b9e99e0c591392c6b85256e08e1e2e177e40d8f4cf00fc9901a072effb09e5709ce556f6253813eb8e70ae7ab0cfe7b59b9518bddaa70273d8899c1759263d2a40b92c960117026ccb3856f6ff68fd6e5ab007b37ca031e9b6d6b8f928599396a5d8cd485a4084497044a9de717c6734872ba30fd92d83e4948cf6c5c2a82ca66ffed4caf83978ae7b715980ecba5b7c53a6d53d3842cfe47981da6010b3f0dcb3cc1e23b4adf2b04a3cb02c598f3)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x80004201000080000000000000000000000, 0x20000000000000000000040009fe000020000000000000000000000) :=
  (s 107 (k 5 9 3 5 18 0x7657bd4d0382da190def41be46c953eb61baee7732cec6f9d686b0ccd679b8dd9a6dd3d2f9eeb1241da827ce7ce2b85b2aa839e553b1cb35cf7443ddaf15c13b8ecc2b14ad74e6b5f2b9153242f0074c54fbd5701adcdc6bd69c41c2492da5bb0ac04562bede1b8a81716490bf6bbac06a1db3acc06a1db9bacf7d667301b0dd183f39e37dab4cf9bed9ce5eb271461b8d91a6d909cdc67583050b61b991d371bca54e55cdeb55ab79f78ae968ee35ef01a5324f9a0c1a3c527349aaa61be3ccaeb84cf7da05f236b04bb3f6cf78a6d66adc3dac3b2783ddaf3cb19acf2287cc96c115709f6e4d96bc84e6e3c1826062920447be576f9a5379c99e42eea069ae732af148ccf99a5c4559e36d37320049de7a368f19db96335c4d3daba766ca55dcfda727cac2d68e7cce655ec6e88aee339ae4bad398d709648ef5c27b5dba70899ed13d68f5ad70c53b726ea528ee22939bd08b26cbdeec55722a7077231a21b072f0be5a4d9ce09ae67017e5071ded8241c33e523ed338e36b9da99755bb48a6e3ba1ae7355d5363b6e72a56b4d2695f344025aad76e15a4d710941c8dab) (s 101 (k 5 9 2 5 16 0x12b63bd285e647acd4c8c341aa7c1bc7725b1cb71b450364f34c2673543f71be997a2f698af629b0e9309a4a0cc9de7c7791fec50a6ff301f1663bca0badcb8f99e25cfe2f1fb5cf77e2406e4b2715b65c9642dcab77a9c17ad59df7408d5dbb8a6e9d9fe5eb1618c2bc19edf3c12adb3df9a3c17167ccf6c2d3ef2c41c2dbad2b1549a873a3d603dc86772f574c461931ee4e8e4c335c2af43507a36eb6e615d9f5d800cf58d32f679543fb8bfb3db58d3059056dced341bb99e96e9423d9a073ce3434a0aec699331e8719d62914f9e112dd9ccd43c2506d93f0e3d182b247fb65c59e341b25d9dd7f945068c53a1d99289ef35cec68ad93c1a0f1758573b58ef53b5c73b6ab85715ad7aae7ca80644ac18b1029a9a0304c965350e5b7b2a371dd373f315d9ee13f95189b84e13b2e9aedc07742cc5df8e72f7827c03dcf582aecdc62fdbee2c762920cc9c26287dca6eb7fef0403e2e13234030eb77110f234f975c6d03c562bdc92ec9fe458158f3) (s 83 (k 5 9 3 5 18 0x1934dd93476145f64c6dcf4a91e415cf1a2f3b3e93eb7ecd36e7432228ae67929b89b21a64c6f649d7479499187097218c86f13ac2659f2dfa635b5659c188dfbccd6e0a3cd345fcb77fac6f3ab278ac7767e469b97995ef494acab1ce5ec2828eb9953bc85e55fedbe1484b5b8d30d08777942e1455ba2ce6a9e058edcbb8d72e3dd4efc41525997792a12f6bf2dccd6b9014699646bb092db979326e6d663bad06a173ca854d0e8b3cd5f5464982f866b7a6bf753b56344637341a65ea865abd9a35f86b39532e34ecd26e1c686bbb2c99e4f998dc6836b963dc2da8cfcc9294d42fc89763932c464993d4825b72d51ba4d3272ad5a4d32f258341b8598d066ac731a94671aeec6e426772addaad971aeece191306190bdc91b612f41595675dac24b69f352466e34fbb937da09da1f392f686b9da5435d11bc29cbc2e2b) (s 71 (k 5 8 4 5 15 0x24d43c37e5b9fb370c8efe13b4c8625cedb9d73db26d31ad9363f6e297cb1413cfbd57e9b73f2ca938ee9d9c24cbf4d52cce490276096f58f75e6ad7088e06bcd71ded7ac6b79ae740a58d32c96477f5cee9c98a746b9c48f235cd3fcc0c5237ad3936b75007b44b522adb9d0cd6a021a4d88505bf06e4a90dc6b523e755f54ef566d78ced71ace69935276629fcb9fb514e06b1ee99e0914814b1a679c26d1cd2adb9f0e125c27e9ae76bd0373856b32c280e4dc994138f095ae12b7b73dcb9351b008faeddc945fe6bbb8baf66237dac58d61b555b9a0d32d4b35a4940dc227b302e5bbca8d4ff280597358b1e67375506d5896a3) (k 5 9 3 5 16 0x3d6b3726ce361990da4e06e09288335ae461c7896d2af64b19e72fec352a320352606d28e472d06d9f9904e42aee1398d70984d932a12dc6a52086f52f94ebb8d55bdcf15b964d066b569c9c7d36cf4475ed305dcb0892e4c9294b5bed71a7ce4bbae9383f0256ff85e46985dcf95b9f7e0b263347893468b4ecf9648f9eb369b8ff6fed27f9f7da6ab69243b27158d7098be1317a0b264ddb2fc103d51c9bb65f83d3533a625864cbb65b8935b223b6cde63256eee77c053dccf2e7dcb53421d31ad4b227e93ae0b67fe3d930dbc773bd62d8cd35c949d32ae8cc526429b21670e4b9da742ae6bf7e07182f8bac36bb76aae6b5e11cdcc91eeb7260b6067779bc520be1637343119aade8c96c58d633746c26ebbda54f6b82d7e03a62b543e166474f73b5c13a7e34cfe70b4054b2767b4cd72f3649db5cf27bc0e9953bcdd6358962941696bd92b43cce655fb269a3d8fb2dcddba36705faeb41a6e6d5b8f69d2de6b9c8d30fc0c241baeb126bb371d93326a3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x14201000080000000000000000000000, 0x20000000000000000000840009fe000020000000000000000000000) :=
  (s 135 (s 83 (k 5 8 2 5 15 0x8b701d2e5783598de19e46b17ec5b8d59b5deeb4619849d3ba40dccf3a9625e553cdaa1b9a2d43ff32a3e669a21905fb6bd6e6bc1adc7436cd9eeb346e42758e3ba4154dd6abb26aba06e7430ae5285b916f9ad1af277fb89b980ca6cd0970b8314e6983beeb1c10a709c1b9609c0ef881f1310d725dcdbbcaa0e8b732c32f77cd2c142979f2651ea7f2e5414c9ff76e50c174a0553868b5c69d0ab62fb2272571abddf9e977358b1ad26986049d3d4bb1b983e2d2b49a49aae996e74385b5bf4acb34461bd422da1f27036aba00af03a35a8dab) (s 101 (k 5 7 2 4 16 0x75f3f07aec53d8f8866d27f8340aec69d0f12bc276b86eb4da77e560dcbaca57dac07594dcc9bb9c84dbe0aeb2e35e6298a67b4ca89673dae0469368903e22a99ae2b7f7c62e5497e6583d194d2db8312e87b9128a2524b95ac2b375de3d8b0f74b5f99d64cc575c2eeb85eef186f2b68b6d3634d2b) (s 107 (k 5 7 2 4 12 0x16bd5bdd66b9ce0c6b86d9f0016dbfa99a66749ce2063fabaa615e6dceef5cb9cabde9070b0b14aa6f47cc53b55de97bd83db0dc530d781d982c242bb8fce50b02f30a7430482df3933402a0eabece540d266497668cd4fbdd20ec60311bb932abd78a4f7284b472353460926633407cc65b8df2ab7f9b6c750eb2ab7aa0755a0dab) (k 5 9 3 5 15 0x273cb54d8466e73d232e09b63986708b621c85e5d5c66952b1488c7bb0cea8181097ab483a190dae3821a7cf07b64a620dc8ece185609deeb835a1e1ade9af4d7e7370810815a8cc6e8c5aabafcbe3870f64d474a55b469da26df01caaa06a1ddd0e16abc287d5699e1f561940d78f3028c2b12c1ebf92edf9943467264e9429b505f45765fc0834e96db42bad8dd804a1fe4336db3cd0f870cdd6aa9234b2f09de7c3eac2b45cbc297e66a4ff76f43b2ed1e4b2fd235a237212649a8067384d1e4928078ce98ed6e7e70988db2f83f7658c449213963255bfe615a8c6b051a35b55cb6dbec060370ff6475dab94d97b7f8105715393bd4895b92c6e1028b3848485653468e80754d732aeceb7356eb9390f2ad24ad4797dc3d6725267e695d985602a9e8d26ea44af86291bc16cbcd02f71bc35ae550f97c3a31c933326594afe236e9e85a33fdb649a00f1493678a68cdad06a30320a39ce633506b5f25198577b4f6bb7aa7c33acd6b37325a9968f16b9b82ae860ccb269d19e6287973c1629e8cb20a4d9455689326e30c8f7321a06603e743a5a581f118db8d9dff95902c6943ecfadce2f3853bc6934cd225a3aa615d4db5ed0fb2a79a71402ed650e4db71b148679cc46b9f341a619ba438d3475794d86f63db6552b7649626488e872a579996df9354d4619ba43e8ec6035caf26877827031f7267b9b2e15d468df34069a5659ba5e69230d38005d20ff69f7266c9e2eda87061d0c98cd13f005635a36ae6b)))) (s 137 (k 5 9 4 5 16 0x1f2378cd91cf0161a438656c96a6758a56bb3e8eff3920eb8538093409791bc290311c0b214e0234aa0b11a5d0e36f97faa389dc6f95510d181cedbee8572029d16f358525aba4a9082d78d1f843aed69d256b9f66bbe128bccc5276e5e15c10538da959ad7069cee15bdaf1976573018d649bce855910bf670835b97c372fa03b7099d60b0c97a2fa92e7ae19ecc8298646f6ae460e5e85d73231da75a52d525cf751ad7275a3255ab1e2d38cc9a2f0d81a0df2c80104bb2d568688dc6b0eaccb173eef5add708841e4e70e3c61ce74356b92be66a374fa9199d6535a8d406e5641c603506b583375422e433058f373e96b968dd1c11d6fb5c5701b82f5e15b5719bae4cc156b327bb56fea8ef39c8fdc6eafaed3cb1cf964bd1cad5e560aa48eeea04d2a89e98edcbc86331cd67e0ae308e3691ed9ba89feb4b1aca69d6ed0ff8d747612b471e633708418d215f4d27fcd06b6ac4bb1f24468d3ad6b0f8adfd575a3b5c0d5aea453bc859d9686231ac736ddf2661a573359d5237d0cf6f9c87be41accf623d1b87eaf46eab9966f5e9215de76af1ac1ca6c51f8693104168b54b5b0590d04bb45b3e4da188fc665966ce95d911ea61fa66580cb21580cb6a41f729b8389fb47d534ad664924fb2d8b2ae6fb739b56397af95bb5aa868312e6b) (s 141 (k 5 8 4 4 13 0x64d24ef2147be62b0668976f5465dcf6495615aaf556f4c3e6ab4f2615e76857a0ecd39597eec36a72e47397e39e14e39adbc9d363a701b8550c92ec1dafdc98c39c81029cf3b1daf7af3bc999b7fb9df5bbabeb1d66c5f540a6fceafb47a1c180a873a10ecd6e6e06de9fc3e6c79c9f01b2017fc0a66b626886e72c79c99fa3a2d39a275f33a7009cc69d0ed7a3b7afbe3f363d4dba1dee37c70b40614d96d275a73aa5a07927cd3843b2e6b) (s 147 (k 5 8 3 4 15 0x265cfa4e560b99621af470b0086a40276613644e00c76ad31a0a6c9620a69c8211ab65b97a915243c5cf51a23607b409d566b71ee7ed6ef5403ff993ee76a13a3dd40f0238d0257305aa4ce714e860cfb247522e5cf11030270ee683a72155f073cd6e29de41cbc57ac474b45ee7be35bbff373f6a8605f241b8915ff579b6a2809c0d23b9e07812000dfa02ea1ac29856f910c1160f5d9f6b73377e2a579aa473b4c4a8ecc057e7a5817add83c28b3178530277374ee372bb3b274e7407c0d2fab8510a903c478c4a06b9eeb457f640ae9c02c32230190e6badeb715786e7e2937839639fbf83d62349a8b57b8e48614c09e663947b3eb77927e6e7b2d1181187c523) (k 5 9 4 5 16 0x71b0714813e4d16eb84c4d2b4864de0e22878c1f530726604a26eb6d20226cdeb544dc6933a2cd69ad6ac2f1dad5d120e5ad70e7277a2b5cf31db8b559ec7689d68caf6b509c7204e2992699d5735d8e19be0f95ab53933d63be56a0aca41d8e3237b516689ae416d57c209735c0d168e60beb9409c0b190e86f5a67af5a657cddee6865b9f97da3fa8478d8fc2804c14cf2663912c1b4937c66130799d9f49bcd622731df111b1cdc6932d980f126f05d16eb3788d8efa96ae5505b96ab078137e6196520fcabd7368aaf573ce3970927d87a0899dcd026435d8e701cce86d544e7275c9d1dbf709b674e235cb1db84cf91cc46dbfea939aadf937f2d61a65ce9f0f36937a260311a259ddd6e8d10190dc5b7de1334cdf3cb7fa267defeaaf9e3f5b9743c5fa06f3c73e4b84d57269bbe6cf537b7dcd7446aec6c35491f23a04e8e0ae7d9a1ff54b0ce993e8a4516d02e6973da98705eca1d8c72c5cb4700e7e0f4296321ce6dbb5f1cb38e638047e767de63f286c30cd1e18ab1c1744f5347e5aaeceeb5b36382dc6d1f9357bb1d6853b190c2b5cd1eb7b57d4dc0fbd1f215d0ec6cb772038e59c724b703ef4fe51557a9d2e86c36cd5eccb3ea583f3a504af2c51375d4e56fcd2e86e3469c17c99582a3df06bc7c9b3d0be2706834031c896439ac0b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x4201000080000000000000000000000, 0x20000000000000000000840109fe000020000000000000000000000) :=
  (s 129 (s 95 (k 5 9 3 5 20 0x66466a9d52a726197a563c6af05a8018ade8b94d31d16b9adec05184dd6ab7806389d0c15ce2a61ab9e5fcb75b5c5597292007ba1a463560f486dbef470d3753930cb25262d66374b253ae28196372c920b5ccf6c17938d00af9766e2b67a79a7fd6b9a1aada26d91be884372d86b522506b9da97bdbff2f533a198d82f06f9c4886b5b0c735b5811f2a9990daddba9005bb56921dd6ee115b7d63dadde566a43a66b5fa652071e1f3756aef6d370a3e351d389a076aada844703d16cb50bc724ebf4d5e43b1a0e29ccdb3fd9e9bd6e1a75b4d6cb1cc29ca2eca29a8db9f91069c8c476929a7ccaf3503133a5badd63c5e8f610625a254ee7d9c16d5e434af056344351a7dc0ed5579269b85791d3a5d0d7033182d5482d9653344d6ed9323b5acaf93e69c3a76fb01ee6071226bbdd0d7220bb2edbfefb55fcb5deeacb6ac4643dadfddf4c55e57b9115a9375008701a43f952bc0fbb9d7779ae3c70fb59b72abe89820f2fb879ab1a18c1691c0987d8bcea0f05b87d8ad927590eabb1d9f72fda02ea356f82ecbac93aeab75bbddd6b0ce84979dcf7cbad65fa5dd290d703eb982cd6d203520905643a1b8dc6cf78d0c36aad13da13bbba9021dd77c5c60ce3201abb2c0b) (s 107 (k 5 8 2 4 14 0x9cb1c6b0ed90a407592dc0e74cd736396d1afdb5c40030a809c11ce5385547d941799b283c92c3dae29b0da0c3686130c153bed00d4e61623ccd06ae894e655993bc99b5c16b5c64cf7c29ad4f1c074559377ce4c3aba8adac0b4cf002b4b37fa61b2fb7c1bc2aafb3b00765da5d4ef7ce17e90188c989370bab19b98d4648d8745ca599f587d4d465500cc6f9c3d66a36fff180cb289c2c542b2cc572a01d174903d9643359495659fa019d4e7069c11b493a0bc0b9ce0eb9828518a241d0dcb) (s 83 (k 5 7 2 5 11 0x25277964c6a5db2797241f68cf838cd9e8e77f8a69b4631adb9824c42e208eb05d62706badee1714c568ed58251849974590d5c90a2ff2dc0ac1315d977fd41b87e203add92df6e02cf51cade241c1690e86c3818dcb) (s 131 (k 5 7 3 4 11 0x4660e43f2a4c5325c263688019e566e56ddd49258301bb4ddcc691f111c969348e3b72b5263598e16c16304dcd26a4daa64b0588ceb59b47fb11967d23b73948a9d7ba3eea4e875b54bb3794e564c8cf9c688725c4de2254e6d721b473a635de4c9b641995416b582d2c90f182f0b) (s 71 (k 5 8 3 5 14 0x48de39ed9e6295194dc3f9a6cf68d311128a755965e6e1e0db67b81c4d80cc11b9fc3847bb54270f757947d563c3ed5e6b78783d29aa34266b54e8ddabf1b5dc79d96435c929b9da25a8d6b520e1b7f8e6368ded065eeca99de482b19247f668c7275590d0619086e13ebfcdb2fb7b373e06a0cbc86b337cc0d49a8cb2e7a95bfedfae476497c331e2e7ed19c0691c0967ac605d2d73ca9935dce8074640d438d02eb6c8d72eb6d50d30d305bf72bdced6dceb3a0b48ee5ed016631527c8166e5eb7d0e5ec78195bedcb2ca93a67036ea32379d29315d272dd9c64ce478202faac743) (k 5 9 3 5 17 0x474e9475c14cedfb7c426fb766da76bf513ee29d9d306bbcef72a12db2ede9837a97090dfd2dbfddba061a1229d948d73e4acec0c7cb50b8f09fae215ca8ba1d5366fb93f6efb058100b41ae7ad46db7db0d4cc177ce46b9e4ffda767c3e585baed737055a727327cad72e26a531731da805c0d8541a9327d92dc4d07617df131a69c9de2e6181684e87631ca373af35c1ae665c655ed4520d52dc9f9ae2ae5e40f681649cbe0e4921b97f9aee814996ef3257ed413a1f2f0cc60cef3670feeb76ac2fa229b9e134cb3da629d731bc48a6e67078439c223da355d1be66705aa493e12b5d8d133d574696a9eb3a56adc94b05c531ac72cdf4297860bb5e2312ce993f692e5f65a89fe49ce58ee0578f68bed09df381ae34438c9feecece6b51bef8472e32e401a74d029331833519ad53b09cab3eab36d28a2ef222f38329a275185c6d29a233aca693115181096868a920b5ad720b07108c135a41a303d986d5a2667950c30f75f8e4344603b67d1ad5456e5d8cd48ea4c4a6e8d483dce8072b66967da13a8a2ecb29b57bd04efb7f957991cb41ae7a4d11b9441cbb677fdbae24873bf05bec060e073d0e414b4ce50d082b24b3db244a871a68c6e40f2f5eab2b723974331cf3)))))) (s 79 (s 149 (k 5 8 3 5 16 0x27245d170bb12de45c09e2c44c92f3395994ac26b7de58b451a757c962026233ca2b16ac6e7c90a77926e2ca230c169de8acdc82d6085314805a68b7c61b094aec709227a9b2e79aadbffc5118edc2daecd1a7ddd882898b0298d2460a7c94e174af136059f93e6aae382e7284c12583359aca75927065bfb1ea1319aeca2e4fdb3c59230a6158ef48bd90f349a795a4ae39836e901686897826399f3710961cc1a4963c1ae323419a336c9bd349a158f0b6ef71ade6bb7611b4ab9e0d306a5b972342fe1a339dbcf3e53a7a9c20d036d2dce795a2417dbe0ed7859ce79b42f01a3b1a93c5ea3066d8e4f61ea513206b09b28d3050591b28d725bcd87072006f34f8c77668d1a6a5b9663) (k 5 9 3 5 16 0x2a52f167a586b7de4f29cc26b789c8113bbea12cbc6d43eef4d7b42761d4dc319ed56fc51b60bea74623c4bf20b9becfa3bf0aeec0ac0ba1a6bb4e57ce0149a36affac3866a9eacd50f4210e76cd050d63370bae26b14856a5c0db9f951a853bbe8d3b9ac391b962a4367b91f42ab758d94466792d130dc8670b3a333a93658c857b1d7de89d6f42bd8d2f459bf535bbb1ec27cfb52389b3cdf99e738340cd60c52aacc78e289c1da72f3e70a75bb1bea27077ac05bc4f537ceabb2d66e0fc126eb3669f9eb39ccf70a6eb5d6c94f2d9e948d86e5ea42f91b3ce4513f37ffabdcfd1a17d5e63b2db9a2dacd6f6f985d9cb25962e0b92e53738fba7294699aa7256ce34ec772b52b05bcb46869a9556e59668f79b55b7322703cde857b1d7ddcf9cb2f57d39efcd868e6d8e693f302f1b7df4e78845aa7c1791ae5bad619002d168d773c173d6a6f9e59fc99a57633db45e544b5815c16cbdd139cd60782987f5965ed2c74a93a913243caa2773da2f3407c00adcbb2c12e352b0481e94cde3690eab55aab5c607f556ee6f8db65ecff37c8c59c944dcbf9e4f691ee2c16c9c8dc682b730af527c1ee9a61a623549cd6096e61c280972f1a6f27f2b97a96e73cc1711b4699f3958735bf3bc9e797065ec8f67405c7a84b520ad5657060cc173c0a142f1a7534029324e8d1a6a5cd75598fcb)) (s 84 (s 149 (k 5 8 2 4 14 0xc60fa551e215d464d204a258d2d73b600df208b8d311eaa2852486fb1a9fb3078de44d4992d5169b2270e8696b6b9844db9f2458c3c56ffc85e80eba278967dbaae175e2b30240dac1eab781c4fc949d2c9ec331f2c0dac1afcc621eebed3d3a1b69867293a755a20b0371b4e40759c178d269d393676e28c2bb1a57f1a61d48a592f5b965c96892f8e007105e3e4e175399056e491c2436eb311636c8c39324a50022e2b231a6ca424b1adcb) (s 154 (k 5 8 2 5 17 0x5533aad0e1920a28fd22795b4795b5589e96c9eb4c30527c54dccc7cb8c21a146f90a33f54b71e0500efb6b99e7460d69cb9e69350fa0cfcb80ce04991def93f6750150c2be4ade993252fa306a312f938e8b38d2550bf491f686847f01c0d1ae8306e586da1b5ce938c42e15ef7db07c9e4cb3018164a87eae900c005d6d95b55d033f50d311f0d61081625da85eab406d58148cefb42805be6c28d49cd69366a36b71f9a6536c1f06dde871b52688bcab333e0e6947d42b4017692bf367b15bcdd93050adcb9182da91d867b55b901cc0d4999c668579ae1780d12dd5485ba688a0c2bb09af99b405d13) (k 5 9 4 5 19 0x8da47d48d795b135c055535ae168b70af25c2da188d548e94f9add67e1b7c21a932cd10f3232ccd7fa52528d3b2659aa0b38dbd90542ee834e6b7cacd9034d56bb3dac46234692565dbe2df24436198e3691f86b314b9edb8d8492c46a3b9aac20a9059ac58a047d59ed9bd42b72504ede4ae33294f578535a2d1ae3588eb68574e3e46989f6a6fe2c0bb2ea9152bcc8eeb7f2341ac47cbb5c5b738da47651be6a13fdd4827dfee14f09c2d21b71ffaeb350c468e9237fbc4d8ee6f5202e0bece9ebce5a6fac9541ed6eab7bac13719aa07ef8c32d103e166b50fa3abf4ddfcd6cff5485a1086298dba37c7accd6089c762d60a17b93924521e99af358d31ad16e1c0630829068a5fa5eb8526dc3f5789642846ebd592ee068d0543e3a61962a4a44dc9c8dcb79a0b35f25f69131aff245e4769650ae2359a471a3288d818ed32720a392cf357bed1ae35db741759aad3a5a80c660afcd07a196eb786fe33543c87426b2da072a75c19a9e6cf41e99e40f878f02982b355663b3eeb7d143506239e7eb48fa2ce75c5719ef3563c2756202b724ed1efb9f075f037070d0284bf89a143db31b9246e5b8d512720797afc547529eeea402b14857c03427da9198c55cad2a5ea7048d9480d6ca259136e7441571b406bc4736223b01a1414f5867024d779d446b33ca99dc8e5c8d16fe64bf2679a11c10d6ac51aad9c451352703))) (k 5 9 3 5 21 0x1b7a81bf26ab4a6ba1a67ea9e7218eaaa7d645bbe423c03dabae5340fb467b9e60b4ce3403aad30c65d56e8f07b4f37c7359252fd5b3ed6376182be5858d186306795d30f9d148cf2347b85059857c90498e46e5d678e89078fa42cd72b36c689166c372e46c8d481e7bd8e06e15667bdd38230cc725ca9e52bed19e29936cfa9c6ecb72b31dd3c9bd5cf341a8c05b14e481983a0cfd48a07466d3960e54539af52e7c524623b4ea733d5e92e6b77a9e1f26abb3be6cf59cadf367eaff9bedabc1d014ef9c872eb3679bc936fdc18f1d70e9c9ac282921cb9211913848b783c72235194dbaf3de471f49cf16e8e5eac16ea324dbfc0e4b57ed73782f9ccf5e7e46635264b5b5a8cf7b42b913b1eaf11a986ea67b3ea8d2915ab52625ce5ca8eb349bb2b96c37cc570a500d1d4b068f34260da9e70b68f81aa46633db75c192aa5e642b950972b4ce15e4644db98215ccf8a75cc35a986e26a93e25709d620d2db95b30f9d2f991372cb681e298e5b9d13))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x100201000480000000000000000000000, 0x20000000000000000000040049fe000000000000000000000000000) :=
  (s 95 (s 146 (k 5 8 3 5 16 0x16b9911da30b5bba658b261943e9ce6a1eeba268b1de8c130f99a6ce2bc7bd296d9c2da3e66cd1e9d533663365354c3364b5eadbfe8f72c46db652f4232a7aa2b8438db3d93e244c98ad1361ced32ec72673b433136ebe67ad9a120d380350e740ccb84c02c076bd54b9f45daf6efb9469a8bb67299db67ca61ca56f118150d06b1c32642e7f702fb3942334b1754dc7ab75f921b7d52a6737bbbad20dc907699361aed26f99ee3bb84df3c9be3790605c22c94d5394d0c464c6adb2a9e2f9545f0c505b47b96eb62988f4baf5c541baed9a754c0b04d3ebb50980d06654e56d5744d16c34afc6ca6ebb45e5e19bafbd362366cbd348374b24caf597a23962bc7dd7648f4c43f69dc0fe8d7a637b02d4b) (s 132 (k 5 5 2 4 9 0x32dbafe5ed492f54370e85d8fcb850e0862b3daa5664c56a5110eb455bd8ecb439813) (s 90 (k 5 7 2 5 13 0x15a6c16ea108dba767f11a4a49f2bc9780a2e89b9759df1b6dfacd63367975374956ad1c156c5badb24eda2566c09d640f15f3f8073c589b4495a6d62019b34da54f8b15adb6ab81f0826873a163cca7750f5ac2267346ff75d11b87f86fa06f689c3f886eab951e9bed0ae9c7db8d98745bad51a5623) (k 5 9 3 5 17 0x1b6cb713bd727ef779a29e88dbb0f2d5347b305f671ebb2da26e586d3aefb6c982b4d522ff33d2cd0be573b8d73936c63a075a65cc538336a5e147aea169a9013bdab45432669c239a64e17cf022f36c87008898ed85ac444cd9a65c838734cb936125e6c964dbec386cc462b67666179e2fd4bd8b86032b3ce5c2b1f535cb3268350ac733048461961236cb8339569bd339aa302795d64284972ca6817307dc281cd9698d326c3d4c1f28c6b1fcb02e16b249b1e197518ed366fcd074b4b7d895b2d44bd7b266404b9b9619a2fc40973161b3457ad481741a95873ccb101759aaef42b7cb366d9ccbd36cd933239661b15af441ac5a6d5bd927df192ce66815ad00e6f4c530c02326230cb0c0e9b385a1cc09c2929b30e797897af79ae377156ade0a61bb1a24c99a5116dad17372d0724c6fa1dd7bb1c56b1256449da7c4bd06a5e9ce2699106e96c372c2687743ecfa5472ca9225644118ab8da2efba43539d6586f4cd9ca6cffc46441a87ad1b2fdc8837be9b0dd496821b7a604d728ba4e7f2d36654ba72936e54e2d72e799351c2d4408f4cdbbd7230579a42b67d261e2d538f2e01cd9e4d83bd736180e70b85a6dd5d561a0dbaceb58eb47a754c074b4325a093274b24e2c39897408389b649e54b743d2bc211aadfda07870c99cd106cb27afdb7cb966c59574141832b3a1368886d1f59b2ada2d811d9344a5f44c1c2b2ea565cdcb44a5f4a4dd7a0b6f53b441a0cc460a272add93bda1df8bf4a51737a027a3)))) (s 89 (k 5 8 2 5 17 0x39a7372f60a93d3508d9dd5b681724daa7459cf9a5643486a574b4cee50c86ed1b990da3dce02dc6b5b6d655193fd08ca9b64f4cd32b5c19454c42765c4d5aec4c902ec404234d9e570a8d9014d38043ac81e4cd336df2f13ffb9837779d8d96994782da658c59b56296a468f8a366d92a6d902c29a292d16654eb59cae4153b5aea4781950166309a135394ba3a1b66d746a5d340614d94d4af60f854f990d24c7c5af095fc869019db8e33a355a7c7085a570ad73519ce34252ed526ad716daa9f16ba138bfd9248f60342709375c6d91dbe4fcb181a974b49d17fb23c031e70a22922c362d34da02199cd4065a32742216d5b96d96cd30e9b2fd62559cce5f14e581113c9ae798f0b) (s 107 (k 5 9 3 5 16 0x55a65fc6650f0674b41b2d7b5553e79971833e650c52b4fdb4a232085f30080dc92878122b4ac66c257cd019dad43e1720cb4c068a1eebcda07a09564a0086ce61cd0392d7ef676db8411f5d936526012cb93e51a3242ad860d2d22156a0c7837dbe096464b3b4fbadf14618124d50236db4a2342f4ac38531d5301a091190a2d2b44090f3b56ba1d36c8f41f3154a15b21f3067430cad790033ad15c1281e1687e781169a654b0a66b6ab91cce8406e3b69287a50d9c8db6f7029b463d1f85dc2e8372ae1355e42d3eb31cd349aca4c61814a7688411c0eb24ff42497b9a992be680cd4886ab66bc2ad33ac9fa07a0e1499d8f990b0a74c93a0a00ebe5a3e1568eb424931da13529b6d32d120def1070a4cd69b6da3d0923b1a64d46d5a6d254182bb3a4e00672906e84fdb47f960e599ac20ce41f3b54117e8752bc7c3bc19991d50ba24eb0a2d36ca1246fb5f28335adde56b0c19c8a2f52090a3f381a56ca8942e1365b2d9ff031f33485301bedb11485e1918365c3d17085206a5da96d362d385450f4a186ce81b90e959be5e4109830dcb6cb752ed4d8b4d062b0e06cdc4ffda517236adcb) (s 83 (k 5 8 3 5 15 0x303b2364964c9207ba6f5fb200c9f815af950f4c4e8794d0e796a9a6e1dc09eaa4dc3f89f5c94cc399937cf063857caf6832282218f1387feeea9a6643526d32599ab8e862954dc61edd312be9a87a1a3d90ba62962350a66ed7867a0c00dcbc1e27bbbd38d46e3d92b85a85e2acf1600c52c79da8dc7b256a946ea3c5a3df371bcda088d19bd5966ae700e7913a1c652f71b4300635cbd2eb8a45371beeea946755f14d3328cf18733acb6d5e3b58acfac9136e68a4b7eb99a69fc134d1588ab4e073a1a3d9f6d3343c1619e821b15b9789d5e07745b2c33db686dc6c96d330e6092dd65d56a04785e654e3b6afd263e5310cd53c06e6f9506cc76d310855e03f725a2dcbb2cc696d62c084b81b37396e36af36663edaab8371abc6e50f96dd7fbd172fa6d1e55d561cdab) (k 5 9 4 5 19 0x2a15f04ed4393355b9a6d24fe931f3b53804c39dcd83d92e683160582e2a13366934af1612dc5366dc027a1e643a52107a2ccd0c14855613426d0e8faaba65b7382b7192fa503ddb4582bf783f950de982d5764dcb06739a5b2f2c0ff1af5eaa8ff272c73678a1b384d1fabd17ef8e49658b31496bf392132c764c96bd70db978b0c20c990b50b932e9d647be142e5d93066a32585164021e131181dbb5e56f73f3d51a7bb9ad9ec142955d16d9f3c0dcb2262b2903bb102d781730746a6a2bf327fdcdda6c35bfb2c7b2622005d8df3c2ceea274ce9c9804d6b9da49f421e6035abc20e7bb5fbd54d20e6315b6c09b678498f4b85338a7c58c86a94069f1834268dcb1543d13f723e8772a0f7e18b306749b3eb3dccda41b05a4ce1d8e86e1daa086a49b10da7a28593f6c8c51d2b460cd7397d7e58c59b4d46997573d1e769d0061bd06256dc02ac8735af09122b68e9cdd6aba5926a94a00066ae1d09a3d5d2c142e43a2e96d2da672b789ccec39039c372df2897666322664f5365ca6f2870cbbcdf1d0c7255d06f80e6fcee6a4da1877b2ccb916ac6d8d30fad50fb6a96c7621e63b4461763acf0f4f32abc47983c7f5d939da69b41af7344328734c125b54879b50b3320669351487a1cd6b318c1c5814d06c1e68dc8745862e102ff5e1644eb293786f9c9915ce6e1d698ac660f9c3e784dc3fd307b8518bfa967439db470a184ae94c21f461633418d5a8c4b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x100201000080000000000000000000000, 0x20000000000000000000040049fe000400000000000000000000000) :=
  (s 89 (s 130 (k 5 9 3 5 18 0x14aa94ada84fa7bfe91e26fbcd4a11996db50b9073a126d12fc3a48f1ce850353cf322191458a44bcd70ca9bde088465aad43904248a4956db6b710f99d438f109c13bac6bb042ad0dd6b2ad66b11e7eb1caa58bfa26dd2d42ecad5e263e0559e4836db6e90de67346b9026db178fd62db55ac957e1892bcc924d548684d6689e54a9c8f44a8c7ee9c0a834eff63fd312a3f9af41ee4afa21c95ff454fcb82cd1c95f639265925b95da93ef82d08684db39799e4657d12f84872be9961434c8f694d3245e5459c2d243ff8bdcee31562350ba2ce695ff54133c31c9f732ec7598cf0ec1b05fa3c2198f16950924c4689e468378e34d33e7a3c3a28531e2d8d12a643360b6d114dd65747ba7abf0c26d9e3c2a61347bb4c0dbbce29680c09a54d9995a4db7fd9e2761b379932b6c8becef7de49f0d09aadb3c78cc49bc3c4b70e6f04e1b03f78bb24e64a9959952787dcf47136afc521d9e2c13a6d42e278a2266cadbd5f2f31c8c55994b6dfbc4ccedcadedb7b2ec4738634eff68b6cfc40245c25121489cdf5b72f023186dcbc802d1e6d5634184dc4cf3444dda57dd58f2b2da879f38684c36b370dbe5bcd4a31c339a25cf984658d375a4bc431c8c8f60341a137bbab25384c2b062bdca50945803b1d246a8b2db09e3c801dd18f733df7234db68d7019905b67344bba78f17a9f74649da438e031e6d91a11741a35f8f65a84278aaa54e9469d0db345ba78f4597d2953ec99ee38d331b2dcbedb21715a024c0bbfdba65600f71229774f37419193f268356bb539a2db4754a9e0f6cf8aea68177fb0a7e3) (k 5 8 3 5 16 0x7574737824b4727df498bd18f77cb82dde737b508c0b441680e6f07cf3195394b73c2ac81e8bbdd536591313c2c789e02cc46b5997d48b2c4a5450d28fb8c751204c82105784e9f3e0426190b6add797cb25b0132b590c06d912da3d94d62302e570b1022df658b1b9b0dc1ac525f2bcbf9b2b75fcdf2c872be781336647db3e5e6b0b6721ad73cac96476e56c5a331b6cf2a38b1073582d02e632a625a64a80412acd9d0e078254ccbb572346b446bd130b4a7aaab48f75a52183dd0e48f443981a5302d16d951f03d38d9e2c6adb9b650b8f3d2e34a0d32aee225ad62394e5eb4d43931a5376d0d4ae5b55bdd742e0824d5da909ad6a8b1db678a6e358f131c84a70cd9f2a0d31a05f2bc64d6c943dab1ee8a6320965f212996d6235ec8d39004cc654cab)) (s 124 (s 86 (k 5 8 2 5 14 0x22559c8a3bc56a0d148ee9dee578172075e57085ef3439aad83bd2b62f1948b0c99564dabcd6cd7d0f9067200981073d5abdf895b0d068ed2a3a9e70817a5a75833844b9d48c96fd00e1e3d8ce00dd10f7355ce75580daaeecd55eb1da556c51856892bcef4acc62b70b8aaf36e52984c9d325b8cbcb3a0cc9ca90f42fce67476e4a779d7ce1f38a66b4eba02ae872b2a65f4641966b94dd04a75d290c49c2d3a2ace9b29a42b41b56836ea2873a3a5b9b8c0bc0982db724f9620c9a0cb359fb6c05c4311d70e9def4543d0d8bb22c6190e6b) (s 98 (k 5 9 3 5 14 0x16d41bf01382813c263b5540b903ac185ab902655b5795a6533830486c35298cc38139480dabc39a2f0b188d53736c6bce1c3ccd1380c06d9ceb2ae8655d73a02bf1908cd34fe3394a9c07e5e6438e759b443a773f19a8396872c2174accd18333ce9db9c311d28b086c38504a8ccd30f9c351815e65c765a2572a302b1d0e1b9a75ecb09a891a23dd8f686c2c695dcf5541989cd6d2d10e9eaa0f06d5cad139703e543cb1e2e3a3865251d3b2f980372f1685831b4b5f9e3069a598d25c2634e3d96332b75a6b6dbea6067675c96579f0ec80992e06e24a61ef69d38fb1a94c07e598dd6a1d383439420d08f231dee3d8eb01a034e9b81da831e68c4655ca542395cbb3c2d4ad524b6aba70f98f1e9798e5cb29810c066b5f69d35cd5e5e0f0a955cb24bd08eb3a542009b041e0e6b) (k 5 9 3 5 15 0xa4a5f77e4d73c879c76fe66bad37e59d8b954a16e49959aeb4c13c3b1d2873119d68ae7b158f63b8b026a56e7b05ca5ec5d8c14398adacb9e9598d299ad954bdcb71a652ae7e7129a2b9ec4c0ebb19ad0e7eb43bee5892b31957f931a97d0baff234d50e08cf243629c597f91a18dcb4a63362acfbabff91e75d659e75d023324c5e34dcf018a773f9718a482307b61996fc37988d1baf83ac8b71510a3dda3dfa9ba51cdcbf184d3af15c567a300675b67019d369d74115e19a6758f77731cd2f09b8ddbad050db2802b053380db28186e5be4283b96d0074dab2ae46d98ef406fcda17a30159409b288daf72694cb28943f85af10a7a9461f305a2136857d19d7353aeb48aecb73c0708378a99be2ebf5b1dd0f0192c0b6e078543d0dcbe5baa38061acd96eb356983f7ee5f9f8e418e9325e10ae435655d136c8de59bacf2210f2292e371bbdd69aad366f0cb870655d280d36729e51083ccec8c68f36fffa375a144372c07298eec378b79ca8cdd3d69ced0a7195659c44bef321ed925bad3462b43be9b74f2cdd46b641e9c62314b663b95626dd2d1174f079358fa54a96e23c1ee9dc886033ae6b))) (s 129 (k 5 9 3 5 16 0x56753225f2df0099919294ca2af3345d92472a8a6e903c225a0d1226e8b6b31518c8789372aa38135ad86eb669f35ba0ec1074b37b8c96a500e5b579997a511ee9d0f358964364d6d9ad28472ac0b14cde0725a1378f9beeb12d1682893954a75bd12e2581395aa738ab0c182d8ee04213582b596d4e7830c1ce75d0db3fcded59566cf72e32f8eea3c1ad9a2f20eb2a04ab0c992ab70ae534b5c61429a3ec959b670bd9d069538d6b8e68356f3a22f4b6cb04d8d56cfa255f75945e1385ec6b5d2dcae39e0d75a2eb5b0b7d80d940e64034a95344e41d6a98af45d29f2d812d4616c90be452a8dab75b25e948883b3ed379259ec869821443aef704323ec8caf948d00b0fb5b17856db40705fa6c728680cf9833c8161e034657d360138ceb9512f1385d839f13671a60464e168eeb9fa82bec896c6d5cd623) (s 79 (k 5 9 4 5 18 0x5680b2ea1fabe5ad69378e2dc29c2937910e8e6be5a1b60785eaf5749a2356f6e51775c085ae9b2614a5e590d86adedca515ab5cb67be20a9afcbc489f5261585961873d4b738181313d36f9e6343bc0de6cf7f4b779188c56b704b4a66bf4cb34231db671605356474aea1cc4f2bc46ce6be1d28b0288877440bf1a278082e3b7066cdc4d6936470a3b49b6a986744fcb3ae166f3abdab58a436cd66a341e63b7066a759b7c486d0e63411828c7772230e3012d6b6e70c120463529dabd75a3289623819566a3b46ba48f0ab15a1435c849129ea6cff3b1c0708ce1a2ac3ca8d76094e86b6d23f85e0cee77d61d3223ed1ee240a59edd355f8e86937c5688c2b01f0d8681d36850d742253f2cf29b44ba52c6e0c00be924284f2e9221856d66dc40e79d9f7ce340956d3153a7c74dbb4353a70322759d83cf293c3a4dd7a1a35fcb26db80ad325783352f06d9e6096b93465660fbdcf2bdcf303f1a5355a44162539d1b9e96fe39bad330e615844354bc1fad12e09c1f1cb6a940cabdcea78799bffdff6ebc32c9e0d0aecb89a1cc86a30c7eb5c68e3c0f18a6ff6b38f008980e46236d6f1c46a9ccdd7b3f8570e0156b346fa1df154b4c90ed8699e034e26a730a164f99e42815e0cf3e44dfb9ee07f8f45f5dedc0ed159eec98a91fd6bcf6575901461c0de99a4f9cbe7f08124c96c01a61580e6b7da15dd96781fcb879248296c3fdb8a5355be7a9aa5e76180e0744dcb) (s 84 (s 130 (k 5 9 3 5 15 0x22a174ae093ae033c9e74730e98cd41e0e93e71a3e424d6e738529a570bb0effce06c18d07355b5575c67ae3c77b703ea06b01f295f41f2571c001435b83d0840af865b40e2dd96f743aeea15e0fcba5b2b8fa4d7196d7384d5ee8571b2270e1caf553a60a5444e8b2da078706c36828fcb2daa27b928532da34f0e797da33ba003870e55f0de6ef74a0014aaa13c1856a5ca9647b0b6a2c4fca84438f20bb8a1ac743c305de9f29a77bb892615d172b75f86559249395dad7047ff1b2dd6b4192533dcc8fb05d6acb8520c8699e034f400d72bc2bed9f6dfaf4e49f964fd3a21ceb46d9384c6c937a63545de7689470e8684d4267415e8c1cd66b0c95721a8f7e8bf27182778f440b4872cbfee8d1d638c0749a3e0157a97625f83649daf653aceaba5b7c5183237c2f3d2d0c319b79f09ed9edfbeedd0f4f76bd70aa19e5ebdb6f07496556e481d9f4f3ac30cfce78698e556f9a1b0da0a3f2c568008ec57c4d5f67aeb9575b429bb28bbceaad0c028e13bdd4056347270f0723) (k 5 9 4 5 18 0x2da3fcf0b0b58edc5af23bf40731a15d1fc0d9896c343929a270b647bb6ca384badc3360ab4f8a6b05e57662b5c6b30ae50e6d3842bc6b34ebdcfeafaacc88a7c1a44b180d5bfe6908a7f5d13149b70e48fd3a303ad73851b34db35e5805cd745a2a9f522cc16462b60b9b30689af862b7f26b68b42e53e5e268f9a643db2056242acba17c317cbb188770e15ed56bb5826163503cc8521edc24d5e95478a6137f963518ad4a31aadc2b8562cdf6d1e43f6505b2e148342f126e8ff739e06e8acbe215f97358969b40a568f8114ed586ae6559b03ac793cd2988d1689cf3bc96ff58110a7e5a2eb379b36e43240eec16f15a43f422cb7311c0dd4d82b70b8576062943bd0f06ac49a17ad68b516e1ec287dd0e75f962582cf7f3f82530268b43689694b5b89f0db75d798908c56c17702714c10d9c2ab78ee2306a942e9798d02c4e1b72f8ee0a759036735a389b752f10213e26ce6b6ac7263c2a50b95761bc2e369bc0e87ee59a0e6b9543896b5d163b4dbb035a17db05b60a6c5aba74b4e984f149b9bedc38f129f0cab)) (k 5 8 3 5 15 0x23365c1bb522d91a9e6b23479e735a1aa5c8c1b960a3c73d8a7bd104694e945383853ae9c5bcaba208311ee6b904999a74d3944d97c621d4db59b52dcf01e33798d8e08c14c6bd796709ae892029cb038bf5cfb387026d1331a1ddca4694e123590fd21cb8c5375f06a59560b10125706f1120378630689f9f89c6ec5950162955f094d1746aaaa74d38a40359a5b7b90406e9913d58216dba60ce404db38d768657cd78372c93874bcf362894373e956b6a8586e4ae3c3a3013a33c810939ac16462332789516dd38170e62b458dcd169807cf32ef932013618257805c39b7058b59242b9176eeb3555bbf95e7f26d9eec9ea42bf00c0e7390ee94136c754b588c4b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x201004080000000000000000000000, 0x20000000000000000000041049fe000000000000000000000000000) :=
  (s 124 (s 146 (k 5 8 3 5 16 0x316cf50c271ba186591e165c96bf23cc438d15a1e05645a2b9e2cc9202f6d5209a9fe7f2378f782d29cbc4e91f7972f6361dcd03fd40d1af89bbb4d726e35808dab819951afcc28168d58ef3c4346a5c62656e565ad77905ad36cfd2cbefb72b54dab4a12f33496ee15ca44f22e06ad0958f0b89a21684b0a1638942cfd3c169a689765cd6a364d4d80e701839cf9ad5dc77b7c6831c743b4db328f819fbdce7401b0c6ba48a5a9b02c9f7f1b4dc6f0ca171225371d0dd2a36d6db37cd0c6ba4a530ac92f9b2dd217d13d61961a801b96e372acf400f27ed96459ccc8ed127535cb61f8d17c09aa096a34e357f3698855dd1294cb696e0a01faa8d51f1f0b6db657d12e94c4bc2c528724a053c2f580e529cc16c73801d8735d13) (s 137 (s 95 (k 5 7 2 5 13 0x4c82da26ab60f64632cb2dfabadef784990cec68994dd325ab592d31a5608d4a4c68bc346765d33d0938a51b9d623d525b634ae2d32fcca81b197afd91640d078311b8771b8d3ad946bd2c468109b924eb9183d30b709e9ead0c2a1ba5a540d062582435ab0667771bab8dc465cd56a3014c3e4b639c5a3008f4dd2c9d2d2a068371a3) (k 5 9 3 5 16 0x112e5f82ed5ac69c76dc3f29d7385ce2d160655dd756bfadcedf9294bf871933b901baed33bf3e14b444e333b9bc097ed370667b9b637a70596dc6f8a5582d6067f1a67f7efc2c6f4f4b72c5652630b7f9b3826f7ab9b6db320bb231bf3e5b3be6c69730c60cf801335a8de071650ed12fde7c16f165b6f301778bc674983a32db7936db38c57876d7e7aafdf8773b6edd73383341e0dc6d0db39d699eee0c6af172fe231970ab35b64dddf36289aac6528556db55667c463b55ac07e5e65af048332ffc2c62c4cfb7748f10fc5baad3fce8de3dc216e37f9a583331badb0b5bae8de2ceb1eee9f1649e6d26e80bcddb61afe0718d7aa6382335ca4d71ba58a70b6e350e9971dced69eaf0c8b11d8d7e1277c676d26e95cec780a1f0c9797a8d7213344b17709350734c1d2e934db3e941629d29e50c7998f172f72d949955ccf6589d86eab97b842db9cac375db97b842ec725a370ef483f1265c7a5b570b72ad6ebf91d1fc47e9724b4d520cc18a406b5da99e550abb8a80dab9cc91c52dbcc29f8620f068cf96d2659f8d3e76342bdeeab49bf2ed70a22c060b64bca801e4f2a9c104d21a84fa922875cc16da7b8b981e51164367bc9246e31aeb7a87dac2d33d1319bf106e3649bad17ed5ffc6bf34b31c8f0bfac468109bbadb083229cda76cbe8082049f6479f661ba1f06630476d9110f3c147f592d86eb73be9c3fa35ac89748d56f1e2b0342aaf6990780335492bcc0d97e9b2c33fadd2b56b7dd7afece19a2c0c4779838136ae53e792f78fce013e99d6234d6a648b1be937fac568804f398d70c815b1c7a1febc2c4b)) (k 5 7 4 4 12 0x42078248b8583c0db2d94e99c61f9659129ee2a1963d734123fac130961fcf4f20ce59a39822c4629f5ce63b5122ec2d7eaa9938a68783446b61fa96d2dda1152f4dc24b0eca86097e65417eacdfebcacb980372c1588c962013f27cf64998264645a5f592d72d1c43b46b5e708a7e8f23ef2dae580c52e340824cab318249bcd7c3))) (s 94 (k 5 9 4 5 18 0x2956f26e0d8f580efe86b966ecb6864db054b0744334512f4dd092372cd365d8193744bed450169b1ad6ce058f5dbb7046bd60fb7618267da1f3126097a4270b9f03a2f806d5a25a832039adcb21867112ff58c0c9357bb089858c7207cd64cf8bbeebf7129383009bbd678f75ab5c16b77fac19eb97987dd6c0c4b6ad968b2b2458f31cb77f561632094b582de2050676b8c2e6dde48c60c101f3593365acbe4f579f49bc3d2eeba936a92b468a43925cd1d73a12b4db25986ef2890ef3ba5e8003c9a71e57eba74a0583d96a57f45cd1d2ac9b8d53448b60fa0f5f911433f66ab4fbb825ebad3e7e35f995719e9c168952f13bf4a4d903392c26fb17689391b834ae17ae497aff4a1925ebfd12b9accb72c46c1f2733c9e136cee933dc925e43d60b70b906a2dcb94a2da2b3a0c0b94b7364b1e07b911785a8fd5d30b438273a526439ad6bb47bad370c629aae078726b4c917654a0e1cd111a2286a080b16bbcb2901198e6899c4d02f0aeb22cb34b93a2d36db6aae2610cf5358ba9b85db965c912b46e372553f101b5384970cf4e59779c0e4e8b45a9b63fe065baad711d11c845e574b68e6a9df794a3cf02969423616d9d256887458a6ce6952d288bd2d139c155a2e688975a1e25071d9c4d86eb49ce480b53bd1c8487270372dc6e6d6e6691e24d42724d326982cd205d4d25ce584d6e6837da814e0bb32e1a54bb9a338c6c25b959ba1a738263c169a5b96ce46f1604d76db733dc8e59161366b831cbb8d3190d63ea8f4dce4785913) (s 89 (k 5 9 3 5 19 0x42ab7440a468f792c5247ba89781e316b4a48226cb497cb2205a04345aed28f966753b56dcc8699f0c2ad5c1ef9866ae84ddc0811292f128ab3455b9031c9fa079faf9f05a74a7ac974a05de442b36af06c9ed43dd32ecc942bc4faa8f4649c9a15996b5f2ab39558239ac9992a25684b406e364cd138add42532da25c0f25de545e6f2b54cf950991364cd201518c8bccd1d49523ba8ea495f96b8d59d677292bad51f34c7a8c0bc2c3686dae759d1eff7ef32533ef7820f74e1571980238cf1c9712a14bd9b074670c328c863734c88f7982d91795191286e254f2618c4b8add169c04670e06e5f84846e7f4c069b40106c1b81dfbd899b90f7989562d781fd3c48e77e803867e321bc759a6312fe354876dce6220df422eac126d503c24a74b24ab4591735cbe49465b5e680c46e924a139481c4baa58f3e1ced43a13c29f144eacccf7291ef0a5344a9704f140f9782236e74953ed688612e8401c8dc63b47bb9f12ac81e12d6f3404641ea63ddf02a0381f2b8c898a7291466a3d188d5243c8d23e978c56464b5ebfd347237088be5f211e449f3d56a4a9f312e3ccacf23c0db35e968b7d283e5f18d05225e47a28b95469991644f968979ae54e7236a68931613079804a427ebb891ab332dcb) (s 129 (k 5 9 3 5 17 0x24de3f97960be212e934ce8322609b1b348b156ef2444f968990f1363d5eff500a8c6acdab193d47cb47a201f0a239aec7b27651261cdd21ddb8aa134499d33ca0d32e349b27a2253f3e14af4e4d79e937eb82c26d1eaa4b56f6993c8889b27e8b6c1e45cab4e3772db5434f8d1688b4ccf7c1ed9e0889c964311bea4343da6b9c9ea3c2d156ec2956b04cd7795bc69bc4ce01a12789567a893a2c2b136365a25e00736a75b359d364fd40b0a26896ad75cc9982536a01a72420ce57d5ae740dd2969d1d306bb259a6fc301d8c12e731b038ce37d22660e53accd6d1f0788d1343831e8fbfe8ef58f45d96b31506e05e660f11a244014d643a27036ef2e64f831139c38150cd28f6579e9513468bd091a217cf322d32179e7a98df76dd3a2ecba6b6effe4c1c957335aefb368814676f119e333a34dbfe9b90da2c06e3b2fd4193c8cc8c13e444b34699d68ddee8c919d3451bc9dc61ce153bb55ed06ed55cc7387a3a0d1719e4174a878b5787391cd6ace73eb6089401eb52865ad58d134b05b56b3f56bd95d9f649bc83a82f0b068992c14cf7ddd5195584fd2a44582d0c564b1be854f3efe14911b87da760b21e806763b4d03eed535b8e9691f6bd31cd62fd05021bf17da3699cd657dbe6770676341a8dcb) (k 5 9 4 5 15 0x84a64c48e88adf06b774231f49c6f098190d3323226a35d9acb1a143cca3263c0b51c6645154d22eacc1fed014cfdb45eb36a3789e57297e757f1f9f0742dbe258f06cf1abbadb2e574bc22ab9df2d52b1dd2e2e2db6f07bf5b53422cdccc8d4959c9375b257993ab3e0c351a37fbfecedbcfe0feb4f11ba7d8e8639e6e54652a3ce936702bedc2d6676ed54352cb6e9f6d883330b34eb772496a372f14d243ffcb1eedda9ba50b51b8b84db9a1089813464f33895131b3c10893dd6a802dd38340244106d168503346030dad64cc16c111793c940bc2ec7a61948ce49bee62dfb57bb00b8499f8744d540b1459ab375a472dba31cad986dd44ba10e9e8d1dceb0ce133cf07936dbe8b61b8eea1ba4869cd138700a5c251692ee4644f156acf34c372c46d778e2b7220e56872b461bc67db44f24ab51983d0ab56b42cf217a8220f349a7791702633d05d4723dc74ef45c2684d0ac9fa9de8984d4ae61f9e609a60548d59ba416c76a9ba679b1a9ced9aa509913a51cdd704d97427a5d1e3399b1a5c66fb781d42fa7d0d4bd1ba525a8dcbe9b49d2e86cadf156e976cd0865d10b695e9c6e77912c8be3494292d26d97b4856c7816b9c9a17a1372d478591683)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x201800080000000000000000000000, 0x20000000000000000000041049fe004000000000000000000000000) :=
  (s 130 (s 92 (k 5 9 4 5 17 0x1522fdfbc9be94dd3096ad09090dbe0cb52657db0050ab44e21694f06c2609e90a15ecf68ceee68174ccb2edce9d5f12edf6b0231c276bd8d56e17c8bedf6bd19db0d7ee600ba6e74426032e749316716fba4cecb7d6b3701a1323d93f509e4cd4725588d526b19681694ed59b9110bbed23a8c2c064586dd1a244a68b599e9ee13087a9567d3489c1701c0d068b53b9244ba091ba7ce94d66897c2a6e4a6345b89364dbd4f79a50e9a2d4180deb348d0b7467b85ae9b338f4344b8d117e3f535b6fdc7e0619439aef1a85b98093e19aa1036b37126ace541285cabee365a25d09e321957497015e941a53b2e86d66f6b7a9c012649426491210dd6203e2135678bdfa226ab556dd38025ed2fb5a9b04272b35aed4bdb963e689722fe6fd128c319de6489eb2180e2b8493f799e27988304d8a204f308b24c24f984d46b779cbb73e30caf7cce1da7986dd288889c5708ae564cccd0566aa7440a32bfe13d7831c87744bf0ecba57f7390dd6625d062b6aa1abc5aa73d5d0787024f99bb31c987ed4d9b8d4f0df681537422276fd30a0a68cee76fd094af6b92061f020ceec6436af17ea8f59e2a00b7a41a53c48310dde6247da810982d362d7860ef703e4799b9b1fb907e1bed086d5996f986f0a8e6b21bc7fbf7b90c5b67dee920dcb7a990ccbc0ec1f0ce26ce528432240c06ab40f20aff937e88fe6657d845748c76f33e1c240113c1926c841892806764d8d3037bc30b6d2d22f986cc498cd5a60c92826b51bea33b26cbb509e09a2261921ef5719cf467b537cb0e18467684c67a879ac8715b13) (s 146 (k 5 9 3 5 17 0x1b52b808386d95a62135a7af94cf4617345a848e385d057c2bdfe9de2f7e1a23628acebe1b99b56668b7cbb18117774d9cbbbed41c0d16890eb8688c86c642b066b37aed69d72ee1415c337fa6b8ac07190bc1935199ab3ddade179a7255b425e654db6a1fb884b29bed5d9e8464759b5716cc9ba0788a1b2d03c4257034cf82c1990d45a7cc9235f82e2b465ba100e76f336270cd725ddebd52b0a65ecbd72b15ddec86c5e9ce2619958af4657d8de3e9e44a41335a101992f5b9c713d83d6e1171c4f1f38af17a699ad080de53a37cf331143bbe8376db636ef7c412dddf41bc50d6db235d7ae0de2aef67cccf45a8471c16c4f52db6d4af624d2986506a58ba561940ab4c325740f9d4d7bdb6f1dea2b0ae101b234e4ac56e33add395db7fd7103df092e62dd2a5a866b4245665fabd7b775b670cc9249b29bcb9f2f2a1322f9529450542d97d8cf12db7c660b4ce8b68b666f5b8e15ce6559caca9c26ce5780b94a9a081b15d6db3ed941eb2dae38180fc639538e609cbcf0a9e2d141f0b437acb855d8aeb5293e42c5724cd6e38ca1e74ca9bed9ef340c31be0cf6bd02b7fe15974474d115a2c1dacdb3e85153371bd6435186a87f5719d6705bc0465425e8173597301fe686c2daeb3ae70a17807db83b81ba371bd675a2d526eb5dcfbcd25116a938ac6b) (k 5 9 3 5 19 0x69a0bbdce6926f6922d68d6b2649d69bbcc29b8ed69976dcb6a2fd332cbd0bbda05d4ae7447926f78e732d2f940e19039d6a9c1a33452e51ef43922cd99adc2f26ce6d9d6768ed34e995298668b7b80ed9b8d14126eca35bde39da6ef732ed9ccdece2752bfa66485e56d37cac6db771d8d1195e92338db17c8aeed3799a5e6cf860a47a03a739f23be67f9c4224ad148b2f24b3301e111381b3901a51ef052a7f90c9d68b6d7c6f401acd526ccfb36421ef0cded7163053ad2c8b8c81d285cd2beb5db2dc2912af535eab9c666a2bc19a62949c0d35423b0b980e5566db7e55eb8a3aed25dd498a5669f331af580d99b2911249982d224a76925c75a90b6973a5222e25739704a74e7320a9a2d9e17331a7dd76a164580febe1f2f2fd68a45022bb545b3c01a50b99131ac13bc135de46636dfff4151dd94db9adaae0b11abded7b5580e8b04eaefbc44a60d1277e66475cc16e0027620e8608274f07afc1bed5399a88919edfccf06b4e351948c18bf49bf1dda94e4b5cba32872b3cc46dbe91a1253c2ecf7a9ab4c9bb0cd56f8d56ef39980dc78ae735961f286193e056536405357898eef5440341916082f5ba65bcf79095ca680d07030549a44f503c66b46b458dbb4f52543bb5a0d33345b7eda7d8936dbf1c475beedb6936dbf7fac98640b3aeffa77db7e736df467838665b618353cd36db7de9e232140571964ef3e71ccd6c164b52b9193767922d7c62982b6e74de1943301c576a37995aa1049d94a6a32cab254db23a4cb72ae668d4f34a6cafdd66916aa8b7eba18cdb9bb588adb222ba2f66a6d5145d8d6696d13aad8ae476580cb9ab3))) (s 124 (k 5 9 3 5 15 0x14afecb1369a15c4894c986901d4d1da8b6f3f74fac76db344adee931cd483e7cb3415d0c00976a94b513d2823c3eba4f98551c4f954a604c6bb5bbed548046260a241da4b429b91ab4a7b99bf02d1566901aa8130b61af409bf5b2857720135db6dea6bd72dbf5d5769267de5b5e9d8d49801ac2689caba6c5262be4d2ef9783956b904dd6d9503d36608d0b1c857d3304e94ec7a7c0ab1ed5f61ab156a41d1e954bf2cd20f0b0274b3c52e83076404d6aba75248952bd0703406d5f9625a8fd2a72630db181e1058ef2cdd3f5e1865a10b2aeb3405ba0a55b6d62e39aad6bc009d4885b136da2762527cd43826ebe2b85de9c9e568ff4dd6e96bd34188ec7ad7e129342d9626b5f816846b354f64a4fcb12c96af9e0e7fc6cb14e04bcd11cd0f52e35f16a36ef6c8576a1c833908a1f4194d6c4fd2a774cb74262603a5c3da82b91f034e841b336cf828c7215ec70162fd20d89fbdc478150d12e5c0685394814a73bc50e6c46e778ab6d85772293c53a11ea04694c43aa99a0578a1160342bc53840d9ad46031acd349d3c5317a07cc0680d4a61580d2250a5c070b4784d00ae7ce332dd29c2628031ad46d929c0988b5caa9c0b7264c4c940735f8c06bb7ba84f985267eb80e54d66bba9f27993f629d0c6ba57cb514655db6ffa88d6b8491ed5dd586e4f0b69b3927da9ff334fd49ff673eec049a06ac949203659d5305ac40385a192d93570e9d4f0d577af0b613589643) (s 118 (k 5 9 4 5 19 0x4b4e928044251fb6d6bf1abcdaa0f986df24276643c71f2c94840f122d075b536956a4a11695292506b4195572197385b8b64430ae0b5894fea436aceb153c9786acdb9c2d2512c720159a930d59a8589f0331b608fa392d8e21e04f515c0fdbeaa7fc3e7a92bda57046915cbc4216d5a2d01a9173d4c8d6aec5c3e500a4acc8fc3ea17c5560534ae2b64a91adea22b5096696be694b51b6d35b6db7543fcbe59a3eed425b2b5ea5f16c4dc84ce948fec91ea36a9b8ccc09aed2211c4d4a76516a9637d2e715e5ba5d3436a0aee42a2daa5916acec682de666de60550eab69aac0258d474a54a0944f556a52c18c4c94956b156acb9fadb2e54a096d9e6814daaeb550a456bb406dd6478d6c340f535081955d89f2fb786f2930d95f17973590c94d9ba5c91dfc989d20b5fb8539ab9b62ca2872d4d768a6fc8eecc625ae6fbe67058b866d92e0d6431c9adde15891768ee238574a6e45668b5470302e92a7e1e75036e33ed427814fc3d9691d6b7daa7cf06b3ac49fb647de56a739ad168d675c38ac94841364afa4a979365b96ea2e92ccf0b84a17eda66027baa4cfa5766a58d769539055c3ed41690c0657d18fdd20b6661b69b81e0a8b9acb9e8d021b04fb54a429c3ae8f35a45ab31dae4066b1af3355ff8676a12407cc721515f402a68b05a35c39ac87eb8460091c1bf3335e29f1d98352eebd1a65979b2669268200b5c2a7809ace989913) (s 94 (k 5 8 3 5 13 0x99e25057d24c07b37224bf182cb6bb268c29644f130dc8f07a8de203e865344b99e694b7ac16b111c72a7957eac3810fae1a3daf3a51a6da5b7cb2711cfd626f8c8f05c2dfbc4b99e694b7acd48e9b5c78c244b9518e18be6b52c899b37583cd6c5fca63460c3e66b5c639f5a859374eb6225b80098ed35be79162094d9fd6b4dd24750b7e09a846bba75ad131e091354325a410f0212e5e61f24df65479e2303a0421c83e69582b101017e999e781146e9b532c86d5896c35abe8d14ffd3065f7876b6bf5b3147e592911e88b2f05a8449bcb820cf1fa9e19b35e013d4dad25a6581e6c6ac19ae2886a5933) (k 5 9 4 5 16 0x6b6ef814789c66d963fd984722c4fdcee4867795453b495eac6495ea44355f9a873bd2827566292489e6f86e3475a508714cd6f1e2713c968fdc89d818fd695e47c08af733589e435adeb5513c8eea2360eb45291a432ace9b99130489f144752a494ce8a992aa47a5704b5913a9a9427f290d42b352aa95c1295b08fd4891540c898178945b8973d8ee39b2d70cb5c58ed01de5340929c169344928a598dbaf89764cde8303e86f581385ac1af157ac8984a7a3ea137aba9f8de66dd6f5814730cf96acf95c2a48f3043dc297899bdaaebdcd71d3e3d190d66925065c4ced053c0ea474115ea17c73840bb660b90d4b2260beddb2879bf0296495a6660ba1e6bc015bd6c3432a04604abec24485a6449866ea2a098a8a99eeaf68c8785c2dddab12cd54f227a15cdf8576e3d70c9488395aff592c8566230c89157034af04b904b09abde0f5dc494bc3e46ecd83c51704b1014d26b56434a6934534444d5476b11133045e240a2b11a27b2639e4acc54955bb8d968f518584da3c48adfea3988ed287026f5c0d6e1864a1e1f2c36d57023385f855cdeba50bf0a335cfca2bf489f0370f0a828672be36abad566a443749be37190ceb3674ac4db6296b43569e5fd6cce1c2a1fe4ace46d77749f7e523d2bb629456937c9e88907cb4725a959736a0268b5c8bdc0f0cd576cc1de80b60b5b2d49a3588c3217a9564b8d59b345b5c8a64313d9205f068d2d0109dc7eb42d37ce391046cb5b6d7349ad5d838d051fcb4321bd70b34b459855662325a7dc08c5e6526f0d530dfcb21c5675933)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x800201000080000000000000000000000, 0x20000000000000000000041049fe804000000000000000000000000) :=
  (s 86 (s 94 (k 5 8 3 5 14 0x79a15cc49f3b5eb857ec8575ae2cc839a9484ca9e078726b91a69b3c8d22db8990e614cc4d2d13345fa4e66b8b32527cb136b7f2009aad90c5bcd760cd32e1815d94c7258cd0aef358b35e202e6a439ad4b366236033332c5f2d92d130745a54afae978b11bc50385e2477a63330273b5bb80d066c5a0d32f5d56d57e3c09e8c95ebd9c73a1fdc9b5439be2c06be649d9333026a4e36bb7acb737a918cf6cff65c8697366f4378b22f0b) (s 89 (k 5 8 3 4 13 0x456fecd2dc4c1591fa921a17a54d6cdd131c0be0605b7009c2cdc0f2261bf455cabab7321e161b5282b95668288591ecba2744f9c99c341904f410c07b9818bd111f3c42b8e6e92bd2be823e166cf1221512e0c95a6e55b5f8c576f21c8321bf369bc511785d6d0db24d5689733ad6ed0a7e3cc90502b7ffb0414036f2720f53a3b1b9b45f5b53da22cd980dc406db7d8bf55663ccc6c1f818de68505326725eabb70aa1a85dd4e6193d699bab3303ce66a5ffb69bd1c15673cc0688d9af4cc00f24b1ae86f525b88de242c4e4a6ced5598231f2aee29f30abac8733409cd63b558c359be648a3855fbac8694c2f76ab06fcce1665a93) (s 129 (k 5 8 3 5 14 0x7a7d225d82e9406d9ad15d91c086cf1c3c6949b6d6e572554bd1d2691f0b3a6e4f1fac3fb69d66dcabf5d0efb7b1e1e231cbc09d6d06c2b88f13729d26a0db15cd4ceb15e85f3c319b305a5577dc636e04567eb87b0d306ce066b499c96d923b2d20a4c084ce22648e7b5b243526d92660321a05cebdd50fd78fba8a23e16b5b29f705a231f677580da6f2112043b45468352f1b7c01cfbb29f78ad86a832038509c084b05f410d066ce6b) (k 5 9 4 5 16 0x1eb7070ade2643673390266cc3dbac8ea98ad52e6c92779024ad05b24cd9a8d66e25f6966cd657d31a93ce66b64f1dbb78b16b766dc6da05e4af2bdc870b4b6e3673761b7f188d665ed92c8133a5a1cfaf23bda7cd1ba82d520e0131054dce07791ef4b6487ddd8b5ae75ba3dd68d9de499ab379b25dd8dc3ad979649c2d6e67ddd98591759ce4df7931ccd3db1cfe8d88b4542b9537395957a6b36bba4dfad4b3674a1cecbbc5ea72fa18137536e43650af6b35bd73da15e56a89ac09ea6689988f06f141724e14ed1e79ce269b70266528d9630b45aae1dd59e13a526eab4289359c26fd21b81785af392e064a77e2ddeb38e16746cc0855bcd92e7dd44961369961e6c9e40d99ed49a43c2e76c774cd33b004c29916839dabdfea41141e956b410d26f1fa4eb97baad7db4568575a30dc306846ca824b81f2ea5a9c2d9a1537322c09f282c971cfbc1689e49e988d45b95e13d087f99385e25d7af94031380dfbe392598dd155d46a15f389bc5c4d1f4bd3e26e643a2c76baa354c0ea443d4ad4969b6483875f0c1476ad72b85da9d62340e7c23c95970a6459b315a37b37bdbf5fe66a46c96acef3346ccb22bab806bb35ae19ac8669cbfd86374357fca16430222d366dce1d8d9db21abc97e9453e6b5916a4eeb)))) (s 92 (s 130 (s 94 (k 5 8 3 5 13 0x7a80067a9b34b862b5b9c241915e0cce8dcbeb340cd36cde6b3349a936e366597a4dc63f28b6cc0d0e47b255248ba755c27e6a774a0f3d1badd00ad85a2f811f4e9b4b3de2d57ccf56128b45b61ca2ea939997a9bcd0d56638da2fb9ba724251b9a66e3e61fa6277a4e73748f1d9c57e32bed37a5b4597a176e74b467f6b7a9e5f0923e374ec6633541081c1945f02232e132712eaab5d09fadd07990d4e210afa8412e3cfc715973) (s 89 (k 5 8 3 5 14 0xa37534593fd56f68d0798502b8614a6a48c80d09daea4af7a9dae999e44beed4aea44264352b80521533321b6058434522a2e9beb4cd32a2c6a46670a075210ef9dad66e412ba934b826e9dcd3774ef319edd70bce3c7d41e657e4d12edd3ea00ccb3c85e5b4aa3203426dce96e332fa9b24bce135b6ebeae4db6642eb995fef2bccdd2b53b4e959ef3958d256ea7ebdae8b04f695614e9b600e941a6cce964ac7b6cdacb691fc69c0cc76b5281b549a6d42e4923c49956a942e2a67ad0af4a093f1a644b88da6213c2f93601ba5489992fce0b4063ce2b) (k 5 9 4 5 14 0x1934548ff2c17e8938530f8f34a68b47855a4d15b62b2ab249056417daee6033cdd2af33b2b737db75cf35798e131c46373b6dab306842da4745b47d2c155bc2c16aa4311b87526974942f3df332e542bd53b1f234cc78b73f4a1d688442bc90efb96d2a35c3955b6cb243319e558072a0da35843f6dfc1b7381a2fd1045a33b2dacc45fbd9467774eabc5480e57ac0469da4f267fd783f1de705049ae30ac1928da8b74febec81e488635f0eebb566fb9704314dad4aea4666434bb3eaa8559e71ea656cf58ecf3a5dd6659a4176b42f38559f42adbaa9c2614765d355826e3957143467775f0c8bf48d524693859f19e70785b45ae326edb7fa36e4014f2d4d61b330e9cbe0ad36cd9835baac18412ddb50499241bcda1314f976a60c2b51a33d6af0931893bce2e426a9bae57e00135e3b5e1367b5f7343cfc61b6c6f9e4b4a0ed1db6cf0635f0ef69f24bc65d98d2f6ed71e69c22d56d38dcaad9be75f2b324e1edbaaab3cedaab77acb2d5f830dab42aee376db1af9648631d865e6f233b1262a79b6f71b92bcfa131a050135f2d824a0f3f1c0e2b))) (k 5 9 3 5 15 0x56a4d8a6da631a74b50e15e7310c1f83730a6936cbb0449b1cf06b138219b349bb55936604cab3485723c822d5dbc57dfb5f3ba4585cf2b3191d16c1723ea47894d8b36621d1afc5634b586e1ee2ea9b9853acc5e6ddb3c7d5366ebfe7667000b9ae5225d76c0f2fc5ea8daafce6912e142e6e9622ee430cf166ccc604e16c173263d530cb6e8923fa16334188791559a5285cc09e16c4c172876e77824e46b1e3167923b2d02663c4e8a96efa447c2f76c179cc1717cd6aa05c8685e3569ba785fb4b332198deb6cbd32d23e1eac2ad1845c0d03a50868d11835b2de05791c083ccb9825588e9c160d795238126bbadb2658c17d1a6ccbcd58b8ae6bc6f3e3b6ab252397331b0d63d76f1013c2d89a937cdad861738bf162e39a446b170cd981029d6714c8f6a862c2804c6b05b5a5dc79c6d1ee3571b566e91aba24c2d7663b4d975c24b9f0c46c1f6912e5443186ce1026f5ce554996de0b3640ef3a236abac8f7905cf88dbe24cd8998e4b)) (s 95 (k 5 9 3 5 16 0x2170867b44f56aacf9743851ac5e3dcab3219b32bc36c51b7b4d4df191cdbc5fc314c1725d1520dbbd675ce40eb40ad3e3e52318971f71acb36b0780ae6431db39fa5a62a4c04284604c21ac3686d66643ecad386b3721a0e97cfc7927086b05a9b40e555dfe86ad8ccc8715bd78af51487ed40d23e8db6cb702fc305322b4d58f34445412bb90c066b07b0d66fc20bce6eba167cf0ad61ba6d3efe1462bd5eb843018d65cc069b735a601118106b1db2ab514034ebf4c13a2d59830547d971da5ced400578356a1b986f1b656980d82e070ac21ac08861cbad49b644192e4ef2a00650cf46ef732501401e356ed90daa4c1accd693fc4f2731ae56f11eb8235a17353bdb680d0b219a636a7761a55aeb997d60bd31ac3699028590d170077cb314980fbe706b04b305a510e2be182d77d2d1790da105debc561c6b6c81c87032cab397ef99b45e3c342cb3b459e1d178f3267aad54b3355b4599e432af17ebc2e3c580a966669fac6b25ed2b6dbe66209dadf2417a6e8c11ca6dba565456893ef8479e1a268b32c866916e91ea2e02b30197372e66d0d02b2489615e0e6ab795c702b207706cc132f521dc0b930d82359c5ad38da8b41cb01a0736720982a0736e09b752716db6d9aed83c0197db40f15c33edabb60b71a6c966e349bfb433d69c7e321b13) (s 89 (s 80 (k 5 8 3 5 15 0x365cf43dc6930fbe1037757ebc639f393ee2342c6985036a510878043cc174a50d42c090586d563906dd51a6630232d62f158f464ed82fe099c92ea867b49beab96c51ccf996db5c2d5de59e5f457e043e7b9965162348b4ac87a35e8f43f0b526437b399d31a333da3de40d39492519d24268f3760d372c06ca89b1bf10b8a6ef6542d0ba22423e89d0b27dd178a630dab43ce5255f94a17907ce998aad0d769b8f209f8eb26b04c86b2d8264b846e90a41d112ef598c09ee5949fb35ec6fc4260340766095885d173366ba2cb79afe16b01b04e998d77a845c18f1e6080d13a53c5166bc331a93b4d1f030b6543c9bbe299817b5ab351295d24c1f342c936b4cc79e372e76ed2938ae4b) (k 5 9 3 5 17 0x4e6d409246962c798a990538dab596db6fa5b9f66e749a3358942570c89a6c938f2b2dac400659a785e639459b3a4e91b1b6d174922d19b96aa07c2db6b658b954934d9e154918c79927bbc86af6454493cb1129f0d4608fd6b82ad09aa88ec9963cdcb4562e5524b5b4d36e434cf03c939614c152e94e592e36c6d4a7034cb2af0ba1bb9462170352aef92fd26c521576b3e2196e161a230cb6e39603951e2de62c7addc424d94b966301f28f3b6e160465956034d26931893a9a6c5acd269829c7189c3369aaac4f6494e70bb01886cc4998ed58be81495e9c019e6ebd566f07b64afb200e48799a4d399fae669667796265b6f2db679c8fa67986703126e582db7fdb114a6c46da044aee901c9614e32d354865b8d71c6dbad6bf190e66b17dc9563b56f527a95a92cd2048185b4d011356f527a9848336f5ae4bf1f2a97e52ae4b94c3134cc6d362d6db4c6690a60b6dbedc52616b4d320897319a429de4db957549ad7e321f16e352bfa89773f092bbcd73c0634c92271fecb733dcf9c8a5cf966234a614cf6d8fe29b247c01e71344b99e9b62b72db698fd6d274b2126cb2df6f426a43608cab35bbe8f3dacced6934791437f0178f2eb65b55c76d0e66c169465956b5d2519e66c90bce429b2d7a25c3cc8fa0c1e6df1b5d83c965d6b5e3a903a501767228b806306d4f9830b6ad3150094f1c5725ab3)) (k 5 8 4 5 14 0x44d6c9162af5b6dbad5606db4537579bb3c47aac0ec99ad19faaa9079851b6a9206c1dcb7a7a9b3c47b8d2a81d9314d298074385adebbcb9eaaf4ecf38d22dea2b18edd7edbdd0dbe2b9775aab66df253a64b72d55e68500e9524e5de6db30e6d8afe996d30dbd381f8c86c35cf36290f6ddee1cf524b36cede02ea1991ff973f32808a59c3207994033db2fdb619c57074484d866db6e9bd6f4d598edf592c4290d680f58ac17afd26cbaf06a97c22ac590268b4c66c52dea5db699cabf580b7c5f25c0d40f78ad36f759d7e3e2f126e7dc0617a4d682c9015d9b9645b8d33078724f9489f7be093c0988db5a2792c4680f04938e0e022dcbbaed3f7ef7620cd92b009c9e49d924ae0f4a4d26bb2983c09a8a94f040cf2ec22dcb8ac6b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x201000080000000000000000000000, 0x20000000000000000000049049fe804000000000000000000000000) :=
  (s 95 (s 140 (s 130 (k 5 9 4 5 16 0x58f5e980cf555ad57c3ed1cdfeec74a8dfb574cb3b44bb119acaa971379fd0b2a795f7c78332e54cf36782bc02d745e24943e335e79e0beed3db9588cd54949ae7cfba5c7cd69b3ca2adb698d30df9f543f0d6134cf52dc60c92814e57dc074f7803e1a2e3754f821675b5b6d6ecf355bf2cb9da978259469dedf1a70399e6cbd2d91d96a9b4c8d01e02a618b39270d54048d02c10619c654b4ad142893ac5a8662cc1d3e82986f590cc1403852c39f9715aa8cd04ebc13e1ad46d82e0a556dce8c361bf8ba633609f0d69071952c3c8d2ac66db3564052db9d3c6400715c0f46ad21d5703572a09b35e695571edfb27e261cd96fffe4f6e8cc382d1bfc527968304e657ff3dab58d6134db8cd42db27dedfe43f1f534468336aa2f11e33c8577db01c67e680cebb2f105a47ccaf3e19ed1bf1f181d6b81b8de4987d2e86f5c2d2a8cd613cf73548f70ce06adfe332cab25f3eaad32c91c5915e7a5e3992d316d9a4b287b64c8866cf19a51a1d92d3f26695ae693a6a7c516647b01973) (k 5 9 4 5 15 0xbb4368034fad313c20973ba0cd27cf8e456a5e304f19b315af79704f84136479f8a7de0baad42f1bc90f6bde2c82fe33da87c8c47291392d16784433662582ad07709af7ce7cbf4c3077a0e714dac72877bd769335ac4b0268aadf2c099205cd9e7873b4a3e58b3b4e10ede1aa6cb9330bd35ba407386fe5c568e27b4977e40715a8313e17e350e4c0ef67d439300b026c3552ab5420e2aea406d7188d133ee6cb219b37acebc6181b7c60707c6d64915be32609788e7cb82118a8ed2a4d5b4367091e13ae8f87cbc2d1423a44152fcb35818161b556a919c409797c36af4380820ae1873badf267b49b316f291af5bb0b31b672ca1ebcc1eba579c1382e1aa57b92d5ef04e061ce16f9fa95ef0382e05c56aa69aabe0f50f02713b6ec3721611ac85fe58cdf2a2e860592df2012843c084cd736fda2fca0bda59903c8cb6afd2f2d0b1c81e43e02ccb9a93)) (s 137 (s 130 (k 5 8 3 4 15 0x54d14db745caf87b374b115358bad6cb52fe1840065ae70b09ac5ccf5ab39b3b5b40b88cea6d1e63d36355c3fd29447baacafb74540ac736decf645cdf257d0aee954b9e299f07b130dac4d6609958a66b5efe107e158c46cb40ba523f81ca9c3314b378601cafef7932cebb4c6d35eb8a81cb9db315b24afc64345949f701c6d8dbacd3945a24166d77ba59bf5e0ef6fd7c51bd80ca984db3ed06d3aefbb07e511f72f7a7434c197d6a9a649328a84301e8d23d5deeb46d77927d783e54203839baff1d6237af1f104a5b4dece95c7a5318832019731acd32a630533e131d16b98daccc1407d640d9c3060be0b1c436cf14e18e6cf7fdfe663d27adf6f8a48b6b391fee8f5e1949864e7e332d56eb7c0f5c52cde478cc6c4d4b) (k 5 9 3 5 16 0x2315c87b7c33e6589a565600bc2da6b05dbab99be6b43912d898164cd17beafaf5ecf64c344ec4a57dda3e010c59f2933c26279344ec34422f96c4d33e443b5f3c8317267858d9e39bbee5ef2ff54cc16c93b1bd62591f7cf16ec464bd6759b36dadb4599330a725dd17ae72c4db68b702e510f5c0e582313f1f1688b2168105860998ed1601757b4d26e22c7297afbb5efe2c0e19165df002b6a367d9a531d281785896f9b07dd393350a738c3ac095cd126064c0b2ab9c8158cb9e65ef16010edb1dd63594d844b30c9f481fc0958f15eb9b3627536ce8702e6cbad4b1ce957d49af4e32d5ebfd57d15573192db2eefb654de284b639edf889305d9b8ed3ef75c166cd1ab79812626f4eefb63a2be5763dcbe4ce23f9be55681c4b417305a83badca96357cc59a377d72cf81d2ca1f77bd703737dcb998f0b65b2b459d9016435263b5d2d7cb189b6d52e8b1c627e913c6d051199ed7374cebf1a751dcaf5278f8be501823b927ce04d4b8ed751da1db5ccb38cf8f66e9f4b8b81ba77a6233ac6b65d3bae3313bcd405587b29389ba795b2ddebe338679a7e5e3cb9d4cab95bc7f66c73c527e5bed0bdb6e1655e951bc5cad1bd9988ceb94d4dc245176e167ca1dd76cf0a830ae53a4bb50f636ad66d1c99f2db1e89581312ed3e925f89c06b52d60352f6929a67b139d79965b63b25bc72950cf065b1386d9134b94b54c2b04f9ed417ee70ab7d495e3cb96ce5354dabd58af2b6cfcad2b1cba8de1563c2c4b21953)) (k 5 7 3 5 13 0x1368fc264e1456592a1213e1e045501be0eb7535ea62bdbafc84b36741eb949a6d027c0c96fa6b9810a6e56b3d0819b1ef52609571c1dc9b32630f386d3381d48a5c0d03a906b2cc108deb0ca033ad01e07292be76ad714c07af180e2b72f54cf1de8a25953))) (s 101 (s 140 (s 130 (k 5 9 3 5 16 0xecd25f32cd2bed5d7e18ad6e6b5cb54a2824d5a41b6d3a795dde4a6c1d3abeb925b83b79b219ccd99bb5dc6bcd9ed472b674de556158ed052acb163d32561a0b9571b3b755bcc6be1831dd280aa59540eeb91b0cc0140eeaaa40352958282b0db6709de6358732c8cfc26c700051a9d97c38da37825ebbf3d4dcd4ad861fec71b4f2a4f66002965c0e2b29b7ff1bf95ebd6f46b06b741613c9bcaf4c6adf7c331b81a01e766dcfd848fd982daa14d706b0a01d96cb9c3ce1c2b1a0ef437acb6805ae565bacb6e071cb355bac000490ccf2877104e3dcde1a515b93f8795ae66ede23054aeb400480bca4db25efd70cc36f1dc8b47b4472cef36f35ce8ad009668c335255b49b8fa9715e2ec2b2dbf9c1cfc4529c958dc1a20371831df103f30582352bad9646852535258dc1c5635916d9def27dadae25379bc78a2ae53eb4b6cb0db63e1b2d9e451580e522cc2f8b6311973) (k 5 9 3 5 17 0x286ad49e9b658a4f5616a9789bc404c398965489e4f6f97024b12fc894eda3c461cef293458232a550ee89016745f03667905b258cab69928791030ee04eeb1da9462cedc21acdeb9804bb57da52e1cf8e936f385a4dc3c6d8dad4c49ed073151a1b1481b73957bf099e158fcbbc99cf295e11a01726496635b8a4c39c0c5695715caea6871e141cf961235852085515c2d550aee9c4af13739db79daa61493ca8399b364c9ec93bd4bc97177952437520acb29413c938c56a1f04d4bf351bc3112b25c564cc8b31be46deb6f908d92676e68928af717d9f924f31d8eeba94b60948d5a094961368fc046459332da4b47995e2099736894e6c5262ccb9ba5686dc993912ff21c61296481da9ed0cd51e782b8febba36609267259649456dd6c56d57c0c623579041de8604c6fb15b7a88766d56d464ed6a30b15bf573f29a37ed64cc46090ee0993cc11f5942b864f55873c2e1a3ea88ac9196ea417d57118d81b32adeb)) (s 146 (s 124 (k 5 8 2 4 15 0x16b6b977a12ed23dc929d282dae6c7c2dd5366233af668ede3ba6b9af385ac592f6bb92703fc7de6e04655dac81772111574b6d925c125c213e66285715634459a53e5f532f7bfab16bc92f1628b97b6598e771331504a6f93ccb7066778a1cd94d53c0d3e0511789b42d498d769bdb5c3e637f2e77711437c97790aee5ab64bdfb65b822db645b66c694edbb552b64945a9ecfa34d5c32e5916c360a725bfe1881661960a1c96f11633afc64a44d5d6bd58b61aa95c2d29b2ccf847d0c86e56d0bcc2c4b) (k 5 9 3 5 18 0xb4fae2760b33d064ad6c1eb4cba6a8e9aa4701b7b915d81d484b102ac43dcab95f3b9ee8eb355552ef202bbe812dc097338227ad603448f9b2f188f40f1c12cebba7ae944f1015eb7a478f764880a663ade86d20fad1c6636eb3ac182ccd9a664f49adb62fb3b0d76c9e20c63ce944f83853a56dabce259e2825ad61912138d6fb6cf35751d9b19d64cf542b9b77561bf4e3d36906fa40c063464b7bd6a4ee7b07f28becfec8f307a88d783d12d4ac66b4694a29bd74b15e4f34d8fc4eddcab11bcaddcb9a4d5bf8f2e3d6db64af22db81b304b446b521db0598f0bb6ea2d04a7b92af5247bd186f2f21ba7932546697342eb47403d9f666817ba97342feaf475e56e374db12b9300e6cc53a0e8afb1e99c53edec623c2dd2145c2601c0689703a53a542e3c2ae071340e7425f4337f5a0c56f90eedb6c6f63a9b65bd75371b81e488b3666b4c364a071ee84e392b022d368f703c560b6f343e982845ab7dc519e7adc6a3692dcf638cd97596d6c8af50946df31e7e35c2d775dd8dcb67f20db8b660374ad1d7b2a1aa99efbf112b14c9703f1e2dde44f40c5258d20cbb5e8b691fe5bed5a0510975fd30c986f2b0daf90399f49eb152e785ce40f254bddc7325381a250becd156e177061566a94c79b8c868f2a9ef352bd29e90198cd4af0025c7965b2de611715a9779a1bddd336335a661403e3d2de6062b60470cb992d9c0e09718ad82e6458367c572db245344291254846f31200cc629060a6b96cc86f0f1ba20b6a91c9fd7637af668f7e66f7f08a17a925391aa4e2b1adcb)) (k 5 9 3 5 18 0x6916184ae55c5513bfc62b544015bd68a57325501c96a52b80b2615f94ae00d6ad19672101f8de68578bb22fd204d1be925f98ec6b9372eeb15c2d9b25dad03b6d4a6e5ad1736da270dabb4078a55c32459d6a4ed7b275957aca932ae7204e069df272ae0a55f0aeb39a4c22e4b61a1443e08a5e5781572a623acd681335a55cb925f8f8bb2ebd3d649f5ca99cabc50099cd7ac51db47ea57370eaf4e978b2ae23623ac01aaed1581f2e7396973e2feb2ae534abbd3338809c960a0b6dc18f58abad8ecb4b87d37f32cee58ef245a2a524bd406c514e06957ba4a186d998a92fd6af3c72a62a67f05726f5d2a4d01a50b9a3a467f5a0cd1d69c9917f5b972b852922a1fad1d2b08b69d2501046cb706217a30b39953acd37a2a4916f35d81b4ca99d8cb9a931aef219026db5ebfd71d26e4d82797bfdc7b1d917305d324fce2372f33a0c98f5c21359bdd3e3cad82645b970b9e341b78ee7b10b0b9e2b708b526a5d291e537cf10542dcdbdd6db45bd29332e6f34a6b535a1db437acc28d604b7ead3acbf5e133190d2a29a04c44357da2c4e53409e94b329ae9318ede21ae4ba1964ea2bd1d54418d2b2a71344fc40466157b39add10402e435bb86d7a68c4663c2c4b))) (k 5 9 5 5 16 0xa92dc6f819c1163dd6ac6e5cc72f5c9f0b466971abd78f61f96c9e0c5d6486bb7cf6ef246362609c0fe2c58cd8bd9c96da5abb1f59e2e4b22e56c9f889f7c7045b291eeb4489e64c4da6973167891f496268c60ac6e6c9b3a1e432b5e3c566f59b364c500acec5d5596df61ce5ff78941ecaa9b130226373c50ed78d65e4c158a416f5813c5ef36e57b272f022a09ac5b13c2ef377aeda1ab9916ef4d76d0be665da6ca82b1b9e0d12dab5db4158c43cf73d97ac6b85b2b1ea6dd8989e177983cd6572f29accfcab9a021eabcdc055c95d7e94649173f9a5dc7ba471286624c3a624d269771e784c4cc6a4d72ccb1e99eacc16e2fe48860a67fd78579bca13d4d9079f66f2accd315febc1820eb3921af8649dfae61b2f32366936dfbf0e14db691cabf2d73c2f9f35afa165aaa328e0ad5d8c5fa49af35565e33571926eb74c920f08c63c7ac26d66b3fe359a96b359ec2b25ed9f4e9df333cb6d8dc1950f093e02a97176c3636db32167b41b0dbaf8629ecfd6c423529fa706cb4abd2c8b3da17aa853c69368fe084d574fa2c26162c2b37a2d2d09c285645ea6f223f0afe352564d4ab522509f78b79f1a902bcc9d04760f447eaac504f4bbcf0d09d8cf68014fadea7b5bb6c655a327347f092e53d5f2fc2cc65cc86897424ed2e0f3a52bfc9307436aa9314bbdd9e86d9767d29b61e9d8dbbed8c888f7a379bf8ce9d2d307f17332fb3444b696d1765b7324e9a419c8650665f29c2ee9a24795582d93f8f192bef7fdc27979a6c65ccc6c4dcb)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 134 (s 95 (s 118 u0 u1) (s 130 u2 (s 90 u3 u4))) (s 119 (s 136 u5 (s 106 u6 (s 142 u7 u8))) (s 122 (s 89 u9 (s 139 u10 (s 124 u11 u12))) (s 128 (s 94 u13 u14) (s 98 u15 (s 107 u16 (s 131 u17 u18)))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
