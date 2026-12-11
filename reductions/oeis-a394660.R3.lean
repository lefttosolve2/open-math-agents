import OMAStatements.S_oeis_a394660

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-!
# Reduction R3 of A394660: finite range certified by a kernel-checked bitset sieve

Every prime 3 <= p < 101187584 has a prime q < p with p - q = 2^a 3^b (proved below), so only the
primes p >= 101187584 remain; they are split by p mod 6 into H1 (p = 1 mod 6) and H2 (p = 5 mod 6).

Method. The range is cut into overlapping blocks [B, B + L). For each block the kernel
(decide +kernel, GMP-accelerated Nat bit operations, no native code) computes
* C = OR over sieving primes l of the multiples of l in the block starting at max(B, l^2);
* P = complement of C inside the block, i.e. the primes of the block;
* W = OR over all 3-smooth s <= smax of P <<< s;
and checks (P &&& ~W) >>> smax = 0. The lemmas rep_bits ... run_sound prove from the bit
semantics that then every prime p in [B + smax, B + L) has a 3-smooth s <= smax with p - s
prime. The checking functions are lambda terms (Nat.iterate, List.foldl) passed to the lemmas
with their defining equations, so no auxiliary definitions are declared. The sieving list is
stated once (in cert) and checked there to contain a divisor of every m in [2, 10059].
Blocks overlap by smax = 262144 (below 10^8 the least 3-smooth witness is at most 248832).
Elab.async is off so the per-block kernel checks run sequentially on one thread (memory reuse).
-/

namespace OMA.R_oeis_a394660_R3

/-- The conjecture for primes p >= 101187584 with p % 6 = 1. -/
private theorem rep_bits (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w)) (l : ℕ) (_hl : 0 < l) :
    ∀ k j x, (∀ i, x.testBit i = true ↔ i % l = 0 ∧ i < l * 2^j) →
      ∀ i, (rep k (l * 2^j) x).testBit i = true ↔ i % l = 0 ∧ i < l * 2^(j+k) := by
  intro k
  induction k with
  | zero => intro j x hx i; simpa [hr0] using hx i
  | succ k ih =>
    intro j x hx i
    rw [hrs, show 2 * (l * 2^j) = l * 2^(j+1) by ring]
    rw [ih (j+1) (x ||| x <<< (l*2^j)) ?_ i, show j + 1 + k = j + (k+1) by ring]
    intro i
    have e : l * 2^(j+1) = 2 * (l*2^j) := by ring
    have hmod : (l * 2^j) % l = 0 := Nat.mul_mod_right l _
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_iff, hx, hx]
    generalize l * 2^j = t at hmod ⊢
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : i = (i - t) + t := by omega
        rw [this, Nat.add_mod, h1, hmod]; simp
    · rintro ⟨h1, h2⟩
      by_cases h : i < t
      · left; exact ⟨h1, h⟩
      · right
        refine ⟨by omega, Nat.sub_mod_eq_zero_of_mod_eq (by rw [h1, hmod]), by omega⟩

private theorem rep_bits1 (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w)) (l : ℕ) (hl : 0 < l)
    (k i : ℕ) : (rep k l 1).testBit i = true ↔ i % l = 0 ∧ i < l * 2^k := by
  have := rep_bits rep hr0 hrs l hl k 0 1 ?_ i
  · simpa using this
  · intro i
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; simp [hl]
    · rintro ⟨h1, h2⟩
      simp only [pow_zero, mul_one] at h2
      rwa [Nat.mod_eq_of_lt h2] at h1

private theorem off_dvd (l B : ℕ) (hl : 0 < l) : l ∣ B + (l - B % l) % l := by
  have hB := Nat.div_add_mod B l
  have hr := Nat.mod_lt B hl
  by_cases h0 : B % l = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact Nat.dvd_of_mod_eq_zero h0
  · rw [Nat.mod_eq_of_lt (by omega : l - B % l < l)]
    have : B + (l - B % l) = l * (B / l) + l := by omega
    rw [this]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) dvd_rfl

private theorem off_le (l B i : ℕ) (hl : 0 < l) (h : l ∣ B + i) :
    (l - B % l) % l ≤ i ∧ l ∣ i - (l - B % l) % l := by
  have hB := Nat.div_add_mod B l
  have hi := Nat.div_add_mod i l
  have hr := Nat.mod_lt B hl
  have hu := Nat.mod_lt i hl
  have hd : l ∣ B % l + i % l := by
    have e : B + i = l * (B / l + i / l) + (B % l + i % l) := by rw [Nat.mul_add]; omega
    rw [e] at h
    exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).mp h
  obtain ⟨c, hc⟩ := hd
  have hi' : l ∣ i - i % l := by
    rw [show i - i % l = l * (i / l) by omega]; exact Nat.dvd_mul_right _ _
  rcases c with _ | _ | c
  · have h1 : B % l = 0 := by omega
    have h2 : i % l = 0 := by omega
    rw [h1, Nat.sub_zero, Nat.mod_self]
    simpa [h2] using hi'
  · have h1 : 0 < B % l := by
      rcases Nat.eq_zero_or_pos (B % l) with h | h
      · omega
      · exact h
    rw [Nat.mod_eq_of_lt (by omega : l - B % l < l)]
    have : l - B % l = i % l := by omega
    rw [this]
    exact ⟨Nat.mod_le _ _, hi'⟩
  · nlinarith

private theorem mask_bits (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w)) (l B L i : ℕ) (hl : 0 < l)
    (hi : i < L) :
    (rep (Nat.log2 (L / l) + 1) l 1 <<<
      (if B ≤ l * l then l * l - B else (l - B % l) % l)).testBit i = true ↔
      (l ∣ B + i ∧ l * l ≤ B + i) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, rep_bits1 rep hr0 hrs l hl]
  have hlog : L / l < 2 ^ (Nat.log2 (L / l) + 1) := Nat.lt_log2_self
  have hL : L < l * (L / l + 1) := Nat.lt_mul_div_succ L hl
  have hbig : L ≤ l * 2 ^ (Nat.log2 (L / l) + 1) :=
    hL.le.trans (Nat.mul_le_mul_left _ hlog)
  split_ifs with hB
  · constructor
    · rintro ⟨h1, h2, _⟩
      refine ⟨?_, by omega⟩
      have e : B + i = l * l + (i - (l * l - B)) := by omega
      rw [e]
      exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero h2)
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_, by omega⟩
      have e : i - (l * l - B) = (B + i) - l * l := by omega
      rw [e]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h1 (Nat.dvd_mul_right _ _))
  · constructor
    · rintro ⟨h1, h2, _⟩
      refine ⟨?_, by omega⟩
      have e : B + i = (B + (l - B % l) % l) + (i - (l - B % l) % l) := by omega
      rw [e]
      exact Nat.dvd_add (off_dvd l B hl) (Nat.dvd_of_mod_eq_zero h2)
    · rintro ⟨h1, h2⟩
      obtain ⟨o1, o2⟩ := off_le l B i hl h1
      exact ⟨o1, Nat.mod_eq_zero_of_dvd o2, by omega⟩

private theorem comp_bits (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (B L i : ℕ) (hi : i < L) :
    ∀ ps : List ℕ, (∀ l ∈ ps, 0 < l) → ∀ acc, (comp B L ps acc).testBit i = true ↔
      (acc.testBit i = true ∨ ∃ l ∈ ps, l ∣ B + i ∧ l * l ≤ B + i) := by
  intro ps
  induction ps with
  | nil => intro _ acc; simp [hc0]
  | cons l r ih =>
    intro hpos acc
    have hl : 0 < l := hpos l (by simp)
    rw [hcs, ih (fun x hx => hpos x (by simp [hx]))]
    by_cases hBL : B + L ≤ l * l
    · rw [if_pos hBL]
      constructor
      · rintro (h | ⟨x, hx, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, by simp [hx], h⟩
      · rintro (h | ⟨x, hx, h⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact Or.inr ⟨x, hx, h⟩
    · rw [if_neg hBL, Nat.testBit_or, Bool.or_eq_true, mask_bits rep hr0 hrs l B L i hl hi]
      constructor
      · rintro ((h | h) | ⟨x, hx, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨l, by simp, h⟩
        · exact Or.inr ⟨x, by simp [hx], h⟩
      · rintro (h | ⟨x, hx, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨x, hx, h⟩

private theorem wit_bits (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s)) (P i : ℕ) :
    ∀ S : List ℕ, ∀ acc, (wit P S acc).testBit i = true ↔
      (acc.testBit i = true ∨ ∃ s ∈ S, s ≤ i ∧ P.testBit (i - s) = true) := by
  intro S
  induction S with
  | nil => intro acc; simp [hw0]
  | cons s r ih =>
    intro acc
    rw [hws, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨x, hx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl rfl, h1, h2⟩
      · exact Or.inr ⟨x, Or.inr hx, h⟩
    · rintro (h | ⟨x, rfl | hx, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨x, hx, h⟩

private theorem rough_prime (ps : List ℕ) (X : ℕ) (hps : ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m)
    (n : ℕ) (hn : 2 ≤ n) (hX : n < (X+1)^2) (h : ¬ ∃ l ∈ ps, l ∣ n ∧ l * l ≤ n) : n.Prime := by
  by_contra hnp
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  have hqX : n.minFac ≤ X := by
    by_contra hc
    have : (X+1)^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨l, hl, hlq⟩ := hps _ hq.two_le hqX
  have hle : l ≤ n.minFac := Nat.le_of_dvd hq.pos hlq
  exact h ⟨l, hl, hlq.trans (Nat.minFac_dvd n), by nlinarith⟩

private theorem prime_unmarked (ps : List ℕ) (hpos : ∀ l ∈ ps, 2 ≤ l) (p : ℕ) (hp : p.Prime) :
    ¬ ∃ l ∈ ps, l ∣ p ∧ l * l ≤ p := by
  rintro ⟨l, hl, hd, hle⟩
  have h2 := hpos l hl
  rcases hp.eq_one_or_self_of_dvd l hd with h | h
  · omega
  · subst h; nlinarith

private theorem P_bits (C L P j : ℕ) (hP : P = (C &&& (2^L-1)) ^^^ (2^L-1)) :
    P.testBit j = true ↔ j < L ∧ C.testBit j = false := by
  subst hP
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < L <;> cases C.testBit j <;> simp [hj]

private theorem block_sound (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s))
    (ps S : List ℕ) (X : ℕ) (hps : ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m)
    (hpos : ∀ l ∈ ps, 2 ≤ l) (B L smax P : ℕ)
    (hP : P = (comp B L ps 0 &&& (2^L-1)) ^^^ (2^L-1))
    (hb : Nat.beq ((P &&& (wit P S 0 ^^^ (2^L-1))) >>> smax) 0 = true)
    (hB : 2 ≤ B) (hX : B + L ≤ (X+1)^2) (i : ℕ) (hi1 : smax ≤ i) (hi2 : i < L)
    (hp : (B + i).Prime) : ∃ s ∈ S, s ≤ i ∧ (B + i - s).Prime := by
  have hpos' : ∀ l ∈ ps, 0 < l := fun l hl => by have := hpos l hl; omega
  have hC : ∀ j, j < L → ((comp B L ps 0).testBit j = true ↔
      ∃ l ∈ ps, l ∣ B + j ∧ l * l ≤ B + j) := by
    intro j hj
    rw [comp_bits rep hr0 hrs comp hc0 hcs B L j hj ps hpos' 0, Nat.zero_testBit]
    simp
  have hCi : (comp B L ps 0).testBit i = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact prime_unmarked ps hpos _ hp ((hC i hi2).mp h)
  have hPi : P.testBit i = true := (P_bits _ L P i hP).mpr ⟨hi2, hCi⟩
  have hb' := Nat.eq_of_beq_eq_true hb
  have h1 : ((P &&& (wit P S 0 ^^^ (2^L-1))) >>> smax).testBit (i - smax) = false := by
    rw [hb', Nat.zero_testBit]
  rw [Nat.testBit_shiftRight, show smax + (i - smax) = i by omega, Nat.testBit_and,
    Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hPi] at h1
  have hW : (wit P S 0).testBit i = true := by
    revert h1; cases (wit P S 0).testBit i <;> simp [hi2]
  rw [wit_bits wit hw0 hws P i S 0, Nat.zero_testBit] at hW
  obtain ⟨s, hs, hsi, hPs⟩ := hW.resolve_left (by simp)
  obtain ⟨hj, hCj⟩ := (P_bits _ L P _ hP).mp hPs
  refine ⟨s, hs, hsi, ?_⟩
  rw [show B + i - s = B + (i - s) by omega]
  apply rough_prime ps X hps _ (by omega) (by omega)
  intro h
  rw [← hC _ hj] at h
  rw [h] at hCj
  exact absurd hCj (by simp)

private theorem run_sound (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s))
    (ps S : List ℕ) (X : ℕ) (hps : ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m)
    (hpos : ∀ l ∈ ps, 2 ≤ l) (hS : ∀ s ∈ S, ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)
    (L smax : ℕ) (hsL : smax < L) (k B : ℕ)
    (h : ∀ j, j < k → Nat.beq ((((comp (B + j * (L - smax)) L ps 0 &&& (2^L-1)) ^^^ (2^L-1)) &&&
        (wit ((comp (B + j * (L - smax)) L ps 0 &&& (2^L-1)) ^^^ (2^L-1)) S 0 ^^^ (2^L-1)))
          >>> smax) 0 = true)
    (hB : 2 ≤ B) (hX : B + k * (L - smax) + smax ≤ (X+1)^2)
    (p : ℕ) (hp : p.Prime) (h1 : B + smax ≤ p) (h2 : p < B + smax + k * (L - smax)) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2 ^ a * 3 ^ b := by
  have hD : 0 < L - smax := by omega
  set D := L - smax with hDdef
  set j := (p - (B + smax)) / D with hjdef
  have hj1 : j * D ≤ p - (B + smax) := Nat.div_mul_le_self _ _
  have hj2 : p - (B + smax) < j * D + D := Nat.lt_div_mul_add hD
  have hjk : j < k := by
    rw [hjdef, Nat.div_lt_iff_lt_mul hD]; omega
  have hjk' : (j + 1) * D ≤ k * D := Nat.mul_le_mul_right _ hjk
  rw [Nat.succ_mul] at hjk'
  obtain ⟨s, hs, hsi, hq⟩ := block_sound rep hr0 hrs comp hc0 hcs wit hw0 hws ps S X hps
    hpos (B + j * D) L smax _ rfl (h j hjk) (by omega) (by omega) (p - (B + j * D))
    (by omega) (by omega) (by rw [show B + j * D + (p - (B + j * D)) = p by omega]; exact hp)
  obtain ⟨a, b, rfl⟩ := hS s hs
  have hpos2 : 0 < 2 ^ a * 3 ^ b := by positivity
  exact ⟨B + j * D + (p - (B + j * D)) - 2 ^ a * 3 ^ b, hq, by omega, a, b, by omega⟩

private theorem hps_of_check (rep : ℕ → ℕ → ℕ → ℕ) (hr0 : ∀ w x, rep 0 w x = x)
    (hrs : ∀ k w x, rep (k+1) w x = rep k (2*w) (x ||| x <<< w))
    (comp : ℕ → ℕ → List ℕ → ℕ → ℕ) (hc0 : ∀ B L acc, comp B L [] acc = acc)
    (hcs : ∀ B L l r acc, comp B L (l :: r) acc = comp B L r
      (if B + L ≤ l * l then acc else acc ||| (rep (Nat.log2 (L / l) + 1) l 1 <<<
        (if B ≤ l * l then l * l - B else (l - B % l) % l))))
    (wit : ℕ → List ℕ → ℕ → ℕ) (hw0 : ∀ P acc, wit P [] acc = acc)
    (hws : ∀ P s r acc, wit P (s :: r) acc = wit P r (acc ||| P <<< s))
    (ps : List ℕ) (hpos : ∀ l ∈ ps, 2 ≤ l) (X : ℕ)
    (h : Nat.beq ((comp 0 (X+1) ps 0 ||| wit 1 ps 0 ||| 3) &&& (2^(X+1)-1)) (2^(X+1)-1) = true) :
    ∀ m, 2 ≤ m → m ≤ X → ∃ l ∈ ps, l ∣ m := by
  have hpos' : ∀ l ∈ ps, 0 < l := fun l hl => by have := hpos l hl; omega
  intro m hm2 hmX
  have h' := congrArg (fun x => x.testBit m) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one] at h'
  have h3 : (3 : ℕ).testBit m = false := Nat.testBit_eq_false_of_lt (by
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2)
  have hmX' : decide (m < X + 1) = true := by simp; omega
  rw [h3, hmX'] at h'
  simp only [Bool.or_false, Bool.and_true, Bool.or_eq_true] at h'
  rcases h' with h' | h'
  · rw [comp_bits rep hr0 hrs comp hc0 hcs 0 (X+1) m (by omega) ps hpos' 0] at h'
    rcases h' with h' | ⟨l, hl, hd, _⟩
    · simp at h'
    · exact ⟨l, hl, by simpa using hd⟩
  · rw [wit_bits wit hw0 hws 1 m ps 0] at h'
    rcases h' with h' | ⟨l, hl, hle, he⟩
    · simp at h'
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at he
      exact ⟨l, hl, by rw [show m = l by omega]⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert : ∃ ps : List ℕ, (ps.all (fun l => decide (2 ≤ l)) = true) ∧ (Nat.beq (((fun (B L : ℕ) (ps : List ℕ) (acc0 : ℕ) => ps.foldl (fun acc l => if B + L ≤ l * l then acc else acc ||| ((fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (Nat.log2 (L / l) + 1) l 1 <<< (if B ≤ l * l then l * l - B else (l - B % l) % l))) acc0) 0 (10059 + 1) ps 0 ||| (fun (P : ℕ) (S : List ℕ) (acc0 : ℕ) => S.foldl (fun acc s => acc ||| P <<< s) acc0) 1 ps 0 ||| 3) &&& (2 ^ (10059 + 1) - 1)) (2 ^ (10059 + 1) - 1) = true) ∧ (∀ j, j < 1 → Nat.beq (((((fun (B L : ℕ) (ps : List ℕ) (acc0 : ℕ) => ps.foldl (fun acc l => if B + L ≤ l * l then acc else acc ||| ((fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (Nat.log2 (L / l) + 1) l 1 <<< (if B ≤ l * l then l * l - B else (l - B % l) % l))) acc0) (2 + j * (2097150 - 1)) 2097150 ps 0 &&& (2 ^ 2097150 - 1)) ^^^ (2 ^ 2097150 - 1)) &&& ((fun (P : ℕ) (S : List ℕ) (acc0 : ℕ) => S.foldl (fun acc s => acc ||| P <<< s) acc0) (((fun (B L : ℕ) (ps : List ℕ) (acc0 : ℕ) => ps.foldl (fun acc l => if B + L ≤ l * l then acc else acc ||| ((fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (Nat.log2 (L / l) + 1) l 1 <<< (if B ≤ l * l then l * l - B else (l - B % l) % l))) acc0) (2 + j * (2097150 - 1)) 2097150 ps 0 &&& (2 ^ 2097150 - 1)) ^^^ (2 ^ 2097150 - 1)) (((List.range 20).flatMap (fun a => (List.range 12).map (fun b => 2 ^ a * 3 ^ b))).filter (fun s => decide (s ≤ 262144))) 0 ^^^ (2 ^ 2097150 - 1))) >>> 1) 0 = true) ∧
    (∀ j, j < 54 → Nat.beq (((((fun (B L : ℕ) (ps : List ℕ) (acc0 : ℕ) => ps.foldl (fun acc l => if B + L ≤ l * l then acc else acc ||| ((fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (Nat.log2 (L / l) + 1) l 1 <<< (if B ≤ l * l then l * l - B else (l - B % l) % l))) acc0) (1835008 + j * (2097152 - 262144)) 2097152 ps 0 &&& (2 ^ 2097152 - 1)) ^^^ (2 ^ 2097152 - 1)) &&& ((fun (P : ℕ) (S : List ℕ) (acc0 : ℕ) => S.foldl (fun acc s => acc ||| P <<< s) acc0) (((fun (B L : ℕ) (ps : List ℕ) (acc0 : ℕ) => ps.foldl (fun acc l => if B + L ≤ l * l then acc else acc ||| ((fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (Nat.log2 (L / l) + 1) l 1 <<< (if B ≤ l * l then l * l - B else (l - B % l) % l))) acc0) (1835008 + j * (2097152 - 262144)) 2097152 ps 0 &&& (2 ^ 2097152 - 1)) ^^^ (2 ^ 2097152 - 1)) (((List.range 20).flatMap (fun a => (List.range 12).map (fun b => 2 ^ a * 3 ^ b))).filter (fun s => decide (s ≤ 262144))) 0 ^^^ (2 ^ 2097152 - 1))) >>> 262144) 0 = true) := by
  refine ⟨[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039], by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro j hj; obtain rfl : j = 0 := by omega
    decide +kernel
  · intro j hj; interval_cases j <;> decide +kernel

private theorem goodBelow : ∀ p : ℕ, p.Prime → 3 ≤ p → p < 101187584 →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2 ^ a * 3 ^ b := by
  obtain ⟨ps, hc1, hc2, hA, hB⟩ := cert
  rw [List.all_eq_true] at hc1
  have hpos : ∀ l ∈ ps, 2 ≤ l := fun l hl => by simpa using hc1 l hl
  have hps := hps_of_check (fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun (B L : ℕ) (ps : List ℕ) (acc0 : ℕ) => ps.foldl (fun acc l => if B + L ≤ l * l then acc else acc ||| ((fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (Nat.log2 (L / l) + 1) l 1 <<< (if B ≤ l * l then l * l - B else (l - B % l) % l))) acc0) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun (P : ℕ) (S : List ℕ) (acc0 : ℕ) => S.foldl (fun acc s => acc ||| P <<< s) acc0) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ps hpos 10059 hc2
  have hS : ∀ s ∈ (((List.range 20).flatMap (fun a => (List.range 12).map (fun b => 2 ^ a * 3 ^ b))).filter (fun s => decide (s ≤ 262144))), ∃ a b : ℕ, s = 2 ^ a * 3 ^ b := by
    intro s hs
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨⟨a, _, b, _, rfl⟩, _⟩ := hs
    exact ⟨a, b, rfl⟩
  have R := run_sound (fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun (B L : ℕ) (ps : List ℕ) (acc0 : ℕ) => ps.foldl (fun acc l => if B + L ≤ l * l then acc else acc ||| ((fun (k w x : ℕ) => ((fun (p : ℕ × ℕ) => (2 * p.1, p.2 ||| p.2 <<< p.1))^[k] (w, x)).2) (Nat.log2 (L / l) + 1) l 1 <<< (if B ≤ l * l then l * l - B else (l - B % l) % l))) acc0) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun (P : ℕ) (S : List ℕ) (acc0 : ℕ) => S.foldl (fun acc s => acc ||| P <<< s) acc0) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ps _ 10059 hps hpos hS
  intro p hp hp3 hpN
  by_cases hpA : p < 2097152
  · exact R 2097150 1 (by norm_num) 1 2 hA (by norm_num) (by norm_num) p hp (by omega) (by omega)
  · exact R 2097152 262144 (by norm_num) 54 1835008 hB (by norm_num) (by norm_num) p hp (by omega) (by omega)

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 101187584 ≤ p → p % 6 = 1 →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2 ^ a * 3 ^ b

/-- The conjecture for primes p >= 101187584 with p % 6 = 5. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 101187584 ≤ p → p % 6 = 5 →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2 ^ a * 3 ^ b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394660.main := by
  intro h1 h2 p hp hp3
  by_cases hN : 101187584 ≤ p
  · have h2d : ¬ 2 ∣ p := fun h => by
      rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
    have h3d : ¬ 3 ∣ p := fun h => by
      rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
    have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
    rcases h6 with h6 | h6
    · exact h1 p hp hN h6
    · exact h2 p hp hN h6
  · exact goodBelow p hp hp3 (by omega)

end OMA.R_oeis_a394660_R3
