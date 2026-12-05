import OMAReductions.R_oeis_a347259_R1

-- Step oeis-a347259.R1.H1: hypothesis H1 of reduction oeis-a347259.R1
-- Credit: @josephabickel
-- Reuses packed base-2^W convolution and level-extraction lemmas from proofs/oeis-a085264.R1.H3.lean (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0d977f83697fb1713cf403339b366f22c52743b/proofs/oeis-a085264.R1.H3.lean (via LTS Wiki)

namespace OMA.PackedConvolution

open Finset

def pack (base count : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range count, f i * base^i

theorem pack_succ (base count : ℕ) (f : ℕ → ℕ) :
    pack base (count+1) f = f 0 + base * pack base count (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm, Finset.mul_sum]
  simp only [pow_zero, mul_one, add_right_inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem digit_pack {base count i : ℕ} (f : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < count, f j < base) (hi : i < count) :
    pack base count f / base^i % base = f i := by
  induction count generalizing f i with
  | zero => omega
  | succ count ih =>
    rw [pack_succ]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (bound 0 (by omega))
    | succ i =>
      have hzero : f 0 / base = 0 := Nat.div_eq_of_lt (bound 0 (by omega))
      rw [pow_succ' base i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ positive,
        hzero, Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => bound (j+1) (by omega)) (by omega)

def convolution (m n : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range n, if k = i+j then f i*g j else 0

theorem pack_mul (base m n : ℕ) (f g : ℕ → ℕ) :
    pack base m f * pack base n g = pack base (m+n) (convolution m n f g) := by
  unfold pack convolution
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    ∑ i ∈ range m, ∑ j ∈ range n, (f i*base^i)*(g j*base^j) =
        ∑ i ∈ range m, ∑ j ∈ range n, ∑ k ∈ range (m+n),
          (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have ht : i+j ∈ range (m+n) := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        rw [mem_range]
        omega
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos ht, pow_add]
      ring
    _ = ∑ i ∈ range m, ∑ k ∈ range (m+n), ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k ∈ range (m+n), ∑ i ∈ range m, ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := Finset.sum_comm
    _ = ∑ k ∈ range (m+n),
        (∑ i ∈ range m, ∑ j ∈ range n, if k=i+j then f i*g j else 0)*base^k := by
      simp_rw [Finset.sum_mul]

theorem digit_mul {base m n k : ℕ} (f g : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < m+n, convolution m n f g j < base) (hi : k < m+n) :
    pack base m f * pack base n g / base^k % base = convolution m n f g k := by
  rw [pack_mul]
  exact digit_pack _ positive bound hi


private theorem convolution_right (m n k : ℕ) (f g : ℕ → ℕ) :
    convolution m n f g k =
      ∑ j ∈ range n, if j ≤ k ∧ k - j < m then f (k-j)*g j else 0 := by
  unfold convolution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ k
  · have eq (i : ℕ) : k = i+j ↔ i = k-j := by omega
    simp_rw [eq]
    simp only [Finset.sum_ite_eq', Finset.mem_range, hj, true_and]
  · have ne (i : ℕ) : ¬ k = i+j := by omega
    simp [hj, ne]



theorem pack_add (base count : ℕ) (f g : ℕ → ℕ) :
    pack base count f + pack base count g = pack base count (fun i => f i + g i) := by
  simp only [pack, Nat.add_mul, Finset.sum_add_distrib]

theorem pack_const (base count c : ℕ) (large : 2 ≤ base) :
    pack base count (fun _ => c) = c * ((base^count-1)/(base-1)) := by
  simp only [pack, ← Finset.mul_sum, Nat.geomSum_eq large]

theorem pack_lt_pow {base count : ℕ} (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < base) :
    pack base count f < base^count := by
  induction count generalizing f with
  | zero => simp [pack]
  | succ count ih =>
    rw [pack_succ]
    let rest := pack base count (fun i => f (i+1))
    have tail : rest < base^count := ih _ (fun i hi => bound _ (by omega))
    have head : f 0 < base := bound 0 (by omega)
    change f 0 + base * rest < base^(count+1)
    calc
      _ < base + base*rest := Nat.add_lt_add_right head _
      _ = base*(rest+1) := by ring
      _ ≤ base*base^count := Nat.mul_le_mul_left _ (by omega)
      _ = base^(count+1) := (pow_succ' base count).symm

theorem pack_bit_in_lane (width count : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) {i bit : ℕ} (hi : i < count) (hb : bit < width) :
    (pack (2^width) count f).testBit (width*i+bit) = (f i).testBit bit := by
  let word := pack (2^width) count f
  calc
    word.testBit (width*i+bit) = (word / 2^(width*i)).testBit bit := by
      simpa only [Nat.add_comm] using (Nat.testBit_div_two_pow (n := width*i) word bit).symm
    _ = ((word / (2^width)^i)%2^width).testBit bit := by
      rw [Nat.pow_mul, Nat.testBit_mod_two_pow]
      simp [hb]
    _ = (f i).testBit bit := by
      rw [show word / (2^width)^i % 2^width = f i from digit_pack f (by positivity) bound hi]

theorem pack_testBit (width count : ℕ) (f : ℕ → ℕ)
    (widthPos : 0 < width) (bound : ∀ i < count, f i < 2^width) (j : ℕ) :
    (pack (2^width) count f).testBit j =
      if j/width<count then (f (j/width)).testBit (j%width) else false := by
  have address : width*(j/width)+j%width = j := by
    simpa [Nat.add_comm] using Nat.mod_add_div j width
  by_cases inside : j/width < count
  · rw [if_pos inside]
    calc
      _ = (pack (2^width) count f).testBit (width*(j/width)+j%width) :=
        congrArg (fun b => (pack (2^width) count f).testBit b) address.symm
      _ = _ := pack_bit_in_lane width count f bound inside (Nat.mod_lt _ widthPos)
  · rw [if_neg inside]
    have pos : width*count ≤ j := (Nat.mul_le_mul_left width (Nat.le_of_not_gt inside)).trans
      (by omega)
    apply Nat.testBit_lt_two_pow
    calc
      pack (2^width) count f < (2^width)^count := pack_lt_pow _ bound
      _ = 2^(width*count) := Nat.pow_mul 2 width count |>.symm
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos

def repeated (width count c : ℕ) : ℕ :=
  c * ((2^((width+1)*count)-1)/(2^(width+1)-1))

theorem repeated_eq_pack (width count c : ℕ) :
    repeated width count c = pack (2^(width+1)) count (fun _ => c) := by
  unfold repeated
  rw [pack_const, Nat.pow_mul]
  exact Nat.one_lt_two_pow (by omega)

def thresholdBits (word padding guards : ℕ) : ℕ :=
  (word+padding) &&& guards

theorem thresholdBits_eq_of_padded (width count level : ℕ) (f : ℕ → ℕ)
    (padded : ∀ i < count, f i + (2^width-level) < 2^(width+1)) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        pack (2^(width+1)) count (fun i => if level ≤ f i then 2^width else 0) := by
  have highSmall : 2^width < 2^(width+1) := by
    have p : 0 < 2^width := by positivity
    rw [pow_succ]
    omega
  have indicators (i : ℕ) (_ : i < count) :
      (if level≤f i then 2^width else 0) < 2^(width+1) := by
    split <;> omega
  rw [thresholdBits, repeated_eq_pack, repeated_eq_pack, pack_add]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,
    pack_testBit _ _ _ (by omega) padded j,
    pack_testBit _ _ _ (by omega) (fun _ _ => highSmall) j,
    pack_testBit _ _ _ (by omega) indicators j]
  by_cases inside : j/(width+1) < count
  · simp only [if_pos inside]
    by_cases high : j%(width+1) = width
    · rw [high, Nat.testBit_two_pow_self, Bool.and_true]
      by_cases marked : level ≤ f (j/(width+1))
      · rw [if_pos marked, Nat.testBit_two_pow_self]
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (padded _ inside)
      · rw [if_neg marked, Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow (by omega)
    · have hg : (2^width).testBit (j%(width+1)) = false :=
        Nat.testBit_two_pow_of_ne (Ne.symm high)
      by_cases marked : level ≤ f (j/(width+1)) <;> simp [hg,marked]
  · simp [inside]

theorem thresholdBits_eq (width count level : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        pack (2^(width+1)) count (fun i => if level ≤ f i then 2^width else 0) := by
  apply thresholdBits_eq_of_padded width count level f _ levelBound
  intro i hi
  have := bound i hi
  rw [pow_succ]
  omega

def equalLevelBits (width count level word : ℕ) : ℕ :=
  let guards := repeated width count (2^width)
  thresholdBits word (repeated width count (2^width-level)) guards ^^^
    thresholdBits word (repeated width count (2^width-(level+1))) guards

theorem equalLevelBits_eq (width count level : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) (levelBound : level < 2^width) :
    equalLevelBits width count level (pack (2^(width+1)) count f) =
      pack (2^(width+1)) count (fun i => if f i = level then 2^width else 0) := by
  have highSmall : 2^width < 2^(width+1) := by
    have p : 0 < 2^width := by positivity
    rw [pow_succ]
    omega
  unfold equalLevelBits
  dsimp only
  rw [thresholdBits_eq _ _ _ _ bound (by omega), thresholdBits_eq _ _ _ _ bound (by omega)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  have h0 (p : Prop) [Decidable p] : (if p then 2^width else 0) < 2^(width+1) := by
    split <;> omega
  rw [pack_testBit _ _ _ (by omega) (fun _ _ => h0 _) j,
    pack_testBit _ _ _ (by omega) (fun _ _ => h0 _) j,
    pack_testBit _ _ _ (by omega) (fun _ _ => h0 _) j]
  by_cases inside : j/(width+1) < count
  · simp only [if_pos inside]
    let v := f (j/(width+1))
    change ((if level≤v then 2^width else 0).testBit (j%(width+1)) ^^
      (if level+1≤v then 2^width else 0).testBit (j%(width+1))) =
      (if v=level then 2^width else 0).testBit (j%(width+1))
    by_cases h : v=level
    · simp [h]
    · by_cases hv : v<level
      · have not1 : ¬ level≤v := by omega
        have not2 : ¬ level+1≤v := by omega
        simp [h,not1,not2]
      · have yes : level≤v := by omega
        have next : level+1≤v := by omega
        simp [h,yes,next]
  · simp [inside]

end OMA.PackedConvolution

namespace OMA.A347259H1

open Finset OMA.PackedConvolution OMA.S_oeis_a347259

private def M : ℕ := 93049
private def B : ℕ := 2 ^ 17

private def smallPrimesG : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def oddPrimes431 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]

private def oddPrimePows431 : List ℕ :=
  [3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 529, 625, 729, 841, 961, 1331, 1369, 1681, 1849, 2187, 2197, 2209, 2401, 2809, 3125, 3481, 3721, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 9409, 10201, 10609, 11449, 11881, 12167, 12769, 14641, 15625, 16129, 16807, 17161, 18769, 19321, 19683, 22201, 22801, 24389, 24649, 26569, 27889, 28561, 29791, 29929, 32041, 32761, 36481, 37249, 38809, 39601, 44521, 49729, 50653, 51529, 52441, 54289, 57121, 58081, 59049, 63001, 66049, 68921, 69169, 72361, 73441, 76729, 78125, 78961, 79507, 80089, 83521, 85849, 94249, 96721, 97969, 100489, 103823, 109561, 113569, 117649, 120409, 121801, 124609, 128881, 130321, 134689, 139129, 143641, 146689, 148877, 151321, 157609, 160801, 161051, 167281, 175561, 177147, 177241, 185761]

private def oddPrimePowWitness : List (ℕ × ℕ) :=
  [(3, 1), (5, 1), (7, 1), (3, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (5, 2), (3, 3), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (7, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (3, 4), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1), (11, 2), (5, 3), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (13, 2), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (241, 1), (3, 5), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1), (17, 2), (293, 1), (307, 1), (311, 1), (313, 1), (317, 1), (331, 1), (337, 1), (7, 3), (347, 1), (349, 1), (353, 1), (359, 1), (19, 2), (367, 1), (373, 1), (379, 1), (383, 1), (389, 1), (397, 1), (401, 1), (409, 1), (419, 1), (421, 1), (431, 1), (23, 2), (5, 4), (3, 6), (29, 2), (31, 2), (11, 3), (37, 2), (41, 2), (43, 2), (3, 7), (13, 3), (47, 2), (7, 4), (53, 2), (5, 5), (59, 2), (61, 2), (67, 2), (17, 3), (71, 2), (73, 2), (79, 2), (3, 8), (19, 3), (83, 2), (89, 2), (97, 2), (101, 2), (103, 2), (107, 2), (109, 2), (23, 3), (113, 2), (11, 4), (5, 6), (127, 2), (7, 5), (131, 2), (137, 2), (139, 2), (3, 9), (149, 2), (151, 2), (29, 3), (157, 2), (163, 2), (167, 2), (13, 4), (31, 3), (173, 2), (179, 2), (181, 2), (191, 2), (193, 2), (197, 2), (199, 2), (211, 2), (223, 2), (37, 3), (227, 2), (229, 2), (233, 2), (239, 2), (241, 2), (3, 10), (251, 2), (257, 2), (41, 3), (263, 2), (269, 2), (271, 2), (277, 2), (5, 7), (281, 2), (43, 3), (283, 2), (17, 4), (293, 2), (307, 2), (311, 2), (313, 2), (317, 2), (47, 3), (331, 2), (337, 2), (7, 6), (347, 2), (349, 2), (353, 2), (359, 2), (19, 4), (367, 2), (373, 2), (379, 2), (383, 2), (53, 3), (389, 2), (397, 2), (401, 2), (11, 5), (409, 2), (419, 2), (3, 11), (421, 2), (431, 2)]

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if n < d * d then true else (n % d != 0) && noDivFrom n (d + 1) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 n

private lemma noDivFrom_sound (n d fuel : ℕ) (h : noDivFrom n d fuel = true) :
    ∀ k : ℕ, d ≤ k → k < d + fuel → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => intro k h1 h2; omega
  | succ f ih =>
    unfold noDivFrom at h
    by_cases hgt : n < d * d
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg hgt, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro k hdk hklt hk2
      by_cases heq : k = d
      · subst heq
        intro hdvd
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 k (by omega) (by omega) hk2

private lemma noDivFrom_complete (n d fuel : ℕ) (hnd : ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n) :
    noDivFrom n d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases hgt : n < d * d
    · rw [if_pos hgt]
    · rw [if_neg hgt, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (d + 1) (fun k hdk hk2 => hnd k (by omega) hk2)⟩
      intro hmod
      exact hnd d (le_refl d) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

private lemma isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn2, hnd⟩
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      nlinarith
    have hmf_ge2 : 2 ≤ n.minFac := hmf_prime.two_le
    have hmf_lt : n.minFac < 2 + n := by
      have : n.minFac ≤ n := Nat.le_of_dvd (by omega) hmf_dvd
      omega
    exact noDivFrom_sound n 2 n hnd n.minFac hmf_ge2 hmf_lt hmf_sq hmf_dvd
  · intro hp
    refine ⟨hp.two_le, noDivFrom_complete n 2 n ?_⟩
    intro k hk2 hk2n hdvd
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
    · omega
    · nlinarith

private def witnessData : ℕ :=
  0x14fd6b7814f96aed14d16ae2150f6a5b151369a71519699e1507687714ff686514e1683014ef67e8151167ae14f5679a14dd677c14df6763150366cd14c166b61517665814fb658914f364fa150b64ed149964b8151564b714eb646314e7644f1509644b14a7640c14a363d1150d63a914e9639414ed63551501634014d9630e14d7630d14b3630114c562fb14b962f514e5625f14c7625614cf61ee148961ed14bd61e7149f61d214af61ca149b619714b1618d1505611e1457611514a560ee14ad60d314a9607c14ab606114f7603d14b7602b14a1600414d55fc014935fb314835faa14775f9b14b55f7714d35f7114c35f35144b5f2114975ef614db5ee114735ed3145b5ec914bf5ec314cd5ebd14875e9f149d5e9414bb5e7e14cb5d7914955d37147b5d0214c95d0114235cd514f15c9b142f5c7114915c4e14755c3814795c23145f5be714695bdb146d5bc914675b7214815b6f146b5b31147f5ac1148d5aa014615a8b148b5a7314355a7114495a55148f5a3414855a0a145159ae1465596c14e35905144159001443582a147158271447580f144557eb145957b513f95717144d56d1143f56b313fd5699145556951463568f14035672140b56351433560c141d55ff143b55f3142555ed140555cd146f555a142d55481401551e13e1550a142154f5147d54a31437549a142b548f13ff547c141b546414115422144f541f143153fb13e753f0143953b614155368143d5356141f5350140d5302140f52ed13df52d91413524b13d95242145d520f13e351fe1427517913fb51251429511d13db510413ef50bd13eb50aa1417508c1419508913f3505f13e9505a1453505313d1502f13cb500813cf4fff13bd4ffa13e54fd513c34fb213cd4f4513f54ee513b74ec513d54e9113f74e5513dd4db413774daa13ad4d9e13c54d9c13a54d8c136b4d6913ed4d2913bb4cf913d74cc013b34cb713af4cb513a14c8113d34c6f139f4c3f13b14c0913914c0313934b5e13c74b4d13c14b0a139d4ace13c94abf137d4abd13954a9513f14a7713854a6e13ab4a5f13a74a1d13814a1713714a15139b49de137949db13b549d21397499314074927136f4915138d490713bf48cd135548b213b948aa139948a313234889138f4849138747f6134d4798135f477e13514717138b470c134b46d5136946b1134946ae13a9465713a3463f136d463c137546301409461b135d4609136145eb131545be133345851383456d133945501363452b132144e6135b44b31357448613414460134343ff131943d3137f4369134543571331432b1359432113674307131742b81329429e132b426b133b425b133d419b12cb418713894159132d41301337412113534111131140e1130f40db133540cc12dd40c3130140a613474099132f406c1373406312e9404b134f401513273fd412fd3fc8131f3f4f12fb3f4d130b3ecb13653ebf137b3ebc131b3ea5133f3e9b12f93e7b12f33e5613253e4112e13df312df3dca13053db712d53da212ef3d9f12f53d6f12e33d36131d3d2b12d33d1b13073cf712c33c6d130d3c6712f73c5c12ff3c0712933bf612cd3bb312ed3b8313093b7d12bd3b7812f13b7112eb3b5612ab3b4112cf3b3012b93abe12c53a9712d73a6313133a4512c93a3712a53a1812bf39f112c139e212a939bf12b739b512ad39a112c7393712a138ad12d13815129f380e128f37fd127d37e1126d37c312d93755129d373912db371b12e736fd127736dc128936b0128536971269368212993667127936491287362912a3361912bb360d129735db128d359f129b354712b1352f125d350b127f350012b53475127b34641281344612913433127533f7130333f112a733c1126b33a7126333a41221335212e5333d129532e3121132c0125f32a7122332721257326b1231324b123f321112393209124b320511ed3203121f31ff12b331e7124d31a6125531a512833199123331641273315d12af31541247312212713121126130fb12513079123b303e126530221237301d1259301912453016122d2fdd121d2f9912432f8f126f2f8311b32f7b128b2f5f12412f2112532ee7122f2ec9121b2e63125b2e51120d2e3d12672e33120f2dfe12272dcd12132dbe11fb2d9811c52d6811f52d6411c92d5f12032d5911eb2d3112292ce412052cad12352c3b124f2b8411fd2b73123d2b3311e12b16120b2b0c12252b0911db2afa11cb2aa012172a9711f329ea11d529bd11b929741215296511d12953122b292911cd291d11dd291711f128ed120928e111d328cf11ff289311d7288211ef28751219286d11f928391193282a11bd280011c3279711d9279411a927741207271911e326ef11b526d711e726aa1201267712492659119f264111bf261d118325e411b725cf11af25b7119d258711a7254c118b252111c124fd11bb24e911e524b511df2485117f246811f7243d1195239811a5238a116d2380119b235311e9232f1177232111cf2311117d2309116b22e2118d22e11165227b11792222115d221911ad21d911a121ce119121c711a3217311b1213d1189209e11ab206b11c7205f1167203f11511fd8115b1f6711971f33118f1f21117b1f1511411f0411751eca11591ec111871ebb112f1e5c11551e5511711e3711991e2b11851e2811811dfb11731db911491d5911251d4111451d2c11611ccf11631c93116f1c5a114d1c45113f1c3411571c2711351c22112b1be8113b1bb211011b8c112d1b79111b1b4311691b3711151b2b11331ade110f1ab711431a8d11211a6811471a63115f1a5c11231a5910f91a3810fb1a2110f519ff115319db10ff19bb110b1994114f19931139199110f7193f111f18e2110d18b810eb18af113d18a310b9189a1131186710dd183210fd17fe110317cf10df17cc10c117a410ef1792111317831111176b1137173e111d171d10ab171810e316ed112716b410b116a0114b168710a3167f10c3166410d71616112915f710d315a710b5158910e5155b10f1154310bf153a1085152e1107150d10d1150410f314f510d514f0111714c5109914b610c9149910db146210a71417111913ff10b313d810e113bd10d913a510e9139910e7132110c712d6108f12c410ed12bb110912a910cd121910951174106f115310c51141109d10de107910c610a5109910cb108d10b7105710ad1033108310301071100d10bd100410bb0fe010930fdf10750f5510cf0f49109b0ef510730eb3108d0ead10a10ea110970e53107d0e2310570de710690de110410dcd10a90dbd10af0dab108b0d6311050d45107f0d25105b0caf103b0c9710810c8510550bef109f0bce10530ba210630b8f104f0b4410770b24107b0acf10510a5d10190a2810370a0f0fdd09fe106b09f1108909b5105f09551091091f103d08fb106108ef105908a4104b089b10870895102908830ff7088110390863100b08390ff90824106d07ed101d0773104507691047074b103f07060fe506e0103106df0fe706ac100106a310350688105d067f1017066d1015065b1023063b101b063810430625101306170ff10610102705cb102f05ad10030569104d055a106705590fbf050c102504ff102b04bd100d04a5101f0487101104670fd90410103303f70fff03ac0fe103970fef0347100f03130ff502da106502d71005028f0fc902891009027d0ffd01b1102101990ff301630fed014f0fe3013f0fe9010d0fd700eb0fd100d90f8700ca0fb3009a0f9d00770ffb00610fcd00311048ff710feaff290fd2ff1d0fb6ff0e0f8cff090fdafeed0fcefecc0fdefe810f80fe310faafe270f68fe190fcafe0f0f9efdfd0f7cfde90f8afd850f66fd641006fd550f84fd1c0facfcfb0fb0fce90fb4fcd1102cfc830f50fc330fc6fc300fd4fbff0fb8fbf90fa8fbc30fbcfbb70fa2fb990fc4fb750f70fb660fbafae90f6cfada0faefacd0fc0faaf0f7afaa30f90fa910f72fa8f0f7ef9f50f98f9dd0fa4f9b90f62f9ae0f88f99f0fa6f96b0f94f9650f6af9600f0cf9540f74f93b0fc2f8ff0f2af8ee0f5cf8df0f96f8b70f4ef85d0fa0f8490f9af7e50f76f7c10f52f7bb0f6ef7710f8ef7490f82f72b0f10f6fe0f60f64d0f64f62f0f92f61d0f1af5df0f42f5be0f54f5af0f58f54b0f48f4eb0f5af49d0ed4f4880f5ef47f0f40f4430f4af3cb0f24f3a10ec8f3980f2ef3830f44f33f0efef3300f78f3050f3cf2e70f4cf2db0f46f2ab0ef0f29a0ef8f28a0ef6f2600f28f2510f38f2270f08f2030f12f1eb0ec2f1dc0f14f1da0f16f1cd0f30f1c70f06f1a90ee6f1a70ecef1a30f02f1770f26f1430f22f1370f36f10d0f56f1070f32f0d70f34f0b30f20f0a10f2cf0830ef2f0290ed2f0240edcf0140f3af0050f0eef690edaef360f18ef090ec0eedd0ee2eebb0ee4eeaf0f0aee610ebcee550efaee0d0eb8edf90eeceddd0f1cedd10ee0edbf0f00ed8f0ef4ed830f1eed650f04ed470ed6ed2f0eaaecf00ebeec0f0ec6ec090f3eebdf0ecaebd00ed8eba30ebaeb190eaeeacf0edeea770e82ea650eb0ea570eeeea4d0ed0ea480eb4ea020ea6e9ed0e9ee9e10e74e9b40e48e9880e88e97f0ea8e9760e92e96c0e80e94b0efce9210eeae8fd0ee8e8f10e7ee8bb0e9ae8ac0ea4e87f0e96e8790ecce85b0eb6e8010e84e7ae0e7ce7870ec4e6f30ea0e6c90e90e6b70e52e6940eb2e68d0e28e68a0e8ee6580ea2e63a0e8ae6280e76e6120e86e60d0e66e5d30e5ce5b90e38e5860eace57f0e62e5610e7ae55b0e40e4fb0e8ce4ba0e4ce49e0e60e45f0e9ce4530e6ae4410e78e4300e70e4290e5ae3f10e56e37b0e98e36f0e94e3630e72e35d0e3ee2df0e64e26d0e50e2500e6ee2070e3ae1ef0e44e1b90e08e1b40e42e1b00e54e1410e10e13c0e34e1270e18e0ed0e0ce0c30e5ee0bd0e2ee0a20e4ae09a0e0ee06a0e46e0480e4ee0450e2ae02a0e16e01b0e26dff70e06dfdc0e1adf9e0e32df910e1edf790e58df730e68df610e30df530de2df0d0d74df0b0e6cdefb0e00deb70e36de950de0de3b0e3cde2f0e24de1d0e0ade1a0e20dddb0e22dd9d0e2cdd570e04dd1e0ddedd090dd8dd030de4dcfe0e14dce20dc0dcdc0e1cdcd30e02dcc10dc2dcb20ddcdc650dfcdc5f0deadc080df4dbe60df6dbe30df0db750de6db650daadb630dd0db2f0dbcdb2a0dcadb110e12dae10de8dac90dc8dabe0dfedab20decda4b0dc6da280ddad9f70deed9b50da6d9a70df8d9790db6d94a0da4d93d0dbed9380db8d92b0db4d9130d96d9080df2d8e60dfad8a70db2d8590dacd8050dced7f30dc4d7e70da2d7c70d72d7810da8d7790d9ad7690dd2d6f10d6ad6d10d78d6af0d8cd6ac0d84d69d0db0d6980dbad68b0daed6830d9cd64a0da0d60e0d94d6070d7cd5ff0d58d5e70d4cd5aa0dd4d59b0d80d5470d6ed5290d5ad4d30d8ed4c90d5cd4a20d9ed48d0d88d45b0d82d42b0dd6d4150dccd3f20d7ad3be0d8ad39b0d48d36b0d52d3550d60d3500d44d34f0d90d3310d68d3250d98d2bf0d6cd2ad0d76d2a10d50d29e0d86d2710d56d2630d24d1f90d46d1e80d70d1ab0d42d0e90d3cd0e20d66d0cd0d5ed0a30d3ed0910d3ad0830d92d0730d40d0500d2ccfbf0d4acf900d32cf590d7ecf3b0d30cf180d20ceeb0d12cee40d36cec70d62cec30cdece5a0d16ce460d14ce160d54ce0f0d64cdfd0d06cdcb0d2acd920d1ecd770d0ecd490d4ecd1f0d18cd1d0d28ccc90cfcccbf0d1ccca50d02cc810d08cc410d1acc2f0d0acc0b0ceecbdf0d22cbc10d26cb930cfacb760d38cb5d0d34cb4b0d10cb300cd8cb1b0cf2cb0f0ce8cad10c62ca890cb8ca5e0cf8ca530cdcca440cbaca1d0cd4c9f80cf6c9f30cf4c9ed0ce0c9da0d0cc9cb0d04c9bc0cccc9720ccac95d0d00c92f0cdac9230cf0c91b0cecc8e50cfec8b50cd2c85d0ce4c84f0cc8c8490cb2c8330d2ec7eb0cb0c7ce0ca2c7b60cd6c79d0cbec7380caec7310cb6c6d70ccec6b90cc2c6ad0c92c64b0cc4c63f0ce2c5ab0c90c57b0ca6c5510ce6c5270c9cc5240ceac5150c94c4f70c98c4eb0caac4e00c96c4d90c64c4a00c9ac4940ca8c4800c72c4530c66c4140c68c4050c74c3db0ca0c3c60c8cc3ba0c5cc36c0ca4c3590cd0c3290cbcc2e80c7cc2db0cc0c2bd0c7ec28b0c9ec2630c70c2220c8ac2150c6cc20a0cc6c2090c5ac1e60c78c1d90c84c1b20c8ec1a10c88c1850cacc1370c28c1280c58c0f80cb4c0b30c42c0a10c86c0770c6ec0720c76c0510c82c0290c6ac00b0c54bffd0c34bfaf0c80bf9a0c3cbf840c5ebf450c32bf430c36bf3f0c56befd0c4abe970c40be910bfabe880c46be6d0c4cbe500c44be3a0c60be310c50bdcc0bfebd7e0c3ebd770c7abd1d0c30bca50c1abc820c52bc210c48bc120c1ebc010bbcbbe90c3abbe30c20bbda0c22bbb00c2cbb9d0c2abb560c14bb440c0abb400c02bb0e0c26bad10c4eba7d0bfcba7b0c12ba350c0cba110c24b9f90c2eb9f60bf8b9c10c06b9ab0c18b96a0bdeb95b0c16b93f0be8b9310be4b92d0c1cb8bb0bf0b8b60c04b8af0c00b8a90be2b8890bdab87f0bf2b85f0c38b8430c0eb83d0bc0b76b0bdcb7660bd2b75f0c10b7410c08b70b0bbeb6de0b9eb6d30bc8b69c0bd8b66f0bf6b6630bc6b6300be0b6160bd4b5d70bf4b59d0b94b5110bb4b50d0bc4b5040bc2b4f80ba0b4f00be6b4cb0bceb4990becb4950bd0b4650baeb3fc0ba2b3eb0b68b3c90bb0b3b10beeb39f0b70b39c0b7cb35e0bd6b3570b78b32a0bb6b31b0b9cb2b20ba4b28f0b96b2890bb2b2800bb8b2490b8cb1ec0beab1a10b9ab1830b84b1350b80b10b0ba8b0d90bccb0cf0b92b0a30ba6b0930b8ab0910b5eb0340b8eaffd0b88afe90b90afc20bbaafb50b7eaf950bacaf850b60af6e0b5aaf620b98af0d0b82aeef0b6cae980b6eae950b64ae6b0b86ae110b7aae090b74ae060b36adbb0b52ada00b54ad940b62ad8a0b3aad4c0b5cad340bcaad2d0b66ad210b58ace50b6aacc70b50acb50b4aac490b44ac020baaabe30b48ab630b4eab5f0b42ab260b2eaafa0b2aaad80b56aac90b28aab70b02aaab0b3eaa7e0b4caa690b76aa5b0b22aa460b1aaa450b18aa0f0b26a9c80b46a9a40b06a9320b72a9310b1ca91d0ae4a8f60b20a8cb0b30a8bf0af8a8aa0b14a87e0b2ca8780af2a85c0b24a83c0b0ea81e0b32a7f30ad6a7d60b10a7720b3ca7630b04a7520b12a7510b40a7450b00a7390acea7240b1ea7090b08a6ee0af0a6aa0b16a6980b38a6730aa8a63a0b0aa6370af6a62f0afaa6160adca5f00ac6a5c20acaa5bd0afca5770ae2a5600aeca4f90b34a4ed0af4a4db0afea4bd0a9ca4310ac8a42e0ae8a42d0adea4270abea3df0ac4a3c80ab0a3a70ab2a3980abaa38c0ad0a3670a8ca3140aeea3010adaa2ef0aeaa2a10ab4a2950b0ca2890ae6a2830ae0a1b10abca1a50a9ea1a30aa4a15d0aa2a1450ad8a11b0ad4a10f0ac0a0880aaea0790acca04c0ac2a0490ab8a02b0a72a0190a909f930ab69f830a8a9f770a7c9f480a469efc0a6a9ee40a969e820aaa9e5d0ad29e000aa09de80aa69dc70a669db60a809d920a689d340a749d2b0a569d200a989d1f0a849cf50a489ccb0a189cb70a949ca70a929c960a4e9c930a769c8c0a6e9c860a709c320a609c2f0aac9c230a629c110a8e9bf30a869bea0a6c9be40a5e9be20a549bcc0a7a9ba50a5c9b640a5a9ad90a9a9aa90a4a9a950a3c9a7f0a649a610a789a5b0a449a040a3e99e90a2e99e60a8299b90a2499b10a88998f0a3a99650a22995a0a4299470a7e99050a1c98d90a3098750a10985b0a2c98150a2698070a1e97eb0a4c97c70a3697bb0a2897980a50974309d8973b0a2a970d0a3496f50a1696ef0a0896e90a0e96e00a0a967209e6966c0a4096650a1a964709ee96380a04962409f895cc0a52959f09ec956d0a5895630a2095420a3294c10a1294a30a00946e0a0c93fb0a3893e909dc93d109e0939f0a14938309ea937709fc93530a02933e09b8930209e892f309f292ed09fe92e809f092cf09b092cc09e492c60a06926709e2925e09c2924509f6922d09c4922509d491e509c691df09be919109ba918609de918509f4916a09ce916409c0915509da90fb09d090f509c8904509d2902f09b2901b09bc8fff09ae8fe809b68fe409d68fd509ca8fd209b48fb7099a8f4909a88f0a098e8e6709ac8e4d099c8e1f09928e11096a8df0097c8dd209988db309aa8d9b09cc8d1109848cc409808cb7096c8cb5099e8c6d09948c3f09908c0f098c8bf7097a8b6109648b5009748b2209768aff09a68af5093e8ad409728ace095a8aaa097e8aa709828a8309348a5d09588a44095c8a05098689f1098889db096289d509a089c009a48999096e89930970890909788906098a88fd099688f5095088e9094888850938884309448835095e87fb094e87b9095487b0096887ad093687a8092c87830920876e09a287470952873b091087380906873209468729092a870e092486e5094086d2094a86c9094c86b1096686a90956869309128691093a868709168627092685fa093c85eb090085ca0932857f094285410930851608f48499090c8466092e8459091c8439091483fd08e883d208fc83cc08da838a090a835708fe8330091e830f091a82d008d082b9092882b50918829e0960829708e4823d08ee821c08d2820408f681d1092281a708f0819308ae81900908811108ca810908ea80ff08f880fc08de80f6090280d508fa80a508e28070089c805108d6804b08dc803c08a2801508d87fe309047fd308c87fc708ec7fb8090e7f7908ce7f4f08be7f4a08c07f4908b27f1308bc7f0408f27ef508e07edb08cc7ecc08b07eb708c27eb608e67e7d08b47e6608aa7e4b089e7e4a08907e1b08c47de108a47da308b87d97088e7d8708d47d5d08c67d2808ba7d2108ac7d12089a7d03087c7c9d08b67c7f08827c7c08a87c05084e7bf808927bf5086e7b7508807b6e08687b4b08767b3308867b0208647a9a086a7a90086c7a8508987a7608607a5408707a4208587a3f083c7a2508787a15086279e808a679e0088479c7088c7982088a797f0848797708a0796d08727949087a794008567911089679070888789e089478830874786c085e785d082c7835084c7817084077d9085477cf085077b8085a779307f2776408467739080e7704083476dd083e76ca0852769e085c769b086676730828766b0844766708267661084a7656087e7628082a75d8081e75ce083675b0081a759f082e75650842756208307556081074a8083a74a50838747507fc7452081c744907f6743c07ea73e2080873b507ee737908187377080a735b0806734a0832734607fa73400824732907f4730a082072d107d272ba07dc72a207cc727407e87257081272380800721d08027211080471ff081671f00814716907e070da082270c4080c704f07ce701a07f8701307b6700107c26fe307da6fe107ba6f4107fe6f3b07e26f0507bc6efd07d86ef307e46ee707e66ed507de6e9c07d46e4e07c86e2807a86e1c07ac6ddc07b86dc207986d7407c46d3807ca6d2807f06d1f07a26cd407a06cbc07b06cb907d06c7d07a66c6b079a6c5607be6c2607926c1207c06c11079e6c0807906bed07b26bd8078e6bbd07ec6bab07aa6b9f07ae6b5707886b42077c6ae307966abb076e6ab207626a2f07c66a25078c6a1907766a07076c6a02079469d807a469cb076469aa07d669710780695907b4690b07786908078468e1075c68a00786687f079c68600772684f074e6842074a6809077467e8077e67be075e67b6078267af076a6785077a67760748676b0768675307666749077067470760673d07546723074c66e0078a6672073c6668075a6621074465e1075265cf073a6564072e651b073e64ec075064df075864c707406450074264490756642b0734641c0726640106fc63fc070863bf074663b3072a635906fa632a0730628d0736626906e46230071861f4071e61e5073261d3070c61a3070261880724618306f8617f070a6149071c612e0728611f071a6102072c6101070660bd0716609b06f460950738608106fe606b0720605906f0603e071460230710600c07225fc907045f9907125f3f06ee5f2d06f25f0306cc5ece06f65eb006dc5e8b070e5e7f06de5e7906c25e4c06ec5e2e06e05e1906c85df606d25de706ae5db006aa5d8406ce5d6506b25d5f06b45cdb06985ccc069a5cc406d65cb106c05c9d06da5c8106e65c7b06b65c6306be5c5e06bc5c3307005c1506b05c0c06ea5c0906925bfa06d85bf706845b7706ca5b6d06865b59068c5b5806ac5b4306e85b3706c65b2b06c45b2306e25b1906d05add068a5ad7069c5ad106a05ab3068e5a4e069e5a3b06a2598806b8596906d459630680595e06825954067a594506a45909066c58f806a858df069058830696586706a6580d067c57dd069457d1066e57cc068857c5063857ba06ba57a106565772066057530654574e06745747067e5735064c572c06765727066656fa063a56f30678569f0668567c064e567506705657065e56490664561b06405604065a55fd063655d7063055b9062c558606625585064a552e063e552b065c54ef064654d1064454c50650549b062254720658541d064253fd05f653e4062a53c9064853b206725394066a53870634537b062e536f0604531e065252f106125279061e5256060a52340620522b061c521305fc51bd05e451840626516b05dc516806165141063c513505fa512305e65121060c511706105111060e50e105fe50ba0632508d05ec50790608506d05cc505e05ac503c0602501f05f84fef06184fd906244fc7061a4fbb06284fa906064f9705ea4f9105f24f5f06144f3705d84f2906004f1305d44f0b05f44ef505e24ecf05ee4ecb05f04e5f05d64e2605de4e1705e04ddb05da4dca05ce4d6705d04d3f05c84d2a05e84d2705b64cf805c44ce605bc4ce505c24ccd05b04ca905b84c7a05c04c6e05844c0405d24bbf05a44bb705824bae05ae4b9205a24b7d05ca4b6505a84b5405be4b5305b44b1705a64afc058e4ade05b24acf059e4acd058a4a8b05984a7305c64a3605ba4a27059c4a09057c49cb05aa49a1058c499d05a0497905884965057e4961059a49550590492b059248f9059648b3059448930576484d0568481b05784818055447cf058047a505704791055a4734056a4731057a470f05624700057246e5056c46e2051846c20532469105644685055e4647054c461d0546457a0524453b0586452f053c452d0574451105524505055844ff051444ca056644b10560449305424488052a4475056e4469054e4421054a441b0536440f05064401055643e5053e43d4054443c7053843b50550438b05304361055c43310526431f053a42f5054042a705124286050a424105164223052c4211052e41ff050841d8051a41ab050e419f0528418d050241300520410304da40d704f440ce051040cd04fc40c404fe40af054840a90500408e04f2405e05224025051e401f050c400704bc400504e63f9e04c63f98051c3f5304e43f3904d83f3804ce3f3004fa3edb04f03eba04ec3ea604e03e8404c43e3404de3e3304d63e2404d23e1b04f83dcd04ea3db805043daf04dc3d8c04e23d5004ee3d4f04e83d2c04c23cff04d43cfb047c3cd104ca3cb304ba3c4104b83c3c04a43c3b04b63c2904b03c1a04d03c1204cc3bfc04b23bf904843bea049e3bae04a03b6d04f63b3904983b3104a63afd048e3adc04b43aaf04be3a9d047a3a6e04a83a5b04963a5504c03a0d049c39ef048a39c9048839c604c839bf04ae397104a239650486393b04aa391d04743912048c38ed04ac38e1048038c304823863049038610492380f0470380c045837fb049a37f8045037dd047237c2049437bc046837b0045e37a90454377d047e37790478373d04603719047636fb044a36b0045c36a70456367a046c3665045a3659046e363b046a362c044e3614044035ed044635cf0452359304663587044c35600462353a043e3503044434f1041034e9044234c4042234a4043634a3043c3485041c345e042034580464342e0438342c0448342b042c3401043a33f2042e33c0042a338f0430337a04343323043233200416331d040032d0042632b803fe32ab041e32a6040e32a50404327b041232640418326004283251040a3227040c3221041a31b80414318b0424317f0406314f0408310e040230e303f430c503e830c303ea307a03ec306f03e6305f03d4305603de301b03fa301703e2301103dc2fe703f22fb103b22fae03d62f5d03e42f4503f82f4203d82f1503fc2f0903d02efe03ee2eeb03c22ee003e02edc03c62eca03c82eaa03ca2e9e03d22e8503f02e4303f62e3703ce2e1903ba2e0503be2df803b82dd803c42dd103b02d3b03b42ccf03a22cbd03922c8b03bc2c8103aa2c7803b62c5503cc2c5103da2c15039e2c1303c02bf703942bf203ae2bd4039c2bbb03a62b7903982b2603882b2503a42b1903842ad403a82aad03862a4703a02a35037e2a2f03962a2903902a1a03ac29ff037c29f9038229b1038e29a5038c29a00376297f036e2922039a2921036c290f0372290c038a290a036828dc035428cb038028a3035828880366287d037828760362283803742829036a2801036427d7036027bd035027b30370276b037a2766035e272f035c27270338270c034e26eb035626c1034c26c0033c2699035a268d033a2679033e2670032c2633034026250352260303342600034225fb034425ef034825e5032625c2033025b6032225ac0332256d031c2562034a24e9034624b9031024860324247b032e2477030c24350316240c03282409032a2405030623a6032023940314238202f42372031a23450312233f030e232102f62313030a22fb031e22f7030222d1033622c702f822be031822bb030822a90300225e02e4224102fa222902c8221102ce21b402ec21ab02fc216e02e221650304212902fe211702e8211402da20f902e620f302f220d502ee20bd02d4209f02dc207502f0206f02d2206d02cc203302d8201002c21fc502ea1f9d02de1f7f02d01f7302be1f6402d61f4302b01f3b02e01f1902c41ed702bc1ea102b61e9902b21e8c02b81e7b02ba1e6f02c61e5f02ac1e2d02c01e21029e1dcf02aa1da2029c1d9c02ca1d7502a61d5402921d2502a41d0f02ae1cfd02a21cdf02b41ccd02961cc1028e1cbc02801ca0028a1c7f028c1c6402a01c5b02841c3702941c2b02901c2502a81c19026e1bea027c1bd4029a1bbf02761ba702781ba202981b8302821b7102861b47027a1b3602881b1d026a1b1102701af302661abd02741ab702601aa8026c1a69027e1a57025c1a4e02681a1b02581a09025419d0027219b5026219af025a19ad0248194c024e19350256190b025e18e3025018b3025218ae022c18a10244183e022e181d023a1806026417e1024217d5024c17b7023c17ab02181775023e1769024617510214174e0240174b0236173c0228172b0224171b024a170f021a170c021c1703022a16e2022616d90234166d020816650222164f021e16430230163b020c16340238162b021615f5023215b701fc1593022015890210156e020e15660206154502041541020015350202152f01f414eb01fa147b020a145d01ee142d01e6141001f0140d0212140301f213f701fe13cd01ec13bb01f813b501e813a601e4139b01f6138b01d8136101ea131d01de131301e0130201cc12ec01dc12e601d412cb01e212b901d2126201d0125001ca124d01d6123501c0121e01be121401da11f901c811d801bc11d601ce11ca01b011ac01ba119a01b8119301c2118101b6117601c6114201c4113901ae10fa01b410eb01aa10ca01a410af01ac10a701b210a001a8103101a6100e019a0ff001a20fe9019c0fcc019e0fcb01980fc801960fa801860f6201940f6001900f44018a0f2601a00f1701880f0301800eeb018e0edb017a0e8d018c0e8401920e3901700e2a01720e2701780e2201820e15016a0e1301740e0901760df7016e0deb01580de801840d9101520d7d017e0d6701680d5c017c0d55016c0d4901640d4301620d3d01600d1f014c0d0801420cc9015e0c6b01480c4d01500c4701560c3b014a0c2101660c1d01540bdf015c0bcf015a0bbd01460b9901440b93013e0b87014e0b69013a0b6101400b57011e0b4901320b27012c0b0a01360b09013c0afb012e0aeb012a0a8b01220a7301300a6a01340a5b01240a1901380a0d010a09f6011c09f5011609ef011209ea012009d7010409bd010e09b400f609ab011a099b0128095901180947010209390126092f0106092300f809180110091100fc090f011408f300e808e8010c08d500e608d000fa089300f40882010008640108085d00fe080f00e2080700f007b500ec07ad00f2078b00ee077700e0075c00e4074300de073800d606e600d806e300ce06d500ea06c500d406aa00dc06a700c6069f00da068f00d2068900c2068700cc067100c8065c00ba063b00c0063900c4062000d0061700b2060800a8060300b005fa00ca05e700be05bd00bc05ab00b6058d00ac058100ae056c00b4053300b8051e00a4050f00a0050900aa04f7009c04e300a604cd009a0470009e046500a204610094044f0098044d009604340090041f00920407008403f0008c03e7008e03cf008203a5008a039b00860393007e038f007603890088037b007203660074032900780317006e0311007a02fd007002f3008002e7006602d9007c02d5006402c7006c02ae006802ab006a02a8006202810060025e00560249005a0240005c023f0050022200540204005e01eb004801dc005801d9004a01af004401ac004c01aa0046019e004e019d00420173003e016b004001590034013b003a012b00360128003c01190032011100380105002e00f9003000ef002800d1002200c8002a00bf002c00ad0026009b001800800020007d001c007800240071001e006f0016005a001a00530014004b0012004a0010003f000e0029000c001e000a001d000800150006000f0004000900020006

private def decodePairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | count + 1, data =>
    let r := data &&& 0xFFFFFFFF
    (r &&& 0x1FFFF, r >>> 17) :: decodePairs count (data >>> 32)

private def chunkList : ℕ → List (ℕ × ℕ) → List (ℕ × List (ℕ × ℕ))
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, L =>
    let ch := L.take 64
    let base := match ch with | [] => 0 | x :: _ => x.1
    (base, ch) :: chunkList fuel (L.drop 64)

private def witnessChunks : List (ℕ × List (ℕ × ℕ)) :=
  chunkList 43 (decodePairs 2697 witnessData)

private def witnessPairs : List (ℕ × ℕ) :=
  witnessChunks.flatMap Prod.snd

private lemma shl_one_eq_pow (n : ℕ) : (1 <<< (17 * n)) = B ^ n := by
  rw [Nat.shiftLeft_eq, one_mul, B, ← Nat.pow_mul]

private lemma shl_val_eq_mul_pow (v n : ℕ) : (v <<< (17 * n)) = v * B ^ n := by
  rw [Nat.shiftLeft_eq, B, ← Nat.pow_mul]

private lemma pack_zero (base count : ℕ) : pack base count (fun _ => 0) = 0 := by
  unfold pack; simp

private lemma pack_congr {base count : ℕ} {f g : ℕ → ℕ} (h : ∀ j < count, f j = g j) :
    pack base count f = pack base count g := by
  unfold pack
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

private lemma pack_single (base count a v : ℕ) (ha : a < count) :
    v * base ^ a = pack base count (fun j => if j = a then v else 0) := by
  unfold pack
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr ha)]

private lemma pack_mul_const (base count c : ℕ) (f : ℕ → ℕ) :
    c * pack base count f = pack base count (fun j => c * f j) := by
  unfold pack
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private def apPackM (m start step : ℕ) : ℕ :=
  if start < m then
    let c := (m - 1 - start) / step + 1
    (((1 <<< (17 * (step * c))) - 1) / ((1 <<< (17 * step)) - 1)) <<< (17 * start)
  else 0

private lemma apPackM_eq_pack {m start step : ℕ} (hs : 1 ≤ step) :
    apPackM m start step = pack B m (fun j => if start ≤ j ∧ step ∣ (j - start) then 1 else 0) := by
  unfold apPackM
  by_cases hlt : start < m
  · rw [if_pos hlt]
    dsimp only
    set c := (m - 1 - start) / step + 1
    rw [shl_val_eq_mul_pow, shl_one_eq_pow, shl_one_eq_pow]
    have hBs : 2 ≤ B ^ step := by
      have hB2 : 2 ≤ B := by decide
      calc 2 ≤ B ^ 1 := by simpa using hB2
        _ ≤ B ^ step := Nat.pow_le_pow_right (by omega) hs
    rw [Nat.pow_mul, ← Nat.geomSum_eq hBs, Finset.sum_mul]
    unfold pack
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => start + t * step) ?hi ?hinj ?hsurj ?hval
    · intro t ht
      rw [Finset.mem_range] at ht
      have htle : t ≤ (m - 1 - start) / step := by omega
      have hmul : t * step ≤ m - 1 - start := by
        calc t * step ≤ ((m - 1 - start) / step) * step := Nat.mul_le_mul_right step htle
          _ ≤ m - 1 - start := Nat.div_mul_le_self _ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      refine ⟨t, ?_⟩
      rw [Nat.add_sub_cancel_left, Nat.mul_comm]
    · intro t1 _ t2 _ heq
      have hmul : t1 * step = t2 * step := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, hge, ⟨t, ht⟩⟩
      rw [Finset.mem_range] at hjr
      refine ⟨t, Finset.mem_range.mpr ?_, ?_⟩
      · have htmul : t * step ≤ m - 1 - start := by
          rw [Nat.mul_comm]
          omega
        have htdiv : t ≤ (m - 1 - start) / step := (Nat.le_div_iff_mul_le (by omega)).mpr htmul
        omega
      · rw [Nat.mul_comm]
        omega
    · intro t _
      rw [← Nat.pow_mul, ← pow_add]
      congr 1
      ring
  · rw [if_neg hlt]
    unfold pack
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have : ¬ (start ≤ j ∧ step ∣ (j - start)) := by omega
    simp [this]

private def foldApM (m : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  L.foldl (fun acc x => acc + apPackM m x.1 x.2) 0

private lemma foldApM_eq_pack (m : ℕ) (L : List (ℕ × ℕ)) (hs : ∀ x ∈ L, 1 ≤ x.2) :
    foldApM m L = pack B m (fun j => (L.filter fun x => decide (x.1 ≤ j ∧ x.2 ∣ (j - x.1))).length) := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ → ℕ),
      (∀ x ∈ L, 1 ≤ x.2) →
      L.foldl (fun acc x => acc + apPackM m x.1 x.2) (pack B m init) =
        pack B m (fun j => init j + (L.filter fun x => decide (x.1 ≤ j ∧ x.2 ∣ (j - x.1))).length) := by
    intro L
    induction L with
    | nil =>
      intro init _
      rw [List.foldl_nil]
      exact pack_congr (fun j _ => by simp)
    | cons x rest ih =>
      intro init hst
      simp only [List.foldl_cons]
      have hx1 : 1 ≤ x.2 := hst x (List.mem_cons_self ..)
      rw [apPackM_eq_pack hx1, pack_add]
      rw [ih _ (fun y hy => hst y (List.mem_cons_of_mem _ hy))]
      apply pack_congr
      intro j _
      simp only [List.filter_cons]
      by_cases hc : x.1 ≤ j ∧ x.2 ∣ (j - x.1)
      · simp [hc]; omega
      · simp [hc]
  unfold foldApM
  rw [← pack_zero B m, hgen L (fun _ => 0) hs]
  exact pack_congr (fun j _ => Nat.zero_add _)

private def packList (L : List ℕ) : ℕ :=
  L.foldl (fun acc j => acc + (1 <<< (17 * j))) 0

private lemma foldl_add_shift_eq (L : List ℕ) (init : ℕ) :
    L.foldl (fun acc j => acc + (1 <<< (17 * j))) init = init + packList L := by
  induction L generalizing init with
  | nil => simp [packList]
  | cons a rest ih =>
    simp only [packList, List.foldl_cons, Nat.zero_add]
    rw [ih, ih (1 <<< (17 * a)), Nat.add_assoc]

private lemma packList_append (L1 L2 : List ℕ) :
    packList (L1 ++ L2) = packList L1 + packList L2 := by
  unfold packList
  rw [List.foldl_append, foldl_add_shift_eq]
  rfl

private def packListShift (base : ℕ) (L : List ℕ) : ℕ :=
  (L.foldl (fun acc j => acc + (1 <<< (17 * (j - base)))) 0) <<< (17 * base)

private lemma packListShift_eq (base : ℕ) (L : List ℕ) (hge : ∀ j ∈ L, base ≤ j) :
    packListShift base L = packList L := by
  have hgen : ∀ (L : List ℕ) (init : ℕ), (∀ j ∈ L, base ≤ j) →
      (L.foldl (fun acc j => acc + (1 <<< (17 * (j - base)))) init) * B ^ base =
        L.foldl (fun acc j => acc + (1 <<< (17 * j))) (init * B ^ base) := by
    intro L
    induction L with
    | nil => intro init _; rfl
    | cons a rest ih =>
      intro init hge
      simp only [List.foldl_cons]
      have ha : base ≤ a := hge a (List.mem_cons_self ..)
      rw [ih _ (fun j hj => hge j (List.mem_cons_of_mem _ hj))]
      congr 1
      rw [Nat.add_mul, shl_one_eq_pow, shl_one_eq_pow, ← pow_add]
      congr 2
      omega
  unfold packListShift packList
  rw [shl_val_eq_mul_pow, hgen L 0 hge, Nat.zero_mul]

private lemma foldl_packListShift_eq (G : List (ℕ × List ℕ)) (hge : ∀ g ∈ G, ∀ j ∈ g.2, g.1 ≤ j) :
    G.foldl (fun acc g => acc + packListShift g.1 g.2) 0 = packList (G.flatMap Prod.snd) := by
  have hgen : ∀ (G : List (ℕ × List ℕ)) (init : ℕ), (∀ g ∈ G, ∀ j ∈ g.2, g.1 ≤ j) →
      G.foldl (fun acc g => acc + packListShift g.1 g.2) init = init + packList (G.flatMap Prod.snd) := by
    intro G
    induction G with
    | nil => intro init _; simp [packList]
    | cons g rest ih =>
      intro init hge
      simp only [List.foldl_cons, List.flatMap_cons]
      have hg : ∀ j ∈ g.2, g.1 ≤ j := hge g (List.mem_cons_self ..)
      rw [packListShift_eq g.1 g.2 hg]
      rw [ih _ (fun g' hg' => hge g' (List.mem_cons_of_mem _ hg'))]
      rw [packList_append, Nat.add_assoc]
  rw [hgen G 0 hge, Nat.zero_add]

private lemma packList_eq_pack (m : ℕ) (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ j ∈ L, j < m) :
    packList L = pack B m (fun j => if j ∈ L then 1 else 0) := by
  have hgen : ∀ (L : List ℕ) (init : ℕ → ℕ),
      L.Nodup → (∀ j ∈ L, j < m) →
      L.foldl (fun acc j => acc + (1 <<< (17 * j))) (pack B m init) =
        pack B m (fun j => init j + if j ∈ L then 1 else 0) := by
    intro L
    induction L with
    | nil =>
      intro init _ _
      rw [List.foldl_nil]
      exact pack_congr (fun j _ => by simp)
    | cons a rest ih =>
      intro init hnd hlt
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
      have ha_lt : a < m := hlt a (List.mem_cons_self ..)
      simp only [List.foldl_cons]
      have hsingle : (1 <<< (17 * a)) = pack B m (fun j => if j = a then 1 else 0) := by
        rw [shl_val_eq_mul_pow]
        exact pack_single B m a 1 ha_lt
      rw [hsingle, pack_add]
      rw [ih _ hnd_rest (fun j hj => hlt j (List.mem_cons_of_mem _ hj))]
      apply pack_congr
      intro j _
      by_cases hja : j = a
      · subst hja
        simp [ha_not]
      · simp [hja]
  unfold packList
  have hstep : L.foldl (fun acc j => acc + (1 <<< (17 * j))) 0 =
      L.foldl (fun acc j => acc + (1 <<< (17 * j))) (pack B m (fun _ => 0)) := by
    rw [pack_zero]
  rw [hstep, hgen L (fun _ => 0) hnd hlt]
  exact pack_congr (fun j _ => Nat.zero_add _)

private lemma equalLevel_div_eq (m level : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < m, f i < 2 ^ 16) (hl : level < 2 ^ 16) :
    equalLevelBits 16 m level (pack B m f) / 2 ^ 16 =
      pack B m (fun i => if f i = level then 1 else 0) := by
  have hB : B = 2 ^ (16 + 1) := rfl
  rw [hB, equalLevelBits_eq 16 m level f bound hl]
  have hmul : pack (2 ^ (16 + 1)) m (fun i => if f i = level then 2 ^ 16 else 0) =
      2 ^ 16 * pack (2 ^ (16 + 1)) m (fun i => if f i = level then 1 else 0) := by
    rw [pack_mul_const]
    exact pack_congr (fun i _ => by split <;> ring)
  rw [hmul, Nat.mul_div_cancel_left _ (by positivity)]

private def divWordG : ℕ :=
  foldApM M (smallPrimesG.map fun p => (0, p))

private def smallPrimesGPack : ℕ :=
  packList smallPrimesG

private def G_word : ℕ :=
  equalLevelBits 16 M 0 divWordG / 2 ^ 16 + smallPrimesGPack - B

private def primeDigit (q : ℕ) : ℕ := if q.Prime then 1 else 0

private lemma smallPrimesG_spec :
    smallPrimesG.Nodup ∧ (∀ p ∈ smallPrimesG, p.Prime ∧ p ≤ 293) ∧
    (∀ p : ℕ, p ≤ 305 → p.Prime → p ∈ smallPrimesG) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · have h : smallPrimesG.all (fun p => isPrimeFast p && decide (p ≤ 293)) = true := by decide +kernel
    intro p hp
    have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h p hp)
    exact ⟨(isPrimeFast_iff p).mp h1.1, of_decide_eq_true h1.2⟩
  · have h : (List.range 306).all (fun p => !(isPrimeFast p) || decide (p ∈ smallPrimesG)) = true := by decide +kernel
    intro p hle hp
    have h1 := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
    have hpf : isPrimeFast p = true := (isPrimeFast_iff p).mpr hp
    simp only [hpf, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    exact h1

private lemma G_word_eq_pack : G_word = pack B M primeDigit := by
  have hspec := smallPrimesG_spec
  have hpos : ∀ x ∈ smallPrimesG.map (fun p => (0, p)), 1 ≤ x.2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact (hspec.2.1 p hp).1.one_le
  have hdiv : divWordG = pack B M (fun q =>
      ((smallPrimesG.map fun p => (0, p)).filter fun x => decide (x.1 ≤ q ∧ x.2 ∣ (q - x.1))).length) :=
    foldApM_eq_pack M _ hpos
  set cnt : ℕ → ℕ := fun q =>
    ((smallPrimesG.map fun p => (0, p)).filter fun x => decide (x.1 ≤ q ∧ x.2 ∣ (q - x.1))).length
  have hcnt_lt : ∀ q < M, cnt q < 2 ^ 16 := by
    intro q _
    calc cnt q ≤ (smallPrimesG.map fun p => (0, p)).length := List.length_filter_le _ _
      _ = smallPrimesG.length := List.length_map ..
      _ < 2 ^ 16 := by decide
  have hcnt_zero : ∀ q < M, cnt q = 0 ↔ q = 1 ∨ (q.Prime ∧ 293 < q) := by
    intro q hq
    have hiff : cnt q = 0 ↔ ∀ p ∈ smallPrimesG, ¬ p ∣ q := by
      unfold cnt
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      constructor
      · intro h p hp hpd
        have hmem : (0, p) ∈ smallPrimesG.map (fun p => (0, p)) := List.mem_map.mpr ⟨p, hp, rfl⟩
        have hfalse := h (0, p) hmem
        simp [hpd] at hfalse
      · intro h x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        simp [h p hp]
    rw [hiff]
    constructor
    · intro hnd
      have hq0 : q ≠ 0 := by
        intro h0; subst h0
        exact hnd 2 (by decide) (dvd_zero 2)
      by_cases hq1 : q = 1
      · exact Or.inl hq1
      · right
        have hq2 : 2 ≤ q := by omega
        have hmf_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_dvd : q.minFac ∣ q := Nat.minFac_dvd q
        have hmf_gt : 305 < q.minFac := by
          by_contra hle
          exact hnd q.minFac (hspec.2.2 q.minFac (by omega) hmf_prime) hmf_dvd
        have hqprime : q.Prime := by
          by_contra hcomp
          have hsq := Nat.minFac_sq_le_self (by omega) hcomp
          have : 306 * 306 ≤ q := by nlinarith
          have : q < 93049 := hq
          omega
        refine ⟨hqprime, ?_⟩
        have : q.minFac = q := hqprime.minFac_eq
        omega
    · intro h p hp hpd
      have hpp := (hspec.2.1 p hp).1
      have hple := (hspec.2.1 p hp).2
      rcases h with rfl | ⟨hqp, hqgt⟩
      · have := Nat.le_of_dvd (by decide) hpd
        have := hpp.two_le
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpd
        omega
  have hlarge : equalLevelBits 16 M 0 divWordG / 2 ^ 16 =
      pack B M (fun q => if q = 1 ∨ (q.Prime ∧ 293 < q) then 1 else 0) := by
    rw [hdiv, equalLevel_div_eq M 0 cnt hcnt_lt (by decide)]
    exact pack_congr (fun q hq => by simp [hcnt_zero q hq])
  have hsmall : smallPrimesGPack = pack B M (fun q => if q ∈ smallPrimesG then 1 else 0) :=
    packList_eq_pack M smallPrimesG hspec.1 (fun p hp => by have := (hspec.2.1 p hp).2; dsimp [M]; omega)
  have hB1 : B = pack B M (fun q => if q = 1 then 1 else 0) := by
    have h1 : B = 1 * B ^ 1 := by ring
    rw [h1]
    exact pack_single B M 1 1 (by decide)
  have hsum : pack B M primeDigit + B = equalLevelBits 16 M 0 divWordG / 2 ^ 16 + smallPrimesGPack := by
    rw [hlarge, hsmall]
    conv_lhs => arg 2; rw [hB1]
    rw [pack_add, pack_add]
    apply pack_congr
    intro q hq
    by_cases hq1 : q = 1
    · subst hq1
      have h1n : (1 : ℕ) ∉ smallPrimesG := by decide
      simp [primeDigit, h1n, Nat.not_prime_one]
    · by_cases hqp : q.Prime
      · by_cases hgt : 293 < q
        · have hnot : q ∉ smallPrimesG := fun hm => by have := (hspec.2.1 q hm).2; omega
          simp [primeDigit, hq1, hqp, hgt, hnot]
        · have hmem : q ∈ smallPrimesG := hspec.2.2 q (by omega) hqp
          simp [primeDigit, hq1, hqp, hgt, hmem]
      · have hnot : q ∉ smallPrimesG := fun hm => hqp (hspec.2.1 q hm).1
        simp [primeDigit, hq1, hqp, hnot]
  unfold G_word
  rw [← hsum, Nat.add_sub_cancel]

private def omegaWord : ℕ :=
  foldApM M (oddPrimePows431.map fun q => ((q - 1) / 2, q))

private def oddPrimes431Pack : ℕ :=
  packList (oddPrimes431.map fun p => (p - 1) / 2)

private def oddSmallSemisGroups : List (ℕ × List ℕ) :=
  oddPrimes431.map fun p =>
    ((p * p - 1) / 2, (oddPrimes431.filter fun q => decide (p ≤ q ∧ p * q < 186098)).map fun q => (p * q - 1) / 2)

private def oddSmallSemisIdx : List ℕ :=
  oddSmallSemisGroups.flatMap Prod.snd

private def oddSmallSemisPack : ℕ :=
  oddSmallSemisGroups.foldl (fun acc g => acc + packListShift g.1 g.2) 0

private def P_odd_word : ℕ :=
  equalLevelBits 16 M 0 omegaWord / 2 ^ 16 + oddPrimes431Pack - 1

private def F_word : ℕ :=
  equalLevelBits 16 M 1 omegaWord / 2 ^ 16 + oddSmallSemisPack - oddPrimes431Pack

private def oddPrimeDigit (j : ℕ) : ℕ := if (2 * j + 1).Prime then 1 else 0

private def oddSemiDigit (j : ℕ) : ℕ :=
  if ArithmeticFunction.cardFactors (2 * j + 1) = 2 then 1 else 0

private lemma oddPrimes431_spec :
    oddPrimes431.Nodup ∧ (∀ p ∈ oddPrimes431, p.Prime ∧ Odd p ∧ p ≤ 431) ∧
    (∀ p : ℕ, p ≤ 431 → p.Prime → Odd p → p ∈ oddPrimes431) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · have h : oddPrimes431.all (fun p => isPrimeFast p && decide (p % 2 = 1 ∧ p ≤ 431)) = true := by decide +kernel
    intro p hp
    have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h p hp)
    have h2 := of_decide_eq_true h1.2
    exact ⟨(isPrimeFast_iff p).mp h1.1, Nat.odd_iff.mpr h2.1, h2.2⟩
  · have h : (List.range 432).all (fun p => !(isPrimeFast p) || (p % 2 != 1) || decide (p ∈ oddPrimes431)) = true := by decide +kernel
    intro p hle hp hodd
    have h1 := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
    have hpf : isPrimeFast p = true := (isPrimeFast_iff p).mpr hp
    have hm : p % 2 = 1 := Nat.odd_iff.mp hodd
    simp only [hpf, hm, Bool.not_true, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h1
    exact h1

private def checkPowsFrom (p acc : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if 186098 ≤ acc then true else decide (acc ∈ oddPrimePows431) && checkPowsFrom p (acc * p) fuel

private lemma checkPowsFrom_sound (p : ℕ) (hp : 1 ≤ p) : ∀ (fuel e : ℕ),
    checkPowsFrom p (p ^ e) fuel = true →
    ∀ d : ℕ, d < fuel → p ^ (e + d) < 186098 → p ^ (e + d) ∈ oddPrimePows431 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ d hd; omega
  | succ f ih =>
    intro e h d hd hlt
    unfold checkPowsFrom at h
    by_cases hge : 186098 ≤ p ^ e
    · have : p ^ e ≤ p ^ (e + d) := Nat.pow_le_pow_right hp (by omega)
      omega
    · rw [if_neg hge, Bool.and_eq_true, decide_eq_true_eq] at h
      cases d with
      | zero => simpa using h.1
      | succ d' =>
        have hstep : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
        rw [hstep] at h
        have hmem := ih (e + 1) h.2 d' (by omega) (by rw [show e + 1 + d' = e + (d' + 1) by omega]; exact hlt)
        rwa [show e + 1 + d' = e + (d' + 1) by omega] at hmem

private lemma oddPrimePows431_spec :
    oddPrimePows431.Nodup ∧
    (∀ q ∈ oddPrimePows431, Odd q ∧ 3 ≤ q ∧ q < 186098) ∧
    (∀ p ∈ oddPrimes431, ∀ e : ℕ, 1 ≤ e → p ^ e < 186098 → p ^ e ∈ oddPrimePows431) ∧
    (∀ q ∈ oddPrimePows431, ∃ p ∈ oddPrimes431, ∃ e : ℕ, 1 ≤ e ∧ q = p ^ e) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · have h : oddPrimePows431.all (fun q => decide (q % 2 = 1 ∧ 3 ≤ q ∧ q < 186098)) = true := by decide +kernel
    intro q hq
    have := of_decide_eq_true (List.all_eq_true.mp h q hq)
    exact ⟨Nat.odd_iff.mpr this.1, this.2.1, this.2.2⟩
  · have h : oddPrimes431.all (fun p => checkPowsFrom p p 11) = true := by decide +kernel
    intro p hp e he1 hlt
    have hp3 : 3 ≤ p := by
      have := (oddPrimes431_spec.2.1 p hp).1.two_le
      have := Nat.odd_iff.mp (oddPrimes431_spec.2.1 p hp).2.1
      omega
    have he12 : e < 12 := by
      by_contra hge
      have hpow : 3 ^ 12 ≤ p ^ e := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_left hp3 e)
      have : 3 ^ 12 = 531441 := by decide
      omega
    have hchk : checkPowsFrom p (p ^ 1) 11 = true := by
      simpa using List.all_eq_true.mp h p hp
    have hmem := checkPowsFrom_sound p (by omega) 11 1 hchk (e - 1) (by omega) (by rw [show 1 + (e - 1) = e by omega]; exact hlt)
    rwa [show 1 + (e - 1) = e by omega] at hmem
  · have heq : oddPrimePows431 = oddPrimePowWitness.map (fun pe => pe.1 ^ pe.2) := by decide +kernel
    have hok : oddPrimePowWitness.all (fun pe => decide (pe.1 ∈ oddPrimes431 ∧ 1 ≤ pe.2)) = true := by decide +kernel
    intro q hq
    rw [heq] at hq
    rcases List.mem_map.mp hq with ⟨pe, hpe, rfl⟩
    have h1 := of_decide_eq_true (List.all_eq_true.mp hok pe hpe)
    exact ⟨pe.1, h1.1, pe.2, h1.2, rfl⟩

private lemma odd_dvd_iff_ap {q j : ℕ} (hq : Odd q) :
    q ∣ (2 * j + 1) ↔ (q - 1) / 2 ≤ j ∧ q ∣ (j - (q - 1) / 2) := by
  rcases hq with ⟨r, rfl⟩
  have hhalf : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hhalf]
  constructor
  · intro hd
    have hjr : r ≤ j := by
      have hpos : 0 < 2 * j + 1 := by omega
      have hle := Nat.le_of_dvd hpos hd
      omega
    refine ⟨hjr, ?_⟩
    have hsub : 2 * (j - r) = (2 * j + 1) - (2 * r + 1) := by omega
    have hd2 : (2 * r + 1) ∣ 2 * (j - r) := by
      rw [hsub]
      exact Nat.dvd_sub hd (dvd_refl _)
    have hcop : Nat.Coprime (2 * r + 1) 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact hcop.dvd_of_dvd_mul_left hd2
  · rintro ⟨hjr, ⟨t, ht⟩⟩
    refine ⟨2 * t + 1, ?_⟩
    have hj : j = r + (2 * r + 1) * t := by omega
    calc 2 * j + 1 = 2 * (r + (2 * r + 1) * t) + 1 := by rw [hj]
      _ = (2 * r + 1) * (2 * t + 1) := by ring

private lemma minFac_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : (p ^ e).minFac = p := by
  have hne : p ^ e ≠ 1 := by
    have h2 : 2 ≤ p := hp.two_le
    have hle : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he
    omega
  have hmf_p : (p ^ e).minFac.Prime := Nat.minFac_prime hne
  have hmf_d : (p ^ e).minFac ∣ p ^ e := Nat.minFac_dvd (p ^ e)
  exact (Nat.prime_dvd_prime_iff_eq hmf_p hp).mp (hmf_p.dvd_of_dvd_pow hmf_d)

private lemma smallOmega_eq_sum_factorization {s : ℕ} (hodd : Odd s) (hs : s < 186098) :
    ((oddPrimePows431.map fun q => ((q - 1) / 2, q)).filter
      fun x => decide (x.1 ≤ (s - 1) / 2 ∧ x.2 ∣ ((s - 1) / 2 - x.1))).length =
    ∑ p ∈ oddPrimes431.toFinset, s.factorization p := by
  have hs_eq : 2 * ((s - 1) / 2) + 1 = s := by
    rcases hodd with ⟨r, rfl⟩; omega
  have hs0 : s ≠ 0 := by rcases hodd with ⟨r, rfl⟩; omega
  have hpow := oddPrimePows431_spec
  have h1 : ((oddPrimePows431.map fun q => ((q - 1) / 2, q)).filter
      fun x => decide (x.1 ≤ (s - 1) / 2 ∧ x.2 ∣ ((s - 1) / 2 - x.1))).length =
      (oddPrimePows431.filter fun q => decide (q ∣ s)).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro q hq
    have hqodd := (hpow.2.1 q hq).1
    have hiff := odd_dvd_iff_ap (j := (s - 1) / 2) hqodd
    rw [hs_eq] at hiff
    simp [hiff]
  rw [h1]
  have hnd_filt : (oddPrimePows431.filter fun q => decide (q ∣ s)).Nodup :=
    hpow.1.filter _
  rw [← List.toFinset_card_of_nodup hnd_filt]
  generalize hS_eq : (oddPrimePows431.filter fun q => decide (q ∣ s)).toFinset = S
  generalize hP_eq : oddPrimes431.toFinset = P431
  have hS_iff : ∀ q : ℕ, q ∈ S ↔ q ∈ oddPrimePows431 ∧ q ∣ s := by
    intro q
    rw [← hS_eq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have hP_iff : ∀ p : ℕ, p ∈ P431 ↔ p ∈ oddPrimes431 := by
    intro p
    rw [← hP_eq, List.mem_toFinset]
  have hbij : S.card = (P431.sigma fun p => Finset.Icc 1 (s.factorization p)).card := by
    refine Finset.card_bij'
      (fun q _ => ⟨q.minFac, q.factorization q.minFac⟩)
      (fun pe _ => pe.1 ^ pe.2) ?hf ?hb ?hl ?hr
    · intro q hq
      rcases (hS_iff q).mp hq with ⟨hq_mem, hdvd⟩
      rcases hpow.2.2.2 q hq_mem with ⟨p, hp, e, he1, rfl⟩
      have hpp := (oddPrimes431_spec.2.1 p hp).1
      have hmf : (p ^ e).minFac = p := minFac_prime_pow hpp he1
      have hfac : (p ^ e).factorization p = e := by
        rw [hpp.factorization_pow, Finsupp.single_eq_same]
      have hele : e ≤ s.factorization p := (hpp.pow_dvd_iff_le_factorization hs0).mp hdvd
      refine Finset.mem_sigma.mpr ?_
      dsimp only
      rw [hmf, hfac]
      exact ⟨(hP_iff p).mpr hp, Finset.mem_Icc.mpr ⟨he1, hele⟩⟩
    · intro pe hpe
      rcases Finset.mem_sigma.mp hpe with ⟨hp, he⟩
      have hp' := (hP_iff pe.1).mp hp
      have hpp := (oddPrimes431_spec.2.1 pe.1 hp').1
      rcases Finset.mem_Icc.mp he with ⟨he1, hele⟩
      have hdvd : pe.1 ^ pe.2 ∣ s := (hpp.pow_dvd_iff_le_factorization hs0).mpr hele
      have hlt : pe.1 ^ pe.2 < 186098 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hdvd) hs
      exact (hS_iff _).mpr ⟨hpow.2.2.1 pe.1 hp' pe.2 he1 hlt, hdvd⟩
    · intro q hq
      rcases (hS_iff q).mp hq with ⟨hq_mem, _⟩
      rcases hpow.2.2.2 q hq_mem with ⟨p, hp, e, he1, rfl⟩
      have hpp := (oddPrimes431_spec.2.1 p hp).1
      have hmf : (p ^ e).minFac = p := minFac_prime_pow hpp he1
      have hfac : (p ^ e).factorization p = e := by
        rw [hpp.factorization_pow, Finsupp.single_eq_same]
      dsimp only
      rw [hmf, hfac]
    · intro pe hpe
      rcases Finset.mem_sigma.mp hpe with ⟨hp, he⟩
      have hp' := (hP_iff pe.1).mp hp
      have hpp := (oddPrimes431_spec.2.1 pe.1 hp').1
      rcases Finset.mem_Icc.mp he with ⟨he1, _⟩
      have hmf : (pe.1 ^ pe.2).minFac = pe.1 := minFac_prime_pow hpp he1
      have hfac : (pe.1 ^ pe.2).factorization pe.1 = pe.2 := by
        rw [hpp.factorization_pow, Finsupp.single_eq_same]
      ext
      · exact hmf
      · dsimp only; rw [hmf, hfac]
  rw [hbij, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  simp

private lemma odd_omega_split {s : ℕ} (hodd : Odd s) (hs : s < 186098) :
    let sm := ∑ p ∈ oddPrimes431.toFinset, s.factorization p
    (sm = 0 ↔ s = 1 ∨ (s.Prime ∧ 431 < s)) ∧
    (sm = 1 ↔ (s ∈ oddPrimes431) ∨ (ArithmeticFunction.cardFactors s = 2 ∧ ∃ q : ℕ, q.Prime ∧ 431 < q ∧ q ∣ s)) := by
  intro sm
  have hs0 : s ≠ 0 := by rcases hodd with ⟨r, rfl⟩; omega
  have hcf : ArithmeticFunction.cardFactors s = ∑ p ∈ s.primeFactors, s.factorization p := by
    have hprod : ∏ p ∈ s.primeFactors, p ^ s.factorization p = s := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hs0
    conv_lhs => rw [← hprod]
    have hne : ∀ p ∈ s.primeFactors, p ^ s.factorization p ≠ 0 := fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hcf_prod : ∀ (T : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ T, f p ≠ 0) →
        ArithmeticFunction.cardFactors (∏ p ∈ T, f p) = ∑ p ∈ T, ArithmeticFunction.cardFactors (f p) := by
      intro T f hf
      classical
      induction T using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
            ArithmeticFunction.cardFactors_mul (hf a (Finset.mem_insert_self ..))
              (Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
            ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
    rw [hcf_prod s.primeFactors (fun p => p ^ s.factorization p) hne]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime (Nat.prime_of_mem_primeFactors hp), mul_one]
  have hsmall_sub : s.primeFactors.filter (· ≤ 431) ⊆ oddPrimes431.toFinset := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpd := Nat.dvd_of_mem_primeFactors hpf
    have hpodd : Odd p := by
      rcases hodd with ⟨r, rfl⟩
      by_contra hev
      have h2 : 2 ∣ p := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
      have h2s : 2 ∣ 2 * r + 1 := h2.trans hpd
      omega
    exact List.mem_toFinset.mpr (oddPrimes431_spec.2.2 p hle hpp hpodd)
  have hsm_eq : sm = ∑ p ∈ s.primeFactors.filter (· ≤ 431), s.factorization p := by
    dsimp [sm]
    symm
    apply Finset.sum_subset hsmall_sub
    intro p hp hnot
    by_cases hpf : p ∈ s.primeFactors
    · have hle := (oddPrimes431_spec.2.1 p (List.mem_toFinset.mp hp)).2.2
      exact (hnot (Finset.mem_filter.mpr ⟨hpf, hle⟩)).elim
    · exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  set lgSet := s.primeFactors.filter (fun p => ¬ p ≤ 431)
  have hsplit : ArithmeticFunction.cardFactors s = sm + ∑ p ∈ lgSet, s.factorization p := by
    rw [hcf, hsm_eq, ← Finset.sum_filter_add_sum_filter_not s.primeFactors (· ≤ 431)]
  have hlg_card : lgSet.card ≤ 1 := by
    by_contra h2
    have hge2 : 1 < lgSet.card := by omega
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp hge2
    rcases Finset.mem_filter.mp hp1 with ⟨hpf1, hgt1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hpf2, hgt2⟩
    have hpp1 := Nat.prime_of_mem_primeFactors hpf1
    have hpp2 := Nat.prime_of_mem_primeFactors hpf2
    have hd1 := Nat.dvd_of_mem_primeFactors hpf1
    have hd2 := Nat.dvd_of_mem_primeFactors hpf2
    have hcop : Nat.Coprime p1 p2 := (Nat.coprime_primes hpp1 hpp2).mpr hne
    have hmul := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hmul
    have : 432 * 432 ≤ p1 * p2 := by nlinarith
    omega
  have hlg_val : ∀ p ∈ lgSet, s.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hgt⟩
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpos : 1 ≤ s.factorization p := hpp.factorization_pos_of_dvd hs0 (Nat.dvd_of_mem_primeFactors hpf)
    have hlt2 : s.factorization p < 2 := by
      by_contra hge2
      have hsq : p ^ 2 ∣ s := (hpp.pow_dvd_iff_le_factorization hs0).mpr (by omega)
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hsq
      have : 432 * 432 ≤ p ^ 2 := by nlinarith
      omega
    omega
  have hlg_sum : ∑ p ∈ lgSet, s.factorization p = lgSet.card := by
    calc ∑ p ∈ lgSet, s.factorization p = ∑ p ∈ lgSet, 1 := Finset.sum_congr rfl hlg_val
      _ = lgSet.card := by simp
  rw [hlg_sum] at hsplit
  constructor
  · constructor
    · intro hsm0
      by_cases hs1 : s = 1
      · exact Or.inl hs1
      · right
        have hcf_pos : 1 ≤ ArithmeticFunction.cardFactors s := by
          have : 0 < s.primeFactorsList.length := by
            rw [List.length_pos_iff_ne_nil]
            intro hnil
            have := Nat.prod_primeFactorsList hs0
            rw [hnil, List.prod_nil] at this
            exact hs1 this.symm
          rw [ArithmeticFunction.cardFactors_apply]
          omega
        have hlg1 : lgSet.card = 1 := by omega
        have hcf1 : ArithmeticFunction.cardFactors s = 1 := by omega
        have hsp : s.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcf1
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hlg1
        have hqmem : q ∈ lgSet := by rw [hq]; exact Finset.mem_singleton_self q
        rcases Finset.mem_filter.mp hqmem with ⟨hqpf, hqgt⟩
        have hqp := Nat.prime_of_mem_primeFactors hqpf
        have hqd := Nat.dvd_of_mem_primeFactors hqpf
        have hqs : q = s := (Nat.prime_dvd_prime_iff_eq hqp hsp).mp hqd
        exact ⟨hsp, by omega⟩
    · intro h
      rcases h with rfl | ⟨hsp, hgt⟩
      · simp [sm]
      · rw [hsm_eq]
        apply Finset.sum_eq_zero
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
        have hpp := Nat.prime_of_mem_primeFactors hpf
        have hpd := Nat.dvd_of_mem_primeFactors hpf
        have := (Nat.prime_dvd_prime_iff_eq hpp hsp).mp hpd
        omega
  · constructor
    · intro hsm1
      by_cases hlg0 : lgSet.card = 0
      · left
        have hcf1 : ArithmeticFunction.cardFactors s = 1 := by omega
        have hsp : s.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcf1
        have hle : s ≤ 431 := by
          by_contra hgt
          have hmem : s ∈ lgSet := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hsp, dvd_refl s, hs0⟩, hgt⟩
          have : 0 < lgSet.card := Finset.card_pos.mpr ⟨s, hmem⟩
          omega
        exact oddPrimes431_spec.2.2 s hle hsp hodd
      · right
        have hlg1 : lgSet.card = 1 := by omega
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hlg1
        have hqmem : q ∈ lgSet := by rw [hq]; exact Finset.mem_singleton_self q
        rcases Finset.mem_filter.mp hqmem with ⟨hqpf, hqgt⟩
        exact ⟨by omega, q, Nat.prime_of_mem_primeFactors hqpf, by omega, Nat.dvd_of_mem_primeFactors hqpf⟩
    · intro h
      rcases h with hs_mem | ⟨hcf2, q, hqp, hqgt, hqd⟩
      · have hsp := (oddPrimes431_spec.2.1 s hs_mem).1
        have hcf1 : ArithmeticFunction.cardFactors s = 1 := ArithmeticFunction.cardFactors_apply_prime hsp
        have hlg0 : lgSet.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hgt
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          have hps : p = s := (Nat.prime_dvd_prime_iff_eq hpp hsp).mp hpd
          have hle := (oddPrimes431_spec.2.1 s hs_mem).2.2
          omega
        omega
      · have hqmem : q ∈ lgSet := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, hs0⟩, by omega⟩
        have hlg1 : lgSet.card = 1 := by
          have : 1 ≤ lgSet.card := Finset.card_pos.mpr ⟨q, hqmem⟩
          omega
        omega

private lemma oddSmallSemisIdx_eq_flatMap :
    oddSmallSemisIdx = oddPrimes431.flatMap (fun p =>
      (oddPrimes431.filter fun q => decide (p ≤ q ∧ p * q < 186098)).map fun q => (p * q - 1) / 2) := by
  unfold oddSmallSemisIdx oddSmallSemisGroups
  rw [List.flatMap_map]

private lemma oddSmallSemisIdx_spec :
    oddSmallSemisIdx.Nodup ∧
    (∀ j ∈ oddSmallSemisIdx, j < M) ∧
    (∀ j < M, j ∈ oddSmallSemisIdx ↔
      ArithmeticFunction.cardFactors (2 * j + 1) = 2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (2 * j + 1) → q ≤ 431) := by
  have hmem : ∀ j : ℕ, j ∈ oddSmallSemisIdx ↔
      ∃ p ∈ oddPrimes431, ∃ q ∈ oddPrimes431, p ≤ q ∧ p * q < 186098 ∧ (p * q - 1) / 2 = j := by
    intro j
    rw [oddSmallSemisIdx_eq_flatMap]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, q, ⟨hq, hpq, hlt⟩, rfl⟩
      exact ⟨p, hp, q, hq, hpq, hlt, rfl⟩
    · rintro ⟨p, hp, q, hq, hpq, hlt, rfl⟩
      exact ⟨p, hp, q, ⟨hq, hpq, hlt⟩, rfl⟩
  have hnd : oddSmallSemisIdx.Nodup := by
    rw [oddSmallSemisIdx_eq_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      apply List.Nodup.map_on
      · intro q1 hq1 q2 hq2 heq
        have hq1' := (List.mem_filter.mp hq1).1
        have hq2' := (List.mem_filter.mp hq2).1
        have hodd1 : Odd (p * q1) := (oddPrimes431_spec.2.1 p hp).2.1.mul (oddPrimes431_spec.2.1 q1 hq1').2.1
        have hodd2 : Odd (p * q2) := (oddPrimes431_spec.2.1 p hp).2.1.mul (oddPrimes431_spec.2.1 q2 hq2').2.1
        have hmul : p * q1 = p * q2 := by
          rcases hodd1 with ⟨r1, hr1⟩
          rcases hodd2 with ⟨r2, hr2⟩
          omega
        exact Nat.eq_of_mul_eq_mul_left (oddPrimes431_spec.2.1 p hp).1.pos hmul
      · exact oddPrimes431_spec.1.filter _
    · apply List.Pairwise.imp_of_mem _ oddPrimes431_spec.1
      intro p1 p2 hp1 hp2 hne j hj1 hj2
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hj1 hj2
      rcases hj1 with ⟨q1, ⟨hq1, hp1q1, _⟩, rfl⟩
      rcases hj2 with ⟨q2, ⟨hq2, hp2q2, _⟩, heq⟩
      have hpp1 := (oddPrimes431_spec.2.1 p1 hp1).1
      have hpp2 := (oddPrimes431_spec.2.1 p2 hp2).1
      have hpq1 := (oddPrimes431_spec.2.1 q1 hq1).1
      have hpq2 := (oddPrimes431_spec.2.1 q2 hq2).1
      have hodd1 : Odd (p1 * q1) := (oddPrimes431_spec.2.1 p1 hp1).2.1.mul (oddPrimes431_spec.2.1 q1 hq1).2.1
      have hodd2 : Odd (p2 * q2) := (oddPrimes431_spec.2.1 p2 hp2).2.1.mul (oddPrimes431_spec.2.1 q2 hq2).2.1
      have hmul : p1 * q1 = p2 * q2 := by
        rcases hodd1 with ⟨r1, hr1⟩
        rcases hodd2 with ⟨r2, hr2⟩
        omega
      have hdvd : p1 ∣ p2 * q2 := hmul ▸ dvd_mul_right p1 q1
      rcases hpp1.dvd_mul.mp hdvd with h1 | h2
      · exact hne ((Nat.prime_dvd_prime_iff_eq hpp1 hpp2).mp h1)
      · have hp1q2 : p1 = q2 := (Nat.prime_dvd_prime_iff_eq hpp1 hpq2).mp h2
        have hq1p2 : q1 = p2 := by
          rw [hp1q2, Nat.mul_comm] at hmul
          exact Nat.eq_of_mul_eq_mul_right hpq2.pos hmul
        omega
  refine ⟨hnd, ?_, ?_⟩
  · intro j hj
    rcases (hmem j).mp hj with ⟨p, _, q, _, _, hlt, rfl⟩
    dsimp [M]; omega
  · intro j hj
    rw [hmem j]
    constructor
    · rintro ⟨p, hp, q, hq, _, _, heq⟩
      have hpp := (oddPrimes431_spec.2.1 p hp).1
      have hpq := (oddPrimes431_spec.2.1 q hq).1
      have hodd : Odd (p * q) := (oddPrimes431_spec.2.1 p hp).2.1.mul (oddPrimes431_spec.2.1 q hq).2.1
      have hmul : p * q = 2 * j + 1 := by rcases hodd with ⟨r, hr⟩; omega
      rw [← hmul]
      refine ⟨?_, ?_⟩
      · rw [ArithmeticFunction.cardFactors_mul hpp.ne_zero hpq.ne_zero,
            ArithmeticFunction.cardFactors_apply_prime hpp,
            ArithmeticFunction.cardFactors_apply_prime hpq]
      · intro r hr hrd
        rcases hr.dvd_mul.mp hrd with h1 | h2
        · rw [(Nat.prime_dvd_prime_iff_eq hr hpp).mp h1]
          exact (oddPrimes431_spec.2.1 p hp).2.2
        · rw [(Nat.prime_dvd_prime_iff_eq hr hpq).mp h2]
          exact (oddPrimes431_spec.2.1 q hq).2.2
    · rintro ⟨hcf2, hle431⟩
      have hlen : (2 * j + 1).primeFactorsList.length = 2 := by
        simpa [ArithmeticFunction.cardFactors_apply] using hcf2
      rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
      have hprod : a * b = 2 * j + 1 := by
        have hp := Nat.prod_primeFactorsList (by omega : 2 * j + 1 ≠ 0)
        rw [hab] at hp
        simpa using hp
      have ha_prime : a.Prime := Nat.prime_of_mem_primeFactorsList (hab ▸ List.mem_cons_self ..)
      have hb_prime : b.Prime := Nat.prime_of_mem_primeFactorsList (hab ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have ha_le : a ≤ 431 := hle431 a ha_prime (hprod ▸ dvd_mul_right a b)
      have hb_le : b ≤ 431 := hle431 b hb_prime (hprod ▸ dvd_mul_left b a)
      have ha_odd : Odd a := by
        by_contra hev
        have h2a : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
        have h2s : 2 ∣ 2 * j + 1 := h2a.trans (hprod ▸ dvd_mul_right a b)
        omega
      have hb_odd : Odd b := by
        by_contra hev
        have h2b : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
        have h2s : 2 ∣ 2 * j + 1 := h2b.trans (hprod ▸ dvd_mul_left b a)
        omega
      have ha_mem := oddPrimes431_spec.2.2 a ha_le ha_prime ha_odd
      have hb_mem := oddPrimes431_spec.2.2 b hb_le hb_prime hb_odd
      rcases le_total a b with h | h
      · exact ⟨a, ha_mem, b, hb_mem, h, by dsimp [M] at hj; omega, by omega⟩
      · exact ⟨b, hb_mem, a, ha_mem, h, by dsimp [M] at hj; rw [Nat.mul_comm]; omega, by rw [Nat.mul_comm]; omega⟩

private lemma P_odd_and_F_eq_pack :
    P_odd_word = pack B M oddPrimeDigit ∧ F_word = pack B M oddSemiDigit := by
  have hpow := oddPrimePows431_spec
  have hpos : ∀ x ∈ oddPrimePows431.map (fun q => ((q - 1) / 2, q)), 1 ≤ x.2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have := (hpow.2.1 q hq).2.1
    omega
  have hom : omegaWord = pack B M (fun j =>
      ((oddPrimePows431.map fun q => ((q - 1) / 2, q)).filter
        fun x => decide (x.1 ≤ j ∧ x.2 ∣ (j - x.1))).length) :=
    foldApM_eq_pack M _ hpos
  set smf : ℕ → ℕ := fun j => ∑ p ∈ oddPrimes431.toFinset, (2 * j + 1).factorization p
  have hom2 : omegaWord = pack B M smf := by
    rw [hom]
    apply pack_congr
    intro j hj
    have h := smallOmega_eq_sum_factorization (s := 2 * j + 1) ⟨j, rfl⟩ (by dsimp [M] at hj; omega)
    have hhalf : (2 * j + 1 - 1) / 2 = j := by omega
    rw [hhalf] at h
    exact h
  have hsm_lt : ∀ j < M, smf j < 2 ^ 16 := by
    intro j hj
    have h := smallOmega_eq_sum_factorization (s := 2 * j + 1) ⟨j, rfl⟩ (by dsimp [M] at hj; omega)
    dsimp only [smf]
    rw [← h]
    calc _ ≤ (oddPrimePows431.map fun q => ((q - 1) / 2, q)).length := List.length_filter_le _ _
      _ = oddPrimePows431.length := List.length_map ..
      _ < 2 ^ 16 := by decide +kernel
  have hnd_op : (oddPrimes431.map fun p => (p - 1) / 2).Nodup := by
    apply List.Nodup.map_on _ oddPrimes431_spec.1
    intro p1 hp1 p2 hp2 heq
    have h1 := (oddPrimes431_spec.2.1 p1 hp1).2.1
    have h2 := (oddPrimes431_spec.2.1 p2 hp2).2.1
    rcases h1 with ⟨r1, rfl⟩
    rcases h2 with ⟨r2, rfl⟩
    omega
  have hop_pack : oddPrimes431Pack = pack B M (fun j => if 2 * j + 1 ∈ oddPrimes431 then 1 else 0) := by
    unfold oddPrimes431Pack
    rw [packList_eq_pack M _ hnd_op]
    · apply pack_congr
      intro j _
      have hiff : j ∈ oddPrimes431.map (fun p => (p - 1) / 2) ↔ 2 * j + 1 ∈ oddPrimes431 := by
        simp only [List.mem_map]
        constructor
        · rintro ⟨p, hp, rfl⟩
          rcases (oddPrimes431_spec.2.1 p hp).2.1 with ⟨r, rfl⟩
          have : 2 * ((2 * r + 1 - 1) / 2) + 1 = 2 * r + 1 := by omega
          rwa [this]
        · intro hmem
          exact ⟨2 * j + 1, hmem, by omega⟩
      simp [hiff]
    · intro j hj
      rcases List.mem_map.mp hj with ⟨p, hp, rfl⟩
      have := (oddPrimes431_spec.2.1 p hp).2.2
      dsimp [M]; omega
  have hsemi_groups_ge : ∀ g ∈ oddSmallSemisGroups, ∀ j ∈ g.2, g.1 ≤ j := by
    intro g hg j hj
    unfold oddSmallSemisGroups at hg
    rcases List.mem_map.mp hg with ⟨p, _, rfl⟩
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
    rcases hj with ⟨q, ⟨_, hpq, _⟩, rfl⟩
    have hmul : p * p ≤ p * q := Nat.mul_le_mul_left p hpq
    omega
  have hsemi_pack : oddSmallSemisPack = pack B M (fun j => if j ∈ oddSmallSemisIdx then 1 else 0) := by
    unfold oddSmallSemisPack
    rw [foldl_packListShift_eq oddSmallSemisGroups hsemi_groups_ge]
    exact packList_eq_pack M _ oddSmallSemisIdx_spec.1 oddSmallSemisIdx_spec.2.1
  constructor
  · have h1pack : (1 : ℕ) = pack B M (fun j => if j = 0 then 1 else 0) := by
      have h1 : (1 : ℕ) = 1 * B ^ 0 := by ring
      rw [h1]
      exact pack_single B M 0 1 (by decide)
    have hsum : pack B M oddPrimeDigit + 1 = equalLevelBits 16 M 0 omegaWord / 2 ^ 16 + oddPrimes431Pack := by
      rw [hom2, equalLevel_div_eq M 0 smf hsm_lt (by decide), hop_pack]
      conv_lhs => arg 2; rw [h1pack]
      rw [pack_add, pack_add]
      apply pack_congr
      intro j hj
      have hsp := (odd_omega_split (s := 2 * j + 1) ⟨j, rfl⟩ (by dsimp [M] at hj; omega)).1
      by_cases hj0 : j = 0
      · subst hj0
        have h1not : (1 : ℕ) ∉ oddPrimes431 := by decide
        have hsm0 : smf 0 = 0 := hsp.mpr (Or.inl rfl)
        simp [oddPrimeDigit, h1not, hsm0, Nat.not_prime_one]
      · by_cases hp : (2 * j + 1).Prime
        · by_cases hgt : 431 < 2 * j + 1
          · have hsm0 : smf j = 0 := hsp.mpr (Or.inr ⟨hp, hgt⟩)
            have hnot : 2 * j + 1 ∉ oddPrimes431 := fun hm => by
              have := (oddPrimes431_spec.2.1 _ hm).2.2; omega
            simp [oddPrimeDigit, hj0, hp, hsm0, hnot]
          · have hmem : 2 * j + 1 ∈ oddPrimes431 := oddPrimes431_spec.2.2 _ (by omega) hp ⟨j, rfl⟩
            have hsmne : smf j ≠ 0 := by intro h0; rcases hsp.mp h0 with h1 | ⟨_, hgt2⟩ <;> omega
            simp [oddPrimeDigit, hj0, hp, hsmne, hmem]
        · have hnot : 2 * j + 1 ∉ oddPrimes431 := fun hm => hp (oddPrimes431_spec.2.1 _ hm).1
          have hsmne : smf j ≠ 0 := by intro h0; rcases hsp.mp h0 with h1 | ⟨hp2, _⟩ <;> [omega; exact hp hp2]
          simp [oddPrimeDigit, hj0, hp, hsmne, hnot]
    unfold P_odd_word
    rw [← hsum, Nat.add_sub_cancel]
  · have hsum : pack B M oddSemiDigit + oddPrimes431Pack =
        equalLevelBits 16 M 1 omegaWord / 2 ^ 16 + oddSmallSemisPack := by
      rw [hom2, equalLevel_div_eq M 1 smf hsm_lt (by decide), hop_pack, hsemi_pack, pack_add, pack_add]
      apply pack_congr
      intro j hj
      have hsp := (odd_omega_split (s := 2 * j + 1) ⟨j, rfl⟩ (by dsimp [M] at hj; omega)).2
      have hss := oddSmallSemisIdx_spec.2.2 j hj
      by_cases hmemP : 2 * j + 1 ∈ oddPrimes431
      · have hprime := (oddPrimes431_spec.2.1 _ hmemP).1
        have hcf1 : ArithmeticFunction.cardFactors (2 * j + 1) = 1 :=
          ArithmeticFunction.cardFactors_apply_prime hprime
        have hsm1 : smf j = 1 := hsp.mpr (Or.inl hmemP)
        have hnotS : j ∉ oddSmallSemisIdx := fun hm => by have := (hss.mp hm).1; omega
        simp [oddSemiDigit, hcf1, hmemP, hsm1, hnotS]
      · by_cases hcf2 : ArithmeticFunction.cardFactors (2 * j + 1) = 2
        · by_cases hlg : ∃ q : ℕ, q.Prime ∧ 431 < q ∧ q ∣ (2 * j + 1)
          · have hsm1 : smf j = 1 := hsp.mpr (Or.inr ⟨hcf2, hlg⟩)
            have hnotS : j ∉ oddSmallSemisIdx := fun hm => by
              rcases hlg with ⟨q, hqp, hqgt, hqd⟩
              have := (hss.mp hm).2 q hqp hqd; omega
            simp [oddSemiDigit, hcf2, hmemP, hsm1, hnotS]
          · have hall : ∀ q : ℕ, q.Prime → q ∣ (2 * j + 1) → q ≤ 431 := by
              intro q hqp hqd
              by_contra hgt
              exact hlg ⟨q, hqp, by omega, hqd⟩
            have hmemS : j ∈ oddSmallSemisIdx := hss.mpr ⟨hcf2, hall⟩
            have hsmne : smf j ≠ 1 := by
              intro h1
              rcases hsp.mp h1 with hp | ⟨_, hlg'⟩
              · exact hmemP hp
              · exact hlg hlg'
            simp [oddSemiDigit, hcf2, hmemP, hsmne, hmemS]
        · have hnotS : j ∉ oddSmallSemisIdx := fun hm => hcf2 (hss.mp hm).1
          have hsmne : smf j ≠ 1 := by
            intro h1
            rcases hsp.mp h1 with hp | ⟨hcf2', _⟩
            · exact hmemP hp
            · exact hcf2 hcf2'
          simp [oddSemiDigit, hcf2, hmemP, hsmne, hnotS]
    unfold F_word
    rw [← hsum, Nat.add_sub_cancel]

private def H_word : ℕ := F_word * G_word

private lemma conv_bound (k : ℕ) : convolution M M oddSemiDigit primeDigit k < B := by
  rw [convolution_right]
  calc ∑ j ∈ Finset.range M, (if j ≤ k ∧ k - j < M then oddSemiDigit (k - j) * primeDigit j else 0)
      ≤ ∑ _j ∈ Finset.range M, 1 := by
        apply Finset.sum_le_sum
        intro j _
        split
        · have h1 : oddSemiDigit (k - j) ≤ 1 := by unfold oddSemiDigit; split <;> omega
          have h2 : primeDigit j ≤ 1 := by unfold primeDigit; split <;> omega
          nlinarith
        · exact Nat.zero_le _
    _ = M := by simp
    _ < B := by decide

private lemma conv_eq_ways {k : ℕ} (hk : k < M) :
    convolution M M oddSemiDigit primeDigit k = ways (2 * k + 1) := by
  rw [convolution_right]
  unfold ways
  have hfilt : (∑ j ∈ Finset.range M,
      if j ≤ k ∧ k - j < M then oddSemiDigit (k - j) * primeDigit j else 0) =
      ((Finset.range M).filter fun q => q ≤ k ∧ q.Prime ∧
        ArithmeticFunction.cardFactors (2 * (k - q) + 1) = 2).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjk : j ≤ k
    · have hkj : k - j < M := by omega
      by_cases hjp : j.Prime <;> by_cases hsemi : ArithmeticFunction.cardFactors (2 * (k - j) + 1) = 2
      all_goals simp [hjk, hkj, hjp, hsemi, oddSemiDigit, primeDigit]
    · simp [hjk]
  rw [hfilt]
  apply congrArg Finset.card
  ext q
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hqM, hqk, hqp, hcf⟩
    have heq : 2 * k + 1 - 2 * q = 2 * (k - q) + 1 := by omega
    exact ⟨by omega, hqp, by omega, by rwa [heq]⟩
  · rintro ⟨hq2k, hqp, h2q, hcf⟩
    have hqk : q ≤ k := by omega
    have heq : 2 * k + 1 - 2 * q = 2 * (k - q) + 1 := by omega
    rw [heq] at hcf
    exact ⟨by omega, hqk, hqp, hcf⟩

private lemma digit_land (X Y k : ℕ) :
    (X &&& Y) / B ^ k % B = (X / B ^ k % B) &&& (Y / B ^ k % B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [B, ← Nat.pow_mul]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_land]
  by_cases hi : i < 17 <;> simp [hi]

private def lookupVal : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, j => if j = k then v else lookupVal rest j

private lemma lookupVal_zero_of_not_mem (L : List (ℕ × ℕ)) {j : ℕ} (hnot : j ∉ L.map Prod.fst) :
    lookupVal L j = 0 := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [lookupVal, if_neg hnot.1]
    exact ih hnot.2

private lemma lookupVal_eq_of_mem (L : List (ℕ × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    {k v : ℕ} (hmem : (k, v) ∈ L) : lookupVal L k = v := by
  induction L with
  | nil => cases hmem
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp [lookupVal]
    · have hne : k ≠ k0 := by
        intro h
        subst h
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), htail, rfl⟩)
      simp only [lookupVal, if_neg hne]
      exact ih hnd.2 htail

private lemma lookupVal_lt (L : List (ℕ × ℕ)) (hlt : ∀ x ∈ L, x.2 < B) (j : ℕ) :
    lookupVal L j < B := by
  induction L with
  | nil => exact (by decide : 0 < B)
  | cons a rest ih =>
    rcases a with ⟨k, v⟩
    simp only [lookupVal]
    split
    · exact hlt (k, v) (List.mem_cons_self ..)
    · exact ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))

private def packPairsVal (L : List (ℕ × ℕ)) : ℕ :=
  L.foldl (fun acc x => acc + (x.2 <<< (17 * x.1))) 0

private lemma foldl_add_pair_eq (L : List (ℕ × ℕ)) (init : ℕ) :
    L.foldl (fun acc x => acc + (x.2 <<< (17 * x.1))) init = init + packPairsVal L := by
  induction L generalizing init with
  | nil => simp [packPairsVal]
  | cons a rest ih =>
    simp only [packPairsVal, List.foldl_cons, Nat.zero_add]
    rw [ih, ih (a.2 <<< (17 * a.1)), Nat.add_assoc]

private lemma packPairsVal_append (L1 L2 : List (ℕ × ℕ)) :
    packPairsVal (L1 ++ L2) = packPairsVal L1 + packPairsVal L2 := by
  unfold packPairsVal
  rw [List.foldl_append, foldl_add_pair_eq]
  rfl

private def packPairsValShift (base : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  (L.foldl (fun acc x => acc + (x.2 <<< (17 * (x.1 - base)))) 0) <<< (17 * base)

private lemma packPairsValShift_eq (base : ℕ) (L : List (ℕ × ℕ)) (hge : ∀ x ∈ L, base ≤ x.1) :
    packPairsValShift base L = packPairsVal L := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ), (∀ x ∈ L, base ≤ x.1) →
      (L.foldl (fun acc x => acc + (x.2 <<< (17 * (x.1 - base)))) init) * B ^ base =
        L.foldl (fun acc x => acc + (x.2 <<< (17 * x.1))) (init * B ^ base) := by
    intro L
    induction L with
    | nil => intro init _; rfl
    | cons a rest ih =>
      intro init hge
      simp only [List.foldl_cons]
      have ha : base ≤ a.1 := hge a (List.mem_cons_self ..)
      rw [ih _ (fun x hx => hge x (List.mem_cons_of_mem _ hx))]
      congr 1
      rw [Nat.add_mul, shl_val_eq_mul_pow, shl_val_eq_mul_pow, Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
  unfold packPairsValShift packPairsVal
  rw [shl_val_eq_mul_pow, hgen L 0 hge, Nat.zero_mul]

private lemma foldl_packPairsValShift_eq (G : List (ℕ × List (ℕ × ℕ)))
    (hge : ∀ g ∈ G, ∀ x ∈ g.2, g.1 ≤ x.1) :
    G.foldl (fun acc g => acc + packPairsValShift g.1 g.2) 0 = packPairsVal (G.flatMap Prod.snd) := by
  have hgen : ∀ (G : List (ℕ × List (ℕ × ℕ))) (init : ℕ), (∀ g ∈ G, ∀ x ∈ g.2, g.1 ≤ x.1) →
      G.foldl (fun acc g => acc + packPairsValShift g.1 g.2) init =
        init + packPairsVal (G.flatMap Prod.snd) := by
    intro G
    induction G with
    | nil => intro init _; simp [packPairsVal]
    | cons g rest ih =>
      intro init hge
      simp only [List.foldl_cons, List.flatMap_cons]
      have hg : ∀ x ∈ g.2, g.1 ≤ x.1 := hge g (List.mem_cons_self ..)
      rw [packPairsValShift_eq g.1 g.2 hg]
      rw [ih _ (fun g' hg' => hge g' (List.mem_cons_of_mem _ hg'))]
      rw [packPairsVal_append, Nat.add_assoc]
  rw [hgen G 0 hge, Nat.zero_add]

private lemma packPairsVal_eq_pack (m : ℕ) (L : List (ℕ × ℕ))
    (hnd : (L.map Prod.fst).Nodup) (hlt : ∀ x ∈ L, x.1 < m) :
    packPairsVal L = pack B m (lookupVal L) := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ → ℕ),
      (L.map Prod.fst).Nodup → (∀ x ∈ L, x.1 < m) →
      L.foldl (fun acc x => acc + (x.2 <<< (17 * x.1))) (pack B m init) =
        pack B m (fun j => init j + lookupVal L j) := by
    intro L
    induction L with
    | nil =>
      intro init _ _
      rw [List.foldl_nil]
      exact pack_congr (fun j _ => by simp [lookupVal])
    | cons a rest ih =>
      intro init hnd hlt
      rcases a with ⟨k, v⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hk_lt : k < m := hlt (k, v) (List.mem_cons_self ..)
      simp only [List.foldl_cons]
      have hsingle : (v <<< (17 * k)) = pack B m (fun j => if j = k then v else 0) := by
        rw [shl_val_eq_mul_pow]
        exact pack_single B m k v hk_lt
      rw [hsingle, pack_add]
      rw [ih _ hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
      apply pack_congr
      intro j _
      simp only [lookupVal]
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, if_pos rfl, lookupVal_zero_of_not_mem rest hnd.1, Nat.add_zero]
      · rw [if_neg hjk, if_neg hjk, Nat.add_zero]
  unfold packPairsVal
  rw [← pack_zero B m, hgen L (fun _ => 0) hnd hlt]
  exact pack_congr (fun j _ => Nat.zero_add _)

private def packPairsOneShift (base : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  packListShift base (L.map Prod.fst)

private def witnessPrimeBit : ℕ :=
  witnessChunks.foldl (fun acc g => acc + packPairsOneShift g.1 g.2) 0

private def witnessMask : ℕ :=
  (B - 1) * witnessPrimeBit

private def witnessTarget : ℕ :=
  witnessChunks.foldl (fun acc g => acc + packPairsValShift g.1 g.2) 0

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictInc (b :: rest)

private lemma isStrictInc_chain : ∀ (a : ℕ) (L : List ℕ),
    isStrictInc (a :: L) = true → ∀ x ∈ L, a < x := by
  intro a L
  induction L generalizing a with
  | nil => intro _ x hx; cases hx
  | cons b rest ih =>
    intro h x hx
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | htail
    · exact h.1
    · exact lt_trans h.1 (ih b h.2 x htail)

private lemma isStrictInc_nodup : ∀ L : List ℕ, isStrictInc L = true → L.Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro h
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have := isStrictInc_chain a rest h a hmem
      omega
    · cases rest with
      | nil => exact List.nodup_nil
      | cons b rest' =>
        simp only [isStrictInc, Bool.and_eq_true] at h
        exact ih h.2

private def coveredMask : ℕ :=
  witnessPairs.foldl (fun acc x => acc ||| (1 <<< x.2)) 0

private lemma foldl_lor_testBit (L : List (ℕ × ℕ)) (init n : ℕ) :
    (L.foldl (fun acc x => acc ||| (1 <<< x.2)) init).testBit n = true →
      init.testBit n = true ∨ ∃ x ∈ L, x.2 = n := by
  induction L generalizing init with
  | nil =>
    intro h
    exact Or.inl h
  | cons a rest ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨x, hx, hxn⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
      rcases h1 with hinit | hshl
      · exact Or.inl hinit
      · rw [Nat.testBit_shiftLeft] at hshl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshl
        have hsub0 : n - a.2 = 0 := by
          by_contra hne
          have htb := hshl.2
          have : (1 : ℕ).testBit (n - a.2) = false := by
            cases hdiff : n - a.2 with
            | zero => exact (hne hdiff).elim
            | succ m => simp [Nat.testBit_succ]
          rw [this] at htb
          cases htb
        exact Or.inr ⟨a, List.mem_cons_self .., by omega⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxn⟩

private lemma witnessChunks_meta_ok :
    witnessChunks.all (fun g => g.2.all fun x => decide (g.1 ≤ x.1 ∧ x.1 < M ∧ x.2 < B)) = true ∧
    isStrictInc (witnessPairs.map Prod.fst) = true ∧
    (List.range 2702).all (fun n =>
      (n == 0) || (n == 41) || (n == 666) || (n == 1277) || (n == 2701) || coveredMask.testBit n) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma witness_words_eq :
    P_odd_word &&& witnessPrimeBit = witnessPrimeBit ∧
    H_word &&& witnessMask = witnessTarget := by
  decide +kernel

private lemma witnessPrimeBit_eq_pack :
    witnessPrimeBit = pack B M (fun j => if j ∈ witnessPairs.map Prod.fst then 1 else 0) := by
  have hmeta := witnessChunks_meta_ok
  have hge : ∀ g ∈ witnessChunks, ∀ x ∈ g.2, g.1 ≤ x.1 := by
    intro g hg x hx
    have h1 := List.all_eq_true.mp hmeta.1 g hg
    exact (of_decide_eq_true (List.all_eq_true.mp h1 x hx)).1
  have hnd : (witnessPairs.map Prod.fst).Nodup := isStrictInc_nodup _ hmeta.2.1
  have hlt : ∀ j ∈ witnessPairs.map Prod.fst, j < M := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨x, hx, rfl⟩
    unfold witnessPairs at hx
    rcases List.mem_flatMap.mp hx with ⟨g, hg, hgx⟩
    have h1 := List.all_eq_true.mp hmeta.1 g hg
    exact (of_decide_eq_true (List.all_eq_true.mp h1 x hgx)).2.1
  have hmap : witnessChunks.foldl (fun acc g => acc + packPairsOneShift g.1 g.2) 0 =
      (witnessChunks.map fun g => (g.1, g.2.map Prod.fst)).foldl (fun acc g => acc + packListShift g.1 g.2) 0 := by
    rw [List.foldl_map]
    rfl
  unfold witnessPrimeBit
  rw [hmap, foldl_packListShift_eq]
  · have hflat : ((witnessChunks.map fun g => (g.1, g.2.map Prod.fst)).flatMap Prod.snd) =
        witnessPairs.map Prod.fst := by
      unfold witnessPairs
      rw [List.flatMap_map, List.map_flatMap]
    rw [hflat]
    exact packList_eq_pack M _ hnd hlt
  · intro g' hg' j hj
    rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
    rcases List.mem_map.mp hj with ⟨x, hx, rfl⟩
    exact hge g hg x hx

private lemma witnessMask_eq_pack :
    witnessMask = pack B M (fun j => if j ∈ witnessPairs.map Prod.fst then B - 1 else 0) := by
  unfold witnessMask
  rw [witnessPrimeBit_eq_pack, pack_mul_const]
  exact pack_congr (fun j _ => by split <;> ring)

private lemma witnessTarget_eq_pack :
    witnessTarget = pack B M (lookupVal witnessPairs) := by
  have hmeta := witnessChunks_meta_ok
  have hge : ∀ g ∈ witnessChunks, ∀ x ∈ g.2, g.1 ≤ x.1 := by
    intro g hg x hx
    have h1 := List.all_eq_true.mp hmeta.1 g hg
    exact (of_decide_eq_true (List.all_eq_true.mp h1 x hx)).1
  have hnd : (witnessPairs.map Prod.fst).Nodup := isStrictInc_nodup _ hmeta.2.1
  have hlt : ∀ x ∈ witnessPairs, x.1 < M := by
    intro x hx
    unfold witnessPairs at hx
    rcases List.mem_flatMap.mp hx with ⟨g, hg, hgx⟩
    have h1 := List.all_eq_true.mp hmeta.1 g hg
    exact (of_decide_eq_true (List.all_eq_true.mp h1 x hgx)).2.1
  unfold witnessTarget
  rw [foldl_packPairsValShift_eq witnessChunks hge]
  exact packPairsVal_eq_pack M witnessPairs hnd hlt

private lemma ways_two : ways 2 = 0 := by
  unfold ways
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ h
  have := h.1.two_le
  omega

theorem main_proof : OMA.R_oeis_a347259_R1.H1 := by
  intro n hn h41 h666 h1277 h2701
  by_cases hn0 : n = 0
  · subst hn0
    have hmem : 2 ∈ {P : ℕ | P.Prime ∧ ways P = 0} := ⟨Nat.prime_two, ways_two⟩
    have hge : 2 ≤ a 0 := le_csInf ⟨2, hmem⟩ (fun q hq => hq.1.two_le)
    omega
  · have hmeta := witnessChunks_meta_ok
    have hcov := List.all_eq_true.mp hmeta.2.2 n (List.mem_range.mpr (by omega))
    have htb : coveredMask.testBit n = true := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hcov
      rcases hcov with ((((h | h) | h) | h) | h) | h
      · exact (hn0 h).elim
      · exact (h41 h).elim
      · exact (h666 h).elim
      · exact (h1277 h).elim
      · exact (h2701 h).elim
      · exact h
    have hex : ∃ x ∈ witnessPairs, x.2 = n := by
      rcases foldl_lor_testBit witnessPairs 0 n htb with h0 | h1
      · simp at h0
      · exact h1
    rcases hex with ⟨⟨k, n'⟩, hmem, rfl⟩
    have hk_lt : k < M := by
      unfold witnessPairs at hmem
      rcases List.mem_flatMap.mp hmem with ⟨g, hg, hgx⟩
      have h1 := List.all_eq_true.mp hmeta.1 g hg
      exact (of_decide_eq_true (List.all_eq_true.mp h1 (k, n') hgx)).2.1
    have hnd : (witnessPairs.map Prod.fst).Nodup := isStrictInc_nodup _ hmeta.2.1
    have hk_in : k ∈ witnessPairs.map Prod.fst := List.mem_map.mpr ⟨(k, n'), hmem, rfl⟩
    have hPeq := congrArg (fun X => X / B ^ k % B) witness_words_eq.1
    rw [digit_land, P_odd_and_F_eq_pack.1, witnessPrimeBit_eq_pack] at hPeq
    rw [digit_pack oddPrimeDigit (by decide) (fun j _ => by unfold oddPrimeDigit; split <;> decide) hk_lt] at hPeq
    rw [digit_pack (fun j => if j ∈ witnessPairs.map Prod.fst then 1 else 0) (by decide)
        (fun j _ => by split <;> decide) hk_lt] at hPeq
    simp only [if_pos hk_in] at hPeq
    have hPprime : (2 * k + 1).Prime := by
      by_contra hnp
      have h0 : oddPrimeDigit k = 0 := by simp [oddPrimeDigit, hnp]
      rw [h0] at hPeq
      simp at hPeq
    have hHeq := congrArg (fun X => X / B ^ k % B) witness_words_eq.2
    rw [digit_land] at hHeq
    have hHdigit : H_word / B ^ k % B = ways (2 * k + 1) := by
      unfold H_word
      rw [P_odd_and_F_eq_pack.2, G_word_eq_pack]
      rw [digit_mul oddSemiDigit primeDigit (by decide) (fun j _ => conv_bound j) (by omega)]
      exact conv_eq_ways hk_lt
    have hMdigit : witnessMask / B ^ k % B = B - 1 := by
      rw [witnessMask_eq_pack]
      rw [digit_pack (fun j => if j ∈ witnessPairs.map Prod.fst then B - 1 else 0) (by decide)
          (fun j _ => by split <;> decide) hk_lt]
      simp [hk_in]
    have hTdigit : witnessTarget / B ^ k % B = n' := by
      rw [witnessTarget_eq_pack]
      have hval_lt : ∀ x ∈ witnessPairs, x.2 < B := by
        intro x hx
        unfold witnessPairs at hx
        rcases List.mem_flatMap.mp hx with ⟨g, hg, hgx⟩
        have h1 := List.all_eq_true.mp hmeta.1 g hg
        exact (of_decide_eq_true (List.all_eq_true.mp h1 x hgx)).2.2
      rw [digit_pack (lookupVal witnessPairs) (by decide) (fun j _ => lookupVal_lt witnessPairs hval_lt j) hk_lt]
      exact lookupVal_eq_of_mem witnessPairs hnd hmem
    rw [hHdigit, hMdigit, hTdigit] at hHeq
    have hways_lt : ways (2 * k + 1) < B := by
      rw [← conv_eq_ways hk_lt]
      exact conv_bound k
    have hland_ways : ways (2 * k + 1) &&& (B - 1) = ways (2 * k + 1) := by
      have hmask : ∀ i < 17, (B - 1).testBit i = true := by decide
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_land]
      by_cases hi : i < 17
      · rw [hmask i hi, Bool.and_true]
      · have h0 : (ways (2 * k + 1)).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hways_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h0, Bool.false_and]
    rw [hland_ways] at hHeq
    have hSetMem : 2 * k + 1 ∈ {q : ℕ | q.Prime ∧ ways q = n'} := ⟨hPprime, hHeq⟩
    have hge : 2 ≤ a n' := le_csInf ⟨2 * k + 1, hSetMem⟩ (fun q hq => hq.1.two_le)
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hge)

end OMA.A347259H1

theorem OMA.solution : OMA.R_oeis_a347259_R1.H1 := OMA.A347259H1.main_proof
