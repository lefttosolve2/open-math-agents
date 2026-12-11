import OMAReductions.R_oeis_a000952_R1_H2_R1

/-!
The two smallest orders left by Paley and Mathon have concrete certificates.
The order 66 matrix comes from Gritsenko's conference graph (arXiv:2102.05432,
Section 4). The order 86 matrix is Verma's bordered block-circulant matrix
(arXiv:2610.08893, Section 2). The remaining orders start at 118.
-/

namespace OMA.R_oeis_a000952_R1_H2_R1_H2_R1

open OMA.S_oeis_a000952

/-- A row mask stores a set bit exactly at the negative entries. -/
private def entry (i j mask : ℕ) : ℤ :=
  if i = j then 0 else if mask.testBit j then -1 else 1

/-- The dot product of two rows is determined by the XOR of their masks. -/
private def dot (i j mask : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => dot i j mask k +
      (if i = k ∨ j = k then 0 else if mask.testBit k then -1 else 1)

private theorem dot_eq_sum (i j a b n : ℕ) :
    dot i j (a ^^^ b) n = ∑ k : Fin n, entry i k.val a * entry j k.val b := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    congr 1
    by_cases hi : i = n <;> by_cases hj : j = n <;> simp [entry, hi, hj, Nat.testBit_xor]
    cases a.testBit n <;> cases b.testBit n <;> decide

private def bitSign (b : Bool) : ℤ := if b then -1 else 1

private def rawDot (mask : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => rawDot mask k + bitSign (mask.testBit k)

private theorem rawDot_shift (mask offset n : ℕ) :
    rawDot mask (offset + n) = rawDot mask offset + rawDot (mask >>> offset) n := by
  induction n with
  | zero => simp [rawDot]
  | succ n ih =>
    rw [Nat.add_succ, rawDot, rawDot, ih, Nat.testBit_shiftRight, add_assoc]

/-- Four-bit population counts, indexed from the least significant nibble. -/
private def nibbleSign (mask : ℕ) : ℤ :=
  4 - 2 * (((0x4332322132212110 >>> (4 * (mask % 16))) % 16 : ℕ) : ℤ)

private theorem nibbleSign_eq_rawDot (mask : ℕ) : nibbleSign mask = rawDot mask 4 := by
  have table : ∀ a : Fin 16, nibbleSign a.val = rawDot a.val 4 := by decide +kernel
  have bits (i : ℕ) (hi : i < 4) : (mask % 16).testBit i = mask.testBit i := by
    exact (Nat.testBit_mod_two_pow mask 4 i).trans (by simp [hi])
  calc
    nibbleSign mask = nibbleSign (mask % 16) := by simp [nibbleSign]
    _ = rawDot (mask % 16) 4 := table ⟨mask % 16, Nat.mod_lt _ (by decide)⟩
    _ = rawDot mask 4 := by
      simp [rawDot, bits 0 (by decide), bits 1 (by decide), bits 2 (by decide), bits 3 (by decide)]

private def fastRawDot (mask : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => rawDot mask 1
  | 2 => rawDot mask 2
  | 3 => rawDot mask 3
  | k + 4 => nibbleSign mask + fastRawDot (mask >>> 4) k

private theorem fastRawDot_eq_rawDot (mask n : ℕ) : fastRawDot mask n = rawDot mask n := by
  induction n using Nat.strong_induction_on generalizing mask with
  | h n ih =>
    rcases n with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · change nibbleSign mask + fastRawDot (mask >>> 4) k = rawDot mask (k + 4)
      rw [nibbleSign_eq_rawDot, ih k (by omega), Nat.add_comm k 4, rawDot_shift]

private theorem dot_adjust (i j mask n : ℕ) :
    dot i j mask n = rawDot mask n - (if i < n then bitSign (mask.testBit i) else 0) -
      (if j < n ∧ i ≠ j then bitSign (mask.testBit j) else 0) := by
  induction n with
  | zero => simp [dot, rawDot]
  | succ n ih =>
    rw [dot, rawDot, ih]
    by_cases hi : i = n
    · by_cases hj : j = n
      · subst i; subst j
        simp [bitSign]
      · subst i
        have hj' : j < n + 1 ↔ j < n := by omega
        simp [hj, hj', bitSign, Ne.symm hj]
    · have hi' : i < n + 1 ↔ i < n := by omega
      by_cases hj : j = n
      · subst j
        simp [hi, hi', bitSign]
        ring
      · have hj' : j < n + 1 ↔ j < n := by omega
        simp [hi, hj, hi', hj', bitSign]
        ring

private def fastDot (n i j mask : ℕ) : ℤ :=
  fastRawDot mask n - bitSign (mask.testBit i) - (if i = j then 0 else bitSign (mask.testBit j))

private theorem fastDot_eq_dot {n i j mask : ℕ} (hi : i < n) (hj : j < n) :
    fastDot n i j mask = dot i j mask n := by
  by_cases hij : i = j <;> simp [fastDot, fastRawDot_eq_rawDot, dot_adjust, hi, hj, hij]

private theorem dot_comm (i j mask n : ℕ) : dot i j mask n = dot j i mask n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, ih, or_comm]

private theorem conference_of_rows {n : ℕ} (rows : Vector ℕ n)
    (cert : ∀ i j : Fin n, i ≤ j → fastDot n i.val j.val (rows.get i ^^^ rows.get j) =
      if i = j then (n : ℤ) - 1 else 0) :
    ∃ C : Matrix (Fin n) (Fin n) ℤ, IsConferenceMatrix n C := by
  let C : Matrix (Fin n) (Fin n) ℤ := fun i j => entry i.val j.val (rows.get i)
  refine ⟨C, ?_, ?_⟩
  · intro i j
    simp only [C, entry]
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    change (∑ k : Fin n, entry i.val k.val (rows.get i) * entry j.val k.val (rows.get j)) = _
    rw [← dot_eq_sum]
    rcases le_total i j with hij | hji
    · rw [← fastDot_eq_dot i.isLt j.isLt]
      have h := cert i j hij
      by_cases eq : i = j <;> simpa [eq] using h
    · rw [dot_comm, Nat.xor_comm, ← fastDot_eq_dot j.isLt i.isLt]
      have h := cert j i hji
      by_cases eq : i = j <;> simpa [eq, Ne.symm] using h

/-- Gritsenko's graph with its conference border (arXiv:2102.05432, Section 4). -/
private def rows66 : Vector ℕ 66 :=
  #v[0x0, 0x3fffffffc, 0x38bab2aa222e0bf8a, 0x34757155111d07f46,
    0x22e6c968c8b8afe22, 0x11d9c694c4745fd12, 0x797666312e13f88a, 0xb6b999321d23f446,
    0x2dae154c87447e22e, 0x1e5d2a8c4b88bd11e, 0x36b865326d12348be, 0x39749a319e213847e,
    0x1ae1e4c9b448922fe, 0x25d2d8c67884611fe, 0x178b93295111c87fa, 0x2b476316a222c4bf6,
    0x2d1d8c5a444ba1fe2, 0x1e2e4ca5888752fd2, 0x3a21b67478c7ae122, 0x351279b8b4cb5d212,
    0x288aead1d31ef484a, 0x1445d5e2e32df8486, 0x11276b8b4c7b6212e, 0x221b97478cb79121e,
    0x46eae1eb1ed044ba, 0x89d5d2d72de08876, 0x227634b947b4d11e2, 0x11b938768b78e22d2,
    0x9d4a1e5eed30478a, 0x6e852dadde308b46, 0x27a10ba7bb4c91d22, 0x1b52075b778c62e12,
    0x1e849d9e2e31c784a, 0x2d486e6d1d32cb486, 0x2ed1f80b0b6756630, 0x1de2f407079ba9930,
    0x3b4b502ced6d258c8, 0x3787a01cde9e1a4c4, 0x2e1dc0b3b5b86a328, 0x1d2ec0737a7495314,
    0x387b41ce1ad1d8ca8, 0x34b782cd25e2e4c54, 0x21edc7382b8b53158, 0x12decb341747a32a4,
    0xbb75cd01d2e8c598, 0x77bace02e1d4ca64, 0x1ede3340b87a71560, 0x2ded338074b5b2a90,
    0x37788d01d2eac698c, 0x3bb44e02e1d5c964c, 0x73821dde227ab478, 0xb3412eed11b578b4,
    0x1ce00b7744ae5d2e8, 0x2cd007bb885dae1d4, 0x3340adee117638b58, 0x33805edd22b9347a4,
    0xd02f7b449e892e6c, 0xe01fb7886d461d9c, 0x34071ed1eb520bab8, 0x380b2de2d7a107574,
    0x101cfb4bad849e9e0, 0x202cf7875e486d6d0, 0x735e2ef612b6748, 0xb3ad1df92179b84,
    0x1cd34bb9886e5e2c, 0x2ce38776449dad1c]

/-- Verma's matrix (arXiv:2610.08893, equations 2.1 and 2.2), expanded into row masks. -/
private def rows86 : Vector ℕ 86 :=
  #v[0x0, 0x3ffffe00000fffff800000, 0xb972e4ca872fa40e8d1f8, 0x172e5c9950e5d4c151a3f4,
    0x2e5cb932a1cb89c22347ec, 0x1cb972654b873384468ddc, 0x3972e4ca970e47480d1bbc, 0x32e5cb912e1cae901a357c,
    0x25cb972654397d203468fc, 0x32cb738ac2cd204be8fc58, 0x2597e5158d8a609751fab0, 0xbaeca2f1314e12e23f760,
    0x175c965a2e29c21cc6eec4, 0x2e392eb05c53a4390ddf88, 0x1cf25d60b0b748329abf14, 0x3965b8c5616e9025b47e2c,
    0x315858bf9dd2fa74802c58, 0x22b1b17b3bb5d4e98058b0, 0x5e262f67f6b89d380b160, 0xb45c5e8fed733a70062c4,
    0x160b8bd5f5be474e80c588, 0x2c1617afe37cae9d008b14, 0x18ac2d5fcee97d3a00162c, 0x15f19b8ecad2e5c017d206,
    0x2b63371d9da5cb802ea60a, 0x16c76c3f335b97005c4e12, 0x2d0fd87a6ea72e40399c22, 0x1a9eb2f0dd5e5c80723a42,
    0x353c67e1b2bcb940657482, 0x2af8cdc7656972c04be902, 0x2a8f67d273a2e03497025e, 0x159ecda4ef45c029ae04ba,
    0x2b3c9b4dd69b8013dc0972, 0x16f8369fa53720273910e6, 0x2d716d3b4a7e400ef221ca, 0x1ae3d8769ceca01d654196,
    0x3547b2e939d9603a4b812e, 0x4a18318d34fda74e92fa6, 0x9420635a68fb4e9d35d4e, 0x12050c6b451f69d3a7b89e,
    0x240a18d28a3ef3a74e733a, 0x89431a11c6de74e9de476, 0x1128614630dbee9d3acaea, 0x2250c08c69a7fd3a7497d2,
    0x21847ed6c985971abb6984, 0x388fda99b0b0e7576d10c, 0x710fb5736063caaeda21c, 0xe20f6ae6c1c5955db4638,
    0x1c40ef58d838b2eb378c70, 0x3801deb5b06165d6ee1ae0, 0x3082bf6b60c2cbad5d35c0, 0x85f4b8e11bb1c8dcf34a4,
    0x103f951c2b66395b1f6948, 0x207e2a3c56cc52f63ed094, 0xfd5478a598a5ecfca328, 0x17ba8f143316b99f94654,
    0x27753e28662d733738ca8, 0x46fa5c50cd58e66e71b50, 0x3b9904923adc4ba3f58d24, 0x37b209207da8b707eb1a4c,
    0x2fe41044f3516e4f573498, 0x1fc92089e6a2dc9e2f6930, 0x3f134113c555997c5ed064, 0x3ea680278abb12f8bda2c8,
    0x3dcc024b1d6625f1fa4790, 0xe4a79012fd07359b43ba6, 0x1c15f00657b0c6f368754e, 0x382ae208af718da6d1e89e,
    0x30d4c61156f31b0da3d33a, 0x21a98e22a5f6165b46a676, 0x3d21e414bfc0cf60d4eea, 0x7253c8297e839ac9a9dd2,
    0x325aa467da00bc479aa7a6, 0x24b54acbbc0158cf344f4e, 0x9ea9593781291de689c9e, 0x13552b26f82503fc513b3a,
    0x262b544df84a07b8a37476, 0xcd6a89bf0842f31c6e8ea, 0x192d5333e9085e238dd3d2, 0x332671bc44322aeac64fa6,
    0x26cce17c807455958d9d4e, 0xd99c2fd00e88b6b1a3a9e, 0x1b3287fa01c13696b4753a, 0x36640ff40b824d6d68e876,
    0x2cc91dec17049a9ad1d2ea, 0x199339dc2619157523a7d2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem conference66 : ∃ C : Matrix (Fin 66) (Fin 66) ℤ, IsConferenceMatrix 66 C := by
  apply conference_of_rows rows66
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem conference86 : ∃ C : Matrix (Fin 86) (Fin 86) ℤ, IsConferenceMatrix 86 C := by
  apply conference_of_rows rows86
  decide +kernel

set_option maxRecDepth 4096 in
private theorem small_orders : ∀ a b : Fin 11,
    let m := a.val ^ 2 + b.val ^ 2
    m + 1 < 118 → (m + 1) % 4 = 2 →
    m = 45 ∨ m = 65 ∨ m = 85 ∨ m = 1 ∨
      (m.minFac.Prime ∧ ∃ e : Fin 7, m = m.minFac ^ e.val) := by
  decide +kernel

/-- The first remaining order after the two explicit certificates. -/
def H1 : Prop := ∃ A : Matrix (Fin 118) (Fin 118) ℤ, IsConferenceMatrix 118 A

/-- Construct the remaining admissible composite conference orders above 118. -/
def H2 : Prop :=
  ∀ k : ℕ, 118 < k → k % 4 = 2 → (∃ a b : ℕ, k - 1 = a ^ 2 + b ^ 2) →
    (∀ p e : ℕ, p.Prime → k - 1 ≠ p ^ e) →
    (∀ q : ℕ, IsPrimePow q → q % 4 = 3 → IsPrimePow (q + 2) → k - 1 ≠ q ^ 2 * (q + 2)) →
    ∃ A : Matrix (Fin k) (Fin k) ℤ, IsConferenceMatrix k A

theorem main : H1 → H2 → OMA.R_oeis_a000952_R1_H2_R1.H2 := by
  intro order118 remaining k hk hs primePower mathon
  by_cases h118 : k = 118
  · subst k
    exact order118
  by_cases hlarge : 118 < k
  · exact remaining k hlarge hk hs primePower mathon
  obtain ⟨a, b, hab⟩ := hs
  have hbound (x : ℕ) (hx : x ^ 2 ≤ k - 1) : x < 11 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 2
    omega
  have ha := hbound a (by omega)
  have hb := hbound b (by omega)
  have hs' := small_orders ⟨a, ha⟩ ⟨b, hb⟩ (by change a ^ 2 + b ^ 2 + 1 < 118; omega)
    (by
      change (a ^ 2 + b ^ 2 + 1) % 4 = 2
      have heq : a ^ 2 + b ^ 2 + 1 = k := by omega
      rwa [heq])
  change a ^ 2 + b ^ 2 = 45 ∨ a ^ 2 + b ^ 2 = 65 ∨ a ^ 2 + b ^ 2 = 85 ∨
    a ^ 2 + b ^ 2 = 1 ∨
      ((a ^ 2 + b ^ 2).minFac.Prime ∧ ∃ e : Fin 7,
        a ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2).minFac ^ e.val) at hs'
  rw [← hab] at hs'
  rcases hs' with h46 | h66 | h86 | h2 | ⟨hp, e, he⟩
  · have hthree : IsPrimePow (3 : ℕ) := Nat.prime_three.isPrimePow
    have hfive : IsPrimePow (3 + 2 : ℕ) := (show Nat.Prime 5 by decide).isPrimePow
    exact (mathon 3 hthree (by decide) hfive (by simpa using h46)).elim
  · obtain rfl : k = 66 := by omega
    exact conference66
  · obtain rfl : k = 86 := by omega
    exact conference86
  · exact (primePower 2 0 Nat.prime_two h2).elim
  · exact (primePower _ e.val hp he).elim

end OMA.R_oeis_a000952_R1_H2_R1_H2_R1
