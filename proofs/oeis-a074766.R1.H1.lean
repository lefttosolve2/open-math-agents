import OMAReductions.R_oeis_a074766_R1

-- Adapted from the following files on main, under Apache-2.0.
-- Bit sieve from proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H3.lean
-- Population count and checkpoints from proofs/OeisA237578.conjecture_3.R1.H1.lean

namespace OMA.A074766Prefix

open Finset OMA.S_oeis_a074766

private def M : ℕ := 467472
private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + (geomSum p k <<< p)

private def geomFast (p k : ℕ) : ℕ :=
  ((1 <<< (k * p)) - 1) / ((1 <<< p) - 1)

private lemma shiftLeft_eq_mul_pow (a b : ℕ) : a <<< b = a * 2 ^ b := by
  simp [Nat.shiftLeft_eq]

private lemma shiftRight_eq_div_pow (a b : ℕ) : a >>> b = a / 2 ^ b := by
  simp [Nat.shiftRight_eq_div_pow]

private lemma land_pow_sub_one (a b : ℕ) : a &&& (2 ^ b - 1) = a % 2 ^ b := by
  rw [Nat.and_two_pow_sub_one_eq_mod]

private lemma geomSum_mul (p k : ℕ) :
    geomSum p k * (2 ^ p - 1) = 2 ^ (k * p) - 1 := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have h2 : 1 ≤ 2 ^ (k * p) := Nat.one_le_pow (k * p) 2 (by decide)
    have h3 : (k + 1) * p = k * p + p := by ring
    have h4 : 1 ≤ 2 ^ (k * p) * 2 ^ p := by nlinarith
    rw [geomSum, shiftLeft_eq_mul_pow, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm, ih, h3,
      pow_add]
    zify [h1, h2, h4]
    ring

private lemma geomFast_eq_geomSum {p : ℕ} (hp : 0 < p) (k : ℕ) :
    geomFast p k = geomSum p k := by
  unfold geomFast
  rw [shiftLeft_eq_mul_pow, shiftLeft_eq_mul_pow, Nat.one_mul, Nat.one_mul]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    omega
  rw [← geomSum_mul p k, Nat.mul_div_cancel _ hpos]

private lemma testBit_geomSum {p : ℕ} (hp : 0 < p) (k n : ℕ) :
    (geomSum p k).testBit n = decide (p ∣ n ∧ n < k * p) := by
  induction k generalizing n with
  | zero => simp [geomSum]
  | succ k ih =>
    rw [geomSum, shiftLeft_eq_mul_pow]
    have hlo : (1 : ℕ) < 2 ^ p := by
      have : 2 ≤ 2 ^ p := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
      omega
    by_cases hn : n < p
    · have h1 : (1 + geomSum p k * 2 ^ p).testBit n = (1 : ℕ).testBit n := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ p = 2 ^ n * 2 ^ (p - n) := by
          rw [← pow_add, Nat.add_sub_of_le hn.le]
        have hrew : 1 + geomSum p k * 2 ^ p = 1 + (geomSum p k * 2 ^ (p - n)) * 2 ^ n := by
          rw [hpow]; ring
        rw [hrew, Nat.add_mul_div_right _ _ (by positivity)]
        have h2 : 2 ∣ 2 ^ (p - n) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2
        have hmod : 1 &&& (1 / 2 ^ n + geomSum p k * 2 ^ (p - n)) = 1 &&& (1 / 2 ^ n) := by
          rw [ht, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
            show geomSum p k * (2 * t) = 2 * (geomSum p k * t) by ring, Nat.add_mul_mod_self_left]
        rw [hmod]
      rw [h1]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [Nat.mul_pos (Nat.succ_pos k) hp]
      · have hndvd : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt hn0 hn
        have htb : (1 : ℕ).testBit n = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn0
          rw [Nat.div_eq_of_lt (by omega)]
          rfl
        simp [htb, hndvd]
    · push Not at hn
      have h1 : (1 + geomSum p k * 2 ^ p).testBit n = (geomSum p k).testBit (n - p) := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ n = 2 ^ p * 2 ^ (n - p) := by
          rw [← pow_add, Nat.add_sub_of_le hn]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
      rw [h1, ih (n - p)]
      have hdvd : p ∣ n - p ↔ p ∣ n := by
        constructor
        · intro h
          rw [← Nat.sub_add_cancel hn]
          exact dvd_add h (dvd_refl p)
        · intro h
          exact Nat.dvd_sub h (dvd_refl p)
      have hlt : n - p < k * p ↔ n < (k + 1) * p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      simp [hdvd, hlt]

private def multMask (p : ℕ) : ℕ :=
  let k := (M - 1) / p + 1
  geomFast p k - 1 - (1 <<< p)

private lemma multMask_testBit {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : n < M) :
    (multMask p).testBit n = decide (p ∣ n ∧ 2 * p ≤ n) := by
  unfold multMask
  dsimp only
  have hp0 : 0 < p := by omega
  have hkp : M ≤ ((M - 1) / p + 1) * p := by
    have := Nat.lt_mul_div_succ (M - 1) hp0
    rw [Nat.mul_comm]; omega
  have hk_pos : 1 ≤ (M - 1) / p + 1 := Nat.succ_pos _
  generalize (M - 1) / p + 1 = k at hkp hk_pos ⊢
  rw [geomFast_eq_geomSum hp0 k]
  by_cases hk2 : k < 2
  · have hk1 : k = 1 := by omega
    have hpm : M ≤ p := by rw [hk1, Nat.one_mul] at hkp; exact hkp
    have hzero : geomSum p k - 1 - (1 <<< p) = 0 := by
      rw [hk1]; simp [geomSum]
    rw [hzero, Nat.zero_testBit]
    simp [show ¬ (2 * p ≤ n) by omega]
  · push Not at hk2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hdecomp : geomSum p (m + 2) = 1 + 2 ^ p + geomSum p m * 2 ^ (2 * p) := by
      simp only [geomSum, shiftLeft_eq_mul_pow, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← pow_add]
      rw [show p + p = 2 * p by ring]
      ring
    rw [hdecomp, shiftLeft_eq_mul_pow, Nat.one_mul]
    have hsub : 1 + 2 ^ p + geomSum p m * 2 ^ (2 * p) - 1 - 2 ^ p = geomSum p m * 2 ^ (2 * p) := by
      omega
    rw [hsub]
    by_cases h2p : n < 2 * p
    · have htb : (geomSum p m * 2 ^ (2 * p)).testBit n = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (2 * p) = 2 ^ n * 2 ^ (2 * p - n) := by
          rw [← pow_add, Nat.add_sub_of_le h2p.le]
        have hrew : geomSum p m * 2 ^ (2 * p) = (geomSum p m * 2 ^ (2 * p - n)) * 2 ^ n := by
          rw [hpow]; ring
        rw [hrew, Nat.mul_div_cancel _ (by positivity)]
        have h2 : 2 ∣ 2 ^ (2 * p - n) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2
        rw [ht, Nat.and_comm 1, Nat.and_one_is_mod,
          show geomSum p m * (2 * t) = 2 * (geomSum p m * t) by ring, Nat.mul_mod_right]
        rfl
      simp [htb, show ¬ (2 * p ≤ n) by omega]
    · push Not at h2p
      have htb : (geomSum p m * 2 ^ (2 * p)).testBit n = (geomSum p m).testBit (n - 2 * p) := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ n = 2 ^ (2 * p) * 2 ^ (n - 2 * p) := by
          rw [← pow_add, Nat.add_sub_of_le h2p]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
      rw [htb, testBit_geomSum hp0 m (n - 2 * p)]
      have hdvd : p ∣ n - 2 * p ↔ p ∣ n := by
        constructor
        · intro h
          rw [← Nat.sub_add_cancel h2p]
          exact dvd_add h (dvd_mul_left p 2)
        · intro h
          exact Nat.dvd_sub h (dvd_mul_left p 2)
      have hlt : n - 2 * p < m * p := by
        have : (m + 2) * p = m * p + 2 * p := by ring
        omega
      simp [hdvd, hlt, h2p]

private def candidate (p : ℕ) : Bool :=
  decide (2 ≤ p) && [2, 3, 5, 7, 11, 13, 17, 19, 23].all
    (fun d => decide (p = d ∨ p % d ≠ 0))

private def smallPrimes : List ℕ := (List.range 684).filter candidate

private lemma mem_small {p : ℕ} (hp : p.Prime) (h : p < 684) : p ∈ smallPrimes := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr h, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hp.two_le, ?_⟩⟩
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_contra! bad
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero bad.2) with h1 | h2
  · subst d
    simp at hd
  · exact bad.1 h2.symm

private def mark : List ℕ → ℕ
  | [] => 3
  | p :: ps => multMask p ||| mark ps

private def allComp : ℕ := mark smallPrimes

private def primeMask : ℕ :=
  ((1 <<< M) - 1) ^^^ (allComp &&& ((1 <<< M) - 1))

private lemma testBit_pow_sub_one (m n : ℕ) :
    (2 ^ m - 1).testBit n = decide (n < m) := by
  have h := testBit_geomSum (p := 1) (by decide) m n
  rw [← geomFast_eq_geomSum (by decide)] at h
  unfold geomFast at h
  rw [shiftLeft_eq_mul_pow, shiftLeft_eq_mul_pow, Nat.one_mul, Nat.one_mul, Nat.mul_one] at h
  simpa only [show 2 ^ 1 - 1 = 1 by decide, Nat.div_one, one_dvd, true_and] using h

private lemma primeMask_testBit (n : ℕ) :
    primeMask.testBit n = (decide (n < M) && !allComp.testBit n) := by
  unfold primeMask
  rw [shiftLeft_eq_mul_pow, Nat.one_mul, Nat.testBit_xor, Nat.testBit_and, testBit_pow_sub_one]
  by_cases hn : n < M <;> simp [hn]

private lemma testBit_three (n : ℕ) : (3 : ℕ).testBit n = decide (n < 2) := by
  have := testBit_pow_sub_one 2 n
  exact this

private lemma mark_spec (ds : List ℕ) (n : ℕ) :
    (mark ds).testBit n = true ↔ n < 2 ∨ ∃ p ∈ ds, (multMask p).testBit n = true := by
  induction ds with
  | nil => simp [mark, testBit_three]
  | cons p ds ih =>
    simp only [mark, Nat.testBit_lor, Bool.or_eq_true, ih, List.mem_cons]
    aesop

private lemma primeMask_testBit_iff_prime {n : ℕ} (hn : n < M) :
    primeMask.testBit n = true ↔ n.Prime := by
  rw [primeMask_testBit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  simp only [hn, true_and, allComp, ← Bool.not_eq_true, mark_spec, not_or]
  constructor
  · rintro ⟨hn2, hnone⟩
    by_contra hc
    have hn1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self (by omega) hc
    have hlt : n.minFac < 684 := by unfold M at hn; nlinarith
    have hmem : n.minFac ∈ smallPrimes := mem_small hp hlt
    apply hnone
    refine ⟨n.minFac, hmem, ?_⟩
    rw [multMask_testBit hp.two_le hn, decide_eq_true_eq]
    exact ⟨Nat.minFac_dvd _, by nlinarith [hp.two_le]⟩
  · intro hp
    refine ⟨not_lt.mpr hp.two_le, ?_⟩
    rintro ⟨p, hm, hd⟩
    have hh : candidate p = true := (List.mem_filter.mp hm).2
    have hp2 : 2 ≤ p := of_decide_eq_true ((Bool.and_eq_true _ _).mp hh).1
    rw [multMask_testBit hp2 hn, decide_eq_true_eq] at hd
    rcases hp.eq_one_or_self_of_dvd p hd.1 with h | h
    · omega
    · have := hd.2; omega

private def M1   : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
private def M2   : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
private def M4   : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def M8   : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def M16  : Nat := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def M32  : Nat := 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
private def M64  : Nat := 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
private def M128 : Nat := 0x00000000000000000000000000000000ffffffffffffffffffffffffffffffff
private def MASK256 : Nat := (1 <<< 256) - 1

private def swarStep (w mask x : Nat) : Nat :=
  (x &&& mask) + ((x >>> w) &&& mask)

private def pop256 (x : Nat) : Nat :=
  let x := swarStep 1 M1 x
  let x := swarStep 2 M2 x
  let x := swarStep 4 M4 x
  let x := swarStep 8 M8 x
  let x := swarStep 16 M16 x
  let x := swarStep 32 M32 x
  let x := swarStep 64 M64 x
  swarStep 128 M128 x

private def C_PACKED : ℕ := 0x2619d30ac98444c1a2608d302297fd4bf625f752f8e97ab4bcba5e112ed897584ba125cbd2e36970a4b7c25b852da296c14b5825a792d1896744b30a59412c76962e4b0f258252bee95e04ae5a56f52b54959b4ac4255c52ab8954b4a98a54892a1c94fb4a72a5339297694a94a4c2520d28de945c4a27250dd2854941a4a04a4fe927c893cd49de24ead2726937d49b3a4d3926769324498924bf125cc92d7496524ad125409291493ea49a924b0924a491aa4895242491ff48f8a4775239291b148cf2462522e6915e48a2a44c1223491064877a4371219290b74851a424120f890644828a40f5204a9013480223fbd1fba8fc947dc23ea51f2a8f8347b7a3d791e928f374792a3c451df68ee5476823add1d4c8e8d473e239a51cac8e3f4714a38611c008de946e9a36f51b548d9746bfa35a11aae8d484697a34651a008cec466ea332519728ca54647231fd18d08c55461fa30b1183a8c0b45fc22fa117a48bc045d522e5d170a8b6d45aca2d11165c8b1b458222bd515c48acb455ba2a9515248a8245372296514888a3545102282513f089e044e5a26dd1346898d44bba258d12a0893f4498a2465121288f4446da2339116e88a04444a21c510bc884b441d220b1102a880a43fb21f890f9287b543cfa1e350ef2876643a8a1ced0e4c8713437ea1bb10db086c3435721a650d0a866e432d219150c6e86244309218090bd885d642e1216b90b3c858f42bda15910aa4853f4296a14690a0a84f4426fa1329097084a9424aa120d08e284624227210e9084c840f41fe20fa107ae83be41d520e590706836f41ad20d21066c8321418720bfd05da82da4161a0ac105328288413b2099104908237410ea081d03ea81db40e3206c10342818b40bb2058102988136408ea042d01ea80e34066202e5015080914041201bd00c0804c401e200a500287ffd3ff41ff50ff827fab3fcd1fe1cfee07f5b3fa21fcb8fe3c7f083f799fb78fd9a7ebd3f551fa5cfd027e6e3f2e9f928fc6a7e233f061f7e0fbca7dce3ede1f6a0fb287d863eb91f574fa947d373e8e9f434f9f87ce93e699f2fcf9467c8c3e3b1f190f89e7c3e3e171f068f80a7bed3ded1ef10f7627b9f3dc79eddcf6ce7b593da01ecc4f6367b093d7e1ebacf5b27ac73d5a9ea84f5207a783d331e940f46e7a253d091e7e4f3d279d63cdf1e6a4f32a79833cb51e568f28c792e3c8b9e410f1e678e43c669e2dcf142788e3c3a9e194f0a478453c191e08cf02878013bf61df5cef7877a83bc91de14eed677573ba19dcb8ee4277103b7e1dbacedb276c13b591da64ed0c766d3b2d9d908ec5c761a3b041d7d0ebc675c83ada1d67ceb1c75773ab01d528ea7475263a8b1d3f0e9d874d53a619d2c4e93074843a379d170e89474343a109d038e7ea73e039e71ced4e746739339be9cda0e6b2734039969cc60e60472ee396e1cb30e56a729f39461c9e0e4c67251391c9c894e42471fd38f61c760e39271b738d31c654e2f0716838a89c4f4e24e7114387e1c39ce1a670c138569c268e10c7071382d9c11ce06a702538079bfdcdfc86fd037df9beb8df306f8237b69bd64de886f32378e9bc24dde46ee037641bad0dd426e8e373f1b9a4dcaa6e3f37131b83cdbf86de936ea9b718db606d9936c29b5c4dab06d4236959b454da0c6cf3366e1b330d9746ca536489b1f0d8ce6c52361e1b0a4d8306c0335f81af60d7886bae35cb9ae04d6d86b58359f9aca8d62a6b0135759ab60d5806aab354b1aa0cd4e06a5735239a8d0d4446a0e34fb1a77cd39469b734d01a62cd2ec696334a51a4e8d24a691334819a3b8d1b268c434581a280d11a6875342f9a134d06e682534099a018cfe267dc33e399ebccf38678733ba19d88ce926738338f19c20cde066de336499acccd346688333699968cc946637331199834cbf265e632e8996dccb44659032be995a4caa6653f329799470ca1464f4327119334c97664a83249191ecc8d06454321e990bcc838640731f918f88c78c63b431d098e48c6fc636e31ac18d0cc664631d318618bd4c5c262cd315c18a80c5206278313218940c46c62203106187e0c3cc61d530e2986c4c338618d30ba98594c2a66141309498468c21060ec306a98300c15660993041981d8c0be604b301b9809cc01e5ff42ff117f34bf685f9d2fc517dd8bec65f4d2f9d97cacbe2a5efe2f7697b58bd8c5eb02f4f97a30bcea5e622f26178d4bc445e0b2efb17784bb905db82ed29763cbafc5d6e2eae97510ba665d212e82173ccb9bc5ccb2e5b97290b91c5c782e309713cb8785c252e0816fdcb7c85bd52de196eb4b71e5b752db196d2cb6725b242d8596bdcb5c85acf2d5d16a88b5245a802d3496954b47c5a272d0b16808b3dc59d82ce2966c8b338598d2cbb9658cb29a593d2c959644cb20058ed2c6e16308b15658962c41161c4b0b258472c1b16090b02457fd2bf395f44af7c57a32bc495df0aed457562b9e95c98ae2857042b7715b70ad8c56b42b5015a1cacdc565a2b20958d4ac50560f2aff15798aba055be2ad295648aaf455632aa6154dcaa5055102a7d1539ca9a454bf2a5315244a900546d2a2a950eca84e541729fe94faca7b253c629d714e74a70e536f29ac14d08a65c5318298394bc8a5b652c7295894a74a5125275293014918a462521e2908147e8a3ce51d228de946b0a330518628bb1458ca2945133289014424a1f050e5286814300a15850982844141cca0c25048281a14084a01a4ffc27f193f309f664f9b27c113dbc9eb24f40279493c6c9e0e4eee276b93b209d664e9e2746139e09cc64e4b271a938889c1a4df826f0937389b7c4da426c7135e49ad04d55269d9349c9a224cfd26761334899824cac264b131f098cc4c55261e9309498184bfd25f512f5c97804baa25cb12e0096dc4b5a25a392cd8963e4b0d257e12b9495a04aba255212a4494f84a6525291290894604a1e2504127c893b849c924d9126809310496e24ac9250c924e49162482123ac91aa48c024559224490f64867242a9210090524812240091f9c8fa247bf23d591e488f08476d23ad11d0c8e64471d238491bd88dc646c6235791a7c8d1246762333119448c7a46252308117f48bd245d522df116a48b22457d22b5115448a784528228b1140889d444d72261112b0892a4480223891178888e4431220e1102887e243d921e290eb88734438221b810d6c868e4330218f10c3085ec42df216310acc85344288213990984849e423a21111083883ec41e520e7906d8833c418720b89056c828c4132208e9041c81ea40d92064902cc8138408720371016080864031200e9003c7ffa3fe51fe90fee47f403f881fba8fd6c7e843f2d1f8c8fc107de43ee11f660fae07d3a3e831f350f94c7c843e351f0f8f8287bee3de31ee50f6cc7b483d8e1ebc8f5847a963d361e900f42079ec3ce11e650f2d4793c3c871e380f16878883c301e0e8f02077ec3be61de98eef877523b8f1dbc0ed90769a3b3f1d950ec4475fe3aee1d6d0eb1475603a971d418e9bc74b63a431d158e864740e39f31ced8e7187364399e1cc28e5cc72b639461c968e468720838f11c6e8e31c716e38a11c470e1c870b838471c198e090702837f71bf10df286f7037a21bc68dde06ebe374f1b9b8dc946e1a36f81b718db386d70369e1b438d9c46cb236461b188d8686c0835ef1aea8d6f06b4c35901abe0d5a06aaa353f1a930d44869fc34ea1a698d2ec694c348c1a3d8d19868a2343c1a130d054680033e919ea8cf106762339c19c40cdc466ae334519958cc6065fc32e819698caf86552328d193f0c9ac64a8323d19138c84c63fe31e918e90c6f06348318818bb0c584628a312d188c8c41461ea30db18640c2c8613e308918398c1606086302d180d0c00c5fde2fdb17e40becc5f342f8317b88bd745e862f2f178b8bc045dcc2ed3175f8ba8c5d1a2e7c17348b94c5c7a2e2817090b7f05bca2dd116dc0b6905b1c2d7916b18b5245a6e2d2216870b3d859be2cc6165a8b26c590e2c6b16290b10058542c1215fc8afa057a22bbc15d30ae5056fe2b6615a78ace856482b0d157d0ab9455a22ab2154e8aa2054e82a5e15240a8d0543a2a0914fc0a784538429b214d08a61852e6295914a28a4bc522e290314768a370518628b0144b8a20450ce2854141f0a098501e27fc13f589f584f7e27a713c609de44eca274e139a89c944e1626f3137009b104d64269e1345099dc4cca264d131b098704c0a25ec12ea896fc4b54259212bf095b04aa8253d12930943449ee24df1267892dc4944248d123e0918c489e243712120903047ec23dc11e188eb0472e237f11b488d4c467e2328118908bdc45c022c3115688a6c450a226c112b8890c4458221710fe08794439621b610ce8861042e6216410a7884cc42382105107908374418820ab104c8820440dc20551020880ac40261ffb0ff407f503f701fa70fc887de43ec41f490f9907c743e0c1eeb0f6907af83d481e900f3b879843c901e350f100782c3bea1de10ee3076ac3b2a1d7e0eb5875503a7e1d290e86873e039c21ccb0e598727439081c710e2b87108385e1c160dff06fa437a01bb70dd106e1c36d81b570da006c9c361e1afa0d7286b4035741aa40d47869f034ca1a4e0d1906868340419ec0cea8670c3358198e0cbc8657c329419350c910643431f218db0c60062b0312c187e0c3686148308018230c0805ff42fc817ce0bdc85e882f1817730bad85cf42e5817140b7e85b982d9616b60b4e05a0c2cd2164f0b1c058782c0a15f00aec857142b5815900abf855942a9a15380a8f8542029dc14db0a61852ac292214770a3005130286e14200a0204fb027a613bb09d284e2826e2135c09a304cb0262612fa097404b3c256e129f0945049cc24b8124609180485c240611e708e6846dc2346118f08bb84578228211270885843c421b410c008538424020fc10650826040d82038100207f403f501f720fa607c883dd81ebc0f44079503c441df20ee0076603ad01d340e840736039481c740e230703037a81ba80db806d08360c1ad00d56069e034941a140cf2066c0330c19540c95063f83190189a0c34060a02ff817ca0bc805d882e7c17080b6605a802cd8163a0b02057582b4415720aa50546829d014ae0a3a05128282c13e409d504de826881312096d04aa024e0123c0908047702344116e089d0440021a810aa083e0411020140fda07d203db81e700f08076c03aa81ce00e380702037201b2c0d5a0691033d819840c8a062c0309817d80bb405bd02d0016040ada0552029c014780a0604e60266812bc092a0476022c810f00842040401f500f34075a039401bc80d6406840321018380b8c058802ad0145809bc04a40234010a007d803a801b700cc805dc02ac0135008b003c8019e00ac004380184006c0000

private def checkCP : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | fuel + 1, acc, pm, cp =>
    if (cp &&& 0x1ffff) == acc then
      checkCP fuel (acc + pop256 (pm &&& MASK256)) (pm >>> 256) (cp >>> 17)
    else false

private def bitCount (n x : Nat) : Nat :=
  (Finset.range n).sum (fun i => if x.testBit i then 1 else 0)

private lemma bitCount_zero (x : Nat) : bitCount 0 x = 0 := by
  simp [bitCount]

private lemma bitCount_one (x : Nat) : bitCount 1 x = x % 2 := by
  simp only [bitCount, Finset.range_one, Finset.sum_singleton, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private lemma bitCount_le (n x : Nat) : bitCount n x ≤ n := by
  unfold bitCount
  calc (Finset.range n).sum (fun i => if x.testBit i then 1 else 0)
      ≤ (Finset.range n).sum (fun _ => 1) := Finset.sum_le_sum (fun _ _ => by split <;> omega)
    _ = n := by simp

private lemma bitCount_add (a b x : Nat) :
    bitCount (a + b) x = bitCount a x + bitCount b (x >>> a) := by
  unfold bitCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private lemma bitCount_mod_two_pow (n k x : Nat) (h : n ≤ k) :
    bitCount n (x % 2 ^ k) = bitCount n x := by
  unfold bitCount
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  have hi' : i < k := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) h
  simp [hi']

private lemma bitCount_of_lt_two_pow {n k x : Nat} (h : k ≤ n) (hx : x < 2 ^ k) :
    bitCount n x = bitCount k x := by
  have hsplit : n = k + (n - k) := by omega
  rw [hsplit, bitCount_add]
  have hzero : x >>> k = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  rw [hzero]
  simp [bitCount]

private def lane (w x j : Nat) : Nat := (x >>> (w * j)) % 2 ^ w

private def swarMask (w : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (2 ^ w - 1) + swarMask w k * 2 ^ (2 * w)

private lemma land_add_mul_two_pow {d a b m n : Nat} (ha : a < 2 ^ d) (hm : m < 2 ^ d) :
    (a + b * 2 ^ d) &&& (m + n * 2 ^ d) = (a &&& m) + (b &&& n) * 2 ^ d := by
  apply Nat.eq_of_testBit_eq
  intro t
  have h_am : a &&& m < 2 ^ d := by
    calc a &&& m ≤ a := Nat.and_le_left
      _ < 2 ^ d := ha
  have htest : ∀ u v : Nat, u < 2 ^ d →
      (u + v * 2 ^ d).testBit t = if t < d then u.testBit t else v.testBit (t - d) := by
    intro u v hu
    rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hu]
  rw [Nat.testBit_land, htest a b ha, htest m n hm, htest (a &&& m) (b &&& n) h_am]
  split
  · rw [Nat.testBit_land]
  · rw [Nat.testBit_land]

private lemma swarStep_swarMask_succ (w k x : Nat) :
    swarStep w (swarMask w (k + 1)) x =
      (x % 2 ^ w + (x % 2 ^ (2 * w)) / 2 ^ w) +
        swarStep w (swarMask w k) (x >>> (2 * w)) * 2 ^ (2 * w) := by
  set x0 := x % 2 ^ (2 * w)
  set xr := x / 2 ^ (2 * w)
  have hx0_lt : x0 < 2 ^ (2 * w) := Nat.mod_lt x (Nat.two_pow_pos _)
  have hx_eq : x = x0 + xr * 2 ^ (2 * w) := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  have hmask_lo : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h1 : x &&& swarMask w (k + 1) =
      (x % 2 ^ w) + (xr &&& swarMask w k) * 2 ^ (2 * w) := by
    conv_lhs => rw [hx_eq]
    dsimp only [swarMask]
    rw [land_add_mul_two_pow hx0_lt hmask_lo, Nat.and_two_pow_sub_one_eq_mod]
    have hmod : x0 % 2 ^ w = x % 2 ^ w := by
      have hdvd : 2 ^ w ∣ 2 ^ (2 * w) := Nat.pow_dvd_pow 2 (by omega)
      exact Nat.mod_mod_of_dvd x hdvd
    rw [hmod]
  have hshift : x >>> w =
      (x0 / 2 ^ w + (xr % 2 ^ w) * 2 ^ w) + (xr >>> w) * 2 ^ (2 * w) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
    have hx_eq2 : x = x0 + (xr % 2 ^ w) * 2 ^ (2 * w) + (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w) := by
      have hxr : xr = xr % 2 ^ w + xr / 2 ^ w * 2 ^ w := by
        rw [Nat.mul_comm (xr / 2 ^ w), Nat.mod_add_div]
      calc x = x0 + xr * 2 ^ (2 * w) := hx_eq
        _ = x0 + (xr % 2 ^ w + xr / 2 ^ w * 2 ^ w) * 2 ^ (2 * w) := by rw [← hxr]
        _ = x0 + (xr % 2 ^ w) * 2 ^ (2 * w) + (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w) := by ring
    have hdiv1 : (x0 + (xr % 2 ^ w) * 2 ^ (2 * w) + (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w)) / 2 ^ w =
        x0 / 2 ^ w + (xr % 2 ^ w) * 2 ^ w + (xr / 2 ^ w) * 2 ^ (2 * w) := by
      have hA : (xr % 2 ^ w) * 2 ^ (2 * w) = ((xr % 2 ^ w) * 2 ^ w) * 2 ^ w := by
        rw [hpow]; ring
      have hB : (xr / 2 ^ w) * 2 ^ w * 2 ^ (2 * w) = ((xr / 2 ^ w) * 2 ^ (2 * w)) * 2 ^ w := by ring
      rw [hA, hB, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos w)]
    rw [hx_eq2, hdiv1]
  have hlo2_lt : x0 / 2 ^ w + (xr % 2 ^ w) * 2 ^ w < 2 ^ (2 * w) := by
    have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
    have hdiv_lt : x0 / 2 ^ w < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← hpow]
      exact hx0_lt
    have hmod_lt : xr % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    rw [hpow]
    have h1 : xr % 2 ^ w + 1 ≤ 2 ^ w := hmod_lt
    calc x0 / 2 ^ w + xr % 2 ^ w * 2 ^ w
        < 2 ^ w + xr % 2 ^ w * 2 ^ w := Nat.add_lt_add_right hdiv_lt _
      _ = (xr % 2 ^ w + 1) * 2 ^ w := by ring
      _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h1
  have h2 : (x >>> w) &&& swarMask w (k + 1) =
      x0 / 2 ^ w + ((xr >>> w) &&& swarMask w k) * 2 ^ (2 * w) := by
    rw [hshift]
    dsimp only [swarMask]
    rw [land_add_mul_two_pow hlo2_lt hmask_lo, Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_mul_mod_self_right]
    have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
    have hdiv_lt : x0 / 2 ^ w < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← hpow]
      exact hx0_lt
    rw [Nat.mod_eq_of_lt hdiv_lt]
  unfold swarStep
  rw [h1, h2]
  have hxr_shift : x >>> (2 * w) = xr := by rw [Nat.shiftRight_eq_div_pow]
  rw [hxr_shift]
  ring

private lemma swarStep_lanes (w : Nat) :
    ∀ k x, x < 2 ^ (2 * w * k) →
      (∀ j < k, lane w x (2 * j) + lane w x (2 * j + 1) < 2 ^ (2 * w)) →
      let y := swarStep w (swarMask w k) x
      y < 2 ^ (2 * w * k) ∧ ∀ j < k, lane (2 * w) y j = lane w x (2 * j) + lane w x (2 * j + 1)
  | 0, x, _, _ => by
    simp [swarStep, swarMask]
  | k + 1, x, hx, hsum => by
    dsimp only
    rw [swarStep_swarMask_succ]
    set s0 := x % 2 ^ w + (x % 2 ^ (2 * w)) / 2 ^ w
    set xr := x >>> (2 * w)
    have hpow_mul : 2 ^ (2 * w * (k + 1)) = 2 ^ (2 * w * k) * 2 ^ (2 * w) := by
      rw [Nat.mul_succ, Nat.pow_add]
    have hxr_lt : xr < 2 ^ (2 * w * k) := by
      dsimp [xr]
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow_mul]
      exact hx
    have hs0_eq : s0 = lane w x 0 + lane w x 1 := by
      dsimp only [s0]
      unfold lane
      simp only [Nat.mul_zero, Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
      have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; ring_nf
      have hdiv : (x % 2 ^ (2 * w)) / 2 ^ w = (x / 2 ^ w) % 2 ^ w := by
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hdiv]
    have hs0_lt : s0 < 2 ^ (2 * w) := hs0_eq ▸ hsum 0 (Nat.succ_pos k)
    have hlane_xr : ∀ m, lane w xr m = lane w x (m + 2) := by
      intro m
      unfold lane
      dsimp [xr]
      rw [← Nat.shiftRight_add, show 2 * w + w * m = w * (m + 2) by ring]
    have hsum_xr : ∀ j < k, lane w xr (2 * j) + lane w xr (2 * j + 1) < 2 ^ (2 * w) := by
      intro j hj
      rw [hlane_xr, hlane_xr]
      have := hsum (j + 1) (Nat.succ_lt_succ hj)
      simpa [show 2 * (j + 1) = 2 * j + 2 by ring,
        show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring] using this
    obtain ⟨hy_lt, hy_lanes⟩ := swarStep_lanes w k xr hxr_lt hsum_xr
    set yr := swarStep w (swarMask w k) xr
    constructor
    · rw [hpow_mul]
      have : yr + 1 ≤ 2 ^ (2 * w * k) := hy_lt
      calc s0 + yr * 2 ^ (2 * w) < 2 ^ (2 * w) + yr * 2 ^ (2 * w) := Nat.add_lt_add_right hs0_lt _
        _ = (yr + 1) * 2 ^ (2 * w) := by ring
        _ ≤ 2 ^ (2 * w * k) * 2 ^ (2 * w) := Nat.mul_le_mul_right _ this
    · intro j hj
      cases j with
      | zero =>
        unfold lane
        simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hs0_lt]
        exact hs0_eq
      | succ j' =>
        have hj' : j' < k := Nat.lt_of_succ_lt_succ hj
        have hdiv : (s0 + yr * 2 ^ (2 * w)) >>> (2 * w * (j' + 1)) = yr >>> (2 * w * j') := by
          rw [show 2 * w * (j' + 1) = 2 * w + 2 * w * j' by ring, Nat.shiftRight_add,
            Nat.shiftRight_eq_div_pow (s0 + yr * 2 ^ (2 * w)),
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hs0_lt, Nat.zero_add]
        have hstep : lane (2 * w) (s0 + yr * 2 ^ (2 * w)) (j' + 1) = lane (2 * w) yr j' := by
          unfold lane; rw [hdiv]
        rw [hstep, hy_lanes j' hj', hlane_xr, hlane_xr]
        simp only [show 2 * (j' + 1) = 2 * j' + 2 by ring]

private lemma swarStep_bitCount {w k x x0 : Nat} (_hw : 1 ≤ w)
    (hx : x < 2 ^ (2 * w * k))
    (hlane : ∀ j < 2 * k, lane w x j = bitCount w (x0 >>> (w * j))) :
    let y := swarStep w (swarMask w k) x
    y < 2 ^ (2 * w * k) ∧ ∀ j < k, lane (2 * w) y j = bitCount (2 * w) (x0 >>> (2 * w * j)) := by
  have h2w : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
  have hsum : ∀ j < k, lane w x (2 * j) + lane w x (2 * j + 1) < 2 ^ (2 * w) := by
    intro j hj
    rw [hlane (2 * j) (by omega), hlane (2 * j + 1) (by omega)]
    have h1 := bitCount_le w (x0 >>> (w * (2 * j)))
    have h2 := bitCount_le w (x0 >>> (w * (2 * j + 1)))
    omega
  obtain ⟨hy_lt, hy_lanes⟩ := swarStep_lanes w k x hx hsum
  refine ⟨hy_lt, fun j hj => ?_⟩
  rw [hy_lanes j hj, hlane (2 * j) (by omega), hlane (2 * j + 1) (by omega)]
  have hadd : bitCount (2 * w) (x0 >>> (2 * w * j)) =
      bitCount w (x0 >>> (2 * w * j)) + bitCount w ((x0 >>> (2 * w * j)) >>> w) := by
    rw [show 2 * w = w + w by omega, bitCount_add]
  rw [hadd, ← Nat.shiftRight_add]
  simp only [show w * (2 * j) = 2 * w * j by ring,
    show w * (2 * j + 1) = 2 * w * j + w by ring]

private theorem M1_eq   : M1   = swarMask 1 128 := by decide +kernel
private theorem M2_eq   : M2   = swarMask 2 64  := by decide +kernel
private theorem M4_eq   : M4   = swarMask 4 32  := by decide +kernel
private theorem M8_eq   : M8   = swarMask 8 16  := by decide +kernel
private theorem M16_eq  : M16  = swarMask 16 8  := by decide +kernel
private theorem M32_eq  : M32  = swarMask 32 4  := by decide +kernel
private theorem M64_eq  : M64  = swarMask 64 2  := by decide +kernel
private theorem M128_eq : M128 = swarMask 128 1 := by decide +kernel

private lemma pop256_eq {x : Nat} (hx : x < 2 ^ 256) : pop256 x = bitCount 256 x := by
  unfold pop256
  rw [M1_eq, M2_eq, M4_eq, M8_eq, M16_eq, M32_eq, M64_eq, M128_eq]
  have h0 : ∀ j < 256, lane 1 x j = bitCount 1 (x >>> (1 * j)) := by
    intro j _
    unfold lane
    rw [bitCount_one]
    simp
  obtain ⟨h1_lt, h1⟩ := swarStep_bitCount (w := 1) (k := 128) (by omega) hx h0
  obtain ⟨h2_lt, h2⟩ := swarStep_bitCount (w := 2) (k := 64) (by omega) h1_lt h1
  obtain ⟨h3_lt, h3⟩ := swarStep_bitCount (w := 4) (k := 32) (by omega) h2_lt h2
  obtain ⟨h4_lt, h4⟩ := swarStep_bitCount (w := 8) (k := 16) (by omega) h3_lt h3
  obtain ⟨h5_lt, h5⟩ := swarStep_bitCount (w := 16) (k := 8) (by omega) h4_lt h4
  obtain ⟨h6_lt, h6⟩ := swarStep_bitCount (w := 32) (k := 4) (by omega) h5_lt h5
  obtain ⟨h7_lt, h7⟩ := swarStep_bitCount (w := 64) (k := 2) (by omega) h6_lt h6
  obtain ⟨h8_lt, h8⟩ := swarStep_bitCount (w := 128) (k := 1) (by omega) h7_lt h7
  have hfinal := h8 0 (by omega)
  unfold lane at hfinal
  simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt h8_lt] at hfinal
  exact hfinal



private lemma checkCP_sound :
    ∀ fuel acc pm cp, checkCP fuel acc pm cp = true →
      ∀ b < fuel, (cp >>> (17 * b)) &&& 0x1ffff = acc + bitCount (256 * b) pm
  | 0, _, _, _, _, b, hb => by omega
  | fuel + 1, acc, pm, cp, h, b, hb => by
    unfold checkCP at h
    split at h
    · rename_i heq
      have heq' : (cp &&& 0x1ffff) = acc := beq_iff_eq.mp heq
      cases b with
      | zero =>
        simp [heq', bitCount_zero]
      | succ b' =>
        have hb' : b' < fuel := Nat.lt_of_succ_lt_succ hb
        have ih := checkCP_sound fuel (acc + pop256 (pm &&& MASK256)) (pm >>> 256) (cp >>> 17) h b' hb'
        have hshift_cp : cp >>> (17 * (b' + 1)) = (cp >>> 17) >>> (17 * b') := by
          rw [show 17 * (b' + 1) = 17 + 17 * b' by ring, Nat.shiftRight_add]
        rw [hshift_cp, ih]
        have hmask256 : pm &&& MASK256 = pm % 2 ^ 256 := by
          unfold MASK256
          simp only [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        rw [hmask256, pop256_eq (Nat.mod_lt pm (Nat.two_pow_pos 256)),
          bitCount_mod_two_pow 256 256 pm (le_refl 256),
          Nat.add_assoc, ← bitCount_add, show 256 + 256 * b' = 256 * (b' + 1) by ring]
    · simp at h

private lemma count_bits {m : ℕ} (hm : m < M) : bitCount (m+1) primeMask = m.primeCounting := by
  unfold bitCount Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i < M := lt_of_lt_of_le (Finset.mem_range.mp hi) hm
  simp [primeMask_testBit_iff_prime hil]

private theorem checkpoints : checkCP 1827 0 primeMask C_PACKED = true := by decide +kernel
private lemma cp_eq (b : ℕ) (hb : b < 1827) :
    (C_PACKED >>> (17 * b)) &&& 0x1ffff = bitCount (256 * b) primeMask := by
  simpa only [Nat.zero_add] using checkCP_sound _ _ _ _ checkpoints b hb

private def piFast (m : ℕ) : ℕ :=
  let b := (m+1)/256
  let r := (m+1)%256
  ((C_PACKED >>> (17*b)) &&& 0x1ffff) +
    pop256 ((primeMask >>> (256*b)) &&& ((1 <<< r)-1))

private lemma piFast_eq_primeCounting {m : ℕ} (hm : m < M) :
    piFast m = Nat.primeCounting m := by
  unfold piFast
  dsimp only
  set L := m + 1
  set b := L / 256
  set r := L % 256
  have hb : b < 1827 := by unfold b L; unfold M at hm; omega
  have hr : r < 256 := Nat.mod_lt L (by omega)
  have hchunk_eq : (primeMask >>> (256 * b)) &&& ((1 <<< r) - 1) =
      (primeMask >>> (256 * b)) % 2 ^ r := by
    simp only [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hchunk_lt_r : (primeMask >>> (256 * b)) % 2 ^ r < 2 ^ r :=
    Nat.mod_lt _ (Nat.two_pow_pos r)
  have hchunk_lt_256 : (primeMask >>> (256 * b)) % 2 ^ r < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hchunk_lt_r (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hr))
  rw [cp_eq b hb, hchunk_eq, pop256_eq hchunk_lt_256,
    bitCount_of_lt_two_pow (Nat.le_of_lt hr) hchunk_lt_r,
    bitCount_mod_two_pow r r _ (le_refl r),
    ← bitCount_add,
    show 256 * b + r = L by dsimp [b, r]; exact Nat.div_add_mod L 256,
    count_bits hm]

private def endpoints : List (ℕ × ℕ × ℕ) := [
  (2, 1, 3), (3, 2, 7), (4, 4, 13), (5, 6, 19),
  (6, 10, 29), (7, 12, 37), (8, 16, 43), (9, 18, 53),
  (10, 22, 61), (11, 28, 71), (12, 30, 79), (13, 36, 89),
  (15, 40, 107), (16, 46, 113), (17, 52, 131), (19, 58, 151),
  (20, 66, 163), (22, 70, 181), (24, 78, 199), (25, 88, 223),
  (27, 96, 239), (28, 102, 251), (29, 106, 263), (30, 108, 271),
  (31, 112, 281), (33, 126, 311), (35, 136, 337), (37, 148, 359),
  (39, 156, 383), (41, 166, 409), (43, 178, 433), (46, 190, 463),
  (47, 198, 479), (49, 210, 503), (51, 226, 541), (52, 232, 557),
  (54, 238, 577), (56, 250, 601), (58, 262, 619), (60, 270, 647),
  (62, 280, 673), (64, 292, 701), (67, 310, 743), (70, 330, 787),
  (73, 348, 827), (76, 366, 863), (79, 382, 911), (82, 400, 953),
  (85, 420, 997), (88, 438, 1033), (91, 456, 1069), (94, 466, 1109),
  (97, 490, 1163), (99, 508, 1193), (102, 522, 1231), (108, 556, 1307),
  (112, 592, 1399), (115, 612, 1439), (119, 630, 1487), (122, 652, 1531),
  (126, 672, 1583), (130, 700, 1627), (135, 732, 1721), (140, 760, 1789),
  (146, 808, 1889), (149, 838, 1949), (153, 858, 2003), (157, 882, 2069),
  (163, 918, 2143), (168, 966, 2243), (173, 996, 2311), (179, 1030, 2393),
  (184, 1062, 2473), (188, 1096, 2551), (191, 1122, 2617), (196, 1152, 2687),
  (203, 1192, 2777), (209, 1236, 2861), (215, 1288, 2969), (220, 1318, 3061),
  (226, 1372, 3181), (233, 1428, 3301), (240, 1470, 3391), (245, 1510, 3491),
  (252, 1552, 3583), (259, 1600, 3697), (264, 1636, 3779), (271, 1692, 3907),
  (279, 1740, 4021), (287, 1800, 4157), (296, 1872, 4297), (305, 1948, 4481),
  (313, 2010, 4621), (322, 2080, 4783), (329, 2136, 4909), (339, 2206, 5051),
  (349, 2280, 5233), (357, 2350, 5399), (365, 2398, 5507), (374, 2466, 5659),
  (385, 2550, 5849), (397, 2658, 6073), (406, 2718, 6221), (417, 2790, 6379),
  (427, 2878, 6581), (437, 2962, 6779), (449, 3048, 6971), (463, 3168, 7229),
  (477, 3298, 7517), (491, 3388, 7723), (505, 3516, 8009), (517, 3612, 8231),
  (528, 3700, 8429), (539, 3796, 8641), (552, 3888, 8839), (566, 4002, 9109),
  (580, 4110, 9349), (594, 4230, 9613), (610, 4348, 9871), (627, 4492, 10193),
  (645, 4642, 10531), (662, 4792, 10867), (679, 4950, 11197), (695, 5080, 11503),
  (711, 5230, 11833), (730, 5392, 12197), (747, 5520, 12497), (766, 5668, 12829),
  (786, 5838, 13187), (806, 6028, 13619), (827, 6198, 13999), (842, 6352, 14341),
  (859, 6490, 14653), (879, 6660, 15017), (901, 6828, 15401), (923, 7000, 15803),
  (946, 7218, 16267), (973, 7476, 16843), (994, 7672, 17257), (1018, 7872, 17713),
  (1044, 8092, 18211), (1069, 8316, 18713), (1094, 8580, 19273), (1118, 8778, 19739),
  (1145, 9000, 20233), (1170, 9238, 20753), (1193, 9438, 21193), (1218, 9660, 21683),
  (1244, 9870, 22159), (1272, 10138, 22741), (1298, 10368, 23269), (1328, 10638, 23869),
  (1361, 10936, 24517), (1392, 11256, 25219), (1424, 11550, 25867), (1460, 11886, 26597),
  (1496, 12210, 27329), (1530, 12526, 28027), (1565, 12828, 28711), (1601, 13158, 29443),
  (1635, 13512, 30211), (1668, 13830, 30931), (1704, 14172, 31663), (1745, 14548, 32503),
  (1782, 14890, 33247), (1823, 15268, 34061), (1864, 15640, 34913), (1899, 16006, 35729),
  (1937, 16368, 36527), (1980, 16758, 37369), (2025, 17190, 38333), (2068, 17608, 39241),
  (2113, 18046, 40213), (2151, 18442, 41081), (2202, 18910, 42089), (2258, 19428, 43237),
  (2311, 19972, 44449), (2363, 20476, 45569), (2416, 21012, 46747), (2468, 21522, 47869),
  (2518, 22030, 48989), (2572, 22530, 50087), (2621, 23040, 51203), (2676, 23562, 52361),
  (2726, 24060, 53441), (2781, 24592, 54629), (2840, 25188, 55931), (2905, 25798, 57269),
  (2969, 26436, 58679), (3033, 27072, 60083), (3102, 27790, 61643), (3169, 28516, 63211),
  (3233, 29152, 64627), (3303, 29850, 66161), (3381, 30630, 67867), (3452, 31378, 69499),
  (3529, 32182, 71263), (3606, 32932, 72923), (3674, 33640, 74471), (3746, 34368, 76081),
  (3822, 35128, 77743), (3900, 35982, 79609), (3982, 36780, 81359), (4060, 37588, 83117),
  (4149, 38542, 85201), (4230, 39408, 87103), (4312, 40282, 89017), (4403, 41200, 91019),
  (4493, 42100, 92993), (4577, 42978, 94933), (4674, 43986, 97127), (4767, 44982, 99289),
  (4869, 46072, 101663), (4975, 47206, 104149), (5082, 48352, 106649), (5186, 49458, 109063),
  (5287, 50550, 111467), (5390, 51658, 113891), (5498, 52812, 116381), (5606, 53958, 118913),
  (5721, 55170, 121553), (5839, 56436, 124303), (5951, 57648, 126967), (6069, 58896, 129643),
  (6178, 60106, 132331), (6296, 61408, 135173), (6423, 62730, 138053), (6551, 64108, 141061),
  (6682, 65586, 144259), (6817, 67060, 147457), (6955, 68542, 150707), (7107, 70180, 154267),
  (7255, 71808, 157831), (7402, 73470, 161411), (7548, 75108, 165001), (7693, 76770, 168629),
  (7837, 78346, 172069), (7981, 79998, 175663), (8133, 81610, 179173), (8286, 83298, 182857),
  (8450, 85090, 186733), (8619, 86992, 190843), (8798, 88996, 195229), (8972, 90946, 199487),
  (9140, 92860, 203659), (9312, 94792, 207833), (9492, 96738, 212099), (9673, 98892, 216761),
  (9863, 100998, 221327), (10048, 103092, 225871), (10250, 105330, 230729), (10452, 107716, 235927),
  (10644, 109960, 240811), (10850, 112252, 245789), (11067, 114742, 251179), (11287, 117250, 256603),
  (11505, 119838, 262237), (11725, 122298, 267593), (11951, 124852, 273131), (12184, 127608, 279109),
  (12420, 130266, 284899), (12653, 133072, 290963), (12885, 135828, 296941), (13107, 138496, 302747),
  (13340, 141130, 308447), (13585, 143970, 314599), (13846, 146932, 321031), (14110, 149968, 327619),
  (14368, 152988, 334189), (14633, 156126, 340957), (14914, 159436, 348083), (15204, 162786, 355363),
  (15499, 166398, 363199), (15798, 170020, 371029), (16103, 173616, 378821), (16410, 177222, 386651),
  (16721, 180882, 394577), (17034, 184692, 402823), (17343, 188430, 410929), (17661, 192186, 419059),
  (17978, 196038, 427381), (18316, 199908, 435763), (18671, 204142, 444893), (19011, 208408, 454151),
  (19340, 212500, 462983), (19509, 216730, 467471)
]

private def covers (l : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (19509 ≤ l)
  | (h, a, b) :: rows =>
    decide (a < M ∧ b < M ∧ piFast a < l ∧ 2 * (h - 1) ≤ piFast b ∧
      b < 2 * l + 2 * (a + 1)) && covers h rows

private theorem covers_sound {rows : List (ℕ × ℕ × ℕ)} {l n : ℕ}
    (hc : covers l rows = true) (hn : 1 ≤ n) (hln : l ≤ n) (he : n < 19509) :
    (prime (2 * n) : ℤ) - 2 * prime n < 2 * n := by
  induction rows generalizing l with
  | nil =>
    simp [covers] at hc
    omega
  | cons row rows ih =>
    obtain ⟨h, a, b⟩ := row
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha, hb, hlo, hhi, hgap⟩, htail⟩ := hc
    by_cases hnh : n < h
    · rw [piFast_eq_primeCounting ha] at hlo
      rw [piFast_eq_primeCounting hb] at hhi
      change Nat.count Nat.Prime (a + 1) < l at hlo
      change 2 * (h - 1) ≤ Nat.count Nat.Prime (b + 1) at hhi
      have h1 : a + 1 ≤ prime n := by
        apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
        change Nat.count Nat.Prime (a + 1) ≤ n - 1
        omega
      have h2 : prime (2 * n) < b + 1 := by
        apply Nat.nth_lt_of_lt_count
        omega
      omega
    · exact ih htail (by omega)

set_option maxHeartbeats 2000000 in
private theorem verified : covers 1 endpoints = true := by decide +kernel

end OMA.A074766Prefix

open OMA.A074766Prefix in
theorem OMA.solution : OMA.R_oeis_a074766_R1.H1 := by
  intro n hn hlt
  exact covers_sound verified hn hn hlt
