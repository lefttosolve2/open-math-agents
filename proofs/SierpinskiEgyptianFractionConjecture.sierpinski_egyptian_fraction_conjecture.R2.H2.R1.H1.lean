import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1

/-! Finite verification of R2.H2.R1.H1 up to 10^17 via pruned CRT progressions and bitwise streams. -/

private def withNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | v + 1 => k (v + 1)

@[simp] private theorem withNat_eq {α : Type} (x : Nat) (k : Nat → α) :
    withNat x k = k x := by
  cases x <;> rfl

private def Goal (p : Nat) : Prop :=
  ∃ x : Nat, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : Nat,
    a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b)

private def acceptsRule (p r ta ua tb ub kind : Nat) : Bool :=
  (0 < r) && ((p + r ≤ 3 * p) && (((p + r) % 5 == 0) &&
  (let x := (p + r) / 5
   (x % ua == 0) && ((x % ub == 0) &&
   (let a := if ta == 0 then ua else x / ua
    let b := if tb == 0 then ub else x / ub
    if kind == 0 then (a + b) % r == 0 else (a + p * b) % r == 0)))))

private theorem sound_acceptsRule (p r ta ua tb ub kind : Nat)
    (h : acceptsRule p r ta ua tb ub kind = true) : Goal p := by
  unfold acceptsRule at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hr, hle, h5, hxua, hxub, hdiv⟩
  let x := (p + r) / 5
  let a := if ta = 0 then ua else x / ua
  let b := if tb = 0 then ub else x / ub
  have h5x : 5 * x = p + r := by
    have := Nat.div_add_mod (p + r) 5
    omega
  have ha : a ∣ x := by
    dsimp [a]
    by_cases hta : ta = 0
    · simp only [hta, ↓reduceIte]; exact Nat.dvd_of_mod_eq_zero hxua
    · simp only [hta, ↓reduceIte]
      refine ⟨ua, ?_⟩
      have hd := Nat.div_add_mod x ua
      rw [hxua, Nat.add_zero, Nat.mul_comm] at hd
      exact hd.symm
  have hb : b ∣ x := by
    dsimp [b]
    by_cases htb : tb = 0
    · simp only [htb, ↓reduceIte]; exact Nat.dvd_of_mod_eq_zero hxub
    · simp only [htb, ↓reduceIte]
      refine ⟨ub, ?_⟩
      have hd := Nat.div_add_mod x ub
      rw [hxub, Nat.add_zero, Nat.mul_comm] at hd
      exact hd.symm
  have hsub : 5 * x - p = r := by omega
  refine ⟨x, by omega, by omega, a, b, ha, hb, ?_⟩
  rw [hsub]
  by_cases hk : kind = 0
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv
    exact Or.inl (Nat.dvd_of_mod_eq_zero hdiv)
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv
    exact Or.inr (Nat.dvd_of_mod_eq_zero hdiv)

private def acceptsProg (M r0 r ta ua tb ub kind : Nat) : Bool :=
  (0 < r) && ((r ≤ 2000000000000000) && (((r0 + r) % 5 == 0) &&
  ((0 < ua) && ((0 < ub) &&
  ((M % (5 * ua) == 0) && ((M % (5 * ub) == 0) &&
  ((if ta == 0 then true else M % (5 * ua * r) == 0) &&
  ((if tb == 0 then true else M % (5 * ub * r) == 0) &&
  ((if kind == 0 then true else M % r == 0) &&
  (let x0 := (r0 + r) / 5
   (x0 % ua == 0) && ((x0 % ub == 0) &&
   (let a0 := if ta == 0 then ua else x0 / ua
    let b0 := if tb == 0 then ub else x0 / ub
    if kind == 0 then (a0 + b0) % r == 0 else (a0 + r0 * b0) % r == 0))))))))))))

private theorem div_shift_eq (r0 r M k u : Nat) (hM : M % (5 * u) = 0) :
    (r0 + M * k + r) / 5 = (r0 + r) / 5 + u * ((M / (5 * u)) * k) := by
  have hd := Nat.div_add_mod M (5 * u)
  rw [hM, Nat.add_zero] at hd
  have hrew : r0 + M * k + r = (r0 + r) + 5 * (u * ((M / (5 * u)) * k)) := by
    calc
      r0 + M * k + r = (r0 + r) + ((5 * u) * (M / (5 * u))) * k := by
        conv => lhs; rw [← hd]
        omega
      _ = (r0 + r) + 5 * (u * ((M / (5 * u)) * k)) := by
        simp [Nat.mul_assoc]
  rw [hrew]
  exact Nat.add_mul_div_left (r0 + r) (u * ((M / (5 * u)) * k)) (by decide : 0 < 5)

private theorem sound_acceptsProg (M r0 p r ta ua tb ub kind : Nat)
    (hlow : 1000000000000000 < p) (hpM : p % M = r0)
    (h : acceptsProg M r0 r ta ua tb ub kind = true) : Goal p := by
  apply sound_acceptsRule p r ta ua tb ub kind
  unfold acceptsProg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hr, hrle, hr5, hua0, hub0, hMua, hMub, hMta, hMtb, hMkr, hx0ua, hx0ub, hdiv0⟩
  have hp_eq0 : ∃ qM : Nat, p = r0 + M * qM := ⟨p / M, by have := Nat.div_add_mod p M; omega⟩
  rcases hp_eq0 with ⟨qM, hp_eq⟩
  have h5M : M % 5 = 0 := by
    have hdvd : 5 * ua ∣ M := Nat.dvd_of_mod_eq_zero hMua
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨ua, rfl⟩ hdvd)
  have hp5 : (p + r) % 5 = 0 := by
    rcases Nat.dvd_of_mod_eq_zero h5M with ⟨m5, hm5⟩
    have hpr : p + r = (r0 + r) + 5 * (m5 * qM) := by
      rw [hp_eq, hm5]; simp [Nat.mul_assoc]; omega
    rw [hpr, Nat.add_mul_mod_self_left, hr5]
  have hxa : (p + r) / 5 = (r0 + r) / 5 + ua * ((M / (5 * ua)) * qM) := by
    rw [hp_eq]; exact div_shift_eq r0 r M qM ua hMua
  have hxb : (p + r) / 5 = (r0 + r) / 5 + ub * ((M / (5 * ub)) * qM) := by
    rw [hp_eq]; exact div_shift_eq r0 r M qM ub hMub
  have hxua : ((p + r) / 5) % ua = 0 := by
    rw [hxa, Nat.add_mul_mod_self_left, hx0ua]
  have hxub : ((p + r) / 5) % ub = 0 := by
    rw [hxb, Nat.add_mul_mod_self_left, hx0ub]
  have ha_mod : (if ta = 0 then ua else ((p + r) / 5) / ua) % r =
      (if ta = 0 then ua else ((r0 + r) / 5) / ua) % r := by
    by_cases hta : ta = 0
    · simp [hta]
    · simp only [hta, ↓reduceIte, beq_iff_eq] at hMta ⊢
      rcases Nat.dvd_of_mod_eq_zero hMta with ⟨ma, hma⟩
      have hpr : p + r = (r0 + r) + 5 * (ua * (r * (ma * qM))) := by
        rw [hp_eq, hma]; simp [Nat.mul_assoc]; omega
      have hdiv5 : (p + r) / 5 = (r0 + r) / 5 + ua * (r * (ma * qM)) := by
        rw [hpr]; exact Nat.add_mul_div_left _ _ (by decide : 0 < 5)
      rw [hdiv5, Nat.add_mul_div_left _ _ hua0, Nat.add_mul_mod_self_left]
  have hb_mod : (if tb = 0 then ub else ((p + r) / 5) / ub) % r =
      (if tb = 0 then ub else ((r0 + r) / 5) / ub) % r := by
    by_cases htb : tb = 0
    · simp [htb]
    · simp only [htb, ↓reduceIte, beq_iff_eq] at hMtb ⊢
      rcases Nat.dvd_of_mod_eq_zero hMtb with ⟨mb, hmb⟩
      have hpr : p + r = (r0 + r) + 5 * (ub * (r * (mb * qM))) := by
        rw [hp_eq, hmb]; simp [Nat.mul_assoc]; omega
      have hdiv5 : (p + r) / 5 = (r0 + r) / 5 + ub * (r * (mb * qM)) := by
        rw [hpr]; exact Nat.add_mul_div_left _ _ (by decide : 0 < 5)
      rw [hdiv5, Nat.add_mul_div_left _ _ hub0, Nat.add_mul_mod_self_left]
  unfold acceptsRule
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨hr, by omega, hp5, hxua, hxub, ?_⟩
  by_cases hk : kind = 0
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hdiv0 ⊢
    rw [Nat.add_mod, ha_mod, hb_mod, ← Nat.add_mod, hdiv0]
  · simp only [hk, ↓reduceIte, beq_iff_eq] at hMkr hdiv0 ⊢
    have hp_mod_r : p % r = r0 % r := by
      rcases Nat.dvd_of_mod_eq_zero hMkr with ⟨mr, hmr⟩
      have hpr2 : p = r0 + r * (mr * qM) := by
        rw [hp_eq, hmr]; simp [Nat.mul_assoc]
      rw [hpr2, Nat.add_mul_mod_self_left]
    rw [Nat.add_mod, ha_mod, Nat.mul_mod, hp_mod_r, hb_mod, ← Nat.mul_mod, ← Nat.add_mod, hdiv0]

private def checkPruneList (M c : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (r, ta, ua, tb, ub, k) :: rest =>
    if acceptsProg M c r ta ua tb ub k then true else checkPruneList M c rest

private theorem sound_checkPruneList (M c p : Nat)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (hlow : 1000000000000000 < p) (hpM : p % M = c) :
    checkPruneList M c rules = true → Goal p := by
  induction rules with
  | nil => intro h; contradiction
  | cons hd tl ih =>
    rcases hd with ⟨r, ta, ua, tb, ub, k⟩
    simp only [checkPruneList]
    split
    · next hok => intro _; exact sound_acceptsProg M c p r ta ua tb ub k hlow hpM hok
    · next _ => exact ih

private def stepPrunedAux (M q mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) (r0 : Nat) :
    Nat → List Nat → List Nat
  | 0, acc => acc
  | j + 1, acc =>
    let cand := M * j + r0
    if useMask && !(mask.testBit (cand % q)) then
      stepPrunedAux M q mask useMask rules r0 j acc
    else if checkPruneList (M * q) cand rules then
      stepPrunedAux M q mask useMask rules r0 j acc
    else
      stepPrunedAux M q mask useMask rules r0 j (cand :: acc)

private def extendPruned (M q mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) : List Nat → List Nat
  | [] => []
  | r0 :: rs =>
    stepPrunedAux M q mask useMask rules r0 q (extendPruned M q mask useMask rules rs)

private theorem mem_stepPrunedAux_acc (M q mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) (r0 : Nat) :
    ∀ (n : Nat) (acc : List Nat) (y : Nat),
      y ∈ acc → y ∈ stepPrunedAux M q mask useMask rules r0 n acc
  | 0, _, _, hy => hy
  | j + 1, acc, y, hy => by
    simp only [stepPrunedAux]
    split
    · exact mem_stepPrunedAux_acc M q mask useMask rules r0 j acc y hy
    · split
      · exact mem_stepPrunedAux_acc M q mask useMask rules r0 j acc y hy
      · exact mem_stepPrunedAux_acc M q mask useMask rules r0 j _ y (List.mem_cons_of_mem _ hy)

private theorem stepPrunedAux_hit (M q mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat)) (r0 p : Nat)
    (hlow : 1000000000000000 < p) :
    ∀ (n : Nat) (acc : List Nat) (j : Nat),
      j < n →
      (useMask = true → mask.testBit ((M * j + r0) % q) = true) →
      p % (M * q) = M * j + r0 →
      Goal p ∨ (M * j + r0) ∈ stepPrunedAux M q mask useMask rules r0 n acc
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, acc, j, hj, hmk, hpMq => by
    simp only [stepPrunedAux]
    by_cases hjn : j = n
    · subst hjn
      have hcond1 : (useMask && !(mask.testBit ((M * j + r0) % q))) = false := by
        cases hum : useMask
        · rfl
        · simp [hmk hum]
      rw [hcond1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · next hpr =>
        exact Or.inl (sound_checkPruneList (M * q) (M * j + r0) p rules hlow hpMq hpr)
      · exact Or.inr (mem_stepPrunedAux_acc M q mask useMask rules r0 j _ _ (.head _))
    · have hlt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
      split
      · exact stepPrunedAux_hit M q mask useMask rules r0 p hlow n acc j hlt hmk hpMq
      · split <;> exact stepPrunedAux_hit M q mask useMask rules r0 p hlow n _ j hlt hmk hpMq

private theorem sound_extendPruned (M q mask : Nat) (useMask : Bool)
    (rules : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (rs : List Nat) (p : Nat)
    (hlow : 1000000000000000 < p) (hq : 0 < q)
    (hmask : useMask = true → mask.testBit (p % q) = true) :
    (∃ r0 ∈ rs, r0 < M ∧ p % M = r0) →
    Goal p ∨ (∃ c ∈ extendPruned M q mask useMask rules rs, c < M * q ∧ p % (M * q) = c) := by
  induction rs with
  | nil =>
    rintro ⟨_, hmem, _⟩
    nomatch hmem
  | cons r0 tl ih =>
    rintro ⟨r, hmem, hrlt, hpM⟩
    cases hmem with
    | tail _ htl =>
      rcases ih ⟨r, htl, hrlt, hpM⟩ with hg | ⟨c, hcmem, hclt, hpc⟩
      · exact Or.inl hg
      · exact Or.inr ⟨c, mem_stepPrunedAux_acc M q mask useMask rules r0 q _ c hcmem, hclt, hpc⟩
    | head =>
      let j := (p / M) % q
      have hj : j < q := Nat.mod_lt (p / M) hq
      have hcand_lt : M * j + r0 < M * q := by
        have hj1 : j + 1 ≤ q := hj
        have hmul : M * (j + 1) ≤ M * q := Nat.mul_le_mul_left M hj1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      have hp_decomp : p = (M * j + r0) + (M * q) * ((p / M) / q) := by
        have hd1 := Nat.div_add_mod p M
        have hd2 := Nat.div_add_mod (p / M) q
        have hsub : M * (p / M) = M * (q * ((p / M) / q) + j) := by
          dsimp [j]; rw [hd2]
        calc
          p = M * (p / M) + p % M := hd1.symm
          _ = M * (q * ((p / M) / q) + j) + r0 := by rw [hsub, hpM]
          _ = (M * j + r0) + (M * q) * ((p / M) / q) := by
            rw [Nat.mul_add]; simp [Nat.mul_assoc]; omega
      have hpMq : p % (M * q) = M * j + r0 := by
        conv => lhs; rw [hp_decomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcand_lt]
      have hcand_q : (M * j + r0) % q = p % q := by
        have hp_q : p = (M * j + r0) + q * (M * ((p / M) / q)) := by
          calc
            p = (M * j + r0) + (M * q) * ((p / M) / q) := hp_decomp
            _ = (M * j + r0) + q * (M * ((p / M) / q)) := by
              have hcomm : M * q = q * M := Nat.mul_comm M q
              rw [hcomm, Nat.mul_assoc]
        conv => rhs; rw [hp_q]
        rw [Nat.add_mul_mod_self_left]
      have hmk_cand : useMask = true → mask.testBit ((M * j + r0) % q) = true := by
        intro hum; rw [hcand_q]; exact hmask hum
      rcases stepPrunedAux_hit M q mask useMask rules r0 p hlow q (extendPruned M q mask useMask rules tl) j hj hmk_cand hpMq with hg | hmem2
      · exact Or.inl hg
      · exact Or.inr ⟨M * j + r0, hmem2, hcand_lt, hpMq⟩

private def baseBlockAux (q mask step : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    let prev := baseBlockAux q mask step t
    if mask.testBit ((step * t) % q) then prev ||| (1 <<< t) else prev

private def repBlock (b period : Nat) : Nat → Nat
  | 0 => b
  | k + 1 =>
    withNat (repBlock b period k) fun r =>
      r ||| (r <<< (period * (1 <<< k)))

private def mkStream (M q mask k : Nat) : Nat :=
  repBlock (baseBlockAux q mask (M % q) q) q k

private theorem one_lt_two_pow_succ : ∀ d : Nat, 1 < 2 ^ (d + 1)
  | 0 => by decide
  | d + 1 => by
    have ih := one_lt_two_pow_succ d
    rw [Nat.pow_succ]
    omega

private theorem one_testBit : ∀ d : Nat, (1 : Nat).testBit d = decide (d = 0)
  | 0 => rfl
  | d + 1 => by
    have h := Nat.testBit_lt_two_pow (one_lt_two_pow_succ d)
    simp [h]

private theorem testBit_one_shiftLeft (t i : Nat) : (1 <<< t).testBit i = decide (i = t) := by
  rw [Nat.testBit_shiftLeft, one_testBit]
  by_cases h1 : i = t
  · subst h1; simp
  · by_cases h2 : i ≥ t
    · have h3 : i - t ≠ 0 := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

private theorem testBit_baseBlockAux (q mask step : Nat) :
    ∀ (n i : Nat),
      (baseBlockAux q mask step n).testBit i =
        (decide (i < n) && mask.testBit ((step * i) % q))
  | 0, i => by simp [baseBlockAux]
  | t + 1, i => by
    simp only [baseBlockAux]
    have ih := testBit_baseBlockAux q mask step t i
    split
    · next hbit =>
      rw [Nat.testBit_or, ih, testBit_one_shiftLeft]
      by_cases hit : i = t
      · subst hit; simp [hbit]
      · by_cases hlt : i < t
        · have hlt2 : i < t + 1 := by omega
          simp [hit, hlt, hlt2]
        · have hnlt2 : ¬ (i < t + 1) := by omega
          simp [hit, hlt, hnlt2]
    · next hbit =>
      rw [ih]
      by_cases hit : i = t
      · subst hit
        have hf : mask.testBit ((step * i) % q) = false := Bool.eq_false_iff.mpr hbit
        simp [hf]
      · by_cases hlt : i < t
        · have hlt2 : i < t + 1 := by omega
          simp [hlt, hlt2]
        · have hnlt2 : ¬ (i < t + 1) := by omega
          simp [hlt, hnlt2]

private theorem testBit_repBlock (b q : Nat) (f : Nat → Bool)
    (hb : ∀ i, b.testBit i = (decide (i < q) && f (i % q))) :
    ∀ (k i : Nat),
      (repBlock b q k).testBit i = (decide (i < q * 2 ^ k) && f (i % q))
  | 0, i => by simp [repBlock, hb]
  | k + 1, i => by
    simp only [repBlock, withNat_eq]
    have hsh : q * (1 <<< k) = q * 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [testBit_repBlock b q f hb k i, testBit_repBlock b q f hb k (i - q * 2 ^ k)]
    have hpow : q * 2 ^ (k + 1) = q * 2 ^ k + q * 2 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    by_cases h1 : i < q * 2 ^ k
    · have h2 : ¬ (i ≥ q * 2 ^ k) := by omega
      have h3 : i < q * 2 ^ (k + 1) := by omega
      simp [h1, h2, h3]
    · have h2 : i ≥ q * 2 ^ k := by omega
      by_cases h3 : i < q * 2 ^ (k + 1)
      · have h4 : i - q * 2 ^ k < q * 2 ^ k := by omega
        have hmod : (i - q * 2 ^ k) % q = i % q := by
          have hi : i = (i - q * 2 ^ k) + q * 2 ^ k := by omega
          conv => rhs; rw [hi]
          rw [Nat.add_mul_mod_self_left]
        simp [h1, h2, h3, h4, hmod]
      · have h4 : ¬ (i - q * 2 ^ k < q * 2 ^ k) := by omega
        simp [h1, h2, h3, h4]

private theorem sound_stream_shift (M q mask k inv p0 j : Nat)
    (hq : 0 < q) (hbound : q + j ≤ q * 2 ^ k)
    (hinv : (M * inv) % q = 1)
    (hmask : mask.testBit ((p0 + M * j) % q) = true) :
    ((mkStream M q mask k) >>> (((p0 % q) * inv) % q)).testBit j = true := by
  let s := ((p0 % q) * inv) % q
  have hs : s < q := Nat.mod_lt _ hq
  have hsj : s + j < q * 2 ^ k := by omega
  rw [Nat.testBit_shiftRight]
  unfold mkStream
  have hb : ∀ i, (baseBlockAux q mask (M % q) q).testBit i =
      (decide (i < q) && mask.testBit (((M % q) * (i % q)) % q)) := by
    intro i
    rw [testBit_baseBlockAux]
    by_cases hi : i < q
    · rw [Nat.mod_eq_of_lt hi]
    · simp [hi]
  rw [testBit_repBlock _ q (fun u => mask.testBit (((M % q) * u) % q)) hb k (s + j)]
  simp only [hsj, decide_true, Bool.true_and]
  have hcong : ((M % q) * ((s + j) % q)) % q = (p0 + M * j) % q := by
    rw [← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
    have hs_eq : (M * s) % q = p0 % q := by
      dsimp [s]
      rw [Nat.mul_mod M, Nat.mod_mod, ← Nat.mul_mod M]
      have hcomm : M * ((p0 % q) * inv) = (p0 % q) * (M * inv) := by
        rw [← Nat.mul_assoc, Nat.mul_comm M (p0 % q), Nat.mul_assoc]
      rw [hcomm, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
    rw [hs_eq, ← Nat.add_mod]
  rw [hcong, hmask]

private def andGuard (b next : Nat) : Nat :=
  if b == 0 then 0 else b &&& next

private theorem andGuard_testBit (b next j : Nat)
    (hb : b.testBit j = true) (hn : next.testBit j = true) :
    (andGuard b next).testBit j = true := by
  unfold andGuard
  have hne : b ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb
  rw [beq_eq_false_iff_ne.mpr hne]
  simp [Nat.testBit_and, hb, hn]

private theorem and_true_bit (b next j : Nat)
    (hb : b.testBit j = true) (hn : next.testBit j = true) :
    (b &&& next).testBit j = true := by
  rw [Nat.testBit_and, hb, hn]; rfl

private def M0 : Nat := 278460
private def M1 : Nat := M0 * 5
private def M2 : Nat := M1 * 7
private def M3 : Nat := M2 * 2
private def M4 : Nat := M3 * 23
private def M5 : Nat := M4 * 19
private def M6 : Nat := M5 * 29

private def pruneRules1 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(14, 1, 5, 0, 5, 0), (9, 1, 5, 0, 5, 0)]
private def pruneRules2 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(49, 0, 2, 1, 2, 1), (49, 0, 2, 0, 5, 1), (49, 0, 5, 0, 2, 1), (49, 0, 5, 1, 5, 1), (49, 1, 2, 0, 2, 0)]
private def pruneRules3 : List (Nat × Nat × Nat × Nat × Nat × Nat) := []
private def pruneRules4 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(69, 0, 10, 1, 10, 1), (69, 1, 10, 0, 10, 0), (69, 0, 35, 1, 35, 1)]
private def pruneRules5 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(69, 1, 19, 0, 19, 0), (69, 1, 266, 0, 266, 0), (19, 0, 1, 0, 46, 1), (19, 0, 46, 0, 1, 1), (19, 1, 92, 0, 92, 0), (19, 0, 8, 0, 1, 1), (19, 0, 4, 1, 8, 1), (19, 1, 184, 0, 184, 0), (49, 1, 19, 0, 19, 0), (49, 0, 2, 0, 19, 1), (19, 1, 10, 0, 1, 0), (19, 1, 5, 0, 5, 0), (19, 0, 2, 0, 5, 1)]
private def pruneRules6 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(174, 0, 5, 1, 5, 1), (69, 0, 551, 0, 1, 0), (69, 1, 203, 0, 203, 0), (69, 0, 1, 0, 203, 1), (69, 0, 203, 0, 1, 1), (29, 0, 15, 1, 15, 1), (29, 1, 15, 0, 15, 0), (29, 0, 10, 1, 10, 1), (29, 0, 6, 0, 5, 1), (29, 1, 15, 0, 5, 0), (29, 1, 10, 0, 5, 0), (69, 1, 1015, 0, 1015, 0)]

private structure Streams where
  s43 : Nat
  s59 : Nat
  s47 : Nat
  s11 : Nat
  s89 : Nat
  s37 : Nat
  s31 : Nat
  s67 : Nat
  s41 : Nat
  s83 : Nat
  s53 : Nat
  s73 : Nat
  s97 : Nat
  s107 : Nat
  s127 : Nat
  s103 : Nat
  s109 : Nat
  s101 : Nat
  s61 : Nat
  s113 : Nat
  s79 : Nat
  s71 : Nat

private def sieveBits (st : Streams) (p0 nSteps : Nat) : Nat :=
  let b := (1 <<< nSteps) - 1
  let b := b &&& (st.s43 >>> (((p0 % 43) * 18) % 43))
  let b := b &&& (st.s59 >>> (((p0 % 59) * 55) % 59))
  let b := b &&& (st.s47 >>> (((p0 % 47) * 14) % 47))
  let b := b &&& (st.s11 >>> (((p0 % 11) * 6) % 11))
  let b := b &&& (st.s89 >>> (((p0 % 89) * 11) % 89))
  let b := andGuard b (st.s37 >>> (((p0 % 37) * 28) % 37))
  let b := andGuard b (st.s31 >>> (((p0 % 31) * 8) % 31))
  let b := andGuard b (st.s67 >>> (((p0 % 67) * 55) % 67))
  let b := andGuard b (st.s41 >>> (((p0 % 41) * 21) % 41))
  let b := andGuard b (st.s83 >>> (((p0 % 83) * 47) % 83))
  let b := andGuard b (st.s53 >>> (((p0 % 53) * 20) % 53))
  let b := andGuard b (st.s73 >>> (((p0 % 73) * 7) % 73))
  let b := andGuard b (st.s97 >>> (((p0 % 97) * 19) % 97))
  let b := andGuard b (st.s107 >>> (((p0 % 107) * 79) % 107))
  let b := andGuard b (st.s127 >>> (((p0 % 127) * 42) % 127))
  let b := andGuard b (st.s103 >>> (((p0 % 103) * 64) % 103))
  let b := andGuard b (st.s109 >>> (((p0 % 109) * 103) % 109))
  let b := andGuard b (st.s101 >>> (((p0 % 101) * 5) % 101))
  let b := andGuard b (st.s61 >>> (((p0 % 61) * 46) % 61))
  let b := andGuard b (st.s113 >>> (((p0 % 113) * 15) % 113))
  let b := andGuard b (st.s79 >>> (((p0 % 79) * 51) % 79))
  let b := andGuard b (st.s71 >>> (((p0 % 71) * 70) % 71))
  b

private def canonicalStreams : Streams := { s43 := mkStream M6 43 340798646 14, s59 := mkStream M6 59 2323434605418366 13, s47 := mkStream M6 47 18835637523434 14, s11 := mkStream M6 11 1594 16, s89 := mkStream M6 89 46407209737292398989844478 13, s37 := mkStream M6 37 12048781294 14, s31 := mkStream M6 31 1916651182 14, s67 := mkStream M6 67 3660145826484698782 13, s41 := mkStream M6 41 1867241186814 14, s83 := mkStream M6 83 1257535800131598351022014 13, s53 := mkStream M6 53 1235138021096878 13, s73 := mkStream M6 73 801827491959699061758 13, s97 := mkStream M6 97 13273208295288282532824480766 13, s107 := mkStream M6 107 1534246092520493449164376367102 12, s127 := mkStream M6 127 4624538610445492180189527913733283838 12, s103 := mkStream M6 103 216860567636961622674791858174 12, s109 := mkStream M6 109 131160268505048864256579317530622 12, s101 := mkStream M6 101 2182831581441917915888233737982 12, s61 := mkStream M6 61 2273613226524528638 13, s113 := mkStream M6 113 2086600993532990144149029168045694 12, s79 := mkStream M6 79 90262783041439694060286 13, s71 := mkStream M6 71 1904538357533391683582 13 }

private theorem sound_sieveBits (p0 nSteps j : Nat)
    (hj : j < nSteps) (hn : nSteps ≤ 404819)
    (hm43 : (340798646 : Nat).testBit ((p0 + M6 * j) % 43) = true)
    (hm59 : (2323434605418366 : Nat).testBit ((p0 + M6 * j) % 59) = true)
    (hm47 : (18835637523434 : Nat).testBit ((p0 + M6 * j) % 47) = true)
    (hm11 : (1594 : Nat).testBit ((p0 + M6 * j) % 11) = true)
    (hm89 : (46407209737292398989844478 : Nat).testBit ((p0 + M6 * j) % 89) = true)
    (hm37 : (12048781294 : Nat).testBit ((p0 + M6 * j) % 37) = true)
    (hm31 : (1916651182 : Nat).testBit ((p0 + M6 * j) % 31) = true)
    (hm67 : (3660145826484698782 : Nat).testBit ((p0 + M6 * j) % 67) = true)
    (hm41 : (1867241186814 : Nat).testBit ((p0 + M6 * j) % 41) = true)
    (hm83 : (1257535800131598351022014 : Nat).testBit ((p0 + M6 * j) % 83) = true)
    (hm53 : (1235138021096878 : Nat).testBit ((p0 + M6 * j) % 53) = true)
    (hm73 : (801827491959699061758 : Nat).testBit ((p0 + M6 * j) % 73) = true)
    (hm97 : (13273208295288282532824480766 : Nat).testBit ((p0 + M6 * j) % 97) = true)
    (hm107 : (1534246092520493449164376367102 : Nat).testBit ((p0 + M6 * j) % 107) = true)
    (hm127 : (4624538610445492180189527913733283838 : Nat).testBit ((p0 + M6 * j) % 127) = true)
    (hm103 : (216860567636961622674791858174 : Nat).testBit ((p0 + M6 * j) % 103) = true)
    (hm109 : (131160268505048864256579317530622 : Nat).testBit ((p0 + M6 * j) % 109) = true)
    (hm101 : (2182831581441917915888233737982 : Nat).testBit ((p0 + M6 * j) % 101) = true)
    (hm61 : (2273613226524528638 : Nat).testBit ((p0 + M6 * j) % 61) = true)
    (hm113 : (2086600993532990144149029168045694 : Nat).testBit ((p0 + M6 * j) % 113) = true)
    (hm79 : (90262783041439694060286 : Nat).testBit ((p0 + M6 * j) % 79) = true)
    (hm71 : (1904538357533391683582 : Nat).testBit ((p0 + M6 * j) % 71) = true)
    : (sieveBits canonicalStreams p0 nSteps).testBit j = true := by
  unfold sieveBits
  have hinit : ((1 <<< nSteps) - 1).testBit j = true := by
    have hsh : (1 <<< nSteps) = 2 ^ nSteps := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hbit43 : (canonicalStreams.s43 >>> (((p0 % 43) * 18) % 43)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 43 340798646 14 18 p0 j (by decide) (by omega) rfl hm43
  have hstep0 : (((1 <<< nSteps) - 1) &&& (canonicalStreams.s43 >>> (((p0 % 43) * 18) % 43))).testBit j = true := by
    rw [Nat.testBit_and, hinit, hbit43]; rfl
  have hbit59 : (canonicalStreams.s59 >>> (((p0 % 59) * 55) % 59)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 59 2323434605418366 13 55 p0 j (by decide) (by omega) rfl hm59
  have hstep1 := and_true_bit _ _ j hstep0 hbit59
  have hbit47 : (canonicalStreams.s47 >>> (((p0 % 47) * 14) % 47)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 47 18835637523434 14 14 p0 j (by decide) (by omega) rfl hm47
  have hstep2 := and_true_bit _ _ j hstep1 hbit47
  have hbit11 : (canonicalStreams.s11 >>> (((p0 % 11) * 6) % 11)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 11 1594 16 6 p0 j (by decide) (by omega) rfl hm11
  have hstep3 := and_true_bit _ _ j hstep2 hbit11
  have hbit89 : (canonicalStreams.s89 >>> (((p0 % 89) * 11) % 89)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 89 46407209737292398989844478 13 11 p0 j (by decide) (by omega) rfl hm89
  have hstep4 := and_true_bit _ _ j hstep3 hbit89
  have hbit37 : (canonicalStreams.s37 >>> (((p0 % 37) * 28) % 37)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 37 12048781294 14 28 p0 j (by decide) (by omega) rfl hm37
  have hstep5 := andGuard_testBit _ _ j hstep4 hbit37
  have hbit31 : (canonicalStreams.s31 >>> (((p0 % 31) * 8) % 31)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 31 1916651182 14 8 p0 j (by decide) (by omega) rfl hm31
  have hstep6 := andGuard_testBit _ _ j hstep5 hbit31
  have hbit67 : (canonicalStreams.s67 >>> (((p0 % 67) * 55) % 67)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 67 3660145826484698782 13 55 p0 j (by decide) (by omega) rfl hm67
  have hstep7 := andGuard_testBit _ _ j hstep6 hbit67
  have hbit41 : (canonicalStreams.s41 >>> (((p0 % 41) * 21) % 41)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 41 1867241186814 14 21 p0 j (by decide) (by omega) rfl hm41
  have hstep8 := andGuard_testBit _ _ j hstep7 hbit41
  have hbit83 : (canonicalStreams.s83 >>> (((p0 % 83) * 47) % 83)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 83 1257535800131598351022014 13 47 p0 j (by decide) (by omega) rfl hm83
  have hstep9 := andGuard_testBit _ _ j hstep8 hbit83
  have hbit53 : (canonicalStreams.s53 >>> (((p0 % 53) * 20) % 53)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 53 1235138021096878 13 20 p0 j (by decide) (by omega) rfl hm53
  have hstep10 := andGuard_testBit _ _ j hstep9 hbit53
  have hbit73 : (canonicalStreams.s73 >>> (((p0 % 73) * 7) % 73)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 73 801827491959699061758 13 7 p0 j (by decide) (by omega) rfl hm73
  have hstep11 := andGuard_testBit _ _ j hstep10 hbit73
  have hbit97 : (canonicalStreams.s97 >>> (((p0 % 97) * 19) % 97)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 97 13273208295288282532824480766 13 19 p0 j (by decide) (by omega) rfl hm97
  have hstep12 := andGuard_testBit _ _ j hstep11 hbit97
  have hbit107 : (canonicalStreams.s107 >>> (((p0 % 107) * 79) % 107)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 107 1534246092520493449164376367102 12 79 p0 j (by decide) (by omega) rfl hm107
  have hstep13 := andGuard_testBit _ _ j hstep12 hbit107
  have hbit127 : (canonicalStreams.s127 >>> (((p0 % 127) * 42) % 127)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 127 4624538610445492180189527913733283838 12 42 p0 j (by decide) (by omega) rfl hm127
  have hstep14 := andGuard_testBit _ _ j hstep13 hbit127
  have hbit103 : (canonicalStreams.s103 >>> (((p0 % 103) * 64) % 103)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 103 216860567636961622674791858174 12 64 p0 j (by decide) (by omega) rfl hm103
  have hstep15 := andGuard_testBit _ _ j hstep14 hbit103
  have hbit109 : (canonicalStreams.s109 >>> (((p0 % 109) * 103) % 109)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 109 131160268505048864256579317530622 12 103 p0 j (by decide) (by omega) rfl hm109
  have hstep16 := andGuard_testBit _ _ j hstep15 hbit109
  have hbit101 : (canonicalStreams.s101 >>> (((p0 % 101) * 5) % 101)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 101 2182831581441917915888233737982 12 5 p0 j (by decide) (by omega) rfl hm101
  have hstep17 := andGuard_testBit _ _ j hstep16 hbit101
  have hbit61 : (canonicalStreams.s61 >>> (((p0 % 61) * 46) % 61)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 61 2273613226524528638 13 46 p0 j (by decide) (by omega) rfl hm61
  have hstep18 := andGuard_testBit _ _ j hstep17 hbit61
  have hbit113 : (canonicalStreams.s113 >>> (((p0 % 113) * 15) % 113)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 113 2086600993532990144149029168045694 12 15 p0 j (by decide) (by omega) rfl hm113
  have hstep19 := andGuard_testBit _ _ j hstep18 hbit113
  have hbit79 : (canonicalStreams.s79 >>> (((p0 % 79) * 51) % 79)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 79 90262783041439694060286 13 51 p0 j (by decide) (by omega) rfl hm79
  have hstep20 := andGuard_testBit _ _ j hstep19 hbit79
  have hbit71 : (canonicalStreams.s71 >>> (((p0 % 71) * 70) % 71)).testBit j = true := by
    dsimp only [canonicalStreams]
    exact sound_stream_shift M6 71 1904538357533391683582 13 70 p0 j (by decide) (by omega) rfl hm71
  have hstep21 := andGuard_testBit _ _ j hstep20 hbit71
  exact hstep21

private def checkAndBuildMask (p0 M : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (j, r, ta, ua, tb, ub, k) :: rest, acc =>
    if acceptsRule (p0 + M * j) r ta ua tb ub k then
      checkAndBuildMask p0 M rest (acc ||| (1 <<< j))
    else
      none

private theorem sound_checkAndBuildMask (p0 M : Nat) :
    ∀ (ws : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) (acc clearMask : Nat),
      checkAndBuildMask p0 M ws acc = some clearMask →
      ∀ j, clearMask.testBit j = true →
      acc.testBit j = true ∨ Goal (p0 + M * j)
  | [], acc, clearMask, h, j, hbit => by
    simp only [checkAndBuildMask, Option.some.injEq] at h
    subst h
    exact Or.inl hbit
  | (j0, r, ta, ua, tb, ub, k) :: rest, acc, clearMask, h, j, hbit => by
    simp only [checkAndBuildMask] at h
    by_cases hok : acceptsRule (p0 + M * j0) r ta ua tb ub k = true
    · simp only [hok, ↓reduceIte] at h
      rcases sound_checkAndBuildMask p0 M rest (acc ||| (1 <<< j0)) clearMask h j hbit with hacc | hg
      · rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true] at hacc
        rcases hacc with ha | hj0
        · exact Or.inl ha
        · have hjeq : j = j0 := of_decide_eq_true hj0
          subst hjeq
          exact Or.inr (sound_acceptsRule (p0 + M * j) r ta ua tb ub k hok)
      · exact Or.inr hg
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
      nomatch h

private def LOW : Nat := 1000000000000000
private def HIGH : Nat := 100000000000000000

private def verifyRemsCert (st : Streams) :
    List Nat → List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) → Bool
  | [], _ => true
  | _, [] => false
  | r0 :: rs, ws :: wss =>
    let p0 := r0 + M6 * ((LOW - r0) / M6 + 1)
    if HIGH < p0 then
      verifyRemsCert st rs wss
    else
      let nSteps := (HIGH - p0) / M6 + 1
      let bits := sieveBits st p0 nSteps
      match checkAndBuildMask p0 M6 ws 0 with
      | none => false
      | some clearMask =>
        ((bits ||| clearMask) == clearMask) && verifyRemsCert st rs wss

private theorem sound_verifyRemsCert (st : Streams) :
    ∀ (rs : List Nat) (wss : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat))),
      verifyRemsCert st rs wss = true →
      ∀ r0, r0 ∈ rs →
        r0 + M6 * ((LOW - r0) / M6 + 1) ≤ HIGH →
        ∀ j,
          (sieveBits st (r0 + M6 * ((LOW - r0) / M6 + 1))
            ((HIGH - (r0 + M6 * ((LOW - r0) / M6 + 1))) / M6 + 1)).testBit j = true →
          Goal ((r0 + M6 * ((LOW - r0) / M6 + 1)) + M6 * j) := by
  intro rs
  induction rs with
  | nil =>
    intro _ _ _ hmem _ _ _
    nomatch hmem
  | cons r tl ih =>
    intro wss hv r0 hmem hp0 j hbit
    cases wss with
    | nil =>
      unfold verifyRemsCert at hv
      nomatch hv
    | cons ws wss2 =>
      unfold verifyRemsCert at hv
      cases hmem with
      | head =>
        have hnlt : ¬ (HIGH < r + M6 * ((LOW - r) / M6 + 1)) := Nat.not_lt.mpr hp0
        simp only [hnlt, ↓reduceIte] at hv
        cases hcm : checkAndBuildMask (r + M6 * ((LOW - r) / M6 + 1)) M6 ws 0 with
        | none =>
          rw [hcm] at hv
          nomatch hv
        | some clearMask =>
          rw [hcm] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          have hcm_bit : clearMask.testBit j = true := by
            rw [← hv.1, Nat.testBit_or, hbit]
            rfl
          rcases sound_checkAndBuildMask _ M6 ws 0 clearMask hcm j hcm_bit with h0 | hg
          · simp at h0
          · exact hg
      | tail _ htl =>
        by_cases hgt : HIGH < r + M6 * ((LOW - r) / M6 + 1)
        · simp only [hgt, ↓reduceIte] at hv
          exact ih wss2 hv r0 htl hp0 j hbit
        · simp only [hgt, ↓reduceIte] at hv
          cases hcm : checkAndBuildMask (r + M6 * ((LOW - r) / M6 + 1)) M6 ws 0 with
          | none =>
            rw [hcm] at hv
            nomatch hv
          | some clearMask =>
            rw [hcm] at hv
            simp only [Bool.and_eq_true] at hv
            exact ih wss2 hv.2 r0 htl hp0 j hbit

private def certChunk0 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(120888,4,0,179,0,1,0),(140535,54,1,1903,0,1903,0),(249272,14,1,597,0,597,0),(249879,44,0,519,0,1,1),(276582,89,0,22,0,1,1),(286364,4,0,191,0,1,0),(295081,79,0,10664,0,1,0),(341241,44,0,453,0,31,0)],
  [(7172,54,1,61,0,1,0),(142230,49,0,685,0,1,0),(162933,59,0,1158,0,139,1),(299932,29,1,66,0,1,0)],
  [(6163,74,0,4521,0,1,1),(31059,69,1,193,0,1,0),(109599,24,0,2255,0,1,0),(226054,29,1,358,0,1,0),(279435,14,0,167,0,1,0),(305999,4,0,167,0,1,0),(320806,74,0,123,1,615,1),(391763,9,0,197,0,1,0)],
  [(41101,29,1,22,0,1,0),(46840,99,1,380860,0,1,0),(134189,59,1,109,0,109,0),(199215,29,1,22,0,1,0),(274196,29,1,362,0,362,0),(280442,39,0,584,0,1,0),(283667,74,0,3,0,55,1),(312537,29,1,22,0,1,0),(344024,24,0,167,0,1,0),(373334,29,0,10758,0,1,0)],
  [(40761,24,0,695,0,1,0),(52607,74,1,3685,0,1,1),(185783,64,0,13,0,43,1),(205334,89,0,1,0,54,1),(250192,29,0,222,1,222,1),(374446,64,0,1,1,403,1)],
  [(18560,29,0,869,0,1,0),(61553,4,0,179,0,1,0),(153514,9,0,314,0,1,0),(244022,89,1,382,0,191,1),(258520,89,1,298,0,298,1)],
  [(24532,4,0,163,0,1,0),(102828,29,0,579,0,1,0),(105085,14,0,447,0,1,0),(133496,9,1,346,0,346,0),(142782,14,0,447,0,1,0),(153813,39,0,3392,0,1,0),(244586,39,0,584,0,1,0),(286877,29,0,11,1,11,1),(298928,74,0,1,1,15,1),(308255,39,0,5459,0,1,0),(311184,64,1,7267,0,1,0),(325030,44,0,131,0,1,0),(361009,29,1,249,0,1,0),(362607,94,1,109,0,1,0)],
  [(65531,29,1,222,0,1,0),(203701,9,1,149,0,149,0),(242539,29,1,222,0,1,0),(303135,44,1,447,0,1,0),(315725,29,1,222,0,1,0),(323725,29,1,1146,0,191,1)],
  [(104434,24,0,6215,0,1,0),(113878,64,0,17407,0,1,0),(120167,54,0,9071,0,1,0),(135834,34,0,781,0,1,0),(155353,49,1,358,0,179,0),(169660,14,1,151,0,1,0),(224562,14,1,137,0,1,0),(255836,19,1,278,0,139,0),(320020,14,0,447,0,1,0)],
  [(15905,19,1,11,0,1,0),(125738,44,1,31,0,1,0),(146016,59,1,372,0,93,0),(155506,19,1,11,0,1,0),(327764,14,0,181,0,1,0),(335850,14,1,597,0,597,0),(346730,19,1,11,0,1,0),(359941,19,1,11,0,1,0)],
  [(28931,9,1,131,0,131,0),(126222,19,1,334,0,1,0),(170824,29,1,186,0,62,0),(180592,29,0,327,0,1,1),(201599,19,1,11,0,1,0),(246192,74,0,3,0,95,1),(327151,44,1,81,0,27,0),(395532,29,1,314,0,2,0)],
  [(2162,9,1,149,0,149,0),(36350,29,1,79,0,1,0),(123596,29,0,186,1,186,1),(135679,19,1,11,0,1,0),(135902,44,0,13199,0,1,0),(159767,44,1,999,0,1,0),(171154,14,1,151,0,1,0),(356560,19,0,151,0,1,0)],
  [(36473,19,1,11,0,1,0),(96016,9,1,274,0,274,0),(196125,44,1,31,0,1,0),(204732,74,0,15,1,285,1),(270532,54,0,197,0,1,1)],
  [(50807,34,0,917,0,1,0),(74960,59,0,2,0,109,1),(126827,19,1,11,0,1,0),(150051,29,1,37,0,1,0),(161863,24,0,695,0,1,0),(170078,74,1,57,0,1,0),(209242,19,0,151,0,1,0),(213656,19,1,197,0,197,0),(233772,54,0,89,0,1,1),(254012,29,0,579,0,1,0),(372357,19,1,524,0,1,0)],
  [(71311,14,1,597,0,597,0),(77571,54,0,1529,0,1,1),(217602,19,1,11,0,1,0),(292680,44,0,2727,0,1,0),(302081,54,1,16999,0,1,0),(303038,29,1,942,0,157,1),(343473,34,1,3157,0,287,0)],
  [(5100,19,1,11,0,1,0),(42143,29,1,22,0,1,0),(101785,29,1,22,0,1,0),(127112,19,0,1177,0,1,0),(278123,24,0,4895,0,1,0)],
  [(11797,29,0,222,1,222,1),(39858,74,0,3,0,19,1),(95007,4,0,167,0,1,0),(111438,29,0,6882,0,11,1),(112486,19,1,197,0,197,0),(135400,9,0,386,0,1,0),(195163,9,0,278,0,1,0),(284933,44,1,81,0,27,0),(327825,29,1,158,0,2,0),(366195,54,1,61,0,1,0)],
  [(5208,19,1,11,0,1,0),(10711,74,1,25365,0,1,0),(44990,29,0,3,0,11,1),(149903,29,0,219,1,219,1),(161983,9,0,197,0,1,0),(248198,19,1,11,0,1,0),(295028,14,0,139,0,1,0)],
  [(37703,39,0,179,0,16,0),(49845,54,1,61,0,1,0),(82513,9,0,314,0,1,0),(207912,14,1,137,0,1,0),(260426,9,1,151,0,1,0),(262717,39,0,2612,0,1,0),(277654,14,0,573,0,1,0),(281141,49,1,3737,0,101,0)],
  [(5667,74,0,3,1,15,1),(76789,54,0,61,0,47,0),(156466,74,0,1,1,15,1),(291443,74,1,183,0,1,0),(324082,74,0,1,1,5,1),(347572,14,0,181,0,1,0),(355269,89,1,477,0,1,0)],
  [(58179,19,0,278,0,1,1),(196638,19,0,1342,0,1,1),(248438,59,0,1644,0,1,1),(301588,9,1,346,0,346,0),(322424,19,1,181,0,1,0),(353427,4,0,179,0,1,0),(386752,9,1,33233,0,167,0)],
  [(114274,54,0,113,1,113,1),(128875,54,1,7729,0,1,0),(189505,19,0,1,0,236,1),(220692,9,1,149,0,149,0),(274829,64,0,559,0,1,1),(301688,29,0,11,1,11,1),(366987,44,1,31,0,1,0),(379133,49,1,105610,0,179,0),(387403,64,1,4891,0,73,0),(388186,9,0,197,0,1,0),(399142,34,0,917,0,1,0)],
  [(15510,49,0,33221,0,1,0),(44153,34,1,1099,0,157,0),(150886,14,0,489,0,1,0),(154319,34,1,163,0,1,0),(194961,69,1,4921,0,37,0),(197367,4,0,151,0,1,0),(384142,29,1,186,0,62,0)],
  [(4482,64,1,43,0,1,0),(5577,9,1,167,0,167,0),(10942,89,1,137,0,137,0),(51738,59,1,151,0,1,0),(74966,54,0,121,1,121,1),(103576,9,1,131,0,131,0),(123612,19,1,262,0,1,1),(165921,54,0,1,0,71,1),(174617,74,1,635,0,127,1),(373766,19,0,1,0,236,1)],
  [(64916,74,1,165,0,33,0),(128604,69,1,3781,0,1,0),(181484,14,1,179,0,1,0),(205266,29,1,139,0,1,0),(235119,69,1,779,0,779,0),(275492,4,0,199,0,1,0),(326480,14,1,151,0,1,0),(332096,49,1,2825,0,113,0)],
  [(16805,79,1,1363,0,1,0),(50250,19,1,67,0,1,0),(80035,29,1,822,0,1,0),(126081,64,0,79,0,169,1),(206711,19,0,772,0,1,1),(226473,4,0,131,0,1,0),(274214,49,0,505,0,83,0),(298217,19,1,67,0,1,0),(298240,34,0,917,0,1,0),(307787,24,0,167,0,1,0),(323438,34,1,1177,0,11,0),(324073,9,1,382,0,382,0),(338689,74,0,1,1,15,1),(396711,19,0,1342,0,1,1)],
  [(18372,19,1,7169,0,1,0),(65454,19,1,44,0,1,0),(104169,29,1,22,0,11,0),(113206,19,0,524,0,1,1),(168783,29,1,22,0,11,0),(285091,19,1,44,0,1,0),(338936,19,1,44,0,1,0),(367028,29,0,173,0,1,0)],
  [(3304,74,0,3,1,15,1),(11365,54,1,151,0,1,1),(39424,14,0,447,0,1,0),(148771,29,1,22,0,1,0),(159111,4,0,199,0,1,0),(230572,19,1,44,0,1,0),(261150,9,1,149,0,149,0),(307089,14,0,573,0,1,0),(359385,9,0,278,0,1,0),(371972,24,0,815,0,1,0)],
  [(84738,29,0,222,1,222,1),(171859,14,0,181,0,1,0),(210817,84,1,1243,0,1,0),(278398,29,0,2,0,199,1),(318931,44,0,963,0,1,1)],
  [(64836,49,1,7334,0,19,0),(79843,14,1,471,0,471,0),(81202,74,0,3,0,53,1),(152007,29,0,6,0,167,1),(175661,29,0,111,0,1,1),(203258,39,0,3938,0,1,0),(231357,29,0,3,0,11,1),(254707,19,0,151,0,1,0),(277397,19,1,44,0,1,0),(324862,19,1,44,0,1,0),(353806,44,1,139,0,1,0)],
  [(15283,19,1,44,0,1,0),(109091,19,1,1298,0,1,0),(186167,44,0,65427,0,1,0),(193778,9,0,197,0,1,0),(197188,49,0,7790,0,1,0),(345162,19,1,44,0,1,0),(387194,19,0,35738,0,1,0)],
  [(61679,29,0,66,0,1,1),(74301,19,1,44,0,1,0),(121838,4,0,131,0,1,0),(125471,54,1,131,0,131,1),(229015,34,1,10619,0,259,0),(241163,9,1,149,0,149,0),(341709,29,1,222,0,1,0),(379634,29,1,222,0,1,0),(388940,14,1,131,0,131,0)],
  [(33137,64,0,13,0,163,1),(69760,9,1,151,0,1,0),(73279,89,0,22,0,1,1),(149688,14,0,167,0,1,0),(176393,74,1,125,0,25,0),(229591,9,1,131,0,131,0),(269422,14,0,573,0,1,0),(359568,14,0,447,0,1,0)],
  [(140255,69,1,181,0,181,0),(177255,9,0,386,0,1,0),(332532,19,1,44,0,1,0)],
  [(451,69,1,19082,0,203,0),(45816,19,1,44,0,1,0),(53731,29,0,173,0,1,0),(80937,69,0,1215158,0,1,0),(207372,49,1,3515,0,95,0),(256865,34,1,7831,0,191,0),(308040,29,1,3894,0,1,0),(378388,29,1,942,0,157,1)],
  [(45062,4,0,199,0,1,0),(67647,29,0,591,0,1,1),(97564,4,0,683,0,1,0),(190863,29,0,1507,0,1,0),(347390,54,1,11227,0,103,0)],
  [(15452,9,1,2869,0,1,0),(52670,64,1,7267,0,169,0),(126401,74,1,265,0,53,1),(132328,89,0,1,0,54,1),(155935,19,0,4,0,11,1),(179057,19,0,4,0,11,1)],
  [(92748,34,0,1393,0,1,0),(129080,14,1,137,0,1,0),(225737,19,0,4,0,11,1),(253708,14,1,173,0,173,0),(280185,29,1,167,0,1,0)],
  [(13344,19,0,4,0,11,1),(127810,19,0,4,0,11,1),(128677,44,1,339,0,1,0),(201835,29,0,222,1,222,1),(222882,39,0,2768,0,1,0),(271817,19,1,596,0,149,0),(325116,74,1,265,0,53,1)],
  [(3050,34,1,163,0,1,0),(6460,79,0,261568,0,1,0),(68133,29,0,3,0,11,1),(70517,4,0,163,0,1,0),(281066,29,0,111,0,1,1),(286929,4,0,199,0,1,0),(396480,79,0,352,0,1,1)],
  [(68275,19,0,332,0,1,1),(84400,59,0,2,0,111,1),(123919,29,0,11,1,11,1),(144450,19,0,4,0,11,1),(341669,19,0,3058,0,1,0)],
  [(21682,19,0,4,0,11,1),(44429,29,1,186,0,62,0),(50420,29,0,66,0,1,1),(98009,19,0,332,0,1,1),(118862,19,0,788,0,1,1),(162004,14,0,489,0,1,0),(178688,74,0,1,1,5,1),(207229,14,1,131,0,131,0),(353321,19,0,3058,0,1,0)],
  [(110455,19,0,388,0,11,0),(245120,9,0,278,0,1,0),(267835,29,1,978,0,1,0),(362606,34,1,3157,0,287,0),(395717,29,1,79,0,1,0)],
  [(91185,54,0,1,0,89,1),(128691,29,0,579,0,1,0),(169336,44,1,327,0,1,0),(218250,19,1,167,0,1,1),(232966,54,0,59,1,59,1),(349230,44,0,131,0,1,0),(373612,89,0,27,0,1,1),(397682,19,0,151,0,1,0)],
  [(101519,59,1,186,0,93,0),(177574,4,0,139,0,1,0),(183590,4,0,163,0,1,0),(263725,14,1,151,0,1,0),(342038,74,0,3,1,15,1),(352219,29,1,222,0,111,0)],
  [(14085,39,0,33968,0,1,0),(83442,19,1,772,0,386,1),(126172,44,1,81,0,27,0),(132175,19,0,10126,0,1,0),(145570,19,0,398,0,1,0),(247994,79,1,584,0,73,0),(275321,54,0,167,1,167,1),(279768,74,0,1,1,15,1)],
  [(25854,4,0,179,0,1,0),(35490,19,0,1177,0,1,0),(136267,29,1,1023,0,1,0),(187656,19,0,388,0,1,1),(288424,44,0,327,0,1,1),(304724,69,1,181,0,181,0),(348584,19,1,87508,0,1,0),(357549,29,0,3799086,0,1,0)],
  [(47555,19,0,151,0,1,0),(65873,74,0,15,0,127,1),(69098,44,0,3959,0,1,0),(154522,74,0,1,0,179,1),(251160,49,0,1810,0,101,0),(276713,49,1,186850,0,101,0),(305664,74,1,825,0,1,0),(316467,74,1,93,0,31,0),(368640,19,0,1,0,107,1)],
  [(215624,54,0,1,0,179,1),(216844,34,1,803,0,11,0)],
  [(47898,19,0,1,0,107,1),(162687,39,0,16262,0,1,0),(186975,34,1,4187,0,53,0),(209032,79,0,328,0,1,1),(214171,74,0,155,0,3,1),(237659,89,1,21877,0,1,0),(345652,19,1,262,0,1,1)],
  [(96958,29,1,139,0,1,1),(108148,29,0,3,0,11,1),(125245,59,1,573,0,1,0),(134886,59,0,222,1,444,1),(220209,19,0,1,0,677,1)],
  [(20329,29,0,11,1,11,1),(34326,4,0,167,0,1,0),(214710,19,0,236,0,1,1),(238738,64,1,94907579,0,1,0),(246753,29,0,11,1,11,1),(284370,79,0,525349,0,1,0),(321121,9,1,131,0,131,0),(331527,24,0,4895,0,1,0),(351773,19,0,122,0,1,1)],
  [(7598,29,0,579,0,1,0),(82179,19,1,2882,0,1,0),(132525,19,0,236,0,1,1),(210995,19,0,236,0,1,1),(215037,74,1,55,0,11,0),(288592,19,0,151,0,1,0),(290129,9,1,382,0,382,0),(313683,34,1,583,0,53,0),(351921,29,0,15987,0,1,1),(373281,19,0,4,0,67,1),(398102,44,1,183,0,1,0)],
  [(52674,19,1,652,0,163,0),(82107,19,1,484,0,1,0),(136079,29,0,11,1,11,1),(206996,29,0,11,1,11,1),(244105,64,1,19,0,1,0),(254332,29,1,249,0,1,0),(361821,29,1,2398,0,11,0)],
  [(25042,9,1,149,0,149,0),(88260,14,1,173,0,173,0),(137581,64,0,247,0,1,1),(163799,29,1,249,0,83,0),(185786,29,0,501,0,1,1),(193924,64,1,19,0,1,0),(215671,29,1,222,0,1,0),(296608,24,0,695,0,1,0),(383477,19,1,44,0,11,0)],
  [(30953,29,1,20698,0,1,0),(68069,19,0,398,0,1,0),(98751,29,0,453,0,1,1),(105664,19,1,44,0,11,0),(305807,24,0,815,0,1,0)],
  [(5105,19,1,484,0,1,0),(14137,44,1,3379,0,1,1),(70204,64,0,1,1,19,1),(72622,19,0,596,0,1,1),(85117,34,0,781,0,1,0),(194746,64,1,19,0,1,0),(225609,64,0,1,0,247,1),(265199,49,1,173,0,173,0),(311102,4,0,199,0,1,0),(377302,14,0,181,0,1,0),(390203,64,1,3211,0,1,0)],
  [(92501,39,0,584,0,1,0),(121260,29,1,66,0,1,0),(233695,29,1,62,0,2,0),(344678,14,1,137,0,1,0),(349502,64,0,1,1,19,1),(367808,19,1,44,0,11,0)],
  [(14904,19,1,332,0,1,0),(70487,14,1,471,0,471,0),(149896,14,0,489,0,1,0),(153432,19,1,44,0,11,0),(190552,29,1,242,0,1,0),(286442,64,0,109,0,19,0),(287126,19,1,44,0,11,0)],
  [(156155,19,0,596,0,1,1),(190245,19,1,44,0,11,0),(206229,9,0,179,0,1,0)],
  [(26877,44,1,909,0,303,0),(93592,44,0,243,0,1,1),(93699,64,1,19,0,1,0),(107366,19,1,44,0,11,0),(181209,19,1,44,0,11,0),(221593,64,0,1,0,41743,1),(295502,79,1,88,0,11,0),(375940,19,0,4,1,236,1)],
  [(15375,34,0,83,0,53,0),(45570,24,0,1271,0,1,0),(138249,24,0,695,0,1,0),(167864,29,0,3,0,11,1),(201739,19,1,244,0,244,0),(344678,29,0,3,0,11,1),(352162,64,1,16549,0,247,0),(360730,34,0,11627,0,1,0),(380597,19,0,4,1,388,1)],
  [(30815,19,1,44,0,1,0),(85026,44,0,109,0,27,1),(87960,4,0,199,0,1,0),(101402,19,1,44,0,1,0),(146435,64,0,1,1,67,1),(151150,29,1,278,0,1,0),(168403,14,0,139,0,1,0),(189012,9,0,386,0,1,0),(222136,34,0,23,0,11,0),(337912,49,0,7790,0,1,0)],
  [(70644,29,0,66,0,1,1),(149429,14,1,137,0,1,0),(214704,14,1,471,0,471,0),(254756,19,1,44,0,1,0),(286963,29,1,222,0,1,0),(336594,34,0,23,0,11,0)],
  [(86375,4,0,131,0,1,0),(127713,49,0,7790,0,1,0),(329889,54,0,1,0,737,1),(370304,19,1,44,0,1,0)],
  [(32118,24,0,167,0,1,0),(42997,39,0,584,0,1,0),(55358,64,0,923,0,101,0),(133183,29,0,898,0,1,0),(189412,9,1,131,0,131,0),(264641,19,1,44,0,1,0),(269693,49,0,1273,0,1,0),(329129,19,1,596,0,298,1),(357836,64,0,559,0,1,1)],
  [(76227,14,0,573,0,1,0),(78248,19,1,44,0,1,0),(97553,14,1,151,0,1,0),(111664,34,0,23,0,11,0)],
  [(28918,29,1,131,0,131,0),(41680,19,1,44,0,1,0),(111206,29,1,22,0,1,0),(176623,9,1,274,0,274,0),(279432,34,0,713,0,1,0),(319748,29,0,1,0,111,1)],
  [(5518,19,1,8404,0,1,0),(93197,34,0,19481,0,1,0),(170550,29,0,362,0,1,1),(179935,69,0,287,0,1,1),(266580,4,0,199,0,1,0),(339542,34,0,407,0,1,0),(354056,54,1,103,0,103,0)],
  [(22973,29,1,4202,0,2,1),(36398,19,1,44,0,1,0),(77273,9,1,151,0,1,0),(197782,64,1,43,0,1,0),(217109,54,1,131,0,131,0),(228150,19,1,44,0,1,0),(241606,54,1,131,0,131,1),(252251,19,1,44,0,1,0)],
  [(130265,9,0,314,0,1,0),(141089,64,1,179,0,1,0),(157420,29,0,3,0,11,1),(245500,29,0,158,1,158,1),(246568,74,0,1,1,5,1),(284902,34,0,23,0,11,0),(318872,19,0,484,0,1,1)],
  [(101802,29,1,394,0,1,0),(216841,24,0,239,0,1,0),(262667,24,0,167,0,1,0),(264580,34,0,713,0,1,0),(384032,74,0,1,0,67,1)],
  [(101285,19,1,772,0,193,0)],
  [(294943,29,1,242,0,11,1),(353434,54,1,543169,0,4489,0)],
  [(34812,19,0,4,0,11,1),(59297,29,1,1146,0,191,0),(78661,49,1,2075,0,83,0),(81389,64,0,169,0,151,0),(145775,9,1,2489,0,131,0),(173488,34,0,713,0,1,0),(187141,19,0,332,0,1,1),(222009,69,1,1337,0,1337,1),(368115,34,1,3703,0,161,0)],
  [(24694,19,0,4,0,11,1),(100556,14,1,137,0,1,0),(370947,29,1,22,0,11,0),(378431,79,0,4,0,29,1)],
  [(40335,74,1,59343,0,3,1),(55870,29,0,10758,0,1,0),(127596,64,1,4819,0,1,0),(201133,74,0,1,1,15,1),(259208,29,0,1,0,111,1),(263302,19,0,151,0,1,0),(332523,34,0,19481,0,1,0),(382779,9,1,2831,0,149,0)],
  [(51372,14,1,4379,0,1,0),(94865,19,0,4,0,11,1),(113260,19,0,151,0,1,0),(113730,19,0,4,0,11,1),(155058,39,0,16262,0,1,0),(207288,29,0,222,1,222,1),(218855,34,0,23,0,11,0),(218877,34,0,407,0,1,0),(279720,4,0,139,0,1,0)],
  [(102782,14,1,137,0,1,0),(221117,9,0,386,0,1,0),(227902,29,0,1,0,111,1),(328983,79,0,473,0,1,0),(340643,74,0,3,1,15,1)],
  [(10293,19,0,236,0,1,1),(70547,74,0,1,1,15,1),(71548,29,0,10758,0,1,0),(165835,4,0,139,0,1,0),(220961,29,1,1441,0,1441,1),(239064,74,0,3,0,47,1),(315580,74,0,471,0,47,0),(380890,34,0,8533,0,1,0),(381545,44,0,2943,0,1,1)],
  [(10077,34,1,20447,0,23,0),(72888,19,0,1,0,373,1),(115400,34,0,3841,0,1,0),(207088,54,0,89,0,1,1),(322128,34,1,3703,0,161,0)],
  [(18069,44,1,167,0,1,1),(41527,14,1,131,0,131,0),(45040,29,1,597,0,1,0),(67777,9,0,179,0,1,0),(92616,74,0,3,0,275,1),(170147,74,0,1,1,15,1),(349113,29,1,942,0,157,1)],
  [(19601,54,1,59,0,59,0),(112517,44,0,131,0,1,0),(144215,29,0,66,0,1,1),(389468,29,1,186,0,62,0)],
  [(8869,79,1,124,0,1,0),(26620,34,0,713,0,1,0),(90741,54,0,67,1,67,1),(162088,44,0,3,0,61,1),(243750,29,1,222,0,111,0),(284320,64,1,2587,0,1,0),(345215,29,0,471,0,2,1)],
  [(26389,29,0,4107,0,11,0),(87695,9,1,274,0,274,0),(124700,19,0,388,0,1,1),(231950,19,1,412,0,1,0),(241038,9,1,167,0,167,0),(249186,9,0,314,0,1,0),(343527,24,0,6215,0,1,0),(353427,49,1,7363,0,199,0),(379572,44,0,303,0,1,1),(383108,19,0,388,0,1,1),(386557,44,0,149,0,27,0)],
  [(44879,69,0,7,0,101,1),(56790,24,0,1271,0,1,0),(149990,9,0,278,0,1,0),(220469,59,1,93,0,93,0),(309283,64,0,1,1,67,1)],
  [(115191,9,0,278,0,1,0),(140220,19,1,332,0,1,0),(328001,34,0,3841,0,1,0),(343621,24,0,2255,0,1,0),(382128,19,0,398,0,1,0),(386693,19,0,4,0,139,1)],
  [(24439,34,0,713,0,1,0),(94685,9,1,131,0,131,0),(106849,64,1,4693,0,247,0),(153760,39,0,1208,0,1,0),(246787,14,1,5017,0,173,0),(313516,34,0,407,0,1,0),(341918,19,1,652,0,163,0),(391530,14,0,167,0,1,0)],
  [(71516,29,0,3,0,11,1),(142878,14,1,117609,0,597,0),(146778,19,1,716,0,179,0),(283316,9,0,314,0,1,0),(303492,34,0,113,0,23,0),(323188,34,0,8533,0,1,0),(359856,64,0,1,1,19,1)],
  [(30909,14,1,131,0,131,0),(59583,34,0,31211,0,1,0),(242901,29,1,242,0,11,1),(283114,19,1,652,0,163,0),(299199,29,0,11,1,11,1)]
]
private def certChunk1 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(95763,4,0,151,0,1,0),(161306,9,0,278,0,1,0),(188360,19,1,484,0,1,0),(252414,4,0,199,0,1,0),(262096,54,1,151,0,1,1),(291200,64,1,19,0,1,0),(309986,39,0,584,0,1,0),(359145,29,1,186,0,62,0),(374296,29,0,219,0,2,1)],
  [(69066,29,1,9794,0,1,0),(135309,54,1,5687,0,47,0),(137553,59,0,764,0,3,0),(243032,54,1,2167,0,1,0),(251407,4,0,131,0,1,0)],
  [(15757,19,1,788,0,1,0),(43836,19,0,41134,0,1,0),(103325,19,1,44,0,11,0),(204623,34,0,181,0,23,0)],
  [(245998,39,0,16808,0,1,0),(262269,19,0,4,1,236,1),(262517,34,0,23,0,11,0),(293241,39,0,3392,0,1,0),(308950,4,0,191,0,1,0),(349924,19,1,332,0,1,0),(357980,59,1,31,0,1,0),(398292,19,1,44,0,11,0)],
  [(5253,24,0,21935,0,1,0),(7486,29,0,222,1,222,1),(39908,39,1,690643,0,1,0),(75438,24,0,695,0,1,0),(92092,29,0,942,0,1,1),(229134,34,0,45899,0,1,0),(243073,34,0,713,0,1,0),(336011,29,1,139,0,1,1)],
  [(16869,34,0,407,0,1,0),(308096,19,0,236,0,11,0),(358872,64,0,1,0,79,1),(370300,24,0,1271,0,1,0)],
  [(61271,34,0,23,0,11,0),(74056,54,1,131,0,131,0),(113262,74,0,235,0,3,1),(172087,44,1,167,0,1,1),(180687,9,0,197,0,1,0),(243274,9,1,131,0,131,0),(287670,29,0,1826,0,1,0),(368260,29,1,394,0,1,0),(383246,4,0,179,0,1,0)],
  [(23109,9,1,346,0,346,0),(78027,34,0,23,0,11,0),(89910,9,1,382,0,382,0),(148056,29,1,222,0,1,0),(196224,29,1,249,0,83,0),(293085,29,0,1826,0,1,0),(341159,14,0,489,0,1,0)],
  [(63204,9,1,167,0,167,0),(133725,64,0,1,1,7267,1),(163448,34,1,3703,0,161,0),(306886,44,0,12231,0,1,0)],
  [(38171,49,1,565,0,565,0),(100113,54,1,139,0,139,1),(338945,4,0,163,0,1,0),(384505,54,1,5687,0,47,0),(398996,69,1,146,0,2,0)],
  [(7450,4,0,139,0,1,0),(21409,14,1,151,0,1,0),(66509,29,0,73,1,19126,1),(215823,74,1,55,0,11,0),(238219,19,0,388,0,11,0),(242842,19,1,262,0,1,0),(314899,9,1,131,0,131,0),(341567,59,0,411,0,2,0),(354545,34,0,713,0,1,0),(396867,29,1,22,0,11,0)],
  [(62309,29,1,22,0,1,0),(74511,34,0,23,0,11,0),(127796,54,0,383,1,383,1),(248500,19,0,236,0,11,0),(301122,14,1,137,0,1,0),(325224,54,1,671,0,671,0)],
  [(46623,34,0,23,0,11,0),(84442,14,0,139,0,1,0),(96541,34,0,19481,0,1,0),(118084,29,0,1,0,111,1),(165879,24,0,1199,0,1,0),(199273,9,1,131,0,131,0),(219546,9,1,382,0,382,0),(280183,29,1,49786,0,1,0),(321114,29,1,22,0,1,0),(352886,24,0,695,0,1,0)],
  [(17652,74,0,3,1,57,1),(33877,49,1,173,0,173,0),(35659,14,0,489,0,1,0),(78466,64,0,3007,0,1,0),(104877,44,0,3,0,61,1),(145469,29,0,2,0,83,1),(179774,54,0,1,0,71,1),(248660,39,0,584,0,1,0),(309240,59,0,762,0,1,1),(374448,29,0,33078,0,11,0),(375068,34,0,181,0,23,0),(378199,34,0,20377,0,23,0)],
  [(132055,29,0,3,0,11,1),(186758,24,0,4223,0,1,0),(367007,34,0,23,0,11,0)],
  [(113807,39,0,584,0,1,0),(158630,34,0,713,0,1,0),(238937,19,1,524,0,1,0),(365407,14,1,33441,0,471,0),(372527,74,1,57,0,1,0)],
  [(402,9,1,131,0,131,0),(2993,34,0,23,0,11,0),(74638,19,1,11,0,1,0),(119164,34,0,23,0,11,0),(123132,29,0,66,0,1,1),(167209,19,1,107,0,107,0),(208475,19,1,11,0,1,0),(238987,9,0,314,0,1,0),(254747,29,0,66,0,1,1),(272033,19,1,11,0,1,0),(294509,29,1,249,0,83,0),(315731,29,0,66,0,1,1)],
  [(7022,4,0,191,0,1,0),(124591,24,0,695,0,1,0),(151200,29,0,186,1,186,1),(166316,4,0,191,0,1,0),(202409,44,0,2727,0,1,0),(237617,19,1,11,0,1,0),(312559,59,0,1002,0,1,0),(335628,34,0,11537,0,23,0),(391287,19,1,11,0,1,0)],
  [(18434,19,1,11,0,1,0),(25337,9,0,314,0,1,0),(49760,34,0,139909,0,1,0),(100680,64,0,1,1,67,1),(102876,14,1,151,0,1,0),(302028,24,0,1199,0,1,0),(314962,14,0,139,0,1,0),(330439,54,1,1478149,0,1,0)],
  [(145536,29,1,22,0,11,0),(181597,34,0,23,0,11,0),(190292,44,1,183,0,1,0),(205813,34,1,3703,0,161,0),(212702,29,1,22,0,11,0),(241706,39,0,2768,0,1,0),(292546,34,1,3703,0,161,0)],
  [(72058,34,1,8897,0,217,0),(84994,74,0,75849,0,1,0),(88536,74,0,3,0,275,1),(135504,74,0,183,0,1,1),(169376,69,0,2,0,199,1),(243702,69,0,74,1,74,1),(255734,54,0,89,0,1,1),(340908,64,1,43,0,1,0),(359200,19,1,596,0,298,0),(398566,9,1,274,0,274,0)],
  [(5902,29,0,66,0,1,1),(155475,4,0,163,0,1,0),(184498,29,0,66,0,1,1),(208181,29,0,66,0,1,1),(250655,44,0,2727,0,1,0),(322530,54,1,979,0,1,0),(387904,64,0,559,0,1,1)],
  [(23499,29,0,453,0,1,1),(39538,4,0,163,0,1,0),(47170,4,0,739,0,1,0),(102819,69,0,7,0,41,1),(187071,109,0,206,0,1,1),(188198,29,0,894,0,11,1),(275615,29,0,186,1,186,1),(311448,4,0,167,0,1,0),(358791,29,1,1146,0,191,1)],
  [(102508,64,1,1591,0,37,1),(140355,39,0,1208,0,1,0),(170199,64,0,1,1,403,1),(192760,9,0,386,0,1,0),(214059,74,0,1,1,15,1),(217983,14,0,489,0,1,0),(230185,69,1,193,0,1,1),(248610,79,0,473,0,1,0),(270432,39,0,16808,0,1,0),(318281,14,0,447,0,1,0),(336514,64,0,5239,0,1,1)],
  [(65590,29,0,218,1,218,1),(68373,9,1,274,0,274,0),(129842,39,0,1208,0,1,0),(154041,54,1,671,0,671,0),(186212,29,1,242,0,1,0),(190848,19,0,122,0,11,0),(247619,59,1,186,0,93,0),(261493,74,1,6625,0,1,0),(274355,29,1,22,0,11,0),(399323,34,1,1337,0,191,0)],
  [(10907,39,0,3103892,0,1,0),(52679,9,1,346,0,346,0),(226872,44,0,1,1,327,1),(261287,89,0,1,0,27,1),(388911,74,0,3,1,15,1),(395819,29,1,1182,0,1,0),(399790,9,1,131,0,131,0)],
  [(165670,44,1,167,0,1,0),(171986,64,0,13,1,1391,1),(182320,84,1,11033,0,11,0),(215873,64,0,11999,0,1,1),(300191,69,1,31283,0,41,0)],
  [(18473,49,1,7585,0,1,0),(110551,44,1,4833,0,27,0),(122146,74,0,3,1,15,1),(147172,34,1,1369,0,37,0),(207040,29,0,314,0,1,1),(242152,4,0,163,0,1,0)],
  [(54488,24,0,191,0,1,0),(158746,54,0,913,1,913,1),(219201,44,1,81,0,27,0),(235680,14,1,131,0,131,0),(261834,29,0,11,1,11,1),(289584,9,0,386,0,1,0),(317865,19,1,556,0,139,0),(352984,29,1,30003,0,1,0),(360587,19,1,83,0,83,0)],
  [(4803,9,1,167,0,167,0),(28431,29,0,219,0,2,1),(127073,29,0,83,0,62,0),(138851,19,1,11,0,1,0),(212912,29,1,186,0,62,0),(226401,19,1,334,0,1,0),(383783,29,0,66,0,1,1),(392921,29,1,1146,0,191,1)],
  [(54826,24,0,167,0,1,0),(118370,9,1,274,0,274,0),(175628,9,1,151,0,1,0),(319560,54,1,61,0,1,0),(334048,44,1,519,0,1,0),(359927,29,1,1199,0,11,1)],
  [(10707,9,0,278,0,1,0),(81702,69,0,7,0,41,1),(116379,49,1,415,0,415,0),(138352,74,0,5,0,19,1),(169583,34,1,52451,0,7493,0),(210971,74,1,19,0,1,0),(266634,4,0,179,0,1,0),(323523,24,0,60695,0,1,0)],
  [(11986,29,0,166,0,1,1),(154742,54,1,113,0,113,0),(266612,39,0,39038,0,1,0),(276414,19,1,11,0,1,0),(311403,64,1,403,0,1,0),(396997,34,1,26989,0,1,0)],
  [(53495,14,0,489,0,1,0),(63407,29,0,62,1,62,1),(65395,44,1,31,0,1,0),(94839,19,1,334,0,1,0),(113542,34,1,1727,0,1,0),(206781,34,0,1393,0,1,0),(211410,69,0,5726,0,1,0),(266665,29,0,1,0,111,1),(400397,29,1,22,0,1,0)],
  [(33619,14,1,13659,0,471,0),(54722,19,1,11,0,1,0),(62730,19,1,11,0,1,0),(303790,34,0,1393,0,1,0),(304444,14,1,13659,0,471,0),(352393,19,1,11,0,1,0)],
  [(105064,74,1,57,0,1,0),(111011,29,0,111,0,1,1),(121605,19,1,11,0,1,0),(158241,29,0,3,0,11,1),(229657,19,0,151,0,1,0),(371955,34,0,917,0,1,0),(398926,19,1,11,0,1,0)],
  [(69174,29,1,22,0,11,0),(72280,9,0,386,0,1,0),(91752,74,0,155,0,3,1),(115908,4,0,199,0,1,0),(121644,4,0,131,0,1,0),(226136,34,0,6391,0,1,0),(277019,19,0,67,1,134,1)],
  [(28470,4,0,179,0,1,0),(164573,29,0,1826,0,1,0),(190064,79,0,47,0,32,0),(217893,34,1,2650021,0,1,0),(220076,29,0,489,1,489,1),(258275,4,0,139,0,1,0)],
  [(86204,49,0,685,0,1,0),(139261,29,1,139,0,1,1),(152659,59,1,393,0,393,0),(211258,14,0,489,0,1,0),(364563,39,0,277952,0,1,0),(376266,44,1,31,0,1,0)],
  [(28307,54,1,671,0,671,0),(76736,29,0,1826,0,1,0),(106354,94,0,2189,1,2189,1),(111163,49,0,79,0,19,0),(175883,19,1,46898,0,1,0),(342738,29,0,3,0,11,1),(343886,49,1,39425,0,25,0),(346437,64,1,67,0,1,0)],
  [(41304,19,1,44,0,1,0),(147707,19,1,44,0,1,0),(278993,19,1,332,0,83,0),(279959,49,0,635,0,2,0),(282049,34,0,67319,0,1,0),(322734,19,1,332,0,83,0),(394484,64,1,7267,0,1,0)],
  [(36148,19,1,44,0,1,0),(74506,39,0,1208,0,1,0),(134040,24,0,6215,0,1,0),(159395,19,1,139,0,1,0),(169856,74,0,1,1,5,1),(234531,34,0,407,0,1,0),(373805,49,1,7334,0,19,0)],
  [(31618,59,0,2148,1,66588,1),(48037,34,1,1043,0,149,0),(248773,49,0,226,0,19,0),(377520,74,0,1,0,31,1)],
  [(257241,49,0,7790,0,1,0),(269792,59,1,1788,0,447,0)],
  [(4295,39,0,1793,0,1,0),(36767,44,0,61,0,27,0),(99884,19,0,4,0,11,1),(113193,29,1,394,0,1,0),(204082,29,0,11,1,11,1),(257066,14,1,471,0,471,0),(293757,69,0,1,1,94,1)],
  [(5656,29,0,66,0,1,1),(29102,19,0,4,0,11,1),(76359,29,1,139,0,1,1),(239648,29,0,66,0,1,1),(343142,14,0,573,0,1,0),(379552,19,0,332,0,1,1),(385150,19,0,122,0,11,0),(391463,29,0,219,0,2,1)],
  [(3553,4,0,199,0,1,0),(77635,29,0,186,1,186,1),(129106,19,0,4,0,11,1),(206087,29,0,579,0,1,0),(231769,19,0,4,0,11,1)],
  [(43694,19,0,4,0,11,1),(51199,79,0,16,0,11,1),(129638,34,0,45899,0,1,0),(191614,44,0,131,0,1,0),(240548,34,0,1043,0,11,0),(265210,9,1,5206,0,274,0),(277722,24,0,2255,0,1,0),(394468,14,0,181,0,1,0)],
  [(12347,14,0,447,0,1,0),(112901,29,0,131,1,131,1),(174617,44,0,243,0,1,1),(310230,34,1,5767,0,79,0),(319654,19,0,4,0,11,1),(337341,29,0,579,0,1,0),(354464,29,1,22,0,11,0),(368429,74,0,1,1,15,1)],
  [(11539,74,1,411,0,3,0),(53824,19,0,4,0,11,1),(109402,29,1,22,0,1,0),(163913,19,0,4,0,163,1),(225425,74,0,1,1,5,1),(237745,29,1,167,0,1,0),(287872,14,0,181,0,1,0),(323520,29,0,62,1,62,1),(382631,29,1,22,0,1,0)],
  [(24394,19,0,4,0,11,1),(62234,19,0,4,0,11,1),(65939,14,0,489,0,1,0),(106760,19,0,332,0,1,1),(123455,34,1,1043,0,149,0),(205157,14,1,17313,0,597,0),(230199,89,0,978,0,1,0),(248811,59,0,471,0,1,0),(319618,29,0,579,0,1,0),(384433,29,0,222,1,222,1)],
  [(48963,9,1,5206,0,274,0),(130900,9,1,6289,0,1,0),(180438,29,0,3,0,11,1),(284570,29,1,186,0,186,0),(359067,9,1,137902,0,382,0)],
  [(178666,29,0,453,1,453,1),(196401,29,0,11,1,11,1),(206906,29,0,11,1,11,1),(274363,74,0,4587,0,1,0),(275595,9,0,278,0,1,0),(296314,29,0,11,1,11,1),(377252,29,0,11,1,11,1),(393623,79,1,22532,0,1,0)],
  [(24258,89,0,4983,0,1,0),(44941,19,0,4,0,67,1),(108122,19,0,4,0,67,1),(134128,29,1,10974,0,62,0),(181536,34,0,407,0,1,0),(188103,44,1,31,0,1,0),(200379,34,1,583,0,53,0),(222051,39,0,8384,0,1,0),(337485,19,0,1177,0,1,0)],
  [(31097,29,0,9047,0,1,0),(182380,19,1,167,0,1,1),(272132,29,0,894,0,11,1),(393231,19,1,412,0,1,0)],
  [(136213,49,1,2401615,0,535,0),(216391,14,1,179,0,1,0),(378447,79,1,242,0,121,0),(399828,19,0,236,0,1,1)],
  [(19878,79,1,688,0,43,0),(187929,59,0,1,0,362,1),(274997,24,0,191,0,1,0),(295429,4,0,163,0,1,0),(303459,19,1,737,0,1,1),(304560,59,0,3,0,158,1),(382746,19,1,412,0,1,0)],
  [(91381,29,1,109,0,1,0),(283214,9,1,382,0,382,0),(374579,19,1,298,0,1,0)],
  [(7681,14,1,13659,0,471,0),(70327,69,0,7,0,179,1),(120212,29,0,173,0,1,0),(214870,4,0,199,0,1,0),(220619,19,1,1768666,0,1,0),(228605,54,1,59,0,59,0),(246075,9,1,167,0,167,0)],
  [(17011,19,0,236,0,1,1),(61948,9,1,151,0,1,0),(92177,19,0,236,0,1,1),(155624,99,0,2,0,25,1),(210649,19,0,236,0,1,1),(273347,29,0,6,0,109,1),(319127,14,0,139,0,1,0),(321551,19,1,716,0,1,0),(358773,29,0,173,0,1,0),(389791,4,0,151,0,1,0),(395518,29,0,579,0,1,0)],
  [(214235,19,1,44,0,11,0),(344011,19,0,4,1,236,1),(367487,19,1,44,0,11,0),(367691,29,0,11,1,11,1)],
  [(43716,14,1,137,0,1,0),(161901,39,0,584,0,1,0),(265596,9,1,274,0,274,0),(276256,19,1,44,0,11,0),(278347,29,1,249,0,83,0),(311778,24,0,4895,0,1,0),(370892,29,1,249,0,83,0)],
  [(28347,64,0,1,0,10127,1),(41550,24,0,695,0,1,0),(64827,19,0,4,1,236,1),(102569,19,1,44,0,11,0),(117337,19,0,4,1,236,1),(126989,19,1,44,0,11,0),(198577,19,1,8404,0,11,0),(212941,14,1,193,0,1,0),(224503,54,1,59,0,59,0),(227728,29,0,186,1,186,1),(259154,4,0,139,0,1,0),(272718,24,0,3503,0,1,0),(280780,19,1,44,0,11,0),(289146,9,1,131,0,131,0)],
  [(124432,14,1,179,0,1,0),(126839,19,1,262,0,1,1),(181793,19,0,151,0,1,0),(323618,64,0,1919,0,1,0)],
  [(6003,64,1,1339,0,1,0),(40342,29,1,1199,0,1,0),(93180,19,0,8492,0,1,0),(130789,19,1,44,0,11,0),(303687,19,0,388,0,11,0),(332345,9,0,314,0,1,0),(336503,19,1,244,0,244,0),(395965,49,1,2075,0,83,0)],
  [(116282,29,1,22,0,1,0),(189253,19,1,244,0,244,0),(247817,34,1,52451,0,7493,0),(257646,34,1,803,0,11,0),(344722,54,0,179,0,1,1)],
  [(31759,4,0,139,0,1,0),(60324,14,1,5597,0,1,0),(75440,14,0,139,0,1,0),(88554,29,0,2,0,83,1),(210804,54,0,11,0,61,1),(218184,29,0,6031,0,1,0),(237516,19,0,4,1,388,1),(281018,19,1,44,0,11,0),(287946,29,1,158,0,2,0),(289554,19,0,5764,0,1,1),(297469,34,0,917,0,1,0),(392671,39,0,584,0,1,0)],
  [(10636,29,0,3,0,11,1),(143817,64,0,1,1,19,1),(243820,39,1,2332,0,1,0),(290810,19,1,716,0,179,0),(400011,64,1,19,0,1,0),(400064,34,1,1337,0,191,0)],
  [(114399,39,1,18232,0,172,0),(131391,29,1,22,0,11,0),(168708,19,1,1298,0,1,0),(346771,29,1,22,0,11,0),(396873,69,1,82,0,1,0)],
  [(103641,19,1,2116,0,1058,1),(343045,14,0,489,0,1,0)],
  [(29792,19,1,12052,0,1,0),(84298,49,0,685,0,1,0),(112610,34,0,371,0,71,0),(155785,39,0,2768,0,1,0),(279326,9,1,382,0,382,0)],
  [(87048,19,1,12052,0,1,0),(102657,14,1,75819,0,597,0),(250348,29,1,186,0,186,0),(259487,79,1,1723396,0,1,0),(331856,19,1,12604,0,6302,1)],
  [(34310,19,1,253,0,1,0),(102324,19,1,12604,0,6302,1),(113497,34,0,6391,0,1,0),(117809,19,1,9476,0,92,1),(140909,79,1,53,0,1,0),(158638,14,1,151,0,1,0),(223255,29,0,3,0,158,1),(249044,49,0,1010,0,19,0),(349515,19,1,253,0,1,0)],
  [(13369,19,1,253,0,1,0),(28737,39,1,1903,0,1,0),(66233,34,0,917,0,1,0),(126972,29,0,66,0,1,1),(157538,64,0,2616679,0,1,1),(223219,29,1,139,0,1,1),(257843,9,0,386,0,1,0),(340596,49,0,7790,0,1,0),(355838,29,0,66,0,1,1),(366255,29,0,66,0,1,1)],
  [(34328,79,0,92192,0,1,0),(58420,24,0,191,0,1,0),(88456,4,0,163,0,1,0),(201273,49,1,3610,0,19,0),(224245,9,1,346,0,346,0),(260515,24,0,4247,0,1,0),(287963,34,0,8897,0,11,0),(321890,4,0,199,0,1,0)],
  [(968,44,1,167,0,1,1),(15145,49,0,7790,0,1,0),(27918,79,1,62264,0,15566,0),(83675,59,0,12,1,372,1),(92482,54,0,12797,0,1,0),(121902,49,0,1273,0,1,0),(214742,14,0,573,0,1,0),(351042,19,1,253,0,1,0)],
  [(15486,4,0,167,0,1,0),(33053,19,0,46,0,11,0),(37742,74,0,1,1,5,1),(37893,14,0,181,0,1,0),(52446,19,0,46,0,11,0),(52504,64,0,1,0,871,1),(69584,19,0,46,0,11,0),(89823,54,1,23837,0,23837,0),(106325,74,0,3,1,15,1),(267836,29,1,222,0,1,0),(274627,49,1,90395,0,1,0),(284591,74,0,3,1,15,1),(351655,34,1,8393,0,763,0)],
  [(2680,29,1,242,0,11,1),(32149,19,1,16468,0,46,0),(154194,14,1,173,0,173,0),(266259,29,1,222,0,111,0),(303513,9,0,386,0,1,0),(305232,24,0,167,0,1,0),(306715,9,0,278,0,1,0)],
  [(128402,24,0,167,0,1,0),(276236,19,0,46,0,11,0),(332071,4,0,283,0,1,0)],
  [(43106,19,1,5612,0,92,0),(202432,4,0,191,0,1,0),(276579,14,1,131,0,131,0),(304787,49,0,46990,0,1,0),(316740,14,1,179,0,1,0)],
  [(4060,34,0,153373,0,1,0),(47306,14,1,597,0,597,0),(194115,14,0,573,0,1,0),(354140,29,0,62,1,62,1),(354613,44,0,1,0,1359,1),(359475,34,1,52451,0,7493,0),(389885,24,0,191,0,1,0)],
  [(36627,54,1,517,0,517,1),(59288,19,0,46,0,11,0),(164150,74,0,3,1,15,1),(303148,4,0,191,0,1,0),(339074,64,0,14911,0,1,0)],
  [(28398,29,0,3,0,11,1),(70259,29,0,186,0,131,1),(102736,14,0,139,0,1,0),(195239,19,1,2116,0,92,0),(204921,4,0,163,0,1,0),(288398,49,1,7339,0,41,0),(294397,74,0,5,1,445,1),(337674,29,0,3,0,11,1)],
  [(65478,19,0,46,0,11,0),(68190,29,0,11,1,11,1),(74969,19,0,3818,0,1,0),(103944,14,1,151,0,1,0),(244425,29,0,579,0,1,0)],
  [(159659,29,0,11,1,11,1),(168965,29,0,11,1,11,1),(222925,19,0,5566,0,1,0),(261835,19,1,12604,0,6302,0),(297107,14,0,447,0,1,0),(297955,19,0,3818,0,1,0),(400072,24,0,2255,0,1,0)],
  [(25367,74,0,3,1,15,1),(55855,29,0,1507,0,1,0),(83924,69,0,1169,0,1,1),(134222,9,1,131,0,131,0),(138468,34,1,803,0,11,0),(190745,14,1,131,0,131,0),(224834,14,1,179,0,1,0),(240740,14,1,597,0,597,0),(255774,19,0,46,0,11,0),(381458,89,0,11,1,22,1),(393940,29,0,66,0,1,1),(398885,49,1,8650,0,173,0)],
  [(78900,19,0,151,0,1,0),(116350,14,0,139,0,1,0),(248201,9,1,131,0,131,0),(254337,19,0,3818,0,1,0),(261313,24,0,1991,0,1,0),(268107,29,0,173,0,1,0),(279793,39,0,1208,0,1,0),(290950,19,1,2116,0,1058,0)],
  [(19316,19,1,2116,0,1058,0),(20438,79,0,473,0,1,0),(25361,49,1,415,0,415,0),(63983,39,0,584,0,1,0),(98189,9,1,382,0,382,0),(181442,19,0,46,0,11,0),(339444,44,0,111,0,1,1),(343379,34,1,197,0,1,0),(361535,59,0,1002,0,1,0),(381961,9,1,131,0,131,0)],
  [(69156,54,1,517,0,517,1),(124831,44,1,447,0,1,0),(147170,94,0,1868897,0,11,0),(340053,74,0,3,1,15,1),(375376,24,0,19511,0,1,0)],
  [(34427,29,0,579,0,1,0),(76567,9,0,278,0,1,0),(98507,29,1,22,0,1,0),(167521,9,1,346,0,346,0),(190904,69,1,259,0,259,0),(230689,29,0,1,0,111,1),(293674,19,0,46,0,11,0)]
]
private def certChunk2 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(31385,19,0,46,0,11,0),(229306,59,0,1002,0,1,0),(368483,74,1,21279,0,41,0)],
  [(43189,19,1,5612,0,2806,0),(45185,74,0,1,1,5,1),(115803,19,1,2116,0,1058,0),(190281,79,1,9116,0,53,1),(213669,19,0,46,0,11,0),(237517,19,0,3818,0,1,0),(274271,24,0,671,0,1,0),(322776,24,0,1271,0,1,0),(351940,29,0,6,0,167,1)],
  [(10973,59,1,444,0,1,0),(35362,74,0,14725,0,1,0),(45649,19,1,9476,0,92,1),(78018,19,0,3818,0,1,0),(89157,19,1,16468,0,92,1),(154568,19,1,11,0,1,0),(333537,74,0,15,0,19,1),(389770,19,1,11,0,1,0)],
  [(89468,4,0,139,0,1,0),(245049,24,0,2255,0,1,0),(256243,64,0,13,1,559,1),(312762,19,0,3818,0,1,0),(324233,19,0,151,0,1,0)],
  [(263267,74,1,57,0,1,0),(278768,34,1,2627,0,37,0),(355555,24,0,815,0,1,0)],
  [(10610,19,1,11,0,1,0),(35399,9,0,314,0,1,0),(113667,9,1,131,0,131,0),(119916,54,0,37741,0,113,0),(154477,4,0,131,0,1,0),(242141,19,1,163,0,1,0),(320208,69,0,26978,0,1,0)],
  [(56972,29,1,22,0,11,0),(93210,4,0,191,0,1,0),(245484,9,0,179,0,1,0),(308383,44,0,3,1,1773,1),(333011,19,1,11,0,1,0)],
  [(6588,4,0,191,0,1,0),(65630,19,1,11,0,1,0),(71778,34,1,2627,0,37,0),(90620,29,1,1182,0,1,0),(163687,74,0,15,0,19,1),(167031,29,0,249,0,2,1),(225661,69,0,149,1,149,1),(245721,9,1,151,0,1,0),(359416,34,0,407,0,1,0)],
  [(47176,74,0,15,1,285,1),(166287,34,1,24047,0,139,0),(226193,74,1,2945,0,1,1),(231453,29,0,222,1,222,1),(249595,74,0,3477,0,1,0),(382662,49,0,685,0,1,0),(384092,64,1,179,0,1,1)],
  [(22836,34,1,9779,0,11,0),(145651,19,0,12604,0,107,0),(180119,14,1,179,0,1,0),(204372,34,0,45899,0,1,0),(223808,19,0,5566,0,1,0),(241111,19,0,5566,0,1,0),(318708,24,0,167,0,1,0),(346623,19,0,151,0,1,0)],
  [(128,4,0,199,0,1,0),(8170,59,0,16,1,32,1),(45461,19,0,664,0,1,0),(46483,19,1,957728,0,16,0),(127065,29,1,22,0,11,0),(144401,14,0,167,0,1,0),(293250,24,1,55,0,1,0)],
  [(19041,19,1,256,0,8,0),(25072,34,0,19481,0,1,0),(149847,19,0,11,0,8,0),(153266,34,0,23,0,11,0),(337359,14,1,137,0,1,0),(387338,29,1,4307,0,73,0),(390154,59,0,16,0,3,1)],
  [(143054,74,0,1,1,15,1),(182908,19,0,11,0,8,0),(239460,29,0,2,0,489,1)],
  [(41328,14,1,471,0,471,0),(62624,34,0,23,0,11,0),(76563,19,0,11,0,8,0),(154353,34,0,781,0,1,0),(206835,34,0,713,0,1,0),(279415,29,0,6,0,109,1),(324900,9,0,314,0,1,0),(391163,19,0,14344,0,1,0)],
  [(54563,4,0,163,0,1,0),(73035,4,0,151,0,1,0),(126442,19,0,11,0,8,0),(143985,24,1,1975,0,1,0),(168355,24,1,55,0,1,0),(191738,19,0,11,0,8,0),(208809,89,0,18,0,149,1),(244218,29,0,3,0,158,1),(261633,54,1,139,0,139,1),(280585,19,0,11,0,8,0),(396305,19,0,968,0,1,0)],
  [(50446,19,0,11,0,8,0),(67873,24,1,55,0,1,0),(121824,19,1,7552,0,8,0),(228154,24,1,55,0,1,0),(272625,14,1,193,0,1,0),(382526,19,1,976,0,488,0)],
  [(33556,24,0,6215,0,1,0),(34896,4,0,179,0,1,0),(38539,19,1,128,0,16,0),(140901,29,1,35894,0,1,0),(146931,19,1,64,0,32,0),(162361,34,0,23,0,11,0),(245609,34,0,23,0,11,0),(315022,59,0,4,1,32,1)],
  [(19578,24,1,55,0,1,0),(42234,34,1,1679,0,23,0),(43668,4,0,151,0,1,0),(273543,19,0,11,0,8,0),(292584,19,0,11,0,8,0),(353665,19,1,278,0,139,0),(372711,24,1,55,0,1,0)],
  [(42832,24,1,31,0,1,0),(58286,19,1,11,0,1,0),(125662,19,1,1888,0,32,1),(253789,19,1,11,0,1,0),(305495,4,0,163,0,1,0)],
  [(105284,24,1,55,0,1,0),(144466,24,1,55,0,1,0),(158026,19,1,11,0,1,0),(193642,24,0,815,0,1,0)],
  [(168226,19,1,11,0,1,0),(198820,24,1,55,0,1,0),(235483,14,0,489,0,1,0),(300105,19,1,6908,0,1,0),(322809,19,1,11,0,1,0),(326937,9,1,131,0,131,0)],
  [(34838,29,1,22,0,11,0),(163213,9,0,314,0,1,0),(165095,49,0,1910,0,1,0),(228145,9,1,382,0,382,0),(347199,19,1,11,0,1,0)],
  [(17814,24,1,55,0,1,0),(23950,34,0,1337,0,23,0),(29832,34,0,23,0,11,0),(36074,24,1,55,0,1,0),(115096,74,1,123,0,3,0),(130803,19,1,11,0,1,0),(148469,9,1,149,0,149,0),(224589,4,0,139,0,1,0),(290697,34,0,23,0,11,0),(300140,14,1,131,0,131,0),(320410,19,1,11,0,1,0),(329788,14,0,447,0,1,0)],
  [(70705,19,0,968,0,1,0),(171607,59,0,4,0,111,1),(183722,9,1,151,0,1,0)],
  [(150050,19,1,1648,0,16,1),(205230,9,1,167,0,167,0),(215922,24,1,319,0,1,0)],
  [(117953,29,0,11,1,11,1),(151825,14,1,131,0,131,0),(196378,59,0,1,1,32,1),(296642,19,1,15458,0,1,0),(329623,9,1,274,0,274,0),(393915,19,1,11,0,1,0)],
  [(148975,4,0,199,0,1,0),(167601,34,0,23,0,11,0),(209117,19,1,44,0,1,0),(229576,19,0,512,0,1,0),(235094,29,1,22,0,1,0),(275643,34,0,23,0,11,0)],
  [(53648,24,0,191,0,1,0),(78276,9,0,278,0,1,0),(171260,9,0,342053,0,1,0),(221735,59,0,16,0,3,1),(256770,59,0,1,0,8,1),(266564,19,0,67,1,134,1),(368838,4,0,139,0,1,0),(395736,34,0,23,0,11,0)],
  [(499,14,0,139,0,1,0),(144246,9,1,346,0,346,0),(162690,29,0,869,0,1,0),(218344,19,0,968,0,1,0),(318213,9,0,386,0,1,0),(327233,19,1,44,0,1,0),(357277,4,0,139,0,1,0),(399539,19,0,151,0,1,0)],
  [(130911,39,1,772,0,1,0),(169672,14,0,489,0,1,0),(205587,19,0,151,0,1,0),(286632,19,1,5728,0,8,1),(295932,19,1,44,0,1,0),(319240,44,0,10207,0,1,0),(373323,29,1,242,0,11,1),(381568,4,0,151,0,1,0)],
  [(75036,24,1,55,0,1,0),(133969,34,0,23,0,11,0),(178510,19,1,44,0,1,0),(244783,19,0,11456,0,1,0),(264947,34,1,31073,0,161,0),(305274,19,1,44,0,1,0),(331438,29,0,66,0,1,1),(347226,34,0,407,0,1,0)],
  [(167809,34,0,8533,0,1,0),(169196,19,1,44,0,1,0),(216744,19,1,2384,0,8,1),(233557,19,1,2134,0,1,0),(275632,19,1,44,0,1,0),(281243,59,0,2,1,16,1),(317105,24,1,55,0,1,0),(367466,19,1,64,0,32,1)],
  [(198506,9,0,179,0,1,0),(217719,34,0,713,0,1,0),(253986,9,1,149,0,149,0)],
  [(4244,19,1,1192,0,149,1),(13496,14,0,447,0,1,0),(14937,19,1,44,0,1,0),(75135,14,1,137,0,1,0),(85622,74,1,93,0,1,0),(204146,34,0,11627,0,1,0),(223738,79,0,1,0,29,1)],
  [(28098,19,1,64,0,16,0),(49266,4,0,167,0,1,0),(100515,24,1,55,0,1,0),(104717,4,0,131,0,1,0),(143137,19,0,968,0,1,0),(156351,24,1,5335,0,1,0),(261550,19,1,32,0,32,0),(268439,44,0,131,0,1,0),(308720,19,0,11,0,8,0),(366272,9,0,314,0,1,0),(379541,14,0,139,0,1,0),(382418,9,0,386,0,1,0)],
  [(85790,19,0,11,0,8,0),(104215,19,0,11,0,8,0),(123683,29,1,131,0,131,0),(153452,19,1,128,0,8,0),(242568,19,1,32,0,32,0),(254573,34,1,1369,0,37,0),(390518,29,1,22,0,1,0)],
  [(318951,24,1,31,0,1,0),(329056,59,0,11811,0,8,1),(357122,19,0,732544,0,1,0),(387483,24,0,815,0,1,0),(391234,19,1,128,0,8,0)],
  [(18917,9,1,791122,0,382,0),(87789,19,0,7552,0,1,1),(168212,29,0,111,0,1,1),(206285,19,1,128,0,8,0),(273205,19,0,398,0,1,0),(338651,9,1,7258,0,382,0),(349156,9,1,7258,0,382,0)],
  [(158778,19,0,11,0,8,0),(171420,14,1,131,0,131,0),(189557,29,1,249,0,1,0),(221118,9,0,278,0,1,0),(252278,19,0,11,0,8,0),(356435,24,1,31,0,1,0)],
  [(225469,19,0,1576,0,1,0),(241009,19,0,664,0,1,0),(296221,29,0,66,0,1,1),(308888,29,0,1922,0,1,1),(398733,4,0,167,0,1,0)],
  [(50962,19,0,29392,0,1,0),(84533,34,0,5893,0,23,0),(101260,19,1,976,0,16,0),(128260,29,1,398,0,1,0),(133714,19,1,32,0,32,0),(232859,64,0,6847,0,1,0),(240867,59,1,372,0,93,0),(265441,34,0,78029,0,1,0),(283225,14,1,179,0,1,0),(366599,24,1,55,0,1,0)],
  [(64804,24,1,323671,0,1,0),(280115,9,1,450509,0,131,0)],
  [(9492,24,1,55,0,1,0),(18886,9,0,278,0,1,0),(61140,24,1,31,0,1,0),(61882,19,1,44,0,1,0),(122286,24,1,55,0,1,0),(151752,19,1,44,0,1,0),(227661,24,1,895,0,1,0),(230886,19,1,44,0,1,0),(268853,59,0,471,0,1,0),(279892,49,0,4066,0,1,0),(326046,54,0,121,1,121,1)],
  [(57,19,0,664,0,1,0),(8799,9,1,131,0,131,0),(28136,19,1,2384,0,8,1),(201074,19,1,256,0,8,1),(261368,74,1,615,0,41,0),(272321,19,1,824,0,412,1),(281566,19,0,8492,0,1,0)],
  [(14360,19,1,44,0,1,0),(48686,19,1,64,0,32,1),(72135,24,1,55,0,1,0),(250551,4,0,139,0,1,0)],
  [(42188,29,0,66,0,1,1),(174170,14,0,489,0,1,0),(396546,19,0,107,0,8,1)],
  [(82908,19,0,1576,0,1,0),(143375,69,0,1,1,94,1),(227368,44,1,603,0,1,0),(244452,19,1,64,0,32,1),(249456,34,1,4543,0,11,0),(262813,59,0,1592,0,1,0),(283415,19,1,5896,0,1,0),(294567,24,0,191,0,1,0),(394294,19,1,2096,0,1,0)],
  [(93281,44,1,1269,0,27,0),(113598,9,0,179,0,1,0),(127560,9,0,179,0,1,0),(155799,4,0,191,0,1,0),(173164,4,0,167,0,1,0),(260225,29,0,869,0,1,0)],
  [(38519,19,1,64,0,32,1),(157080,29,1,22,0,11,0),(163119,9,0,179,0,1,0),(169646,99,1,1130,0,113,0),(173212,24,0,695,0,1,0),(204248,24,1,976375,0,1,0),(396124,44,0,8667,0,1,0)],
  [(48852,19,1,44,0,1,0),(60544,59,0,4,1,2368,1),(157191,19,1,671,0,1,0),(173452,24,1,55,0,1,0),(339693,49,1,3515,0,95,0),(347820,29,1,942,0,157,1)],
  [(67270,4,0,139,0,1,0),(110218,24,1,1375,0,1,0),(219875,19,1,139,0,139,0),(306200,14,1,193,0,1,0),(330947,14,0,167,0,1,0)],
  [(37108,19,1,64,0,16,0),(133204,19,1,64,0,16,0),(148503,29,0,222,1,222,1),(160264,19,1,32,0,32,0),(187289,99,0,4,1,40,1),(246468,19,0,11,0,8,0),(265486,54,0,167,1,167,1),(392356,19,1,64,0,16,0)],
  [(9675,19,1,32,0,32,0),(104240,74,1,381,0,1,0),(206041,24,1,4495,0,1,0),(250734,29,0,3,0,11,1),(266866,9,0,314,0,1,0),(331390,44,0,2727,0,1,0),(347341,14,1,137,0,1,0),(362511,19,1,64,0,16,0)],
  [(167046,9,1,2831,0,149,0),(216001,29,0,11,1,11,1),(347586,19,1,64,0,16,0)],
  [(3077,19,0,7808,0,1,0),(81408,19,0,398,0,1,0),(101403,24,1,55,0,1,0),(110949,19,1,128,0,8,0),(124786,19,0,11,0,8,0),(151016,29,0,66,0,1,1),(344294,24,1,55,0,1,0),(381734,59,0,8,1,48,1),(395387,19,1,1552,0,1552,0)],
  [(15705,24,1,583,0,1,0),(40759,44,0,131,0,1,0),(93123,24,1,55,0,1,0),(146448,19,0,7808,0,1,0),(179546,19,1,944,0,944,0),(312448,19,0,256,0,1,1)],
  [(33171,19,1,64,0,16,0),(51689,24,0,671,0,1,0),(55509,34,1,9593,0,53,0),(80232,44,0,3,0,61,1),(190593,74,1,25215,0,123,0),(262346,69,0,1,1,94,1),(298048,29,1,242,0,11,0),(309422,29,1,242,0,11,0),(349390,19,0,11,0,8,0)],
  [(2464,34,0,917,0,1,0),(194631,19,1,32,0,32,0),(200629,4,0,179,0,1,0),(201833,14,0,489,0,1,0),(290974,19,1,167,0,1,1),(347390,19,0,11,0,8,0),(362964,34,1,3157,0,287,0),(372707,19,0,256,0,1,1),(391638,29,1,22,0,11,0)],
  [(150901,24,1,55,0,1,0),(372867,19,0,11,0,8,0),(380105,19,0,11,0,8,0)],
  [(14177,19,1,256,0,8,0),(100318,14,0,139,0,1,0),(109455,99,0,32768,0,1,0),(111261,64,0,14911,0,1,0),(130884,4,0,151,0,1,0),(143793,19,1,128,0,16,0),(179524,4,0,163,0,1,0),(188382,14,0,181,0,1,0),(400372,44,0,5983,0,1,0)],
  [(40268,19,0,512,0,1,0),(74452,19,1,64,0,32,0),(87997,29,1,186,0,186,0),(115389,64,1,1391,0,1,0),(144274,19,0,968,0,1,0),(267766,14,1,131,0,131,0),(291794,19,0,664,0,1,0),(311101,59,0,1,0,109,1),(372106,9,1,346,0,346,0)],
  [(12566,14,0,447,0,1,0),(216118,24,1,31,0,1,0),(248403,34,1,803,0,11,0),(327842,24,0,1271,0,1,0),(356599,19,1,64,0,32,0),(380540,24,1,55,0,1,0)],
  [(21597,29,1,222,0,1,0),(24722,19,1,64,0,32,0),(56747,24,1,55,0,1,0),(73431,19,0,11,0,8,0),(100351,24,1,55,0,1,0),(174051,19,0,664,0,1,0),(238518,14,0,167,0,1,0),(242314,19,0,11,0,8,0),(295711,24,1,3751,0,1,0),(353032,24,1,55,0,1,0),(400176,74,1,1635,0,327,0)],
  [(24561,9,0,314,0,1,0),(211375,59,0,1,0,93,1),(340600,14,1,193,0,1,0),(370831,14,0,573,0,1,0),(397541,19,1,256,0,8,0)],
  [(23008,19,1,128,0,16,0),(56794,19,0,11,0,8,0),(77928,19,0,1576,0,1,0),(80520,19,1,64,0,32,0),(132155,19,0,11,0,8,0),(141998,19,1,2192,0,1096,0),(176946,34,0,917,0,1,0),(214336,9,0,197,0,1,0),(215153,24,1,55,0,1,0),(259360,19,1,128,0,16,0),(353057,19,0,968,0,1,0),(362373,44,0,61,0,27,0)],
  [(4965,29,0,73,1,73,1),(59489,54,0,67,1,67,1),(71297,24,1,55,0,1,0),(236801,59,0,3,0,976,1)],
  [(4510,19,1,11,0,1,0),(19080,29,1,22,0,11,0)],
  [(11614,9,0,386,0,1,0),(15739,29,1,1182,0,1,0),(52861,19,0,398,0,1,0),(243804,24,1,55,0,1,0),(255467,29,1,22,0,1,0),(392740,44,0,15531,0,1,0)],
  [(23817,19,1,976,0,488,1),(97640,59,0,2,1,48,1),(100962,59,0,16,1,128,1),(111432,64,0,97,0,131,1),(124072,19,1,11,0,1,0),(225636,19,0,664,0,1,0),(245205,19,1,1648,0,16,1),(246018,19,1,11,0,1,0),(304471,49,1,39562,0,131,0),(393605,19,1,11,0,1,0)],
  [(1747,24,1,319,0,1,0),(33160,19,1,11,0,1,0),(34041,34,0,917,0,1,0),(83705,19,1,11,0,1,0),(107894,14,1,471,0,471,0),(131983,74,1,95,0,95,0),(135692,34,1,2263,0,73,0),(167383,29,1,186,0,186,0),(170941,29,0,3,0,11,1),(253985,19,1,11,0,1,0),(385533,29,0,111,0,1,1),(394403,24,1,319,0,1,0)],
  [(28489,19,1,128,0,16,1),(31386,24,0,2255,0,1,0),(44270,24,1,535,0,1,0),(58166,74,0,3,0,95,1),(61414,49,1,415,0,415,0),(130169,19,0,512,0,1,0),(158010,29,0,11,1,11,1),(267685,19,1,11,0,1,0)],
  [(8691,34,1,3157,0,287,0),(22310,54,0,1529,0,1,1),(50760,19,1,5728,0,8,1),(63540,19,0,9313,0,8,1),(158668,14,0,139,0,1,0),(205538,19,1,11,0,1,0),(208998,24,1,103,0,1,0),(227217,59,1,1264,0,632,1),(262508,19,1,64,0,32,1),(301885,49,1,415,0,415,0)],
  [(14106,29,1,543,0,1,0),(78578,59,0,32,0,3,1),(92703,19,1,11,0,1,0),(92745,19,0,193,0,8,1),(104330,19,1,11,0,1,0),(188588,29,1,13098,0,111,0),(317029,24,1,55,0,1,0),(346883,9,1,382,0,382,0)],
  [(10097,49,1,415,0,415,0),(118909,19,0,151,0,1,0),(142256,39,0,11387,0,1,0),(197735,19,0,1576,0,1,0),(201748,54,0,121,1,121,1),(226146,19,0,6592,0,1,0),(258300,14,1,179,0,1,0),(301750,19,1,11,0,1,0),(328701,79,0,4,0,41,1),(361008,14,1,131,0,131,0),(361975,19,1,11,0,1,0),(379795,19,1,11,0,1,0)],
  [(67643,9,0,179,0,1,0),(93400,19,0,2944,0,1,0),(105599,34,1,4543,0,11,0),(105974,19,1,167,0,1,0),(121552,19,0,142784,0,1,0),(226513,9,1,274,0,274,0),(321343,54,0,10043,0,1,0),(323924,19,1,736,0,16,0),(336368,19,0,151,0,1,0),(394368,19,0,664,0,1,0)],
  [(81378,24,1,55,0,1,0),(234410,24,1,55,0,1,0),(314416,44,1,151,0,1,0),(389623,19,1,1472,0,8,0)],
  [(14078,19,1,736,0,16,0),(139076,19,1,368,0,184,0),(148213,39,0,60098,0,1,0),(164310,19,1,43424,0,8,0),(255082,19,0,2944,0,1,0),(304522,19,0,2944,0,1,0),(319754,14,0,573,0,1,0),(356367,19,0,265144,0,1,0),(360250,9,0,197,0,1,0),(362041,44,1,81,0,27,0),(396658,19,1,1472,0,8,0)],
  [(29004,4,0,191,0,1,0),(76324,59,1,64,0,1,0),(125251,19,0,11,0,8,0),(130592,29,0,11,1,11,1),(395708,19,0,11,0,8,0)],
  [(3144,19,0,512,0,1,0),(22293,59,0,24,0,79,1),(24572,14,1,131,0,131,0),(45868,19,1,736,0,16,0),(122582,19,1,368,0,184,0),(126375,49,0,1910,0,1,0),(130962,19,1,368,0,184,0),(149177,44,0,243,0,1,1),(211332,19,1,736,0,16,0),(277907,19,1,18952,0,8,0),(293373,19,1,17848,0,184,0),(336710,19,1,368,0,184,0)],
  [(34073,19,1,368,0,184,0),(49520,69,1,259,0,259,0),(110978,19,1,11224,0,92,0),(186013,19,1,8464,0,8,0),(197924,34,0,287,0,53,0)],
  [(13501,4,0,139,0,1,0),(154684,19,1,368,0,184,0),(176367,14,1,471,0,471,0),(215972,4,0,167,0,1,0),(282126,19,0,2944,0,1,0),(329910,19,1,1472,0,8,0),(349571,59,0,2,1,16,1)],
  [(7672,19,0,11,0,8,0),(19089,19,1,4232,0,92,0),(63221,19,1,11224,0,92,0),(155540,19,0,664,0,1,0),(224483,74,0,3,1,15,1),(285058,19,1,736,0,16,0)],
  [(137167,29,1,22,0,11,0),(278767,24,1,55,0,1,0)],
  [(84073,9,0,386,0,1,0),(151458,14,1,179,0,1,0),(308118,29,1,131,0,131,0),(352924,29,0,62,1,62,1),(352932,59,0,46128,0,1,1),(366748,9,1,151,0,1,0)],
  [(15219,19,1,368,0,184,1),(299986,19,1,11,0,1,0),(365244,34,1,1099,0,157,0)],
  [(37296,19,1,736,0,16,1),(48400,19,1,736,0,16,1),(76813,9,1,131,0,131,0),(106708,19,0,2944,0,1,0),(123273,59,0,16,0,3,1),(126495,24,1,4495,0,1,0),(154944,19,1,736,0,16,1),(163788,19,0,1576,0,1,0),(176088,19,1,736,0,16,1),(176625,29,0,6,0,109,1),(213419,19,0,664,0,1,0),(246518,9,0,278,0,1,0),(271236,19,0,2944,0,1,0),(280683,24,1,231391,0,1,0),(347647,24,1,3103,0,1,0)],
  [(26271,19,0,86848,0,1,0),(104186,9,1,149,0,149,0),(117448,74,1,95,0,1,0),(147419,14,1,597,0,597,0),(272508,24,1,55,0,1,0),(292107,19,1,11,0,1,0),(302857,19,1,368,0,184,1),(304964,29,0,237,0,157,1),(327858,34,1,163,0,1,0),(335997,19,1,11,0,1,0)],
  [(282268,19,1,368,0,184,1)],
  [(80595,19,1,368,0,184,1),(90206,29,1,5549,0,179,0),(199617,19,1,43424,0,8,1),(218302,44,0,131,0,1,0),(319073,19,1,127328,0,8,1),(326619,4,0,199,0,1,0),(343731,19,1,35696,0,16,1)],
  [(61856,9,1,131,0,131,0),(165142,19,1,368,0,184,1),(175317,59,1,16,0,8,0),(209482,4,0,179,0,1,0),(267353,24,1,103,0,1,0),(331794,19,1,368,0,184,1)]
]
private def certChunk3 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(242171,19,1,10856,0,184,1),(283186,19,1,368,0,184,1),(353337,74,0,1,1,15,1),(355405,19,1,11224,0,92,1)],
  [(100526,84,0,27047,0,1,0),(299661,19,1,253,0,1,0),(393164,14,0,139,0,1,0)],
  [(1939,9,1,131,0,131,0),(7998,9,1,167,0,167,0),(24170,19,0,2944,0,1,0),(72788,9,0,179,0,1,0),(82016,19,0,67,0,184,1),(84744,19,1,368,0,184,1),(122111,34,1,4543,0,11,0),(125273,24,1,55,0,1,0),(207328,19,1,368,0,184,1),(320974,19,1,736,0,16,1)],
  [(111931,19,1,368,0,184,1),(236082,19,0,151,0,1,0)],
  [(9523,19,1,368,0,184,1),(33590,19,1,253,0,1,0),(38802,19,1,11224,0,92,1),(60744,29,1,22,0,11,0),(166388,4,0,191,0,1,0),(229597,19,0,2944,0,1,0),(305049,14,0,573,0,1,0)],
  [(23469,19,1,368,0,184,1),(32377,19,1,63664,0,16,1),(70120,24,1,55,0,1,0),(75497,19,1,368,0,184,1),(113007,19,0,664,0,1,0),(120509,19,1,368,0,184,1),(152304,29,1,22,0,1,0),(191294,19,1,3749,0,1,0),(324448,19,1,253,0,1,0),(379380,19,1,10856,0,184,1)],
  [(77397,14,1,5597,0,1,0),(79146,24,1,55,0,1,0),(105453,14,1,5191,0,1,0),(267550,59,0,8,1,16,1),(274022,24,1,55,0,1,0),(355077,9,1,27331,0,1,0)],
  [(5733,29,0,219,1,219,1),(31841,29,0,3,0,11,1),(108340,19,0,100832,0,1,0),(140914,19,1,368,0,184,1),(187440,19,0,2944,0,1,0),(204017,74,1,1005,0,1,0),(268443,19,0,664,0,1,0),(381949,24,1,28855,0,1,0),(384252,19,1,736,0,16,1)],
  [(69456,24,1,55,0,1,0),(72107,19,1,64,0,32,0),(173129,24,1,535,0,1,0),(374295,74,0,1,1,5,1)],
  [(47148,19,0,11,0,8,0),(104065,4,0,179,0,1,0),(146752,29,0,6,0,109,1),(234272,4,0,151,0,1,0),(234924,29,0,3,0,11,1),(267437,24,1,7975,0,1,0),(280516,24,1,319,0,1,0),(382075,29,0,393,1,393,1),(391986,54,0,1,0,737,1)],
  [(2992,19,1,2192,0,1096,0),(14655,29,0,11,1,11,1),(118272,14,0,447,0,1,0),(186442,19,1,64,0,32,0),(201449,34,0,1529,0,1,0),(234946,19,0,664,0,1,0),(253746,19,0,512,0,1,0),(314785,14,0,181,0,1,0)],
  [(122260,29,0,66,0,1,1),(140751,14,0,139,0,1,0),(176264,19,0,11,0,8,0),(186781,4,0,167,0,1,0),(187186,19,0,398,0,1,0),(195990,9,1,274,0,274,0),(203325,19,0,512,0,1,0)],
  [(124587,14,1,151,0,1,0),(177953,4,0,167,0,1,0),(242916,4,0,167,0,1,0),(278257,29,1,166,0,1,0)],
  [(14668,34,1,197,0,1,0),(44463,4,0,191,0,1,0),(54236,14,1,25807,0,131,0),(141632,24,1,151,0,1,0),(150429,19,0,664,0,1,0),(162631,44,0,149,0,27,0),(254403,19,0,11,0,8,0),(294039,24,1,55,0,1,0),(306494,74,0,1,1,5,1),(313806,24,1,12463,0,1,0),(324780,39,1,772,0,1,0),(325106,89,0,81,0,1,1)],
  [(37906,29,1,1023,0,1,0),(42125,59,0,8,1,16,1),(157493,14,0,139,0,1,0),(165874,9,1,346,0,346,0),(203599,9,1,167,0,167,0),(213210,24,1,55,0,1,0),(222305,34,0,259,0,149,0),(230818,19,0,2236432,0,1,0),(340610,74,0,1,1,5,1),(387403,19,0,11,0,8,0),(398703,24,1,55,0,1,0)],
  [(96082,19,0,11,0,8,0),(107446,14,0,181,0,1,0),(346066,29,0,398,0,1,1)],
  [(86045,19,1,128,0,16,0),(190225,9,1,346,0,346,0),(272593,89,0,99,1,891,1),(390340,29,1,73,0,73,0)],
  [(43593,29,0,1,0,5766,1),(74969,24,0,2255,0,1,0),(77194,29,1,22,0,1,0),(88132,44,0,131,0,1,0),(167251,14,0,489,0,1,0),(183040,24,1,31,0,1,0),(192328,19,1,107,0,107,0),(219861,19,0,664,0,1,0),(331541,19,0,968,0,1,0),(348999,19,1,128,0,16,1),(351054,59,0,4,1,128,1)],
  [(13305,54,1,113,0,113,0),(26861,19,1,256,0,8,1),(26894,24,1,55,0,1,0),(58483,19,1,11,0,1,0),(61789,19,1,128,0,16,1),(84177,29,1,906,0,302,0),(91049,74,0,3477,0,1,0),(95372,59,1,13764,0,93,0),(115804,19,1,11,0,1,0),(342911,59,0,1,0,8,1),(351819,24,1,79,0,1,0),(360992,34,0,407,0,1,0)],
  [(150976,39,0,3938,0,1,0),(177617,4,0,191,0,1,0)],
  [(321596,9,1,151,0,1,0),(377074,19,1,11,0,1,0)],
  [(38718,29,1,186,0,62,0),(57874,29,0,66,0,1,1),(118072,19,1,84488,0,358,1),(125827,29,0,219,0,2,1),(162096,24,1,55,0,1,0),(232612,24,1,535,0,1,0),(278047,19,1,64,0,32,1),(363938,29,0,66,0,1,1)],
  [(77798,29,1,803,0,803,1),(107902,19,1,4384,0,16,1),(171841,59,0,4,1,3904,1),(221529,19,0,3058,0,1,0)],
  [(139844,59,1,256,0,8,0),(169117,19,0,512,0,1,0),(202574,74,1,475,0,95,0),(231567,24,1,55,0,1,0),(347378,39,1,730579,0,1,0)],
  [(25726,29,1,66,0,1,0),(127250,19,1,11,0,1,0),(179385,4,0,167,0,1,0),(230849,39,0,2222,0,1,0),(274145,9,0,179,0,1,0),(365728,59,0,8,0,1,1),(393319,49,1,358,0,179,0)],
  [(63069,4,0,191,0,1,0),(92386,24,1,79,0,1,0),(104044,19,0,398,0,1,0),(153080,54,1,121,0,121,0),(169103,29,1,22,0,11,0),(299409,4,0,131,0,1,0)],
  [(17436,24,1,4015,0,1,0),(56868,19,1,5896,0,1,0),(115079,49,1,56677,0,19,0),(154177,24,1,55,0,1,0),(167784,19,1,128,0,16,1),(247375,59,0,4,1,128,1),(252933,14,0,573,0,1,0),(260685,9,1,131,0,131,0),(379669,29,1,278,0,1,0)],
  [(836,24,1,103,0,1,0),(20530,14,1,597,0,597,0),(57636,14,1,137,0,1,0),(148182,19,0,968,0,1,0),(170628,14,1,131,0,131,0),(187004,24,1,55,0,1,0),(218770,19,1,12127,0,12127,0),(225801,24,0,2255,0,1,0),(286986,29,0,66,0,1,1),(317593,19,1,44,0,1,0)],
  [(137935,19,0,512,0,1,0),(139870,19,1,44,0,1,0),(148847,19,1,139,0,1,0),(168680,4,0,131,0,1,0),(264531,19,1,1888,0,32,1),(283728,19,0,968,0,1,0),(314056,24,1,31,0,1,0),(315011,59,0,24,0,79,1),(317333,19,1,44,0,1,0),(330393,24,1,55,0,1,0)],
  [(97416,24,1,55,0,1,0),(202950,19,0,1576,0,1,0),(258456,24,1,214423,0,1,0),(268763,24,1,583,0,1,0),(373512,49,1,3610,0,19,0),(386626,19,1,64,0,32,1)],
  [(116616,14,0,489,0,1,0),(204283,9,1,151,0,1,0),(226572,39,1,9617,0,59,0),(362568,74,1,339,0,3,0),(397377,29,1,66,0,1,0)],
  [(26628,79,1,4988,0,172,0),(29918,54,0,1903,1,1903,1),(274007,34,1,3157,0,287,0),(314499,59,0,12802,0,1,0),(332165,24,0,167,0,1,0),(336885,19,1,2134,0,1,0),(381842,19,0,968,0,1,0)],
  [(140958,49,0,4066,0,1,0),(223450,74,0,1,1,5,1),(379275,19,1,44,0,1,0)],
  [(5738,4,0,131,0,1,0),(49416,19,1,2096,0,1,0),(53121,14,0,573,0,1,0),(94843,14,0,181,0,1,0),(118835,49,0,635,0,2,0),(184340,4,0,163,0,1,0)],
  [(51087,49,1,34390,0,38,0),(75316,24,1,14935,0,1,0),(228441,19,1,44,0,1,0),(294147,9,1,274,0,274,0)],
  [(26585,19,0,12416,0,1,1),(66840,29,0,3,0,11,1),(69398,59,0,8,1,48,1),(78228,54,1,151,0,1,0),(134803,9,1,2831,0,149,0),(154078,14,0,139,0,1,0),(238025,9,0,314,0,1,0),(246023,54,1,121,0,121,0),(278656,4,0,179,0,1,0),(329278,29,0,3,0,11,1),(347740,14,1,179,0,1,0),(348729,19,1,128,0,8,0),(349331,29,0,1507,0,1,0)],
  [(9144,14,1,193,0,1,0),(60228,59,1,24704,0,6176,0),(79358,19,0,11,0,8,0),(143784,24,1,103,0,1,0),(148679,49,1,905,0,905,0),(160588,9,1,2489,0,131,0),(205083,9,1,3173,0,167,0),(294576,24,0,1199,0,1,0),(379326,44,1,31,0,1,0)],
  [(35851,29,0,66,0,1,1),(246553,24,1,55,0,1,0),(259904,19,0,968,0,1,0),(277525,29,1,222,0,1,0),(338344,9,0,278,0,1,0),(376650,24,1,55,0,1,0),(381444,19,1,32,0,32,0)],
  [(56307,19,1,128,0,8,0),(78355,19,1,128,0,8,0),(126458,24,1,55,0,1,0),(135178,19,0,968,0,1,0),(207685,24,0,9455,0,1,0),(284338,19,0,11,0,8,0),(323919,19,1,32,0,32,0),(342494,19,1,772,0,193,0),(358916,54,0,1,0,71,1)],
  [(25245,29,0,47559,0,1,0),(43585,4,0,167,0,1,0),(88346,19,1,32,0,32,0),(154473,4,0,167,0,1,0),(282631,14,1,137,0,1,0),(310538,19,1,1952,0,8,0),(345744,24,0,2759,0,1,0),(349981,24,1,55,0,1,0)],
  [(5072,14,0,447,0,1,0),(56584,29,1,298,0,1,0),(73946,24,1,55,0,1,0),(221577,24,1,134695,0,1,0),(379688,19,0,11,0,8,0)],
  [(95561,9,1,5206,0,274,0),(98020,9,0,197,0,1,0),(295792,49,1,415,0,415,0)],
  [(2265,54,1,131,0,131,0),(11336,19,0,512,0,1,0),(74286,24,1,895,0,1,0),(104338,19,0,2384,0,1,1),(110421,24,1,55,0,1,0),(182983,34,1,1177,0,11,0),(206470,19,0,11,0,8,0),(282690,4,0,139,0,1,0),(306433,29,1,22,0,1,0),(318605,74,0,18573,0,1,0),(324195,24,1,55,0,1,0),(346435,29,0,1,0,894,1)],
  [(61287,19,0,11,0,8,0),(88291,49,1,66875,0,1,0),(238770,19,1,32,0,32,0),(241360,14,0,447,0,1,0),(281178,19,1,32,0,32,0),(333316,54,0,913,1,913,1),(362567,4,0,139,0,1,0),(369121,54,1,568381,0,3487,1)],
  [(16229,29,1,249,0,1,0),(33446,39,0,17666,0,1,0),(78675,44,1,81,0,27,0),(109857,29,0,11,1,11,1),(162727,24,1,52015,0,1,0),(235987,49,0,1,0,41,1),(324976,29,1,191,0,1,0),(326334,24,1,55,0,1,0),(330763,14,1,137,0,1,0),(345219,49,1,226,0,2,0),(363798,24,0,16895,0,1,0)],
  [(258531,49,1,158,0,1,0),(272998,14,1,597,0,597,0),(282145,49,0,1510,1,1510,1),(297682,24,1,55,0,1,0),(352933,24,1,31,0,1,0),(365570,49,1,358,0,179,1),(366460,34,1,3157,0,287,0),(366804,59,0,87848,0,1,1)],
  [(45946,19,1,128,0,16,0),(62490,9,1,34798,0,274,0),(106745,19,1,824,0,412,0),(277412,24,1,55,0,1,0),(280061,29,1,79,0,1,0),(326382,4,0,199,0,1,0)],
  [(46674,39,0,6278,0,1,0),(69315,24,1,31,0,1,0),(83697,59,0,12,1,24,1),(89126,14,1,173,0,173,0),(151336,74,0,393,0,125,0),(176751,14,1,193,0,1,0),(177186,49,1,134,0,67,0),(309255,24,1,8215,0,1,0),(375345,14,1,179,0,1,0)],
  [(9177,9,1,382,0,382,0),(92800,49,0,13334,0,1,1),(207386,9,0,179,0,1,0),(237319,19,0,11,0,8,0),(264528,29,1,1298,0,11,0),(266799,9,1,131,0,131,0),(357702,29,1,41422,0,1,0)],
  [(46641,19,1,1991,0,1,0),(67322,54,0,1,0,89,1),(70719,19,1,128,0,16,0),(80007,19,1,3776,0,16,0),(92586,89,0,11,1,99,1),(143981,49,1,226,0,2,0),(176546,29,1,22,0,1,0),(183458,24,1,535,0,1,0),(297279,19,1,128,0,16,0),(305716,24,1,55,0,1,0),(334884,59,0,8,1,48,1),(353272,19,0,664,0,1,0),(377203,34,0,917,0,1,0),(382571,19,0,664,0,1,0),(384571,19,1,3296,0,8,0),(398738,14,1,597,0,597,0)],
  [(220314,24,1,103,0,1,0),(341560,9,0,386,0,1,0),(372487,19,1,278,0,139,0),(372740,34,1,163,0,1,0)],
  [(416,14,0,447,0,1,0),(81842,24,1,46255,0,1,0),(331801,9,1,167,0,167,0),(391268,4,0,131,0,1,0)],
  [(38346,59,1,8,0,8,0),(357985,34,0,81361,0,1,0),(361298,49,0,1,0,41,1)],
  [(193960,9,0,386,0,1,0),(206101,19,1,11,0,1,0),(258376,24,1,55,0,1,0),(372939,39,0,1793,0,1,0)],
  [(5910,4,0,191,0,1,0),(54371,59,1,64,0,32,0),(62774,14,0,489,0,1,0),(153810,19,1,11,0,1,0),(240053,24,1,55,0,1,0),(365800,29,0,186,1,186,1)],
  [(50612,49,1,226,0,2,0),(139215,19,1,128,0,16,1),(181085,24,0,2255,0,1,0),(222311,4,0,199,0,1,0),(260811,44,0,9,0,139,1),(285933,69,0,994,1,994,1),(300229,24,1,31,0,1,0),(351164,19,1,11,0,1,0),(393251,39,0,73,0,44,0)],
  [(100235,19,1,1888,0,32,1),(295317,14,1,179,0,1,0),(309464,59,0,8,0,1,1),(345106,74,1,475,0,25,0),(386398,49,1,158,0,1,0),(393794,24,1,55,0,1,0)],
  [(35737,19,0,512,0,1,0),(90872,24,1,583,0,1,0),(136206,14,0,573,0,1,0),(141282,19,1,11,0,1,0),(142678,9,0,179,0,1,0),(257211,4,0,199,0,1,0),(283082,54,0,10043,0,1,0)],
  [(35647,19,1,128,0,16,1),(90020,24,1,5335,0,1,0),(151143,19,1,64,0,32,1),(195098,34,0,407,0,1,0),(260064,24,0,19367,0,1,0),(267596,29,1,121,0,11,0),(287553,19,1,2864,0,16,1),(330971,34,0,917,0,1,0),(377101,14,1,17313,0,597,0),(390128,14,0,489,0,1,0)],
  [(141388,34,0,407,0,1,0),(185424,69,0,1379,0,1,0),(197408,24,1,11455,0,1,0),(311415,4,0,139,0,1,0),(387683,24,1,7975,0,1,0),(394619,49,0,1,0,41,1)],
  [(15278,24,1,775,0,1,0),(80233,4,0,163,0,1,0),(168358,34,1,197,0,1,0),(261637,49,0,1273,0,1,0),(342963,9,1,151,0,1,0)],
  [(12710,24,1,31,0,1,0),(30467,29,1,139,0,1,1),(214441,19,1,44,0,1,0),(281102,14,1,137,0,1,0),(307708,19,1,64,0,32,1),(328610,19,1,44,0,1,0),(334284,19,0,1576,0,1,0)],
  [(2308,29,1,22,0,1,0),(119653,19,0,151,0,1,0),(194869,19,1,1192,0,149,1),(221744,24,1,55,0,1,0),(224007,19,1,44,0,1,0),(226582,19,0,512,0,1,0),(238541,24,1,55,0,1,0),(239680,24,0,815,0,1,0),(249418,19,1,1888,0,32,1)],
  [(16685,19,0,14344,0,1,0),(25670,4,0,139,0,1,0),(44969,24,1,55,0,1,0),(82493,49,0,179,0,38,1),(138161,24,1,55,0,1,0),(153691,64,0,13,1,871,1),(206215,14,1,5017,0,173,0),(227555,19,1,44,0,1,0),(243819,24,1,31,0,1,0),(270629,34,0,407,0,1,0),(308301,49,1,2375,0,2375,1)],
  [(79871,19,1,64,0,32,1),(117872,19,0,67,1,134,1),(136814,14,0,447,0,1,0),(144371,19,1,386,0,1,0),(185701,29,0,6,0,109,1),(217826,24,0,1199,0,1,0),(226178,29,0,3,0,11,1),(264466,24,1,7975,0,1,0),(276883,14,1,193,0,1,0),(329615,19,1,64,0,32,1),(336577,19,1,976,0,488,1),(376944,4,0,163,0,1,0),(379130,24,1,319,0,1,0),(380516,24,0,2255,0,1,0)],
  [(95474,19,0,664,0,1,0),(183431,9,1,167,0,167,0),(322505,34,0,917,0,1,0)],
  [(23846,19,1,44,0,1,0),(36000,59,0,16,1,32,1),(228051,19,1,118984,0,1,0)],
  [(49315,19,1,87352,0,8,1),(82930,19,1,44,0,1,0),(311520,19,1,128,0,16,1),(349348,34,0,407,0,1,0)],
  [(66784,19,1,944,0,944,0),(114775,14,0,447,0,1,0),(137479,19,1,1096,0,1096,0),(169590,19,1,64,0,16,0),(187715,19,0,11,0,8,0),(200665,19,0,163,0,8,0),(229862,19,1,64,0,16,0),(290007,24,1,55,0,1,0),(344144,34,1,26609,0,11,0),(380016,59,0,12,1,24,1)],
  [(107537,19,1,64,0,16,0),(118116,29,0,66,0,1,1),(168980,14,1,471,0,471,0),(192612,14,1,151,0,1,0),(219401,19,1,128,0,8,0),(287574,44,1,873,0,291,0),(390702,19,0,151,0,1,0)],
  [(4924,19,0,151,0,1,0),(122216,19,0,569,0,1,0),(166124,14,0,573,0,1,0),(348765,19,1,64,0,16,0),(399673,4,0,163,0,1,0)],
  [(15024,19,0,256,0,1,1),(34131,74,0,1,1,5,1),(275357,29,1,803,0,803,0),(295680,19,1,128,0,8,0),(357519,29,0,173,0,1,0),(369561,74,0,1,0,183,1)],
  [(8373,9,1,2869,0,1,0),(55243,14,0,181,0,1,0),(115975,14,1,173,0,173,0),(117459,14,1,131,0,131,0),(303018,14,0,573,0,1,0),(329957,19,0,1425512,0,1,0),(383118,29,1,197,0,1,1),(386080,9,1,3173,0,167,0)],
  [(203971,34,1,1337,0,191,0),(276899,9,0,197,0,1,0),(283715,29,1,22,0,1,0),(336741,29,0,1,0,111,1),(380078,9,0,314,0,1,0)],
  [(142638,9,0,386,0,1,0),(226452,9,1,2831,0,149,0),(248524,19,1,32,0,32,0),(297189,59,0,8,1,16,1),(318352,19,1,128,0,8,0)],
  [(41477,29,0,219,1,219,1),(52234,9,0,179,0,1,0),(155437,29,0,158,1,158,1),(275005,74,1,201,0,3,0),(386841,19,1,944,0,944,0)],
  [(47818,19,1,1472,0,8,1),(49556,19,1,368,0,184,1),(52705,29,1,22,0,11,0),(60772,19,1,368,0,184,1),(93234,19,0,968,0,1,0),(210992,19,1,368,0,184,1),(221075,19,0,97336,0,1,0),(252451,19,1,10856,0,184,1),(391355,24,1,79,0,1,0)],
  [(7057,29,1,167,0,1,0),(43157,19,0,664,0,1,0),(125694,19,1,12052,0,1,0),(158923,19,0,67,0,184,1),(229053,19,1,12052,0,1,0),(241629,9,0,179,0,1,0),(383992,19,1,736,0,16,1)],
  [(52339,19,1,10856,0,184,1),(103115,59,0,1,1,976,1),(180586,19,0,2944,0,1,0),(197550,19,1,386,0,1,0),(204939,24,0,6191,0,1,0),(347687,29,0,173,0,1,0)],
  [(84273,19,1,736,0,16,1),(134853,19,0,512,0,1,0),(150665,19,0,44896,0,1,0),(170531,19,1,8464,0,8,1),(275476,9,0,197,0,1,0),(341320,19,1,18952,0,8,1)],
  [(35863,29,0,11,1,11,1),(167390,19,0,97336,0,1,0),(284188,9,1,131,0,131,0),(333034,19,1,368,0,184,1),(337291,19,0,378764,0,1,0),(362137,29,0,579,0,1,0),(391314,19,1,21712,0,16,1)],
  [(65022,59,0,3,0,32,1),(107539,19,0,2944,0,1,0),(169194,24,1,55,0,1,0),(288550,19,1,4232,0,92,1),(291313,19,1,253,0,1,0)],
  [(75683,19,1,671,0,1,0),(243753,14,1,179,0,1,0),(346502,9,1,151,0,1,0)],
  [(30358,19,1,10856,0,184,1),(258476,24,1,561055,0,1,0),(291681,19,1,1472,0,8,1),(308202,34,0,407,0,1,0),(344397,19,1,736,0,16,1),(370385,19,1,1472,0,8,1)],
  [(9268,19,0,11,0,8,0),(186179,9,0,37538,0,1,0),(216564,24,1,16375,0,1,0),(229355,19,1,368,0,184,0),(249232,19,0,27416,0,1,0),(349013,19,1,736,0,16,0),(365726,19,1,4232,0,92,0),(378844,34,1,4543,0,11,0),(388521,14,0,181,0,1,0)],
  [(179095,29,0,66,0,1,1),(206347,19,0,968,0,1,0),(215120,19,1,43424,0,8,0),(292648,9,0,197,0,1,0)],
  [(23465,19,1,368,0,184,0),(35619,19,0,11,0,8,0),(180466,54,1,151,0,1,0),(217284,19,0,11,0,8,0),(323520,9,1,346,0,346,0),(347577,9,0,197,0,1,0),(357027,19,1,736,0,16,0)],
  [(62343,19,1,262,0,1,0),(67463,4,0,151,0,1,0),(116394,9,1,149,0,149,0),(140111,19,0,163,0,8,0),(150485,19,0,11,0,8,0),(160504,34,0,1393,0,1,0),(328064,19,1,410504,0,8,0),(356635,19,1,1472,0,8,0)],
  [(153350,19,1,17848,0,184,0),(226078,24,1,31,0,1,0),(245405,19,1,368,0,184,0),(249812,29,1,22,0,11,0),(379704,9,1,23711,0,131,0),(398130,19,0,11,0,8,0)],
  [(23915,19,1,35696,0,16,0),(60583,19,0,27416,0,1,0),(157430,29,0,5973,0,1,0),(206108,19,1,4232,0,92,0),(320719,19,0,11,0,8,0)]
]
private def certChunk4 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(15771,19,1,1472,0,8,0),(49663,19,0,11,0,8,0),(73520,19,1,25208,0,92,0),(116356,19,0,11,0,8,0),(293000,54,1,59,0,59,0)],
  [(138288,14,0,139,0,1,0),(177728,19,0,11,0,8,0),(205248,19,1,368,0,184,0),(207052,19,1,368,0,184,0),(274770,19,0,11,0,8,0),(398158,14,0,181,0,1,0)],
  [(204882,19,1,368,0,184,1),(208300,19,0,512,0,1,0),(208377,19,1,1474,0,1,0),(274339,29,1,14278,0,11,1),(275739,59,1,64,0,1,0),(288133,29,1,2662,0,1,1)],
  [(48746,29,1,222,0,1,0),(66164,14,1,193,0,1,0),(222155,19,1,736,0,16,1),(245313,14,0,139,0,1,0),(267255,19,0,512,0,1,0),(297742,59,0,4,1,128,1),(382029,19,1,368,0,184,1),(398045,9,0,386,0,1,0)],
  [(1572,19,0,29392,0,1,0),(12076,19,1,368,0,184,1),(89044,19,1,11,0,1,0),(140326,19,0,968,0,1,0),(147375,24,1,31,0,1,0),(169178,14,1,597,0,597,0),(215136,19,1,368,0,184,1),(223896,19,1,368,0,184,1),(274756,19,1,368,0,184,1),(309892,19,1,368,0,184,1),(318353,9,1,274,0,274,0),(321957,19,1,18952,0,8,1),(374781,24,1,79,0,1,0)],
  [(8504,54,0,121,1,121,1),(37952,19,1,1474,0,1,0),(44574,19,1,11,0,1,0),(89970,14,1,173,0,173,0),(129967,19,1,11,0,1,0),(260525,19,0,2944,0,1,0),(267721,19,1,736,0,16,1),(294445,19,0,2944,0,1,0),(297756,44,0,3,0,101,1)],
  [(74870,19,1,11,0,1,0),(108390,24,0,671,0,1,0),(139193,19,1,71392,0,8,1),(293207,19,1,368,0,184,1),(367680,49,0,1,0,41,1)],
  [(73373,19,0,664,0,1,0),(146377,19,0,37904,0,1,0),(168508,59,0,93,0,16,1),(196730,14,0,489,0,1,0),(206185,19,1,368,0,184,1),(270174,24,1,55,0,1,0),(282241,19,1,368,0,184,1),(285835,19,0,1177,0,1,0),(351423,19,0,664,0,1,0)],
  [(3950,44,1,327,0,1,0),(101377,19,1,736,0,16,1),(130038,49,0,5,0,107,1),(168224,59,0,3,0,16,1),(168375,19,1,368,0,184,1),(235702,74,1,19,0,1,0),(240601,19,1,736,0,16,1),(381770,9,1,151,0,1,0)],
  [(39370,19,1,368,0,184,1),(55746,14,1,131,0,131,0),(56192,9,0,179,0,1,0),(62470,19,1,21712,0,16,1),(90812,19,1,736,0,16,1),(161685,4,0,191,0,1,0),(195698,19,1,368,0,184,1)],
  [(39376,29,0,66,0,1,1),(105514,34,1,2263,0,73,0),(113927,14,0,181,0,1,0),(135524,24,1,655,0,1,0),(374862,9,1,346,0,346,0),(378345,19,1,64,0,32,0)],
  [(35636,19,1,64,0,32,0),(47061,59,0,2,1,48,1),(176289,14,1,9727,0,1,0),(221220,19,1,64,0,32,0),(268019,9,1,274,0,274,0),(270618,24,0,1199,0,1,0),(299039,19,0,11,0,8,0),(371541,29,1,358,0,179,0)],
  [(2813,59,0,3,0,386,1),(47712,59,0,2,1,48,1),(101734,29,0,579,0,1,0),(171233,19,0,11,0,8,0),(175060,4,0,139,0,1,0),(256563,19,0,163,0,8,0),(262825,14,0,573,0,1,0),(334812,44,1,1269,0,27,0),(375515,14,0,573,0,1,0),(380815,14,0,139,0,1,0),(392606,59,1,17088,0,1,0)],
  [(45633,29,1,37,0,1,0),(115859,19,0,11,0,8,0),(169705,34,1,1829,0,1,0),(178510,29,1,66,0,1,0),(336550,4,0,139,0,1,0),(357059,24,1,5335,0,1,0),(359091,19,0,968,0,1,0)],
  [(80749,19,1,278,0,139,0),(96098,19,0,398,0,1,0),(108525,19,0,968,0,1,0),(194480,19,1,256,0,8,0),(215393,24,1,55,0,1,0),(321991,19,0,11,0,8,0)],
  [(30829,59,0,4,1,96,1),(37055,29,0,173,0,1,0),(44908,19,0,968,0,1,0),(55963,19,0,11,0,8,0),(102647,19,0,11,0,8,0),(124419,24,1,55,0,1,0),(129600,19,1,976,0,488,0),(257640,24,1,55,0,1,0),(268673,24,1,55,0,1,0),(385522,19,1,256,0,8,0)],
  [(19097,19,0,11,0,8,0),(64951,59,0,96,0,1,1),(189171,19,1,167,0,1,0),(244039,14,1,4379,0,1,0),(244136,14,1,5017,0,173,0),(279877,9,1,274,0,274,0),(294356,4,0,139,0,1,0),(320233,14,1,5597,0,1,0),(398149,19,1,262,0,1,0)],
  [(46007,24,1,4495,0,1,0),(129453,49,0,1510,1,1510,1),(164508,59,0,2,1,48,1),(266202,9,0,278,0,1,0),(364465,44,1,5487,0,1,0),(380946,19,0,1576,0,1,0)],
  [(52240,24,1,55,0,1,0),(84336,19,0,664,0,1,0),(115064,24,1,31,0,1,0),(127362,29,1,7502,0,11,0),(193183,24,1,55,0,1,0),(278507,9,1,346,0,346,0),(319109,39,0,2222,0,1,0)],
  [(43041,14,0,489,0,1,0),(60223,24,1,55,0,1,0),(67061,59,0,2,1,48,1),(110996,19,1,1474,0,1,0),(246800,19,1,128,0,16,1),(266204,29,0,3,0,158,1),(346826,19,1,107,0,107,0)],
  [(3407,9,1,382,0,382,0),(44579,19,1,64,0,32,1),(61695,29,0,393,0,2,1),(155141,19,1,107,0,107,0),(236144,54,1,59,0,59,0),(265717,24,1,55,0,1,0),(266234,24,0,167,0,1,0),(329121,24,1,55,0,1,0),(394255,29,0,66,0,1,1)],
  [(29999,74,1,2945,0,1,1),(136553,54,1,131,0,131,0),(171413,14,1,173,0,173,0),(173900,19,0,968,0,1,0),(217746,19,1,11,0,1,0),(247328,24,1,4015,0,1,0),(382857,19,0,664,0,1,0)],
  [(75298,9,0,314,0,1,0),(102645,19,1,11,0,1,0),(136745,19,1,11,0,1,0),(151609,19,1,64,0,32,1),(276720,19,0,664,0,1,0),(295123,19,1,11,0,1,0),(350067,74,0,3477,0,1,0),(375510,19,1,163,0,1,0)],
  [(13540,24,0,695,0,1,0),(165896,9,1,382,0,382,0),(186829,19,1,2192,0,1096,1),(206199,19,1,11,0,1,0),(300522,29,1,37,0,1,0),(331102,14,0,489,0,1,0),(373629,24,1,103,0,1,0),(385260,24,1,55,0,1,0),(393227,19,0,664,0,1,0),(394261,24,0,695,0,1,0)],
  [(9666,19,1,64,0,32,1),(27466,19,0,664,0,1,0),(74564,19,0,398,0,1,0),(198986,19,1,11,0,1,0),(212132,64,1,16523,0,533,0),(323385,19,1,11,0,1,0),(324799,29,0,173,0,1,0)],
  [(58711,19,0,664,0,1,0),(106538,19,1,11,0,1,0),(244987,24,1,583,0,1,0),(353186,29,1,341,0,1,0),(354465,34,0,781,0,1,0)],
  [(27842,9,0,179,0,1,0),(40344,24,1,31,0,1,0),(148444,74,0,14725,0,1,0),(219968,24,0,671,0,1,0)],
  [(54274,59,1,381,0,3,0),(103972,24,1,4495,0,1,0),(124146,49,1,226,0,2,0),(149841,59,1,632,0,1,0),(233768,29,0,869,0,1,0),(382340,54,1,151,0,1,1)],
  [(100282,49,1,226,0,2,0),(145890,9,0,314,0,1,0),(226336,24,1,55,0,1,0),(345980,19,1,44,0,1,0),(350345,34,0,407,0,1,0)],
  [(63757,54,1,131,0,131,1),(70395,29,1,22,0,11,0),(190020,29,1,1199,0,1,0),(303128,9,1,274,0,274,0),(313286,19,1,128,0,16,1)],
  [(50218,24,1,1975,0,1,0),(86985,9,1,167,0,167,0),(116419,24,0,9455,0,1,0),(175712,59,0,96,0,1,1),(354187,19,0,664,0,1,0)],
  [(3579,44,0,963,0,1,1),(69765,19,1,44,0,1,0),(79917,24,0,167,0,1,0),(238218,59,1,93,0,93,0),(306342,9,1,794021,0,149,0)],
  [(122753,44,1,81,0,27,0),(214891,19,1,44,0,1,0),(310424,39,1,382,0,1,0),(373455,14,0,181,0,1,0),(397492,49,1,2375,0,2375,1)],
  [(12957,19,0,512,0,1,0),(122186,44,1,31,0,1,0),(134551,54,1,139,0,139,0),(151908,29,0,32943,0,1,0),(174689,49,0,1273,0,1,0),(297520,24,1,1375,0,1,0),(324987,24,1,55,0,1,0),(325015,24,0,695,0,1,0),(378862,4,0,191,0,1,0),(396234,24,0,671,0,1,0)],
  [(19487,24,1,55,0,1,0),(151242,4,0,151,0,1,0),(173032,19,0,512,0,1,0),(325845,19,0,968,0,1,0)],
  [(72374,29,1,79,0,1,0),(119029,24,1,55,0,1,0),(139640,9,1,346,0,346,0),(179480,19,1,1336,0,1,0),(191338,59,0,7152,0,1,1),(228727,19,1,5536,0,32,1),(261342,29,1,79,0,1,0),(265566,4,0,191,0,1,0),(309545,64,1,22919,0,1,0),(321129,19,1,44,0,1,0),(334944,29,1,222,0,111,0),(351995,19,1,44,0,1,0)],
  [(18470,19,0,6592,0,1,0),(40855,24,1,55,0,1,0),(216575,19,1,139,0,1,0),(271215,34,0,6697,0,1,0),(290030,19,1,128,0,16,1),(321677,34,0,1393,0,1,0)],
  [(17832,44,1,519,0,1,1),(22919,14,0,573,0,1,0),(91595,9,1,2869,0,1,0),(157722,19,1,64,0,16,0),(203526,19,1,1952,0,8,0),(225974,19,1,1952,0,8,0),(303449,19,0,11,0,8,0),(314361,19,0,11,0,8,0)],
  [(66463,19,1,2344,0,586,0),(360680,19,1,64,0,16,0)],
  [(1360,49,0,635,0,2,0),(28051,9,0,314,0,1,0),(58832,34,1,8393,0,763,0),(65869,24,1,199,0,1,0),(72871,19,1,32,0,32,0),(139915,19,0,968,0,1,0),(147214,4,0,167,0,1,0),(304266,19,1,737,0,1,1),(309995,19,0,512,0,1,0),(396958,29,1,22,0,11,0)],
  [(55363,19,1,1648,0,8,0),(73724,19,0,11,0,8,0),(113495,24,1,31,0,1,0),(134322,59,0,2416,0,3,0),(177805,4,0,139,0,1,0),(255377,19,1,32,0,32,0),(258104,29,1,73,0,73,0),(309688,24,1,55,0,1,0),(342356,59,0,3,0,32,1)],
  [(7068,34,0,763,0,121,0),(94796,49,1,415,0,415,1),(119405,24,1,2167,0,1,0),(129605,74,0,3,1,15,1),(252778,59,1,1984,0,1,0),(292244,9,0,179,0,1,0),(326543,19,0,11,0,8,0),(327644,24,1,775,0,1,0),(366879,9,1,6574,0,346,0),(380983,19,1,32,0,32,0)],
  [(52116,19,1,976,0,16,0),(161929,14,1,151,0,1,0),(237166,14,1,131,0,131,0),(264839,19,1,1096,0,1096,0),(274684,24,1,319,0,1,0),(341160,29,0,3,0,11,1)],
  [(18807,14,1,137,0,1,0),(123849,19,1,64,0,16,0),(166655,14,0,167,0,1,0),(180414,9,1,2831,0,149,0),(202053,9,1,5206,0,274,0),(216693,19,1,32,0,32,0),(243592,24,1,55,0,1,0),(253740,19,1,167,0,1,1),(284614,29,0,11,1,11,1),(314240,34,0,6391,0,1,0)],
  [(63730,74,0,1,1,15,1),(80113,24,1,55,0,1,0),(94498,9,0,179,0,1,0),(154447,59,1,96,0,1,0),(209927,9,1,2869,0,1,0),(296711,19,0,11,0,8,0),(312310,19,1,2768,0,2768,0)],
  [(9092,24,1,79,0,1,0),(79401,24,1,55,0,1,0),(92761,89,0,424974,0,1,0),(94115,19,1,32,0,32,0),(104556,59,0,1264,0,3,1),(173751,14,0,139,0,1,0),(263258,29,1,1441,0,1441,1),(282250,54,0,59,1,59,1),(326919,19,0,512,0,1,0),(330496,29,1,222,0,111,0),(339637,49,0,302,0,83,1),(392226,54,1,59,0,59,0)],
  [(3656,4,0,199,0,1,0),(62594,19,0,107,0,8,1),(68081,19,0,512,0,1,0),(74294,9,1,149,0,149,0),(188943,29,0,11,1,11,1),(253475,14,1,173,0,173,0),(360987,59,0,488,0,3,1)],
  [(31814,4,0,179,0,1,0),(190756,14,1,179,0,1,0),(313980,19,0,512,0,1,0),(335158,29,0,66,0,1,1),(364754,4,0,179,0,1,0),(389649,24,1,119647,0,1,0)],
  [(62728,39,0,83,0,73,0),(79986,29,1,79,0,1,0),(183988,19,0,67,1,134,1),(340963,19,1,44,0,1,0)],
  [(66889,4,0,163,0,1,0),(134934,4,0,151,0,1,0),(214972,19,1,5896,0,1,0),(279113,4,0,131,0,1,0)],
  [(91619,59,0,3,0,16,1),(125314,19,1,64,0,32,1),(132565,24,1,55,0,1,0),(245786,19,1,128,0,16,1),(389492,24,1,55,0,1,0)],
  [(7729,59,0,16,0,3,1),(62846,24,0,815,0,1,0),(68393,34,0,1529,0,1,0),(173451,9,1,346,0,346,0),(325633,24,1,583,0,1,0),(388999,4,0,163,0,1,0)],
  [(66981,59,0,1,1,32,1),(104788,59,1,8,0,8,0),(187377,19,0,968,0,1,0),(239196,24,1,103,0,1,0),(310792,19,1,97232,0,8,1),(320186,19,1,64,0,32,1)],
  [(60990,19,1,44,0,1,0),(113504,19,1,44,0,1,0),(165029,19,1,64,0,32,1),(198160,19,1,44,0,1,0),(335309,19,0,512,0,1,0)],
  [(114605,34,1,2461,0,23,0),(238423,19,1,488,0,488,0),(291541,19,0,11,0,8,0),(323684,49,0,685,0,1,0)],
  [(10649,19,1,64,0,16,0),(96809,19,1,64,0,16,0),(137014,29,1,186,0,186,0),(169850,29,0,111,0,1,1),(193369,19,0,968,0,1,0),(208613,19,1,32,0,32,0),(288976,29,0,579,0,1,0)],
  [(70159,29,0,11,1,11,1),(170275,14,0,447,0,1,0),(179279,29,0,4378,0,1,0),(181615,4,0,139,0,1,0),(197855,24,1,55,0,1,0),(272245,19,0,968,0,1,0)],
  [(116850,84,1,6407,0,149,0),(234574,74,0,1,1,15,1),(320156,19,1,32,0,32,0),(351118,19,0,11,0,8,0)],
  [(60499,19,1,64,0,16,0),(142608,14,1,471,0,471,0),(174492,24,1,103,0,1,0),(211619,9,1,1189894,0,346,0),(225544,19,0,664,0,1,0),(310845,19,0,2384,0,1,1)],
  [(138016,44,1,107,0,1,0),(139215,19,0,151,0,1,0),(163866,19,1,4384,0,8,0),(220865,24,1,55,0,1,0),(283892,19,0,11,0,8,0),(356721,4,0,151,0,1,0),(359218,19,1,32,0,32,0),(360957,34,1,3703,0,161,0),(371946,19,1,32,0,32,0),(399347,54,1,39589,0,1,0)],
  [(18107,29,1,22,0,11,0),(83477,24,1,55,0,1,0),(124777,19,1,131,0,1,0),(160491,29,1,22,0,11,0),(220966,4,0,139,0,1,0),(381485,34,0,1099,0,23,0)],
  [(56466,24,1,895,0,1,0),(71217,39,0,73,0,44,0),(131352,19,1,64,0,16,0),(155174,19,1,1648,0,8,0),(166191,39,0,1793,0,1,0),(205106,29,0,1,0,111,1),(215403,14,1,151,0,1,0),(256102,34,0,23,0,11,0),(276592,19,1,128,0,8,0)],
  [(38835,59,1,852,0,213,0),(103332,24,1,55,0,1,0),(121048,34,0,407,0,1,0),(135592,14,0,167,0,1,0),(182913,19,1,1888,0,32,0),(230184,9,1,274,0,274,0),(309962,29,0,1,0,111,1),(337154,34,0,6391,0,1,0),(360926,34,0,8533,0,1,0)],
  [(2354,59,1,128,0,128,0),(138621,29,1,139,0,1,1),(282957,14,0,573,0,1,0),(394137,74,0,5,0,31,1)],
  [(16756,24,1,31829095,0,1,0),(133125,54,0,737,0,1,1),(181261,54,0,149,0,121,0),(234875,29,0,579,0,1,0),(262641,59,1,2568,0,1,0),(274430,19,1,64,0,32,0),(398045,29,0,3,0,11,1)],
  [(32195,14,1,193,0,1,0),(145730,19,1,64,0,32,0),(234209,34,0,23,0,11,0),(369059,19,0,664,0,1,0),(391096,9,0,386,0,1,0)],
  [(11203,24,1,55,0,1,0),(82183,19,0,11,0,8,0),(90934,29,0,66,0,1,1),(135278,34,0,23,0,11,0),(156412,54,1,59,0,59,0),(189648,29,0,66,0,1,1),(284957,19,0,11,0,8,0),(314469,19,1,128,0,16,0)],
  [(33985,9,1,382,0,382,0),(68612,19,0,11,0,8,0),(115405,49,0,685,0,1,0),(202129,29,1,978,0,1,0),(285289,74,0,3,1,15,1)],
  [(55578,34,0,23,0,11,0),(156009,44,1,4077,0,27,0),(162071,19,0,11,0,8,0),(196672,4,0,139,0,1,0)],
  [(142339,19,0,11,0,8,0),(184522,34,0,23,0,11,0),(236665,59,0,8,0,1,1),(244081,24,1,55,0,1,0),(257020,9,1,382,0,382,0),(276417,34,1,1301363,0,23,0),(330737,19,1,1648,0,16,0)],
  [(47313,29,1,537,0,537,0),(74017,29,1,22,0,1,0),(140784,24,1,55,0,1,0),(141221,19,1,11,0,1,0),(161033,29,0,1,0,111,1),(270276,9,1,346,0,346,0),(282703,19,0,151,0,1,0),(381935,19,0,512,0,1,0)],
  [(205587,14,1,5597,0,1,0),(311071,24,1,55,0,1,0),(388192,24,1,55,0,1,0),(400454,19,0,512,0,1,0)],
  [(100420,74,0,95,0,3,1),(163416,34,0,23,0,11,0),(171275,24,1,319,0,1,0),(190334,34,0,713,0,1,0),(306032,4,0,131,0,1,0),(350198,19,1,11,0,1,0),(396151,29,0,3,0,11,1)],
  [(112584,24,1,55,0,1,0),(195703,24,1,79,0,1,0),(223803,34,0,713,0,1,0),(224133,34,0,8533,0,1,0),(230383,4,0,151,0,1,0),(263202,14,0,167,0,1,0),(281914,34,1,1679,0,23,0),(340040,24,1,31,0,1,0)],
  [(24895,9,0,314,0,1,0),(24997,29,0,66,0,1,1),(27513,4,0,139,0,1,0),(146773,29,0,327,0,1,1),(177339,34,0,23,0,11,0),(179781,9,1,149,0,149,0),(190063,19,1,128,0,16,1),(194991,14,0,118803,0,1,0),(211363,29,0,173,0,1,0),(230702,19,1,11,0,1,0),(341327,19,1,128,0,16,1),(361924,24,1,4015,0,1,0)],
  [(22289,34,1,9499,0,23,0),(99377,34,1,3703,0,161,0),(106450,19,1,64,0,32,1),(184560,19,1,11,0,1,0),(236468,29,1,79,0,1,0),(243160,24,1,55,0,1,0),(277827,4,0,199,0,1,0),(317550,19,1,11,0,1,0),(334823,24,1,1375,0,1,0)],
  [(39067,24,1,199,0,1,0),(88514,24,1,14575,0,1,0),(231707,4,0,199,0,1,0),(306567,24,0,1199,0,1,0),(312301,19,1,64,0,32,1),(335220,24,1,535,0,1,0),(343678,19,0,968,0,1,0)],
  [(17067,24,1,3775,0,1,0),(65240,24,1,55,0,1,0),(98039,19,1,11,0,1,0),(135911,34,1,3703,0,161,0),(171437,14,0,489,0,1,0),(272905,14,1,151,0,1,0),(289852,4,0,167,0,1,0),(335689,29,1,22,0,11,0)],
  [(11017,34,1,9499,0,23,0),(131555,49,0,1,0,41,1),(270157,24,0,671,0,1,0),(322784,9,0,197,0,1,0),(342951,34,1,9499,0,23,0),(355872,29,0,11,1,11,1),(396851,9,0,179,0,1,0)],
  [(13750,4,0,163,0,1,0),(30500,4,0,191,0,1,0),(120544,19,1,788,0,1,0),(169392,19,1,244,0,244,0),(178838,64,0,247,0,73,0),(324795,64,0,1,0,247,1),(383851,34,0,23,0,11,0),(397529,74,0,1,1,15,1)],
  [(9268,74,0,15,1,75,1),(138537,29,0,6,1,894,1),(247209,54,0,67,1,67,1),(306312,64,0,247,0,1,1),(348184,64,1,3211,0,1,0),(393883,64,1,10621,0,559,0),(396265,44,0,3,0,149,1)],
  [(45741,24,0,9455,0,1,0),(78913,64,0,1,1,19,1),(222815,74,1,125,0,25,0),(266694,29,0,34383,0,11,0),(313251,19,1,44,0,11,0),(353943,69,0,1253,0,1,1),(361662,4,0,191,0,1,0)],
  [(91340,19,1,244,0,244,0),(163849,19,0,236,1,42716,1),(229103,19,0,236,0,11,0),(272614,29,1,242,0,1,0),(294375,14,0,139,0,1,0),(307555,14,1,471,0,471,0),(364591,49,0,685,0,1,0)],
  [(35967,4,0,191,0,1,0),(82184,9,1,131,0,131,0),(206412,29,1,341,0,1,0),(257786,14,1,131,0,131,0),(265279,19,1,548,0,548,0),(312815,29,1,22,0,1,0),(365544,19,0,4,1,388,1),(391784,29,1,22,0,1,0),(396833,29,1,1298,0,1,0)],
  [(26128,49,0,5,0,107,1),(257275,34,0,713,0,1,0),(304114,19,0,151,0,1,0),(324398,9,0,278,0,1,0)],
  [(27866,44,0,1,0,963,1),(48524,19,1,244,0,244,0),(87679,14,1,193,0,1,0),(161501,19,0,4,0,139,1),(194998,49,0,1910,0,1,0),(202016,9,1,149,0,149,0),(223233,19,1,332,0,1,0)],
  [(114441,29,1,166,0,1,0),(158311,44,1,519,0,1,1),(172702,34,0,8533,0,1,0),(215616,54,0,1,0,197,1)],
  [(4067,29,1,2662,0,1,0),(37455,19,1,262,0,1,0),(49574,59,0,3,1,444,1),(103302,64,0,13,0,43,1),(150812,19,0,8492,0,1,0),(243466,54,0,67,1,67,1),(307165,64,0,54223,0,1,1),(309432,54,0,9071,0,1,0)],
  [(167206,69,0,1057,0,2,1),(271221,49,0,202,0,1,1),(350839,9,1,526,0,526,0),(367480,34,0,23,0,11,0)],
  [(44681,34,0,23,0,11,0),(110989,34,0,23,0,11,0),(169316,39,0,584,0,1,0),(207449,34,0,713,0,1,0),(212739,9,0,314,0,1,0),(266574,64,1,403,0,1,0),(358203,34,0,23,0,11,0)]
]
private def certChunk5 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(86836,39,0,584,0,1,0),(89108,29,1,158,0,2,0),(132065,64,1,43,0,1,0),(160970,59,0,471,0,1,0),(171212,34,1,163,0,1,0),(244186,29,0,222,1,222,1),(307414,34,0,181,0,23,0),(357617,9,0,386,0,1,0),(366295,74,0,1,1,5,1)],
  [(640,29,1,139,0,1,1),(242266,14,0,181,0,1,0),(274779,19,1,737,0,1,0)],
  [(8539,64,1,139,0,1,0),(78327,14,0,573,0,1,0),(107642,24,0,2255,0,1,0),(121431,34,0,23,0,11,0),(182673,14,0,181,0,1,0),(196401,24,0,4895,0,1,0),(216795,24,0,671,0,1,0),(370659,29,0,1,0,362,1)],
  [(93425,29,0,66,0,1,1),(97080,29,1,222,0,1,0),(116187,29,1,139,0,1,1),(156184,19,1,278,0,139,0),(284509,34,0,23,0,11,0)],
  [(29880,24,0,2255,0,1,0),(126301,34,0,23,0,11,0),(203390,9,0,314,0,1,0),(209011,74,0,95,0,3,1),(393606,54,0,197,0,1,1)],
  [(185397,14,1,471,0,471,0),(213674,19,1,83,0,83,0),(237099,39,0,1793,0,1,0),(247426,34,1,1679,0,23,0),(340405,14,1,137,0,1,0),(342190,34,0,23,0,11,0)],
  [(34014,9,0,314,0,1,0),(58152,19,1,83,0,83,0),(130635,14,0,447,0,1,0),(234387,19,1,14338,0,107,0),(382489,9,1,29866,0,274,0)],
  [(46183,14,1,179,0,1,0),(110489,74,0,14703207,0,1,0),(123365,74,0,2071,0,1,0),(134087,34,0,23,0,11,0),(240457,34,0,19481,0,1,0),(319209,24,0,2759,0,1,0)],
  [(36674,29,1,139,0,1,1),(148027,34,0,23,0,11,0),(184791,9,0,197,0,1,0),(219095,29,0,869,0,1,0),(362035,19,1,107,0,107,0)],
  [(83112,14,0,139,0,1,0),(119464,29,1,22,0,1,0),(157648,29,0,1,0,111,1),(303937,24,0,10823,0,1,0),(319956,4,0,131,0,1,0),(377510,34,0,713,0,1,0),(391808,74,1,475,0,1,0)],
  [(14853,74,1,57,0,3,0),(31397,54,1,121,0,121,0),(213955,34,0,713,0,1,0),(299676,74,0,3,0,95,1)],
  [(8443,59,1,444,0,1,0),(35598,29,0,3,0,11,1),(165877,34,0,79,0,23,0),(210856,74,1,57,0,3,0),(214101,74,1,475,0,95,1),(218734,19,1,334,0,1,0),(255261,14,0,139,0,1,0),(320019,19,1,11,0,1,0),(379167,44,0,131,0,1,0),(396041,49,0,5,0,107,1)],
  [(731,74,1,615,0,1,0),(15196,29,0,166,0,1,1),(45995,34,0,11627,0,1,0),(136988,4,0,179,0,1,0),(153701,24,0,6215,0,1,0),(245623,34,0,23,0,11,0),(253900,39,0,1208,0,1,0),(264457,19,1,44,0,1,0),(336535,14,1,173,0,173,0),(346633,29,1,22,0,11,0)],
  [(5515,4,0,131,0,1,0),(23494,24,0,167,0,1,0),(82575,29,1,22,0,1,0),(88046,69,0,7,0,101,1),(167410,34,0,917,0,1,0),(193029,34,0,45287,0,1,0),(221817,49,0,7790,0,1,0),(248780,4,0,139,0,1,0),(294201,24,0,167,0,1,0),(343753,9,0,197,0,1,0)],
  [(33481,29,0,222,1,222,1),(82081,74,0,3,0,181,1),(188230,19,1,44,0,1,0),(203212,4,0,131,0,1,0),(358553,14,0,167,0,1,0),(364530,34,0,79,0,23,0)],
  [(110473,4,0,131,0,1,0),(125756,29,0,173,0,1,0),(220791,34,0,7139,0,1,0),(228250,49,1,158,0,1,0),(280237,19,1,44,0,1,0),(390082,19,0,524,0,1,1)],
  [(27198,19,1,44,0,1,0),(36645,29,1,394,0,1,0),(62049,54,1,131,0,131,1),(112581,9,1,131,0,131,0),(129281,34,0,8533,0,1,0),(154625,19,0,524,0,1,1),(248902,34,0,8533,0,1,0),(339967,4,0,163,0,1,0),(345077,9,1,274,0,274,0)],
  [(42879,14,0,447,0,1,0),(117181,19,1,44,0,1,0),(117796,34,1,3703,0,161,0),(193494,24,0,695,0,1,0),(244979,19,1,44,0,1,0),(250279,34,0,713,0,1,0),(290365,19,1,44,0,1,0),(338171,19,1,44,0,1,0)],
  [(67630,74,0,25,0,183,1),(152882,24,0,695,0,1,0),(160536,54,0,59,1,59,1),(164674,9,1,382,0,382,0),(165491,49,0,7790,0,1,0),(216381,34,0,713,0,1,0),(288332,14,1,131,0,131,0),(358874,19,1,31622,0,1,0),(374332,39,0,2222,0,1,0)],
  [(103286,24,0,4895,0,1,0),(268743,34,0,23,0,11,0),(324975,29,0,579,0,1,0),(354720,19,1,428,0,107,0),(365276,19,0,334,0,1,1)],
  [(9186,19,0,151,0,1,0),(15484,29,1,1199,0,1,0),(336039,9,1,6574,0,346,0)],
  [(34848,29,0,249,0,2,1),(43277,14,0,489,0,1,0),(79538,19,0,4,0,11,1),(159353,69,0,287,0,1,1),(191725,34,0,23,0,11,0),(209547,19,0,4,0,11,1),(216222,34,0,23,0,11,0),(267672,44,0,3,1,981,1)],
  [(26104,9,0,386,0,1,0),(119037,34,0,85169,0,1,0),(179062,64,1,15347,0,1,1),(221245,59,1,556,0,278,0),(231783,24,0,815,0,1,0)],
  [(15163,44,0,109251,0,1,0),(45458,19,0,4,0,11,1),(179998,49,1,163,0,163,0),(200217,19,0,4,0,11,1),(217622,9,1,2831,0,149,0),(244806,14,1,179,0,1,0),(270384,34,0,23,0,11,0),(271572,9,1,380038,0,274,0),(275023,29,0,111,0,1,1),(309703,14,1,131,0,131,0),(387366,9,1,6574,0,346,0)],
  [(13388,29,0,3,0,158,1),(82435,29,0,489,0,2,1),(122573,19,0,4,0,11,1),(180604,29,0,11,1,11,1),(300595,34,0,23,0,11,0),(315170,34,0,23,0,11,0),(335137,19,0,4,0,11,1),(390939,34,0,8533,0,1,0),(399959,29,0,489,0,2,1)],
  [(17595,24,0,815,0,1,0),(78343,19,1,716,0,716,0),(114703,59,0,2,0,109,1),(170647,14,0,489,0,1,0),(174796,24,0,2255,0,1,0)],
  [(5020,9,0,386,0,1,0),(72055,74,0,1,1,235,1),(147316,19,0,332,0,1,1),(180910,34,0,23,0,11,0),(186209,29,1,1837,0,11,1),(236724,34,0,23,0,11,0),(272680,34,1,978397,0,23,0)],
  [(32446,34,0,781,0,1,0),(86844,89,0,27,0,1,1),(116632,49,0,1,0,41,1),(164370,54,1,121,0,121,0),(177141,34,0,713,0,1,0),(229765,49,1,158,0,1,0),(338606,29,1,197,0,1,0),(384250,14,0,489,0,1,0),(393312,34,0,19481,0,1,0)],
  [(125568,29,1,222,0,1,0),(127955,24,0,671,0,1,0),(165094,24,0,1271,0,1,0),(165924,89,1,381,0,127,0),(169274,29,0,66,0,1,1),(173696,4,0,163,0,1,0),(221073,29,0,66,0,1,1),(317108,29,0,327,0,1,1),(378731,74,0,1,1,5,1)],
  [(13580,69,0,218,0,1,1),(23420,19,0,398,0,1,0),(71392,74,0,1,1,15,1),(88721,34,1,9499,0,23,0),(129586,34,0,3841,0,1,0),(209455,19,1,716,0,1,0),(211598,9,0,251,0,1,0),(220402,49,1,134,0,67,0),(236084,29,1,166,0,1,0),(262810,9,1,151,0,1,0),(263797,64,1,11323,0,169,1),(288919,14,1,471,0,471,0),(369537,34,0,713,0,1,0),(389574,14,1,131,0,131,0)],
  [(19202,74,0,15,1,75,1),(58290,64,1,94643,0,1,1),(150696,69,1,1169,0,1169,0),(168197,19,0,388,0,1,1),(191954,9,1,149,0,149,0),(198444,34,0,23,0,11,0),(301970,34,0,113,0,23,0),(306728,34,0,23,0,11,0),(314792,34,1,1679,0,23,0),(323341,14,1,179,0,1,0)],
  [(129108,9,1,151,0,1,0),(162053,69,0,287,0,1,1),(170354,49,1,44522,0,2,0),(276684,44,0,2727,0,1,0),(311461,19,0,35263,0,1,0)],
  [(36766,74,1,155,0,31,0),(41415,29,1,22,0,1,0),(83325,9,0,278,0,1,0),(107547,14,1,193,0,1,0),(140353,29,0,597,0,2,1),(179645,9,0,314,0,1,0)],
  [(27950,19,0,2,0,157,1),(50262,14,0,447,0,1,0),(83501,19,1,412,0,1,0),(126773,34,0,781,0,1,0),(182886,4,0,131,0,1,0),(229727,64,0,559,0,1,1),(302951,54,0,179,0,1,1),(385000,34,0,713,0,1,0)],
  [(12777,14,0,181,0,1,0),(85314,29,0,3,0,11,1),(211220,14,0,139,0,1,0),(220424,79,0,473,0,1,0),(220564,34,1,9499,0,23,0),(228314,19,0,388,0,1,1),(271262,34,1,20447,0,23,0),(380155,84,0,1241,0,19,0),(388315,34,0,181,0,23,0)],
  [(219516,44,0,8667,0,1,0),(266772,64,0,12311,0,1,1),(266977,4,0,163,0,1,0)],
  [(78408,29,0,62,1,62,1),(106400,19,1,44,0,1,0),(147002,29,0,597,0,2,1),(234955,29,0,489,1,489,1),(242212,29,1,341,0,1,0),(281927,19,1,44,0,1,0),(364537,19,1,44,0,1,0)],
  [(1076,19,0,334,0,1,1),(67651,74,0,3,1,15,1),(242607,39,0,584,0,1,0),(298268,19,1,44,0,1,0),(344357,34,0,917,0,1,0)],
  [(110859,29,0,3,0,11,1),(158159,29,0,3,0,11,1),(185059,19,1,44,0,1,0),(209807,24,0,191,0,1,0),(274037,34,1,3869,0,1,0),(305706,19,0,67,1,134,1),(308922,19,0,67,1,134,1),(311350,19,1,44,0,1,0),(314307,19,1,386,0,1,0),(342211,29,0,111,0,1,1),(342414,19,1,44,0,1,0),(350190,54,0,1,0,71,1)],
  [(52315,19,0,67,1,134,1),(56861,49,0,7790,0,1,0),(162546,34,1,3157,0,287,0),(242309,4,0,163,0,1,0),(264024,4,0,139,0,1,0),(307133,64,0,43,0,37,1),(314164,89,1,94,0,1,0)],
  [(10328,29,0,66,0,1,1),(147932,19,1,44,0,1,0),(396685,44,1,519,0,1,0)],
  [(111429,69,0,7,0,41,1),(193464,19,1,44,0,1,0),(349509,74,0,15,0,191,1)],
  [(11915,39,0,1208,0,1,0),(106665,69,0,1,1,94,1),(138894,59,0,394,1,788,1),(292456,19,1,44,0,1,0),(310584,19,1,44,0,1,0)],
  [(1250,29,1,242,0,1,0),(6337,19,1,44,0,1,0),(84086,39,0,3938,0,1,0),(141244,49,0,1273,0,1,0),(275805,29,1,358,0,1,0),(303753,69,0,707,0,1,1),(312583,19,1,428,0,107,0)],
  [(94209,69,0,7,0,41,1),(210200,29,0,10758,0,1,0),(335945,14,1,151,0,1,0),(370409,19,0,332,0,1,1),(373729,9,1,5206,0,274,0),(374071,54,1,59,0,59,0),(400339,34,0,917,0,1,0)],
  [(39711,9,1,2869,0,1,0),(45104,74,0,1,1,15,1),(103321,29,1,22,0,1,0),(141794,29,0,62,1,62,1),(169195,59,0,796,0,1,1),(191478,79,1,35752,0,164,0),(199399,49,0,1,0,139,1),(349064,44,1,31,0,1,0)],
  [(5983,29,1,274,0,2,0),(95489,14,0,489,0,1,0),(166340,19,0,103,0,11,0),(171873,19,0,236,0,11,0),(261199,29,1,197,0,1,1),(308144,4,0,191,0,1,0),(377662,14,1,502077,0,597,0),(379941,49,0,1510,1,1510,1)],
  [(22348,14,0,181,0,1,0),(98989,89,1,43566,0,53,1),(127327,64,1,1591,0,37,1),(248668,19,1,131,0,1,0),(331156,19,0,4,0,11,1)],
  [(7970,19,0,4,0,11,1),(61532,74,0,123,0,1,1),(124790,19,0,4,0,11,1),(136415,44,0,243,0,1,1),(189273,4,0,167,0,1,0),(211759,9,0,278,0,1,0),(227371,14,1,471,0,471,0),(291193,19,1,131,0,1,0)],
  [(44195,39,0,584,0,1,0),(52809,19,0,4,0,11,1),(159664,39,1,5764,0,1,0),(185270,89,0,3,0,67,1),(213056,29,1,139,0,1,1),(220122,29,0,219,0,2,1),(269658,29,0,66,0,1,1),(271698,19,0,4,0,11,1),(286526,14,1,173,0,173,0)],
  [(91384,19,0,412,0,107,1),(135579,49,0,334,1,334,1),(214097,4,0,163,0,1,0),(263545,9,1,3173,0,167,0),(264076,14,0,447,0,1,0),(285262,49,0,46990,0,1,0),(332103,64,0,533,0,43,0),(390999,9,1,2869,0,1,0),(396840,64,0,1,1,1027,1)],
  [(12275,44,1,1251,0,1,0),(16991,89,0,657,1,1314,1),(78248,49,0,1,0,139,1),(122011,39,0,3392,0,1,0),(122631,9,0,197,0,1,0),(168313,64,0,13,1,559,1),(225725,79,0,113,0,1,1),(250816,19,0,4,0,163,1),(388085,69,1,2198,0,2198,0)],
  [(27575,29,1,22,0,11,0),(56194,14,1,193,0,1,0),(114414,29,0,218,1,218,1),(128043,39,0,1208,0,1,0),(134896,19,1,246158,0,1,0),(202480,19,0,236,0,1,1),(248361,59,0,411,0,2,0),(295618,74,0,5,0,53,1),(351830,79,1,22,0,1,0),(361781,39,0,25856,0,1,0),(388584,29,0,579,0,1,0)],
  [(39183,19,1,716,0,1,0),(94545,29,0,62,1,62,1),(207591,24,0,167,0,1,0),(265576,19,0,122,0,1,1),(318387,74,1,266505,0,109,0)],
  [(44647,44,0,1,1,327,1),(59989,49,0,202,0,1,1),(62739,14,1,5017,0,173,0),(116068,59,1,706521,0,3,1),(133153,64,0,559,0,1,1),(144677,19,0,236,0,1,1),(235665,19,0,4,0,181,1),(283675,29,1,906,0,302,0)],
  [(8159,24,0,239,0,1,0),(98286,14,0,167,0,1,0),(122687,29,0,3,0,11,1),(217171,74,0,517,0,1,0),(331896,14,0,181,0,1,0)],
  [(33284,29,0,11,1,11,1),(39125,29,0,11,1,11,1),(150610,14,0,573,0,1,0),(159267,29,0,11,1,11,1),(165884,29,1,249,0,1,0),(260731,29,0,11,1,649,1),(298604,29,0,11,1,11,1),(300947,29,0,11,1,11,1),(356560,44,0,1,0,963,1)],
  [(14899,14,1,193,0,1,0),(230836,19,1,716,0,1,0),(243530,29,0,66,0,1,1)],
  [(15584,49,1,415,0,415,1),(77646,59,0,262,0,1,1),(190144,9,1,167,0,167,0),(228895,19,0,274,0,1,1),(295523,19,0,1,0,107,1),(329432,14,0,447,0,1,0)],
  [(30096,49,1,158,0,1,0),(37907,44,0,131,0,1,0),(167782,69,0,1,1,94,1),(213734,74,0,15,1,75,1),(234700,24,0,695,0,1,0),(258691,19,0,236,0,1,1),(260876,34,0,917,0,1,0),(342200,59,0,556,0,1,1),(346930,34,1,23653,0,217,0),(396810,19,0,236,0,1,1)],
  [(26092,19,1,167,0,1,1),(47355,44,1,3599,0,1,0),(48743,4,0,131,0,1,0),(49094,19,1,44,0,11,0),(59085,14,1,131,0,131,0),(62487,14,0,139,0,1,0),(83912,49,1,226,0,2,0),(98977,24,0,60455,0,1,0),(174571,19,1,44,0,11,0),(184188,64,0,1,0,247,1),(199005,24,0,4895,0,1,0),(218979,59,0,4247,0,1,0)],
  [(205004,19,1,484,0,1,0),(206523,4,0,167,0,1,0),(278784,19,1,244,0,244,0),(286062,19,1,332,0,1,0),(338798,64,0,1,0,247,1),(363050,49,1,134,0,67,0),(365602,29,1,362,0,362,0)],
  [(17683,29,0,942,0,1,1),(19680,44,1,31,0,1,0),(100554,9,1,274,0,274,0),(168247,64,0,1,1,19,1),(192303,29,0,2,0,199,1),(201335,64,0,31,1,589,1),(287730,19,1,44,0,11,0)],
  [(36547,34,0,37,0,31,0),(39326,4,0,151,0,1,0),(55150,29,0,111,0,1,1),(120741,14,1,193,0,1,0),(159501,19,1,652,0,163,0),(167492,19,1,44,0,11,0),(221123,19,1,788,0,1,0),(232723,39,0,584,0,1,0),(239567,64,1,15067,0,1,0),(254865,19,1,44,0,11,0),(295201,24,0,815,0,1,0),(320819,19,0,596,0,1,1),(327996,34,1,21497,0,37,0),(377804,29,1,186,0,186,0)],
  [(16446,29,1,278,0,1,0),(106791,29,0,173,0,1,0),(244563,19,0,1177,0,1,0),(282285,44,0,1,0,963,1),(322243,44,0,243,0,1,1)],
  [(15970,19,0,4,0,139,1),(53175,4,0,163,0,1,0),(154497,4,0,151,0,1,0),(195713,34,0,407,0,1,0),(277346,19,1,44,0,11,0)],
  [(51584,39,0,2768,0,1,0),(82402,9,1,346,0,346,0),(174973,19,0,398,0,1,0),(189998,19,1,44,0,11,0),(265453,64,0,247,0,73,0),(279495,34,1,21497,0,37,0),(345959,64,0,349999,0,1,1)],
  [(30556,9,1,151,0,1,0),(68670,9,1,12191,0,167,0),(109977,14,0,489,0,1,0),(114100,64,1,19,0,1,0),(133933,4,0,163,0,1,0),(175289,9,1,149,0,149,0),(206963,19,1,737,0,1,1),(259615,49,0,1,0,41,1),(263141,34,0,11474659,0,1,0),(296097,69,0,137,0,1,0),(348292,64,1,19,0,1,0)],
  [(172092,24,0,167,0,1,0),(359053,59,1,393,0,393,0)],
  [(177275,9,0,278,0,1,0),(249152,29,1,22,0,1,0),(338227,44,0,12231,0,1,0),(361346,19,0,3058,0,1,0),(397557,29,0,62,1,62,1)],
  [(38802,54,1,151,0,1,1),(97110,39,1,26569,0,163,0),(187324,49,0,1910,0,1,0),(193652,69,0,362,0,1,1),(239772,29,0,222,1,222,1),(277302,79,0,1,1,904,1),(301155,29,1,121,0,11,0),(355347,29,0,2,0,199,1),(371890,19,0,103,0,11,0),(372176,19,1,737,0,1,0)],
  [(39681,54,1,139,0,139,0),(100203,4,0,151,0,1,0),(124249,29,0,579,0,1,0),(130105,49,1,2075,0,83,1),(184027,29,0,111,0,1,1),(218202,49,0,1,0,41,1),(227263,29,0,158,1,158,1),(229685,29,0,111,0,1,1)],
  [(60840,49,0,334,1,334,1),(108260,9,0,179,0,1,0),(143250,79,1,688,0,1,0),(214465,14,0,139,0,1,0),(321517,49,1,415,0,415,1),(341736,44,0,327,0,1,1)],
  [(42259,29,0,66,0,1,1),(133400,69,0,1582,1,1582,1),(144053,29,0,173,0,1,0),(170156,24,0,191,0,1,0),(240814,29,0,579,0,1,0),(241901,34,1,4543,0,11,0),(297421,19,1,262,0,1,0),(328553,39,0,584,0,1,0),(342122,34,1,583,0,53,0)],
  [(68775,9,0,179,0,1,0),(130958,29,1,978,0,1,0),(140918,69,0,74,1,74,1),(190523,34,1,8393,0,763,0),(244591,49,1,134,0,67,0),(268664,29,1,242,0,11,1),(285692,29,1,4202,0,2,1),(304200,64,0,13,0,67,1),(308880,74,0,1,1,2595,1),(368715,54,1,59,0,59,0),(379680,9,0,1502,0,1,0)],
  [(6512,24,0,2255,0,1,0),(249549,39,0,1208,0,1,0),(351296,24,0,6215,0,1,0)],
  [(204852,69,1,262,0,1,1),(243776,19,1,107,0,107,0),(294227,54,0,103,1,103,1),(317478,14,0,181,0,1,0),(340691,14,0,489,0,1,0)],
  [(7952,29,1,22,0,1,0),(90271,14,0,573,0,1,0),(130309,4,0,151,0,1,0),(145422,74,0,3,1,57,1),(169319,14,1,137,0,1,0),(169856,64,0,1,1,403,1),(200807,64,1,43,0,1,0)],
  [(115124,54,1,121,0,121,0),(248902,29,1,121,0,11,0),(251292,44,1,909,0,303,0),(382357,49,0,1,0,41,1)],
  [(6619,29,0,3,0,11,1),(121738,74,1,475,0,95,1),(128439,69,1,5254,0,5254,0),(161152,19,1,11,0,1,0),(164043,14,0,573,0,1,0),(290953,29,0,111,0,1,1),(334600,19,1,11,0,1,0),(353651,54,0,913,0,59,0),(378785,19,1,83,0,83,0),(396662,19,1,11,0,1,0)],
  [(14173,49,1,226,0,2,0),(27824,14,1,173,0,173,0),(62510,49,0,1,0,41,1),(209563,29,0,869,0,1,0),(223141,14,1,173,0,173,0),(296647,24,0,1727,0,1,0),(313587,14,1,131,0,131,0)],
  [(26625,29,0,66,0,1,1),(39191,49,0,202,0,1,1),(44786,29,0,66,0,1,1),(67263,14,1,137,0,1,0),(214480,49,0,17015,0,2,1),(251030,19,1,11,0,1,0),(315573,19,1,83,0,83,0),(319577,29,0,66,0,1,1),(378754,24,0,1199,0,1,0)],
  [(11177,29,1,166,0,1,0),(34974,44,1,6313,0,59,0),(115824,74,1,8949,0,3,1),(238106,49,1,134,0,67,0),(255015,19,0,1177,0,1,0),(339116,9,0,197,0,1,0)],
  [(10208,74,1,285,0,19,0),(22162,74,0,3,0,95,1),(51483,14,1,131,0,131,0),(72424,44,0,183,0,1,1),(249015,54,0,7379,0,1,1),(350497,74,1,285,0,19,0)],
  [(18377,14,0,167,0,1,0),(137034,14,0,489,0,1,0),(185167,19,1,2116,0,1058,0),(374032,19,1,9476,0,92,0),(379526,29,1,22,0,1,0)],
  [(60879,29,0,2,0,199,1),(98554,9,1,382,0,382,0),(161262,19,0,2116,0,107,0),(222183,49,0,685,0,1,0),(273827,19,0,46,0,11,0)],
  [(119352,19,1,366068,0,92,0),(168082,19,0,3818,0,1,0),(348026,9,1,167,0,167,0)],
  [(69707,59,1,13764,0,93,1),(166511,39,0,2768,0,1,0),(228975,19,1,12604,0,6302,0),(379830,4,0,191,0,1,0)],
  [(32617,14,0,139,0,1,0),(60136,29,0,66,0,1,1),(238780,74,0,5,1,25,1),(258474,29,1,186,0,62,0),(290993,29,0,66,0,1,1)],
  [(72078,34,1,1829,0,1,0),(105198,29,1,197,0,1,1),(171374,29,0,471,0,2,1),(181788,44,0,131,0,1,0),(310626,4,0,167,0,1,0),(340683,19,1,2116,0,1058,0),(371260,79,0,473,0,1,0)]
]
private def certChunk6 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(9451,29,0,579,0,1,0),(25420,19,0,46,0,11,0),(34449,4,0,199,0,1,0),(198373,19,1,3454,0,1,0),(273110,69,0,7,1,658,1),(314215,74,0,3,1,597,1),(326430,89,1,206,0,1,0),(332191,44,1,579,0,1,0)],
  [(123145,44,0,61,0,27,0),(129172,44,1,81,0,27,0),(155459,14,1,137,0,1,0),(335672,29,0,1826,0,1,0),(342822,29,1,22,0,11,0),(348988,14,0,573,0,1,0),(368309,29,1,242,0,1,0)],
  [(43150,59,1,978,0,163,0),(66646,79,0,1,1,29,1),(165141,19,1,11,0,1,0),(217610,54,0,121,1,121,1),(247617,44,1,183,0,61,0),(335358,64,0,13,1,559,1),(354242,19,1,11,0,1,0),(359567,29,1,822,0,1,0)],
  [(12775,69,1,82,0,1,0),(113898,14,1,151,0,1,0),(161910,29,1,22,0,1,0),(267901,64,0,191,0,1,0)],
  [(281129,9,1,151,0,1,0),(383340,19,1,11,0,1,0)],
  [(25926,19,1,9476,0,92,1),(50538,19,1,11,0,1,0),(170551,54,0,59,1,59,1),(170917,19,0,3818,0,1,0),(193244,19,0,3818,0,1,0),(344436,19,1,11,0,1,0),(384596,4,0,383,0,1,0)],
  [(213594,49,0,11122,0,1,0),(273027,29,0,579,0,1,0),(351022,4,0,151,0,1,0)],
  [(24816,29,1,249,0,83,0),(75860,19,0,151,0,1,0),(123092,29,1,186,0,62,0),(203878,29,1,186,0,62,0),(277754,9,1,131,0,131,0),(352605,74,0,2071,0,1,0),(378784,44,1,31,0,1,0),(387933,29,1,9966,0,1,0)],
  [(29740,34,1,54173,0,497,0),(37954,19,1,11,0,1,0),(115998,29,1,79,0,1,0),(151524,29,1,2167,0,1,0),(381025,54,1,131,0,131,0)],
  [(28627,19,1,2116,0,1058,1),(41420,49,1,131,0,131,0),(143128,19,1,11,0,1,0),(181722,44,1,5211,0,1,0),(356856,44,1,81,0,27,0),(358232,19,1,559084,0,46,1)],
  [(9667,49,0,7790,0,1,0),(237947,4,0,167,0,1,0),(256512,4,0,179,0,1,0),(314284,29,0,3,0,11,1)],
  [(11892,9,1,149,0,149,0),(113787,19,1,253,0,1,0),(134246,29,1,394,0,1,0),(167003,19,0,157,0,92,1),(179903,9,1,274,0,274,0),(261053,14,1,173,0,173,0),(343862,24,0,191,0,1,0),(387314,74,1,1175,0,1,0),(397634,69,0,149,1,149,1)],
  [(18401,29,1,222,0,1,0),(53245,19,1,5612,0,2806,1),(64626,29,0,66,0,1,1),(67887,19,1,253,0,1,0),(174018,19,0,3818,0,1,0),(217213,19,1,342332,0,46,1),(239746,19,0,181,1,362,1),(285143,29,0,66,0,1,1),(387470,19,1,253,0,1,0),(400112,9,0,386,0,1,0)],
  [(17794,34,0,407,0,1,0),(170985,14,1,471,0,471,0),(376834,29,1,222,0,111,0)],
  [(10153,24,0,26855,0,1,0),(13312,49,1,226,0,2,0),(14480,54,0,1,0,71,1),(17786,89,1,2538,0,1,0),(29102,74,0,183,0,1,1),(72288,29,0,579,0,1,0),(151458,39,0,584,0,1,0),(159974,19,1,253,0,1,0),(194729,29,1,242,0,11,0),(245304,74,0,1,0,41,1),(314271,19,1,253,0,1,0),(360397,54,1,59,0,59,0)],
  [(4061,34,0,917,0,1,0),(108673,14,1,179,0,1,0),(215782,34,1,197,0,1,0),(221577,19,0,181,1,362,1),(256625,79,1,116,0,1,0),(394506,14,1,151,0,1,0),(396375,34,1,803,0,11,0)],
  [(187508,44,0,131,0,1,0),(211264,19,1,2116,0,1058,1),(237173,34,1,8897,0,217,0),(257295,29,1,22,0,1,0),(296070,14,1,173,0,173,0),(302961,19,1,253,0,1,0),(306216,69,1,259,0,259,0),(326919,19,1,253,0,1,0)],
  [(62458,14,0,139,0,1,0),(120775,54,1,151,0,1,0),(125481,14,1,310909,0,1,0),(162947,54,0,1,0,89,1),(172612,44,1,151,0,1,0),(173737,49,0,1910,0,1,0),(174224,4,0,199,0,1,0),(224188,24,0,2255,0,1,0),(368811,54,1,4489,0,1,0)],
  [(56528,19,1,139,0,139,0),(107573,9,1,2831,0,149,0),(342157,19,1,131,0,1,0)],
  [(103168,34,0,152761,0,1,0),(125607,19,0,193,0,92,0),(156815,54,0,11,0,61,1),(158469,19,0,3818,0,1,0),(208511,49,1,173,0,173,1),(336532,29,0,2,0,83,1),(342183,9,1,47291,0,131,0),(371190,34,0,2923,0,1,0),(384262,9,0,386,0,1,0),(397463,19,0,46,0,11,0)],
  [(6547,9,1,9994,0,526,0),(22523,19,1,5428,0,5428,0),(82249,89,1,243,0,27,0),(147082,59,0,346,0,1,1),(156198,29,0,3,0,11,1),(201016,64,0,559,0,1,1),(211121,9,0,386,0,1,0),(383507,19,0,46,0,11,0)],
  [(18203,14,1,597,0,597,0),(38822,29,0,11,1,11,1),(76503,9,0,179,0,1,0),(119779,19,0,13708,0,1,1),(261456,19,0,46,0,11,0),(362024,29,0,11,1,11,1),(392531,34,1,28231,0,259,0)],
  [(76844,74,1,465,0,31,1),(78370,14,0,139,0,1,0),(128885,19,0,151,0,1,0),(148278,49,1,8978,0,1,0),(213670,29,0,66,0,1,1),(329910,9,0,45602,0,1,0),(389346,19,0,3818,0,1,0)],
  [(20436,49,0,1,0,139,1),(75450,19,1,281,0,1,1),(90022,14,0,139,0,1,0),(119730,74,0,183,0,1,1),(158387,34,0,1393,0,1,0),(262268,24,0,1271,0,1,0),(283176,19,0,46,0,11,0)],
  [(172134,19,0,46,0,11,0),(205049,19,1,167,0,1,1),(209587,9,1,7258,0,382,0),(261574,74,1,465,0,31,0),(394896,19,1,5428,0,5428,0)],
  [(2647,69,1,262,0,1,1),(4604,44,1,81,0,27,0),(14958,54,1,193,0,193,1),(24020,29,0,579,0,1,0),(24255,74,0,1,1,5,1),(49090,19,0,46,0,11,0),(108119,4,0,139,0,1,0),(167877,79,1,9976,0,344,1),(173467,14,1,173,0,173,0),(278366,19,0,13708,0,1,1),(338520,19,0,919172,0,1,1),(344113,19,1,5428,0,5428,0)],
  [(25176,39,0,3392,0,1,0),(41667,74,0,15,0,109,1),(90812,19,0,332,0,1,1),(141213,14,0,139,0,1,0),(151736,29,1,22,0,1,0),(298407,9,0,314,0,1,0),(332527,29,1,24382,0,1,0),(353124,4,0,179,0,1,0)],
  [(40725,14,1,4379,0,1,0),(52981,19,1,412,0,412,0),(383120,34,1,1043,0,149,0),(385800,29,1,121,0,11,0),(387112,34,0,407,0,1,0)],
  [(8363,14,0,181,0,1,0),(61911,9,1,3173,0,167,0),(66544,19,0,4,0,11,1),(163917,49,1,65405,0,1,1),(271704,79,0,131,0,64,1)],
  [(1803,49,1,8150,0,163,0),(15477,19,0,4,0,11,1),(64096,34,0,51373,0,1,0),(76621,9,0,278,0,1,0),(113422,54,0,167,1,167,1),(117387,4,0,199,0,1,0),(161039,19,0,4,0,163,1),(215425,9,1,3173,0,167,0),(284884,29,0,869,0,1,0),(304084,19,0,236,0,11,0)],
  [(34256,19,1,596,0,149,0),(90462,29,0,66,0,1,1),(109033,34,0,3127,0,1,0),(150857,19,0,484,0,1,1),(329374,59,0,1,1,386,1)],
  [(3395,19,1,14884,0,244,0),(129476,19,0,4,0,11,1),(387883,74,0,1,1,15,1)],
  [(23660,29,1,139,0,1,0),(156626,104,1,2793,0,147,0),(187801,4,0,139,0,1,0),(224761,19,0,4,0,11,1),(306503,74,0,1,1,5,1),(352287,39,1,4399,0,1,0),(370682,44,0,1503,0,1,1),(374208,54,0,71,0,1,1)],
  [(27542,9,0,197,0,1,0),(130554,34,0,6391,0,1,0),(143121,29,1,298,0,1,0),(295452,29,1,1023,0,1,0),(322630,54,0,1,1,61,1),(340783,14,0,489,0,1,0),(341107,19,0,8492,0,1,0),(348081,19,0,4,0,11,1),(393094,69,0,35119,0,2,0)],
  [(50324,49,1,357050,0,193,1),(55520,79,0,473,0,1,0),(56462,29,0,173,0,1,0),(94317,4,0,151,0,1,0),(160182,19,0,484,0,1,1),(198615,29,0,73,1,73,1),(209682,19,0,4,0,11,1),(334984,14,0,139,0,1,0),(349616,49,1,134,0,67,0)],
  [(10361,29,1,22,0,1,0),(44179,59,1,1524,0,127,0),(180646,34,1,1043,0,149,0),(217598,29,1,73,0,73,0),(285147,79,0,4,0,127,1),(316134,19,1,412,0,1,0),(361375,29,1,109,0,1,0)],
  [(43988,39,0,101,0,16,0),(61039,69,1,1337,0,1337,0),(117489,14,0,167,0,1,0),(194533,49,1,226,0,2,0),(282466,74,0,3,1,15,1),(283027,34,0,407,0,1,0),(354299,44,0,36783,0,1,0),(362799,34,0,407,0,1,0)],
  [(89095,19,1,298,0,1,0),(105851,29,0,3,0,11,1),(112096,24,0,815,0,1,0),(119881,29,1,249,0,249,0),(175564,74,0,1,1,15,1),(348536,19,0,4,0,67,1),(352982,19,0,151,0,1,0),(353423,29,0,29202,0,1,0),(357234,29,0,3,0,11,1)],
  [(1305,34,1,197,0,1,0),(19720,39,0,1208,0,1,0),(32717,14,0,167,0,1,0),(46462,19,0,388,0,1,1),(95582,29,0,11,1,11,1),(221735,59,1,788,0,788,0),(225278,49,1,415,0,415,1),(248465,39,1,34768,0,16,0),(313363,19,0,4,0,67,1),(345840,74,0,3,1,15,1),(385271,9,0,197,0,1,0),(388957,54,0,67,1,67,1)],
  [(66825,59,0,1,0,796,1),(277811,29,0,66,0,1,1),(289510,49,0,398,0,1,1),(328351,29,1,222,0,1,0),(358686,54,0,59,1,59,1),(382218,49,1,158,0,1,0)],
  [(254651,44,1,31,0,1,0),(282768,54,1,913,0,913,0),(342007,24,0,4895,0,1,0),(354026,34,1,1043,0,149,0)],
  [(73429,39,0,584,0,1,0),(149730,49,1,134,0,67,0),(245866,9,0,233,0,1,0)],
  [(12677,34,0,1043,0,79,0),(117609,94,0,7519,0,1,0),(155226,54,1,67,0,67,0),(255197,14,1,151,0,1,0)],
  [(76974,74,0,1,1,5,1),(93894,19,0,1,0,107,1),(112459,79,1,90016,0,776,1),(222170,24,0,167,0,1,0),(248941,29,1,8214,0,111,1)],
  [(20930,19,1,652,0,163,0),(55231,29,1,1298,0,11,0),(119122,9,1,346,0,346,0),(168300,29,1,22,0,11,0),(206025,4,0,151,0,1,0),(233684,24,0,1271,0,1,0),(242982,4,0,139,0,1,0),(393027,74,0,3,0,31,1)],
  [(33628,59,1,556,0,278,1),(68489,44,0,2727,0,1,0),(100223,19,1,44,0,11,0),(102602,49,0,202,0,1,1),(127454,19,1,167,0,1,1),(232344,14,1,131,0,131,0),(243526,14,0,447,0,1,0),(255252,29,1,22,0,1,0),(295296,29,0,249,0,2,1),(308816,19,0,3674,0,1,1),(340543,79,0,473,0,1,0)],
  [(102725,54,0,59,1,59,1),(107016,19,1,44,0,11,0),(118633,19,0,4,1,236,1),(155744,19,0,4,1,236,1),(159299,9,0,386,0,1,0),(254609,64,0,247,0,1,1)],
  [(104357,19,0,236,0,11,0),(295362,9,0,314,0,1,0)],
  [(134447,19,1,44,0,11,0),(187363,29,0,11,1,11,1),(310522,4,0,139,0,1,0),(333388,14,0,447,0,1,0),(347550,19,1,44,0,11,0),(373312,19,1,44,0,11,0),(397953,4,0,139,0,1,0)],
  [(92363,14,1,173,0,173,0),(229510,19,1,262,0,1,1),(245754,9,1,149,0,149,0),(385822,19,1,44,0,11,0)],
  [(99636,14,1,131,0,131,0),(123112,19,1,44,0,11,0),(214862,49,0,1,0,41,1),(315611,19,1,412,0,103,0),(322774,29,1,222,0,111,0),(347295,9,1,131,0,131,0),(367997,24,0,6215,0,1,0),(379729,64,1,43,0,1,0)],
  [(85637,14,0,167,0,1,0),(86703,54,0,1,1,6667,1),(89106,29,1,942,0,157,0),(166269,64,0,1,1,19,1),(196154,64,0,871,0,1,1),(223837,59,1,556,0,139,0),(387192,19,1,44,0,11,0)],
  [(66470,29,1,66,0,1,0),(142978,14,0,489,0,1,0),(190665,19,1,737,0,1,1),(224947,29,1,66,0,1,0),(244766,49,1,131,0,131,0),(276138,34,0,1253,0,107,0),(298133,19,1,22378,0,1,1),(358601,74,1,93,0,3,0)],
  [(30722,124,0,1,0,239,1),(63194,69,1,262,0,1,0),(156453,9,0,197,0,1,0),(216772,4,0,139,0,1,0),(259524,29,0,62,1,62,1),(284353,94,0,61,0,1387,1),(338784,29,1,22,0,1,0),(393083,34,0,781,0,1,0)],
  [(59339,9,1,167,0,167,0),(110609,34,0,407,0,1,0),(237395,34,1,3157,0,287,0),(283993,14,1,13659,0,471,0)],
  [(50942,19,1,262,0,1,0),(99584,24,0,4895,0,1,0),(111142,74,0,363,0,1,1),(188415,79,0,1,1,172,1),(247486,29,1,249,0,249,0),(342599,4,0,199,0,1,0),(375547,44,1,31,0,1,0)],
  [(13196,29,0,173,0,1,0),(104406,59,1,29353,0,197,0),(166435,19,1,262,0,1,0),(197276,44,1,339,0,1,0),(214221,39,0,172,0,101,0),(310391,44,0,1647,0,1,1),(366335,34,0,287,0,121,0),(368903,49,0,202,0,1,1)],
  [(14558,39,0,584,0,1,0),(151986,4,0,179,0,1,0),(181260,29,0,869,0,1,0),(190269,29,1,222,0,1,0),(216119,29,0,173,0,1,0),(268094,29,0,66,0,1,1),(319436,29,1,222,0,1,0)],
  [(8963,59,0,16637,0,1,0),(17212,34,1,583,0,53,0),(189222,99,0,2573,0,1,0),(260548,74,0,15,1,2445,1),(317017,44,1,81,0,27,0),(371754,79,1,110644,0,1,0)],
  [(29034,29,1,1146,0,191,0),(80049,39,0,584,0,1,0),(187217,74,0,565,0,3,1),(247974,74,0,3,1,15,1),(263659,79,0,82,0,1,1),(288645,74,0,3,1,15,1),(335739,29,1,242,0,11,0)],
  [(32914,14,1,137,0,1,0),(228125,19,1,167,0,1,0),(279250,24,0,2255,0,1,0),(359832,4,0,139,0,1,0)],
  [(9938,74,0,5,1,2445,1),(79062,64,0,559,0,1,1),(205853,29,1,22,0,11,0),(259607,29,1,139,0,1,1),(312260,79,0,1808,0,29,1)],
  [(29758,29,1,22,0,1,0),(95057,34,1,4543,0,11,0),(150399,14,0,181,0,1,0),(224799,9,1,382,0,382,0),(227841,29,1,73,0,73,0),(247429,29,0,62,1,62,1),(254416,4,0,163,0,1,0),(276857,4,0,151,0,1,0),(349726,9,1,131,0,131,0),(373908,54,1,121,0,121,0),(394183,29,0,249,0,2,1)],
  [(137579,14,1,13659,0,471,0),(139911,24,0,815,0,1,0),(162893,14,1,5191,0,1,0),(170760,19,1,83,0,83,0),(222039,19,1,11,0,1,0),(297216,19,1,334,0,1,0)],
  [(6938,19,1,83,0,83,0),(46932,4,0,191,0,1,0),(56723,19,1,11,0,1,0),(184478,74,0,5,0,19,1),(224747,64,0,17407,0,1,0),(233725,14,0,573,0,1,0),(301801,19,1,524,0,1,0),(331792,74,0,3,0,95,1)],
  [(9484,74,0,3,0,19,1),(65661,9,1,167,0,167,0),(236918,34,1,1829,0,1,0),(270313,54,1,61,0,1,0),(336865,19,1,11,0,1,0),(352120,64,1,2587,0,1,0),(393130,19,1,11,0,1,0)],
  [(15282,74,0,795,0,19,0),(30508,74,0,15,0,19,1),(52090,29,0,199,0,62,0),(120235,14,0,447,0,1,0),(137342,54,1,67,0,67,0),(256808,34,1,583,0,53,0),(263941,49,1,415,0,415,1),(270384,14,0,139,0,1,0),(391383,34,0,1393,0,1,0)],
  [(105151,74,0,15,0,19,1),(134692,74,0,95,0,3,1),(136572,19,1,11,0,1,0),(142026,9,1,18203,0,167,0),(241169,44,0,36783,0,1,0),(247601,34,0,81361,0,1,0),(254875,59,1,92964,0,508,1),(262443,34,0,11627,0,1,0),(274721,9,0,278,0,1,0),(321837,14,1,173,0,173,0),(340999,74,0,123,0,25,0),(343810,39,0,1208,0,1,0),(372774,49,1,415,0,415,1),(387856,19,1,11,0,1,0)],
  [(36404,29,1,242,0,11,0),(42834,74,1,2945,0,1,1),(85424,39,0,584,0,1,0),(162739,24,0,1271,0,1,0),(163778,19,1,11,0,1,0),(245693,74,1,95,0,95,0),(248847,29,1,1441,0,1441,0)],
  [(16141,29,1,66,0,1,0),(126820,29,1,62,0,2,0),(154945,29,1,37,0,1,0),(179560,9,1,151,0,1,0),(312982,69,0,109,0,29,0)],
  [(16515,59,1,93,0,31,0),(39358,74,1,475,0,1,0),(244917,39,0,2222,0,1,0),(311598,19,1,11,0,1,0),(387331,14,1,131,0,131,0)],
  [(11586,19,0,1,0,103,1),(38320,69,1,351253,0,2527,0),(61466,19,0,1,0,236,1),(67615,39,0,1793,0,1,0),(72323,34,1,2509801,0,3481,0),(76511,19,0,1,0,236,1),(205521,19,0,4268,0,1,1),(287997,74,1,159,0,1,0),(306023,29,1,803,0,11,0)],
  [(61881,19,0,1,0,236,1),(157856,29,0,66,0,1,1),(179658,29,0,66,0,1,1),(185097,54,1,139,0,139,1),(213269,29,1,597,0,199,0),(219660,24,0,28055,0,1,0),(298689,29,0,66,0,1,1),(341069,19,0,1,0,236,1)],
  [(143375,34,0,11627,0,1,0),(162913,54,1,59,0,59,0)],
  [(33248,64,1,179,0,1,1),(102372,39,0,584,0,1,0),(264380,49,0,37925,0,1,0),(287160,19,1,428,0,1,0),(288999,54,0,103,0,59,0),(296039,44,0,327,0,1,1),(296491,54,1,16837,0,1,1)],
  [(8488,34,1,2101,0,1,0),(91615,34,1,8393,0,763,0),(123402,9,1,37714,0,346,0),(258157,19,1,3278,0,1,0),(258189,9,1,274,0,274,0),(380102,19,0,1,0,122,1)],
  [(49371,9,1,382,0,382,0),(122281,29,1,362,0,362,0),(218265,29,0,62,1,62,1),(231402,34,1,243773,0,1,0),(243369,89,1,3618,0,27,0),(253345,4,0,131,0,1,0),(269423,29,1,22,0,1,0),(319608,34,0,407,0,1,0),(382045,64,0,559,0,1,1),(392860,4,0,131,0,1,0)],
  [(1208,19,0,398,0,1,0),(20404,4,0,191,0,1,0),(227808,49,0,1,0,139,1),(232502,74,0,5,1,75,1),(278666,49,0,685,0,1,0),(284879,19,0,1,0,236,1),(314771,34,1,3869,0,1,0)],
  [(16402,49,0,346,0,25,1),(72306,74,1,165,0,33,0),(259195,19,0,1076,0,1,1),(301205,49,0,202,0,1,1),(310468,74,0,3,1,15,1)],
  [(43776,59,0,1,1,31,1),(66731,74,0,1,1,5,1),(73288,19,1,44,0,1,0),(188684,29,0,11,1,11,1),(198203,64,1,43,0,1,0),(312669,34,1,197,0,1,0),(400525,29,1,942,0,157,1)],
  [(5741,19,1,652,0,1,0),(81849,19,1,44,0,1,0),(147811,9,1,274,0,274,0),(176430,39,0,584,0,1,0),(194081,9,1,167,0,167,0),(209538,19,0,151,0,1,0),(232416,39,0,11387,0,1,0)],
  [(66917,24,0,167,0,1,0),(234542,39,0,1208,0,1,0),(325981,74,0,1,1,5,1)],
  [(6990,59,1,519,0,1,1),(69978,24,0,671,0,1,0),(139982,49,1,17575,0,19,1),(173046,19,0,67,1,134,1),(303351,19,1,44,0,1,0)],
  [(17504,4,0,179,0,1,0),(73998,9,1,131,0,131,0),(78554,9,0,278,0,1,0),(100112,44,1,999,0,1,0),(159053,19,1,596,0,298,1),(171802,4,0,179,0,1,0),(208789,29,1,66,0,1,0),(232788,29,1,327,0,1,0),(290428,14,1,151,0,1,0),(303307,4,0,151,0,1,0),(308597,19,1,44,0,1,0),(366072,19,1,44,0,1,0)],
  [(15236,29,1,22,0,11,0),(55023,19,0,151,0,1,0),(95486,19,1,44,0,1,0),(218344,39,0,179,0,16,0),(289856,19,1,44,0,1,0),(387680,114,0,23,1,1817,1),(388144,29,1,474,0,1,0),(394981,14,0,139,0,1,0)],
  [(276892,49,0,6859,0,1,0),(282733,54,1,151,0,1,1),(332816,79,1,43,0,1,0)],
  [(7769,14,0,181,0,1,0),(163225,19,1,386,0,1,0),(186728,54,1,59,0,59,0),(244241,19,1,44,0,1,0),(254450,29,0,358,1,358,1),(283059,59,0,1,1,31,1)],
  [(16151,19,0,334,0,1,1),(169257,19,1,44,0,1,0),(173091,29,0,3,0,11,1),(223465,19,0,3058,0,1,0),(285514,39,0,584,0,1,0)],
  [(52135,49,1,410,0,1,0),(133276,19,1,9476,0,92,0),(144081,69,0,329,0,73,1),(171868,29,1,109,0,1,0),(201183,64,0,533,0,107,0)],
  [(93935,34,1,3937,0,1,0),(138741,74,0,5,1,25,1),(208728,4,0,163,0,1,0),(216822,29,0,2,0,83,1),(243858,49,1,410,0,1,0),(364957,9,0,314,0,1,0),(394129,14,1,13659,0,471,0)]
]
private def certChunk7 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(79151,19,1,34633,0,1,0),(133236,64,0,31,0,41,1),(377304,14,1,179,0,1,0)],
  [(58607,49,0,185,1,370,1),(98788,54,1,121,0,121,0),(109667,14,0,139,0,1,0),(111753,29,0,11,1,11,1),(122075,89,1,381,0,1,0),(126848,34,0,407,0,1,0),(195194,29,1,249,0,1,0),(202893,19,0,46,0,11,0),(238960,39,0,584,0,1,0),(313884,29,1,249,0,1,0),(341394,19,0,46,0,11,0)],
  [(17611,29,0,327,0,1,1),(42921,64,1,43,0,1,0),(67924,54,1,193,0,193,1),(359314,39,0,41612,0,1,0),(386090,19,0,46,0,11,0)],
  [(39141,29,1,222,0,111,0),(356732,14,0,181,0,1,0),(386895,84,0,53,0,31,0)],
  [(11468,69,0,149,1,149,1),(35433,19,1,2116,0,1058,0),(220145,14,1,131,0,131,0),(312298,34,0,1393,0,1,0),(333724,54,0,121,0,59,1),(351930,19,0,3818,0,1,0),(384678,14,0,489,0,1,0)],
  [(52466,34,1,4543,0,11,0),(57209,19,0,46,0,11,0),(68292,29,1,22,0,11,0),(182747,4,0,199,0,1,0),(227512,14,0,489,0,1,0),(325346,49,0,185,1,370,1)],
  [(148035,29,1,22,0,1,0),(189101,24,0,10919,0,1,0),(222497,29,1,1182,0,1,0),(337372,19,1,11,0,1,0),(372384,29,0,1,0,111,1)],
  [(59837,29,0,222,1,222,1),(191030,44,0,183,0,1,1),(199351,19,0,151,0,1,0),(237686,19,1,11,0,1,0),(271440,19,0,398,0,1,0),(321363,19,0,1177,0,1,0),(382864,9,1,382,0,382,0)],
  [(6016,29,0,111,0,1,1),(21769,19,1,163,0,1,0),(36225,74,0,475,0,3,1),(54133,9,1,274,0,274,0),(76010,19,0,151,0,1,0),(153979,19,1,11,0,1,0),(201840,14,1,597,0,597,0),(327606,19,0,398,0,1,0),(392361,19,1,2116,0,1058,1)],
  [(30166,19,1,163,0,1,0),(188117,19,1,11,0,1,0),(230077,29,0,11,1,11,1),(324083,29,1,113146,0,1,0)],
  [(21986,9,1,131,0,131,0),(51624,49,0,185,1,109150,1),(57265,74,1,475,0,95,1),(120850,29,0,66,0,1,1),(216077,29,0,66,0,1,1),(240283,74,1,285,0,19,0),(357124,19,0,5566,0,1,0)],
  [(159364,29,1,3938,0,1,1),(398520,19,1,11,0,1,0)],
  [(158792,24,0,695,0,1,0),(172198,19,1,11,0,1,0),(398292,19,1,1474,0,1,0)],
  [(2215,14,1,471,0,471,0),(66708,34,0,6391,0,1,0),(156460,49,0,685,0,1,0),(168120,9,1,382,0,382,0),(178935,74,1,57,0,3,0),(307730,29,1,358,0,1,0),(317753,69,1,707,0,707,0),(343693,9,1,151,0,1,0)],
  [(16304,9,1,7258,0,382,0),(75732,74,0,591,0,1,0),(138012,19,1,2116,0,92,0),(164708,34,0,407,0,1,0),(217035,29,1,573,0,191,0),(219810,54,0,1,0,71,1),(220733,19,0,46,0,11,0),(257072,34,1,1099,0,157,0),(271499,39,0,193556,0,1,0),(271883,19,0,46,0,11,0),(289291,49,1,1390,0,1,0),(340144,69,1,259,0,259,0),(346748,74,0,7473,0,1,0),(392672,4,0,191,0,1,0)],
  [(3833,29,0,3,0,11,1),(109565,29,0,3,0,11,1),(112279,54,1,61,0,1,0),(137505,19,1,16468,0,46,0),(148268,14,0,139,0,1,0),(149803,29,0,111,0,1,1),(249361,69,1,707,0,707,0),(280817,14,1,193,0,1,0),(366156,19,0,46,0,11,0)],
  [(6091,19,1,2116,0,92,0),(23071,44,0,31459,0,1,0),(215903,74,1,93,0,1,0),(237274,9,1,5206,0,274,0),(282488,49,1,410,0,1,0)],
  [(66073,19,0,3818,0,1,0),(173811,64,1,18419,0,1,0),(210568,39,1,772,0,1,0),(336796,34,1,163,0,1,0)],
  [(43725,19,0,46,0,11,0),(61469,74,0,1,1,15,1),(94185,24,0,7535,0,1,0),(191926,29,1,137,0,1,0),(206781,9,1,2489,0,131,0),(225819,19,0,46,0,11,0),(230657,29,1,79,0,1,0),(274473,4,0,199,0,1,0),(307057,49,1,3950,0,79,0),(373933,34,1,1337,0,191,0)],
  [(227912,4,0,191,0,1,0),(356160,44,1,11211,0,1,0)],
  [(101995,34,1,4543,0,11,0),(108897,19,1,5428,0,5428,0),(134544,79,1,232,0,58,0),(138875,29,1,242,0,1,0),(194015,79,0,473,0,1,0),(233250,9,0,314,0,1,0),(298818,14,1,21971,0,173,0),(310084,19,0,46,0,11,0),(384311,14,1,137,0,1,0)],
  [(27207,29,1,362,0,362,0),(63857,19,1,131,0,1,0),(273698,19,1,167,0,1,1)],
  [(10179,19,0,4,1,388,1),(63691,59,1,93,0,93,0),(148037,19,1,332,0,1,0),(226995,19,0,4,0,139,1),(282701,19,1,244,0,244,0),(334115,44,1,579,0,1,0)],
  [(167790,24,0,2255,0,1,0),(244511,29,1,158,0,2,0),(272321,44,0,303,0,1,1)],
  [(62281,64,1,19,0,1,0),(124033,64,1,19,0,1,0),(195366,24,0,1271,0,1,0),(214420,64,1,2171,0,1,0),(237635,29,0,3,0,11,1),(243746,49,0,185,1,370,1),(254195,19,0,596,0,1,1),(255158,29,0,3,0,11,1),(255351,39,0,584,0,1,0),(334120,9,0,179,0,1,0),(335594,19,0,19588,0,1,0),(335750,84,1,385237,0,31,0)],
  [(59259,14,1,137,0,1,0),(109964,29,0,11,1,11,1),(164513,19,0,4,1,236,1),(256099,14,0,167,0,1,0),(270572,24,0,2255,0,1,0),(316999,29,0,3,0,274,1),(331983,14,0,139,0,1,0),(392230,64,0,703,0,1,0)],
  [(12533,59,1,8277,0,93,1),(101052,19,1,548,0,548,0),(105890,64,0,1,1,19,1),(162067,44,0,27939,0,1,0),(267883,19,0,4,1,236,1),(273072,64,1,19,0,1,0),(373586,29,0,219,0,2,1)],
  [(80278,59,0,1158,0,1,1),(111144,9,1,62626,0,346,0),(338066,49,0,185,1,370,1)],
  [(29492,64,0,1,1,19,1),(100392,29,0,1826,0,1,0),(145850,89,1,1206,0,603,0),(193170,74,0,3,0,41,1),(218298,19,0,4,1,388,1),(396155,24,0,191,0,1,0)],
  [(26526,24,0,167,0,1,0),(28160,29,1,37,0,1,0),(43843,9,1,382,0,382,0),(64407,64,0,17407,0,1,0),(186639,9,1,149,0,149,0),(327547,39,1,2332,0,1,0),(340235,19,0,4,1,236,1),(347965,29,1,62,0,2,0)],
  [(68740,64,0,9727,0,1,0),(83726,29,1,139,0,1,1),(126722,19,1,44,0,11,0),(215701,14,0,489,0,1,0),(261618,9,1,167,0,167,0),(355754,19,0,4,1,236,1)],
  [(19125,39,0,3392,0,1,0),(20807,54,0,1,0,89,1),(242881,29,0,3,0,11,1),(264875,19,0,388,0,11,0),(285687,64,1,43,0,1,0),(288360,19,0,236,0,11,0),(294974,29,1,249,0,249,0),(299564,4,0,139,0,1,0),(386560,79,1,352,0,1,0),(393433,4,0,163,0,1,0),(393498,19,0,236,0,11,0),(399021,79,1,103,0,1,0)],
  [(67661,24,0,3239,0,1,0),(90397,29,0,453,1,453,1),(113972,24,0,191,0,1,0),(148584,29,0,11,1,11,1),(233254,24,0,1055,0,1,0),(238834,64,1,1591,0,37,0),(267546,4,0,191,0,1,0),(280958,4,0,167,0,1,0),(364726,34,1,4543,0,11,0),(365455,54,0,1,0,71,1),(367091,39,0,584,0,1,0)],
  [(16120,49,1,226,0,226,0),(44513,14,0,447,0,1,0),(56712,29,0,173,0,1,0),(59369,89,1,66,0,2,0),(78577,4,0,167,0,1,0),(83888,34,1,9853,0,1,0),(87070,74,0,1,1,15,1),(91318,29,0,393,0,2,1),(96035,54,1,193,0,193,1),(126284,54,0,167,1,167,1),(189380,59,0,93,0,1,1),(373893,49,1,3350,0,1,0)],
  [(725,79,0,473,0,1,0),(54600,29,0,186,1,186,1),(65221,39,1,34768,0,16,0),(157739,29,1,222,0,111,0),(179682,39,0,3938,0,1,0),(209282,19,1,3454,0,1,0),(216144,49,0,15625,1,2359375,1),(218253,24,0,3935,0,1,0),(274719,29,1,398,0,1,0),(324139,59,0,111,1,222,1)],
  [(22643,29,0,1826,0,1,0),(195068,29,1,242,0,11,0),(286360,14,0,167,0,1,0),(308269,84,0,9911,0,1,0)],
  [(13837,49,1,3350,0,1,0),(67261,4,0,167,0,1,0),(74518,29,1,66,0,1,0),(101611,4,0,179,0,1,0),(184049,74,0,1,0,67,1),(184522,49,1,1390,0,1,0),(190320,69,0,203,0,142,0),(201846,9,0,179,0,1,0),(236009,9,1,167,0,167,0),(343776,14,0,573,0,1,0),(390245,99,1,1570,0,157,1)],
  [(76385,74,1,55,0,1,0),(86395,74,1,165,0,11,0),(146532,49,1,358,0,179,1),(169168,49,0,1910,0,1,0),(240753,29,1,22,0,11,0),(276507,49,0,11122,0,1,0),(303579,54,0,113,1,113,1),(309407,44,1,81,0,27,0),(311137,29,0,218,1,218,1)],
  [(87182,14,1,179,0,1,0),(117201,9,1,151,0,1,0),(304423,94,0,2071,0,1,1)],
  [(120441,29,0,173,0,1,0),(314477,29,1,803,0,803,1),(331851,49,1,655,0,1,0),(393465,29,0,579,0,1,0),(394737,74,1,465,0,31,1)],
  [(15287,74,0,5,0,19,1),(54983,19,1,11,0,1,0),(75702,29,1,1298,0,1,0),(112897,54,0,1,0,71,1),(197907,74,1,1425,0,1,0),(234766,9,0,278,0,1,0),(320819,19,1,69452,0,716,1)],
  [(13474,39,0,584,0,1,0),(189431,19,1,11,0,1,0),(220119,74,1,475,0,95,1),(307891,74,0,3477,0,1,0),(338446,9,1,346,0,346,0),(380953,74,1,95,0,1,0)],
  [(134344,29,0,111,0,1,1),(178169,79,1,284008,0,1048,1),(309214,49,1,3950,0,79,0),(366122,29,0,3,0,11,1)],
  [(4509,49,1,3175,0,1,1),(101795,49,0,185,1,370,1),(119967,74,1,19,0,19,0),(145494,49,1,3950,0,79,0),(204780,29,0,11,1,11,1),(230025,29,0,11,1,11,1),(300018,29,1,278,0,1,0),(326379,19,1,11,0,1,0),(347454,59,1,444,0,1,0),(359302,19,1,11,0,1,0)],
  [(77931,29,0,66,0,1,1),(86937,9,1,149,0,149,0),(102161,69,1,6862,0,73,0),(158330,29,0,66,0,1,1),(189860,39,0,19928,0,1,0),(211358,29,1,249,0,83,0),(383250,4,0,179,0,1,0)],
  [(2012,9,0,179,0,1,0),(35612,74,0,5,0,19,1),(36612,19,1,11,0,1,0),(96495,14,1,471,0,471,0),(154201,49,1,410,0,1,0),(154651,29,1,137,0,1,0),(207650,54,1,151,0,1,0),(277589,19,0,28556,0,1,0),(283373,19,1,524,0,1,0),(321951,74,1,57,0,1,0),(363145,9,0,278,0,1,0),(366943,29,1,79,0,1,0)],
  [(44600,49,1,79,0,79,0),(128570,29,0,869,0,1,0),(195994,19,1,11,0,1,0),(209546,19,1,11,0,1,0),(237294,29,0,1826,0,1,0),(274005,24,0,695,0,1,0),(307599,59,0,382,0,1,1)],
  [(72002,44,0,1359,0,1,1),(114020,29,1,219,0,73,0),(115765,19,1,524,0,1,0),(132070,64,0,28223,0,1,0),(260167,19,1,6908,0,1,0),(311147,14,0,181,0,1,0),(339062,39,0,19928,0,1,0),(387996,9,0,386,0,1,0)],
  [(29963,74,0,1805,0,3,1),(88986,4,0,179,0,1,0),(132206,74,1,475,0,95,1),(134790,54,1,59,0,59,0),(146067,19,1,11,0,1,0),(154097,19,1,11,0,1,0),(195786,4,0,167,0,1,0),(238664,49,1,1390,0,1,0),(287010,19,1,11,0,1,0),(375880,34,1,163,0,1,0)],
  [(6356,4,0,151,0,1,0),(123888,29,1,242,0,11,1),(181487,14,0,573,0,1,0),(182573,4,0,151,0,1,0),(229378,29,1,3938,0,1,1),(241880,14,1,131,0,131,0),(267037,19,0,2,0,149,1),(270369,19,1,262,0,1,1),(285643,64,0,14911,0,1,0),(295789,49,1,1390,0,1,0),(342447,49,1,23305,0,79,0)],
  [(51362,34,0,371,0,37,0),(119109,14,0,181,0,1,0),(165174,9,0,179,0,1,0),(206133,4,0,131,0,1,0),(264785,34,1,9869,0,71,0),(280911,9,1,167,0,167,0),(341386,34,1,4543,0,11,0)],
  [(108013,29,0,218,1,218,1),(120412,69,1,779,0,779,0),(207246,14,1,137,0,1,0),(279552,54,0,1,0,89,1),(307517,4,0,163,0,1,0)],
  [(5978,79,1,88,0,1,0),(49787,49,0,625,1,625,1),(58946,19,1,167,0,1,1),(92279,4,0,167,0,1,0),(139290,29,1,22,0,1,0),(219895,74,0,3,1,15,1),(224034,29,1,22,0,1,0),(268455,44,0,2727,0,1,0),(305283,39,0,179,0,16,0),(315054,19,0,1,0,122,1)],
  [(257792,39,1,772,0,1,0),(358003,9,1,151,0,1,0),(391596,14,0,489,0,1,0)],
  [(136873,49,0,185,1,370,1),(172981,14,0,447,0,1,0),(213071,24,0,815,0,1,0)],
  [(82922,59,0,321,1,642,1),(88290,19,1,314,0,1,0),(89331,19,0,1,0,236,1),(119182,69,1,30058,0,30058,0),(143499,29,0,3,0,158,1),(148449,19,0,1,0,236,1),(254331,19,0,151,0,1,0)],
  [(855,49,1,1390,0,1,0),(84708,34,0,37,0,31,0),(110765,49,0,625,1,625,1),(171343,14,1,597,0,597,0),(264799,19,0,1,0,236,1),(350716,19,0,1,0,274,1),(394555,9,1,131,0,131,0)],
  [(30356,74,1,465,0,31,1),(99558,19,0,4,0,11,1),(176583,29,1,14691,0,1,0),(181055,44,1,543,0,181,0),(269683,9,1,2489,0,131,0),(335324,54,1,67,0,67,0)],
  [(114796,19,0,4,0,11,1),(185081,29,0,66,0,1,1),(253086,34,1,13673,0,121,0),(284646,19,0,398,0,1,0)],
  [(728,34,0,3127,0,1,0),(43508,14,1,597,0,597,0),(46454,74,0,5,1,75,1),(81382,14,0,447,0,1,0),(189798,34,1,1043,0,149,0),(227494,19,0,4,0,11,1),(336408,4,0,179,0,1,0)],
  [(61298,19,0,484,0,1,1),(124768,19,0,4,0,11,1),(219303,94,0,1,0,11,1),(317642,19,0,4,0,11,1)],
  [(57409,29,1,66,0,1,0),(123307,49,1,214,0,1,0),(160155,19,0,332,0,1,1),(173294,9,0,197,0,1,0),(217742,24,0,6215,0,1,0)],
  [(31152,44,0,2727,0,1,0),(98371,79,0,8,1,232,1),(99623,59,0,471,0,1,0),(107191,24,0,191,0,1,0),(166144,14,1,179,0,1,0),(166175,79,1,29,0,29,0),(232144,14,0,139,0,1,0),(324242,74,0,159,0,1,1),(333978,29,0,73,1,73,1),(363865,54,0,167,1,167,1),(373327,24,0,2759,0,1,0)],
  [(44972,19,0,4,0,11,1),(45756,4,0,167,0,1,0),(68719,44,0,1891,0,1,0),(118964,29,1,22,0,1,0),(210325,29,1,573,0,1,0),(216517,19,0,4,0,11,1),(330070,19,0,4,0,11,1),(334358,29,1,109,0,1,0)],
  [(6158,29,1,197,0,1,1),(30376,59,0,597,0,2,1),(70387,24,0,191,0,1,0),(148755,4,0,163,0,1,0),(200429,54,0,89441,0,1,1),(317768,49,1,1390,0,1,0)],
  [(6465,29,0,3,0,11,1),(79563,34,0,26196863,0,1,0),(111752,74,0,5,1,75,1),(125082,49,1,67,0,1,0),(140145,49,1,655,0,1,0),(150579,39,1,35404,0,1,0),(193754,29,1,191,0,191,0),(257533,29,0,173,0,1,0)],
  [(49510,29,1,158,0,2,0),(105572,19,0,398,0,1,0),(132841,4,0,199,0,1,0),(172790,14,0,167,0,1,0),(192957,49,1,410,0,1,0),(200576,44,0,447,0,1,1),(211867,99,0,1,0,62,1),(218297,19,0,236,0,1,1),(253437,59,1,1572,0,1,0),(259178,14,1,3973,0,1,0),(268999,4,0,131,0,1,0),(330332,29,1,121,0,11,0),(371698,4,0,167,0,1,0),(391123,19,0,1177,0,1,0)],
  [(247296,29,0,869,0,1,0),(317655,19,0,236,0,1,1),(349379,59,0,398,0,1,1)],
  [(87285,29,0,11,1,11,1),(137134,19,0,236,0,1,1),(140232,49,0,1910,0,1,0),(150378,44,1,183,0,1,0),(332808,39,0,101,0,16,0)],
  [(54852,89,0,3114,0,1,0),(58171,19,0,4,0,67,1),(194663,24,0,191,0,1,0),(235582,89,0,11,1,99,1),(242988,19,0,10126,0,1,0),(292189,49,1,655,0,1,0),(312994,74,0,155,0,3,1),(393055,29,0,4378,0,1,0)],
  [(22714,29,0,186,1,186,1),(33562,14,1,193,0,1,0),(76522,9,0,386,0,1,0),(85602,74,0,55,0,3,1),(153934,34,0,4181,0,1,0),(161659,29,1,222,0,111,0),(172194,94,0,1,0,73,1),(245916,34,0,4181,0,1,0),(305831,19,1,716,0,1,0),(315698,14,1,597,0,597,0),(325029,14,0,139,0,1,0),(368094,49,1,39794,0,101,0),(374017,74,0,1,1,15,1),(376767,89,0,127,1,127,1)],
  [(79627,4,0,179,0,1,0),(106867,69,0,1379,0,1,0),(135500,39,0,584,0,1,0),(258055,39,0,939392,0,1,0),(283495,74,0,785,0,11,1),(340022,19,0,398,0,1,0),(354531,64,1,2587,0,1,0)],
  [(46247,19,0,4,0,67,1),(127030,9,0,197,0,1,0),(209783,19,0,236,0,1,1)],
  [(78936,29,1,242,0,1,0),(94146,14,0,489,0,1,0),(114612,74,0,3,1,15,1),(282733,29,1,22,0,11,0),(333602,79,0,32,0,1,1)],
  [(6318,49,1,410,0,1,0),(29865,19,0,388,0,1,1),(57177,19,0,4,0,67,1),(132065,19,0,1,0,107,1),(240263,54,0,59,1,59,1),(241616,19,1,23668,0,1,0),(367190,34,0,407,0,1,0),(394244,59,0,524,0,3,1)],
  [(971,4,0,167,0,1,0),(182919,34,0,23,0,11,0),(228241,19,0,1177,0,1,0),(327174,64,1,1591,0,37,1)],
  [(17255,4,0,139,0,1,0),(41667,9,0,278,0,1,0),(70764,14,0,447,0,1,0),(163326,4,0,199,0,1,0),(199726,29,1,1182,0,1,0),(280523,59,0,1002,0,1,0)],
  [(2875,74,0,3,0,11,1),(273352,34,0,139909,0,1,0),(287597,14,0,139,0,1,0),(346887,34,0,1903,0,1,0)],
  [(64609,14,1,257,0,257,0),(171679,29,0,3,0,11,1),(242948,29,0,3,0,11,1),(280605,24,0,815,0,1,0),(332271,14,0,489,0,1,0)],
  [(22675,29,1,8214,0,111,1),(47455,24,0,167,0,1,0),(67936,54,1,131,0,131,0),(123064,14,1,137,0,1,0),(165310,44,0,50511,0,1,0),(182184,34,0,113,0,23,0),(203290,34,0,8533,0,1,0),(216766,34,0,917,0,1,0),(227821,74,1,465,0,1,0)],
  [(78346,59,0,471,0,1,0),(98345,9,0,278,0,1,0),(116233,39,0,17978,0,1,0),(194429,19,0,3058,0,1,0),(200038,19,1,167,0,1,0),(310526,44,1,6313,0,59,0),(378888,29,0,579,0,1,0)],
  [(198723,29,0,471,0,2,1),(234448,34,0,23,0,11,0),(256107,34,0,407,0,1,0),(399965,34,0,23,0,11,0)],
  [(7906,29,0,173,0,1,0),(137824,29,1,242,0,11,0),(213930,84,0,193,0,59,0),(309782,19,1,25132,0,206,0),(343480,64,0,1,0,79,1),(375429,74,1,55,0,11,0),(394179,39,0,584,0,1,0)],
  [(5582,29,1,6882,0,6882,0),(16936,19,1,11,0,1,0),(31719,34,1,2461,0,23,0),(72256,24,0,101135,0,1,0),(96175,34,0,113,0,23,0),(113987,34,0,23,0,11,0),(147375,49,0,685,0,1,0),(181495,74,0,3,0,19,1),(346807,59,1,1231878,0,93,1)],
  [(82037,19,1,11,0,1,0),(113726,34,0,23,0,11,0),(162512,74,1,95,0,95,0),(180389,49,1,2825,0,113,1),(196338,19,0,1177,0,1,0),(209747,19,1,11,0,1,0),(288319,39,1,14734,0,1,0),(321387,19,0,151,0,1,0),(369488,14,1,131,0,131,0),(387939,49,1,2075,0,83,1)],
  [(34579,19,1,11,0,1,0),(46239,19,1,11,0,1,0),(159494,49,1,410,0,1,0),(174137,29,0,62,1,62,1),(200011,29,1,109,0,1,0),(228647,29,1,22,0,1,0),(240872,49,0,185,1,370,1),(290533,19,1,83,0,83,0),(300609,29,1,22,0,1,0),(392959,14,0,167,0,1,0)],
  [(122811,29,1,1441,0,1441,1),(150080,29,0,869,0,1,0),(250240,19,1,11,0,1,0),(367380,74,0,15,0,19,1),(398823,9,0,179,0,1,0)],
  [(89081,19,0,151,0,1,0),(216440,4,0,151,0,1,0),(228165,34,0,8533,0,1,0),(253795,29,0,111,0,1,1),(293806,24,0,1991,0,1,0),(300987,19,1,524,0,1,0),(338474,19,1,11,0,1,0),(342930,74,1,93,0,1,0)],
  [(150740,24,0,167,0,1,0),(187570,19,1,11,0,1,0),(216822,39,0,1208,0,1,0),(227567,69,0,40663,0,2,1),(252325,34,0,23,0,11,0),(335595,29,0,173,0,1,0)],
  [(15459,4,0,179,0,1,0),(30745,29,0,219,0,2,1),(45968,9,1,149,0,149,0),(77649,19,1,83,0,83,0),(78594,34,0,23,0,11,0),(179038,74,0,1767,0,1,1),(183757,34,1,9499,0,23,0),(283177,9,1,274,0,274,0),(294450,29,1,222,0,1,0)]
]
private def certChunk8 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(16529,14,0,167,0,1,0),(161710,34,0,79,0,23,0),(186152,49,1,410,0,1,0),(194699,19,1,83,0,83,0),(213707,39,1,382,0,1,0),(270811,19,1,556,0,139,0),(362903,29,0,186,1,186,1),(365075,54,0,1,0,89,1)],
  [(25003,34,0,79,0,23,0),(37440,64,0,871,0,1,1),(45063,34,0,713,0,1,0),(190132,14,0,447,0,1,0),(221877,4,0,179,0,1,0),(289439,34,1,3703,0,161,0),(321596,34,1,1679,0,23,0),(379365,19,0,398,0,1,0)],
  [(130475,29,1,73,0,73,0),(182988,34,0,23,0,11,0),(203635,9,1,3173,0,167,0),(291517,19,0,163,0,122,0),(329916,9,1,519289,0,1,0),(348098,14,0,573,0,1,0),(370518,19,0,4,0,11,1)],
  [(55487,24,0,815,0,1,0),(64246,14,0,139,0,1,0),(71807,19,0,332,0,1,1),(153581,9,1,3173,0,167,0),(197409,39,0,1208,0,1,0),(290620,14,1,13659,0,471,0),(308155,29,1,158,0,2,0),(359601,19,0,4,0,11,1),(361364,74,0,1,1,15,1)],
  [(46085,29,1,186,0,186,0),(100120,29,0,3,0,11,1),(146302,9,0,314,0,1,0),(280062,34,0,79,0,23,0),(298434,9,0,422,0,1,0),(307034,4,0,131,0,1,0)],
  [(16693,19,1,167,0,1,1),(111569,74,0,1,1,15,1),(128213,19,0,4,0,11,1),(173069,19,1,139,0,139,0),(189882,64,0,1,1,403,1),(250459,49,1,3350,0,1,0),(337362,29,0,5973,0,1,0),(365527,19,0,484,0,1,1)],
  [(116050,19,1,131,0,1,0),(206300,9,1,2831,0,149,0),(394972,29,0,66,0,1,1)],
  [(4976,49,0,685,0,1,0),(108816,19,0,332,0,1,1),(152180,29,1,1146,0,191,1),(243576,19,0,4,0,11,1),(386230,29,0,1826,0,1,0)],
  [(44225,4,0,131,0,1,0),(60339,34,0,781,0,1,0),(122838,34,0,713,0,1,0),(141799,34,0,917,0,1,0),(150844,24,0,695,0,1,0),(210395,9,1,2489,0,131,0),(229168,34,0,713,0,1,0)],
  [(5758,14,0,489,0,1,0),(91703,39,0,5459,0,1,0),(159715,34,0,113,0,23,0),(382223,34,1,9499,0,23,0)],
  [(28547,64,0,5239,0,1,1),(156422,19,1,737,0,1,1),(225060,34,0,19481,0,1,0),(277047,49,1,67,0,1,0),(277839,19,0,3884,0,1,1)],
  [(40197,19,0,8549,0,1,0),(51013,34,0,23,0,11,0),(65017,54,0,121,0,59,1),(160706,19,0,1,0,107,1),(271333,64,0,1,0,103,1)],
  [(169201,39,1,772,0,1,0),(198314,29,0,3,0,11,1),(206927,29,0,3,0,11,1),(243616,14,1,131,0,131,0),(327646,74,1,615,0,1,0)],
  [(94870,34,1,9499,0,23,0),(107674,49,1,106790,0,362,0),(113525,44,1,963,0,1,0),(248405,34,0,23,0,11,0),(302929,29,0,11,1,11,1)],
  [(12705,79,1,1936,0,121,0),(115522,24,0,4895,0,1,0),(118973,44,0,131,0,1,0),(209369,34,0,23,0,11,0),(334144,29,1,1146,0,191,1),(342293,29,1,222,0,1,0),(387583,14,1,173,0,173,0)],
  [(3966,39,1,15826,0,1,0),(62274,34,0,713,0,1,0),(99319,19,0,320947,0,1,0),(207119,24,0,695,0,1,0),(283337,34,0,8533,0,1,0),(347092,24,0,695,0,1,0)],
  [(147387,44,0,3,0,101,1),(159580,24,0,47615,0,1,0),(162751,9,1,274,0,274,0),(164063,34,0,713,0,1,0),(188058,54,1,4189,0,4189,0),(208586,74,1,67,0,67,0),(235600,64,0,13,1,1391,1),(329987,14,1,597,0,597,0),(374419,19,0,692,0,1,1),(378457,54,0,1,0,89,1)],
  [(101805,24,0,815,0,1,0),(113281,9,1,274,0,274,0),(137925,64,0,1,0,247,1),(139828,64,1,2147,0,1,0),(226133,34,0,23,0,11,0),(286526,49,1,67,0,1,0),(352564,59,0,764,0,3,0),(361262,9,1,167,0,167,0)],
  [(46519,19,1,44,0,11,0),(46585,19,1,44,0,11,0),(72125,34,0,23,0,11,0),(107127,9,0,278,0,1,0),(146130,44,0,12099,0,1,0),(193665,64,1,19,0,1,0),(250887,19,1,22378,0,1,1),(275297,19,1,44,0,11,0),(277784,4,0,131,0,1,0),(299412,9,0,386,0,1,0),(326546,19,1,44,0,11,0),(339551,19,0,4,1,236,1),(389467,34,1,3427,0,1,0)],
  [(7989,19,1,44,0,11,0),(9345,14,0,167,0,1,0),(80711,34,0,179,0,161,0),(135213,34,0,23,0,11,0),(156391,64,0,1919,0,1,0),(261600,29,1,22,0,11,0),(304442,59,1,7363,0,1,0)],
  [(15399,19,1,44,0,11,0),(71813,9,0,274,0,149,0),(77145,24,0,1727,0,1,0),(139111,29,1,22,0,1,0),(186733,34,0,1393,0,1,0),(196128,29,1,1182,0,1,0),(226884,44,1,167,0,1,0),(231561,14,1,151,0,1,0),(302788,64,1,19,0,1,0),(361883,29,1,22,0,1,0)],
  [(13512,4,0,199,0,1,0),(24875,64,0,247,0,1,1),(115068,44,0,131,0,1,0),(183923,29,0,222,1,13098,1),(298697,19,0,4,1,236,1),(328553,19,1,44,0,11,0),(392134,9,0,179,0,1,0)],
  [(54511,29,0,111,0,1,1),(66546,74,1,2055,0,1,0),(116625,19,0,4,1,236,1),(146669,14,1,131,0,131,0),(162921,19,0,4,1,692,1),(207672,19,0,4,1,388,1),(233563,19,0,4,1,236,1),(273634,74,0,1,1,5,1),(347585,19,0,151,0,1,0),(353650,19,1,167,0,1,1),(372018,34,0,113,0,23,0),(393996,39,0,1793,0,1,0)],
  [(8526,34,0,8533,0,1,0),(12361,14,1,173,0,173,0),(118768,29,0,489,0,2,1),(147040,14,0,139,0,1,0),(174031,34,0,320551,0,1,0),(257600,19,1,44,0,11,0),(396341,34,0,23,0,11,0)],
  [(378493,19,1,44,0,11,0),(380570,4,0,163,0,1,0),(383276,19,1,262,0,1,1)],
  [(15438,14,1,173,0,173,0),(74805,29,1,22,0,1,0),(97557,9,0,386,0,1,0),(156901,34,0,1529,0,1,0),(161867,79,0,64,0,11,1),(226088,24,0,695,0,1,0),(279988,19,0,332,0,1,1),(303316,24,0,4895,0,1,0),(322184,14,0,181,0,1,0),(345124,19,0,3058,0,1,0),(353086,39,0,584,0,1,0)],
  [(29422,69,0,7,0,41,1),(97347,79,0,5687,0,1,0),(180681,9,0,314,0,1,0),(184297,29,0,579,0,1,0),(199246,74,0,5,1,75,1),(227241,4,0,191,0,1,0),(235669,19,0,122,0,11,0),(304772,34,1,1337,0,191,0),(390328,29,1,158,0,2,0)],
  [(101617,39,0,584,0,1,0),(109476,29,0,3,0,11,1),(111438,74,0,5,1,75,1),(202836,19,1,596,0,149,0),(272928,9,0,197,0,1,0),(277219,34,0,37,0,31,0),(352969,54,1,67,0,67,0)],
  [(220246,84,1,151,0,1,0),(240583,29,1,249,0,1,0),(262452,19,0,4,0,11,1),(300776,4,0,131,0,1,0),(385046,19,1,12931,0,67,1)],
  [(23226,29,1,249,0,83,0),(53993,24,0,815,0,1,0),(56888,54,0,113,1,113,1),(178943,19,0,4,0,11,1),(195391,49,0,185,1,370,1),(326376,19,0,4,0,11,1),(372828,14,1,131,0,131,0),(385644,9,0,278,0,1,0)],
  [(30232,19,1,139,0,139,0),(64442,39,0,584,0,1,0),(107743,19,0,4,0,11,1),(142391,29,1,543,0,1,0),(214724,29,0,111,0,11,1),(293181,19,1,1639,0,11,0),(343251,34,1,4543,0,11,0),(357023,69,0,1,0,1169,1)],
  [(180182,59,1,519,0,1,1),(197017,24,0,815,0,1,0),(266971,19,0,4,0,11,1),(367632,19,0,4,0,11,1),(398840,14,1,597,0,597,0)],
  [(20964,29,1,22,0,11,0),(56920,44,1,447,0,1,0),(110303,9,1,3173,0,167,0),(120742,34,1,197,0,1,0),(144299,29,0,398,0,1,1),(203832,79,0,4,0,29,1),(211239,19,1,716,0,716,0),(212676,14,1,179,0,1,0),(217540,9,1,54511,0,1,0),(234864,19,0,4,0,11,1),(317128,29,1,22,0,11,0),(368974,19,0,398,0,1,0)],
  [(7785,29,0,62,1,62,1),(124605,34,1,1304437,0,1,0),(210367,9,1,149,0,149,0),(244896,29,1,22,0,1,0),(247232,19,0,236,0,1,1),(258454,49,1,214,0,1,0),(388518,34,0,1393,0,1,0)],
  [(33081,54,0,1,0,89,1),(60207,39,1,2332,0,1,0),(74309,34,1,1099,0,157,0),(265725,14,1,3973,0,1,0),(294930,54,1,59,0,59,0),(356516,49,0,185,1,370,1)],
  [(91142,34,0,371,0,37,0),(125295,4,0,163,0,1,0),(292727,19,0,236,0,1,1),(366844,14,0,447,0,1,0)],
  [(84063,74,1,465,0,1,0),(214242,14,0,447,0,1,0),(227703,24,0,695,0,1,0),(238021,79,0,1,0,11,1),(266695,24,0,58295,0,1,0),(304546,19,0,1177,0,1,0)],
  [(153976,29,0,869,0,1,0),(227258,9,0,386,0,1,0),(369881,19,0,151,0,1,0),(380492,14,1,471,0,471,0),(389659,24,0,6215,0,1,0)],
  [(69263,54,1,151,0,1,0),(95302,14,0,489,0,1,0),(130343,34,0,6391,0,1,0),(165512,44,0,1,0,447,1),(207553,19,0,236,0,1,1),(208712,69,0,1,1,94,1),(228980,29,0,453,0,1,1),(315243,14,1,137,0,1,0),(339597,19,1,412,0,1,0),(350464,34,1,803,0,11,0)],
  [(47975,24,0,191,0,1,0),(74666,44,0,591,0,1,1),(78583,44,0,963,0,1,1),(163612,29,1,942,0,157,0),(203089,44,1,4833,0,27,0),(245054,14,0,489,0,1,0)],
  [(14992,79,1,58,0,1,0),(142819,14,0,489,0,1,0),(175747,19,1,737,0,1,1),(223383,19,0,236,0,1,1),(355034,49,1,4625,0,4625,0),(360382,14,0,181,0,1,0)],
  [(55215,24,0,1271,0,1,0),(86886,19,1,44,0,11,0),(153178,29,1,22,0,11,0),(192269,4,0,191,0,1,0),(243543,29,1,358,0,1,0),(255889,54,0,5687,0,1,1),(287085,9,0,197,0,1,0),(293373,29,0,453,0,11,0)],
  [(35599,19,1,716,0,179,0),(63002,19,0,12463,0,1,0),(72020,44,1,233803,0,1,0),(104198,39,0,16808,0,1,0),(160880,19,1,44,0,11,0),(218267,19,1,44,0,11,0),(324134,14,0,447,0,1,0),(391042,19,1,548,0,548,0)],
  [(21987,44,0,111,0,1,1),(157004,64,1,19,0,1,0),(235106,14,1,396111,0,471,0),(241792,19,1,332,0,1,0),(353205,29,1,121,0,11,0)],
  [(121595,54,0,179,0,1,1),(147390,29,1,186,0,186,0),(156968,29,0,10758,0,1,0),(188007,4,0,163,0,1,0),(189456,19,0,14884,0,1,1),(212313,14,1,173,0,173,0),(245896,49,0,37,1,1850,1),(303722,9,0,197,0,1,0),(364533,19,0,42244,0,1,1)],
  [(36061,29,0,11,1,11,1),(78403,59,0,62884,0,1,1),(82319,9,1,167,0,167,0),(197406,24,0,671,0,1,0),(271959,34,0,8897,0,11,0),(341748,14,0,167,0,1,0),(355419,54,1,61,0,1,0)],
  [(28727,29,0,66,0,1,1),(222298,59,1,14134,0,1,0),(241019,44,1,603,0,1,0),(281246,34,1,4543,0,11,0),(347281,4,0,151,0,1,0)],
  [(117162,44,1,411,0,137,0),(221043,14,0,139,0,1,0),(276090,29,1,166,0,1,0),(296481,49,1,15355,0,1,0),(314315,29,0,186,1,186,1),(378153,29,1,978,0,1,0)],
  [(34193,59,0,4,0,489,1),(78844,29,1,30003,0,73,0),(178271,59,1,218,0,1,0),(384124,34,0,407,0,1,0)],
  [(99741,69,0,707,0,1,1),(133873,34,1,6623,0,1,0),(137579,19,1,596,0,298,0),(152166,49,1,410,0,1,0),(197717,49,1,6437,0,1,0),(198047,74,0,3,0,11,1),(316581,89,0,33,0,1,1),(374959,54,1,167,0,167,0)],
  [(19731,34,1,3157,0,287,0),(95379,69,0,7,0,41,1),(176735,49,0,185,1,370,1),(233517,14,0,489,0,1,0),(293383,54,0,1,0,197,1),(301908,39,0,163,0,32,0),(325433,69,0,3478,1,3478,1),(345795,74,0,3,1,15,1),(373967,19,1,278,0,139,0)],
  [(65384,9,1,149,0,149,0),(119628,74,0,3,1,15,1),(123040,14,0,573,0,1,0),(150980,74,1,141,0,3,0),(244742,54,0,71,0,1,1),(290171,34,0,763,0,53,0),(306528,19,0,3058,0,1,0),(320486,29,1,186,0,186,0),(373084,29,0,3,0,11,1)],
  [(3404,49,1,202,0,101,0),(15912,74,0,155,0,3,1),(17035,49,0,185,1,370,1),(29509,19,0,151,0,1,0),(114086,39,0,179,0,16,0),(115774,9,1,151,0,1,0),(128185,29,1,242,0,11,1),(139630,74,0,517,0,1,0),(204960,34,0,5983,0,1,0),(216442,74,0,1,1,5,1),(382730,49,0,635,0,2,0)],
  [(26464,9,1,131,0,131,0),(34361,29,1,197,0,1,1),(88299,24,0,191,0,1,0),(173621,39,0,163,0,32,0),(221692,49,1,358,0,179,1)],
  [(41360,59,0,1002,0,1,0),(99228,64,1,10881403,0,1,0),(139755,24,0,9455,0,1,0),(186186,44,0,700699,0,1,0),(268863,49,1,173,0,173,1),(277104,29,1,222,0,111,0),(364344,14,1,597,0,597,0),(386743,74,0,5,0,393,1)],
  [(123467,44,1,1269,0,27,0),(188364,39,1,65852,0,101,0),(262925,44,1,167,0,1,1)],
  [(46447,49,1,410,0,1,0),(83432,24,0,815,0,1,0),(87623,74,0,1,1,15,1),(390440,9,1,274,0,274,0)],
  [(103149,34,0,407,0,1,0),(137228,14,0,181,0,1,0),(248849,59,0,1,0,426,1),(348229,39,0,7526,0,1,0)],
  [(26379,19,1,11,0,1,0),(110242,14,1,131,0,131,0),(140730,29,0,579,0,1,0),(152283,4,0,139,0,1,0),(154120,34,1,803,0,11,0),(189233,24,0,815,0,1,0),(233438,29,1,1298,0,1,0),(236771,29,1,22,0,1,0),(238369,44,1,183,0,61,0),(377368,74,0,15,0,19,1),(383636,9,1,382,0,382,0),(389127,34,0,917,0,1,0)],
  [(30773,54,1,913,0,913,0),(43895,14,0,447,0,1,0),(54633,19,0,12463,0,1,0),(85706,39,0,25856,0,1,0),(116256,49,1,67,0,1,0),(127179,49,1,171175,0,1,0),(170057,49,1,67,0,1,0),(204586,9,0,278,0,1,0),(227508,34,0,371,0,37,0),(245759,14,1,3973,0,1,0),(399214,49,1,410,0,1,0)],
  [(98481,74,1,475,0,95,1),(135151,29,0,3,0,11,1),(160303,64,0,71,1,28613,1),(249925,29,0,3,0,11,1)],
  [(42640,14,0,489,0,1,0),(100059,49,0,37,1,1850,1),(168501,49,1,410,0,1,0),(216996,14,1,471,0,471,0),(288664,54,0,103,1,103,1),(370560,49,1,398,0,199,0)],
  [(15626,54,1,121,0,121,0),(20377,64,0,13,1,559,1),(119330,29,0,66,0,1,1),(148582,74,1,57,0,3,0),(166303,4,0,131,0,1,0),(171852,24,0,671,0,1,0),(172015,54,0,71,0,1,1),(261874,24,0,1271,0,1,0),(346506,49,1,410,0,1,0),(373221,29,0,66,0,1,1)],
  [(96307,49,1,410,0,1,0),(217549,99,1,310,0,31,0),(396266,29,0,186,1,186,1)],
  [(5918,34,0,1903,0,1,0),(69886,34,1,1099,0,157,0),(180169,19,1,83,0,83,0),(203775,44,1,81,0,27,0),(260118,44,0,2727,0,1,0),(279463,44,0,13199,0,1,0)],
  [(77399,19,0,11,0,8,0),(77826,34,0,23,0,11,0),(85903,24,1,31,0,1,0),(89489,34,0,3841,0,1,0),(103929,34,0,23,0,11,0),(152079,14,1,597,0,597,0),(241454,49,1,51035,0,173,1),(320533,74,0,25,1,6675,1),(334379,19,1,142552,0,8,0)],
  [(77694,29,0,66,0,1,1),(119596,34,0,23,0,11,0),(122622,14,1,471,0,471,0),(184559,14,1,173,0,173,0),(204673,34,0,79,0,23,0),(209654,19,1,47336,0,244,0),(272988,29,0,66,0,1,1),(349661,34,0,23,0,11,0),(364798,74,0,415,0,31,1)],
  [(141032,24,1,55,0,1,0),(193983,19,0,11,0,8,0),(252207,59,0,1,0,8,1),(369337,24,1,55,0,1,0),(376047,24,1,55,0,1,0),(397635,34,0,19481,0,1,0)],
  [(37159,14,1,193,0,1,0),(66726,49,0,19795,0,1,0),(86943,24,1,31,0,1,0),(91128,19,0,398,0,1,0),(112435,24,1,55,0,1,0),(146663,24,0,3239,0,1,0),(163218,34,0,917,0,1,0),(255581,19,0,512,0,1,0),(300775,24,1,655,0,1,0),(304118,19,0,11,0,8,0),(309987,19,0,664,0,1,0)],
  [(73352,49,1,358,0,179,1),(142962,19,1,824,0,206,0),(174510,24,0,6215,0,1,0),(242149,14,0,139,0,1,0),(309879,29,1,22,0,11,0)],
  [(440,59,0,2416,0,3,0),(139457,19,0,11,0,8,0),(164293,34,0,23,0,11,0),(195266,4,0,139,0,1,0),(225708,19,0,11,0,8,0),(239651,19,1,32,0,32,0),(267484,34,0,23,0,11,0),(307032,34,0,713,0,1,0),(394845,34,0,8533,0,1,0)],
  [(39014,24,1,4015,0,1,0),(71415,19,1,1552,0,1552,0),(120255,34,0,23,0,11,0),(133306,24,1,79,0,1,0),(178854,19,0,11,0,8,0),(319105,19,0,664,0,1,0),(366108,49,1,79,0,79,0)],
  [(99677,24,1,4495,0,1,0),(169356,19,1,32,0,32,0),(236793,9,1,7258,0,382,0),(237223,19,0,968,0,1,0),(241899,9,0,386,0,1,0),(314279,49,1,202,0,101,0),(321321,24,0,2255,0,1,0),(351937,29,0,3,0,11,1),(353958,24,1,319,0,1,0),(382753,19,0,1177,0,1,0)],
  [(170606,19,0,968,0,1,0),(192000,59,0,8,1,64,1),(227941,24,1,55,0,1,0),(242217,4,0,139,0,1,0),(330398,19,1,1192,0,149,0),(349931,14,0,447,0,1,0)],
  [(70116,19,0,398,0,1,0),(89672,29,0,327,0,1,1),(129875,54,1,517,0,517,1),(238688,19,0,11,0,8,0),(250907,34,0,19481,0,1,0),(362161,14,1,151,0,1,0),(367751,19,0,11,0,8,0),(389721,24,1,55,0,1,0),(390280,69,1,1169,0,1169,0)],
  [(44421,34,0,713,0,1,0),(71833,19,1,1648,0,16,0),(94548,34,0,713,0,1,0),(125875,19,0,11,0,8,0),(230279,19,1,12416,0,8,0),(256314,19,0,151,0,1,0),(267044,4,0,131,0,1,0),(302764,34,0,23,0,11,0),(325297,9,1,346,0,346,0),(339914,49,1,655,0,1,0),(352892,59,0,1,0,8,1),(357623,19,0,512,0,1,0)],
  [(31707,19,0,11,0,8,0),(79910,39,0,2222,0,1,0),(102113,39,0,7526,0,1,0),(107817,19,1,60454,0,1,0),(118256,94,1,1387,0,1,0),(181349,34,0,23,0,11,0),(245227,54,1,913,0,913,0),(261221,54,0,2321,0,1,0)],
  [(11269,14,1,193,0,1,0),(118511,24,0,3239,0,1,0),(279207,14,0,447,0,1,0),(398097,19,0,1576,0,1,0)],
  [(204,19,1,128,0,16,0),(35401,19,0,11,0,8,0),(199047,49,0,185,1,370,1),(201777,4,0,139,0,1,0),(328983,24,1,389455,0,1,0)],
  [(176999,19,0,11,0,8,0),(370213,14,0,489,0,1,0),(374213,29,0,869,0,1,0)],
  [(44711,24,1,3103,0,1,0),(87076,59,1,96,0,1,0),(90226,24,1,319,0,1,0),(93356,9,1,167,0,167,0),(100553,34,0,917,0,1,0),(149347,39,0,18602,0,1,0),(248731,29,1,597,0,597,0),(269254,29,0,3,0,11,1),(276156,19,0,11,0,8,0),(282864,19,1,278,0,139,0),(294741,9,1,346,0,346,0),(327383,19,0,14344,0,1,0),(331511,24,1,319,0,1,0)],
  [(66315,24,1,895,0,1,0),(102147,54,0,61,0,137,1),(135118,74,0,3,0,19,1),(156759,24,1,485815,0,1,0),(160659,34,0,713,0,1,0),(236798,4,0,131,0,1,0)],
  [(28872,29,1,186,0,186,0),(56186,19,1,1474,0,1,0),(74346,24,1,11455,0,1,0),(155860,24,1,319,0,1,0),(268371,14,1,131,0,131,0),(315872,34,0,23,0,11,0),(350736,9,0,314,0,1,0)],
  [(63601,29,0,11,1,11,1),(217892,19,0,151,0,1,0),(254270,64,0,13,1,1703,1),(261508,4,0,191,0,1,0),(399665,14,0,167,0,1,0)],
  [(76152,24,1,55,0,1,0),(111242,9,0,386,0,1,0),(160574,19,1,11,0,1,0),(244538,9,1,151,0,1,0),(285381,24,1,31,0,1,0),(312683,9,1,346,0,346,0),(380762,4,0,151,0,1,0)],
  [(53251,34,0,713,0,1,0),(56736,24,1,895,0,1,0),(151714,14,1,597,0,597,0),(221274,64,0,1,0,67,1),(295440,24,1,55,0,1,0),(301232,29,0,471,0,2,1),(341285,19,0,968,0,1,0),(372647,14,0,181,0,1,0),(399404,24,0,695,0,1,0)],
  [(154429,14,0,447,0,1,0),(299873,9,0,278,0,1,0),(340200,34,1,9499,0,23,0),(379810,19,1,11,0,1,0)],
  [(127462,34,0,1393,0,1,0),(138665,19,1,163,0,1,0),(247898,9,0,179,0,1,0),(282823,34,0,23,0,11,0),(286079,34,0,23,0,11,0),(336769,9,1,27886,0,382,0),(338539,29,0,166,0,1,1),(363070,19,1,11,0,1,0)],
  [(15863,14,1,471,0,471,0),(56054,19,1,128,0,16,1),(127455,9,0,278,0,1,0),(213728,34,0,23,0,11,0),(256047,19,1,11,0,1,0),(272141,49,1,410,0,1,0),(327129,19,1,11,0,1,0),(391315,14,1,22733,0,1,0)],
  [(40839,24,0,695,0,1,0),(139058,14,0,167,0,1,0),(141008,59,1,31,0,1,0),(160800,54,1,151,0,1,1),(194446,19,1,1952,0,16,0),(268565,74,0,15,1,75,1),(300258,19,1,64,0,32,0)]
]
private def certChunk9 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(61902,14,1,173,0,173,0),(118913,29,1,186,0,62,0),(136303,49,1,67,0,1,0),(194550,19,0,11,0,8,0),(254696,34,1,803,0,11,0),(293375,49,1,410,0,1,0),(330480,24,1,55,0,1,0),(374378,19,0,11,0,8,0)],
  [(76276,9,0,386,0,1,0),(96401,24,1,31,0,1,0),(116396,19,1,1888,0,32,0),(169768,19,1,64,0,32,0),(187277,49,1,214,0,1,0),(229773,74,1,27213,0,141,1),(243084,29,0,186,1,186,1),(263336,19,0,968,0,1,0),(329117,44,1,167,0,1,1),(385371,39,0,2222,0,1,0)],
  [(135968,44,1,71239023,0,1,0),(236788,24,1,583,0,1,0),(240627,19,1,64,0,32,0),(244275,4,0,179,0,1,0),(337182,19,0,11,0,8,0),(354150,44,1,5211,0,1,0),(384697,74,0,3403,0,1,0)],
  [(33723,29,1,22,0,11,0),(174996,19,1,128,0,16,0),(187091,49,1,3175,0,1,1),(251127,29,0,4107,0,11,0),(331795,19,0,11,0,8,0)],
  [(24834,44,1,603,0,1,0),(73103,24,1,655,0,1,0),(105311,54,1,139,0,139,0),(132562,24,1,55,0,1,0),(164842,24,1,31,0,1,0),(246465,24,1,31,0,1,0),(310614,19,1,128,0,16,0),(314882,24,1,31,0,1,0),(321039,29,1,22,0,1,0)],
  [(133792,24,0,695,0,1,0),(235326,19,1,2384,0,8,0),(291136,14,0,573,0,1,0),(319950,19,0,11,0,8,0),(327604,19,1,8768,0,8,0)],
  [(142100,29,0,3,0,11,1),(143170,49,1,2825,0,113,1),(156441,24,1,319,0,1,0),(200933,19,0,11,0,8,0),(203728,99,0,4,1,40,1),(374112,29,0,3,0,11,1)],
  [(29190,34,1,3157,0,287,0),(304488,19,1,524,0,1,0),(317591,4,0,151,0,1,0),(317874,19,0,139,0,16,1),(350765,24,0,695,0,1,0)],
  [(14148,19,1,11,0,1,0),(160768,19,1,256,0,8,1),(230755,19,1,334,0,1,0),(234609,54,0,1133,0,1,0),(346303,24,1,31,0,1,0)],
  [(69877,19,0,968,0,1,0),(108416,19,0,1576,0,1,0),(123079,9,1,131,0,131,0)],
  [(45558,19,0,512,0,1,0),(49943,19,1,824,0,412,1),(52853,54,1,103,0,103,0),(156605,54,0,67,1,67,1),(179672,29,1,139,0,1,0),(182211,59,0,16,0,3,1),(296706,19,1,1888,0,32,1),(323044,14,0,181,0,1,0),(375568,24,1,8215,0,1,0)],
  [(82139,24,1,55,0,1,0),(205898,39,1,2332,0,1,0),(254361,9,1,149,0,149,0),(304551,24,0,2759,0,1,0),(358765,34,1,197,0,1,0),(367793,19,0,151,0,1,0),(375344,24,1,55,0,1,0),(386190,14,0,139,0,1,0),(399049,24,1,55,0,1,0)],
  [(5652,24,1,55,0,1,0),(50365,9,0,314,0,1,0),(125911,54,1,113,0,113,0),(131440,19,1,256,0,8,1),(171869,19,1,1192,0,149,1),(174817,14,0,181,0,1,0),(194910,29,1,22,0,1,0),(201947,24,1,55,0,1,0),(366414,19,1,2192,0,1096,1)],
  [(7756,19,1,11,0,1,0),(46606,19,1,64,0,32,1),(67760,59,0,12,1,24,1),(74683,24,1,55,0,1,0),(99100,14,1,3973,0,1,0),(110452,19,1,11,0,1,0),(330461,14,1,5597,0,1,0),(386442,19,1,11,0,1,0),(394035,14,1,13659,0,471,0)],
  [(99190,74,1,95,0,95,0),(174827,4,0,199,0,1,0),(260066,19,1,11,0,1,0),(319070,14,1,137,0,1,0),(396189,24,0,815,0,1,0)],
  [(32170,19,1,944,0,944,0),(47053,29,0,66,0,1,1),(70423,39,0,3938,0,1,0),(72733,59,0,8,1,16,1),(132671,19,0,11,0,8,0),(219038,4,0,151,0,1,0),(375453,29,0,362,1,362,1)],
  [(74988,9,1,312721,0,1,0),(223603,9,1,7258,0,382,0)],
  [(33808,49,0,1910,0,1,0),(74694,19,0,512,0,1,0),(139814,9,0,386,0,1,0),(142473,29,0,1507,0,1,0),(162853,24,1,55,0,1,0),(179320,19,1,944,0,944,0),(298941,24,1,535,0,1,0)],
  [(42998,49,1,67,0,1,0),(83311,19,1,128,0,8,0),(104479,19,0,512,0,1,0),(178771,19,1,32,0,32,0),(184500,54,1,151,0,1,0),(253229,19,0,11,0,8,0),(336829,14,1,137,0,1,0)],
  [(82615,19,0,11,0,8,0),(98783,9,0,197,0,1,0),(196603,19,1,139,0,139,0),(201586,29,1,341,0,1,0),(303637,14,1,137,0,1,0),(305753,19,1,64,0,16,0)],
  [(2440,44,0,111,0,1,1),(42320,24,1,1903,0,1,0),(81428,9,0,278,0,1,0),(140330,24,1,55,0,1,0),(140919,19,0,512,0,1,0),(342759,19,1,128,0,8,0),(359875,19,1,32,0,32,0)],
  [(29871,24,1,319,0,1,0),(141088,44,0,1269,0,139,0),(173319,19,0,11,0,8,0),(225295,99,0,4,1,40,1),(295231,14,0,181,0,1,0),(295815,19,0,11,0,8,0)],
  [(121634,19,1,824,0,206,0),(186483,24,1,4015,0,1,0),(211407,29,0,579,0,1,0),(347642,9,1,2869,0,1,0)],
  [(1659,19,0,11,0,8,0),(37000,19,1,368,0,184,0),(171035,34,0,407,0,1,0),(227610,19,0,11,0,8,0),(337305,9,0,197,0,1,0)],
  [(99187,19,0,184,0,139,0),(114369,4,0,131,0,1,0),(149156,19,1,4232,0,92,0),(164395,4,0,139,0,1,0),(167463,19,1,368,0,184,0),(196767,19,1,368,0,184,0),(279886,44,0,963,0,1,1),(375090,14,1,597,0,597,0),(398455,19,1,368,0,184,0)],
  [(214052,19,1,368,0,184,0),(268028,19,1,368,0,184,0),(272249,29,1,22,0,11,0),(345471,9,0,197,0,1,0),(358274,19,0,664,0,1,0),(400088,19,1,368,0,184,0)],
  [(6818,19,1,22448,0,8,0),(13827,19,0,11,0,8,0),(67928,19,1,736,0,16,0),(162788,19,0,2944,0,1,0),(174411,9,0,314,0,1,0),(297658,19,1,8464,0,8,0),(301764,19,0,2944,0,1,0)],
  [(60034,19,1,1472,0,8,0),(228343,69,0,137,0,1,0),(297444,19,1,368,0,184,0)],
  [(100860,24,1,319,0,1,0),(214430,34,0,407,0,1,0),(331211,19,1,368,0,184,0)],
  [(86425,24,0,26855,0,1,0),(137855,19,0,11,0,8,0),(150849,24,1,55,0,1,0),(193164,19,1,736,0,16,0),(212903,9,1,167,0,167,0),(328664,19,0,512,0,1,0),(378481,49,1,67,0,1,0),(390448,9,0,314,0,1,0),(394348,14,0,489,0,1,0),(399048,19,0,2944,0,1,0)],
  [(67107,19,0,512,0,1,0),(79050,64,0,166907,0,1,1),(92659,19,0,968,0,1,0),(116051,19,0,2944,0,1,0),(247864,29,1,5181,0,1,0),(268508,24,1,535,0,1,0),(294545,19,1,368,0,184,0),(322636,19,0,11,0,8,0),(370773,19,1,262,0,1,0)],
  [(53219,34,1,12191,0,73,0),(62039,24,1,775,0,1,0),(134861,24,0,36695,0,1,0),(229096,19,1,368,0,184,1),(285242,19,1,1472,0,8,1)],
  [(86002,19,0,398,0,1,0),(206198,9,1,382,0,382,0),(321027,4,0,199,0,1,0),(350260,29,0,173,0,1,0)],
  [(37233,24,1,583,0,1,0),(75861,74,1,19,0,1,0),(95255,19,1,11,0,1,0),(170633,24,1,31,0,1,0),(224659,19,1,11,0,1,0),(310487,4,0,151,0,1,0),(351998,14,0,489,0,1,0),(352416,19,1,1472,0,8,1)],
  [(43952,19,0,193,0,8,1),(55133,19,1,368,0,184,1),(65902,24,0,4895,0,1,0),(161952,89,0,9,1,81,1),(163879,19,1,736,0,16,1),(205946,59,1,128,0,1,0),(263539,19,0,2944,0,1,0),(319163,19,0,4768,0,1,0),(395069,14,1,179,0,1,0)],
  [(6150,14,0,573,0,1,0),(26985,19,0,27416,0,1,0),(38232,19,1,736,0,16,1),(49150,19,1,163,0,1,0),(104192,19,0,37904,0,1,0),(119670,19,0,968,0,1,0),(129593,24,0,815,0,1,0),(189862,19,1,368,0,184,1),(201213,14,1,471,0,471,0),(255122,14,1,131,0,131,0),(260237,19,0,1118168,0,1,0),(312690,4,0,167,0,1,0),(335050,19,0,968,0,1,0),(357389,34,1,2101,0,1,0),(373439,24,1,199,0,1,0)],
  [(64702,14,1,131,0,131,0),(325149,19,1,10856,0,184,1),(374916,14,1,173,0,173,0)],
  [(45,14,0,503,0,1,0),(58060,19,0,86848,0,1,0),(123939,4,0,131,0,1,0),(192306,19,1,368,0,184,1),(275826,19,1,368,0,184,1),(348042,19,1,368,0,184,1),(357762,19,1,368,0,184,1)],
  [(20296,29,0,3,0,11,1),(45436,19,1,11,0,1,0),(101250,19,0,664,0,1,0),(151422,19,1,1088728,0,8,1),(179406,14,1,193,0,1,0),(236872,19,0,664,0,1,0),(283817,19,1,11,0,1,0),(288649,19,1,368,0,184,1)],
  [(28360,24,1,55,0,1,0),(67212,24,1,55,0,1,0),(186151,49,1,79,0,79,0),(300789,29,1,66,0,1,0),(358707,29,1,37,0,1,0),(380919,19,1,131,0,1,0)],
  [(138480,59,0,471,0,1,0),(160853,19,1,32,0,32,0),(338550,59,0,6,1,48,1)],
  [(21109,44,0,3,0,61,1),(34252,19,1,64,0,16,0),(51798,19,0,11,0,8,0),(53645,44,1,167,0,1,0),(111784,19,1,32,0,32,0),(308541,24,1,55,0,1,0),(361998,19,0,11,0,8,0)],
  [(90381,14,0,139,0,1,0),(136780,14,0,489,0,1,0),(163067,9,0,314,0,1,0),(165259,19,1,824,0,206,0),(210334,19,1,32,0,32,0),(227906,4,0,199,0,1,0),(343280,9,1,2489,0,131,0),(366140,19,0,11,0,8,0)],
  [(73934,24,1,4495,0,1,0),(135573,19,1,128,0,8,0),(358752,59,0,32,0,3,1)],
  [(27910,24,1,535,0,1,0),(139296,19,1,64,0,16,0),(140439,9,0,197,0,1,0),(169697,34,1,3157,0,287,0),(273589,9,0,179,0,1,0),(278781,29,0,579,0,1,0),(295669,19,1,488,0,488,0),(374958,34,1,1337,0,191,0)],
  [(7692,24,1,31,0,1,0),(78419,19,0,256,0,1,1),(102800,19,0,11,0,8,0),(205990,29,0,11222,0,1,0),(216364,19,0,11,0,8,0)],
  [(17278,19,0,512,0,1,0),(197645,19,0,11,0,8,0),(271542,19,1,64,0,16,0),(313025,49,1,386,0,193,0)],
  [(1348,59,0,111,1,3552,1),(3677,19,1,32,0,32,0),(14763,49,0,185,1,370,1),(28587,24,1,31,0,1,0),(66674,24,1,55,0,1,0),(255027,4,0,139,0,1,0),(257377,19,1,64,0,16,0),(394141,19,0,11,0,8,0),(395657,19,0,512,0,1,0)],
  [(51838,24,1,14575,0,1,0),(91345,19,0,193,0,16,0),(197662,19,0,11,0,8,0),(282845,54,0,8909,0,1,0)],
  [(78627,19,1,1888,0,32,0),(155129,19,0,151,0,1,0),(169366,24,1,1903,0,1,0),(175579,49,1,410,0,1,0),(207873,59,0,4,1,8,1),(247332,19,0,664,0,1,0),(400661,29,0,166,0,1,1)],
  [(138257,19,1,64,0,32,0),(141276,19,0,968,0,1,0),(148964,49,1,214,0,1,0),(152230,49,1,410,0,1,0),(385971,19,0,11,0,8,0)],
  [(118480,29,0,222,1,222,1),(158452,29,1,139,0,1,1),(195622,14,0,447,0,1,0),(197116,34,1,622391,0,11,0),(243030,34,0,407,0,1,0),(278870,19,0,11,0,8,0),(340987,19,0,11,0,8,0),(344510,24,1,55,0,1,0)],
  [(31868,9,0,278,0,1,0),(44496,19,0,11,0,8,0),(65270,29,0,3,0,11,1),(79804,44,1,81,0,27,0),(96074,19,1,256,0,8,0),(211928,24,1,4495,0,1,0),(255565,54,0,67,1,67,1),(271647,59,0,1,0,8,1),(306946,19,1,64,0,32,0),(318592,9,1,131,0,131,0),(322577,24,1,3799,0,1,0),(366931,9,1,131,0,131,0),(368468,9,1,151,0,1,0)],
  [(139294,19,0,664,0,1,0),(248539,24,0,815,0,1,0),(267371,19,0,4616,0,1,0),(302006,29,0,11,1,11,1),(304300,49,1,410,0,1,0)],
  [(1671,59,0,3,1,96,1),(124628,19,0,11,0,8,0),(136792,4,0,131,0,1,0),(218024,19,1,128,0,16,0),(302650,9,0,197,0,1,0),(336887,24,1,55,0,1,0),(363185,19,0,11,0,8,0),(365848,19,0,512,0,1,0)],
  [(30911,9,0,314,0,1,0),(137841,49,1,2075,0,83,1)],
  [(270951,34,1,52451,0,7493,0),(286818,19,0,11,0,8,0),(306313,24,1,55,0,1,0),(360725,44,1,167,0,1,1),(375572,19,0,664,0,1,0)],
  [(178,49,1,202,0,101,0),(169547,24,1,583,0,1,0),(220573,19,1,11,0,1,0),(255405,29,1,242,0,11,0),(389202,54,0,737,0,1,1)],
  [(17479,34,0,371,0,173,0),(118034,14,1,471,0,471,0),(174308,9,1,151,0,1,0),(189963,24,1,55,0,1,0),(258130,4,0,139,0,1,0),(318242,19,1,11,0,1,0),(353126,19,1,256,0,8,1),(381850,24,1,79,0,1,0)],
  [(16854,19,0,664,0,1,0),(184683,19,1,11,0,1,0),(202129,19,0,512,0,1,0),(225789,24,0,695,0,1,0)],
  [(36281,19,0,151,0,1,0),(68701,29,1,22,0,1,0),(119054,24,1,103,0,1,0),(129534,44,1,31,0,1,0),(139846,24,1,55,0,1,0),(164346,24,0,695,0,1,0),(179037,29,0,62,1,62,1),(265682,29,0,62,1,62,1),(277982,4,0,191,0,1,0),(290604,29,1,22,0,1,0),(356450,29,1,341,0,1,0),(385718,24,1,55,0,1,0)],
  [(122426,54,1,61,0,1,0),(159889,19,1,3776,0,16,1),(222347,34,1,1331,0,121,0),(229417,14,1,3973,0,1,0),(268896,44,0,27939,0,1,0),(400354,24,1,1111,0,1,0)],
  [(82108,19,1,64,0,32,1),(142933,74,1,4731,0,3,1),(285756,4,0,167,0,1,0),(295250,19,0,664,0,1,0),(317965,19,1,824,0,412,1),(358267,4,0,179,0,1,0)],
  [(11518,49,1,214,0,1,0),(151850,9,0,179,0,1,0),(152044,64,0,13,0,71,1),(179940,39,1,8299,0,1,0),(210321,44,0,291,0,149,0),(387954,14,1,137,0,1,0)],
  [(82952,29,0,66,0,1,1),(91602,19,0,664,0,1,0),(120088,29,0,66,0,1,1),(155728,24,1,199,0,1,0),(220991,29,0,66,0,1,1),(291694,59,0,4,1,8,1),(298571,19,1,163,0,1,0),(346487,24,1,55,0,1,0)],
  [(5845,9,0,278,0,1,0),(24285,14,1,151,0,1,0),(74133,19,0,4768,0,1,0),(136233,19,1,11,0,1,0),(168744,14,1,173,0,173,0),(176150,34,0,407,0,1,0),(233663,24,1,55,0,1,0),(272664,29,0,186,1,186,1),(349225,24,1,79,0,1,0),(350393,14,0,447,0,1,0),(356739,19,1,11,0,1,0)],
  [(78309,34,0,713,0,1,0),(226712,19,1,716,0,716,0),(258277,34,0,1393,0,1,0),(374902,29,0,985,0,1,0)],
  [(13310,29,1,1095,0,5,0),(217316,14,1,179,0,1,0),(239588,29,1,110,0,1,0),(264734,9,1,2831,0,149,0),(281405,29,1,310,0,310,0),(360002,29,1,75,0,15,0)],
  [(86261,19,1,262,0,1,1),(97314,44,0,963,0,1,1),(123164,39,0,584,0,1,0),(198962,29,1,75,0,15,1),(262704,9,1,274,0,274,0),(273894,34,0,23,0,11,0)],
  [(47265,29,0,1245,0,2,0),(58445,24,0,1199,0,1,0),(118886,54,0,5,1,5,1),(211859,4,0,199,0,1,0),(361590,109,1,17666,0,146,0)],
  [(41623,29,1,110,0,1,1),(176137,89,1,11358,0,1,0),(238358,29,1,110,0,1,1),(245112,9,0,197,0,1,0),(284760,4,0,167,0,1,0),(313472,34,0,3127,0,1,0),(353297,19,1,167,0,1,1),(376477,29,0,302,0,15,1)],
  [(31764,19,0,3674,0,1,1),(71517,29,1,169035,0,1,0),(92727,49,1,4958,0,37,1),(135046,29,0,375,0,2,0),(149767,29,1,110,0,1,0),(168332,9,0,386,0,1,0),(251193,54,0,5,1,5,1),(329809,19,0,103,0,11,0)],
  [(130103,24,0,671,0,1,0),(225542,29,1,110,0,1,1),(332162,4,0,131,0,1,0),(393528,14,1,173,0,173,0),(397904,34,0,23,0,11,0)],
  [(96233,4,0,163,0,1,0),(151488,29,1,75,0,15,0),(391282,9,1,19519,0,1,0),(392055,34,0,23,0,11,0)],
  [(13932,29,1,110,0,1,1),(32264,34,1,1679,0,23,0),(177249,29,1,6490,0,1,1),(184374,54,1,25,0,1,0),(186742,24,0,162719,0,1,0),(195748,9,0,197,0,1,0),(215304,19,1,34933,0,1,0),(224409,34,0,23,0,11,0),(305627,29,1,2445,0,2445,1),(349451,44,0,1,0,963,1),(352592,34,0,23,0,11,0)],
  [(63432,14,0,489,0,1,0),(86824,19,1,524,0,1,0),(129086,34,0,23,0,11,0),(217296,34,0,713,0,1,0),(237650,9,0,314,0,1,0),(251216,14,1,137,0,1,0),(311353,29,1,110,0,1,0),(363565,14,1,131,0,131,0)],
  [(258848,49,1,107,0,107,0)],
  [(101064,29,1,110,0,1,0),(119472,34,0,287401,0,1,0),(198903,29,1,310,0,310,0),(317596,9,1,346,0,346,0),(358304,54,1,5,0,5,0)],
  [(10908,29,0,62,0,5,1),(33633,14,0,489,0,1,0),(289910,29,1,75,0,15,1),(392561,34,0,1043,0,11,0)],
  [(5353,44,0,111,0,1,1),(35362,29,1,75,0,15,0),(144856,29,0,111,0,5,0),(360566,14,1,193,0,1,0),(363480,54,1,545,0,5,0),(367976,14,0,139,0,1,0)],
  [(7622,9,1,2831,0,149,0),(14954,19,0,274,0,163,0),(60620,29,1,6490,0,1,1),(96546,14,1,137,0,1,0),(108852,39,0,101,0,16,0),(125579,44,0,26487,0,1,0),(268172,14,0,489,0,1,0),(327242,39,0,49256,0,1,0)],
  [(1428,44,0,14823,0,1,1),(138212,19,0,4,0,11,1),(193969,29,0,13425,0,2,0),(222385,49,1,17818,0,118,0),(369387,54,0,1133,0,1,0)],
  [(3148,54,1,5,0,5,0),(38662,29,0,314,0,1,1),(60909,29,1,75,0,15,1),(205785,29,1,110,0,1,1),(217471,14,0,139,0,1,0),(258898,54,1,5,0,5,0),(260901,4,0,179,0,1,0),(287020,19,1,716,0,1,0),(388235,19,1,298,0,1,0)],
  [(13967,4,0,179,0,1,0),(97321,29,1,75,0,15,0),(112953,29,1,310,0,310,0),(146658,19,1,278,0,139,1),(175069,44,0,2727,0,1,0),(227873,19,0,236,0,1,1),(336575,9,1,149,0,149,0),(387186,29,1,75,0,15,0)],
  [(68623,29,1,110,0,1,1),(101948,54,1,5,0,5,0),(111042,54,0,1,1,25,1),(160707,29,0,111,0,1,1),(230483,39,0,3938,0,1,0),(236728,49,1,107,0,107,0),(288923,49,0,193,0,101,0),(313784,54,1,5,0,5,0),(335542,4,0,139,0,1,0),(392070,14,1,151,0,1,0)],
  [(71464,29,1,110,0,1,0),(123893,29,0,375,0,2,0),(144177,9,1,346,0,346,0),(164994,54,0,1,0,125,1),(218171,29,1,110,0,1,0),(242210,19,1,412,0,103,0),(271161,54,0,5,1,5,1),(273548,29,1,75,0,15,0),(345829,9,1,131,0,131,0)],
  [(75807,19,0,46,0,11,0),(92618,14,1,471,0,471,0),(122976,54,1,25,0,1,0),(250420,29,1,5475,0,1,1),(255469,49,0,103,1,103,1),(256537,19,0,46,0,11,0),(271877,19,1,8924,0,8924,0),(312112,14,1,131,0,131,0),(325508,29,1,362,0,2,0),(382589,59,1,372,0,93,0)],
  [(222,79,1,11990,0,1,0),(42976,19,0,5566,0,1,0),(291048,14,0,447,0,1,0)],
  [(101528,49,0,12802,0,1,1),(129115,19,1,5612,0,2806,0),(161974,19,0,46,0,11,0),(195582,49,0,4366,1,4366,1),(220395,19,0,46,0,11,0),(248479,9,1,149,0,149,0),(251317,29,1,362,0,2,0),(296290,29,1,1705,0,1,1),(335322,19,1,9476,0,92,0),(356273,19,0,9062,0,1,0),(373353,54,0,5,1,5,1)],
  [(92390,44,1,603,0,1,0),(149656,34,1,803,0,11,0),(163208,24,1,163,0,1,0),(202945,14,0,181,0,1,0),(205145,79,0,176,0,1,1),(244941,19,1,278,0,139,0),(374180,54,1,625,0,625,0)]
]
private def certChunk10 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(10302,29,1,2865,0,1,1),(93637,54,1,172735,0,1,1),(119501,24,0,2759,0,1,0),(188600,24,0,1271,0,1,0),(213047,29,0,111,0,1,1),(248212,54,0,5,1,5,1),(251781,9,0,197,0,1,0),(315158,29,1,75,0,15,1)],
  [(119736,29,1,75,0,15,0),(162722,54,0,11,0,25,1),(184898,19,1,107,0,107,0),(252390,29,1,110,0,1,0),(282615,24,1,451,0,1,0),(317601,29,1,4425,0,15,0),(324899,54,0,1,1,295,1),(355772,19,0,217948,0,1,0),(382129,19,0,3818,0,1,0)],
  [(24813,29,0,62,0,5,1),(85678,54,0,5,1,5,1),(205540,29,1,75,0,15,1),(217268,19,1,219802,0,1,0),(254182,29,0,62,0,5,1),(336558,29,1,110,0,1,1),(364701,54,1,25,0,1,0),(396940,29,1,75,0,15,1)],
  [(199760,59,0,23622,0,1,1),(242989,4,0,131,0,1,0),(333173,29,1,110,0,1,0),(356787,29,1,4425,0,15,0)],
  [(10142,19,1,412,0,412,0),(10197,19,0,788,0,1,1),(182253,64,0,1,1,403,1),(272684,24,1,451,0,1,0),(375355,9,0,386,0,1,0),(388478,19,0,4,0,11,1)],
  [(119626,19,0,4,0,11,1),(119750,54,1,5,0,5,0),(177352,34,0,6391,0,1,0),(219341,19,0,4,0,11,1),(226995,54,0,5,1,5,1),(288064,29,1,66,0,1,0),(313298,29,1,66,0,1,0),(381828,29,0,19690,0,1,0),(387650,54,1,295,0,1,0),(395985,29,1,66,0,1,0)],
  [(80299,29,0,302,0,15,1),(120520,9,0,179,0,1,0),(153905,29,1,110,0,1,1),(155660,9,0,233,0,1,0),(201238,4,0,163,0,1,0),(219157,29,1,110,0,1,1),(265440,29,1,115935,0,5,1),(319007,14,0,167,0,1,0),(351581,29,1,75,0,15,1)],
  [(171349,4,0,191,0,1,0),(213092,44,1,519,0,1,1),(283622,54,1,16225,0,1,0),(301188,9,1,131,0,131,0),(331428,39,0,2768,0,1,0),(381576,9,1,167,0,167,0),(395734,19,0,122,0,1,1)],
  [(107147,34,0,407,0,1,0),(181048,29,1,75,0,15,1),(210467,14,1,137,0,1,0),(291639,34,1,4543,0,11,0),(313144,9,0,382,0,149,0),(316754,29,0,362,0,15,0),(370182,9,1,151,0,1,0),(372844,54,0,1,0,1475,1)],
  [(10996,54,1,5,0,5,0),(30754,54,1,25,0,1,0),(31032,29,1,110,0,1,1),(205716,64,1,179,0,1,0),(214144,49,1,179,0,1,0),(253566,19,0,388,0,1,1),(328192,34,1,3869,0,1,0)],
  [(48280,24,0,167,0,1,0),(141605,29,0,375,0,2,0),(205713,54,0,5,1,5,1),(207716,19,1,44,0,11,0),(346788,19,0,4,1,388,1)],
  [(12113,29,0,550,0,1,0),(51204,29,0,25345,0,1,0),(52300,19,0,398,0,1,0),(60950,64,0,1,0,247,1),(86732,79,0,2,0,5,1),(140115,19,0,2490508,0,1,1),(203596,54,0,5,1,5,1),(320971,29,1,110,0,1,0)],
  [(55205,29,1,75,0,15,1),(168015,19,1,788,0,1,0),(224415,29,1,75,0,15,1),(311716,19,1,652,0,163,0),(343869,44,0,543,0,101,1),(380392,9,0,314,0,1,0)],
  [(35568,54,1,5,0,5,0),(102408,24,1,979,0,1,0)],
  [(43007,29,0,2725,0,1,0),(133092,29,1,75,0,15,1),(168017,24,1,163,0,1,0),(222120,14,0,573,0,1,0),(252505,29,1,327,0,1,0),(257481,29,0,1245,0,2,0),(368569,9,0,278,0,1,0)],
  [(96822,14,0,447,0,1,0),(252312,24,0,671,0,1,0),(268501,44,0,42723,0,1,0),(278305,4,0,191,0,1,0),(302780,14,1,151,0,1,0),(369767,29,0,375,0,2,0)],
  [(54865,29,1,1095,0,5,1),(272809,29,0,375,0,2,0),(309188,64,1,6493,0,151,0)],
  [(59505,14,0,139,0,1,0),(120349,29,1,110,0,1,0),(136580,9,1,149,0,149,0),(144329,29,1,110,0,1,0),(157082,9,0,386,0,1,0),(175387,19,1,11,0,1,0),(345558,54,1,5875,0,1,0),(373619,24,0,7031,0,1,0),(392099,44,0,3,0,61,1)],
  [(93547,9,1,131,0,131,0),(229957,14,1,137,0,1,0),(325575,29,1,3894,0,1,0),(367381,64,0,1,1,403,1),(382662,54,0,5,1,5,1)],
  [(1221,4,0,167,0,1,0),(24379,19,1,32,0,32,0),(26804,29,1,110,0,1,0),(122653,44,0,2943,0,1,1),(134158,19,0,11,0,8,0),(171295,19,1,64,0,16,0),(200246,19,0,11,0,8,0),(275258,24,0,11,0,1,1),(282020,19,0,11,0,8,0),(333814,29,1,110,0,1,0),(399940,19,0,11,0,8,0)],
  [(181590,24,1,319,0,1,0),(243295,19,0,664,0,1,0),(363470,9,0,314,0,1,0)],
  [(27828,19,1,64,0,32,0),(72560,14,0,447,0,1,0),(77048,4,0,727,0,1,0),(139584,19,0,664,0,1,0),(174432,24,1,79,0,1,0),(187171,19,0,11,0,8,0),(362432,9,1,274,0,274,0)],
  [(63845,29,0,375,0,2,0),(67873,19,1,262,0,1,0),(194099,69,0,2,0,889,1),(262285,4,0,139,0,1,0),(357435,14,0,167,0,1,0),(391785,29,0,550,0,1,0)],
  [(6062,19,1,64,0,32,1),(32034,29,0,375,0,2,0),(76683,19,0,664,0,1,0),(178193,29,1,545,0,1,0),(189182,19,1,8768,0,8,1),(192834,29,0,375,0,2,0),(204920,39,1,772,0,1,0),(315569,14,1,597,0,597,0),(326299,24,1,1111,0,1,0),(361117,29,1,110,0,1,0)],
  [(64389,29,1,110,0,1,1),(250748,24,1,319,0,1,0),(307984,29,1,110,0,1,1),(373781,34,0,40663,0,1,0)],
  [(63639,29,1,75,0,15,1),(186112,19,1,368,0,184,0),(236671,24,1,3007,0,1,0),(239099,29,1,75,0,15,1),(328906,19,1,736,0,16,0),(378548,19,0,11,0,8,0)],
  [(123737,14,0,573,0,1,0),(146677,29,1,110,0,1,0),(229656,19,1,368,0,184,0),(264580,19,0,11,0,8,0),(271214,14,1,131,0,131,0),(303606,19,1,736,0,16,0),(307755,4,0,151,0,1,0),(368564,14,1,151,0,1,0)],
  [(40550,9,0,314,0,1,0),(90775,49,1,179,0,1,0),(93995,29,1,110,0,1,0),(183956,19,0,2944,0,1,0),(185234,14,1,151,0,1,0),(243232,19,1,736,0,16,1),(294497,19,1,11,0,1,0)],
  [(1273,19,1,107,0,107,0),(80455,74,1,57,0,3,0),(104409,29,1,110,0,1,1),(137461,24,1,319,0,1,0),(272915,19,0,139,0,92,1),(274851,4,0,199,0,1,0),(285618,19,1,368,0,184,1),(305021,19,1,11,0,1,0),(306999,19,1,3087704,0,92,1),(377448,14,1,137,0,1,0)],
  [(138270,54,0,1,0,125,1),(243861,24,0,11,0,1,1),(323732,19,0,230336,0,1,0),(399134,19,0,11,0,8,0)],
  [(58812,24,1,31,0,1,0),(164238,14,0,167,0,1,0),(266780,19,0,11,0,8,0),(291088,54,1,5,0,5,0),(334827,19,1,256,0,8,0),(371756,4,0,151,0,1,0)],
  [(53559,19,0,11,0,8,0),(82212,9,0,314,0,1,0),(244599,9,1,131,0,131,0),(373544,19,1,33598,0,107,0)],
  [(53526,24,0,11,0,1,1),(126894,29,0,1245,0,2,0)],
  [(15730,29,1,110,0,1,1),(53785,24,1,31,0,1,0),(106279,9,1,131,0,131,0),(108794,54,1,5,0,5,0),(193691,29,0,111,0,1,1),(364389,9,0,179,0,1,0)],
  [(21203,19,1,1648,0,16,1),(58006,29,1,110,0,1,0),(101049,19,1,256,0,8,1),(183211,24,1,103,0,1,0),(288852,4,0,167,0,1,0),(294649,4,0,191,0,1,0),(356892,14,1,597,0,597,0)],
  [(23745,19,1,944,0,944,0),(115105,4,0,151,0,1,0),(151917,14,0,573,0,1,0),(224445,29,1,66,0,1,0),(265175,9,1,3173,0,167,0),(307858,29,0,550,0,1,0),(346674,9,0,179,0,1,0)],
  [(4385,9,1,3173,0,167,0),(11984,29,0,375,0,2,0),(22739,29,1,75,0,15,1),(114443,29,0,111,0,1,1),(121197,29,1,110,0,1,1),(166863,19,0,11,0,8,0),(179849,19,1,1432,0,358,0),(245228,54,1,5,0,5,0),(281362,19,0,11,0,8,0),(358041,14,1,137,0,1,0)],
  [(19893,34,1,3157,0,287,0),(33860,29,1,6490,0,1,0),(95292,24,1,31,0,1,0),(183981,29,0,375,0,2,0),(224231,19,0,968,0,1,0),(341225,14,0,447,0,1,0)],
  [(36134,34,0,23,0,11,0),(289555,19,1,128,0,16,0),(318193,29,1,110,0,1,0)],
  [(336556,24,0,167,0,1,0),(384831,34,1,3703,0,161,0)],
  [(9861,19,1,11,0,1,0),(23018,54,0,5,1,5,1)],
  [(535,19,1,976,0,488,1),(16190,19,0,968,0,1,0),(62135,29,1,18290,0,310,0),(102243,19,1,71489,0,1,0),(297169,29,1,110,0,1,0),(347211,29,1,310,0,310,0),(376606,64,1,559,0,1,0)],
  [(49111,49,1,179,0,1,0),(99206,19,0,11,0,8,0),(173770,9,1,2831,0,149,0),(207856,24,0,11,0,1,1),(213726,19,0,6592,0,1,0),(239180,19,1,976,0,16,0),(319325,4,0,151,0,1,0),(333219,14,1,179,0,1,0),(338809,24,0,6683,0,1,1),(374492,19,0,11,0,8,0)],
  [(34105,4,0,139,0,1,0),(155675,29,0,111,0,1,1),(162312,19,0,664,0,1,0),(189430,19,0,8777,0,1,0),(367712,19,0,11,0,8,0)],
  [(4211,54,0,5,1,5,1),(53023,29,0,550,0,1,0),(60261,29,1,110,0,1,0),(90253,9,1,9563,0,131,0),(237163,29,0,550,0,1,0),(279858,29,1,4425,0,15,0),(287312,29,1,545,0,1,0),(336806,19,0,11,0,8,0),(343104,29,1,110,0,1,0),(362164,24,0,11,0,1,1)],
  [(58073,34,1,9499,0,23,0),(87566,9,0,278,0,1,0),(96580,29,1,6490,0,1,1),(113671,24,1,319,0,1,0),(180415,54,1,5,0,5,0),(281776,24,0,4727,0,1,0),(293464,29,0,62,0,5,1)],
  [(13517,24,0,11,0,1,1),(55829,24,1,31,0,1,0),(171263,29,1,1095,0,5,0),(216124,19,1,64,0,32,1),(309800,94,0,803,1,803,1),(368912,14,1,173,0,173,0),(397816,19,0,107,0,32,1)],
  [(58313,19,1,1474,0,1,0),(90907,34,0,79,0,23,0),(243278,19,1,11,0,1,0),(245308,29,0,550,0,1,0)],
  [(57188,19,1,64,0,32,1),(72496,29,1,75,0,15,1),(100663,9,1,27886,0,382,0),(132857,24,1,319,0,1,0),(134337,34,0,23,0,11,0),(156249,14,1,193,0,1,0),(192989,34,0,45287,0,1,0),(291054,34,0,23,0,11,0),(347058,49,1,1406,0,703,0)],
  [(5918,29,1,75,0,15,0),(15432,19,1,44,0,1,0),(144044,19,1,44,0,1,0),(219613,29,1,75,0,15,0),(244579,14,1,173,0,173,0),(272314,54,0,121,0,5,1),(325990,29,0,13310,0,1,0)],
  [(189909,39,0,16262,0,1,0),(233886,19,0,11,0,8,0),(315930,29,1,110,0,1,0),(339430,29,1,310,0,310,0),(381716,19,0,256,0,1,1)],
  [(26445,19,0,11,0,8,0),(26576,19,0,256,0,1,1),(54289,24,1,319,0,1,0),(118274,34,0,181,0,23,0),(125960,19,1,64,0,16,0),(143011,94,1,7957,0,109,0),(157403,24,1,319,0,1,0),(255850,19,0,11,0,8,0),(301798,54,1,355,0,355,0),(330942,19,0,193,0,16,0),(369599,34,0,23,0,11,0)],
  [(23377,19,0,398,0,1,0),(29629,59,0,1,1,32,1),(62807,29,1,75,0,15,1),(201717,24,1,1639,0,1,0),(249757,19,1,824,0,206,0),(261733,19,0,664,0,1,0),(266559,9,0,197,0,1,0)],
  [(570,19,1,32,0,32,0),(4507,9,1,7258,0,382,0),(92728,19,1,1552,0,1552,0),(115905,24,1,31,0,1,0),(269157,54,0,5,1,5,1),(383580,9,1,2489,0,131,0)],
  [(29468,4,0,151,0,1,0),(32005,29,1,110,0,1,1),(51106,19,0,11,0,8,0),(130692,59,0,12,1,4272,1),(204994,44,0,243,0,1,1),(340002,19,1,167,0,1,0)],
  [(33024,4,0,131,0,1,0),(46202,9,1,167,0,167,0),(100370,24,0,11,0,1,1),(133103,9,0,386,0,1,0),(216409,14,0,447,0,1,0),(314771,19,1,128,0,16,0),(330281,24,0,11,0,1,1),(385959,24,1,31,0,1,0)],
  [(228778,19,1,11,0,1,0)],
  [(28606,9,1,346,0,346,0),(37321,9,1,167,0,167,0),(73989,29,1,110,0,1,1),(132077,24,0,167,0,1,0),(194131,24,1,79,0,1,0),(230203,24,0,191,0,1,0),(333487,9,0,197,0,1,0),(333548,29,0,158,1,158,1),(379979,9,0,197,0,1,0)],
  [(94817,9,1,382,0,382,0),(121013,19,1,44,0,1,0),(121608,4,0,139,0,1,0),(170358,19,1,128,0,16,1),(206882,19,1,1888,0,32,1),(252055,24,1,79,0,1,0),(378467,9,1,346,0,346,0)],
  [(64226,9,1,151,0,1,0),(65047,54,0,5,1,5,1),(148262,84,0,971,0,289,0),(163872,19,1,44,0,1,0),(168630,29,0,550,0,1,0)],
  [(31672,29,1,75,0,15,1),(131001,19,0,11,0,8,0),(270300,29,1,110,0,1,1),(299409,19,1,736,0,16,0),(321117,19,0,2944,0,1,0),(355517,19,0,2944,0,1,0),(370529,19,1,736,0,16,0)],
  [(28014,24,0,1199,0,1,0),(122578,14,1,9727,0,1,0),(123689,4,0,199,0,1,0),(141232,29,0,695,0,1,0),(174919,19,1,368,0,184,0),(252247,19,1,368,0,184,0),(264457,19,1,1472,0,8,0),(327475,19,1,737,0,1,0),(348780,54,0,1,1,25,1),(380064,29,1,75,0,15,0),(386522,29,0,362,0,15,0)],
  [(89707,19,1,736,0,16,1),(122936,24,1,31,0,1,0),(268058,19,0,151,0,1,0),(277961,19,1,368,0,184,1),(373494,29,1,75,0,15,1)],
  [(45983,19,0,16928,0,1,0),(145752,19,1,11,0,1,0),(250230,19,1,11,0,1,0),(289193,19,1,368,0,184,1),(292898,4,0,151,0,1,0),(318395,4,0,139,0,1,0),(354553,19,1,368,0,184,1),(382756,24,0,131,0,1,1)],
  [(9541,19,1,368,0,184,1),(23015,19,1,253,0,1,0),(69291,19,0,11456,0,1,0),(117066,29,1,75,0,15,1),(219404,29,0,13310,0,1,0),(228626,9,1,131,0,131,0),(233974,49,0,1273,0,1,0),(291064,24,0,4727,0,1,0)],
  [(51629,19,1,25208,0,92,1),(68568,4,0,151,0,1,0),(218949,29,1,75,0,15,0),(230064,9,1,167,0,167,0),(248244,19,1,253,0,1,0),(251204,19,0,664,0,1,0),(261114,19,1,253,0,1,0),(316098,19,1,368,0,184,1)],
  [(274172,9,1,131,0,131,0),(275544,14,1,131,0,131,0),(315452,19,0,11,0,8,0),(317097,29,1,110,0,1,1),(362795,54,1,5,0,5,0)],
  [(23614,19,0,968,0,1,0),(79808,14,0,181,0,1,0),(94955,29,0,550,0,1,0),(96429,14,1,137,0,1,0),(102220,19,0,11,0,8,0),(190017,29,1,110,0,1,0),(218922,24,0,11,0,1,1),(315180,19,0,11,0,8,0),(318347,29,0,111,0,5,0),(382121,29,1,110,0,1,0)],
  [(144590,9,0,278,0,1,0),(163402,29,1,75,0,15,1),(182332,19,0,11,0,8,0),(229965,4,0,151,0,1,0),(260826,19,0,664,0,1,0)],
  [(83768,29,0,985,0,1,0),(123115,54,1,16225,0,1,0),(162216,29,1,66,0,1,0),(206462,54,0,5,1,5,1),(256651,9,1,131,0,131,0),(280015,19,0,151,0,1,0),(363263,9,1,167,0,167,0)],
  [(31251,9,1,382,0,382,0),(125775,4,0,163,0,1,0),(155919,24,1,319,0,1,0),(304383,14,0,139,0,1,0)],
  [(20336,19,1,256,0,8,1),(28065,54,0,913,0,5,0),(120190,29,0,579,0,1,0),(122837,9,0,19781,0,1,0),(169822,29,1,75,0,15,0),(309147,19,0,84872,0,1,0),(322260,24,0,4247,0,1,0),(371943,19,0,151,0,1,0)],
  [(46040,19,1,128,0,16,1),(92075,29,0,1245,0,2,0),(120487,29,1,75,0,15,1),(261050,24,1,319,0,1,0),(295422,19,1,44,0,1,0),(376968,19,0,512,0,1,0)],
  [(880,29,0,2985,0,2,0),(25881,19,1,3104,0,32,1),(37259,9,1,167,0,167,0),(90158,19,1,386,0,1,0),(103746,29,1,110,0,1,0),(163041,19,1,1298,0,1,0),(186694,24,0,11,0,1,1),(241744,9,1,131,0,131,0),(305579,19,1,44,0,1,0),(374745,24,1,31,0,1,0)],
  [(32234,19,0,107,0,8,1),(33320,24,0,11,0,1,1),(153381,54,0,5,1,5,1)],
  [(55959,54,1,5,0,5,0),(87916,24,1,319,0,1,0),(108484,14,1,151,0,1,0),(184537,19,0,968,0,1,0),(231906,19,0,1576,0,1,0),(272439,39,1,382,0,1,0),(305092,19,0,398,0,1,0),(391216,19,0,11,0,8,0)],
  [(42386,4,0,307,0,1,0),(54705,19,1,128,0,8,0),(55984,19,1,824,0,206,0),(56708,84,0,15707,0,1,0),(72693,19,1,32,0,32,0),(81465,14,1,151,0,1,0),(115887,34,0,917,0,1,0),(139559,29,1,75,0,15,0),(259926,24,0,11,0,1,1),(302175,54,1,25,0,1,0)],
  [(422,14,1,131,0,131,0),(3708,34,1,3157,0,287,0),(213978,19,1,1888,0,16,0),(227786,4,0,139,0,1,0),(256240,24,0,11,0,1,1)],
  [(6354,19,0,46,0,11,0),(25811,29,1,75,0,15,0),(82582,34,1,9779,0,11,0),(91053,14,0,573,0,1,0),(152049,19,0,151,0,1,0),(248338,19,0,193,0,92,0),(267306,9,1,2869,0,1,0)],
  [(906,49,0,15251,0,37,0),(27383,29,1,75,0,15,1),(168466,34,0,917,0,1,0),(169941,4,0,163,0,1,0),(205695,39,0,584,0,1,0),(226162,54,0,1133,0,1,0),(241627,19,1,8924,0,8924,0),(243750,34,0,407,0,1,0)],
  [(47449,29,0,985,0,1,0),(117149,24,1,163,0,1,0),(173512,29,1,75,0,15,0),(266104,19,1,5612,0,2806,0),(293775,29,0,173,0,1,0)],
  [(17209,9,0,314,0,1,0),(23437,19,0,5566,0,1,0),(109845,34,1,5143,0,37,0),(124365,54,1,25,0,1,0),(214120,9,1,167,0,167,0),(243468,44,1,999,0,1,0),(257765,29,1,110,0,1,1),(271860,29,0,111,0,1,1),(294494,14,0,181,0,1,0),(304771,54,0,5,1,5,1),(312386,59,0,111,0,2,1),(399935,29,1,545,0,1,1)],
  [(6659,19,1,11,0,1,0),(185276,29,0,111,0,1,1),(271253,19,1,11,0,1,0),(289556,29,0,894,0,1,1),(321713,54,0,5,1,5,1),(323702,54,0,1,1,25,1),(328036,29,1,323025,0,1,1),(378943,19,1,39721,0,1,0)],
  [(39985,39,0,2768,0,1,0),(201124,24,0,671,0,1,0),(230335,79,1,20,0,1,0),(250058,44,0,8667,0,1,0),(250371,34,1,1043,0,149,0),(361589,19,0,5566,0,1,0)],
  [(101042,9,1,382,0,382,0),(152363,54,1,5,0,5,0),(344146,29,1,75,0,15,0),(361269,29,0,10758,0,1,0),(396219,19,0,181,0,1058,1)],
  [(156219,19,0,3818,0,1,0),(280463,34,1,803,0,11,0),(302848,69,0,329,0,73,1),(322209,29,1,75,0,15,1),(348147,54,0,5,1,5,1)],
  [(73069,54,1,25,0,1,0),(246479,19,0,1,0,388,1),(287664,4,0,163,0,1,0)],
  [(119091,44,1,163,0,1,0),(189004,29,1,1705,0,1,0),(245090,24,0,1991,0,1,0),(262162,19,0,151,0,1,0),(292613,29,1,110,0,1,0),(334649,19,1,181,0,1,0)],
  [(44963,19,1,652,0,1,0),(157127,19,1,44,0,1,0),(164030,29,1,66,0,1,0),(167569,29,0,375,0,2,0),(189542,79,1,20,0,1,0),(197540,19,0,67,1,3953,1),(198741,29,1,1110,0,1,0),(229046,79,1,500,0,125,0),(345159,29,1,75,0,15,1),(397960,54,0,11,0,25,1)],
  [(1008,29,1,110,0,1,1),(10441,14,1,151,0,1,0),(53780,19,1,44,0,1,0),(59246,54,1,25,0,1,0),(155507,29,1,362,0,2,0),(169269,19,1,44,0,1,0),(171041,19,0,67,1,134,1),(197465,29,1,75,0,15,1),(235575,9,0,278,0,1,0),(325769,19,1,157,0,157,0)]
]
private def certChunk11 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(27111,29,0,111,0,5,0),(33131,29,1,1705,0,1,0),(68841,54,0,5,1,5,1),(189402,19,1,44,0,1,0),(276081,49,0,226,0,19,0),(333545,29,0,111,0,5,0)],
  [(80488,54,1,5,0,5,0),(87569,19,0,4,0,11,1),(98663,19,0,332,0,1,1),(108050,9,0,314,0,1,0),(215444,4,0,167,0,1,0)],
  [(66579,29,0,375,0,2,0),(164306,79,1,4300,0,1,0),(192908,24,1,451,0,1,0),(374273,19,0,4,0,11,1)],
  [(107141,29,1,110,0,1,1),(124669,19,0,4,0,11,1),(129895,9,1,6574,0,346,0),(141852,4,0,727,0,1,0),(149792,54,0,121,0,5,1),(166533,14,1,277,0,1,0),(213110,54,0,1,1,25,1),(240436,19,0,332,0,1,1),(271745,29,1,110,0,1,1),(307242,29,1,110,0,1,1)],
  [(18453,14,0,167,0,1,0),(23498,29,1,110,0,1,0),(35063,19,0,388,0,1,1),(63489,29,1,75,0,15,0),(73518,14,1,137,0,1,0),(121259,4,0,199,0,1,0),(125571,9,1,149,0,149,0),(130946,4,0,151,0,1,0),(212109,14,0,573,0,1,0),(243171,44,1,81,0,27,0),(269277,54,1,5,0,5,0),(276652,29,1,110,0,1,0),(284422,54,0,1331,0,1,1),(329820,54,1,25,0,1,0),(359276,79,1,122,0,1,0),(385802,29,0,1245,0,2,0)],
  [(101361,29,1,4425,0,15,1),(228487,44,0,2727,0,1,0),(271577,34,0,151,0,53,0),(314585,29,1,62,0,2,0)],
  [(8903,14,0,181,0,1,0),(132474,24,0,3503,0,1,0),(205101,29,1,75,0,15,1),(379715,44,0,2727,0,1,0)],
  [(43251,29,0,550,0,1,0),(134356,29,1,75,0,15,0),(245996,19,1,548,0,548,0),(270473,9,0,179,0,1,0),(273024,19,1,484,0,1,0),(307058,19,1,44,0,11,0),(362529,34,0,781,0,1,0),(377148,24,0,191,0,1,0)],
  [(76613,19,1,244,0,244,0),(133874,24,1,163,0,1,0),(242631,9,1,131,0,131,0),(292623,19,1,548,0,548,0),(311479,19,1,44,0,11,0),(385267,19,1,44,0,11,0)],
  [(25504,19,1,716,0,179,0),(61650,29,1,110,0,1,1),(62381,19,1,44,0,11,0),(113097,29,1,110,0,1,1)],
  [(24433,19,0,151,0,1,0),(60985,24,1,163,0,1,0),(63823,29,1,75,0,15,0),(146555,14,0,489,0,1,0),(291886,29,1,115935,0,5,0)],
  [(46615,29,0,550,0,1,0),(46751,49,1,382,0,1,0),(64209,54,0,5,1,5,1),(132529,19,1,262,0,1,0),(142364,14,0,573,0,1,0),(163451,54,1,25,0,1,0),(175194,29,1,66,0,1,0),(179621,54,1,25,0,1,0),(250519,14,1,179,0,1,0),(366877,29,1,2865,0,1,1)],
  [(56417,54,1,365,0,5,0),(207512,24,0,3503,0,1,0),(254626,14,1,597,0,597,0),(271677,9,1,149,0,149,0),(283596,29,1,110,0,1,1),(344154,54,1,5,0,5,0),(346343,44,1,183,0,61,0),(377819,44,1,183,0,1,0),(395485,29,0,375,0,2,0)],
  [(19055,19,1,596,0,298,1),(36730,29,1,75,0,15,0),(154743,29,1,1705,0,1,0),(196647,19,1,11,0,1,0),(302327,24,1,1507,0,1,0)],
  [(29313,34,0,4181,0,1,0),(36816,19,1,11,0,1,0),(44255,44,1,1503,0,1,0),(49609,19,1,11,0,1,0),(171149,64,0,13,0,139,1),(171478,19,0,3058,0,1,0),(268303,54,0,1,1,25,1),(303008,24,0,16463,0,1,0),(329472,29,1,75,0,15,1),(336030,54,1,5,0,5,0)],
  [(10182,19,1,11,0,1,0),(61144,54,1,5,0,5,0),(159584,19,1,11,0,1,0),(207466,54,1,835,0,1,0),(244648,29,0,274,1,274,1),(375108,44,1,519,0,1,1)],
  [(99582,14,1,471,0,471,0),(173793,19,1,332,0,83,0),(240035,44,1,183,0,1,0),(279886,34,1,2461,0,23,0)],
  [(25248,34,0,23,0,11,0),(148395,19,1,44,0,1,0),(256941,29,1,75,0,15,0),(288329,9,1,167,0,167,0),(300436,29,1,75,0,15,0)],
  [(74971,54,1,5,0,5,0),(97484,14,1,151,0,1,0),(134689,9,1,2489,0,131,0),(224548,19,1,131,0,1,0),(295382,34,0,179,0,161,0)],
  [(2375,19,0,4,0,11,1),(173618,14,1,193,0,1,0),(254355,29,0,375,0,2,0)],
  [(11466,54,0,103,0,5,0),(46546,24,0,4727,0,1,0),(49650,24,0,4031,0,1,0),(49997,4,0,139,0,1,0),(200004,34,0,23,0,11,0),(262275,29,0,375,0,2,0),(265664,24,0,1271,0,1,0),(319618,34,1,1727,0,1,0)],
  [(9258,44,1,963,0,1,0),(14497,19,0,236,0,1,1),(117996,54,0,103,0,5,0),(129146,54,1,5,0,5,0),(146536,34,0,23,0,11,0),(211865,34,0,23,0,11,0),(220006,34,0,181,0,23,0),(255961,29,0,19690,0,1,0),(317547,19,1,716,0,1,0),(360840,34,1,318389,0,23,0),(400322,29,0,375,0,2,0)],
  [(11582,29,1,75,0,15,1),(150245,29,1,110,0,1,1),(205612,4,0,151,0,1,0),(240330,4,0,131,0,1,0),(289084,24,0,43703,0,1,0),(362589,29,1,110,0,1,1),(372031,54,0,5,0,517,1)],
  [(30389,29,0,375,0,2,0),(81141,54,1,5,0,5,0),(197587,44,0,123327,0,1,1),(202509,29,0,550,0,1,0),(257418,9,0,278,0,1,0),(282512,29,0,1826,0,1,0),(346873,29,1,110,0,1,0),(374674,29,1,75,0,15,0),(377822,19,0,4,1,236,1)],
  [(28485,29,1,110,0,1,1),(131233,54,1,365,0,5,1),(251422,29,1,110,0,1,1),(293863,34,0,23,0,11,0)],
  [(7329,34,0,3703,0,37,0),(105173,34,0,79,0,23,0),(146424,54,1,5,0,5,0),(178984,19,0,3058,0,1,0),(281987,24,1,15931,0,1,0),(295307,34,0,23,0,11,0),(381393,34,0,713,0,1,0)],
  [(25003,54,1,5,0,5,0),(63510,64,0,13,0,67,1),(96314,54,0,5,1,5,1),(192035,19,1,11,0,1,0),(304274,19,1,83,0,83,0),(348706,29,1,75,0,15,1)],
  [(12299,9,0,197,0,1,0),(81049,9,0,278,0,1,0),(101830,24,1,1507,0,1,0),(210780,29,0,6031,0,1,0),(212435,29,0,894,0,5,0),(397582,34,0,23,0,11,0)],
  [(88795,29,0,1245,0,2,0),(144312,54,0,1,1,295,1),(146019,29,0,62,0,5,1),(177390,29,1,75,0,15,1),(341445,14,0,573,0,1,0),(383983,29,1,545,0,1,1)],
  [(74807,39,0,179,0,16,0),(155614,4,0,163,0,1,0),(221440,19,0,398,0,1,0),(290650,54,0,5,1,5,1),(302212,29,1,1965,0,5,0),(365164,54,0,10043,0,1,0),(378817,4,0,151,0,1,0)],
  [(2168,34,0,917,0,1,0),(68797,29,1,75,0,15,1),(149900,59,1,411,0,1,0),(174460,4,0,199,0,1,0),(221108,29,0,111,0,1,1),(267718,54,0,1,0,125,1),(269857,19,1,334,0,1,0),(335230,54,0,5,1,5,1)],
  [(194848,54,1,5,0,5,0),(267131,54,0,1,1,25,1),(289602,9,1,149,0,149,0)],
  [(46004,9,1,167,0,167,0),(289529,54,1,3355,0,1,0),(292159,4,0,131,0,1,0),(380215,4,0,151,0,1,0),(380236,19,1,44,0,1,0),(399272,29,0,550,0,1,0)],
  [(84138,9,1,167,0,167,0),(112018,24,0,1271,0,1,0),(161210,29,0,894,0,1,1),(230181,4,0,163,0,1,0),(338865,24,0,4031,0,1,0),(364867,29,0,111,0,1,1)],
  [(58988,29,1,1095,0,5,0),(78216,14,1,131,0,131,0),(82844,54,0,5,1,5,1),(163540,39,0,101,0,16,0),(351266,54,0,5,1,5,1),(381667,29,0,550,0,1,0)],
  [(72516,54,1,5,0,5,0),(222399,14,0,139,0,1,0),(261076,24,0,4031,0,1,0),(288103,24,0,167,0,1,0),(298734,29,0,550,0,1,0),(336810,19,0,4,0,11,1),(362966,29,0,2985,0,2,0)],
  [(46593,9,1,346,0,346,0),(62371,24,0,13079,0,1,0),(160145,44,1,163,0,1,0),(361277,24,0,4727,0,1,0)],
  [(9380,29,1,110,0,1,0),(10686,54,0,5,1,5,1),(23477,29,0,111,0,5,0),(51364,24,1,163,0,1,0),(66140,29,1,110,0,1,0),(166012,24,1,5611,0,1,0),(190347,29,0,111,0,5,0),(206604,4,0,139,0,1,0),(219994,19,1,412,0,1,0),(221202,39,0,16808,0,1,0),(316841,29,1,110,0,1,0)],
  [(19262,29,1,110,0,1,1),(29310,19,1,44,0,11,0),(167688,19,0,4,1,236,1),(192391,4,0,139,0,1,0),(239485,14,0,25283,0,1,0),(259650,19,0,3058,0,1,0),(315253,29,1,75,0,15,1),(339458,29,1,75,0,15,1)],
  [(66269,29,1,110,0,1,0),(158608,19,1,44,0,11,0),(213820,54,0,5,1,5,1),(282061,14,1,471,0,471,0),(305985,34,0,71,0,31,0)],
  [(301,54,1,5,0,5,0),(105329,54,0,1,0,125,1),(187785,29,0,1095,0,2,1),(229935,54,1,745,0,1,0),(312926,29,1,66,0,1,0)],
  [(31173,34,0,11627,0,1,0),(92124,29,1,75,0,15,1),(96485,44,0,1,1,591,1),(97350,9,1,131,0,131,0),(153185,14,0,139,0,1,0),(227327,34,0,1393,0,1,0),(241663,9,0,314,0,1,0),(270747,14,1,151,0,1,0),(348723,4,0,139,0,1,0),(352990,49,0,254,1,254,1)],
  [(17913,14,1,471,0,471,0),(73100,24,0,191,0,1,0),(95098,24,1,15811,0,1,0),(110940,29,1,310,0,310,0),(136207,54,0,1,1,25,1),(175617,44,1,999,0,1,0),(231223,54,0,5,1,5,1),(359571,24,0,167,0,1,0),(362321,9,0,197,0,1,0)],
  [(123528,4,0,167,0,1,0),(200463,39,0,584,0,1,0),(203852,19,1,11,0,1,0),(365368,4,0,571,0,1,0)],
  [(43627,14,1,151,0,1,0),(65999,54,0,5,1,5,1),(113717,9,0,278,0,1,0),(201607,14,1,137,0,1,0),(289222,14,0,139,0,1,0),(298517,4,0,191,0,1,0),(374546,29,1,75,0,15,1)],
  [(17137,19,1,556,0,139,0),(56584,54,1,25,0,1,0),(82568,29,1,75,0,15,0),(85636,19,1,11,0,1,0),(176167,54,1,5,0,5,0),(217010,39,1,2332,0,1,0),(283307,54,0,1,1,295,1),(353167,19,1,11,0,1,0),(396913,4,0,167,0,1,0)],
  [(66364,29,0,375,0,2,0),(104860,54,1,25,0,1,0),(112804,29,1,75,0,15,0),(277958,19,1,314,0,1,0),(335100,34,0,781,0,1,0)],
  [(2082,19,0,1,0,236,1),(29396,29,1,75,0,15,1),(85074,14,0,573,0,1,0),(91438,49,0,107,1,107,1),(97200,54,1,5,0,5,0),(123761,29,0,550,0,1,0),(133864,44,1,1359,0,1,0),(136755,14,1,137,0,1,0),(147712,34,1,1337,0,191,0),(220404,19,0,106684,0,1,0),(309512,14,1,137,0,1,0),(321215,4,0,139,0,1,0),(354431,29,0,550,0,1,0)],
  [(48400,34,0,287,0,121,0),(51031,19,1,44,0,1,0),(80851,34,1,1829,0,1,0),(196736,9,1,382,0,382,0),(202532,34,0,781,0,1,0),(213280,49,0,163,0,19,1),(267561,29,1,110,0,1,1),(298112,39,0,277952,0,1,0),(344539,29,1,110,0,1,1),(395451,9,0,197,0,1,0)],
  [(152082,54,0,1,0,125,1),(168998,14,1,131,0,131,0),(180954,29,0,1245,0,2,0),(217829,54,1,5,0,5,0),(220851,29,1,75,0,15,0),(225009,14,0,139,0,1,0),(397975,19,1,44,0,1,0)],
  [(40268,29,1,75,0,15,1),(211580,49,1,722,0,361,0),(265029,9,1,167,0,167,0),(270925,54,0,5,1,5,1),(311909,19,1,428,0,107,0),(335327,9,1,151,0,1,0),(398934,54,1,25,0,1,0)],
  [(22229,4,0,179,0,1,0),(99790,54,1,5,0,5,0),(122989,29,1,1095,0,5,1),(144059,29,1,110,0,1,1),(191208,19,1,131,0,1,0),(219855,29,0,62,0,5,1),(220545,29,1,1965,0,5,1),(223835,9,1,3173,0,167,0),(258211,19,0,236,0,11,0),(328064,49,0,1,0,41,1),(372614,29,0,302,0,15,1),(379280,4,0,191,0,1,0)],
  [(6240,24,0,191,0,1,0),(20879,44,0,1359,0,1,1),(75155,29,0,1245,0,2,0),(135584,44,1,1791,0,1,0),(153902,19,0,398,0,1,0),(154784,14,1,471,0,471,0),(247853,4,0,131,0,1,0),(264725,14,1,151,0,1,0),(273175,29,0,173,0,1,0),(306735,19,0,4,0,11,1),(338501,54,1,2075,0,5,0),(341034,64,0,6847,0,1,0)],
  [(33558,9,1,3173,0,167,0),(48292,19,0,332,0,1,1),(81662,29,1,75,0,15,1),(94950,19,0,788,0,1,1),(104766,54,0,5,1,5,1),(241092,14,0,489,0,1,0),(331639,84,0,1763,0,1,0),(342586,14,0,167,0,1,0),(364839,9,1,6574,0,346,0),(384780,29,1,1110,0,1,0),(396055,69,1,7511,0,29,0)],
  [(43174,29,0,375,0,2,0),(83355,49,0,1,0,41,1),(128551,29,1,65490,0,1,0),(133503,9,1,167,0,167,0),(261872,54,1,517,0,517,0),(323639,29,1,75,0,15,1),(395614,29,0,29202,0,1,0)],
  [(59496,49,1,134,0,67,0),(127264,54,0,755,0,1,0),(159429,19,0,122,0,1,1),(349926,29,0,62,0,5,1),(368225,29,0,550,0,1,0),(371181,39,0,49256,0,1,0)],
  [(166452,4,0,151,0,1,0),(320631,29,0,695,0,1,0)],
  [(3800,29,1,62,0,2,0),(11169,19,1,44,0,11,0),(145991,14,0,139,0,1,0),(155433,9,0,314,0,1,0),(237086,19,1,46604,0,244,0),(250001,19,1,484,0,1,0),(263015,29,1,92630,0,2,0),(264191,19,1,44,0,11,0),(336129,44,1,339,0,1,0)],
  [(3352,29,0,550,0,1,0),(225512,29,1,261075,0,15,1),(274924,39,0,584,0,1,0),(324725,24,0,1727,0,1,0),(326911,9,1,346,0,346,0),(383443,24,0,1727,0,1,0)],
  [(22853,44,0,303,0,1,1),(29451,9,0,278,0,1,0),(97565,34,1,163,0,1,0),(134500,39,1,772,0,1,0),(161915,64,0,247,0,1,1),(190173,19,1,484,0,1,0),(265048,29,1,1965,0,5,0),(274109,9,0,314,0,1,0),(312070,29,1,110,0,1,0),(358897,29,1,110,0,1,0),(367755,9,1,382,0,382,0)],
  [(73004,4,0,139,0,1,0),(81969,29,0,5766,0,5,0),(87797,29,1,310,0,310,0),(89469,34,0,113,0,23,0),(335902,14,1,179,0,1,0)],
  [(57125,54,1,5,0,5,0),(121177,24,0,4031,0,1,0),(140989,34,1,978397,0,23,0),(336186,54,0,5,1,5,1),(362913,49,0,1517,0,2,0),(374563,39,0,584,0,1,0)],
  [(19902,29,1,75,0,15,0),(25883,34,0,23,0,11,0),(32516,29,1,1095,0,5,0),(87887,29,0,550,0,1,0),(97669,34,0,1903,0,1,0),(247546,19,1,11,0,1,0),(372674,54,0,1,1,565,1),(394362,14,1,137,0,1,0)],
  [(97051,14,0,139,0,1,0),(136118,29,1,110,0,1,1),(223739,9,1,151,0,1,0),(225653,14,1,137,0,1,0),(228467,9,0,179,0,1,0),(275954,29,1,75,0,15,1),(317673,29,1,110,0,1,1)],
  [(50888,34,0,713,0,1,0),(73101,29,1,1095,0,5,1),(284056,14,1,179,0,1,0),(320439,14,0,139,0,1,0)],
  [(80536,39,0,101,0,16,0),(113503,54,1,295,0,1,0),(158420,54,0,1,1,25,1),(206501,9,0,278,0,1,0),(215920,29,1,110,0,1,0),(250784,19,1,44,0,1,0),(290475,9,1,401,0,401,0),(305727,29,0,362,0,15,0)],
  [(3890,29,1,110,0,1,0),(49986,34,0,713,0,1,0),(94819,29,1,75,0,15,0),(168736,9,1,2831,0,149,0),(214139,4,0,163,0,1,0),(232827,19,0,4,0,11,1),(261439,29,1,75,0,15,0),(283030,54,1,25,0,1,0),(377574,29,1,75,0,15,0)],
  [(49360,29,1,110,0,1,1),(101734,29,1,2685,0,15,1),(143052,19,0,4,0,11,1),(246123,54,1,5,0,5,0),(283468,49,0,1,0,41,1)],
  [(21570,29,0,695,0,1,0),(54116,29,1,75,0,15,0),(122772,54,1,1175,0,5,1),(129482,54,1,25,0,1,0),(217048,14,1,137,0,1,0),(229305,9,0,278,0,1,0),(341139,34,0,781,0,1,0),(383888,19,0,236,0,1,1)],
  [(55699,14,0,573,0,1,0),(96728,29,0,375,0,2,0),(199317,19,0,4,0,67,1),(232116,19,0,274,0,1,1),(234316,49,1,134,0,67,0),(251607,9,0,314,0,1,0),(272536,29,1,110,0,1,1),(330598,29,1,75,0,15,1),(354255,14,1,471,0,471,0),(371926,19,0,122,0,1,1),(389701,9,1,131,0,131,0)],
  [(490,19,1,44,0,11,0),(104300,9,0,278,0,1,0),(124857,54,1,5,0,5,0),(170671,9,0,179,0,1,0),(209665,34,0,3127,0,1,0),(211039,34,0,200123,0,1,0),(249030,29,1,110,0,1,0),(262125,9,0,197,0,1,0),(296919,34,0,113,0,23,0),(349972,19,0,23711,0,1,0)],
  [(30291,19,1,332,0,1,0),(69550,19,1,332,0,1,0),(114808,64,0,1919,0,1,0),(116590,29,1,75,0,15,1),(182481,4,0,163,0,1,0),(289610,9,1,131,0,131,0),(323562,29,1,110,0,1,1),(330551,4,0,131,0,1,0),(346461,34,1,55637,0,23,0),(368434,19,1,788,0,1,0)],
  [(90531,24,0,2759,0,1,0),(99504,19,1,44,0,1,0),(119919,29,1,75,0,15,1),(175124,29,0,550,0,1,0),(194215,24,0,4727,0,1,0),(226916,4,0,199,0,1,0),(306346,44,1,2187,0,1,0),(307333,29,1,110,0,1,1),(314590,29,0,62,0,5,1),(316422,64,0,13,0,43,1),(347081,14,1,471,0,471,0)],
  [(442,29,1,310,0,310,0),(18031,29,1,75,0,15,0),(29080,29,1,110,0,1,0),(104466,29,1,75,0,15,0),(119412,29,1,110,0,1,0),(120710,29,1,110,0,1,0),(122519,19,1,44,0,1,0),(156023,54,0,5,1,5,1),(171120,49,0,2413,0,2,1),(188789,29,1,110,0,1,0),(189988,29,1,110,0,1,0),(206713,19,1,44,0,1,0),(240629,54,0,89,0,1,1),(258292,19,1,44,0,1,0),(364588,14,1,173,0,173,0),(365960,19,1,2134,0,1,0)],
  [(213,19,0,151,0,1,0),(65734,14,1,173,0,173,0),(66086,29,1,110,0,1,1),(83463,29,1,75,0,15,1),(120775,29,1,362,0,2,0),(157731,54,1,5,0,5,0),(189952,9,1,6574,0,346,0),(240315,29,1,110,0,1,1),(244498,29,1,75,0,15,1),(267007,49,1,134,0,67,0),(381602,29,0,62,0,5,1)],
  [(1712,14,1,179,0,1,0),(49713,49,1,382,0,1,1),(62452,29,0,111,0,5,0),(129177,19,0,151,0,1,0),(194903,19,0,332,0,1,1),(200102,29,1,110,0,1,0),(332900,29,1,75,0,15,0),(377337,19,0,332,0,1,1),(379274,29,0,1245,0,2,0),(392575,29,1,75,0,15,0)],
  [(37607,29,0,550,0,1,0),(56665,19,1,278,0,139,1),(99102,29,1,75,0,15,0),(121564,19,1,140767,0,1,1),(126875,14,0,447,0,1,0),(132388,14,0,447,0,1,0),(154486,9,0,278,0,1,0),(221893,54,1,25,0,1,0),(254046,59,1,31,0,31,0),(324842,9,1,274,0,274,0),(333468,14,1,471,0,471,0)],
  [(22270,29,0,550,0,1,0),(35541,29,0,2985,0,2,0),(151667,54,0,5,1,5,1),(152054,19,0,4,0,181,1),(156536,29,1,110,0,1,1),(190078,19,0,1,0,107,1),(257652,19,0,151,0,1,0),(289565,29,1,75,0,15,1),(318019,34,1,3157,0,287,0),(347413,54,1,295,0,1,0)],
  [(29442,29,1,110,0,1,0),(285011,54,1,5,0,5,0),(384687,14,1,179,0,1,0)],
  [(114810,29,1,110,0,1,1),(152122,29,0,550,0,1,0),(158607,29,1,75,0,15,1),(318266,29,1,110,0,1,1)],
  [(45050,44,1,603,0,1,0),(61520,54,1,25,0,1,0),(199344,29,0,550,0,1,0),(301616,54,1,5,0,5,0),(348015,54,0,89,0,1,1)],
  [(29964,9,0,278,0,1,0),(126916,19,0,76436,0,1,0),(131067,14,1,597,0,597,0),(157190,54,1,295,0,1,0),(266902,9,1,149,0,149,0),(309174,29,1,310,0,310,0),(332436,29,0,550,0,1,0),(368010,29,1,110,0,1,0)],
  [(87469,19,1,107,0,107,0),(101631,29,1,110,0,1,0),(190264,49,0,1,0,41,1),(205207,29,1,110,0,1,0),(304512,54,1,5,0,5,0),(312520,29,0,9047,0,1,0),(351317,44,0,1,1,591,1),(379686,19,1,107,0,107,0)],
  [(10234,19,1,11,0,1,0),(60738,24,0,1199,0,1,0),(134078,19,1,163,0,1,0),(168013,29,1,110,0,1,1),(175732,14,0,573,0,1,0),(258657,29,0,302,0,15,1),(280301,29,0,550,0,1,0),(281665,29,1,110,0,1,1),(353594,29,1,110,0,1,1),(364311,29,1,75,0,15,1),(365742,54,1,25,0,1,0)],
  [(5724,14,0,139,0,1,0),(57836,19,0,5566,0,1,0),(106356,54,1,5,0,5,0),(276335,29,1,110,0,1,1)],
  [(28500,19,0,3818,0,1,0),(74350,19,0,5566,0,1,0),(132216,19,1,2116,0,1058,0),(244078,34,0,287,0,53,0),(248369,9,1,167,0,167,0),(363073,19,0,3818,0,1,0)],
  [(112559,29,1,310,0,310,0),(124590,9,0,197,0,1,0),(133794,29,1,310,0,310,0),(155471,54,0,5,1,5,1),(237311,54,0,5,1,5,1),(310157,29,1,75,0,15,0),(315919,9,1,131,0,131,0),(383860,14,1,137,0,1,0)],
  [(199134,29,1,110,0,1,1),(222018,29,0,314,0,1,1),(293709,24,0,1199,0,1,0),(298821,19,1,11,0,1,0),(314912,4,0,163,0,1,0)],
  [(97140,19,1,743636,0,92,1),(104763,29,1,75,0,15,1),(118146,14,0,139,0,1,0),(198685,49,0,7258,0,1,1),(203004,54,0,11,0,25,1),(236740,19,0,67,1,134,1),(300829,14,0,167,0,1,0),(372983,9,0,386,0,1,0)],
  [(14067,19,0,3818,0,1,0),(14856,24,0,167,0,1,0),(78377,19,0,67,1,134,1),(92929,14,0,489,0,1,0),(170539,14,0,139,0,1,0),(182416,14,0,489,0,1,0),(219170,29,0,11222,0,1,0),(233543,34,1,1337,0,191,0),(323721,9,0,386,0,1,0)]
]
private def certChunk12 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(60504,59,0,1,0,93,1),(75523,29,1,1095,0,5,1),(142079,19,1,2116,0,92,0),(154646,49,0,151,1,302,1),(200732,29,0,375,0,2,0),(241513,54,1,25,0,1,0),(266392,19,0,46,0,11,0),(300304,39,0,3392,0,1,0),(328958,34,0,51271,0,1,0),(352787,29,1,75,0,15,1),(396184,14,0,447,0,1,0)],
  [(348840,9,0,278,0,1,0),(367331,19,0,46,0,11,0)],
  [(25614,29,0,27375,0,1,0),(56933,19,1,5896,0,1,0),(90398,24,0,36047,0,1,0),(177771,19,0,151,0,1,0),(238423,29,1,362,0,2,0),(346566,24,1,319,0,1,0),(352536,19,1,44,0,1,0),(371635,24,1,319,0,1,0)],
  [(7523,9,0,278,0,1,0),(205256,29,1,110,0,1,0),(214665,49,0,202,0,1,1),(305122,9,0,278,0,1,0),(331646,9,1,274,0,274,0),(343708,24,0,131,0,1,1),(360334,29,1,110,0,1,0)],
  [(44432,19,0,11,0,8,0),(140078,34,0,8533,0,1,0),(148325,19,1,128,0,8,0),(166686,19,0,11,0,8,0),(224886,29,0,173,0,1,0),(252628,9,1,3173,0,167,0),(274632,24,1,319,0,1,0),(311295,24,1,319,0,1,0),(313977,19,1,32,0,32,0)],
  [(132969,4,0,151,0,1,0),(196434,9,1,567454,0,274,0),(248639,19,0,398,0,1,0),(285715,19,0,151,0,1,0),(336165,19,1,131,0,1,0),(373586,19,0,664,0,1,0),(376325,19,0,664,0,1,0),(394631,19,0,11,0,8,0)],
  [(34608,29,1,110,0,1,1),(46010,19,0,512,0,1,0),(62751,14,1,179,0,1,0),(63194,19,1,256,0,8,0),(97954,14,0,489,0,1,0),(189900,19,0,11,0,8,0),(270431,19,1,737,0,1,0),(341907,29,1,835,0,1,1),(357495,29,0,173,0,1,0),(394740,29,1,75,0,15,1)],
  [(136618,19,0,163,0,8,0),(210913,19,0,11,0,8,0),(214291,24,1,79,0,1,0),(303451,24,0,28199,0,1,0),(355649,34,0,23,0,11,0),(388140,29,1,1705,0,1,0)],
  [(65147,29,1,75,0,15,1),(72251,54,1,781,0,1,0),(82741,4,0,191,0,1,0),(101295,24,1,155527,0,1,0),(125117,29,1,75,0,15,1),(167955,24,1,583,0,1,0),(349081,19,1,524,0,1,0)],
  [(78484,24,0,11,0,1,1),(79403,24,1,151,0,1,0),(226002,19,1,11,0,1,0),(251924,24,1,79,0,1,0),(284356,19,1,1888,0,32,1),(345729,24,0,11,0,1,1),(379815,19,1,11,0,1,0)],
  [(37105,24,1,31,0,1,0),(37468,29,0,62,0,5,1),(122198,44,1,77697,0,291,0),(136347,19,1,64,0,32,0),(164406,29,1,75,0,15,1),(227713,54,0,5,1,5,1),(281109,24,1,3799,0,1,0),(309099,19,1,64,0,32,0)],
  [(3537,4,0,139,0,1,0),(113278,24,1,139,0,1,1),(179009,29,1,4425,0,15,0),(227409,29,1,75,0,15,0),(234603,54,1,45835,0,1,0),(239189,19,0,11,0,8,0)],
  [(154811,34,0,763,0,121,0),(166702,19,0,512,0,1,0),(317179,29,0,550,0,1,0),(342413,14,0,167,0,1,0),(388871,19,1,11,0,1,0),(392918,19,1,64,0,32,1)],
  [(43782,19,1,11,0,1,0),(206830,29,1,110,0,1,0),(234327,4,0,131,0,1,0),(327823,64,1,57577,0,1339,1)],
  [(67050,29,1,545,0,1,0),(96126,54,1,5,0,5,0),(123659,24,1,79,0,1,0),(184257,19,0,1177,0,1,0),(213648,14,1,9727,0,1,0),(219078,29,1,110,0,1,0)],
  [(19881,14,0,489,0,1,0),(100549,24,1,15943,0,1,0),(109635,29,1,110,0,1,1),(174187,4,0,151,0,1,0),(200718,44,0,93939,0,1,0),(287148,24,1,31,0,1,0),(290299,29,1,110,0,1,1),(325103,29,1,110,0,1,1),(348593,19,0,968,0,1,0),(348946,19,0,4768,0,1,0),(381038,29,0,5766,0,1,1)],
  [(11330,19,1,32,0,32,0),(13328,29,1,1095,0,5,1),(112539,19,1,488,0,488,0),(126264,9,1,5206,0,274,0),(153805,29,0,550,0,1,0),(156475,24,1,319,0,1,0),(197563,29,1,110,0,1,1),(211222,19,1,64,0,16,0),(315113,14,1,173,0,173,0),(341350,19,0,398,0,1,0)],
  [(27479,19,0,151,0,1,0),(34599,19,1,32,0,32,0),(64099,9,0,179,0,1,0),(121683,19,0,11,0,8,0),(173405,9,1,3173,0,167,0),(193710,29,0,111,0,5,0),(197523,9,1,2489,0,131,0),(217657,59,1,214,0,1,0),(230955,19,1,64,0,16,0),(264252,34,1,583,0,53,0),(287815,9,1,7258,0,382,0),(347442,24,0,131,0,1,1)],
  [(14339,69,1,262,0,1,1),(19195,19,1,10856,0,184,1),(117700,19,1,1472,0,8,1),(122989,49,1,1406,0,703,1),(170388,19,0,44896,0,1,0),(244955,19,1,25208,0,92,1),(320549,24,0,167,0,1,0),(385963,9,0,386,0,1,0)],
  [(5560,19,0,512,0,1,0),(18209,79,0,8215,0,1,0),(60794,19,1,368,0,184,1),(79112,19,0,2944,0,1,0),(194618,19,1,368,0,184,1),(269526,14,1,471,0,471,0),(291646,19,1,7169,0,1,0),(307696,19,0,107,0,8,1),(388583,24,1,319,0,1,0),(390299,24,0,671,0,1,0)],
  [(35722,19,1,736,0,16,0),(66073,19,0,11,0,8,0),(74302,19,1,1472,0,8,0),(162112,19,1,22448,0,8,0),(182333,29,1,1850,0,1,0),(196723,24,1,31,0,1,0)],
  [(43038,24,0,13079,0,1,0),(70137,19,1,1472,0,8,0),(73231,19,1,368,0,184,0),(257274,19,0,27416,0,1,0),(263430,29,1,75,0,15,1),(288676,19,0,11,0,8,0),(383319,19,1,368,0,184,0)],
  [(153206,39,1,382,0,1,0),(174205,19,1,368,0,184,1),(360898,59,1,512,0,128,0),(384077,19,1,368,0,184,1),(394925,19,0,664,0,1,0)],
  [(6330,19,1,368,0,184,1),(49642,19,1,368,0,184,1),(50811,24,0,15707,0,1,1),(93287,24,0,11,0,1,1),(128097,24,1,79,0,1,0),(161900,19,0,44896,0,1,0),(202374,19,1,368,0,184,1),(274765,19,1,10856,0,184,1),(290141,54,1,1175,0,5,0)],
  [(86019,19,1,2864,0,16,1),(109824,19,1,44,0,1,0),(157463,14,1,193,0,1,0),(181160,59,1,96,0,1,0),(346202,4,0,167,0,1,0),(354511,24,0,11,0,1,1)],
  [(25589,24,0,11,0,1,1),(94265,29,1,66,0,1,0),(188693,54,1,5,0,5,0),(209270,29,1,66,0,1,0),(226449,24,0,11,0,1,1),(272179,19,1,3104,0,32,1),(296173,44,1,603,0,1,0),(319171,29,0,550,0,1,0),(341358,4,0,139,0,1,0)],
  [(118487,14,1,597,0,597,0),(285073,19,1,44,0,1,0),(306119,4,0,131,0,1,0)],
  [(43928,4,0,163,0,1,0),(55379,59,0,8,0,1,1),(108846,19,1,64,0,16,0),(184002,9,1,2831,0,149,0),(274313,19,0,11,0,8,0),(277965,19,0,11,0,8,0),(350453,29,0,2725,0,1,0),(388736,39,0,6278,0,1,0)],
  [(15140,29,1,75,0,15,1),(98354,24,1,31,0,1,0),(121341,29,1,66,0,1,0),(128961,19,1,976,0,16,0),(138746,34,1,4543,0,11,0),(180086,19,0,968,0,1,0),(226573,24,1,199,0,1,0),(296993,29,1,62,0,2,0)],
  [(23079,29,0,111,0,1,1),(326690,24,0,167,0,1,0),(330968,44,0,61,0,27,0),(395244,39,1,772,0,1,0),(398937,19,1,64,0,16,0)],
  [(58287,29,1,310,0,310,0),(76142,54,1,5,0,5,0),(165132,54,0,1,1,565,1),(171542,29,0,111,0,5,0),(248060,19,0,11,0,8,0),(289404,29,0,550,0,1,0),(373052,14,1,137,0,1,0),(392903,29,1,110,0,1,0)],
  [(28092,9,1,10877,0,149,0),(120866,19,0,968,0,1,0),(141997,19,0,11,0,8,0),(148136,19,1,128,0,16,0),(159094,24,0,11639,0,1,0),(307734,4,0,167,0,1,0)],
  [(46432,24,1,79,0,1,0),(97703,24,1,66439,0,1,0),(183672,44,1,167,0,1,0),(285677,49,1,382,0,1,1),(293223,39,0,3938,0,1,0),(337096,14,1,137,0,1,0)],
  [(15080,24,0,11,0,1,1),(46903,24,0,11,0,1,1),(50654,24,0,1727,0,1,0),(138146,29,1,75,0,15,0),(228439,29,1,110,0,1,0),(253632,34,0,1393,0,1,0),(276781,19,1,64,0,32,1),(356649,19,1,11,0,1,0),(374197,19,0,512,0,1,0),(374494,14,1,137,0,1,0)],
  [(65594,19,1,64,0,32,1),(97725,19,0,193,0,8,1),(106540,39,1,49132,0,1,0),(159509,24,0,11,0,1,1),(168195,29,1,1110,0,1,0),(212494,54,1,14335,0,1,0),(386560,24,0,11,0,1,1)],
  [(27050,9,0,278,0,1,0),(34487,24,1,3103,0,1,0),(45337,24,1,319,0,1,0),(61785,19,1,334,0,1,0),(102721,19,0,151,0,1,0),(170424,14,0,167,0,1,0),(205668,29,0,9250,0,1,0),(361860,34,1,197,0,1,0)],
  [(24012,19,0,11,0,8,0),(122900,34,0,23,0,11,0),(132879,19,0,11,0,8,0),(249721,14,0,573,0,1,0),(347202,54,0,11,0,25,1)],
  [(53348,19,1,32,0,32,0),(124298,24,0,107,0,1,1),(185430,14,1,151,0,1,0),(247140,19,0,11,0,8,0),(398917,49,1,362,0,362,0)],
  [(84102,24,1,319,0,1,0),(132423,29,1,75,0,15,1),(167823,24,0,671,0,1,0),(203174,4,0,131,0,1,0),(290377,19,1,64,0,32,0),(291073,19,1,128,0,16,0),(369035,9,0,197,0,1,0)],
  [(5616,54,0,11,0,25,1),(6014,4,0,191,0,1,0),(65246,29,0,1245,0,2,0),(103438,34,0,23,0,11,0),(164523,19,0,11,0,8,0),(167821,19,0,163,0,8,0),(176118,24,1,31,0,1,0),(372587,29,1,310,0,310,0)],
  [(47131,19,1,256,0,8,1),(85953,34,0,23,0,11,0),(293693,24,1,319,0,1,0),(345721,34,0,713,0,1,0)],
  [(64154,9,0,314,0,1,0),(69648,14,1,131,0,131,0),(85224,9,0,386,0,1,0),(229838,19,1,11,0,1,0)],
  [(4760,29,1,110,0,1,0),(21176,34,1,24881,0,1,0),(37988,24,0,11,0,1,1),(103920,49,0,37,1,37,1),(244181,54,1,5,0,5,0),(303091,29,1,110,0,1,0),(370928,14,1,137,0,1,0),(373191,4,0,191,0,1,0)],
  [(28478,34,0,917,0,1,0),(44538,14,0,489,0,1,0),(168304,29,0,550,0,1,0),(227666,19,1,64,0,32,0),(270653,19,0,11,0,8,0),(313718,19,0,11,0,8,0),(380604,24,0,4031,0,1,0),(389706,19,0,11,0,8,0)],
  [(4734,9,0,314,0,1,0),(60032,49,0,41,0,1,1),(85542,19,1,11,0,1,0),(111326,19,1,11,0,1,0),(170363,19,1,11,0,1,0),(188876,19,1,11,0,1,0),(255220,19,1,128,0,16,1),(255985,74,0,3,0,19,1),(308853,9,0,278,0,1,0),(381891,24,1,75919,0,1,0)],
  [(27505,9,0,314,0,1,0),(45572,9,1,149,0,149,0),(106711,14,0,489,0,1,0),(125325,24,0,11,0,1,1),(148335,4,0,131,0,1,0),(192333,24,0,1271,0,1,0),(202438,4,0,131,0,1,0),(252931,19,1,976,0,488,1),(328297,19,0,512,0,1,0),(331460,4,0,179,0,1,0)],
  [(4113,54,1,5,0,5,0),(57982,9,1,2869,0,1,0),(61167,34,0,1243,0,287,0),(199670,19,0,968,0,1,0),(272480,49,1,166,0,166,0),(330089,24,1,31,0,1,0),(355595,14,0,489,0,1,0),(360716,29,0,550,0,1,0)],
  [(83542,24,1,319,0,1,0),(103009,19,0,11,0,8,0),(131711,24,0,28391,0,1,0),(154191,24,1,103,0,1,0),(201124,29,1,110,0,1,1),(305926,19,0,11,0,8,0),(339849,19,1,32,0,32,0),(361301,14,1,131,0,131,0)],
  [(40197,19,1,1472,0,8,0),(143775,9,0,386,0,1,0),(185605,19,1,1472,0,8,0),(244925,19,0,2944,0,1,0),(292041,4,0,191,0,1,0),(396909,19,0,512,0,1,0)],
  [(57588,19,1,736,0,16,0),(94842,19,0,11,0,8,0),(105017,19,0,968,0,1,0),(127372,19,1,43424,0,8,0),(346404,19,1,736,0,16,0)],
  [(154837,19,1,11,0,1,0),(174483,9,1,149,0,149,0),(198265,19,0,968,0,1,0),(204962,49,1,67,0,1,0),(254079,19,1,11,0,1,0),(265992,19,1,11,0,1,0),(280779,19,1,736,0,16,1)],
  [(123555,29,0,550,0,1,0),(130006,19,1,11,0,1,0),(181016,9,0,197,0,1,0),(258036,19,1,368,0,184,1),(273815,29,0,550,0,1,0),(364635,29,1,75,0,15,1),(368462,14,0,573,0,1,0),(382578,19,0,512,0,1,0),(395973,29,1,1095,0,5,1)],
  [(138512,19,1,32,0,32,0),(190938,24,0,3239,0,1,0),(199303,19,1,488,0,488,0),(208546,29,0,579,0,1,0),(372520,19,1,32,0,32,0)],
  [(10683,19,0,14344,0,1,0),(47784,19,1,944,0,944,0),(55489,19,1,139,0,139,0),(106371,54,0,121,0,5,1)],
  [(4937,24,1,79,0,1,0),(10845,19,0,11,0,8,0),(51677,19,0,11,0,8,0),(105822,24,1,319,0,1,0),(116754,4,0,131,0,1,0),(128526,14,1,471,0,471,0),(199691,49,0,37,1,37,1),(239964,19,0,11,0,8,0),(244722,19,1,2768,0,2768,0),(264836,19,1,32,0,32,0),(309892,19,1,32,0,32,0),(369426,24,1,319,0,1,0),(381172,19,1,32,0,32,0)],
  [(46832,14,1,131,0,131,0),(47692,64,1,31,0,1,0),(58430,19,1,1432,0,716,0),(166215,24,1,31,0,1,0),(333516,29,0,375,0,2,0),(343405,59,0,8,0,1,1)],
  [(8652,19,0,1576,0,1,0),(24702,59,1,96,0,1,0),(26192,29,1,66,0,1,0),(81945,9,1,149,0,149,0),(219543,19,1,8768,0,8,0),(283119,19,0,512,0,1,0),(342855,19,1,64,0,32,0),(360069,19,0,11,0,8,0),(380351,19,1,128,0,16,0)],
  [(20400,4,0,131,0,1,0),(37831,64,0,1,0,43,1),(45674,29,1,75,0,15,1),(69678,29,0,2985,0,2,0),(156829,19,0,512,0,1,0),(195658,59,0,31,0,8,1),(218288,34,0,83,0,53,0),(287971,19,0,151,0,1,0),(355546,29,1,1965,0,5,1),(356890,24,0,3503,0,1,0),(399633,19,0,11,0,8,0)],
  [(190665,29,0,318970,0,1,0),(203502,14,1,131,0,131,0),(336327,44,1,603,0,1,0)],
  [(86532,24,1,79,0,1,0),(87134,19,1,11,0,1,0),(105889,19,1,11,0,1,0),(118241,19,1,64,0,32,1),(137677,19,1,163,0,1,0),(287439,29,1,66,0,1,0),(322367,34,1,9779,0,11,0),(333686,14,0,447,0,1,0)],
  [(168493,29,1,110,0,1,1),(205678,19,1,11,0,1,0),(259543,19,1,128,0,16,1),(296833,29,1,362,0,2,0),(388663,19,1,1474,0,1,0)],
  [(16687,14,0,489,0,1,0),(17138,19,0,332,0,1,1),(57544,54,0,71,0,1,1),(267442,54,1,25,0,1,0),(276704,54,0,5,1,5,1),(338886,29,1,75,0,15,1)],
  [(14513,9,1,2831,0,149,0),(38880,9,1,2869,0,1,0),(138416,19,0,122,0,11,0),(153025,39,0,584,0,1,0),(295785,49,0,37,1,37,1),(316834,9,1,2831,0,149,0),(381624,9,0,386,0,1,0)],
  [(42458,29,1,75,0,15,1),(57695,9,0,386,0,1,0),(231899,19,1,3454,0,1,1),(312693,29,0,375,0,2,0),(386254,24,0,13079,0,1,0),(389018,19,1,412,0,1,0)],
  [(12348,29,1,110,0,1,0),(33428,9,1,151,0,1,0),(345597,54,0,121,0,5,1),(349704,54,0,5,1,5,1),(390110,29,0,550,0,1,0)],
  [(68330,19,1,244,0,244,0),(198498,29,1,110,0,1,0),(261679,9,1,167,0,167,0),(382345,9,0,386,0,1,0),(395721,9,1,131,0,131,0)],
  [(83342,39,0,584,0,1,0),(110267,49,0,131,0,2,1),(125876,44,1,909,0,303,0),(148196,14,1,597,0,597,0),(193890,29,1,75,0,15,1),(377985,29,0,375,0,2,0),(390027,19,0,4,1,388,1)],
  [(83805,34,1,39893,0,973,0),(104362,29,1,75,0,15,1),(133685,64,0,31,1,12493,1),(196520,9,1,382,0,382,0),(240841,54,0,5,1,5,1),(261373,34,1,8393,0,763,0),(267816,29,1,110,0,1,1),(343518,29,0,985,0,1,0),(388128,19,0,388,0,11,0),(397344,34,1,2101,0,1,0)],
  [(7996,9,1,382,0,382,0),(189774,29,0,550,0,1,0),(205717,54,0,5,1,5,1),(216257,94,0,1,0,2147,1),(248892,24,1,139,0,1,0),(367594,29,0,375,0,2,0),(369408,34,1,1043,0,149,0),(377442,24,0,167,0,1,0),(393949,29,1,9825,0,1,0)],
  [(16038,49,1,166,0,166,0),(17151,9,1,346,0,346,0),(111740,49,1,79,0,79,0),(215838,29,1,110,0,1,1),(257600,54,0,1,1,25,1),(272177,44,1,183,0,1,0)],
  [(247889,19,1,11,0,1,0),(256786,24,0,191,0,1,0),(303725,19,1,1474,0,1,0),(319675,19,1,11,0,1,0),(327661,19,1,11,0,1,0)],
  [(13770,24,0,671,0,1,0),(63114,9,1,151,0,1,0),(67101,29,0,550,0,1,0),(94595,19,0,46,0,11,0),(109506,4,0,131,0,1,0),(178223,29,1,110,0,1,1),(191340,14,1,137,0,1,0),(193693,54,1,5,0,5,0),(319403,54,1,61,0,1,0)],
  [(29429,14,1,151,0,1,0)],
  [(8495,19,1,11,0,1,0),(116975,19,1,9476,0,92,1),(126974,19,0,398,0,1,0),(160414,19,0,22172,0,1,0),(203117,19,1,12604,0,6302,1),(218737,29,0,62,0,5,1),(221861,49,1,202,0,101,0),(316561,19,1,11,0,1,0)],
  [(23450,9,1,346,0,346,0),(72541,34,1,197,0,1,0),(75356,19,1,11,0,1,0),(124657,29,0,695,0,1,0),(178700,19,1,559084,0,46,1),(195273,29,1,110,0,1,0),(248990,4,0,191,0,1,0),(259670,29,1,75,0,15,0),(286490,19,1,11,0,1,0),(297390,29,0,1245,0,2,0),(322106,9,0,278,0,1,0)],
  [(76637,54,1,5,0,5,0),(248315,29,1,75,0,15,1),(257581,19,0,398,0,1,0),(306523,19,0,3818,0,1,0),(318546,14,0,167,0,1,0),(349913,29,0,695,0,1,0),(372581,29,1,1095,0,5,1)],
  [(30806,54,1,5,0,5,0),(56950,34,1,4543,0,11,0),(153213,19,0,1177,0,1,0),(189380,49,1,79,0,79,0),(205903,19,0,46,0,11,0),(223459,9,1,7258,0,382,0),(265821,54,0,5,1,5,1)],
  [(62019,9,0,386,0,1,0),(91653,29,0,314,0,1,1),(116563,44,0,243,0,1,1),(249946,29,1,110,0,1,1),(307506,44,0,10207,0,1,0),(327543,34,0,11627,0,1,0),(339871,29,1,110,0,1,1)],
  [(804,29,0,375,0,2,0),(9679,4,0,151,0,1,0),(274936,4,0,199,0,1,0),(393415,39,0,584,0,1,0)],
  [(16291,29,1,75,0,15,1),(169247,54,1,25,0,1,0),(192704,29,1,66,0,1,0),(222921,29,0,550,0,1,0),(284711,29,1,75,0,15,1),(349718,14,1,151,0,1,0)],
  [(64508,9,1,274,0,274,0),(103269,29,0,550,0,1,0),(173515,29,1,237765,0,1,1),(227819,24,0,4223,0,1,0),(274930,29,0,111,0,1,1),(284278,14,1,151,0,1,0),(315797,54,1,5,0,5,0),(338006,19,0,596,0,107,0),(375029,9,1,167,0,167,0),(384575,29,0,62,0,5,1),(394750,34,1,803,0,11,0)],
  [(50332,74,1,11001,0,19,0),(67858,4,0,131,0,1,0),(83766,9,0,197,0,1,0),(141173,9,0,386,0,1,0),(228755,14,1,137,0,1,0),(240030,49,1,79,0,79,0),(281827,49,0,37,1,37,1),(300198,39,1,7831,0,1,0),(326974,59,1,604,0,2,0),(358126,29,0,25345,0,1,0)],
  [(31414,54,0,1,0,125,1),(47683,19,1,28417,0,28417,0),(89914,29,1,62,0,2,0),(95026,19,1,11,0,1,0),(214661,59,1,173,0,1,0),(231883,4,0,163,0,1,0),(313762,54,0,5,1,5,1),(376769,19,1,11,0,1,0)],
  [(2944,14,0,181,0,1,0),(25349,54,1,5,0,5,0),(52487,9,0,278,0,1,0),(121183,19,0,1,0,103,1),(194828,19,1,67,0,1,0),(201690,54,0,913,0,5,0),(232908,49,1,79,0,79,0),(271767,19,0,1,0,122,1),(299451,54,0,5,1,5,1),(391499,29,1,1095,0,5,0),(394310,9,1,151,0,1,0)],
  [(144664,29,1,75,0,15,1),(387816,4,0,139,0,1,0),(391710,14,1,151,0,1,0)],
  [(159196,19,0,4,0,11,1),(181978,49,1,202,0,101,0),(207993,9,1,3173,0,167,0),(292713,24,0,477311,0,1,0),(346997,49,1,398,0,199,0)],
  [(5286,4,0,139,0,1,0),(12576,19,1,131,0,1,0),(14669,24,1,139,0,1,0),(66821,9,1,3173,0,167,0),(77913,29,1,75,0,15,0),(99105,14,1,131,0,131,0),(183478,29,1,75,0,15,0),(310244,54,1,25,0,1,0),(319647,9,1,2489,0,131,0),(329800,49,0,139,0,1,1),(348310,19,1,113836,0,149,0),(388902,19,1,737,0,1,1)],
  [(60758,29,1,298,0,1,0),(163550,29,0,173,0,1,0),(189296,14,1,131,0,131,0),(211342,9,0,278,0,1,0),(250087,4,0,131,0,1,0),(367252,29,1,2685,0,15,1)],
  [(27046,29,1,110,0,1,1),(115420,4,0,191,0,1,0),(164958,29,1,5475,0,1,1),(192942,19,0,398,0,1,0),(247860,29,1,110,0,1,1),(301892,29,1,110,0,1,1),(389095,29,0,1245,0,2,0)],
  [(1974,29,0,1245,0,2,0),(180499,29,1,545,0,1,0)]
]
private def certChunk13 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(74579,29,1,66,0,1,0),(145601,14,0,489,0,1,0),(254456,19,1,737,0,1,1),(316766,19,0,4,0,67,1),(327417,19,0,236,0,1,1),(397864,24,0,1271,0,1,0)],
  [(16490,19,0,236,0,11,0),(19763,29,1,66,0,1,0),(34228,24,0,191,0,1,0),(59891,4,0,199,0,1,0),(233526,29,1,66,0,1,0),(235693,29,1,66,0,1,0),(255086,19,0,4,1,236,1),(295295,54,1,25,0,1,0)],
  [(130877,19,1,484,0,1,0),(190496,54,0,11,0,25,1),(249768,9,0,197,0,1,0),(274067,54,0,5,1,5,1),(298154,19,0,3674,0,1,1),(345210,29,1,75,0,15,1)],
  [(123337,29,0,2725,0,1,0),(132883,19,0,4,1,236,1),(190833,9,1,151,0,1,0),(237223,9,1,149,0,149,0),(245371,24,0,51887,0,1,0),(267061,19,1,332,0,1,0)],
  [(16093,19,1,596,0,298,0),(196924,34,1,1679,0,23,0),(233388,34,0,10619,0,23,0),(348143,24,0,1199,0,1,0),(350332,29,1,5475,0,1,0),(367704,29,1,1705,0,1,0)],
  [(1019,29,1,2685,0,15,1),(12990,29,1,75,0,15,1),(25023,19,0,46948,0,1,0),(66966,19,1,737,0,1,0),(175993,29,1,110,0,1,1),(205473,29,1,6490,0,1,1),(320327,34,0,200123,0,1,0),(360391,54,0,1,1,25,1)],
  [(24125,29,1,75,0,15,0),(115802,14,1,137,0,1,0),(153327,49,1,67,0,1,0),(188385,14,0,139,0,1,0),(190156,9,1,382,0,382,0),(258304,44,0,519,0,1,1),(285208,54,1,193,0,193,0),(301829,54,1,5,0,5,0),(363681,19,1,11,0,1,0),(385054,4,0,199,0,1,0)],
  [(27682,19,1,11,0,1,0),(44897,19,1,11,0,1,0),(84145,19,1,11,0,1,0),(114008,19,1,107,0,107,0),(136239,34,0,407,0,1,0),(142578,59,0,382,0,1,1),(161566,29,1,835,0,1,1),(185453,24,0,54839,0,1,0),(332251,19,1,334,0,1,0),(377147,29,0,550,0,1,0)],
  [(28749,34,0,23,0,11,0),(90904,54,1,5,0,5,0),(153365,29,1,110,0,1,0),(229853,9,1,10066846,0,382,0),(243140,54,0,5,1,5,1),(299262,54,1,671,0,671,0),(386438,9,0,278,0,1,0)],
  [(47424,29,0,2985,0,2,0),(90677,54,0,5,1,5,1),(125419,9,1,2869,0,1,0),(156161,19,0,4,0,11,1),(167491,19,0,484,0,1,1),(215515,34,0,23,0,11,0),(216925,9,1,2869,0,1,0),(283261,14,1,193,0,1,0),(351665,34,0,8533,0,1,0)],
  [(109029,34,1,2627,0,37,0),(144975,9,0,179,0,1,0),(227814,29,1,545,0,1,0),(345980,19,0,151,0,1,0),(378207,14,1,179,0,1,0)],
  [(19632,14,1,131,0,131,0),(25666,29,1,75,0,15,1),(71096,29,0,4175,0,1,0),(248426,29,1,75,0,15,1),(305156,29,0,302,0,15,1),(319002,34,0,3841,0,1,0)],
  [(1653,19,1,44,0,11,0),(41473,19,0,692,0,11,0),(72252,29,1,310,0,310,0),(76217,24,0,167,0,1,0),(152132,54,0,11,0,25,1),(294131,29,1,75,0,15,0),(317673,64,1,1843,0,1,0),(369789,34,0,1337,0,23,0)],
  [(137461,29,1,110,0,1,1),(173810,19,1,332,0,1,0),(219161,34,0,1529,0,1,0),(372239,19,1,737,0,1,1)],
  [(133948,24,1,4387,0,1,0),(303983,24,1,1507,0,1,0),(341533,49,0,1,0,118,1)],
  [(33529,34,0,23,0,11,0),(71594,44,0,4619,0,1,0),(124039,14,1,597,0,597,0),(147415,29,1,75,0,15,1),(294396,19,1,11,0,1,0),(345382,29,0,62,0,5,1)],
  [(29080,54,0,5,1,5,1),(30165,29,1,110,0,1,1),(273028,14,1,193,0,1,0),(279539,54,0,3725,0,1,0),(388870,54,0,5,1,5,1)],
  [(39535,29,0,375,0,2,0),(75909,29,0,362,0,15,0),(158324,34,1,3427,0,1,0),(330281,19,0,151,0,1,0),(399152,29,1,110,0,1,0)],
  [(25327,29,0,111,0,1,1),(54571,19,1,139,0,139,0),(57267,29,1,75,0,15,1),(128625,19,0,4,0,11,1),(131881,19,0,332,0,1,1),(278731,19,0,4,0,11,1),(298413,14,0,573,0,1,0),(336765,29,1,1095,0,5,1)],
  [(30046,19,0,4,0,11,1),(100358,19,0,4,0,11,1),(139857,34,0,23,0,11,0),(148167,49,1,382,0,1,1),(379987,29,0,1245,0,2,0),(382827,9,1,2831,0,149,0)],
  [(88467,34,1,197,0,1,0),(112497,4,0,139,0,1,0),(200546,14,1,151,0,1,0),(235412,9,1,167,0,167,0),(246334,14,1,471,0,471,0),(259349,34,0,3841,0,1,0),(366528,29,0,5973,0,1,0)],
  [(82109,29,0,550,0,1,0),(152179,29,0,550,0,1,0),(263909,29,1,75,0,15,1),(278597,59,1,41396,0,1,0),(373789,19,1,298,0,1,0),(387331,29,0,73630,0,1,0)],
  [(98733,19,1,548,0,548,0),(266849,9,1,274,0,274,0),(318888,4,0,131,0,1,0)],
  [(33560,44,0,1,0,303,1),(50143,34,0,19481,0,1,0),(122011,14,1,131,0,131,0),(186260,29,0,302,0,15,1),(194540,29,0,985,0,1,0),(280593,34,0,23,0,11,0),(350873,29,1,1095,0,5,1)],
  [(6473,29,1,75,0,15,1),(26307,34,0,13667,0,1,0),(34681,29,0,1245,0,2,0),(77830,54,1,5,0,5,0),(82581,34,0,23,0,11,0),(84830,34,1,1679,0,23,0),(125999,49,1,17018,0,67,0),(127604,14,1,471,0,471,0),(145586,29,1,110,0,1,1)],
  [(55844,34,0,713,0,1,0),(57220,29,1,75,0,15,0),(167083,29,1,110,0,1,0),(229679,19,1,278,0,139,0),(264450,29,1,75,0,15,0)],
  [(105732,49,0,1,0,118,1),(121244,34,0,1393,0,1,0),(198673,4,0,139,0,1,0),(219542,24,0,167,0,1,0),(234170,14,1,137,0,1,0),(236158,14,0,447,0,1,0),(243415,29,0,550,0,1,0),(301176,29,1,110,0,1,1),(339341,4,0,139,0,1,0)],
  [(143043,29,1,110,0,1,0),(153039,24,1,15811,0,1,0),(171203,29,1,110,0,1,0),(178578,9,1,346,0,346,0),(270547,29,1,75,0,15,0),(277757,29,1,75,0,15,0),(336112,29,0,375,0,2,0),(339553,39,0,3392,0,1,0),(350783,4,0,179,0,1,0),(388079,29,1,110,0,1,0)],
  [(4148,54,1,25,0,1,0),(30874,9,1,274,0,274,0),(84154,29,1,110,0,1,1),(114137,29,1,75,0,15,1),(222330,19,1,11,0,1,0),(334786,64,0,1,1,403,1)],
  [(11617,19,1,11,0,1,0),(39677,29,0,362,0,15,0),(193959,29,0,550,0,1,0),(199520,9,1,346,0,346,0)],
  [(94581,54,0,5,1,5,1),(219937,29,0,894,0,1,1),(242277,4,0,151,0,1,0),(245103,29,0,111,0,1,1),(284083,19,1,652,0,1,0),(330995,39,1,772,0,1,0),(387832,49,1,2242,0,2,0)],
  [(76011,19,1,428,0,107,0),(171065,74,0,1,0,31,1),(206820,54,1,5,0,5,0),(310748,24,0,2759,0,1,0)],
  [(21766,4,0,131,0,1,0),(113055,19,0,4,0,11,1),(117686,19,0,484,0,1,1),(132143,54,1,5,0,5,0),(145141,29,1,545,0,1,1),(223823,19,1,131,0,1,0),(233506,99,1,4399,0,1,0),(272522,19,0,4,0,11,1),(278924,19,0,4,0,11,1)],
  [(32637,19,0,4,0,11,1),(126938,29,0,111,0,5,0),(194074,59,0,523,1,3138,1),(234343,19,1,14396,0,14396,0),(236762,29,1,1965,0,5,0)],
  [(49379,29,1,110,0,1,1),(146965,24,0,7031,0,1,0),(244805,29,0,894,0,1,1),(299307,49,0,82,1,82,1)],
  [(31876,14,0,139,0,1,0),(201914,29,1,310,0,310,0),(202693,29,1,75,0,15,0),(220108,24,0,167,0,1,0),(220909,14,1,597,0,597,0),(241402,34,0,917,0,1,0)],
  [(211648,29,0,550,0,1,0),(236189,29,0,29202,0,1,0),(297980,14,1,471,0,471,0),(303448,14,0,139,0,1,0),(355880,29,1,1705,0,1,1)],
  [(7004,24,0,1727,0,1,0),(61033,19,1,484,0,1,0),(165050,19,1,244,0,244,0),(241453,34,0,407,0,1,0),(336472,49,0,21293,0,1,1)],
  [(151336,29,1,75,0,15,0),(173795,54,0,5,1,5,1),(199174,19,1,253,0,1,0),(207851,29,1,75,0,15,0),(233101,29,1,75,0,15,0),(263423,19,0,3818,0,1,0)],
  [(10673,29,1,75,0,15,1),(334784,29,1,110,0,1,1)],
  [(68747,29,1,75,0,15,1),(73676,19,0,46,0,11,0),(79846,79,1,40,0,1,0),(114074,19,0,9062,0,1,0),(184335,54,0,1727,0,1,0),(210294,9,0,197,0,1,0),(236223,19,0,5566,0,1,0),(253393,64,1,560347,0,1,0),(264832,9,0,314,0,1,0),(313141,24,0,3503,0,1,0)],
  [(77946,44,1,31,0,1,0),(93409,29,1,6490,0,1,0),(117931,29,0,111,0,5,0),(164563,54,0,5,1,5,1),(244313,69,1,259,0,259,0),(383850,19,1,2116,0,92,0)],
  [(25051,14,0,447,0,1,0),(76701,29,0,1826,0,1,0),(174175,89,1,11,0,11,0),(189698,19,0,46,0,11,0),(282123,54,0,5,1,5,1),(289867,54,0,103,0,5,0),(309455,19,0,46,0,11,0),(319977,29,1,110,0,1,1)],
  [(51118,29,1,110,0,1,0),(57627,24,1,1243,0,1,0),(87182,9,1,274,0,274,0),(99326,29,1,75,0,15,0),(126416,29,1,75,0,15,0),(132709,59,0,12,0,31,1),(167119,54,0,103,0,5,0),(204950,29,1,144255,0,2445,0),(207783,29,1,310,0,310,0),(209302,9,0,278,0,1,0),(287833,24,1,163,0,1,0),(316244,14,1,193,0,1,0)],
  [(82195,4,0,131,0,1,0),(116004,19,1,9476,0,92,1),(199194,19,0,3818,0,1,0),(328866,29,0,985,0,1,0),(359942,19,1,11,0,1,0)],
  [(24820,29,0,894,0,5,0),(79159,4,0,131,0,1,0),(97037,9,1,131,0,131,0),(110342,4,0,139,0,1,0),(162941,29,1,110,0,1,0),(198345,49,0,1,1,158,1)],
  [(6616,14,0,573,0,1,0),(119116,54,1,295,0,1,0),(184206,29,1,110,0,1,1),(274115,24,0,6527,0,1,0),(369457,29,1,110,0,1,1)],
  [(257333,54,1,25,0,1,0),(282028,49,0,131,1,131,1),(322986,9,0,278,0,1,0)],
  [(1670,49,1,74,0,1,0),(6422,19,1,42436,0,103,0),(64083,19,1,737,0,1,0),(68299,29,1,75,0,15,1),(115844,4,0,179,0,1,0),(144151,14,0,139,0,1,0),(286787,14,0,573,0,1,0),(296810,34,1,17869,0,107,0),(338982,29,1,62,0,2,0),(339141,29,0,1245,0,2,0),(367824,14,0,181,0,1,0),(388325,29,1,1110,0,1,0)],
  [(61908,34,0,917,0,1,0),(80787,19,1,334,0,1,0),(141718,29,0,173,0,1,0),(175620,54,0,5,1,5,1),(270150,9,1,131,0,131,0),(339043,19,0,398,0,1,0)],
  [(27870,29,0,314,0,5,0),(100932,54,1,5,0,5,0),(192952,29,1,110,0,1,0),(211556,29,0,894,0,5,0),(328665,54,1,25,0,1,0),(329432,49,0,82,1,82,1),(341469,29,1,75,0,15,0),(395598,49,0,1,0,118,1)],
  [(11836,29,0,550,0,1,0),(30558,29,1,8812122,0,1,0),(31636,4,0,191,0,1,0),(89306,4,0,139,0,1,0),(310951,19,1,197,0,197,0),(338613,29,1,66,0,1,0),(362819,54,0,5,1,5,1),(363983,4,0,163,0,1,0)],
  [(26147,39,0,1208,0,1,0),(117326,19,0,398,0,1,0),(161647,24,1,163,0,1,0),(272845,9,0,179,0,1,0),(364288,94,1,131,0,131,0),(374855,29,0,19690,0,1,0)],
  [(113300,34,1,8897,0,217,0),(119998,19,0,2596,0,1,1),(136133,54,1,25,0,1,0),(209778,14,0,489,0,1,0),(348974,54,1,4183,0,1,0)],
  [(70907,9,0,386,0,1,0),(126517,29,0,550,0,1,0),(128582,29,1,75,0,15,0),(218085,29,1,2865,0,1,0),(221213,44,1,183,0,1,0),(240812,4,0,131,0,1,0)],
  [(64534,29,0,375,0,2,0),(213581,29,1,66,0,1,0),(292203,19,1,44,0,1,0)],
  [(6289,29,1,4425,0,15,1),(70394,29,0,375,0,2,0),(82098,49,0,2869,0,1,1),(255188,29,0,1245,0,2,0),(282749,29,1,75,0,15,1),(331025,29,0,5973,0,1,0)],
  [(9456,29,1,110,0,1,1),(169632,19,0,4,0,11,1),(172470,19,0,4,0,11,1),(176378,29,0,375,0,2,0),(232305,4,0,131,0,1,0),(239130,19,0,4,0,11,1),(349414,39,0,101,0,16,0)],
  [(24049,34,0,869,0,287,0),(67071,29,1,75,0,15,0),(120329,24,1,139,0,1,0),(175046,29,1,75,0,15,0),(298647,9,1,6574,0,346,0),(325600,29,1,110,0,1,0),(342070,9,1,6574,0,346,0),(368739,9,0,278,0,1,0),(397067,24,0,14279,0,1,0)],
  [(23484,29,1,66,0,1,0),(57925,29,1,66,0,1,0),(67731,19,0,4,0,11,1),(68493,29,0,375,0,2,0),(222246,69,1,19082,0,203,0),(272110,29,0,985,0,1,0),(288556,19,0,4,0,11,1),(347563,29,1,75,0,15,1),(348650,24,0,4247,0,1,0),(388919,29,1,5402,0,1,0)],
  [(22675,4,0,191,0,1,0),(121865,4,0,131,0,1,0),(221052,54,1,5,0,5,0),(249528,29,0,111,0,1,1),(358621,54,0,1,0,125,1)],
  [(162929,19,0,398,0,1,0),(180826,19,0,388,0,1,1),(202016,19,1,167,0,1,1),(203766,4,0,179,0,1,0),(279884,19,1,262,0,1,1),(310758,19,0,692,0,1,1),(343964,54,0,1,1,25,1),(386387,19,1,262,0,1,1)],
  [(1474,29,0,2985,0,2,0),(15212,34,0,193,0,11,0),(28714,19,0,4,0,67,1),(99791,34,0,1043,0,11,0),(122905,29,1,75,0,15,1),(286585,29,0,375,0,2,0),(315470,29,1,1110,0,1,0)],
  [(138673,14,1,471,0,471,0),(197521,49,0,82,1,82,1),(204764,54,1,25,0,1,0),(217901,29,1,110,0,1,1)],
  [(37299,54,0,5,1,5,1),(41952,49,1,358,0,179,1),(245022,54,0,1,1,295,1)],
  [(81310,19,0,33154,0,1,0),(98768,19,1,652,0,163,0),(148413,39,1,4399,0,1,0),(172202,24,1,163,0,1,0),(210285,9,0,197,0,1,0),(246979,29,1,1110,0,1,0),(259568,19,0,4,1,388,1),(281730,19,0,103,0,11,0),(312607,4,0,191,0,1,0),(314994,19,1,44,0,11,0)],
  [(101856,19,0,256,0,1,1),(349579,19,1,1432,0,358,0),(351086,29,0,30710,0,1,0),(392927,34,1,197,0,1,0),(395025,29,0,550,0,1,0)],
  [(47434,29,1,110,0,1,1),(84488,14,1,597,0,597,0),(130756,24,1,319,0,1,0),(160827,19,0,11,0,8,0),(309284,29,0,579,0,1,0),(310350,4,0,151,0,1,0),(334622,29,0,314,0,1,1),(380363,19,1,32,0,32,0)],
  [(67262,9,1,3173,0,167,0),(109848,24,0,11,0,1,1),(213004,54,1,25,0,1,0),(231247,19,1,32,0,32,0),(294368,14,1,471,0,471,0),(355674,19,1,131,0,1,0),(368040,19,0,398,0,1,0)],
  [(39230,19,1,64,0,32,0),(55774,19,1,64,0,32,0),(88024,24,1,151,0,1,0),(125337,19,0,11,0,8,0),(179119,24,0,11,0,1,1),(192677,29,0,375,0,2,0),(194660,54,1,5,0,5,0),(308299,49,0,2,1,226,1),(376905,44,1,603,0,1,0),(394829,4,0,199,0,1,0)],
  [(245499,54,1,835,0,1,0),(251337,29,0,375,0,2,0),(262701,29,1,2685,0,15,1),(347897,14,1,151,0,1,0),(359503,4,0,131,0,1,0)],
  [(2818,54,0,5,1,5,1),(32302,19,1,278,0,139,0),(54932,29,1,110,0,1,0),(56267,24,1,5983,0,1,0),(80655,19,0,11,0,8,0),(191975,14,0,573,0,1,0),(197855,29,1,110,0,1,0),(276631,19,1,737,0,1,0),(293401,4,0,191,0,1,0)],
  [(85726,24,0,11,0,1,1),(132857,49,0,82,1,82,1),(142132,24,1,31,0,1,0),(171643,29,0,111,0,5,0),(358786,4,0,139,0,1,0)],
  [(59433,19,1,11,0,1,0),(83914,4,0,167,0,1,0),(88020,54,1,25,0,1,0),(127731,54,1,5,0,5,0),(170686,29,1,327,0,1,0),(316856,19,1,64,0,32,1),(329483,19,1,11,0,1,0),(334894,29,0,375,0,2,0)],
  [(58383,34,0,1529,0,1,0),(175384,24,0,1199,0,1,0),(268279,24,1,268279,0,1,0),(284357,19,1,524,0,1,0),(292058,4,0,163,0,1,0)],
  [(22209,19,1,129328,0,16,1),(133871,54,0,913,0,5,0),(165371,19,1,256,0,8,1),(167843,19,1,64,0,32,1),(228426,49,0,361,1,722,1),(290683,19,1,256,0,8,1),(317289,24,1,319,0,1,0),(398901,24,1,31,0,1,0)],
  [(96319,19,1,256,0,8,1),(104669,29,1,75,0,15,0),(130323,24,0,3503,0,1,0),(230164,29,0,550,0,1,0),(242388,24,1,31,0,1,0),(287763,29,0,111,0,5,0),(364743,14,1,42387,0,597,0),(397155,29,1,110,0,1,0)],
  [(35504,24,0,11,0,1,1),(48129,19,1,44,0,1,0),(112378,34,0,407,0,1,0),(249025,19,0,664,0,1,0),(336955,14,1,151,0,1,0)],
  [(12407,4,0,167,0,1,0),(90140,9,1,167,0,167,0),(240900,19,1,262,0,1,0),(285228,34,0,23,0,11,0),(336347,19,0,968,0,1,0)],
  [(107703,14,0,573,0,1,0),(139319,19,0,11,0,8,0),(151554,24,1,79,0,1,0),(172715,19,0,664,0,1,0),(277510,34,0,713,0,1,0)],
  [(63908,34,0,713,0,1,0),(83387,9,0,197,0,1,0),(178016,29,1,110,0,1,1),(215278,19,0,398,0,1,0),(221983,29,0,1826,0,1,0),(339204,19,1,11,0,1,0)],
  [(23353,54,1,5,0,5,0),(53582,19,1,11,0,1,0),(81224,9,0,179,0,1,0),(101020,19,0,1576,0,1,0),(140111,24,0,11,0,1,1),(145365,29,1,9825,0,1,0),(271198,19,1,64,0,32,1),(336665,14,0,181,0,1,0),(372924,19,0,664,0,1,0)],
  [(37351,19,0,664,0,1,0),(236325,29,1,110,0,1,0),(326712,29,1,110,0,1,0),(347362,24,1,79,0,1,0),(367966,54,0,2101,0,5,0)],
  [(37314,19,1,44,0,1,0),(71370,19,0,968,0,1,0),(91193,54,0,5,1,5,1),(122600,19,0,664,0,1,0),(129354,14,1,137,0,1,0),(146522,19,1,44,0,1,0),(193282,9,1,151,0,1,0),(255604,29,0,111,0,1,1),(287111,34,0,23,0,11,0),(334733,49,0,361,1,722,1),(377203,19,1,44,0,1,0)],
  [(1040,29,1,110,0,1,0),(192873,79,1,20,0,5,0),(198883,19,1,32,0,32,0),(361648,4,0,151,0,1,0)],
  [(74208,29,1,110,0,1,1),(151145,9,0,179,0,1,0),(158781,19,0,11,0,8,0),(192568,4,0,163,0,1,0),(352175,24,1,319,0,1,0)],
  [(38639,24,1,31,0,1,0),(40079,24,0,19367,0,1,0),(110655,34,1,8393,0,763,0),(119038,19,1,2192,0,1096,1),(207177,14,1,193,0,1,0),(211404,14,1,597,0,597,0),(318150,19,1,44,0,1,0),(349806,4,0,139,0,1,0),(365824,19,1,44,0,1,0)],
  [(3028,4,0,151,0,1,0),(53664,14,1,33441,0,471,0),(148179,29,1,75,0,15,0)],
  [(18857,9,1,2489,0,131,0),(25997,19,1,488,0,488,0),(28297,19,0,11,0,8,0),(65161,24,0,11,0,1,1),(141292,19,1,32,0,32,0),(332824,19,1,64,0,16,0),(350325,24,0,11,0,1,1),(387962,34,0,407,0,1,0)],
  [(22863,24,1,319,0,1,0),(91286,29,0,550,0,1,0),(166204,19,1,128,0,8,0),(178027,29,0,579,0,1,0),(202675,29,0,111,0,1,1),(231731,24,1,319,0,1,0),(246169,29,1,362,0,2,0),(393737,59,0,8,1,16,1)]
]
private def certChunk14 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(16060,14,1,597,0,597,0),(128940,29,1,5475,0,1,0),(230988,19,0,11,0,8,0),(266583,29,0,695,0,1,0),(295314,44,1,81,0,27,0),(373716,19,0,664,0,1,0),(388375,29,0,375,0,2,0)],
  [(65545,19,0,664,0,1,0),(88887,29,1,75,0,15,1),(113998,29,1,545,0,1,1),(169615,19,0,11,0,8,0),(179122,24,1,319,0,1,0),(224261,29,0,62,0,5,1)],
  [(38686,24,0,11,0,1,1),(119708,49,0,103,0,2,1),(178811,54,0,1903,0,5,1),(260688,19,1,128,0,16,1),(265341,24,0,11,0,1,1)],
  [(87885,19,0,664,0,1,0),(98859,19,1,7552,0,8,1),(180899,19,1,64,0,32,1),(256837,29,0,111,0,1,1),(342235,19,0,512,0,1,0)],
  [(87247,19,1,736,0,16,0),(98976,34,1,4543,0,11,0),(111799,19,1,736,0,16,0),(176527,19,1,736,0,16,0),(344012,29,1,310,0,310,0)],
  [(31337,19,1,21712,0,16,0),(35855,19,0,2944,0,1,0),(109963,19,1,262,0,1,0),(146472,54,1,25,0,1,0),(200673,14,1,173,0,173,0),(201759,19,0,512,0,1,0),(229061,19,0,11,0,8,0),(232183,19,1,1472,0,8,0)],
  [(74237,19,1,11,0,1,0),(101432,19,1,368,0,184,1),(129104,19,1,368,0,184,1),(162062,19,0,2944,0,1,0),(175987,19,0,664,0,1,0),(218115,54,0,5,1,5,1),(229527,19,1,4232,0,92,1),(264598,14,0,139,0,1,0),(269141,19,1,32936,0,8,1),(274184,14,0,573,0,1,0),(325304,9,0,314,0,1,0),(376494,19,0,512,0,1,0),(383192,19,1,368,0,184,1)],
  [(71075,19,1,368,0,184,1),(154861,14,0,167,0,1,0),(213023,19,1,368,0,184,1),(386163,19,1,368,0,184,1)],
  [(159348,19,1,22448,0,8,1),(172686,19,1,1472,0,8,1),(195832,19,0,968,0,1,0),(322046,19,1,253,0,1,0),(387686,19,0,512,0,1,0)],
  [(175048,19,1,21712,0,16,1),(338398,19,1,736,0,16,1),(350166,19,1,736,0,16,1),(388330,9,1,149,0,149,0)],
  [(38739,19,1,25,0,25,0),(81009,19,0,412,0,25,0),(91809,19,0,10126,0,1,0),(120598,64,0,1,1,403,1),(140746,94,1,29,0,29,0),(233937,44,1,15,0,5,0),(234256,44,1,2715,0,1,0),(249426,19,0,332,0,1,1),(322008,79,0,1342,0,1,0)],
  [(45407,19,0,8150,0,1,0),(57396,19,1,55,0,1,0),(62488,54,1,517,0,517,0),(140515,14,0,489,0,1,0),(145705,39,1,2332,0,1,0),(200573,49,1,134,0,67,0),(291498,19,1,55,0,1,0),(333593,44,0,2595,0,1,0),(388915,34,1,1099,0,157,0)],
  [(32911,34,0,287,0,121,0),(127511,24,0,7991,0,1,0),(268888,19,1,25,0,25,0),(314577,34,0,407,0,1,0),(350305,4,0,199,0,1,0),(391359,4,0,131,0,1,0)],
  [(7941,39,0,584,0,1,0),(12401,19,1,55,0,1,0),(65699,19,1,125,0,5,0),(76354,14,1,173,0,173,0),(126469,19,1,25,0,25,0),(218261,59,0,1,0,426,1),(221465,44,1,75,0,1,0),(257492,4,0,139,0,1,0),(336526,39,0,2768,0,1,0),(361000,44,1,1636875,0,1,0)],
  [(52890,9,0,314,0,1,0),(71444,79,1,88,0,11,0),(79070,19,1,25,0,25,0),(87488,44,1,15,0,5,0),(92658,44,0,111,0,1,1),(98430,19,1,125,0,5,0),(218074,79,0,704,0,1,1),(262214,19,1,55,0,1,0),(268889,19,0,596,0,5,1),(283821,64,0,2041,0,71,0),(352497,59,0,244,0,1,1)],
  [(59825,34,0,6391,0,1,0),(83260,74,0,1,0,249,1),(87215,19,1,965,0,1,1),(147863,19,1,25,0,25,0),(203399,19,1,55,0,1,0),(215742,9,1,6574,0,346,0),(306071,44,1,15,0,5,0),(349204,19,1,81755,0,1,0),(369530,29,0,334,1,19706,1),(378173,19,1,25,0,25,0)],
  [(77594,19,1,25,0,25,0),(93187,69,1,6265,0,1,0),(119146,14,1,33441,0,471,0),(124003,29,1,22,0,1,0),(134381,19,1,55,0,1,0),(146451,79,1,1364,0,1,0),(183535,29,1,22,0,1,0),(323364,19,1,125,0,5,0),(380647,19,1,412,0,412,0),(399074,19,0,550,0,1,0)],
  [(278,64,0,1,0,79,1),(61941,19,0,550,0,1,0),(186973,14,0,447,0,1,0),(209109,54,0,5561,0,1,0),(282723,54,1,151,0,1,1)],
  [(73054,19,1,55,0,1,0),(89960,29,0,158,1,158,1),(140913,19,1,55,0,1,0),(370537,19,1,25,0,25,0)],
  [(168761,19,1,110,0,1,1),(177835,64,0,199,1,3781,1),(253536,19,0,358,0,5,1),(296419,64,1,43,0,1,0),(320078,19,1,1675,0,5,1),(341684,29,0,1,0,111,1)],
  [(68447,14,1,4379,0,1,0),(96311,69,1,1435,0,1,0),(140366,44,0,2727,0,1,0),(341635,19,1,250,0,5,1),(386584,19,0,1310,0,1,0)],
  [(44425,34,1,1829,0,1,0),(47935,19,1,110,0,1,1),(69924,19,1,110,0,1,1),(74668,34,0,371,0,37,0),(125398,19,0,244,0,5,1),(146102,24,0,28391,0,1,0),(185447,64,1,19,0,1,0),(365346,19,1,332,0,1,0),(375774,29,0,3,0,11,1)],
  [(8214,19,0,550,0,1,0),(47463,64,0,1,0,559,1),(49289,19,0,4,0,25,1),(60607,19,1,110,0,1,1),(101607,64,0,19,1,17537,1),(214518,39,0,15794,0,1,0)],
  [(43596,19,0,550,0,1,0),(46872,24,1,163,0,1,0),(81035,14,0,573,0,1,0),(120058,64,0,1,0,247,1),(136505,19,1,1390,0,5,1),(242823,29,0,11,1,11,1),(261540,64,0,247,0,1,1),(308380,34,1,2263,0,73,0),(361804,19,1,3245,0,1,1),(365720,19,1,110,0,1,1)],
  [(158522,19,0,4,0,25,1),(181894,29,1,186,0,62,0),(231215,14,1,597,0,597,0),(306356,4,0,139,0,1,0),(337817,19,0,4,0,25,1),(383465,44,0,1990735,0,1,0)],
  [(48320,19,0,1310,0,1,0),(100702,54,0,1727,0,1,0),(170784,19,1,110,0,1,1),(198876,29,1,222,0,111,0),(244196,19,0,398,0,1,0),(279929,39,1,2862424,0,172,0)],
  [(12473,44,1,15,0,5,0),(19548,19,1,110,0,1,1),(32592,44,1,15,0,5,0),(43177,49,1,137,0,1,1),(55011,54,1,10769,0,10769,0),(83277,19,0,835,0,1,0),(106960,29,0,869,0,1,0),(237439,19,1,250,0,5,1),(260513,39,1,382,0,1,0),(279421,34,1,8393,0,763,0),(281965,29,1,942,0,157,0),(332784,19,0,550,0,1,0)],
  [(26505,79,0,11,0,1,1),(53353,19,0,12463,0,1,0),(70105,19,0,398,0,1,0),(97235,9,0,386,0,1,0),(119062,19,1,250,0,5,1),(190785,4,0,163,0,1,0),(200521,34,1,1829,0,1,0),(210222,19,0,206,0,5,1),(230375,9,1,149,0,149,0),(264057,19,0,4,0,25,1),(346011,29,1,474,0,1,0),(352837,19,1,250,0,5,1)],
  [(74973,69,1,1250,0,50,0),(114751,19,1,50,0,25,0),(155361,9,1,346,0,346,0),(193858,44,1,15,0,5,0),(243300,29,0,222,0,11,1),(320644,34,0,7139,0,1,0),(347877,19,1,1570,0,785,0)],
  [(4138,19,0,550,0,1,0),(141072,19,1,102185,0,5,0),(198412,69,0,137,0,1,0),(228962,29,0,11,1,11,1),(249934,19,0,398,0,1,0),(261011,29,1,278,0,1,0),(264489,24,1,979,0,1,0),(393064,34,0,581,0,31,0)],
  [(17637,49,1,3959,0,1,1),(23240,54,0,1,1,61,1),(44498,44,1,1395,0,1,0),(98313,14,0,489,0,1,0),(150133,9,1,382,0,382,0),(150224,19,1,50,0,25,0),(172502,9,0,386,0,1,0),(174036,19,1,110,0,1,0),(202213,29,0,66,0,1,1),(266679,19,1,50,0,25,0),(306039,19,1,250,0,5,0)],
  [(141551,29,1,803,0,803,1),(186302,4,0,139,0,1,0),(201350,19,1,50,0,25,0),(212399,9,0,197,0,1,0),(225903,39,0,101,0,16,0),(248416,54,0,1,0,71,1),(252842,74,0,191,0,31,0),(338864,54,1,131,0,131,0)],
  [(29919,74,0,1,0,67,1),(81300,59,1,372,0,93,0),(187630,54,1,59,0,59,0),(204424,19,1,110,0,1,0),(213267,54,1,517,0,517,0),(216893,14,0,139,0,1,0),(313290,14,0,167,0,1,0)],
  [(123871,14,1,131,0,131,0),(184627,24,0,191,0,1,0),(188919,19,1,50,0,25,0),(216859,19,0,835,0,1,0),(247238,19,1,110,0,1,0),(384301,9,0,314,0,1,0),(400372,9,0,278,0,1,0)],
  [(67255,4,0,151,0,1,0),(109438,29,1,167,0,1,0),(163173,49,1,173,0,173,1),(213419,34,1,1369,0,37,0),(304182,9,1,167,0,167,0),(316468,19,1,110,0,1,0),(331932,44,0,131,0,1,0),(339208,49,0,1,0,139,1),(355517,64,0,559,0,1,1),(383236,19,0,1310,0,1,0)],
  [(6747,19,0,550,0,1,0),(83836,34,1,1369,0,37,0),(178210,24,0,167,0,1,0),(241697,19,1,250,0,5,0),(267371,44,0,2727,0,1,0),(290151,19,1,110,0,1,0)],
  [(59298,19,1,50,0,25,0),(218763,19,1,50,0,25,0),(246545,29,0,3,0,11,1),(267385,69,0,7175,0,1,0),(267530,64,0,1,0,559,1),(306209,29,0,3,0,11,1),(354397,39,0,19928,0,1,0),(388101,14,1,137,0,1,0)],
  [(16419,19,1,25,0,5,0),(44838,49,0,1,0,41,1),(126929,19,1,25,0,5,0),(138431,19,1,1070,0,5,0),(169979,14,0,447,0,1,0),(186582,34,1,24367,0,3481,0),(193805,19,1,596,0,298,1),(230428,14,1,13659,0,471,0),(275318,34,1,4543,0,11,0),(285534,19,1,25,0,5,0)],
  [(32732,34,1,197,0,1,0),(34401,19,1,220,0,1,0),(75145,19,0,550,0,1,0),(143062,24,0,1199,0,1,0),(143773,54,0,1727,0,1,0),(154098,14,1,151,0,1,0),(173321,39,1,2332,0,1,0),(203144,29,1,249,0,249,0),(240220,19,1,125,0,1,0),(251509,59,1,186,0,93,0),(294518,19,1,220,0,1,0),(366415,19,1,25,0,5,0),(384804,19,0,151,0,1,0)],
  [(5958,19,1,25,0,5,0),(44939,9,0,278,0,1,0),(180075,64,0,13,0,107,1),(191920,74,0,589,0,3,0),(241014,19,1,220,0,1,0),(270214,44,0,2595,0,1,0),(278417,69,1,710,0,710,0)],
  [(51994,44,1,15,0,5,0),(67443,24,0,1199,0,1,0),(203373,19,1,785,0,5,0),(209107,19,0,166,0,5,0),(282925,19,1,125,0,1,0),(343983,4,0,131,0,1,0),(385885,19,1,25,0,5,0)],
  [(44806,14,0,489,0,1,0),(98990,4,0,139,0,1,0),(129979,39,1,5764,0,1,0),(137668,54,1,139,0,139,1),(250240,29,0,69222,0,1,0),(297937,19,0,19588,0,1,0)],
  [(15606,9,1,349,0,1,0),(30398,19,1,220,0,1,0),(102567,19,1,25,0,5,0),(204380,39,0,584,0,1,0),(213249,44,1,15,0,5,0),(245077,19,1,25,0,5,0),(249736,19,0,1310,0,1,0),(294110,44,1,15,0,5,0)],
  [(30270,4,0,191,0,1,0),(127020,4,0,139,0,1,0),(138479,54,0,1,0,89,1),(157443,14,0,447,0,1,0),(212781,19,1,220,0,1,0),(320678,19,1,4775,0,5,0),(339666,19,0,151,0,1,0),(360873,19,1,25,0,5,0)],
  [(105257,54,0,1507,1,1507,1),(105924,4,0,131,0,1,0),(122374,19,1,220,0,1,0),(189143,9,1,382,0,382,0),(207418,19,0,166,0,5,0),(250901,19,1,25,0,5,0),(253772,44,0,11175,0,1,0),(304034,14,0,167,0,1,0),(331977,29,0,978,0,1,1),(343232,19,1,220,0,1,0),(355756,19,1,25,0,5,0),(359411,19,1,25,0,5,0),(391313,19,0,3685,0,1,0)],
  [(58470,14,0,139,0,1,0),(92296,19,1,220,0,1,0),(239215,44,1,8235,0,1,0),(269886,29,1,22,0,1,0),(304342,19,1,25,0,5,0),(351653,49,1,134,0,67,0),(363851,14,1,471,0,471,0)],
  [(44673,29,0,1507,0,1,0),(79711,19,1,1250,0,1,0),(83717,19,1,110,0,1,0),(124297,89,0,53,1,53,1),(193618,19,1,110,0,1,0),(196344,19,1,535,0,5,0),(229050,64,1,60931,0,109,0),(262943,24,0,671,0,1,0),(267681,4,0,199,0,1,0),(330926,19,1,50,0,25,0),(332064,19,1,110,0,1,0),(332998,34,0,917,0,1,0),(363604,9,1,131,0,131,0)],
  [(9201,14,1,471,0,471,0),(47217,44,0,3695,0,1,0),(179117,19,1,110,0,1,0),(217495,19,1,64,0,32,0),(266997,9,0,278,0,1,0),(278940,9,1,274,0,274,0),(292250,19,1,535,0,5,0),(299983,19,0,128,0,5,0),(383627,29,0,62,1,62,1)],
  [(138195,9,1,346,0,346,0),(139680,19,0,412,0,25,0),(301224,54,1,131,0,131,0),(310529,19,0,968,0,1,0),(389661,19,0,6592,0,1,0)],
  [(35018,19,0,2864,0,5,0),(67963,24,0,28391,0,1,0),(77265,24,1,199,0,1,0),(156235,19,1,110,0,1,0),(268884,29,1,302,0,302,0),(295595,34,1,163,0,1,0),(343521,19,0,550,0,1,0),(391822,19,1,110,0,1,0),(400302,14,0,181,0,1,0)],
  [(8012,24,0,11,0,1,1),(103270,19,0,664,0,1,0),(147690,24,1,79,0,1,0),(170479,19,1,110,0,1,0),(193645,19,0,15104,0,1,0),(241966,44,0,107535,0,1,0)],
  [(74916,54,1,61,0,1,0),(118013,19,1,535,0,5,0),(132138,39,0,172,0,101,0),(132742,4,0,179,0,1,0),(263127,19,1,110,0,1,0)],
  [(90541,19,1,50,0,25,0),(142865,44,1,15,0,5,0),(235905,19,0,968,0,1,0),(262619,19,1,1630,0,1,0),(269445,29,1,3441,0,1,0),(291081,4,0,199,0,1,0),(335618,44,1,15,0,5,0),(351659,9,1,167,0,167,0)],
  [(74349,44,0,639,0,1,1),(156563,44,1,1395,0,1,0),(198397,19,0,32,0,25,0),(256088,59,0,96,0,1,1),(265828,19,1,110,0,1,0),(278569,19,0,128,0,5,0),(343252,19,1,50,0,25,0),(380866,19,1,110,0,1,0)],
  [(25856,14,0,447,0,1,0),(44162,24,0,11,0,1,1),(104783,19,1,50,0,25,0),(163895,44,0,4619,0,1,0),(321467,19,0,835,0,1,0),(357374,74,1,9393,0,3,0),(380993,19,1,50,0,25,0)],
  [(66943,19,0,3776,0,5,0),(146251,49,0,254,1,254,1),(162536,24,1,31,0,1,0),(224252,19,0,398,0,1,0),(241183,14,1,173,0,173,0),(270564,19,1,25,0,5,0),(365052,14,0,573,0,1,0),(394512,24,0,11,0,1,1)],
  [(28076,24,0,11,0,1,1),(100467,24,0,11,0,1,1),(105457,19,1,64,0,32,1),(186058,24,0,11,0,1,1),(201216,24,0,11,0,1,1),(244488,9,1,274,0,274,0),(323015,19,0,6250,0,1,0)],
  [(11116,49,0,1,0,41,1),(45788,14,0,447,0,1,0),(210916,29,0,10758,0,1,0),(221864,44,1,15,0,5,0),(229203,19,0,1576,0,1,0),(242567,19,1,25,0,5,0),(263347,19,0,550,0,1,0),(306422,19,1,25,0,5,0)],
  [(35549,24,1,31,0,1,0),(47506,19,1,64,0,32,1),(88203,19,0,664,0,1,0),(113690,19,0,128,0,5,0),(212709,24,1,121423,0,1,0),(239217,4,0,199,0,1,0),(337075,9,0,314,0,1,0),(350655,29,1,186,0,186,0),(391910,24,1,319,0,1,0),(392815,9,0,278,0,1,0)],
  [(69477,24,0,11,0,1,1),(71790,9,0,386,0,1,0),(72480,19,1,25,0,5,0),(74565,19,0,664,0,1,0),(115809,24,0,11,0,1,1),(147481,44,0,11175,0,1,0),(216745,19,0,8150,0,1,0),(228598,29,1,398,0,2,0)],
  [(21292,4,0,163,0,1,0),(23927,19,0,398,0,1,0),(57713,24,0,11,0,1,1),(106960,24,0,167,0,1,0),(208017,4,0,167,0,1,0),(270075,64,1,80327,0,1,0),(343361,24,1,583,0,1,0),(381116,29,0,11,1,11,1),(396400,19,1,220,0,1,0)],
  [(25230,19,1,220,0,1,0),(72899,29,0,66,0,1,1),(93389,9,0,314,0,1,0),(257516,44,0,303,0,5,0),(285083,19,0,550,0,1,0),(298757,44,1,2235,0,1,1),(336641,54,0,113,1,113,1),(369386,29,1,249,0,83,0)],
  [(38311,9,1,346,0,346,0),(102168,44,1,915,0,1,1),(120117,29,0,453,0,1,1),(146716,24,0,107,0,1,1),(191750,19,1,824,0,412,1),(260922,24,0,11,0,1,1),(282941,19,1,220,0,1,0),(319308,24,1,151,0,1,0)],
  [(84483,74,0,53,1,1007,1),(89299,19,1,905,0,905,0),(189597,19,1,785,0,5,0),(248416,74,1,19,0,19,0),(353135,19,0,550,0,1,0),(354808,44,0,963,0,1,1)],
  [(131770,19,1,25,0,25,0),(157898,44,1,2235,0,1,1),(236421,14,1,193,0,1,0),(246184,69,1,2786,0,2786,0),(374003,4,0,191,0,1,0),(395848,14,0,489,0,1,0)],
  [(202586,19,0,256,0,1,1),(303724,24,1,79,0,1,0),(325480,24,1,103,0,1,0),(325579,29,0,1,0,111,1)],
  [(24014,19,1,125,0,5,0),(37525,29,0,222,1,222,1),(40764,19,1,125,0,5,0),(220225,24,0,131,0,1,1),(338204,19,0,32,0,25,0),(395154,19,1,25,0,25,0),(395708,19,1,32,0,32,0)],
  [(115204,24,1,319,0,1,0),(165793,24,1,896071,0,1,0),(227605,19,1,25,0,25,0),(290547,19,0,64,0,5,1),(295965,19,0,151,0,1,0),(340638,24,1,319,0,1,0)],
  [(32511,44,1,15,0,5,0),(95938,4,0,199,0,1,0),(213715,19,0,1192,0,5,0),(320701,29,0,471,0,1,1),(351852,4,0,199,0,1,0)],
  [(44024,4,0,179,0,1,0),(77827,49,0,107,1,107,1),(147611,49,1,226,0,2,0),(220345,24,1,103,0,1,0),(227449,19,1,125,0,5,0),(261179,19,1,25,0,25,0),(345556,59,0,1,0,8,1)],
  [(4319,4,0,131,0,1,0),(15055,19,1,125,0,5,0),(66075,14,1,137,0,1,0)],
  [(7807,49,1,137,0,1,1),(15507,24,1,79,0,1,0),(35707,24,0,11,0,1,1),(144324,19,0,128,0,5,0),(162306,19,1,25,0,25,0),(172819,19,0,968,0,1,0),(224520,14,1,179,0,1,0),(262929,34,1,55583,0,1,0),(307292,19,0,4768,0,1,0),(325795,14,1,131,0,131,0),(333095,19,0,151,0,1,0)],
  [(150908,9,1,2869,0,1,0),(368394,24,1,31,0,1,0),(399516,44,0,17995,0,1,0)],
  [(175870,34,0,11627,0,1,0),(187623,24,0,11,0,1,1),(259440,44,0,835,0,1,0),(335899,19,0,11072,0,5,0),(357679,19,1,8375,0,1,0),(371111,19,1,110,0,1,0),(388798,29,0,334,1,334,1)],
  [(108978,14,0,167,0,1,0),(131584,9,0,197,0,1,0),(134090,29,0,597,0,2,1),(140906,9,1,149,0,149,0),(171252,24,1,2167,0,1,0),(280744,24,1,79,0,1,0),(325324,34,1,1727,0,1,0),(364993,49,0,37,1,37,1)],
  [(35444,19,1,64,0,32,0),(203205,4,0,179,0,1,0),(242315,9,1,21353,0,131,0),(251209,14,0,181,0,1,0),(315127,24,0,11,0,1,1)],
  [(3880,4,0,163,0,1,0),(86817,29,0,3,0,11,1),(113375,19,1,64,0,32,0),(159454,9,1,151,0,1,0),(163205,29,0,111,0,1,1),(328605,24,1,319,0,1,0),(337452,29,0,3,0,11,1),(375498,24,1,319,0,1,0),(399652,59,0,2,1,48,1)],
  [(60122,4,0,179,0,1,0),(113659,9,0,314,0,1,0),(125353,54,0,53801,0,1,1),(132383,19,1,110,0,1,0),(141105,14,0,167,0,1,0),(156473,19,1,110,0,1,0),(203171,9,1,382,0,382,0),(257687,14,0,489,0,1,0),(278947,19,1,110,0,1,0)],
  [(18083,4,0,167,0,1,0),(18462,19,1,110,0,1,0),(123823,19,0,664,0,1,0),(169006,19,0,151,0,1,0),(178999,24,0,11,0,1,1),(199531,44,1,339,0,1,0),(200984,19,1,535,0,5,0),(377874,19,1,64,0,32,0)],
  [(36207,34,0,1393,0,1,0),(103251,44,1,15,0,5,0),(134460,19,1,110,0,1,0),(169460,44,0,290575,0,1,0),(184854,14,0,489,0,1,0),(189106,19,1,965,0,1,0),(246979,19,0,550,0,1,0),(271974,19,1,7850,0,5,0),(345485,19,1,64,0,32,0)],
  [(24848,19,1,110,0,1,0),(64107,19,1,110,0,1,0),(76065,19,1,50,0,25,0),(141102,59,0,12,1,24,1),(204764,4,0,131,0,1,0)],
  [(21959,9,1,131,0,131,0),(43659,19,0,128,0,5,0),(64916,14,0,139,0,1,0),(91270,54,0,59,1,59,1),(109007,19,1,1888,0,32,0),(193471,19,0,32,0,25,0),(284963,19,1,64,0,32,0)],
  [(25323,19,0,968,0,1,0),(76912,14,0,139,0,1,0),(80610,54,1,59,0,59,0),(211889,29,1,22,0,11,0),(284527,19,0,14344,0,1,0),(378256,19,1,25,0,5,0),(384120,19,1,3260,0,1,0)],
  [(27600,19,0,128,0,5,0),(82991,44,1,15,0,5,0),(95731,19,1,220,0,1,0),(100427,4,0,199,0,1,0),(188453,19,1,4775,0,5,0),(195557,19,0,664,0,1,0),(388430,19,1,42020,0,1,0)],
  [(61306,14,1,969789,0,471,0),(133171,59,0,8,1,48,1),(208729,14,1,2690823,0,471,0),(220509,4,0,163,0,1,0),(258213,59,0,8,1,64,1),(276690,19,1,13900,0,1,0),(350792,29,1,906,0,302,0)],
  [(48592,34,1,1331,0,121,0),(111603,34,1,197,0,1,0),(113877,34,0,11627,0,1,0),(296383,14,1,597,0,597,0),(331267,9,0,386,0,1,0),(354283,19,0,1648,0,5,0)],
  [(89733,19,0,550,0,1,0),(150474,9,1,149,0,149,0),(247317,44,1,15,0,5,0),(313388,9,1,274,0,274,0),(366030,19,0,512,0,1,0)],
  [(108780,19,0,550,0,1,0),(119075,4,0,151,0,1,0),(199060,19,0,128,0,5,0),(253849,24,1,31,0,1,0),(388410,19,1,25,0,5,0)],
  [(10694,39,1,7831,0,1,0),(54959,19,0,512,0,1,0),(244126,19,0,398,0,1,0),(359361,19,1,125,0,1,0),(369643,24,1,139,0,1,1)],
  [(11423,29,1,978,0,1,0),(87368,4,0,199,0,1,0),(219163,24,0,1991,0,1,0),(292027,19,1,25,0,5,0),(309820,24,1,79,0,1,0)]
]
private def certChunk15 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(4958,19,1,25,0,5,0),(55376,24,0,11,0,1,1),(96512,4,0,179,0,1,0),(322965,14,1,471,0,471,0),(354254,19,1,220,0,1,0),(356350,44,0,2595,0,1,0),(379742,14,1,193,0,1,0)],
  [(3907,29,1,22,0,1,0),(26127,14,0,489,0,1,0),(46439,19,1,25,0,25,0),(106606,29,0,62,1,62,1),(149047,59,1,2048,0,1024,0),(166393,19,1,55,0,1,0),(183201,19,1,55,0,1,0),(330797,14,0,167,0,1,0),(364209,9,1,2831,0,149,0),(368719,19,1,125,0,5,0)],
  [(134267,19,1,1675,0,5,1),(153696,59,0,16,0,3,1),(225216,19,0,1310,0,1,0),(277762,19,1,25,0,25,0),(357645,69,0,1379,0,1,0)],
  [(85303,19,1,25,0,25,0),(101025,9,1,2869,0,1,0),(228675,74,0,1,1,237,1),(232079,29,0,3,0,11,1),(270370,19,0,128,0,5,0),(329022,19,0,1888,0,5,1),(361684,9,1,3173,0,167,0)],
  [(775,19,0,550,0,1,0),(13800,4,0,151,0,1,0),(48881,19,0,1648,0,5,0),(71822,44,1,114915,0,1,0),(99489,19,1,55,0,1,0),(155007,19,0,256,0,1,1),(210128,59,0,2,1,16,1),(218334,74,0,1,1,109,1),(257829,29,1,2662,0,1,1),(395494,59,1,64,0,1,0)],
  [(71644,39,1,47377,0,1,0),(93016,19,1,55,0,1,0),(303328,24,0,11,0,1,1),(360440,9,0,179,0,1,0)],
  [(40231,14,0,181,0,1,0),(191417,14,1,173,0,173,0),(274803,14,1,173,0,173,0),(375717,34,0,781,0,1,0),(383617,19,1,55,0,1,0),(386827,29,1,222,0,1,0),(395561,9,0,179,0,1,0)],
  [(41754,19,1,125,0,5,0),(62803,14,0,573,0,1,0),(74992,69,1,85070,0,2,0),(94309,19,0,550,0,1,0),(95124,14,1,471,0,471,0),(340105,29,0,453,0,1,1),(379991,19,1,32,0,32,0),(389462,54,0,12851,0,1,0)],
  [(3738,19,0,968,0,1,0),(32506,19,1,32,0,32,0),(42126,19,0,602176,0,1,1),(57187,19,1,55,0,1,0),(111954,19,1,32,0,32,0),(217908,19,0,968,0,1,0),(239980,19,1,25,0,25,0),(292291,34,0,2923,0,1,0),(294966,19,0,256,0,1,1),(308626,19,1,32,0,32,0)],
  [(28557,14,1,597,0,597,0),(29897,59,1,32,0,2,0),(32176,74,0,1,0,67,1),(150491,4,0,151,0,1,0),(198914,19,0,785,0,32,0),(233980,19,1,815,0,1,0),(249040,19,1,55,0,1,0),(287178,14,1,471,0,471,0),(299575,59,0,1,0,8,1),(315687,44,1,15,0,5,0),(387553,14,1,597,0,597,0)],
  [(91591,59,0,74,1,444,1),(162239,54,1,151,0,1,0),(162644,19,1,412,0,412,0),(199339,34,0,917,0,1,0),(269544,14,1,173,0,173,0),(374693,19,0,1310,0,1,0)],
  [(59109,9,1,5206,0,274,0),(136767,94,1,25,0,1,0),(140561,19,0,398,0,1,0),(146622,14,0,167,0,1,0),(215199,14,0,139,0,1,0),(226837,4,0,151,0,1,0),(272311,29,1,278,0,1,0),(317191,29,1,31683,0,179,0),(361116,54,1,61,0,1,0)],
  [(124441,14,1,151,0,1,0),(152876,89,0,146,1,146,1),(221449,19,1,55,0,1,0),(242165,19,1,1675,0,5,1),(243285,19,1,125,0,5,0),(382358,29,1,186,0,62,0)],
  [(7359,19,1,55,0,1,0),(41548,4,0,163,0,1,0),(104532,29,0,471,0,2,1),(116708,44,1,1395,0,1,0),(186662,49,0,41,0,1,1),(187383,44,0,835,0,1,0),(238538,24,1,139,0,1,0),(287972,54,0,59,1,59,1),(385806,19,1,25,0,25,0)],
  [(180467,19,1,25,0,25,0),(213093,34,1,15089,0,1,0),(390294,19,1,55,0,1,0)],
  [(6554,29,1,906,0,453,0),(80342,34,1,197,0,1,0),(85103,4,0,179,0,1,0),(186289,44,1,15,0,5,0),(199963,29,1,197,0,1,1),(216855,29,1,20119,0,11,0),(304861,19,1,25,0,25,0),(334178,69,0,1379,0,1,0),(338573,44,1,83367,0,1,0),(348819,29,0,978,0,1,1),(362796,19,1,125,0,5,0)],
  [(123268,9,0,179,0,1,0),(196584,29,0,62,1,62,1),(235430,29,1,22,0,1,0),(256665,19,1,55,0,1,0),(274727,19,0,550,0,1,0),(330440,14,0,139,0,1,0)],
  [(33253,14,1,4379,0,1,0),(66171,14,1,4379,0,1,0),(73791,29,1,1199,0,11,1),(92279,19,1,25,0,25,0),(141686,14,0,489,0,1,0),(171100,34,0,407,0,1,0),(230709,19,1,25,0,25,0),(339312,44,1,339,0,1,0)],
  [(131141,49,0,37,1,37,1),(133726,24,0,11663,0,1,0),(140854,34,0,1057,0,31,0),(339689,44,1,15,0,5,0),(356685,19,1,25,0,25,0),(375935,19,1,4775,0,25,0),(379473,29,0,3,0,11,1)],
  [(12183,4,0,151,0,1,0),(81361,19,1,110,0,1,1),(83078,29,1,166,0,2,0),(107211,19,1,110,0,1,1),(141765,64,0,247,0,1,1),(147067,19,0,4,0,25,1),(246213,14,0,489,0,1,0),(278935,19,0,244,0,5,1),(377524,54,1,121,0,121,0)],
  [(86096,19,0,4,1,388,1),(115699,19,0,4,0,25,1),(157068,59,1,1524,0,1524,0),(161767,29,1,597,0,1,0),(259716,29,0,11,1,11,1),(309821,29,0,11,1,11,1),(318368,19,0,835,0,1,0),(348783,29,0,11,1,11,1)],
  [(64858,29,1,1146,0,191,1),(73845,9,1,382,0,382,0),(137275,19,0,548,0,5,1),(211930,19,0,4,0,25,1),(240836,4,0,167,0,1,0),(322485,19,0,4,0,25,1),(356197,49,0,37,1,37,1)],
  [(7551,19,1,1250,0,1,1),(101591,19,0,550,0,1,0),(167682,19,0,4,0,785,1),(184334,29,1,8083,0,1,0),(193296,19,0,4,0,25,1),(196684,19,0,4,1,236,1),(247460,4,0,131,0,1,0),(252421,19,0,4,0,25,1),(261422,14,1,137,0,1,0),(294178,59,1,186,0,93,0),(383519,44,1,295,0,1,0),(393827,29,1,166,0,1,0)],
  [(86030,59,0,111,0,2,1),(117294,54,0,59,1,59,1),(119634,19,0,3058,0,1,0),(127560,39,0,584,0,1,0),(263645,44,0,26487,0,1,0),(295744,9,0,386,0,1,0),(382400,44,1,3751515,0,1,0),(385492,14,1,137,0,1,0)],
  [(84107,14,0,447,0,1,0),(124598,64,0,247,1,4693,1),(130296,4,0,131,0,1,0),(130994,29,1,22,0,11,0),(278156,9,0,314,0,1,0),(310100,19,0,4,0,25,1),(349359,19,0,398,0,1,0),(352138,29,1,22,0,11,0),(366939,64,1,19,0,1,0),(381602,29,0,131,1,131,1),(398286,44,1,75,0,1,0)],
  [(197609,34,1,163,0,1,0),(236868,14,1,151,0,1,0),(271149,24,0,7031,0,1,0),(329500,64,0,1,0,247,1)],
  [(47454,19,0,244,0,5,1),(63163,4,0,151,0,1,0),(281085,9,0,197,0,1,0),(322646,19,0,835,0,1,0),(327384,19,1,110,0,1,1)],
  [(34864,19,0,550,0,1,0),(52421,59,1,327,0,3,0),(108881,29,0,35697,0,2,0),(177622,19,1,110,0,1,1),(216659,19,1,250,0,5,1),(303721,9,1,149,0,149,0),(371019,19,0,244,0,5,1)],
  [(127254,24,0,671,0,1,0),(127977,19,1,110,0,1,0),(156300,19,1,535,0,5,0),(170932,19,1,110,0,1,0),(174375,19,1,110,0,1,0),(260159,29,1,1837,0,11,1),(308009,64,1,43,0,1,0),(320830,4,0,139,0,1,0),(355094,19,1,110,0,1,0)],
  [(75402,69,1,250,0,250,0),(152952,39,0,584,0,1,0),(155739,59,1,1308,0,436,0),(156901,4,0,139,0,1,0),(157381,19,1,535,0,5,0),(270076,19,1,1570,0,785,0),(277429,19,1,110,0,1,0),(281795,19,1,50,0,25,0),(292769,19,1,68890,0,1,0),(304671,9,0,386,0,1,0),(327094,14,0,573,0,1,0)],
  [(12189,19,1,9515,0,1,0),(34261,14,0,447,0,1,0),(119885,29,0,66,0,1,1),(126062,49,0,37,1,37,1),(144858,44,1,15,0,5,0),(198843,29,0,66,0,1,1),(372284,19,0,394,0,5,0)],
  [(8804,49,1,226,0,226,0),(77712,49,0,139,0,1,1),(130179,19,0,3685,0,1,0),(136846,54,1,59,0,59,0),(138241,49,1,382,0,1,1),(181148,19,1,50,0,25,0),(227997,49,1,214,0,1,0),(327723,19,1,7850,0,5,0),(393489,19,0,166,0,5,0)],
  [(11575,4,0,139,0,1,0),(53177,39,0,584,0,1,0),(146110,19,0,1177,0,1,0),(197204,19,1,50,0,25,0),(235782,4,0,139,0,1,0),(262229,19,1,50,0,25,0),(324443,94,1,1045,0,11,0),(366287,59,0,1002,0,1,0)],
  [(9259,9,1,131,0,131,0),(22005,9,1,167,0,167,0),(132032,19,0,550,0,1,0),(169037,19,1,50,0,25,0),(231075,79,1,47128,0,172,1),(232204,29,1,22,0,11,0),(269194,29,0,218,1,218,1),(374284,9,1,382,0,382,0)],
  [(15649,9,0,197,0,1,0),(21688,19,1,50,0,25,0),(25012,29,0,62,1,62,1),(86136,19,1,110,0,1,0),(152700,19,0,398,0,1,0),(153433,4,0,151,0,1,0),(164643,9,0,278,0,1,0),(266754,14,1,173,0,173,0),(349823,19,1,50,0,25,0)],
  [(71876,34,1,8897,0,217,0),(113981,29,0,2,0,83,1),(143838,94,1,475,0,1,0),(263980,9,0,278,0,1,0),(265189,4,0,191,0,1,0),(304077,34,1,1099,0,157,0),(371188,79,0,473,0,1,0),(377414,79,1,88,0,11,0),(378003,44,1,15,0,5,0)],
  [(92789,19,1,110,0,1,0),(217714,29,1,597,0,597,0),(239827,14,0,489,0,1,0),(256371,19,1,250,0,5,0)],
  [(63773,29,0,1826,0,1,0),(77440,19,0,550,0,1,0),(77901,9,0,278,0,1,0),(187419,69,1,1435,0,1,0),(203718,44,1,15,0,5,0),(209660,4,0,199,0,1,0),(284470,19,1,25,0,5,0)],
  [(36057,14,1,151,0,1,0),(46613,19,1,25,0,5,0),(107454,44,1,2675,0,1,0),(173203,19,1,25,0,5,0),(208155,29,0,4378,0,1,0),(336376,19,0,1177,0,1,0),(374457,4,0,167,0,1,0)],
  [(58550,39,1,33532,0,1,0),(89725,49,0,37,1,37,1),(90835,39,0,3392,0,1,0),(113874,19,1,125,0,1,0),(158826,14,1,131,0,131,0),(196795,29,0,66,0,1,1),(204345,19,0,1310,0,1,0),(217547,64,1,1591,0,37,1),(270088,9,1,149,0,149,0)],
  [(31053,44,1,15,0,5,0),(113759,34,1,1829,0,1,0),(147524,39,0,2222,0,1,0),(286225,19,1,25,0,5,0),(362815,19,0,550,0,1,0),(388679,19,1,335,0,335,0)],
  [(26466,19,1,25,0,5,0),(30124,74,1,57,0,1,0),(78565,19,1,785,0,5,0),(101329,69,0,55130,0,1,0),(115855,44,0,131,0,1,0),(141806,9,1,167,0,167,0),(142576,19,0,550,0,1,0),(211445,9,1,167,0,167,0),(212326,19,0,572450,0,1,0),(218697,34,0,917,0,1,0)],
  [(1163,44,1,915,0,1,1),(51903,44,1,15,0,5,0),(62350,29,1,22,0,11,0),(83814,19,1,25,0,5,0)],
  [(1016,29,0,597,0,2,1),(10539,34,1,4543,0,11,0),(49154,44,0,835,0,1,0),(135128,14,1,131,0,131,0),(157061,19,1,220,0,1,0),(252177,54,0,1133,0,1,0),(278708,4,0,163,0,1,0),(299302,19,1,220,0,1,0),(338575,14,0,139,0,1,0),(381250,19,1,25,0,5,0),(381910,19,1,25,0,5,0)],
  [(50637,19,0,166,0,5,0),(160697,19,0,550,0,1,0),(166517,19,0,1310,0,1,0),(256826,19,1,220,0,1,0),(261611,19,1,10670,0,1,0),(355851,59,1,278,0,139,0),(358499,19,1,220,0,1,0),(368982,19,0,550,0,1,0)],
  [(39071,44,1,1395,0,1,0),(111297,29,1,10974,0,186,0),(124381,34,0,6731,0,1,0),(227633,9,0,278,0,1,0),(233900,29,0,3,0,11,1),(249922,44,0,2283,0,1,1),(260798,19,1,25,0,5,0),(265462,44,1,15,0,5,0)],
  [(70411,64,0,247,0,1,1),(145636,64,0,1,1,19,1),(205678,29,1,1086,0,1,0),(212296,19,0,244,0,5,1),(230496,29,1,158,0,1,0),(310897,24,1,1243,0,1,0),(344953,19,1,1390,0,5,1),(375173,29,1,1199,0,11,1)],
  [(1014,19,1,332,0,1,0),(2645,19,0,4,1,236,1),(20935,19,0,398,0,1,0),(131798,19,1,110,0,1,1),(201791,19,0,550,0,1,0),(224054,64,1,1891,0,1,0)],
  [(66087,19,0,550,0,1,0),(108295,29,0,219,0,2,1),(228997,19,0,550,0,1,0),(232594,19,1,110,0,1,1),(232824,64,0,181,0,19,1),(311984,19,0,4,1,236,1),(314061,29,0,501,0,1,1),(334056,4,0,139,0,1,0)],
  [(48844,19,1,250,0,5,1),(186453,19,1,484,0,1,0),(282702,29,1,166,0,1,0),(398432,29,0,186,1,186,1)],
  [(33922,19,0,4,1,236,1),(38542,19,1,535,0,5,1),(102557,19,1,1390,0,5,1),(283343,44,0,12099,0,1,0),(346616,19,1,110,0,1,1)],
  [(58320,44,1,695,0,1,1),(85324,19,1,110,0,1,1),(114330,29,1,942,0,157,1),(121630,29,1,22,0,11,0),(203970,14,0,489,0,1,0),(217454,9,1,167,0,167,0)],
  [(76312,14,1,151,0,1,0),(163632,19,0,4,1,236,1),(226154,19,0,4,0,25,1),(227036,9,1,382,0,382,0),(229379,14,0,447,0,1,0),(234611,39,1,4192,0,16,0),(252870,19,1,788,0,1,0),(321546,49,1,74,0,1,0),(378666,34,1,9559,0,121,0)],
  [(76086,19,0,550,0,1,0),(180817,19,1,110,0,1,1),(294336,19,0,4,0,25,1),(303979,54,1,113,0,113,0),(330099,19,0,398,0,1,0),(331919,29,0,1507,0,1,0)],
  [(63453,64,1,19,0,1,0),(68763,19,1,110,0,1,1),(76890,29,1,249,0,249,0),(93266,29,0,111,0,1,1),(164612,14,0,139,0,1,0),(190377,19,1,250,0,5,1),(203439,64,0,1,1,19,1),(216499,29,0,3,0,11,1),(340719,19,1,332,0,1,0)],
  [(2221,59,0,426,0,79,1),(11074,19,1,250,0,5,0),(36631,49,1,382,0,1,1),(194741,54,1,139,0,139,0),(293201,44,1,15,0,5,0)],
  [(4765,19,1,50,0,25,0),(65760,19,1,50,0,25,0),(69148,59,1,556,0,139,0),(163726,29,1,222,0,111,0),(172396,74,0,591,0,1,0),(335381,54,0,1,0,179,1),(379796,34,0,781,0,1,0)],
  [(22619,54,0,11,0,61,1),(30884,59,0,4,0,111,1),(56781,19,1,50,0,25,0),(251343,19,1,110,0,1,0),(305774,69,1,1435,0,1,0),(336772,14,0,573,0,1,0),(365302,69,0,644665,0,2,0),(368812,19,1,110,0,1,0)],
  [(33237,69,1,1250,0,50,0),(69625,19,1,50,0,25,0),(132590,14,1,179,0,1,0),(155000,14,0,573,0,1,0),(175534,19,1,110,0,1,0),(229102,44,1,235,0,5,0),(230587,29,1,906,0,453,0)],
  [(739,64,0,191,0,1,0),(16803,9,0,197,0,1,0),(24866,19,0,166,0,5,0),(28469,14,1,151,0,1,0),(43377,84,0,167,0,1,0),(45667,29,0,62,1,62,1),(82971,19,1,250,0,5,0),(209757,29,1,22,0,1,0),(303525,29,0,249,0,2,1),(303547,29,0,1,0,894,1),(304679,44,1,15,0,5,0),(326464,64,1,2171,0,1,0),(334710,34,1,1099,0,157,0),(341926,19,0,166,0,5,0),(350546,14,0,489,0,1,0)],
  [(554,49,0,2,1,226,1),(10476,74,0,591,0,1,0),(198645,44,1,15,0,5,0),(286139,29,0,222,1,222,1),(292296,19,0,151,0,1,0)],
  [(49829,4,0,139,0,1,0),(74647,19,1,110,0,1,0),(150363,14,0,573,0,1,0),(172669,19,1,50,0,25,0),(240273,29,0,111,0,1,1),(257509,19,1,50,0,25,0),(261579,19,1,50,0,25,0),(265507,29,0,111,0,1,1),(296507,14,1,137,0,1,0),(332534,19,1,50,0,25,0)],
  [(68728,19,1,110,0,1,0),(132914,54,1,131,0,131,0),(226807,9,1,131,0,131,0),(280748,14,1,151,0,1,0),(281524,69,1,1090,0,1,0),(287351,4,0,139,0,1,0),(346247,19,1,110,0,1,0),(347592,29,0,471,0,1,1),(349627,49,1,74,0,1,0)],
  [(67783,4,0,151,0,1,0),(144090,29,0,11,1,11,1),(210698,19,1,2425,0,25,0)],
  [(23037,14,1,137,0,1,0),(164896,44,1,15,0,5,0),(177758,19,1,13900,0,1,0),(218999,44,0,4575,0,1,0),(231058,4,0,163,0,1,0),(333542,9,0,278,0,1,0),(369174,39,0,73124,0,1,0)],
  [(32079,19,1,220,0,1,0),(110683,14,1,9301,0,131,0),(116348,44,1,295,0,1,0),(148421,29,0,10758,0,1,0),(212478,29,1,249,0,1,0),(229904,24,1,12139,0,1,0),(257211,4,0,163,0,1,0),(312582,34,1,1043,0,149,0),(341059,39,0,11387,0,1,0),(342802,29,0,11,1,11,1)],
  [(97640,29,1,186,0,62,0),(125830,29,0,66,0,1,1),(146246,19,1,25,0,5,0),(189858,79,0,428,0,1,1),(226913,19,1,596,0,298,1),(316697,84,1,59177,0,59,0)],
  [(12735,69,1,1630,0,1630,0),(174951,9,0,386,0,1,0),(297569,19,0,1310,0,1,0),(399771,19,1,220,0,1,0)],
  [(46114,19,0,550,0,1,0),(64196,9,0,197,0,1,0),(96856,49,0,103,0,2,1),(143885,44,1,7575,0,1,0),(151912,19,0,3685,0,1,0),(251484,19,0,550,0,1,0),(276938,19,1,220,0,1,0),(366731,14,0,139,0,1,0),(389691,49,1,74,0,1,0)],
  [(1080,44,0,243,0,1,1),(2108,29,1,906,0,453,0),(83715,49,0,163,1,163,1),(98332,19,1,25,0,5,0),(135057,19,1,25,0,5,0),(177220,29,1,22,0,11,0),(319172,19,1,25,0,5,0),(384674,9,0,179,0,1,0)],
  [(58091,19,1,220,0,1,0),(128978,19,1,25,0,5,0),(188260,29,1,22,0,1,0),(232022,99,1,1420379,0,83,0),(252967,19,1,220,0,1,0),(333559,29,1,341,0,1,0),(334890,19,1,905,0,905,0),(381447,14,0,573,0,1,0),(396512,29,1,22,0,1,0)],
  [(39656,19,1,3260,0,1,0),(181989,4,0,179,0,1,0),(295004,19,1,220,0,1,0)],
  [(39894,19,0,394,0,5,0),(52115,54,1,517,0,517,0),(121659,74,1,201,0,3,0),(137707,19,1,220,0,1,0),(205987,79,0,4664,0,1,1),(301720,74,0,589,0,3,0)],
  [(48931,19,0,835,0,1,0),(334423,14,0,167,0,1,0)],
  [(22959,19,1,25,0,25,0),(27713,29,0,398,0,1,1),(78654,19,1,25,0,25,0),(146565,24,0,3503,0,1,0),(163772,79,1,15544,0,1,0),(202678,14,0,167,0,1,0),(297486,19,0,596,0,5,1),(372154,19,1,25,0,25,0),(396631,64,1,179,0,1,1)],
  [(15431,24,0,167,0,1,0),(100872,29,1,362,0,362,0),(263460,19,0,550,0,1,0),(342044,19,1,55,0,1,0)],
  [(73738,19,1,55,0,1,0),(113443,64,1,43,0,1,0),(195408,4,0,139,0,1,0),(251452,19,1,25,0,25,0),(356221,9,1,2869,0,1,0),(357088,19,1,785,0,785,0),(367444,29,1,803,0,803,1),(389417,19,1,1675,0,5,1)],
  [(22171,24,0,276167,0,1,0),(53733,19,1,25,0,25,0),(96809,54,1,4891,0,4891,0),(109569,9,0,278,0,1,0),(199032,34,1,19663,0,2809,0),(271773,19,1,25,0,25,0),(285084,19,1,55,0,1,0),(299156,49,0,67,1,134,1),(387130,29,0,894,0,1,1),(394204,19,0,3685,0,1,0)],
  [(7509,19,1,55,0,1,0),(27299,44,1,2235,0,1,1),(27484,34,0,1393,0,1,0),(38737,14,0,139,0,1,0),(43996,19,1,55,0,1,0),(125039,29,1,3058,0,1,0),(172270,14,1,179,0,1,0),(279484,19,1,55,0,1,0),(369178,19,1,55,0,1,0)],
  [(12168,14,1,193,0,1,0),(13025,14,0,489,0,1,0),(28121,19,1,412,0,412,0),(77184,29,0,11,1,11,1),(99132,9,0,386,0,1,0),(103889,4,0,643,0,1,0),(130941,29,1,82522,0,1,0),(167344,69,1,153797,0,1211,0),(178972,9,0,179,0,1,0),(244785,19,1,55,0,1,0),(286085,29,0,11,1,11,1)],
  [(172158,4,0,151,0,1,0),(208510,19,1,55,0,1,0),(210213,19,1,25,0,25,0),(210284,29,0,327,0,1,1),(255492,44,1,915,0,1,1),(319347,14,0,167,0,1,0),(337854,29,0,66,0,1,1),(357724,44,0,835,0,1,0)],
  [(1206,19,1,965,0,1,1),(13332,4,0,151,0,1,0),(34273,14,1,131,0,131,0),(59901,44,1,603,0,1,0),(153424,19,1,25,0,25,0),(325037,4,0,191,0,1,0)],
  [(166070,19,0,128,0,5,0),(293576,19,1,695,0,1,0),(363358,14,1,597,0,597,0)],
  [(121596,59,0,267,0,8,1),(180055,49,0,67,1,134,1),(199815,14,1,4379,0,1,0),(206766,19,1,1432,0,716,1),(252318,19,1,5350,0,1,0)],
  [(84421,24,1,319,0,1,0),(130096,19,1,64,0,32,1),(139182,29,0,3,0,11,1),(152390,24,1,319,0,1,0),(158656,9,0,314,0,1,0),(244259,19,0,550,0,1,0),(263210,44,1,75,0,1,0),(288155,24,1,31,0,1,0),(390569,19,1,125,0,1,0)],
  [(959,24,1,31,0,1,0),(85848,4,0,131,0,1,0),(91752,9,0,278,0,1,0),(110081,19,1,25,0,5,0),(112264,4,0,191,0,1,0),(119519,19,1,785,0,5,0),(172185,74,0,4731,0,1,1),(267521,19,0,398,0,1,0),(337269,19,0,128,0,5,0)],
  [(55697,19,0,151,0,1,0),(86489,4,0,167,0,1,0),(149634,24,0,11,0,1,1),(189936,19,0,151,0,1,0),(242945,59,1,11811,0,3,0)],
  [(21405,19,1,1930,0,1,0),(33238,19,0,128,0,5,0),(48055,29,0,66,0,1,1),(50228,34,1,100457,0,113,0),(76402,4,0,191,0,1,0),(137699,19,0,550,0,1,0),(183437,19,1,7535,0,1,0),(268180,14,1,137,0,1,0),(306450,19,0,968,0,1,0)],
  [(129827,39,0,2222,0,1,0),(167689,9,0,278,0,1,0),(190457,19,1,64,0,32,1),(190734,29,0,186,1,186,1),(192768,19,1,220,0,1,0),(275057,19,0,512,0,1,0),(313714,49,0,1,1,158,1),(347720,19,1,25,0,5,0),(372773,4,0,167,0,1,0)],
  [(173007,24,0,11,0,1,1),(224099,9,0,278,0,1,0),(240556,4,0,179,0,1,0)]
]
private def certChunk16 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(15375,19,1,1070,0,5,0),(21204,19,0,512,0,1,0),(160739,19,1,125,0,1,0),(181864,19,1,125,0,1,0),(242997,9,0,386,0,1,0),(271334,19,1,25,0,5,0),(382532,19,0,128,0,5,0)],
  [(6184,4,0,167,0,1,0),(39907,14,0,167,0,1,0),(113153,24,0,11,0,1,1),(120001,29,0,1,0,111,1),(191704,24,0,11,0,1,1),(203769,29,1,18321,0,1,0),(233526,19,0,824,0,5,1),(291306,19,1,55,0,1,0),(311093,44,1,75,0,1,0),(382980,19,1,55,0,1,0),(387122,19,0,488,0,25,0)],
  [(35018,49,0,103,0,2,1),(64788,29,0,222,1,222,1),(85266,24,1,31,0,1,0),(106174,9,1,3173,0,167,0),(160275,29,1,121,0,11,0),(362735,19,1,55,0,1,0)],
  [(8572,19,1,32,0,32,0),(61193,44,1,15,0,5,0),(279425,19,1,25,0,25,0),(305519,24,1,319,0,1,0)],
  [(49120,24,0,11,0,1,1),(94844,4,0,151,0,1,0),(188419,44,1,75,0,1,0),(333264,14,1,193,0,1,0)],
  [(14003,9,0,314,0,1,0),(15854,29,0,869,0,1,0),(46365,19,1,25,0,25,0),(162217,19,0,1192,0,5,0),(195522,19,1,55,0,1,0),(226466,44,0,4575,0,1,0),(235425,19,1,25,0,25,0),(328141,24,0,11,0,1,1)],
  [(59057,44,1,29218275,0,1,0),(71259,19,1,32,0,32,0),(82811,19,0,32,0,25,0),(88749,29,0,219,0,2,1),(96757,94,1,10945,0,5,0),(124310,24,0,179,0,1,1),(184176,19,1,25,0,25,0),(289075,19,1,32,0,32,0),(290214,49,0,131,1,131,1),(346917,79,1,139,0,1,0),(399647,19,0,64,0,5,1)],
  [(76200,9,0,197,0,1,0),(80240,19,1,965,0,1,1),(133907,19,1,2675,0,1,1),(255457,19,1,25,0,25,0),(289749,24,1,31,0,1,0),(394881,9,0,278,0,1,0),(396849,19,0,824,0,5,1)],
  [(20018,19,1,25,0,25,0),(47851,19,0,976,0,5,1),(57449,19,1,32,0,32,0),(69540,19,0,151,0,1,0),(90438,19,1,25,0,25,0),(107607,54,1,61,0,1,0),(157078,19,0,13375,0,1,0),(179890,94,0,11,1,11,1),(227902,44,1,15,0,5,0),(335636,34,0,781,0,1,0),(368724,19,0,1432,0,5,1)],
  [(13406,19,0,550,0,1,0),(16995,24,0,9167,0,1,0),(87602,34,0,144907,0,1,0),(197183,19,1,55,0,1,0),(202475,69,1,1435,0,1,0),(347817,19,1,55,0,1,0)],
  [(49266,19,1,110,0,1,0),(194662,34,1,4543,0,11,0),(259248,14,0,181,0,1,0),(319069,29,1,22,0,1,0),(346819,24,0,11,0,1,1),(391840,49,0,1,1,158,1)],
  [(101894,34,0,11627,0,1,0),(139261,44,1,75,0,1,0),(253961,59,0,3,1,96,1),(331940,19,1,50,0,25,0),(400292,14,0,447,0,1,0)],
  [(90765,9,0,314,0,1,0),(112132,24,1,319,0,1,0),(150085,14,0,447,0,1,0),(214031,19,1,50,0,25,0),(248241,9,1,346,0,346,0),(277524,59,0,60828,0,1,0),(358728,29,0,111,0,1,1)],
  [(27768,19,0,398,0,1,0),(71384,19,1,50,0,25,0),(77567,19,1,3245,0,1,0),(137229,9,0,386,0,1,0),(174775,39,0,3938,0,1,0),(190415,94,1,551,0,551,1),(293522,9,1,167,0,167,0),(338908,24,0,11,0,1,1)],
  [(34613,24,1,103,0,1,0),(69128,24,0,11,0,1,1),(206040,44,1,15,0,5,0),(238517,19,1,1630,0,1,0),(248237,19,0,1310,0,1,0),(305972,14,1,137,0,1,0),(354079,79,0,1,0,127,1),(366807,19,1,110,0,1,0)],
  [(30858,54,1,1903,0,1903,0),(59132,19,0,128,0,5,0),(59756,19,1,110,0,1,0),(119607,19,0,550,0,1,0),(145213,44,1,75,0,1,0),(152937,19,0,550,0,1,0),(158429,24,0,11,0,1,1),(244160,19,1,110,0,1,0),(245783,29,0,66,0,1,1),(295553,54,0,71,0,1,1),(336310,19,1,965,0,1,0)],
  [(45594,24,0,11,0,1,1),(187805,4,0,151,0,1,0),(266474,24,0,11,0,1,1),(272021,19,1,965,0,1,0),(273135,19,1,64,0,32,0),(329039,19,1,110,0,1,0),(342938,19,1,50,0,25,0)],
  [(98617,24,1,1111,0,1,0),(163623,59,0,16,0,3,1),(209539,19,1,50,0,25,0),(248594,19,0,128,0,5,0),(258453,44,1,295,0,1,0)],
  [(72239,24,1,79,0,1,0),(90992,19,1,50,0,25,0),(332204,24,0,11,0,1,1)],
  [(94630,44,1,15,0,5,0),(123367,24,0,11,0,1,1),(194155,74,0,1,1,93,1),(208804,24,0,11,0,1,1),(346717,19,0,128,0,5,0)],
  [(23705,29,0,11,1,11,1),(95257,19,1,944,0,944,0),(225482,19,0,1576,0,1,0),(255657,24,1,31,0,1,0),(324000,64,0,1,0,7267,1),(400549,19,1,815,0,1,0)],
  [(46846,19,1,55,0,1,0),(49894,19,0,6208,0,5,0),(86614,19,1,3925,0,5,0),(98160,9,0,278,0,1,0),(100392,19,1,944,0,944,0),(129279,19,0,488,0,25,0),(141720,44,0,3475,0,1,0),(173906,19,0,1888,0,5,1),(258981,19,0,968,0,1,0),(271623,24,0,11,0,1,1),(291871,14,1,137,0,1,0),(292163,29,0,66,0,1,1),(294220,29,0,66,0,1,1)],
  [(12683,19,1,55,0,1,0),(46049,19,0,64,0,5,1),(115819,19,1,55,0,1,0),(169720,19,1,25,0,25,0),(225433,19,0,256,0,1,1),(246808,39,0,151,0,44,0),(273813,19,0,1310,0,1,0),(306373,19,1,32,0,32,0),(333603,44,0,56935,0,1,0),(352704,19,1,55,0,1,0),(355477,4,0,139,0,1,0),(391524,59,1,32,0,2,0)],
  [(57972,19,0,128,0,5,0),(65024,19,1,55,0,1,0),(121705,44,1,915,0,1,1),(128284,19,0,3904,0,1,1),(172339,54,0,59,1,59,1),(257456,19,0,32,0,25,0),(265282,24,0,11,0,1,1)],
  [(34372,19,0,64,0,5,1),(38770,39,1,2332,0,1,0),(54571,29,1,22,0,11,0),(56764,19,0,256,0,1,1),(93604,19,0,550,0,1,0),(273244,19,0,512,0,1,0),(356862,19,0,1648,0,5,0),(394174,19,1,25,0,25,0)],
  [(34602,19,0,1576,0,1,0),(215725,19,1,25,0,25,0),(269841,19,0,824,0,5,1),(271919,19,1,1096,0,1096,0),(303835,19,1,25,0,25,0),(311252,29,1,22,0,1,0),(318583,19,1,55,0,1,0),(324752,34,1,1727,0,1,0)],
  [(5538,34,0,407,0,1,0),(57675,94,1,5,0,1,0),(106048,9,1,2831,0,149,0),(122003,74,0,41,0,1,1),(132087,19,1,25,0,25,0),(180373,19,0,48616,0,5,0),(275423,34,1,4543,0,11,0),(295547,19,1,25,0,25,0),(339473,9,1,2489,0,131,0),(350759,24,1,31,0,1,0),(352032,14,1,17313,0,597,0)],
  [(35312,24,1,319,0,1,0),(47761,19,0,3685,0,1,0),(106914,29,0,3,0,11,1),(203249,24,1,30943,0,1,0),(275775,19,0,512,0,1,0),(294376,14,1,471,0,471,0),(307954,4,0,163,0,1,0)],
  [(49833,9,0,314,0,1,0),(80199,19,0,151,0,1,0),(114527,9,1,167,0,167,0),(131476,19,0,128,0,5,0),(166783,34,0,1529,0,1,0),(173208,19,1,1888,0,32,0),(246247,24,0,4727,0,1,0),(291205,9,1,131,0,131,0),(322095,9,1,274,0,274,0),(323161,19,1,110,0,1,0)],
  [(91620,29,1,197,0,1,1),(108774,9,0,278,0,1,0),(128064,9,1,346,0,346,0),(265788,24,1,151,0,1,0),(276861,44,1,915,0,1,0)],
  [(100495,24,1,151,0,1,0),(185480,19,0,512,0,1,0),(229838,9,1,274,0,274,0),(277009,19,1,50,0,25,0)],
  [(3934,19,1,535,0,5,0),(159581,14,0,181,0,1,0),(197952,29,0,66,0,1,1),(205011,19,0,512,0,1,0),(265166,59,1,96,0,1,0),(393537,19,1,110,0,1,0),(398683,4,0,151,0,1,0)],
  [(33060,24,1,31,0,1,0),(64550,19,1,64,0,32,0),(81557,19,0,664,0,1,0),(375448,24,0,191,0,1,0),(376698,34,1,197,0,1,0),(391544,24,1,31,0,1,0),(400099,24,0,11,0,1,1)],
  [(48463,29,1,942,0,157,0),(130302,19,0,550,0,1,0),(203199,19,0,968,0,1,0),(286514,9,1,149,0,149,0),(318075,14,0,139,0,1,0)],
  [(64772,29,1,358,0,1,0),(91216,29,1,22,0,11,0),(146150,19,1,50,0,25,0),(168766,14,1,471,0,471,0),(224030,14,1,471,0,471,0),(339478,19,1,1630,0,1,0),(356751,19,1,1390,0,5,0),(394582,24,0,11,0,1,1)],
  [(56851,19,1,1250,0,1,0),(125922,19,1,110,0,1,0),(162617,49,0,1,0,83,1),(219791,19,0,32,0,25,0),(241577,29,0,249,0,2,1),(279900,19,0,968,0,1,0),(302328,39,0,278,0,73,0),(334219,19,0,835,0,1,0),(360937,19,1,110,0,1,0),(368999,19,1,535,0,5,0),(391660,9,0,314,0,1,0)],
  [(8091,29,1,1441,0,1441,1),(50150,19,1,71690,0,5,0),(83237,4,0,131,0,1,0),(137567,54,1,131,0,131,0),(141315,14,0,489,0,1,0),(282335,44,1,15,0,5,0),(390910,24,0,11,0,1,1)],
  [(139888,4,0,179,0,1,0),(206269,9,0,278,0,1,0),(268290,44,1,15,0,5,0)],
  [(128641,54,0,121,1,121,1),(216609,19,0,835,0,1,0),(339037,4,0,151,0,1,0),(341911,69,0,26978,0,1,0),(373516,24,0,11,0,1,1),(374237,24,1,79,0,1,0),(388705,19,1,125,0,1,0)],
  [(69235,74,0,1,1,57,1),(137808,19,0,835,0,1,0),(187743,29,0,3,0,11,1),(317881,4,0,191,0,1,0),(365522,24,1,319,0,1,0),(376265,24,1,31,0,1,0)],
  [(86573,24,0,11,0,1,1),(219044,14,0,139,0,1,0),(280818,19,1,335,0,335,0)],
  [(41200,74,0,3,0,19,1),(120345,29,1,394,0,1,0),(256969,24,0,11,0,1,1),(267241,19,1,2500,0,1,0),(329239,24,0,11,0,1,1),(373246,19,1,25,0,5,0),(373418,19,1,64,0,32,1)],
  [(40803,29,0,66,0,1,1),(85986,19,1,1070,0,5,0),(253628,24,0,11,0,1,1),(363118,29,0,579,0,1,0),(394984,44,1,15,0,5,0),(395141,14,0,167,0,1,0)],
  [(1507,49,0,1,1,74,1),(15976,19,0,512,0,1,0),(71826,39,1,772,0,1,0),(103754,34,0,917,0,1,0),(134064,19,1,64,0,32,1),(163888,4,0,151,0,1,0),(269304,19,0,128,0,5,0),(342232,19,0,128,0,5,0),(387498,19,0,550,0,1,0),(396089,19,1,220,0,1,0)],
  [(87427,19,0,128,0,5,0),(199619,19,0,128,0,5,0),(230543,64,1,151,0,1,0),(318180,94,0,1507,0,1,1),(325143,74,0,3,0,19,1),(329961,14,1,137,0,1,0),(374090,4,0,199,0,1,0)],
  [(85870,44,1,915,0,1,1),(105662,19,1,25,0,5,0),(149649,14,0,139,0,1,0),(280516,54,1,193,0,193,0),(345349,19,0,835,0,1,0)],
  [(12308,4,0,151,0,1,0),(14398,19,1,2425,0,25,0),(30244,9,0,314,0,1,0),(59704,49,1,326,0,1,0),(117534,29,1,22,0,11,0),(232478,19,0,550,0,1,0),(238900,4,0,163,0,1,0),(240992,19,1,110,0,1,0),(241046,49,1,2923,0,1,0),(267591,69,0,202,0,5,0)],
  [(51692,69,1,730,0,10,0),(106470,9,0,314,0,1,0),(182584,19,1,50,0,25,0),(217405,54,0,1,0,71,1),(261465,29,1,22,0,1,0),(343562,59,0,1,1,148,1)],
  [(203505,24,1,163,0,1,0),(310157,34,1,86219,0,763,0),(365754,34,1,467929,0,11,0)],
  [(163524,19,1,110,0,1,0),(238454,34,1,3157,0,287,0),(246872,9,1,151,0,1,0),(268199,9,1,382,0,382,0)],
  [(45724,19,0,550,0,1,0),(232463,49,1,334,0,334,0),(235936,4,0,167,0,1,0)],
  [(22878,29,0,11,1,11,1),(149492,79,1,47,0,1,0),(277503,64,1,74971,0,1,0),(355053,4,0,167,0,1,0),(375048,19,1,110,0,1,0)],
  [(12005,34,1,3157,0,287,0),(18283,19,1,596,0,298,0),(35440,79,1,44,0,1,0),(72150,29,0,66,0,1,1),(119901,19,1,596,0,298,0),(144502,19,0,550,0,1,0),(304866,29,0,66,0,1,1),(358884,4,0,139,0,1,0)],
  [(103970,19,1,110,0,1,0),(186183,19,0,412,0,25,0),(198701,29,1,661,0,1,1),(203719,19,1,120235,0,5,0),(266166,9,1,167,0,167,0),(303318,14,0,167,0,1,0)],
  [(50852,14,1,597,0,597,0),(249531,59,0,604,0,3,1),(285457,24,1,18091,0,1,0),(382650,39,0,1208,0,1,0)],
  [(19751,19,1,220,0,1,0),(62181,54,1,157,0,157,0),(86527,34,0,917,0,1,0),(95927,34,0,1393,0,1,0),(132196,29,0,471,0,2,1),(208209,19,1,335,0,335,0),(233418,19,0,166,0,5,0),(244674,4,0,179,0,1,0),(264045,19,0,344450,0,1,0)],
  [(23833,44,1,15,0,5,0),(58584,19,1,220,0,1,0),(63479,19,1,220,0,1,0),(181136,19,1,25,0,5,0),(231439,49,1,23858,0,2,1),(246390,9,0,314,0,1,0),(263075,24,0,1271,0,1,0),(345437,54,1,61,0,1,0),(377538,44,1,15,0,5,0)],
  [(13284,24,1,18643,0,1,0),(47288,39,1,18232,0,172,0),(198693,24,0,1271,0,1,0),(317239,39,1,772,0,1,0),(368939,34,1,6413,0,11,0),(384319,19,0,398,0,1,0),(386366,64,0,1,0,559,1)],
  [(53383,69,1,250,0,250,0),(135594,19,1,220,0,1,0),(159866,19,1,25,0,5,0),(218149,19,1,220,0,1,0),(256990,19,1,220,0,1,0)],
  [(114835,24,1,451,0,1,0),(118823,19,1,25,0,5,0),(134081,29,1,139,0,1,1),(162881,94,1,685,0,1,0),(178767,44,0,131,0,1,0),(239969,14,0,489,0,1,0),(271592,29,0,358,1,358,1)],
  [(195663,19,1,19030,0,1,0),(297489,19,1,25,0,5,0)],
  [(149395,39,1,772,0,1,0),(202481,19,1,25,0,5,0)],
  [(37513,9,1,149,0,149,0),(79529,39,0,584,0,1,0),(95274,29,1,942,0,157,1),(309177,19,1,220,0,1,0),(340200,49,0,1,0,83,1),(351681,19,1,3355,0,1,0),(372207,19,1,6490,0,1,0),(376055,19,0,166,0,5,0)],
  [(38061,14,1,179,0,1,0),(60336,34,1,4543,0,11,0),(96045,59,0,12,0,31,1),(176367,79,1,872,0,109,0),(202547,29,0,537,1,537,1),(321894,19,1,25,0,5,0),(323083,29,1,222,0,1,0),(334607,29,0,66,0,1,1),(340638,19,1,335,0,335,0),(357143,34,1,34571,0,1,0),(368645,74,0,591,0,1,0)],
  [(18543,44,1,2895,0,1,1),(60651,9,0,179,0,1,0),(166787,29,1,22,0,11,0),(344033,44,1,15,0,5,0),(376056,19,0,550,0,1,0)],
  [(107003,19,1,25,0,25,0),(239010,29,1,341,0,1,0),(271936,34,1,803,0,11,0),(323980,29,0,1,0,111,1)],
  [(222387,44,1,15,0,5,0),(260547,54,1,59,0,59,0),(261825,4,0,151,0,1,0),(333993,44,0,243,0,1,1),(334423,19,0,1310,0,1,0),(357061,44,0,303,0,5,0)],
  [(37804,59,0,471,0,1,0),(41591,19,1,25,0,25,0),(95209,49,0,1,1,74,1),(123706,19,1,1675,0,5,1),(172645,29,0,3,0,11,1),(201798,4,0,139,0,1,0),(226166,19,1,25,0,25,0),(260769,14,0,139,0,1,0)],
  [(53177,94,1,5,0,1,0),(69403,19,0,550,0,1,0),(79116,19,1,55,0,1,0),(105629,19,1,535,0,5,1),(106586,54,1,4183,0,1,0),(148394,19,1,55,0,1,0),(155247,19,1,55,0,1,0),(202289,9,0,197,0,1,0),(212398,14,0,181,0,1,0),(281701,44,1,15,0,5,0),(381054,19,1,3665,0,1,0),(395191,94,1,29,0,29,0)],
  [(77167,14,1,131,0,131,0),(122034,74,0,31,0,3,1),(164372,14,0,167,0,1,0),(189946,69,1,5845,0,5845,0),(264086,29,0,3,0,274,1),(315248,19,1,55,0,1,0),(365870,19,0,550,0,1,0),(367860,19,0,332,0,1,1),(387714,39,0,1208,0,1,0)],
  [(15502,49,1,382,0,1,1),(81326,19,1,25,0,25,0),(83528,74,0,11591,0,1,1),(158005,19,0,42244,0,5,1),(193856,19,0,398,0,1,0),(249078,49,1,302,0,151,0),(283511,19,1,25,0,25,0)],
  [(589,94,1,5,0,5,0),(119815,14,1,137,0,1,0),(121344,44,0,2727,0,1,0),(162916,54,0,1,0,71,1),(219403,54,1,61,0,1,0),(379428,19,1,55,0,1,0)],
  [(51113,4,0,191,0,1,0),(98021,19,1,412,0,412,0),(148212,59,1,316,0,2,0)],
  [(6573,39,0,3392,0,1,0),(7111,29,1,186,0,62,0),(81146,49,0,4387,0,2,1),(117597,19,1,110,0,1,1),(117749,44,1,15,0,5,0),(172732,9,0,386,0,1,0),(233439,19,0,244,0,5,1),(234308,34,0,71603,0,1,0),(257231,19,0,8492,0,1,0),(289439,19,1,110,0,1,1),(300937,59,1,31,0,31,0),(340457,19,1,110,0,1,1),(366130,19,1,250,0,5,1),(372352,29,0,66,0,1,1),(383016,19,1,110,0,1,1)],
  [(53545,44,1,603,0,1,0),(64652,14,1,471,0,471,0),(124123,19,1,110,0,1,1),(281652,39,1,772,0,1,0),(301182,14,0,167,0,1,0),(331562,39,0,1208,0,1,0)],
  [(18636,19,0,3685,0,1,0),(32464,19,0,206,0,5,1),(270745,19,1,484,0,1,0),(400598,4,0,151,0,1,0)],
  [(55786,19,0,550,0,1,0),(96023,19,0,151,0,1,0),(181717,29,0,166,0,1,1),(292298,59,0,604,0,3,1)],
  [(25511,19,0,151,0,1,0),(44420,64,0,247,0,1,1),(100309,64,0,1,1,19,1),(124095,19,0,398,0,1,0),(145094,49,1,334,0,334,0),(181213,44,1,13275,0,1,0),(211182,9,0,278,0,1,0),(278178,9,1,151,0,1,0),(330183,29,1,22,0,1,0),(389525,64,1,61009,0,19,0)],
  [(1295,44,0,4575,0,1,0),(46716,24,1,163,0,1,0),(63235,19,1,3245,0,1,1),(76479,14,0,573,0,1,0),(341481,64,1,19,0,1,0),(392424,19,0,4,0,25,1)],
  [(1204,14,1,137,0,1,0),(85162,64,0,1,1,19,1),(157726,34,1,9559,0,121,0),(224903,44,1,15,0,5,0),(384250,19,0,4,0,25,1),(391869,29,0,3,0,11,1)],
  [(161158,54,1,113,0,113,0),(201329,44,1,15,0,5,0),(213990,44,1,895,0,5,0),(224970,19,1,3245,0,1,1),(256854,64,1,43,0,1,0),(371089,19,0,4,1,388,1),(372116,14,0,181,0,1,0)],
  [(90961,19,0,835,0,1,0),(144303,39,0,584,0,1,0),(221110,9,1,151,0,1,0),(241311,19,1,332,0,1,0),(377150,4,0,131,0,1,0)],
  [(43615,19,0,550,0,1,0),(75804,29,1,474,0,1,0),(146471,29,1,22,0,11,0),(185293,34,1,21901,0,121,0),(190718,14,1,131,0,131,0),(361658,19,1,110,0,1,0)],
  [(17845,19,0,394,0,5,0),(89031,19,1,110,0,1,0),(128728,44,0,107535,0,1,0),(269445,49,1,173,0,173,0),(281378,14,1,137,0,1,0),(315575,4,0,251,0,1,0),(378593,9,1,167,0,167,0),(381475,44,1,15,0,5,0),(391823,29,1,22,0,1,0)],
  [(55507,44,1,15,0,5,0),(81959,19,1,50,0,25,0),(165619,19,0,550,0,1,0),(183616,44,1,2235,0,1,1),(236773,74,0,591,0,1,0),(274302,34,0,37,0,31,0)],
  [(205434,84,1,73219,0,73,0),(362030,19,1,50,0,25,0)],
  [(26551,9,1,151,0,1,0),(109469,39,0,1208,0,1,0),(139345,9,1,12191,0,167,0),(221742,19,1,1250,0,1,0),(223690,19,1,110,0,1,0),(334422,19,1,50,0,25,0),(381068,54,0,67,1,67,1)],
  [(185799,19,1,50,0,25,0),(186132,79,0,47,0,1,1),(211266,19,1,110,0,1,0),(279098,29,1,242,0,11,1),(329989,19,0,550,0,1,0)],
  [(23043,14,1,173,0,173,0),(129582,14,1,131,0,131,0),(157760,19,1,250,0,5,0),(192484,64,1,3139,0,1,0),(336857,29,0,327,0,1,1),(364225,19,1,50,0,25,0),(374265,19,1,50,0,25,0),(393056,59,0,1,0,426,1)],
  [(40858,34,0,344113,0,1,0),(141634,44,1,1635,0,1,0),(146470,44,1,915,0,1,0),(224318,19,1,110,0,1,0),(266866,19,0,550,0,1,0),(285877,24,1,979,0,1,0),(299062,9,0,386,0,1,0),(383697,19,0,46948,0,1,0),(383817,59,1,31,0,31,0)]
]
private def certChunk17 : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) := [
  [(56500,4,0,491,0,1,0),(137245,19,1,110,0,1,0),(190843,29,1,242,0,11,0),(266652,19,1,50,0,25,0),(350437,19,1,50,0,25,0),(357629,19,0,151,0,1,0)],
  [(162390,69,1,250,0,250,0),(228787,19,1,10670,0,1,0),(272248,19,0,550,0,1,0),(302090,14,0,447,0,1,0)],
  [(36546,89,1,81,0,27,0),(52220,19,1,905,0,905,0),(126703,19,1,220,0,1,0),(150400,19,1,3260,0,1,0),(151419,19,1,25,0,5,0),(173562,29,1,362,0,362,0),(273519,19,1,25,0,5,0),(296234,14,0,573,0,1,0),(386951,19,1,1070,0,5,0)],
  [(50361,19,1,125,0,1,0),(97848,19,1,1070,0,5,0),(137279,19,1,335,0,335,0),(151616,19,1,25,0,5,0),(233607,4,0,139,0,1,0),(269462,64,0,34151,0,1,1),(286748,19,1,220,0,1,0),(306980,24,1,979,0,1,0)],
  [(15336,14,1,193,0,1,0),(114860,19,1,695,0,1,0),(220783,29,0,274,1,274,1),(319248,14,1,471,0,471,0),(376657,19,1,25,0,5,0)],
  [(41624,19,1,25,0,5,0),(59027,39,0,584,0,1,0),(64065,34,1,10619,0,259,0),(119879,14,1,597,0,597,0),(126318,84,1,151,0,1,0),(232981,19,1,695,0,1,0),(256674,19,1,25,0,5,0),(280552,29,0,471,0,1,1),(300556,19,0,151,0,1,0),(306771,29,0,471,0,1,1),(388278,9,1,274,0,274,0)],
  [(126077,29,1,278,0,1,0),(150676,14,1,137,0,1,0),(157713,34,0,193,0,11,0),(193587,59,1,796,0,398,0),(213585,39,0,197417,0,1,0),(257326,19,1,25,0,5,0),(309525,29,0,579,0,1,0),(331455,29,1,2398,0,11,0),(373886,19,1,25,0,5,0),(386779,19,1,220,0,1,0)],
  [(29635,44,0,591,0,5,1),(34477,19,1,125,0,1,0),(39625,19,0,398,0,1,0),(174932,19,1,25,0,5,0),(282629,19,0,166,0,5,0),(295998,74,0,57,0,173,1),(341089,29,1,249,0,83,0),(398639,9,1,346,0,346,0)],
  [(11378,19,1,25,0,5,0),(31387,14,0,139,0,1,0),(168973,19,1,25,0,5,0),(235442,24,1,9523,0,1,0),(244829,29,1,166,0,1,0),(361348,19,1,5350,0,1,0)],
  [(43048,19,0,32204,0,1,0),(69085,59,0,1,0,93,1),(171066,29,0,894,0,179,0),(190656,34,0,193,0,11,0),(276259,19,0,21218,0,5,0),(337621,14,1,131,0,131,0),(362088,64,0,559,0,1,1)],
  [(5331,14,0,167,0,1,0),(62064,4,0,199,0,1,0),(105258,59,0,186,0,109,0),(120161,94,1,5,0,5,0),(122436,19,0,151,0,1,0),(144767,9,1,2831,0,149,0),(264282,14,1,193,0,1,0),(296694,19,1,25,0,25,0),(312091,69,0,5450,0,1,0),(313252,34,1,163,0,1,0),(344995,19,0,596,0,5,1),(386825,19,0,1310,0,1,0),(387257,29,1,341,0,11,0)],
  [(18644,29,1,22,0,1,0),(37605,89,1,1809,0,27,1),(67272,4,0,179,0,1,0),(72604,14,0,167,0,1,0),(214009,19,1,55,0,1,0),(249413,4,0,199,0,1,0),(257095,79,1,20008,0,82,1),(259594,9,0,45602,0,1,0),(290963,4,0,163,0,1,0),(306063,29,1,22,0,1,0)],
  [(160323,19,1,125,0,5,0),(208339,19,1,55,0,1,0),(287307,34,0,1393,0,1,0),(312090,29,1,32619,0,1,1),(319808,19,1,25,0,25,0),(339018,19,1,3475,0,1,0)],
  [(100442,44,0,2727,0,1,0),(206156,29,0,111,0,1,1),(219486,74,0,591,0,1,0),(257004,19,1,125,0,5,0),(269105,54,0,11,0,61,1),(322170,19,1,55,0,1,0),(350100,64,1,43,0,1,0),(377905,9,1,2869,0,1,0)],
  [(4283,79,0,902,0,1,1),(218057,14,1,471,0,471,0),(380393,29,1,166,0,2,0)],
  [(1987,19,1,55,0,1,0),(11458,19,0,550,0,1,0),(27109,4,0,199,0,1,0),(79161,29,0,32943,0,1,0),(96189,34,0,3127,0,1,0),(299866,29,0,322653,0,1,0),(326526,29,0,11,1,11,1),(349631,14,1,179,0,1,0)],
  [(135036,29,0,219,0,2,1),(188658,44,1,15255,0,1,0),(210265,29,1,197,0,1,1),(218110,29,0,219,0,2,1),(318646,49,1,34126,0,151,0),(321191,29,0,83,0,62,0)],
  [(162372,29,0,173,0,1,0),(195563,24,0,1991,0,1,0),(197846,44,1,75,0,1,0),(204605,19,1,25,0,25,0),(239459,44,1,2235,0,1,1),(263711,14,1,151,0,1,0),(314666,14,1,471,0,471,0)],
  [(88247,19,1,55,0,1,0),(171373,14,1,137,0,1,0),(260307,44,1,75,0,1,0),(298710,19,1,50215,0,1,0),(321340,24,1,451,0,1,0),(376875,59,1,436,0,2,0),(396268,64,1,86879,0,533,0)],
  [(18284,19,0,550,0,1,0),(67254,19,0,4,0,25,1),(76198,29,0,334,1,334,1),(178249,19,0,4,0,25,1),(184192,29,1,22,0,11,0),(266753,44,0,963,0,1,1),(271953,44,1,15,0,5,0)],
  [(20560,19,0,4,0,25,1),(32425,19,0,4,0,25,1),(69319,59,1,556,0,278,1),(123759,19,0,3685,0,1,0),(178649,19,1,110,0,1,1),(281871,34,1,583,0,53,0),(290352,24,0,167,0,1,0)],
  [(10416,29,0,4378,0,1,0),(89973,19,1,110,0,1,1),(129189,19,0,4,0,785,1),(184276,9,1,346,0,346,0)],
  [(19827,4,0,199,0,1,0),(38546,29,0,3,0,11,1),(113065,19,1,110,0,1,1),(219744,9,1,131,0,131,0),(233375,79,1,517,0,1,0),(261791,29,0,3,0,11,1),(300987,34,0,407,0,1,0),(312432,9,1,382,0,382,0),(336203,9,1,131,0,131,0)],
  [(100391,4,0,167,0,1,0),(211976,9,0,197,0,1,0),(219261,54,0,383,1,383,1),(219630,19,0,6250,0,1,0),(308389,34,0,6391,0,1,0),(311360,19,0,4,0,25,1),(398822,4,0,131,0,1,0)],
  [(11386,14,0,447,0,1,0),(127852,19,0,4,0,25,1),(219947,19,0,4825,0,1,0),(269592,19,1,250,0,5,1),(390665,89,1,54,0,27,0)],
  [(85321,14,0,139,0,1,0),(124351,64,1,179,0,1,1),(155798,19,1,1250,0,1,1),(198068,19,0,4,0,25,1),(259706,34,0,917,0,1,0),(294989,29,1,249,0,83,0),(315350,44,1,15,0,5,0),(369284,39,0,8384,0,1,0),(373325,64,0,703,0,1,0)],
  [(56822,19,0,8492,0,1,0),(155108,24,0,3503,0,1,0),(213319,19,0,550,0,1,0),(221942,4,0,199,0,1,0),(229022,29,0,869,0,1,0),(303298,34,1,1043,0,149,0),(365829,19,1,250,0,5,1),(375416,29,0,6,1,5766,1)],
  [(35865,19,0,358,0,5,1),(53754,44,1,15,0,5,0),(123648,9,1,346,0,346,0),(160652,44,1,15,0,5,0),(163575,19,0,4,0,25,1),(178540,19,0,550,0,1,0)],
  [(146601,19,1,965,0,1,1),(157725,24,1,79,0,1,0),(181077,19,1,55,0,1,0),(229082,59,0,3,1,96,1),(264086,24,0,11,0,1,1),(292351,9,0,386,0,1,0),(302924,19,1,55,0,1,0),(358958,19,0,550,0,1,0),(381239,19,1,32,0,32,0)],
  [(61667,19,1,55,0,1,0),(160292,19,0,1310,0,1,0),(247900,19,1,25,0,25,0),(385414,29,0,11,1,11,1),(392922,9,1,6574,0,346,0)],
  [(26652,19,0,64,0,5,1),(60642,19,1,944,0,944,0),(155644,14,1,151,0,1,0),(209245,54,1,517,0,517,1),(261755,29,0,66,0,1,1),(279075,4,0,167,0,1,0),(318485,34,0,11627,0,1,0),(373619,19,0,968,0,1,0)],
  [(7227,24,0,671,0,1,0),(41657,14,0,573,0,1,0),(78360,19,0,64,0,5,1),(103871,69,1,1435,0,1,0),(158895,24,0,11,0,1,1),(171152,19,0,15104,0,1,0),(199351,9,1,60287,0,167,0),(202637,34,0,407,0,1,0),(326997,24,1,70543,0,1,0),(327930,19,0,835,0,1,0),(347751,19,0,968,0,1,0),(378319,29,1,543,0,1,0)],
  [(165142,59,0,32,0,3,1),(337711,19,1,55,0,1,0),(340406,19,1,55,0,1,0)],
  [(33195,19,0,64,0,5,1),(90007,19,0,32,0,25,0),(112021,29,1,242,0,1,0),(249469,29,0,334,1,334,1),(285550,59,0,411,0,2,0),(353554,24,1,31,0,1,0)],
  [(2914,39,1,2332,0,1,0),(84170,19,1,55,0,1,0),(150455,64,1,13351,0,1,0),(164757,19,0,512,0,1,0),(190513,4,0,179,0,1,0),(235750,19,1,55,0,1,0),(311741,19,0,64,0,5,1),(391439,24,1,31,0,1,0),(398362,44,0,33835,0,1,0),(399428,9,1,3173,0,167,0)],
  [(43486,14,0,139,0,1,0),(62003,19,0,64,0,5,1),(208554,4,0,151,0,1,0),(244020,19,1,25,0,25,0),(274530,19,1,2675,0,1,1),(331858,24,1,31,0,1,0)],
  [(89806,19,0,4825,0,1,0),(91159,24,1,31,0,1,0),(113757,59,0,1488,0,1,1),(163544,19,1,55,0,1,0),(207037,24,1,31,0,1,0),(213704,14,0,167,0,1,0),(291572,29,0,274,1,274,1),(374798,19,0,64,0,5,1)],
  [(33273,9,1,131,0,131,0),(122517,19,1,110,0,1,0),(288714,19,1,50,0,25,0),(363418,39,1,1903,0,1,0),(370864,19,0,550,0,1,0)],
  [(16627,9,1,274,0,274,0),(22686,44,1,2187,0,1,0),(102338,54,1,169367,0,169367,0),(137691,44,1,7335,0,1,0),(140006,24,0,11,0,1,1),(181351,19,1,64,0,32,0),(325761,49,0,17582,0,107,0),(329536,24,0,11,0,1,1),(342875,44,1,695,0,1,0),(356693,54,0,61,0,47,0)],
  [(5229,29,0,66,0,1,1),(126485,24,1,79,0,1,0),(185428,4,0,151,0,1,0),(260088,19,1,50,0,25,0),(301232,14,0,167,0,1,0),(338427,24,0,11,0,1,1),(399331,14,0,573,0,1,0)],
  [(15286,89,0,28341,0,1,1),(277653,19,0,512,0,1,0),(286381,19,1,64,0,32,0),(302535,34,0,6697,0,1,0)],
  [(52595,19,0,550,0,1,0),(94857,19,1,110,0,1,0),(132128,19,0,512,0,1,0),(161196,44,1,13275,0,1,0),(203257,19,1,824,0,412,0),(222040,19,0,32,0,25,0),(281668,44,1,15,0,5,0),(313877,59,0,8,1,16,1),(352219,9,1,382,0,382,0)],
  [(63493,4,0,179,0,1,0),(126328,19,0,512,0,1,0),(138359,19,0,151,0,1,0),(216877,24,1,79,0,1,0),(224791,19,1,110,0,1,0),(231881,14,1,173,0,173,0),(314474,14,0,181,0,1,0),(318583,19,1,7375,0,5,0),(399251,19,1,110,0,1,0)],
  [(21884,19,0,944,0,25,0),(26581,24,0,1199,0,1,0),(136191,44,1,695,0,1,1),(177666,19,1,64,0,32,0),(236822,59,0,12,1,24,1),(281435,44,1,75,0,1,0),(286068,19,1,110,0,1,0),(321840,9,0,314,0,1,0),(386211,59,1,7152,0,1788,0)],
  [(11601,19,1,50,0,25,0),(83328,19,0,128,0,5,0),(188943,19,1,824,0,412,0),(260101,19,1,50,0,25,0),(311776,4,0,131,0,1,0),(317075,19,1,824,0,412,0),(339249,24,1,31,0,1,0)],
  [(84030,59,0,96,0,1,1),(84032,19,1,50,0,25,0),(98726,9,0,179,0,1,0),(110518,59,1,4152,0,1,0),(165472,19,1,50,0,25,0),(166155,19,0,17270,0,1,0),(289004,9,1,382,0,382,0),(322938,14,1,137,0,1,0),(369884,29,0,83,0,62,0)],
  [(64680,24,0,11,0,1,1),(109937,19,1,25,0,5,0),(245251,19,0,128,0,5,0),(248421,19,1,220,0,1,0),(385481,19,1,220,0,1,0),(389708,24,0,11,0,1,1)],
  [(9111,19,0,968,0,1,0),(33135,19,1,220,0,1,0),(60451,24,0,11,0,1,1),(67555,59,0,4,1,8,1),(121221,44,1,15,0,5,0),(155972,19,1,220,0,1,0),(171538,34,0,917,0,1,0),(238339,19,1,25,0,5,0),(251167,44,0,350811,0,1,0),(251378,19,1,824,0,412,1),(283967,9,1,151,0,1,0),(291834,19,1,125,0,1,0),(321393,14,1,151,0,1,0),(384800,29,0,11,1,11,1)],
  [(104611,29,0,66,0,1,1),(187922,19,1,976,0,488,1),(219236,4,0,151,0,1,0),(281318,4,0,191,0,1,0),(300686,29,0,66,0,1,1),(320469,4,0,163,0,1,0)],
  [(12093,54,0,71,0,1,1),(86321,19,1,125,0,1,0),(96669,19,1,335,0,335,0),(302200,44,1,1635,0,5,0)],
  [(98325,24,1,199,0,1,0),(108860,24,0,11,0,1,1),(155115,24,0,11,0,1,1),(163406,4,0,199,0,1,0),(172575,34,1,197,0,1,0),(198447,19,1,25,0,5,0),(219372,19,1,25,0,5,0),(297761,19,0,835,0,1,0),(320278,14,1,179,0,1,0)],
  [(115352,24,0,11,0,1,1),(140916,24,0,11,0,1,1),(310151,24,0,11,0,1,1)],
  [(1573,4,0,163,0,1,0),(5048,19,1,220,0,1,0),(114193,24,0,11,0,1,1),(142130,19,1,220,0,1,0),(213262,9,0,314,0,1,0),(251845,29,0,62,1,62,1),(283549,24,0,11,0,1,1),(389669,29,1,22,0,1,0)],
  [(31509,19,1,220,0,1,0),(68908,19,1,4775,0,5,0),(71764,34,1,1043,0,149,0),(104134,4,0,131,0,1,0),(109131,24,1,31,0,1,0),(111007,14,0,447,0,1,0),(111573,19,1,2500,0,1,0),(126401,59,0,2204416,0,1,0),(145930,19,0,128,0,5,0),(154446,4,0,139,0,1,0),(177829,34,0,6391,0,1,0),(264440,54,1,167,0,167,0),(297905,44,1,15,0,5,0),(346362,19,1,220,0,1,0),(397203,4,0,199,0,1,0),(398371,59,0,3,0,394,1)],
  [(23271,44,0,639,0,1,1),(166031,19,1,220,0,1,0),(192940,24,1,2528887,0,1,0),(212773,19,0,512,0,1,0),(217632,19,1,220,0,1,0),(284595,29,0,3,0,11,1),(292409,19,1,25,0,5,0),(300768,14,0,573,0,1,0),(300985,29,0,3,0,11,1),(309778,54,1,131,0,131,1),(396325,19,0,512,0,1,0)]
]
private def allCerts : List (List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  certChunk0 ++ certChunk1 ++ certChunk2 ++ certChunk3 ++ certChunk4 ++ certChunk5 ++ certChunk6 ++ certChunk7 ++ certChunk8 ++ certChunk9 ++ certChunk10 ++ certChunk11 ++ certChunk12 ++ certChunk13 ++ certChunk14 ++ certChunk15 ++ certChunk16 ++ certChunk17

private def runCheck : Bool :=
  withNat (mkStream M6 43 340798646 14) fun s43 =>
  withNat (mkStream M6 59 2323434605418366 13) fun s59 =>
  withNat (mkStream M6 47 18835637523434 14) fun s47 =>
  withNat (mkStream M6 11 1594 16) fun s11 =>
  withNat (mkStream M6 89 46407209737292398989844478 13) fun s89 =>
  withNat (mkStream M6 37 12048781294 14) fun s37 =>
  withNat (mkStream M6 31 1916651182 14) fun s31 =>
  withNat (mkStream M6 67 3660145826484698782 13) fun s67 =>
  withNat (mkStream M6 41 1867241186814 14) fun s41 =>
  withNat (mkStream M6 83 1257535800131598351022014 13) fun s83 =>
  withNat (mkStream M6 53 1235138021096878 13) fun s53 =>
  withNat (mkStream M6 73 801827491959699061758 13) fun s73 =>
  withNat (mkStream M6 97 13273208295288282532824480766 13) fun s97 =>
  withNat (mkStream M6 107 1534246092520493449164376367102 12) fun s107 =>
  withNat (mkStream M6 127 4624538610445492180189527913733283838 12) fun s127 =>
  withNat (mkStream M6 103 216860567636961622674791858174 12) fun s103 =>
  withNat (mkStream M6 109 131160268505048864256579317530622 12) fun s109 =>
  withNat (mkStream M6 101 2182831581441917915888233737982 12) fun s101 =>
  withNat (mkStream M6 61 2273613226524528638 13) fun s61 =>
  withNat (mkStream M6 113 2086600993532990144149029168045694 12) fun s113 =>
  withNat (mkStream M6 79 90262783041439694060286 13) fun s79 =>
  withNat (mkStream M6 71 1904538357533391683582 13) fun s71 =>
  let st : Streams := { s43 := s43, s59 := s59, s47 := s47, s11 := s11, s89 := s89, s37 := s37, s31 := s31, s67 := s67, s41 := s41, s83 := s83, s53 := s53, s73 := s73, s97 := s97, s107 := s107, s127 := s127, s103 := s103, s109 := s109, s101 := s101, s61 := s61, s113 := s113, s79 := s79, s71 := s71 }
  let r0 : List Nat := [1]
  let r1 := extendPruned M0 5 0 false pruneRules1 r0
  let r2 := extendPruned M1 7 0 false pruneRules2 r1
  let r3 := extendPruned M2 2 0 false pruneRules3 r2
  let r4 := extendPruned M3 23 4178 true pruneRules4 r3
  let r5 := extendPruned M4 19 7558 true pruneRules5 r4
  let r6 := extendPruned M5 29 6588774 true pruneRules6 r5
  verifyRemsCert st r6 allCerts

private theorem runCheck_true : runCheck = true := by
  decide +kernel

private theorem main_proof :
    ∀ p : Nat, 1000000000000000 < p → p ≤ 100000000000000000 → p % 278460 = 1 →
      ([(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)] : List (Nat × Nat)).all (fun v => v.2.testBit (p % v.1)) = true →
      ∃ x : Nat, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ a b : Nat,
        a ∣ x ∧ b ∣ x ∧ ((5 * x - p) ∣ a + b ∨ (5 * x - p) ∣ a + p * b) := by
  intro p hlow hhigh hbase hmasks
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm11, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm19, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm23, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm29, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm31, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm37, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm41, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm43, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm47, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm53, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm59, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm61, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm67, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm71, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm73, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm79, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm83, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm89, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm97, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm101, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm103, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm107, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm109, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm113, hmasks⟩
  rcases (Bool.and_eq_true _ _).mp hmasks with ⟨hm127, _⟩
  have hr0 : ∃ c ∈ ([1] : List Nat), c < M0 ∧ p % M0 = c := ⟨1, .head _, by decide, hbase⟩
  rcases sound_extendPruned M0 5 0 false pruneRules1 _ p hlow (by decide) (fun h => nomatch h) hr0 with hg | hr1
  · exact hg
  rcases sound_extendPruned M1 7 0 false pruneRules2 _ p hlow (by decide) (fun h => nomatch h) hr1 with hg | hr2
  · exact hg
  rcases sound_extendPruned M2 2 0 false pruneRules3 _ p hlow (by decide) (fun h => nomatch h) hr2 with hg | hr3
  · exact hg
  rcases sound_extendPruned M3 23 4178 true pruneRules4 _ p hlow (by decide) (fun _ => hm23) hr3 with hg | hr4
  · exact hg
  rcases sound_extendPruned M4 19 7558 true pruneRules5 _ p hlow (by decide) (fun _ => hm19) hr4 with hg | hr5
  · exact hg
  rcases sound_extendPruned M5 29 6588774 true pruneRules6 _ p hlow (by decide) (fun _ => hm29) hr5 with hg | hr6
  · exact hg
  rcases hr6 with ⟨c, hcmem, hclt, hpc⟩
  change c < M6 at hclt
  change p % M6 = c at hpc
  have hrun := runCheck_true
  unfold runCheck at hrun
  repeat rw [withNat_eq] at hrun
  change verifyRemsCert canonicalStreams _ allCerts = true at hrun
  let kStart := (LOW - c) / M6 + 1
  let p0 := c + M6 * kStart
  have hMval : M6 = 247024650600 := rfl
  have hLOW : LOW = 1000000000000000 := rfl
  have hHIGH : HIGH = 100000000000000000 := rfl
  have hp_div : p = c + M6 * (p / M6) := by
    have hd := Nat.div_add_mod p M6
    omega
  have hk_ge : kStart ≤ p / M6 :=
    Nat.not_lt.mp fun hlt => by
      dsimp [kStart] at hlt
      have hle : p / M6 ≤ (LOW - c) / M6 := by omega
      have hmul : M6 * (p / M6) ≤ M6 * ((LOW - c) / M6) :=
        Nat.mul_le_mul_left _ hle
      have hdiv_le : M6 * ((LOW - c) / M6) ≤ LOW - c :=
        Nat.mul_div_le (LOW - c) M6
      omega
  let j := p / M6 - kStart
  have hp_eq : p0 + M6 * j = p := by
    dsimp [p0, j]
    have hsub : M6 * kStart + M6 * (p / M6 - kStart) = M6 * (p / M6) := by
      rw [← Nat.mul_add]
      have hkadd : kStart + (p / M6 - kStart) = p / M6 := by omega
      rw [hkadd]
    omega
  have hp0_le : p0 ≤ HIGH := by omega
  let nSteps := (HIGH - p0) / M6 + 1
  have hj_lt : j < nSteps := by
    dsimp [nSteps]
    have hmj : M6 * j ≤ HIGH - p0 := by omega
    have hdiv1 : (M6 * j) / M6 ≤ (HIGH - p0) / M6 :=
      Nat.div_le_div_right hmj
    rw [Nat.mul_div_right j (by omega : 0 < M6)] at hdiv1
    omega
  have hn_bound : nSteps ≤ 404819 := by
    dsimp [nSteps]
    have hle1 : HIGH - p0 ≤ HIGH := Nat.sub_le HIGH p0
    have hdiv2 : (HIGH - p0) / M6 ≤ HIGH / M6 := Nat.div_le_div_right hle1
    have hHM : HIGH / M6 = 404817 := rfl
    omega
  have hsieve := sound_sieveBits p0 nSteps j hj_lt hn_bound (by rw [hp_eq]; exact hm43) (by rw [hp_eq]; exact hm59) (by rw [hp_eq]; exact hm47) (by rw [hp_eq]; exact hm11) (by rw [hp_eq]; exact hm89) (by rw [hp_eq]; exact hm37) (by rw [hp_eq]; exact hm31) (by rw [hp_eq]; exact hm67) (by rw [hp_eq]; exact hm41) (by rw [hp_eq]; exact hm83) (by rw [hp_eq]; exact hm53) (by rw [hp_eq]; exact hm73) (by rw [hp_eq]; exact hm97) (by rw [hp_eq]; exact hm107) (by rw [hp_eq]; exact hm127) (by rw [hp_eq]; exact hm103) (by rw [hp_eq]; exact hm109) (by rw [hp_eq]; exact hm101) (by rw [hp_eq]; exact hm61) (by rw [hp_eq]; exact hm113) (by rw [hp_eq]; exact hm79) (by rw [hp_eq]; exact hm71)
  have hg := sound_verifyRemsCert canonicalStreams _ allCerts hrun c hcmem hp0_le j hsieve
  change Goal (p0 + M6 * j) at hg
  rw [hp_eq] at hg
  exact hg

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1.H1 :=
  main_proof
