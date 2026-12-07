import FormalConjectures.ErdosProblems.«785»

open Filter Pointwise
open scoped Topology

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.chen_fang_sharp := by
  let sp (n : ℕ) : ℕ := Nat.binaryRec (motive := fun _ => ℕ) 0 (fun b _ a => 4 * a + b.toNat) n
  have sB (b : Bool) n : sp (Nat.bit b n) = 4 * sp n + b.toNat := Nat.binaryRec_eq b n (.inl rfl)
  have sE n : sp (2 * n) = 4 * sp n := by simpa [Nat.bit] using sB false n
  have sO n : sp (2 * n + 1) = 4 * sp n + 1 := by simpa [Nat.bit, Nat.add_comm, Nat.mul_comm] using sB true n
  have sSt n : sp n = 4 * sp (n / 2) + n % 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · conv_lhs => rw [show n = 2 * (n / 2) by omega]
      rw [sE, h, add_zero]
    · conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
      rw [sO, h]
  have sM : StrictMono sp := strictMono_nat_of_lt_succ fun n => by
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩; rw [sE, sO]; omega
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      have := ih j (by omega); rw [sO, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, sE]; omega
  have sD n : ∃ a b, n = sp a + 2 * sp b := by
    induction n using Nat.strong_induction_on with | h n ih =>
    if hn : n = 0 then exact ⟨0, 0, by simp [hn, sp]⟩ else
    obtain ⟨a, b, hab⟩ := ih (n / 4) (by omega)
    refine ⟨2 * a + n % 2, 2 * b + (n % 4) / 2, ?_⟩
    rw [sSt (2 * a + n % 2), sSt (2 * b + (n % 4) / 2),
      show (2 * a + n % 2) / 2 = a by omega, show (2 * b + (n % 4) / 2) / 2 = b by omega]; omega
  let dig (d : ℕ) : Set ℕ := Set.range fun i => d * sp i + 1
  have dM {d} (hd : 0 < d) : StrictMono fun i => d * sp i + 1 :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (sM h) hd) 1
  let cnt (d x : ℕ) := Erdos785.counting (dig d) x
  have cE {d x r} (hd : 0 < d) (hr : ∀ i, i < r ↔ d * sp i < x) : cnt d x = r := by
    have hset : dig d ∩ Set.Icc 1 x = (fun i => d * sp i + 1) '' Set.Iio r := by
      ext a; constructor
      · rintro ⟨⟨i, rfl⟩, _, hi⟩; exact ⟨i, (hr i).2 (by dsimp at hi; omega), rfl⟩
      · rintro ⟨i, hi, rfl⟩; have := (hr i).1 hi; exact ⟨⟨i, rfl⟩, by dsimp; omega, by dsimp; omega⟩
    rw [show cnt d x = Erdos785.counting (dig d) x from rfl, Erdos785.counting, hset,
      Set.ncard_image_of_injective _ (dM hd).injective, Set.ncard_Iio_nat]
  have cSp {d} (hd : 0 < d) x i : i < cnt d x ↔ d * sp i < x := by
    have hex : ∃ j, x ≤ d * sp j := ⟨x, (sM.id_le x).trans (Nat.le_mul_of_pos_left _ hd)⟩
    have hr j : j < Nat.find hex ↔ d * sp j < x := ⟨fun hj => Nat.lt_of_not_ge (Nat.find_min hex hj),
      fun hj => by_contra fun hn => by have := (Nat.find_spec hex).trans (Nat.mul_le_mul_left d (sM.monotone (not_lt.1 hn))); omega⟩
    rw [cE hd hr]; exact hr i
  have cB {d x r} (hd : 0 < d) (hu : x ≤ d * sp r) (hl : ∀ i < r, d * sp i < x) : cnt d x = r :=
    cE hd fun i => ⟨hl i, fun hi => by_contra fun hn => (hu.trans (Nat.mul_le_mul_left d (sM.monotone (not_lt.1 hn)))).not_gt hi⟩
  have cL {d x r} (hd : 0 < d) (hu : x ≤ d * sp r) (hl : d * sp (r - 1) < x) : cnt d x = r :=
    cB hd hu fun i hi => (Nat.mul_le_mul_left d (sM.monotone (by omega))).trans_lt hl
  have sSq n : (n + 1) ^ 2 ≤ 3 * sp n + 1 := by
    induction n using Nat.strong_induction_on with | h n ih =>
    if hn : n = 0 then simp [hn, sp] else
    have h := ih (n / 2) (by omega); rw [sSt]
    rcases Nat.mod_two_eq_zero_or_one n with hh | hh <;> (rw [hh]; have := Nat.div_add_mod n 2; nlinarith)
  have cSq {d} (hd : 0 < d) (hd' : d ≤ 2) x : d * (cnt d x) ^ 2 ≤ 3 * x := by
    if h : cnt d x = 0 then simp [h] else
    have hc := (cSp hd x (cnt d x - 1)).1 (by omega)
    have hs := sSq (cnt d x - 1); rw [show cnt d x - 1 + 1 = cnt d x by omega] at hs
    have := Nat.mul_le_mul_left d hs; nlinarith
  have sS k : ∀ j < 2 ^ k, sp (2 ^ k + j) = 4 ^ k + sp j := by
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := by omega
      exact sO 0
    | succ k ih =>
      intro j hj; rw [pow_succ'] at hj; rw [pow_succ', pow_succ', sSt (2 * 2 ^ k + j),
        show (2 * 2 ^ k + j) / 2 = 2 ^ k + j / 2 by omega, show (2 * 2 ^ k + j) % 2 = j % 2 by omega, ih (j / 2) (by omega), sSt j]; omega
  have sP k : sp (2 ^ k) = 4 ^ k := by simpa [sp] using sS k 0 (by positivity)
  have sL k : 3 * sp (2 ^ k - 1) + 1 = 4 ^ k := by
    induction k with | zero => simp [sp] | succ k ih =>
      have : 0 < 2 ^ k := by positivity
      rw [pow_succ', pow_succ', show 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1 by omega, sO]; omega
  have cS {d} (hd : 0 < d) k z (hz : z ≤ d * 4 ^ k) : cnt d (d * 4 ^ k + z) = 2 ^ k + cnt d z := by
    have hr : cnt d z ≤ 2 ^ k := by_contra fun h => by have := (cSp hd z (2 ^ k)).1 (lt_of_not_ge h); rw [sP] at this; omega
    refine cB hd ?_ fun i hi => ?_
    · by_cases h : cnt d z < 2 ^ k
      · rw [sS _ _ h, Nat.mul_add]; gcongr; exact Nat.le_of_not_gt fun hh => Nat.lt_irrefl _ ((cSp hd z _).2 hh)
      · rw [show cnt d z = 2 ^ k by omega, ← two_mul, ← pow_succ', sP, pow_succ', Nat.mul_left_comm]; omega
    · by_cases h : i < 2 ^ k
      · have := Nat.mul_lt_mul_of_pos_left (sM h) hd; rw [sP] at this; omega
      · have hj : i - 2 ^ k < cnt d z := by omega
        have := (cSp hd z _).1 hj
        rw [show i = 2 ^ k + (i - 2 ^ k) by omega, sS _ _ (hj.trans_le hr), Nat.mul_add]; omega
  have c2F k x (hl : 4 ^ k ≤ x) (hu : x ≤ 2 * 4 ^ k) : cnt 2 x = 2 ^ k :=
    cL (by decide) (by simpa [sP] using hu) (by have := sL k; omega)
  have c1S k x (hl : 2 * 4 ^ k ≤ x) (hu : x ≤ 4 ^ (k + 1)) : cnt 1 x = 2 * 2 ^ k := by
    rw [← pow_succ']; refine cL (by decide) (by simpa [sP] using hu) ?_
    have h1 := sL (k + 1); have : 0 < 4 ^ k := pow_pos (by decide) _
    rw [pow_succ' 4 k] at h1; omega
  have pB x (hx : x ≠ 0) : 2 * cnt 1 x * cnt 2 x ≤ 3 * x := by
    let k := Nat.log 4 x; have hx1 : 4 ^ k ≤ x := Nat.pow_log_le_self _ hx
    have hx2 : x ≤ 4 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) x).le
    have hpow : (2 ^ k : ℕ) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    by_cases h : x ≤ 2 * 4 ^ k
    · have h1 : cnt 1 x = 2 ^ k + cnt 1 (x - 4 ^ k) := by simpa only [one_mul, Nat.add_sub_of_le hx1] using cS (d := 1) (by decide) k (x - 4 ^ k) (by omega)
      rw [h1, c2F k x hx1 h]; have hs := cSq (d := 1) (by decide) (by decide) (x - 4 ^ k)
      have he : x - 4 ^ k + 4 ^ k = x := Nat.sub_add_cancel hx1
      zify at hpow hs he ⊢; nlinarith only [hpow, hs, he, sq_nonneg ((2 : ℤ) ^ k - cnt 1 (x - 4 ^ k))]
    · have hm : 2 * 4 ^ k ≤ x := by omega
      have h2 : cnt 2 x = 2 ^ k + cnt 2 (x - 2 * 4 ^ k) := by simpa only [Nat.add_sub_of_le hm] using cS (d := 2) (by decide) k (x - 2 * 4 ^ k) (by rw [pow_succ'] at hx2; omega)
      rw [c1S k x hm hx2, h2]; have hs := cSq (d := 2) (by decide) (by decide) (x - 2 * 4 ^ k)
      have he : x - 2 * 4 ^ k + 2 * 4 ^ k = x := Nat.sub_add_cancel hm
      zify at hpow hs he ⊢; nlinarith only [hpow, hs, he, sq_nonneg ((2 : ℤ) ^ k - cnt 2 (x - 2 * 4 ^ k))]
  let pk (k : ℕ) : ℕ := 4 ^ k + sp (2 ^ k - 1) + 1
  have pF k : 3 * pk k = 4 * 4 ^ k + 2 := by have := sL k; dsimp [pk]; omega
  have pC k : cnt 1 (pk k) = 2 * 2 ^ k ∧ cnt 2 (pk k) = 2 ^ k := by
    have h := pF k; have : 0 < 4 ^ k := pow_pos (by decide) _; have : 0 < 2 ^ k := pow_pos (by decide) _
    refine ⟨?_, c2F k _ (by dsimp [pk]; omega) (by omega)⟩
    rw [← pow_succ']; refine cL (by decide) (by rw [one_mul, sP, pow_succ']; omega) ?_
    rw [one_mul, pow_succ', show 2 * 2 ^ k - 1 = 2 ^ k + (2 ^ k - 1) by omega, sS _ _ (by omega)]; dsimp [pk]; omega
  have trC k (hk : 0 < k) d (hd : 0 < d) (hd' : d ≤ 2) : cnt d (4 ^ k - 1) = 2 ^ k := by
    refine cL hd (by rw [sP]; exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ hd)) ?_
    have := sL k; have : 4 ≤ (4 : ℕ) ^ k := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ 4) hk
    have := Nat.mul_le_mul_right (sp (2 ^ k - 1)) hd'; omega
  let rat (x : ℕ) : ℝ := (cnt 1 x : ℝ) * (cnt 2 x : ℝ) / x
  refine ⟨dig 1, dig 2, Set.infinite_range_of_injective (dM (by decide)).injective,
    Set.infinite_range_of_injective (dM (by decide)).injective,
    fun ⟨_, h⟩ => by dsimp at h; omega, fun ⟨_, h⟩ => by dsimp at h; omega,
    eventually_atTop.2 ⟨2, fun n hn => let ⟨a, b, h⟩ := sD (n - 2); Set.mem_add.2 ⟨1 * sp a + 1, ⟨a, rfl⟩, 2 * sp b + 1, ⟨b, rfl⟩, by omega⟩⟩, ?_, ?_⟩
  · change limsup (fun x => (rat x : EReal)) atTop = _
    refine le_antisymm (limsup_le_of_le isCobounded_le_of_bot ?_) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
      rw [EReal.coe_le_coe_iff]; dsimp only [rat]
      refine (div_le_iff₀ (by exact_mod_cast (by omega : 0 < x))).2 ?_
      have : 2 * (cnt 1 x : ℝ) * (cnt 2 x : ℝ) ≤ 3 * x := by exact_mod_cast pB x (by omega)
      linarith
    · have hden : Tendsto (fun k : ℕ => (4 : ℝ) / 3 + (2 / 3) * ((4 : ℝ) ^ k)⁻¹) atTop (𝓝 (4 / 3)) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))))
      have hlim : Tendsto (fun k => rat (pk k)) atTop (𝓝 (3 / 2 : ℝ)) := by
        have ht : Tendsto (fun k : ℕ => (2 : ℝ) / (4 / 3 + (2 / 3) * ((4 : ℝ) ^ k)⁻¹)) atTop (𝓝 (3 / 2 : ℝ)) := by
          rw [show (3 / 2 : ℝ) = 2 / (4 / 3) by norm_num]
          exact ((tendsto_const_nhds (x := (2 : ℝ))).div hden (by norm_num)).congr fun _ => rfl
        refine ht.congr fun k => ?_
        have hp : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have hpk : (0 : ℝ) < pk k := by exact_mod_cast Nat.zero_lt_succ _
        have hf : 3 * (pk k : ℝ) = 4 * (4 : ℝ) ^ k + 2 := by exact_mod_cast pF k
        have hpow' : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        dsimp only [rat]; rw [(pC k).1, (pC k).2]; push_cast
        rw [show (2 * (2 : ℝ) ^ k) * (2 : ℝ) ^ k = 2 * (4 : ℝ) ^ k by rw [← hpow']; ring, div_eq_div_iff (by positivity) hpk.ne']
        field_simp; linarith
      rw [← (EReal.tendsto_coe.2 hlim).limsup_eq]
      exact (tendsto_atTop_mono (fun k => show (4 : ℕ) ^ k ≤ pk k by dsimp [pk]; omega)
        (tendsto_pow_atTop_atTop_of_one_lt (by decide))).limsup_comp_le_limsup
        (u := fun x => (rat x : EReal)) isCobounded_le_of_bot isBounded_le_of_top
  · refine frequently_atTop.2 fun a => ?_
    obtain ⟨k, hk, ha⟩ : ∃ k : ℕ, 0 < k ∧ a + 1 ≤ 4 ^ k :=
      ((eventually_ge_atTop (1 : ℕ)).and ((tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by decide))) (a + 1))).exists
    refine ⟨4 ^ k - 1, by omega, ?_⟩
    change (cnt 1 (4 ^ k - 1) : ℝ) * (cnt 2 (4 ^ k - 1) : ℝ) - ((4 ^ k - 1 : ℕ) : ℝ) = 1
    rw [trC k hk 1 (by decide) (by decide), trC k hk 2 (by decide) (by decide)]
    have hp : (((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) = ((4 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num : (2 ^ k : ℕ) * 2 ^ k = 4 ^ k)
    rw [hp, Nat.cast_sub (by omega)]; norm_num
