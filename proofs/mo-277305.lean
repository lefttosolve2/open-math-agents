import OMAStatements.S_mo_277305

namespace OMA.P_mo_277305

open OMA.S_mo_277305

/-! ## Basic Lemmas on `divXPow`, `powerSeriesDiv`, and `euclidBlowupCount` -/

private theorem coeff_divXPow {K : Type} [Field K] (f : PowerSeries K) (k n : ℕ) :
    PowerSeries.coeff n (divXPow f k) = PowerSeries.coeff (n + k) f := by
  simp [divXPow]

private theorem X_pow_mul_divXPow {K : Type} [Field K] {f : PowerSeries K} {k : ℕ}
    (hk : (k : ℕ∞) ≤ f.order) :
    (PowerSeries.X : PowerSeries K) ^ k * divXPow f k = f := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_divXPow, Nat.sub_add_cancel h]
  · have hlt_nat : n < k := Nat.lt_of_not_ge h
    have hlt : (n : ℕ∞) < f.order := lt_of_lt_of_le (by exact_mod_cast hlt_nat) hk
    exact (PowerSeries.coeff_of_lt_order n hlt).symm

private theorem order_divXPow {K : Type} [Field K] {f : PowerSeries K} {a k : ℕ}
    (hf : f.order = (a : ℕ∞)) (hka : k ≤ a) :
    (divXPow f k).order = ((a - k : ℕ) : ℕ∞) := by
  have hk : (k : ℕ∞) ≤ f.order := by rw [hf]; exact_mod_cast hka
  have hmul : (PowerSeries.X : PowerSeries K) ^ k * divXPow f k = f := X_pow_mul_divXPow hk
  have hord := congrArg PowerSeries.order hmul
  rw [PowerSeries.order_mul, PowerSeries.order_X_pow, hf] at hord
  cases h : (divXPow f k).order with
  | top =>
    rw [h, add_top] at hord
    exact (ENat.top_ne_natCast a hord).elim
  | coe m =>
    rw [h] at hord
    norm_cast at hord
    have hm : m = a - k := by omega
    rw [hm]

private theorem isUnit_divXPow_order {K : Type} [Field K] {f : PowerSeries K} {a : ℕ}
    (hf : f.order = (a : ℕ∞)) :
    IsUnit (divXPow f a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divXPow, zero_add]
  exact (PowerSeries.order_eq_nat.mp hf).1

private theorem order_ring_inverse_of_isUnit {K : Type} [Field K] {u : PowerSeries K}
    (hu : IsUnit u) : (Ring.inverse u).order = 0 := by
  have hmul : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hu
  have hord := congrArg PowerSeries.order hmul
  rw [PowerSeries.order_mul, PowerSeries.order_one, PowerSeries.order_zero_of_unit hu, zero_add] at hord
  exact hord

private theorem order_powerSeriesDiv {K : Type} [Field K] {f g : PowerSeries K} {a b : ℕ}
    (hf : f.order = (a : ℕ∞)) (hg : g.order = (b : ℕ∞)) (hab : a ≤ b) :
    (powerSeriesDiv g f).order = ((b - a : ℕ) : ℕ∞) := by
  unfold powerSeriesDiv
  have hto : f.order.toNat = a := by rw [hf]; rfl
  rw [hto, PowerSeries.order_mul, order_divXPow hg hab,
    order_ring_inverse_of_isUnit (isUnit_divXPow_order hf), add_zero]

private theorem sub_const_of_order_pos {K : Type} [Field K] {q : PowerSeries K} {c : ℕ}
    (hc : 1 ≤ c) (hq : q.order = (c : ℕ∞)) :
    q - PowerSeries.C (PowerSeries.constantCoeff q) = q := by
  have hne : q.order ≠ 0 := by
    rw [hq]
    exact_mod_cast (show c ≠ 0 by omega)
  have h0 : PowerSeries.constantCoeff q = 0 :=
    PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hne
  rw [h0, map_zero, sub_zero]

private theorem divXPow_X_pow_self {K : Type} [Field K] (p : ℕ) :
    divXPow ((PowerSeries.X : PowerSeries K) ^ p) p = 1 := by
  ext n
  rw [coeff_divXPow, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private theorem divXPow_X_pow_le {K : Type} [Field K] {a b : ℕ} (hab : a ≤ b) :
    divXPow ((PowerSeries.X : PowerSeries K) ^ b) a = (PowerSeries.X : PowerSeries K) ^ (b - a) := by
  ext n
  rw [coeff_divXPow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases h : n = b - a
  · subst h
    simp [Nat.sub_add_cancel hab]
  · have h1 : n + a ≠ b := by omega
    rw [if_neg h1, if_neg h]

private theorem powerSeriesDiv_X_pow {K : Type} [Field K] (g : PowerSeries K) (p : ℕ) :
    powerSeriesDiv g ((PowerSeries.X : PowerSeries K) ^ p) = divXPow g p := by
  unfold powerSeriesDiv
  have hto : ((PowerSeries.X : PowerSeries K) ^ p).order.toNat = p := by
    rw [PowerSeries.order_X_pow]; rfl
  rw [hto, divXPow_X_pow_self, Ring.inverse_one, mul_one]

private theorem euclidBlowupCount_eq_zero_left (b : ℕ) (hb : 1 ≤ b) :
    euclidBlowupCount 1 b = 0 := by
  cases b with
  | zero => omega
  | succ b' =>
    rw [euclidBlowupCount]
    simp

private theorem euclidBlowupCount_eq_zero_right (a : ℕ) (ha : 1 ≤ a) :
    euclidBlowupCount a 1 = 0 := by
  cases a with
  | zero => omega
  | succ a' =>
    rw [euclidBlowupCount]
    simp

private theorem euclidBlowupCount_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    euclidBlowupCount a b = 1 + euclidBlowupCount a (b - a) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [euclidBlowupCount]
  have ha' : a' ≠ 0 := by omega
  have hb' : b' ≠ 0 := by omega
  have hlt : a' < b' := by omega
  have hsub : b' - a' = b' + 1 - (a' + 1) := by omega
  simp only [ha', hb', or_self, ↓reduceIte, hlt, hsub]

private theorem euclidBlowupCount_gt {a b : ℕ} (hb : 2 ≤ b) (hba : b < a) :
    euclidBlowupCount a b = 1 + euclidBlowupCount (a - b) b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [euclidBlowupCount]
  have ha' : a' ≠ 0 := by omega
  have hb' : b' ≠ 0 := by omega
  have hnotlt : ¬ a' < b' := by omega
  have hgt : b' < a' := by omega
  have hsub : a' - b' = a' + 1 - (b' + 1) := by omega
  simp only [ha', hb', or_self, ↓reduceIte, hnotlt, hgt, hsub]

/-! ## Part 1: Coprime Leading Orders Determine the Exact Blowup Count -/

private theorem part1_aux (K : Type) [Field K] :
    ∀ (s a b : ℕ), a + b = s →
      ∀ (x y : PowerSeries K),
        1 ≤ a → 1 ≤ b → Nat.Coprime a b →
        x.order = (a : ℕ∞) → y.order = (b : ℕ∞) →
        IsSmoothBranch (blowupStep^[euclidBlowupCount a b] (x, y)) ∧
          ∀ n < euclidBlowupCount a b, ¬ IsSmoothBranch (blowupStep^[n] (x, y)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hs x y ha hb hcop hx hy
    by_cases ha1 : a = 1
    · subst ha1
      rw [euclidBlowupCount_eq_zero_left b hb]
      refine ⟨?_, fun n hn => by omega⟩
      simp [IsSmoothBranch, hx]
    · by_cases hb1 : b = 1
      · subst hb1
        rw [euclidBlowupCount_eq_zero_right a ha]
        refine ⟨?_, fun n hn => by omega⟩
        simp [IsSmoothBranch, hy]
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        have hne : a ≠ b := by
          intro heq
          subst heq
          rw [Nat.coprime_self] at hcop
          omega
        rcases lt_or_gt_of_ne hne with hab | hba
        · have hstep : blowupStep (x, y) = (x, powerSeriesDiv y x) := by
            unfold blowupStep
            have hle : x.order ≤ y.order := by rw [hx, hy]; exact_mod_cast hab.le
            rw [if_pos hle]
            dsimp only
            have hq : (powerSeriesDiv y x).order = ((b - a : ℕ) : ℕ∞) :=
              order_powerSeriesDiv hx hy hab.le
            rw [sub_const_of_order_pos (by omega) hq]
          have hcop' : Nat.Coprime a (b - a) := by
            rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
            have h1 : Nat.gcd a (b - a) ∣ a := Nat.gcd_dvd_left _ _
            have h2 : Nat.gcd a (b - a) ∣ b - a := Nat.gcd_dvd_right _ _
            have h3 : Nat.gcd a (b - a) ∣ b := by
              have hadd := Nat.dvd_add h1 h2
              rwa [Nat.add_sub_of_le hab.le] at hadd
            exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h1 h3)
          have hq_ord : (powerSeriesDiv y x).order = ((b - a : ℕ) : ℕ∞) :=
            order_powerSeriesDiv hx hy hab.le
          have hih := ih (a + (b - a)) (by omega) a (b - a) rfl x (powerSeriesDiv y x)
            ha (by omega) hcop' hx hq_ord
          rw [euclidBlowupCount_lt ha2 hab]
          refine ⟨?_, ?_⟩
          · rw [Nat.add_comm 1, Function.iterate_succ_apply, hstep]
            exact hih.1
          · intro n hn
            cases n with
            | zero =>
              simp only [Function.iterate_zero, id_eq, IsSmoothBranch, hx, hy]
              intro hsm
              rcases hsm with h1 | h1 <;> norm_cast at h1
            | succ k =>
              rw [Function.iterate_succ_apply, hstep]
              exact hih.2 k (by omega)
        · have hstep : blowupStep (x, y) = (powerSeriesDiv x y, y) := by
            unfold blowupStep
            have hnotle : ¬ x.order ≤ y.order := by
              rw [hx, hy]
              exact not_le.mpr (by exact_mod_cast hba)
            rw [if_neg hnotle]
            dsimp only
            have hq : (powerSeriesDiv x y).order = ((a - b : ℕ) : ℕ∞) :=
              order_powerSeriesDiv hy hx hba.le
            rw [sub_const_of_order_pos (by omega) hq]
          have hcop' : Nat.Coprime (a - b) b := by
            rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
            have h1 : Nat.gcd (a - b) b ∣ a - b := Nat.gcd_dvd_left _ _
            have h2 : Nat.gcd (a - b) b ∣ b := Nat.gcd_dvd_right _ _
            have h3 : Nat.gcd (a - b) b ∣ a := by
              have hadd := Nat.dvd_add h1 h2
              rwa [Nat.sub_add_cancel hba.le] at hadd
            exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h3 h2)
          have hq_ord : (powerSeriesDiv x y).order = ((a - b : ℕ) : ℕ∞) :=
            order_powerSeriesDiv hy hx hba.le
          have hih := ih ((a - b) + b) (by omega) (a - b) b rfl (powerSeriesDiv x y) y
            (by omega) hb hcop' hq_ord hy
          rw [euclidBlowupCount_gt hb2 hba]
          refine ⟨?_, ?_⟩
          · rw [Nat.add_comm 1, Function.iterate_succ_apply, hstep]
            exact hih.1
          · intro n hn
            cases n with
            | zero =>
              simp only [Function.iterate_zero, id_eq, IsSmoothBranch, hx, hy]
              intro hsm
              rcases hsm with h1 | h1 <;> norm_cast at h1
            | succ k =>
              rw [Function.iterate_succ_apply, hstep]
              exact hih.2 k (by omega)

private theorem part1_proof : part1_coprime_orders_exact_blowup_count := by
  intro K _ x y a b ha hb hcop hx hy
  exact part1_aux K (a + b) a b rfl x y ha hb hcop hx hy

/-! ## Part 2: Prime-Power Branches `(X ^ p, y)` with Arbitrary Higher Terms -/

private theorem part2_aux (K : Type) [Field K] (p : ℕ) (hp : Nat.Prime p) :
    ∀ (r : ℕ) (y : PowerSeries K),
      PowerSeries.constantCoeff y = 0 →
      ¬ p ∣ r →
      PowerSeries.coeff r y ≠ 0 →
      (∀ j < r, ¬ p ∣ j → PowerSeries.coeff j y = 0) →
      IsSmoothBranch (blowupStep^[euclidBlowupCount p r] ((PowerSeries.X : PowerSeries K) ^ p, y)) ∧
        ∀ n < euclidBlowupCount p r,
          ¬ IsSmoothBranch (blowupStep^[n] ((PowerSeries.X : PowerSeries K) ^ p, y)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro y hy0 hndiv hcr hzero
    have hp2 : 2 ≤ p := hp.two_le
    have hr1 : 1 ≤ r := by
      by_contra h
      have hr0 : r = 0 := by omega
      subst hr0
      exact hndiv (dvd_zero p)
    by_cases hrp : r < p
    · have hy_ord : y.order = (r : ℕ∞) := by
        rw [PowerSeries.order_eq_nat]
        refine ⟨hcr, fun j hj => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        · apply hzero j hj
          intro hdvd
          have hle : p ≤ j := Nat.le_of_dvd (by omega) hdvd
          omega
      have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hndiv
      exact part1_proof K ((PowerSeries.X : PowerSeries K) ^ p) y p r
        (by omega) hr1 hcop (PowerSeries.order_X_pow p) hy_ord
    · have hpr : p < r := by
        have hne : p ≠ r := fun heq => hndiv (heq ▸ dvd_refl p)
        omega
      have hp_le_y : (p : ℕ∞) ≤ y.order := by
        cases h : y.order with
        | top => exact le_top
        | coe m =>
          have hcm : PowerSeries.coeff m y ≠ 0 := (PowerSeries.order_eq_nat.mp h).1
          suffices p ≤ m by exact_mod_cast this
          by_contra hm
          have hmp : m < p := Nat.lt_of_not_ge hm
          by_cases hm0 : m = 0
          · subst hm0
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hcm
            exact hcm hy0
          · apply hcm
            apply hzero m (lt_trans hmp hpr)
            intro hdvd
            have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
            omega
      let y₁ : PowerSeries K := divXPow y p - PowerSeries.C (PowerSeries.constantCoeff (divXPow y p))
      have hstep : blowupStep ((PowerSeries.X : PowerSeries K) ^ p, y) =
          ((PowerSeries.X : PowerSeries K) ^ p, y₁) := by
        unfold blowupStep
        have hle : ((PowerSeries.X : PowerSeries K) ^ p).order ≤ y.order := by
          rw [PowerSeries.order_X_pow]
          exact hp_le_y
        rw [if_pos hle, powerSeriesDiv_X_pow]
      have hy₁0 : PowerSeries.constantCoeff y₁ = 0 := by
        simp [y₁]
      have hy₁_coeff : ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j y₁ = PowerSeries.coeff (j + p) y := by
        intro j hj
        have hj0 : j ≠ 0 := by omega
        simp [y₁, PowerSeries.coeff_C, hj0, coeff_divXPow]
      have hndiv' : ¬ p ∣ (r - p) := by
        intro hdvd
        have hadd := Nat.dvd_add hdvd (dvd_refl p)
        rw [Nat.sub_add_cancel hpr.le] at hadd
        exact hndiv hadd
      have hcr' : PowerSeries.coeff (r - p) y₁ ≠ 0 := by
        rw [hy₁_coeff (r - p) (by omega), Nat.sub_add_cancel hpr.le]
        exact hcr
      have hzero' : ∀ j < r - p, ¬ p ∣ j → PowerSeries.coeff j y₁ = 0 := by
        intro j hj hndj
        have hj1 : 1 ≤ j := by
          by_contra h
          have hj0 : j = 0 := by omega
          subst hj0
          exact hndj (dvd_zero p)
        rw [hy₁_coeff j hj1]
        apply hzero (j + p) (by omega)
        intro hdvd
        exact hndj ((Nat.dvd_add_left (dvd_refl p)).mp hdvd)
      have hih := ih (r - p) (by omega) y₁ hy₁0 hndiv' hcr' hzero'
      rw [euclidBlowupCount_lt hp2 hpr]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm 1, Function.iterate_succ_apply, hstep]
        exact hih.1
      · intro n hn
        cases n with
        | zero =>
          simp only [Function.iterate_zero, id_eq, IsSmoothBranch, PowerSeries.order_X_pow]
          intro hsm
          rcases hsm with h1 | h1
          · norm_cast at h1; omega
          · rw [h1] at hp_le_y
            norm_cast at hp_le_y
            omega
        | succ k =>
          rw [Function.iterate_succ_apply, hstep]
          exact hih.2 k (by omega)

private theorem part2_proof : part2_prime_power_branch_exact_blowup_count := by
  intro K _ p r y hp hy0 hndiv hcr hzero
  exact part2_aux K p hp r y hy0 hndiv hcr hzero

/-! ## Part 3: Unbounded Blowups for Fixed Leading Orders `(2, 2)` -/

private theorem euclidBlowupCount_two_odd : ∀ m : ℕ, euclidBlowupCount 2 (2 * m + 1) = m
  | 0 => by simp [euclidBlowupCount]
  | m + 1 => by
      have hlt : 2 < 2 * (m + 1) + 1 := by omega
      rw [euclidBlowupCount_lt (le_refl 2) hlt]
      have hsub : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
      rw [hsub, euclidBlowupCount_two_odd m]
      omega

private theorem part3_proof : part3_same_leading_orders_unbounded_blowups := by
  intro K _ m hm
  let x : PowerSeries K := PowerSeries.X ^ 2
  let y : PowerSeries K := PowerSeries.X ^ 2 + PowerSeries.X ^ (2 * m + 1)
  have hx_ord : x.order = 2 := PowerSeries.order_X_pow 2
  have hy_ord : y.order = 2 := by
    have hne : ((PowerSeries.X : PowerSeries K) ^ 2).order ≠
        ((PowerSeries.X : PowerSeries K) ^ (2 * m + 1)).order := by
      rw [PowerSeries.order_X_pow, PowerSeries.order_X_pow]
      exact_mod_cast (show 2 ≠ 2 * m + 1 by omega)
    rw [show y = (PowerSeries.X : PowerSeries K) ^ 2 + (PowerSeries.X : PowerSeries K) ^ (2 * m + 1) from rfl,
      PowerSeries.order_add_of_order_ne _ _ hne, PowerSeries.order_X_pow, PowerSeries.order_X_pow]
    exact min_eq_left (by exact_mod_cast (show 2 ≤ 2 * m + 1 by omega))
  have hy0 : PowerSeries.constantCoeff y = 0 := by
    have hne : y.order ≠ 0 := by rw [hy_ord]; decide
    exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hne
  have hndiv : ¬ 2 ∣ (2 * m + 1) := by omega
  have hcr : PowerSeries.coeff (2 * m + 1) y ≠ 0 := by
    have hne : 2 * m + 1 ≠ 2 := by omega
    simp [y, map_add, PowerSeries.coeff_X_pow, hne]
  have hzero : ∀ j < 2 * m + 1, ¬ 2 ∣ j → PowerSeries.coeff j y = 0 := by
    intro j hj hndj
    have hne1 : j ≠ 2 := by intro h; subst h; exact hndj (dvd_refl 2)
    have hne2 : j ≠ 2 * m + 1 := by omega
    simp [y, map_add, PowerSeries.coeff_X_pow, hne1, hne2]
  have h2 := part2_proof K 2 (2 * m + 1) y Nat.prime_two hy0 hndiv hcr hzero
  rw [euclidBlowupCount_two_odd m] at h2
  exact ⟨hx_ord, hy_ord, h2.1, h2.2⟩

/-! ## Part 4: Non-Reduced Curves Never Become Smooth -/

private def NonReducedInv {K : Type} [Field K] (d : ℕ) (b : PowerSeries K × PowerSeries K) : Prop :=
  (∃ a : ℕ, 1 ≤ a ∧ b.1 = (PowerSeries.X : PowerSeries K) ^ (d * a) ∧ b.2 = 0) ∨
  (∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧
    b.1 = (PowerSeries.X : PowerSeries K) ^ (d * a) ∧
    b.2 = (PowerSeries.X : PowerSeries K) ^ (d * c))

private theorem nonReducedInv_step {K : Type} [Field K] {d : ℕ} (hd : 2 ≤ d)
    {b : PowerSeries K × PowerSeries K} (hb : NonReducedInv d b) :
    NonReducedInv d (blowupStep b) := by
  rcases hb with ⟨a, ha, h1, h2⟩ | ⟨a, c, ha, hc, h1, h2⟩
  · left
    refine ⟨a, ha, ?_⟩
    unfold blowupStep
    rw [h1, h2, PowerSeries.order_X_pow, PowerSeries.order_zero]
    rw [if_pos le_top, powerSeriesDiv_X_pow]
    have hdiv0 : divXPow (0 : PowerSeries K) (d * a) = 0 := by
      ext n; simp [coeff_divXPow]
    simp [hdiv0]
  · unfold blowupStep
    rw [h1, h2, PowerSeries.order_X_pow, PowerSeries.order_X_pow]
    by_cases hac : a ≤ c
    · have hle : ((d * a : ℕ) : ℕ∞) ≤ ((d * c : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.mul_le_mul_left d hac
      rw [if_pos hle, powerSeriesDiv_X_pow, divXPow_X_pow_le (Nat.mul_le_mul_left d hac)]
      by_cases heq : a = c
      · subst heq
        left
        refine ⟨a, ha, rfl, ?_⟩
        simp
      · right
        have hlt : a < c := lt_of_le_of_ne hac heq
        have hsub : d * c - d * a = d * (c - a) := (Nat.mul_sub_left_distrib d c a).symm
        have hpos : 1 ≤ d * (c - a) := by
          have : 1 ≤ c - a := by omega
          nlinarith
        refine ⟨a, c - a, ha, by omega, rfl, ?_⟩
        dsimp only
        rw [hsub, sub_const_of_order_pos hpos (PowerSeries.order_X_pow _)]
    · have hca : c < a := lt_of_not_ge hac
      have hnotle : ¬ ((d * a : ℕ) : ℕ∞) ≤ ((d * c : ℕ) : ℕ∞) := by
        exact not_le.mpr (by exact_mod_cast Nat.mul_lt_mul_of_pos_left hca (by omega))
      rw [if_neg hnotle, powerSeriesDiv_X_pow, divXPow_X_pow_le (Nat.mul_le_mul_left d hca.le)]
      right
      have hsub : d * a - d * c = d * (a - c) := (Nat.mul_sub_left_distrib d a c).symm
      have hpos : 1 ≤ d * (a - c) := by
        have : 1 ≤ a - c := by omega
        nlinarith
      refine ⟨a - c, c, by omega, hc, ?_, rfl⟩
      dsimp only
      rw [hsub, sub_const_of_order_pos hpos (PowerSeries.order_X_pow _)]

private theorem part4_proof : part4_nonreduced_never_smooth := by
  intro K _ d a b hd ha hb n
  have hinv : NonReducedInv d
      (blowupStep^[n] ((PowerSeries.X : PowerSeries K) ^ (d * a),
                       (PowerSeries.X : PowerSeries K) ^ (d * b))) := by
    induction n with
    | zero =>
      exact Or.inr ⟨a, b, ha, hb, rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact nonReducedInv_step hd ih
  intro hsm
  rcases hinv with ⟨a', ha', h1, h2⟩ | ⟨a', c', ha', hc', h1, h2⟩
  · rcases hsm with h | h
    · rw [h1, PowerSeries.order_X_pow] at h
      norm_cast at h
      nlinarith
    · rw [h2, PowerSeries.order_zero] at h
      exact ENat.top_ne_natCast 1 h
  · rcases hsm with h | h
    · rw [h1, PowerSeries.order_X_pow] at h
      norm_cast at h
      nlinarith
    · rw [h2, PowerSeries.order_X_pow] at h
      norm_cast at h
      nlinarith

end OMA.P_mo_277305

theorem OMA.solution : type_of% @OMA.S_mo_277305.main :=
  ⟨OMA.P_mo_277305.part1_proof,
   OMA.P_mo_277305.part2_proof,
   OMA.P_mo_277305.part3_proof,
   OMA.P_mo_277305.part4_proof⟩
