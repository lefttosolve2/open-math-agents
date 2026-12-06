import OMAReductions.R_Erdos931_erdos_931_R1_H2_R1

/-!
Proof of Størmer finiteness for a block of `k ≥ 3` consecutive integers with prescribed prime support `S`.
-/

section StormerFiniteness

private def pellStep (d x₁ y₁ : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (x, y) => (x₁ * x + d * y₁ * y, x₁ * y + y₁ * x)

private def pellSeq (d x₁ y₁ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => pellStep d x₁ y₁ (pellSeq d x₁ y₁ m)

private lemma pellSeq_zsqrtd (d x₁ y₁ m : ℕ) :
    (⟨((pellSeq d x₁ y₁ m).1 : ℤ), ((pellSeq d x₁ y₁ m).2 : ℤ)⟩ : Zsqrtd (d : ℤ)) =
      ⟨(x₁ : ℤ), (y₁ : ℤ)⟩ ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ← ih]
    apply Zsqrtd.ext <;> simp [pellSeq, pellStep] <;> ring

private lemma pellSeq_eq (d x₁ y₁ : ℕ) (h₁ : (x₁ : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2 = 1) (m : ℕ) :
    ((pellSeq d x₁ y₁ m).1 : ℤ) ^ 2 - (d : ℤ) * ((pellSeq d x₁ y₁ m).2 : ℤ) ^ 2 = 1 := by
  induction m with
  | zero => simp [pellSeq]
  | succ m ih =>
    simp only [pellSeq, pellStep]
    push_cast
    calc
      ((x₁ : ℤ) * (pellSeq d x₁ y₁ m).1 + (d : ℤ) * (y₁ : ℤ) * (pellSeq d x₁ y₁ m).2) ^ 2 -
          (d : ℤ) * ((x₁ : ℤ) * (pellSeq d x₁ y₁ m).2 + (y₁ : ℤ) * (pellSeq d x₁ y₁ m).1) ^ 2
        = ((x₁ : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2) *
            (((pellSeq d x₁ y₁ m).1 : ℤ) ^ 2 - (d : ℤ) * ((pellSeq d x₁ y₁ m).2 : ℤ) ^ 2) := by
          ring
      _ = 1 * 1 := by rw [h₁, ih]
      _ = 1 := one_mul 1

private lemma pellSeq_add_re (d x₁ y₁ a b : ℕ) :
    (pellSeq d x₁ y₁ (a + b)).1 =
      (pellSeq d x₁ y₁ a).1 * (pellSeq d x₁ y₁ b).1 +
        d * (pellSeq d x₁ y₁ a).2 * (pellSeq d x₁ y₁ b).2 := by
  have h := congrArg Zsqrtd.re (pellSeq_zsqrtd d x₁ y₁ (a + b))
  rw [pow_add, ← pellSeq_zsqrtd d x₁ y₁ a, ← pellSeq_zsqrtd d x₁ y₁ b, Zsqrtd.re_mul] at h
  exact Int.ofNat.inj h

private lemma pellSeq_add_im (d x₁ y₁ a b : ℕ) :
    (pellSeq d x₁ y₁ (a + b)).2 =
      (pellSeq d x₁ y₁ a).1 * (pellSeq d x₁ y₁ b).2 +
        (pellSeq d x₁ y₁ a).2 * (pellSeq d x₁ y₁ b).1 := by
  have h := congrArg Zsqrtd.im (pellSeq_zsqrtd d x₁ y₁ (a + b))
  rw [pow_add, ← pellSeq_zsqrtd d x₁ y₁ a, ← pellSeq_zsqrtd d x₁ y₁ b, Zsqrtd.im_mul] at h
  exact Int.ofNat.inj h

private lemma pellSeq_mul (d x₁ y₁ r k : ℕ) :
    pellSeq d x₁ y₁ (r * k) =
      pellSeq d (pellSeq d x₁ y₁ r).1 (pellSeq d x₁ y₁ r).2 k := by
  have hz :
      (⟨((pellSeq d x₁ y₁ (r * k)).1 : ℤ), ((pellSeq d x₁ y₁ (r * k)).2 : ℤ)⟩ : Zsqrtd (d : ℤ)) =
        ⟨((pellSeq d (pellSeq d x₁ y₁ r).1 (pellSeq d x₁ y₁ r).2 k).1 : ℤ),
          ((pellSeq d (pellSeq d x₁ y₁ r).1 (pellSeq d x₁ y₁ r).2 k).2 : ℤ)⟩ := by
    calc
      (⟨((pellSeq d x₁ y₁ (r * k)).1 : ℤ), ((pellSeq d x₁ y₁ (r * k)).2 : ℤ)⟩ : Zsqrtd (d : ℤ))
        = ⟨(x₁ : ℤ), (y₁ : ℤ)⟩ ^ (r * k) := pellSeq_zsqrtd d x₁ y₁ (r * k)
      _ = (⟨(x₁ : ℤ), (y₁ : ℤ)⟩ ^ r) ^ k := pow_mul _ r k
      _ = ⟨((pellSeq d x₁ y₁ r).1 : ℤ), ((pellSeq d x₁ y₁ r).2 : ℤ)⟩ ^ k := by
          rw [← pellSeq_zsqrtd d x₁ y₁ r]
      _ = ⟨((pellSeq d (pellSeq d x₁ y₁ r).1 (pellSeq d x₁ y₁ r).2 k).1 : ℤ),
            ((pellSeq d (pellSeq d x₁ y₁ r).1 (pellSeq d x₁ y₁ r).2 k).2 : ℤ)⟩ :=
          (pellSeq_zsqrtd d (pellSeq d x₁ y₁ r).1 (pellSeq d x₁ y₁ r).2 k).symm
  apply Prod.ext
  · exact Int.ofNat.inj (congrArg Zsqrtd.re hz)
  · exact Int.ofNat.inj (congrArg Zsqrtd.im hz)

private lemma pellSeq_succ (d x₁ y₁ m : ℕ) :
    pellSeq d x₁ y₁ (m + 1) = pellStep d x₁ y₁ (pellSeq d x₁ y₁ m) := rfl

private lemma pellSeq_pos_of_pos {d x₁ y₁ : ℕ} (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) :
    ∀ m : ℕ, 1 ≤ m → 1 ≤ (pellSeq d x₁ y₁ m).1 ∧ 1 ≤ (pellSeq d x₁ y₁ m).2 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      simp only [pellSeq, pellStep, mul_one, mul_zero, add_zero, zero_add]
      exact ⟨hx₁, hy₁⟩
    | succ k =>
      rcases ih (by omega) with ⟨hxk, hyk⟩
      rw [pellSeq_succ, pellStep]
      simp only
      have h1 : 0 < x₁ * (pellSeq d x₁ y₁ (k + 1)).1 := Nat.mul_pos hx₁ hxk
      have h2 : 0 < x₁ * (pellSeq d x₁ y₁ (k + 1)).2 := Nat.mul_pos hx₁ hyk
      exact ⟨by omega, by omega⟩

private lemma pellSeq_growth {d x₁ y₁ : ℕ} (hx₁ : 2 ≤ x₁) (hy₁ : 1 ≤ y₁) :
    ∀ m : ℕ, 1 ≤ m → 2 ^ (m - 1) ≤ (pellSeq d x₁ y₁ m).2 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      simp only [pellSeq, pellStep, mul_zero, mul_one, zero_add, Nat.sub_self, pow_zero]
      exact hy₁
    | succ k =>
      have hk : 2 ^ k ≤ (pellSeq d x₁ y₁ (k + 1)).2 := ih (by omega)
      rw [pellSeq_succ, pellStep, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ']
      nlinarith

private lemma pell_minimal_generates (d x₁ y₁ : ℕ) (hd : 2 ≤ d) (hy₁ : 0 < y₁)
    (h₁ : (x₁ : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2 = 1)
    (hmin : ∀ x y : ℕ, 0 < y → (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 → y₁ ≤ y) :
    ∀ y x : ℕ, (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 → ∃ m : ℕ, pellSeq d x₁ y₁ m = (x, y) := by
  have hx₁ : 2 ≤ x₁ := by
    have : (x₁ : ℤ) ^ 2 ≥ 3 := by nlinarith
    nlinarith
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hxy
    by_cases hy0 : y = 0
    · subst hy0
      have hx_eq : x = 1 := by
        have hsq : (x : ℤ) ^ 2 = 1 := by simpa using hxy
        nlinarith
      subst hx_eq
      exact ⟨0, rfl⟩
    · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
      have hy₁_le : y₁ ≤ y := hmin x y hy_pos hxy
      let x' : ℤ := (x : ℤ) * x₁ - (d : ℤ) * y * y₁
      let y' : ℤ := (y : ℤ) * x₁ - (x : ℤ) * y₁
      have heq' : x' ^ 2 - (d : ℤ) * y' ^ 2 = 1 := by
        dsimp only [x', y']
        calc
          ((x : ℤ) * x₁ - (d : ℤ) * y * y₁) ^ 2 - (d : ℤ) * ((y : ℤ) * x₁ - (x : ℤ) * y₁) ^ 2
            = ((x₁ : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2) * ((x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2) := by
              ring
          _ = 1 * 1 := by rw [h₁, hxy]
          _ = 1 := one_mul 1
      have hy'_nonneg : 0 ≤ y' := by
        have hdiff : ((y : ℤ) * x₁) ^ 2 - ((x : ℤ) * y₁) ^ 2 = (y : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 := by
          calc
            ((y : ℤ) * x₁) ^ 2 - ((x : ℤ) * y₁) ^ 2
              = (y : ℤ) ^ 2 * (1 + (d : ℤ) * (y₁ : ℤ) ^ 2) - (1 + (d : ℤ) * (y : ℤ) ^ 2) * (y₁ : ℤ) ^ 2 := by
                have h1 : (x₁ : ℤ) ^ 2 = 1 + (d : ℤ) * (y₁ : ℤ) ^ 2 := by linarith
                have h2 : (x : ℤ) ^ 2 = 1 + (d : ℤ) * (y : ℤ) ^ 2 := by linarith
                rw [mul_pow, mul_pow, h1, h2]
            _ = (y : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 := by ring
        have hsq_nonneg : 0 ≤ ((y : ℤ) * x₁ - (x : ℤ) * y₁) * ((y : ℤ) * x₁ + (x : ℤ) * y₁) := by
          have : 0 ≤ (y : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 := by nlinarith
          linarith
        have hsum_pos : 0 < (y : ℤ) * x₁ + (x : ℤ) * y₁ := by nlinarith
        nlinarith
      have hx'_pos : 0 < x' := by
        have hdiff : ((x : ℤ) * x₁) ^ 2 - ((d : ℤ) * y * y₁) ^ 2 =
            1 + (d : ℤ) * (y : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2 := by
          have h1 : (x₁ : ℤ) ^ 2 = 1 + (d : ℤ) * (y₁ : ℤ) ^ 2 := by linarith
          have h2 : (x : ℤ) ^ 2 = 1 + (d : ℤ) * (y : ℤ) ^ 2 := by linarith
          calc
            ((x : ℤ) * x₁) ^ 2 - ((d : ℤ) * y * y₁) ^ 2
              = (1 + (d : ℤ) * (y : ℤ) ^ 2) * (1 + (d : ℤ) * (y₁ : ℤ) ^ 2) -
                  ((d : ℤ) * y * y₁) ^ 2 := by rw [mul_pow, h1, h2]
            _ = 1 + (d : ℤ) * (y : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2 := by ring
        have hprod_pos : 0 < ((x : ℤ) * x₁ - (d : ℤ) * y * y₁) * ((x : ℤ) * x₁ + (d : ℤ) * y * y₁) := by
          nlinarith
        have hsum_pos : 0 < (x : ℤ) * x₁ + (d : ℤ) * y * y₁ := by nlinarith
        nlinarith
      have hx_rec : (x : ℤ) = (x₁ : ℤ) * x' + (d : ℤ) * y₁ * y' := by
        dsimp only [x', y']
        linear_combination -(x : ℤ) * h₁
      have hy_rec : (y : ℤ) = (x₁ : ℤ) * y' + (y₁ : ℤ) * x' := by
        dsimp only [x', y']
        linear_combination -(y : ℤ) * h₁
      have hy'_lt : y' < y := by nlinarith
      have hy'_nat_lt : y'.toNat < y := by omega
      have hxy'_eq : ((x'.toNat : ℤ)) ^ 2 - (d : ℤ) * ((y'.toNat : ℤ)) ^ 2 = 1 := by
        rw [Int.toNat_of_nonneg (le_of_lt hx'_pos), Int.toNat_of_nonneg hy'_nonneg]
        exact heq'
      rcases ih y'.toNat hy'_nat_lt x'.toNat hxy'_eq with ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      rw [pellSeq_succ, pellStep, hm]
      apply Prod.ext
      · apply Nat.cast_injective (R := ℤ)
        push_cast
        have hx'n : (x'.toNat : ℤ) = x' := Int.toNat_of_nonneg (le_of_lt hx'_pos)
        have hy'n : (y'.toNat : ℤ) = y' := Int.toNat_of_nonneg hy'_nonneg
        rw [hx'n, hy'n]
        exact hx_rec.symm
      · apply Nat.cast_injective (R := ℤ)
        push_cast
        have hx'n : (x'.toNat : ℤ) = x' := Int.toNat_of_nonneg (le_of_lt hx'_pos)
        have hy'n : (y'.toNat : ℤ) = y' := Int.toNat_of_nonneg hy'_nonneg
        rw [hx'n, hy'n]
        exact hy_rec.symm

private lemma three_pow_gt_two_mul_add_one : ∀ j : ℕ, 1 ≤ j → 2 * j + 1 < 3 ^ (2 * j) := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk := ih (by omega)
      rw [show 2 * (k' + 2) = 2 * (k' + 1) + 2 by ring, pow_add]
      nlinarith

private lemma padicValNat_odd_lt {p : ℕ} (hp : p.Prime) (j : ℕ) (hj : 1 ≤ j) :
    padicValNat p (2 * j + 1) < 2 * j := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hndvd : ¬ 2 ∣ (2 * j + 1) := by omega
    rw [padicValNat.eq_zero_of_not_dvd hndvd]
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hlt1 : 2 * j + 1 < 3 ^ (2 * j) := three_pow_gt_two_mul_add_one j hj
    have hpow_le : 3 ^ (2 * j) ≤ p ^ (2 * j) := Nat.pow_le_pow_left hp3 (2 * j)
    have hlt : 2 * j + 1 < p ^ (2 * j) := lt_of_lt_of_le hlt1 hpow_le
    have hndvd : ¬ p ^ (2 * j) ∣ 2 * j + 1 := fun hd =>
      not_le_of_gt hlt (Nat.le_of_dvd (by omega) hd)
    by_contra hge
    push Not at hge
    have hd : p ^ (2 * j) ∣ 2 * j + 1 :=
      (padicValNat_dvd_iff_le (by omega)).mpr hge
    exact hndvd hd

private lemma dvd_choose_mul_pow {p k j B : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (_hB : B ≠ 0) (he : 1 ≤ padicValNat p B) :
    p ^ (padicValNat p B + padicValNat p k + 1) ∣ k.choose (2 * j + 1) * B ^ (2 * j + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p B
  let v := padicValNat p k
  let w := padicValNat p (2 * j + 1)
  have hw_lt : w < 2 * j := padicValNat_odd_lt hp j hj
  have hpw_dvd : p ^ w ∣ 2 * j + 1 := pow_padicValNat_dvd
  let u := (2 * j + 1) / p ^ w
  have hu_eq : p ^ w * u = 2 * j + 1 := Nat.mul_div_cancel' hpw_dvd
  have hu_ndvd : ¬ p ∣ u := by
    intro hpu
    have hd1 : p ^ (w + 1) ∣ 2 * j + 1 := by
      rw [pow_succ, ← hu_eq]
      exact mul_dvd_mul_left (p ^ w) hpu
    have hle : w + 1 ≤ w := (padicValNat_dvd_iff_le (by omega)).mp hd1
    omega
  have hchoose_eq : (2 * j + 1) * k.choose (2 * j + 1) = k * (k - 1).choose (2 * j) := by
    have := Nat.add_one_mul_choose_eq (k - 1) (2 * j)
    rw [Nat.sub_add_cancel hk, eq_comm, mul_comm (k.choose (2 * j + 1))] at this
    exact this
  have hpv_dvd_choose : p ^ v ∣ (2 * j + 1) * k.choose (2 * j + 1) := by
    rw [hchoose_eq]
    exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
  have hpe_dvd_B : p ^ e ∣ B := pow_padicValNat_dvd
  have hpB_dvd : p ^ ((2 * j + 1) * e) ∣ B ^ (2 * j + 1) := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hpe_dvd_B (2 * j + 1)
  have hmul_e : 2 * j ≤ 2 * j * e := Nat.le_mul_of_pos_right _ he
  have hwe_le : w + e + 1 ≤ (2 * j + 1) * e := by
    rw [add_mul, one_mul]
    omega
  have hpwe_dvd_B : p ^ (w + e + 1) ∣ B ^ (2 * j + 1) :=
    dvd_trans (Nat.pow_dvd_pow p hwe_le) hpB_dvd
  have hmul_dvd : p ^ w * p ^ (e + v + 1) ∣ p ^ w * (u * (k.choose (2 * j + 1) * B ^ (2 * j + 1))) := by
    calc
      p ^ w * p ^ (e + v + 1) = p ^ v * p ^ (w + e + 1) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ∣ ((2 * j + 1) * k.choose (2 * j + 1)) * B ^ (2 * j + 1) :=
          mul_dvd_mul hpv_dvd_choose hpwe_dvd_B
      _ = p ^ w * (u * (k.choose (2 * j + 1) * B ^ (2 * j + 1))) := by
          rw [← hu_eq]; ring
  have hcancel_pw : p ^ (e + v + 1) ∣ u * (k.choose (2 * j + 1) * B ^ (2 * j + 1)) :=
    Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos w) hmul_dvd
  have hcop : Nat.Coprime (p ^ (e + v + 1)) u :=
    (hp.coprime_iff_not_dvd.mpr hu_ndvd).pow_left (e + v + 1)
  exact hcop.dvd_of_dvd_mul_left hcancel_pw

private lemma zsqrtd_im_sum {ι : Type*} {d : ℤ} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma zsqrtd_pow_pure_re {d : ℤ} (A : ℤ) (m : ℕ) :
    (⟨A, 0⟩ : Zsqrtd d) ^ m = ⟨A ^ m, 0⟩ := by
  induction m with
  | zero => apply Zsqrtd.ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply Zsqrtd.ext <;> simp
    ring

private lemma zsqrtd_pow_pure_im_even {d : ℤ} (B : ℤ) (j : ℕ) :
    (⟨0, B⟩ : Zsqrtd d) ^ (2 * j) = ⟨(d * B ^ 2) ^ j, 0⟩ := by
  induction j with
  | zero => apply Zsqrtd.ext <;> simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, ih, pow_two, pow_succ]
    apply Zsqrtd.ext <;> simp
    ring

private lemma zsqrtd_pow_pure_im_odd {d : ℤ} (B : ℤ) (j : ℕ) :
    (⟨0, B⟩ : Zsqrtd d) ^ (2 * j + 1) = ⟨0, (d ^ j) * B ^ (2 * j + 1)⟩ := by
  rw [pow_succ, zsqrtd_pow_pure_im_even]
  apply Zsqrtd.ext <;> simp
  ring

private lemma zsqrtd_im_pow_dvd {d p : ℕ} (hp : p.Prime) (X Y k : ℕ)
    (hk : 1 ≤ k) (hY_ne : Y ≠ 0) (hpY : p ∣ Y) :
    (p ^ (padicValNat p Y + padicValNat p k + 1) : ℤ) ∣
      ((⟨(X : ℤ), (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ k).im -
        (k : ℤ) * (X : ℤ) ^ (k - 1) * (Y : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have he : 1 ≤ padicValNat p Y := one_le_padicValNat_of_dvd hY_ne hpY
  have hsplit : (⟨(X : ℤ), (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) = ⟨(X : ℤ), 0⟩ + ⟨0, (Y : ℤ)⟩ := by
    apply Zsqrtd.ext <;> simp
  rw [hsplit, add_pow, zsqrtd_im_sum]
  have hrng : ∀ m : ℕ, 1 ≤ m →
      ∑ i ∈ Finset.range (m + 1),
          ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ i * (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ (m - i) *
            (m.choose i : Zsqrtd (d : ℤ))).im =
        (m : ℤ) * (X : ℤ) ^ (m - 1) * (Y : ℤ) +
        ∑ i ∈ Finset.Icc 2 m,
          ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ (m - i) * (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ i *
            (m.choose i : Zsqrtd (d : ℤ))).im := by
    intro m hm
    have hflip :
        ∑ i ∈ Finset.range (m + 1),
            ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ i * (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ (m - i) *
              (m.choose i : Zsqrtd (d : ℤ))).im =
          ∑ i ∈ Finset.range (m + 1),
            ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ (m - i) * (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ i *
              (m.choose i : Zsqrtd (d : ℤ))).im := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self him, Nat.choose_symm him]
    rw [hflip]
    rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
    rw [show 1 + m' = m' + 1 by ring, Finset.sum_range_succ']
    have h0_im : ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ (m' + 1 - 0) * (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ 0 *
        ((m' + 1).choose 0 : Zsqrtd (d : ℤ))).im = 0 := by
      simp [zsqrtd_pow_pure_re]
    rw [h0_im, add_zero]
    cases m' with
    | zero =>
      simp
    | succ m'' =>
      rw [Finset.sum_range_succ']
      have h1_im : ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ (m'' + 1 + 1 - (0 + 1)) *
          (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ (0 + 1) *
          ((m'' + 1 + 1).choose (0 + 1) : Zsqrtd (d : ℤ))).im =
          ((m'' + 1 + 1 : ℕ) : ℤ) * (X : ℤ) ^ (m'' + 1) * (Y : ℤ) := by
        rw [Nat.add_sub_add_right, pow_one, Nat.choose_one_right, zsqrtd_pow_pure_re]
        simp [Zsqrtd.im_mul, Zsqrtd.re_mul, Zsqrtd.im_natCast, Zsqrtd.re_natCast]
        ring
      have hIcc : Finset.Icc 2 (m'' + 1 + 1) = (Finset.range (m'' + 1)).image (fun x => x + 2) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h2, hx⟩
          exact ⟨x - 2, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩
          omega
      have hsum_eq :
          ∑ x ∈ Finset.range (m'' + 1),
              ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ (m'' + 1 + 1 - (x + 1 + 1)) *
                (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ (x + 1 + 1) *
                ((m'' + 1 + 1).choose (x + 1 + 1) : Zsqrtd (d : ℤ))).im =
            ∑ i ∈ Finset.Icc 2 (m'' + 1 + 1),
              ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ (m'' + 1 + 1 - i) *
                (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ i *
                ((m'' + 1 + 1).choose i : Zsqrtd (d : ℤ))).im := by
        rw [hIcc, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
      rw [h1_im, hsum_eq, add_comm]
      simp only [Nat.add_sub_cancel]
  rw [hrng k hk, add_sub_cancel_left]
  refine Finset.dvd_sum fun i hi => ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, zsqrtd_pow_pure_im_even, zsqrtd_pow_pure_re, Zsqrtd.natCast_val]
    simp [Zsqrtd.im_mul, Zsqrtd.re_mul]
  · have hj : 1 ≤ j := by omega
    rw [zsqrtd_pow_pure_im_odd, zsqrtd_pow_pure_re, Zsqrtd.natCast_val]
    have him_eq :
        ((⟨(X : ℤ) ^ (k - (2 * j + 1)), 0⟩ : Zsqrtd (d : ℤ)) *
          ⟨0, (d : ℤ) ^ j * (Y : ℤ) ^ (2 * j + 1)⟩ *
          ⟨(k.choose (2 * j + 1) : ℤ), 0⟩).im =
          (X : ℤ) ^ (k - (2 * j + 1)) * (d : ℤ) ^ j *
            ((k.choose (2 * j + 1) * Y ^ (2 * j + 1) : ℕ) : ℤ) := by
      simp [Zsqrtd.im_mul, Zsqrtd.re_mul]
      ring
    rw [him_eq]
    have hdvd_nat := dvd_choose_mul_pow hp hk hj hY_ne he
    have hdvd_int : (p ^ (padicValNat p Y + padicValNat p k + 1) : ℤ) ∣
        ((k.choose (2 * j + 1) * Y ^ (2 * j + 1) : ℕ) : ℤ) := by
      exact_mod_cast hdvd_nat
    exact dvd_mul_of_dvd_right hdvd_int _

private lemma not_dvd_pellX_of_dvd_pellY {d p x y : ℕ} (hp : p.Prime)
    (heq : (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1) (hy : p ∣ y) : ¬ p ∣ x := by
  intro hx
  have hpx : (p : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr hx
  have hpy : (p : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr hy
  have hp1 : (p : ℤ) ∣ (1 : ℤ) := by
    rw [← heq]
    exact dvd_sub (dvd_pow hpx (by decide)) (dvd_mul_of_dvd_right (dvd_pow hpy (by decide)) (d : ℤ))
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)

private lemma pell_lte {p : ℕ} (hp : p.Prime) (d x₁ y₁ : ℕ)
    (hx₁ : 2 ≤ x₁) (hy₁ : 1 ≤ y₁) (h₁ : (x₁ : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2 = 1) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m → padicValNat p (pellSeq d x₁ y₁ m).2 ≤ C + padicValNat p m := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ m : ℕ, 0 < m ∧ p ∣ (pellSeq d x₁ y₁ m).2
  · let r := Nat.find hex
    have hr_spec := Nat.find_spec hex
    have hr_pos : 0 < r := hr_spec.1
    have hr_dvd : p ∣ (pellSeq d x₁ y₁ r).2 := hr_spec.2
    have hr_min : ∀ m : ℕ, m < r → ¬ (0 < m ∧ p ∣ (pellSeq d x₁ y₁ m).2) :=
      fun m hm => Nat.find_min hex hm
    have hdvd_mul : ∀ q : ℕ, p ∣ (pellSeq d x₁ y₁ (r * q)).2 := by
      intro q
      induction q with
      | zero => simp [pellSeq]
      | succ q ih =>
        rw [mul_add, mul_one, pellSeq_add_im]
        exact dvd_add (dvd_mul_of_dvd_right hr_dvd _) (dvd_mul_of_dvd_left ih _)
    have hsub : ∀ m : ℕ, p ∣ (pellSeq d x₁ y₁ m).2 → r ∣ m := by
      intro m hm
      by_contra hnd
      have hrem_pos : 0 < m % r := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
      have hrem_lt : m % r < r := Nat.mod_lt m hr_pos
      have hm_eq : m = r * (m / r) + m % r := (Nat.div_add_mod m r).symm
      rw [hm_eq, pellSeq_add_im] at hm
      have hterm1 : p ∣ (pellSeq d x₁ y₁ (r * (m / r))).2 * (pellSeq d x₁ y₁ (m % r)).1 :=
        dvd_mul_of_dvd_left (hdvd_mul (m / r)) _
      have hterm2 : p ∣ (pellSeq d x₁ y₁ (r * (m / r))).1 * (pellSeq d x₁ y₁ (m % r)).2 :=
        (Nat.dvd_add_right hterm1).mp (by rwa [add_comm] at hm)
      have hnx : ¬ p ∣ (pellSeq d x₁ y₁ (r * (m / r))).1 :=
        not_dvd_pellX_of_dvd_pellY hp (pellSeq_eq d x₁ y₁ h₁ (r * (m / r))) (hdvd_mul (m / r))
      have hrem_dvd : p ∣ (pellSeq d x₁ y₁ (m % r)).2 :=
        (hp.dvd_mul.mp hterm2).resolve_left hnx
      exact hr_min (m % r) hrem_lt ⟨hrem_pos, hrem_dvd⟩
    let Xr := (pellSeq d x₁ y₁ r).1
    let Yr := (pellSeq d x₁ y₁ r).2
    have hYr_pos : 0 < Yr := (pellSeq_pos_of_pos (by omega) hy₁ r hr_pos).2
    have hYr_ne : Yr ≠ 0 := Nat.pos_iff_ne_zero.mp hYr_pos
    have hnxr : ¬ p ∣ Xr := not_dvd_pellX_of_dvd_pellY hp (pellSeq_eq d x₁ y₁ h₁ r) hr_dvd
    refine ⟨padicValNat p Yr, fun m hm => ?_⟩
    by_cases hpm : p ∣ (pellSeq d x₁ y₁ m).2
    · rcases hsub m hpm with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        simp at hm
      have hvk_le : padicValNat p k ≤ padicValNat p (r * k) := by
        have hpk_dvd : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
        exact (padicValNat_dvd_iff_le (by omega)).mp (dvd_trans hpk_dvd (dvd_mul_left k r))
      suffices hle_k : padicValNat p (pellSeq d x₁ y₁ (r * k)).2 ≤ padicValNat p Yr + padicValNat p k by
        omega
      by_contra hgt
      push Not at hgt
      have hpow_dvd : p ^ (padicValNat p Yr + padicValNat p k + 1) ∣ (pellSeq d x₁ y₁ (r * k)).2 :=
        (padicValNat_dvd_iff_le (Nat.pos_iff_ne_zero.mp (pellSeq_pos_of_pos (by omega) hy₁ (r * k) hm).2)).mpr hgt
      have hmul_eq : ((pellSeq d x₁ y₁ (r * k)).2 : ℤ) =
          ((⟨(Xr : ℤ), (Yr : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ k).im := by
        rw [pellSeq_mul, ← pellSeq_zsqrtd]
      have hsub_dvd := zsqrtd_im_pow_dvd (d := d) hp Xr Yr k hk_pos hYr_ne hr_dvd
      have hpow_dvd_int : (p ^ (padicValNat p Yr + padicValNat p k + 1) : ℤ) ∣
          ((⟨(Xr : ℤ), (Yr : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ k).im := by
        rw [← hmul_eq]
        exact_mod_cast hpow_dvd
      have hlin_dvd_int : (p ^ (padicValNat p Yr + padicValNat p k + 1) : ℤ) ∣
          (k : ℤ) * (Xr : ℤ) ^ (k - 1) * (Yr : ℤ) := by
        simpa using dvd_sub hpow_dvd_int hsub_dvd
      have hlin_dvd : p ^ (padicValNat p Yr + padicValNat p k + 1) ∣ k * Xr ^ (k - 1) * Yr := by
        exact_mod_cast hlin_dvd_int
      have hcop : Nat.Coprime (p ^ (padicValNat p Yr + padicValNat p k + 1)) (Xr ^ (k - 1)) :=
        ((hp.coprime_iff_not_dvd.mpr hnxr).pow_right (k - 1)).pow_left _
      have hlin_dvd2 : p ^ (padicValNat p Yr + padicValNat p k + 1) ∣ k * Yr := by
        rw [mul_assoc, mul_comm (Xr ^ (k - 1)) Yr, ← mul_assoc] at hlin_dvd
        exact hcop.dvd_of_dvd_mul_right hlin_dvd
      have hval_le : padicValNat p Yr + padicValNat p k + 1 ≤ padicValNat p (k * Yr) :=
        (padicValNat_dvd_iff_le (Nat.mul_ne_zero hk_pos.ne' hYr_ne)).mp hlin_dvd2
      rw [padicValNat.mul hk_pos.ne' hYr_ne] at hval_le
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · refine ⟨0, fun m hm => ?_⟩
    have hnd : ¬ p ∣ (pellSeq d x₁ y₁ m).2 := fun hd => hex ⟨m, hm, hd⟩
    rw [padicValNat.eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _

private lemma two_pow_gt_two_mul_add_one : ∀ t : ℕ, 3 ≤ t → 2 * t + 1 < 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have hk3 : 3 ≤ k := by omega
      have hih := ih hk3
      rw [pow_succ']
      omega

private lemma pell_smooth_finite (d : ℕ) (hd_nsq : ¬ IsSquare d) (P : Finset ℕ) :
    {p : ℕ × ℕ | 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 1 ∧
      p.2.primeFactors ⊆ P}.Finite := by
  classical
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    push Not at hlt
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · exact hd_nsq ⟨0, rfl⟩
    · exact hd_nsq ⟨1, rfl⟩
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 1 ∧
    p.2.primeFactors ⊆ P}
  by_cases hex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1
  · let y₁ : ℕ := Nat.find hex
    have hy₁_spec : 0 < y₁ ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (d : ℤ) * (y₁ : ℤ) ^ 2 = 1 := Nat.find_spec hex
    have hy₁_pos : 0 < y₁ := hy₁_spec.1
    rcases hy₁_spec.2 with ⟨x₁, h₁⟩
    have hmin : ∀ x y : ℕ, 0 < y → (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 → y₁ ≤ y :=
      fun x y hy hxy => Nat.find_min' hex ⟨hy, x, hxy⟩
    have hx₁_ge2 : 2 ≤ x₁ := by
      have hd2 : (2 : ℤ) ≤ d := Int.ofNat_le.mpr hd_ge2
      have hy1 : (1 : ℤ) ≤ y₁ := Int.ofNat_le.mpr hy₁_pos
      have hx2 : (3 : ℤ) ≤ (x₁ : ℤ) ^ 2 := by nlinarith
      have hx_int : (2 : ℤ) ≤ x₁ := by nlinarith
      exact Int.ofNat_le.mp hx_int
    have hgen := pell_minimal_generates d x₁ y₁ hd_ge2 hy₁_pos h₁ hmin
    let Q := P.filter Nat.Prime
    have hC : ∀ p ∈ Q, ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m →
        padicValNat p (pellSeq d x₁ y₁ m).2 ≤ C + padicValNat p m := by
      intro p hpQ
      exact pell_lte (Finset.mem_filter.mp hpQ).2 d x₁ y₁ hx₁_ge2 hy₁_pos h₁
    choose C hC_spec using hC
    let C' : ℕ → ℕ := fun p => if hp : p ∈ Q then C p hp else 0
    let K : ℕ := ∏ p ∈ Q, p ^ C' p
    let M : ℕ := K + 3
    have hm_bound : ∀ m : ℕ, 1 ≤ m → (pellSeq d x₁ y₁ m).2.primeFactors ⊆ P → m ≤ 2 * M := by
      intro m hm hsub
      let Y := (pellSeq d x₁ y₁ m).2
      have hY_pos : 0 < Y := (pellSeq_pos_of_pos (by omega) hy₁_pos m hm).2
      have hY_ne : Y ≠ 0 := hY_pos.ne'
      have hY_sub_Q : Y.primeFactors ⊆ Q := fun p hpY =>
        Finset.mem_filter.mpr ⟨hsub hpY, Nat.prime_of_mem_primeFactors hpY⟩
      have hY_fact : Y = ∏ p ∈ Y.primeFactors, p ^ Y.factorization p :=
        (Nat.prod_factorization_pow_eq_self hY_ne).symm
      have hY_le_prod : Y ≤ ∏ p ∈ Y.primeFactors, (p ^ C' p * p ^ m.factorization p) := by
        nth_rw 1 [hY_fact]
        refine Finset.prod_le_prod' fun p hpY => ?_
        have hpQ : p ∈ Q := hY_sub_Q hpY
        have hp_prime : p.Prime := (Finset.mem_filter.mp hpQ).2
        have : Fact p.Prime := ⟨hp_prime⟩
        rw [← pow_add, Nat.factorization_def Y hp_prime, Nat.factorization_def m hp_prime]
        refine Nat.pow_le_pow_right hp_prime.pos ?_
        have hC_p := hC_spec p hpQ m hm
        dsimp only [C']
        rw [dif_pos hpQ]
        exact hC_p
      rw [Finset.prod_mul_distrib] at hY_le_prod
      have hprod1_le : ∏ p ∈ Y.primeFactors, p ^ C' p ≤ K := by
        refine Finset.prod_le_prod_of_subset_of_one_le' hY_sub_Q fun p hpQ _ => ?_
        exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hpQ).2.pos
      have hprod2_le : ∏ p ∈ Y.primeFactors, p ^ m.factorization p ≤ m := by
        have hdvd1 : ∏ p ∈ Y.primeFactors, p ^ m.factorization p ∣
            ∏ p ∈ Y.primeFactors ∪ m.primeFactors, p ^ m.factorization p := by
          refine Finset.prod_dvd_prod_of_subset Y.primeFactors (Y.primeFactors ∪ m.primeFactors) _
            Finset.subset_union_left
        have heq_m : ∏ p ∈ Y.primeFactors ∪ m.primeFactors, p ^ m.factorization p = m := by
          have hdisj : Y.primeFactors ∪ m.primeFactors = m.primeFactors ∪ (Y.primeFactors \ m.primeFactors) := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          rw [hdisj, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)]
          have hrest : ∏ p ∈ Y.primeFactors \ m.primeFactors, p ^ m.factorization p = 1 := by
            refine Finset.prod_eq_one fun p hp => ?_
            have hnot : p ∉ m.primeFactors := (Finset.mem_sdiff.mp hp).2
            rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot), pow_zero]
          rw [hrest, mul_one]
          simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
        rw [heq_m] at hdvd1
        exact Nat.le_of_dvd hm hdvd1
      have hY_le_Km : Y ≤ K * m :=
        le_trans hY_le_prod (Nat.mul_le_mul hprod1_le hprod2_le)
      have hgrowth : 2 ^ (m - 1) ≤ K * m := le_trans (pellSeq_growth hx₁_ge2 hy₁_pos m hm) hY_le_Km
      by_contra hgt
      push Not at hgt
      let t := m - 1 - M
      have ht3 : 3 ≤ t := by omega
      have hK_lt : K < 2 ^ M := lt_trans (by omega : K < M) Nat.lt_two_pow_self
      have hm_lt : m < 2 ^ t := lt_of_le_of_lt (by omega : m ≤ 2 * t + 1) (two_pow_gt_two_mul_add_one t ht3)
      have h1 : K * m < 2 ^ M * m := Nat.mul_lt_mul_of_pos_right hK_lt hm
      have h2 : 2 ^ M * m < 2 ^ M * 2 ^ t := Nat.mul_lt_mul_of_pos_left hm_lt (pow_pos (by decide) M)
      have hprod_lt : K * m < 2 ^ M * 2 ^ t := lt_trans h1 h2
      rw [← pow_add, show M + t = m - 1 by omega] at hprod_lt
      omega
    have hS_sub : S ⊆ (pellSeq d x₁ y₁) '' Set.Iic (2 * M) := by
      rintro ⟨x, y⟩ ⟨hy_pos, hxy, hsub⟩
      rcases hgen y x hxy with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp [pellSeq] at hm
        omega
      have hsub_Y : (pellSeq d x₁ y₁ m).2.primeFactors ⊆ P := by
        rw [hm]
        exact hsub
      exact ⟨m, hm_bound m hm_pos hsub_Y, hm⟩
    exact ((Set.finite_Iic (2 * M)).image (pellSeq d x₁ y₁)).subset hS_sub
  · have hS_empty : S = ∅ := by
      ext ⟨x, y⟩
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy_pos, hxy, _⟩
      exact hex ⟨y, hy_pos, x, hxy⟩
    change S.Finite
    rw [hS_empty]
    exact Set.finite_empty

private lemma not_isSquare_consec (n : ℕ) : ¬ IsSquare ((n + 1) * (n + 2)) := by
  rintro ⟨r, hr⟩
  rw [← sq] at hr
  by_cases hle : r ≤ n + 1
  · have : r ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  · have hge : n + 2 ≤ r := by omega
    have : (n + 2) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hge 2
    nlinarith

private lemma stormer_smooth_finite (S : Finset ℕ) :
    {n : ℕ | ((n + 1) * (n + 2)).primeFactors ⊆ S}.Finite := by
  let D_set : Finset ℕ := (S.powerset.image (fun A => ∏ p ∈ A, p)).filter (fun d => ¬ IsSquare d)
  let F : ℕ → Set ℕ := fun d =>
    (fun p : ℕ × ℕ => (p.1 - 3) / 2) ''
      {p : ℕ × ℕ | 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 1 ∧
        p.2.primeFactors ⊆ insert 2 S}
  have hF_fin : ∀ d ∈ D_set, (F d).Finite := fun d hd =>
    (pell_smooth_finite d (Finset.mem_filter.mp hd).2 (insert 2 S)).image _
  have hU_fin : (⋃ d ∈ (D_set : Set ℕ), F d).Finite :=
    D_set.finite_toSet.biUnion hF_fin
  refine hU_fin.subset ?_
  intro n hn
  let m := (n + 1) * (n + 2)
  have hm_ne : m ≠ 0 := by positivity
  let A : Finset ℕ := m.primeFactors.filter (fun p => m.factorization p % 2 = 1)
  let d : ℕ := ∏ p ∈ A, p
  let y : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hA_sub : A ⊆ S := (Finset.filter_subset _ _).trans hn
  have hm_eq : m = d * y ^ 2 := by
    have hpow_y : y ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * (m.factorization p / 2)) := by
      dsimp only [y]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, mul_comm]
    have hd_eq : d = ∏ p ∈ m.primeFactors, (if m.factorization p % 2 = 1 then p else 1) := by
      dsimp only [d, A]
      rw [Finset.prod_filter]
    rw [hd_eq, hpow_y, ← Finset.prod_mul_distrib]
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self hm_ne]
    refine Finset.prod_congr rfl fun p _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (m.factorization p) with h0 | h1
    · rw [if_neg (by omega), one_mul]
      congr 1
      omega
    · rw [if_pos h1]
      calc
        p ^ m.factorization p = p ^ (2 * (m.factorization p / 2) + 1) := by congr 1; omega
        _ = p * p ^ (2 * (m.factorization p / 2)) := by rw [pow_succ']
  have hy_pos : 0 < y := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd_nsq : ¬ IsSquare d := by
    rintro ⟨r, hr⟩
    rw [← sq] at hr
    have hm_sq : IsSquare m := ⟨r * y, by rw [hm_eq, hr]; ring⟩
    exact not_isSquare_consec n hm_sq
  have hd_mem : d ∈ D_set :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr hA_sub, rfl⟩, hd_nsq⟩
  have hpel_eq : ((2 * n + 3 : ℕ) : ℤ) ^ 2 - (d : ℤ) * ((2 * y : ℕ) : ℤ) ^ 2 = 1 := by
    have hm_int : ((n : ℤ) + 1) * ((n : ℤ) + 2) = (d : ℤ) * (y : ℤ) ^ 2 := by
      exact_mod_cast hm_eq
    push_cast
    linear_combination 4 * hm_int
  have hy_dvd : y ∣ m := by
    have hy_pos2 : y ∣ y ^ 2 := ⟨y, by ring⟩
    exact dvd_trans hy_pos2 ⟨d, by rw [hm_eq, mul_comm]⟩
  have hy_pf : y.primeFactors ⊆ S := (Nat.primeFactors_mono hy_dvd hm_ne).trans hn
  have h2y_pf : (2 * y).primeFactors ⊆ insert 2 S := by
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hy_pos.ne']
    intro q hq
    rcases Finset.mem_union.mp hq with hq2 | hqy
    · have : q = 2 := by simpa [Nat.prime_two.primeFactors] using hq2
      subst this
      exact Finset.mem_insert_self 2 S
    · exact Finset.mem_insert_of_mem (hy_pf hqy)
  simp only [Set.mem_iUnion, Finset.mem_coe, F, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨d, hd_mem, (2 * n + 3, 2 * y), ⟨by omega, hpel_eq, h2y_pf⟩, ?_⟩
  simp only
  omega

end StormerFiniteness

theorem OMA.solution : OMA.R_Erdos931_erdos_931_R1_H2_R1.H2 := by
  intro S k hk
  refine (stormer_smooth_finite S).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn ⊢
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 k := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj2
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_singleton.mp hj2]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hprod_eq : ∏ j ∈ ({1, 2} : Finset ℕ), (n + j) = (n + 1) * (n + 2) :=
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)
  have hdvd : (n + 1) * (n + 2) ∣ ∏ j ∈ Finset.Icc 1 k, (n + j) := by
    rw [← hprod_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun j => n + j) hsub
  have hne : ∏ j ∈ Finset.Icc 1 k, (n + j) ≠ 0 :=
    (Finset.prod_pos fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega).ne'
  rw [← hn]
  exact Nat.primeFactors_mono hdvd hne
