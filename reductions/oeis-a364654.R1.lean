import OMAStatements.S_oeis_a364654

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def phi7 (a b : ℤ) : ℤ :=
  a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 + a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6

private lemma pow_seven_add (a b : ℤ) :
    a ^ 7 + b ^ 7 = (a + b) * phi7 a b := by
  unfold phi7
  ring

private lemma phi7_symm (a b : ℤ) : phi7 a b = phi7 b a := by
  unfold phi7
  ring

private lemma phi7_neg (a b : ℤ) : phi7 (-a) (-b) = phi7 a b := by
  unfold phi7
  ring

private lemma phi7_pos_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < phi7 a b := by
  wlog hba : b ≤ a generalizing a b
  · rw [phi7_symm]
    exact this hb ha hne.symm (by omega)
  have hid : phi7 a b = a ^ 5 * (a - b) + a ^ 3 * b ^ 2 * (a - b) + a * b ^ 4 * (a - b) + b ^ 6 := by
    unfold phi7
    ring
  rw [hid]
  have hsub : 0 ≤ a - b := by omega
  have ha_pos : 0 < a := by
    rcases hne with ha0 | hb0 <;> omega
  by_cases hab : a = b
  · subst hab
    have : 0 < a ^ 6 := by positivity
    simpa using this
  · have hdiff_pos : 0 < a - b := by omega
    have h1 : 0 < a ^ 5 * (a - b) := mul_pos (by positivity) hdiff_pos
    have h2 : 0 ≤ a ^ 3 * b ^ 2 * (a - b) := by positivity
    have h3 : 0 ≤ a * b ^ 4 * (a - b) := by positivity
    have h4 : 0 ≤ b ^ 6 := by positivity
    linarith

private lemma phi7_pos {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) : 0 < phi7 a b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact phi7_pos_of_nonneg ha hb hne
    · unfold phi7
      have hb' : 0 < -b := by omega
      have h1 : 0 ≤ a ^ 6 := by positivity
      have h2 : 0 ≤ a ^ 5 * (-b) := by positivity
      have h3 : 0 ≤ a ^ 4 * b ^ 2 := by positivity
      have h4 : 0 ≤ a ^ 3 * (-b) ^ 3 := by positivity
      have h5 : 0 ≤ a ^ 2 * b ^ 4 := by positivity
      have h6 : 0 ≤ a * (-b) ^ 5 := by positivity
      have h7 : 0 < (-b) ^ 6 := by positivity
      have heq : a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 + a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6 =
          a ^ 6 + a ^ 5 * (-b) + a ^ 4 * b ^ 2 + a ^ 3 * (-b) ^ 3 + a ^ 2 * b ^ 4 + a * (-b) ^ 5 + (-b) ^ 6 := by
        ring
      linarith
  · by_cases hb : 0 ≤ b
    · rw [phi7_symm]
      unfold phi7
      have ha' : 0 < -a := by omega
      have h1 : 0 ≤ b ^ 6 := by positivity
      have h2 : 0 ≤ b ^ 5 * (-a) := by positivity
      have h3 : 0 ≤ b ^ 4 * a ^ 2 := by positivity
      have h4 : 0 ≤ b ^ 3 * (-a) ^ 3 := by positivity
      have h5 : 0 ≤ b ^ 2 * a ^ 4 := by positivity
      have h6 : 0 ≤ b * (-a) ^ 5 := by positivity
      have h7 : 0 < (-a) ^ 6 := by positivity
      have heq : b ^ 6 - b ^ 5 * a + b ^ 4 * a ^ 2 - b ^ 3 * a ^ 3 + b ^ 2 * a ^ 4 - b * a ^ 5 + a ^ 6 =
          b ^ 6 + b ^ 5 * (-a) + b ^ 4 * a ^ 2 + b ^ 3 * (-a) ^ 3 + b ^ 2 * a ^ 4 + b * (-a) ^ 5 + (-a) ^ 6 := by
        ring
      linarith
    · rw [← phi7_neg]
      exact phi7_pos_of_nonneg (by omega) (by omega) (Or.inl (by omega))

private lemma pow_seven_add_pos_iff (a b : ℤ) :
    0 < a ^ 7 + b ^ 7 ↔ 0 < a + b := by
  by_cases hab0 : a = 0 ∧ b = 0
  · rcases hab0 with ⟨rfl, rfl⟩
    norm_num
  · have hne : a ≠ 0 ∨ b ≠ 0 := by omega
    have hp : 0 < phi7 a b := phi7_pos hne
    rw [pow_seven_add]
    constructor
    · intro h
      nlinarith
    · intro h
      exact mul_pos h hp

private lemma three_dvd_pow_seven_sub (z : ℤ) : (3 : ℤ) ∣ z ^ 7 - z := by
  have hmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hmod with h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, z = 3 * q := ⟨z / 3, by omega⟩
    exact ⟨q * (729 * q ^ 6 - 1), by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, z = 3 * q + 1 := ⟨z / 3, by omega⟩
    exact ⟨q * (729 * q ^ 6 + 1701 * q ^ 5 + 1701 * q ^ 4 + 945 * q ^ 3 + 315 * q ^ 2 + 63 * q + 6), by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, z = 3 * q + 2 := ⟨z / 3, by omega⟩
    exact ⟨729 * q ^ 7 + 3402 * q ^ 6 + 6804 * q ^ 5 + 7560 * q ^ 4 + 5040 * q ^ 3 + 2016 * q ^ 2 + 447 * q + 42, by ring⟩

private lemma three_dvd_add_of_three_dvd_pow_seven_add {a b : ℤ}
    (h : (3 : ℤ) ∣ a ^ 7 + b ^ 7) : (3 : ℤ) ∣ a + b := by
  have ha := three_dvd_pow_seven_sub a
  have hb := three_dvd_pow_seven_sub b
  have hsub : (3 : ℤ) ∣ (a ^ 7 + b ^ 7) - ((a ^ 7 - a) + (b ^ 7 - b)) :=
    dvd_sub h (dvd_add ha hb)
  have heq : (a ^ 7 + b ^ 7) - ((a ^ 7 - a) + (b ^ 7 - b)) = a + b := by ring
  rwa [heq] at hsub

private lemma not_three_dvd_phi7_of_dvd_add {a b : ℤ}
    (hadd : (3 : ℤ) ∣ a + b) (ha : ¬ (3 : ℤ) ∣ a) :
    ¬ (3 : ℤ) ∣ phi7 a b := by
  rcases hadd with ⟨k, hk⟩
  have hb : b = 3 * k - a := by linarith
  have hid : phi7 a b = 7 * a ^ 6 + 3 * (-21 * a ^ 5 * k + 105 * a ^ 4 * k ^ 2 -
      315 * a ^ 3 * k ^ 3 + 567 * a ^ 2 * k ^ 4 - 567 * a * k ^ 5 + 243 * k ^ 6) := by
    rw [hb]
    unfold phi7
    ring
  intro h3phi
  rw [hid] at h3phi
  have h3_7a6 : (3 : ℤ) ∣ 7 * a ^ 6 :=
    (dvd_add_left (dvd_mul_right 3 _)).mp h3phi
  have h3_a6 : (3 : ℤ) ∣ a ^ 6 := by
    have h7 : (7 : ℤ) * a ^ 6 = 3 * (2 * a ^ 6) + a ^ 6 := by ring
    rw [h7] at h3_7a6
    exact (dvd_add_right (dvd_mul_right 3 _)).mp h3_7a6
  exact ha (Int.prime_three.dvd_of_dvd_pow h3_a6)

private lemma main_iff_rat_injective :
    (type_of% @OMA.S_oeis_a364654.main) ↔
      Function.Injective (fun pq : ℚ × ℚ => pq.1 ^ 7 + 3 * pq.2 ^ 7) := by
  have hmono : StrictMono (fun q : ℚ => q ^ 7) := Odd.strictMono_pow (by decide : Odd 7)
  constructor
  · intro hmain
    rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ heq
    dsimp only at heq
    by_cases hr : r₁ = r₂
    · subst hr
      have hq7 : q₁ ^ 7 = q₂ ^ 7 := by linarith
      exact Prod.ext (hmono.injective hq7) rfl
    · exfalso
      wlog hlt : r₂ < r₁ generalizing q₁ r₁ q₂ r₂
      · exact this q₂ r₂ q₁ r₁ heq.symm (Ne.symm hr) (lt_of_le_of_ne (le_of_not_gt hlt) hr)
      let D : ℕ := q₁.den * r₁.den * q₂.den * r₂.den
      have hD_pos : 0 < D := by
        dsimp [D]
        positivity
      let x₁ : ℤ := q₁.num * (r₁.den * q₂.den * r₂.den : ℕ)
      let y₁ : ℤ := r₁.num * (q₁.den * q₂.den * r₂.den : ℕ)
      let x₂ : ℤ := q₂.num * (q₁.den * r₁.den * r₂.den : ℕ)
      let y₂ : ℤ := r₂.num * (q₁.den * r₁.den * q₂.den : ℕ)
      have hq₁_eq : (D : ℚ) * q₁ = (x₁ : ℚ) := by
        dsimp [D, x₁]
        push_cast
        have h := Rat.mul_den_eq_num q₁
        calc
          (q₁.den : ℚ) * (r₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ) * q₁
              = (q₁ * (q₁.den : ℚ)) * ((r₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ)) := by ring
          _ = (q₁.num : ℚ) * ((r₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ)) := by rw [h]
      have hr₁_eq : (D : ℚ) * r₁ = (y₁ : ℚ) := by
        dsimp [D, y₁]
        push_cast
        have h := Rat.mul_den_eq_num r₁
        calc
          (q₁.den : ℚ) * (r₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ) * r₁
              = (r₁ * (r₁.den : ℚ)) * ((q₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ)) := by ring
          _ = (r₁.num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ)) := by rw [h]
      have hq₂_eq : (D : ℚ) * q₂ = (x₂ : ℚ) := by
        dsimp [D, x₂]
        push_cast
        have h := Rat.mul_den_eq_num q₂
        calc
          (q₁.den : ℚ) * (r₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ) * q₂
              = (q₂ * (q₂.den : ℚ)) * ((q₁.den : ℚ) * (r₁.den : ℚ) * (r₂.den : ℚ)) := by ring
          _ = (q₂.num : ℚ) * ((q₁.den : ℚ) * (r₁.den : ℚ) * (r₂.den : ℚ)) := by rw [h]
      have hr₂_eq : (D : ℚ) * r₂ = (y₂ : ℚ) := by
        dsimp [D, y₂]
        push_cast
        have h := Rat.mul_den_eq_num r₂
        calc
          (q₁.den : ℚ) * (r₁.den : ℚ) * (q₂.den : ℚ) * (r₂.den : ℚ) * r₂
              = (r₂ * (r₂.den : ℚ)) * ((q₁.den : ℚ) * (r₁.den : ℚ) * (q₂.den : ℚ)) := by ring
          _ = (r₂.num : ℚ) * ((q₁.den : ℚ) * (r₁.den : ℚ) * (q₂.den : ℚ)) := by rw [h]
      have hy_lt : y₂ < y₁ := by
        have hDq : (y₂ : ℚ) < (y₁ : ℚ) := by
          rw [← hr₂_eq, ← hr₁_eq]
          exact mul_lt_mul_of_pos_left hlt (by positivity)
        exact_mod_cast hDq
      have hz_eq : x₂ ^ 7 + (-x₁) ^ 7 = 3 * (y₁ ^ 7 + (-y₂) ^ 7) := by
        have hq : ((x₂ ^ 7 + (-x₁) ^ 7 : ℤ) : ℚ) = ((3 * (y₁ ^ 7 + (-y₂) ^ 7) : ℤ) : ℚ) := by
          push_cast
          rw [← hq₂_eq, ← hq₁_eq, ← hr₁_eq, ← hr₂_eq]
          have hmul := congrArg (fun v : ℚ => (D : ℚ) ^ 7 * v) heq
          linear_combination -hmul
        exact_mod_cast hq
      have ht_pos_z : 0 < y₁ ^ 7 + (-y₂) ^ 7 :=
        (pow_seven_add_pos_iff y₁ (-y₂)).mpr (by omega)
      have hs_pos_z : 0 < x₂ ^ 7 + (-x₁) ^ 7 := by omega
      let t : ℕ := (y₁ ^ 7 + (-y₂) ^ 7).toNat
      let s : ℕ := (x₂ ^ 7 + (-x₁) ^ 7).toNat
      have ht_z : (t : ℤ) = y₁ ^ 7 + (-y₂) ^ 7 := Int.toNat_of_nonneg ht_pos_z.le
      have hs_z : (s : ℤ) = x₂ ^ 7 + (-x₁) ^ 7 := Int.toNat_of_nonneg hs_pos_z.le
      have hs_eq : s = 3 * t := by omega
      exact hmain s t ⟨x₂, -x₁, hs_z⟩ ⟨y₁, -y₂, ht_z⟩ (by omega) hs_eq
  · intro hinj s t ⟨x, y, hs⟩ ⟨u, v, ht⟩ ht_pos hst
    have huv_pos : 0 < u ^ 7 + v ^ 7 := by omega
    have huv_sum : 0 < u + v := (pow_seven_add_pos_iff u v).mp huv_pos
    have heq_z : x ^ 7 + 3 * (-u) ^ 7 = (-y) ^ 7 + 3 * v ^ 7 := by
      have h1 : (-u) ^ 7 = -(u ^ 7) := by ring
      have h2 : (-y) ^ 7 = -(y ^ 7) := by ring
      have hst_z : (s : ℤ) = 3 * (t : ℤ) := by exact_mod_cast hst
      linarith
    have heq_q : (x : ℚ) ^ 7 + 3 * (-u : ℚ) ^ 7 = (-y : ℚ) ^ 7 + 3 * (v : ℚ) ^ 7 := by
      exact_mod_cast heq_z
    have hpair := hinj (a₁ := ((x : ℚ), (-u : ℚ))) (a₂ := ((-y : ℚ), (v : ℚ))) heq_q
    have huv_eq : (-u : ℚ) = (v : ℚ) := congrArg Prod.snd hpair
    have huv_z : -u = v := by exact_mod_cast huv_eq
    omega

private lemma exists_primitive_of_counterexample {s t : ℕ}
    (hs : OMA.S_oeis_a364654.IsTerm s) (ht : OMA.S_oeis_a364654.IsTerm t)
    (ht_pos : 0 < t) (hst : s = 3 * t) :
    ∃ x y u v : ℤ,
      Nat.gcd (Nat.gcd x.natAbs y.natAbs) (Nat.gcd u.natAbs v.natAbs) = 1 ∧
      0 < u + v ∧
      x ^ 7 + y ^ 7 = 3 * (u ^ 7 + v ^ 7) := by
  rcases hs with ⟨x₀, y₀, hs₀⟩
  rcases ht with ⟨u₀, v₀, ht₀⟩
  have hEq₀ : x₀ ^ 7 + y₀ ^ 7 = 3 * (u₀ ^ 7 + v₀ ^ 7) := by omega
  have huv₀_pos : 0 < u₀ ^ 7 + v₀ ^ 7 := by omega
  let g : ℕ := Nat.gcd (Nat.gcd x₀.natAbs y₀.natAbs) (Nat.gcd u₀.natAbs v₀.natAbs)
  have hg_pos : 0 < g := by
    by_contra hg0
    have hgz : g = 0 := by omega
    have hguv : Nat.gcd u₀.natAbs v₀.natAbs = 0 :=
      Nat.eq_zero_of_gcd_eq_zero_right hgz
    have hu0 : u₀.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hguv
    have hv0 : v₀.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hguv
    have hu0' : u₀ = 0 := Int.natAbs_eq_zero.mp hu0
    have hv0' : v₀ = 0 := Int.natAbs_eq_zero.mp hv0
    subst hu0'; subst hv0'
    omega
  have hgx : (g : ℤ) ∣ x₀ := Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hgy : (g : ℤ) ∣ y₀ := Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hgu : (g : ℤ) ∣ u₀ := Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgv : (g : ℤ) ∣ v₀ := Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  rcases hgx with ⟨x, hx⟩
  rcases hgy with ⟨y, hy⟩
  rcases hgu with ⟨u, hu⟩
  rcases hgv with ⟨v, hv⟩
  refine ⟨x, y, u, v, ?_, ?_, ?_⟩
  · let d : ℕ := Nat.gcd (Nat.gcd x.natAbs y.natAbs) (Nat.gcd u.natAbs v.natAbs)
    have hd_dvd_xy : g * d ∣ Nat.gcd x₀.natAbs y₀.natAbs := by
      refine Nat.dvd_gcd ?_ ?_
      · rw [hx, Int.natAbs_mul, Int.natAbs_natCast]
        exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      · rw [hy, Int.natAbs_mul, Int.natAbs_natCast]
        exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hd_dvd_uv : g * d ∣ Nat.gcd u₀.natAbs v₀.natAbs := by
      refine Nat.dvd_gcd ?_ ?_
      · rw [hu, Int.natAbs_mul, Int.natAbs_natCast]
        exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      · rw [hv, Int.natAbs_mul, Int.natAbs_natCast]
        exact mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hgd_dvd_g : g * d ∣ g := Nat.dvd_gcd hd_dvd_xy hd_dvd_uv
    have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgd_dvd_g
    have hd_pos : 0 < d := by
      by_contra hd0
      have hdz : d = 0 := by omega
      rw [hdz, mul_zero] at hgd_dvd_g
      exact Nat.pos_iff_ne_zero.mp hg_pos (zero_dvd_iff.mp hgd_dvd_g)
    nlinarith
  · rw [← pow_seven_add_pos_iff]
    rw [hu, hv] at huv₀_pos
    have hmul : (g : ℤ) ^ 7 * (u ^ 7 + v ^ 7) = (g * u) ^ 7 + (g * v) ^ 7 := by ring
    rw [← hmul] at huv₀_pos
    have hg7 : (0 : ℤ) < (g : ℤ) ^ 7 := by positivity
    nlinarith
  · rw [hx, hy, hu, hv] at hEq₀
    have hmul : (g : ℤ) ^ 7 * (x ^ 7 + y ^ 7 - 3 * (u ^ 7 + v ^ 7)) = 0 := by
      linear_combination hEq₀
    have hg7_ne : (g : ℤ) ^ 7 ≠ 0 := by positivity
    rcases mul_eq_zero.mp hmul with h | h
    · exact False.elim (hg7_ne h)
    · linarith

private lemma main_from_hyps
    (h1 : ∀ x₁ y₁ u v : ℤ, 0 < u + v → (729 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ u →
      729 * (x₁ ^ 7 + y₁ ^ 7) ≠ u ^ 7 + v ^ 7)
    (h2 : ∀ x y u v : ℤ, 0 < x + y → 0 < u + v → (3 : ℤ) ∣ x + y → ¬ (3 : ℤ) ∣ x →
      x ^ 7 + y ^ 7 ≠ 3 * (u ^ 7 + v ^ 7)) :
    type_of% @OMA.S_oeis_a364654.main := by
  intro s t hs ht ht_pos hst
  obtain ⟨x, y, u, v, hgcd, huv_pos, hEq⟩ :=
    exists_primitive_of_counterexample hs ht ht_pos hst
  have h3_xy : (3 : ℤ) ∣ x + y :=
    three_dvd_add_of_three_dvd_pow_seven_add ⟨u ^ 7 + v ^ 7, hEq⟩
  by_cases h3x : (3 : ℤ) ∣ x
  · have h3y : (3 : ℤ) ∣ y := by
      have hy : y = (x + y) - x := by ring
      rw [hy]
      exact dvd_sub h3_xy h3x
    rcases h3x with ⟨x₁, rfl⟩
    rcases h3y with ⟨y₁, rfl⟩
    have h729_eq : 729 * (x₁ ^ 7 + y₁ ^ 7) = u ^ 7 + v ^ 7 := by
      have : 3 * (729 * (x₁ ^ 7 + y₁ ^ 7) - (u ^ 7 + v ^ 7)) = 0 := by
        linear_combination hEq
      omega
    have h729_dvd : (729 : ℤ) ∣ u ^ 7 + v ^ 7 := ⟨x₁ ^ 7 + y₁ ^ 7, h729_eq.symm⟩
    have h3_uv : (3 : ℤ) ∣ u + v :=
      three_dvd_add_of_three_dvd_pow_seven_add (dvd_trans ⟨243, by norm_num⟩ h729_dvd)
    have hnot3u : ¬ (3 : ℤ) ∣ u := by
      intro h3u
      have h3v : (3 : ℤ) ∣ v := by
        have hv : v = (u + v) - u := by ring
        rw [hv]
        exact dvd_sub h3_uv h3u
      have h3_xy_nat : 3 ∣ Nat.gcd (3 * x₁).natAbs (3 * y₁).natAbs := by
        refine Nat.dvd_gcd ?_ ?_
        · rw [Int.natAbs_mul]; exact dvd_mul_right 3 _
        · rw [Int.natAbs_mul]; exact dvd_mul_right 3 _
      have h3_uv_nat : 3 ∣ Nat.gcd u.natAbs v.natAbs :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp h3u) (Int.ofNat_dvd_left.mp h3v)
      have h3_gcd : 3 ∣ 1 := hgcd ▸ Nat.dvd_gcd h3_xy_nat h3_uv_nat
      omega
    have hnot3_phi : ¬ (3 : ℤ) ∣ phi7 u v := not_three_dvd_phi7_of_dvd_add h3_uv hnot3u
    have hcop_nat : Nat.Coprime 729 (phi7 u v).natAbs := by
      have h729 : (729 : ℕ) = 3 ^ 6 := by norm_num
      rw [h729]
      refine (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr
        (fun h3 => hnot3_phi (Int.ofNat_dvd_left.mpr h3)) |>.pow_left 6
    have h729_nat : 729 ∣ (u + v).natAbs * (phi7 u v).natAbs := by
      rw [← Int.natAbs_mul, ← pow_seven_add]
      exact Int.ofNat_dvd_left.mp h729_dvd
    have h729_uv_nat : 729 ∣ (u + v).natAbs := hcop_nat.dvd_of_dvd_mul_right h729_nat
    have h729_uv : (729 : ℤ) ∣ u + v := Int.ofNat_dvd_left.mpr h729_uv_nat
    exact h1 x₁ y₁ u v huv_pos h729_uv hnot3u h729_eq
  · have huv7_pos : 0 < u ^ 7 + v ^ 7 := (pow_seven_add_pos_iff u v).mpr huv_pos
    have hxy7_pos : 0 < x ^ 7 + y ^ 7 := by omega
    have hxy_pos : 0 < x + y := (pow_seven_add_pos_iff x y).mp hxy7_pos
    exact h2 x y u v hxy_pos huv_pos h3_xy h3x hEq

namespace OMA.R_oeis_a364654_R1

/-- Non-existence of primitive solutions on the 3-adic ramified disk: 729 (x₁^7 + y₁^7) ≠ u^7 + v^7 for 729 ∣ u + v > 0 with 3 ∤ u. -/
def H1 : Prop :=
  ∀ x₁ y₁ u v : ℤ, 0 < u + v → (729 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ u →
    729 * (x₁ ^ 7 + y₁ ^ 7) ≠ u ^ 7 + v ^ 7

/-- Non-existence of primitive solutions on the 3-adic unramified disk: x^7 + y^7 ≠ 3 (u^7 + v^7) for 3 ∣ x + y > 0, u + v > 0 with 3 ∤ x. -/
def H2 : Prop :=
  ∀ x y u v : ℤ, 0 < x + y → 0 < u + v → (3 : ℤ) ∣ x + y → ¬ (3 : ℤ) ∣ x →
    x ^ 7 + y ^ 7 ≠ 3 * (u ^ 7 + v ^ 7)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364654.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a364654.main) :
    H1 ∧ H2 := by
  have _hrat := @main_iff_rat_injective
  refine ⟨?_, ?_⟩
  · intro x₁ y₁ u v huv_pos _ _ hEq
    have ht_pos_z : 0 < u ^ 7 + v ^ 7 := (pow_seven_add_pos_iff u v).mpr huv_pos
    have hs_eq_z : (3 * x₁) ^ 7 + (3 * y₁) ^ 7 = 3 * (u ^ 7 + v ^ 7) := by
      linear_combination 3 * hEq
    have hs_pos_z : 0 < (3 * x₁) ^ 7 + (3 * y₁) ^ 7 := by omega
    let t : ℕ := (u ^ 7 + v ^ 7).toNat
    let s : ℕ := ((3 * x₁) ^ 7 + (3 * y₁) ^ 7).toNat
    exact hmain s t ⟨3 * x₁, 3 * y₁, Int.toNat_of_nonneg hs_pos_z.le⟩
      ⟨u, v, Int.toNat_of_nonneg ht_pos_z.le⟩ (by omega) (by omega)
  · intro x y u v hxy_pos huv_pos _ _ hEq
    have ht_pos_z : 0 < u ^ 7 + v ^ 7 := (pow_seven_add_pos_iff u v).mpr huv_pos
    have hs_pos_z : 0 < x ^ 7 + y ^ 7 := (pow_seven_add_pos_iff x y).mpr hxy_pos
    let t : ℕ := (u ^ 7 + v ^ 7).toNat
    let s : ℕ := (x ^ 7 + y ^ 7).toNat
    exact hmain s t ⟨x, y, Int.toNat_of_nonneg hs_pos_z.le⟩
      ⟨u, v, Int.toNat_of_nonneg ht_pos_z.le⟩ (by omega) (by omega)

end OMA.R_oeis_a364654_R1
