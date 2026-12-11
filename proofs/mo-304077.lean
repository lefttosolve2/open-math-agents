import OMAStatements.S_mo_304077

namespace OMA.P_mo_304077

open OMA.S_mo_304077

/-! ### Section 1: Arithmetic helpers, Bézout identity, and Lifting the Exponent -/

private def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + m

private lemma two_mul_tri (m : ℕ) : 2 * tri m + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tri]
    ring_nf at ih ⊢
    omega

private lemma geomSum_add (q m k : ℕ) :
    geomSum q (m + k) = geomSum q m + q ^ m * geomSum q k := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    rw [← Nat.add_assoc, geomSum, geomSum, ih, pow_add]
    ring

private lemma geomSum_mul (q a b : ℕ) :
    geomSum q (a * b) = geomSum q a * geomSum (q ^ a) b := by
  induction b with
  | zero => simp [geomSum]
  | succ b ih =>
    rw [Nat.mul_succ, geomSum_add, ih, geomSum, pow_mul]
    ring

private lemma geomSum_mul_step (d m : ℕ) :
    d * geomSum (1 + d) m + 1 = (1 + d) ^ m := by
  induction m with
  | zero => simp [geomSum]
  | succ m ih =>
    rw [geomSum, pow_succ]
    calc
      d * (geomSum (1 + d) m + (1 + d) ^ m) + 1
          = (d * geomSum (1 + d) m + 1) + d * (1 + d) ^ m := by ring
      _ = (1 + d) ^ m + d * (1 + d) ^ m := by rw [ih]
      _ = (1 + d) ^ m * (1 + d) := by ring

private lemma pow_one_add_expand (d j : ℕ) :
    ∃ c : ℕ, (1 + d) ^ j = 1 + j * d + d ^ 2 * c := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨j + c + c * d, ?_⟩
    rw [pow_succ, hc]
    ring

private lemma geomSum_one_add_expand (d m : ℕ) :
    ∃ c : ℕ, geomSum (1 + d) m = m + tri m * d + d ^ 2 * c := by
  induction m with
  | zero => exact ⟨0, by simp [geomSum, tri]⟩
  | succ m ih =>
    rcases ih with ⟨c₁, hc₁⟩
    rcases pow_one_add_expand d m with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [geomSum, tri, hc₁, hc₂]
    ring

private lemma prime_dvd_tri_of_ne_two {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hne : ℓ ≠ 2) :
    ℓ ∣ tri ℓ := by
  have h2 : ¬ (2 ∣ ℓ) := by
    intro hd
    rcases hℓ.eq_one_or_self_of_dvd 2 hd with h1 | h2
    · omega
    · exact hne h2.symm
  have hodd : ℓ % 2 = 1 := by
    have : ℓ % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  refine ⟨ℓ / 2, ?_⟩
  have htri := two_mul_tri ℓ
  have hdiv : ℓ = 2 * (ℓ / 2) + 1 := by omega
  have hmul : 2 * tri ℓ + ℓ = 2 * (ℓ * (ℓ / 2)) + ℓ := by
    calc
      2 * tri ℓ + ℓ = ℓ * ℓ := htri
      _ = ℓ * (2 * (ℓ / 2) + 1) := by conv_lhs => rhs; rw [hdiv]
      _ = 2 * (ℓ * (ℓ / 2)) + ℓ := by ring
  omega

private lemma geomSum_prime_step {ℓ e v : ℕ} (hℓ : Nat.Prime ℓ)
    (he1 : 1 ≤ e) (he2 : ℓ = 2 → 2 ≤ e) :
    ∃ k : ℕ, geomSum (1 + v * ℓ ^ e) ℓ = ℓ * (1 + ℓ * k) := by
  rcases geomSum_one_add_expand (v * ℓ ^ e) ℓ with ⟨c, hc⟩
  have hsq : ℓ ^ 2 ∣ (v * ℓ ^ e) ^ 2 * c := by
    have h1 : ℓ ∣ ℓ ^ e := dvd_pow_self ℓ (by omega)
    rcases h1 with ⟨r, hr⟩
    refine ⟨v ^ 2 * r ^ 2 * c, ?_⟩
    rw [hr]
    ring
  have hmid : ℓ ^ 2 ∣ tri ℓ * (v * ℓ ^ e) := by
    by_cases h2 : ℓ = 2
    · subst h2
      have hge : 2 ≤ e := he2 rfl
      have hpow : 2 ^ 2 ∣ 2 ^ e := Nat.pow_dvd_pow 2 hge
      rcases hpow with ⟨r, hr⟩
      refine ⟨tri 2 * v * r, ?_⟩
      rw [hr]
      ring
    · rcases prime_dvd_tri_of_ne_two hℓ h2 with ⟨a, ha⟩
      rcases dvd_pow_self ℓ (by omega : e ≠ 0) with ⟨r, hr⟩
      refine ⟨a * v * r, ?_⟩
      rw [ha, hr]
      ring
  rcases hmid with ⟨k₁, hk₁⟩
  rcases hsq with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  rw [hc, hk₁, hk₂]
  ring

private lemma pow_prime_step {ℓ e v : ℕ} (hℓ : Nat.Prime ℓ)
    (he1 : 1 ≤ e) (he2 : ℓ = 2 → 2 ≤ e) :
    ∃ k : ℕ, geomSum (1 + v * ℓ ^ e) ℓ = ℓ * (1 + ℓ * k) ∧
      (1 + v * ℓ ^ e) ^ ℓ = 1 + (v * (1 + ℓ * k)) * ℓ ^ (e + 1) := by
  rcases geomSum_prime_step hℓ he1 he2 with ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  have hstep := geomSum_mul_step (v * ℓ ^ e) ℓ
  rw [hk] at hstep
  rw [← hstep, pow_succ]
  ring

private lemma not_dvd_one_add_mul {ℓ k : ℕ} (hℓ : Nat.Prime ℓ) : ¬ (ℓ ∣ 1 + ℓ * k) := by
  intro hd
  rcases hd with ⟨r, hr⟩
  have hgt : 2 ≤ ℓ := hℓ.two_le
  have hge : k ≤ r := by
    by_cases hle : k ≤ r
    · exact hle
    · have hlt' : r + 1 ≤ k := by omega
      have hmul : ℓ * (r + 1) ≤ ℓ * k := Nat.mul_le_mul_left ℓ hlt'
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  have hdiv : ℓ ∣ 1 := ⟨r - k, by
    rw [Nat.mul_sub_left_distrib]
    omega⟩
  have := Nat.le_of_dvd Nat.one_pos hdiv
  omega

private lemma geomSum_prime_pow_lte (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (n : ℕ) :
    ∀ (e u : ℕ), 1 ≤ e → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
      ∃ r : ℕ, geomSum (1 + u * ℓ ^ e) (ℓ ^ n) = ℓ ^ n * (1 + ℓ * r) := by
  induction n with
  | zero =>
    intro e u _ _ _
    exact ⟨0, by simp [geomSum]⟩
  | succ n ih =>
    intro e u he1 he2 hu
    rcases pow_prime_step (v := u) hℓ he1 he2 with ⟨k₁, hk₁, hpow⟩
    have hu' : ¬ (ℓ ∣ u * (1 + ℓ * k₁)) := by
      intro hd
      rcases hℓ.dvd_mul.mp hd with h1 | h2
      · exact hu h1
      · exact not_dvd_one_add_mul hℓ h2
    rcases ih (e + 1) (u * (1 + ℓ * k₁)) (by omega) (fun h2 => by have := he2 h2; omega) hu'
      with ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂ + ℓ * k₁ * k₂, ?_⟩
    have hmul : ℓ ^ (n + 1) = ℓ * ℓ ^ n := by rw [pow_succ']
    rw [hmul, geomSum_mul, hk₁, hpow, hk₂]
    ring

private lemma coprime_one_add_mul (ℓ r : ℕ) : Nat.Coprime (1 + ℓ * r) ℓ := by
  rw [Nat.Coprime]
  have hd : Nat.gcd (1 + ℓ * r) ℓ ∣ 1 := by
    have h1 : Nat.gcd (1 + ℓ * r) ℓ ∣ 1 + ℓ * r := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (1 + ℓ * r) ℓ ∣ ℓ * r :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) r
    rcases h1 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
    omega
  exact Nat.eq_one_of_dvd_one hd

private lemma bezout_int (a : ℕ) :
    ∀ b : ℕ, ∃ x y : ℤ, x * (a : ℤ) + y * (b : ℤ) = (Nat.gcd a b : ℤ) := by
  intro b
  revert a
  refine Nat.strongRecOn b (fun b ih a => ?_)
  by_cases hb : b = 0
  · subst hb
    refine ⟨1, 0, ?_⟩
    simp
  · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    rcases ih (a % b) hlt b with ⟨x', y', hxy⟩
    refine ⟨y', x' - y' * ((a / b : ℕ) : ℤ), ?_⟩
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← hxy]
    have hdiv : ((a % b : ℕ) : ℤ) = (a : ℤ) - ((a / b : ℕ) : ℤ) * (b : ℤ) := by
      have hnat : a % b + b * (a / b) = a := Nat.mod_add_div a b
      have hint : ((a % b : ℕ) : ℤ) + (b : ℤ) * ((a / b : ℕ) : ℤ) = (a : ℤ) := by
        exact_mod_cast hnat
      calc
        ((a % b : ℕ) : ℤ) = ((a % b : ℕ) : ℤ) + (b : ℤ) * ((a / b : ℕ) : ℤ) -
            ((a / b : ℕ) : ℤ) * (b : ℤ) := by ring
        _ = (a : ℤ) - ((a / b : ℕ) : ℤ) * (b : ℤ) := by rw [hint]
    rw [hdiv]
    ring

private lemma exists_nat_mul_mod_one {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : ∃ m k : ℕ, m * a = 1 + k * b := by
  rcases bezout_int a b with ⟨x, y, hxy⟩
  rw [Nat.Coprime] at hcop
  rw [hcop] at hxy
  set s : ℤ := ((x.natAbs + y.natAbs + 1 : ℕ) : ℤ)
  have hx_le : -x ≤ s := by
    have : -x ≤ (x.natAbs : ℤ) := by omega
    omega
  have hy_le : y ≤ s := by
    have : y ≤ (y.natAbs : ℤ) := by omega
    omega
  have hs_pos : (0 : ℤ) ≤ s := by omega
  have hx'_nonneg : 0 ≤ x + s * (b : ℤ) := by
    have hb' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hsub : 0 ≤ s * ((b : ℤ) - 1) := Int.mul_nonneg hs_pos (by omega)
    have h1 : s ≤ s * (b : ℤ) := by
      calc
        s = s * 1 := by ring
        _ ≤ s * 1 + s * ((b : ℤ) - 1) := by omega
        _ = s * (b : ℤ) := by ring
    omega
  have hy'_nonneg : 0 ≤ s * (a : ℤ) - y := by
    have ha' : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hsub : 0 ≤ s * ((a : ℤ) - 1) := Int.mul_nonneg hs_pos (by omega)
    have h1 : s ≤ s * (a : ℤ) := by
      calc
        s = s * 1 := by ring
        _ ≤ s * 1 + s * ((a : ℤ) - 1) := by omega
        _ = s * (a : ℤ) := by ring
    omega
  refine ⟨(x + s * (b : ℤ)).toNat, (s * (a : ℤ) - y).toNat, ?_⟩
  have hm : ((x + s * (b : ℤ)).toNat : ℤ) = x + s * (b : ℤ) := Int.toNat_of_nonneg hx'_nonneg
  have hk : ((s * (a : ℤ) - y).toNat : ℤ) = s * (a : ℤ) - y := Int.toNat_of_nonneg hy'_nonneg
  have hint : (((x + s * (b : ℤ)).toNat * a : ℕ) : ℤ) =
      (((1 + (s * (a : ℤ) - y).toNat * b : ℕ) : ℤ)) := by
    push_cast
    rw [hm, hk]
    calc
      (x + s * (b : ℤ)) * (a : ℤ) =
          (x * (a : ℤ) + y * (b : ℤ)) + (s * (a : ℤ) - y) * (b : ℤ) := by ring
      _ = 1 + (s * (a : ℤ) - y) * (b : ℤ) := by rw [hxy]; simp
  exact_mod_cast hint

/-! ### Section 2: Group endomorphism iterates and cyclic norm properties -/

private lemma comm_four {G : Type*} [CommGroup G] (u v w z : G) :
    (u * v) * (w * z) = (u * w) * (v * z) := by
  rw [mul_assoc, mul_left_comm v, ← mul_assoc]

private lemma iterHom_add {G : Type*} [CommGroup G] (σ : G →* G) (i j : ℕ) (x : G) :
    iterHom σ (i + j) x = iterHom σ i (iterHom σ j x) := by
  induction i with
  | zero => simp [iterHom]
  | succ i ih =>
    rw [Nat.succ_add, iterHom, iterHom]
    simp only [MonoidHom.comp_apply, ih]

private lemma iterHom_comm {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* H) (σ : G →* G) (τ : H →* H) (hcomm : ∀ x, φ (σ x) = τ (φ x)) :
    ∀ j x, φ (iterHom σ j x) = iterHom τ j (φ x) := by
  intro j
  induction j with
  | zero => intro x; rfl
  | succ j ih =>
    intro x
    simp only [iterHom, MonoidHom.comp_apply, hcomm, ih]

private lemma iterHom_fixed {G : Type*} [CommGroup G] (σ : G →* G) {x : G}
    (hx : σ x = x) : ∀ j, iterHom σ j x = x := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterHom, MonoidHom.comp_apply, ih, hx]

private lemma iterHom_pow_action {G : Type*} [CommGroup G] (σ : G →* G) {x : G} {q : ℕ}
    (hx : σ x = x ^ q) : ∀ j, iterHom σ j x = x ^ (q ^ j) := by
  intro j
  induction j with
  | zero => simp [iterHom]
  | succ j ih =>
    simp only [iterHom, MonoidHom.comp_apply, ih, map_pow, hx, ← pow_mul, pow_succ']

private lemma iterHom_invol_odd {G : Type*} [CommGroup G] (σ : G →* G)
    (h2 : ∀ x, σ (σ x) = x) : ∀ k x, iterHom σ (2 * k + 1) x = σ x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp [iterHom]
  | succ k ih =>
    intro x
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, iterHom_add, ih]
    simp [iterHom, h2]

private lemma normOp_mul {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x y : G) :
    normOp σ m (x * y) = normOp σ m x * normOp σ m y := by
  induction m with
  | zero => simp [normOp]
  | succ m ih =>
    simp only [normOp, map_mul, ih]
    exact comm_four _ _ _ _

private lemma normOp_one {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) :
    normOp σ m 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [normOp, ih]

private lemma normOp_inv {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G) :
    normOp σ m x⁻¹ = (normOp σ m x)⁻¹ := by
  induction m with
  | zero => simp [normOp]
  | succ m ih =>
    simp only [normOp, map_inv, ih, mul_inv]

private lemma normOp_pow {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G) (k : ℕ) :
    normOp σ m (x ^ k) = (normOp σ m x) ^ k := by
  induction k with
  | zero => simp [normOp_one]
  | succ k ih => rw [pow_succ, normOp_mul, ih, pow_succ]

private lemma normOp_comm {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* H) (σ : G →* G) (τ : H →* H) (hcomm : ∀ x, φ (σ x) = τ (φ x)) :
    ∀ m x, φ (normOp σ m x) = normOp τ m (φ x) := by
  intro m
  induction m with
  | zero => intro x; simp [normOp]
  | succ m ih =>
    intro x
    simp only [normOp, map_mul, ih, iterHom_comm φ σ τ hcomm]

private lemma normOp_fixed {G : Type*} [CommGroup G] (σ : G →* G) {x : G}
    (hx : σ x = x) (m : ℕ) : normOp σ m x = x ^ m := by
  induction m with
  | zero => simp [normOp]
  | succ m ih =>
    simp only [normOp, ih, iterHom_fixed σ hx, pow_succ]

private lemma normOp_pow_action {G : Type*} [CommGroup G] (σ : G →* G) {x : G} {q : ℕ}
    (hx : σ x = x ^ q) (m : ℕ) : normOp σ m x = x ^ (geomSum q m) := by
  induction m with
  | zero => simp [normOp, geomSum]
  | succ m ih =>
    simp only [normOp, geomSum, ih, iterHom_pow_action σ hx, pow_add]

private lemma normOp_coboundary {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G) :
    normOp σ m (σ x * x⁻¹) = iterHom σ m x * x⁻¹ := by
  induction m with
  | zero => simp [normOp, iterHom]
  | succ m ih =>
    rw [normOp, ih]
    have hstep : iterHom σ m (σ x * x⁻¹) = iterHom σ (m + 1) x * (iterHom σ m x)⁻¹ := by
      rw [map_mul, map_inv]
      have h1 : iterHom σ m (σ x) = iterHom σ (m + 1) x := by
        have := iterHom_add σ m 1 x
        simp only [iterHom, MonoidHom.comp_apply, MonoidHom.id_apply] at this
        exact this.symm
      rw [h1]
    rw [hstep, mul_comm (iterHom σ (m + 1) x), comm_four, mul_inv_cancel, one_mul, mul_comm]

private lemma σ_normOp_eq_self {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ)
    (hord : ∀ x, iterHom σ m x = x) (x : G) :
    σ (normOp σ m x) = normOp σ m x := by
  have h1 : σ (normOp σ m x) * (normOp σ m x)⁻¹ = normOp σ m (σ x * x⁻¹) := by
    rw [normOp_mul, normOp_inv, normOp_comm σ σ σ (fun _ => rfl)]
  rw [normOp_coboundary, hord x, mul_inv_cancel] at h1
  exact mul_inv_eq_one.mp h1

private lemma crt_power_decomp {G : Type*} [CommGroup G] {a : G} {s m : ℕ}
    (hcop : Nat.Coprime m s) (hm : 1 ≤ m) (hs : 1 ≤ s) (hord : a ^ (s * m) = 1) :
    ∃ k₁ k₂ : ℕ,
      (a ^ (m * k₁)) ^ s = 1 ∧
      (a ^ (s * k₂)) ^ m = 1 ∧
      a ^ (m * k₁) * a ^ (s * k₂) = a := by
  rcases exists_nat_mul_mod_one hcop hm hs with ⟨k₁, q₁, hk₁⟩
  rcases exists_nat_mul_mod_one hcop.symm hs hm with ⟨k₂, q₂, hk₂⟩
  refine ⟨k₁, k₂, ?_, ?_, ?_⟩
  · rw [← pow_mul]
    have hexp : m * k₁ * s = (s * m) * k₁ := by ring
    rw [hexp, pow_mul, hord, one_pow]
  · rw [← pow_mul]
    have hexp : s * k₂ * m = (s * m) * k₂ := by ring
    rw [hexp, pow_mul, hord, one_pow]
  · rw [← pow_add]
    have hm1 : m * k₁ = 1 + q₁ * s := by rw [mul_comm]; exact hk₁
    have hs1 : s * k₂ = 1 + q₂ * m := by rw [mul_comm]; exact hk₂
    have hdiv_s : s ∣ (m * k₁ + s * k₂ - 1) := by
      refine ⟨q₁ + k₂, ?_⟩
      rw [Nat.mul_add, hm1]
      have : s * q₁ = q₁ * s := mul_comm s q₁
      omega
    have hdiv_m : m ∣ (m * k₁ + s * k₂ - 1) := by
      refine ⟨k₁ + q₂, ?_⟩
      rw [Nat.mul_add, hs1]
      have : m * q₂ = q₂ * m := mul_comm m q₂
      omega
    rcases hcop.symm.mul_dvd_of_dvd_of_dvd hdiv_s hdiv_m with ⟨c, hc⟩
    have hsum : m * k₁ + s * k₂ = 1 + (s * m) * c := by omega
    rw [hsum, pow_add, pow_one, pow_mul, hord, one_pow, mul_one]

/-! ### Section 3: Proofs of Part 1, Part 2, Part 3, and Part 4 -/

private lemma part1a :
    ∀ (ℓ e n u : ℕ), Nat.Prime ℓ → (1 ≤ e) → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
      ∃ t : ℕ, geomSum (1 + u * ℓ ^ e) (ℓ ^ n) = ℓ ^ n * t ∧ Nat.Coprime t ℓ := by
  intro ℓ e n u hℓ he1 he2 hu
  rcases geomSum_prime_pow_lte ℓ hℓ n e u he1 he2 hu with ⟨r, hr⟩
  exact ⟨1 + ℓ * r, hr, coprime_one_add_mul ℓ r⟩

private lemma part1b :
    ∀ {G : Type*} [CommGroup G] (σ : G →* G) (ℓ e n u : ℕ) (ζ : G),
      Nat.Prime ℓ → (1 ≤ e) → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
      ζ ^ (ℓ ^ (e + n)) = 1 → σ ζ = ζ ^ (1 + u * ℓ ^ e) →
      ∀ r : ℕ, ∃ m : ℕ, normOp σ (ℓ ^ n) (ζ ^ m) = (ζ ^ (ℓ ^ n)) ^ r := by
  intro G _ σ ℓ e n u ζ hℓ he1 he2 hu hζord hσζ r
  rcases geomSum_prime_pow_lte ℓ hℓ n e u he1 he2 hu with ⟨k, hk⟩
  set t := 1 + ℓ * k
  have hcop : Nat.Coprime t (ℓ ^ e) := (coprime_one_add_mul ℓ k).pow_right e
  have htpos : 1 ≤ t := by omega
  have hlepos : 1 ≤ ℓ ^ e := Nat.one_le_pow e ℓ hℓ.pos
  rcases exists_nat_mul_mod_one hcop htpos hlepos with ⟨m₀, q₀, hmq⟩
  refine ⟨r * m₀, ?_⟩
  rw [normOp_pow, normOp_pow_action σ hσζ, hk]
  have hexp : ℓ ^ n * t * (r * m₀) = ℓ ^ n * r + (ℓ ^ (e + n)) * (r * q₀) := by
    have hpow : ℓ ^ (e + n) = ℓ ^ n * ℓ ^ e := by rw [pow_add]; ring
    rw [hpow]
    calc
      ℓ ^ n * t * (r * m₀) = ℓ ^ n * r * (m₀ * t) := by ring
      _ = ℓ ^ n * r * (1 + q₀ * ℓ ^ e) := by rw [hmq]
      _ = ℓ ^ n * r + ℓ ^ n * ℓ ^ e * (r * q₀) := by ring
  rw [← pow_mul, hexp, pow_add, pow_mul, pow_mul, hζord, one_pow, mul_one]

private lemma part1c :
    ∀ {G : Type*} [CommGroup G] (σ : G →* G) (ℓ n s : ℕ) (a : G),
      Nat.Coprime ℓ s → 1 ≤ s → σ a = a → a ^ s = 1 →
      ∃ m : ℕ, normOp σ (ℓ ^ n) (a ^ m) = a := by
  intro G _ σ ℓ n s a hcop hs hσa haord
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    cases n with
    | zero =>
      refine ⟨1, ?_⟩
      simp [normOp, iterHom]
    | succ n =>
      rw [Nat.Coprime, Nat.gcd_zero_left] at hcop
      subst hcop
      refine ⟨0, ?_⟩
      simp only [pow_zero, normOp_one]
      simpa using haord.symm
  · have hcop' : Nat.Coprime (ℓ ^ n) s := hcop.pow_left n
    have hlnpos : 1 ≤ ℓ ^ n := Nat.one_le_pow n ℓ (Nat.pos_of_ne_zero hℓ0)
    rcases exists_nat_mul_mod_one hcop' hlnpos hs with ⟨m, k, hmk⟩
    refine ⟨m, ?_⟩
    rw [normOp_pow, normOp_fixed σ hσa, ← pow_mul, mul_comm, hmk, pow_add, pow_one,
      mul_comm k s, pow_mul, haord, one_pow, mul_one]

private lemma part1d :
    ∀ {G : Type*} [CommGroup G] (σ : G →* G) (ℓ e n u s : ℕ) (ζ a : G),
      Nat.Prime ℓ → (1 ≤ e) → (ℓ = 2 → 2 ≤ e) → ¬ (ℓ ∣ u) →
      Nat.Coprime ℓ s → 1 ≤ s →
      ζ ^ (ℓ ^ (e + n)) = 1 → σ ζ = ζ ^ (1 + u * ℓ ^ e) →
      σ a = a → a ^ (s * ℓ ^ e) = 1 →
      (∀ y : G, σ y = y → y ^ (ℓ ^ e) = 1 → ∃ r : ℕ, y = (ζ ^ (ℓ ^ n)) ^ r) →
      ∃ m₁ m₂ : ℕ, normOp σ (ℓ ^ n) (a ^ (ℓ ^ e * m₁) * ζ ^ m₂) = a := by
  intro G _ σ ℓ e n u s ζ a hℓ he1 he2 hu hcop hs hζord hσζ hσa haord hμ
  have hlepos : 1 ≤ ℓ ^ e := Nat.one_le_pow e ℓ hℓ.pos
  rcases crt_power_decomp (hcop.pow_left e) hlepos hs haord with
    ⟨k₁, k₂, hord_as, hord_al, hprod⟩
  set a_s : G := a ^ (ℓ ^ e * k₁)
  set a_l : G := a ^ (s * k₂)
  have hσ_as : σ a_s = a_s := by simp [a_s, map_pow, hσa]
  have hσ_al : σ a_l = a_l := by simp [a_l, map_pow, hσa]
  rcases part1c σ ℓ n s a_s hcop hs hσ_as hord_as with ⟨m₁', hm₁'⟩
  rcases hμ a_l hσ_al hord_al with ⟨r, hr⟩
  rcases part1b σ ℓ e n u ζ hℓ he1 he2 hu hζord hσζ r with ⟨m₂, hm₂⟩
  refine ⟨k₁ * m₁', m₂, ?_⟩
  rw [normOp_mul]
  have h1 : normOp σ (ℓ ^ n) (a ^ (ℓ ^ e * (k₁ * m₁'))) = a_s := by
    have : a ^ (ℓ ^ e * (k₁ * m₁')) = a_s ^ m₁' := by
      show a ^ (ℓ ^ e * (k₁ * m₁')) = (a ^ (ℓ ^ e * k₁)) ^ m₁'
      rw [← pow_mul, mul_assoc]
    rw [this, hm₁']
  rw [h1, hm₂, ← hr, hprod]

private lemma part1_proof : Part1 :=
  ⟨part1a, part1b, part1c, part1d⟩

private lemma odd_pow_odd {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hne : ℓ ≠ 2) (n : ℕ) :
    ∃ k : ℕ, ℓ ^ n = 2 * k + 1 := by
  have h2 : ¬ (2 ∣ ℓ) := by
    intro hd
    rcases hℓ.eq_one_or_self_of_dvd 2 hd with h1 | h2
    · omega
    · exact hne h2.symm
  have hodd : ℓ % 2 = 1 := by
    have : ℓ % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hpow : ℓ ^ n % 2 = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih, hodd]
  exact ⟨ℓ ^ n / 2, by omega⟩

private lemma part2_proof : Part2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ σ J hJ2 hcomm x
    rw [hcomm, hJ2]
  · intro G _ σ J hJ2 hcomm hanti x
    have h1 := hanti x
    rw [hcomm, hJ2] at h1
    exact h1
  · intro G _ σ J ℓ n x₀ hℓ hne _ hJ2 hcomm hord hneq hanti
    have hσ2 : ∀ x, σ (σ x) = x := fun x => by
      have h1 := hanti x
      rw [hcomm, hJ2] at h1
      exact h1
    rcases odd_pow_odd hℓ hne n with ⟨k, hk⟩
    have hfix : σ x₀ = x₀ := by
      calc
        σ x₀ = iterHom σ (2 * k + 1) x₀ := (iterHom_invol_odd σ hσ2 k x₀).symm
        _ = iterHom σ (ℓ ^ n) x₀ := by rw [hk]
        _ = x₀ := hord x₀
    exact hneq hfix

private lemma part3_proof : Part3 := by
  intro K I _ _ pr σK JK σI JI ℓ e n u s ζ hℓ he1 he2 hu hcop hs
    hσKord hJK2 hJKσ hσIord hJI2 hJIσ hprσ hprJ hprζ hζord hσζ hkron hμ hh90 a α ha
  dsimp only
  set β : K := α * (JK α)⁻¹
  set b : I := a * (JI a)⁻¹
  have hb_cob : σI b * b⁻¹ = pr β := by
    calc
      σI (a * (JI a)⁻¹) * (a * (JI a)⁻¹)⁻¹
          = (σI a * (σI (JI a))⁻¹) * (a⁻¹ * JI a) := by
              rw [map_mul, map_inv, mul_inv, inv_inv]
      _ = (σI a * a⁻¹) * ((JI (σI a))⁻¹ * JI a) := by
              rw [← hJIσ, comm_four]
      _ = pr α * (JI (σI a) * (JI a)⁻¹)⁻¹ := by
              rw [ha, mul_inv, inv_inv]
      _ = pr α * (JI (σI a * a⁻¹))⁻¹ := by
              rw [map_mul, map_inv]
      _ = pr α * (JI (pr α))⁻¹ := by rw [ha]
      _ = pr (α * (JK α)⁻¹) := by rw [map_mul, map_inv, hprJ]
  have hprN : pr (normOp σK (ℓ ^ n) β) = 1 := by
    rw [normOp_comm pr σK σI hprσ, ← hb_cob, normOp_coboundary, hσIord b, mul_inv_cancel]
  have hσN : σK (normOp σK (ℓ ^ n) β) = normOp σK (ℓ ^ n) β :=
    σ_normOp_eq_self σK (ℓ ^ n) hσKord β
  have hβJ : β * JK β = 1 := by
    show α * (JK α)⁻¹ * JK (α * (JK α)⁻¹) = 1
    rw [map_mul, map_inv, hJK2, mul_assoc, ← mul_assoc (JK α)⁻¹, inv_mul_cancel,
      one_mul, mul_inv_cancel]
  have hNJ : normOp σK (ℓ ^ n) β * JK (normOp σK (ℓ ^ n) β) = 1 := by
    rw [normOp_comm JK σK σK hJKσ, ← normOp_mul, hβJ, normOp_one]
  set N : K := normOp σK (ℓ ^ n) β
  have hNord : N ^ (s * ℓ ^ e) = 1 := hkron N hprN hσN hNJ
  have hlepos : 1 ≤ ℓ ^ e := Nat.one_le_pow e ℓ hℓ.pos
  rcases crt_power_decomp (hcop.pow_left e) hlepos hs hNord with
    ⟨k₁, k₂, hord_Ns, hord_Nl, hNprod⟩
  set N_s : K := N ^ (ℓ ^ e * k₁)
  set N_l : K := N ^ (s * k₂)
  have hσ_Ns : σK N_s = N_s := by simp [N_s, map_pow, hσN]
  have hσ_Nl : σK N_l = N_l := by simp [N_l, map_pow, hσN]
  have hpr_Nl : pr N_l = 1 := by simp [N_l, map_pow, hprN]
  rcases part1c σK ℓ n s N_s hcop hs hσ_Ns hord_Ns with ⟨m₁, hm₁⟩
  rcases hμ N_l hpr_Nl hσ_Nl hord_Nl with ⟨r, hr⟩
  rcases part1b σK ℓ e n u ζ hℓ he1 he2 hu hζord hσζ r with ⟨m₂, hm₂⟩
  set w : K := N_s ^ m₁ * ζ ^ m₂
  have hprw : pr w = 1 := by
    simp [w, N_s, map_mul, map_pow, hprN, hprζ]
  have hNw : normOp σK (ℓ ^ n) w = N := by
    rw [normOp_mul, hm₁, hm₂, ← hr, hNprod]
  have hNquot : normOp σK (ℓ ^ n) (β * w⁻¹) = 1 := by
    rw [normOp_mul, normOp_inv, hNw, mul_inv_cancel]
  rcases hh90 (β * w⁻¹) hNquot with ⟨γ, hγ⟩
  have hβ_eq : β = w * (σK γ * γ⁻¹) := by
    calc
      β = w * (β * w⁻¹) := by rw [mul_comm w, mul_assoc, inv_mul_cancel, mul_one]
      _ = w * (σK γ * γ⁻¹) := by rw [hγ]
  have hb_eq_γ : σI b * b⁻¹ = σI (pr γ) * (pr γ)⁻¹ := by
    rw [hb_cob, hβ_eq, map_mul, hprw, one_mul, map_mul, map_inv, hprσ]
  have hinv : σI (b * (pr γ)⁻¹) = b * (pr γ)⁻¹ := by
    have h1 : σI (b * (pr γ)⁻¹) * (b * (pr γ)⁻¹)⁻¹ = 1 := by
      calc
        σI (b * (pr γ)⁻¹) * (b * (pr γ)⁻¹)⁻¹
            = (σI b * (σI (pr γ))⁻¹) * (b⁻¹ * pr γ) := by
                rw [map_mul, map_inv, mul_inv, inv_inv]
        _ = (σI b * b⁻¹) * ((σI (pr γ))⁻¹ * pr γ) := comm_four _ _ _ _
        _ = (σI b * b⁻¹) * (σI (pr γ) * (pr γ)⁻¹)⁻¹ := congrArg ((σI b * b⁻¹) * ·) (by rw [mul_inv, inv_inv])
        _ = (σI (pr γ) * (pr γ)⁻¹) * (σI (pr γ) * (pr γ)⁻¹)⁻¹ := by rw [hb_eq_γ]
        _ = 1 := mul_inv_cancel _
    exact mul_inv_eq_one.mp h1
  exact ⟨hb_cob, hprN, hσN, hNJ, w, γ, hprw, hNw, hβ_eq, hb_eq_γ, hinv⟩

private lemma part4_proof : Part4 := by
  refine ⟨?_, ?_⟩
  · intro K I _ _ pr σI JI a α δ ha hδ
    dsimp only
    have hJIa : JI a = pr δ * a⁻¹ := by
      calc
        JI a = (a * JI a) * a⁻¹ := by rw [mul_comm a, mul_assoc, mul_inv_cancel, mul_one]
        _ = pr δ * a⁻¹ := by rw [hδ]
    have hσJIa : σI (JI a) = σI (pr δ) * (σI a)⁻¹ := by
      rw [hJIa, map_mul, map_inv]
    rw [map_mul, map_inv, hσJIa, mul_inv, inv_inv, mul_inv, inv_inv, hJIa, ← ha, pow_two]
    calc
      σI a * ((σI (pr δ))⁻¹ * σI a) * (a⁻¹ * (pr δ * a⁻¹))
          = (σI a * σI a * (σI (pr δ))⁻¹) * (a⁻¹ * a⁻¹ * pr δ) := by
              rw [mul_comm (σI (pr δ))⁻¹ (σI a), ← mul_assoc (σI a),
                mul_comm (pr δ) a⁻¹, ← mul_assoc a⁻¹]
      _ = ((σI a * σI a) * (a⁻¹ * a⁻¹)) * ((σI (pr δ))⁻¹ * pr δ) := comm_four _ _ _ _
      _ = ((σI a * a⁻¹) * (σI a * a⁻¹)) * (pr δ * (σI (pr δ))⁻¹) := by
              rw [comm_four (σI a) (σI a) a⁻¹ a⁻¹, mul_comm (σI (pr δ))⁻¹]
  · intro K I _ _ pr JK σI JI a α δ hJIσ hprJ ha hδ
    have h1 : σI (pr δ) * (pr δ)⁻¹ = pr (α * JK α) := by
      rw [← hδ, map_mul, mul_inv, ← hJIσ]
      calc
        (σI a * JI (σI a)) * (a⁻¹ * (JI a)⁻¹)
            = (σI a * a⁻¹) * (JI (σI a) * (JI a)⁻¹) := comm_four _ _ _ _
        _ = (σI a * a⁻¹) * JI (σI a * a⁻¹) := by rw [map_mul, map_inv]
        _ = pr α * JI (pr α) := by rw [ha]
        _ = pr (α * JK α) := by rw [map_mul, hprJ]
    refine ⟨h1, ?_⟩
    have h2 : pr δ * (σI (pr δ))⁻¹ = (pr (α * JK α))⁻¹ := by
      rw [← h1, mul_inv, inv_inv, mul_comm]
    rw [h2, pow_two, map_mul, mul_inv, map_mul, map_inv]
    calc
      pr α * pr α * ((pr α)⁻¹ * (pr (JK α))⁻¹)
          = pr α * (pr α * (pr α)⁻¹) * (pr (JK α))⁻¹ := by
              rw [mul_assoc, ← mul_assoc (pr α) (pr α)⁻¹, ← mul_assoc]
      _ = pr α * (pr (JK α))⁻¹ := by rw [mul_inv_cancel, mul_one]

end OMA.P_mo_304077

theorem OMA.solution : type_of% @OMA.S_mo_304077.main :=
  ⟨OMA.P_mo_304077.part1_proof, OMA.P_mo_304077.part2_proof,
   OMA.P_mo_304077.part3_proof, OMA.P_mo_304077.part4_proof⟩
