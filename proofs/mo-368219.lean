import OMAStatements.S_mo_368219

open PowerSeries OMA.S_mo_368219

theorem OMA.solution : type_of% @OMA.S_mo_368219.main := by
  intro I _ lam a
  let D : PowerSeries ℂ → PowerSeries ℂ := fun f =>
    PowerSeries.mk (fun n => ((n + 1 : ℕ) : ℂ) * coeff (n + 1) f)
  have hD_coeff : ∀ f n, coeff n (D f) = ((n + 1 : ℕ) : ℂ) * coeff (n + 1) f := fun f n =>
    PowerSeries.coeff_mk n _
  have hD_one : D 1 = 0 := by
    ext n; simp [hD_coeff, coeff_one]
  have hD_mul : ∀ f g, D (f * g) = D f * g + f * D g := by
    intro f g
    ext n
    rw [hD_coeff, map_add, coeff_mul, coeff_mul, coeff_mul]
    rw [Finset.mul_sum]
    have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
          ((n + 1 : ℕ) : ℂ) * (coeff x.1 f * coeff x.2 g) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
          ((x.1 : ℂ) * (coeff x.1 f * coeff x.2 g) +
           (x.2 : ℂ) * (coeff x.1 f * coeff x.2 g)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hc : ((n + 1 : ℕ) : ℂ) = (x.1 : ℂ) + (x.2 : ℂ) := by exact_mod_cast hsum.symm
      rw [hc, add_mul]
    rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (i : ℂ) * (coeff i f * coeff j g)) (n + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (D f) * coeff j g) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hD_coeff, mul_assoc]
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (j : ℂ) * (coeff i f * coeff j g)) (n + 1)]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j (D g)) n]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, hD_coeff]
      ring
  let L : (PowerSeries ℂ)ˣ → PowerSeries ℂ := fun u => D (u : PowerSeries ℂ) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
  have hL_one : L 1 = 0 := by simp [L, hD_one]
  have hL_mul : ∀ u v : (PowerSeries ℂ)ˣ, L (u * v) = L u + L v := by
    intro u v
    dsimp only [L]
    rw [Units.val_mul, mul_inv, Units.val_mul, hD_mul, add_mul]
    have hu : (u : PowerSeries ℂ) * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := u.mul_inv
    have hv : (v : PowerSeries ℂ) * ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := v.mul_inv
    congr 1
    · calc D ↑u * ↑v * (↑u⁻¹ * ↑v⁻¹) = D ↑u * (↑v * ↑v⁻¹) * ↑u⁻¹ := by ring
        _ = D ↑u * 1 * ↑u⁻¹ := by rw [hv]
        _ = D ↑u * ↑u⁻¹ := by ring
    · calc ↑u * D ↑v * (↑u⁻¹ * ↑v⁻¹) = (↑u * ↑u⁻¹) * (D ↑v * ↑v⁻¹) := by ring
        _ = 1 * (D ↑v * ↑v⁻¹) := by rw [hu]
        _ = D ↑v * ↑v⁻¹ := by ring
  have hL_inv : ∀ u : (PowerSeries ℂ)ˣ, L u⁻¹ = -L u := by
    intro u
    have h := hL_mul u u⁻¹
    rw [mul_inv_cancel, hL_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hL_zpow : ∀ (u : (PowerSeries ℂ)ˣ) (k : ℤ), L (u ^ k) = (k : ℂ) • L u := by
    intro u k
    induction k using Int.induction_on with
    | zero => simp [hL_one]
    | succ k ih =>
      rw [zpow_add_one, hL_mul, ih]
      push_cast
      rw [add_smul, one_smul]
    | pred k ih =>
      rw [zpow_sub_one, hL_mul, ih, hL_inv]
      push_cast
      rw [sub_smul, one_smul, sub_eq_add_neg]
  have hL_prod : ∀ {α : Type} (s : Finset α) (f : α → (PowerSeries ℂ)ˣ),
      L (∏ x ∈ s, f x) = ∑ x ∈ s, L (f x) := by
    intro α s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [hL_one]
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, hL_mul, ih]
  have hL_linear : ∀ c : ℂ, ∀ k : ℕ, coeff k (L (linearFactor c)) = -(c ^ (k + 1)) := by
    intro c k
    have hval : (linearFactor c : PowerSeries ℂ) = 1 - C c * X := rfl
    let g : PowerSeries ℂ := PowerSeries.mk (fun m => c ^ m)
    have hmul : (1 - C c * X) * g = 1 := by
      ext m
      cases m with
      | zero => simp [g, coeff_one]
      | succ m =>
        rw [sub_mul, one_mul, map_sub, coeff_one]
        simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_mk, mul_assoc, coeff_C_mul, coeff_succ_X_mul, g]
        ring
    have hinv : ((linearFactor c)⁻¹ : (PowerSeries ℂ)ˣ) = g := by
      have h1 : (linearFactor c : PowerSeries ℂ) * (((linearFactor c)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 :=
        (linearFactor c).mul_inv
      calc (((linearFactor c)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
          = 1 * (((linearFactor c)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := (one_mul _).symm
        _ = (g * (linearFactor c : PowerSeries ℂ)) * (((linearFactor c)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
            rw [mul_comm g, hval, hmul]
        _ = g * ((linearFactor c : PowerSeries ℂ) * (((linearFactor c)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) := by ring
        _ = g := by rw [h1, mul_one]
    have hDu : D (1 - C c * X) = -C c := by
      ext m
      rw [hD_coeff, map_sub, map_neg, coeff_one, coeff_C_mul, coeff_X]
      cases m with
      | zero => simp
      | succ m => simp
    dsimp only [L]
    rw [hval, hinv, hDu, neg_mul, map_neg, coeff_C_mul, coeff_mk]
    ring
  have hdvd_sub : ∀ d a : ℕ, d ≤ a → (d ∣ (a - d) ↔ d ∣ a) := by
    intro d a hle
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
    · rintro ⟨q, hq⟩
      cases q with
      | zero => exact ⟨0, by simp at hq; omega⟩
      | succ q => exact ⟨q, by rw [mul_add, mul_one] at hq; omega⟩
  have hL_power : ∀ d : ℕ, 0 < d → ∀ k : ℕ,
      coeff k (L (powerFactor d)) = if d ∣ (k + 1) then -(d : ℂ) else 0 := by
    intro d hd k
    have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hval : (powerFactor d : PowerSeries ℂ) = 1 - X ^ d := by
      simp [powerFactor, hd0, unitAtOne]
    let g : PowerSeries ℂ := PowerSeries.mk (fun m => if d ∣ m then 1 else 0)
    have hmul : (1 - X ^ d) * g = 1 := by
      ext m
      rw [sub_mul, one_mul, map_sub, coeff_one]
      cases m with
      | zero =>
        have hx0 : coeff 0 (X ^ d * g) = 0 := by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx1 : x.1 = 0 := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            omega
          rw [hx1, coeff_X_pow, if_neg hd0.symm, zero_mul]
        simp [g, hx0]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_mk, g]
        have hxd : coeff (m + 1) (X ^ d * g) = if d ≤ m + 1 then (if d ∣ (m + 1 - d) then 1 else 0) else 0 := by
          rw [coeff_X_pow_mul']
          by_cases hle : d ≤ m + 1
          · simp [hle, g]
          · simp [hle]
        rw [hxd]
        by_cases hle : d ≤ m + 1
        · rw [if_pos hle]
          have hdvd := hdvd_sub d (m + 1) hle
          by_cases h : d ∣ (m + 1)
          · rw [if_pos h, if_pos (hdvd.mpr h), sub_self]
          · rw [if_neg h, if_neg (fun h' => h (hdvd.mp h')), sub_self]
        · rw [if_neg hle]
          have hndvd : ¬ d ∣ (m + 1) := fun h => hle (Nat.le_of_dvd (Nat.succ_pos m) h)
          rw [if_neg hndvd, sub_self]
    have hinv : (((powerFactor d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = g := by
      have h1 : (powerFactor d : PowerSeries ℂ) * (((powerFactor d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 :=
        (powerFactor d).mul_inv
      calc (((powerFactor d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
          = 1 * (((powerFactor d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := (one_mul _).symm
        _ = (g * (powerFactor d : PowerSeries ℂ)) * (((powerFactor d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
            rw [mul_comm g, hval, hmul]
        _ = g * ((powerFactor d : PowerSeries ℂ) * (((powerFactor d)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) := by ring
        _ = g := by rw [h1, mul_one]
    have hDu : D (1 - X ^ d) = -(C (d : ℂ) * X ^ (d - 1)) := by
      ext m
      rw [hD_coeff, map_sub, coeff_one, coeff_X_pow, map_neg, coeff_C_mul, coeff_X_pow]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [if_neg hne, zero_sub]
      by_cases hm : m + 1 = d
      · have hm' : m = d - 1 := by omega
        rw [if_pos hm, if_pos hm', hm]
        ring
      · have hm' : m ≠ d - 1 := by omega
        rw [if_neg hm, if_neg hm']
        ring
    dsimp only [L]
    rw [hval, hinv, hDu, neg_mul, map_neg, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hle : d - 1 ≤ k
    · rw [if_pos hle, coeff_mk]
      have hdvd : d ∣ (k - (d - 1)) ↔ d ∣ (k + 1) := by
        have hsub : k - (d - 1) = (k + 1) - d := by omega
        rw [hsub]
        exact hdvd_sub d (k + 1) (by omega)
      by_cases h : d ∣ (k + 1)
      · rw [if_pos (hdvd.mpr h), if_pos h]; ring
      · rw [if_neg (fun h' => h (hdvd.mp h')), if_neg h]; ring
    · rw [if_neg hle]
      have hndvd : ¬ d ∣ (k + 1) := fun h => hle (by have := Nat.le_of_dvd (Nat.succ_pos k) h; omega)
      rw [if_neg hndvd]; ring
  have hprefix_L : ∀ N n, 0 < n → n ≤ N →
      coeff (n - 1) (L (eulerPrefix a N)) = -∑ d ∈ n.divisors, (d : ℂ) * (a d : ℂ) := by
    intro N n hn hle
    dsimp only [eulerPrefix]
    rw [hL_prod (Finset.Icc 1 N) (fun d => powerFactor d ^ a d), map_sum]
    have hterm : ∀ d ∈ Finset.Icc 1 N,
        coeff (n - 1) (L (powerFactor d ^ a d)) =
        if d ∣ n then -((d : ℂ) * (a d : ℂ)) else 0 := by
      intro d hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [hL_zpow, map_smul, hL_power d hdpos (n - 1), Nat.sub_add_cancel hn]
      split_ifs <;> simp [smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdvd⟩
      exact ⟨hdvd, Nat.ne_of_gt hn⟩
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn, (Nat.le_of_dvd hn hdvd).trans hle⟩, hdvd⟩
  have hspec_L : ∀ n, 0 < n → coeff (n - 1) (L (spectral lam)) = -powerSum lam n := by
    intro n hn
    dsimp only [spectral, powerSum]
    rw [hL_prod Finset.univ (fun i => linearFactor (lam i)), map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL_linear (lam i) (n - 1), Nat.sub_add_cancel hn]
  have hcc_prefix : ∀ N, constantCoeff (eulerPrefix a N : PowerSeries ℂ) = 1 := by
    intro N
    dsimp only [eulerPrefix]
    change constantCoeff (Units.coeHom (PowerSeries ℂ) (∏ d ∈ Finset.Icc 1 N, powerFactor d ^ a d)) = 1
    rw [map_prod, map_prod]
    refine Finset.prod_eq_one fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
    have h1 : constantCoeff (powerFactor d : PowerSeries ℂ) = 1 := by
      simp [powerFactor, hd0, unitAtOne]
    have hz : ∀ (u : (PowerSeries ℂ)ˣ) (k : ℤ),
        constantCoeff (u : PowerSeries ℂ) = 1 → constantCoeff ((u ^ k : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
      intro u k hu
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Units.val_mul, map_mul, ih, hu, mul_one]
      | pred k ih =>
        rw [zpow_sub_one, Units.val_mul, map_mul, ih, one_mul]
        have hmul := congrArg constantCoeff u.mul_inv
        rw [map_mul, map_one, hu, one_mul] at hmul
        exact hmul
    exact hz (powerFactor d) (a d) h1
  have hcc_spec : constantCoeff (spectral lam : PowerSeries ℂ) = 1 := by
    dsimp only [spectral]
    change constantCoeff (Units.coeHom (PowerSeries ℂ) (∏ i, linearFactor (lam i))) = 1
    rw [map_prod, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [linearFactor, unitAtOne]
  have htrunc_iff : ∀ (u v : (PowerSeries ℂ)ˣ) (N : ℕ),
      constantCoeff (u : PowerSeries ℂ) = 1 → constantCoeff (v : PowerSeries ℂ) = 1 →
      ((∀ n ≤ N, coeff n (u : PowerSeries ℂ) = coeff n (v : PowerSeries ℂ)) ↔
        (∀ k < N, coeff k (L u) = coeff k (L v))) := by
    intro u v N hu hv
    let h : (PowerSeries ℂ)ˣ := u * v⁻¹
    have hcc_h : constantCoeff (h : PowerSeries ℂ) = 1 := by
      have hvinv : constantCoeff ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
        have := congrArg constantCoeff v.mul_inv
        rw [map_mul, map_one, hv, one_mul] at this
        exact this
      simp [h, map_mul, hu, hvinv]
    have hDh : D (h : PowerSeries ℂ) = (L u - L v) * (h : PowerSeries ℂ) := by
      have hLh : L h = L u - L v := by
        simp only [h, hL_mul, hL_inv, sub_eq_add_neg]
      calc D (h : PowerSeries ℂ)
          = D (h : PowerSeries ℂ) * (((h⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * (h : PowerSeries ℂ)) := by
            rw [h.inv_mul, mul_one]
        _ = L h * (h : PowerSeries ℂ) := by dsimp only [L]; ring
        _ = (L u - L v) * (h : PowerSeries ℂ) := by rw [hLh]
    have hmul_zero : ∀ (f g : PowerSeries ℂ) (M : ℕ),
        (∀ k < M, coeff k f = 0) → ∀ k < M, coeff k (f * g) = 0 := by
      intro f g M hf k hk
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : x.1 < M := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        omega
      rw [hf x.1 hx1, zero_mul]
    constructor
    · intro heq
      have hh1 : ∀ n ≤ N, coeff n ((h : PowerSeries ℂ) - 1) = 0 := by
        intro n hn
        have hsub : (h : PowerSeries ℂ) - 1 = ((u : PowerSeries ℂ) - (v : PowerSeries ℂ)) *
            ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
          dsimp only [h]
          rw [Units.val_mul, sub_mul, v.mul_inv]
        rw [hsub]
        exact hmul_zero _ _ (N + 1) (fun k hk => by rw [map_sub, heq k (by omega), sub_self]) n (by omega)
      have hDh0 : ∀ k < N, coeff k (D (h : PowerSeries ℂ)) = 0 := by
        intro k hk
        rw [hD_coeff]
        have h1 := hh1 (k + 1) (by omega)
        rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero k), sub_zero] at h1
        rw [h1, mul_zero]
      intro k hk
      have hdiff : L u - L v = D (h : PowerSeries ℂ) * ((h⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
        rw [hDh, mul_assoc, h.mul_inv, mul_one]
      have h0 : coeff k (L u - L v) = 0 := by
        rw [hdiff]
        exact hmul_zero _ _ N hDh0 k hk
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    · intro hL_eq
      have hDh0 : ∀ k < N, coeff k (D (h : PowerSeries ℂ)) = 0 := by
        rw [hDh]
        exact hmul_zero _ _ N (fun k hk => by rw [map_sub, hL_eq k hk, sub_self])
      have hh1 : ∀ n ≤ N, coeff n ((h : PowerSeries ℂ) - 1) = 0 := by
        intro n hn
        cases n with
        | zero =>
          rw [map_sub, coeff_zero_eq_constantCoeff, hcc_h, map_one, sub_self]
        | succ m =>
          have h0 := hDh0 m (by omega)
          rw [hD_coeff] at h0
          have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hcm : coeff (m + 1) (h : PowerSeries ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left hm0
          rw [map_sub, hcm, coeff_one, if_neg (Nat.succ_ne_zero m), sub_zero]
      intro n hn
      have hsub : (u : PowerSeries ℂ) - (v : PowerSeries ℂ) =
          ((h : PowerSeries ℂ) - 1) * (v : PowerSeries ℂ) := by
        dsimp only [h]
        rw [Units.val_mul, sub_mul, one_mul, mul_assoc, v.inv_mul, mul_one]
      have h0 : coeff n ((u : PowerSeries ℂ) - (v : PowerSeries ℂ)) = 0 := by
        rw [hsub]
        exact hmul_zero _ _ (N + 1) (fun k hk => hh1 k (by omega)) n (by omega)
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
  have hstep1 : (∀ N n : ℕ, n ≤ N →
      coeff n (eulerPrefix a N : PowerSeries ℂ) = coeff n (spectral lam : PowerSeries ℂ)) ↔
      (∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, (d : ℂ) * (a d : ℂ) = powerSum lam n) := by
    constructor
    · intro h N hN
      have hL := (htrunc_iff (eulerPrefix a N) (spectral lam) N (hcc_prefix N) hcc_spec).mp
        (fun n hn => h N n hn) (N - 1) (by omega)
      rw [hprefix_L N N hN le_rfl, hspec_L N hN] at hL
      exact neg_inj.mp hL
    · intro hsum N n hn
      refine (htrunc_iff (eulerPrefix a N) (spectral lam) N (hcc_prefix N) hcc_spec).mpr ?_ n hn
      intro k hk
      have hk1_pos : 0 < k + 1 := Nat.succ_pos k
      have h1 := hprefix_L N (k + 1) hk1_pos (by omega)
      have h2 := hspec_L (k + 1) hk1_pos
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [h1, h2, hsum (k + 1) hk1_pos]
  rw [hstep1]
  let g : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else (n : ℂ) * (a n : ℂ), by simp⟩
  let f : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else powerSum lam n, by simp⟩
  have hmob := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := g) (g := f)
  constructor
  · intro hsum n hn
    have hfg : ∀ m > 0, ∑ d ∈ m.divisors, g d = f m := by
      intro m hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt hm
      have hcongr : ∑ d ∈ m.divisors, g d = ∑ d ∈ m.divisors, (d : ℂ) * (a d : ℂ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
        simp [g, hd0]
      rw [hcongr, hsum m hm]
      simp [f, hm0]
    have hinv := hmob.mp hfg n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    have hgn : g n = (n : ℂ) * (a n : ℂ) := by simp [g, hn0]
    rw [hgn] at hinv
    rw [← hinv]
    refine Finset.sum_congr rfl fun e he => ?_
    have he2 : e.2 ≠ 0 := by
      have hprod := Nat.mem_divisorsAntidiagonal.mp he
      intro h0; rw [h0, mul_zero] at hprod; exact hn0 hprod.1.symm
    have hfe : f e.2 = powerSum lam e.2 := by simp [f, he2]
    rw [hfe]
  · intro hmob_eq n hn
    have hgf : ∀ m > 0, ∑ e ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius e.1 : ℂ) * f e.2 = g m := by
      intro m hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt hm
      have hcongr : ∑ e ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius e.1 : ℂ) * f e.2 =
          ∑ e ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius e.1 : ℂ) * powerSum lam e.2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he2 : e.2 ≠ 0 := by
          have hprod := Nat.mem_divisorsAntidiagonal.mp he
          intro h0; rw [h0, mul_zero] at hprod; exact hm0 hprod.1.symm
        have hfe : f e.2 = powerSum lam e.2 := by simp [f, he2]
        rw [hfe]
      rw [hcongr, ← hmob_eq m hm]
      simp [g, hm0]
    have hsum := hmob.mpr hgf n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    have hfn : f n = powerSum lam n := by simp [f, hn0]
    rw [hfn] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [g, hd0]
