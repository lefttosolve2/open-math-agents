import OMAStatements.S_mo_167442
import Mathlib

/-!
All five parts are direct verifications.  The only parts needing some work are the
multiplicativity of the Hyodo-Kato lift (the recursive Cauchy sum is rewritten as a sum over
`Finset.range`, and the sum over `range (p q + 1)` is reindexed along `i ↦ p i`) and the two
obstructions, which both reduce to: `p * p ^ q = 1` makes `p` a unit.
-/

open OMA.S_mo_167442 in
theorem OMA.solution : type_of% @OMA.S_mo_167442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k _ φ hφ
    have hgen : ∀ m : ℕ, 1 ≤ m → isLogPointEndo φ (scaledLogFrob p m) := by
      intro m hm
      refine ⟨?_, ?_, ?_⟩
      · show (((1 : kˣ) ^ p, m * 0) : kˣ × ℕ) = ((1 : kˣ), 0)
        rw [one_pow, mul_zero]
      · intro x y
        show (((x.1 * y.1) ^ p, m * (x.2 + y.2)) : kˣ × ℕ) =
          (x.1 ^ p * y.1 ^ p, m * x.2 + m * y.2)
        rw [mul_pow, mul_add]
      · intro x
        show (if m * x.2 = 0 then (((x.1 ^ p : kˣ)) : k) else 0) =
          φ (if x.2 = 0 then (x.1 : k) else 0)
        rw [hφ]
        by_cases h : x.2 = 0
        · rw [if_pos h, if_pos (show m * x.2 = 0 by rw [h, mul_zero])]
          exact Units.val_pow_eq_pow_val _ _
        · have h' : m * x.2 ≠ 0 := Nat.mul_ne_zero (by omega) h
          rw [if_neg h, if_neg h', zero_pow (show p ≠ 0 by omega)]
    refine ⟨hgen, hgen 1 le_rfl, hgen p (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · rintro h01 ⟨_, _, h3⟩
      have h := h3 ((1 : kˣ), 1)
      have h' : ((((1 : kˣ) ^ p : kˣ)) : k) = φ 0 := h
      rw [one_pow, Units.val_one, map_zero] at h'
      exact h01 h'.symm
    · exact fun x => Nat.one_mul x.2
    · exact fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
    · rintro ⟨n, hn⟩
      have := Nat.dvd_one.mp ⟨n, hn.symm⟩
      omega
    · intro h
      have h2 : 1 * 1 = p * 1 := congrArg Prod.snd h
      omega
  · intro p hp W _ σ
    refine ⟨map_natCast σ p, ?_, ?_, ?_⟩
    · intro f₁ f₂ h1 h2
      funext x
      exact Subtype.ext ((h1 x).trans (h2 x).symm)
    · intro k _ π φ hφ hπ u n
      constructor
      · have e : σ ((u : W) * (p : W) ^ n) = σ (u : W) * (p : W) ^ n := by
          rw [map_mul, map_pow, map_natCast]
        exact e
      · have e : π (σ (u : W)) = (π (u : W)) ^ p := by rw [hπ, hφ]
        have e2 : Units.map π.toMonoidHom (Units.map σ.toMonoidHom u) =
            (Units.map π.toMonoidHom u) ^ p :=
          Units.ext (e.trans (Units.val_pow_eq_pow_val (Units.map π.toMonoidHom u) p).symm)
        show ((Units.map π.toMonoidHom (Units.map σ.toMonoidHom u), n) : kˣ × ℕ) =
          ((Units.map π.toMonoidHom u) ^ p, 1 * n)
        rw [e2, Nat.one_mul]
    · rintro hd hp0 hpu ⟨u, hu⟩
      have _ : IsDomain W := hd
      rw [map_natCast] at hu
      have hpp : (p : W) ^ p = (p : W) * (p : W) ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ p by omega)]
      have e : (p : W) * ((u : W) * (p : W) ^ (p - 1)) = (p : W) * 1 := by
        rw [mul_one]
        calc (p : W) * ((u : W) * (p : W) ^ (p - 1))
            = (u : W) * ((p : W) * (p : W) ^ (p - 1)) := by ring
          _ = (p : W) := by rw [← hpp]; exact hu.symm
      have e1 := mul_left_cancel₀ hp0 e
      obtain ⟨q, hq⟩ : ∃ q, p - 1 = q + 1 := ⟨p - 2, by omega⟩
      rw [hq, pow_succ] at e1
      have e2 : (p : W) * ((u : W) * (p : W) ^ q) = 1 := by
        rw [← e1]
        ring
      exact hpu (IsUnit.of_mul_eq_one _ e2)
  · intro d p hd hp
    refine ⟨?_, ?_, ?_⟩
    · intro g
      constructor
      · intro h n
        have h2 : p * n = g n := congrFun (h n) ⟨0, by omega⟩
        exact h2.symm
      · intro h n
        funext i
        show p * n = g n
        rw [h n]
    · intro n
      rfl
    · intro h
      have h2 : p * 1 = 1 := congrFun h ⟨0, by omega⟩
      omega
  · intro p hp W _ σ
    have hp0 : 0 < p := by omega
    have hcs : ∀ (f g : ℕ → W) (n k : ℕ),
        cauchySum f g n k = ∑ i ∈ Finset.range (k + 1), f i * g (n - i) := by
      intro f g n k
      induction k with
      | zero =>
        show f 0 * g n = ∑ i ∈ Finset.range 1, f i * g (n - i)
        simp
      | succ k ih =>
        show cauchySum f g n k + f (k + 1) * g (n - (k + 1)) = _
        rw [ih, Finset.sum_range_succ _ (k + 1)]
    have het : ∀ (h : ℕ → W) (a : W) (d : ℕ),
        evalTrunc h a d = ∑ j ∈ Finset.range (d + 1), h j * a ^ j := by
      intro h a d
      induction d with
      | zero =>
        show h 0 = ∑ j ∈ Finset.range 1, h j * a ^ j
        simp
      | succ d ih =>
        show evalTrunc h a d + h (d + 1) * a ^ (d + 1) = _
        rw [ih, Finset.sum_range_succ _ (d + 1)]
    have hconst : ∀ c : W, hkFrob σ p (constSeries c) = constSeries (σ c) := by
      intro c
      funext m
      show (if p ∣ m then σ (if m / p = 0 then c else 0) else 0) = if m = 0 then σ c else 0
      by_cases hm : m = 0
      · subst hm
        simp
      · by_cases hd : p ∣ m
        · have hle := Nat.le_of_dvd (by omega) hd
          have hne : m / p ≠ 0 := (Nat.div_pos hle hp0).ne'
          rw [if_pos hd, if_neg hne, map_zero, if_neg hm]
        · rw [if_neg hd, if_neg hm]
    have htp : ∀ n : ℕ, hkFrob σ p (tPow n) = tPow (p * n) := by
      intro n
      funext m
      show (if p ∣ m then σ (if m / p = n then 1 else 0) else 0) = if m = p * n then 1 else 0
      by_cases hd : p ∣ m
      · obtain ⟨c, rfl⟩ := hd
        rw [if_pos (dvd_mul_right p c), Nat.mul_div_cancel_left c hp0]
        by_cases hc : c = n
        · rw [if_pos hc, if_pos (show p * c = p * n by rw [hc]), map_one]
        · rw [if_neg hc,
            if_neg (show ¬ (p * c = p * n) from fun h => hc (Nat.eq_of_mul_eq_mul_left hp0 h)),
            map_zero]
      · rw [if_neg hd,
          if_neg (show ¬ (m = p * n) from fun h => hd (h ▸ dvd_mul_right p n))]
    refine ⟨?_, ?_, hconst, ?_, ?_, htp, ?_⟩
    · rw [hconst, map_zero]
    · rw [hconst, map_one]
    · intro f g
      funext m
      show (if p ∣ m then σ (f (m / p) + g (m / p)) else 0) =
        (if p ∣ m then σ (f (m / p)) else 0) + (if p ∣ m then σ (g (m / p)) else 0)
      by_cases hd : p ∣ m
      · simp only [if_pos hd, map_add]
      · simp only [if_neg hd, add_zero]
    · intro f g
      funext m
      show (if p ∣ m then σ (cauchySum f g (m / p) (m / p)) else 0) =
        cauchySum (hkFrob σ p f) (hkFrob σ p g) m m
      by_cases hd : p ∣ m
      · obtain ⟨q, rfl⟩ := hd
        rw [if_pos (dvd_mul_right p q), Nat.mul_div_cancel_left q hp0, hcs, hcs, map_sum]
        have hsub : (Finset.range (q + 1)).image (fun i => p * i) ⊆
            Finset.range (p * q + 1) := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have hi' := Finset.mem_range.mp hi
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.mul_le_mul_left p (show i ≤ q by omega)))
        have hz : ∀ j ∈ Finset.range (p * q + 1),
            j ∉ (Finset.range (q + 1)).image (fun i => p * i) →
            hkFrob σ p f j * hkFrob σ p g (p * q - j) = 0 := by
          intro j hj hnot
          by_cases h1 : p ∣ j
          · exfalso
            obtain ⟨i, rfl⟩ := h1
            apply hnot
            refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
            have hlt := Finset.mem_range.mp hj
            have hle : i ≤ q := Nat.le_of_mul_le_mul_left (show p * i ≤ p * q by omega) hp0
            omega
          · show (if p ∣ j then σ (f (j / p)) else 0) * hkFrob σ p g (p * q - j) = 0
            rw [if_neg h1, zero_mul]
        rw [← Finset.sum_subset hsub hz,
          Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
        apply Finset.sum_congr rfl
        intro i hi
        show σ (f i * g (q - i)) =
          (if p ∣ p * i then σ (f (p * i / p)) else 0) *
            (if p ∣ p * q - p * i then σ (g ((p * q - p * i) / p)) else 0)
        rw [← mul_tsub, if_pos (dvd_mul_right p i), if_pos (dvd_mul_right p (q - i)),
          Nat.mul_div_cancel_left i hp0, Nat.mul_div_cancel_left (q - i) hp0, map_mul]
      · rw [if_neg hd, hcs]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        show (if p ∣ j then σ (f (j / p)) else 0) *
          (if p ∣ m - j then σ (g ((m - j) / p)) else 0) = 0
        by_cases h1 : p ∣ j
        · by_cases h2 : p ∣ m - j
          · exfalso
            have h3 := Nat.dvd_add h1 h2
            rw [show j + (m - j) = m by omega] at h3
            exact hd h3
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    · intro hd hp0' hpu
      have _ : IsDomain W := hd
      rw [htp 1, het]
      have hval : ∑ j ∈ Finset.range (p + 1),
          seriesAdd (tPow (p * 1)) (constSeries (-(p : W))) j * (p : W) ^ j =
          (p : W) ^ p - (p : W) := by
        rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
        · show ((if 0 = p * 1 then (1 : W) else 0) + (if (0 : ℕ) = 0 then -(p : W) else 0)) *
              (p : W) ^ 0 +
            ((if p = p * 1 then (1 : W) else 0) + (if p = 0 then -(p : W) else 0)) *
              (p : W) ^ p = (p : W) ^ p - (p : W)
          rw [if_neg (show ¬ (0 = p * 1) by omega), if_pos rfl,
            if_pos (show p = p * 1 by omega), if_neg (show ¬ (p = 0) by omega)]
          ring
        · intro j hj hj0
          have hj' := Finset.mem_range.mp hj
          show ((if j = p * 1 then (1 : W) else 0) + (if j = 0 then -(p : W) else 0)) *
            (p : W) ^ j = 0
          rw [if_neg (show ¬ (j = p * 1) by omega), if_neg hj0, add_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_range.mpr hp0) h
      rw [hval]
      intro h0
      have e : (p : W) * (p : W) ^ (p - 1) = (p : W) * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ p by omega), mul_one]
        exact sub_eq_zero.mp h0
      have e1 := mul_left_cancel₀ hp0' e
      obtain ⟨q, hq⟩ : ∃ q, p - 1 = q + 1 := ⟨p - 2, by omega⟩
      rw [hq, pow_succ'] at e1
      exact hpu (IsUnit.of_mul_eq_one _ e1)
  · intro p hp
    refine ⟨by omega, fun h => ?_⟩
    rcases Int.isUnit_iff.mp h with h | h <;> omega
