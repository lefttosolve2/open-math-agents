import OMAStatements.S_mo_454384

-- Proof of mo-454384:
-- How does the number of connected components of the Neron model change in a family of abelian varieties?

namespace OMA.P_mo_454384

open OMA.S_mo_454384

private lemma not_dvd_pow_of_not_dvd {p a : ℕ} (hp : isPrime p) (hnd : ¬ p ∣ a) :
    ∀ k : ℕ, ¬ p ∣ a ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := hp.1; omega)
  | succ k ih =>
    intro h
    rw [pow_succ] at h
    rcases hp.2 _ _ h with h1 | h2
    · exact ih h1
    · exact hnd h2

private lemma hasPadicVal_add_mul_pow {p d M : ℕ} {x w : ℤ}
    (hx : hasPadicVal p x d) (hM : d + 1 ≤ M) :
    hasPadicVal p (x + (p : ℤ) ^ M * w) d := by
  constructor
  · rcases hx.1 with ⟨k₁, hk₁⟩
    rcases pow_dvd_pow (p : ℤ) (by omega : d ≤ M) with ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂ * w, by rw [hk₁, hk₂]; ring⟩
  · rintro ⟨k₁, hk₁⟩
    rcases pow_dvd_pow (p : ℤ) hM with ⟨k₂, hk₂⟩
    refine hx.2 ⟨k₁ - k₂ * w, ?_⟩
    calc
      x = x + (p : ℤ) ^ M * w - (p : ℤ) ^ M * w := by ring
      _ = (p : ℤ) ^ (d + 1) * k₁ - (p : ℤ) ^ (d + 1) * k₂ * w := by rw [hk₁, hk₂]
      _ = (p : ℤ) ^ (d + 1) * (k₁ - k₂ * w) := by ring

private lemma int_mul_pos_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha' : a = (a.toNat : ℤ) := by omega
  have hb' : b = (b.toNat : ℤ) := by omega
  have hnat : 0 < a.toNat * b.toNat := Nat.mul_pos (by omega) (by omega)
  rw [ha', hb']
  have hcast : (a.toNat : ℤ) * (b.toNat : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  omega

private lemma int_mul_le_mul_of_nonneg {a b c d : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    a * b ≤ c * d := by
  have ha' : a = (a.toNat : ℤ) := by omega
  have hb' : b = (b.toNat : ℤ) := by omega
  have hc' : c = (c.toNat : ℤ) := by omega
  have hd' : d = (d.toNat : ℤ) := by omega
  have hnat : a.toNat * b.toNat ≤ c.toNat * d.toNat :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [ha', hb', hc', hd']
  have h1 : (a.toNat : ℤ) * (b.toNat : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) := by push_cast; rfl
  have h2 : (c.toNat : ℤ) * (d.toNat : ℤ) = ((c.toNat * d.toNat : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, h2]
  omega

private lemma int_sq_nonneg (x : ℤ) : 0 ≤ x ^ 2 := by
  have hcases : 0 ≤ x ∨ 0 ≤ -x := by omega
  rcases hcases with hx | hnx
  · have h := int_mul_le_mul_of_nonneg (le_refl 0) (le_refl 0) hx hx
    have hEq : x ^ 2 = x * x := by ring
    omega
  · have h := int_mul_le_mul_of_nonneg (le_refl 0) (le_refl 0) hnx hnx
    have hEq : x ^ 2 = (-x) * (-x) := by ring
    omega

private lemma part1_compact_bound (i : ℤ) (vN vD : ℕ) (h : i ≤ (vN : ℤ) - (vD : ℤ)) :
    multCompOrder vN vD ≤ neronCompactBound i ∧
    (∀ c : ℤ, c ≤ 4 → c ≤ neronCompactBound i) := by
  unfold multCompOrder neronCompactBound
  constructor
  · omega
  · intro c hc
    omega

private lemma part2_unbounded_family (p : ℕ) (hp : isPrime p) (hp5 : 5 ≤ p)
    (m : ℕ) (hm : 1 ≤ m) :
    weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) ∧
    weierstrassDisc (-3) (2 + (p : ℤ) ^ m) ≠ 0 ∧
    hasPadicVal p (weierstrassDisc (-3) (2 + (p : ℤ) ^ m)) m ∧
    hasPadicVal p (jNum (-3)) 0 ∧
    multCompOrder 0 m = (m : ℤ) := by
  have hdisc : weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by
    unfold weierstrassDisc
    ring
  have hnd2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd4 : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd27 : ¬ p ∣ 27 := by
    have h27 : (27 : ℕ) = 3 ^ 3 := by norm_num
    rw [h27]
    exact not_dvd_pow_of_not_dvd hp hnd3 3
  have hnd6912 : ¬ p ∣ 6912 := by
    have h6912 : (6912 : ℕ) = 2 ^ 8 * 27 := by norm_num
    rw [h6912]
    intro h
    rcases hp.2 _ _ h with h1 | h2
    · exact not_dvd_pow_of_not_dvd hp hnd2 8 h1
    · exact hnd27 h2
  have hnd_4pm : ¬ p ∣ (4 + p ^ m) := by
    intro h
    have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
    exact hnd4 ((Nat.dvd_add_left hpm).mp h)
  refine ⟨hdisc, ?_, ?_, ?_, ?_⟩
  · rw [hdisc]
    have hpos : 0 < 27 * p ^ m * (4 + p ^ m) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega)
    have hcast : (27 : ℤ) * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) =
        ((27 * p ^ m * (4 + p ^ m) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast]
    omega
  · rw [hdisc]
    constructor
    · exact ⟨27 * (4 + (p : ℤ) ^ m), by ring⟩
    · rintro ⟨k, hk⟩
      have hmul : (p : ℤ) ^ m * (27 * (4 + (p : ℤ) ^ m)) = (p : ℤ) ^ m * ((p : ℤ) * k) := by
        calc
          (p : ℤ) ^ m * (27 * (4 + (p : ℤ) ^ m)) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by ring
          _ = (p : ℤ) ^ (m + 1) * k := hk
          _ = (p : ℤ) ^ m * ((p : ℤ) * k) := by rw [pow_succ]; ring
      have hpm_ne : (p : ℤ) ^ m ≠ 0 := pow_ne_zero m (by omega)
      have hdiv_z : (p : ℤ) ∣ ((27 * (4 + p ^ m) : ℕ) : ℤ) := by
        refine ⟨k, ?_⟩
        have hEq := mul_left_cancel₀ hpm_ne hmul
        push_cast
        exact hEq
      have hdiv_n : p ∣ 27 * (4 + p ^ m) := Int.ofNat_dvd.mp hdiv_z
      rcases hp.2 _ _ hdiv_n with h1 | h2
      · exact hnd27 h1
      · exact hnd_4pm h2
  · constructor
    · simp
    · rintro ⟨k, hk⟩
      rw [pow_one] at hk
      have hj : jNum (-3) = -((6912 * 27 : ℕ) : ℤ) := by
        unfold jNum
        norm_num
      rw [hj] at hk
      have hdiv_pos : (p : ℤ) ∣ ((6912 * 27 : ℕ) : ℤ) := by
        refine ⟨-k, ?_⟩
        calc
          ((6912 * 27 : ℕ) : ℤ) = -(-((6912 * 27 : ℕ) : ℤ)) := by ring
          _ = -((p : ℤ) * k) := by rw [hk]
          _ = (p : ℤ) * (-k) := by ring
      have hdiv_n : p ∣ 6912 * 27 := Int.ofNat_dvd.mp hdiv_pos
      rcases hp.2 _ _ hdiv_n with h1 | h2
      · exact hnd6912 h1
      · exact hnd27 h2
  · unfold multCompOrder
    omega

private lemma part3_ultrametric_local_constancy
    (p : ℕ) (a₀ b₀ u v : ℤ) (d r M : ℕ) :
    (hasPadicVal p (weierstrassDisc a₀ b₀) d → hasPadicVal p (jNum a₀) r →
      d + 1 ≤ M → r + 1 ≤ M →
      hasPadicVal p (weierstrassDisc (a₀ + (p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
      hasPadicVal p (jNum (a₀ + (p : ℤ) ^ M * u)) r) ∧
    (hasPadicVal p (weierstrassDisc 0 b₀) d → d + 1 ≤ M →
      hasPadicVal p (weierstrassDisc ((p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
      (p : ℤ) ^ (3 * M) ∣ jNum ((p : ℤ) ^ M * u) ∧
      d < 3 * M) := by
  have hdisc_exp : ∀ x₀ y₀ : ℤ,
      weierstrassDisc (x₀ + (p : ℤ) ^ M * u) (y₀ + (p : ℤ) ^ M * v) =
        weierstrassDisc x₀ y₀ +
          (p : ℤ) ^ M *
            (12 * x₀ ^ 2 * u + 12 * x₀ * (p : ℤ) ^ M * u ^ 2 +
              4 * ((p : ℤ) ^ M) ^ 2 * u ^ 3 +
              54 * y₀ * v + 27 * (p : ℤ) ^ M * v ^ 2) := by
    intro x₀ y₀
    unfold weierstrassDisc
    ring
  constructor
  · intro hd hr hMd hMr
    constructor
    · rw [hdisc_exp a₀ b₀]
      exact hasPadicVal_add_mul_pow hd hMd
    · have hj_exp : jNum (a₀ + (p : ℤ) ^ M * u) =
          jNum a₀ +
            (p : ℤ) ^ M *
              (6912 * (3 * a₀ ^ 2 * u + 3 * a₀ * (p : ℤ) ^ M * u ^ 2 +
                ((p : ℤ) ^ M) ^ 2 * u ^ 3)) := by
        unfold jNum
        ring
      rw [hj_exp]
      exact hasPadicVal_add_mul_pow hr hMr
  · intro hd hMd
    refine ⟨?_, ?_, by omega⟩
    · have h0 : (p : ℤ) ^ M * u = 0 + (p : ℤ) ^ M * u := (zero_add _).symm
      rw [h0, hdisc_exp 0 b₀]
      exact hasPadicVal_add_mul_pow hd hMd
    · refine ⟨6912 * u ^ 3, ?_⟩
      unfold jNum
      rw [mul_pow, ← pow_mul, Nat.mul_comm M 3]
      ring

private lemma part4_abelian_monodromy :
    (∀ (m11 m12 m22 : ℤ), 0 < m11 → 0 < monodromyDet2 m11 m12 m22 →
      0 < m22 ∧
      1 ≤ monodromyDet2 m11 m12 m22 ∧
      monodromyDet2 m11 m12 m22 ≤ m11 * m22 ∧
      (monodromyDet2 m11 m12 m22 = m11 * m22 ↔ m12 = 0) ∧
      (∀ B : ℤ, m11 ≤ B → m22 ≤ B → monodromyDet2 m11 m12 m22 ≤ B ^ 2)) ∧
    (∀ (m11 m12 m22 u11 u12 u21 u22 : ℤ),
      (u11 * u22 - u12 * u21 = 1 ∨ u11 * u22 - u12 * u21 = -1) →
      monodromyDet2 (cong11 m11 m12 m22 u11 u21)
        (cong12 m11 m12 m22 u11 u12 u21 u22)
        (cong22 m11 m12 m22 u12 u22) = monodromyDet2 m11 m12 m22) ∧
    (∀ m : ℤ, 1 ≤ m →
      monodromyDet2 m 0 m = m ^ 2 ∧
      monodromyDet2 m (m - 1) m = 2 * m - 1 ∧
      0 < monodromyDet2 m 0 m ∧
      0 < monodromyDet2 m (m - 1) m ∧
      (2 ≤ m → monodromyDet2 m (m - 1) m < monodromyDet2 m 0 m)) ∧
    (∀ (g B : ℕ) (f : ℕ → ℕ), 1 ≤ B →
      (∀ k, k < g → 1 ≤ f k ∧ f k ≤ B) →
      1 ≤ prodNat f g ∧ prodNat f g ≤ B ^ g ∧ prodNat (fun _ => B) g = B ^ g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m11 m12 m22 hm11 hdet
    have hsq : 0 ≤ m12 ^ 2 := int_sq_nonneg m12
    have hprod_pos : 0 < m11 * m22 := by
      unfold monodromyDet2 at hdet
      omega
    have hm22 : 0 < m22 := by
      have hcases : 0 < m22 ∨ m22 ≤ 0 := by omega
      rcases hcases with hpos | hle
      · exact hpos
      · have hneg : 0 ≤ -m22 := by omega
        have hnonneg : 0 ≤ m11 * (-m22) := by
          have := int_mul_le_mul_of_nonneg (le_refl 0) (le_refl 0) (by omega : (0 : ℤ) ≤ m11) hneg
          simpa using this
        have hmul_le : m11 * m22 ≤ 0 := by
          have hEq : m11 * m22 = -(m11 * (-m22)) := by ring
          omega
        omega
    refine ⟨hm22, by omega, ?_, ?_, ?_⟩
    · unfold monodromyDet2
      omega
    · unfold monodromyDet2
      constructor
      · intro heq
        have h0 : m12 * m12 = 0 := by
          have : m12 ^ 2 = 0 := by omega
          simpa [sq] using this
        exact mul_self_eq_zero.mp h0
      · intro h0
        subst h0
        ring
    · intro B hm11B hm22B
      have hle : m11 * m22 ≤ B * B :=
        int_mul_le_mul_of_nonneg (by omega) (by omega) hm11B hm22B
      have hBsq : B ^ 2 = B * B := by ring
      unfold monodromyDet2
      omega
  · intro m11 m12 m22 u11 u12 u21 u22 hu
    have hfactor :
        monodromyDet2 (cong11 m11 m12 m22 u11 u21)
          (cong12 m11 m12 m22 u11 u12 u21 u22)
          (cong22 m11 m12 m22 u12 u22) =
          (u11 * u22 - u12 * u21) ^ 2 * monodromyDet2 m11 m12 m22 := by
      unfold monodromyDet2 cong11 cong12 cong22
      ring
    rw [hfactor]
    rcases hu with h1 | hm1
    · rw [h1]
      ring
    · rw [hm1]
      ring
  · intro m hm
    have h1 : monodromyDet2 m 0 m = m ^ 2 := by
      unfold monodromyDet2
      ring
    have h2 : monodromyDet2 m (m - 1) m = 2 * m - 1 := by
      unfold monodromyDet2
      ring
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · rw [h1, sq]
      exact int_mul_pos_of_pos (by omega) (by omega)
    · rw [h2]
      omega
    · intro hm2
      rw [h1, h2]
      have hdiff : m ^ 2 - (2 * m - 1) = (m - 1) * (m - 1) := by ring
      have hpos : 0 < (m - 1) * (m - 1) := int_mul_pos_of_pos (by omega) (by omega)
      omega
  · intro g B f hB hf
    induction g with
    | zero =>
      simp [prodNat]
    | succ g ih =>
      have ⟨h1, h2, h3⟩ := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
      have ⟨hfg1, hfgB⟩ := hf g (Nat.lt_succ_self g)
      refine ⟨?_, ?_, ?_⟩
      · simp only [prodNat]
        exact Nat.mul_pos h1 hfg1
      · simp only [prodNat, pow_succ]
        exact Nat.mul_le_mul h2 hfgB
      · simp only [prodNat, pow_succ, h3]

end OMA.P_mo_454384

theorem OMA.solution : type_of% @OMA.S_mo_454384.main := by
  exact ⟨OMA.P_mo_454384.part1_compact_bound,
    OMA.P_mo_454384.part2_unbounded_family,
    OMA.P_mo_454384.part3_ultrametric_local_constancy,
    OMA.P_mo_454384.part4_abelian_monodromy⟩
