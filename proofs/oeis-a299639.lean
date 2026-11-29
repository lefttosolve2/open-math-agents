import OMAStatements.S_oeis_a299639

/-!
# Proof of OEIS A299639

We prove that the record values `d (a n)` of the difference sequence
`d n = (cos (n + 1) + sin (n + 1)) - (cos n + sin n)` converge to `M = 2 * sqrt (1 - cos 1)`.

1. Using sum-to-product identities, `d n = M * cos (n + 1 / 2 + pi / 4)`.
2. Since `pi` is irrational (`irrational_pi`), `cos (n + 1 / 2 + pi / 4) < 1`, so `d n < M` for all `n`.
3. By pigeonhole on fractional parts of `j / (2 * pi)` and irrationality of `pi`, for any `N` and `eps > 0`
   there exists `m > N` with `M - eps < d m`.
4. Hence the record set `{m | a n < m ∧ d (a n) < d m}` is always nonempty, making `a` and `d ∘ a`
   strictly increasing, and for any `m0 > 0` the sequence `d (a n)` eventually reaches at least `d m0`,
   giving convergence to `M`.
-/

namespace OMA.P_oeis_a299639

open OMA.S_oeis_a299639

private noncomputable def M : ℝ := 2 * Real.sqrt (1 - Real.cos 1)

private lemma sin_half_pos : 0 < Real.sin (1 / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by norm_num)
  linarith [Real.pi_gt_three]

private lemma M_eq : M = 2 * Real.sqrt 2 * Real.sin (1 / 2) := by
  unfold M
  have h1 : 1 - Real.cos 1 = 2 * Real.sin (1 / 2) ^ 2 := by
    have hc : Real.cos 1 = 1 - 2 * Real.sin (1 / 2) ^ 2 := by
      have := Real.cos_two_mul' (1 / 2 : ℝ)
      have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (1 / 2 : ℝ)
      linarith
    linarith
  rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt sin_half_pos)]
  ring

private lemma M_pos : 0 < M := by
  rw [M_eq]
  positivity [sin_half_pos]

private lemma d_eq (n : ℕ) :
    d n = M * Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) := by
  unfold d
  rw [M_eq]
  set x : ℝ := (n : ℝ) + 1 / 2
  have hx1 : (n : ℝ) + 1 = x + 1 / 2 := by dsimp [x]; ring
  have hx0 : (n : ℝ) = x - 1 / 2 := by dsimp [x]; ring
  rw [hx1, hx0]
  have h1 : Real.cos (x + 1 / 2) - Real.cos (x - 1 / 2) = -2 * Real.sin x * Real.sin (1 / 2) := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have h2 : Real.sin (x + 1 / 2) - Real.sin (x - 1 / 2) = 2 * Real.cos x * Real.sin (1 / 2) := by
    rw [Real.sin_add, Real.sin_sub]; ring
  have h3 : Real.cos (x + Real.pi / 4) = (Real.cos x - Real.sin x) * (Real.sqrt 2 / 2) := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [h3]
  calc Real.cos (x + 1 / 2) + Real.sin (x + 1 / 2) - (Real.cos (x - 1 / 2) + Real.sin (x - 1 / 2))
      = (Real.cos (x + 1 / 2) - Real.cos (x - 1 / 2)) +
        (Real.sin (x + 1 / 2) - Real.sin (x - 1 / 2)) := by ring
    _ = -2 * Real.sin x * Real.sin (1 / 2) + 2 * Real.cos x * Real.sin (1 / 2) := by rw [h1, h2]
    _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sin (1 / 2) * (Real.cos x - Real.sin x) := by
        rw [hsq]; ring
    _ = 2 * Real.sqrt 2 * Real.sin (1 / 2) * ((Real.cos x - Real.sin x) * (Real.sqrt 2 / 2)) := by
        ring

private lemma d_lt_M (n : ℕ) : d n < M := by
  rw [d_eq]
  have hle : Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) ≤ 1 := Real.cos_le_one _
  have hne : Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) ≠ 1 := by
    intro hcos
    have hsin : Real.sin ((n : ℝ) + 1 / 2 + Real.pi / 4) = 0 := by
      have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) + 1 / 2 + Real.pi / 4)
      rw [hcos] at hsc
      nlinarith
    rw [Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    have hne0 : (4 * k - 1 : ℤ) ≠ 0 := by omega
    have hne0R : (4 * (k : ℝ) - 1) ≠ 0 := by exact_mod_cast hne0
    let r : ℚ := ((4 * (n : ℤ) + 2 : ℤ) : ℚ) / ((4 * k - 1 : ℤ) : ℚ)
    have hpi : (r : ℝ) = Real.pi := by
      dsimp [r]
      push_cast
      rw [div_eq_iff hne0R]
      linarith
    exact irrational_pi ⟨r, hpi⟩
  have hlt : Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) < 1 := lt_of_le_of_ne hle hne
  nlinarith [M_pos]

private lemma exists_small_step {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (q : ℤ),
      0 < p ∧
      0 < |(p : ℝ) - (q : ℝ) * (2 * Real.pi)| ∧
      |(p : ℝ) - (q : ℝ) * (2 * Real.pi)| < δ := by
  set T : ℝ := 2 * Real.pi
  have hT : 0 < T := by positivity [Real.pi_pos]
  set K : ℕ := Nat.floor (T / δ) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_gt : T / δ < (K : ℝ) := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (T / δ)
  have hTK : T / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hK_pos_R]
    have := (div_lt_iff₀ hδ).mp hK_gt
    linarith
  let f : Fin (K + 1) → Fin K := fun j =>
    ⟨Nat.floor (Int.fract ((j.val : ℝ) / T) * (K : ℝ)), by
      apply (Nat.floor_lt (by positivity [Int.fract_nonneg ((j.val : ℝ) / T)])).mpr
      have hfr := Int.fract_lt_one ((j.val : ℝ) / T)
      nlinarith⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  suffices h : ∀ a b : Fin (K + 1), a.val < b.val → f a = f b →
      ∃ (p : ℕ) (q : ℤ),
        0 < p ∧
        0 < |(p : ℝ) - (q : ℝ) * T| ∧
        |(p : ℝ) - (q : ℝ) * T| < δ by
    rcases hlt_or with h1 | h2
    · exact h i j h1 hfeq
    · exact h j i h2 hfeq.symm
  intro a b hab hfab
  have hfl : Nat.floor (Int.fract ((a.val : ℝ) / T) * (K : ℝ)) =
      Nat.floor (Int.fract ((b.val : ℝ) / T) * (K : ℝ)) := congrArg Fin.val hfab
  set m : ℕ := Nat.floor (Int.fract ((a.val : ℝ) / T) * (K : ℝ))
  have ha1 : (m : ℝ) ≤ Int.fract ((a.val : ℝ) / T) * (K : ℝ) :=
    Nat.floor_le (by positivity [Int.fract_nonneg ((a.val : ℝ) / T)])
  have ha2 : Int.fract ((a.val : ℝ) / T) * (K : ℝ) < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb1 : (m : ℝ) ≤ Int.fract ((b.val : ℝ) / T) * (K : ℝ) := by
    rw [hfl]
    exact Nat.floor_le (by positivity [Int.fract_nonneg ((b.val : ℝ) / T)])
  have hb2 : Int.fract ((b.val : ℝ) / T) * (K : ℝ) < (m : ℝ) + 1 := by
    rw [hfl]
    exact Nat.lt_floor_add_one _
  have hdiffK : |Int.fract ((b.val : ℝ) / T) - Int.fract ((a.val : ℝ) / T)| * (K : ℝ) < 1 := by
    rw [← abs_of_pos hK_pos_R, ← abs_mul, sub_mul]
    rw [abs_lt]
    constructor <;> linarith
  have hdiff : |Int.fract ((b.val : ℝ) / T) - Int.fract ((a.val : ℝ) / T)| < 1 / (K : ℝ) := by
    rw [lt_div_iff₀ hK_pos_R]
    exact hdiffK
  set p : ℕ := b.val - a.val
  set q : ℤ := ⌊(b.val : ℝ) / T⌋ - ⌊(a.val : ℝ) / T⌋
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hab
  have hp_cast : (p : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
    simp [p, Nat.cast_sub (le_of_lt hab)]
  have hrel : (p : ℝ) - (q : ℝ) * T =
      (Int.fract ((b.val : ℝ) / T) - Int.fract ((a.val : ℝ) / T)) * T := by
    rw [hp_cast]
    simp only [q, Int.cast_sub, Int.fract]
    field_simp [ne_of_gt hT]
    ring
  have hne : (p : ℝ) - (q : ℝ) * T ≠ 0 := by
    intro h0
    have hq0 : q ≠ 0 := by
      intro hq
      rw [hq, Int.cast_zero, zero_mul, sub_zero] at h0
      exact ne_of_gt (Nat.cast_pos.mpr hp_pos) h0
    have h2q0 : (2 * (q : ℝ)) ≠ 0 := by
      have : (2 * q : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    let r : ℚ := ((p : ℤ) : ℚ) / ((2 * q : ℤ) : ℚ)
    have hpi : (r : ℝ) = Real.pi := by
      dsimp [r]
      push_cast
      rw [div_eq_iff h2q0]
      simp only [T] at h0
      linarith
    exact irrational_pi ⟨r, hpi⟩
  refine ⟨p, q, hp_pos, abs_pos.mpr hne, ?_⟩
  rw [hrel, abs_mul, abs_of_pos hT]
  calc |Int.fract ((b.val : ℝ) / T) - Int.fract ((a.val : ℝ) / T)| * T
      < (1 / (K : ℝ)) * T := by nlinarith
    _ = T / (K : ℝ) := by ring
    _ < δ := hTK

private lemma exists_d_gt (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, N < m ∧ M - ε < d m := by
  set δ : ℝ := min 1 (ε / M)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε M_pos)
  obtain ⟨p, q, hp_pos, hα_pos, hα_lt⟩ := exists_small_step hδ
  set T : ℝ := 2 * Real.pi
  have hT : 0 < T := by positivity [Real.pi_pos]
  set α : ℝ := (p : ℝ) - (q : ℝ) * T
  set x0 : ℝ := (N + 1 : ℝ) + 1 / 2 + Real.pi / 4
  have h_exist_tk : ∃ (t : ℕ) (k : ℤ), |x0 + (t : ℝ) * α - (k : ℝ) * T| < δ := by
    rcases lt_or_gt_of_ne (abs_pos.mp hα_pos) with hα_neg | hα_gt
    · set k : ℤ := ⌊x0 / T⌋ - 1
      have hk_lt : (k : ℝ) * T < x0 := by
        have hfl := Int.floor_le (x0 / T)
        have h1 : (k : ℝ) < x0 / T := by
          simp only [k, Int.cast_sub, Int.cast_one]
          linarith
        exact (lt_div_iff₀ hT).mp h1
      have hex : ∃ t : ℕ, x0 + (t : ℝ) * α ≤ (k : ℝ) * T := by
        obtain ⟨t, ht⟩ := exists_nat_gt ((x0 - (k : ℝ) * T) / (-α))
        refine ⟨t, ?_⟩
        have hpos : 0 < -α := neg_pos.mpr hα_neg
        have := (div_lt_iff₀ hpos).mp ht
        linarith
      classical
      set t : ℕ := Nat.find hex
      have ht : x0 + (t : ℝ) * α ≤ (k : ℝ) * T := Nat.find_spec hex
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
        rw [ht0] at ht
        simp at ht
        linarith
      have hprev : ¬ (x0 + ((t - 1 : ℕ) : ℝ) * α ≤ (k : ℝ) * T) :=
        Nat.find_min hex (Nat.sub_lt ht_pos Nat.one_pos)
      push Not at hprev
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht_pos, Nat.cast_one]
      rw [hcast] at hprev
      refine ⟨t, k, ?_⟩
      rw [abs_lt]
      have hα_abs : -α < δ := by rwa [abs_of_neg hα_neg] at hα_lt
      constructor <;> linarith
    · set k : ℤ := ⌊x0 / T⌋ + 1
      have hk_gt : x0 < (k : ℝ) * T := by
        have hfl := Int.lt_floor_add_one (x0 / T)
        have h1 : x0 / T < (k : ℝ) := by
          simp only [k, Int.cast_add, Int.cast_one]
          linarith
        exact (div_lt_iff₀ hT).mp h1
      have hex : ∃ t : ℕ, (k : ℝ) * T ≤ x0 + (t : ℝ) * α := by
        obtain ⟨t, ht⟩ := exists_nat_gt (((k : ℝ) * T - x0) / α)
        refine ⟨t, ?_⟩
        have := (div_lt_iff₀ hα_gt).mp ht
        linarith
      classical
      set t : ℕ := Nat.find hex
      have ht : (k : ℝ) * T ≤ x0 + (t : ℝ) * α := Nat.find_spec hex
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
        rw [ht0] at ht
        simp at ht
        linarith
      have hprev : ¬ ((k : ℝ) * T ≤ x0 + ((t - 1 : ℕ) : ℝ) * α) :=
        Nat.find_min hex (Nat.sub_lt ht_pos Nat.one_pos)
      push Not at hprev
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht_pos, Nat.cast_one]
      rw [hcast] at hprev
      refine ⟨t, k, ?_⟩
      rw [abs_lt]
      have hα_abs : α < δ := by rwa [abs_of_pos hα_gt] at hα_lt
      constructor <;> linarith
  obtain ⟨t, k, hu_lt⟩ := h_exist_tk
  set m : ℕ := N + 1 + t * p
  set u : ℝ := x0 + (t : ℝ) * α - (k : ℝ) * T
  have hm_gt : N < m := by omega
  have harg : (m : ℝ) + 1 / 2 + Real.pi / 4 = u + ((k + (t : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [m, u, x0, α, T]
    push_cast
    ring
  have hcos : Real.cos ((m : ℝ) + 1 / 2 + Real.pi / 4) = Real.cos u := by
    rw [harg, Real.cos_add_int_mul_two_pi]
  have h1sub : 1 - Real.cos u ≤ u ^ 2 / 2 := by
    have hc : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      linarith
    have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
      exact sq_le_sq.mpr (by simpa [abs_abs] using hsin)
    linarith
  have hu_le1 : |u| ≤ 1 := le_of_lt (lt_of_lt_of_le hu_lt (min_le_left _ _))
  have hu_lt_eps : |u| < ε / M := lt_of_lt_of_le hu_lt (min_le_right _ _)
  have hu2 : u ^ 2 / 2 < ε / M := by
    have h1 : u ^ 2 ≤ |u| := by
      rw [← sq_abs u]
      nlinarith [abs_nonneg u]
    nlinarith [abs_nonneg u]
  have hcos_gt : 1 - ε / M < Real.cos u := by linarith
  refine ⟨m, hm_gt, ?_⟩
  rw [d_eq, hcos]
  have hmul : M * (1 - ε / M) < M * Real.cos u :=
    mul_lt_mul_of_pos_left hcos_gt M_pos
  have hsimp : M * (1 - ε / M) = M - ε := by
    field_simp [ne_of_gt M_pos]
  linarith

private lemma a_step (n : ℕ) : a n < a (n + 1) ∧ d (a n) < d (a (n + 1)) := by
  have hne : {m : ℕ | a n < m ∧ d (a n) < d m}.Nonempty := by
    obtain ⟨m, hm1, hm2⟩ := exists_d_gt (a n) (sub_pos.mpr (d_lt_M (a n)))
    exact ⟨m, hm1, by linarith⟩
  exact Nat.sInf_mem hne

private lemma a_strictMono : StrictMono a :=
  strictMono_nat_of_lt_succ (fun n => (a_step n).1)

private lemma da_strictMono : StrictMono (fun n => d (a n)) :=
  strictMono_nat_of_lt_succ (fun n => (a_step n).2)

private lemma exists_da_ge {m0 : ℕ} (hm0 : 0 < m0) : ∃ n : ℕ, d m0 ≤ d (a n) := by
  by_contra h
  push Not at h
  have hlt : ∀ n : ℕ, a n < m0 := by
    intro n
    induction n with
    | zero => simpa [a] using hm0
    | succ k ih =>
      have hmem : m0 ∈ {m : ℕ | a k < m ∧ d (a k) < d m} := ⟨ih, h k⟩
      have hle : a (k + 1) ≤ m0 := Nat.sInf_le hmem
      have hne : a (k + 1) ≠ m0 := by
        intro heq
        have := h (k + 1)
        rw [heq] at this
        exact lt_irrefl _ this
      exact lt_of_le_of_ne hle hne
  have hle_id : m0 ≤ a m0 := a_strictMono.id_le m0
  linarith [hlt m0]

end OMA.P_oeis_a299639

theorem OMA.solution : type_of% @OMA.S_oeis_a299639.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m0, hm0_pos, hm0_gt⟩ := OMA.P_oeis_a299639.exists_d_gt 0 hε
  obtain ⟨N, hN⟩ := OMA.P_oeis_a299639.exists_da_ge hm0_pos
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : OMA.S_oeis_a299639.d (OMA.S_oeis_a299639.a N) ≤
      OMA.S_oeis_a299639.d (OMA.S_oeis_a299639.a n) :=
    OMA.P_oeis_a299639.da_strictMono.monotone hn
  have h2 : OMA.S_oeis_a299639.d (OMA.S_oeis_a299639.a n) <
      2 * Real.sqrt (1 - Real.cos 1) :=
    OMA.P_oeis_a299639.d_lt_M (OMA.S_oeis_a299639.a n)
  have hM : OMA.P_oeis_a299639.M = 2 * Real.sqrt (1 - Real.cos 1) := rfl
  constructor <;> linarith
