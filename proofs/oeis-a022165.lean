import OMAStatements.S_oeis_a022165

namespace OMA.S_oeis_a022165

open PowerSeries Classical

/-- `α = 3 + sqrt 5`, the Beatty conjugate of `h = sqrt 5 - 1`. -/
noncomputable def α : ℝ := 3 + Real.sqrt 5

/-- `β = 3 - sqrt 5`, the Galois conjugate of `α`. -/
noncomputable def β : ℝ := 3 - Real.sqrt 5

lemma sqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt5_lt : Real.sqrt 5 < 9 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

lemma h_gt_one : 1 < h := by unfold h; linarith [sqrt5_gt]
lemma h_pos : 0 < h := by linarith [h_gt_one]

lemma α_gt_five : 5 < α := by unfold α; linarith [sqrt5_gt]
lemma α_pos : 0 < α := by linarith [α_gt_five]

lemma β_pos : 0 < β := by unfold β; linarith [sqrt5_lt]
lemma β_lt_one : β < 1 := by unfold β; linarith [sqrt5_gt]

lemma inv_h_add_inv_α : h⁻¹ + α⁻¹ = 1 := by
  have hh := h_pos.ne'
  have hα := α_pos.ne'
  rw [inv_add_inv hh hα, div_eq_one_iff_eq (mul_ne_zero hh hα)]
  unfold h α
  nlinarith [sqrt5_sq]

/-- `sqrt 5` is not rational: for `p, q : ℕ` with `q ≠ 0`, `p^2 ≠ 5 * q^2`. -/
lemma sq_ne_five_mul_sq (p q : ℕ) (hq : q ≠ 0) : p ^ 2 ≠ 5 * q ^ 2 := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    intro heq
    have h5p2 : 5 ∣ p ^ 2 := ⟨q ^ 2, heq⟩
    have h5p : 5 ∣ p := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5p2)
    obtain ⟨p', rfl⟩ := h5p
    have hq2 : 5 * p' ^ 2 = q ^ 2 := by
      have : 5 * (5 * p' ^ 2) = 5 * q ^ 2 := by linarith
      omega
    have h5q : 5 ∣ q := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) ⟨p' ^ 2, hq2.symm⟩)
    obtain ⟨q', rfl⟩ := h5q
    have hq'0 : q' ≠ 0 := by omega
    have hq'lt : q' < 5 * q' := by omega
    have heq' : p' ^ 2 = 5 * q' ^ 2 := by
      have : 5 * p' ^ 2 = 5 * (5 * q' ^ 2) := by linarith
      omega
    exact ih q' hq'lt p' hq'0 heq'

lemma div_h_ne_nat (m k : ℕ) (hm : 1 ≤ m) : (m : ℝ) / h ≠ (k : ℝ) := by
  intro heq
  have hh := h_pos.ne'
  have hmul : (m : ℝ) = (k : ℝ) * (Real.sqrt 5 - 1) := by
    have := (div_eq_iff hh).mp heq
    simpa [h] using this
  have hk0 : k ≠ 0 := by
    intro hk; rw [hk] at hmul; simp at hmul; omega
  have hsq : ((m + k : ℕ) : ℝ) ^ 2 = 5 * ((k : ℕ) : ℝ) ^ 2 := by
    push_cast
    have : (m : ℝ) + (k : ℝ) = (k : ℝ) * Real.sqrt 5 := by linarith
    nlinarith [sqrt5_sq]
  have hnat : (m + k) ^ 2 = 5 * k ^ 2 := by exact_mod_cast hsq
  exact sq_ne_five_mul_sq (m + k) k hk0 hnat

lemma div_α_ne_nat (m k : ℕ) (hm : 1 ≤ m) : (m : ℝ) / α ≠ (k : ℝ) := by
  intro heq
  have hα := α_pos.ne'
  have hmul : (m : ℝ) = (k : ℝ) * (3 + Real.sqrt 5) := by
    have := (div_eq_iff hα).mp heq
    simpa [α] using this
  have hk0 : k ≠ 0 := by
    intro hk; rw [hk] at hmul; simp at hmul; omega
  have h3k : 3 * k ≤ m := by
    have : (3 : ℝ) * k ≤ m := by nlinarith [sqrt5_gt]
    exact_mod_cast this
  have hsq : ((m - 3 * k : ℕ) : ℝ) ^ 2 = 5 * ((k : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_sub h3k]; push_cast
    have : (m : ℝ) - 3 * (k : ℝ) = (k : ℝ) * Real.sqrt 5 := by linarith
    nlinarith [sqrt5_sq]
  have hnat : (m - 3 * k) ^ 2 = 5 * k ^ 2 := by exact_mod_cast hsq
  exact sq_ne_five_mul_sq (m - 3 * k) k hk0 hnat

/-- Beatty sum of floors: `⌊m / h⌋ + ⌊m / α⌋ = m - 1` for `m ≥ 1`. -/
lemma floor_sum (m : ℕ) (hm : 1 ≤ m) :
    Nat.floor ((m : ℝ) / h) + Nat.floor ((m : ℝ) / α) = m - 1 := by
  have hpos := h_pos
  have hα := α_pos
  have hsum : (m : ℝ) / h + (m : ℝ) / α = (m : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, inv_h_add_inv_α, mul_one]
  set p := Nat.floor ((m : ℝ) / h)
  set q := Nat.floor ((m : ℝ) / α)
  have hp1 : (p : ℝ) ≤ (m : ℝ) / h := Nat.floor_le (by positivity)
  have hp2 : (m : ℝ) / h < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq1 : (q : ℝ) ≤ (m : ℝ) / α := Nat.floor_le (by positivity)
  have hq2 : (m : ℝ) / α < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp_lt : (p : ℝ) < (m : ℝ) / h := lt_of_le_of_ne hp1 (div_h_ne_nat m p hm).symm
  have hq_lt : (q : ℝ) < (m : ℝ) / α := lt_of_le_of_ne hq1 (div_α_ne_nat m q hm).symm
  have h1 : (p + q : ℝ) < (m : ℝ) := by linarith
  have h2 : (m : ℝ) < (p + q : ℝ) + 2 := by linarith
  have h1' : p + q < m := by exact_mod_cast h1
  have h2' : m < p + q + 2 := by exact_mod_cast h2
  omega

lemma beattyA_iff (m : ℕ) (hm : 1 ≤ m) :
    (∃ k : ℕ, 1 ≤ k ∧ beattyA k = m) ↔
      Nat.floor (((m + 1 : ℕ) : ℝ) / h) = Nat.floor ((m : ℝ) / h) + 1 := by
  have hpos := h_pos
  have hgt := h_gt_one
  have hmono : Nat.floor ((m : ℝ) / h) ≤ Nat.floor (((m + 1 : ℕ) : ℝ) / h) :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by push_cast; linarith) hpos.le)
  have hdiff : Nat.floor (((m + 1 : ℕ) : ℝ) / h) ≤ Nat.floor ((m : ℝ) / h) + 1 := by
    have h1 : ((m + 1 : ℕ) : ℝ) / h < (m : ℝ) / h + 1 := by
      push_cast; rw [div_add_one hpos.ne']
      exact div_lt_div_of_pos_right (by linarith) hpos
    have h2 : (m : ℝ) / h < (Nat.floor ((m : ℝ) / h) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ((m + 1 : ℕ) : ℝ) / h < ((Nat.floor ((m : ℝ) / h) + 2 : ℕ) : ℝ) := by
      push_cast at h1 ⊢; linarith
    have h4 : Nat.floor (((m + 1 : ℕ) : ℝ) / h) < Nat.floor ((m : ℝ) / h) + 2 :=
      (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) hpos.le)).mpr h3
    omega
  constructor
  · rintro ⟨k, hk, hkm⟩
    unfold beattyA at hkm
    have hk1 : (m : ℝ) ≤ (k : ℝ) * h := by rw [← hkm]; exact Nat.floor_le (by positivity)
    have hk2 : (k : ℝ) * h < (m : ℝ) + 1 := by rw [← hkm]; exact Nat.lt_floor_add_one _
    have hlt1 : (m : ℝ) / h < (k : ℝ) := by
      have hle : (m : ℝ) / h ≤ (k : ℝ) := (div_le_iff₀ hpos).mpr hk1
      exact lt_of_le_of_ne hle (div_h_ne_nat m k hm)
    have hlt2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) / h := by
      push_cast; exact (lt_div_iff₀ hpos).mpr hk2
    have hfl1 : Nat.floor ((m : ℝ) / h) < k := (Nat.floor_lt (by positivity)).mpr hlt1
    have hfl2 : k ≤ Nat.floor (((m + 1 : ℕ) : ℝ) / h) := Nat.le_floor hlt2.le
    omega
  · intro heq
    set k := Nat.floor (((m + 1 : ℕ) : ℝ) / h)
    have hk1 : (Nat.floor ((m : ℝ) / h) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast heq.symm
    have hge1 : 1 ≤ k := by omega
    have hlt1 : (m : ℝ) / h < (k : ℝ) := by
      have := Nat.lt_floor_add_one ((m : ℝ) / h); linarith
    have hle2 : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / h := Nat.floor_le (by positivity)
    have hlt2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) / h :=
      lt_of_le_of_ne hle2 (div_h_ne_nat (m + 1) k (by omega)).symm
    refine ⟨k, hge1, ?_⟩
    unfold beattyA
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · exact ((div_lt_iff₀ hpos).mp hlt1).le
    · have := (lt_div_iff₀ hpos).mp hlt2; push_cast at this; linarith

lemma beattyB_set_iff (m : ℕ) (hm : 1 ≤ m) :
    (1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ m) ↔
      ∃ n : ℕ, 1 ≤ n ∧ Nat.floor ((n : ℝ) * α) = m := by
  have hpos := α_pos
  have hgt : 1 < α := by linarith [α_gt_five]
  have hA := beattyA_iff m hm
  have hS0 := floor_sum m hm
  have hS1 := floor_sum (m + 1) (by omega)
  have hmono_h : Nat.floor ((m : ℝ) / h) ≤ Nat.floor (((m + 1 : ℕ) : ℝ) / h) :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by push_cast; linarith) h_pos.le)
  have hmono_α : Nat.floor ((m : ℝ) / α) ≤ Nat.floor (((m + 1 : ℕ) : ℝ) / α) :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by push_cast; linarith) hpos.le)
  have hB : (∃ n : ℕ, 1 ≤ n ∧ Nat.floor ((n : ℝ) * α) = m) ↔
      Nat.floor (((m + 1 : ℕ) : ℝ) / α) = Nat.floor ((m : ℝ) / α) + 1 := by
    have hdiff : Nat.floor (((m + 1 : ℕ) : ℝ) / α) ≤ Nat.floor ((m : ℝ) / α) + 1 := by
      have h1 : ((m + 1 : ℕ) : ℝ) / α < (m : ℝ) / α + 1 := by
        push_cast; rw [div_add_one hpos.ne']
        exact div_lt_div_of_pos_right (by linarith) hpos
      have h2 : (m : ℝ) / α < (Nat.floor ((m : ℝ) / α) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((m + 1 : ℕ) : ℝ) / α < ((Nat.floor ((m : ℝ) / α) + 2 : ℕ) : ℝ) := by
        push_cast at h1 ⊢; linarith
      have h4 : Nat.floor (((m + 1 : ℕ) : ℝ) / α) < Nat.floor ((m : ℝ) / α) + 2 :=
        (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) hpos.le)).mpr h3
      omega
    constructor
    · rintro ⟨n, hn, hnm⟩
      have hn1 : (m : ℝ) ≤ (n : ℝ) * α := by rw [← hnm]; exact Nat.floor_le (by positivity)
      have hn2 : (n : ℝ) * α < (m : ℝ) + 1 := by rw [← hnm]; exact Nat.lt_floor_add_one _
      have hlt1 : (m : ℝ) / α < (n : ℝ) :=
        lt_of_le_of_ne ((div_le_iff₀ hpos).mpr hn1) (div_α_ne_nat m n hm)
      have hlt2 : (n : ℝ) < ((m + 1 : ℕ) : ℝ) / α := by
        push_cast; exact (lt_div_iff₀ hpos).mpr hn2
      have hfl1 : Nat.floor ((m : ℝ) / α) < n := (Nat.floor_lt (by positivity)).mpr hlt1
      have hfl2 : n ≤ Nat.floor (((m + 1 : ℕ) : ℝ) / α) := Nat.le_floor hlt2.le
      omega
    · intro heq
      set n := Nat.floor (((m + 1 : ℕ) : ℝ) / α)
      have hn1 : (Nat.floor ((m : ℝ) / α) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq.symm
      have hge1 : 1 ≤ n := by omega
      have hlt1 : (m : ℝ) / α < (n : ℝ) := by
        have := Nat.lt_floor_add_one ((m : ℝ) / α); linarith
      have hlt2 : (n : ℝ) < ((m + 1 : ℕ) : ℝ) / α :=
        lt_of_le_of_ne (Nat.floor_le (by positivity)) (div_α_ne_nat (m + 1) n (by omega)).symm
      refine ⟨n, hge1, ?_⟩
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · exact ((div_lt_iff₀ hpos).mp hlt1).le
      · have := (lt_div_iff₀ hpos).mp hlt2; push_cast at this; linarith
  rw [hB]
  constructor
  · rintro ⟨_, hall⟩
    have hnot : ¬ (∃ k : ℕ, 1 ≤ k ∧ beattyA k = m) := by
      rintro ⟨k, hk, hkm⟩; exact hall k hk hkm
    rw [hA] at hnot
    clear hA hB hall
    omega
  · intro heq
    refine ⟨hm, fun k hk hkm => ?_⟩
    have hstep := hA.mp ⟨k, hk, hkm⟩
    rw [heq, hstep] at hS1
    omega

lemma count_beattyB (M : ℕ) :
    Nat.count (fun m : ℕ => 1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ m) (M + 1) =
      Nat.floor (((M + 1 : ℕ) : ℝ) / α) := by
  have hα := α_pos
  induction M with
  | zero =>
    rw [Nat.count_succ, Nat.count_zero]
    have h0 : ¬ (1 ≤ (0 : ℕ) ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ 0) := by omega
    rw [if_neg h0]
    symm
    rw [Nat.floor_eq_zero]
    rw [div_lt_one α_pos]; norm_num; linarith [α_gt_five]
  | succ M ih =>
    rw [Nat.count_succ, ih, show M + 1 + 1 = M + 2 by ring]
    have hiff := beattyB_set_iff (M + 1) (by omega)
    have hS0 := floor_sum (M + 1) (by omega)
    have hS1 := floor_sum (M + 2) (by omega)
    have hmono_h : Nat.floor (((M + 1 : ℕ) : ℝ) / h) ≤ Nat.floor (((M + 2 : ℕ) : ℝ) / h) :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by push_cast; linarith) h_pos.le)
    have hmono_α : Nat.floor (((M + 1 : ℕ) : ℝ) / α) ≤ Nat.floor (((M + 2 : ℕ) : ℝ) / α) :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by push_cast; linarith) α_pos.le)
    by_cases hmem : 1 ≤ M + 1 ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ M + 1
    · rw [if_pos hmem]
      obtain ⟨n, hn, hnm⟩ := hiff.mp hmem
      have hn1 : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) * α := by rw [← hnm]; exact Nat.floor_le (by positivity)
      have hn2 : (n : ℝ) * α < ((M + 1 : ℕ) : ℝ) + 1 := by rw [← hnm]; exact Nat.lt_floor_add_one _
      have hlt1 : ((M + 1 : ℕ) : ℝ) / α < (n : ℝ) :=
        lt_of_le_of_ne ((div_le_iff₀ α_pos).mpr hn1) (div_α_ne_nat (M + 1) n (by omega))
      have hlt2 : (n : ℝ) < ((M + 2 : ℕ) : ℝ) / α := by
        push_cast; exact (lt_div_iff₀ α_pos).mpr (by push_cast at hn2; linarith)
      have hfl1 : Nat.floor (((M + 1 : ℕ) : ℝ) / α) < n := (Nat.floor_lt (by positivity)).mpr hlt1
      have hfl2 : n ≤ Nat.floor (((M + 2 : ℕ) : ℝ) / α) := Nat.le_floor hlt2.le
      omega
    · rw [if_neg hmem, add_zero]
      have hnot : ¬ (∃ k : ℕ, 1 ≤ k ∧ beattyA k = M + 1) → False := by
        intro hno; exact hmem ⟨by omega, fun k hk hkm => hno ⟨k, hk, hkm⟩⟩
      have hex : ∃ k : ℕ, 1 ≤ k ∧ beattyA k = M + 1 := by by_contra hno; exact hnot hno
      have hstep := (beattyA_iff (M + 1) (by omega)).mp hex
      rw [show M + 1 + 1 = M + 2 by ring] at hstep
      omega

/-- Beatty's theorem for `h = sqrt 5 - 1`: `beattyB n = ⌊n * (3 + sqrt 5)⌋` for `n ≥ 1`. -/
lemma beattyB_eq (n : ℕ) (hn : 1 ≤ n) : beattyB n = Nat.floor ((n : ℝ) * α) := by
  set m := Nat.floor ((n : ℝ) * α)
  have hm_ge : 1 ≤ m := by
    have : ((1 : ℕ) : ℝ) ≤ (n : ℝ) * α := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith [α_gt_five]
    exact Nat.le_floor this
  have hmem : 1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ m :=
    (beattyB_set_iff m hm_ge).mpr ⟨n, hn, rfl⟩
  have hcnt : Nat.count (fun x : ℕ => 1 ≤ x ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ x) m = n - 1 := by
    have h1 := count_beattyB (m - 1)
    rw [show m - 1 + 1 = m by omega] at h1
    rw [h1]
    have hm1 : (m : ℝ) ≤ (n : ℝ) * α := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) α_pos.le)
    have hm2 : (n : ℝ) * α < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt_n : (m : ℝ) / α < (n : ℝ) :=
      lt_of_le_of_ne ((div_le_iff₀ α_pos).mpr hm1) (div_α_ne_nat m n hm_ge)
    have hgt_n1 : ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) / α := by
      rw [le_div_iff₀ α_pos, Nat.cast_sub hn, Nat.cast_one]
      nlinarith [α_gt_five]
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) α_pos.le)]
    refine ⟨hgt_n1, ?_⟩
    rw [Nat.cast_sub hn, Nat.cast_one]; linarith
  unfold beattyB
  rw [← hcnt]
  exact Nat.nth_count hmem

/-- Odd-indexed subsequence `c k = a (2 * k + 1)` defined by `c 0 = 5`, `c 1 = 26`,
`c (k + 2) = 6 * c (k + 1) - 4 * c k`. -/
def c : ℕ → ℤ
  | 0 => 5
  | 1 => 26
  | k + 2 => 6 * c (k + 1) - 4 * c k

lemma c_gap (k : ℕ) : (c k : ℝ) * α - (c (k + 1) : ℝ) = (5 * Real.sqrt 5 - 11) * β ^ k := by
  induction k with
  | zero =>
    simp only [c, pow_zero, mul_one]; unfold α; push_cast; ring
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, c]
    push_cast
    have h1 : α - 6 = -β := by unfold α β; ring
    have h2 : α * β = 4 := by unfold α β; nlinarith [sqrt5_sq]
    rw [pow_succ]
    linear_combination β * ih + (c (k + 1) : ℝ) * h1 - (c k : ℝ) * h2

lemma c_pos : ∀ k : ℕ, 0 < c k ∧ 4 * c k < c (k + 1) := by
  intro k
  induction k with
  | zero => norm_num [c]
  | succ k ih =>
    refine ⟨by omega, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl, c]
    omega

lemma floor_c_mul_α (k : ℕ) : Nat.floor ((c k : ℝ) * α) = (c (k + 1)).toNat := by
  have hgap := c_gap k
  have h5 : (0 : ℝ) < 5 * Real.sqrt 5 - 11 := by
    have : (11 : ℝ) / 5 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h5lt : 5 * Real.sqrt 5 - 11 < 1 := by linarith [sqrt5_lt]
  have hbp : 0 < β ^ k := pow_pos β_pos k
  have hble : β ^ k ≤ 1 := pow_le_one₀ β_pos.le β_lt_one.le
  have hpos_gap : 0 < (c k : ℝ) * α - (c (k + 1) : ℝ) := by rw [hgap]; positivity
  have hlt_gap : (c k : ℝ) * α - (c (k + 1) : ℝ) < 1 := by rw [hgap]; nlinarith
  have hc1 : 0 ≤ c (k + 1) := by have := (c_pos k); omega
  have hcast : (((c (k + 1)).toNat : ℕ) : ℝ) = (c (k + 1) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hc1
  have hck0 : (0 : ℝ) ≤ (c k : ℝ) := by exact_mod_cast (c_pos k).1.le
  rw [Nat.floor_eq_iff (mul_nonneg hck0 α_pos.le), hcast]
  constructor <;> linarith

lemma floor_c_mul_h (k : ℕ) : Nat.floor ((c k : ℝ) * h) = (c (k + 1) - 4 * c k).toNat := by
  have hgap := c_gap k
  have h5 : (0 : ℝ) < 5 * Real.sqrt 5 - 11 := by
    have : (11 : ℝ) / 5 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h5lt : 5 * Real.sqrt 5 - 11 < 1 := by linarith [sqrt5_lt]
  have hbp : 0 < β ^ k := pow_pos β_pos k
  have hble : β ^ k ≤ 1 := pow_le_one₀ β_pos.le β_lt_one.le
  have hpos_gap : 0 < (c k : ℝ) * α - (c (k + 1) : ℝ) := by rw [hgap]; positivity
  have hlt_gap : (c k : ℝ) * α - (c (k + 1) : ℝ) < 1 := by rw [hgap]; nlinarith
  have hrel : (c k : ℝ) * h = (c k : ℝ) * α - 4 * (c k : ℝ) := by unfold h α; ring
  have hdiff : 0 ≤ c (k + 1) - 4 * c k := by have := (c_pos k).2; omega
  have hcast : (((c (k + 1) - 4 * c k).toNat : ℕ) : ℝ) = (c (k + 1) : ℝ) - 4 * (c k : ℝ) := by
    have h1 : (((c (k + 1) - 4 * c k).toNat : ℕ) : ℤ) = c (k + 1) - 4 * c k :=
      Int.toNat_of_nonneg hdiff
    exact_mod_cast h1
  have hck0 : (0 : ℝ) ≤ (c k : ℝ) := by exact_mod_cast (c_pos k).1.le
  rw [Nat.floor_eq_iff (mul_nonneg hck0 h_pos.le), hcast, hrel]
  constructor <;> linarith

lemma beattyA_one : beattyA 1 = 1 := by
  unfold beattyA h
  rw [Nat.floor_eq_iff (by push_cast; linarith [sqrt5_gt])]
  push_cast
  constructor <;> linarith [sqrt5_gt, sqrt5_lt]

lemma a_odd (k : ℕ) : (a (2 * k + 1) : ℤ) = c k := by
  induction k with
  | zero =>
    show (a 1 : ℤ) = 5
    rw [show a 1 = beattyB (beattyA 1) from rfl, beattyA_one, beattyB_eq 1 le_rfl]
    have hfl : Nat.floor (((1 : ℕ) : ℝ) * α) = 5 := by
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) α_pos.le)]
      unfold α; push_cast
      constructor <;> linarith [sqrt5_gt, sqrt5_lt]
    rw [hfl]; norm_num
  | succ k ih =>
    have ha : a (2 * (k + 1) + 1) = beattyB (a (2 * k + 1)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, a, if_neg (by omega)]
    have hpos : 1 ≤ a (2 * k + 1) := by have := (c_pos k).1; omega
    rw [ha, beattyB_eq _ hpos]
    have hcast : ((a (2 * k + 1) : ℕ) : ℝ) = (c k : ℝ) := by exact_mod_cast ih
    rw [hcast, floor_c_mul_α k]
    exact Int.toNat_of_nonneg (by have := (c_pos k); omega)

lemma a_even_succ (k : ℕ) : (a (2 * k + 2) : ℤ) = c (k + 1) - 4 * c k := by
  have ha : a (2 * k + 2) = beattyA (a (2 * k + 1)) := by
    rw [show 2 * k + 2 = (2 * k) + 2 by ring, a, if_pos (by omega)]
  rw [ha]; unfold beattyA
  have hcast : ((a (2 * k + 1) : ℕ) : ℝ) = (c k : ℝ) := by exact_mod_cast a_odd k
  rw [hcast, floor_c_mul_h k]
  exact Int.toNat_of_nonneg (by have := (c_pos k).2; omega)

lemma a_zero : (a 0 : ℤ) = 1 := by
  rw [show a 0 = beattyA 1 ^ 2 from rfl, beattyA_one]; norm_num

lemma a_rec : ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 6 * (a (n - 2) : ℤ) - 4 * (a (n - 4) : ℤ) := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rcases m with _ | _ | _ | k
    · omega
    · omega
    · have h0 := a_zero
      have h2 := a_even_succ 0
      have h4 := a_even_succ 1
      norm_num [c] at h2 h4
      rw [show 2 + 2 - 2 = 2 by omega, show 2 + 2 - 4 = 0 by omega, show 2 + 2 = 4 by omega]
      linarith
    · rw [show k + 3 + (k + 3) = 2 * (k + 2) + 2 by omega,
        show 2 * (k + 2) + 2 - 2 = 2 * (k + 1) + 2 by omega,
        show 2 * (k + 2) + 2 - 4 = 2 * k + 2 by omega,
        a_even_succ, a_even_succ, a_even_succ]
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, c, show k + 1 + 1 = k + 2 by ring, c]
      ring
  · subst hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show 2 * (k + 2) + 1 - 2 = 2 * (k + 1) + 1 by omega,
      show 2 * (k + 2) + 1 - 4 = 2 * k + 1 by omega,
      a_odd, a_odd, a_odd]
    rw [c]

lemma a_gf :
    PowerSeries.mk (fun n => (a n : ℤ)) * (4 * X ^ 4 - 6 * X ^ 2 + 1) =
      -((X + 1) * (4 * X ^ 2 - 4 * X - 1)) := by
  have h1 : (PowerSeries.mk (fun n => (a n : ℤ))) * (4 * X ^ 4 - 6 * X ^ 2 + 1) =
      (4 : ℤ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4) +
      (-6 : ℤ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2) +
      PowerSeries.mk (fun n => (a n : ℤ)) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have h2 : -((X + 1 : PowerSeries ℤ) * (4 * X ^ 2 - 4 * X - 1)) =
      (1 : ℤ) • (X ^ 0 : PowerSeries ℤ) + (5 : ℤ) • (X ^ 1 : PowerSeries ℤ) +
      (-4 : ℤ) • (X ^ 3 : PowerSeries ℤ) := by
    simp only [zsmul_eq_mul, pow_zero, pow_one]; push_cast; ring
  rw [h1, h2]
  ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  simp only [zsmul_eq_mul]
  rcases n with _ | _ | _ | _ | n
  · simp [a_zero]
  · have h1' := a_odd 0; norm_num [c] at h1'; simp [h1']
  · have h0 := a_zero
    have h2' := a_even_succ 0; norm_num [c] at h2'
    simp [h0, h2']
  · have h1' := a_odd 0; have h3' := a_odd 1; norm_num [c] at h1' h3'
    simp [h1', h3']
  · have hr := a_rec (n + 4) (by omega)
    have hne0 : n + 4 ≠ 0 := by omega
    have hne1 : n + 4 ≠ 1 := by omega
    have hne3 : n + 4 ≠ 3 := by omega
    simp only [show 4 ≤ n + 4 by omega, show 2 ≤ n + 4 by omega, ↓reduceIte,
      hne0, hne1, hne3, mul_zero, add_zero, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 4 = n by omega, show n + 1 + 1 + 1 + 1 = n + 4 by ring] at hr ⊢
    norm_num at hr ⊢
    linarith

lemma main_proved :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 6 * (a (n - 2) : ℤ) - 4 * (a (n - 4) : ℤ)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * (4 * X ^ 4 - 6 * X ^ 2 + 1) =
      -((X + 1) * (4 * X ^ 2 - 4 * X - 1))) :=
  ⟨a_rec, a_gf⟩

-- Control checks against listed OEIS A022165 terms: 1, 5, 6, 26, 32, 136, 168, 712
lemma control_terms :
    a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 6 ∧ a 3 = 26 ∧ a 4 = 32 ∧ a 5 = 136 ∧ a 6 = 168 ∧ a 7 = 712 := by
  have h0 := a_zero
  have h1 := a_odd 0
  have h2 := a_even_succ 0
  have h3 := a_odd 1
  have h4 := a_even_succ 1
  have h5 := a_odd 2
  have h6 := a_even_succ 2
  have h7 := a_odd 3
  norm_num [c] at h1 h2 h3 h4 h5 h6 h7
  omega

end OMA.S_oeis_a022165

theorem OMA.solution : type_of% @OMA.S_oeis_a022165.main := OMA.S_oeis_a022165.main_proved
