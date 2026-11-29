import OMAStatements.S_mo_421262

/-!
# MathOverflow 421262 的完整证明（无理旋转反例）

取无理数 α = √2，定义：
* `J = {n : ℕ | Int.fract (n * √2) < 1 / 4}`
* `I = {n : ℕ | 3 / 8 ≤ Int.fract (n * √2) ∧ Int.fract (n * √2) < 5 / 8}`

证明要点：
1. 由于 `5 * √2 - 7 ∈ (1/16, 1/12)`，从任意起点 `n` 出发按步长 5 最多前进 24 步（即 `t = 120`）
   必然同时命中 `[0, 1/4)` 与 `[3/8, 5/8)`，故 `I` 与 `J` 均为 120-syndetic 集合。
2. 对任意 `j₂ ≤ j₁` 且 `j₁, j₂ ∈ J`，`(j₁ - j₂) * √2` 的小数部分落在 `[0, 1/4) ∪ (3/4, 1)`，
   与 `[3/8, 5/8)` 不交，故 `(J - J) ∩ I = ∅`。
3. 若存在周期 `a` 及 `AI, AJ ⊆ Iio a` 满足条件，则由 `J` 无穷得 `AJ` 非空且 `0 < a`；
   取 `b₁ = b₂ ∈ AJ` 推出 `0 ∉ AI`，从而 `I` 仅含有限个 `a` 的倍数。
   但 `a * √2` 仍为无理数，由鸽巢原理存在 `q ≥ 1` 使 `Int.fract (q * a * √2) ∈ (0, 1/8) ∪ (7/8, 1)`，
   由此可得无穷多个 `k` 满足 `k * a ∈ I`，矛盾。
-/

namespace OMA.P_mo_421262

private noncomputable def α : ℝ := Real.sqrt 2

private def J : Set ℕ := {n : ℕ | Int.fract ((n : ℝ) * α) < 1 / 4}

private def I : Set ℕ := {n : ℕ | 3 / 8 ≤ Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < 5 / 8}

/-- 对任意整数倍 `a ≥ 1`，`a * √2` 为无理数。 -/
private lemma irrational_mul_sqrt_two {a : ℕ} (ha : 0 < a) : Irrational ((a : ℝ) * α) := by
  have h : ((a : ℝ) * α) = ((a : ℚ) : ℝ) * Real.sqrt 2 := by
    simp [α]
  rw [h]
  exact irrational_sqrt_two.ratCast_mul (by exact_mod_cast ha.ne')

/-- `5 * √2 - 7` 严格落在 `(1 / 16, 1 / 12)` 内。 -/
private lemma five_sqrt_two_bounds : (1 : ℝ) / 16 < 5 * α - 7 ∧ 5 * α - 7 < 1 / 12 := by
  have hsq : α ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ α := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- 若 `0 < ε < 1 / 8`，则从任意 `x₀ ∈ [0, 1)` 出发按步长 `ε` 必能在有限步内命中 `[a, b)`（当 `b - a ≥ 1 / 8`）。 -/
private lemma hit_interval_pos {x₀ ε lo hi : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hlen : 1 / 8 ≤ hi - lo) :
    ∃ m : ℕ, m * ε < 2 ∧ lo ≤ Int.fract (x₀ + m * ε) ∧ Int.fract (x₀ + m * ε) < hi := by
  have hex : ∃ m : ℕ, 1 + lo ≤ x₀ + (m : ℝ) * ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 + lo - x₀) / ε)
    exact ⟨m, by
      have := (div_lt_iff₀ hε0).mp hm
      linarith⟩
  classical
  let m := Nat.find hex
  have hm : 1 + lo ≤ x₀ + (m : ℝ) * ε := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    simp at hm
    linarith
  have hprev : x₀ + ((m - 1 : ℕ) : ℝ) * ε < 1 + lo := by
    by_contra h
    push_neg at h
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos) h
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one]
  rw [hcast] at hprev
  have hupper : x₀ + (m : ℝ) * ε < 1 + hi := by linarith
  have hfract : Int.fract (x₀ + (m : ℝ) * ε) = x₀ + (m : ℝ) * ε - 1 := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, ⟨1, by ring⟩⟩
  refine ⟨m, by linarith, ?_, ?_⟩ <;> linarith

/-- 若 `0 < ε < 1 / 8`，则从任意 `x₀ ∈ [0, 1)` 出发按步长 `-ε` 必能在有限步内命中 `[lo, hi)`。 -/
private lemma hit_interval_neg {x₀ ε lo hi : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hlen : 1 / 8 ≤ hi - lo) :
    ∃ m : ℕ, lo ≤ Int.fract (x₀ - m * ε) ∧ Int.fract (x₀ - m * ε) < hi := by
  have hex : ∃ m : ℕ, x₀ - (m : ℝ) * ε < hi - 1 := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((x₀ + 1 - hi) / ε)
    exact ⟨m, by
      have := (div_lt_iff₀ hε0).mp hm
      linarith⟩
  classical
  let m := Nat.find hex
  have hm : x₀ - (m : ℝ) * ε < hi - 1 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    simp at hm
    linarith
  have hprev : hi - 1 ≤ x₀ - ((m - 1 : ℕ) : ℝ) * ε := by
    by_contra h
    push_neg at h
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos) h
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one]
  rw [hcast] at hprev
  have hlower : lo - 1 ≤ x₀ - (m : ℝ) * ε := by linarith
  have hfract : Int.fract (x₀ - (m : ℝ) * ε) = x₀ - (m : ℝ) * ε + 1 := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, ⟨-1, by ring⟩⟩
  refine ⟨m, ?_, ?_⟩ <;> linarith

/-- `I` 是 160-syndetic 集合。 -/
private lemma I_syndetic : ∀ n : ℕ, ∃ s ≤ 160, n + s ∈ I := by
  intro n
  have h5 := five_sqrt_two_bounds
  obtain ⟨m, hm_lt, hlo, hhi⟩ := hit_interval_pos (ε := 5 * α - 7)
    (Int.fract_nonneg ((n : ℝ) * α)) (Int.fract_lt_one ((n : ℝ) * α))
    (by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 8)
    (by norm_num : (5 : ℝ) / 8 ≤ 1) (by norm_num : (1 : ℝ) / 8 ≤ 5 / 8 - 3 / 8)
  have hm_le : m ≤ 32 := by
    have : (m : ℝ) < 32 := by nlinarith
    exact_mod_cast le_of_lt this
  refine ⟨5 * m, by omega, ?_⟩
  have hfeq : Int.fract (((n + 5 * m : ℕ) : ℝ) * α) =
      Int.fract (Int.fract ((n : ℝ) * α) + (m : ℝ) * (5 * α - 7)) := by
    rw [Int.fract_eq_fract]
    refine ⟨⌊(n : ℝ) * α⌋ + 7 * (m : ℤ), ?_⟩
    rw [Int.fract]
    push_cast
    ring
  simp only [I, Set.mem_setOf_eq, hfeq]
  exact ⟨hlo, hhi⟩

/-- `J` 是 160-syndetic 集合。 -/
private lemma J_syndetic : ∀ n : ℕ, ∃ s ≤ 160, n + s ∈ J := by
  intro n
  have h5 := five_sqrt_two_bounds
  obtain ⟨m, hm_lt, _, hhi⟩ := hit_interval_pos (ε := 5 * α - 7)
    (Int.fract_nonneg ((n : ℝ) * α)) (Int.fract_lt_one ((n : ℝ) * α))
    (by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (1 : ℝ) / 4 ≤ 1) (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4 - 0)
  have hm_le : m ≤ 32 := by
    have : (m : ℝ) < 32 := by nlinarith
    exact_mod_cast le_of_lt this
  refine ⟨5 * m, by omega, ?_⟩
  have hfeq : Int.fract (((n + 5 * m : ℕ) : ℝ) * α) =
      Int.fract (Int.fract ((n : ℝ) * α) + (m : ℝ) * (5 * α - 7)) := by
    rw [Int.fract_eq_fract]
    refine ⟨⌊(n : ℝ) * α⌋ + 7 * (m : ℤ), ?_⟩
    rw [Int.fract]
    push_cast
    ring
  simp only [J, Set.mem_setOf_eq, hfeq]
  exact hhi

/-- `(J - J) ∩ I = ∅`。 -/
private lemma diff_disjoint : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₂ ≤ j₁ → j₁ - j₂ ∉ I := by
  intro j₁ hj₁ j₂ hj₂ hle hmem
  simp only [J, Set.mem_setOf_eq] at hj₁ hj₂
  simp only [I, Set.mem_setOf_eq] at hmem
  have h1 := Int.fract_nonneg ((j₁ : ℝ) * α)
  have h2 := Int.fract_nonneg ((j₂ : ℝ) * α)
  have hsub : ((j₁ - j₂ : ℕ) : ℝ) * α =
      (Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α)) +
        ((⌊(j₁ : ℝ) * α⌋ - ⌊(j₂ : ℝ) * α⌋ : ℤ) : ℝ) := by
    rw [Nat.cast_sub hle, Int.fract, Int.fract]
    push_cast
    ring
  have hfeq : Int.fract (((j₁ - j₂ : ℕ) : ℝ) * α) =
      Int.fract (Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α)) := by
    rw [hsub, Int.fract_add_intCast]
  rw [hfeq] at hmem
  by_cases hd : 0 ≤ Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α)
  · have hf : Int.fract (Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α)) =
        Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α) :=
      Int.fract_eq_self.mpr ⟨hd, by linarith⟩
    rw [hf] at hmem
    linarith
  · push_neg at hd
    have hf : Int.fract (Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α)) =
        Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α) + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⟨-1, by ring⟩⟩
    rw [hf] at hmem
    linarith

/-- 对任意无理数 `β`，由鸽巢原理存在 `q ≥ 1` 使得 `Int.fract (q * β) ∈ (0, 1/8) ∪ (7/8, 1)`。 -/
private lemma exists_small_fract {β : ℝ} (hβ : Irrational β) :
    ∃ q : ℕ, 0 < q ∧ (Int.fract ((q : ℝ) * β) < 1 / 8 ∨ 7 / 8 < Int.fract ((q : ℝ) * β)) := by
  let f : Fin 9 → Fin 8 := fun k =>
    ⟨Nat.floor (8 * Int.fract ((k.val : ℝ) * β)), by
      have hlt : 8 * Int.fract ((k.val : ℝ) * β) < 8 := by
        linarith [Int.fract_lt_one ((k.val : ℝ) * β)]
      exact Nat.floor_lt (by linarith [Int.fract_nonneg ((k.val : ℝ) * β)]) |>.mpr hlt⟩
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hfeq.symm (by omega)
  have hfl : (Nat.floor (8 * Int.fract ((k₁.val : ℝ) * β)) : ℝ) =
      (Nat.floor (8 * Int.fract ((k₂.val : ℝ) * β)) : ℝ) := by
    exact_mod_cast congrArg Fin.val hfeq
  have h1a : (Nat.floor (8 * Int.fract ((k₁.val : ℝ) * β)) : ℝ) ≤
      8 * Int.fract ((k₁.val : ℝ) * β) :=
    Nat.floor_le (by linarith [Int.fract_nonneg ((k₁.val : ℝ) * β)])
  have h1b : 8 * Int.fract ((k₁.val : ℝ) * β) <
      (Nat.floor (8 * Int.fract ((k₁.val : ℝ) * β)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2a : (Nat.floor (8 * Int.fract ((k₂.val : ℝ) * β)) : ℝ) ≤
      8 * Int.fract ((k₂.val : ℝ) * β) :=
    Nat.floor_le (by linarith [Int.fract_nonneg ((k₂.val : ℝ) * β)])
  have h2b : 8 * Int.fract ((k₂.val : ℝ) * β) <
      (Nat.floor (8 * Int.fract ((k₂.val : ℝ) * β)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  let q := k₂.val - k₁.val
  have hq : 0 < q := Nat.sub_pos_of_lt hlt
  refine ⟨q, hq, ?_⟩
  have hdiff : ((q : ℝ) * β) =
      (Int.fract ((k₂.val : ℝ) * β) - Int.fract ((k₁.val : ℝ) * β)) +
        ((⌊(k₂.val : ℝ) * β⌋ - ⌊(k₁.val : ℝ) * β⌋ : ℤ) : ℝ) := by
    have : (q : ℝ) = (k₂.val : ℝ) - (k₁.val : ℝ) := Nat.cast_sub (le_of_lt hlt)
    rw [this, Int.fract, Int.fract]
    push_cast
    ring
  have hf : Int.fract ((q : ℝ) * β) =
      Int.fract (Int.fract ((k₂.val : ℝ) * β) - Int.fract ((k₁.val : ℝ) * β)) := by
    rw [hdiff, Int.fract_add_intCast]
  rw [hf]
  by_cases hd : 0 ≤ Int.fract ((k₂.val : ℝ) * β) - Int.fract ((k₁.val : ℝ) * β)
  · left
    rw [Int.fract_eq_self.mpr ⟨hd, by linarith⟩]
    linarith
  · right
    push_neg at hd
    have hf2 : Int.fract (Int.fract ((k₂.val : ℝ) * β) - Int.fract ((k₁.val : ℝ) * β)) =
        Int.fract ((k₂.val : ℝ) * β) - Int.fract ((k₁.val : ℝ) * β) + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⟨-1, by ring⟩⟩
    rw [hf2]
    linarith

/-- 对任意 `a ≥ 1`，`I` 中包含无穷多个 `a` 的倍数。 -/
private lemma infinite_multiples_in_I {a : ℕ} (ha : 0 < a) :
    {k : ℕ | a * k ∈ I}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have hβ : Irrational ((a : ℝ) * α) := irrational_mul_sqrt_two ha
  obtain ⟨q, hq, hsmall⟩ := exists_small_fract hβ
  have hq_ne0 : Int.fract ((q : ℝ) * ((a : ℝ) * α)) ≠ 0 := by
    intro h0
    rw [Int.fract_eq_zero_iff] at h0
    obtain ⟨z, hz⟩ := h0
    have hirr : Irrational ((q : ℝ) * ((a : ℝ) * α)) := by
      have : (q : ℝ) * ((a : ℝ) * α) = ((q : ℚ) : ℝ) * ((a : ℝ) * α) := by simp
      rw [this]
      exact hβ.ratCast_mul (by exact_mod_cast hq.ne')
    exact hirr ⟨z, by exact_mod_cast hz⟩
  have hq_pos : 0 < Int.fract ((q : ℝ) * ((a : ℝ) * α)) :=
    lt_of_le_of_ne (Int.fract_nonneg _) hq_ne0.symm
  have hq_lt1 : Int.fract ((q : ℝ) * ((a : ℝ) * α)) < 1 := Int.fract_lt_one _
  rcases hsmall with hlt | hgt
  · obtain ⟨m, _, hlo, hhi⟩ := hit_interval_pos
      (Int.fract_nonneg (((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)))
      (Int.fract_lt_one (((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)))
      hq_pos hlt (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (by norm_num : (5 : ℝ) / 8 ≤ 1) (by norm_num : (1 : ℝ) / 8 ≤ 5 / 8 - 3 / 8)
    refine ⟨N + 1 + m * q, ?_, by omega⟩
    have hfeq : Int.fract (((a * (N + 1 + m * q) : ℕ) : ℝ) * α) =
        Int.fract (Int.fract (((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)) +
          (m : ℝ) * Int.fract ((q : ℝ) * ((a : ℝ) * α))) := by
      rw [Int.fract_eq_fract]
      refine ⟨⌊((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)⌋ +
        (m : ℤ) * ⌊(q : ℝ) * ((a : ℝ) * α)⌋, ?_⟩
      rw [Int.fract, Int.fract]
      push_cast
      ring
    simp only [Set.mem_setOf_eq, I, hfeq]
    exact ⟨hlo, hhi⟩
  · obtain ⟨m, hlo, hhi⟩ := hit_interval_neg (ε := 1 - Int.fract ((q : ℝ) * ((a : ℝ) * α)))
      (Int.fract_nonneg (((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)))
      (Int.fract_lt_one (((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)))
      (by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (by norm_num : (5 : ℝ) / 8 ≤ 1) (by norm_num : (1 : ℝ) / 8 ≤ 5 / 8 - 3 / 8)
    refine ⟨N + 1 + m * q, ?_, by omega⟩
    have hfeq : Int.fract (((a * (N + 1 + m * q) : ℕ) : ℝ) * α) =
        Int.fract (Int.fract (((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)) -
          (m : ℝ) * (1 - Int.fract ((q : ℝ) * ((a : ℝ) * α)))) := by
      rw [Int.fract_eq_fract]
      refine ⟨⌊((N + 1 : ℕ) : ℝ) * ((a : ℝ) * α)⌋ +
        (m : ℤ) * (⌊(q : ℝ) * ((a : ℝ) * α)⌋ + 1), ?_⟩
      rw [Int.fract, Int.fract]
      push_cast
      ring
    simp only [Set.mem_setOf_eq, I, hfeq]
    exact ⟨hlo, hhi⟩

end OMA.P_mo_421262

theorem OMA.solution : type_of% @OMA.S_mo_421262.main := by
  intro hall
  obtain ⟨a, AI, AJ, hAI, hAJ, hJfin, hIfin, hdisj⟩ :=
    hall 160 OMA.P_mo_421262.I OMA.P_mo_421262.J
      OMA.P_mo_421262.I_syndetic OMA.P_mo_421262.J_syndetic OMA.P_mo_421262.diff_disjoint
  -- 第一步：由 J 无穷推出 AJ 非空且 a > 0
  have hJinf : OMA.P_mo_421262.J.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨s, _, hs⟩ := OMA.P_mo_421262.J_syndetic (N + 1)
    exact ⟨N + 1 + s, hs, by omega⟩
  have hAJ_nonempty : AJ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : OMA.P_mo_421262.J ⊆
        OMA.P_mo_421262.J \ {n | ∃ k, ∃ b ∈ AJ, n = a * k + b} := by
      intro x hx
      refine ⟨hx, ?_⟩
      rintro ⟨k, b, hb, _⟩
      simp [hemp] at hb
    exact hJinf (hJfin.subset hsub)
  obtain ⟨b, hb⟩ := hAJ_nonempty
  have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le b) (hAJ hb)
  -- 第二步：取 b₁ = b₂ = b 推出 0 ∉ AI
  have h0AI : 0 ∉ AI := by
    intro h0
    have hne := hdisj b hb b hb le_rfl 0 h0 0 0
    simp at hne
  -- 第三步：所有在 I 中的 a 的倍数都落入有限例外集
  have hinf : {k : ℕ | a * k ∈ OMA.P_mo_421262.I}.Infinite :=
    OMA.P_mo_421262.infinite_multiples_in_I ha
  have hinj : Set.InjOn (fun k => a * k) {k : ℕ | a * k ∈ OMA.P_mo_421262.I} := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left ha hxy
  have himg_inf : ((fun k => a * k) '' {k : ℕ | a * k ∈ OMA.P_mo_421262.I}).Infinite :=
    hinf.image hinj
  have hsub : (fun k => a * k) '' {k : ℕ | a * k ∈ OMA.P_mo_421262.I} ⊆
      OMA.P_mo_421262.I \ {n | ∃ k, ∃ c ∈ AI, n = a * k + c} := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨hk, ?_⟩
    rintro ⟨m, c, hc, heq⟩
    have hc_lt : c < a := hAI hc
    have hc0 : c = 0 := by
      have hmod : (a * k) % a = (a * m + c) % a := congrArg (· % a) heq
      rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt] at hmod
      exact hmod.symm
    exact h0AI (hc0 ▸ hc)
  exact himg_inf (hIfin.subset hsub)
