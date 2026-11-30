import OMAStatements.S_oeis_a265740
import Mathlib

namespace OMA.A265740Proof

open OMA.S_oeis_a265740

/-! ### Part 1: Basic digit helpers and sequence invariants -/

private lemma mem_digits_of_div_ten (q d : ℕ) (h : d ∈ Nat.digits 10 (q / 10)) :
    d ∈ Nat.digits 10 q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at h
  · rw [Nat.digits_def' (by omega) hq]
    exact List.mem_cons_of_mem _ h

private lemma mem_digits_of_div_pow (q t d : ℕ) (h : d ∈ Nat.digits 10 (q / 10 ^ t)) :
    d ∈ Nat.digits 10 q := by
  induction t generalizing q with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at h
    exact ih q (mem_digits_of_div_ten _ _ h)

private lemma all_digits_1234567890 :
    ∀ d : Fin 10, d.val ∈ Nat.digits 10 1234567890 := by
  decide

private lemma ok_of_all_digits (x m : ℕ) (h : ∀ d < 10, d ∈ digitSet x m) : Ok x m := by
  intro d hd
  apply h
  rcases hd with hd | hd
  · exact Nat.digits_lt_base (by omega) hd
  · exact Nat.digits_lt_base (by omega) hd

private lemma ok_of_div_pow_eq (x m t : ℕ) (h : (x / m) / 10 ^ t = 1234567890) : Ok x m := by
  apply ok_of_all_digits
  intro d hd
  right; left
  apply mem_digits_of_div_pow (x / m) t d
  rw [h]
  exact all_digits_1234567890 ⟨d, hd⟩

private lemma exists_shift_1234567890 :
    ∀ d : Fin 10, ∃ j : Fin 10, (1234567890 / 10 ^ j.val) % 10 = d.val := by
  decide

private lemma le_ten_pow (n : ℕ) : n ≤ 10 ^ n := by
  calc n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    _ ≤ 10 ^ n := Nat.pow_le_pow_left (by omega) n

private lemma exists_gt_ok (x B : ℕ) (hx : 1 ≤ x) : ∃ m, B < m ∧ Ok x m := by
  set D : ℕ := 1234567890
  set K : ℕ := max 10 (D * max (B + 1) D)
  set m : ℕ := 10 ^ K * x / D
  have hK10 : 10 ≤ K := le_max_left _ _
  have hpow : D * max (B + 1) D ≤ 10 ^ K * x := by
    calc D * max (B + 1) D ≤ K := le_max_right _ _
      _ ≤ 10 ^ K := le_ten_pow K
      _ = 10 ^ K * 1 := (mul_one _).symm
      _ ≤ 10 ^ K * x := Nat.mul_le_mul_left _ hx
  have hBm : B + 1 ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D)]
    calc (B + 1) * D = D * (B + 1) := mul_comm _ _
      _ ≤ D * max (B + 1) D := Nat.mul_le_mul_left _ (le_max_left _ _)
      _ ≤ 10 ^ K * x := hpow
  have hDm : D ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D)]
    calc D * D ≤ D * max (B + 1) D := Nat.mul_le_mul_left _ (le_max_right _ _)
      _ ≤ 10 ^ K * x := hpow
  have hdiv : 10 ^ K * x / m = D := by
    have hrem : 10 ^ K * x % D < D := Nat.mod_lt _ (by omega)
    have hmod : D * m + 10 ^ K * x % D = 10 ^ K * x := Nat.div_add_mod (10 ^ K * x) D
    have h1 : D * m ≤ 10 ^ K * x := by omega
    have h2 : 10 ^ K * x < (D + 1) * m := by rw [add_mul, one_mul]; omega
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith))
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  refine ⟨m, by omega, ok_of_all_digits x m ?_⟩
  intro d hd
  right; right
  obtain ⟨j, hj⟩ := exists_shift_1234567890 ⟨d, hd⟩
  refine ⟨K - j.val, by omega, ?_⟩
  have hmul : 10 ^ K * x = 10 ^ (K - j.val) * x * 10 ^ j.val := by
    have hkj : K - j.val + j.val = K := by omega
    calc 10 ^ K * x = 10 ^ (K - j.val + j.val) * x := by rw [hkj]
      _ = 10 ^ (K - j.val) * x * 10 ^ j.val := by rw [pow_add]; ring
  have hq : 10 ^ (K - j.val) * x / m = D / 10 ^ j.val := by
    rw [← hdiv, Nat.div_div_eq_div_mul, hmul, Nat.mul_div_mul_right _ _ (by positivity)]
  rw [hq]
  exact hj

private lemma a_succ (k : ℕ) : a (k + 1) = (terms k).headD 0 := rfl

private lemma a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := rfl

private lemma head_mem_terms (k : ℕ) : a (k + 1) ∈ terms k := by
  cases k with
  | zero => simp [a, terms]
  | succ k => simp [a, terms]

private lemma terms_mono {j k : ℕ} (h : j ≤ k) : ∀ y ∈ terms j, y ∈ terms k := by
  induction h with
  | refl => intro y hy; exact hy
  | step _ ih => intro y hy; exact List.mem_cons_of_mem _ (ih y hy)

private lemma a_mem_terms {j k : ℕ} (h : j ≤ k) : a (j + 1) ∈ terms k :=
  terms_mono h _ (head_mem_terms j)

private lemma mem_terms_iff (k y : ℕ) : y ∈ terms k ↔ ∃ j ≤ k, a (j + 1) = y := by
  induction k with
  | zero =>
    constructor
    · intro hy
      simp only [terms, List.mem_singleton] at hy
      exact ⟨0, le_rfl, hy.symm⟩
    · rintro ⟨j, hj, rfl⟩
      have : j = 0 := by omega
      subst this
      simp [a, terms]
  | succ k ih =>
    constructor
    · intro hy
      rw [terms, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨k + 1, le_rfl, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih.mp hy
        exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact a_mem_terms hj

private lemma list_bound (l : List ℕ) : ∃ B : ℕ, ∀ y ∈ l, y ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max x B, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact le_trans (hB y hy) (le_max_right _ _)

private lemma next_set_nonempty (k : ℕ) (hpos : 1 ≤ a (k + 1)) :
    {m : ℕ | 1 ≤ m ∧ m ∉ terms k ∧ Ok (a (k + 1)) m}.Nonempty := by
  obtain ⟨B, hB⟩ := list_bound (terms k)
  obtain ⟨m, hBm, hok⟩ := exists_gt_ok (a (k + 1)) B hpos
  refine ⟨m, by omega, ?_, hok⟩
  intro hm
  have := hB m hm
  omega

private lemma a_pos (k : ℕ) : 1 ≤ a (k + 1) := by
  induction k with
  | zero => simp [a, terms]
  | succ k ih =>
    have hne := next_set_nonempty k ih
    have hmem := Nat.sInf_mem hne
    exact hmem.1

private lemma a_succ_succ_not_mem (k : ℕ) : a (k + 2) ∉ terms k :=
  (Nat.sInf_mem (next_set_nonempty k (a_pos k))).2.1

private lemma a_succ_succ_le (k m : ℕ) (h1 : 1 ≤ m) (h2 : m ∉ terms k)
    (h3 : Ok (a (k + 1)) m) : a (k + 2) ≤ m :=
  Nat.sInf_le ⟨h1, h2, h3⟩

private lemma a_mapsTo : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn ⊢
  have h : n = (n - 1) + 1 := by omega
  rw [h]
  exact a_pos (n - 1)

private lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n1 hn1 n2 hn2 heq
  simp only [Set.mem_ofPred_eq] at hn1 hn2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : n1 = (n1 - 1) + 1 := by omega
    have h2 : n2 = (n2 - 2) + 2 := by omega
    have hmem : a n1 ∈ terms (n2 - 2) := by
      rw [h1]; exact a_mem_terms (by omega)
    have hnot : a n2 ∉ terms (n2 - 2) := by
      rw [h2]; exact a_succ_succ_not_mem (n2 - 2)
    exact hnot (heq ▸ hmem)
  · have h1 : n2 = (n2 - 1) + 1 := by omega
    have h2 : n1 = (n1 - 2) + 2 := by omega
    have hmem : a n2 ∈ terms (n1 - 2) := by
      rw [h1]; exact a_mem_terms (by omega)
    have hnot : a n1 ∉ terms (n1 - 2) := by
      rw [h2]; exact a_succ_succ_not_mem (n1 - 2)
    exact hnot (heq.symm ▸ hmem)

/-! ### Part 2: `Ok x m` for `m = p^(v+1) * 2^r * 10^b`, `p ∈ {19, 23}` -/

private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => (a * powMod a n m) % m

private lemma powMod_eq (a n m : ℕ) : powMod a n m = a ^ n % m := by
  induction n with
  | zero => simp [powMod]
  | succ n ih =>
    rw [powMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma div_mod_ten_eq (u p s : ℕ) (hp : 0 < p) :
    (10 ^ (s + 1) * u / p) % 10 = (10 * ((10 ^ s * u) % p)) / p := by
  set N := 10 ^ s * u
  have h1 : 10 ^ (s + 1) * u = p * (10 * (N / p)) + 10 * (N % p) := by
    have hdiv := Nat.div_add_mod N p
    have hN : 10 ^ (s + 1) * u = 10 * N := by rw [pow_succ']; ring
    linarith
  have h2 : 10 ^ (s + 1) * u / p = 10 * (N / p) + 10 * (N % p) / p := by
    rw [h1, Nat.mul_add_div hp]
  have h3 : 10 * (N % p) / p < 10 := by
    exact Nat.div_lt_of_lt_mul (by linarith [Nat.mod_lt N hp])
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]

private lemma digits_mod_19 :
    ∀ c : Fin 18, ∀ d : Fin 10,
      ∃ s : Fin 18, (10 * ((powMod 10 s.val 19 * (c.val + 1)) % 19)) / 19 = d.val := by
  decide

private lemma digits_mod_23 :
    ∀ c : Fin 22, ∀ d : Fin 10,
      ∃ s : Fin 22, (10 * ((powMod 10 s.val 23 * (c.val + 1)) % 23)) / 23 = d.val := by
  decide

private lemma ok_of_prime_mul (p x r b : ℕ) (hp : Nat.Prime p) (hp5 : ¬ p ∣ 5)
    (hfull : ∀ c, 1 ≤ c → c < p → ∀ d < 10, ∃ s, (10 * ((10 ^ s * c) % p)) / p = d)
    (hx : 1 ≤ x) :
    Ok x (p ^ (padicValNat p x + 1) * 2 ^ r * 10 ^ b) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p x
  obtain ⟨y, hy⟩ := pow_padicValNat_dvd (p := p) (n := x)
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hy; omega
  have hpy : ¬ p ∣ y := by
    intro hdvd
    have hv1 : 1 ≤ padicValNat p y := one_le_padicValNat_of_dvd hy_ne hdvd
    have hmul : padicValNat p x = v + padicValNat p y := by
      conv_lhs => rw [hy]
      rw [padicValNat.mul (pow_ne_zero v hp.ne_zero) hy_ne, padicValNat.prime_pow]
    omega
  set u := 5 ^ r * y
  have hpu : ¬ p ∣ u := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h5 | hy'
    · exact hp5 (hp.dvd_of_dvd_pow h5)
    · exact hpy hy'
  set c := u % p
  have hc1 : 1 ≤ c := by
    have : c ≠ 0 := fun h0 => hpu (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hc2 : c < p := Nat.mod_lt u hp.pos
  apply ok_of_all_digits
  intro d hd
  right; right
  obtain ⟨s, hs⟩ := hfull c hc1 hc2 d hd
  refine ⟨r + b + (s + 1), by omega, ?_⟩
  have hnum : 10 ^ (r + b + (s + 1)) * x =
      (p ^ v * 2 ^ r * 10 ^ b) * (10 ^ (s + 1) * u) := by
    rw [hy]
    have h10 : (10 : ℕ) ^ r = 2 ^ r * 5 ^ r := by rw [← mul_pow]; norm_num
    calc 10 ^ (r + b + (s + 1)) * (p ^ v * y)
        = 10 ^ r * 10 ^ b * 10 ^ (s + 1) * (p ^ v * y) := by rw [pow_add, pow_add]
      _ = (2 ^ r * 5 ^ r) * 10 ^ b * 10 ^ (s + 1) * (p ^ v * y) := by rw [h10]
      _ = (p ^ v * 2 ^ r * 10 ^ b) * (10 ^ (s + 1) * (5 ^ r * y)) := by ring
  have hden : p ^ (v + 1) * 2 ^ r * 10 ^ b = (p ^ v * 2 ^ r * 10 ^ b) * p := by
    rw [pow_succ]; ring
  have hpos_fac : 0 < p ^ v * 2 ^ r * 10 ^ b := by
    have := hp.pos; positivity
  rw [hnum, hden, Nat.mul_div_mul_left _ _ hpos_fac, div_mod_ten_eq u p s hp.pos]
  have hmod : (10 ^ s * u) % p = (10 ^ s * c) % p := by
    rw [Nat.mul_mod, Nat.mul_mod (10 ^ s) c, Nat.mod_mod]
  rw [hmod]
  exact hs

private lemma full_19 :
    ∀ c, 1 ≤ c → c < 19 → ∀ d < 10, ∃ s, (10 * ((10 ^ s * c) % 19)) / 19 = d := by
  intro c hc1 hc2 d hd
  obtain ⟨s, hs⟩ := digits_mod_19 ⟨c - 1, by omega⟩ ⟨d, hd⟩
  refine ⟨s.val, ?_⟩
  have hc : (c - 1) + 1 = c := by omega
  rw [powMod_eq, hc] at hs
  have hmod : (10 ^ s.val % 19 * c) % 19 = (10 ^ s.val * c) % 19 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [← hmod]
  exact hs

private lemma full_23 :
    ∀ c, 1 ≤ c → c < 23 → ∀ d < 10, ∃ s, (10 * ((10 ^ s * c) % 23)) / 23 = d := by
  intro c hc1 hc2 d hd
  obtain ⟨s, hs⟩ := digits_mod_23 ⟨c - 1, by omega⟩ ⟨d, hd⟩
  refine ⟨s.val, ?_⟩
  have hc : (c - 1) + 1 = c := by omega
  rw [powMod_eq, hc] at hs
  have hmod : (10 ^ s.val % 23 * c) % 23 = (10 ^ s.val * c) % 23 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [← hmod]
  exact hs

/-! ### Part 3: Density of `r * log 2 / log 10` mod 1 and uniform candidate bound -/

private lemma log2_div_log10_fract_ne_zero (n : ℕ) (hn : 0 < n) :
    Int.fract ((n : ℝ) * (Real.log 2 / Real.log 10)) ≠ 0 := by
  intro h0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  set x : ℝ := (n : ℝ) * (Real.log 2 / Real.log 10)
  have hx_pos : 0 < x := by positivity
  have hfloor : (⌊x⌋ : ℝ) = x := by
    have := Int.fract_eq_zero_iff.mp h0
    linarith [Int.self_sub_floor x]
  have hfl_pos : (0 : ℤ) < ⌊x⌋ := by
    exact_mod_cast (hfloor.symm ▸ hx_pos : (0 : ℝ) < (⌊x⌋ : ℝ))
  set m : ℕ := ⌊x⌋.toNat
  have hm_pos : 0 < m := by omega
  have hm_eq : (m : ℝ) = x := by
    have h1 : (m : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (by omega)
    rw [← hfloor, ← h1]
    norm_cast
  have hlog_eq : Real.log ((2 : ℝ) ^ n) = Real.log ((10 : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow]
    have hx' : x * Real.log 10 = (n : ℝ) * Real.log 2 := by
      simp only [x]; field_simp [hlog10.ne']
    rw [← hm_eq] at hx'
    linarith
  have hpow_real : (2 : ℝ) ^ n = (10 : ℝ) ^ m := by
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  have hpow_nat : (2 : ℕ) ^ n = 10 ^ m := by exact_mod_cast hpow_real
  have h5 : 5 ∣ 2 ^ n := by
    rw [hpow_nat]
    exact dvd_pow (by norm_num : 5 ∣ 10) (by omega)
  have h52 : 5 ∣ 2 := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5
  omega

private lemma exists_uniform_shift {L1 L2 : ℝ} (h0 : 0 < L1) (h12 : L1 < L2) (h2 : L2 < 1) :
    ∃ R : ℕ, ∀ y : ℝ, ∃ r ≤ R,
      L1 < Int.fract (y + (r : ℝ) * (Real.log 2 / Real.log 10)) ∧
      Int.fract (y + (r : ℝ) * (Real.log 2 / Real.log 10)) < L2 := by
  set α : ℝ := Real.log 2 / Real.log 10
  set δ : ℝ := L2 - L1
  have hδ : 0 < δ := by linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos_r : (0 : ℝ) < N := lt_trans (by positivity) hN_gt
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_r
  have hNδ : 1 < (N : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hN_gt
    linarith
  let f : Fin (N + 1) → Fin N := fun i =>
    ⟨⌊(N : ℝ) * Int.fract ((i.val : ℝ) * α)⌋.toNat, by
      have h1 : 0 ≤ (N : ℝ) * Int.fract ((i.val : ℝ) * α) :=
        mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)
      have h2' : (N : ℝ) * Int.fract ((i.val : ℝ) * α) < N := by
        have := Int.fract_lt_one ((i.val : ℝ) * α)
        nlinarith
      have hfl_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((i.val : ℝ) * α)⌋ := Int.floor_nonneg.mpr h1
      have hfl_lt : ⌊(N : ℝ) * Int.fract ((i.val : ℝ) * α)⌋ < N := Int.floor_lt.mpr h2'
      omega⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨i0, j0, hij0, hf0⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ i j : Fin (N + 1), i.val < j.val ∧ f i = f j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij0) with hlt | hlt
    · exact ⟨i0, j0, hlt, hf0⟩
    · exact ⟨j0, i0, hlt, hf0.symm⟩
  obtain ⟨i, j, hij, hfij⟩ := hpair
  set d : ℕ := j.val - i.val
  have hd_pos : 0 < d := by omega
  have hfl_eq :
      ⌊(N : ℝ) * Int.fract ((i.val : ℝ) * α)⌋ =
      ⌊(N : ℝ) * Int.fract ((j.val : ℝ) * α)⌋ := by
    have hnn_i : 0 ≤ ⌊(N : ℝ) * Int.fract ((i.val : ℝ) * α)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    have hnn_j : 0 ≤ ⌊(N : ℝ) * Int.fract ((j.val : ℝ) * α)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    have hval : (f i).val = (f j).val := congrArg Fin.val hfij
    dsimp only [f] at hval
    omega
  have hdiff_lt :
      Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) < δ ∧
      -δ < Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) := by
    have hi1 := Int.floor_le ((N : ℝ) * Int.fract ((i.val : ℝ) * α))
    have hi2 := Int.lt_floor_add_one ((N : ℝ) * Int.fract ((i.val : ℝ) * α))
    have hj1 := Int.floor_le ((N : ℝ) * Int.fract ((j.val : ℝ) * α))
    have hj2 := Int.lt_floor_add_one ((N : ℝ) * Int.fract ((j.val : ℝ) * α))
    rw [hfl_eq] at hi1 hi2
    constructor <;> nlinarith
  have hd_real : (d : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
    have : i.val + d = j.val := by omega
    have : (i.val : ℝ) + (d : ℝ) = (j.val : ℝ) := by exact_mod_cast this
    linarith
  have hd_decomp :
      (d : ℝ) * α =
        (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) +
        ((⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋ : ℤ) : ℝ) := by
    rw [hd_real]
    simp only [Int.fract, Int.cast_sub]
    ring
  have hne_fr : Int.fract ((j.val : ℝ) * α) ≠ Int.fract ((i.val : ℝ) * α) := by
    intro heq
    have hd_int : Int.fract ((d : ℝ) * α) = 0 := by
      rw [hd_decomp, heq, sub_self, zero_add, Int.fract_intCast]
    exact log2_div_log10_fract_ne_zero d hd_pos hd_int
  set β : ℝ := Int.fract ((d : ℝ) * α)
  rcases lt_or_gt_of_ne hne_fr.symm with hlt | hlt
  · -- Case 1: fract(i*α) < fract(j*α), so 0 < β < δ
    have hβ_eq : β = Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) := by
      rw [show β = Int.fract ((d : ℝ) * α) from rfl, hd_decomp, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [Int.fract_nonneg ((i.val : ℝ) * α), Int.fract_lt_one ((j.val : ℝ) * α)]⟩
    have hβ_pos : 0 < β := by linarith
    have hβ_lt : β < δ := by linarith [hdiff_lt.1]
    refine ⟨(⌊2 / β⌋.toNat + 1) * d, fun y => ?_⟩
    set x0 : ℝ := Int.fract y
    have hx0_nn : 0 ≤ x0 := Int.fract_nonneg y
    have hx0_lt : x0 < 1 := Int.fract_lt_one y
    set m : ℕ := ⌊(L1 + 1 - x0) / β⌋.toNat + 1
    have hnum_pos : 0 < (L1 + 1 - x0) / β := div_pos (by linarith) hβ_pos
    have hnum_le : (L1 + 1 - x0) / β ≤ 2 / β :=
      div_le_div_of_nonneg_right (by linarith) hβ_pos.le
    have hm_le : m ≤ ⌊2 / β⌋.toNat + 1 := by
      have hfl_le : ⌊(L1 + 1 - x0) / β⌋ ≤ ⌊2 / β⌋ := Int.floor_mono hnum_le
      have hfl_nn : 0 ≤ ⌊(L1 + 1 - x0) / β⌋ := Int.floor_nonneg.mpr hnum_pos.le
      omega
    refine ⟨m * d, Nat.mul_le_mul_right d hm_le, ?_⟩
    have hm_cast : (m : ℝ) = (⌊(L1 + 1 - x0) / β⌋ : ℝ) + 1 := by
      have hfl_nn : 0 ≤ ⌊(L1 + 1 - x0) / β⌋ := Int.floor_nonneg.mpr hnum_pos.le
      simp only [m, Nat.cast_add, Nat.cast_one]
      have : (⌊(L1 + 1 - x0) / β⌋.toNat : ℤ) = ⌊(L1 + 1 - x0) / β⌋ := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast congrArg (· + (1 : ℤ)) this
    have hlow : (L1 + 1 - x0) / β < (m : ℝ) := by
      rw [hm_cast]; exact Int.lt_floor_add_one _
    have hhigh : (m : ℝ) ≤ (L1 + 1 - x0) / β + 1 := by
      rw [hm_cast]; linarith [Int.floor_le ((L1 + 1 - x0) / β)]
    have hmβ_low : L1 + 1 - x0 < (m : ℝ) * β := by
      have := (div_lt_iff₀ hβ_pos).mp hlow; linarith
    have hmβ_high : (m : ℝ) * β < L2 + 1 - x0 := by
      have h1 : (m : ℝ) * β ≤ (L1 + 1 - x0) + β := by
        have := mul_le_mul_of_nonneg_right hhigh hβ_pos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ hβ_pos.ne'] at this
        exact this
      linarith
    have hfr_eq :
        Int.fract (y + ((m * d : ℕ) : ℝ) * α) = x0 + (m : ℝ) * β - 1 := by
      have hdecomp :
          y + ((m * d : ℕ) : ℝ) * α =
            (x0 + (m : ℝ) * β - 1) +
            ((⌊y⌋ + (m : ℤ) * ⌊(d : ℝ) * α⌋ + 1 : ℤ) : ℝ) := by
        push_cast
        simp only [x0, β, Int.fract]
        ring
      rw [hdecomp, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr_eq]
    exact ⟨by linarith, by linarith⟩
  · -- Case 2: fract(j*α) < fract(i*α), so 1 - δ < β < 1
    have hβ_eq : β = Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) + 1 := by
      have hdecomp2 :
          (d : ℝ) * α =
            (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) + 1) +
            ((⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋ - 1 : ℤ) : ℝ) := by
        rw [hd_decomp]; push_cast; ring
      rw [show β = Int.fract ((d : ℝ) * α) from rfl, hdecomp2, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg ((j.val : ℝ) * α), Int.fract_lt_one ((i.val : ℝ) * α)], by linarith⟩
    set γ : ℝ := 1 - β
    have hγ_pos : 0 < γ := by linarith
    have hγ_lt : γ < δ := by linarith [hdiff_lt.2]
    refine ⟨(⌊2 / γ⌋.toNat + 1) * d, fun y => ?_⟩
    set x0 : ℝ := Int.fract y
    have hx0_nn : 0 ≤ x0 := Int.fract_nonneg y
    have hx0_lt : x0 < 1 := Int.fract_lt_one y
    set m : ℕ := ⌊(x0 - (L2 - 1)) / γ⌋.toNat + 1
    have hnum_pos : 0 < (x0 - (L2 - 1)) / γ := div_pos (by linarith) hγ_pos
    have hnum_le : (x0 - (L2 - 1)) / γ ≤ 2 / γ :=
      div_le_div_of_nonneg_right (by linarith) hγ_pos.le
    have hm_le : m ≤ ⌊2 / γ⌋.toNat + 1 := by
      have hfl_le : ⌊(x0 - (L2 - 1)) / γ⌋ ≤ ⌊2 / γ⌋ := Int.floor_mono hnum_le
      have hfl_nn : 0 ≤ ⌊(x0 - (L2 - 1)) / γ⌋ := Int.floor_nonneg.mpr hnum_pos.le
      omega
    refine ⟨m * d, Nat.mul_le_mul_right d hm_le, ?_⟩
    have hm_cast : (m : ℝ) = (⌊(x0 - (L2 - 1)) / γ⌋ : ℝ) + 1 := by
      have hfl_nn : 0 ≤ ⌊(x0 - (L2 - 1)) / γ⌋ := Int.floor_nonneg.mpr hnum_pos.le
      simp only [m, Nat.cast_add, Nat.cast_one]
      have : (⌊(x0 - (L2 - 1)) / γ⌋.toNat : ℤ) = ⌊(x0 - (L2 - 1)) / γ⌋ := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast congrArg (· + (1 : ℤ)) this
    have hlow : (x0 - (L2 - 1)) / γ < (m : ℝ) := by
      rw [hm_cast]; exact Int.lt_floor_add_one _
    have hhigh : (m : ℝ) ≤ (x0 - (L2 - 1)) / γ + 1 := by
      rw [hm_cast]; linarith [Int.floor_le ((x0 - (L2 - 1)) / γ)]
    have hmγ_low : x0 - (L2 - 1) < (m : ℝ) * γ := by
      have := (div_lt_iff₀ hγ_pos).mp hlow; linarith
    have hmγ_high : (m : ℝ) * γ < x0 - (L1 - 1) := by
      have h1 : (m : ℝ) * γ ≤ (x0 - (L2 - 1)) + γ := by
        have := mul_le_mul_of_nonneg_right hhigh hγ_pos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ hγ_pos.ne'] at this
        exact this
      linarith
    have hfr_eq :
        Int.fract (y + ((m * d : ℕ) : ℝ) * α) = x0 - (m : ℝ) * γ + 1 := by
      have hdecomp :
          y + ((m * d : ℕ) : ℝ) * α =
            (x0 - (m : ℝ) * γ + 1) +
            ((⌊y⌋ + (m : ℤ) * ⌊(d : ℝ) * α⌋ + (m : ℤ) - 1 : ℤ) : ℝ) := by
        push_cast
        simp only [x0, γ, β, Int.fract]
        ring
      rw [hdecomp, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr_eq]
    exact ⟨by linarith, by linarith⟩

private lemma exists_uniform_pow2_allDigits (M B p : ℕ) (hM : 1 ≤ M) (hp : 1 ≤ p) :
    ∃ C : ℕ, ∀ v : ℕ, ∃ r b : ℕ,
      let m := p ^ (v + 1) * 2 ^ r * 10 ^ b
      B < m ∧ m ≤ C * p ^ v ∧ Ok m M := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  set L1 : ℝ := Real.log (1234567890 : ℝ) / Real.log 10 - 9
  set L2 : ℝ := Real.log (1234567891 : ℝ) / Real.log 10 - 9
  have hL1_pos : 0 < L1 := by
    have h1 : Real.log ((10 : ℝ) ^ 9) < Real.log (1234567890 : ℝ) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    have h2 : (9 : ℝ) < Real.log (1234567890 : ℝ) / Real.log 10 := by
      rw [lt_div_iff₀ hlog10]; linarith
    linarith
  have hL12 : L1 < L2 := by
    have h1 : Real.log (1234567890 : ℝ) < Real.log (1234567891 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 := div_lt_div_of_pos_right h1 hlog10
    linarith
  have hL2_lt : L2 < 1 := by
    have h1 : Real.log (1234567891 : ℝ) < Real.log ((10 : ℝ) ^ 10) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    have h2 : Real.log (1234567891 : ℝ) / Real.log 10 < 10 := by
      rw [div_lt_iff₀ hlog10]; linarith
    linarith
  obtain ⟨R, hR⟩ := exists_uniform_shift hL1_pos hL12 hL2_lt
  set b : ℕ := max (B + 1) (1234567891 * M)
  refine ⟨p * 2 ^ R * 10 ^ b, fun v => ?_⟩
  set y : ℝ := Real.log (((p ^ (v + 1) * 10 ^ b : ℕ) : ℝ) / (M : ℝ)) / Real.log 10
  obtain ⟨r, hrR, hfr1, hfr2⟩ := hR y
  refine ⟨r, b, ?_⟩
  dsimp only
  set m : ℕ := p ^ (v + 1) * 2 ^ r * 10 ^ b
  have hb_pow : max (B + 1) (1234567891 * M) ≤ 10 ^ b := le_ten_pow b
  have h10b_le_m : 10 ^ b ≤ m := by
    have h1 : 1 ≤ p ^ (v + 1) * 2 ^ r := by
      have : 1 ≤ p ^ (v + 1) := one_le_pow₀ hp
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      nlinarith
    calc 10 ^ b = 1 * 10 ^ b := (one_mul _).symm
      _ ≤ (p ^ (v + 1) * 2 ^ r) * 10 ^ b := Nat.mul_le_mul_right _ h1
  have hBm : B < m := by
    have : B + 1 ≤ 10 ^ b := le_trans (le_max_left _ _) hb_pow
    omega
  have hm_le : m ≤ (p * 2 ^ R * 10 ^ b) * p ^ v := by
    have h2r : 2 ^ r ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hrR
    calc m = (p * 2 ^ r * 10 ^ b) * p ^ v := by simp only [m]; rw [pow_succ]; ring
      _ ≤ (p * 2 ^ R * 10 ^ b) * p ^ v := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left p h2r
  refine ⟨hBm, hm_le, ?_⟩
  set z : ℝ := Real.log ((m : ℝ) / (M : ℝ)) / Real.log 10
  have hz_eq : z = y + (r : ℝ) * (Real.log 2 / Real.log 10) := by
    have hpv_pos : (0 : ℝ) < ((p ^ (v + 1) * 10 ^ b : ℕ) : ℝ) := by
      have : 0 < p ^ (v + 1) * 10 ^ b := by positivity
      exact_mod_cast this
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hmul : (m : ℝ) / (M : ℝ) = (((p ^ (v + 1) * 10 ^ b : ℕ) : ℝ) / (M : ℝ)) * (2 : ℝ) ^ r := by
      simp only [m]; push_cast; ring
    simp only [z, y]
    rw [hmul, Real.log_mul (div_pos hpv_pos hM_pos).ne' h2r_pos.ne', Real.log_pow]
    ring
  have hm_ge : 1234567891 * M ≤ m :=
    le_trans (le_trans (le_max_right _ _) hb_pow) h10b_le_m
  have hz_ge9 : (9 : ℝ) ≤ z := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hdiv_ge : (10 : ℝ) ^ 9 ≤ (m : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have h1 : (1234567891 : ℝ) * (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      nlinarith
    have hlog_ge : Real.log ((10 : ℝ) ^ 9) ≤ Real.log ((m : ℝ) / (M : ℝ)) :=
      Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_pow] at hlog_ge
    norm_num at hlog_ge
    simp only [z]
    rw [le_div_iff₀ hlog10]
    linarith
  have hfl_ge9 : (9 : ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr (by exact_mod_cast hz_ge9)
  set t : ℕ := (⌊z⌋ - 9).toNat
  have hfl_eq : (⌊z⌋ : ℝ) = (t : ℝ) + 9 := by
    have : (t : ℤ) = ⌊z⌋ - 9 := Int.toNat_of_nonneg (by omega)
    have : (t : ℤ) + 9 = ⌊z⌋ := by omega
    exact_mod_cast this.symm
  rw [← hz_eq] at hfr1 hfr2
  have hz_low : Real.log ((1234567890 : ℝ) * (10 : ℝ) ^ t) < Real.log ((m : ℝ) / (M : ℝ)) := by
    have h1 : L1 + (⌊z⌋ : ℝ) < z := by linarith [Int.self_sub_floor z]
    rw [hfl_eq] at h1
    simp only [L1, z] at h1
    have h2 : (Real.log (1234567890 : ℝ) / Real.log 10 + (t : ℝ)) * Real.log 10 <
        (Real.log ((m : ℝ) / (M : ℝ)) / Real.log 10) * Real.log 10 :=
      mul_lt_mul_of_pos_right (by linarith) hlog10
    rw [add_mul, div_mul_cancel₀ _ hlog10.ne', div_mul_cancel₀ _ hlog10.ne'] at h2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have hz_high : Real.log ((m : ℝ) / (M : ℝ)) < Real.log ((1234567891 : ℝ) * (10 : ℝ) ^ t) := by
    have h1 : z < L2 + (⌊z⌋ : ℝ) := by linarith [Int.self_sub_floor z]
    rw [hfl_eq] at h1
    simp only [L2, z] at h1
    have h2 : (Real.log ((m : ℝ) / (M : ℝ)) / Real.log 10) * Real.log 10 <
        (Real.log (1234567891 : ℝ) / Real.log 10 + (t : ℝ)) * Real.log 10 :=
      mul_lt_mul_of_pos_right (by linarith) hlog10
    rw [add_mul, div_mul_cancel₀ _ hlog10.ne', div_mul_cancel₀ _ hlog10.ne'] at h2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) / (M : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact div_pos hm_pos hM_pos
  have hreal_low : (1234567890 : ℝ) * (10 : ℝ) ^ t < (m : ℝ) / (M : ℝ) :=
    (Real.log_lt_log_iff (by positivity) hm_pos_r).mp hz_low
  have hreal_high : (m : ℝ) / (M : ℝ) < (1234567891 : ℝ) * (10 : ℝ) ^ t :=
    (Real.log_lt_log_iff hm_pos_r (by positivity)).mp hz_high
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hnat_low : 1234567890 * (M * 10 ^ t) < m := by
    have : (1234567890 : ℝ) * ((M : ℝ) * (10 : ℝ) ^ t) < (m : ℝ) := by
      have := (lt_div_iff₀ hM_pos_r).mp hreal_low
      linarith
    exact_mod_cast this
  have hnat_high : m < 1234567891 * (M * 10 ^ t) := by
    have : (m : ℝ) < (1234567891 : ℝ) * ((M : ℝ) * (10 : ℝ) ^ t) := by
      have := (div_lt_iff₀ hM_pos_r).mp hreal_high
      linarith
    exact_mod_cast this
  have hdiv_eq : (m / M) / 10 ^ t = 1234567890 := by
    rw [Nat.div_div_eq_div_mul]
    have hden_pos : 0 < M * 10 ^ t := by positivity
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hden_pos).mpr (by linarith))
    · exact (Nat.le_div_iff_mul_le hden_pos).mpr (by linarith)
  exact ok_of_div_pow_eq m M t hdiv_eq

/-! ### Part 4: Surjectivity by contradiction and final theorem -/

private lemma a_surjOn : Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  by_contra hnot
  have hex : ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ M := by
    simp only [Set.SurjOn, Set.subset_def, Set.mem_image, Set.mem_ofPred_eq, not_forall,
      not_exists, not_and] at hnot
    obtain ⟨M, hM1, hM2⟩ := hnot
    exact ⟨M, hM1, hM2⟩
  classical
  set M : ℕ := Nat.find hex
  have hM_spec : 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ M := Nat.find_spec hex
  have hM_min : ∀ y, 1 ≤ y → y < M → ∃ n, 1 ≤ n ∧ a n = y := by
    intro y hy1 hyM
    by_contra hny
    simp only [not_exists, not_and] at hny
    exact Nat.find_min hex hyM ⟨hy1, hny⟩
  have hM_not_mem : ∀ k : ℕ, M ∉ terms k := by
    intro k hmem
    obtain ⟨j, _, hj⟩ := (mem_terms_iff k M).mp hmem
    exact hM_spec.2 (j + 1) (by omega) hj
  -- Find N0 such that all 1 ≤ y < M appear in terms N0
  have hN0_ex : ∃ N0 : ℕ, ∀ y, 1 ≤ y → y < M → y ∈ terms N0 := by
    have haux : ∀ L : ℕ, L ≤ M → ∃ N0 : ℕ, ∀ y, 1 ≤ y → y < L → y ∈ terms N0 := by
      intro L
      induction L with
      | zero => intro _; exact ⟨0, fun _ _ h => by omega⟩
      | succ L ih =>
        intro hLM
        obtain ⟨N1, hN1⟩ := ih (by omega)
        by_cases hL0 : L = 0
        · refine ⟨N1, fun y hy1 hyL => by omega⟩
        · obtain ⟨n, hn1, hna⟩ := hM_min L (by omega) (by omega)
          refine ⟨max N1 (n - 1), fun y hy1 hyL => ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hyL) with hlt | rfl
          · exact terms_mono (le_max_left _ _) _ (hN1 y hy1 hlt)
          · have : n = (n - 1) + 1 := by omega
            rw [← hna, this]
            exact a_mem_terms (le_max_right _ _)
    exact haux M le_rfl
  obtain ⟨N0, hN0⟩ := hN0_ex
  obtain ⟨B, hB⟩ := list_bound (terms N0)
  -- Never-visited lemma: any m > B with Ok m M never enters terms k
  have hnever : ∀ m, B < m → Ok m M → ∀ k : ℕ, m ∉ terms k := by
    intro m hBm hok k hm
    obtain ⟨j, _, hj⟩ := (mem_terms_iff k m).mp hm
    have hj_ge : N0 ≤ j := by
      by_contra hlt
      have hmem0 : m ∈ terms N0 := hj ▸ a_mem_terms (by omega)
      have := hB m hmem0
      omega
    have hleM : a (j + 2) ≤ M :=
      a_succ_succ_le j M hM_spec.1 (hM_not_mem j) (hj.symm ▸ hok)
    have hgeM : M ≤ a (j + 2) := by
      by_contra hlt
      have hpos2 : 1 ≤ a (j + 2) := a_pos (j + 1)
      have hmemj : a (j + 2) ∈ terms j := terms_mono hj_ge _ (hN0 _ hpos2 (by omega))
      exact a_succ_succ_not_mem j hmemj
    have heqM : a (j + 2) = M := le_antisymm hleM hgeM
    exact hM_spec.2 (j + 2) (by omega) heqM
  -- Uniform bounds for p = 19 and p = 23
  obtain ⟨C19, hC19⟩ := exists_uniform_pow2_allDigits M B 19 hM_spec.1 (by omega)
  obtain ⟨C23, hC23⟩ := exists_uniform_pow2_allDigits M B 23 hM_spec.1 (by omega)
  set C : ℕ := max C19 C23
  have hbound19 : ∀ k : ℕ, a (k + 2) ≤ C * 19 ^ padicValNat 19 (a (k + 1)) := by
    intro k
    obtain ⟨r, b, hBm, hmle, hokM⟩ := hC19 (padicValNat 19 (a (k + 1)))
    set m := 19 ^ (padicValNat 19 (a (k + 1)) + 1) * 2 ^ r * 10 ^ b
    have hnot : m ∉ terms k := hnever m hBm hokM k
    have hokx : Ok (a (k + 1)) m :=
      ok_of_prime_mul 19 (a (k + 1)) r b (by norm_num) (by norm_num) full_19 (a_pos k)
    have hle : a (k + 2) ≤ m := a_succ_succ_le k m (by omega) hnot hokx
    exact le_trans hle (le_trans hmle (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hbound23 : ∀ k : ℕ, a (k + 2) ≤ C * 23 ^ padicValNat 23 (a (k + 1)) := by
    intro k
    obtain ⟨r, b, hBm, hmle, hokM⟩ := hC23 (padicValNat 23 (a (k + 1)))
    set m := 23 ^ (padicValNat 23 (a (k + 1)) + 1) * 2 ^ r * 10 ^ b
    have hnot : m ∉ terms k := hnever m hBm hokM k
    have hokx : Ok (a (k + 1)) m :=
      ok_of_prime_mul 23 (a (k + 1)) r b (by norm_num) (by norm_num) full_23 (a_pos k)
    have hle : a (k + 2) ≤ m := a_succ_succ_le k m (by omega) hnot hokx
    exact le_trans hle (le_trans hmle (Nat.mul_le_mul_right _ (le_max_right _ _)))
  have hsq : ∀ k : ℕ, a (k + 2) ^ 2 ≤ C ^ 2 * a (k + 1) := by
    intro k
    have h19 := hbound19 k
    have h23 := hbound23 k
    have hdvd19 : 19 ^ padicValNat 19 (a (k + 1)) ∣ a (k + 1) := pow_padicValNat_dvd
    have hdvd23 : 23 ^ padicValNat 23 (a (k + 1)) ∣ a (k + 1) := pow_padicValNat_dvd
    have hcop : Nat.Coprime (19 ^ padicValNat 19 (a (k + 1))) (23 ^ padicValNat 23 (a (k + 1))) :=
      Nat.Coprime.pow _ _ (by norm_num)
    have hprod_le : 19 ^ padicValNat 19 (a (k + 1)) * 23 ^ padicValNat 23 (a (k + 1)) ≤ a (k + 1) :=
      Nat.le_of_dvd (by linarith [a_pos k]) (hcop.mul_dvd_of_dvd_of_dvd hdvd19 hdvd23)
    calc a (k + 2) ^ 2 = a (k + 2) * a (k + 2) := sq _
      _ ≤ (C * 19 ^ padicValNat 19 (a (k + 1))) * (C * 23 ^ padicValNat 23 (a (k + 1))) :=
          Nat.mul_le_mul h19 h23
      _ = C ^ 2 * (19 ^ padicValNat 19 (a (k + 1)) * 23 ^ padicValNat 23 (a (k + 1))) := by ring
      _ ≤ C ^ 2 * a (k + 1) := Nat.mul_le_mul_left _ hprod_le
  set K : ℕ := max (a 1) (C ^ 2)
  have hbdd : ∀ k : ℕ, a (k + 1) ≤ K := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have h1 := hsq k
      have h2 : C ^ 2 ≤ K := le_max_right _ _
      have h3 : a (k + 2) ^ 2 ≤ K ^ 2 := by
        calc a (k + 2) ^ 2 ≤ C ^ 2 * a (k + 1) := h1
          _ ≤ K * K := Nat.mul_le_mul h2 ih
          _ = K ^ 2 := (sq K).symm
      nlinarith
  let g : Fin (K + 2) → Fin (K + 1) := fun i =>
    ⟨a (i.val + 1), by have := hbdd i.val; omega⟩
  have hcard : Fintype.card (Fin (K + 1)) < Fintype.card (Fin (K + 2)) := by simp
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have haeq : a (i.val + 1) = a (j.val + 1) := congrArg Fin.val hge
  have heq_val : i.val + 1 = j.val + 1 := a_injOn (by simp) (by simp) haeq
  exact hij (Fin.ext (by omega))

theorem main_proof : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  ⟨a_mapsTo, a_injOn, a_surjOn⟩

end OMA.A265740Proof

open OMA.A265740Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a265740.main :=
  main_proof
