import OMAStatements.S_oeis_a280940
import Mathlib

open OMA.S_oeis_a280940

/-- Add `x` to the first entry. -/
def OMA.a280940_bump (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (y + x) :: ys

theorem OMA.a280940_seg (f : ℕ → ℤ) (p r : ℕ) :
    (List.range (p + r)).map f = (List.range p).map f ++ (List.range r).map (fun t => f (p + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- Number of intervals `(b, a]` of the list containing `z`. -/
def OMA.a280940_cov : List (ℤ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | q :: J, z => (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a280940_cov J z

/-- Intervals listed with strictly decreasing end points. -/
def OMA.a280940_Val : List (ℤ × ℤ) → Prop
  | [] => True
  | [q] => q.1 < q.2
  | q :: q' :: r => q.1 < q.2 ∧ q'.2 < q.2 ∧ q'.1 < q.1 ∧ OMA.a280940_Val (q' :: r)

theorem OMA.a280940_valle : ∀ (J : List (ℤ × ℤ)) (q0 : ℤ × ℤ), OMA.a280940_Val (q0 :: J) →
    ∀ q ∈ q0 :: J, q.2 ≤ q0.2 ∧ q.1 ≤ q0.1 ∧ q.1 < q.2
  | [], q0, h => by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨le_rfl, le_rfl, h⟩
  | q1 :: J, q0, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨le_rfl, le_rfl, h1⟩
    · have := OMA.a280940_valle J q1 h4 q hq
      exact ⟨by omega, by omega, this.2.2⟩

theorem OMA.a280940_cov0 (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 < z) :
    OMA.a280940_cov J z = 0 := by
  induction J with
  | nil => rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a280940_cov J z = 0
    rw [if_neg (by have := h q List.mem_cons_self; omega),
      ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    rfl

theorem OMA.a280940_covnn (J : List (ℤ × ℤ)) (z : ℤ) : 0 ≤ OMA.a280940_cov J z := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show 0 ≤ (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a280940_cov J z
    split_ifs <;> omega

/-- The sweep of an interval list: the coverage at `hi, hi - 1, ...`. -/
def OMA.a280940_sw (I : List (ℤ × ℤ)) (hi : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun t : ℕ => OMA.a280940_cov I (hi - (t : ℤ)))

theorem OMA.a280940_row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem OMA.a280940_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a280940_row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp only [Nat.succ_eq_add_one] at this
    linarith

/-- Position `q` (counted from the centre) lies in one of the legs `k, k+1, ...`. -/
theorem OMA.a280940_tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    q ≤ srsLegTail n k ↔ k * (k + 2 * q - 1) ≤ 2 * n := by
  unfold srsLegTail
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have e1 : c + 1 + 2 * (p + 1) - 1 = c + 2 * p + 2 := by omega
  rw [e1]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (c + 1)
  have hL : (c + 1) * (c + 2 * p + 2) = (c + 1) * (c + 1 + 1) + 2 * (p * (c + 1)) := by ring
  by_cases h : 1 ≤ c + 1 ∧ (c + 1) * (c + 1 + 1) ≤ 2 * n
  · rw [if_pos h, Nat.le_div_iff_mul_le (by omega : 0 < 2 * (c + 1))]
    have hP : (p + 1) * (2 * (c + 1)) = 2 * (p * (c + 1)) + 2 * (c + 1) := by ring
    rw [hP, hL]
    have h2 := h.2
    generalize (c + 1) * (c + 1 + 1) = R at ht h2 ⊢
    generalize p * (c + 1) = M
    omega
  · rw [if_neg h]
    constructor
    · intro h0
      omega
    · intro h0
      exfalso
      apply h
      refine ⟨by omega, ?_⟩
      rw [hL] at h0
      omega

theorem OMA.a280940_anti (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (OMA.a280940_tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (OMA.a280940_tail n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.a280940_anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (OMA.a280940_anti n m (by omega)) ih

theorem OMA.a280940_eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

theorem OMA.a280940_T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `acc`, have already been read). -/

theorem OMA.a280940_flen (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem OMA.a280940_fget (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
    ∑ i ∈ Finset.range j, f (i + 1) ≤ t → t < ∑ i ∈ Finset.range (j + 1), f (i + 1) →
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).getD t 0 =
      g (j + 1) := by
  intro r
  induction r with
  | zero => intro j t hj; omega
  | succ r ih =>
    intro j t hj h1 h2
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hlen := OMA.a280940_flen f g r
    by_cases hjr : j < r
    · have hmono : ∑ i ∈ Finset.range (j + 1), f (i + 1) ≤ ∑ i ∈ Finset.range r, f (i + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      rw [List.getD_append _ _ _ _ (by rw [hlen]; omega)]
      exact ih j t hjr h1 h2
    · have hjr' : j = r := by omega
      subst hjr'
      rw [Finset.sum_range_succ] at h2
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; exact h1), hlen]
      exact List.getD_replicate _ (by omega)

/-- For `n = 2^s m` with `m` odd, the width of leg `j` is the number of divisors `d` of `m` with
`d ≤ j < 2^(s+1) d`. -/
theorem OMA.a280940_width (s m j : ℕ) (hm : m % 2 = 1) (hj : j ≤ 2 ^ s * m) :
    srsLegWidth (2 ^ s * m) j =
      ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 (2 ^ s * m) i else -a237048 (2 ^ s * m) i) =
      (if i % 2 = 1 ∧ i ∣ 2 ^ s * m then (1 : ℤ) else 0) -
        (if i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hp : 0 < 2 ^ s := by positivity
  have hM : 2 ^ (s + 1) = 2 * 2 ^ s := by
    rw [pow_succ]
    ring
  have hodd : ∀ i c : ℕ, m = i * c → i % 2 = 1 := by
    intro i c hc
    by_contra ho
    have h0 : i % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, h0] at hm
    simp at hm
  have c1 : (Finset.Icc 1 j).filter (fun i => i % 2 = 1 ∧ i ∣ 2 ^ s * m) =
      m.divisors.filter (fun d => d ≤ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      have hc : Nat.Coprime i 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact ⟨⟨(Nat.Coprime.pow_right s hc).dvd_of_dvd_mul_left h4, by omega⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      obtain ⟨c, hc⟩ := h1
      refine ⟨⟨?_, h3⟩, hodd i c hc, Dvd.dvd.mul_left ⟨c, hc⟩ (2 ^ s)⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        omega
      · exact h0
  have c2 : (Finset.Icc 1 j).filter (fun i => i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2)) =
      (m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).image (fun d => 2 ^ (s + 1) * d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      rw [show 2 * h / 2 = h from by omega] at h4
      obtain ⟨t, ht⟩ := h4
      have e : 2 ^ s * m = 2 * h * t + h := by omega
      have e2 : h * (2 * t + 1) = 2 ^ s * m := by
        rw [e]
        ring
      have hcop : Nat.Coprime (2 ^ s) (2 * t + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      obtain ⟨d, rfl⟩ : 2 ^ s ∣ h := hcop.dvd_of_dvd_mul_right ⟨m, e2⟩
      have e3 : 2 ^ s * (d * (2 * t + 1)) = 2 ^ s * m := by
        rw [← e2]
        ring
      have e4 : d * (2 * t + 1) = m := Nat.eq_of_mul_eq_mul_left hp e3
      refine ⟨d, ⟨⟨⟨2 * t + 1, e4.symm⟩, by omega⟩, ?_⟩, ?_⟩
      · rw [hM]
        have : 2 * 2 ^ s * d = 2 * (2 ^ s * d) := by ring
        omega
      · rw [hM]
        ring
    · rintro ⟨d, ⟨⟨⟨c, hc⟩, _⟩, h3⟩, rfl⟩
      have hc1 : c % 2 = 1 := hodd c d (by rw [hc]; ring)
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0
          omega
        · exact h0
      have e : 2 ^ (s + 1) * d = 2 * (2 ^ s * d) := by
        rw [hM]
        ring
      have hpd : 1 ≤ 2 ^ s * d := Nat.mul_pos hp hd1
      refine ⟨⟨by omega, h3⟩, by omega, ?_⟩
      obtain ⟨u, hu⟩ : ∃ u, c = 2 * u + 1 := ⟨c / 2, by omega⟩
      rw [e, show 2 * (2 ^ s * d) / 2 = 2 ^ s * d from by omega]
      refine ⟨u, ?_⟩
      apply Nat.sub_eq_of_eq_add
      rw [hc, hu]
      ring
  have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (by positivity) hab
  rw [c1, c2, Finset.card_image_of_injective _ hinj]
  have hMd : ∀ d : ℕ, d ≤ 2 ^ (s + 1) * d := fun d => Nat.le_mul_of_pos_left d (by positivity)
  have hs := Finset.card_filter_add_card_filter_not (s := m.divisors.filter (fun d => d ≤ j))
    (fun d => 2 ^ (s + 1) * d ≤ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hs
  have e1 : m.divisors.filter (fun d => d ≤ j ∧ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j) := by
    apply Finset.filter_congr
    intro d _
    have := hMd d
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e2 : m.divisors.filter (fun d => d ≤ j ∧ ¬ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => ⟨h.1, by omega⟩
    · exact fun h => ⟨h.1, by omega⟩
  rw [e1, e2] at hs
  have hs' : ((m.divisors.filter (fun d => d ≤ j)).card : ℤ) =
      ((m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).card : ℤ) +
        ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
    exact_mod_cast hs.symm
  linarith

theorem OMA.a280940_T1 (n : ℕ) : srsLegTail n 1 = n := by
  apply OMA.a280940_eq
  intro q hq
  rw [OMA.a280940_tail _ _ _ le_rfl hq]
  omega

/-- The tail at a divisor `d` of the odd part. -/
theorem OMA.a280940_Td (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply OMA.a280940_eq
  intro q hq
  rw [OMA.a280940_tail _ _ _ hd hq, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at `2^(s+1) d`. -/
theorem OMA.a280940_TMd (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd
  apply OMA.a280940_eq
  intro q hq
  rw [OMA.a280940_tail _ _ _ hpos hq, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem OMA.a280940_cum (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (srsLegTail n (u + 1) - srsLegTail n (u + 1 + 1)) + srsLegTail n (i + 1) =
      srsLegTail n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := OMA.a280940_anti n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the width of the leg containing it. -/
theorem OMA.a280940_Hget (n t : ℕ) (ht : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ srsLegTail n (j + 1) < n - t ∧ n - t ≤ srsLegTail n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have hrow := OMA.a280940_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a280940_T0 _ _ hrow.2
  have hex : ∃ j', srsLegTail n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := OMA.a280940_T1 n
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, zero_add] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hspec := Nat.find_spec hex
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  have hle := Nat.find_le (h := hex) (show srsLegTail n (srsRowLen n + 1) < n - t by omega)
  rw [hj] at hspec hle
  refine ⟨j + 1, by omega, hle, hspec, by omega, ?_⟩
  have c1 := OMA.a280940_cum n j
  have c2 := OMA.a280940_cum n (j + 1)
  exact OMA.a280940_fget (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem OMA.a280940_Hlen (n : ℕ) : (srsWidthsHalf n).length = n := by
  have hrow := OMA.a280940_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a280940_T0 _ _ hrow.2
  have c := OMA.a280940_cum n (srsRowLen n)
  have hT1 := OMA.a280940_T1 n
  have := OMA.a280940_flen (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((List.range (srsRowLen n)).map fun idx => List.replicate
    (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def OMA.a280940_w (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ srsLegTail (2 ^ s * m) d)).card

theorem OMA.a280940_Hval (s m t : ℕ) (hm : m % 2 = 1) (ht : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (OMA.a280940_w s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, h1, h2, hv⟩ := OMA.a280940_Hget (2 ^ s * m) t ht
  have hjn : j ≤ 2 ^ s * m := by
    have h := (OMA.a280940_le (2 ^ s * m) j).mp hjr
    by_contra hc
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, OMA.a280940_width s m j hm hjn]
  unfold OMA.a280940_w
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ srsLegTail (2 ^ s * m) d) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd1
    constructor
    · rintro ⟨a1, a2⟩
      have b1 := OMA.a280940_anti' (2 ^ s * m) d hd1 j a1
      have b2 := OMA.a280940_anti' (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, a2⟩
      constructor
      · by_contra hc
        have := OMA.a280940_anti' (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra hc
        have := OMA.a280940_anti' (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem OMA.a280940_tget (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem OMA.a280940_wle (s m x : ℕ) (h : 0 < OMA.a280940_w s m x) : x ≤ 2 ^ s * m := by
  unfold OMA.a280940_w at h
  rw [Finset.card_pos] at h
  obtain ⟨d, hd⟩ := h
  rw [Finset.mem_filter] at hd
  have := OMA.a280940_anti' (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors hd.1)
  rw [OMA.a280940_T1] at this
  omega

/-- Every entry of the full list, in terms of its distance from the centre. -/
theorem OMA.a280940_Fval (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (OMA.a280940_w s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have hlen := OMA.a280940_Hlen (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht, List.getD_append _ _ _ _ (by rw [hlen]; exact ht)]
    exact OMA.a280940_Hval s m t hm ht
  · rw [if_neg ht, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, OMA.a280940_tget]
    by_cases h2 : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [List.getD_reverse _ (by rw [hlen]; exact h2), hlen,
        OMA.a280940_Hval s m _ hm (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, hlen]; omega)]
      have hz : OMA.a280940_w s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := OMA.a280940_wle s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hz]
      rfl

theorem OMA.a280940_sdmem (n d : ℕ) (hn : 1 ≤ n) : d ∈ sortedDivisors n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold sortedDivisors
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.2), h⟩

theorem OMA.a280940_sdpw (n : ℕ) : (sortedDivisors n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem OMA.a280940_sdnd (n : ℕ) : (sortedDivisors n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem OMA.a280940_sdhead (n : ℕ) (hn : 1 ≤ n) : ∃ tl, sortedDivisors n = 1 :: tl := by
  have h1 : 1 ∈ sortedDivisors n := (OMA.a280940_sdmem n 1 hn).mpr ⟨le_rfl, one_dvd n⟩
  have hpw := OMA.a280940_sdpw n
  have hmem := fun x => OMA.a280940_sdmem n x hn
  generalize sortedDivisors n = D at h1 hpw hmem
  cases D with
  | nil => simp at h1
  | cons x tl =>
    have hx1 := ((hmem x).mp List.mem_cons_self).1
    rcases List.mem_cons.mp h1 with h | h
    · exact ⟨tl, by rw [← h]⟩
    · have := (List.pairwise_cons.mp hpw).1 1 h
      omega

theorem OMA.a280940_sdfin (n : ℕ) (hn : 1 ≤ n) : (sortedDivisors n).toFinset = n.divisors := by
  ext d
  rw [List.mem_toFinset, OMA.a280940_sdmem n d hn, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), h.1⟩

theorem OMA.a280940_covmap (iv : ℕ → ℤ × ℤ) (z : ℤ) : ∀ ds : List ℕ, ds.Nodup →
    OMA.a280940_cov (ds.map iv) z =
      ((ds.toFinset.filter (fun d => (iv d).1 < z ∧ z ≤ (iv d).2)).card : ℤ)
  | [], _ => by simp [OMA.a280940_cov]
  | d :: ds, h => by
    rw [List.nodup_cons] at h
    show (if (iv d).1 < z ∧ z ≤ (iv d).2 then 1 else 0) + OMA.a280940_cov (ds.map iv) z = _
    rw [OMA.a280940_covmap iv z ds h.2, List.toFinset_cons, Finset.filter_insert]
    by_cases hc : (iv d).1 < z ∧ z ≤ (iv d).2
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (fun hm =>
        h.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1))]
      push_cast
      ring
    · rw [if_neg hc, if_neg hc]
      ring

/-- Right end of the interval of the divisor `d` (signed distance from the centre). -/
def OMA.a280940_Az (s m d : ℕ) : ℤ := (((2 ^ (s + 1) * (m / d) : ℕ) : ℤ) + 1 - (d : ℤ)) / 2

/-- Left end (exclusive) of the interval of the divisor `d`. -/
def OMA.a280940_Bz (s m d : ℕ) : ℤ := (((m / d : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2

theorem OMA.a280940_par (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2] at h ⊢

theorem OMA.a280940_ev (s x : ℕ) : (2 ^ (s + 1) * x) % 2 = 0 := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc]
  omega

/-- Arithmetic of the intervals of two divisors `d < d'` of the odd number `m`. -/
theorem OMA.a280940_J (s d c d' c' : ℕ) (hm : (d * c) % 2 = 1) (he : d * c = d' * c') (h : d < d')
    (hd1 : 1 ≤ d) :
    OMA.a280940_Az s (d * c) d' < OMA.a280940_Az s (d * c) d ∧
      OMA.a280940_Bz s (d * c) d' < OMA.a280940_Bz s (d * c) d ∧
      (OMA.a280940_Az s (d * c) d' < OMA.a280940_Bz s (d * c) d ↔ 2 ^ (s + 1) * d < d') := by
  have hp := OMA.a280940_par d c hm
  have hp' := OMA.a280940_par d' c' (by rw [← he]; exact hm)
  have hc'1 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · rw [h0] at hp'
      omega
    · exact h0
  have hcc : c' < c := by
    by_contra hc
    have h1 : d * c ≤ d * c' := Nat.mul_le_mul_left d (by omega)
    have h2 : d * c' < d' * c' := Nat.mul_lt_mul_of_pos_right h hc'1
    omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have e2 : (d * c) / d' = c' := by rw [he]; exact Nat.mul_div_cancel_left c' (by omega)
  have m1 : 2 ^ (s + 1) * (c' + 1) ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_left _ hcc
  have m2 : 2 ^ (s + 1) * (d + 1) ≤ 2 ^ (s + 1) * d' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at m1 m2
  have v1 := OMA.a280940_ev s c
  have v2 := OMA.a280940_ev s c'
  have v3 := OMA.a280940_ev s d
  have v4 := OMA.a280940_ev s d'
  unfold OMA.a280940_Az OMA.a280940_Bz
  rw [e1, e2]
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro hlt
    by_contra hge
    have h3 : c * d ≤ c' * (2 ^ (s + 1) * d) := by
      calc c * d = d' * c' := by rw [← he]; ring
        _ ≤ (2 ^ (s + 1) * d) * c' := Nat.mul_le_mul_right c' (by omega)
        _ = c' * (2 ^ (s + 1) * d) := by ring
    have h4 : c ≤ 2 ^ (s + 1) * c' := by
      apply Nat.le_of_mul_le_mul_right (c := d) _ hd1
      calc c * d ≤ c' * (2 ^ (s + 1) * d) := h3
        _ = 2 ^ (s + 1) * c' * d := by ring
    omega
  · intro hlt
    have h3 : 2 ^ (s + 1) * c' * d < c * d := by
      calc 2 ^ (s + 1) * c' * d = c' * (2 ^ (s + 1) * d) := by ring
        _ < c' * d' := Nat.mul_lt_mul_of_pos_left hlt hc'1
        _ = c * d := by rw [Nat.mul_comm c d, he]; ring
    have h4 : 2 ^ (s + 1) * c' < c := Nat.lt_of_mul_lt_mul_right h3
    omega

theorem OMA.a280940_Jpos (s d c : ℕ) (hm : (d * c) % 2 = 1) (hd1 : 1 ≤ d) :
    OMA.a280940_Bz s (d * c) d < OMA.a280940_Az s (d * c) d ∧
      2 * (OMA.a280940_Az s (d * c) d - OMA.a280940_Bz s (d * c) d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((d * c / d : ℕ) : ℤ)) := by
  have hp := OMA.a280940_par d c hm
  have hc1 : 1 ≤ c := by omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have m1 : 2 * c ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_right c hM
  have m2 : 2 * d ≤ 2 ^ (s + 1) * d := Nat.mul_le_mul_right d hM
  have v1 := OMA.a280940_ev s c
  have v3 := OMA.a280940_ev s d
  unfold OMA.a280940_Az OMA.a280940_Bz
  rw [e1]
  constructor
  · omega
  · have hA : (((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - (d : ℤ)) / 2 * 2 = ((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - d := by
      omega
    have hB : (((c : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2 * 2 = (c : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ) := by
      omega
    push_cast at hA hB ⊢
    linear_combination hA - hB

/-- The interval of the divisor `d` of the odd part. -/
def OMA.a280940_ivJ (s m d : ℕ) : ℤ × ℤ := (OMA.a280940_Bz s m d, OMA.a280940_Az s m d)

theorem OMA.a280940_dir (s d c x : ℕ) (hd1 : 1 ≤ d) (hx : 1 ≤ x) (z : ℤ) (hz : z = x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (OMA.a280940_Bz s (d * c) d < z ∧ z ≤ OMA.a280940_Az s (d * c) d) := by
  rw [OMA.a280940_TMd s d c hd1, OMA.a280940_Td s d c hd1]
  unfold OMA.a280940_Az OMA.a280940_Bz
  rw [Nat.mul_div_cancel_left c hd1]
  omega

theorem OMA.a280940_mir (s d c x : ℕ) (hm : (d * c) % 2 = 1) (hx : 1 ≤ x) (z : ℤ) (hz : z = 2 - x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (OMA.a280940_Bz s (d * c) c < z ∧ z ≤ OMA.a280940_Az s (d * c) c) := by
  have hp := OMA.a280940_par d c hm
  have hd1 : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have v1 := OMA.a280940_ev s c
  have v3 := OMA.a280940_ev s d
  rw [OMA.a280940_TMd s d c hd1, OMA.a280940_Td s d c hd1]
  unfold OMA.a280940_Az OMA.a280940_Bz
  rw [Nat.mul_div_cancel d hc1]
  omega

/-- Every entry of the full list is the coverage of the intervals at its signed position. -/
theorem OMA.a280940_F1 (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      OMA.a280940_cov ((sortedDivisors m).map (OMA.a280940_ivJ s m)) (((2 ^ s * m : ℕ) : ℤ) - t) := by
  have hm1 : 1 ≤ m := by omega
  rw [OMA.a280940_Fval s m t hm, OMA.a280940_covmap _ _ _ (OMA.a280940_sdnd m),
    OMA.a280940_sdfin m hm1]
  unfold OMA.a280940_w
  congr 1
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht]
    congr 1
    apply Finset.filter_congr
    intro d hd
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact OMA.a280940_dir s d c _ hd1 (by omega) _ (by push_cast [Nat.cast_sub ht.le]; ring)
  · rw [if_neg ht]
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
      obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd.1).1
      have hp := OMA.a280940_par d c hm
      beta_reduce
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro_left d rfl, by omega⟩,
        (OMA.a280940_mir s d c _ hm (by omega) _ (by omega)).mp hd.2⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨f, hf⟩ := (Nat.mem_divisors.mp he.1).1
      rw [Nat.mul_comm] at hf
      subst hf
      have hp := OMA.a280940_par f e hm
      beta_reduce
      rw [Nat.mul_div_cancel f (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro e rfl, by omega⟩,
        (OMA.a280940_mir s f e _ hm (by omega) _ (by omega)).mpr he.2⟩
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)

theorem OMA.a280940_full (s m : ℕ) (hm : m % 2 = 1) :
    srsWidthsFull (2 ^ s * m) = OMA.a280940_sw ((sortedDivisors m).map (OMA.a280940_ivJ s m))
      ((2 ^ s * m : ℕ) : ℤ) (2 * (2 ^ s * m) - 1) := by
  have hlen := OMA.a280940_Hlen (2 ^ s * m)
  have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  apply List.ext_getElem
  · show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).length = _
    unfold OMA.a280940_sw
    rw [List.length_append, List.length_tail, List.length_reverse, hlen, List.length_map,
      List.length_range]
    omega
  · intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, OMA.a280940_F1 s m i hm]
    simp only [OMA.a280940_sw, List.getElem_map, List.getElem_range]

/-- Cluster sums of a list of naturals scanned with a gap relation. -/
def OMA.a280940_scan (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ℤ → ℕ → List ℕ → List ℤ
  | acc, _, [] => [acc]
  | acc, last, y :: ys => if R last y then acc :: OMA.a280940_scan R g (g y) y ys
      else OMA.a280940_scan R g (acc + g y) y ys

theorem OMA.a280940_vmap (iv : ℕ → ℤ × ℤ) (P : ℕ → Prop)
    (Hm : ∀ x y, P x → P y → x < y → (iv y).2 < (iv x).2 ∧ (iv y).1 < (iv x).1)
    (Hp : ∀ x, P x → (iv x).1 < (iv x).2) :
    ∀ (ys : List ℕ) (last : ℕ), (last :: ys).Pairwise (· < ·) → (∀ x ∈ last :: ys, P x) →
      OMA.a280940_Val ((last :: ys).map iv) := by
  intro ys
  induction ys with
  | nil =>
    intro last _ hP
    exact Hp last (hP last List.mem_cons_self)
  | cons y ys ih =>
    intro last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hm := Hm last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    exact ⟨Hp last (hP last List.mem_cons_self), hm.1, hm.2,
      ih y (List.pairwise_cons.mp hpw).2 hP'⟩

theorem OMA.a280940_Jm (s m d d' : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd' : d' ∣ m) (h : d < d')
    (hd1 : 1 ≤ d) :
    OMA.a280940_Az s m d' < OMA.a280940_Az s m d ∧
      OMA.a280940_Bz s m d' < OMA.a280940_Bz s m d ∧
      (OMA.a280940_Az s m d' < OMA.a280940_Bz s m d ↔ 2 ^ (s + 1) * d < d') := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨c', hc'⟩ := hd'
  exact OMA.a280940_J s d c d' c' hm hc' h hd1

theorem OMA.a280940_Jposm (s m d : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd1 : 1 ≤ d) :
    OMA.a280940_Bz s m d < OMA.a280940_Az s m d ∧
      2 * (OMA.a280940_Az s m d - OMA.a280940_Bz s m d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((m / d : ℕ) : ℤ)) := by
  obtain ⟨c, rfl⟩ := hd
  exact OMA.a280940_Jpos s d c hm hd1


theorem OMA.a280940_rc (f : ℕ → ℤ) (p : ℕ) :
    (List.range (p + 1)).map f = f 0 :: (List.range p).map (fun t => f (t + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem OMA.a280940_stpc : ∀ (p : ℕ) (f : ℕ → ℤ) (c prev acc : ℤ) (R : List ℤ), 0 < c →
    (∀ t, t < p + 1 → f t = c) →
    posRunStepUpsAux prev acc ((List.range (p + 1)).map f ++ R) =
      posRunStepUpsAux c (acc + max 0 (c - prev)) R
  | 0, f, c, prev, acc, R, hc, h => by
    have h0 := h 0 (by omega)
    show posRunStepUpsAux prev acc (f 0 :: R) = _
    rw [h0]
    show (if 0 < c then posRunStepUpsAux c (acc + max 0 (c - prev)) R
      else (if 0 < acc then [acc] else []) ++ posRunStepUpsAux 0 0 R) = _
    rw [if_pos hc]
  | p + 1, f, c, prev, acc, R, hc, h => by
    have h0 := h 0 (by omega)
    rw [OMA.a280940_rc, List.cons_append, h0]
    show (if 0 < c then posRunStepUpsAux c (acc + max 0 (c - prev))
        ((List.range (p + 1)).map (fun t => f (t + 1)) ++ R)
      else (if 0 < acc then [acc] else []) ++
        posRunStepUpsAux 0 0 ((List.range (p + 1)).map (fun t => f (t + 1)) ++ R)) = _
    rw [if_pos hc, OMA.a280940_stpc p (fun t => f (t + 1)) c c _ R hc
      (fun t ht => h (t + 1) (by omega)), sub_self, max_self, add_zero]

theorem OMA.a280940_stz : ∀ (p : ℕ) (f : ℕ → ℤ) (R : List ℤ), (∀ t, t < p → f t ≤ 0) →
    posRunStepUpsAux 0 0 ((List.range p).map f ++ R) = posRunStepUpsAux 0 0 R
  | 0, f, R, _ => rfl
  | p + 1, f, R, h => by
    have h0 := h 0 (by omega)
    rw [OMA.a280940_rc, List.cons_append]
    show (if 0 < f 0 then posRunStepUpsAux (f 0) (0 + max 0 (f 0 - 0))
        ((List.range p).map (fun t => f (t + 1)) ++ R)
      else (if (0 : ℤ) < 0 then [(0 : ℤ)] else []) ++
        posRunStepUpsAux 0 0 ((List.range p).map (fun t => f (t + 1)) ++ R)) = _
    rw [if_neg (by omega), if_neg (lt_irrefl _), List.nil_append]
    exact OMA.a280940_stz p _ R (fun t ht => h (t + 1) (by omega))

theorem OMA.a280940_stza (p : ℕ) (f : ℕ → ℤ) (prev acc : ℤ) (R : List ℤ) (hacc : 0 < acc)
    (h : ∀ t, t < p + 1 → f t ≤ 0) :
    posRunStepUpsAux prev acc ((List.range (p + 1)).map f ++ R) = acc :: posRunStepUpsAux 0 0 R := by
  have h0 := h 0 (by omega)
  rw [OMA.a280940_rc, List.cons_append]
  show (if 0 < f 0 then posRunStepUpsAux (f 0) (acc + max 0 (f 0 - prev))
      ((List.range p).map (fun t => f (t + 1)) ++ R)
    else (if 0 < acc then [acc] else []) ++
      posRunStepUpsAux 0 0 ((List.range p).map (fun t => f (t + 1)) ++ R)) = _
  rw [if_neg (by omega), if_pos hacc, OMA.a280940_stz p _ R (fun t ht => h (t + 1) (by omega))]
  rfl

theorem OMA.a280940_stze (r : ℕ) (f : ℕ → ℤ) (prev acc : ℤ) (hacc : 0 < acc)
    (h : ∀ t, t < r → f t ≤ 0) : posRunStepUpsAux prev acc ((List.range r).map f) = [acc] := by
  cases r with
  | zero =>
    show (if 0 < acc then [acc] else []) = [acc]
    rw [if_pos hacc]
  | succ r =>
    have := OMA.a280940_stza r f prev acc [] hacc h
    rw [List.append_nil] at this
    rw [this]
    show acc :: (if (0 : ℤ) < 0 then [(0 : ℤ)] else []) = [acc]
    rw [if_neg (lt_irrefl _)]

theorem OMA.a280940_stsh : ∀ (R : List ℤ) (prev acc x : ℤ), 0 < acc → 0 ≤ x →
    posRunStepUpsAux prev (acc + x) R = OMA.a280940_bump x (posRunStepUpsAux prev acc R)
  | [], prev, acc, x, h, hx => by
    show (if 0 < acc + x then [acc + x] else []) = OMA.a280940_bump x (if 0 < acc then [acc] else [])
    rw [if_pos (by omega), if_pos h]
    rfl
  | r :: R, prev, acc, x, h, hx => by
    show (if 0 < r then posRunStepUpsAux r (acc + x + max 0 (r - prev)) R
        else (if 0 < acc + x then [acc + x] else []) ++ posRunStepUpsAux 0 0 R) =
      OMA.a280940_bump x (if 0 < r then posRunStepUpsAux r (acc + max 0 (r - prev)) R
        else (if 0 < acc then [acc] else []) ++ posRunStepUpsAux 0 0 R)
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos hr,
        show acc + x + max 0 (r - prev) = acc + max 0 (r - prev) + x from by ring]
      exact OMA.a280940_stsh R r _ x (by have := le_max_left 0 (r - prev); omega) hx
    · rw [if_neg hr, if_neg hr, if_pos (by omega), if_pos h]
      rfl

theorem OMA.a280940_sh1 : ∀ (X1 X2 : List ℤ) (pX aX : ℤ), 0 < aX → (∀ x ∈ X1, 0 < x) →
    (∀ x2 R2, X2 = x2 :: R2 → x2 ≤ X1.getLastD pX) →
    posRunStepUpsAux (pX + 1) (aX + 1) (X1.map (· + 1) ++ X2) =
      OMA.a280940_bump 1 (posRunStepUpsAux pX aX (X1 ++ X2))
  | [], X2, pX, aX, ha, _, hj => by
    show posRunStepUpsAux (pX + 1) (aX + 1) X2 = OMA.a280940_bump 1 (posRunStepUpsAux pX aX X2)
    cases X2 with
    | nil =>
      show (if 0 < aX + 1 then [aX + 1] else []) = OMA.a280940_bump 1 (if 0 < aX then [aX] else [])
      rw [if_pos (by omega), if_pos ha]
      rfl
    | cons x R =>
      have hx : x ≤ pX := hj x R rfl
      show (if 0 < x then posRunStepUpsAux x (aX + 1 + max 0 (x - (pX + 1))) R
          else (if 0 < aX + 1 then [aX + 1] else []) ++ posRunStepUpsAux 0 0 R) =
        OMA.a280940_bump 1 (if 0 < x then posRunStepUpsAux x (aX + max 0 (x - pX)) R
          else (if 0 < aX then [aX] else []) ++ posRunStepUpsAux 0 0 R)
      by_cases h0 : 0 < x
      · rw [if_pos h0, if_pos h0, max_eq_left (by omega), max_eq_left (by omega), add_zero, add_zero]
        exact OMA.a280940_stsh R x aX 1 ha (by norm_num)
      · rw [if_neg h0, if_neg h0, if_pos (by omega), if_pos ha]
        rfl
  | x :: X1, X2, pX, aX, ha, hpos, hj => by
    have hx : 0 < x := hpos x List.mem_cons_self
    show (if 0 < x + 1 then posRunStepUpsAux (x + 1) (aX + 1 + max 0 (x + 1 - (pX + 1)))
          (X1.map (· + 1) ++ X2)
        else (if 0 < aX + 1 then [aX + 1] else []) ++ posRunStepUpsAux 0 0 (X1.map (· + 1) ++ X2)) =
      OMA.a280940_bump 1 (if 0 < x then posRunStepUpsAux x (aX + max 0 (x - pX)) (X1 ++ X2)
        else (if 0 < aX then [aX] else []) ++ posRunStepUpsAux 0 0 (X1 ++ X2))
    rw [if_pos (by omega), if_pos hx, show x + 1 - (pX + 1) = x - pX from by ring,
      show aX + 1 + max 0 (x - pX) = aX + max 0 (x - pX) + 1 from by ring]
    exact OMA.a280940_sh1 X1 X2 x _ (by have := le_max_left 0 (x - pX); omega)
      (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) (fun x2 R2 h => by
        have := hj x2 R2 h
        rwa [List.getLastD_cons] at this)

theorem OMA.a280940_sh0 (x0 : ℤ) (X1 X2 : List ℤ) (hpos : ∀ x ∈ x0 :: X1, 0 < x)
    (hj : ∀ x2 R2, X2 = x2 :: R2 → x2 ≤ X1.getLastD x0) :
    posRunStepUpsAux 1 1 ((x0 :: X1).map (· + 1) ++ X2) =
      OMA.a280940_bump 1 (posRunStepUpsAux 0 0 (x0 :: X1 ++ X2)) := by
  have hx : 0 < x0 := hpos x0 List.mem_cons_self
  show (if 0 < x0 + 1 then posRunStepUpsAux (x0 + 1) (1 + max 0 (x0 + 1 - 1)) (X1.map (· + 1) ++ X2)
      else (if (0 : ℤ) < 1 then [(1 : ℤ)] else []) ++ posRunStepUpsAux 0 0 (X1.map (· + 1) ++ X2)) =
    OMA.a280940_bump 1 (if 0 < x0 then posRunStepUpsAux x0 (0 + max 0 (x0 - 0)) (X1 ++ X2)
      else (if (0 : ℤ) < 0 then [(0 : ℤ)] else []) ++ posRunStepUpsAux 0 0 (X1 ++ X2))
  rw [if_pos (by omega), if_pos hx, show x0 + 1 - 1 = x0 from by ring, sub_zero,
    max_eq_right (le_of_lt hx), zero_add, add_comm 1 x0]
  exact OMA.a280940_sh1 X1 X2 x0 x0 hx (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) hj

theorem OMA.a280940_gl : ∀ (l : List ℤ) (d a : ℤ), (l ++ [a]).getLastD d = a
  | [], d, a => rfl
  | b :: l, d, a => by
    rw [List.cons_append, List.getLastD_cons]
    exact OMA.a280940_gl l b a

/-- Raising the first `k + 1` (positive) entries by one adds one step-up to the first run. -/
theorem OMA.a280940_shR (h : ℕ → ℤ) (k n : ℕ) (hpos : ∀ t, t < k + 1 → 0 < h t)
    (hj : 0 < n → h (k + 1) ≤ h k) :
    posRunStepUpsAux 1 1 (((List.range (k + 1)).map h).map (· + 1) ++
        (List.range n).map (fun t => h (k + 1 + t))) =
      OMA.a280940_bump 1 (posRunStepUpsAux 0 0 ((List.range (k + 1)).map h ++
        (List.range n).map (fun t => h (k + 1 + t)))) := by
  rw [OMA.a280940_rc]
  apply OMA.a280940_sh0
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpos 0 (by omega)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at ht
      exact hpos (t + 1) (by omega)
  · intro x2 R2 hX
    cases n with
    | zero => simp at hX
    | succ n =>
      rw [OMA.a280940_rc] at hX
      have hx2 : x2 = h (k + 1) := (List.cons.inj hX).1.symm
      rw [hx2]
      cases k with
      | zero => exact hj (by omega)
      | succ k =>
        rw [List.range_succ, List.map_append]
        show h (k + 1 + 1) ≤ ((List.range k).map (fun t => h (t + 1)) ++ [h (k + 1)]).getLastD (h 0)
        rw [OMA.a280940_gl]
        exact hj (by omega)

/-- Numbers of intervals in the clusters of an interval list. -/
def OMA.a280940_clC : ℤ → ℤ → List (ℤ × ℤ) → List ℤ
  | acc, _, [] => [acc]
  | acc, bl, q :: r => if q.2 < bl then acc :: OMA.a280940_clC 1 q.1 r
      else OMA.a280940_clC (acc + 1) q.1 r

theorem OMA.a280940_clCb : ∀ (r : List (ℤ × ℤ)) (acc bl x : ℤ),
    OMA.a280940_clC (acc + x) bl r = OMA.a280940_bump x (OMA.a280940_clC acc bl r)
  | [], acc, bl, x => rfl
  | q :: r, acc, bl, x => by
    show (if q.2 < bl then (acc + x) :: OMA.a280940_clC 1 q.1 r
        else OMA.a280940_clC (acc + x + 1) q.1 r) =
      OMA.a280940_bump x (if q.2 < bl then acc :: OMA.a280940_clC 1 q.1 r
        else OMA.a280940_clC (acc + 1) q.1 r)
    by_cases h : q.2 < bl
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show acc + x + 1 = acc + 1 + x from by ring]
      exact OMA.a280940_clCb r _ _ x

theorem OMA.a280940_cst (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 ≠ z) :
    OMA.a280940_cov J z ≤ OMA.a280940_cov J (z + 1) := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a280940_cov J z ≤
      (if q.1 < z + 1 ∧ z + 1 ≤ q.2 then 1 else 0) + OMA.a280940_cov J (z + 1)
    have h1 := h q List.mem_cons_self
    have h2 := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    split_ifs <;> omega

/-- The step-ups of a sweep without touching intervals: the numbers of intervals in the clusters. -/
theorem OMA.a280940_AT : ∀ (I : List (ℤ × ℤ)) (b a : ℤ) (n : ℕ), OMA.a280940_Val ((b, a) :: I) →
    ((b, a) :: I).Pairwise (fun q q' => q'.2 ≠ q.1) → (∀ q ∈ (b, a) :: I, a - q.1 ≤ n) →
    posRunStepUpsAux 0 0 (OMA.a280940_sw ((b, a) :: I) a n) = OMA.a280940_clC 1 b I := by
  intro I
  induction I with
  | nil =>
    intro b a n hval _ hn
    have hba : b < a := hval
    have hn' := hn (b, a) List.mem_cons_self
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b - 1 by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = (p + 1) + r := ⟨n - (p + 1), by omega⟩
    unfold OMA.a280940_sw
    rw [OMA.a280940_seg _ (p + 1) r, OMA.a280940_stpc p _ 1 0 0 _ (by norm_num) (fun t ht => by
        show (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0 = 1
        rw [if_pos (by omega)]
        norm_num),
      OMA.a280940_stze r _ 1 (0 + max 0 (1 - 0)) (by norm_num) (fun t ht => by
        show (if b < a - (((p + 1) + t : ℕ) : ℤ) ∧ a - (((p + 1) + t : ℕ) : ℤ) ≤ a then (1 : ℤ) else 0) + 0 ≤ 0
        rw [if_neg (by push_cast; omega)]
        norm_num)]
    show [(0 : ℤ) + max 0 (1 - 0)] = [1]
    norm_num
  | cons q2 I' ih =>
    intro b a n hval hna hn
    obtain ⟨b2, a2⟩ := q2
    obtain ⟨hba, ha2, hb2, hvalJ⟩ := hval
    simp only at hba ha2 hb2
    have hna1 := (List.pairwise_cons.mp hna).1
    have hnaJ := (List.pairwise_cons.mp hna).2
    have hle := OMA.a280940_valle I' (b2, a2) hvalJ
    have hb2a2 : b2 < a2 := (hle (b2, a2) List.mem_cons_self).2.2
    have hJ0 : ∀ z : ℤ, a2 < z → OMA.a280940_cov ((b2, a2) :: I') z = 0 := fun z hz =>
      OMA.a280940_cov0 _ z (fun q hq => by have := (hle q hq).1; simp only at this; omega)
    have hJ1 : ∀ z : ℤ, b2 < z → z ≤ a2 → 0 < OMA.a280940_cov ((b2, a2) :: I') z := by
      intro z h1 h2
      show 0 < (if b2 < z ∧ z ≤ a2 then (1 : ℤ) else 0) + OMA.a280940_cov I' z
      rw [if_pos ⟨h1, h2⟩]
      have := OMA.a280940_covnn I' z
      omega
    have hcons : ∀ z : ℤ, OMA.a280940_cov ((b, a) :: (b2, a2) :: I') z =
        (if b < z ∧ z ≤ a then 1 else 0) + OMA.a280940_cov ((b2, a2) :: I') z := fun z => rfl
    have hn2 := hn (b2, a2) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only at hn2
    have hab : a2 ≠ b := hna1 (b2, a2) List.mem_cons_self
    by_cases hgap : a2 < b
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b - 1 by omega)
      obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a2 - 1 by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = (p + 1) + ((g + 1) + n'') := ⟨n - (p + 1) - (g + 1), by omega⟩
      have hih := ih b2 a2 n'' hvalJ hnaJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this
        omega)
      unfold OMA.a280940_sw at hih ⊢
      rw [OMA.a280940_seg _ (p + 1) (g + 1 + n''), OMA.a280940_seg _ (g + 1) n'',
        OMA.a280940_stpc p _ 1 0 0 _ (by norm_num) (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a280940_stza g _ 1 (0 + max 0 (1 - 0)) _ (by norm_num) (fun t ht => by
          show OMA.a280940_cov ((b, a) :: (b2, a2) :: I') (a - (((p + 1) + t : ℕ) : ℤ)) ≤ 0
          rw [hcons, if_neg (by push_cast; omega), hJ0 _ (by push_cast; omega)]
          norm_num)]
      have hcg : (List.range n'').map (fun t => OMA.a280940_cov ((b, a) :: (b2, a2) :: I')
          (a - (((p + 1) + (g + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t : ℕ => OMA.a280940_cov ((b2, a2) :: I') (a2 - (t : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      rw [hcg, hih]
      show (0 + max 0 (1 - 0)) :: _ = (if a2 < b then 1 :: OMA.a280940_clC 1 b2 I'
        else OMA.a280940_clC (1 + 1) b2 I')
      rw [if_pos hgap]
      norm_num
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - a2 - 1 by omega)
      obtain ⟨k1, hk1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a2 - b - 1 by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = (p + 1) + ((k1 + 1) + n'') :=
        ⟨n - (p + 1) - (k1 + 1), by omega⟩
      have hih := ih b2 a2 ((k1 + 1) + n'') hvalJ hnaJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this ⊢
        omega)
      unfold OMA.a280940_sw at hih ⊢
      rw [OMA.a280940_seg _ (k1 + 1) n''] at hih
      rw [OMA.a280940_seg _ (p + 1) (k1 + 1 + n''), OMA.a280940_seg _ (k1 + 1) n'',
        OMA.a280940_stpc p _ 1 0 0 _ (by norm_num) (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num)]
      have hB : (List.range (k1 + 1)).map (fun t => OMA.a280940_cov ((b, a) :: (b2, a2) :: I')
          (a - (((p + 1) + t : ℕ) : ℤ))) =
          ((List.range (k1 + 1)).map (fun t : ℕ => OMA.a280940_cov ((b2, a2) :: I') (a2 - (t : ℤ)))).map (· + 1) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro t ht
        rw [List.mem_range] at ht
        show _ = OMA.a280940_cov ((b2, a2) :: I') (a2 - (t : ℤ)) + 1
        rw [hcons, if_pos (by push_cast; omega),
          show a - (((p + 1) + t : ℕ) : ℤ) = a2 - (t : ℤ) from by push_cast; omega]
        ring
      have hC : (List.range n'').map (fun t => OMA.a280940_cov ((b, a) :: (b2, a2) :: I')
          (a - (((p + 1) + (k1 + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t => OMA.a280940_cov ((b2, a2) :: I') (a2 - ((k1 + 1 + t : ℕ) : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      have hst := OMA.a280940_cst ((b2, a2) :: I') b (fun q hq => hna1 q hq)
      rw [hB, hC, show (0 : ℤ) + max 0 (1 - 0) = 1 from by norm_num,
        OMA.a280940_shR (fun t : ℕ => OMA.a280940_cov ((b2, a2) :: I') (a2 - (t : ℤ))) k1 n''
          (fun t ht => hJ1 _ (by omega) (by omega)) (fun _ => by
            show OMA.a280940_cov ((b2, a2) :: I') (a2 - ((k1 + 1 : ℕ) : ℤ)) ≤ OMA.a280940_cov ((b2, a2) :: I') (a2 - (k1 : ℤ))
            rw [show a2 - ((k1 + 1 : ℕ) : ℤ) = b from by push_cast; omega,
              show a2 - (k1 : ℤ) = b + 1 from by omega]
            exact hst), hih, ← OMA.a280940_clCb]
      show _ = (if a2 < b then 1 :: OMA.a280940_clC 1 b2 I' else OMA.a280940_clC (1 + 1) b2 I')
      rw [if_neg hgap]

theorem OMA.a280940_clsC (iv : ℕ → ℤ × ℤ) (R : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (H : ∀ x y, P x → P y → x < y → ((iv y).2 < (iv x).1 ↔ R x y = true)) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ), (last :: ys).Pairwise (· < ·) →
      (∀ x ∈ last :: ys, P x) →
      OMA.a280940_clC acc (iv last).1 (ys.map iv) = OMA.a280940_scan R (fun _ => 1) acc last ys := by
  intro ys
  induction ys with
  | nil => intro acc last _ _; rfl
  | cons y ys ih =>
    intro acc last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hiff := H last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    show (if (iv y).2 < (iv last).1 then acc :: OMA.a280940_clC 1 (iv y).1 (ys.map iv)
        else OMA.a280940_clC (acc + 1) (iv y).1 (ys.map iv)) =
      (if R last y then acc :: OMA.a280940_scan R (fun _ => 1) 1 y ys
        else OMA.a280940_scan R (fun _ => 1) (acc + 1) y ys)
    by_cases hr : R last y = true
    · rw [if_pos (hiff.mpr hr), if_pos hr, ih _ _ hpw' hP']
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, ih _ _ hpw' hP']

/-- No interval of the family starts exactly where another one ends. -/
theorem OMA.a280940_nadj (s m d d' : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd' : d' ∣ m) (hd1 : 1 ≤ d)
    (hd'1 : 1 ≤ d') : OMA.a280940_Az s m d' ≠ OMA.a280940_Bz s m d := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨c', hc'⟩ := hd'
  have hp := OMA.a280940_par d c hm
  have hp' := OMA.a280940_par d' c' (by rw [← hc']; exact hm)
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have e2 : (d * c) / d' = c' := by
    rw [hc']
    exact Nat.mul_div_cancel_left c' hd'1
  have ev1 := OMA.a280940_ev s c'
  have ev2 := OMA.a280940_ev s d
  unfold OMA.a280940_Az OMA.a280940_Bz
  rw [e1, e2]
  intro h
  have h1 : (((2 ^ (s + 1) * c' : ℕ) : ℤ)) + 1 - (d' : ℤ) = ((c : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ) := by
    omega
  push_cast at h1
  have he : (d : ℤ) * c = d' * c' := by exact_mod_cast hc'
  have key : ((2 : ℤ) ^ (s + 1) * d - d') * ((d : ℤ) * c + d * d') = 0 := by
    linear_combination ((d : ℤ) * d') * h1 + ((2 : ℤ) ^ (s + 1) * d) * he
  rcases mul_eq_zero.mp key with h2 | h2
  · have h3 : ((2 ^ (s + 1) * d : ℕ) : ℤ) = (d' : ℤ) := by
      push_cast
      linarith
    have h4 : 2 ^ (s + 1) * d = d' := by exact_mod_cast h3
    omega
  · have hdz : (0 : ℤ) < d := by exact_mod_cast hd1
    have hdz' : (0 : ℤ) < d' := by exact_mod_cast hd'1
    have h5 : (0 : ℤ) < (d : ℤ) * c + d * d' :=
      add_pos_of_nonneg_of_pos (by positivity) (mul_pos hdz hdz')
    linarith

/-- The numbers of subparts of `SRS(2^s m)`: cluster sizes of the divisors of the odd part. -/
theorem OMA.a280940_srs (s m : ℕ) (hm : m % 2 = 1) (ds : List ℕ) (hD : sortedDivisors m = 1 :: ds) :
    srsSubpartCounts (2 ^ s * m) = OMA.a280940_scan (fun a b => decide (2 ^ (s + 1) * a < b)) (fun _ => 1) 1 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hpw := OMA.a280940_sdpw m
  have hmem : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x hx => by
    rw [← hD] at hx
    exact (OMA.a280940_sdmem m x hm1).mp hx
  rw [hD] at hpw
  have hA1 : OMA.a280940_Az s m 1 = ((2 ^ s * m : ℕ) : ℤ) := by
    unfold OMA.a280940_Az
    have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
      rw [pow_succ]
      ring
    rw [Nat.div_one, e]
    omega
  have hval := OMA.a280940_vmap (OMA.a280940_ivJ s m) (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := OMA.a280940_Jm s m x y hm hx.2 hy.2 hxy hx.1
      exact ⟨this.1, this.2.1⟩)
    (fun x hx => (OMA.a280940_Jposm s m x hm hx.2 hx.1).1) ds 1 hpw hmem
  have hcl := OMA.a280940_clsC (OMA.a280940_ivJ s m) (fun a b => decide (2 ^ (s + 1) * a < b))
    (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := (OMA.a280940_Jm s m x y hm hx.2 hy.2 hxy hx.1).2.2
      rw [decide_eq_true_eq]
      exact this) ds 1 1 hpw hmem
  have hadj : ((1 :: ds).map (OMA.a280940_ivJ s m)).Pairwise (fun q q' => q'.2 ≠ q.1) := by
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy _ =>
      OMA.a280940_nadj s m x y hm (hmem x hx).2 (hmem y hy).2 (hmem x hx).1 (hmem y hy).1) hpw
  show posRunStepUpsAux 0 0 (srsWidthsFull (2 ^ s * m)) = _
  rw [OMA.a280940_full s m hm, hD, List.map_cons, ← hA1]
  have hat := OMA.a280940_AT (ds.map (OMA.a280940_ivJ s m)) (OMA.a280940_Bz s m 1)
    (OMA.a280940_Az s m 1) (2 * (2 ^ s * m) - 1) hval hadj (fun q hq => by
      have hq' : q ∈ (1 :: ds).map (OMA.a280940_ivJ s m) := hq
      rw [List.mem_map] at hq'
      obtain ⟨d, hd, rfl⟩ := hq'
      have hdm := hmem d hd
      have hle : 2 ^ (s + 1) * d ≤ 2 ^ (s + 1) * m :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdm.2)
      have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
        rw [pow_succ]
        ring
      rw [hA1]
      show ((2 ^ s * m : ℕ) : ℤ) - OMA.a280940_Bz s m d ≤ _
      unfold OMA.a280940_Bz
      have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
      have hc1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.2) hdm.1
      omega)
  exact hat.trans hcl

theorem OMA.a280940_sdo (B : ℕ) : ∀ (ys cur : List ℕ) (last : ℕ),
    (splitDenseAux B cur last ys).map (fun L => ((L.filter (fun d => d % 2 == 1)).length : ℤ)) =
      OMA.a280940_scan (fun a b => decide (B * a < b)) (fun e => if e % 2 = 1 then 1 else 0) ((cur.filter (fun d => d % 2 == 1)).length : ℤ) last ys
  | [], cur, last => by
    show [((cur.reverse.filter (fun d => d % 2 == 1)).length : ℤ)] = [((cur.filter (fun d => d % 2 == 1)).length : ℤ)]
    rw [List.filter_reverse, List.length_reverse]
  | d :: ds, cur, last => by
    show ((if B * last < d then cur.reverse :: splitDenseAux B [d] d ds
        else splitDenseAux B (d :: cur) d ds).map (fun L => ((L.filter (fun d => d % 2 == 1)).length : ℤ))) =
      (if decide (B * last < d) = true then
        ((cur.filter (fun d => d % 2 == 1)).length : ℤ) :: OMA.a280940_scan (fun a b => decide (B * a < b)) (fun e => if e % 2 = 1 then 1 else 0)
          (if d % 2 = 1 then 1 else 0) d ds
        else OMA.a280940_scan (fun a b => decide (B * a < b)) (fun e => if e % 2 = 1 then 1 else 0)
          (((cur.filter (fun d => d % 2 == 1)).length : ℤ) + (if d % 2 = 1 then 1 else 0)) d ds)
    have hf : ∀ c : List ℕ, (((d :: c).filter (fun d => d % 2 == 1)).length : ℤ) =
        ((c.filter (fun d => d % 2 == 1)).length : ℤ) + (if d % 2 = 1 then 1 else 0) := by
      intro c
      by_cases hd : d % 2 = 1
      · rw [List.filter_cons_of_pos (by simp [hd]), List.length_cons, if_pos hd]
        exact Nat.cast_succ _
      · rw [List.filter_cons_of_neg (by simp [hd]), if_neg hd, add_zero]
    by_cases h : B * last < d
    · rw [if_pos h, if_pos (decide_eq_true h), List.map_cons, OMA.a280940_sdo B ds [d] d,
        List.filter_reverse, List.length_reverse, hf []]
      simp
    · rw [if_neg h, if_neg (by simpa using h), OMA.a280940_sdo B ds (d :: cur) d, hf cur]

theorem OMA.a280940_ch2 (x y : ℕ) (hxy : x < y) :
    ∀ s : ℕ, y ≤ 2 ^ (s + 1) * x → ∃ i, i ≤ s ∧ 2 ^ i * x < y ∧ y ≤ 2 ^ (i + 1) * x := by
  intro s
  induction s with
  | zero =>
    intro h
    exact ⟨0, le_rfl, by simpa using hxy, h⟩
  | succ s ih =>
    intro h
    by_cases h' : y ≤ 2 ^ (s + 1) * x
    · obtain ⟨i, hi, h1, h2⟩ := ih h'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨s + 1, le_rfl, by omega, h⟩

/-- Dropping the even divisors: clusters of all divisors (ratio 2) against clusters of the odd
divisors (ratio `2^(s+1)`). -/
theorem OMA.a280940_oc (s m : ℕ) (hm : m % 2 = 1) : ∀ (ys : List ℕ) (last x : ℕ) (acc : ℤ),
    (last :: ys).Pairwise (· < ·) → (∀ e ∈ ys, e ∣ 2 ^ s * m) →
    (∀ e, e ∣ 2 ^ s * m → last < e → e ∈ ys) → last ∣ 2 ^ s * m → 1 ≤ last → x % 2 = 1 → x ∣ m →
    x ≤ last → (∀ d, d ∣ m → d ≤ last → d ≤ x) →
    OMA.a280940_scan (fun a b => decide (2 * a < b)) (fun e => if e % 2 = 1 then 1 else 0) acc last ys = OMA.a280940_scan (fun a b => decide (2 ^ (s + 1) * a < b)) (fun _ => 1) acc x (ys.filter (fun d => d % 2 == 1)) := by
  intro ys
  induction ys with
  | nil =>
    intro last x acc _ _ _ _ _ _ _ _ _
    rfl
  | cons y ys ih =>
    intro last x acc hpw hdv hsuf hl hl1 hx hxm hxl hmax
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hyn : y ∣ 2 ^ s * m := hdv y List.mem_cons_self
    have hdv' : ∀ e ∈ ys, e ∣ 2 ^ s * m := fun e he => hdv e (List.mem_cons_of_mem _ he)
    have hF1 : ∀ e, e ∣ 2 ^ s * m → e < y → e ≤ last := by
      intro e he hey
      by_contra hc
      rcases List.mem_cons.mp (hsuf e he (by omega)) with rfl | h
      · omega
      · have := (List.pairwise_cons.mp hpw').1 e h
        omega
    have hsuf' : ∀ e, e ∣ 2 ^ s * m → y < e → e ∈ ys := by
      intro e he hye
      rcases List.mem_cons.mp (hsuf e he (by omega)) with rfl | h
      · omega
      · exact h
    have hmodd : ∀ d, d ∣ m → d % 2 = 1 := fun d hd => by
      obtain ⟨c, rfl⟩ := hd
      exact (OMA.a280940_par d c hm).1
    by_cases hy : y % 2 = 1
    · have hym : y ∣ m := by
        have hcop : Nat.Coprime y (2 ^ s) :=
          Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hy))
        exact hcop.dvd_of_dvd_mul_left hyn
      have hiff : 2 * last < y ↔ 2 ^ (s + 1) * x < y := by
        constructor
        · intro h
          by_contra hc
          obtain ⟨i, hi, h1, h2⟩ := OMA.a280940_ch2 x y (by omega) s (by omega)
          have he : 2 ^ i * x ∣ 2 ^ s * m := Nat.mul_dvd_mul (pow_dvd_pow 2 hi) hxm
          have := hF1 _ he h1
          have h2' : 2 ^ (i + 1) * x = 2 * (2 ^ i * x) := by
            rw [pow_succ]
            ring
          omega
        · intro h
          obtain ⟨i, d, hodd, hld⟩ := Nat.exists_eq_two_pow_mul_odd (show last ≠ 0 by omega)
          have hdm : d ∣ m := by
            have hcop : Nat.Coprime d (2 ^ s) :=
              Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr hodd)
            exact hcop.dvd_of_dvd_mul_left (Dvd.dvd.trans ⟨2 ^ i, by rw [hld]; ring⟩ hl)
          have hi : i ≤ s := by
            have h2i : 2 ^ i ∣ 2 ^ s * m := Dvd.dvd.trans ⟨d, hld⟩ hl
            have hcop : Nat.Coprime (2 ^ i) m :=
              Nat.Coprime.pow_left i (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm))
            exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right h2i)
          have hdl : d ≤ last := by
            rw [hld]
            exact Nat.le_mul_of_pos_left d (by positivity)
          have hdx := hmax d hdm hdl
          have h3 : 2 ^ (i + 1) * d ≤ 2 ^ (s + 1) * x :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hdx
          have h4 : 2 * last = 2 ^ (i + 1) * d := by
            rw [hld, pow_succ]
            ring
          omega
      have hfil : (y :: ys).filter (fun d => d % 2 == 1) = y :: ys.filter (fun d => d % 2 == 1) :=
        List.filter_cons_of_pos (by simp [hy])
      rw [hfil]
      show (if decide (2 * last < y) = true then acc :: OMA.a280940_scan (fun a b => decide (2 * a < b)) (fun e => if e % 2 = 1 then 1 else 0) (if y % 2 = 1 then 1 else 0) y ys
          else OMA.a280940_scan (fun a b => decide (2 * a < b)) (fun e => if e % 2 = 1 then 1 else 0) (acc + (if y % 2 = 1 then 1 else 0)) y ys) =
        (if decide (2 ^ (s + 1) * x < y) = true then acc :: OMA.a280940_scan (fun a b => decide (2 ^ (s + 1) * a < b)) (fun _ => 1) 1 y (ys.filter (fun d => d % 2 == 1))
          else OMA.a280940_scan (fun a b => decide (2 ^ (s + 1) * a < b)) (fun _ => 1) (acc + 1) y (ys.filter (fun d => d % 2 == 1)))
      rw [if_pos hy]
      have hIH := fun acc' => ih y y acc' hpw' hdv' hsuf' hyn (by omega) hy hym le_rfl (fun d _ h => h)
      by_cases h : 2 * last < y
      · rw [if_pos (decide_eq_true h), if_pos (decide_eq_true (hiff.mp h)), hIH]
      · rw [if_neg (by simpa using h), if_neg (by simpa using (fun h' => h (hiff.mpr h'))), hIH]
    · have hy0 : y % 2 = 0 := by omega
      have hhalf : y / 2 ≤ last := hF1 (y / 2) (Dvd.dvd.trans ⟨2, by omega⟩ hyn) (by omega)
      have hfil : (y :: ys).filter (fun d => d % 2 == 1) = ys.filter (fun d => d % 2 == 1) :=
        List.filter_cons_of_neg (by simp [hy])
      rw [hfil]
      show (if decide (2 * last < y) = true then acc :: OMA.a280940_scan (fun a b => decide (2 * a < b)) (fun e => if e % 2 = 1 then 1 else 0) (if y % 2 = 1 then 1 else 0) y ys
          else OMA.a280940_scan (fun a b => decide (2 * a < b)) (fun e => if e % 2 = 1 then 1 else 0) (acc + (if y % 2 = 1 then 1 else 0)) y ys) = _
      rw [if_neg (by rw [decide_eq_true_eq]; omega), if_neg hy, add_zero]
      exact ih y x acc hpw' hdv' hsuf' hyn (by omega) hx hxm (by omega) (fun d hd hdy => by
        have := hmodd d hd
        exact hmax d hd (hF1 d (Dvd.dvd.mul_left hd _) (by omega)))

theorem OMA.a280940_filt (s m : ℕ) (hm : m % 2 = 1) :
    (sortedDivisors (2 ^ s * m)).filter (fun d => d % 2 == 1) = sortedDivisors m := by
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) hm1
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((OMA.a280940_sdpw _).filter _) (OMA.a280940_sdpw m)
  intro d
  rw [List.mem_filter, OMA.a280940_sdmem _ d hk1, OMA.a280940_sdmem m d hm1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hd : d % 2 = 1 := by simpa using h3
    have hcop : Nat.Coprime d (2 ^ s) :=
      Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd))
    exact ⟨h1, hcop.dvd_of_dvd_mul_left h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := h2
    exact ⟨⟨h1, Dvd.dvd.mul_left (Dvd.intro c rfl) _⟩, by simpa using (OMA.a280940_par d c hm).1⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a280940.main := by
  intro n hn
  obtain ⟨s, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have hm : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hm1 : 1 ≤ m := by omega
  obtain ⟨ds, hD⟩ := OMA.a280940_sdhead m hm1
  obtain ⟨es, hK⟩ := OMA.a280940_sdhead (2 ^ s * m) hn
  rw [OMA.a280940_srs s m hm ds hD]
  have hf := OMA.a280940_filt s m hm
  rw [hK, hD, List.filter_cons_of_pos (by simp)] at hf
  have hes : es.filter (fun d => d % 2 == 1) = ds := (List.cons.inj hf).2
  have hpw := OMA.a280940_sdpw (2 ^ s * m)
  rw [hK] at hpw
  have hmem : ∀ e, e ∈ (1 :: es) ↔ 1 ≤ e ∧ e ∣ 2 ^ s * m := fun e => by
    rw [← hK]
    exact OMA.a280940_sdmem _ e hn
  have hoc := OMA.a280940_oc s m hm es 1 1 1 hpw
    (fun e he => ((hmem e).mp (List.mem_cons_of_mem _ he)).2)
    (fun e he h1e => by
      rcases List.mem_cons.mp ((hmem e).mpr ⟨by omega, he⟩) with rfl | h
      · omega
      · exact h) (one_dvd _) le_rfl (by norm_num) (one_dvd _) le_rfl (fun d _ h => h)
  rw [hes] at hoc
  rw [← hoc]
  unfold oddCountsTwoDense
  rw [hK]
  show _ = (splitDenseAux 2 [1] 1 es).map (fun L => ((L.filter (fun d => d % 2 == 1)).length : ℤ))
  rw [OMA.a280940_sdo 2 es [1] 1]
  rfl
