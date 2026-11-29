import OMAStatements.S_oeis_a368945
import Mathlib

open OMA.S_oeis_a368945

theorem OMA.a368945_row (j : ℕ) :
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

theorem OMA.a368945_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a368945_row j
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
theorem OMA.a368945_tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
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

theorem OMA.a368945_anti (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (OMA.a368945_tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (OMA.a368945_tail n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.a368945_anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (OMA.a368945_anti n m (by omega)) ih

theorem OMA.a368945_tele (n lo hi : ℕ) (hlo : 1 ≤ lo) (h : lo ≤ hi) :
    ∑ k ∈ Finset.Ico lo hi, (srsLegTail n k - srsLegTail n (k + 1)) =
      srsLegTail n lo - srsLegTail n hi := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have a1 := OMA.a368945_anti n m (by omega)
    have a2 := OMA.a368945_anti' n lo hlo m hm
    omega

theorem OMA.a368945_eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

/-- The tail at twice a divisor `d` of the odd number `n = d * e`. -/
theorem OMA.a368945_Teven (d e : ℕ) (hd : 1 ≤ d) (he : e % 2 = 1) :
    srsLegTail (d * e) (2 * d) = (e + 1 - 2 * d) / 2 := by
  apply OMA.a368945_eq
  intro q hq
  rw [OMA.a368945_tail _ _ _ (by omega) hq, show 2 * (d * e) = 2 * d * e from by ring,
    Nat.mul_le_mul_left_iff (by omega : 0 < 2 * d)]
  omega

theorem OMA.a368945_T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- For odd `n`, the width of leg `k` is the number of divisors `d` of `n` with `d ≤ k < 2 d`. -/
theorem OMA.a368945_width (n k : ℕ) (hn : n % 2 = 1) (hk : k ≤ n) :
    srsLegWidth n k = ((n.divisors.filter (fun d => d ≤ k ∧ k < 2 * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 n i else -a237048 n i) =
      (if i % 2 = 1 ∧ i ∣ n then (1 : ℤ) else 0) - (if i % 2 = 0 ∧ i ∣ (n - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hodd : ∀ i c : ℕ, n = i * c → i % 2 = 1 := by
    intro i c hc
    by_contra ho
    have h0 : i % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, h0] at hn
    simp at hn
  have c1 : (Finset.Icc 1 k).filter (fun i => i % 2 = 1 ∧ i ∣ n) = n.divisors.filter (fun d => d ≤ k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, _, h4⟩
      exact ⟨⟨h4, by omega⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      obtain ⟨c, hc⟩ := h1
      refine ⟨⟨?_, h3⟩, hodd i c hc, ⟨c, hc⟩⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        omega
      · exact h0
  have c2 : ((Finset.Icc 1 k).filter (fun i => i % 2 = 0 ∧ i ∣ (n - i / 2))).card =
      (n.divisors.filter (fun d => 2 * d ≤ k)).card := by
    apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Nat.mem_divisors] at hi ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      have e : 2 * h / 2 = h := by omega
      rw [e] at h4 ⊢
      refine ⟨⟨?_, by omega⟩, h2⟩
      have hd : h ∣ n - h := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h4
      have h5 : h ∣ (n - h) + h := (Nat.dvd_add_right hd).mpr (dvd_refl h)
      rwa [Nat.sub_add_cancel (by omega)] at h5
    · intro h hh
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Nat.mem_divisors] at hh ⊢
      obtain ⟨⟨⟨c, hc⟩, _⟩, h3⟩ := hh
      have e : 2 * h / 2 = h := by omega
      rw [e]
      have hc1 : c % 2 = 1 := hodd c h (by rw [hc]; ring)
      have hh1 : 1 ≤ h := by
        rcases Nat.eq_zero_or_pos h with h0 | h0
        · subst h0
          omega
        · exact h0
      refine ⟨⟨by omega, h3⟩, by omega, ?_⟩
      obtain ⟨s, hs⟩ : ∃ s, c = 2 * s + 1 := ⟨c / 2, by omega⟩
      refine ⟨s, ?_⟩
      apply Nat.sub_eq_of_eq_add
      rw [hc, hs]
      ring
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hi
      show 2 * (i / 2) = i
      omega
    · intro h _
      show 2 * h / 2 = h
      omega
  rw [c1, c2]
  have hs := Finset.card_filter_add_card_filter_not (s := n.divisors.filter (fun d => d ≤ k))
    (fun d => 2 * d ≤ k)
  rw [Finset.filter_filter, Finset.filter_filter] at hs
  have e1 : n.divisors.filter (fun d => d ≤ k ∧ 2 * d ≤ k) = n.divisors.filter (fun d => 2 * d ≤ k) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e2 : n.divisors.filter (fun d => d ≤ k ∧ ¬ 2 * d ≤ k) = n.divisors.filter (fun d => d ≤ k ∧ k < 2 * d) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => ⟨h.1, by omega⟩
    · exact fun h => ⟨h.1, by omega⟩
  rw [e1, e2] at hs
  have hs' : ((n.divisors.filter (fun d => d ≤ k)).card : ℤ) =
      ((n.divisors.filter (fun d => 2 * d ≤ k)).card : ℤ) +
        ((n.divisors.filter (fun d => d ≤ k ∧ k < 2 * d)).card : ℤ) := by
    exact_mod_cast hs.symm
  linarith

theorem OMA.a368945_tw (Z R : List ℤ) (x : ℤ) (hZ : ∀ z ∈ Z, z = 0) (hx : x ≠ 0) :
    ((Z ++ x :: R).takeWhile (· = 0)).length = Z.length := by
  induction Z with
  | nil => simp [List.takeWhile, hx]
  | cons z Z ih =>
    have hz : z = 0 := hZ z (List.mem_cons_self)
    subst hz
    have := ih (fun y hy => hZ y (List.mem_cons_of_mem _ hy))
    simp [List.takeWhile] at this ⊢
    exact this

theorem OMA.a368945_flen (f : ℕ → ℕ) (g : ℕ → ℤ) (s : ℕ) :
    (((List.range s).map fun i => List.replicate (f i) (g i)).flatten).length =
      ∑ i ∈ Finset.range s, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- The zeros at the central end of the half list. -/
theorem OMA.a368945_zeros (f : ℕ → ℕ) (g : ℕ → ℤ) (a s : ℕ) (hg : g (a + 1) ≠ 0)
    (hf : 1 ≤ f (a + 1)) (hz : ∀ i, i < s → g (a + 1 + i + 1) = 0) :
    ((((List.range (a + 1 + s)).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).reverse.takeWhile
      (· = 0)).length = ∑ i ∈ Finset.range s, f (a + 1 + i + 1) := by
  obtain ⟨c, hc⟩ : ∃ c, f (a + 1) = c + 1 := ⟨f (a + 1) - 1, by omega⟩
  rw [List.range_add, List.map_append, List.flatten_append, List.reverse_append, List.range_succ,
    List.map_append, List.flatten_append, List.reverse_append, List.map_map]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hc, List.reverse_replicate, List.replicate_succ, List.cons_append]
  rw [OMA.a368945_tw _ _ _ _ hg, List.length_reverse]
  · exact OMA.a368945_flen (fun i => f (a + 1 + i + 1)) (fun i => g (a + 1 + i + 1)) s
  · intro z hzm
    rw [List.mem_reverse, List.mem_flatten] at hzm
    obtain ⟨l, hl, hzl⟩ := hzm
    rw [List.mem_map] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    rw [List.mem_range] at hi
    have := List.eq_of_mem_replicate hzl
    rw [this]
    exact hz i hi

theorem OMA.solution : type_of% @OMA.S_oeis_a368945.main := by
  intro k
  have hcop : Nat.Coprime (2 * k + 3) 4 := by
    have h2 : Nat.Coprime 2 (2 * k + 3) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    exact (Nat.Coprime.pow_left 2 h2).symm
  obtain ⟨q, hq1, hqp, hqm⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * k + 3) (q := 4)
    (a := 2 * k + 3) (by norm_num) hcop
  unfold Nat.ModEq at hqm
  obtain ⟨m', hq, hm2⟩ : ∃ m', q = 2 * (m' + 1) + 2 * k + 1 ∧ m' % 2 = 0 :=
    ⟨(q - 2 * k - 1) / 2 - 1, by omega, by omega⟩
  have hqodd : q % 2 = 1 := by omega
  have hnodd : ((m' + 1) * q) % 2 = 1 := by
    rw [Nat.mul_mod, hqodd, show (m' + 1) % 2 = 1 from by omega]
  have hr := OMA.a368945_row ((m' + 1) * q)
  have hr2 : 2 * (m' + 1) ≤ srsRowLen ((m' + 1) * q) := by
    apply (OMA.a368945_le _ _).mpr
    nlinarith [Nat.mul_le_mul_left (2 * (m' + 1)) (show 2 * (m' + 1) + 1 ≤ q by omega)]
  have hrq : srsRowLen ((m' + 1) * q) < q := by
    by_contra hc
    have := (OMA.a368945_le ((m' + 1) * q) q).mp (by omega)
    nlinarith [Nat.mul_le_mul_left q (show 2 * (m' + 1) + 1 ≤ q by omega), hqp.pos]
  have hqn : q ≤ (m' + 1) * q := Nat.le_mul_of_pos_left q (by omega)
  have hW : ∀ j, 1 ≤ j → j ≤ srsRowLen ((m' + 1) * q) → srsLegWidth ((m' + 1) * q) j =
      (((m' + 1).divisors.filter (fun d => d ≤ j ∧ j < 2 * d)).card : ℤ) := by
    intro j hj1 hjr
    rw [OMA.a368945_width _ _ hnodd (by omega)]
    have e : ((m' + 1) * q).divisors.filter (fun d => d ≤ j ∧ j < 2 * d) =
        (m' + 1).divisors.filter (fun d => d ≤ j ∧ j < 2 * d) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, h1, h2⟩
        refine ⟨⟨?_, by omega⟩, h1, h2⟩
        have hcop' : Nat.Coprime d q := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact hcop'.dvd_of_dvd_mul_right hd
      · rintro ⟨⟨hd, _⟩, h1, h2⟩
        exact ⟨⟨Dvd.dvd.mul_right hd q, Nat.mul_ne_zero (by omega) hqp.ne_zero⟩, h1, h2⟩
    rw [e]
  obtain ⟨s, hs⟩ : ∃ s, srsRowLen ((m' + 1) * q) = 2 * m' + 1 + s :=
    ⟨srsRowLen ((m' + 1) * q) - (2 * m' + 1), by omega⟩
  have hT2 : srsLegTail ((m' + 1) * q) (2 * m' + 1 + 1) = k + 1 := by
    rw [show 2 * m' + 1 + 1 = 2 * (m' + 1) from by ring,
      OMA.a368945_Teven (m' + 1) q (by omega) hqodd]
    omega
  have hT1 : k + 2 ≤ srsLegTail ((m' + 1) * q) (2 * m' + 1) := by
    apply (OMA.a368945_tail _ _ (k + 2) (by omega) (by omega)).mpr
    rw [show 2 * m' + 1 + 2 * (k + 2) - 1 = 2 * m' + 2 * k + 4 from by omega, hq]
    nlinarith
  have hz : centralHalfZeros ((m' + 1) * q) = k + 1 := by
    unfold centralHalfZeros srsWidthsHalf
    rw [hs]
    refine (OMA.a368945_zeros
      (fun j => srsLegTail ((m' + 1) * q) j - srsLegTail ((m' + 1) * q) (j + 1))
      (fun j => srsLegWidth ((m' + 1) * q) j) (2 * m') s ?_ ?_ ?_).trans ?_
    · show srsLegWidth ((m' + 1) * q) (2 * m' + 1) ≠ 0
      rw [hW _ (by omega) (by omega)]
      have hpos : 0 < ((m' + 1).divisors.filter (fun d => d ≤ 2 * m' + 1 ∧ 2 * m' + 1 < 2 * d)).card := by
        apply Finset.card_pos.mpr
        exact ⟨m' + 1, by
          rw [Finset.mem_filter]
          exact ⟨Nat.mem_divisors_self _ (by omega), by omega, by omega⟩⟩
      exact_mod_cast hpos.ne'
    · show 1 ≤ srsLegTail ((m' + 1) * q) (2 * m' + 1) - srsLegTail ((m' + 1) * q) (2 * m' + 1 + 1)
      omega
    · intro i hi
      show srsLegWidth ((m' + 1) * q) (2 * m' + 1 + i + 1) = 0
      rw [hW _ (by omega) (by omega)]
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd h
      have := Nat.divisor_le hd
      omega
    · show ∑ i ∈ Finset.range s, (srsLegTail ((m' + 1) * q) (2 * m' + 1 + i + 1) -
        srsLegTail ((m' + 1) * q) (2 * m' + 1 + i + 1 + 1)) = k + 1
      have e : ∀ i : ℕ, 2 * m' + 1 + i + 1 = 2 * m' + 1 + 1 + i := fun i => by omega
      have ht := OMA.a368945_tele ((m' + 1) * q) (2 * m' + 1 + 1) (2 * m' + 1 + 1 + s) (by omega)
        (by omega)
      rw [Finset.sum_Ico_eq_sum_range, show 2 * m' + 1 + 1 + s - (2 * m' + 1 + 1) = s from by omega] at ht
      have h0 : srsLegTail ((m' + 1) * q) (2 * m' + 1 + 1 + s) = 0 := by
        apply OMA.a368945_T0
        rw [show 2 * m' + 1 + 1 + s = srsRowLen ((m' + 1) * q) + 1 from by omega]
        exact hr.2
      rw [h0, hT2, Nat.sub_zero] at ht
      rw [← ht]
      apply Finset.sum_congr rfl
      intro i _
      rw [e i]
  refine ⟨(m' + 1) * q, Nat.mul_pos (by omega) hqp.pos, ?_⟩
  unfold a368945
  rw [hz, if_neg (by omega)]
  omega
