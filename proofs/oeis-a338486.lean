import OMAStatements.S_oeis_a338486
import Mathlib

open OMA.S_oeis_a338486

theorem OMA.a338486_row (j : ℕ) :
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

theorem OMA.a338486_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a338486_row j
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
theorem OMA.a338486_tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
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

theorem OMA.a338486_anti (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (OMA.a338486_tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (OMA.a338486_tail n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.a338486_anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (OMA.a338486_anti n m (by omega)) ih

theorem OMA.a338486_tele (n lo hi : ℕ) (hlo : 1 ≤ lo) (h : lo ≤ hi) :
    ∑ k ∈ Finset.Ico lo hi, (srsLegTail n k - srsLegTail n (k + 1)) =
      srsLegTail n lo - srsLegTail n hi := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have a1 := OMA.a338486_anti n m (by omega)
    have a2 := OMA.a338486_anti' n lo hlo m hm
    omega

theorem OMA.a338486_eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

/-- The tail at an odd divisor `d` of `n = d * e`. -/
theorem OMA.a338486_Todd (d e : ℕ) (hd : d % 2 = 1) :
    srsLegTail (d * e) d = (2 * e + 1 - d) / 2 := by
  apply OMA.a338486_eq
  intro q hq
  rw [OMA.a338486_tail _ _ _ (by omega) hq, show 2 * (d * e) = d * (2 * e) from by ring,
    Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at twice a divisor `d` of the odd number `n = d * e`. -/
theorem OMA.a338486_Teven (d e : ℕ) (hd : 1 ≤ d) (he : e % 2 = 1) :
    srsLegTail (d * e) (2 * d) = (e + 1 - 2 * d) / 2 := by
  apply OMA.a338486_eq
  intro q hq
  rw [OMA.a338486_tail _ _ _ (by omega) hq, show 2 * (d * e) = 2 * d * e from by ring,
    Nat.mul_le_mul_left_iff (by omega : 0 < 2 * d)]
  omega

theorem OMA.a338486_T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

theorem OMA.a338486_rep (m : ℕ) (x : ℤ) :
    ((List.replicate m x).filter (· == 2)).length = if x = 2 then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.filter_cons]
    by_cases h : x = 2
    · simp [h] at ih ⊢
    · simp [h] at ih ⊢

theorem OMA.a338486_cnt (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    ((((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).filter
      (· == 2)).length = ∑ idx ∈ Finset.range r, if g (idx + 1) = 2 then f (idx + 1) else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.filter_append,
      List.length_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [OMA.a338486_rep]

theorem OMA.a338486_full (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) (hr : 1 ≤ r) (hg : g r = 2)
    (hf : 1 ≤ f r) (h : List ℤ)
    (hh : h = ((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten) :
    ((h ++ h.reverse.tail).filter (· == 2)).length + 1 =
      2 * ∑ idx ∈ Finset.range r, if g (idx + 1) = 2 then f (idx + 1) else 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, f (r' + 1) = m + 1 := ⟨f (r' + 1) - 1, by omega⟩
  have hh2 : h = (((List.range r').map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten ++
      List.replicate m 2) ++ [2] := by
    rw [hh, List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hm, hg, List.replicate_succ', List.append_assoc]
  rw [hh2, List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons,
    List.filter_append, List.length_append, List.filter_reverse, List.length_reverse,
    List.filter_append, List.length_append, List.filter_append, List.length_append,
    OMA.a338486_cnt, OMA.a338486_rep, Finset.sum_range_succ, hg, hm]
  simp
  omega

/-- For odd `n`, the width of leg `k` is the number of divisors `d` of `n` with `d ≤ k < 2 d`. -/
theorem OMA.a338486_width (n k : ℕ) (hn : n % 2 = 1) (hk : k ≤ n) :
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

theorem OMA.a338486_div (K d : ℕ) :
    d ∣ 5 * 3 ^ K ↔ (∃ a, a ≤ K ∧ d = 3 ^ a) ∨ (∃ b, b ≤ K ∧ d = 5 * 3 ^ b) := by
  constructor
  · intro h
    obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).mp h
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hz
    rcases (Nat.dvd_prime Nat.prime_five).mp hy with rfl | rfl
    · left
      exact ⟨a, ha, by ring⟩
    · right
      exact ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Dvd.dvd.mul_left (pow_dvd_pow 3 ha) 5
    · exact Nat.mul_dvd_mul_left 5 (pow_dvd_pow 3 hb)

theorem OMA.a338486_split (K : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((5 * 3 ^ K).divisors.filter P).card =
      ((Finset.range (K + 1)).filter (fun a => P (3 ^ a))).card +
        ((Finset.range (K + 1)).filter (fun b => P (5 * 3 ^ b))).card := by
  have hU : (5 * 3 ^ K).divisors.filter P =
      ((Finset.range (K + 1)).filter (fun a => P (3 ^ a))).image (fun a => 3 ^ a) ∪
        ((Finset.range (K + 1)).filter (fun b => P (5 * 3 ^ b))).image (fun b => 5 * 3 ^ b) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rw [OMA.a338486_div]
    constructor
    · rintro ⟨⟨(⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), _⟩, hP⟩
      · left
        exact ⟨a, ⟨by omega, hP⟩, rfl⟩
      · right
        exact ⟨b, ⟨by omega, hP⟩, rfl⟩
    · rintro (⟨a, ⟨ha, hP⟩, rfl⟩ | ⟨b, ⟨hb, hP⟩, rfl⟩)
      · exact ⟨⟨Or.inl ⟨a, by omega, rfl⟩, by positivity⟩, hP⟩
      · exact ⟨⟨Or.inr ⟨b, by omega, rfl⟩, by positivity⟩, hP⟩
  have hi1 : Function.Injective (fun a : ℕ => 3 ^ a) := Nat.pow_right_injective (le_refl 3 |> fun _ => by norm_num)
  have hi2 : Function.Injective (fun b : ℕ => 5 * 3 ^ b) := by
    intro b1 b2 h
    exact hi1 (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
  have hD : Disjoint
      (((Finset.range (K + 1)).filter (fun a => P (3 ^ a))).image (fun a => 3 ^ a))
      (((Finset.range (K + 1)).filter (fun b => P (5 * 3 ^ b))).image (fun b => 5 * 3 ^ b)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    have h5 : 5 ∣ 3 ^ a := ⟨3 ^ b, hb.symm⟩
    have h53 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5
    omega
  rw [hU, Finset.card_union_of_disjoint hD, Finset.card_image_of_injective _ hi1,
    Finset.card_image_of_injective _ hi2]

theorem OMA.a338486_uniq (φ : ℕ → ℕ) (hφ : ∀ a a', a < a' → 2 * φ a ≤ φ a') (k a a' : ℕ)
    (h1 : φ a ≤ k) (h2 : k < 2 * φ a) (h3 : φ a' ≤ k) (h4 : k < 2 * φ a') : a = a' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hφ a a' h
    omega
  · have := hφ a' a h
    omega

theorem OMA.a338486_phi3 : ∀ a a' : ℕ, a < a' → 2 * 3 ^ a ≤ 3 ^ a' := by
  intro a a' h
  have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show a + 1 ≤ a' from h)
  rw [pow_succ] at h1
  omega

theorem OMA.a338486_phi5 : ∀ a a' : ℕ, a < a' → 2 * (5 * 3 ^ a) ≤ 5 * 3 ^ a' := by
  intro a a' h
  have h1 := OMA.a338486_phi3 a a' h
  omega

theorem OMA.a338486_rlt (K : ℕ) : srsRowLen (5 * 3 ^ K) < 3 ^ (K + 1) := by
  by_contra hc
  have h := (OMA.a338486_le (5 * 3 ^ K) (3 ^ (K + 1))).mp (by omega)
  rw [pow_succ] at h
  have ht : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

theorem OMA.a338486_odd (K : ℕ) : 3 ^ K % 2 = 1 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [pow_succ]
    omega

theorem OMA.a338486_XY (K k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ srsRowLen (5 * 3 ^ K)) :
    srsLegWidth (5 * 3 ^ K) k =
      (((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card : ℤ) +
        (((Finset.range (K + 1)).filter (fun b => 5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b))).card : ℤ) := by
  have h3 := OMA.a338486_odd K
  have hkn : k ≤ 5 * 3 ^ K := by
    have h := (OMA.a338486_le (5 * 3 ^ K) k).mp hkr
    by_contra hc
    have := Nat.mul_le_mul (show 5 * 3 ^ K + 1 ≤ k by omega) (show 2 ≤ k + 1 by omega)
    omega
  rw [OMA.a338486_width _ _ (by omega) hkn, OMA.a338486_split K (fun d => d ≤ k ∧ k < 2 * d)]
  push_cast
  rfl

/-- Width two happens exactly on the legs `[5u, 6u)` and `[9u, 10u)`, `u = 3^b`. -/
theorem OMA.a338486_pt (K k L : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ srsRowLen (5 * 3 ^ K)) :
    (if srsLegWidth (5 * 3 ^ K) k = 2 then L else 0) =
      ∑ b ∈ Finset.range (K + 1), ((if 5 * 3 ^ b ≤ k ∧ k < 6 * 3 ^ b then L else 0) +
        (if 9 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b then L else 0)) := by
  have hrl := OMA.a338486_rlt K
  have hA1 : ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha a' ha'
    simp only [Finset.mem_filter, Finset.mem_range] at ha ha'
    exact OMA.a338486_uniq (fun a => 3 ^ a) OMA.a338486_phi3 k a a' ha.2.1 ha.2.2 ha'.2.1 ha'.2.2
  have hB1 : ((Finset.range (K + 1)).filter (fun b => 5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha a' ha'
    simp only [Finset.mem_filter, Finset.mem_range] at ha ha'
    exact OMA.a338486_uniq (fun a => 5 * 3 ^ a) OMA.a338486_phi5 k a a' ha.2.1 ha.2.2 ha'.2.1 ha'.2.2
  have key : ∀ b, b ∈ Finset.range (K + 1) → 5 * 3 ^ b ≤ k → k < 10 * 3 ^ b →
      ((k < 6 * 3 ^ b ∨ 9 * 3 ^ b ≤ k) ↔
        0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card) := by
    intro b hb h5 h10
    rw [Finset.mem_range] at hb
    rw [Finset.card_pos]
    have hu : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
    constructor
    · rintro (h | h)
      · refine ⟨b + 1, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        have hb1 : b + 1 < K + 1 := by
          by_contra hc
          have hbK : b = K := by omega
          subst hbK
          rw [pow_succ] at hrl
          omega
        rw [pow_succ]
        exact ⟨hb1, by omega, by omega⟩
      · refine ⟨b + 2, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        have hb2 : b + 2 < K + 1 := by
          by_contra hc
          have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show K + 1 ≤ b + 2 by omega)
          rw [pow_succ, pow_succ] at this
          rw [pow_succ] at hrl
          omega
        rw [pow_succ, pow_succ]
        exact ⟨hb2, by omega, by omega⟩
    · rintro ⟨a, ha⟩
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨_, ha1, ha2⟩ := ha
      have hab : a = b + 1 ∨ a = b + 2 := by
        by_contra hc
        rcases Nat.lt_or_ge b a with h | h
        · have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show b + 3 ≤ a by omega)
          rw [pow_succ, pow_succ, pow_succ] at this
          omega
        · have := Nat.pow_le_pow_right (by norm_num : 0 < 3) h
          omega
      rcases hab with rfl | rfl
      · rw [pow_succ] at ha2
        left
        omega
      · rw [pow_succ, pow_succ] at ha1
        right
        omega
  have hW := OMA.a338486_XY K k hk1 hkr
  have hterm : ∀ b ∈ Finset.range (K + 1), ((if 5 * 3 ^ b ≤ k ∧ k < 6 * 3 ^ b then L else 0) +
      (if 9 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b then L else 0)) =
      if (5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b)) ∧
        0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card then L else 0 := by
    intro b hb
    have hu : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
    by_cases hY : 5 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b
    · have hk := key b hb hY.1 hY.2
      by_cases hA : 0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card
      · have c3 : (5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b)) ∧
            0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card :=
          ⟨⟨hY.1, by omega⟩, hA⟩
        rcases hk.mpr hA with h | h
        · have c1 : 5 * 3 ^ b ≤ k ∧ k < 6 * 3 ^ b := ⟨hY.1, h⟩
          have c2 : ¬ (9 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b) := by omega
          rw [if_pos c1, if_neg c2, if_pos c3, add_zero]
        · have c1 : ¬ (5 * 3 ^ b ≤ k ∧ k < 6 * 3 ^ b) := by omega
          have c2 : 9 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b := ⟨h, hY.2⟩
          rw [if_neg c1, if_pos c2, if_pos c3, zero_add]
      · have c3 : ¬ ((5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b)) ∧
            0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card) :=
          fun h => hA h.2
        have c1 : ¬ (5 * 3 ^ b ≤ k ∧ k < 6 * 3 ^ b) := fun h => hA (hk.mp (Or.inl h.2))
        have c2 : ¬ (9 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b) := fun h => hA (hk.mp (Or.inr h.1))
        rw [if_neg c1, if_neg c2, if_neg c3]
    · have c1 : ¬ (5 * 3 ^ b ≤ k ∧ k < 6 * 3 ^ b) := by omega
      have c2 : ¬ (9 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b) := by omega
      have c3 : ¬ ((5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b)) ∧
          0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card) := by
        intro h
        apply hY
        omega
      rw [if_neg c1, if_neg c2, if_neg c3]
  rw [Finset.sum_congr rfl hterm]
  by_cases hA : 0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card
  · have e : ∀ b ∈ Finset.range (K + 1),
        (if (5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b)) ∧
          0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card then L else 0) =
        if 5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b) then L else 0 := by
      intro b _
      by_cases h : 5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b)
      · rw [if_pos ⟨h, hA⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.1), if_neg h]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hc : ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card = 1 := by omega
    rw [hc] at hW
    rcases Nat.eq_zero_or_pos
      ((Finset.range (K + 1)).filter (fun b => 5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b))).card with h0 | h0
    · rw [h0] at hW ⊢
      rw [if_neg (by rw [hW]; norm_num)]
      simp
    · have h1 : ((Finset.range (K + 1)).filter (fun b => 5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b))).card = 1 := by
        omega
      rw [h1] at hW ⊢
      rw [if_pos (by rw [hW]; norm_num)]
      simp
  · have e : ∀ b ∈ Finset.range (K + 1),
        (if (5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b)) ∧
          0 < ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card then L else 0) = 0 := by
      intro b _
      rw [if_neg (fun h' => hA h'.2)]
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    have hc : ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ k ∧ k < 2 * 3 ^ a)).card = 0 := by omega
    rw [hc] at hW
    rw [if_neg]
    rw [hW]
    have : (((Finset.range (K + 1)).filter (fun b => 5 * 3 ^ b ≤ k ∧ k < 2 * (5 * 3 ^ b))).card : ℤ) ≤ 1 := by
      exact_mod_cast hB1
    intro h
    omega

theorem OMA.a338486_win (n lo hi : ℕ) (hlo : 1 ≤ lo) (h : lo ≤ hi) :
    ∑ k ∈ Finset.Ico 1 (srsRowLen n + 1),
      (if lo ≤ k ∧ k < hi then srsLegTail n k - srsLegTail n (k + 1) else 0) =
      srsLegTail n lo - srsLegTail n hi := by
  rw [← Finset.sum_filter, ← OMA.a338486_tele n lo hi hlo h]
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_Ico]
    exact hk.2
  · intro k hk hnk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hnk
    have hgt : srsRowLen n < k := by
      by_contra hc
      exact hnk ⟨⟨by omega, by omega⟩, hk.1, hk.2⟩
    have h0 : srsLegTail n k = 0 := by
      apply OMA.a338486_T0
      by_contra hc
      have := (OMA.a338486_le n k).mpr (by omega)
      omega
    have := OMA.a338486_anti n k (by omega)
    omega

theorem OMA.a338486_S (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 (srsRowLen (5 * 3 ^ K) + 1),
      (if srsLegWidth (5 * 3 ^ K) k = 2 then
        srsLegTail (5 * 3 ^ K) k - srsLegTail (5 * 3 ^ K) (k + 1) else 0) =
    ∑ b ∈ Finset.range (K + 1),
      ((srsLegTail (5 * 3 ^ K) (5 * 3 ^ b) - srsLegTail (5 * 3 ^ K) (6 * 3 ^ b)) +
        (srsLegTail (5 * 3 ^ K) (9 * 3 ^ b) - srsLegTail (5 * 3 ^ K) (10 * 3 ^ b))) := by
  have h1 : ∀ k ∈ Finset.Ico 1 (srsRowLen (5 * 3 ^ K) + 1),
      (if srsLegWidth (5 * 3 ^ K) k = 2 then
        srsLegTail (5 * 3 ^ K) k - srsLegTail (5 * 3 ^ K) (k + 1) else 0) =
      ∑ b ∈ Finset.range (K + 1),
        ((if 5 * 3 ^ b ≤ k ∧ k < 6 * 3 ^ b then
            srsLegTail (5 * 3 ^ K) k - srsLegTail (5 * 3 ^ K) (k + 1) else 0) +
          (if 9 * 3 ^ b ≤ k ∧ k < 10 * 3 ^ b then
            srsLegTail (5 * 3 ^ K) k - srsLegTail (5 * 3 ^ K) (k + 1) else 0)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact OMA.a338486_pt K k _ hk.1 (by omega)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hu : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
  rw [Finset.sum_add_distrib, OMA.a338486_win _ _ _ (by omega) (by omega),
    OMA.a338486_win _ _ _ (by omega) (by omega)]

/-- The run `[5u, 6u)`: `n = 15 u v`. -/
theorem OMA.a338486_T1 (b c : ℕ) :
    srsLegTail (5 * 3 ^ (b + c + 1)) (5 * 3 ^ b) - srsLegTail (5 * 3 ^ (b + c + 1)) (6 * 3 ^ b) =
      (6 * 3 ^ c + 1 - 5 * 3 ^ b) / 2 - (5 * 3 ^ c + 1 - 6 * 3 ^ b) / 2 := by
  have hb := OMA.a338486_odd b
  have hc := OMA.a338486_odd c
  have hu : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e1 : 5 * 3 ^ (b + c + 1) = (5 * 3 ^ b) * (3 * 3 ^ c) := by
    rw [pow_succ, pow_add]
    ring
  have e2 : 5 * 3 ^ (b + c + 1) = (3 * 3 ^ b) * (5 * 3 ^ c) := by
    rw [pow_succ, pow_add]
    ring
  have t1 : srsLegTail (5 * 3 ^ (b + c + 1)) (5 * 3 ^ b) = (2 * (3 * 3 ^ c) + 1 - 5 * 3 ^ b) / 2 := by
    rw [e1]
    exact OMA.a338486_Todd (5 * 3 ^ b) (3 * 3 ^ c) (by omega)
  have t2 : srsLegTail (5 * 3 ^ (b + c + 1)) (6 * 3 ^ b) = (5 * 3 ^ c + 1 - 2 * (3 * 3 ^ b)) / 2 := by
    rw [e2, show 6 * 3 ^ b = 2 * (3 * 3 ^ b) from by ring]
    exact OMA.a338486_Teven (3 * 3 ^ b) (5 * 3 ^ c) (by omega) (by omega)
  rw [t1, t2]
  omega

/-- The run `[9u, 10u)`: `n = 45 u w`. -/
theorem OMA.a338486_T2 (b c : ℕ) :
    srsLegTail (5 * 3 ^ (b + c + 2)) (9 * 3 ^ b) - srsLegTail (5 * 3 ^ (b + c + 2)) (10 * 3 ^ b) =
      (10 * 3 ^ c + 1 - 9 * 3 ^ b) / 2 - (9 * 3 ^ c + 1 - 10 * 3 ^ b) / 2 := by
  have hb := OMA.a338486_odd b
  have hc := OMA.a338486_odd c
  have hu : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e1 : 5 * 3 ^ (b + c + 2) = (9 * 3 ^ b) * (5 * 3 ^ c) := by
    rw [pow_succ, pow_succ, pow_add]
    ring
  have e2 : 5 * 3 ^ (b + c + 2) = (5 * 3 ^ b) * (9 * 3 ^ c) := by
    rw [pow_succ, pow_succ, pow_add]
    ring
  have t1 : srsLegTail (5 * 3 ^ (b + c + 2)) (9 * 3 ^ b) = (2 * (5 * 3 ^ c) + 1 - 9 * 3 ^ b) / 2 := by
    rw [e1]
    exact OMA.a338486_Todd (9 * 3 ^ b) (5 * 3 ^ c) (by omega)
  have t2 : srsLegTail (5 * 3 ^ (b + c + 2)) (10 * 3 ^ b) = (9 * 3 ^ c + 1 - 2 * (5 * 3 ^ b)) / 2 := by
    rw [e2, show 10 * 3 ^ b = 2 * (5 * 3 ^ b) from by ring]
    exact OMA.a338486_Teven (5 * 3 ^ b) (9 * 3 ^ c) (by omega) (by omega)
  rw [t1, t2]
  omega

/-- Legs beyond the row have empty tails. -/
theorem OMA.a338486_big (K x : ℕ) (hx : 3 * 3 ^ K ≤ x) : srsLegTail (5 * 3 ^ K) x = 0 := by
  apply OMA.a338486_T0
  have ht : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

theorem OMA.a338486_geo (N : ℕ) : 2 * ∑ j ∈ Finset.range N, 3 ^ j + 1 = 3 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem OMA.a338486_refl (G : ℕ → ℕ → ℕ)
    (hG : ∀ b c : ℕ, 2 * (G (3 ^ b) (3 ^ c) + G (3 ^ c) (3 ^ b)) = 3 ^ b + 3 ^ c + (if b = c then 2 else 0))
    (N : ℕ) :
    4 * ∑ b ∈ Finset.range N, G (3 ^ b) (3 ^ (N - 1 - b)) + 1 =
      3 ^ N + 2 * ∑ b ∈ Finset.range N, (if b = N - 1 - b then 1 else 0) := by
  have r1 : ∑ b ∈ Finset.range N, G (3 ^ (N - 1 - b)) (3 ^ b) =
      ∑ b ∈ Finset.range N, G (3 ^ b) (3 ^ (N - 1 - b)) := by
    rw [← Finset.sum_range_reflect (fun b => G (3 ^ b) (3 ^ (N - 1 - b))) N]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    rw [show N - 1 - (N - 1 - b) = b from by omega]
  have r2 : ∑ b ∈ Finset.range N, 3 ^ (N - 1 - b) = ∑ b ∈ Finset.range N, 3 ^ b :=
    Finset.sum_range_reflect (fun b => 3 ^ b) N
  have key : 2 * (∑ b ∈ Finset.range N, G (3 ^ b) (3 ^ (N - 1 - b)) +
      ∑ b ∈ Finset.range N, G (3 ^ (N - 1 - b)) (3 ^ b)) =
      ∑ b ∈ Finset.range N, 3 ^ b + ∑ b ∈ Finset.range N, 3 ^ (N - 1 - b) +
        ∑ b ∈ Finset.range N, (if b = N - 1 - b then 2 else 0) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    exact hG b (N - 1 - b)
  have e2 : ∑ b ∈ Finset.range N, (if b = N - 1 - b then 2 else 0) =
      2 * ∑ b ∈ Finset.range N, (if b = N - 1 - b then 1 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> rfl
  have hg := OMA.a338486_geo N
  rw [r1, r2, e2] at key
  omega

theorem OMA.a338486_c (m : ℕ) :
    ∑ b ∈ Finset.range (2 * m), (if b = 2 * m - 1 - b then 1 else 0) = 0 ∧
      ∑ b ∈ Finset.range (2 * m + 1), (if b = 2 * m + 1 - 1 - b then 1 else 0) = 1 := by
  constructor
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]
  · rw [Finset.sum_eq_single m]
    · rw [if_pos (by omega)]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_range]
      omega

theorem OMA.a338486_G1 (b c : ℕ) :
    2 * (((6 * 3 ^ c + 1 - 5 * 3 ^ b) / 2 - (5 * 3 ^ c + 1 - 6 * 3 ^ b) / 2) +
      ((6 * 3 ^ b + 1 - 5 * 3 ^ c) / 2 - (5 * 3 ^ b + 1 - 6 * 3 ^ c) / 2)) =
      3 ^ b + 3 ^ c + (if b = c then 2 else 0) := by
  have hb := OMA.a338486_odd b
  have hc := OMA.a338486_odd c
  rcases Nat.lt_trichotomy b c with h | h | h
  · have := OMA.a338486_phi3 b c h
    have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show b + 1 ≤ c from h)
    rw [pow_succ] at h3
    rw [if_neg (by omega)]
    omega
  · subst h
    rw [if_pos rfl]
    omega
  · have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show c + 1 ≤ b from h)
    rw [pow_succ] at h3
    rw [if_neg (by omega)]
    omega

theorem OMA.a338486_G2 (b c : ℕ) :
    2 * (((10 * 3 ^ c + 1 - 9 * 3 ^ b) / 2 - (9 * 3 ^ c + 1 - 10 * 3 ^ b) / 2) +
      ((10 * 3 ^ b + 1 - 9 * 3 ^ c) / 2 - (9 * 3 ^ b + 1 - 10 * 3 ^ c) / 2)) =
      3 ^ b + 3 ^ c + (if b = c then 2 else 0) := by
  have hb := OMA.a338486_odd b
  have hc := OMA.a338486_odd c
  rcases Nat.lt_trichotomy b c with h | h | h
  · have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show b + 1 ≤ c from h)
    rw [pow_succ] at h3
    rw [if_neg (by omega)]
    omega
  · subst h
    rw [if_pos rfl]
    omega
  · have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show c + 1 ≤ b from h)
    rw [pow_succ] at h3
    rw [if_neg (by omega)]
    omega

theorem OMA.a338486_wit (n x : ℕ) (h1 : x * (x + 1) ≤ 2 * n) (h2 : 2 * n < 2 * x * (2 * x + 1)) :
    x ≤ srsRowLen n ∧ srsRowLen n < 2 * x := by
  refine ⟨(OMA.a338486_le n x).mpr h1, ?_⟩
  by_contra hc
  have := (OMA.a338486_le n (2 * x)).mp (by omega)
  omega

/-- The central leg has width two. -/
theorem OMA.a338486_Wr (K : ℕ) (hK : 1 ≤ K) :
    srsLegWidth (5 * 3 ^ K) (srsRowLen (5 * 3 ^ K)) = 2 := by
  have ht : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by norm_num)
  have hr1 : 1 ≤ srsRowLen (5 * 3 ^ K) := (OMA.a338486_le _ 1).mpr (by omega)
  rw [OMA.a338486_XY K _ hr1 le_rfl]
  have hAB : (∃ a, a < K + 1 ∧ 3 ^ a ≤ srsRowLen (5 * 3 ^ K) ∧ srsRowLen (5 * 3 ^ K) < 2 * 3 ^ a) ∧
      (∃ b, b < K + 1 ∧ 5 * 3 ^ b ≤ srsRowLen (5 * 3 ^ K) ∧
        srsRowLen (5 * 3 ^ K) < 2 * (5 * 3 ^ b)) := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' K
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e : 3 ^ (2 * (m' + 1)) = 9 * (3 ^ m' * 3 ^ m') := by
        rw [show 2 * (m' + 1) = m' + m' + 2 from by ring, pow_add, pow_add]
        ring
      have e2 : 3 ^ (m' + 2) = 9 * 3 ^ m' := by
        rw [pow_succ, pow_succ]
        ring
      have hs : 1 ≤ 3 ^ m' := Nat.one_le_pow _ _ (by norm_num)
      constructor
      · refine ⟨m' + 2, by omega, ?_⟩
        rw [e2, e]
        generalize 3 ^ m' = s at hs
        apply OMA.a338486_wit <;> nlinarith [Nat.mul_le_mul hs hs, Nat.mul_le_mul_left s hs]
      · refine ⟨m', by omega, ?_⟩
        rw [e]
        generalize 3 ^ m' = s at hs
        apply OMA.a338486_wit <;> nlinarith [Nat.mul_le_mul hs hs, Nat.mul_le_mul_left s hs]
    · have e : 3 ^ (2 * m + 1) = 3 * (3 ^ m * 3 ^ m) := by
        rw [show 2 * m + 1 = m + m + 1 from by ring, pow_succ, pow_add]
        ring
      have e2 : 3 ^ (m + 1) = 3 * 3 ^ m := by
        rw [pow_succ]
        ring
      have hs : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
      constructor
      · refine ⟨m + 1, by omega, ?_⟩
        rw [e2, e]
        generalize 3 ^ m = s at hs
        apply OMA.a338486_wit <;> nlinarith [Nat.mul_le_mul hs hs, Nat.mul_le_mul_left s hs]
      · refine ⟨m, by omega, ?_⟩
        rw [e]
        generalize 3 ^ m = s at hs
        apply OMA.a338486_wit <;> nlinarith [Nat.mul_le_mul hs hs, Nat.mul_le_mul_left s hs]
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hAB
  have cA : ((Finset.range (K + 1)).filter (fun a => 3 ^ a ≤ srsRowLen (5 * 3 ^ K) ∧
      srsRowLen (5 * 3 ^ K) < 2 * 3 ^ a)).card = 1 := by
    apply le_antisymm
    · rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy
      exact OMA.a338486_uniq (fun a => 3 ^ a) OMA.a338486_phi3 _ x y hx.2.1 hx.2.2 hy.2.1 hy.2.2
    · apply Finset.card_pos.mpr
      exact ⟨a, by simp only [Finset.mem_filter, Finset.mem_range]; exact ha⟩
  have cB : ((Finset.range (K + 1)).filter (fun b => 5 * 3 ^ b ≤ srsRowLen (5 * 3 ^ K) ∧
      srsRowLen (5 * 3 ^ K) < 2 * (5 * 3 ^ b))).card = 1 := by
    apply le_antisymm
    · rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy
      exact OMA.a338486_uniq (fun a => 5 * 3 ^ a) OMA.a338486_phi5 _ x y hx.2.1 hx.2.2 hy.2.1 hy.2.2
    · apply Finset.card_pos.mpr
      exact ⟨b, by simp only [Finset.mem_filter, Finset.mem_range]; exact hb⟩
  rw [cA, cB]
  norm_num

theorem OMA.a338486_tot (K' : ℕ) :
    ∑ b ∈ Finset.range (K' + 1 + 1),
      ((srsLegTail (5 * 3 ^ (K' + 1)) (5 * 3 ^ b) - srsLegTail (5 * 3 ^ (K' + 1)) (6 * 3 ^ b)) +
        (srsLegTail (5 * 3 ^ (K' + 1)) (9 * 3 ^ b) - srsLegTail (5 * 3 ^ (K' + 1)) (10 * 3 ^ b))) =
      3 ^ K' := by
  rw [Finset.sum_add_distrib]
  have ht : 1 ≤ 3 ^ K' := Nat.one_le_pow _ _ (by norm_num)
  have s1 : ∑ b ∈ Finset.range (K' + 1 + 1),
      (srsLegTail (5 * 3 ^ (K' + 1)) (5 * 3 ^ b) - srsLegTail (5 * 3 ^ (K' + 1)) (6 * 3 ^ b)) =
      ∑ b ∈ Finset.range (K' + 1), ((6 * 3 ^ (K' + 1 - 1 - b) + 1 - 5 * 3 ^ b) / 2 -
        (5 * 3 ^ (K' + 1 - 1 - b) + 1 - 6 * 3 ^ b) / 2) := by
    rw [Finset.sum_range_succ, OMA.a338486_big (K' + 1) (5 * 3 ^ (K' + 1)) (by omega), Nat.zero_sub,
      add_zero]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    have h := OMA.a338486_T1 b (K' + 1 - 1 - b)
    rw [show b + (K' + 1 - 1 - b) + 1 = K' + 1 from by omega] at h
    exact h
  have s2 : ∑ b ∈ Finset.range (K' + 1 + 1),
      (srsLegTail (5 * 3 ^ (K' + 1)) (9 * 3 ^ b) - srsLegTail (5 * 3 ^ (K' + 1)) (10 * 3 ^ b)) =
      ∑ b ∈ Finset.range K', ((10 * 3 ^ (K' - 1 - b) + 1 - 9 * 3 ^ b) / 2 -
        (9 * 3 ^ (K' - 1 - b) + 1 - 10 * 3 ^ b) / 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      OMA.a338486_big (K' + 1) (9 * 3 ^ (K' + 1)) (by omega),
      OMA.a338486_big (K' + 1) (9 * 3 ^ K') (by rw [pow_succ]; omega), Nat.zero_sub, Nat.zero_sub,
      add_zero, add_zero]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    have h := OMA.a338486_T2 b (K' - 1 - b)
    rw [show b + (K' - 1 - b) + 2 = K' + 1 from by omega] at h
    exact h
  rw [s1, s2]
  have r1 := OMA.a338486_refl (fun u v => (6 * v + 1 - 5 * u) / 2 - (5 * v + 1 - 6 * u) / 2)
    OMA.a338486_G1 (K' + 1)
  have r2 := OMA.a338486_refl (fun u v => (10 * v + 1 - 9 * u) / 2 - (9 * v + 1 - 10 * u) / 2)
    OMA.a338486_G2 K'
  beta_reduce at r1 r2
  have hp : 3 ^ (K' + 1) = 3 * 3 ^ K' := by
    rw [pow_succ]
    ring
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' K'
  · have c1 := (OMA.a338486_c m).1
    have c2 := (OMA.a338486_c m).2
    rw [c2] at r1
    rw [c1] at r2
    omega
  · have c1 := (OMA.a338486_c (m + 1)).1
    have c2 := (OMA.a338486_c m).2
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by ring] at c1
    rw [c1] at r1
    rw [c2] at r2
    omega

theorem OMA.a338486_shift (F : ℕ → ℕ) (r : ℕ) :
    ∑ idx ∈ Finset.range r, F (idx + 1) = ∑ k ∈ Finset.Ico 1 (r + 1), F k := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' F 0 r 1]

theorem OMA.solution : type_of% @OMA.S_oeis_a338486.main := by
  intro k hk
  obtain ⟨K', rfl⟩ : ∃ K', k = K' + 1 := ⟨k - 1, by omega⟩
  have hr := OMA.a338486_row (5 * 3 ^ (K' + 1))
  have ht : 1 ≤ 3 ^ (K' + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hr1 : 1 ≤ srsRowLen (5 * 3 ^ (K' + 1)) := (OMA.a338486_le _ 1).mpr (by omega)
  have hf : 1 ≤ srsLegTail (5 * 3 ^ (K' + 1)) (srsRowLen (5 * 3 ^ (K' + 1))) -
      srsLegTail (5 * 3 ^ (K' + 1)) (srsRowLen (5 * 3 ^ (K' + 1)) + 1) := by
    have h0 : srsLegTail (5 * 3 ^ (K' + 1)) (srsRowLen (5 * 3 ^ (K' + 1)) + 1) = 0 :=
      OMA.a338486_T0 _ _ hr.2
    have h1 : 1 ≤ srsLegTail (5 * 3 ^ (K' + 1)) (srsRowLen (5 * 3 ^ (K' + 1))) := by
      apply (OMA.a338486_tail _ _ 1 hr1 le_rfl).mpr
      rw [show srsRowLen (5 * 3 ^ (K' + 1)) + 2 * 1 - 1 = srsRowLen (5 * 3 ^ (K' + 1)) + 1 from by omega]
      exact hr.1
    omega
  have hfull := OMA.a338486_full
    (fun k => srsLegTail (5 * 3 ^ (K' + 1)) k - srsLegTail (5 * 3 ^ (K' + 1)) (k + 1))
    (fun k => srsLegWidth (5 * 3 ^ (K' + 1)) k) (srsRowLen (5 * 3 ^ (K' + 1))) hr1
    (OMA.a338486_Wr (K' + 1) (by omega)) hf (srsWidthsHalf (5 * 3 ^ (K' + 1))) rfl
  have h2 := OMA.a338486_shift (fun k => if srsLegWidth (5 * 3 ^ (K' + 1)) k = 2 then
    srsLegTail (5 * 3 ^ (K' + 1)) k - srsLegTail (5 * 3 ^ (K' + 1)) (k + 1) else 0)
    (srsRowLen (5 * 3 ^ (K' + 1)))
  beta_reduce at hfull h2
  rw [h2, OMA.a338486_S (K' + 1), OMA.a338486_tot K'] at hfull
  show ((srsWidthsHalf (5 * 3 ^ (K' + 1)) ++ (srsWidthsHalf (5 * 3 ^ (K' + 1))).reverse.tail).filter
    (· == 2)).length = 2 * 3 ^ (K' + 1 - 1) - 1
  rw [Nat.add_sub_cancel]
  omega
