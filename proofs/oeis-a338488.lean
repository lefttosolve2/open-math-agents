import OMAStatements.S_oeis_a338488
import Mathlib

open OMA.S_oeis_a338488

theorem OMA.a338488_row (j : ℕ) :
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

theorem OMA.a338488_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a338488_row j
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
theorem OMA.a338488_tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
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

/-- Every leg up to the row length has positive length. -/
theorem OMA.a338488_len (n j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ srsRowLen n) :
    1 ≤ srsLegTail n j - srsLegTail n (j + 1) := by
  have h1 : 1 ≤ srsLegTail n j := by
    apply (OMA.a338488_tail n j 1 hj1 le_rfl).mpr
    rw [show j + 2 * 1 - 1 = j + 1 from by omega]
    exact (OMA.a338488_le n j).mp hj
  by_contra hc
  have h2 : srsLegTail n j ≤ srsLegTail n (j + 1) := by omega
  have h3 := (OMA.a338488_tail n (j + 1) (srsLegTail n j) (by omega) h1).mp h2
  have h4 : ¬ (j * (j + 2 * (srsLegTail n j + 1) - 1) ≤ 2 * n) := fun h => by
    have := (OMA.a338488_tail n j (srsLegTail n j + 1) hj1 (by omega)).mpr h
    omega
  apply h4
  generalize srsLegTail n j = x at *
  have e1 : j + 1 + 2 * x - 1 = j + 2 * x := by omega
  have e2 : j + 2 * (x + 1) - 1 = j + 2 * x + 1 := by omega
  rw [e1] at h3
  rw [e2]
  nlinarith

/-- For `n = 2 m` with `m` odd, the width of leg `k` is the number of divisors `d` of `m` with
`d ≤ k < 4 d`. -/
theorem OMA.a338488_width (m k : ℕ) (hm : m % 2 = 1) (hk : k ≤ 2 * m) :
    srsLegWidth (2 * m) k = ((m.divisors.filter (fun d => d ≤ k ∧ k < 4 * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 (2 * m) i else -a237048 (2 * m) i) =
      (if i % 2 = 1 ∧ i ∣ 2 * m then (1 : ℤ) else 0) -
        (if i % 2 = 0 ∧ i ∣ (2 * m - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hodd : ∀ i c : ℕ, m = i * c → i % 2 = 1 := by
    intro i c hc
    by_contra ho
    have h0 : i % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, h0] at hm
    simp at hm
  have c1 : (Finset.Icc 1 k).filter (fun i => i % 2 = 1 ∧ i ∣ 2 * m) =
      m.divisors.filter (fun d => d ≤ k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      have hc : Nat.Coprime i 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact ⟨⟨hc.dvd_of_dvd_mul_left h4, by omega⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      obtain ⟨c, hc⟩ := h1
      refine ⟨⟨?_, h3⟩, hodd i c hc, Dvd.dvd.mul_left ⟨c, hc⟩ 2⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        omega
      · exact h0
  have c2 : (Finset.Icc 1 k).filter (fun i => i % 2 = 0 ∧ i ∣ (2 * m - i / 2)) =
      (m.divisors.filter (fun d => 4 * d ≤ k)).image (fun d => 4 * d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      rw [show 2 * h / 2 = h from by omega] at h4
      obtain ⟨t, ht⟩ := h4
      have e : 2 * m = 2 * h * t + h := by omega
      have e2 : 2 * m = h * (2 * t + 1) := by
        rw [e]
        ring
      have hh : h % 2 = 0 := by
        by_contra ho
        have h1' : h % 2 = 1 := by omega
        have : (h * (2 * t + 1)) % 2 = 1 := by
          rw [Nat.mul_mod, h1']
          omega
        omega
      obtain ⟨d, rfl⟩ : ∃ d, h = 2 * d := ⟨h / 2, by omega⟩
      have e3 : 2 * m = 2 * (d * (2 * t + 1)) := by
        rw [e2]
        ring
      refine ⟨d, ⟨⟨⟨2 * t + 1, by omega⟩, by omega⟩, by omega⟩, by ring⟩
    · rintro ⟨d, ⟨⟨⟨c, hc⟩, _⟩, h3⟩, rfl⟩
      have hc1 : c % 2 = 1 := hodd c d (by rw [hc]; ring)
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0
          omega
        · exact h0
      refine ⟨⟨by omega, h3⟩, by omega, ?_⟩
      obtain ⟨s, hs⟩ : ∃ s, c = 2 * s + 1 := ⟨c / 2, by omega⟩
      rw [show 4 * d / 2 = 2 * d from by omega]
      refine ⟨s, ?_⟩
      apply Nat.sub_eq_of_eq_add
      rw [hc, hs]
      ring
  have hinj : Function.Injective (fun d : ℕ => 4 * d) := fun a b hab => by
    simp only at hab
    omega
  rw [c1, c2, Finset.card_image_of_injective _ hinj]
  have hs := Finset.card_filter_add_card_filter_not (s := m.divisors.filter (fun d => d ≤ k))
    (fun d => 4 * d ≤ k)
  rw [Finset.filter_filter, Finset.filter_filter] at hs
  have e1 : m.divisors.filter (fun d => d ≤ k ∧ 4 * d ≤ k) = m.divisors.filter (fun d => 4 * d ≤ k) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e2 : m.divisors.filter (fun d => d ≤ k ∧ ¬ 4 * d ≤ k) =
      m.divisors.filter (fun d => d ≤ k ∧ k < 4 * d) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => ⟨h.1, by omega⟩
    · exact fun h => ⟨h.1, by omega⟩
  rw [e1, e2] at hs
  have hs' : ((m.divisors.filter (fun d => d ≤ k)).card : ℤ) =
      ((m.divisors.filter (fun d => 4 * d ≤ k)).card : ℤ) +
        ((m.divisors.filter (fun d => d ≤ k ∧ k < 4 * d)).card : ℤ) := by
    exact_mod_cast hs.symm
  linarith

theorem OMA.a338488_ptrue (P R : List ℤ) (hP : ∀ x ∈ P, 0 < x) :
    countPosRunsAux true (P ++ R) = countPosRunsAux true R := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    have hx : 0 < x := hP x List.mem_cons_self
    show (if 0 < x then (if true then 0 else 1) + countPosRunsAux true (P ++ R)
      else countPosRunsAux false (P ++ R)) = _
    rw [if_pos hx, ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))]
    simp

theorem OMA.a338488_pos (P R : List ℤ) (hP : ∀ x ∈ P, 0 < x) (hne : P ≠ []) (b : Bool) :
    countPosRunsAux b (P ++ R) = (if b then 0 else 1) + countPosRunsAux true R := by
  cases P with
  | nil => exact absurd rfl hne
  | cons x P =>
    have hx : 0 < x := hP x List.mem_cons_self
    show (if 0 < x then (if b then 0 else 1) + countPosRunsAux true (P ++ R)
      else countPosRunsAux false (P ++ R)) = _
    rw [if_pos hx, OMA.a338488_ptrue P R (fun y hy => hP y (List.mem_cons_of_mem _ hy))]

theorem OMA.a338488_zfalse (Z R : List ℤ) (hZ : ∀ x ∈ Z, ¬ 0 < x) :
    countPosRunsAux false (Z ++ R) = countPosRunsAux false R := by
  induction Z with
  | nil => rfl
  | cons x Z ih =>
    have hx : ¬ 0 < x := hZ x List.mem_cons_self
    show (if 0 < x then (if false then 0 else 1) + countPosRunsAux true (Z ++ R)
      else countPosRunsAux false (Z ++ R)) = _
    rw [if_neg hx, ih (fun y hy => hZ y (List.mem_cons_of_mem _ hy))]

theorem OMA.a338488_zero (Z R : List ℤ) (hZ : ∀ x ∈ Z, ¬ 0 < x) (hne : Z ≠ []) (b : Bool) :
    countPosRunsAux b (Z ++ R) = countPosRunsAux false R := by
  cases Z with
  | nil => exact absurd rfl hne
  | cons x Z =>
    have hx : ¬ 0 < x := hZ x List.mem_cons_self
    show (if 0 < x then (if b then 0 else 1) + countPosRunsAux true (Z ++ R)
      else countPosRunsAux false (Z ++ R)) = _
    rw [if_neg hx, OMA.a338488_zfalse Z R (fun y hy => hZ y (List.mem_cons_of_mem _ hy))]

theorem OMA.a338488_v0 (A R : List ℤ) (hA : ∀ x ∈ A, x ≠ 2) :
    countValRunsAux 2 false (A ++ R) = countValRunsAux 2 false R := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    have hx : x ≠ 2 := hA x List.mem_cons_self
    show (if x = 2 then (if false then 0 else 1) + countValRunsAux 2 true (A ++ R)
      else countValRunsAux 2 false (A ++ R)) = _
    rw [if_neg hx, ih (fun y hy => hA y (List.mem_cons_of_mem _ hy))]

theorem OMA.a338488_v00 (B : List ℤ) (hB : ∀ x ∈ B, x ≠ 2) (b : Bool) :
    countValRunsAux 2 b B = 0 := by
  cases B with
  | nil => rfl
  | cons x B =>
    have hx : x ≠ 2 := hB x List.mem_cons_self
    show (if x = 2 then (if b then 0 else 1) + countValRunsAux 2 true B
      else countValRunsAux 2 false B) = _
    rw [if_neg hx]
    have := OMA.a338488_v0 B [] (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    rw [List.append_nil] at this
    rw [this]
    rfl

theorem OMA.a338488_v2true (T R : List ℤ) (hT : ∀ x ∈ T, x = 2) :
    countValRunsAux 2 true (T ++ R) = countValRunsAux 2 true R := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    have hx : x = 2 := hT x List.mem_cons_self
    show (if x = 2 then (if true then 0 else 1) + countValRunsAux 2 true (T ++ R)
      else countValRunsAux 2 false (T ++ R)) = _
    rw [if_pos hx, ih (fun y hy => hT y (List.mem_cons_of_mem _ hy))]
    simp

/-- A block of 2's between two blocks without 2's is exactly one run. -/
theorem OMA.a338488_v (A T B : List ℤ) (hA : ∀ x ∈ A, x ≠ 2) (hT : ∀ x ∈ T, x = 2) (hne : T ≠ [])
    (hB : ∀ x ∈ B, x ≠ 2) : countValRunsAux 2 false (A ++ (T ++ B)) = 1 := by
  rw [OMA.a338488_v0 A _ hA]
  cases T with
  | nil => exact absurd rfl hne
  | cons x T =>
    have hx : x = 2 := hT x List.mem_cons_self
    show (if x = 2 then (if false then 0 else 1) + countValRunsAux 2 true (T ++ B)
      else countValRunsAux 2 false (T ++ B)) = _
    rw [if_pos hx, OMA.a338488_v2true T B (fun y hy => hT y (List.mem_cons_of_mem _ hy)),
      OMA.a338488_v00 B hB true]
    simp

/-- The legs `a, a+1, ..., a+m-1` of the half list. -/
def OMA.a338488_H (n a m : ℕ) : List ℤ :=
  ((List.range' a m).map (fun j =>
    List.replicate (srsLegTail n j - srsLegTail n (j + 1)) (srsLegWidth n j))).flatten

theorem OMA.a338488_Happ (n a m m' : ℕ) :
    OMA.a338488_H n a (m + m') = OMA.a338488_H n a m ++ OMA.a338488_H n (a + m) m' := by
  unfold OMA.a338488_H
  rw [← List.range'_append_1, List.map_append, List.flatten_append]

theorem OMA.a338488_Hmem (n a m : ℕ) (x : ℤ) (hx : x ∈ OMA.a338488_H n a m) :
    ∃ j, a ≤ j ∧ j < a + m ∧ x = srsLegWidth n j := by
  unfold OMA.a338488_H at hx
  rw [List.mem_flatten] at hx
  obtain ⟨l, hl, hxl⟩ := hx
  rw [List.mem_map] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  rw [List.mem_range'_1] at hj
  exact ⟨j, hj.1, hj.2, List.eq_of_mem_replicate hxl⟩

theorem OMA.a338488_Hne (n a m : ℕ) (hm : 1 ≤ m)
    (hl : 1 ≤ srsLegTail n a - srsLegTail n (a + 1)) : OMA.a338488_H n a m ≠ [] := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, srsLegTail n a - srsLegTail n (a + 1) = c + 1 :=
    ⟨srsLegTail n a - srsLegTail n (a + 1) - 1, by omega⟩
  unfold OMA.a338488_H
  rw [List.range'_succ, List.map_cons, List.flatten_cons, hc, List.replicate_succ]
  simp

theorem OMA.a338488_Hhalf (n : ℕ) : srsWidthsHalf n = OMA.a338488_H n 1 (srsRowLen n) := by
  unfold srsWidthsHalf OMA.a338488_H
  rw [List.range'_eq_map_range, List.map_map]
  congr 2
  funext idx
  simp [Nat.add_comm]

theorem OMA.a338488_div (q K d : ℕ) (hq : q.Prime) :
    d ∣ q * 5 ^ K ↔ (∃ a, a ≤ K ∧ d = 5 ^ a) ∨ (∃ b, b ≤ K ∧ d = q * 5 ^ b) := by
  constructor
  · intro h
    obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).mp h
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hz
    rcases (Nat.dvd_prime hq).mp hy with rfl | rfl
    · left
      exact ⟨a, ha, by ring⟩
    · right
      exact ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Dvd.dvd.mul_left (pow_dvd_pow 5 ha) q
    · exact Nat.mul_dvd_mul_left q (pow_dvd_pow 5 hb)

theorem OMA.a338488_split (q K : ℕ) (hq : q.Prime) (hq5 : q ≠ 5) (P : ℕ → Prop) [DecidablePred P] :
    ((q * 5 ^ K).divisors.filter P).card =
      ((Finset.range (K + 1)).filter (fun a => P (5 ^ a))).card +
        ((Finset.range (K + 1)).filter (fun b => P (q * 5 ^ b))).card := by
  have hU : (q * 5 ^ K).divisors.filter P =
      ((Finset.range (K + 1)).filter (fun a => P (5 ^ a))).image (fun a => 5 ^ a) ∪
        ((Finset.range (K + 1)).filter (fun b => P (q * 5 ^ b))).image (fun b => q * 5 ^ b) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rw [OMA.a338488_div q K d hq]
    have hne : q * 5 ^ K ≠ 0 := Nat.mul_ne_zero hq.ne_zero (by positivity)
    constructor
    · rintro ⟨⟨(⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), _⟩, hP⟩
      · left
        exact ⟨a, ⟨by omega, hP⟩, rfl⟩
      · right
        exact ⟨b, ⟨by omega, hP⟩, rfl⟩
    · rintro (⟨a, ⟨ha, hP⟩, rfl⟩ | ⟨b, ⟨hb, hP⟩, rfl⟩)
      · exact ⟨⟨Or.inl ⟨a, by omega, rfl⟩, hne⟩, hP⟩
      · exact ⟨⟨Or.inr ⟨b, by omega, rfl⟩, hne⟩, hP⟩
  have hi1 : Function.Injective (fun a : ℕ => 5 ^ a) := Nat.pow_right_injective (by norm_num)
  have hi2 : Function.Injective (fun b : ℕ => q * 5 ^ b) := by
    intro b1 b2 h
    exact hi1 (Nat.eq_of_mul_eq_mul_left hq.pos h)
  have hD : Disjoint
      (((Finset.range (K + 1)).filter (fun a => P (5 ^ a))).image (fun a => 5 ^ a))
      (((Finset.range (K + 1)).filter (fun b => P (q * 5 ^ b))).image (fun b => q * 5 ^ b)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    have h5 : q ∣ 5 ^ a := ⟨5 ^ b, hb.symm⟩
    have h53 := Nat.Prime.dvd_of_dvd_pow hq h5
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h53)
  rw [hU, Finset.card_union_of_disjoint hD, Finset.card_image_of_injective _ hi1,
    Finset.card_image_of_injective _ hi2]

theorem OMA.a338488_odd5 (K : ℕ) : 5 ^ K % 2 = 1 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [pow_succ]
    omega

theorem OMA.a338488_r (q K : ℕ) (hlo : 5 ^ K < q) (hhi : q < 4 * 5 ^ K) :
    q ≤ srsRowLen (2 * (q * 5 ^ K)) ∧ srsRowLen (2 * (q * 5 ^ K)) < 4 * 5 ^ K := by
  have hN : 1 ≤ 5 ^ K := Nat.one_le_pow _ _ (by norm_num)
  constructor
  · apply (OMA.a338488_le _ _).mpr
    generalize 5 ^ K = N at *
    nlinarith [Nat.mul_le_mul_left q (show q + 1 ≤ 4 * N by omega)]
  · by_contra hc
    have := (OMA.a338488_le (2 * (q * 5 ^ K)) (4 * 5 ^ K)).mp (by omega)
    generalize 5 ^ K = N at *
    nlinarith [Nat.mul_le_mul_left (4 * N) (show q + 2 ≤ 4 * N + 1 by omega)]

theorem OMA.a338488_XY (q K j : ℕ) (hq : q.Prime) (hq5 : q ≠ 5) (hqodd : q % 2 = 1)
    (hj : j ≤ 2 * (q * 5 ^ K)) :
    srsLegWidth (2 * (q * 5 ^ K)) j =
      (((Finset.range (K + 1)).filter (fun a => 5 ^ a ≤ j ∧ j < 4 * 5 ^ a)).card : ℤ) +
        (((Finset.range (K + 1)).filter (fun b => q * 5 ^ b ≤ j ∧ j < 4 * (q * 5 ^ b))).card : ℤ) := by
  have hmodd : (q * 5 ^ K) % 2 = 1 := by
    rw [Nat.mul_mod, hqodd, OMA.a338488_odd5 K]
  rw [OMA.a338488_width _ _ hmodd hj, OMA.a338488_split q K hq hq5 (fun d => d ≤ j ∧ j < 4 * d)]
  push_cast
  rfl

theorem OMA.a338488_Y (q K j : ℕ) (hlo : 5 ^ K < q) (hjr : j < 4 * 5 ^ K) :
    ((Finset.range (K + 1)).filter (fun b => q * 5 ^ b ≤ j ∧ j < 4 * (q * 5 ^ b))).card =
      if q ≤ j then 1 else 0 := by
  by_cases h : q ≤ j
  · rw [if_pos h, Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, _⟩
      by_contra hb
      have h5 := Nat.pow_le_pow_right (by norm_num : 0 < 5) (show 1 ≤ b by omega)
      rw [pow_one] at h5
      have h6 : q * 5 ≤ q * 5 ^ b := Nat.mul_le_mul_left q h5
      omega
    · rintro rfl
      rw [pow_zero, mul_one]
      exact ⟨by omega, h, by omega⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    have h6 : q * 1 ≤ q * 5 ^ b := Nat.mul_le_mul_left q (Nat.one_le_pow _ _ (by norm_num))
    omega

theorem OMA.a338488_uniq (j a a' : ℕ) (h1 : 5 ^ a ≤ j) (h2 : j < 4 * 5 ^ a) (h3 : 5 ^ a' ≤ j)
    (h4 : j < 4 * 5 ^ a') : a = a' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 5) (show a + 1 ≤ a' from h)
    rw [pow_succ] at this
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 5) (show a' + 1 ≤ a from h)
    rw [pow_succ] at this
    omega

theorem OMA.a338488_X1 (K j a : ℕ) (ha : a ≤ K) (h1 : 5 ^ a ≤ j) (h2 : j < 4 * 5 ^ a) :
    ((Finset.range (K + 1)).filter (fun a => 5 ^ a ≤ j ∧ j < 4 * 5 ^ a)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h3, h4⟩
    exact OMA.a338488_uniq j b a h3 h4 h1 h2
  · rintro rfl
    exact ⟨by omega, h1, h2⟩

theorem OMA.a338488_X0 (K j t : ℕ) (h1 : 4 * 5 ^ t ≤ j) (h2 : j < 5 ^ (t + 1)) :
    ((Finset.range (K + 1)).filter (fun a => 5 ^ a ≤ j ∧ j < 4 * 5 ^ a)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hb
  rcases Nat.lt_or_ge t b with h | h
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 5) (show t + 1 ≤ b from h)
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 5) h
    omega

theorem OMA.a338488_Xle (K j : ℕ) :
    ((Finset.range (K + 1)).filter (fun a => 5 ^ a ≤ j ∧ j < 4 * 5 ^ a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha a' ha'
  simp only [Finset.mem_filter, Finset.mem_range] at ha ha'
  exact OMA.a338488_uniq j a a' ha.2.1 ha.2.2 ha'.2.1 ha'.2.2

/-- The leg widths of `n = 2 q 5^K`. -/
theorem OMA.a338488_W (q K j : ℕ) (hq : q.Prime) (hq5 : q ≠ 5) (hqodd : q % 2 = 1)
    (hlo : 5 ^ K < q) (hjr : j < 4 * 5 ^ K) :
    srsLegWidth (2 * (q * 5 ^ K)) j =
      (((Finset.range (K + 1)).filter (fun a => 5 ^ a ≤ j ∧ j < 4 * 5 ^ a)).card : ℤ) +
        (if q ≤ j then 1 else 0) := by
  have hN : 1 ≤ 5 ^ K := Nat.one_le_pow _ _ (by norm_num)
  have h2m : 4 * 5 ^ K ≤ 2 * (q * 5 ^ K) := by
    have := Nat.mul_le_mul_right (5 ^ K) (show 2 ≤ q by omega)
    omega
  rw [OMA.a338488_XY q K j hq hq5 hqodd (by omega), OMA.a338488_Y q K j hlo hjr]
  split_ifs <;> simp

theorem OMA.a338488_Vstep (n t : ℕ) :
    OMA.a338488_H n 1 (5 ^ (t + 1) - 1) = OMA.a338488_H n 1 (5 ^ t - 1) ++
      (OMA.a338488_H n (5 ^ t) (3 * 5 ^ t) ++ OMA.a338488_H n (4 * 5 ^ t) (5 ^ t)) := by
  have ht : 1 ≤ 5 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have e1 : 5 ^ (t + 1) - 1 = (5 ^ t - 1) + (3 * 5 ^ t + 5 ^ t) := by
    rw [pow_succ]
    omega
  rw [e1, OMA.a338488_Happ, OMA.a338488_Happ, show 1 + (5 ^ t - 1) = 5 ^ t from by omega,
    show 5 ^ t + 3 * 5 ^ t = 4 * 5 ^ t from by omega]

theorem OMA.a338488_main (q K : ℕ) (hq : q.Prime) (hq5 : q ≠ 5) (hqodd : q % 2 = 1)
    (hlo : 5 ^ K < q) (hhi : q < 4 * 5 ^ K) :
    (∀ w ∈ srsWidthsFull (2 * (q * 5 ^ K)), w ≤ 2) ∧
      srsLegWidth (2 * (q * 5 ^ K)) (srsRowLen (2 * (q * 5 ^ K))) = 2 ∧
      countValRunsAux 2 false (srsWidthsFull (2 * (q * 5 ^ K))) = 1 ∧
      srsNumParts (2 * (q * 5 ^ K)) = 2 * K + 1 := by
  obtain ⟨hr1, hr2⟩ := OMA.a338488_r q K hlo hhi
  have hN : 1 ≤ 5 ^ K := Nat.one_le_pow _ _ (by norm_num)
  have hW := fun j hj => OMA.a338488_W q K j hq hq5 hqodd hlo hj
  have hlen := OMA.a338488_len (2 * (q * 5 ^ K))
  -- values on the three kinds of legs
  have hpow : ∀ t, t + 1 ≤ K → 5 * 5 ^ t ≤ 5 ^ K := by
    intro t ht
    have := Nat.pow_le_pow_right (by norm_num : 0 < 5) ht
    rw [pow_succ] at this
    omega
  have hS : ∀ t, t + 1 ≤ K → ∀ x ∈ OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ t) (3 * 5 ^ t), x = 1 := by
    intro t ht x hx
    obtain ⟨j, h1, h2, rfl⟩ := OMA.a338488_Hmem _ _ _ _ hx
    have := hpow t ht
    rw [hW j (by omega), OMA.a338488_X1 K j t (by omega) h1 (by omega), if_neg (by omega)]
    norm_num
  have hZ : ∀ t, t + 1 ≤ K → ∀ x ∈ OMA.a338488_H (2 * (q * 5 ^ K)) (4 * 5 ^ t) (5 ^ t), x = 0 := by
    intro t ht x hx
    obtain ⟨j, h1, h2, rfl⟩ := OMA.a338488_Hmem _ _ _ _ hx
    have := hpow t ht
    rw [hW j (by omega), OMA.a338488_X0 K j t h1 (by rw [pow_succ]; omega), if_neg (by omega)]
    norm_num
  have hSne : ∀ t, t + 1 ≤ K → OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ t) (3 * 5 ^ t) ≠ [] := by
    intro t ht
    have := hpow t ht
    have ht1 : 1 ≤ 5 ^ t := Nat.one_le_pow _ _ (by norm_num)
    exact OMA.a338488_Hne _ _ _ (by omega) (hlen _ ht1 (by omega))
  have hZne : ∀ t, t + 1 ≤ K → OMA.a338488_H (2 * (q * 5 ^ K)) (4 * 5 ^ t) (5 ^ t) ≠ [] := by
    intro t ht
    have := hpow t ht
    have ht1 : 1 ≤ 5 ^ t := Nat.one_le_pow _ _ (by norm_num)
    exact OMA.a338488_Hne _ _ _ ht1 (hlen _ (by omega) (by omega))
  have hI1 : ∀ t, t ≤ K → ∀ R, countPosRunsAux false
      (OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ t - 1) ++ R) = t + countPosRunsAux false R := by
    intro t
    induction t with
    | zero =>
      intro _ R
      show countPosRunsAux false ([] ++ R) = 0 + countPosRunsAux false R
      simp
    | succ t ih =>
      intro ht R
      rw [OMA.a338488_Vstep, List.append_assoc, ih (by omega), List.append_assoc,
        OMA.a338488_pos _ _ (fun x hx => by rw [hS t ht x hx]; norm_num) (hSne t ht),
        OMA.a338488_zero _ _ (fun x hx => by rw [hZ t ht x hx]; norm_num) (hZne t ht)]
      simp
      omega
  have hI2 : ∀ t, t ≤ K → ∀ R, countPosRunsAux true
      ((OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ t - 1)).reverse ++ R) = t + countPosRunsAux true R := by
    intro t
    induction t with
    | zero =>
      intro _ R
      show countPosRunsAux true ([] ++ R) = 0 + countPosRunsAux true R
      simp
    | succ t ih =>
      intro ht R
      rw [OMA.a338488_Vstep, List.reverse_append, List.reverse_append, List.append_assoc,
        List.append_assoc,
        OMA.a338488_zero _ _ (fun x hx => by rw [hZ t ht x (List.mem_reverse.mp hx)]; norm_num)
          (by rw [Ne, List.reverse_eq_nil_iff]; exact hZne t ht),
        OMA.a338488_pos _ _ (fun x hx => by rw [hS t ht x (List.mem_reverse.mp hx)]; norm_num)
          (by rw [Ne, List.reverse_eq_nil_iff]; exact hSne t ht),
        ih (by omega)]
      simp
      omega
  have hV1 : ∀ x ∈ OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ K - 1), x ≤ 1 := by
    intro x hx
    obtain ⟨j, h1, h2, rfl⟩ := OMA.a338488_Hmem _ _ _ _ hx
    rw [hW j (by omega), if_neg (by omega)]
    have := OMA.a338488_Xle K j
    have h3 : (((Finset.range (K + 1)).filter (fun a => 5 ^ a ≤ j ∧ j < 4 * 5 ^ a)).card : ℤ) ≤ 1 := by
      exact_mod_cast this
    omega
  have hC1 : ∀ x ∈ OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ K) (q - 5 ^ K), x = 1 := by
    intro x hx
    obtain ⟨j, h1, h2, rfl⟩ := OMA.a338488_Hmem _ _ _ _ hx
    rw [hW j (by omega), OMA.a338488_X1 K j K le_rfl h1 (by omega), if_neg (by omega)]
    norm_num
  have hC2 : ∀ x ∈ OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q), x = 2 := by
    intro x hx
    obtain ⟨j, h1, h2, rfl⟩ := OMA.a338488_Hmem _ _ _ _ hx
    rw [hW j (by omega), OMA.a338488_X1 K j K le_rfl (by omega) (by omega), if_pos h1]
    norm_num
  have hC2ne : OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q) ≠ [] :=
    OMA.a338488_Hne _ _ _ (by omega) (hlen _ (by omega) hr1)
  -- decomposition of the half list
  have hH : srsWidthsHalf (2 * (q * 5 ^ K)) = OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ K - 1) ++
      (OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ K) (q - 5 ^ K) ++
        OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q)) := by
    rw [OMA.a338488_Hhalf,
      show srsRowLen (2 * (q * 5 ^ K)) =
        (5 ^ K - 1) + ((q - 5 ^ K) + (srsRowLen (2 * (q * 5 ^ K)) + 1 - q)) from by omega,
      OMA.a338488_Happ, OMA.a338488_Happ, show 1 + (5 ^ K - 1) = 5 ^ K from by omega,
      show 5 ^ K + (q - 5 ^ K) = q from by omega]
    congr 3
    omega
  have hfull : srsWidthsFull (2 * (q * 5 ^ K)) =
      OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ K - 1) ++
        (OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ K) (q - 5 ^ K) ++
          (OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q) ++
            ((OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q)).reverse.tail ++
              ((OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ K) (q - 5 ^ K)).reverse ++
                (OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ K - 1)).reverse)))) := by
    show srsWidthsHalf (2 * (q * 5 ^ K)) ++ (srsWidthsHalf (2 * (q * 5 ^ K))).reverse.tail = _
    have e : (OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ K - 1) ++
        (OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ K) (q - 5 ^ K) ++
          OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q))).reverse =
        (OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q)).reverse ++
          ((OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ K) (q - 5 ^ K)).reverse ++
            (OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ K - 1)).reverse) := by
      simp only [List.reverse_append, List.append_assoc]
    have hne : (OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q)).reverse ≠ [] := by
      rw [Ne, List.reverse_eq_nil_iff]
      exact hC2ne
    rw [hH, e, List.tail_append_of_ne_nil hne]
    simp only [List.append_assoc]
  have hWr : srsLegWidth (2 * (q * 5 ^ K)) (srsRowLen (2 * (q * 5 ^ K))) = 2 := by
    rw [hW _ hr2, OMA.a338488_X1 K _ K le_rfl (by omega) hr2, if_pos hr1]
    norm_num
  have hI1K := hI1 K le_rfl
  have hI2K := hI2 K le_rfl
  generalize OMA.a338488_H (2 * (q * 5 ^ K)) 1 (5 ^ K - 1) = V at hfull hV1 hI1K hI2K
  generalize OMA.a338488_H (2 * (q * 5 ^ K)) (5 ^ K) (q - 5 ^ K) = C1 at hfull hC1
  generalize OMA.a338488_H (2 * (q * 5 ^ K)) q (srsRowLen (2 * (q * 5 ^ K)) + 1 - q) = C2
    at hfull hC2 hC2ne
  have hC2t : ∀ x ∈ C2.reverse.tail, x = 2 := fun x hx =>
    hC2 x (List.mem_reverse.mp (List.mem_of_mem_tail hx))
  refine ⟨?_, hWr, ?_, ?_⟩
  · intro w hw
    rw [hfull] at hw
    simp only [List.mem_append, List.mem_reverse] at hw
    rcases hw with h | h | h | h | h | h
    · have := hV1 w h
      omega
    · rw [hC1 w h]
      norm_num
    · rw [hC2 w h]
    · rw [hC2t w h]
    · rw [hC1 w h]
      norm_num
    · have := hV1 w h
      omega
  · rw [hfull]
    have e : V ++ (C1 ++ (C2 ++ (C2.reverse.tail ++ (C1.reverse ++ V.reverse)))) =
        (V ++ C1) ++ ((C2 ++ C2.reverse.tail) ++ (C1.reverse ++ V.reverse)) := by
      simp only [List.append_assoc]
    rw [e]
    apply OMA.a338488_v
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · have := hV1 x h
        omega
      · rw [hC1 x h]
        norm_num
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hC2 x h
      · exact hC2t x h
    · intro h
      exact hC2ne (List.append_eq_nil_iff.mp h).1
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [hC1 x (List.mem_reverse.mp h)]
        norm_num
      · have := hV1 x (List.mem_reverse.mp h)
        omega
  · unfold srsNumParts
    rw [hfull, hI1K]
    have e : C1 ++ (C2 ++ (C2.reverse.tail ++ (C1.reverse ++ V.reverse))) =
        (C1 ++ (C2 ++ (C2.reverse.tail ++ C1.reverse))) ++ (V.reverse ++ []) := by
      simp only [List.append_assoc, List.append_nil]
    rw [e, OMA.a338488_pos _ _ _ _ false, hI2K]
    · show K + ((if false then 0 else 1) + (K + 0)) = 2 * K + 1
      simp
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_reverse] at hx
      rcases hx with h | h | h | h
      · rw [hC1 x h]
        norm_num
      · rw [hC2 x h]
        norm_num
      · rw [hC2t x h]
        norm_num
      · rw [hC1 x h]
        norm_num
    · intro h
      exact hC2ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).1

theorem OMA.solution : type_of% @OMA.S_oeis_a338488.main := by
  intro k hk
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hqex : ∃ q : ℕ, q.Prime ∧ q ≠ 5 ∧ q % 2 = 1 ∧ 5 ^ K < q ∧ q < 4 * 5 ^ K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact ⟨3, Nat.prime_three, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (5 ^ K) (by positivity)
      have h5 : 5 ^ 1 ≤ 5 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      rw [pow_one] at h5
      refine ⟨q, hq, by omega, ?_, h1, by omega⟩
      rcases hq.eq_two_or_odd with h | h <;> omega
  obtain ⟨q, hq, hq5, hqodd, hlo, hhi⟩ := hqex
  obtain ⟨h1, h2, h3, h4⟩ := OMA.a338488_main q K hq hq5 hqodd hlo hhi
  refine ⟨2 * (q * 5 ^ K), even_two_mul _, ⟨?_, h1, h2, h3⟩, ?_⟩
  · have := hq.pos
    have hN : 1 ≤ 5 ^ K := Nat.one_le_pow _ _ (by norm_num)
    have := Nat.mul_pos hq.pos hN
    omega
  · rw [h4]
    omega
