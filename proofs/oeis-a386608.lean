import OMAStatements.S_oeis_a386608
import Mathlib

open OMA.S_oeis_a386608

theorem OMA.a386608_row (j : ℕ) :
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

theorem OMA.a386608_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a386608_row j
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
theorem OMA.a386608_tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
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

theorem OMA.a386608_anti (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (OMA.a386608_tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (OMA.a386608_tail n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.a386608_anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (OMA.a386608_anti n m (by omega)) ih

theorem OMA.a386608_eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

theorem OMA.a386608_T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `acc`, have already been read). -/
theorem OMA.a386608_S (B : ℕ) : ∀ (L : List ℤ) (acc : ℤ) (c : ℕ),
    (c : ℤ) ≤ acc → (c = 0 → acc = 0) →
    (c ≠ 0 → ∀ u, u + c < B → 0 < L.getD u 0) →
    (∀ t, 0 < L.getD t 0 → (t = 0 → c = 0) → (1 ≤ t → ¬ 0 < L.getD (t - 1) 0) →
      ∀ u, t ≤ u → u < t + B → 0 < L.getD u 0) →
    ∀ p ∈ posRunSumsAux acc L, (B : ℤ) ≤ p := by
  intro L
  induction L with
  | nil =>
    intro acc c h1 h0 h2 h3 p hp
    simp only [posRunSumsAux] at hp
    split_ifs at hp with hacc
    · rw [List.mem_singleton] at hp
      subst hp
      have hc : c ≠ 0 := fun h => by
        have := h0 h
        omega
      by_contra hlt
      have := h2 hc 0 (by omega)
      simp at this
    · simp at hp
  | cons x L ih =>
    intro acc c h1 h0 h2 h3 p hp
    by_cases hx : 0 < x
    · have e : posRunSumsAux acc (x :: L) = posRunSumsAux (acc + x) L := by
        simp only [posRunSumsAux]
        rw [if_pos hx]
      rw [e] at hp
      refine ih (acc + x) (c + 1) ?_ ?_ ?_ ?_ p hp
      · push_cast
        omega
      · intro h
        omega
      · intro _ u hu
        by_cases hc : c = 0
        · have := h3 0 (by rw [List.getD_cons_zero]; exact hx) (fun _ => hc) (fun h => by omega)
            (u + 1) (by omega) (by omega)
          rwa [List.getD_cons_succ] at this
        · have := h2 hc (u + 1) (by omega)
          rwa [List.getD_cons_succ] at this
      · intro t ht hc0 hprev u hu1 hu2
        have ht1 : 1 ≤ t := by
          by_contra h
          have := hc0 (by omega)
          omega
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have := h3 (t' + 1 + 1) (by rw [List.getD_cons_succ]; exact ht) (fun h => by omega)
          (fun _ => by
            rw [show t' + 1 + 1 - 1 = t' + 1 from by omega, List.getD_cons_succ]
            have := hprev ht1
            rwa [show t' + 1 - 1 = t' from by omega] at this)
          (u + 1) (by omega) (by omega)
        rwa [List.getD_cons_succ] at this
    · have e : posRunSumsAux acc (x :: L) = (if 0 < acc then [acc] else []) ++ posRunSumsAux 0 L := by
        simp only [posRunSumsAux]
        rw [if_neg hx]
      rw [e, List.mem_append] at hp
      rcases hp with hp | hp
      · split_ifs at hp with hacc
        · rw [List.mem_singleton] at hp
          subst hp
          have hc : c ≠ 0 := fun h => by
            have := h0 h
            omega
          by_contra hlt
          have := h2 hc 0 (by omega)
          rw [List.getD_cons_zero] at this
          exact hx this
        · simp at hp
      · refine ih 0 0 (by simp) (fun _ => rfl) (fun h => absurd rfl h) ?_ p hp
        intro t ht _ hprev u hu1 hu2
        have := h3 (t + 1) (by rw [List.getD_cons_succ]; exact ht) (fun h => by omega)
          (fun _ => by
            rw [show t + 1 - 1 = t from by omega]
            rcases Nat.eq_zero_or_pos t with h0' | h0'
            · subst h0'
              rw [List.getD_cons_zero]
              exact hx
            · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
              rw [List.getD_cons_succ]
              have := hprev (by omega)
              rwa [show t' + 1 - 1 = t' from by omega] at this)
          (u + 1) (by omega) (by omega)
        rwa [List.getD_cons_succ] at this

/-- A block of `ℓ` ones at the front, followed by a non-positive entry, closes a part. -/
theorem OMA.a386608_Ma : ∀ (ℓ : ℕ) (L : List ℤ) (acc : ℤ), 0 ≤ acc → 0 < acc + ℓ →
    (∀ u, u < ℓ → L.getD u 0 = 1) → ¬ 0 < L.getD ℓ 0 → (acc + ℓ) ∈ posRunSumsAux acc L := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro L acc h0 hpos _ hz
    have hacc : 0 < acc := by simpa using hpos
    cases L with
    | nil =>
      simp only [posRunSumsAux]
      rw [if_pos hacc]
      simp
    | cons x L =>
      rw [List.getD_cons_zero] at hz
      simp only [posRunSumsAux]
      rw [if_neg hz, if_pos hacc]
      simp
  | succ ℓ ih =>
    intro L acc h0 hpos h1 hz
    cases L with
    | nil =>
      have := h1 0 (by omega)
      simp at this
    | cons x L =>
      have hx : x = 1 := by
        have := h1 0 (by omega)
        rwa [List.getD_cons_zero] at this
      subst hx
      simp only [posRunSumsAux]
      rw [if_pos (by norm_num)]
      have := ih L (acc + 1) (by omega) (by push_cast at hpos ⊢; omega)
        (fun u hu => by
          have := h1 (u + 1) (by omega)
          rwa [List.getD_cons_succ] at this)
        (by rwa [List.getD_cons_succ] at hz)
      rw [show acc + ((ℓ + 1 : ℕ) : ℤ) = acc + 1 + (ℓ : ℤ) from by push_cast; ring]
      exact this

/-- Parts after a non-positive entry do not depend on what came before. -/
theorem OMA.a386608_Mb : ∀ (t : ℕ) (L : List ℤ) (acc : ℤ), ¬ 0 < L.getD t 0 →
    ∀ q, q ∈ posRunSumsAux 0 (L.drop (t + 1)) → q ∈ posRunSumsAux acc L := by
  intro t
  induction t with
  | zero =>
    intro L acc hz q hq
    cases L with
    | nil => simp [posRunSumsAux] at hq
    | cons x L =>
      rw [List.getD_cons_zero] at hz
      simp only [posRunSumsAux]
      rw [if_neg hz, List.mem_append]
      right
      simpa using hq
  | succ t ih =>
    intro L acc hz q hq
    cases L with
    | nil => simp [posRunSumsAux] at hq
    | cons x L =>
      rw [List.getD_cons_succ] at hz
      have hq' : q ∈ posRunSumsAux 0 (L.drop (t + 1)) := by simpa using hq
      simp only [posRunSumsAux]
      by_cases hx : 0 < x
      · rw [if_pos hx]
        exact ih L _ hz q hq'
      · rw [if_neg hx, List.mem_append]
        right
        exact ih L _ hz q hq'

theorem OMA.a386608_flen (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem OMA.a386608_fget (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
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
    have hlen := OMA.a386608_flen f g r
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
theorem OMA.a386608_width (s m j : ℕ) (hm : m % 2 = 1) (hj : j ≤ 2 ^ s * m) :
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

theorem OMA.a386608_T1 (n : ℕ) : srsLegTail n 1 = n := by
  apply OMA.a386608_eq
  intro q hq
  rw [OMA.a386608_tail _ _ _ le_rfl hq]
  omega

/-- The tail at a divisor `d` of the odd part. -/
theorem OMA.a386608_Td (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply OMA.a386608_eq
  intro q hq
  rw [OMA.a386608_tail _ _ _ hd hq, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at `2^(s+1) d`. -/
theorem OMA.a386608_TMd (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd
  apply OMA.a386608_eq
  intro q hq
  rw [OMA.a386608_tail _ _ _ hpos hq, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem OMA.a386608_cum (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (srsLegTail n (u + 1) - srsLegTail n (u + 1 + 1)) + srsLegTail n (i + 1) =
      srsLegTail n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := OMA.a386608_anti n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the width of the leg containing it. -/
theorem OMA.a386608_Hget (n t : ℕ) (ht : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ srsLegTail n (j + 1) < n - t ∧ n - t ≤ srsLegTail n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have hrow := OMA.a386608_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a386608_T0 _ _ hrow.2
  have hex : ∃ j', srsLegTail n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := OMA.a386608_T1 n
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
  have c1 := OMA.a386608_cum n j
  have c2 := OMA.a386608_cum n (j + 1)
  exact OMA.a386608_fget (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem OMA.a386608_Hlen (n : ℕ) : (srsWidthsHalf n).length = n := by
  have hrow := OMA.a386608_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a386608_T0 _ _ hrow.2
  have c := OMA.a386608_cum n (srsRowLen n)
  have hT1 := OMA.a386608_T1 n
  have := OMA.a386608_flen (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((List.range (srsRowLen n)).map fun idx => List.replicate
    (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def OMA.a386608_w (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ srsLegTail (2 ^ s * m) d)).card

theorem OMA.a386608_Hval (s m t : ℕ) (hm : m % 2 = 1) (ht : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (OMA.a386608_w s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, h1, h2, hv⟩ := OMA.a386608_Hget (2 ^ s * m) t ht
  have hjn : j ≤ 2 ^ s * m := by
    have h := (OMA.a386608_le (2 ^ s * m) j).mp hjr
    by_contra hc
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, OMA.a386608_width s m j hm hjn]
  unfold OMA.a386608_w
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ srsLegTail (2 ^ s * m) d) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd1
    constructor
    · rintro ⟨a1, a2⟩
      have b1 := OMA.a386608_anti' (2 ^ s * m) d hd1 j a1
      have b2 := OMA.a386608_anti' (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, a2⟩
      constructor
      · by_contra hc
        have := OMA.a386608_anti' (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra hc
        have := OMA.a386608_anti' (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem OMA.a386608_tget (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem OMA.a386608_wle (s m x : ℕ) (h : 0 < OMA.a386608_w s m x) : x ≤ 2 ^ s * m := by
  unfold OMA.a386608_w at h
  rw [Finset.card_pos] at h
  obtain ⟨d, hd⟩ := h
  rw [Finset.mem_filter] at hd
  have := OMA.a386608_anti' (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors hd.1)
  rw [OMA.a386608_T1] at this
  omega

/-- Every entry of the full list, in terms of its distance from the centre. -/
theorem OMA.a386608_Fval (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (OMA.a386608_w s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have hlen := OMA.a386608_Hlen (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht, List.getD_append _ _ _ _ (by rw [hlen]; exact ht)]
    exact OMA.a386608_Hval s m t hm ht
  · rw [if_neg ht, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, OMA.a386608_tget]
    by_cases h2 : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [List.getD_reverse _ (by rw [hlen]; exact h2), hlen,
        OMA.a386608_Hval s m _ hm (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, hlen]; omega)]
      have hz : OMA.a386608_w s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := OMA.a386608_wle s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hz]
      rfl

theorem OMA.a386608_act (s m x : ℕ) :
    0 < ((OMA.a386608_w s m x : ℕ) : ℤ) ↔ ∃ d, (d ∣ m ∧ m ≠ 0) ∧
      srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * m) d := by
  unfold OMA.a386608_w
  rw [Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨d, hd⟩
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, by rw [Finset.mem_filter, Nat.mem_divisors]; exact hd⟩

theorem OMA.a386608_n1 (P' c d l : ℕ) (hd : d % 2 = 1) (hc : c % 2 = 1)
    (h1 : 1 ≤ (c + 1 - 2 * (P' + 1) * d) / 2)
    (hl : (2 * (P' + 1) * c + 1 - d) / 2 - (c + 1 - 2 * (P' + 1) * d) / 2 = l) :
    (P' + 1) * (d * c) ≤ l * l := by
  have eA : 2 * (P' + 1) * c = 2 * (P' * c) + 2 * c := by ring
  have eD : 2 * (P' + 1) * d = 2 * (P' * d) + 2 * d := by ring
  rw [eA, eD] at hl
  rw [eD] at h1
  have key : 2 * l = 2 * (P' * c) + 2 * (P' * d) + c + d := by omega
  have h4 : 4 * (c * d) ≤ (c + d) * (c + d) := by
    rcases Nat.le_total c d with h | h
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  have key2 : 2 * l = (2 * P' + 1) * (c + d) := by
    rw [key]
    ring
  have h5 : 4 * (l * l) = (2 * P' + 1) * (2 * P' + 1) * ((c + d) * (c + d)) := by
    have : 4 * (l * l) = (2 * l) * (2 * l) := by ring
    rw [this, key2]
    ring
  have hP : P' + 1 ≤ (2 * P' + 1) * (2 * P' + 1) := by nlinarith
  have h6 : (P' + 1) * (4 * (c * d)) ≤ (2 * P' + 1) * (2 * P' + 1) * ((c + d) * (c + d)) :=
    Nat.mul_le_mul hP h4
  have h7 : 4 * ((P' + 1) * (d * c)) = (P' + 1) * (4 * (c * d)) := by ring
  omega

theorem OMA.a386608_n2 (P' c d l : ℕ) (hd : d % 2 = 1) (hc : c % 2 = 1) (hdc : d ≤ c)
    (h1 : 1 ≤ (2 * (P' + 1) * c + 1 - d) / 2)
    (hl : 2 * ((2 * (P' + 1) * c + 1 - d) / 2) - 1 = l) :
    (P' + 1) * (d * c) ≤ l * l := by
  have eA : 2 * (P' + 1) * c = 2 * (P' * c) + 2 * c := by ring
  rw [eA] at hl h1
  have key : l + d = 2 * (P' * c) + 2 * c := by omega
  have h3 : (2 * P' + 1) * c ≤ l := by
    have : (2 * P' + 1) * c = 2 * (P' * c) + c := by ring
    omega
  have h4 : ((2 * P' + 1) * c) * ((2 * P' + 1) * c) ≤ l * l := Nat.mul_le_mul h3 h3
  have hP : P' + 1 ≤ (2 * P' + 1) * (2 * P' + 1) := by nlinarith
  have a1 : (P' + 1) * (d * c) ≤ (P' + 1) * (c * c) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right c hdc)
  have a2 : (P' + 1) * (c * c) ≤ (2 * P' + 1) * (2 * P' + 1) * (c * c) :=
    Nat.mul_le_mul_right _ hP
  have a3 : (2 * P' + 1) * (2 * P' + 1) * (c * c) = ((2 * P' + 1) * c) * ((2 * P' + 1) * c) := by ring
  omega

theorem OMA.a386608_pow (s : ℕ) : ∃ P', 2 ^ s = P' + 1 ∧ 2 ^ (s + 1) = 2 * (P' + 1) := by
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨2 ^ s - 1, by omega, ?_⟩
  rw [pow_succ]
  omega

/-- A complete interval away from the centre is long enough. -/
theorem OMA.a386608_b1 (s d c : ℕ) (hd : d % 2 = 1) (hc : c % 2 = 1)
    (h1 : 1 ≤ srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d)) :
    2 ^ s * (d * c) ≤ (srsLegTail (2 ^ s * (d * c)) d - srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d)) *
      (srsLegTail (2 ^ s * (d * c)) d - srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d)) := by
  revert h1
  rw [OMA.a386608_Td s d c (by omega), OMA.a386608_TMd s d c (by omega)]
  obtain ⟨P', hP, hM⟩ := OMA.a386608_pow s
  rw [hM, hP]
  intro h1
  exact OMA.a386608_n1 P' c d _ hd hc h1 rfl

/-- The central interval is long enough when it starts at a divisor `d ≤ c`. -/
theorem OMA.a386608_b2 (s d c : ℕ) (hd : d % 2 = 1) (hc : c % 2 = 1) (hdc : d ≤ c)
    (h1 : 1 ≤ srsLegTail (2 ^ s * (d * c)) d) :
    2 ^ s * (d * c) ≤ (2 * srsLegTail (2 ^ s * (d * c)) d - 1) *
      (2 * srsLegTail (2 ^ s * (d * c)) d - 1) := by
  revert h1
  rw [OMA.a386608_Td s d c (by omega)]
  obtain ⟨P', hP, hM⟩ := OMA.a386608_pow s
  rw [hM, hP]
  intro h1
  exact OMA.a386608_n2 P' c d _ hd hc hdc h1 rfl

theorem OMA.a386608_par (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2] at h ⊢

/-- A run that starts on the left of the centre. -/
theorem OMA.a386608_coreL (s m B x : ℕ) (hm : m % 2 = 1) (hB : ∀ ℓ, 2 ^ s * m ≤ ℓ * ℓ → B ≤ ℓ)
    (hact : 0 < ((OMA.a386608_w s m x : ℕ) : ℤ))
    (hn : ¬ 0 < ((OMA.a386608_w s m (x + 1) : ℕ) : ℤ)) :
    ∃ y, (∀ x', y < x' → x' ≤ x → 0 < ((OMA.a386608_w s m x' : ℕ) : ℤ)) ∧
      (B ≤ x - y ∨ (y = 0 ∧ B ≤ 2 * x - 1)) := by
  rw [OMA.a386608_act] at hact
  obtain ⟨d, ⟨⟨c, rfl⟩, hm0⟩, h1, h2⟩ := hact
  obtain ⟨hd, hc⟩ := OMA.a386608_par d c hm
  have hx : x = srsLegTail (2 ^ s * (d * c)) d := by
    by_contra hne
    apply hn
    rw [OMA.a386608_act]
    exact ⟨d, ⟨⟨c, rfl⟩, hm0⟩, by omega, by omega⟩
  have hdc : d ≤ c := by
    by_contra hlt
    apply hn
    rw [OMA.a386608_act]
    have e1 := OMA.a386608_TMd s c d (by omega)
    have e2 := OMA.a386608_Td s c d (by omega)
    rw [mul_comm c d] at e1 e2
    have e3 := OMA.a386608_Td s d c (by omega)
    have hM2 : 2 ≤ 2 ^ (s + 1) := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ s + 1 by omega)
      omega
    have hD : 2 ^ (s + 1) * d = 2 ^ (s + 1) * c + 2 ^ (s + 1) * (d - c) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hD2 : 2 * 2 ≤ 2 ^ (s + 1) * (d - c) := Nat.mul_le_mul hM2 (by omega)
    refine ⟨c, ⟨⟨d, by ring⟩, hm0⟩, ?_, ?_⟩
    · rw [e1]
      omega
    · rw [e2]
      omega
  refine ⟨srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d), ?_, ?_⟩
  · intro x' a1 a2
    rw [OMA.a386608_act]
    exact ⟨d, ⟨⟨c, rfl⟩, hm0⟩, a1, by omega⟩
  · by_cases hy : 1 ≤ srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d)
    · left
      have := hB _ (OMA.a386608_b1 s d c hd hc hy)
      omega
    · right
      refine ⟨by omega, ?_⟩
      have := hB _ (OMA.a386608_b2 s d c hd hc hdc (by omega))
      omega

/-- A run that starts on the right of the centre. -/
theorem OMA.a386608_coreR (s m B x : ℕ) (hm : m % 2 = 1) (hB : ∀ ℓ, 2 ^ s * m ≤ ℓ * ℓ → B ≤ ℓ)
    (hx2 : 2 ≤ x) (hact : 0 < ((OMA.a386608_w s m x : ℕ) : ℤ))
    (hn : ¬ 0 < ((OMA.a386608_w s m (x - 1) : ℕ) : ℤ)) :
    ∀ x', x ≤ x' → x' < x + B → 0 < ((OMA.a386608_w s m x' : ℕ) : ℤ) := by
  rw [OMA.a386608_act] at hact
  obtain ⟨d, ⟨⟨c, rfl⟩, hm0⟩, h1, h2⟩ := hact
  obtain ⟨hd, hc⟩ := OMA.a386608_par d c hm
  have hy : x = srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) + 1 := by
    by_contra hne
    apply hn
    rw [OMA.a386608_act]
    exact ⟨d, ⟨⟨c, rfl⟩, hm0⟩, by omega, by omega⟩
  have := hB _ (OMA.a386608_b1 s d c hd hc (by omega))
  intro x' a1 a2
  rw [OMA.a386608_act]
  exact ⟨d, ⟨⟨c, rfl⟩, hm0⟩, by omega, by omega⟩

/-- Every positive run of the full list has at least `B` entries. -/
theorem OMA.a386608_key (s m B : ℕ) (hm : m % 2 = 1) (hB : ∀ ℓ, 2 ^ s * m ≤ ℓ * ℓ → B ≤ ℓ) (t : ℕ)
    (hpos : 0 < (srsWidthsFull (2 ^ s * m)).getD t 0)
    (hprev : 1 ≤ t → ¬ 0 < (srsWidthsFull (2 ^ s * m)).getD (t - 1) 0) (u : ℕ) (hu1 : t ≤ u)
    (hu2 : u < t + B) : 0 < (srsWidthsFull (2 ^ s * m)).getD u 0 := by
  have hn1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  rw [OMA.a386608_Fval s m _ hm] at hpos ⊢
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht] at hpos
    have hnext : ¬ 0 < ((OMA.a386608_w s m (2 ^ s * m - t + 1) : ℕ) : ℤ) := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        intro h
        have := OMA.a386608_wle s m _ (by exact_mod_cast h)
        omega
      · have := hprev h0
        rw [OMA.a386608_Fval s m _ hm, if_pos (by omega)] at this
        rwa [show 2 ^ s * m - (t - 1) = 2 ^ s * m - t + 1 from by omega] at this
    obtain ⟨y, hy1, hy2⟩ := OMA.a386608_coreL s m B _ hm hB hpos hnext
    by_cases hu : u < 2 ^ s * m
    · rw [if_pos hu]
      apply hy1 <;> omega
    · rw [if_neg hu]
      apply hy1 <;> omega
  · rw [if_neg ht] at hpos
    have hprev' : ¬ 0 < ((OMA.a386608_w s m (t + 2 - 2 ^ s * m - 1) : ℕ) : ℤ) := by
      have := hprev (by omega)
      rw [OMA.a386608_Fval s m _ hm] at this
      by_cases h : t - 1 < 2 ^ s * m
      · rw [if_pos h] at this
        rwa [show 2 ^ s * m - (t - 1) = t + 2 - 2 ^ s * m - 1 from by omega] at this
      · rw [if_neg h] at this
        rwa [show t - 1 + 2 - 2 ^ s * m = t + 2 - 2 ^ s * m - 1 from by omega] at this
    rw [if_neg (by omega)]
    exact OMA.a386608_coreR s m B _ hm hB (by omega) hpos hprev' _ (by omega) (by omega)

/-- Every part of `SRS(2^s m)` is at least `B` whenever `B² ≥ 2^s m` is the least such bound. -/
theorem OMA.a386608_parts (s m B : ℕ) (hm : m % 2 = 1) (hB : ∀ ℓ, 2 ^ s * m ≤ ℓ * ℓ → B ≤ ℓ) :
    ∀ p ∈ srsPartsList (2 ^ s * m), (B : ℤ) ≤ p := by
  unfold srsPartsList
  exact OMA.a386608_S B _ 0 0 (by simp) (fun _ => rfl) (fun h => absurd rfl h)
    (fun t ht _ hprev u hu1 hu2 => OMA.a386608_key s m B hm hB t ht hprev u hu1 hu2)

theorem OMA.a386608_one (n k : ℕ) (hk : 1 ≤ k) (h : isMinSRSPart k n) : k ≤ n ^ 2 := by
  obtain ⟨s, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have hm : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hex : ∃ B, 2 ^ s * m ≤ B * B := ⟨2 ^ s * m, Nat.le_mul_self _⟩
  have hB : ∀ ℓ, 2 ^ s * m ≤ ℓ * ℓ → Nat.find hex ≤ ℓ := fun ℓ hℓ => Nat.find_min' hex hℓ
  have hBB := Nat.find_spec hex
  have h1 := OMA.a386608_parts s m (Nat.find hex) hm hB (n : ℤ) h.1
  have h2 : Nat.find hex ≤ n := by exact_mod_cast h1
  calc 2 ^ s * m ≤ Nat.find hex * Nat.find hex := hBB
    _ ≤ n * n := Nat.mul_le_mul h2 h2
    _ = n ^ 2 := by ring

theorem OMA.a386608_dget (l : List ℤ) (n u : ℕ) : (l.drop n).getD u 0 = l.getD (n + u) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The divisors of `(p^a)^2` relative to `p^a`. -/
theorem OMA.a386608_cls (p a d : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hd : d ∣ (p ^ a) ^ 2) :
    d = p ^ a ∨ (∃ e, 3 ≤ e ∧ p ^ a = d * e) ∨ (∃ e c, 3 ≤ e ∧ p ^ a = c * e ∧ d = p ^ a * e) := by
  rw [← pow_mul] at hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hge : ∀ j : ℕ, j ≠ 0 → 3 ≤ p ^ j := fun j hj => le_trans hp3 (Nat.le_self_pow hj p)
  rcases Nat.lt_trichotomy i a with h | h | h
  · right
    left
    refine ⟨p ^ (a - i), hge _ (by omega), ?_⟩
    rw [← pow_add]
    congr 1
    omega
  · left
    rw [h]
  · right
    right
    refine ⟨p ^ (i - a), p ^ (a * 2 - i), hge _ (by omega), ?_, ?_⟩
    · rw [← pow_add]
      congr 1
      omega
    · rw [← pow_add]
      congr 1
      omega

/-- Near the centre of `SRS((p^a)^2)` only the divisor `p^a` is active. -/
theorem OMA.a386608_wc (p a x : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 1 ≤ a) (hx1 : 1 ≤ x)
    (hx2 : x ≤ (p ^ a + 1) / 2 + 1) :
    OMA.a386608_w 0 ((p ^ a) ^ 2) x = if x ≤ (p ^ a + 1) / 2 then 1 else 0 := by
  have hN3 : 3 ≤ p ^ a := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hT : ∀ d c : ℕ, 1 ≤ d → (p ^ a) ^ 2 = d * c →
      srsLegTail (2 ^ 0 * (p ^ a) ^ 2) d = (2 * c + 1 - d) / 2 ∧
        srsLegTail (2 ^ 0 * (p ^ a) ^ 2) (2 ^ (0 + 1) * d) = (c + 1 - 2 * d) / 2 := by
    intro d c hd h
    rw [h]
    constructor
    · rw [OMA.a386608_Td 0 d c hd]
      simp
    · rw [OMA.a386608_TMd 0 d c hd]
      simp
  have hne : (p ^ a) ^ 2 ≠ 0 := by positivity
  have key : ∀ d, d ∈ ((p ^ a) ^ 2).divisors →
      ((srsLegTail (2 ^ 0 * (p ^ a) ^ 2) (2 ^ (0 + 1) * d) < x ∧
        x ≤ srsLegTail (2 ^ 0 * (p ^ a) ^ 2) d) ↔ (d = p ^ a ∧ x ≤ (p ^ a + 1) / 2)) := by
    intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rcases OMA.a386608_cls p a d hp hp3 hdv with h | ⟨e, he, h⟩ | ⟨e, c, he, h, h'⟩
    · subst h
      obtain ⟨t1, t2⟩ := hT (p ^ a) (p ^ a) hd1 (sq (p ^ a))
      rw [t1, t2]
      constructor
      · rintro ⟨_, b2⟩
        exact ⟨rfl, by omega⟩
      · rintro ⟨_, b2⟩
        exact ⟨by omega, by omega⟩
    · have hsq : (p ^ a) ^ 2 = d * (p ^ a * e) := by
        calc (p ^ a) ^ 2 = p ^ a * p ^ a := sq _
          _ = d * e * p ^ a := by rw [← h]
          _ = d * (p ^ a * e) := by ring
      obtain ⟨t1, t2⟩ := hT d (p ^ a * e) hd1 hsq
      rw [t1, t2]
      have h3N : p ^ a * 3 ≤ p ^ a * e := Nat.mul_le_mul_left _ he
      have h3d : d * 3 ≤ d * e := Nat.mul_le_mul_left _ he
      constructor
      · rintro ⟨b1, _⟩
        exfalso
        omega
      · rintro ⟨b1, _⟩
        exfalso
        omega
    · have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0
          omega
        · exact h0
      have hsq : (p ^ a) ^ 2 = d * c := by
        calc (p ^ a) ^ 2 = p ^ a * p ^ a := sq _
          _ = p ^ a * (c * e) := by rw [← h]
          _ = p ^ a * e * c := by ring
          _ = d * c := by rw [h']
      obtain ⟨t1, t2⟩ := hT d c hd1 hsq
      rw [t1, t2]
      have h3N : p ^ a * 3 ≤ p ^ a * e := Nat.mul_le_mul_left _ he
      have h3c : c * 3 ≤ c * e := Nat.mul_le_mul_left _ he
      constructor
      · rintro ⟨_, b2⟩
        exfalso
        omega
      · rintro ⟨b1, _⟩
        exfalso
        omega
  unfold OMA.a386608_w
  rw [Finset.filter_congr key]
  by_cases hx : x ≤ (p ^ a + 1) / 2
  · rw [if_pos hx, Finset.card_eq_one]
    refine ⟨p ^ a, ?_⟩
    ext d
    rw [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
    constructor
    · exact fun h => h.2.1
    · rintro rfl
      exact ⟨⟨Dvd.intro_left (p ^ a) (sq (p ^ a)).symm, hne⟩, rfl, hx⟩
  · rw [if_neg hx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d _ h
    exact hx h.2

theorem OMA.a386608_two (p a : ℕ) (hp : p.Prime) (hodd : Odd p) (ha : 1 ≤ a) :
    isMinSRSPart ((p ^ a) ^ 2) (p ^ a) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hodd
    omega
  have hN3 : 3 ≤ p ^ a := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hNodd : (p ^ a) % 2 = 1 := Nat.odd_iff.mp hodd.pow
  have hm : ((p ^ a) ^ 2) % 2 = 1 := Nat.odd_iff.mp hodd.pow.pow
  have e : (p ^ a) ^ 2 = 2 ^ 0 * (p ^ a) ^ 2 := by simp
  have hkN : 3 * p ^ a ≤ 2 ^ 0 * (p ^ a) ^ 2 := by
    rw [← e, sq]
    exact Nat.mul_le_mul_right _ hN3
  rw [e]
  constructor
  · have hF := fun t => OMA.a386608_Fval 0 ((p ^ a) ^ 2) t hm
    have hw := fun x h1 h2 => OMA.a386608_wc p a x hp hp3 ha h1 h2
    show ((p ^ a : ℕ) : ℤ) ∈ posRunSumsAux 0 (srsWidthsFull (2 ^ 0 * (p ^ a) ^ 2))
    generalize 2 ^ 0 * (p ^ a) ^ 2 = k at hF hkN ⊢
    generalize srsWidthsFull k = F at hF ⊢
    have hprev : ¬ 0 < F.getD (k - (p ^ a + 1) / 2 - 1) 0 := by
      rw [hF, if_pos (by omega),
        show k - (k - (p ^ a + 1) / 2 - 1) = (p ^ a + 1) / 2 + 1 from by omega,
        hw _ (by omega) le_rfl, if_neg (by omega)]
      simp
    have hwin : ∀ u, u < p ^ a → (F.drop (k - (p ^ a + 1) / 2)).getD u 0 = 1 := by
      intro u hu
      rw [OMA.a386608_dget, hF]
      by_cases h : k - (p ^ a + 1) / 2 + u < k
      · rw [if_pos h, hw _ (by omega) (by omega), if_pos (by omega)]
        rfl
      · rw [if_neg h, hw _ (by omega) (by omega), if_pos (by omega)]
        rfl
    have hend : ¬ 0 < (F.drop (k - (p ^ a + 1) / 2)).getD (p ^ a) 0 := by
      rw [OMA.a386608_dget, hF, if_neg (by omega),
        show k - (p ^ a + 1) / 2 + p ^ a + 2 - k = (p ^ a + 1) / 2 + 1 from by omega,
        hw _ (by omega) le_rfl, if_neg (by omega)]
      simp
    have h1 := OMA.a386608_Ma (p ^ a) (F.drop (k - (p ^ a + 1) / 2)) 0 le_rfl
      (by
        have : (0 : ℤ) < ((p ^ a : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < p ^ a)
        simpa using this) hwin hend
    have h2 := OMA.a386608_Mb (k - (p ^ a + 1) / 2 - 1) F 0 hprev _
      (by rwa [show k - (p ^ a + 1) / 2 - 1 + 1 = k - (p ^ a + 1) / 2 from by omega])
    simpa using h2
  · have hB : ∀ ℓ, 2 ^ 0 * (p ^ a) ^ 2 ≤ ℓ * ℓ → p ^ a ≤ ℓ := by
      intro ℓ h
      rw [← e, sq] at h
      exact Nat.mul_self_le_mul_self_iff.mp h
    exact OMA.a386608_parts 0 ((p ^ a) ^ 2) (p ^ a) hm hB

theorem OMA.solution : type_of% @OMA.S_oeis_a386608.main :=
  ⟨fun n k _ hk h => OMA.a386608_one n k hk h, fun p a hp hodd ha => OMA.a386608_two p a hp hodd ha⟩
