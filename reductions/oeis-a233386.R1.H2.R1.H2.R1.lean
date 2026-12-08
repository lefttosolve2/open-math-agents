import OMAReductions.R_oeis_a233386_R1_H2_R1
-- Credits: Sunidhi Ashtekar, and i-qedaudit for the merged binary-parts,
-- totient-scaling, exponent-balancing and linear-range lemmas.
/-!
Adjustable four-part blocks still work after a common dilation by any positive
integer. Therefore a single divisor in an adjustable interval suffices. A
different lift uses a least prime factor in the already proved linear range.
-/

namespace OMA.R_oeis_a233386_R1_H2_R1_H2_R1

open OMA.R_oeis_a233386_R1_H2_R1 (binary_parts balanced_exponent index_parts phi_scaled_power phi_scale_ratio scaled_binary_list linear_range)

/-- Both four-term choices have the same sum and positive unequal entries.
Choosing the second increases the exponent of 2 in the totient product by `w`. -/
private theorem choice_block (w flag : ℕ) (hw : 0 < w) (hf : flag ≤ 1) :
    ∃ l : List ℕ, l.length = 4 ∧ l.sum = 4 + 2 ^ (w + 3) ∧
      (∀ v ∈ l, ∃ e : ℕ, v = 2 ^ (e + 1)) ∧ (∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧
      (l.map Nat.totient).prod = 2 ^ (2 * w + 2 + flag * w) := by
  have hp : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
  have h4 : (2 : ℕ) ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add]; ring
  have h8 : (2 : ℕ) ^ (w + 3) = 8 * 2 ^ w := by rw [pow_add]; ring
  have h2 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_add]; ring
  have h2p : 2 ≤ (2 : ℕ) ^ w := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ w))
  have ht2 : (2 : ℕ).totient = 1 := by decide
  have ht4 : (4 : ℕ).totient = 2 := by decide
  have hphi : (2 ^ (w + 2) : ℕ).totient = 2 ^ (w + 1) := by
    rw [show w + 2 = (w + 1) + 1 by omega]
    simp [Nat.totient_prime_pow_succ Nat.prime_two]
  have hphi' : (2 ^ (w + 1) : ℕ).totient = 2 ^ w := by
    simp [Nat.totient_prime_pow_succ Nat.prime_two]
  have hs : flag = 0 ∨ flag = 1 := by omega
  rcases hs with rfl | rfl
  · refine ⟨[2, 2, 2 ^ (w + 2), 2 ^ (w + 2)], rfl, ?_, ?_,
      ⟨2, by simp, 2 ^ (w + 2), by simp, by omega⟩, ?_⟩
    · simp only [List.sum_cons, List.sum_nil]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨w + 1, rfl⟩
      · exact ⟨w + 1, rfl⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ht2, hphi,
        one_mul, mul_one, ← pow_add, zero_mul, add_zero]
      congr 1
      omega
  · refine ⟨[4, 2 ^ (w + 1), 2 ^ (w + 1), 2 ^ (w + 2)], rfl, ?_, ?_,
      ⟨4, by simp, 2 ^ (w + 2), by simp, by omega⟩, ?_⟩
    · simp only [List.sum_cons, List.sum_nil]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl)
      · exact ⟨1, by decide⟩
      · exact ⟨w, rfl⟩
      · exact ⟨w, rfl⟩
      · exact ⟨w + 1, rfl⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ht4, hphi, hphi',
        mul_one, one_mul]
      calc
        (2 : ℕ) * (2 ^ w * (2 ^ w * 2 ^ (w + 1))) = 2 ^ (1 + (w + (w + (w + 1)))) := by
          simp only [pow_add, pow_one]
        _ = _ := by congr 1; omega

private theorem binary_choices (b cap : ℕ) (hb : 2 ^ b ≤ cap) :
    ∃ total base : ℕ, total ≤ b * (4 + 2 ^ (cap + 3)) ∧
      ∀ d < 2 ^ b, ∃ l : List ℕ, l.length = 4 * b ∧ l.sum = total ∧
        (∀ v ∈ l, ∃ e : ℕ, v = 2 ^ (e + 1)) ∧ (l.map Nat.totient).prod = 2 ^ (base + d) := by
  induction b with
  | zero =>
      refine ⟨0, 0, by simp, ?_⟩
      intro d hd
      have : d = 0 := by simpa using hd
      subst d
      exact ⟨[], by decide, by decide, by simp, by decide⟩
  | succ b ih =>
      have hwb : 0 < (2 : ℕ) ^ b := Nat.two_pow_pos b
      have hwcap : 2 ^ b ≤ cap := by rw [pow_succ] at hb; omega
      obtain ⟨s, e, hs, hrows⟩ := ih hwcap
      let w : ℕ := 2 ^ b
      refine ⟨s + (4 + 2 ^ (w + 3)), e + (2 * w + 2), ?_, ?_⟩
      · have harg : w + 3 ≤ cap + 3 := by dsimp [w]; omega
        have hcost : 4 + 2 ^ (w + 3) ≤ 4 + 2 ^ (cap + 3) :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) harg) _
        calc
          _ ≤ b * (4 + 2 ^ (cap + 3)) + (4 + 2 ^ (cap + 3)) := Nat.add_le_add hs hcost
          _ = _ := by rw [Nat.succ_mul]
      · intro d hd
        have hdw : d < 2 * w := by rw [pow_succ] at hd; dsimp [w]; omega
        let flag : ℕ := if d < w then 0 else 1
        have hf : flag ≤ 1 := by dsimp [flag]; split <;> omega
        have hsplit : d - flag * w < w ∧ d - flag * w + flag * w = d := by
          dsimp [flag]
          split <;> simp only [zero_mul, one_mul] <;> omega
        obtain ⟨left, hll, hls, hlp, hlphi⟩ := hrows (d - flag * w) hsplit.1
        obtain ⟨right, hrl, hrs, hrp, _, hrphi⟩ := choice_block w flag hwb hf
        refine ⟨left ++ right, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, hll, hrl]; omega
        · simp only [List.sum_append, hls, hrs]
        · intro a ha
          rcases List.mem_append.mp ha with h | h
          · exact hlp a h
          · exact hrp a h
        · simp only [List.map_append, List.prod_append, hlphi, hrphi, ← pow_add]
          congr 1
          omega

private theorem repeated_choice (w m q : ℕ) (hw : 0 < w) (hq : q ≤ m) :
    ∃ l : List ℕ, l.length = 4 * m ∧ l.sum = m * (4 + 2 ^ (w + 3)) ∧
      (∀ v ∈ l, ∃ e : ℕ, v = 2 ^ (e + 1)) ∧ (0 < m → ∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧
      (l.map Nat.totient).prod = 2 ^ (m * (2 * w + 2) + q * w) := by
  induction m generalizing q with
  | zero =>
      have : q = 0 := by omega
      subst q
      exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
      let flag : ℕ := if q = 0 then 0 else 1
      have hf : flag ≤ 1 := by dsimp [flag]; split <;> omega
      have hsplit : q - flag ≤ m ∧ q - flag + flag = q := by dsimp [flag]; split <;> omega
      obtain ⟨left, hll, hls, hlp, _, hlphi⟩ := ih (q - flag) hsplit.1
      obtain ⟨right, hrl, hrs, hrp, ⟨a, ha, b, hb, hab⟩, hrphi⟩ := choice_block w flag hw hf
      refine ⟨left ++ right, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, hll, hrl]; omega
      · simp only [List.sum_append, hls, hrs, Nat.succ_mul]
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact hlp v h
        · exact hrp v h
      · intro _
        exact ⟨a, List.mem_append_right _ ha, b, List.mem_append_right _ hb, hab⟩
      · simp only [List.map_append, List.prod_append, hlphi, hrphi, ← pow_add, Nat.succ_mul]
        congr 1
        have hmul : (q - flag) * w + flag * w = q * w := by rw [← Nat.add_mul, hsplit.2]
        omega

private theorem scale_even_parts (d : ℕ) (l : List ℕ)
    (heven : ∀ v ∈ l, ∃ e : ℕ, v = 2 ^ (e + 1)) :
    (l.map (fun v => (d * v).totient)).prod =
      (2 * d).totient ^ l.length * (l.map Nat.totient).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
      obtain ⟨e, rfl⟩ := heven v (by simp)
      have hp := ih (fun x hx => heven x (by simp [hx]))
      have hphi : (2 ^ (e + 1) : ℕ).totient = 2 ^ e := by
        simp [Nat.totient_prime_pow_succ Nat.prime_two]
      simp only [List.map_cons, List.prod_cons, List.length_cons, hp, hphi, phi_scaled_power]
      rw [pow_succ]
      ac_rfl

/-- Adjustment blocks continue to work when every part is scaled by any fixed positive amount. -/
private theorem adjustable_dilates (k n b m c : ℕ) (hc : 0 < c) (hm : 0 < m)
    (hslots : 4 * (b + m) < k) (hresidues : k ≤ (m + 1) * 2 ^ b)
    (hlower : k + (b + m) * (4 + 2 ^ (2 ^ b + 3)) ≤ n)
    (hupper : n < 2 ^ (k - 4 * (b + m))) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = c * n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, Nat.totient (x i) = t ^ k := by
  let w : ℕ := 2 ^ b
  let cost : ℕ := 4 + 2 ^ (w + 3)
  let slots := k - 4 * (b + m)
  obtain ⟨sum, base, hsum, hrows⟩ := binary_choices b w (by rfl)
  have hsum' : sum ≤ b * cost := hsum
  have hpaid : slots ≤ n - (sum + m * cost) := by
    have htotal : sum + m * cost ≤ (b + m) * cost := by
      rw [Nat.add_mul]
      omega
    change k + (b + m) * cost ≤ n at hlower
    dsimp only [slots]
    omega
  obtain ⟨tail, htl, hts, htp⟩ := binary_parts slots (n - (sum + m * cost)) hpaid
    (lt_of_le_of_lt (Nat.sub_le ..) hupper)
  obtain ⟨texp, htphi⟩ := scaled_binary_list c tail htp
  obtain ⟨rate, hrate⟩ := phi_scale_ratio c
  let exp := base + m * (2 * w + 2) + texp + rate * (4 * (b + m))
  obtain ⟨d, root, hdk, hzero⟩ := balanced_exponent exp k (by omega)
  have hw : 0 < w := Nat.two_pow_pos b
  have hquot : d / w ≤ m := by
    have hdl : d < (m + 1) * w := hdk.trans_le hresidues
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr hdl)
  obtain ⟨a, hal, has, hap, haphi⟩ := hrows (d % w) (Nat.mod_lt _ hw)
  obtain ⟨z, hzl, hzs, hzp, hne, hzphi⟩ := repeated_choice w m (d / w) hw hquot
  obtain ⟨i, hi, j, hj, hij⟩ := hne hm
  have hpa := scale_even_parts c a hap
  have hpz := scale_even_parts c z hzp
  let parts := (a ++ z) ++ tail
  let l := parts.map (c * ·)
  have hp : sum + m * cost ≤ n := by
    change k + (b + m) * cost ≤ n at hlower
    rw [Nat.add_mul] at hlower
    omega
  have len : parts.length = k := by
    simp only [parts, List.length_append, hal, hzl, htl, slots, ← Nat.mul_add]
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel hslots.le
  have hs : parts.sum = n := by
    simp only [parts, List.sum_append, has, hzs, hts]
    change sum + m * cost + (n - (sum + m * cost)) = n
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel hp
  have hfinite : ∀ v ∈ tail, 0 < v := by
    intro v hv
    obtain ⟨e, rfl⟩ := htp v hv
    exact Nat.two_pow_pos e
  have hd := Nat.mod_add_div d w
  have hd' : d % w + d / w * w = d := by rw [Nat.mul_comm (d / w) w]; exact hd
  have hk' : 4 * b + 4 * m + slots = k := by
    simpa only [parts, List.length_append, hal, hzl, htl] using len
  apply index_parts (t := c.totient * 2 ^ root) l (a := c * i) (b := c * j)
  · simp [l, len]
  · change (parts.map (fun x => c * x)).sum = c * n
    simpa [hs] using List.sum_map_mul_left parts id c
  · intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    apply Nat.mul_pos hc
    rcases List.mem_append.mp hr with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨e, rfl⟩ := hap r h
        exact Nat.two_pow_pos _
      · obtain ⟨e, rfl⟩ := hzp r h
        exact Nat.two_pow_pos _
    · exact hfinite r h
  · exact List.mem_map.mpr ⟨i, List.mem_append_left _ (List.mem_append_right _ hi), rfl⟩
  · exact List.mem_map.mpr ⟨j, List.mem_append_left _ (List.mem_append_right _ hj), rfl⟩
  · intro he
    exact hij (Nat.eq_of_mul_eq_mul_left hc he)
  · simp only [l, parts, List.map_map, Function.comp_def, List.map_append, List.prod_append,
      hpa, hpz, htphi, haphi, hzphi, hal, hzl, htl, hrate, mul_pow, ← pow_mul]
    let A := base + d % w
    let B := m * (2 * w + 2) + d / w * w
    calc
      ((c.totient ^ (4 * b) * 2 ^ (rate * (4 * b)) * 2 ^ A) *
        (c.totient ^ (4 * m) * 2 ^ (rate * (4 * m)) * 2 ^ B)) *
          (c.totient ^ slots * 2 ^ texp) =
          c.totient ^ (4 * b + 4 * m + slots) *
            2 ^ (A + B + texp + rate * (4 * (b + m))) := by
        simp only [Nat.mul_add, pow_add]
        ac_rfl
      _ = c.totient ^ k * 2 ^ (root * k) := by
        rw [hk']
        congr 1
        congr 1
        change base + d % w + (m * (2 * w + 2) + d / w * w) + texp + rate * (4 * (b + m)) = root * k
        calc
          _ = exp + (d % w + d / w * w) := by dsimp only [exp]; ac_rfl
          _ = k * root := by rw [hd', hzero]
          _ = root * k := Nat.mul_comm _ _

/-- Dilation works whenever every prime factor of the multiplier exceeds every possible part.
This extends the prime-multiplier lemma in the existing reduction. -/
private theorem lift_from_small_divisor {k m c : ℕ} (hc : 0 < c)
    (rough : ∀ p : ℕ, p.Prime → p ∣ c → m + 1 < p + k)
    (represented : ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = m ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = c * m ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k := by
  obtain ⟨x, pos, hs, ⟨a, b, ne⟩, t, prod⟩ := represented
  have rest : ∑ j, (x j - 1 + 1) = m := by
    simpa only [fun j => Nat.sub_add_cancel (pos j)] using hs
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.mul_one] at rest
  change (∑ j, (x j - 1)) + k = m at rest
  have val (i : Fin k) : (c * x i).totient = c.totient * (x i).totient := by
    have hpart : x i - 1 ≤ ∑ j, (x j - 1) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (x j - 1)) (Finset.mem_univ i)
    apply Nat.totient_mul
    apply Nat.coprime_of_dvd
    intro p hp hpc hx
    have hpbound := rough p hp hpc
    have hxp := Nat.le_of_dvd (pos i) hx
    have hpos := pos i
    omega
  refine ⟨fun i => c * x i, fun i => Nat.mul_pos hc (pos i), ?_,
    ⟨a, b, fun eq => ne (Nat.eq_of_mul_eq_mul_left hc eq)⟩, c.totient * t, ?_⟩
  · rw [← Finset.mul_sum, hs]
  · simp_rw [val]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod, mul_pow]

/-- A representation for the least prime factor lifts to the original number. -/
private theorem lift_least_prime_factor {k q n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hdiv : q ∣ n) (hmin : ∀ p : ℕ, p.Prime → p ∣ n → q ≤ p)
    (represented : ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = q ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k := by
  obtain ⟨c, rfl⟩ := hdiv
  have hc : 0 < c := by by_contra! h; simp [show c = 0 by omega] at hn
  have rough : ∀ p : ℕ, p.Prime → p ∣ c → q + 1 < p + k := by
    intro p hp hpc
    have := hmin p hp (dvd_mul_of_dvd_right hpc q)
    omega
  simpa only [Nat.mul_comm c q] using lift_from_small_divisor hc rough represented

/-- The residual balanced products with a small prime factor. -/
def H1 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 100 * k < n →
    (∀ p m : ℕ, p.Prime → n = p * m → p + k ≤ m + 1) →
    (700 ≤ k → ∀ q : ℕ, q ∣ n → 6 * k < q → 2 ^ (k / 3) < q) →
    (∀ q : ℕ, q ∣ n → ¬ (∃ b m : ℕ, 0 < m ∧ 4 * (b + m) < k ∧ k ≤ (m + 1) * 2 ^ b ∧
      k + (b + m) * (4 + 2 ^ (2 ^ b + 3)) ≤ q ∧ q < 2 ^ (k - 4 * (b + m)))) →
    ¬ (∃ q c : ℕ, n = c * q ∧ 3 * k ≤ q ∧ q ≤ 100 * k ∧
      ∀ p : ℕ, p.Prime → p ∣ c → q + 1 < p + k) → n.minFac < 3 * k →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k

/-- The residual balanced products all of whose prime factors exceed the linear range. -/
def H2 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 100 * k < n →
    (∀ p m : ℕ, p.Prime → n = p * m → p + k ≤ m + 1) →
    (700 ≤ k → ∀ q : ℕ, q ∣ n → 6 * k < q → 2 ^ (k / 3) < q) →
    (∀ q : ℕ, q ∣ n → ¬ (∃ b m : ℕ, 0 < m ∧ 4 * (b + m) < k ∧ k ≤ (m + 1) * 2 ^ b ∧
      k + (b + m) * (4 + 2 ^ (2 ^ b + 3)) ≤ q ∧ q < 2 ^ (k - 4 * (b + m)))) →
    ¬ (∃ q c : ℕ, n = c * q ∧ 3 * k ≤ q ∧ q ≤ 100 * k ∧
      ∀ p : ℕ, p.Prime → p ∣ c → q + 1 < p + k) → 100 * k < n.minFac →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k

theorem main : H1 → H2 → OMA.R_oeis_a233386_R1_H2_R1.H2 := by
  intro small large k n hk hn hbalanced hdiv
  have hnpos : 0 < n := by omega
  by_cases hadjust : ∃ q : ℕ, q ∣ n ∧ (∃ b m : ℕ, 0 < m ∧ 4 * (b + m) < k ∧ k ≤ (m + 1) * 2 ^ b ∧
      k + (b + m) * (4 + 2 ^ (2 ^ b + 3)) ≤ q ∧ q < 2 ^ (k - 4 * (b + m)))
  · obtain ⟨q, ⟨c, hqc⟩, b, m, hm, hslots, hresidues, hlo, hhi⟩ := hadjust
    have hc : 0 < c := by
      by_contra! hc
      simp [show c = 0 by omega] at hqc
      omega
    simpa only [Nat.mul_comm c q, ← hqc] using
      adjustable_dilates k q b m c hc hm hslots hresidues hlo hhi
  have hnone : ∀ q : ℕ, q ∣ n → ¬ (∃ b m : ℕ, 0 < m ∧ 4 * (b + m) < k ∧ k ≤ (m + 1) * 2 ^ b ∧
      k + (b + m) * (4 + 2 ^ (2 ^ b + 3)) ≤ q ∧ q < 2 ^ (k - 4 * (b + m))) :=
    fun q hq hb => hadjust ⟨q, hq, hb⟩
  by_cases hrough : (∃ q c : ℕ, n = c * q ∧ 3 * k ≤ q ∧ q ≤ 100 * k ∧
      ∀ p : ℕ, p.Prime → p ∣ c → q + 1 < p + k)
  · obtain ⟨q, c, hqc, hlo, hhi, hprimes⟩ := hrough
    have hc : 0 < c := by
      by_contra! hc
      simp [show c = 0 by omega] at hqc
      omega
    simpa only [← hqc] using lift_from_small_divisor hc hprimes (linear_range k q hk hlo hhi)
  by_cases hsmall : n.minFac < 3 * k
  · exact small k n hk hn hbalanced hdiv hnone hrough hsmall
  by_cases hlarge : 100 * k < n.minFac
  · exact large k n hk hn hbalanced hdiv hnone hrough hlarge
  exact lift_least_prime_factor (by omega) hnpos (Nat.minFac_dvd n)
    (fun _ hp hpn => Nat.minFac_le_of_dvd hp.two_le hpn)
    (linear_range k n.minFac hk (by omega) (by omega))

end OMA.R_oeis_a233386_R1_H2_R1_H2_R1
