import OMAReductions.R_OeisA160324_conjecture3_R1

/-!
# Proof of step `OeisA160324.conjecture3.R1.H1`

Credit: @Heroic297

Every integer `k` with `0 < k ≤ 100` occurs as `OeisA160324.a n` for some `n ≤ 14696`.
We encode the truncated generating functions for squares (`x < 123`), pentagonal numbers
(`y < 101`), and hexagonal numbers (`z < 87`) in base `B = 2 ^ 14 = 16384`. Since
`x ↦ x ^ 2` is injective on `ℕ`, every convolution coefficient is at most `101 * 87 = 8787 < B`,
so the base-`B` expansion of `S * P * H` has no carries and gives exact values of `a n`
for all `n ≤ 14696`.
-/

namespace OeisA160324H1

open Finset

private abbrev B : ℕ := 16384

private def pow2Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, e =>
    if e = 0 then 1
    else
      let half := pow2Aux fuel (e / 2)
      if e % 2 = 0 then half * half else 2 * (half * half)

private theorem pow2Aux_eq : ∀ fuel e : ℕ, e < 2 ^ fuel → pow2Aux fuel e = 2 ^ e
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; rfl
  | fuel + 1, e, he => by
    unfold pow2Aux
    split_ifs with h0 hmod
    · subst h0; rfl
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      dsimp only
      rw [pow2Aux_eq fuel (e / 2) hlt, ← pow_add, ← two_mul,
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      have hodd : 2 * (e / 2) + 1 = e := by omega
      dsimp only
      rw [pow2Aux_eq fuel (e / 2) hlt, ← pow_add, ← two_mul, ← pow_succ', hodd]

private def pow2 (e : ℕ) : ℕ := pow2Aux 20 e

private theorem pow2_eq {e : ℕ} (he : e < 2 ^ 20) : pow2 e = 2 ^ e :=
  pow2Aux_eq 20 e he

private def sumPowAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | m + 1, acc => sumPowAux f m (acc + pow2 (14 * f m))

private def sumPow (f : ℕ → ℕ) (m : ℕ) : ℕ := sumPowAux f m 0

private theorem sumPowAux_eq (f : ℕ → ℕ) :
    ∀ m acc : ℕ, (∀ i < m, 14 * f i < 2 ^ 20) →
      sumPowAux f m acc = acc + ∑ i ∈ Finset.range m, B ^ f i
  | 0, acc, _ => by simp [sumPowAux]
  | m + 1, acc, hf => by
    rw [sumPowAux, sumPowAux_eq f m (acc + pow2 (14 * f m))
        (fun i hi => hf i (Nat.lt_succ_of_lt hi)),
        Finset.sum_range_succ, pow2_eq (hf m (Nat.lt_succ_self m))]
    have hB : 2 ^ (14 * f m) = B ^ f m := by rw [pow_mul]; rfl
    rw [hB]
    omega

private theorem sumPow_eq (f : ℕ → ℕ) (m : ℕ) (hf : ∀ i < m, 14 * f i < 2 ^ 20) :
    sumPow f m = ∑ i ∈ Finset.range m, B ^ f i := by
  simpa [sumPow] using sumPowAux_eq f m 0 hf

private def countBox (m : ℕ) : ℕ :=
  ∑ x ∈ Finset.range 123,
    ∑ y ∈ Finset.range 101,
      ∑ z ∈ Finset.range 87,
        if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = m then 1 else 0

private theorem pentagonal_ge_sq (y : ℕ) : y ^ 2 ≤ OeisA160324.pentagonal y := by
  unfold OeisA160324.pentagonal OeisA160324.polygonalNumber
  cases y with
  | zero => simp
  | succ k =>
    have hdiv : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    have h2 : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' hdiv
    change (k + 1) ^ 2 ≤ 3 * ((k + 1) * k / 2) + (k + 1)
    nlinarith

private theorem hexagonal_ge_sq (z : ℕ) : z ^ 2 ≤ OeisA160324.hexagonal z := by
  unfold OeisA160324.hexagonal OeisA160324.polygonalNumber
  cases z with
  | zero => simp
  | succ k =>
    have hdiv : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    have h2 : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' hdiv
    change (k + 1) ^ 2 ≤ 4 * ((k + 1) * k / 2) + (k + 1)
    nlinarith

private theorem pentagonal_mono {a b : ℕ} (h : a ≤ b) :
    OeisA160324.pentagonal a ≤ OeisA160324.pentagonal b := by
  unfold OeisA160324.pentagonal OeisA160324.polygonalNumber
  have h1 : a * (a - 1) ≤ b * (b - 1) :=
    Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have h2 : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := Nat.div_le_div_right h1
  omega

private theorem hexagonal_mono {a b : ℕ} (h : a ≤ b) :
    OeisA160324.hexagonal a ≤ OeisA160324.hexagonal b := by
  unfold OeisA160324.hexagonal OeisA160324.polygonalNumber
  have h1 : a * (a - 1) ≤ b * (b - 1) :=
    Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have h2 : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := Nat.div_le_div_right h1
  omega

private theorem pentagonal_101_gt : 14696 < OeisA160324.pentagonal 101 := by decide
private theorem hexagonal_87_gt : 14696 < OeisA160324.hexagonal 87 := by decide
private theorem pentagonal_100_le : OeisA160324.pentagonal 100 ≤ 15000 := by decide
private theorem hexagonal_86_le : OeisA160324.hexagonal 86 ≤ 15000 := by decide

private theorem sum_range_eq_of_zero {g : ℕ → ℕ} {a b : ℕ}
    (ha : ∀ i, a ≤ i → g i = 0) (hb : ∀ i, b ≤ i → g i = 0) :
    ∑ i ∈ Finset.range a, g i = ∑ i ∈ Finset.range b, g i := by
  have hle (m n : ℕ) (hmn : m ≤ n) (hm : ∀ i, m ≤ i → g i = 0) :
      ∑ i ∈ Finset.range m, g i = ∑ i ∈ Finset.range n, g i := by
    apply Finset.sum_subset (Finset.range_mono hmn)
    intro i _ hi
    exact hm i (Nat.not_lt.mp (by simpa [Finset.mem_range] using hi))
  rcases le_total a b with h | h
  · exact hle a b h ha
  · exact (hle b a h hb).symm

private theorem a_eq_countBox {n : ℕ} (hn : n ≤ 14696) : OeisA160324.a n = countBox n := by
  unfold OeisA160324.a countBox
  set M := n.sqrt + 2
  have hM_sq : ∀ x, M ≤ x → n < x ^ 2 := by
    intro x hx
    have hlt : n.sqrt + 1 ≤ x := by omega
    have h1 : n < (n.sqrt + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt n
      nlinarith
    have h2 : (n.sqrt + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hlt 2
    omega
  have step1 :
      (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, ∑ z ∈ Finset.range M,
        if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n then 1 else 0) =
      (∑ x ∈ Finset.range 123, ∑ y ∈ Finset.range M, ∑ z ∈ Finset.range M,
        if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n then 1 else 0) := by
    apply sum_range_eq_of_zero
    · intro x hx
      apply Finset.sum_eq_zero; intro y _
      apply Finset.sum_eq_zero; intro z _
      have := hM_sq x hx
      rw [if_neg (by omega)]
    · intro x hx
      apply Finset.sum_eq_zero; intro y _
      apply Finset.sum_eq_zero; intro z _
      have hsq : 123 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      rw [if_neg (by omega)]
  rw [step1]
  apply Finset.sum_congr rfl; intro x _
  have step2 :
      (∑ y ∈ Finset.range M, ∑ z ∈ Finset.range M,
        if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n then 1 else 0) =
      (∑ y ∈ Finset.range 101, ∑ z ∈ Finset.range M,
        if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n then 1 else 0) := by
    apply sum_range_eq_of_zero
    · intro y hy
      apply Finset.sum_eq_zero; intro z _
      have h1 := hM_sq y hy
      have h2 := pentagonal_ge_sq y
      rw [if_neg (by omega)]
    · intro y hy
      apply Finset.sum_eq_zero; intro z _
      have h1 := pentagonal_mono hy
      have h2 := pentagonal_101_gt
      rw [if_neg (by omega)]
  rw [step2]
  apply Finset.sum_congr rfl; intro y _
  apply sum_range_eq_of_zero
  · intro z hz
    have h1 := hM_sq z hz
    have h2 := hexagonal_ge_sq z
    rw [if_neg (by omega)]
  · intro z hz
    have h1 := hexagonal_mono hz
    have h2 := hexagonal_87_gt
    rw [if_neg (by omega)]

private theorem countBox_lt_B (m : ℕ) : countBox m < B := by
  unfold countBox
  rw [Finset.sum_comm]
  have hle :
      (∑ y ∈ Finset.range 101, ∑ x ∈ Finset.range 123, ∑ z ∈ Finset.range 87,
        if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = m then 1 else 0) ≤
      ∑ _y ∈ Finset.range 101, ∑ _z ∈ Finset.range 87, (1 : ℕ) := by
    apply Finset.sum_le_sum; intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro z _
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro x₁ hx₁ x₂ hx₂
    simp only [Finset.mem_filter] at hx₁ hx₂
    have hsq : x₁ ^ 2 = x₂ ^ 2 := by omega
    nlinarith
  have hcard : (∑ _y ∈ Finset.range 101, ∑ _z ∈ Finset.range 87, (1 : ℕ)) = 8787 := by
    simp
  have hB : 8787 < B := by decide
  omega

private theorem triple_sum_prod (b Nx Ny Nz M : ℕ) (f g h : ℕ → ℕ)
    (hbound : ∀ x < Nx, ∀ y < Ny, ∀ z < Nz, f x + g y + h z < M) :
    (∑ x ∈ Finset.range Nx, b ^ f x) *
      (∑ y ∈ Finset.range Ny, b ^ g y) *
      (∑ z ∈ Finset.range Nz, b ^ h z) =
      ∑ m ∈ Finset.range M,
        (∑ x ∈ Finset.range Nx, ∑ y ∈ Finset.range Ny, ∑ z ∈ Finset.range Nz,
          if f x + g y + h z = m then 1 else 0) * b ^ m := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hterm (x y z : ℕ) (hx : x ∈ Finset.range Nx) (hy : y ∈ Finset.range Ny)
      (hz : z ∈ Finset.range Nz) :
      b ^ f x * b ^ g y * b ^ h z =
        ∑ m ∈ Finset.range M,
          (if f x + g y + h z = m then 1 else 0) * b ^ m := by
    have hlt := hbound x (Finset.mem_range.mp hx) y (Finset.mem_range.mp hy)
      z (Finset.mem_range.mp hz)
    rw [← pow_add, ← pow_add]
    have hite :
        (∑ m ∈ Finset.range M, (if f x + g y + h z = m then 1 else 0) * b ^ m) =
        ∑ m ∈ Finset.range M, if f x + g y + h z = m then b ^ m else 0 := by
      apply Finset.sum_congr rfl; intro m _
      split_ifs <;> simp
    rw [hite, Finset.sum_ite_eq (Finset.range M) (f x + g y + h z) (fun m => b ^ m),
        if_pos (Finset.mem_range.mpr hlt)]
  calc
    (∑ z ∈ Finset.range Nz, ∑ y ∈ Finset.range Ny, ∑ x ∈ Finset.range Nx,
        b ^ f x * b ^ g y * b ^ h z)
      = ∑ z ∈ Finset.range Nz, ∑ y ∈ Finset.range Ny, ∑ x ∈ Finset.range Nx,
          ∑ m ∈ Finset.range M, (if f x + g y + h z = m then 1 else 0) * b ^ m := by
          apply Finset.sum_congr rfl; intro z hz
          apply Finset.sum_congr rfl; intro y hy
          apply Finset.sum_congr rfl; intro x hx
          exact hterm x y z hx hy hz
    _ = ∑ z ∈ Finset.range Nz, ∑ y ∈ Finset.range Ny,
          ∑ m ∈ Finset.range M, ∑ x ∈ Finset.range Nx,
            (if f x + g y + h z = m then 1 else 0) * b ^ m := by
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro y _
          exact Finset.sum_comm
    _ = ∑ z ∈ Finset.range Nz, ∑ m ∈ Finset.range M,
          ∑ y ∈ Finset.range Ny, ∑ x ∈ Finset.range Nx,
            (if f x + g y + h z = m then 1 else 0) * b ^ m := by
          apply Finset.sum_congr rfl; intro z _
          exact Finset.sum_comm
    _ = ∑ m ∈ Finset.range M, ∑ z ∈ Finset.range Nz,
          ∑ y ∈ Finset.range Ny, ∑ x ∈ Finset.range Nx,
            (if f x + g y + h z = m then 1 else 0) * b ^ m :=
          Finset.sum_comm
    _ = ∑ m ∈ Finset.range M,
          ∑ x ∈ Finset.range Nx, ∑ y ∈ Finset.range Ny, ∑ z ∈ Finset.range Nz,
            (if f x + g y + h z = m then 1 else 0) * b ^ m := by
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.sum_comm]
          trans (∑ y ∈ Finset.range Ny, ∑ x ∈ Finset.range Nx, ∑ z ∈ Finset.range Nz,
            (if f x + g y + h z = m then 1 else 0) * b ^ m)
          · apply Finset.sum_congr rfl; intro y _
            exact Finset.sum_comm
          · exact Finset.sum_comm

private theorem sumPow_prod_eq :
    sumPow (· ^ 2) 123 * sumPow OeisA160324.pentagonal 101 * sumPow OeisA160324.hexagonal 87 =
      ∑ m ∈ Finset.range 50000, countBox m * B ^ m := by
  have h1 : ∀ i < 123, 14 * i ^ 2 < 2 ^ 20 := by
    intro i hi
    have hsq : i ^ 2 ≤ 122 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h2 : ∀ i < 101, 14 * OeisA160324.pentagonal i < 2 ^ 20 := by
    intro i hi
    have hp : OeisA160324.pentagonal i ≤ 15000 := (pentagonal_mono (by omega)).trans pentagonal_100_le
    omega
  have h3 : ∀ i < 87, 14 * OeisA160324.hexagonal i < 2 ^ 20 := by
    intro i hi
    have hh : OeisA160324.hexagonal i ≤ 15000 := (hexagonal_mono (by omega)).trans hexagonal_86_le
    omega
  rw [sumPow_eq _ _ h1, sumPow_eq _ _ h2, sumPow_eq _ _ h3]
  apply triple_sum_prod B 123 101 87 50000 (· ^ 2) OeisA160324.pentagonal OeisA160324.hexagonal
  intro x hx y hy z hz
  have hxsq : x ^ 2 ≤ 122 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hpy : OeisA160324.pentagonal y ≤ 15000 := (pentagonal_mono (by omega)).trans pentagonal_100_le
  have hhz : OeisA160324.hexagonal z ≤ 15000 := (hexagonal_mono (by omega)).trans hexagonal_86_le
  omega

private theorem sum_base_lt {b : ℕ} (hb : 0 < b) (c : ℕ → ℕ) :
    ∀ N : ℕ, (∀ m < N, c m < b) → ∑ m ∈ Finset.range N, c m * b ^ m < b ^ N
  | 0, _ => by simp
  | N + 1, hc => by
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := sum_base_lt hb c N (fun m hm => hc m (Nat.lt_succ_of_lt hm))
    have h2 : c N + 1 ≤ b := hc N (Nat.lt_succ_self N)
    have h3 : (c N + 1) * b ^ N ≤ b * b ^ N := Nat.mul_le_mul_right _ h2
    linarith

private theorem base_digit_extract {b N n : ℕ} (hb : 0 < b) (hn : n < N)
    (c : ℕ → ℕ) (hc : ∀ m < N, c m < b) :
    ((∑ m ∈ Finset.range N, c m * b ^ m) / b ^ n) % b = c n := by
  have hsplit1 :
      ∑ m ∈ Finset.range N, c m * b ^ m =
        (∑ m ∈ Finset.range (n + 1), c m * b ^ m) +
        ∑ m ∈ Finset.Ico (n + 1) N, c m * b ^ m := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        Finset.sum_Ico_consecutive (f := fun m => c m * b ^ m) (Nat.zero_le _) hn]
  have hlow : ∑ m ∈ Finset.range n, c m * b ^ m < b ^ n :=
    sum_base_lt hb c n (fun m hm => hc m (hm.trans hn))
  have hhigh_div : b ^ (n + 1) ∣ ∑ m ∈ Finset.Ico (n + 1) N, c m * b ^ m := by
    apply Finset.dvd_sum
    intro m hm
    have hle : n + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow b hle) (c m)
  obtain ⟨Q, hQ⟩ := hhigh_div
  have htotal :
      ∑ m ∈ Finset.range N, c m * b ^ m =
        (∑ m ∈ Finset.range n, c m * b ^ m) + b ^ n * (c n + b * Q) := by
    rw [hsplit1, Finset.sum_range_succ, hQ, pow_succ]
    ring
  have hbn_pos : 0 < b ^ n := pow_pos hb n
  rw [htotal, Nat.add_mul_div_left _ _ hbn_pos, Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc n hn)]

private def checkPairs (curN : ℕ) (curVal : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (n, k) :: rest =>
    if curN ≤ n then
      let v := curVal / pow2 (14 * (n - curN))
      if (v % B == k) && (n ≤ 14696) then checkPairs n v rest else false
    else false

private theorem checkPairs_sound (V : ℕ) :
    ∀ (curN : ℕ) (ps : List (ℕ × ℕ)),
      curN ≤ 14696 →
      checkPairs curN (V / pow2 (14 * curN)) ps = true →
      ∀ p ∈ ps, p.1 ≤ 14696 ∧ (V / B ^ p.1) % B = p.2
  | _, [], _, _, _, hp => nomatch hp
  | curN, (n, k) :: rest, hcur, hcheck, p, hp => by
    simp only [checkPairs] at hcheck
    split_ifs at hcheck with hle hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, hnle⟩
      have h1 : 14 * curN < 2 ^ 20 := by omega
      have h2 : 14 * (n - curN) < 2 ^ 20 := by omega
      have h3 : 14 * n < 2 ^ 20 := by omega
      have hv :
          V / pow2 (14 * curN) / pow2 (14 * (n - curN)) = V / pow2 (14 * n) := by
        rw [pow2_eq h1, pow2_eq h2, pow2_eq h3, Nat.div_div_eq_div_mul, ← pow_add, ← mul_add,
            Nat.add_sub_of_le hle]
      rw [hv] at hmod hcheck
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine ⟨hnle, ?_⟩
        rw [pow2_eq h3, pow_mul] at hmod
        exact hmod
      · exact checkPairs_sound V n rest hnle hcheck p hmem

private def witnesses : List (ℕ × ℕ) :=
  [(0, 1), (1, 3), (6, 4), (9, 2), (16, 5), (36, 6), (37, 8), (50, 7), (66, 9), (82, 10),
   (121, 12), (162, 13), (167, 11), (226, 15), (236, 14), (276, 16), (302, 17), (446, 18),
   (457, 21), (478, 19), (521, 24), (532, 20), (586, 22), (666, 25), (677, 23), (852, 26),
   (877, 28), (976, 27), (1006, 29), (1046, 30), (1277, 31), (1381, 32), (1507, 35),
   (1556, 34), (1657, 36), (1732, 38), (1832, 37), (1857, 33), (2007, 41), (2117, 44),
   (2299, 40), (2326, 43), (2336, 39), (2502, 46), (2516, 47), (2591, 45), (2592, 48),
   (2677, 42), (3106, 49), (3152, 51), (3421, 55), (3547, 57), (3557, 50), (3652, 53),
   (3971, 52), (4111, 60), (4301, 54), (4496, 62), (4527, 56), (4587, 61), (4686, 59),
   (4917, 58), (5329, 66), (5427, 63), (5461, 64), (5966, 69), (6037, 71), (6407, 65),
   (6571, 67), (6641, 76), (6802, 70), (6841, 74), (6956, 68), (7012, 73), (7166, 72),
   (7607, 77), (8321, 81), (8332, 82), (8342, 75), (8507, 79), (8816, 78), (9376, 87),
   (9697, 84), (9812, 80), (9816, 94), (9922, 93), (10041, 88), (10271, 92), (10362, 89),
   (10377, 83), (10412, 86), (10687, 90), (10736, 85), (10986, 98), (11737, 99), (12056, 91),
   (12427, 95), (12512, 96), (12771, 97), (14696, 100)]

set_option maxRecDepth 4000 in
private theorem witnesses_valid :
    checkPairs 0 (sumPow (· ^ 2) 123 * sumPow OeisA160324.pentagonal 101 *
      sumPow OeisA160324.hexagonal 87) witnesses = true := by
  decide +kernel

private theorem witnesses_cover :
    (List.range 100).all (fun i => witnesses.any (fun p => p.2 == i + 1)) = true := by
  decide

end OeisA160324H1

theorem OMA.solution : OMA.R_OeisA160324_conjecture3_R1.H1 := by
  intro k hk0 hk100
  have hcov := OeisA160324H1.witnesses_cover
  have hmem_idx : k - 1 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have hany : OeisA160324H1.witnesses.any (fun p => p.2 == k - 1 + 1) = true :=
    List.all_eq_true.mp hcov (k - 1) hmem_idx
  obtain ⟨⟨n, k'⟩, hp_mem, hpeq⟩ := List.any_eq_true.mp hany
  have hk' : k' = k := by
    have := beq_iff_eq.mp hpeq
    omega
  rw [hk'] at hp_mem
  set V := OeisA160324H1.sumPow (· ^ 2) 123 *
      OeisA160324H1.sumPow OeisA160324.pentagonal 101 *
      OeisA160324H1.sumPow OeisA160324.hexagonal 87
  have hvalid : OeisA160324H1.checkPairs 0 (V / OeisA160324H1.pow2 (14 * 0))
      OeisA160324H1.witnesses = true := by
    have hp0 : OeisA160324H1.pow2 (14 * 0) = 1 := by decide
    rw [hp0, Nat.div_one]
    exact OeisA160324H1.witnesses_valid
  obtain ⟨hnle, hdigit⟩ := OeisA160324H1.checkPairs_sound V 0 OeisA160324H1.witnesses
    (Nat.zero_le _) hvalid (n, k) hp_mem
  refine ⟨n, by omega, ?_⟩
  rw [OeisA160324H1.a_eq_countBox hnle]
  have hVeq : V = ∑ m ∈ Finset.range 50000, OeisA160324H1.countBox m * OeisA160324H1.B ^ m :=
    OeisA160324H1.sumPow_prod_eq
  rw [hVeq] at hdigit
  have hex := OeisA160324H1.base_digit_extract (by decide : 0 < OeisA160324H1.B)
    (by omega : n < 50000) OeisA160324H1.countBox (fun m _ => OeisA160324H1.countBox_lt_B m)
  exact hex.symm.trans hdigit
