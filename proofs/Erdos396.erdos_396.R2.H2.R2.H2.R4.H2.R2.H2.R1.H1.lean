import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4.H2.R2.H2.R1
-- Credit: @para1lel

open Finset

-- Start with a leading quotient below B and append h allowed digits.
private def words (p B : ℕ) : ℕ → Finset ℕ
  | 0 => range B
  | h + 1 => ((words p B h) ×ˢ range (p / 2 + 1)).image fun z => p * z.1 + z.2

private lemma card_words (p B h : ℕ) :
    (words p B h).card ≤ B * (p / 2 + 1) ^ h := by
  induction h with
  | zero => simp [words]
  | succ h ih =>
    rw [words, pow_succ, ← mul_assoc]
    refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ ih

private lemma mem_words {p B h q : ℕ} (hp : 0 < p) (hq : q < p ^ h * B)
    (hd : ∀ s : ℕ, 2 * ((q / p ^ s) % p) ≤ p) : q ∈ words p B h := by
  induction h generalizing q with
  | zero => simpa [words] using hq
  | succ h ih =>
    have hquot : q / p < p ^ h * B := by
      rw [Nat.div_lt_iff_lt_mul hp]
      convert hq using 1
      ring
    have hd' (s : ℕ) : 2 * ((q / p / p ^ s) % p) ≤ p := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hd (s + 1)
    have hlow : 2 * (q % p) ≤ p := by simpa using hd 0
    rw [words]
    exact mem_image.mpr ⟨(q / p, q % p), mem_product.mpr
      ⟨ih hquot hd', mem_range.mpr (by dsimp; omega)⟩, Nat.div_add_mod q p⟩

-- Even bases are unnecessary. For any odd p ≥ 3 each pair of digits
-- retains at most half of the unrestricted possibilities.
private lemma shrink {p : ℕ} (hp : 2 < p) (ho : Odd p) (r : ℕ) :
    4 ^ r * (p / 2 + 1) ^ (4 * r) ≤ p ^ (4 * r) := by
  obtain ⟨j, hj⟩ := ho
  have h : 3 * (p / 2 + 1) ≤ 2 * p := by omega
  have h2 : 2 * (p / 2 + 1) ^ 2 ≤ p ^ 2 := by
    nlinarith [Nat.pow_le_pow_left h 2]
  rw [pow_mul, pow_mul, ← mul_pow]
  apply Nat.pow_le_pow_left
  convert Nat.pow_le_pow_left h2 2 using 1 <;> ring

-- With L = log₂ T and r = log₂ L, even the longest block p^(4r)
-- fits inside [0,T]. The factor 4^r saved beats any fixed multiple of L.
private lemma scale {T C : ℕ} (hT : 2 ^ (2 ^ (10 + 2 * C)) ≤ T) :
    let L := Nat.log 2 T
    let r := Nat.log 2 L
    L ^ (4 * r) ≤ T ∧ C * L ≤ 4 ^ r := by
  let L := Nat.log 2 T
  let r := Nat.log 2 L
  have hL : 2 ^ (10 + 2 * C) ≤ L := Nat.le_log_of_pow_le (by decide) hT
  have hr : 10 + 2 * C ≤ r := Nat.le_log_of_pow_le (by decide) hL
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hu : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hl : 2 ^ r ≤ L := Nat.pow_log_le_self 2 hp.ne'
  have poly (n : ℕ) (hn : 10 ≤ n) : (n + 1) * (4 * n) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; nlinarith
  constructor
  · calc
      L ^ (4 * r) ≤ (2 ^ (r + 1)) ^ (4 * r) := Nat.pow_le_pow_left hu.le _
      _ = 2 ^ ((r + 1) * (4 * r)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) ((poly r (by omega)).trans hl)
      _ ≤ T := Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (by positivity) hT))
  · have hc : 2 * C ≤ 2 ^ r := (show 2 * C ≤ r by omega).trans Nat.lt_two_pow_self.le
    calc
      C * L ≤ C * 2 ^ (r + 1) := Nat.mul_le_mul_left C hu.le
      _ = (2 * C) * 2 ^ r := by ring
      _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ hc
      _ = 4 ^ r := by rw [← mul_pow, show 2 * 2 = (4 : ℕ) by decide]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1.H1 := by
  intro k M D hM
  let C := D * (k + 1) * (M + 1)
  refine ⟨2 ^ (2 ^ (10 + 2 * C)), ?_⟩
  intro T hT
  let L := Nat.log 2 T
  let r := Nat.log 2 L
  obtain ⟨hfit, hsave⟩ := scale (C := C) hT
  let primes := (Icc 3 L).filter Nat.Prime
  let B (p : ℕ) := M * T / p ^ (4 * r) + 1
  let S (p i : ℕ) := (words p (B p) (4 * r)).image fun q => (p * q + i + 1) / M - 1
  let U (p : ℕ) := (range (k + 1)).biUnion (S p)
  refine ⟨primes.biUnion U, ?_, ?_⟩
  · let A := (M + 1) * T / 4 ^ r
    have hU (p : ℕ) (hp : p ∈ primes) : (U p).card ≤ (k + 1) * A := by
      obtain ⟨hp', hprime⟩ := mem_filter.mp hp
      obtain ⟨hp3, hpL⟩ := mem_Icc.mp hp'
      have hblock : p ^ (4 * r) ≤ T := (Nat.pow_le_pow_left hpL _).trans hfit
      have hw : (words p (B p) (4 * r)).card ≤ A := by
        refine (card_words _ _ _).trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 4 ^ r)).mpr ?_)
        calc
          _ = (4 ^ r * (p / 2 + 1) ^ (4 * r)) * B p := by ring
          _ ≤ p ^ (4 * r) * B p := Nat.mul_le_mul_right _
            (shrink hp3 (hprime.odd_of_ne_two (by omega)) r)
          _ ≤ (M + 1) * T := by
            dsimp [B]
            rw [mul_add, mul_one, add_mul, one_mul]
            exact Nat.add_le_add (Nat.mul_div_le _ _) hblock
      simpa only [card_range] using card_biUnion_le_card_mul (range (k + 1)) (S p) A
        (fun _ _ => card_image_le.trans hw)
    have hpr : primes.card ≤ L := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    have hA : 4 ^ r * A ≤ (M + 1) * T := Nat.mul_div_le _ _
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4 ^ r)
    calc
      _ ≤ D * (L * ((k + 1) * A)) * 4 ^ r := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D
          ((card_biUnion_le_card_mul primes U _ hU).trans (Nat.mul_le_mul_right _ hpr)))
      _ = D * L * (k + 1) * (4 ^ r * A) := by ring
      _ ≤ D * L * (k + 1) * ((M + 1) * T) := Nat.mul_le_mul_left _ hA
      _ = T * (C * L) := by dsimp [C]; ring
      _ ≤ T * 4 ^ r := Nat.mul_le_mul_left T hsave
  · intro t ht i hi p q hprime hp hpL he hd
    have hq : q < p ^ (4 * r) * B p := by
      have h₁ := Nat.mul_le_mul_left M (show t + 1 ≤ T by omega)
      have h₂ := Nat.mul_le_mul_right q (show 1 ≤ p by omega)
      exact lt_trans (show q < M * T by omega) (Nat.lt_mul_div_succ _ (by positivity))
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hpL⟩, hprime⟩,
      mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_image.mpr
        ⟨q, mem_words (by omega) hq hd, ?_⟩⟩⟩
    rw [← he, Nat.mul_div_cancel_left _ (by omega), Nat.add_sub_cancel]

