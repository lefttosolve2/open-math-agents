import OMAStatements.S_arxiv_2108_08753

open Finset OMA.S_arxiv_2108_08753

namespace OMA.P_arxiv_2108_08753

private def indepSet (p : ℕ) : Finset (ZMod p × ZMod p) :=
  ((Finset.range (Nat.sqrt p / 4)) ×ˢ (Finset.Icc (p / 4 + 1) ((p - 1) / 2))).image
    (fun q => ((q.1 : ZMod p), (q.2 : ZMod p)))

private lemma indepSet_isIndep (p : ℕ) (hp : 64 ≤ p) : IsParabolaIndep p (indepSet p) := by
  intro u hu v hv hadj
  rcases Finset.mem_image.mp hu with ⟨⟨x, y⟩, hxy, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨⟨z, w⟩, hzw, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hxy hzw
  have heq : (((x + z) ^ 2 : ℕ) : ZMod p) = ((y + w : ℕ) : ZMod p) := by
    have h := hadj.2
    simpa only [Nat.cast_pow, Nat.cast_add] using h
  have hmod : (x + z) ^ 2 % p = (y + w) % p :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mp heq
  have hsq_le : (x + z) ^ 2 ≤ p / 4 := by
    set A := Nat.sqrt p / 4
    have h1 : x + z ≤ 2 * A := by omega
    have h2 : (x + z) ^ 2 ≤ (2 * A) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (4 * A) ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : (Nat.sqrt p) ^ 2 ≤ p := by
      simpa [sq] using Nat.sqrt_le p
    have h5 : 4 * (2 * A) ^ 2 = (4 * A) ^ 2 := by ring
    omega
  have hyw_gt : p / 4 < y + w := by omega
  have hyw_lt : y + w < p := by omega
  have hsq_lt : (x + z) ^ 2 < p := by omega
  rw [Nat.mod_eq_of_lt hsq_lt, Nat.mod_eq_of_lt hyw_lt] at hmod
  omega

private lemma indepSet_card (p : ℕ) (hp : 64 ≤ p) :
    (indepSet p).card = (Nat.sqrt p / 4) * ((p - 1) / 2 - p / 4) := by
  unfold indepSet
  have hinj : Set.InjOn (fun q : ℕ × ℕ => ((q.1 : ZMod p), (q.2 : ZMod p)))
      (((Finset.range (Nat.sqrt p / 4)) ×ˢ (Finset.Icc (p / 4 + 1) ((p - 1) / 2)) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq₁ hq₂
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    have hsqrt_le : Nat.sqrt p ≤ p := Nat.sqrt_le_self p
    have hq1_lt : q₁.1 < p := by omega
    have hq2_lt : q₂.1 < p := by omega
    have hq1_2_lt : q₁.2 < p := by omega
    have hq2_2_lt : q₂.2 < p := by omega
    have hm1 : q₁.1 % p = q₂.1 % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h1
    have hm2 : q₁.2 % p = q₂.2 % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h2
    rw [Nat.mod_eq_of_lt hq1_lt, Nat.mod_eq_of_lt hq2_lt] at hm1
    rw [Nat.mod_eq_of_lt hq1_2_lt, Nat.mod_eq_of_lt hq2_2_lt] at hm2
    exact Prod.ext hm1 hm2
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Nat.card_Icc]
  congr 1
  omega

private lemma indepSet_card_lower (p : ℕ) (hp : 64 ≤ p) :
    p ^ 3 ≤ (64 * (indepSet p).card) ^ 2 := by
  rw [indepSet_card p hp]
  set k := Nat.sqrt p
  set A := k / 4
  set B := (p - 1) / 2 - p / 4
  have hk_ge : 8 ≤ k := Nat.le_sqrt.mpr (by omega)
  have h8A : k + 1 ≤ 8 * A := by omega
  have hp_lt : p < (k + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt p
  have hp_le_A : p ≤ 64 * A ^ 2 := by
    have h1 : (k + 1) ^ 2 ≤ (8 * A) ^ 2 := Nat.pow_le_pow_left h8A 2
    have h2 : (8 * A) ^ 2 = 64 * A ^ 2 := by ring
    omega
  have hp_le_B : p ≤ 8 * B := by omega
  have h1 : p ^ 2 ≤ (8 * B) ^ 2 := Nat.pow_le_pow_left hp_le_B 2
  have h2 : p * p ^ 2 ≤ (64 * A ^ 2) * (8 * B) ^ 2 := Nat.mul_le_mul hp_le_A h1
  calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ (64 * A ^ 2) * (8 * B) ^ 2 := h2
    _ = (64 * (A * B)) ^ 2 := by ring

end OMA.P_arxiv_2108_08753

open OMA.P_arxiv_2108_08753 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_08753.main) := by
  intro h
  obtain ⟨C, hC⟩ := h (1 / 8 : ℝ) (by norm_num)
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : C ≤ C' := le_max_left C 1
  set N : ℕ := max 64 (Nat.ceil ((64 * C') ^ 4) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp64 : 64 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp2 : 2 < p := by omega
  have hp_gt : (64 * C') ^ 4 < (p : ℝ) := by
    have h1 : Nat.ceil ((64 * C') ^ 4) + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
    have h2 : ((Nat.ceil ((64 * C') ^ 4) : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil ((64 * C') ^ 4)]
  have hbound := hC p hp_prime hp2 (indepSet p) (indepSet_isIndep p hp64)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hrpow : ((p * p : ℝ) ^ ((1 / 2 : ℝ) + 1 / 8)) ^ (4 : ℕ) = (p : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((p * p : ℝ) ^ ((1 / 2 : ℝ) + 1 / 8)) 4,
      ← Real.rpow_mul (by positivity)]
    have hexp : (((1 / 2 : ℝ) + 1 / 8) * (4 : ℕ)) = (5 / 2 : ℝ) := by norm_num
    rw [hexp, ← sq, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp2 : ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [hexp2, Real.rpow_natCast]
  have hbound' : ((indepSet p).card : ℝ) ≤ C' * ((p * p : ℝ) ^ ((1 / 2 : ℝ) + 1 / 8)) := by
    refine le_trans hbound ?_
    exact mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (by positivity) _)
  have hpow4 : ((indepSet p).card : ℝ) ^ 4 ≤ C' ^ 4 * (p : ℝ) ^ 5 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbound' 4
    rw [mul_pow, hrpow] at h1
    exact h1
  have hlower_real : (p : ℝ) ^ 3 ≤ (64 * ((indepSet p).card : ℝ)) ^ 2 := by
    exact_mod_cast indepSet_card_lower p hp64
  have hlower6 : (p : ℝ) ^ 6 ≤ (64 : ℝ) ^ 4 * ((indepSet p).card : ℝ) ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hlower_real 2
    calc
      (p : ℝ) ^ 6 = ((p : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ ((64 * ((indepSet p).card : ℝ)) ^ 2) ^ 2 := h1
      _ = (64 : ℝ) ^ 4 * ((indepSet p).card : ℝ) ^ 4 := by ring
  have hcomb : (p : ℝ) ^ 6 ≤ (64 * C') ^ 4 * (p : ℝ) ^ 5 := by
    calc
      (p : ℝ) ^ 6 ≤ (64 : ℝ) ^ 4 * ((indepSet p).card : ℝ) ^ 4 := hlower6
      _ ≤ (64 : ℝ) ^ 4 * (C' ^ 4 * (p : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = (64 * C') ^ 4 * (p : ℝ) ^ 5 := by ring
  have hp_le : (p : ℝ) ≤ (64 * C') ^ 4 := by
    have h1 : (p : ℝ) * (p : ℝ) ^ 5 ≤ (64 * C') ^ 4 * (p : ℝ) ^ 5 := by
      simpa [pow_succ'] using hcomb
    exact le_of_mul_le_mul_right h1 (by positivity)
  linarith
