import OMAStatements.S_oeis_a186864
import Mathlib

namespace OMA.S_oeis_a186864

def mx (u : Fin 5 → ℤ) : ℤ := max (max (max (max (u 0) (u 1)) (u 2)) (u 3)) (u 4)
def mn (u : Fin 5 → ℤ) : ℤ := min (min (min (min (u 0) (u 1)) (u 2)) (u 3)) (u 4)

lemma offsets_eq (u : Fin 5 → ℤ) (n : ℕ) (h0 : u 0 = 0) :
    offsets u n = Finset.Ico (-mn u) ((n : ℤ) - mx u) := by
  ext z
  simp only [offsets, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨_, h⟩
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    have e3 := h 3
    have e4 := h 4
    simp only [mx, mn]
    omega
  · intro hz
    simp only [mx, mn] at hz
    refine ⟨by omega, fun t => ?_⟩
    fin_cases t <;> simp <;> omega


def sx (w : Word) : ℤ := mx (coordinate dx w) - mn (coordinate dx w)
def sy (w : Word) : ℤ := mx (coordinate dy w) - mn (coordinate dy w)

lemma coord0 (step : Fin 8 → ℤ) (w : Word) : coordinate step w 0 = 0 := by
  simp [coordinate]

lemma a_eq (n : ℕ) : (a n : ℤ) = ∑ w ∈ shapes, (((n : ℤ) - sx w).toNat : ℤ) * (((n : ℤ) - sy w).toNat : ℤ) := by
  unfold a
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [offsets_eq _ _ (coord0 dx w), offsets_eq _ _ (coord0 dy w), Int.card_Ico, Int.card_Ico]
  simp only [sx, sy]
  push_cast
  congr 2 <;> ring_nf

lemma span_le (w : Word) : sx w ≤ 4 ∧ sy w ≤ 4 := by
  have hdx : ∀ i, -1 ≤ dx i ∧ dx i ≤ 1 := by decide
  have hdy : ∀ i, -1 ≤ dy i ∧ dy i ≤ 1 := by decide
  have := hdx (w 0); have := hdx (w 1); have := hdx (w 2); have := hdx (w 3)
  have := hdy (w 0); have := hdy (w 1); have := hdy (w 2); have := hdy (w 3)
  simp only [sx, sy, mx, mn, coordinate]
  simp
  omega

def t (k : ℕ) (w : Word) : ℤ := (((k : ℤ) - sx w).toNat : ℤ) * (((k : ℤ) - sy w).toNat : ℤ)

def wordEquiv : Word ≃ Fin 8 × Fin 8 × Fin 8 × Fin 8 where
  toFun w := (w 0, w 1, w 2, w 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv w := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by rfl

-- On boards of side at least four a shape contributes (n - sx) * (n - sy).
-- Accumulate its three coefficients and the placements on boards of side two and three.
def gfun (p : Fin 8 × Fin 8 × Fin 8 × Fin 8) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let w : Word := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  if SelfAvoiding w then ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w) else 0

def chunk (a : Fin 8) : ℤ × ℤ × ℤ × ℤ × ℤ := ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8, gfun (a, b, c, d)

-- Split the finite enumeration by first move to bound each kernel computation.
lemma ch0 : chunk 0 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma ch1 : chunk 1 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch2 : chunk 2 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma ch3 : chunk 3 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch4 : chunk 4 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch5 : chunk 5 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma ch6 : chunk 6 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch7 : chunk 7 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma consts : ∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w) = (2336, 10456, 11160, 0, 1208) := by
  have h1 : ∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w) =
      ∑ a : Fin 8, chunk a := by
    unfold shapes
    rw [Finset.sum_filter, ← Equiv.sum_comp wordEquiv.symm]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rfl
  rw [h1, Fin.sum_univ_eight, ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7]
  decide

lemma a_poly (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = 2336 * (n : ℤ) ^ 2 - 10456 * n + 11160 := by
  rw [a_eq]
  have h (w : Word) : (((n : ℤ) - sx w).toNat : ℤ) * (((n : ℤ) - sy w).toNat : ℤ) =
      (n : ℤ) ^ 2 * 1 - n * (sx w + sy w) + sx w * sy w := by
    have := span_le w
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h₁ := congrArg Prod.fst consts
  have h₂ := congrArg (·.2.1) consts
  have h₃ := congrArg (·.2.2.1) consts
  simp only [Prod.fst_sum, Prod.snd_sum] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  ring

lemma a_small (n : ℕ) (hn : n ≤ 2) : a n = 0 := by
  have h := congrArg (·.2.2.2.1) consts
  simp only [Prod.snd_sum, Prod.fst_sum] at h
  have e₂ : (a 2 : ℤ) = 0 := by rw [a_eq]; exact h
  clear h
  have e : (a n : ℤ) ≤ (a 2 : ℤ) := by
    rw [a_eq, a_eq]
    refine Finset.sum_le_sum fun w _ => ?_
    apply mul_le_mul
    · exact_mod_cast Int.toNat_le_toNat (by omega)
    · exact_mod_cast Int.toNat_le_toNat (by omega)
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
  omega

lemma a_three : (a 3 : ℤ) = 1208 := by
  rw [a_eq]
  simpa only [Prod.snd_sum, t] using congrArg (·.2.2.2.2) consts

section
open PowerSeries

lemma gf3 (b : ℕ → ℤ) (n : ℕ) : coeff n (mk b * (1 - X) ^ 3) =
    b n - 3 * (if 1 ≤ n then b (n - 1) else 0) + 3 * (if 2 ≤ n then b (n - 2) else 0)
      - (if 3 ≤ n then b (n - 3) else 0) := by
  have : (1 - X : PowerSeries ℤ) ^ 3 = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [mul_sub, mul_add, map_sub, map_add, mul_one]
  rw [show mk b * (C 3 * X ^ 1) = C 3 * (mk b * X ^ 1) by ring, show mk b * (C 3 * X ^ 2) = C 3 * (mk b * X ^ 2) by ring]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]

lemma rhs_coeff (n : ℕ) : coeff n (8 * (X : PowerSeries ℤ) ^ 3 * (151 + 386 * X + 96 * X ^ 2 - 49 * X ^ 3)) =
    (if n = 3 then 1208 else 0) + (if n = 4 then 3088 else 0) + (if n = 5 then 768 else 0) - (if n = 6 then 392 else 0) := by
  have : 8 * (X : PowerSeries ℤ) ^ 3 * (151 + 386 * X + 96 * X ^ 2 - 49 * X ^ 3) =
      C 1208 * X ^ 3 + C 3088 * X ^ 4 + C 768 * X ^ 5 - C 392 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp
end

end OMA.S_oeis_a186864

open OMA.S_oeis_a186864 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a186864.main := by
  refine ⟨a_poly, ?_, ?_⟩
  · intro n hn
    simp (disch := omega) only [a_poly, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
    ring
  · ext n
    rw [gf, gf3, rhs_coeff]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> simp only [Nat.reduceSub, a_small 0 (by decide),
        a_small 1 (by decide), a_small 2 (by decide), a_three, a_poly 4 (by decide),
        a_poly 5 (by decide), a_poly 6 (by decide)] <;> norm_num
    · simp (disch := omega) only [if_pos, if_neg, a_poly, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
      ring
