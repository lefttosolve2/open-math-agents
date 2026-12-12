import OMAStatements.S_mo_489771
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

open OMA.S_mo_489771

namespace OMA.P_mo_489771

lemma sum_congr (n : ℕ) (f g : ℕ → ℚ) (h : ∀ i ≤ n, f i = g i) :
    sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [sumUpTo, sumUpTo, ih (fun i hi => h i (by omega)), h (n + 1) (by omega)]

lemma sum_range (n : ℕ) (f : ℕ → ℚ) :
    sumUpTo n f = (Finset.range (n + 1)).sum f := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, Finset.sum_range_succ, ih]

lemma binom_choose (n i : ℕ) : binom n i = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [binom, Nat.choose_succ_succ, ih, ih]

lemma binomial (x y : ℚ) (n : ℕ) :
    (x + y) ^ n = sumUpTo n (fun i => (binom n i : ℚ) * x ^ i * y ^ (n - i)) := by
  rw [add_pow, sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [binom_choose]
  ring

lemma eval_basis (N i : ℕ) (x : ℚ) (hi : i ≤ N) :
    evalPoly N (basis i) x = x ^ i := by
  unfold evalPoly
  induction N with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [sumUpTo, basis]
  | succ N ih =>
    rw [sumUpTo]
    by_cases h : i = N + 1
    · subst i
      have hz : sumUpTo N (fun j => basis (N + 1) j * x ^ j) = 0 := by
        calc
          _ = sumUpTo N (fun _ => 0) :=
            sum_congr N _ _ (fun j hj => by simp [basis, show j ≠ N + 1 by omega])
          _ = 0 := by rw [sum_range]; simp
      rw [hz]
      simp [basis]
    · rw [ih (by omega)]
      simp [basis, Ne.symm h]

lemma mul_eval (N : ℕ) (c : ℕ → ℚ) (k l : ℚ) :
    convMul N (fun f => evalPoly N f k) (fun f => evalPoly N f l) c =
      evalPoly N c (k * l) := by
  apply sum_congr
  intro i hi
  simp only [eval_basis N i k hi, eval_basis N i l hi, mul_pow]
  ring

lemma add_eval (N : ℕ) (c : ℕ → ℚ) (k l : ℚ) :
    convAdd N (fun f => evalPoly N f k) (fun f => evalPoly N f l) c =
      evalPoly N c (k + l) := by
  apply sum_congr
  intro n hn
  rw [binomial]
  congr 1
  apply sum_congr
  intro i hi
  simp only [eval_basis N i k (by omega), eval_basis N (n - i) l (by omega)]

lemma w_split (u m v : ℚ) (hm : m ≠ 0) : wGen u v = wGen u m * wGen m v := by
  unfold wGen
  calc
    u⁻¹ * v = u⁻¹ * v * 1 := by simp
    _ = (u⁻¹ * m) * (m⁻¹ * v) := by rw [← mul_inv_cancel₀ hm]; ring

lemma unit_mul (p : ℕ) (hp : IsEuclidPrime p) (x y : ℚ)
    (hx : IsPLocalUnit p x) (hy : IsPLocalUnit p y) : IsPLocalUnit p (x * y) := by
  rcases hx with ⟨a, b, ha, hb, hpa, hpb, rfl⟩
  rcases hy with ⟨c, d, hc, hd, hpc, hpd, rfl⟩
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_, ?_, ?_⟩
  · exact fun h => (hp.2 a c h).elim hpa hpc
  · rw [Nat.cast_mul]
    exact fun h => (hp.2 (b : ℤ) (d : ℤ) h).elim hpb hpd
  · rw [Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

lemma unit_inv (p : ℕ) (x : ℚ) (hx : IsPLocalUnit p x) : IsPLocalUnit p x⁻¹ := by
  rcases hx with ⟨a, b, ha, hb, hpa, hpb, rfl⟩
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  rw [inv_div]
  by_cases hs : 0 ≤ a
  · have he := Int.natAbs_of_nonneg hs
    have hq : (a.natAbs : ℚ) = (a : ℚ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun z : ℤ => (z : ℚ)) he
    exact ⟨(b : ℤ), a.natAbs, hb', hn, hpb, he ▸ hpa, by rw [hq]; simp⟩
  · have he := Int.ofNat_natAbs_of_nonpos (show a ≤ 0 by omega)
    have hq : (a.natAbs : ℚ) = -(a : ℚ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun z : ℤ => (z : ℚ)) he
    refine ⟨-(b : ℤ), a.natAbs, neg_ne_zero.mpr hb', hn, ?_, ?_, ?_⟩
    · simpa using hpb
    · simpa [he] using hpa
    · rw [hq]; simp

end OMA.P_mo_489771

open OMA.P_mo_489771

theorem OMA.solution : type_of% @OMA.S_mo_489771.main := by
  refine ⟨?_, ?_, ?_, ?_, mul_eval, add_eval, ?_, ?_⟩
  · intro u m v hu hm
    refine ⟨w_split u m v hm, fun n => ?_⟩
    rw [w_split u m v hm, mul_pow]
  · intro u m v
    have ht : tGen u v = tGen u m + tGen m v := by unfold tGen; ring
    exact ⟨ht, fun n => (congrArg (fun t => t ^ n) ht).trans (binomial _ _ n)⟩
  · intro u m₁ m₂ v hu hm₁ hm₂
    refine ⟨?_, ?_, ?_⟩
    · rw [← w_split m₁ m₂ v hm₂, ← w_split u m₁ v hm₁]
    · rw [← w_split u m₁ m₂ hm₁, ← w_split u m₂ v hm₂]
    · exact inv_mul_cancel₀ hu
  · intro u m₁ m₂ v
    unfold tGen
    exact ⟨by ring, by ring, sub_self _⟩
  · rw [mul_eval, add_eval]
    norm_num [evalPoly, sumUpTo, basis]
  · intro p hp
    have hp1 : ¬ (p : ℤ) ∣ (1 : ℤ) := fun h => by
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h
      have := hp.1
      omega
    refine ⟨⟨1, 1, by decide, by decide, hp1, hp1, by norm_num⟩,
      unit_mul p hp, unit_inv p, ?_⟩
    exact fun N c h x y hx hy => h (x * y) (unit_mul p hp x y hx hy)
