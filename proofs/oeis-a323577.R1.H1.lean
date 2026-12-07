import OMAReductions.R_oeis_a323577_R1
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace A323577ArtinProduct

open OMA.S_oeis_a323577

private theorem product_positive :
    ∃ C : ℝ, 0 < C ∧
      HasProd (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) C := by
  let correction (q : Nat.Primes) : ℝ :=
    1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))
  have lower (q : Nat.Primes) : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by
    exact_mod_cast q.property.two_le
  have den_pos (q : Nat.Primes) : 0 < ((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1) := by
    have h := lower q
    exact mul_pos (by linarith) (by linarith)
  have hseries : Summable (fun n : ℕ => 2 * (1 / (n : ℝ)^2)) :=
    ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)).mul_left 2
  have hsub : Summable (fun q : Nat.Primes => 2 * (1 / ((q : ℕ) : ℝ)^2)) :=
    hseries.comp_injective Subtype.val_injective
  have hs : Summable correction := by
    apply hsub.of_nonneg_of_le
    · exact fun q => one_div_nonneg.mpr (den_pos q).le
    · intro q
      let x : ℝ := ((q : ℕ) : ℝ)
      have hx : 2 ≤ x := lower q
      have hx0 : 0 < x := by linarith
      change 1/(x*(x-1)) ≤ 2*(1/x^2)
      rw [← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ (den_pos q) (pow_pos hx0 _)).mpr
      nlinarith [mul_nonneg hx0.le (show 0 ≤ x-2 by linarith)]
  have positive (q : Nat.Primes) : 0 < 1-correction q := by
    have h := lower q
    change 0 < 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ)-1))
    apply sub_pos.mpr
    apply (div_lt_iff₀ (den_pos q)).mpr
    nlinarith [mul_nonneg (show 0 ≤ ((q : ℕ) : ℝ) by positivity)
      (show 0 ≤ ((q : ℕ) : ℝ)-2 by linarith)]
  have logs : Summable (fun q : Nat.Primes => Real.log (1 - correction q)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  exact ⟨_, Real.exp_pos _, Real.hasProd_of_hasSum_log positive logs.hasSum⟩

private theorem classification (p : ℕ) :
    IsTerm p ↔ p.Prime ∧ orderOf (2 : ZMod p) = p-1 ∧ p%11=1 := by
  unfold IsTerm
  refine ⟨fun ⟨hp,ho,hn⟩ => ⟨hp,ho,?_⟩, fun ⟨hp,ho,hm⟩ => ⟨hp,ho,?_⟩⟩
  all_goals
    have hpos : 0 < p-1 := by have := hp.two_le; omega
    have root : IsPrimitiveRoot (2 : ZMod p) (p-1) := IsPrimitiveRoot.iff_orderOf.mpr ho
    have hpow : (2048 : ZMod p) = (2 : ZMod p)^11 := by norm_num
    have eq : orderOf (2048 : ZMod p) = p-1 ↔ (11 : ℕ).Coprime (p-1) := by
      rw [hpow, ← IsPrimitiveRoot.iff_orderOf]
      exact root.pow_iff_coprime hpos 11
    have bad : orderOf (2048 : ZMod p) ≠ p-1 ↔ 11 ∣ p-1 := by
      rw [ne_eq,eq,(by decide : Nat.Prime 11).coprime_iff_not_dvd,not_not]
  · have hdiv := bad.mp hn
    omega
  · apply bad.mpr
    omega

theorem result : OMA.R_oeis_a323577_R1.H1 :=
  ⟨product_positive, classification⟩

end A323577ArtinProduct

theorem OMA.solution : OMA.R_oeis_a323577_R1.H1 := A323577ArtinProduct.result
