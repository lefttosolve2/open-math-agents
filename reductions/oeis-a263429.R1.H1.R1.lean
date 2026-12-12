import OMAReductions.R_oeis_a263429_R1

-- Reduction oeis-a263429.R1.H1.R1 of step oeis-a263429.R1.H1
-- Credit: @vovakirdan

/-!
# A harmonic criterion at the fifth prime power

For F(X) = (X+1)...(X+p-1), reflection gives F(-p) = F(0)
and F(-2p) = F(p). Combining the exact expansions at p, -p and
-2p with weights 2, -6, 1 kills the quadratic and cubic terms.
The quartic coefficient vanishes modulo p because X F reduces to
X^p-X. This yields a criterion valid for every prime p at least 7,
including those in the other residue class of the parent reduction.

The linear coefficient is (p-1)! times the harmonic sum. Its vanishing
modulo p^4 is equivalent to the original congruence modulo p^5.
Separate the base-two Wieferich primes from the remaining primes to
give two arithmetic tests on that one integer. Neither test assumes
any bound on the sizes of possible exceptional primes.
-/

namespace OMA.R_oeis_a263429_R1_H1_R1
open Polynomial Finset

section
variable {p : ℕ} [Fact p.Prime]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mse-2615963.R2.lean#L42-L50 (via LTS Wiki)
lemma split_field : (∏ x : (ZMod p), (X-C x)) = X^p-X := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hm : (X^p-X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  have roots : (X^p-X : (ZMod p)[X]).roots=univ.val := by simpa using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have card : (X^p-X : (ZMod p)[X]).roots.card=(X^p-X : (ZMod p)[X]).natDegree := by
    rw [roots,FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp]; simp
  have e := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm card
  rw [roots] at e
  exact e

theorem reduce_pochhammer :
    (ascPochhammer (ZMod p) p) = (X^p-X : (ZMod p)[X]) := by
  have prod_form (m : ℕ) :
      ascPochhammer (ZMod p) m = ∏ i ∈ range m, (X + C (i : ZMod p)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_right,prod_range_succ,ih]; simp
  rw [prod_form, ← split_field]
  apply Finset.prod_bij (fun (i : ℕ) _ => -(i : ZMod p))
  · simp
  · intro i hi j hj h
    have hh := congrArg ZMod.val (neg_injective h)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)] at hh
  · intro y _
    exact ⟨(-y).val,mem_range.mpr (ZMod.val_lt _),by simp⟩
  · intro i hi
    simp

lemma quartic_zero (hp : 7 ≤ p) :
    (p : ℤ) ∣ ((ascPochhammer ℤ (p-1)).comp (X+1)).coeff 4 := by
  rw [← coeff_X_mul, ← ascPochhammer_succ_left, Nat.sub_add_cancel (by omega)]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod p)) _ = 0
  rw [← coeff_map, ascPochhammer_map, reduce_pochhammer,coeff_sub,coeff_X_pow,coeff_X]
  simp [show 5 ≠ p by omega]

end

lemma reflection {p : ℕ} (h : Odd p) (x : ℤ) :
    ((ascPochhammer ℤ (p-1)).comp (X+1)).eval (-(p : ℤ)-x) =
      ((ascPochhammer ℤ (p-1)).comp (X+1)).eval x := by
  have he : Even (p-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at h; omega
  have hp := h.pos
  simp only [eval_comp,eval_add,eval_X,eval_one]
  rw [show -(p:ℤ)-x+1 = -((p:ℤ)-1+x) by ring,
      ascPochhammer_eval_neg_eq_descPochhammer, he.neg_one_pow, one_mul,
      descPochhammer_eval_eq_ascPochhammer, Int.ofNat_sub hp, Int.natCast_one]
  congr 1
  ring

lemma eval_prime {p : ℕ} (hp : 0 < p) :
    ((ascPochhammer ℤ (p-1)).comp (X+1)).eval (p : ℤ) =
      ((p-1).factorial : ℤ) * ((2*p-1).choose (p-1) : ℤ) := by
  simp only [eval_comp,eval_add,eval_X,eval_one]
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      show p+(p-1)=2*p-1 by omega]

lemma expand4 (F : ℤ[X]) (x : ℤ) :
    F.eval x = F.eval 0 + F.coeff 1*x + F.coeff 2*x^2 + F.coeff 3*x^3 +
      F.coeff 4*x^4 + F.divX.divX.divX.divX.divX.eval x*x^5 := by
  have step (G : ℤ[X]) : G.eval x = G.divX.eval x*x+G.coeff 0 := by
    have h := congrArg (Polynomial.eval x) (divX_mul_X_add G)
    simpa using h.symm
  have h0 := step F
  have h1 := step F.divX
  have h2 := step F.divX.divX
  have h3 := step F.divX.divX.divX
  have h4 := step F.divX.divX.divX.divX
  simp only [coeff_divX] at h1 h2 h3 h4
  rw [h0,h1,h2,h3,h4,← coeff_zero_eq_eval_zero]
  norm_num
  ring

lemma elimination (F : ℤ[X]) (x : ℤ)
    (h₀ : F.eval (-x) = F.eval 0) (h₂ : F.eval (-2*x) = F.eval x)
    (hc : x ∣ F.coeff 4) :
    x^5 ∣ 3*(F.eval x-F.eval 0-2*x*F.coeff 1) := by
  obtain ⟨w,hw⟩ := hc
  let T := F.divX.divX.divX.divX.divX
  have a := expand4 F x
  have b := expand4 F (-x)
  have c := expand4 F (-2*x)
  rw [h₀] at b
  rw [h₂] at c
  refine ⟨2*T.eval x + 6*T.eval (-x) - 32*T.eval (-2*x) + 12*w, ?_⟩
  unfold T
  linear_combination 2*a - 6*b + c + 12*x^4*hw

lemma wol_congruence {p : ℕ} (hp : p.Prime) (hg : 7 ≤ p) :
    let F := (ascPochhammer ℤ (p-1)).comp (X+1)
    (p : ℤ)^5 ∣ F.eval (p : ℤ) - F.eval 0 - 2*(p : ℤ)*F.coeff 1 := by
  intro F
  have h : Odd p := hp.odd_of_ne_two (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hcop : IsCoprime (p : ℤ) 3 := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mpr (by exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ p ∣ 3)).isCoprime
  apply (hcop.pow_left (m:=5)).dvd_of_dvd_mul_left
  apply elimination F (p:ℤ) _ _ (quartic_zero hg)
  · simpa only [sub_zero] using reflection h 0
  · rw [show -2*(p:ℤ) = -p-(p:ℤ) by ring]
    exact reflection h p

lemma first_coeff (m : ℕ) :
    ((ascPochhammer ℤ m).comp (X+1)).coeff 1 =
    (∑ i ∈ Icc 1 m, ((m.factorial / i : ℕ) : ℤ)) := by
  induction m with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp]
    let F := (ascPochhammer ℤ m).comp (X+1)
    have h₀ : F.coeff 0 = (m.factorial : ℤ) := by
      unfold F
      rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add,ascPochhammer_eval_one]
    rw [show (X+1+(m:ℤ[X]))=X+C ((m:ℤ)+1) by simp; ring,
      mul_add, coeff_add, coeff_mul_X, coeff_mul_C, h₀, ih, sum_Icc_succ_top (by omega)]
    rw [Nat.factorial_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos m), Finset.sum_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdiv := Nat.dvd_factorial (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    rw [Nat.mul_div_assoc _ hdiv]
    push_cast
    ring

theorem translated_test {p : ℕ} (hp : p.Prime) (hg : 7 ≤ p) :
    Nat.choose (2*p-1) (p-1) ≡ 1 [MOD p^5] ↔
      p^4 ∣ ∑ i ∈ Icc 1 (p-1), ((p-1).factorial/i) := by
  let h := ∑ i ∈ Icc 1 (p-1), ((p-1).factorial/i)
  let c := Nat.choose (2*p-1) (p-1)
  let a := (p-1).factorial
  have hc : IsCoprime ((p : ℤ)^5) (a : ℤ) :=
    (hp.coprime_factorial_of_lt (by omega : p-1<p)).isCoprime.pow_left
  have h₂ : IsCoprime ((p : ℤ)^5) 2 := by
    have hne : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast (hp.coprime_iff_not_dvd.mpr hne).isCoprime.pow_left (m:=5)
  have he := wol_congruence hp hg
  dsimp only at he
  rw [eval_prime hp.pos, eval_comp,eval_add,eval_X,eval_one,zero_add,ascPochhammer_eval_one,
    first_coeff, ← Nat.cast_sum] at he
  change (p : ℤ)^5 ∣ (a:ℤ)*c-a-2*p*(h:ℤ) at he
  rw [← Int.natCast_modEq_iff,Int.natCast_pow,Int.natCast_one,Int.modEq_iff_dvd]
  rw [← Int.natCast_dvd_natCast,Int.natCast_pow]
  change ((p:ℤ)^5 ∣ 1-(c:ℤ)) ↔ ((p:ℤ)^4 ∣ (h:ℤ))
  have hNZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have cancel : (p:ℤ)^5 ∣ (p:ℤ)*h ↔ (p:ℤ)^4 ∣ (h:ℤ) := by
    rw [show (p:ℤ)^5=p*(p:ℤ)^4 by ring, mul_dvd_mul_iff_left hNZ]
  constructor
  · intro hd
    apply cancel.mp
    apply h₂.dvd_of_dvd_mul_left
    have hd' := dvd_add he (dvd_mul_of_dvd_right hd (a:ℤ))
    rw [show (a:ℤ)*c-a-2*p*(h:ℤ)+a*(1-(c:ℤ)) = -(2*(p*h)) by ring, dvd_neg] at hd'
    exact hd'
  · intro hd
    apply hc.dvd_of_dvd_mul_left
    have hd' := dvd_add he (dvd_mul_of_dvd_right (cancel.mpr hd) 2)
    rw [show (a:ℤ)*c-a-2*p*(h:ℤ)+2*(p*h) = -(a*(1-(c:ℤ))) by ring, dvd_neg] at hd'
    exact hd'

/-- The non-Wieferich case. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p%4 = 1 → ¬ 2^(p-1) ≡ 1 [MOD p^2] →
    ¬ p^4 ∣ ∑ i ∈ Icc 1 (p-1), ((p-1).factorial/i)

/-- The simultaneous base-two Wieferich case. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p%4 = 1 → 2^(p-1) ≡ 1 [MOD p^2] →
    ¬ p^4 ∣ ∑ i ∈ Icc 1 (p-1), ((p-1).factorial/i)

theorem necessary (h : OMA.R_oeis_a263429_R1.H1) : H1 ∧ H2 := by
  constructor <;> intro p hp hg hm _ hd <;>
    exact h p hp (by omega) hm ((translated_test hp hg).mpr hd)

theorem main : H1 → H2 → OMA.R_oeis_a263429_R1.H1 := by
  intro ordinary special p hp hg hm h
  by_cases h5 : p=5
  · subst p
    exact (by decide : ¬ Nat.choose (2*5-1) (5-1) ≡ 1 [MOD 5^5]) h
  have he : 7 ≤ p := by omega
  have hh := (translated_test hp he).mp h
  by_cases hw : 2^(p-1) ≡ 1 [MOD p^2]
  · exact special p hp he hm hw hh
  · exact ordinary p hp he hm hw hh

end OMA.R_oeis_a263429_R1_H1_R1
