import Mathlib
import OMAStatements.S_mo_239503



/-!
# MathOverflow 239503: Number of solutions to $x_1x_2=x_3x_4\bmod n$

Source: https://mathoverflow.net/questions/239503
Credit: @YevhenDiachenko0

For a prime `p` the number of solutions of `x₁x₂ ≡ x₃x₄ (mod p)` in a box
`B = I₁ × I₂ × I₃ × I₄`, `I_i = [a_i, b_i] ∩ ℕ` with `a_i < b_i`, is
`|B|/p + O(√|B| log² p)`. The question asks whether the prime `p` can be replaced by a
composite `n` in this formula. `main` states the formula for composite `n`: there are a constant
`C` and a threshold `n₀` such that for every composite `n ≥ n₀` and every box the count differs
from `|B|/n` by at most `C √|B| (log n)²`. Conventions: a point `(x₁,x₂,x₃,x₄)` is stored as
`((x₁,x₂),(x₃,x₄))`; only boxes inside `[1,n]^4` are quantified over (`1 ≤ a_i < b_i ≤ n`), which
only weakens the claim. The post also wishes for coprimality side conditions and asks about a
heuristic argument; those parts are not formalized.
-/
namespace OMA.S_mo_239503

open Finset

private abbrev Quad (R : Type) := (R × R) × (R × R)

private def lhs {R : Type} [Mul R] (x : Quad R) : R := x.1.1 * x.1.2

private def rhs {R : Type} [Mul R] (x : Quad R) : R := x.2.1 * x.2.2

private abbrev Parity := {x : Quad (ZMod 2) // lhs x = rhs x}

private lemma parity_card : Fintype.card Parity = 10 := by decide

private def rep {n : ℕ} (z : ZMod n) : ℕ := if z.val = 0 then n else z.val

private lemma cast_rep {n : ℕ} [NeZero n] (z : ZMod n) : (rep z : ZMod n) = z := by
  by_cases h : z.val = 0
  · rw [rep, if_pos h, ZMod.natCast_self, (ZMod.val_eq_zero z).mp h]
  · rw [rep, if_neg h, ZMod.natCast_val, ZMod.cast_id]

private lemma rep_mem {n : ℕ} [NeZero n] (z : ZMod n) : rep z ∈ Icc 1 n := by
  have hz := ZMod.val_lt z
  have hn : n ≠ 0 := NeZero.ne n
  unfold rep
  split <;> simp only [mem_Icc] <;> omega

private lemma sol_lower (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (a b : Fin 4 → ℕ) (ha : a = fun _ => 1) (hb : b = fun _ => 2 * p) :
    10 * (p - 1)^3 ≤ (sol (2*p) a b).card := by
  classical
  subst a
  subst b
  have hcop : (2 : ℕ).Coprime p := by
    have he := (Nat.prime_two.coprime_iff_not_dvd (n := p)).2
    apply he
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (2*p) := ⟨by omega⟩
  let crt := ZMod.chineseRemainder hcop
  let lift (x : ZMod 2) (u : (ZMod p)ˣ) : ℕ := rep (crt.symm (x, (u : ZMod p)))
  have hc (x : ZMod 2) (u : (ZMod p)ˣ) :
      crt (lift x u : ZMod (2*p)) = (x, (u : ZMod p)) := by
    unfold lift
    rw [cast_rep, RingEquiv.apply_symm_apply]
  have hmem (x : ZMod 2) (u : (ZMod p)ˣ) : lift x u ∈ Icc 1 (2*p) := rep_mem _
  have hinjpair {x y : ZMod 2} {u v : (ZMod p)ˣ}
      (h : lift x u = lift y v) : x = y ∧ u = v := by
    have hh := congrArg (fun z : ℕ => crt (z : ZMod (2*p))) h
    rw [hc, hc] at hh
    exact ⟨congrArg Prod.fst hh, Units.ext (congrArg Prod.snd hh)⟩
  let img (x : Parity × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) : Quad ℕ :=
    ((lift x.1.val.1.1 x.2.1, lift x.1.val.1.2 x.2.2.1),
      (lift x.1.val.2.1 x.2.2.2, lift x.1.val.2.2 (x.2.2.2⁻¹ * (x.2.1 * x.2.2.1))))
  have imgmem (x) : img x ∈ sol (2*p) (fun _ => 1) (fun _ => 2*p) := by
    apply mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simp only [box, img, mem_product]
      exact ⟨⟨hmem _ _, hmem _ _⟩, hmem _ _, hmem _ _⟩
    · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
      apply crt.injective
      simp only [img, map_mul, hc]
      apply Prod.ext
      · exact x.1.property
      · simp only [Prod.snd_mul]
        rw [← Units.val_mul, ← Units.val_mul]
        congr 1
        simp
  let f (x : Parity × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :
      ↥(sol (2*p) (fun _ => 1) (fun _ => 2*p)) := ⟨img x, imgmem x⟩
  have hf : Function.Injective f := by
    intro x y h
    have he : img x = img y := congrArg Subtype.val h
    have h₁ := hinjpair (congrArg (fun z : Quad ℕ => z.1.1) he)
    have h₂ := hinjpair (congrArg (fun z : Quad ℕ => z.1.2) he)
    have h₃ := hinjpair (congrArg (fun z : Quad ℕ => z.2.1) he)
    have h₄ := hinjpair (congrArg (fun z : Quad ℕ => z.2.2) he)
    exact Prod.ext (Subtype.ext (Prod.ext (Prod.ext h₁.1 h₂.1) (Prod.ext h₃.1 h₄.1)))
      (Prod.ext h₁.2 (Prod.ext h₂.2 h₃.2))
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, parity_card, ZMod.card_units, Fintype.card_coe, pow_succ,
    pow_zero, one_mul, mul_assoc] using hh

theorem solution_proof : ¬ (∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 ≤ n → ¬ n.Prime → ∀ a b : Fin 4 → ℕ,
    (∀ i, 1 ≤ a i ∧ a i < b i ∧ b i ≤ n) →
    |((sol n a b).card : ℝ) - ((box a b).card : ℝ) / n|
      ≤ C * Real.sqrt ((box a b).card : ℝ) * (Real.log n) ^ 2) := by
  rintro ⟨C, n₀, hC⟩
  let c : ℝ := 1 / (100*(|C|+1))
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have ha : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ (2 : ℝ)‖ ≤ c * ‖x ^ (1 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).def hcpos
  have hn : ∀ᶠ n : ℕ in Filter.atTop, ‖Real.log n ^ (2 : ℝ)‖ ≤ c * ‖(n : ℝ) ^ (1 : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ha
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hn
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (100 + n₀ + N)
  set n := 2*p
  have hp100 : 100 ≤ p := by omega
  have hp2 : 2 < p := by omega
  have hnN : N ≤ n := by omega
  have hnc : ¬n.Prime := Nat.not_prime_mul (by decide) (by omega)
  let a : Fin 4 → ℕ := fun _ => 1
  let b : Fin 4 → ℕ := fun _ => n
  have hbox : (box a b).card = n^4 := by
    simp [box, a, b, Nat.card_Icc, pow_succ, mul_assoc]
  have hb := hC n (by omega) (by omega) hnc a b (by intro i; dsimp [a,b]; omega)
  have hsol : (10 : ℝ) * ((p:ℝ)-1)^3 ≤ (sol n a b).card := by
    have H := sol_lower p hprime hp2 a b rfl rfl
    have hh : (1 : ℕ) ≤ p := by omega
    exact_mod_cast H
  have hpn : (p:ℝ) ≥ 100 := by exact_mod_cast hp100
  have hnn : (n:ℝ) = 2*p := by simp [n]
  have hnpos : (0:ℝ) < n := by rw [hnn]; positivity
  have hl : (Real.log n)^2 ≤ c * n := by
    have H := hN n hnN
    rw [Real.rpow_one, Real.rpow_two] at H
    simpa only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnpos.le] using H
  rw [hbox, Nat.cast_pow, show (n:ℝ)^4 / n = (n:ℝ)^3 by field_simp,
      show Real.sqrt ((n:ℝ)^4) = (n:ℝ)^2 by rw [show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring,
        Real.sqrt_sq (sq_nonneg _)]] at hb
  have h₀ : (99/100*(p:ℝ)) ≤ (p:ℝ)-1 := by linarith
  have h₁ : (0 : ℝ) ≤ 99/100 * p := by positivity
  have hpow := pow_le_pow_left₀ h₁ h₀ 3
  have hlower : (1/10 : ℝ) * (n:ℝ)^3 ≤ |(sol n a b).card - (n:ℝ)^3| := by
    have hh : (0:ℝ) ≤ (p:ℝ)^3 := by positivity
    rw [hnn]
    exact le_trans (by nlinarith) (le_abs_self _)
  have hcoef : |C| * c ≤ 1/100 := by
    unfold c
    have hden : (0:ℝ) < 100 * (|C| + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ hden]
    ring_nf
    linarith
  have hu : C * (n:ℝ)^2 * (Real.log n)^2 ≤ (1/100 : ℝ) * (n:ℝ)^3 := by
    calc
      _ ≤ |C| * (n:ℝ)^2 * (Real.log n)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (sq_nonneg _)
      _ ≤ |C| * (n:ℝ)^2 * (c * n) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (|C| * c) * (n:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hfinal := hlower.trans (hb.trans hu)
  have hp3 : (0:ℝ) < (n:ℝ)^3 := pow_pos hnpos _
  linarith

end OMA.S_mo_239503

open OMA.S_mo_239503 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239503.main) := by
  exact solution_proof
