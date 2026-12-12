import OMAReductions.R_erdos_689_R1_H4_R1
import Mathlib

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

section
namespace Erdos689
abbrev TripleEdge := ℕ × ℕ × ℕ
end Erdos689
end

section
open Filter
open scoped Topology BigOperators
namespace Erdos689
def switchedHits (S : Finset ℕ) (b : ℕ → ℕ) (m : ℕ) : ℕ :=
  (S.filter fun s => b s ≡ m [MOD s]).card
def manuscriptEdge (S : Finset ℕ) (b : ℕ → ℕ)
    (n : ℕ) (τ ell : ℝ) (e : TripleEdge) : Prop :=
  let W := ∏ s ∈ S, s
  e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧
  2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
  switchedHits S b (2 * e.1) = 0 ∧ switchedHits S b (2 * e.2.1) = 0 ∧
  τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + ell) * n ∧
  (∃ d q : ℕ, d ∣ W ∧ q.Prime ∧ e.1 = d * q) ∧
  (∃ d q : ℕ, d ∣ W ∧ q.Prime ∧ e.2.1 = 2 * d * q)
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
noncomputable def normalizedSwitchedFactor (s : ℕ) (exceptional : Bool) : ℝ :=
  if exceptional then
    1 - 2 / ((s : ℝ) - 1) ^ 2
  else
    1 - 3 / ((s : ℝ) - 1) ^ 2
theorem normalized_switched_factor_lower (s : ℕ) (exceptional : Bool) :
    1 - 3 / ((s : ℝ) - 1) ^ 2 ≤
      normalizedSwitchedFactor s exceptional := by
  cases exceptional with
  | false => simp [normalizedSwitchedFactor]
  | true =>
    change 1 - 3 / ((s : ℝ) - 1) ^ 2 ≤
      1 - 2 / ((s : ℝ) - 1) ^ 2
    have hnonnegative : (0 : ℝ) ≤ 1 / ((s : ℝ) - 1) ^ 2 := by positivity
    calc
      1 - 3 / ((s : ℝ) - 1) ^ 2 =
          1 - 3 * (1 / ((s : ℝ) - 1) ^ 2) := by ring
      _ ≤ 1 - 2 * (1 / ((s : ℝ) - 1) ^ 2) := by nlinarith
      _ = 1 - 2 / ((s : ℝ) - 1) ^ 2 := by ring
theorem normalized_switched_factor_upper (s : ℕ) (exceptional : Bool) :
    normalizedSwitchedFactor s exceptional ≤ 1 := by
  cases exceptional <;> simp [normalizedSwitchedFactor]
  all_goals positivity
theorem prime_support_totient_product (S : Finset ℕ)
    (hsupport : ∀ s ∈ S, s.Prime) :
    (∏ s ∈ S, s).totient = ∏ s ∈ S, (s - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hnotmem ih =>
    have hp : p.Prime := hsupport p (by simp)
    have hrest : ∀ s ∈ T, s.Prime := by
      intro s hs
      exact hsupport s (by simp [hs])
    have hnotdiv : ¬ p ∣ ∏ s ∈ T, s := by
      intro hdiv
      obtain ⟨s, hs, hdvd⟩ :=
        (hp.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp hdiv
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hrest s hs)).mp hdvd
      exact hnotmem (by simpa [heq] using hs)
    have hcoprime : p.Coprime (∏ s ∈ T, s) :=
      hp.coprime_iff_not_dvd.mpr hnotdiv
    rw [Finset.prod_insert hnotmem, Nat.totient_mul hcoprime,
      Nat.totient_prime hp, Finset.prod_insert hnotmem, ih hrest]
theorem prime_support_totient_real_product (S : Finset ℕ)
    (hsupport : ∀ s ∈ S, s.Prime) :
    (((∏ s ∈ S, s).totient : ℕ) : ℝ) =
      ∏ s ∈ S, ((s : ℝ) - 1) := by
  rw [prime_support_totient_product S hsupport]
  push_cast
  apply Finset.prod_congr rfl
  intro s hs
  simpa using Nat.cast_sub (R := ℝ) (hsupport s hs).one_le
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
noncomputable def labelFiberPrimeParameters (n z a d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun q =>
    q.Prime ∧ ∃ r ∈ Finset.Icc 1 n,
      r.Prime ∧ 2 * d * r = a * q + z
noncomputable def labelFiberSwitchedPrimeParameters
    (S : Finset ℕ) (b : ℕ → ℕ) (n z a d : ℕ) : Finset ℕ := by
  classical
  exact (labelFiberPrimeParameters n z a d).filter fun q =>
    switchedHits S b (2 * a * q) = 0 ∧
      switchedHits S b (2 * (a * q + z)) = 0
theorem manuscriptEdge_left_injective_on_label_fiber
    {S : Finset ℕ} {b : ℕ → ℕ} {n : ℕ} {τ ell : ℝ}
    (E : Finset TripleEdge) (z : ℕ)
    (hactual : ∀ e ∈ E, manuscriptEdge S b n τ ell e) :
    Set.InjOn (fun e : TripleEdge => e.1)
      (↑(E.filter fun e => e.2.2 = z) : Set TripleEdge) := by
  intro e he f hf hleft
  obtain ⟨heE, hez⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
  obtain ⟨hfE, hfz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
  change e.1 = f.1 at hleft
  have hlabel : e.2.2 = f.2.2 := hez.trans hfz.symm
  have herelation := (hactual e heE).2.1
  have hfrelation := (hactual f hfE).2.1
  have hright : e.2.1 = f.2.1 := by omega
  exact Prod.ext hleft (Prod.ext hright hlabel)
end Erdos689
end

section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
namespace ArithmeticFunction.IsMultiplicative
variable {R : Type*}
end ArithmeticFunction.IsMultiplicative
namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]
theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp
theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩
theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)
theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]
theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm
theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]
theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl
end Aux
end
end

section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset Real Nat Aux BoundingSieve
namespace SelbergSieve
variable (s : BoundingSieve)
def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - (BoundingSieve.nu (self := s)) p))
theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = (BoundingSieve.nu (self := s)) d * ∏ p ∈ d.primeFactors, 1/(1 - (BoundingSieve.nu (self := s)) p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]
section UpperBoundSieve
structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus
instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus
end UpperBoundSieve
section SieveLemmas
theorem selbergTerms_pos (l : ℕ) (hl : l ∣ (BoundingSieve.prodPrimes (self := s))) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ (BoundingSieve.prodPrimes (self := s)) := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]
theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  unfold selbergTerms
  arith_mult
theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : (BoundingSieve.nu (self := s)) l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * ((BoundingSieve.nu (self := s)) d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree (BoundingSieve.nu (self := s)) s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose!
  exact multiplicative_zero_of_zero_dvd (BoundingSieve.nu (self := s)) s.nu_mult hl hd_dvd
theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    ((BoundingSieve.nu (self := s)) d)⁻¹ = ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on _ (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * ((BoundingSieve.nu (self := s)) y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)
theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by
  calc
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => (SelbergSieve.selbergTerms s) x,
        Nat.sum_divisorsAntidiagonal' fun x _ => (SelbergSieve.selbergTerms s) x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ (BoundingSieve.totalMass (self := s)) * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus
end SieveLemmas
section LambdaSquared
def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0
theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg
theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        (BoundingSieve.nu (self := s)) d1 * w d1 * (BoundingSieve.nu (self := s)) d2 * w d2 * ((BoundingSieve.nu (self := s)) (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ (BoundingSieve.prodPrimes (self := s)) :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := s))) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1
theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (BoundingSieve.nu (self := s)) d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)), (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ (BoundingSieve.prodPrimes (self := s)) := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring
end LambdaSquared
end SelbergSieve
end
end

section
noncomputable section
open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega
open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
namespace SelbergSieve
variable (s : SelbergSieve)
@[simp] def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0
theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level
theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos
theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos
def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))) then
    ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
  else 0
theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]
theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ (SelbergSieve.level (self := s))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl
theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl
lemma sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1
theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if d ∣ l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0 := by
  by_cases h_dvd : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]

  apply symm
  rw [sum_mul_subst d (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans (((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction
theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k ^ 2 ≤ (SelbergSieve.level (self := s)) then
            (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) l (fun _ => if l^2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring
def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)
theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero
def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), upperMoebius_of_lambda_sq (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩
theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
        1 / (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l *
          (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form
theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), (if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos
lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd
private lemma _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) (hm : m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    k * m ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))) ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ↔
    (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1
theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k = d.gcd l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if k ∣ d then
            (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k ∣ d
          then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d*m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧
      Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring
theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]
end SelbergSieve
end
end

section
open Finset
open scoped ArithmeticFunction.omega
namespace Erdos689
theorem siftedSum_eq_parameter_card
    (s : SelbergSieve) (I : Finset ℕ) (F : ℕ → ℕ)
    (hsupport : s.support = I.image F)
    (hweights : ∀ x ∈ s.support,
      s.weights x = ((I.filter fun t => F t = x).card : ℝ)) :
    BoundingSieve.siftedSum (s := s.toBoundingSieve) =
      ((I.filter fun t => Nat.Coprime s.prodPrimes (F t)).card : ℝ) := by
  classical
  unfold BoundingSieve.siftedSum
  rw [hsupport]
  calc
    (∑ x ∈ I.image F,
      if Nat.Coprime s.prodPrimes x then s.weights x else 0) =
        ∑ x ∈ (I.image F).filter (Nat.Coprime s.prodPrimes),
          ((I.filter fun t => F t = x).card : ℝ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro x hx
            split_ifs with h
            · exact hweights x (hsupport.symm ▸ hx)
            · rfl
    _ = ((∑ x ∈ (I.image F).filter (Nat.Coprime s.prodPrimes),
          (I.filter fun t => F t = x).card : ℕ) : ℝ) := by
            norm_cast
    _ = ((I.filter fun t => Nat.Coprime s.prodPrimes (F t)).card : ℝ) := by
            rw [Finset.sum_card_fiberwise_eq_card_filter]
            apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
            ext t
            simp only [Finset.mem_filter]
            constructor
            · intro h
              exact ⟨h.1, h.2.2⟩
            · intro h
              exact ⟨h.1, ⟨Finset.mem_image_of_mem F h.1, h.2⟩⟩
theorem large_prime_pair_card_le_parameter_sifted
    (s : SelbergSieve) (I : Finset ℕ) (f g : ℕ → ℕ) (z : ℕ)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → p ≤ z) :
    ((I.filter fun t =>
      (f t).Prime ∧ (g t).Prime ∧ z < f t ∧ z < g t).card : ℝ) ≤
      ((I.filter fun t => Nat.Coprime s.prodPrimes (f t * g t)).card : ℝ) := by
  exact_mod_cast Finset.card_le_card (by
    intro t ht
    obtain ⟨hI, hf, hg, hzf, hzg⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨hI, Nat.Coprime.mul_right ?_ ?_⟩
    · rw [Nat.coprime_comm, hf.coprime_iff_not_dvd]
      intro hdiv
      exact Nat.not_lt_of_ge (hsmall (f t) hf hdiv) hzf
    · rw [Nat.coprime_comm, hg.coprime_iff_not_dvd]
      intro hdiv
      exact Nat.not_lt_of_ge (hsmall (g t) hg hdiv) hzg)
end Erdos689
end

section
open Finset
namespace Erdos689
noncomputable def twoRootSelbergWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)
noncomputable def twoRootSelbergDenominator (M z : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ (Finset.Icc 1 z).filter
    (fun d => Squarefree d ∧ Nat.Coprime d M), twoRootSelbergWeight d
theorem twoRootSelbergWeight_pos_of_coprime_even {M d : ℕ}
    (hM : 2 ∣ M) (hd : Nat.Coprime d M) :
    0 < twoRootSelbergWeight d := by
  unfold twoRootSelbergWeight
  apply Finset.prod_pos
  intro p hp
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hd2 : Nat.Coprime d 2 := Nat.Coprime.coprime_dvd_right hM hd
  have hnot2 : ¬ 2 ∣ d :=
    Nat.prime_two.coprime_iff_not_dvd.mp hd2.symm
  have hpne : p ≠ 2 := by
    intro heq
    apply hnot2
    simpa [heq] using hpd
  have hplt : 2 < p := by
    have hple := hpprime.two_le
    omega
  apply div_pos (by norm_num)
  exact sub_pos.mpr (by exact_mod_cast hplt)
theorem twoRootSelbergDenominator_nonneg {M : ℕ} (hM : 2 ∣ M)
    (z : ℕ) :
    0 ≤ twoRootSelbergDenominator M z := by
  classical
  unfold twoRootSelbergDenominator
  apply Finset.sum_nonneg
  intro d hd
  exact (twoRootSelbergWeight_pos_of_coprime_even hM
    (Finset.mem_filter.mp hd).2.2).le
theorem twoRootSelbergDenominator_pos {M z : ℕ} (hM : 2 ∣ M)
    (hz : 1 ≤ z) :
    0 < twoRootSelbergDenominator M z := by
  classical
  unfold twoRootSelbergDenominator
  apply Finset.sum_pos
  · intro d hd
    exact twoRootSelbergWeight_pos_of_coprime_even hM
      (Finset.mem_filter.mp hd).2.2
  · refine ⟨1, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hz⟩
    · exact IsUnit.squarefree (isUnit_one : IsUnit (1 : ℕ))
    · exact Nat.coprime_one_left M
end Erdos689
end

section
open Finset
namespace Erdos689
theorem divisor_antidiagonals_pairwise_disjoint (U : Finset ℕ) :
    (U : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
  intro m hm n hn hmn
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hy' := (Nat.mem_divisorsAntidiagonal.mp hy).1
  exact hmn (hx'.symm.trans hy')
theorem card_divisors_antidiagonal_eq (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]
theorem coprime_product_parameters_subset_antidiagonals (L M : ℕ) :
    (((Finset.Icc 1 L).filter fun a => Nat.Coprime a M).product
      ((Finset.Icc 1 L).filter fun a => Nat.Coprime a M)) ⊆
        (((Finset.Icc 1 (L ^ 2)).filter fun m => Nat.Coprime m M).biUnion
          Nat.divisorsAntidiagonal) := by
  intro x hx
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
  obtain ⟨haI, haM⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbI, hbM⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha1, haL⟩ := Finset.mem_Icc.mp haI
  obtain ⟨hb1, hbL⟩ := Finset.mem_Icc.mp hbI
  have habpos : 0 < x.1 * x.2 := Nat.mul_pos (by omega) (by omega)
  apply Finset.mem_biUnion.mpr
  refine ⟨x.1 * x.2, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, haM.mul_left hbM⟩
    simpa [pow_two] using Nat.mul_le_mul haL hbL
  · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by omega⟩
theorem coprime_harmonic_sq_le_divisor_sum (L M : ℕ) :
    (∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a M),
      (a : ℝ)⁻¹) ^ 2 ≤
      ∑ m ∈ (Finset.Icc 1 (L ^ 2)).filter (fun m => Nat.Coprime m M),
        (m.divisors.card : ℝ) / m := by
  classical
  let T := (Finset.Icc 1 L).filter fun a => Nat.Coprime a M
  let U := (Finset.Icc 1 (L ^ 2)).filter fun m => Nat.Coprime m M
  change (∑ a ∈ T, (a : ℝ)⁻¹) ^ 2 ≤
    ∑ m ∈ U, (m.divisors.card : ℝ) / m
  calc
    (∑ a ∈ T, (a : ℝ)⁻¹) ^ 2 =
        ∑ x ∈ T.product T, ((x.1 * x.2 : ℕ) : ℝ)⁻¹ := by
          rw [pow_two, Finset.sum_mul_sum]
          rw [← Finset.sum_product' T T
            (fun a b : ℕ => (a : ℝ)⁻¹ * (b : ℝ)⁻¹)]
          apply Finset.sum_congr rfl
          intro x hx
          simp [Nat.cast_mul, mul_comm]
    _ ≤ ∑ x ∈ U.biUnion Nat.divisorsAntidiagonal,
        ((x.1 * x.2 : ℕ) : ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact coprime_product_parameters_subset_antidiagonals L M
          · intro x hx hnot
            positivity
    _ = ∑ m ∈ U, (m.divisors.card : ℝ) / m := by
          rw [Finset.sum_biUnion (divisor_antidiagonals_pairwise_disjoint U)]
          apply Finset.sum_congr rfl
          intro m hm
          calc
            (∑ x ∈ m.divisorsAntidiagonal,
              ((x.1 * x.2 : ℕ) : ℝ)⁻¹) =
                ∑ _x ∈ m.divisorsAntidiagonal, (m : ℝ)⁻¹ := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
            _ = (m.divisors.card : ℝ) / m := by
                  simp [card_divisors_antidiagonal_eq, div_eq_mul_inv]
end Erdos689
end

section
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1
def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b
namespace CompletelyMultiplicative
open ArithmeticFunction
theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩
theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]
end CompletelyMultiplicative
theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]
theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dif_neg hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    constructor; constructor
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dif_pos hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dif_neg hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dif_pos hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp]
    · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h
open ArithmeticFunction
end Sieve
end
end

section
open Finset
open scoped ArithmeticFunction.Omega
namespace Erdos689
noncomputable def twoRootDivisorMajorant : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else
    (2 : ℝ) ^ ArithmeticFunction.cardFactors n / (n : ℝ), by simp⟩
theorem twoRootDivisorMajorant_apply {n : ℕ} (hn : n ≠ 0) :
    twoRootDivisorMajorant n =
      (2 : ℝ) ^ ArithmeticFunction.cardFactors n / (n : ℝ) := by
  simp [twoRootDivisorMajorant, hn]
theorem twoRootDivisorMajorant_nonneg (n : ℕ) :
    0 ≤ twoRootDivisorMajorant n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [twoRootDivisorMajorant_apply hn]
    positivity
theorem twoRootDivisorMajorant_completelyMultiplicative :
    Sieve.CompletelyMultiplicative twoRootDivisorMajorant := by
  constructor
  · simp [twoRootDivisorMajorant]
  · intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [twoRootDivisorMajorant, ha, hb, Nat.mul_ne_zero ha hb,
      ArithmeticFunction.cardFactors_mul ha hb, pow_add, Nat.cast_mul]
    ring
theorem twoRootDivisorMajorant_prime {p : ℕ} (hp : p.Prime) :
    twoRootDivisorMajorant p = (2 : ℝ) / p := by
  simp [twoRootDivisorMajorant, hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
theorem divisor_exponent_succ_le_two_pow (k : ℕ) :
    k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      omega
theorem card_divisors_le_two_pow_cardFactors {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors n := by
  rw [Nat.card_divisors hn, ArithmeticFunction.cardFactors_eq_sum_factorization]
  change (∏ p ∈ n.primeFactors, (n.factorization p + 1)) ≤
    2 ^ (∑ p ∈ n.primeFactors, n.factorization p)
  rw [← Finset.prod_pow_eq_pow_sum]
  gcongr with p hp
  exact divisor_exponent_succ_le_two_pow (n.factorization p)
theorem divisor_weight_le_twoRootDivisorMajorant {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ℝ) / n ≤ twoRootDivisorMajorant n := by
  rw [twoRootDivisorMajorant_apply hn]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast card_divisors_le_two_pow_cardFactors hn
  · exact_mod_cast Nat.zero_le n
theorem twoRootDivisorMajorant_prime_lt_one {M p : ℕ}
    (hM : 2 ∣ M) (hp : p.Prime) (hpM : Nat.Coprime p M) :
    twoRootDivisorMajorant p < 1 := by
  rw [twoRootDivisorMajorant_prime hp]
  have hp2 : Nat.Coprime p 2 := Nat.Coprime.coprime_dvd_right hM hpM
  have hpne : p ≠ 2 := by
    intro heq
    subst p
    norm_num at hp2
  have hpgreater : 2 < p := by
    have hple := hp.two_le
    omega
  apply (div_lt_one (by exact_mod_cast hp.pos)).mpr
  exact_mod_cast hpgreater
theorem twoRootSelbergWeight_eq_geometric_majorant {M d : ℕ}
    (hM : 2 ∣ M) (hdsquare : Squarefree d) (hdM : Nat.Coprime d M) :
    twoRootSelbergWeight d =
      twoRootDivisorMajorant d *
        ∏ p ∈ d.primeFactors,
          1 / (1 - twoRootDivisorMajorant p) := by
  have hmajorant := twoRootDivisorMajorant_completelyMultiplicative
  have hdproduct : twoRootDivisorMajorant d =
      ∏ p ∈ d.primeFactors, twoRootDivisorMajorant p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hdsquare]
    exact hmajorant.isMultiplicative.map_prod_of_subset_primeFactors
      _ _ (Finset.Subset.refl _)
  rw [hdproduct, ← Finset.prod_mul_distrib]
  unfold twoRootSelbergWeight
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpM : Nat.Coprime p M := Nat.Coprime.coprime_dvd_left hpd hdM
  have hplt := twoRootDivisorMajorant_prime_lt_one hM hpprime hpM
  rw [twoRootDivisorMajorant_prime hpprime] at hplt ⊢
  have hpzero : (p : ℝ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
  have hpdiff : (p : ℝ) - 2 ≠ 0 := by
    have hppos : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
    intro heq
    have hptwo : (p : ℝ) = 2 := by linarith
    rw [hptwo] at hplt
    norm_num at hplt
  field_simp [hpzero, hpdiff]
theorem twoRootSelbergWeight_ge_prime_power_fiber {M d : ℕ} (z : ℕ)
    (hM : 2 ∣ M) (hz : z ≠ 0)
    (hdsquare : Squarefree d) (hdM : Nat.Coprime d M) :
    (∑ m ∈ (d ^ z).divisors.filter (fun m => d ∣ m),
      twoRootDivisorMajorant m) ≤ twoRootSelbergWeight d := by
  rw [← Sieve.prod_factors_sum_pow_compMult z hz
    twoRootDivisorMajorant twoRootDivisorMajorant_completelyMultiplicative
    d hdsquare]
  rw [twoRootSelbergWeight_eq_geometric_majorant hM hdsquare hdM]
  apply Sieve.prod_factors_one_div_compMult_ge z twoRootDivisorMajorant
    twoRootDivisorMajorant_completelyMultiplicative
    twoRootDivisorMajorant_nonneg d hdsquare
  intro p hp hpd
  exact twoRootDivisorMajorant_prime_lt_one hM hp
    (Nat.Coprime.coprime_dvd_left hpd hdM)
theorem squarefree_radical_power_fibers_pairwise_disjoint
    (T : Finset ℕ) (z : ℕ) (hz : z ≠ 0)
    (hT : ∀ d ∈ T, Squarefree d) :
    (T : Set ℕ).PairwiseDisjoint
      (fun d => (d ^ z).divisors.filter (fun m => d ∣ m)) := by
  intro d hd e he hde
  apply Finset.disjoint_left.mpr
  intro m hmd hme
  obtain ⟨hmddiv, hdm⟩ := Finset.mem_filter.mp hmd
  obtain ⟨hmediv, hem⟩ := Finset.mem_filter.mp hme
  have hmpowd : m ∣ d ^ z := (Nat.mem_divisors.mp hmddiv).1
  have hmpowe : m ∣ e ^ z := (Nat.mem_divisors.mp hmediv).1
  have hde' : d ∣ e :=
    (Squarefree.dvd_pow_iff_dvd (hT d hd) hz).mp (hdm.trans hmpowe)
  have hed' : e ∣ d :=
    (Squarefree.dvd_pow_iff_dvd (hT e he) hz).mp (hem.trans hmpowd)
  exact hde (Nat.dvd_antisymm hde' hed')
theorem coprime_parameters_subset_squarefree_radical_fibers
    (M z : ℕ) :
    ((Finset.Icc 1 z).filter (fun m => Nat.Coprime m M)) ⊆
      (((Finset.Icc 1 z).filter
        (fun d => Squarefree d ∧ Nat.Coprime d M)).biUnion
          (fun d => (d ^ z).divisors.filter (fun m => d ∣ m))) := by
  intro m hm
  obtain ⟨hminterval, hmM⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmpos, hmz⟩ := Finset.mem_Icc.mp hminterval
  have hmne : m ≠ 0 := by omega
  let d : ℕ := ∏ p ∈ m.primeFactors, p
  have hdpos : 0 < d := by
    dsimp [d]
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hdsquare : Squarefree d := by
    dsimp [d]
    exact Sieve.prodDistinctPrimes_squarefree m.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hdm : d ∣ m := by
    dsimp [d]
    exact Nat.prod_primeFactors_dvd m
  have hdz : d ≤ z := (Nat.le_of_dvd hmpos hdm).trans hmz
  have hdM : Nat.Coprime d M := Nat.Coprime.coprime_dvd_left hdm hmM
  have hmpowself : m ∣ d ^ m := by
    simpa [d] using Nat.dvd_prod_primeFactors_pow_self hmne
  have hmpowz : m ∣ d ^ z := hmpowself.trans (pow_dvd_pow d hmz)
  apply Finset.mem_biUnion.mpr
  refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hdpos, hdz⟩, hdsquare, hdM⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨hmpowz, pow_ne_zero _ (Nat.ne_of_gt hdpos)⟩, hdm⟩
theorem divisor_sum_le_twoRootSelbergDenominator (M z : ℕ)
    (hM : 2 ∣ M) :
    (∑ m ∈ (Finset.Icc 1 z).filter (fun m => Nat.Coprime m M),
      (m.divisors.card : ℝ) / m) ≤ twoRootSelbergDenominator M z := by
  classical
  by_cases hz : z = 0
  · simp [hz, twoRootSelbergDenominator]
  let T := (Finset.Icc 1 z).filter
    (fun d => Squarefree d ∧ Nat.Coprime d M)
  have hTsquare : ∀ d ∈ T, Squarefree d := by
    intro d hd
    exact (Finset.mem_filter.mp hd).2.1
  have hdisjoint := squarefree_radical_power_fibers_pairwise_disjoint
    T z hz hTsquare
  calc
    (∑ m ∈ (Finset.Icc 1 z).filter (fun m => Nat.Coprime m M),
      (m.divisors.card : ℝ) / m) ≤
        ∑ m ∈ (Finset.Icc 1 z).filter (fun m => Nat.Coprime m M),
          twoRootDivisorMajorant m := by
            apply Finset.sum_le_sum
            intro m hm
            have hmpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            exact divisor_weight_le_twoRootDivisorMajorant (by omega)
    _ ≤ ∑ d ∈ T, ∑ m ∈ (d ^ z).divisors.filter (fun m => d ∣ m),
          twoRootDivisorMajorant m := by
            rw [← Finset.sum_biUnion hdisjoint]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact coprime_parameters_subset_squarefree_radical_fibers M z
            · intro m hm hnot
              exact twoRootDivisorMajorant_nonneg m
    _ ≤ ∑ d ∈ T, twoRootSelbergWeight d := by
            apply Finset.sum_le_sum
            intro d hd
            obtain ⟨hdinterval, hdsquare, hdM⟩ := Finset.mem_filter.mp hd
            exact twoRootSelbergWeight_ge_prime_power_fiber z hM hz
              hdsquare hdM
    _ = twoRootSelbergDenominator M z := rfl
theorem coprime_harmonic_sq_le_twoRootSelbergDenominator (L M : ℕ)
    (hM : 2 ∣ M) :
    (∑ a ∈ (Finset.Icc 1 L).filter (fun a => Nat.Coprime a M),
      (a : ℝ)⁻¹) ^ 2 ≤ twoRootSelbergDenominator M (L ^ 2) := by
  exact (coprime_harmonic_sq_le_divisor_sum L M).trans
    (divisor_sum_le_twoRootSelbergDenominator M (L ^ 2) hM)
end Erdos689
end

section
open Finset
namespace Erdos689
def coprimeResidueBlock (M k : ℕ) : Finset ℕ :=
  (Finset.Ico (k * M) ((k + 1) * M)).filter (fun n => Nat.Coprime n M)
theorem coprimeResidueBlock_card (M k : ℕ) :
    (coprimeResidueBlock M k).card = M.totient := by
  simpa [coprimeResidueBlock, Nat.coprime_comm, Nat.add_mul] using
    Nat.filter_coprime_Ico_eq_totient M (k * M)
theorem coprimeResidueBlocks_pairwise_disjoint (M K : ℕ) :
    ((Finset.range K) : Set ℕ).PairwiseDisjoint (coprimeResidueBlock M) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro n hni hnj
  have hni' := Finset.mem_Ico.mp
    (Finset.mem_filter.mp hni).1
  have hnj' := Finset.mem_Ico.mp
    (Finset.mem_filter.mp hnj).1
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hbound := Nat.mul_le_mul_right M (show i + 1 ≤ j by omega)
    omega
  · have hbound := Nat.mul_le_mul_right M (show j + 1 ≤ i by omega)
    omega
theorem coprimeResidueBlock_pos {M k n : ℕ} (hM : 2 ≤ M)
    (hn : n ∈ coprimeResidueBlock M k) :
    0 < n := by
  have hcoprime := (Finset.mem_filter.mp hn).2
  by_contra hnonpositive
  have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnonpositive
  subst n
  have hMone : M = 1 := by simpa using hcoprime
  omega
theorem coprimeResidueBlock_harmonic_lower (M k : ℕ) (hM : 2 ≤ M) :
    (M.totient : ℝ) / (((k + 1) * M : ℕ) : ℝ) ≤
      ∑ n ∈ coprimeResidueBlock M k, (n : ℝ)⁻¹ := by
  calc
    (M.totient : ℝ) / (((k + 1) * M : ℕ) : ℝ) =
        ∑ _n ∈ coprimeResidueBlock M k,
          ((((k + 1) * M : ℕ) : ℝ))⁻¹ := by
            simp [coprimeResidueBlock_card, div_eq_mul_inv]
    _ ≤ ∑ n ∈ coprimeResidueBlock M k, (n : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          have hnpos : (0 : ℝ) < n := by
            exact_mod_cast coprimeResidueBlock_pos hM hn
          have hnupper : (n : ℝ) ≤ (((k + 1) * M : ℕ) : ℝ) := by
            exact_mod_cast
              (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2.le
          exact inv_anti₀ hnpos hnupper
theorem coprimeResidueBlocks_subset_coprime_interval (M L : ℕ)
    (hM : 2 ≤ M) :
    ((Finset.range (L / M)).biUnion (coprimeResidueBlock M)) ⊆
      (Finset.Icc 1 L).filter (fun n => Nat.Coprime n M) := by
  intro n hn
  obtain ⟨k, hk, hnblock⟩ := Finset.mem_biUnion.mp hn
  have hklt := Finset.mem_range.mp hk
  have hninterval := (Finset.mem_filter.mp hnblock).1
  have hncoprime := (Finset.mem_filter.mp hnblock).2
  have hnpos := coprimeResidueBlock_pos hM hnblock
  have hblockupper := (Finset.mem_Ico.mp hninterval).2
  have hblocksbound := Nat.mul_le_mul_right M
    (show k + 1 ≤ L / M by omega)
  have hfloorbound := Nat.div_mul_le_self L M
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hnpos, by omega⟩, hncoprime⟩
theorem coprime_harmonic_ge_totient_mul_harmonic (M L : ℕ)
    (hM : 2 ≤ M) :
    ((M.totient : ℝ) / M) * (harmonic (L / M) : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 L).filter (fun n => Nat.Coprime n M),
        (n : ℝ)⁻¹ := by
  classical
  let K := L / M
  have hseries : (harmonic K : ℝ) =
      ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ))⁻¹ := by
    unfold harmonic
    push_cast
    rfl
  have hdisjoint := coprimeResidueBlocks_pairwise_disjoint M K
  calc
    ((M.totient : ℝ) / M) * (harmonic (L / M) : ℝ) =
        ∑ k ∈ Finset.range K,
          (M.totient : ℝ) / (((k + 1) * M : ℕ) : ℝ) := by
            change ((M.totient : ℝ) / M) * (harmonic K : ℝ) = _
            rw [hseries, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            push_cast
            field_simp
    _ ≤ ∑ k ∈ Finset.range K,
          ∑ n ∈ coprimeResidueBlock M k, (n : ℝ)⁻¹ := by
            apply Finset.sum_le_sum
            intro k hk
            exact coprimeResidueBlock_harmonic_lower M k hM
    _ = ∑ n ∈ (Finset.range K).biUnion (coprimeResidueBlock M),
          (n : ℝ)⁻¹ := (Finset.sum_biUnion hdisjoint).symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 L).filter (fun n => Nat.Coprime n M),
          (n : ℝ)⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact coprimeResidueBlocks_subset_coprime_interval M L hM
            · intro n hn hnot
              positivity
theorem coprime_harmonic_ge_totient_mul_log (M L : ℕ)
    (hM : 2 ≤ M) :
    ((M.totient : ℝ) / M) * Real.log ((L / M + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 L).filter (fun n => Nat.Coprime n M),
        (n : ℝ)⁻¹ := by
  have hfactor : 0 ≤ (M.totient : ℝ) / M := by positivity
  exact (mul_le_mul_of_nonneg_left (log_add_one_le_harmonic (L / M))
    hfactor).trans (coprime_harmonic_ge_totient_mul_harmonic M L hM)
theorem twoRootSelbergDenominator_ge_totient_log_sq (M L : ℕ)
    (hMeven : 2 ∣ M) (hM : 2 ≤ M) :
    (((M.totient : ℝ) / M) ^ 2) *
        (Real.log ((L / M + 1 : ℕ) : ℝ)) ^ 2 ≤
      twoRootSelbergDenominator M (L ^ 2) := by
  have hlog_nonneg : 0 ≤ Real.log ((L / M + 1 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.le_add_left 1 (L / M)
  have hfactor_nonneg : 0 ≤ (M.totient : ℝ) / M := by positivity
  have hblock := coprime_harmonic_ge_totient_mul_log M L hM
  have hsquare := pow_le_pow_left₀
    (mul_nonneg hfactor_nonneg hlog_nonneg) hblock 2
  calc
    (((M.totient : ℝ) / M) ^ 2) *
        (Real.log ((L / M + 1 : ℕ) : ℝ)) ^ 2 =
      (((M.totient : ℝ) / M) *
        Real.log ((L / M + 1 : ℕ) : ℝ)) ^ 2 := by ring
    _ ≤ (∑ n ∈ (Finset.Icc 1 L).filter (fun n => Nat.Coprime n M),
        (n : ℝ)⁻¹) ^ 2 := hsquare
    _ ≤ twoRootSelbergDenominator M (L ^ 2) :=
      coprime_harmonic_sq_le_twoRootSelbergDenominator L M hMeven
end Erdos689
end

section
namespace Erdos689
theorem selberg_double_lcm_sum_le_fourth_power (z : ℕ) :
    (∑ d ∈ Finset.Icc 1 z,
      ∑ e ∈ Finset.Icc 1 z, Nat.lcm d e) ≤ z ^ 4 := by
  calc
    (∑ d ∈ Finset.Icc 1 z,
      ∑ e ∈ Finset.Icc 1 z, Nat.lcm d e) ≤
        ∑ _d ∈ Finset.Icc 1 z,
          ∑ _e ∈ Finset.Icc 1 z, z ^ 2 := by
            apply Finset.sum_le_sum
            intro d hd
            obtain ⟨hdpos, hdz⟩ := Finset.mem_Icc.mp hd
            apply Finset.sum_le_sum
            intro e he
            obtain ⟨hepos, hez⟩ := Finset.mem_Icc.mp he
            have hproduct : 0 < d * e := Nat.mul_pos hdpos hepos
            have hlcm : Nat.lcm d e ≤ d * e :=
              Nat.le_of_dvd hproduct (Nat.lcm_dvd
                (dvd_mul_right d e) (dvd_mul_left e d))
            calc
              Nat.lcm d e ≤ d * e := hlcm
              _ ≤ z * z := Nat.mul_le_mul hdz hez
              _ = z ^ 2 := by ring
    _ = z ^ 4 := by simp [pow_succ]; ring
theorem selberg_two_variable_remainder_le_fourth_power
    (z : ℕ) (weights remainder : ℕ → ℝ)
    (hweights : ∀ d : ℕ, |weights d| ≤ 1)
    (hremainder : ∀ d : ℕ, |remainder d| ≤ (d : ℝ)) :
    (∑ d ∈ Finset.Icc 1 z,
      ∑ e ∈ Finset.Icc 1 z,
        |weights d * weights e * remainder (Nat.lcm d e)|) ≤
      (z : ℝ) ^ 4 := by
  calc
    (∑ d ∈ Finset.Icc 1 z,
      ∑ e ∈ Finset.Icc 1 z,
        |weights d * weights e * remainder (Nat.lcm d e)|) ≤
        ∑ d ∈ Finset.Icc 1 z,
          ∑ e ∈ Finset.Icc 1 z, (Nat.lcm d e : ℝ) := by
            apply Finset.sum_le_sum
            intro d hd
            apply Finset.sum_le_sum
            intro e he
            have hproduct : |weights d * weights e| ≤ (1 : ℝ) := by
              rw [abs_mul]
              nlinarith [abs_nonneg (weights d), abs_nonneg (weights e),
                hweights d, hweights e]
            rw [abs_mul]
            calc
              |weights d * weights e| * |remainder (Nat.lcm d e)| ≤
                  1 * |remainder (Nat.lcm d e)| :=
                mul_le_mul_of_nonneg_right hproduct (abs_nonneg _)
              _ ≤ (Nat.lcm d e : ℝ) := by
                simpa using hremainder (Nat.lcm d e)
    _ = ((∑ d ∈ Finset.Icc 1 z,
          ∑ e ∈ Finset.Icc 1 z, Nat.lcm d e : ℕ) : ℝ) := by
            norm_cast
    _ ≤ (z : ℝ) ^ 4 := by
          exact_mod_cast selberg_double_lcm_sum_le_fourth_power z
end Erdos689
end

section
open Finset
namespace Erdos689
def residueRootParameters (N h : ℕ) (roots : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter fun t => t % h ∈ roots
theorem parameter_residue_fiber_card (N h r : ℕ)
    (hh : 0 < h) (hr : r < h) :
    ((Finset.range N).filter fun t => t % h = r).card =
      N / h + if r < N % h then 1 else 0 := by
  have hcount := Nat.count_modEq_card N hh r
  rw [Nat.count_eq_card_filter_range] at hcount
  have hmod : r % h = r := Nat.mod_eq_of_lt hr
  simpa [Nat.ModEq, hmod] using hcount
theorem residueRootParameters_card_eq (N h : ℕ) (roots : Finset ℕ)
    (hh : 0 < h) (hroots : roots ⊆ Finset.range h) :
    (residueRootParameters N h roots).card =
      roots.card * (N / h) +
        (roots.filter fun r => r < N % h).card := by
  classical
  unfold residueRootParameters
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) roots
    (fun t => t % h)]
  calc
    (∑ r ∈ roots, ((Finset.range N).filter fun t => t % h = r).card) =
        ∑ r ∈ roots, (N / h + if r < N % h then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro r hr
          exact parameter_residue_fiber_card N h r hh
            (Finset.mem_range.mp (hroots hr))
    _ = roots.card * (N / h) +
          (roots.filter fun r => r < N % h).card := by
            simp [Finset.sum_add_distrib]
noncomputable def residueRootRemainder
    (N h : ℕ) (roots : Finset ℕ) : ℝ :=
  ((residueRootParameters N h roots).card : ℝ) -
    (N : ℝ) * (roots.card : ℝ) / (h : ℝ)
theorem residueRootRemainder_abs_le_card (N h : ℕ) (roots : Finset ℕ)
    (hh : 0 < h) (hroots : roots ⊆ Finset.range h) :
    |residueRootRemainder N h roots| ≤ (roots.card : ℝ) := by
  have hhreal : (0 : ℝ) < h := by exact_mod_cast hh
  have hrem : N % h < h := Nat.mod_lt N hh
  have hremreal : ((N % h : ℕ) : ℝ) ≤ h := by
    exact_mod_cast hrem.le
  have hroot_nonneg : (0 : ℝ) ≤ (roots.card : ℝ) := by positivity
  have hlast :
      ((roots.filter fun r => r < N % h).card : ℝ) ≤ roots.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hlast_nonneg :
      (0 : ℝ) ≤ ((roots.filter fun r => r < N % h).card : ℝ) := by
    positivity
  have hfraction_nonneg :
      0 ≤ (((N % h : ℕ) : ℝ) * (roots.card : ℝ) / (h : ℝ)) := by
    positivity
  have hfraction_le :
      (((N % h : ℕ) : ℝ) * (roots.card : ℝ) / (h : ℝ)) ≤ roots.card := by
    apply (div_le_iff₀ hhreal).mpr
    nlinarith
  have hdecomp : (N : ℝ) =
      (h : ℝ) * ((N / h : ℕ) : ℝ) + ((N % h : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N h).symm
  have hcard := residueRootParameters_card_eq N h roots hh hroots
  unfold residueRootRemainder
  rw [hcard]
  push_cast
  rw [hdecomp]
  have hnonzero : (h : ℝ) ≠ 0 := ne_of_gt hhreal
  have hidentity :
      (roots.card : ℝ) * ((N / h : ℕ) : ℝ) +
          ((roots.filter fun r => r < N % h).card : ℝ) -
        ((h : ℝ) * ((N / h : ℕ) : ℝ) + ((N % h : ℕ) : ℝ)) *
          (roots.card : ℝ) / (h : ℝ) =
      ((roots.filter fun r => r < N % h).card : ℝ) -
        ((N % h : ℕ) : ℝ) * (roots.card : ℝ) / (h : ℝ) := by
    field_simp
    ring
  rw [hidentity]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem residueRootRemainder_abs_le_modulus (N h : ℕ) (roots : Finset ℕ)
    (hh : 0 < h) (hroots : roots ⊆ Finset.range h) :
    |residueRootRemainder N h roots| ≤ (h : ℝ) := by
  calc
    |residueRootRemainder N h roots| ≤ (roots.card : ℝ) :=
      residueRootRemainder_abs_le_card N h roots hh hroots
    _ ≤ h := by
      exact_mod_cast (by simpa using Finset.card_le_card hroots)
def affineSieveProduct (u₁ v₁ u₂ v₂ t : ℕ) : ℕ :=
  (u₁ * t + v₁) * (u₂ * t + v₂)
def affineSieveRootResidues (h u₁ v₁ u₂ v₂ : ℕ) : Finset ℕ :=
  (Finset.range h).filter fun r => h ∣ affineSieveProduct u₁ v₁ u₂ v₂ r
theorem affineSieveProduct_mod_parameter
    (h u₁ v₁ u₂ v₂ t : ℕ) :
    affineSieveProduct u₁ v₁ u₂ v₂ (t % h) % h =
      affineSieveProduct u₁ v₁ u₂ v₂ t % h := by
  simp [affineSieveProduct, Nat.add_mod, Nat.mul_mod]
theorem affineSieveRootResidues_mem_mod_iff
    (h u₁ v₁ u₂ v₂ t : ℕ) (hh : 0 < h) :
    t % h ∈ affineSieveRootResidues h u₁ v₁ u₂ v₂ ↔
      h ∣ affineSieveProduct u₁ v₁ u₂ v₂ t := by
  simp only [affineSieveRootResidues, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt t hh, true_and, Nat.dvd_iff_mod_eq_zero]
  rw [affineSieveProduct_mod_parameter]
noncomputable def affineSieveRemainder
    (N h u₁ v₁ u₂ v₂ : ℕ) : ℝ :=
  if h = 0 then 0 else
    residueRootRemainder N h (affineSieveRootResidues h u₁ v₁ u₂ v₂)
theorem affineSieveRemainder_eq_actual_discrepancy
    (N h u₁ v₁ u₂ v₂ : ℕ) (hh : 0 < h) :
    affineSieveRemainder N h u₁ v₁ u₂ v₂ =
      (((Finset.range N).filter
        fun t => h ∣ affineSieveProduct u₁ v₁ u₂ v₂ t).card : ℝ) -
        (N : ℝ) *
          ((affineSieveRootResidues h u₁ v₁ u₂ v₂).card : ℝ) / (h : ℝ) := by
  unfold affineSieveRemainder
  rw [if_neg (Nat.ne_of_gt hh)]
  unfold residueRootRemainder
  have hsets :
      residueRootParameters N h (affineSieveRootResidues h u₁ v₁ u₂ v₂) =
        (Finset.range N).filter
          (fun t => h ∣ affineSieveProduct u₁ v₁ u₂ v₂ t) := by
    ext t
    simp only [residueRootParameters, Finset.mem_filter]
    exact and_congr_right fun _ =>
      affineSieveRootResidues_mem_mod_iff h u₁ v₁ u₂ v₂ t hh
  rw [hsets]
theorem affineSieveRemainder_abs_le_modulus
    (N h u₁ v₁ u₂ v₂ : ℕ) :
    |affineSieveRemainder N h u₁ v₁ u₂ v₂| ≤ (h : ℝ) := by
  by_cases hh : h = 0
  · simp [affineSieveRemainder, hh]
  · unfold affineSieveRemainder
    rw [if_neg hh]
    exact residueRootRemainder_abs_le_modulus N h _ (Nat.pos_of_ne_zero hh)
      (Finset.filter_subset _ _)
theorem affine_field_zero_iff {K : Type*} [Field K]
    (u v x : K) (hu : u ≠ 0) :
    u * x + v = 0 ↔ x = -v / u := by
  constructor
  · intro hx
    apply (eq_div_iff hu).mpr
    calc
      x * u = u * x := mul_comm _ _
      _ = -v := eq_neg_of_add_eq_zero_left hx
  · intro hx
    rw [hx]
    field_simp
    ring
noncomputable def twoAffineFieldRoots
    (K : Type*) [Field K] [Fintype K]
    (u₁ v₁ u₂ v₂ : K) : Finset K := by
  classical
  exact Finset.univ.filter fun x =>
    (u₁ * x + v₁) * (u₂ * x + v₂) = 0
theorem mem_twoAffineFieldRoots_iff
    {K : Type*} [Field K] [Fintype K]
    (u₁ v₁ u₂ v₂ x : K) :
    x ∈ twoAffineFieldRoots K u₁ v₁ u₂ v₂ ↔
      (u₁ * x + v₁) * (u₂ * x + v₂) = 0 := by
  classical
  simp [twoAffineFieldRoots]
theorem twoAffineFieldRoots_card_eq_two
    {K : Type*} [Field K] [Fintype K]
    (u₁ v₁ u₂ v₂ : K)
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hdet : u₁ * v₂ ≠ u₂ * v₁) :
    (twoAffineFieldRoots K u₁ v₁ u₂ v₂).card = 2 := by
  classical
  have hdistinct : -v₁ / u₁ ≠ -v₂ / u₂ := by
    intro heq
    apply hdet
    field_simp [hu₁, hu₂] at heq
    have hcancel := neg_inj.mp heq
    calc
      u₁ * v₂ = v₁ * u₂ := hcancel.symm
      _ = u₂ * v₁ := mul_comm _ _
  have hroots :
      twoAffineFieldRoots K u₁ v₁ u₂ v₂ =
        {-v₁ / u₁, -v₂ / u₂} := by
    ext x
    simp only [twoAffineFieldRoots, Finset.mem_filter, Finset.mem_univ,
      true_and, mul_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    rw [affine_field_zero_iff u₁ v₁ x hu₁,
      affine_field_zero_iff u₂ v₂ x hu₂]
  rw [hroots]
  exact Finset.card_pair hdistinct
theorem affineSieveRootResidues_card_eq_fieldRoots
    (p u₁ v₁ u₂ v₂ : ℕ) [Fact p.Prime] (_hp : p.Prime) :
    (affineSieveRootResidues p u₁ v₁ u₂ v₂).card =
      (twoAffineFieldRoots (ZMod p)
        (u₁ : ZMod p) (v₁ : ZMod p) (u₂ : ZMod p) (v₂ : ZMod p)).card := by
  classical
  apply Finset.card_bij
    (s := affineSieveRootResidues p u₁ v₁ u₂ v₂)
    (t := twoAffineFieldRoots (ZMod p)
      (u₁ : ZMod p) (v₁ : ZMod p) (u₂ : ZMod p) (v₂ : ZMod p))
    (fun r _ => (r : ZMod p))
  · intro r hr
    obtain ⟨hrange, hroot⟩ := Finset.mem_filter.mp hr
    apply (mem_twoAffineFieldRoots_iff
      (u₁ : ZMod p) (v₁ : ZMod p) (u₂ : ZMod p) (v₂ : ZMod p)
        (r : ZMod p)).mpr
    have hzero : (affineSieveProduct u₁ v₁ u₂ v₂ r : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hroot
    simpa [affineSieveProduct] using hzero
  · intro r hr s hs heq
    have hrlt : r < p :=
      Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hslt : s < p :=
      Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hval := congrArg ZMod.val heq
    simpa [ZMod.val_natCast_of_lt hrlt,
      ZMod.val_natCast_of_lt hslt] using hval
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr x.val_lt, ?_⟩
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    have hzero :=
      (mem_twoAffineFieldRoots_iff
        (u₁ : ZMod p) (v₁ : ZMod p) (u₂ : ZMod p) (v₂ : ZMod p) x).mp hx
    simpa [affineSieveProduct, ZMod.natCast_zmod_val] using hzero
theorem affineSieveRootResidues_card_eq_two_of_prime
    (p u₁ v₁ u₂ v₂ : ℕ) [Fact p.Prime] (hp : p.Prime)
    (hu₁ : ¬p ∣ u₁) (hu₂ : ¬p ∣ u₂)
    (hdet : (u₁ : ZMod p) * (v₂ : ZMod p) ≠
      (u₂ : ZMod p) * (v₁ : ZMod p)) :
    (affineSieveRootResidues p u₁ v₁ u₂ v₂).card = 2 := by
  rw [affineSieveRootResidues_card_eq_fieldRoots p u₁ v₁ u₂ v₂ hp]
  apply twoAffineFieldRoots_card_eq_two
  · exact fun hzero => hu₁ ((ZMod.natCast_eq_zero_iff u₁ p).mp hzero)
  · exact fun hzero => hu₂ ((ZMod.natCast_eq_zero_iff u₂ p).mp hzero)
  · exact hdet
theorem affineSieveRootResidues_card_mul_of_coprime
    (m n u₁ v₁ u₂ v₂ : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hcoprime : m.Coprime n) :
    (affineSieveRootResidues (m * n) u₁ v₁ u₂ v₂).card =
      (affineSieveRootResidues m u₁ v₁ u₂ v₂).card *
        (affineSieveRootResidues n u₁ v₁ u₂ v₂).card := by
  classical
  let A := affineSieveRootResidues (m * n) u₁ v₁ u₂ v₂
  let B := affineSieveRootResidues m u₁ v₁ u₂ v₂
  let C := affineSieveRootResidues n u₁ v₁ u₂ v₂
  have hcard : A.card = (B.product C).card := by
    apply Finset.card_bij (s := A) (t := B.product C)
      (fun r _ => (r % m, r % n))
    · intro r hr
      have hdiv := (Finset.mem_filter.mp hr).2
      have hmdiv : m ∣ affineSieveProduct u₁ v₁ u₂ v₂ r :=
        (dvd_mul_right m n).trans hdiv
      have hndiv : n ∣ affineSieveProduct u₁ v₁ u₂ v₂ r :=
        (dvd_mul_left n m).trans hdiv
      apply Finset.mem_product.mpr
      exact ⟨(affineSieveRootResidues_mem_mod_iff
        m u₁ v₁ u₂ v₂ r hm).mpr hmdiv,
        (affineSieveRootResidues_mem_mod_iff
          n u₁ v₁ u₂ v₂ r hn).mpr hndiv⟩
    · intro r hr s hs heq
      have hrlt : r < m * n :=
        Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hslt : s < m * n :=
        Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have hfirst : r % m = s % m := congrArg Prod.fst heq
      have hsecond : r % n = s % n := congrArg Prod.snd heq
      have hmod : r ≡ s [MOD m * n] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcoprime).mp
          ⟨hfirst, hsecond⟩
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hrlt,
        Nat.mod_eq_of_lt hslt] using hmod
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      let r : ℕ := Nat.chineseRemainder hcoprime a b
      have hra : r % m = a := by
        have heq := (Nat.chineseRemainder hcoprime a b).property.1
        have halt : a < m :=
          Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        simpa [r, Nat.ModEq, Nat.mod_eq_of_lt halt] using heq
      have hrb : r % n = b := by
        have heq := (Nat.chineseRemainder hcoprime a b).property.2
        have hblt : b < n :=
          Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        simpa [r, Nat.ModEq, Nat.mod_eq_of_lt hblt] using heq
      have hmroot : r % m ∈ affineSieveRootResidues m u₁ v₁ u₂ v₂ := by
        simpa [hra] using ha
      have hnroot : r % n ∈ affineSieveRootResidues n u₁ v₁ u₂ v₂ := by
        simpa [hrb] using hb
      have hmdiv := (affineSieveRootResidues_mem_mod_iff
        m u₁ v₁ u₂ v₂ r hm).mp hmroot
      have hndiv := (affineSieveRootResidues_mem_mod_iff
        n u₁ v₁ u₂ v₂ r hn).mp hnroot
      refine ⟨r, ?_, Prod.ext hra hrb⟩
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_range.mpr
          (Nat.chineseRemainder_lt_mul hcoprime a b
            (Nat.ne_of_gt hm) (Nat.ne_of_gt hn))
      · exact hcoprime.mul_dvd_of_dvd_of_dvd hmdiv hndiv
  simpa [A, B, C] using hcard
theorem affineSieveRootResidues_card_prime_product
    (P : Finset ℕ) (u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p)) :
    (affineSieveRootResidues (∏ p ∈ P, p)
      u₁ v₁ u₂ v₂).card = 2 ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [affineSieveRootResidues]
  | @insert p T hnotmem ih =>
    have hp : p.Prime := hprime p (by simp)
    have hrest : ∀ q ∈ T, q.Prime := by
      intro q hq
      exact hprime q (by simp [hq])
    have hrest₁ : ∀ q ∈ T, ¬q ∣ u₁ := by
      intro q hq
      exact hu₁ q (by simp [hq])
    have hrest₂ : ∀ q ∈ T, ¬q ∣ u₂ := by
      intro q hq
      exact hu₂ q (by simp [hq])
    have hrest_det : ∀ q ∈ T,
        (u₁ : ZMod q) * (v₂ : ZMod q) ≠
          (u₂ : ZMod q) * (v₁ : ZMod q) := by
      intro q hq
      exact hdet q (by simp [hq])
    have hproduct_pos : 0 < ∏ q ∈ T, q :=
      Finset.prod_pos fun q hq => (hrest q hq).pos
    have hnotdiv : ¬p ∣ ∏ q ∈ T, q := by
      intro hdiv
      obtain ⟨q, hq, hpq⟩ :=
        (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hdiv
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hrest q hq)).mp hpq
      exact hnotmem (heq ▸ hq)
    have hcoprime : p.Coprime (∏ q ∈ T, q) :=
      hp.coprime_iff_not_dvd.mpr hnotdiv
    have hlocal :
        (affineSieveRootResidues p u₁ v₁ u₂ v₂).card = 2 :=
      @affineSieveRootResidues_card_eq_two_of_prime
        p u₁ v₁ u₂ v₂ ⟨hp⟩ hp
          (hu₁ p (by simp)) (hu₂ p (by simp)) (hdet p (by simp))
    rw [Finset.prod_insert hnotmem,
      Finset.card_insert_of_notMem hnotmem,
      affineSieveRootResidues_card_mul_of_coprime
        p (∏ q ∈ T, q) u₁ v₁ u₂ v₂ hp.pos hproduct_pos hcoprime,
      hlocal, ih hrest hrest₁ hrest₂ hrest_det]
    simp [pow_succ, Nat.mul_comm]
theorem affineSieveRootResidues_card_squarefree
    (h u₁ v₁ u₂ v₂ : ℕ) (hsquare : Squarefree h)
    (hu₁ : ∀ p ∈ h.primeFactors, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ h.primeFactors, ¬p ∣ u₂)
    (hdet : ∀ p ∈ h.primeFactors,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p)) :
    (affineSieveRootResidues h u₁ v₁ u₂ v₂).card =
      2 ^ h.primeFactors.card := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsquare]
  exact affineSieveRootResidues_card_prime_product h.primeFactors
    u₁ v₁ u₂ v₂
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hu₁ hu₂ hdet
theorem affineSelbergTerms_eq_twoRootWeight
    (s : SelbergSieve) (M d : ℕ)
    (hM : 2 ∣ M)
    (hd : d ∣ s.prodPrimes)
    (hdM : Nat.Coprime d M)
    (hnu : s.nu = twoRootDivisorMajorant) :
    SelbergSieve.selbergTerms s.toBoundingSieve d =
      twoRootSelbergWeight d := by
  have hsquare : Squarefree d :=
    Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
  rw [SelbergSieve.selbergTerms_apply]
  change s.nu d *
    (∏ p ∈ d.primeFactors, 1 / (1 - s.nu p)) = _
  rw [hnu]
  exact (twoRootSelbergWeight_eq_geometric_majorant hM hsquare hdM).symm
theorem affineSelbergBoundingSum_eq_twoRootDenominator
    (s : SelbergSieve) (M z : ℕ)
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime s.prodPrimes M)
    (hnu : s.nu = twoRootDivisorMajorant)
    (hlevel : s.level = (z : ℝ) ^ 2)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ s.prodPrimes ↔ p ≤ z ∧ Nat.Coprime p M)) :
    s.selbergBoundingSum = twoRootSelbergDenominator M z := by
  classical
  have hPzero : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
  have hcut (d : ℕ) :
      (d : ℝ) ^ 2 ≤ s.level ↔ d ≤ z := by
    rw [hlevel]
    constructor
    · intro hbound
      exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp hbound
    · intro hbound
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      exact_mod_cast hbound
  have hsets :
      s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ^ 2 ≤ s.level) =
        (Finset.Icc 1 z).filter
          (fun d : ℕ => Squarefree d ∧ Nat.Coprime d M) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, hcut]
    constructor
    · rintro ⟨⟨hd, _⟩, hdz⟩
      have hdpos : 0 < d :=
        Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hPzero)
      exact ⟨⟨hdpos, hdz⟩,
        Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree,
        Nat.Coprime.coprime_dvd_left hd hPM⟩
    · rintro ⟨⟨hdpos, hdz⟩, hdsquare, hdM⟩
      have hddiv : d ∣ s.prodPrimes := by
        rw [← Nat.prod_primeFactors_of_squarefree hdsquare]
        apply (Nat.prod_primeFactors_dvd_iff hPzero).mpr
        intro p hp
        have hpprime := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        apply (Nat.mem_primeFactors_of_ne_zero hPzero).mpr
        refine ⟨hpprime, (hprimes p hpprime).mpr ?_⟩
        exact ⟨(Nat.le_of_dvd hdpos hpd).trans hdz,
          Nat.Coprime.coprime_dvd_left hpd hdM⟩
      exact ⟨⟨hddiv, hPzero⟩, hdz⟩
  unfold SelbergSieve.selbergBoundingSum twoRootSelbergDenominator
  rw [← Finset.sum_filter, hsets]
  apply Finset.sum_congr rfl
  intro d hd
  have hdM := (Finset.mem_filter.mp hd).2.2
  have hdin : d ∈ s.prodPrimes.divisors.filter
      (fun d : ℕ => (d : ℝ) ^ 2 ≤ s.level) := hsets.symm ▸ hd
  have hdP := (Nat.mem_divisors.mp (Finset.mem_filter.mp hdin).1).1
  exact affineSelbergTerms_eq_twoRootWeight s M d hM hdP hdM hnu
noncomputable def actualAffineSelbergSieve
    (P : Finset ℕ) (N z u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z) : SelbergSieve where
  support := (Finset.range N).image (affineSieveProduct u₁ v₁ u₂ v₂)
  prodPrimes := ∏ p ∈ P, p
  prodPrimes_squarefree := Sieve.prodDistinctPrimes_squarefree P hprime
  weights := fun x =>
    (((Finset.range N).filter
      fun t => affineSieveProduct u₁ v₁ u₂ v₂ t = x).card : ℝ)
  weights_nonneg := by
    intro x
    positivity
  totalMass := (N : ℝ)
  nu := twoRootDivisorMajorant
  nu_mult := twoRootDivisorMajorant_completelyMultiplicative.isMultiplicative
  nu_pos_of_prime := by
    intro p hp hdiv
    rw [twoRootDivisorMajorant_prime hp]
    exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hdiv
    have hPzero : (∏ q ∈ P, q) ≠ 0 :=
      Nat.ne_of_gt (Finset.prod_pos fun q hq => (hprime q hq).pos)
    have hpP : p ∈ (∏ q ∈ P, q).primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hPzero).mpr ⟨hp, hdiv⟩
    rw [Nat.primeFactors_prod hprime] at hpP
    rw [twoRootDivisorMajorant_prime hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).mpr
    exact_mod_cast hlarge p hpP
  level := (z : ℝ) ^ 2
  one_le_level := by
    have hzreal : (1 : ℝ) ≤ z := by exact_mod_cast hz
    nlinarith [sq_nonneg ((z : ℝ) - 1)]
theorem actualAffineSelberg_multSum_eq_parameter_card
    (P : Finset ℕ) (N z u₁ v₁ u₂ v₂ d : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z) :
    BoundingSieve.multSum
      (s := (actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
        hprime hlarge hz).toBoundingSieve) d =
      (((Finset.range N).filter
        fun t => d ∣ affineSieveProduct u₁ v₁ u₂ v₂ t).card : ℝ) := by
  classical
  let F := affineSieveProduct u₁ v₁ u₂ v₂
  change
    (∑ x ∈ (Finset.range N).image F,
      if d ∣ x then
        (((Finset.range N).filter fun t => F t = x).card : ℝ)
      else 0) =
        (((Finset.range N).filter fun t => d ∣ F t).card : ℝ)
  rw [← Finset.sum_filter]
  calc
    (∑ x ∈ ((Finset.range N).image F).filter (fun x => d ∣ x),
      (((Finset.range N).filter fun t => F t = x).card : ℝ)) =
        ((∑ x ∈ ((Finset.range N).image F).filter (fun x => d ∣ x),
          ((Finset.range N).filter fun t => F t = x).card : ℕ) : ℝ) := by
            norm_cast
    _ = (((Finset.range N).filter fun t => d ∣ F t).card : ℝ) := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      have hsets :
          (Finset.range N).filter
            (fun t => F t ∈ ((Finset.range N).image F).filter
              (fun x => d ∣ x)) =
            (Finset.range N).filter (fun t => d ∣ F t) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        aesop
      rw [hsets]
theorem twoRootDivisorMajorant_eq_affineRoot_density
    (d u₁ v₁ u₂ v₂ : ℕ) (hsquare : Squarefree d)
    (hu₁ : ∀ p ∈ d.primeFactors, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ d.primeFactors, ¬p ∣ u₂)
    (hdet : ∀ p ∈ d.primeFactors,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p)) :
    twoRootDivisorMajorant d =
      ((affineSieveRootResidues d u₁ v₁ u₂ v₂).card : ℝ) / (d : ℝ) := by
  have hproduct :
      twoRootDivisorMajorant d =
        ∏ p ∈ d.primeFactors, twoRootDivisorMajorant p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsquare]
    exact
      twoRootDivisorMajorant_completelyMultiplicative.isMultiplicative.map_prod_of_subset_primeFactors
        _ _ (Finset.Subset.refl _)
  have hroots := affineSieveRootResidues_card_squarefree
    d u₁ v₁ u₂ v₂ hsquare hu₁ hu₂ hdet
  calc
    twoRootDivisorMajorant d =
        ∏ p ∈ d.primeFactors, twoRootDivisorMajorant p := hproduct
    _ = ∏ p ∈ d.primeFactors, (2 : ℝ) / p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact twoRootDivisorMajorant_prime (Nat.prime_of_mem_primeFactors hp)
    _ = (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_const]
      congr 1
      have hcast := congrArg (fun n : ℕ => (n : ℝ))
        (Nat.prod_primeFactors_of_squarefree hsquare)
      push_cast at hcast
      exact hcast
    _ = ((affineSieveRootResidues d u₁ v₁ u₂ v₂).card : ℝ) /
          (d : ℝ) := by
      congr 1
      exact_mod_cast hroots.symm
theorem actualAffineSelberg_rem_eq_affineSieveRemainder
    (P : Finset ℕ) (N z u₁ v₁ u₂ v₂ d : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hd : d ∣ ∏ p ∈ P, p) :
    BoundingSieve.rem
      (s := (actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
        hprime hlarge hz).toBoundingSieve) d =
      affineSieveRemainder N d u₁ v₁ u₂ v₂ := by
  have hPpositive : 0 < ∏ p ∈ P, p :=
    Finset.prod_pos fun p hp => (hprime p hp).pos
  have hdpositive : 0 < d := Nat.pos_of_dvd_of_pos hd hPpositive
  have hdsquare : Squarefree d :=
    Squarefree.squarefree_of_dvd hd
      (Sieve.prodDistinctPrimes_squarefree P hprime)
  have hsubset : d.primeFactors ⊆ P := by
    have h := Nat.primeFactors_mono hd (Nat.ne_of_gt hPpositive)
    rwa [Nat.primeFactors_prod hprime] at h
  have hdensity := twoRootDivisorMajorant_eq_affineRoot_density
    d u₁ v₁ u₂ v₂ hdsquare
      (fun p hp => hu₁ p (hsubset hp))
      (fun p hp => hu₂ p (hsubset hp))
      (fun p hp => hdet p (hsubset hp))
  unfold BoundingSieve.rem
  rw [actualAffineSelberg_multSum_eq_parameter_card
    P N z u₁ v₁ u₂ v₂ d hprime hlarge hz]
  rw [affineSieveRemainder_eq_actual_discrepancy
    N d u₁ v₁ u₂ v₂ hdpositive]
  change
    (((Finset.range N).filter
      fun t => d ∣ affineSieveProduct u₁ v₁ u₂ v₂ t).card : ℝ) -
      twoRootDivisorMajorant d * (N : ℝ) = _
  rw [hdensity]
  ring
theorem actualAffineSelberg_rem_abs_le_of_dvd
    (P : Finset ℕ) (N z u₁ v₁ u₂ v₂ d : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hd : d ∣ ∏ p ∈ P, p) :
    |BoundingSieve.rem
      (s := (actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
        hprime hlarge hz).toBoundingSieve) d| ≤ (d : ℝ) := by
  rw [actualAffineSelberg_rem_eq_affineSieveRemainder
    P N z u₁ v₁ u₂ v₂ d hprime hlarge hz hu₁ hu₂ hdet hd]
  exact affineSieveRemainder_abs_le_modulus N d u₁ v₁ u₂ v₂
theorem actualAffineSelberg_two_variable_remainder_le_fourth_power
    (P : Finset ℕ) (N z u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p)) :
    let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
      hprime hlarge hz
    (∑ d ∈ Finset.Icc 1 z,
      ∑ e ∈ Finset.Icc 1 z,
        |s.selbergWeights d * s.selbergWeights e *
          BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)|) ≤
      (z : ℝ) ^ 4 := by
  classical
  let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
    hprime hlarge hz
  change
    (∑ d ∈ Finset.Icc 1 z,
      ∑ e ∈ Finset.Icc 1 z,
        |s.selbergWeights d * s.selbergWeights e *
          BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)|) ≤
      (z : ℝ) ^ 4
  let remainder : ℕ → ℝ := fun h =>
    if h ∣ s.prodPrimes then BoundingSieve.rem (s := s.toBoundingSieve) h
    else 0
  have hbounded : ∀ h : ℕ, |remainder h| ≤ (h : ℝ) := by
    intro h
    unfold remainder
    split_ifs with hd
    · exact actualAffineSelberg_rem_abs_le_of_dvd
        P N z u₁ v₁ u₂ v₂ h hprime hlarge hz hu₁ hu₂ hdet hd
    · simp
  have hrewrite (d e : ℕ) :
      s.selbergWeights d * s.selbergWeights e *
        BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e) =
      s.selbergWeights d * s.selbergWeights e * remainder (Nat.lcm d e) := by
    unfold remainder
    split_ifs with hlcm
    · rfl
    · by_cases hd : d ∣ s.prodPrimes
      · have he : ¬e ∣ s.prodPrimes := by
          intro he
          exact hlcm (Nat.lcm_dvd hd he)
        rw [s.selbergWeights_eq_zero_of_not_dvd he]
        ring
      · rw [s.selbergWeights_eq_zero_of_not_dvd hd]
        ring
  calc
    (∑ d ∈ Finset.Icc 1 z,
      ∑ e ∈ Finset.Icc 1 z,
        |s.selbergWeights d * s.selbergWeights e *
          BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)|) =
        ∑ d ∈ Finset.Icc 1 z,
          ∑ e ∈ Finset.Icc 1 z,
            |s.selbergWeights d * s.selbergWeights e *
              remainder (Nat.lcm d e)| := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [hrewrite d e]
    _ ≤ (z : ℝ) ^ 4 :=
      selberg_two_variable_remainder_le_fourth_power z s.selbergWeights
        remainder (fun d => s.selberg_bound_weights d) hbounded
end Erdos689
end

section
namespace Erdos689
def affineValueParameters (N u v : ℕ) (values : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter fun t => u * t + v ∈ values
theorem affine_nat_injective {u : ℕ} (v : ℕ) (hu : 0 < u) :
    Function.Injective (fun t : ℕ => u * t + v) := by
  intro t t' hvalues
  exact Nat.mul_left_cancel hu (Nat.add_right_cancel hvalues)
theorem affineValueParameters_card_le (N u v : ℕ) (values : Finset ℕ)
    (hu : 0 < u) :
    (affineValueParameters N u v values).card ≤ values.card := by
  let parameters := affineValueParameters N u v values
  let f : ℕ → ℕ := fun t => u * t + v
  have hinjective : Set.InjOn f (↑parameters : Set ℕ) :=
    (affine_nat_injective v hu).injOn
  calc
    parameters.card = (parameters.image f).card :=
      (Finset.card_image_iff.mpr hinjective).symm
    _ ≤ values.card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ht).2
def twoAffineSmallPrimeExceptions
    (N z u₁ v₁ u₂ v₂ : ℕ) : Finset ℕ :=
  affineValueParameters N u₁ v₁ (Nat.primesLE z) ∪
    affineValueParameters N u₂ v₂ (Nat.primesLE z)
theorem twoAffineSmallPrimeExceptions_card_le
    (N z u₁ v₁ u₂ v₂ : ℕ)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    (twoAffineSmallPrimeExceptions N z u₁ v₁ u₂ v₂).card ≤
      2 * Nat.primeCounting z := by
  unfold twoAffineSmallPrimeExceptions
  calc
    (affineValueParameters N u₁ v₁ (Nat.primesLE z) ∪
        affineValueParameters N u₂ v₂ (Nat.primesLE z)).card ≤
      (affineValueParameters N u₁ v₁ (Nat.primesLE z)).card +
        (affineValueParameters N u₂ v₂ (Nat.primesLE z)).card :=
          Finset.card_union_le _ _
    _ ≤ (Nat.primesLE z).card + (Nat.primesLE z).card :=
      Nat.add_le_add
        (affineValueParameters_card_le N u₁ v₁ (Nat.primesLE z) hu₁)
        (affineValueParameters_card_le N u₂ v₂ (Nat.primesLE z) hu₂)
    _ = 2 * Nat.primeCounting z := by
      rw [Nat.primesLE_card_eq_primeCounting]
      omega
def twoAffinePrimeParameters (N u₁ v₁ u₂ v₂ : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun t =>
    (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime
end Erdos689
end

section
open Filter
open scoped Topology
namespace Erdos689
def selbergFifthRootCutoff (n : ℕ) : ℕ := Nat.nthRoot 5 n
def selbergSquareRootBlockCutoff (n : ℕ) : ℕ :=
  Nat.sqrt (selbergFifthRootCutoff n)
theorem selbergFifthRootCutoff_pow_five_le (n : ℕ) :
    selbergFifthRootCutoff n ^ 5 ≤ n := by
  unfold selbergFifthRootCutoff
  exact Nat.pow_nthRoot_le (Or.inl (by norm_num))
theorem selbergSquareRootBlockCutoff_sq_le (n : ℕ) :
    selbergSquareRootBlockCutoff n ^ 2 ≤ selbergFifthRootCutoff n := by
  unfold selbergSquareRootBlockCutoff
  exact Nat.sqrt_le' _
theorem endpoint_lt_succ_selbergSquareRootBlockCutoff_pow_ten (n : ℕ) :
    n < (selbergSquareRootBlockCutoff n + 1) ^ 10 := by
  let z := selbergFifthRootCutoff n
  let L := selbergSquareRootBlockCutoff n
  have hnroot : n < (z + 1) ^ 5 := by
    exact Nat.lt_pow_nthRoot_add_one (by norm_num) n
  have hzroot : z < (L + 1) ^ 2 := by
    exact Nat.lt_succ_sqrt' z
  have hzsucc : z + 1 ≤ (L + 1) ^ 2 := by omega
  calc
    n < (z + 1) ^ 5 := hnroot
    _ ≤ ((L + 1) ^ 2) ^ 5 := by gcongr
    _ = (L + 1) ^ 10 := by rw [← pow_mul]
theorem modulus_pow_eleven_le_selbergSquareRootBlockCutoff
    (M n : ℕ) (hn : (M ^ 11) ^ 10 ≤ n) :
    M ^ 11 ≤ selbergSquareRootBlockCutoff n := by
  apply (Nat.le_sqrt').2
  unfold selbergFifthRootCutoff
  apply (Nat.le_nthRoot_iff (by norm_num : (5 : ℕ) ≠ 0)).2
  simpa only [← pow_mul] using hn
theorem nat_succ_le_modulus_mul_succ_div
    (L M : ℕ) (hM : 0 < M) :
    L + 1 ≤ M * (L / M + 1) := by
  have hremainder : L % M < M := Nat.mod_lt L hM
  have hdecomposition : L % M + M * (L / M) = L :=
    Nat.mod_add_div L M
  calc
    L + 1 = L % M + M * (L / M) + 1 := by omega
    _ ≤ M + M * (L / M) := by omega
    _ = M * (L / M + 1) := by ring
theorem endpoint_lt_selberg_complete_blocks_pow_eleven
    (M n : ℕ) (hM : 0 < M)
    (hn : (M ^ 11) ^ 10 ≤ n) :
    n < (selbergSquareRootBlockCutoff n / M + 1) ^ 11 := by
  let L := selbergSquareRootBlockCutoff n
  let K := L / M + 1
  have hLlarge : M ^ 11 ≤ L :=
    modulus_pow_eleven_le_selbergSquareRootBlockCutoff M n hn
  have hquotient : M ^ 10 ≤ L / M := by
    apply (Nat.le_div_iff_mul_le hM).2
    simpa [pow_succ] using hLlarge
  have hKlarge : M ^ 10 ≤ K := by
    dsimp [K]
    omega
  have hblock : L + 1 ≤ M * K :=
    nat_succ_le_modulus_mul_succ_div L M hM
  calc
    n < (L + 1) ^ 10 :=
      endpoint_lt_succ_selbergSquareRootBlockCutoff_pow_ten n
    _ ≤ (M * K) ^ 10 := by gcongr
    _ = M ^ 10 * K ^ 10 := by rw [mul_pow]
    _ ≤ K * K ^ 10 := Nat.mul_le_mul_right (K ^ 10) hKlarge
    _ = K ^ 11 := by ring
theorem selberg_complete_block_log_lower_of_threshold
    (M n : ℕ) (hM : 0 < M)
    (hn : (M ^ 11) ^ 10 ≤ n) (hnpositive : 0 < n) :
    Real.log (n : ℝ) / 11 ≤
      Real.log ((selbergSquareRootBlockCutoff n / M + 1 : ℕ) : ℝ) := by
  let K := selbergSquareRootBlockCutoff n / M + 1
  have hpower : n ≤ K ^ 11 :=
    (endpoint_lt_selberg_complete_blocks_pow_eleven M n hM hn).le
  have hreal : (n : ℝ) ≤ (K : ℝ) ^ 11 := by
    exact_mod_cast hpower
  have hlog := Real.log_le_log
    (by exact_mod_cast hnpositive : (0 : ℝ) < n) hreal
  rw [Real.log_pow] at hlog
  change Real.log (n : ℝ) / 11 ≤ Real.log (K : ℝ)
  norm_num at hlog ⊢
  linarith
theorem selberg_complete_block_log_lower_eventually
    (M : ℕ) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) / 11 ≤
        Real.log ((selbergSquareRootBlockCutoff n / M + 1 : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop ((M ^ 11) ^ 10),
    eventually_ge_atTop 1] with n hn hnpositive
  exact selberg_complete_block_log_lower_of_threshold M n hM hn
    (by omega)
theorem selbergFifthRootCutoff_le_real_fifth_root (n : ℕ) :
    (selbergFifthRootCutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
  have hpower : (selbergFifthRootCutoff n : ℝ) ^ 5 ≤ (n : ℝ) := by
    exact_mod_cast selbergFifthRootCutoff_pow_five_le n
  have hroot := Real.rpow_le_rpow
    (by positivity : (0 : ℝ) ≤ (selbergFifthRootCutoff n : ℝ) ^ 5)
    hpower (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hidentity :
      ((selbergFifthRootCutoff n : ℝ) ^ 5) ^ (1 / 5 : ℝ) =
        (selbergFifthRootCutoff n : ℝ) := by
    convert Real.pow_rpow_inv_natCast
      (by positivity : (0 : ℝ) ≤ (selbergFifthRootCutoff n : ℝ))
      (by norm_num : (5 : ℕ) ≠ 0) using 1
    norm_num
  rw [hidentity] at hroot
  exact hroot
theorem selbergFifthRootCutoff_fourth_power_le_real_four_fifths (n : ℕ) :
    (selbergFifthRootCutoff n : ℝ) ^ 4 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by
  have hroot := selbergFifthRootCutoff_le_real_fifth_root n
  calc
    (selbergFifthRootCutoff n : ℝ) ^ 4 ≤
        ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 4 := by gcongr
    _ = (n : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 4,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
      norm_num
theorem log_sq_div_fifth_rpow_nat_tendsto_zero :
    Tendsto
      (fun n : ℕ =>
        Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 5 : ℝ))
      atTop (nhds 0) := by
  have hreal :=
    (isLittleO_log_rpow_rpow_atTop 2
      (by norm_num : 0 < (1 / 5 : ℝ))).tendsto_div_nhds_zero
  have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, Real.rpow_two] using hnat
theorem selbergFifthRootCutoff_fourth_power_normalized_tendsto_zero :
    Tendsto
      (fun n : ℕ =>
        (selbergFifthRootCutoff n : ℝ) ^ 4 /
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds log_sq_div_fifth_rpow_nat_tendsto_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : 0 < n)
    have hnone : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnone
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : 0 < n)
    have hnone : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnone
    have hfifth : 0 < (n : ℝ) ^ (1 / 5 : ℝ) :=
      Real.rpow_pos_of_pos hnreal _
    have hdenominator : 0 < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      positivity
    have hpower :
        (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) =
          (n : ℝ) := by
      rw [← Real.rpow_add hnreal]
      norm_num
    have hratio :
        (n : ℝ) ^ (4 / 5 : ℝ) / (n : ℝ) =
          1 / (n : ℝ) ^ (1 / 5 : ℝ) := by
      apply (div_eq_div_iff hnreal.ne' hfifth.ne').mpr
      simpa using hpower
    calc
      (selbergFifthRootCutoff n : ℝ) ^ 4 /
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
        (n : ℝ) ^ (4 / 5 : ℝ) /
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
        exact (div_le_div_iff_of_pos_right hdenominator).mpr
          (selbergFifthRootCutoff_fourth_power_le_real_four_fifths n)
      _ = ((n : ℝ) ^ (4 / 5 : ℝ) / (n : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 := by
        field_simp
      _ = (1 / (n : ℝ) ^ (1 / 5 : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 := by rw [hratio]
      _ = (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 5 : ℝ) := by
        ring
end Erdos689
end

section
open Finset
open Filter
open scoped Topology
namespace Erdos689
theorem parameter_sifted_card_le_optimized_exact_errSum
    (s : SelbergSieve) (I : Finset ℕ) (F : ℕ → ℕ)
    (hsupport : s.support = I.image F)
    (hweights : ∀ x ∈ s.support,
      s.weights x = ((I.filter fun t => F t = x).card : ℝ)) :
    ((I.filter fun t => Nat.Coprime s.prodPrimes (F t)).card : ℝ) ≤
      s.totalMass / s.selbergBoundingSum +
        BoundingSieve.errSum (s := s.toBoundingSieve)
          (SelbergSieve.selbergMuPlus s) := by
  rw [← siftedSum_eq_parameter_card s I F hsupport hweights]
  convert SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve
    s.toBoundingSieve (SelbergSieve.selbergUbSieve s) using 1
  change
    s.totalMass / s.selbergBoundingSum +
        BoundingSieve.errSum (s := s.toBoundingSieve)
          (SelbergSieve.selbergMuPlus s) =
      s.totalMass * BoundingSieve.mainSum (s := s.toBoundingSieve)
          (SelbergSieve.selbergMuPlus s) +
        BoundingSieve.errSum (s := s.toBoundingSieve)
          (SelbergSieve.selbergMuPlus s)
  rw [SelbergSieve.selberg_bound_simple_mainSum]
  simp [div_eq_mul_inv]
theorem lcm_divisor_triple_sum_eq_double
    (P : ℕ) (hP : P ≠ 0) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ h ∈ P.divisors,
      ∑ d ∈ h.divisors,
        ∑ e ∈ h.divisors,
          if h = Nat.lcm d e then f d e h else 0) =
      ∑ d ∈ P.divisors,
        ∑ e ∈ P.divisors, f d e (Nat.lcm d e) := by
  classical
  calc
    (∑ h ∈ P.divisors,
      ∑ d ∈ h.divisors,
        ∑ e ∈ h.divisors,
          if h = Nat.lcm d e then f d e h else 0) =
      ∑ h ∈ P.divisors,
        ∑ d ∈ P.divisors,
          ∑ e ∈ P.divisors,
            if h = Nat.lcm d e then f d e h else 0 :=
      Aux.conv_lambda_sq_larger_sum f P
    _ = ∑ d ∈ P.divisors,
          ∑ e ∈ P.divisors,
            ∑ h ∈ P.divisors,
              if h = Nat.lcm d e then f d e h else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = ∑ d ∈ P.divisors,
          ∑ e ∈ P.divisors, f d e (Nat.lcm d e) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_ite_eq_of_mem']
      exact Nat.mem_divisors.mpr
        ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd)
          (Nat.dvd_of_mem_divisors he), hP⟩
theorem selberg_optimized_errSum_le_lcm_double_divisor_sum
    (s : SelbergSieve) :
    BoundingSieve.errSum (s := s.toBoundingSieve)
        (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ s.prodPrimes.divisors,
        ∑ e ∈ s.prodPrimes.divisors,
          |s.selbergWeights d * s.selbergWeights e *
            BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)| := by
  classical
  unfold BoundingSieve.errSum
  calc
    (∑ h ∈ s.prodPrimes.divisors,
      |SelbergSieve.selbergMuPlus s h| *
        |BoundingSieve.rem (s := s.toBoundingSieve) h|) ≤
      ∑ h ∈ s.prodPrimes.divisors,
        ∑ d ∈ h.divisors,
          ∑ e ∈ h.divisors,
            if h = Nat.lcm d e then
              |s.selbergWeights d * s.selbergWeights e *
                BoundingSieve.rem (s := s.toBoundingSieve) h|
            else 0 := by
      apply Finset.sum_le_sum
      intro h hh
      rw [← abs_mul]
      have hexpand :
          SelbergSieve.selbergMuPlus s h *
              BoundingSieve.rem (s := s.toBoundingSieve) h =
            ∑ d ∈ h.divisors,
              ∑ e ∈ h.divisors,
                if h = Nat.lcm d e then
                  s.selbergWeights d * s.selbergWeights e *
                    BoundingSieve.rem (s := s.toBoundingSieve) h
                else 0 := by
        simp [SelbergSieve.selbergMuPlus, SelbergSieve.lambdaSquared,
          Finset.sum_mul, ite_mul]
      rw [hexpand]
      calc
        |∑ d ∈ h.divisors,
          ∑ e ∈ h.divisors,
            if h = Nat.lcm d e then
              s.selbergWeights d * s.selbergWeights e *
                BoundingSieve.rem (s := s.toBoundingSieve) h
            else 0| ≤
          ∑ d ∈ h.divisors,
            |∑ e ∈ h.divisors,
              if h = Nat.lcm d e then
                s.selbergWeights d * s.selbergWeights e *
                  BoundingSieve.rem (s := s.toBoundingSieve) h
              else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ h.divisors,
              ∑ e ∈ h.divisors,
                if h = Nat.lcm d e then
                  |s.selbergWeights d * s.selbergWeights e *
                    BoundingSieve.rem (s := s.toBoundingSieve) h|
                else 0 := by
          apply Finset.sum_le_sum
          intro d hd
          calc
            |∑ e ∈ h.divisors,
              if h = Nat.lcm d e then
                s.selbergWeights d * s.selbergWeights e *
                  BoundingSieve.rem (s := s.toBoundingSieve) h
              else 0| ≤
              ∑ e ∈ h.divisors,
                |if h = Nat.lcm d e then
                  s.selbergWeights d * s.selbergWeights e *
                    BoundingSieve.rem (s := s.toBoundingSieve) h
                else 0| := Finset.abs_sum_le_sum_abs _ _
            _ = _ := by
              apply Finset.sum_congr rfl
              intro e he
              split_ifs <;> simp
    _ = ∑ d ∈ s.prodPrimes.divisors,
          ∑ e ∈ s.prodPrimes.divisors,
            |s.selbergWeights d * s.selbergWeights e *
              BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)| :=
      lcm_divisor_triple_sum_eq_double s.prodPrimes
        s.prodPrimes_squarefree.ne_zero
        (fun d e h => |s.selbergWeights d * s.selbergWeights e *
          BoundingSieve.rem (s := s.toBoundingSieve) h|)
theorem selberg_optimized_weight_eq_zero_above_cutoff
    (s : SelbergSieve) (z d : ℕ)
    (hlevel : s.level ≤ (z : ℝ) ^ 2) (hd : z < d) :
    s.selbergWeights d = 0 := by
  apply s.selbergWeights_eq_zero d
  intro hbound
  have hsquare : (d : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := hbound.trans hlevel
  have hreal : (d : ℝ) ≤ z :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare
  have hnat : d ≤ z := by exact_mod_cast hreal
  omega
theorem selberg_optimized_errSum_le_lcm_double_cutoff_sum
    (s : SelbergSieve) (z : ℕ)
    (hlevel : s.level ≤ (z : ℝ) ^ 2) :
    BoundingSieve.errSum (s := s.toBoundingSieve)
        (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ Finset.Icc 1 z,
        ∑ e ∈ Finset.Icc 1 z,
          |s.selbergWeights d * s.selbergWeights e *
            BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)| := by
  classical
  let D : Finset ℕ := s.prodPrimes.divisors
  let Dsmall : Finset ℕ := D.filter fun d => d ≤ z
  let T : ℕ → ℕ → ℝ := fun d e =>
    |s.selbergWeights d * s.selbergWeights e *
      BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)|
  have hsubset : Dsmall ⊆ Finset.Icc 1 z := by
    intro d hd
    obtain ⟨hdD, hdz⟩ := Finset.mem_filter.mp hd
    have hdpositive : 0 < d := Nat.pos_of_mem_divisors hdD
    exact Finset.mem_Icc.mpr ⟨hdpositive, hdz⟩
  have hinner (d : ℕ) :
      (∑ e ∈ D, T d e) = ∑ e ∈ Dsmall, T d e := by
    unfold Dsmall
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs with hez
    · rfl
    · have hezero := selberg_optimized_weight_eq_zero_above_cutoff
        s z e hlevel (Nat.lt_of_not_ge hez)
      simp [T, hezero]
  have houter :
      (∑ d ∈ D, ∑ e ∈ Dsmall, T d e) =
        ∑ d ∈ Dsmall, ∑ e ∈ Dsmall, T d e := by
    unfold Dsmall
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    split_ifs with hdz
    · rfl
    · have hdzero := selberg_optimized_weight_eq_zero_above_cutoff
        s z d hlevel (Nat.lt_of_not_ge hdz)
      simp [T, hdzero]
  calc
    BoundingSieve.errSum (s := s.toBoundingSieve)
        (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ D, ∑ e ∈ D, T d e :=
      selberg_optimized_errSum_le_lcm_double_divisor_sum s
    _ = ∑ d ∈ D, ∑ e ∈ Dsmall, T d e := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hinner d
    _ = ∑ d ∈ Dsmall, ∑ e ∈ Dsmall, T d e := houter
    _ ≤ ∑ d ∈ Dsmall, ∑ e ∈ Finset.Icc 1 z, T d e := by
      apply Finset.sum_le_sum
      intro d hd
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun e he hnot => abs_nonneg _)
    _ ≤ ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, T d e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun d hd hnot => Finset.sum_nonneg fun e he => abs_nonneg _)
theorem actualAffineSelberg_optimized_errSum_le_fourth_power
    (P : Finset ℕ) (N z u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p)) :
    let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
      hprime hlarge hz
    BoundingSieve.errSum (s := s.toBoundingSieve)
        (SelbergSieve.selbergMuPlus s) ≤ (z : ℝ) ^ 4 := by
  let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
    hprime hlarge hz
  change
    BoundingSieve.errSum (s := s.toBoundingSieve)
        (SelbergSieve.selbergMuPlus s) ≤ (z : ℝ) ^ 4
  calc
    BoundingSieve.errSum (s := s.toBoundingSieve)
        (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ Finset.Icc 1 z,
        ∑ e ∈ Finset.Icc 1 z,
          |s.selbergWeights d * s.selbergWeights e *
            BoundingSieve.rem (s := s.toBoundingSieve) (Nat.lcm d e)| :=
      selberg_optimized_errSum_le_lcm_double_cutoff_sum s z (by rfl)
    _ ≤ (z : ℝ) ^ 4 :=
      actualAffineSelberg_two_variable_remainder_le_fourth_power
        P N z u₁ v₁ u₂ v₂ hprime hlarge hz hu₁ hu₂ hdet
theorem actualAffineSelberg_sifted_card_le_optimized_fourth_power
    (P : Finset ℕ) (N z u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p)) :
    let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
      hprime hlarge hz
    (((Finset.range N).filter fun t =>
      Nat.Coprime (∏ p ∈ P, p)
        (affineSieveProduct u₁ v₁ u₂ v₂ t)).card : ℝ) ≤
      (N : ℝ) / s.selbergBoundingSum + (z : ℝ) ^ 4 := by
  let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
    hprime hlarge hz
  have hsifted := parameter_sifted_card_le_optimized_exact_errSum s
    (Finset.range N) (affineSieveProduct u₁ v₁ u₂ v₂)
    (by rfl) (by intro x hx; rfl)
  change
    (((Finset.range N).filter fun t =>
      Nat.Coprime (∏ p ∈ P, p)
        (affineSieveProduct u₁ v₁ u₂ v₂ t)).card : ℝ) ≤
      (N : ℝ) / s.selbergBoundingSum + (z : ℝ) ^ 4
  change
    (((Finset.range N).filter fun t =>
      Nat.Coprime (∏ p ∈ P, p)
        (affineSieveProduct u₁ v₁ u₂ v₂ t)).card : ℝ) ≤
      (N : ℝ) / s.selbergBoundingSum +
        BoundingSieve.errSum (s := s.toBoundingSieve)
          (SelbergSieve.selbergMuPlus s) at hsifted
  exact hsifted.trans (add_le_add (le_refl _)
    (actualAffineSelberg_optimized_errSum_le_fourth_power
      P N z u₁ v₁ u₂ v₂ hprime hlarge hz hu₁ hu₂ hdet))
theorem actualAffineSelberg_sifted_card_le_twoRootDenominator
    (P : Finset ℕ) (M N z u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ z ∧ Nat.Coprime p M)) :
    (((Finset.range N).filter fun t =>
      Nat.Coprime (∏ p ∈ P, p)
        (affineSieveProduct u₁ v₁ u₂ v₂ t)).card : ℝ) ≤
      (N : ℝ) / twoRootSelbergDenominator M z + (z : ℝ) ^ 4 := by
  let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
    hprime hlarge hz
  have hsifted := actualAffineSelberg_sifted_card_le_optimized_fourth_power
    P N z u₁ v₁ u₂ v₂ hprime hlarge hz hu₁ hu₂ hdet
  change
    (((Finset.range N).filter fun t =>
      Nat.Coprime (∏ p ∈ P, p)
        (affineSieveProduct u₁ v₁ u₂ v₂ t)).card : ℝ) ≤
      (N : ℝ) / s.selbergBoundingSum + (z : ℝ) ^ 4 at hsifted
  rw [affineSelbergBoundingSum_eq_twoRootDenominator
    s M z hM hPM rfl rfl hprimes] at hsifted
  exact hsifted
theorem actualAffineSelberg_large_prime_pair_card_le_twoRootDenominator
    (P : Finset ℕ) (M N z u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ z ∧ Nat.Coprime p M)) :
    (((Finset.range N).filter fun t =>
      (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime ∧
        z < u₁ * t + v₁ ∧ z < u₂ * t + v₂).card : ℝ) ≤
      (N : ℝ) / twoRootSelbergDenominator M z + (z : ℝ) ^ 4 := by
  let s := actualAffineSelbergSieve P N z u₁ v₁ u₂ v₂
    hprime hlarge hz
  have hpairs := large_prime_pair_card_le_parameter_sifted
    s (Finset.range N) (fun t => u₁ * t + v₁)
    (fun t => u₂ * t + v₂) z
      (fun p hp hdiv => ((hprimes p hp).mp hdiv).1)
  change
    (((Finset.range N).filter fun t =>
      (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime ∧
        z < u₁ * t + v₁ ∧ z < u₂ * t + v₂).card : ℝ) ≤
      (((Finset.range N).filter fun t =>
        Nat.Coprime (∏ p ∈ P, p)
          (affineSieveProduct u₁ v₁ u₂ v₂ t)).card : ℝ) at hpairs
  exact hpairs.trans
    (actualAffineSelberg_sifted_card_le_twoRootDenominator
      P M N z u₁ v₁ u₂ v₂ hprime hlarge hz hu₁ hu₂ hdet
        hM hPM hprimes)
theorem twoAffinePrimeParameters_card_le_large_and_small_exceptions
    (N z u₁ v₁ u₂ v₂ : ℕ)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    (twoAffinePrimeParameters N u₁ v₁ u₂ v₂).card ≤
      ((Finset.range N).filter fun t =>
        (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime ∧
          z < u₁ * t + v₁ ∧ z < u₂ * t + v₂).card +
        2 * Nat.primeCounting z := by
  let large : Finset ℕ := (Finset.range N).filter fun t =>
    (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime ∧
      z < u₁ * t + v₁ ∧ z < u₂ * t + v₂
  let exceptions := twoAffineSmallPrimeExceptions N z u₁ v₁ u₂ v₂
  have hsubset :
      twoAffinePrimeParameters N u₁ v₁ u₂ v₂ ⊆ large ∪ exceptions := by
    intro t ht
    obtain ⟨htN, hprime₁, hprime₂⟩ := Finset.mem_filter.mp ht
    by_cases hsmall₁ : u₁ * t + v₁ ≤ z
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨htN, Nat.mem_primesLE.mpr ⟨hsmall₁, hprime₁⟩⟩
    by_cases hsmall₂ : u₂ * t + v₂ ≤ z
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨htN, Nat.mem_primesLE.mpr ⟨hsmall₂, hprime₂⟩⟩
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨htN, hprime₁, hprime₂, by omega, by omega⟩
  have hcard := Finset.card_le_card hsubset
  have hunion := Finset.card_union_le large exceptions
  have hexceptions := twoAffineSmallPrimeExceptions_card_le
    N z u₁ v₁ u₂ v₂ hu₁ hu₂
  change exceptions.card ≤ 2 * Nat.primeCounting z at hexceptions
  change (twoAffinePrimeParameters N u₁ v₁ u₂ v₂).card ≤
    large.card + 2 * Nat.primeCounting z
  omega
theorem actualAffineSelberg_all_prime_pair_card_le_twoRootDenominator
    (P : Finset ℕ) (M N z u₁ v₁ u₂ v₂ : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ z ∧ Nat.Coprime p M))
    (hu₁positive : 0 < u₁) (hu₂positive : 0 < u₂) :
    ((twoAffinePrimeParameters N u₁ v₁ u₂ v₂).card : ℝ) ≤
      (N : ℝ) / twoRootSelbergDenominator M z + (z : ℝ) ^ 4 +
        ((2 * Nat.primeCounting z : ℕ) : ℝ) := by
  have hdecomp := twoAffinePrimeParameters_card_le_large_and_small_exceptions
    N z u₁ v₁ u₂ v₂ hu₁positive hu₂positive
  have hreal :
      ((twoAffinePrimeParameters N u₁ v₁ u₂ v₂).card : ℝ) ≤
        (((Finset.range N).filter fun t =>
          (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime ∧
            z < u₁ * t + v₁ ∧ z < u₂ * t + v₂).card : ℝ) +
          ((2 * Nat.primeCounting z : ℕ) : ℝ) := by
    exact_mod_cast hdecomp
  exact hreal.trans (add_le_add
    (actualAffineSelberg_large_prime_pair_card_le_twoRootDenominator
      P M N z u₁ v₁ u₂ v₂ hprime hlarge hz hu₁ hu₂ hdet
      hM hPM hprimes) (le_refl _))
theorem primeCounting_le_self (z : ℕ) :
    Nat.primeCounting z ≤ z := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    (Nat.primesLE z).card ≤ (Finset.Icc 1 z).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpz, hpprime⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hpprime.pos, hpz⟩
    _ = z := by simp
theorem selbergSquareRootBlockCutoff_sq_pos_of_pos
    (n : ℕ) (hn : 0 < n) :
    0 < selbergSquareRootBlockCutoff n ^ 2 := by
  have hroot : 1 ≤ selbergFifthRootCutoff n := by
    unfold selbergFifthRootCutoff
    apply (Nat.le_nthRoot_iff (by norm_num : (5 : ℕ) ≠ 0)).mpr
    simpa using (Nat.succ_le_of_lt hn)
  have hblock : 0 < selbergSquareRootBlockCutoff n := by
    unfold selbergSquareRootBlockCutoff
    exact Nat.sqrt_pos.mpr (by omega)
  positivity
theorem selberg_block_cutoff_complete_remainder_normalized_tendsto_zero :
    Tendsto
      (fun n : ℕ =>
        (((selbergSquareRootBlockCutoff n ^ 2 : ℕ) : ℝ) ^ 4 +
          ((2 * Nat.primeCounting
            (selbergSquareRootBlockCutoff n ^ 2) : ℕ) : ℝ)) /
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
      atTop (nhds 0) := by
  have hmajor :
      Tendsto
        (fun n : ℕ =>
          (3 : ℝ) *
            ((selbergFifthRootCutoff n : ℝ) ^ 4 /
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)))
        atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds.mul
        selbergFifthRootCutoff_fourth_power_normalized_tendsto_zero :
          Tendsto
            (fun n : ℕ =>
              (3 : ℝ) *
                ((selbergFifthRootCutoff n : ℝ) ^ 4 /
                  ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)))
            atTop (nhds ((3 : ℝ) * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hmajor ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnone : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnone
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let z := selbergSquareRootBlockCutoff n ^ 2
    let w := selbergFifthRootCutoff n
    have hnreal : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnone : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnone
    have hdenominator :
        (0 : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by positivity
    have hwpos : 1 ≤ w := by
      unfold w selbergFifthRootCutoff
      apply (Nat.le_nthRoot_iff (by norm_num : (5 : ℕ) ≠ 0)).mpr
      norm_num
      omega
    have hzw : z ≤ w := selbergSquareRootBlockCutoff_sq_le n
    have hzwreal : (z : ℝ) ≤ w := by exact_mod_cast hzw
    have hwr : (1 : ℝ) ≤ w := by exact_mod_cast hwpos
    have hfourth : (z : ℝ) ^ 4 ≤ (w : ℝ) ^ 4 := by gcongr
    have hlinear : (w : ℝ) ≤ (w : ℝ) ^ 4 := by
      calc
        (w : ℝ) = (w : ℝ) * 1 := by ring
        _ ≤ (w : ℝ) * (w : ℝ) ^ 3 := by
          gcongr
          exact one_le_pow₀ hwr
        _ = (w : ℝ) ^ 4 := by ring
    have hprimecount : (Nat.primeCounting z : ℝ) ≤ (w : ℝ) ^ 4 := by
      calc
        (Nat.primeCounting z : ℝ) ≤ z := by
          exact_mod_cast primeCounting_le_self z
        _ ≤ w := hzwreal
        _ ≤ (w : ℝ) ^ 4 := hlinear
    have hnumerator :
        (z : ℝ) ^ 4 + ((2 * Nat.primeCounting z : ℕ) : ℝ) ≤
          (3 : ℝ) * (w : ℝ) ^ 4 := by
      push_cast
      nlinarith
    change
      ((z : ℝ) ^ 4 + ((2 * Nat.primeCounting z : ℕ) : ℝ)) /
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
        (3 : ℝ) *
          ((w : ℝ) ^ 4 / ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hdenominator).mpr hnumerator
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
theorem fixedVertex_generic_switched_factor_identity {s : ℝ}
    (hone : s ≠ 1) :
    s * (s - 3) / (s - 1) ^ 2 + 1 / (s - 1) =
      1 - 2 / (s - 1) ^ 2 := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hone
  field_simp
  ring
theorem fixedLabel_normalizedSwitchedFactor_nonneg
    (s : ℕ) (exceptional : Bool) (hlarge : 3 < s) :
    0 ≤ normalizedSwitchedFactor s exceptional := by
  have hsreal : (3 : ℝ) < s := by exact_mod_cast hlarge
  have hden : 0 < ((s : ℝ) - 1) ^ 2 := by nlinarith
  apply le_trans _ (normalized_switched_factor_lower s exceptional)
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hden).mpr
  nlinarith
theorem fixedLabel_normalizedSwitchedFactor_product_le_one
    (S : Finset ℕ) (hlarge : ∀ s ∈ S, 3 < s)
    (exceptional : ℕ → Bool) :
    (∏ s ∈ S, normalizedSwitchedFactor s (exceptional s)) ≤ 1 := by
  exact Finset.prod_le_one
    (fun s hs => fixedLabel_normalizedSwitchedFactor_nonneg
      s (exceptional s) (hlarge s hs))
    (fun s hs => normalized_switched_factor_upper s (exceptional s))
theorem fixedVertex_two_mul_eq_iff
    {K : Type*} [Field K] (y b : K) (htwo : (2 : K) ≠ 0) :
    (2 : K) * y = b ↔ y = b / 2 := by
  rw [mul_comm]
  exact (eq_div_iff htwo).symm
noncomputable def affineCrtRestrictedResidues
    {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcoprime : Pairwise fun i j => (a i).Coprime (a j))
    (T : ∀ i, Finset (ZMod (a i))) :
    Finset (ZMod (∏ i, a i)) := by
  classical
  exact (Fintype.piFinset T).image (ZMod.prodEquivPi a hcoprime).symm
theorem affineCrtRestrictedResidues_mem_iff
    {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcoprime : Pairwise fun i j => (a i).Coprime (a j))
    (T : ∀ i, Finset (ZMod (a i))) (y : ZMod (∏ i, a i)) :
    y ∈ affineCrtRestrictedResidues a hcoprime T ↔
      ∀ i, (ZMod.prodEquivPi a hcoprime y i) ∈ T i := by
  classical
  change y ∈ (Fintype.piFinset T).image
    (ZMod.prodEquivPi a hcoprime).symm ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    intro i
    rw [(ZMod.prodEquivPi a hcoprime).apply_symm_apply]
    exact Fintype.mem_piFinset.mp hf i
  · intro hy
    refine ⟨ZMod.prodEquivPi a hcoprime y,
      Fintype.mem_piFinset.mpr hy, ?_⟩
    exact (ZMod.prodEquivPi a hcoprime).symm_apply_apply y
theorem affineCrtRestrictedResidues_card
    {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcoprime : Pairwise fun i j => (a i).Coprime (a j))
    (T : ∀ i, Finset (ZMod (a i))) :
    (affineCrtRestrictedResidues a hcoprime T).card =
      ∏ i, (T i).card := by
  classical
  unfold affineCrtRestrictedResidues
  rw [Finset.card_image_of_injective _
    (ZMod.prodEquivPi a hcoprime).symm.injective,
    Fintype.card_piFinset]
theorem affineSelector_primeSupport_pairwise_coprime
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) :
    Pairwise fun (p q : S) =>
      (p : ℕ).Coprime (q : ℕ) := by
  intro p q hne
  have hp : (p : ℕ).Prime := hprime p p.property
  have hq : (q : ℕ).Prime := hprime q q.property
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv))
theorem affineSelector_primeSupport_divisors_eq_powerset_image
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).divisors =
      S.powerset.image fun T => ∏ p ∈ T, p := by
  classical
  have hWsq : Squarefree (∏ p ∈ S, p) :=
    Sieve.prodDistinctPrimes_squarefree S hprime
  have hWne : (∏ p ∈ S, p) ≠ 0 := hWsq.ne_zero
  ext d
  rw [Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hd, _⟩
    have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hd hWsq
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
    · rw [← Nat.primeFactors_prod hprime]
      exact Nat.primeFactors_mono hd hWne
    · exact Nat.prod_primeFactors_of_squarefree hdsq
  · rintro ⟨T, hT, rfl⟩
    exact ⟨Finset.prod_dvd_prod_of_subset T S id
      (Finset.mem_powerset.mp hT), hWne⟩
theorem affineSelector_primeSupport_subset_product_injective
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (↑S.powerset : Set (Finset ℕ)) := by
  intro T hT U hU heq
  have hTsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
  have hUsub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_coe.mp hU)
  have hTprime : ∀ p ∈ T, p.Prime :=
    fun p hp => hprime p (hTsub hp)
  have hUprime : ∀ p ∈ U, p.Prime :=
    fun p hp => hprime p (hUsub hp)
  have hfactor := congrArg Nat.primeFactors heq
  rwa [Nat.primeFactors_prod hTprime,
    Nat.primeFactors_prod hUprime] at hfactor
theorem affineSelector_sum_divisors_eq_powerset
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (f : ℕ → ℝ) :
    (∑ d ∈ (∏ p ∈ S, p).divisors, f d) =
      ∑ T ∈ S.powerset, f (∏ p ∈ T, p) := by
  classical
  rw [affineSelector_primeSupport_divisors_eq_powerset_image S hprime,
    Finset.sum_image]
  intro T hT U hU heq
  exact affineSelector_primeSupport_subset_product_injective S hprime
    (Finset.mem_coe.mpr hT) (Finset.mem_coe.mpr hU) heq
end Erdos689
end

section
open Finset
open Filter
open scoped BigOperators
namespace Erdos689
def affineProgressionLength (N W r : ℕ) : ℕ :=
  N / W + if r < N % W then 1 else 0
theorem affine_progression_mem_iff
    (N W r k : ℕ) (hW : 0 < W) (hr : r < W) :
    r + W * k < N ↔ k < affineProgressionLength N W r := by
  have hN := Nat.mod_add_div N W
  by_cases hlast : r < N % W
  · simp only [affineProgressionLength, hlast, ↓reduceIte]
    constructor
    · intro hk
      have hdiv : (r + W * k) / W ≤ N / W :=
        Nat.div_le_div_right (Nat.le_of_lt hk)
      have hquot : (r + W * k) / W = k := by
        rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hr, Nat.zero_add]
      omega
    · intro hk
      have hkle : k ≤ N / W := by omega
      have hmul : W * k ≤ W * (N / W) :=
        Nat.mul_le_mul_left W hkle
      omega
  · simp only [affineProgressionLength, hlast, ↓reduceIte, Nat.add_zero]
    constructor
    · intro hk
      have hdiv : (r + W * k) / W ≤ N / W :=
        Nat.div_le_div_right (Nat.le_of_lt hk)
      have hquot : (r + W * k) / W = k := by
        rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hr, Nat.zero_add]
      have hkle : k ≤ N / W := by omega
      rcases Nat.lt_or_eq_of_le hkle with hlt | heq
      · exact hlt
      · subst k
        omega
    · intro hk
      have hsucc : k + 1 ≤ N / W := by omega
      have hmul : W * (k + 1) ≤ W * (N / W) :=
        Nat.mul_le_mul_left W hsucc
      have hdistribute : W * (k + 1) = W * k + W := by ring
      omega
theorem affine_residue_filter_card_eq_progression
    (N W r : ℕ) (hW : 0 < W) (hr : r < W)
    (predicate : ℕ → Prop) [DecidablePred predicate] :
    (((Finset.range N).filter fun t => t % W = r ∧ predicate t).card) =
      ((Finset.range (affineProgressionLength N W r)).filter
        fun k => predicate (r + W * k)).card := by
  classical
  let source := (Finset.range N).filter fun t => t % W = r ∧ predicate t
  let target := (Finset.range (affineProgressionLength N W r)).filter
    fun k => predicate (r + W * k)
  have hsets : source = target.image (fun k => r + W * k) := by
    ext t
    simp only [source, target, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨ht, hresidue, hpredicate⟩
      have hrepresentation : r + W * (t / W) = t := by
        simpa [hresidue] using (Nat.mod_add_div t W)
      refine ⟨t / W, ⟨?_, ?_⟩, ?_⟩
      · apply (affine_progression_mem_iff N W r (t / W) hW hr).mp
        simpa [hrepresentation] using ht
      · simpa [hrepresentation] using hpredicate
      · exact hrepresentation
    · rintro ⟨k, ⟨hk, hpredicate⟩, rfl⟩
      exact ⟨(affine_progression_mem_iff N W r k hW hr).mpr hk,
        by simp [Nat.add_mod, Nat.mod_eq_of_lt hr], hpredicate⟩
  have hinjective : Function.Injective (fun k : ℕ => r + W * k) := by
    intro k k' heq
    exact Nat.mul_left_cancel hW (Nat.add_left_cancel heq)
  change source.card = target.card
  rw [hsets, Finset.card_image_of_injective _ hinjective]
theorem affine_progression_length_real_le
    (N W r : ℕ) :
    (affineProgressionLength N W r : ℝ) ≤
      (N : ℝ) / (W : ℝ) + 1 := by
  unfold affineProgressionLength
  have hdivision : ((N / W : ℕ) : ℝ) ≤ (N : ℝ) / (W : ℝ) :=
    Nat.cast_div_le
  split_ifs with h
  · push_cast
    linarith
  · push_cast
    linarith
theorem affine_progression_affine_value
    (u v W r k : ℕ) :
    u * (r + W * k) + v = (u * W) * k + (u * r + v) := by
  ring
theorem affine_progression_slope_not_dvd
    (p u W : ℕ) (hp : p.Prime)
    (hu : ¬ p ∣ u) (hW : ¬ p ∣ W) :
    ¬ p ∣ u * W := by
  intro h
  exact (hp.dvd_mul.mp h).elim hu hW
theorem affine_progression_determinant_nondegenerate
    (p W r u₁ v₁ u₂ v₂ : ℕ) (hp : p.Prime)
    (hW : ¬ p ∣ W)
    (hdet : (u₁ : ZMod p) * (v₂ : ZMod p) ≠
      (u₂ : ZMod p) * (v₁ : ZMod p)) :
    ((u₁ * W : ℕ) : ZMod p) * ((u₂ * r + v₂ : ℕ) : ZMod p) ≠
      ((u₂ * W : ℕ) : ZMod p) * ((u₁ * r + v₁ : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have hWnonzero : (W : ZMod p) ≠ 0 := by
    intro hzero
    exact hW ((ZMod.natCast_eq_zero_iff W p).mp hzero)
  have hproduct :
      (W : ZMod p) *
        ((u₁ : ZMod p) * (v₂ : ZMod p) -
          (u₂ : ZMod p) * (v₁ : ZMod p)) = 0 := by
    push_cast at heq
    linear_combination heq
  exact hdet (sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_left hWnonzero))
theorem affine_sieve_prime_not_dvd_progression_modulus
    (P : Finset ℕ) (M W p : ℕ)
    (hp : p.Prime) (hpP : p ∈ P)
    (hPM : Nat.Coprime (∏ q ∈ P, q) M)
    (hWM : W ∣ M) :
    ¬ p ∣ W := by
  have hpProduct : p ∣ ∏ q ∈ P, q :=
    Finset.dvd_prod_of_mem (fun q : ℕ => q) hpP
  have hpM : Nat.Coprime p M := hPM.coprime_dvd_left hpProduct
  intro hpW
  exact (hp.coprime_iff_not_dvd.mp hpM) (dvd_trans hpW hWM)
theorem affine_progression_prime_pair_card_eq
    (N W r u₁ v₁ u₂ v₂ : ℕ)
    (hW : 0 < W) (hr : r < W) :
    (((Finset.range N).filter fun t =>
      t % W = r ∧ (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) =
      (twoAffinePrimeParameters (affineProgressionLength N W r)
        (u₁ * W) (u₁ * r + v₁) (u₂ * W) (u₂ * r + v₂)).card := by
  simpa [twoAffinePrimeParameters, affine_progression_affine_value] using
    affine_residue_filter_card_eq_progression N W r hW hr
      (fun t => (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime)
theorem actualAffineProgression_prime_pair_card_le_twoRootDenominator
    (P : Finset ℕ) (M N z W r u₁ v₁ u₂ v₂ : ℕ)
    (hW : 0 < W) (hr : r < W)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬ p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬ p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hWM : W ∣ M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ z ∧ Nat.Coprime p M))
    (hu₁positive : 0 < u₁) (hu₂positive : 0 < u₂) :
    ((((Finset.range N).filter fun t =>
      t % W = r ∧ (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) : ℝ) ≤
      (affineProgressionLength N W r : ℝ) /
        twoRootSelbergDenominator M z + (z : ℝ) ^ 4 +
          ((2 * Nat.primeCounting z : ℕ) : ℝ) := by
  have havoid : ∀ p ∈ P, ¬ p ∣ W := fun p hp =>
    affine_sieve_prime_not_dvd_progression_modulus
      P M W p (hprime p hp) hp hPM hWM
  have hbound := actualAffineSelberg_all_prime_pair_card_le_twoRootDenominator
    P M (affineProgressionLength N W r) z
    (u₁ * W) (u₁ * r + v₁) (u₂ * W) (u₂ * r + v₂)
    hprime hlarge hz
    (fun p hp => affine_progression_slope_not_dvd
      p u₁ W (hprime p hp) (hu₁ p hp) (havoid p hp))
    (fun p hp => affine_progression_slope_not_dvd
      p u₂ W (hprime p hp) (hu₂ p hp) (havoid p hp))
    (fun p hp => affine_progression_determinant_nondegenerate
      p W r u₁ v₁ u₂ v₂ (hprime p hp) (havoid p hp) (hdet p hp))
    hM hPM hprimes (Nat.mul_pos hu₁positive hW)
      (Nat.mul_pos hu₂positive hW)
  rw [affine_progression_prime_pair_card_eq
    N W r u₁ v₁ u₂ v₂ hW hr]
  exact hbound
theorem actualAffineProgression_prime_pair_card_le_density
    (P : Finset ℕ) (M N z W r u₁ v₁ u₂ v₂ : ℕ)
    (hW : 0 < W) (hr : r < W)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬ p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬ p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hWM : W ∣ M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ z ∧ Nat.Coprime p M))
    (hu₁positive : 0 < u₁) (hu₂positive : 0 < u₂) :
    ((((Finset.range N).filter fun t =>
      t % W = r ∧ (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) : ℝ) ≤
      ((N : ℝ) / (W : ℝ) + 1) /
        twoRootSelbergDenominator M z + (z : ℝ) ^ 4 +
          ((2 * Nat.primeCounting z : ℕ) : ℝ) := by
  calc
    ((((Finset.range N).filter fun t =>
      t % W = r ∧ (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) : ℝ) ≤
        (affineProgressionLength N W r : ℝ) /
          twoRootSelbergDenominator M z + (z : ℝ) ^ 4 +
            ((2 * Nat.primeCounting z : ℕ) : ℝ) :=
      actualAffineProgression_prime_pair_card_le_twoRootDenominator
        P M N z W r u₁ v₁ u₂ v₂ hW hr hprime hlarge hz hu₁ hu₂
        hdet hM hPM hWM hprimes hu₁positive hu₂positive
    _ ≤ ((N : ℝ) / (W : ℝ) + 1) /
          twoRootSelbergDenominator M z + (z : ℝ) ^ 4 +
            ((2 * Nat.primeCounting z : ℕ) : ℝ) := by
      have hdenominator : 0 ≤ twoRootSelbergDenominator M z :=
        twoRootSelbergDenominator_nonneg hM z
      gcongr
      exact affine_progression_length_real_le N W r
theorem affine_selected_filter_card_eq_sum
    (N W : ℕ) (residues : Finset ℕ)
    (predicate : ℕ → Prop) [DecidablePred predicate] :
    (((Finset.range N).filter fun t =>
      t % W ∈ residues ∧ predicate t).card) =
      ∑ r ∈ residues,
        (((Finset.range N).filter fun t =>
          t % W = r ∧ predicate t).card) := by
  classical
  have hpartition := Finset.sum_card_fiberwise_eq_card_filter
    ((Finset.range N).filter predicate) residues (fun t => t % W)
  calc
    (((Finset.range N).filter fun t =>
      t % W ∈ residues ∧ predicate t).card) =
        (((Finset.range N).filter predicate).filter
          fun t => t % W ∈ residues).card := by
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      tauto
    _ = ∑ r ∈ residues,
          (((Finset.range N).filter predicate).filter
            fun t => t % W = r).card := hpartition.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      tauto
theorem actualAffineSelected_prime_pair_card_le_density
    (P residues : Finset ℕ) (M N z W u₁ v₁ u₂ v₂ : ℕ)
    (hW : 0 < W) (hresidues : ∀ r ∈ residues, r < W)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hz : 0 < z)
    (hu₁ : ∀ p ∈ P, ¬ p ∣ u₁)
    (hu₂ : ∀ p ∈ P, ¬ p ∣ u₂)
    (hdet : ∀ p ∈ P,
      (u₁ : ZMod p) * (v₂ : ZMod p) ≠
        (u₂ : ZMod p) * (v₁ : ZMod p))
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hWM : W ∣ M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ z ∧ Nat.Coprime p M))
    (hu₁positive : 0 < u₁) (hu₂positive : 0 < u₂) :
    ((((Finset.range N).filter fun t =>
      t % W ∈ residues ∧
        (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) : ℝ) ≤
      (residues.card : ℝ) *
        (((N : ℝ) / (W : ℝ) + 1) /
          twoRootSelbergDenominator M z + (z : ℝ) ^ 4 +
            ((2 * Nat.primeCounting z : ℕ) : ℝ)) := by
  have hpartition := affine_selected_filter_card_eq_sum N W residues
    (fun t => (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime)
  have hpartitionReal :
      ((((Finset.range N).filter fun t =>
        t % W ∈ residues ∧
          (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) : ℝ) =
        ∑ r ∈ residues,
          ((((Finset.range N).filter fun t =>
            t % W = r ∧
              (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) : ℝ) := by
    exact_mod_cast hpartition
  rw [hpartitionReal]
  calc
    (∑ r ∈ residues,
      ((((Finset.range N).filter fun t =>
        t % W = r ∧
          (u₁ * t + v₁).Prime ∧ (u₂ * t + v₂).Prime).card) : ℝ)) ≤
        ∑ _r ∈ residues,
          (((N : ℝ) / (W : ℝ) + 1) /
            twoRootSelbergDenominator M z + (z : ℝ) ^ 4 +
              ((2 * Nat.primeCounting z : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      exact actualAffineProgression_prime_pair_card_le_density
        P M N z W r u₁ v₁ u₂ v₂ hW (hresidues r hr)
        hprime hlarge hz hu₁ hu₂ hdet hM hPM hWM hprimes
        hu₁positive hu₂positive
    _ = _ := by
      simp
      ring
theorem switchedHits_mul_eq_of_support_residue
    (S : Finset ℕ) (b : ℕ → ℕ) (c t r : ℕ)
    (hresidue : t % (∏ s ∈ S, s) = r) :
    switchedHits S b (c * t) = switchedHits S b (c * r) := by
  unfold switchedHits
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hhit⟩
    refine ⟨hp, ?_⟩
    have hdiv : p ∣ ∏ s ∈ S, s :=
      Finset.dvd_prod_of_mem (fun s : ℕ => s) hp
    have hmod : t % p = r % p := by
      calc
        t % p = (t % (∏ s ∈ S, s)) % p :=
          (Nat.mod_mod_of_dvd t hdiv).symm
        _ = r % p := by rw [hresidue]
    have hmul : (c * t) % p = (c * r) % p := by
      simp [Nat.mul_mod, hmod]
    change b p % p = (c * t) % p at hhit
    change b p % p = (c * r) % p
    exact hhit.trans hmul
  · rintro ⟨hp, hhit⟩
    refine ⟨hp, ?_⟩
    have hdiv : p ∣ ∏ s ∈ S, s :=
      Finset.dvd_prod_of_mem (fun s : ℕ => s) hp
    have hmod : t % p = r % p := by
      calc
        t % p = (t % (∏ s ∈ S, s)) % p :=
          (Nat.mod_mod_of_dvd t hdiv).symm
        _ = r % p := by rw [hresidue]
    have hmul : (c * t) % p = (c * r) % p := by
      simp [Nat.mul_mod, hmod]
    change b p % p = (c * r) % p at hhit
    change b p % p = (c * t) % p
    exact hhit.trans hmul.symm
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
theorem labelFiber_prime_parameter_unique_residue
    (a d z q q₀ : ℕ)
    (hcoprime : Nat.Coprime a (2 * d))
    (hq : 2 * d ∣ a * q + z)
    (hq₀ : 2 * d ∣ a * q₀ + z) :
    q % (2 * d) = q₀ % (2 * d) := by
  have hfirst : Nat.ModEq (2 * d) (a * q + z) 0 :=
    Nat.modEq_zero_iff_dvd.mpr hq
  have hsecond : Nat.ModEq (2 * d) (a * q₀ + z) 0 :=
    Nat.modEq_zero_iff_dvd.mpr hq₀
  have hsum : Nat.ModEq (2 * d) (a * q + z) (a * q₀ + z) :=
    hfirst.trans hsecond.symm
  have hproducts := Nat.ModEq.add_right_cancel' z hsum
  exact Nat.ModEq.cancel_left_of_coprime hcoprime.symm hproducts
theorem labelFiber_second_prime_progression_value
    (a d z q₀ r₀ k : ℕ)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    a * (q₀ + (2 * d) * k) + z =
      (2 * d) * (r₀ + a * k) := by
  calc
    a * (q₀ + (2 * d) * k) + z =
        (a * q₀ + z) + (2 * d) * (a * k) := by ring
    _ = (2 * d) * r₀ + (2 * d) * (a * k) := by rw [← hseed]
    _ = (2 * d) * (r₀ + a * k) := by ring
def actualLabelFiberProgressionSelectors
    (S : Finset ℕ) (b : ℕ → ℕ) (z a d q₀ k : ℕ) : Prop :=
  switchedHits S b (2 * a * (q₀ + 2 * d * k)) = 0 ∧
    switchedHits S b (2 * (a * (q₀ + 2 * d * k) + z)) = 0
noncomputable def actualLabelFiberSelectorResidues
    (S : Finset ℕ) (b : ℕ → ℕ) (z a d q₀ : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (∏ s ∈ S, s)).filter fun k =>
    actualLabelFiberProgressionSelectors S b z a d q₀ k
theorem labelFiber_switchedHits_eq_of_support_mod
    (S : Finset ℕ) (b : ℕ → ℕ) (x y : ℕ)
    (hmod : x % (∏ s ∈ S, s) = y % (∏ s ∈ S, s)) :
    switchedHits S b x = switchedHits S b y := by
  have hleft := switchedHits_mul_eq_of_support_residue
    S b 1 x (x % (∏ s ∈ S, s)) rfl
  have hright := switchedHits_mul_eq_of_support_residue
    S b 1 y (y % (∏ s ∈ S, s)) rfl
  calc
    switchedHits S b x = switchedHits S b (x % (∏ s ∈ S, s)) := by
      simpa using hleft
    _ = switchedHits S b (y % (∏ s ∈ S, s)) := by rw [hmod]
    _ = switchedHits S b y := by simpa using hright.symm
theorem labelFiber_progression_selectors_iff_residue
    (S : Finset ℕ) (b : ℕ → ℕ) (z a d q₀ k : ℕ)
    (hW : 0 < ∏ s ∈ S, s) :
    actualLabelFiberProgressionSelectors S b z a d q₀ k ↔
      k % (∏ s ∈ S, s) ∈
        actualLabelFiberSelectorResidues S b z a d q₀ := by
  classical
  unfold actualLabelFiberSelectorResidues
  rw [Finset.mem_filter, Finset.mem_range]
  have hcanonical : k % (∏ s ∈ S, s) < ∏ s ∈ S, s :=
    Nat.mod_lt k hW
  let W := ∏ s ∈ S, s
  have hq :
      (q₀ + 2 * d * k) % W =
        (q₀ + 2 * d * (k % W)) % W := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hfirst :
      (2 * a * (q₀ + 2 * d * k)) % W =
        (2 * a * (q₀ + 2 * d * (k % W))) % W := by
    simp [Nat.mul_mod, hq]
  have hsecond :
      (2 * (a * (q₀ + 2 * d * k) + z)) % W =
        (2 * (a * (q₀ + 2 * d * (k % W)) + z)) % W := by
    simp [Nat.mul_mod, Nat.add_mod, hq]
  have hfirstHits := labelFiber_switchedHits_eq_of_support_mod
    S b (2 * a * (q₀ + 2 * d * k))
      (2 * a * (q₀ + 2 * d * (k % W))) hfirst
  have hsecondHits := labelFiber_switchedHits_eq_of_support_mod
    S b (2 * (a * (q₀ + 2 * d * k) + z))
      (2 * (a * (q₀ + 2 * d * (k % W)) + z)) hsecond
  dsimp [W] at hfirstHits hsecondHits
  unfold actualLabelFiberProgressionSelectors
  simp [hcanonical, hfirstHits, hsecondHits]
theorem labelFiber_solution_eq_seed_progression
    (a d z q₀ r₀ q r : ℕ)
    (hd : 0 < d) (hq₀ : q₀ < 2 * d)
    (hcoprime : Nat.Coprime a (2 * d))
    (hseed : 2 * d * r₀ = a * q₀ + z)
    (hsolution : 2 * d * r = a * q + z) :
    q = q₀ + (2 * d) * (q / (2 * d)) ∧
      r = r₀ + a * (q / (2 * d)) := by
  have hqdiv : 2 * d ∣ a * q + z := hsolution ▸ dvd_mul_right _ _
  have hq₀div : 2 * d ∣ a * q₀ + z := hseed ▸ dvd_mul_right _ _
  have hresidue := labelFiber_prime_parameter_unique_residue
    a d z q q₀ hcoprime hqdiv hq₀div
  rw [Nat.mod_eq_of_lt hq₀] at hresidue
  have hfirst : q = q₀ + (2 * d) * (q / (2 * d)) := by
    simpa [hresidue] using (Nat.mod_add_div q (2 * d)).symm
  refine ⟨hfirst, ?_⟩
  have hvalue := labelFiber_second_prime_progression_value
    a d z q₀ r₀ (q / (2 * d)) hseed
  have heq : 2 * d * r = (2 * d) * (r₀ + a * (q / (2 * d))) := by
    calc
      2 * d * r = a * q + z := hsolution
      _ = a * (q₀ + (2 * d) * (q / (2 * d))) + z := by rw [← hfirst]
      _ = (2 * d) * (r₀ + a * (q / (2 * d))) := hvalue
  exact Nat.mul_left_cancel (by omega : 0 < 2 * d) heq
theorem mem_labelFiberSwitchedPrimeParameters_iff
    (S : Finset ℕ) (b : ℕ → ℕ) (n z a d q : ℕ) :
    q ∈ labelFiberSwitchedPrimeParameters S b n z a d ↔
      q ∈ Finset.Icc 1 n ∧ q.Prime ∧
        (∃ r ∈ Finset.Icc 1 n,
          r.Prime ∧ 2 * d * r = a * q + z) ∧
        switchedHits S b (2 * a * q) = 0 ∧
          switchedHits S b (2 * (a * q + z)) = 0 := by
  classical
  simp only [labelFiberSwitchedPrimeParameters,
    labelFiberPrimeParameters, Finset.mem_filter]
  tauto
theorem labelFiber_affine_determinant_nondegenerate
    (p a d z q₀ r₀ : ℕ)
    (hseed : 2 * d * r₀ = a * q₀ + z)
    (hz : ¬ p ∣ z) :
    ((2 * d : ℕ) : ZMod p) * (r₀ : ZMod p) ≠
      (a : ZMod p) * (q₀ : ZMod p) := by
  intro heq
  have hseedcast := congrArg (fun t : ℕ => (t : ZMod p)) hseed
  push_cast at hseedcast
  push_cast at heq
  have hzero : (z : ZMod p) = 0 := by
    linear_combination heq - hseedcast
  exact hz ((ZMod.natCast_eq_zero_iff z p).mp hzero)
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
noncomputable def fixedLabelAdmissibleResidues
    (K : Type*) [Field K] [Fintype K] (z b : K) : Finset K := by
  classical
  exact Finset.univ.filter fun x =>
    x ≠ 0 ∧ x + z ≠ 0 ∧
      (2 : K) * x ≠ b ∧ (2 : K) * (x + z) ≠ b
theorem fixedLabelAdmissibleResidues_eq_erase
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (z b : K) (htwo : (2 : K) ≠ 0) :
    fixedLabelAdmissibleResidues K z b =
      (((Finset.univ.erase 0).erase (-z)).erase
        (b / 2)).erase (b / 2 - z) := by
  classical
  ext x
  simp only [fixedLabelAdmissibleResidues, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_erase]
  have hfirst : (2 : K) * x ≠ b ↔ x ≠ b / 2 :=
    not_congr (fixedVertex_two_mul_eq_iff x b htwo)
  have hsecond : (2 : K) * (x + z) ≠ b ↔ x ≠ b / 2 - z := by
    constructor
    · intro h heq
      apply h
      apply (fixedVertex_two_mul_eq_iff (x + z) b htwo).mpr
      linear_combination heq
    · intro h heq
      apply h
      have hvalue :=
        (fixedVertex_two_mul_eq_iff (x + z) b htwo).mp heq
      linear_combination hvalue
  have hnonzero : x + z ≠ 0 ↔ x ≠ -z := by
    constructor
    · intro h heq
      apply h
      rw [heq]
      simp
    · intro h heq
      apply h
      linear_combination heq
  rw [hfirst, hsecond, hnonzero]
  tauto
theorem fixedLabel_neg_ne_self
    {K : Type*} [Field K] (x : K)
    (htwo : (2 : K) ≠ 0) (hx : x ≠ 0) :
    -x ≠ x := by
  intro heq
  have hadd : x + x = 0 := by
    linear_combination -heq
  have hzero : (2 : K) * x = 0 := by
    simpa [two_mul] using hadd
  exact (mul_ne_zero htwo hx) hzero
theorem fixedLabelAdmissibleResidues_card_of_eq_half
    {K : Type*} [Field K] [Fintype K]
    (b : K) (htwo : (2 : K) ≠ 0) (hb : b ≠ 0) :
    (fixedLabelAdmissibleResidues K (b / 2) b).card =
      Fintype.card K - 3 := by
  classical
  have hc : b / (2 : K) ≠ 0 := div_ne_zero hb htwo
  have hneg : -(b / (2 : K)) ≠ b / 2 :=
    fixedLabel_neg_ne_self (b / 2) htwo hc
  rw [fixedLabelAdmissibleResidues_eq_erase (b / 2) b htwo]
  rw [sub_self, Finset.erase_eq_of_notMem (by simp)]
  have hcmem : b / (2 : K) ∈
      (Finset.univ.erase 0).erase (-(b / 2)) := by
    simp [hc, Ne.symm hneg]
  have hnegmem : -(b / (2 : K)) ∈ Finset.univ.erase 0 := by
    simp [hc]
  rw [Finset.card_erase_of_mem hcmem,
    Finset.card_erase_of_mem hnegmem,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
    Finset.card_univ]
  omega
theorem fixedLabelAdmissibleResidues_card_of_eq_neg_half
    {K : Type*} [Field K] [Fintype K]
    (b : K) (htwo : (2 : K) ≠ 0) (hb : b ≠ 0) :
    (fixedLabelAdmissibleResidues K (-(b / 2)) b).card =
      Fintype.card K - 3 := by
  classical
  have hc : b / (2 : K) ≠ 0 := div_ne_zero hb htwo
  have hdouble : b / 2 - -(b / 2) ≠ 0 := by
    intro h
    have hmul : (2 : K) * (b / 2) = 0 := by
      linear_combination h
    exact (mul_ne_zero htwo hc) hmul
  have hneq : b / 2 - -(b / 2) ≠ b / 2 := by
    intro h
    apply hc
    linear_combination h
  rw [fixedLabelAdmissibleResidues_eq_erase (-(b / 2)) b htwo]
  simp only [neg_neg, sub_neg_eq_add, Finset.erase_idem]
  have hdouble' : b / 2 + b / 2 ≠ (0 : K) := by
    simpa [sub_neg_eq_add] using hdouble
  have hneq' : b / 2 + b / 2 ≠ b / 2 := by
    simpa [sub_neg_eq_add] using hneq
  have hdoublemem : b / 2 + b / 2 ∈
      (Finset.univ.erase 0).erase (b / 2) := by
    simp [hdouble', hneq']
  have hcmem : b / (2 : K) ∈ Finset.univ.erase 0 := by
    simp [hc]
  rw [Finset.card_erase_of_mem hdoublemem,
    Finset.card_erase_of_mem hcmem,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
    Finset.card_univ]
  omega
theorem fixedLabelAdmissibleResidues_card_of_generic
    {K : Type*} [Field K] [Fintype K]
    (z b : K) (htwo : (2 : K) ≠ 0) (hb : b ≠ 0)
    (hz : z ≠ 0) (hplus : z ≠ b / 2)
    (hminus : z ≠ -(b / 2)) :
    (fixedLabelAdmissibleResidues K z b).card =
      Fintype.card K - 4 := by
  classical
  have hc : b / (2 : K) ≠ 0 := div_ne_zero hb htwo
  have hnegzero : -z ≠ 0 := neg_ne_zero.mpr hz
  have hcneg : b / (2 : K) ≠ -z := by
    intro heq
    apply hminus
    linear_combination heq
  have hshiftzero : b / 2 - z ≠ (0 : K) := by
    intro heq
    apply hplus
    exact (sub_eq_zero.mp heq).symm
  have hshiftneg : b / 2 - z ≠ -z := by
    intro heq
    apply hc
    linear_combination heq
  have hshiftc : b / 2 - z ≠ b / 2 := by
    intro heq
    apply hz
    exact sub_eq_self.mp heq
  rw [fixedLabelAdmissibleResidues_eq_erase z b htwo]
  have hshiftmem : b / 2 - z ∈
      ((Finset.univ.erase 0).erase (-z)).erase (b / 2) := by
    simp [hshiftzero, hshiftneg, hshiftc]
  have hcmem : b / (2 : K) ∈
      (Finset.univ.erase 0).erase (-z) := by
    simp [hc, hcneg]
  have hnegmem : -z ∈ Finset.univ.erase (0 : K) := by
    simp [hnegzero]
  rw [Finset.card_erase_of_mem hshiftmem,
    Finset.card_erase_of_mem hcmem,
    Finset.card_erase_of_mem hnegmem,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
    Finset.card_univ]
  omega
theorem fixedLabelAdmissibleResidues_card_zmod
    (p : ℕ) [Fact p.Prime] (hp : p.Prime) (hpodd : p ≠ 2)
    (z b : ZMod p) (hz : z ≠ 0) (hb : b ≠ 0) :
    (fixedLabelAdmissibleResidues (ZMod p) z b).card =
      if z = b / 2 ∨ z = -(b / 2) then p - 3 else p - 4 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact hpodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
  split_ifs with hexceptional
  · rcases hexceptional with hplus | hminus
    · subst z
      simpa using fixedLabelAdmissibleResidues_card_of_eq_half b htwo hb
    · subst z
      simpa using fixedLabelAdmissibleResidues_card_of_eq_neg_half b htwo hb
  · have hplus : z ≠ b / 2 := fun h => hexceptional (Or.inl h)
    have hminus : z ≠ -(b / 2) := fun h => hexceptional (Or.inr h)
    simpa using fixedLabelAdmissibleResidues_card_of_generic
      z b htwo hb hz hplus hminus
noncomputable def fixedLabelNaturalAdmissibleResidues
    (p z b : ℕ) : Finset (ZMod p) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    fixedLabelAdmissibleResidues (ZMod p)
      (z : ZMod p) (b : ZMod p)
  else ∅
theorem fixedLabelNaturalAdmissibleResidues_card
    (p z b : ℕ) (hp : p.Prime) (hpodd : p ≠ 2)
    (hz : (z : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    (fixedLabelNaturalAdmissibleResidues p z b).card =
      if (2 : ZMod p) * (z : ZMod p) = (b : ZMod p) ∨
          (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p)
        then p - 3 else p - 4 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact hpodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
  unfold fixedLabelNaturalAdmissibleResidues
  simp only [hp, ↓reduceDIte]
  rw [fixedLabelAdmissibleResidues_card_zmod
    p hp hpodd (z : ZMod p) (b : ZMod p) hz hb]
  congr 1
  rw [fixedVertex_two_mul_eq_iff (z : ZMod p) (b : ZMod p) htwo,
    fixedVertex_two_mul_eq_iff (-(z : ZMod p)) (b : ZMod p) htwo,
    neg_eq_iff_eq_neg]
noncomputable def actualFixedLabelPrincipalFactor
    (p z b : ℕ) : ℝ :=
  (p : ℝ) * ((fixedLabelNaturalAdmissibleResidues p z b).card : ℝ) /
    ((p : ℝ) - 1) ^ 2
noncomputable def actualFixedLabelLeftFactor
    (p z b : ℕ) : ℝ :=
  if (2 : ZMod p) * (z : ZMod p) = (b : ZMod p)
    then 0 else 1 / ((p : ℝ) - 1)
noncomputable def actualFixedLabelRightFactor
    (p z b : ℕ) : ℝ :=
  if (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p)
    then 0 else 1 / ((p : ℝ) - 1)
theorem fixedLabel_generic_three_state_factor_identity
    {s : ℝ} (hone : s ≠ 1) :
    s * (s - 4) / (s - 1) ^ 2 +
      1 / (s - 1) + 1 / (s - 1) =
        1 - 3 / (s - 1) ^ 2 := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hone
  field_simp
  ring
theorem actualFixedLabel_three_state_sum_eq
    (p z b : ℕ) (hp : p.Prime) (hlarge : 3 < p)
    (hz : (z : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    actualFixedLabelPrincipalFactor p z b +
      actualFixedLabelLeftFactor p z b +
      actualFixedLabelRightFactor p z b =
        normalizedSwitchedFactor p
          (decide ((2 : ZMod p) * (z : ZMod p) = (b : ZMod p) ∨
            (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpodd : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by omega
  have hp4 : 4 ≤ p := by omega
  have hone : (p : ℝ) ≠ 1 := by
    exact_mod_cast (show p ≠ 1 by omega)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact hpodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
  have hhalf : (b : ZMod p) / 2 ≠ 0 := div_ne_zero hb htwo
  have hdistinct : -((b : ZMod p) / 2) ≠ (b : ZMod p) / 2 :=
    fixedLabel_neg_ne_self ((b : ZMod p) / 2) htwo hhalf
  unfold actualFixedLabelPrincipalFactor actualFixedLabelLeftFactor
    actualFixedLabelRightFactor
  rw [fixedLabelNaturalAdmissibleResidues_card p z b hp hpodd hz hb]
  by_cases hplus : (2 : ZMod p) * (z : ZMod p) = (b : ZMod p)
  · have hminus : (2 : ZMod p) * (-(z : ZMod p)) ≠ (b : ZMod p) := by
      intro heq
      have hplus' :=
        (fixedVertex_two_mul_eq_iff (z : ZMod p) (b : ZMod p) htwo).mp hplus
      have hminus' :=
        (fixedVertex_two_mul_eq_iff (-(z : ZMod p)) (b : ZMod p) htwo).mp heq
      exact hdistinct
        (hminus'.symm.trans (congrArg Neg.neg hplus')).symm
    simp only [hplus, hminus, true_or, ↓reduceIte, decide_true,
      normalizedSwitchedFactor, add_zero]
    rw [Nat.cast_sub hp3]
    norm_num
    simpa [one_div] using fixedVertex_generic_switched_factor_identity hone
  · by_cases hminus : (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p)
    · simp only [hplus, hminus, or_true, ↓reduceIte, decide_true,
        normalizedSwitchedFactor, add_zero]
      rw [Nat.cast_sub hp3]
      norm_num
      simpa [one_div] using fixedVertex_generic_switched_factor_identity hone
    · simp only [hplus, hminus, or_self, ↓reduceIte, decide_false,
        normalizedSwitchedFactor, Bool.false_eq]
      rw [Nat.cast_sub hp4]
      norm_num
      simpa [one_div] using fixedLabel_generic_three_state_factor_identity hone
theorem fixedLabel_disjoint_powerset_three_state_sum
    (S : Finset ℕ) (left right principal : ℕ → ℝ) :
    (∑ A ∈ S.powerset, ∑ D ∈ S.powerset,
      if Disjoint A D then
        (∏ p ∈ A, left p) * (∏ p ∈ D, right p) *
          ∏ p ∈ S \ (A ∪ D), principal p
      else 0) =
        ∏ p ∈ S, (left p + right p + principal p) := by
  classical
  calc
    (∑ A ∈ S.powerset, ∑ D ∈ S.powerset,
      if Disjoint A D then
        (∏ p ∈ A, left p) * (∏ p ∈ D, right p) *
          ∏ p ∈ S \ (A ∪ D), principal p
      else 0) =
        ∑ A ∈ S.powerset,
          (∏ p ∈ A, left p) *
            ∑ D ∈ (S \ A).powerset,
              (∏ p ∈ D, right p) *
                ∏ p ∈ (S \ A) \ D, principal p := by
      apply Finset.sum_congr rfl
      intro A hA
      have hfilter :
          S.powerset.filter (fun D => Disjoint A D) =
            (S \ A).powerset := by
        ext D
        simp [Finset.subset_sdiff, disjoint_comm]
      rw [← Finset.sum_filter, hfilter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      have hdiff : S \ (A ∪ D) = (S \ A) \ D := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [hdiff]
      ring
    _ = ∑ A ∈ S.powerset,
          (∏ p ∈ A, left p) *
            ∏ p ∈ S \ A, (right p + principal p) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [← Finset.prod_add right principal (S \ A)]
    _ = ∏ p ∈ S, (left p + (right p + principal p)) :=
      (Finset.prod_add left (fun p => right p + principal p) S).symm
    _ = ∏ p ∈ S, (left p + right p + principal p) := by
      apply Finset.prod_congr rfl
      intro p _
      ring
theorem fixedLabel_coprime_double_divisor_sum_eq_product
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (left right principal : ℕ → ℝ) :
    (∑ a ∈ (∏ p ∈ S, p).divisors,
      ∑ d ∈ (∏ p ∈ S, p).divisors,
        if Nat.Coprime a d then
          (∏ p ∈ a.primeFactors, left p) *
            (∏ p ∈ d.primeFactors, right p) *
              ∏ p ∈ S \ (a.primeFactors ∪ d.primeFactors), principal p
        else 0) =
      ∏ p ∈ S, (left p + right p + principal p) := by
  classical
  calc
    (∑ a ∈ (∏ p ∈ S, p).divisors,
      ∑ d ∈ (∏ p ∈ S, p).divisors,
        if Nat.Coprime a d then
          (∏ p ∈ a.primeFactors, left p) *
            (∏ p ∈ d.primeFactors, right p) *
              ∏ p ∈ S \ (a.primeFactors ∪ d.primeFactors), principal p
        else 0) =
      ∑ A ∈ S.powerset, ∑ D ∈ S.powerset,
        if Disjoint A D then
          (∏ p ∈ A, left p) * (∏ p ∈ D, right p) *
            ∏ p ∈ S \ (A ∪ D), principal p
        else 0 := by
      rw [affineSelector_sum_divisors_eq_powerset S hprime]
      apply Finset.sum_congr rfl
      intro A hA
      rw [affineSelector_sum_divisors_eq_powerset S hprime]
      apply Finset.sum_congr rfl
      intro D hD
      have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
      have hDsub : D ⊆ S := Finset.mem_powerset.mp hD
      have hAprime : ∀ p ∈ A, p.Prime :=
        fun p hp => hprime p (hAsub hp)
      have hDprime : ∀ p ∈ D, p.Prime :=
        fun p hp => hprime p (hDsub hp)
      have hApos : 0 < ∏ p ∈ A, p :=
        Finset.prod_pos fun p hp => (hAprime p hp).pos
      have hDpos : 0 < ∏ p ∈ D, p :=
        Finset.prod_pos fun p hp => (hDprime p hp).pos
      have hcoprime :
          Nat.Coprime (∏ p ∈ A, p) (∏ p ∈ D, p) ↔
            Disjoint A D := by
        rw [← Nat.disjoint_primeFactors
          (Nat.ne_of_gt hApos) (Nat.ne_of_gt hDpos),
          Nat.primeFactors_prod hAprime,
          Nat.primeFactors_prod hDprime]
      simp only [hcoprime,
        Nat.primeFactors_prod hAprime,
        Nat.primeFactors_prod hDprime]
    _ = _ := fixedLabel_disjoint_powerset_three_state_sum
      S left right principal
noncomputable def actualFixedLabelDoubleCoefficientWeight
    (S : Finset ℕ) (z : ℕ) (b : ℕ → ℕ) (a d : ℕ) : ℝ :=
  if Nat.Coprime a d then
    (∏ p ∈ a.primeFactors,
      actualFixedLabelLeftFactor p z (b p)) *
    (∏ p ∈ d.primeFactors,
      actualFixedLabelRightFactor p z (b p)) *
    ∏ p ∈ S \ (a.primeFactors ∪ d.primeFactors),
      actualFixedLabelPrincipalFactor p z (b p)
  else 0
theorem actualFixedLabel_double_divisor_coefficient_sum_eq_product
    (S : Finset ℕ) (z : ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hz : ∀ p ∈ S, (z : ZMod p) ≠ 0)
    (hb : ∀ p ∈ S, (b p : ZMod p) ≠ 0) :
    (∑ c ∈ ((∏ p ∈ S, p).divisors.product
          (∏ p ∈ S, p).divisors),
      actualFixedLabelDoubleCoefficientWeight S z b c.1 c.2) =
        ∏ p ∈ S,
          normalizedSwitchedFactor p
            (decide ((2 : ZMod p) * (z : ZMod p) = (b p : ZMod p) ∨
              (2 : ZMod p) * (-(z : ZMod p)) = (b p : ZMod p))) := by
  classical
  have hsum :
      (∑ c ∈ ((∏ p ∈ S, p).divisors.product
          (∏ p ∈ S, p).divisors),
        actualFixedLabelDoubleCoefficientWeight S z b c.1 c.2) =
        ∑ a ∈ (∏ p ∈ S, p).divisors,
          ∑ d ∈ (∏ p ∈ S, p).divisors,
            actualFixedLabelDoubleCoefficientWeight S z b a d := by
    exact Finset.sum_product'
      (∏ p ∈ S, p).divisors (∏ p ∈ S, p).divisors
      (actualFixedLabelDoubleCoefficientWeight S z b)
  rw [hsum]
  unfold actualFixedLabelDoubleCoefficientWeight
  rw [fixedLabel_coprime_double_divisor_sum_eq_product S
    (fun p hp => (hsupport p hp).1)
    (fun p => actualFixedLabelLeftFactor p z (b p))
    (fun p => actualFixedLabelRightFactor p z (b p))
    (fun p => actualFixedLabelPrincipalFactor p z (b p))]
  apply Finset.prod_congr rfl
  intro p hp
  calc
    actualFixedLabelLeftFactor p z (b p) +
        actualFixedLabelRightFactor p z (b p) +
        actualFixedLabelPrincipalFactor p z (b p) =
      actualFixedLabelPrincipalFactor p z (b p) +
        actualFixedLabelLeftFactor p z (b p) +
        actualFixedLabelRightFactor p z (b p) := by ring
    _ = _ := actualFixedLabel_three_state_sum_eq p z (b p)
      (hsupport p hp).1 (hsupport p hp).2 (hz p hp) (hb p hp)
theorem actualFixedLabel_double_divisor_coefficient_sum_le_one
    (S : Finset ℕ) (z : ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hz : ∀ p ∈ S, (z : ZMod p) ≠ 0)
    (hb : ∀ p ∈ S, (b p : ZMod p) ≠ 0) :
    (∑ c ∈ ((∏ p ∈ S, p).divisors.product
          (∏ p ∈ S, p).divisors),
      actualFixedLabelDoubleCoefficientWeight S z b c.1 c.2) ≤ 1 := by
  rw [actualFixedLabel_double_divisor_coefficient_sum_eq_product
    S z b hsupport hz hb]
  exact fixedLabel_normalizedSwitchedFactor_product_le_one S
    (fun p hp => (hsupport p hp).2)
    (fun p => decide
      ((2 : ZMod p) * (z : ZMod p) = (b p : ZMod p) ∨
        (2 : ZMod p) * (-(z : ZMod p)) = (b p : ZMod p)))
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
def affineSupportUnit (S : Finset ℕ) (u v k : ℕ) : Prop :=
  ∀ p ∈ S, ¬ p ∣ u * k + v
theorem affineSupportUnit_iff_support_residue
    (S : Finset ℕ) (u v k : ℕ) :
    affineSupportUnit S u v (k % (∏ p ∈ S, p)) ↔
      affineSupportUnit S u v k := by
  unfold affineSupportUnit
  constructor
  · intro h p hp
    have hpW : p ∣ ∏ q ∈ S, q :=
      Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    have hparameter : (k % (∏ q ∈ S, q)) % p = k % p :=
      Nat.mod_mod_of_dvd k hpW
    have hvalue :
        (u * (k % (∏ q ∈ S, q)) + v) % p =
          (u * k + v) % p := by
      simp [Nat.add_mod, Nat.mul_mod, hparameter]
    intro hdiv
    apply h p hp
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [hvalue]
    exact Nat.dvd_iff_mod_eq_zero.mp hdiv
  · intro h p hp
    have hpW : p ∣ ∏ q ∈ S, q :=
      Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    have hparameter : (k % (∏ q ∈ S, q)) % p = k % p :=
      Nat.mod_mod_of_dvd k hpW
    have hvalue :
        (u * (k % (∏ q ∈ S, q)) + v) % p =
          (u * k + v) % p := by
      simp [Nat.add_mod, Nat.mul_mod, hparameter]
    intro hdiv
    apply h p hp
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [← hvalue]
    exact Nat.dvd_iff_mod_eq_zero.mp hdiv
noncomputable def actualLabelFiberUnitSelectorResidues
    (S : Finset ℕ) (b : ℕ → ℕ) (z a d q₀ r₀ : ℕ) : Finset ℕ := by
  classical
  exact (actualLabelFiberSelectorResidues S b z a d q₀).filter fun k =>
    affineSupportUnit S (2 * d) q₀ k ∧
      affineSupportUnit S a r₀ k
theorem actualLabelFiberUnitSelectorResidues_mem_mod_iff
    (S : Finset ℕ) (b : ℕ → ℕ) (z a d q₀ r₀ k : ℕ) :
    k % (∏ p ∈ S, p) ∈
        actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀ ↔
      k % (∏ p ∈ S, p) ∈
          actualLabelFiberSelectorResidues S b z a d q₀ ∧
        affineSupportUnit S (2 * d) q₀ k ∧
          affineSupportUnit S a r₀ k := by
  classical
  unfold actualLabelFiberUnitSelectorResidues
  rw [Finset.mem_filter,
    affineSupportUnit_iff_support_residue,
    affineSupportUnit_iff_support_residue]
theorem affine_prime_mem_support_of_not_supportUnit
    (S : Finset ℕ) (u v k : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hprime : (u * k + v).Prime)
    (hnot : ¬ affineSupportUnit S u v k) :
    u * k + v ∈ S := by
  classical
  simp only [affineSupportUnit, not_forall, not_not] at hnot
  obtain ⟨p, hp, hdiv⟩ := hnot
  have heq : p = u * k + v :=
    (Nat.prime_dvd_prime_iff_eq (hsupport p hp) hprime).mp hdiv
  exact heq ▸ hp
theorem actualLabelSelectedProgression_card_le_unit_refinement
    (S : Finset ℕ) (b : ℕ → ℕ)
    (N z a d q₀ r₀ : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (ha : 0 < a) (hd : 0 < d) :
    (((Finset.range N).filter fun k =>
      k % (∏ p ∈ S, p) ∈
          actualLabelFiberSelectorResidues S b z a d q₀ ∧
        ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime).card) ≤
      (((Finset.range N).filter fun k =>
        k % (∏ p ∈ S, p) ∈
            actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀ ∧
          ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime).card) +
        2 * S.card := by
  classical
  let source := (Finset.range N).filter fun k =>
    k % (∏ p ∈ S, p) ∈
        actualLabelFiberSelectorResidues S b z a d q₀ ∧
      ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime
  let refined := (Finset.range N).filter fun k =>
    k % (∏ p ∈ S, p) ∈
        actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀ ∧
      ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime
  let exceptions := affineValueParameters N (2 * d) q₀ S ∪
    affineValueParameters N a r₀ S
  have hsubset : source ⊆ refined ∪ exceptions := by
    intro k hk
    obtain ⟨hkN, hselector, hfirst, hsecond⟩ := Finset.mem_filter.mp hk
    by_cases hunitfirst : affineSupportUnit S (2 * d) q₀ k
    · by_cases hunitsecond : affineSupportUnit S a r₀ k
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        exact ⟨hkN,
          (actualLabelFiberUnitSelectorResidues_mem_mod_iff
            S b z a d q₀ r₀ k).mpr
              ⟨hselector, hunitfirst, hunitsecond⟩,
          hfirst, hsecond⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        exact ⟨hkN, affine_prime_mem_support_of_not_supportUnit
          S a r₀ k hsupport hsecond hunitsecond⟩
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨hkN, affine_prime_mem_support_of_not_supportUnit
        S (2 * d) q₀ k hsupport hfirst hunitfirst⟩
  have hcard := Finset.card_le_card hsubset
  have hunion := Finset.card_union_le refined exceptions
  have hexceptions : exceptions.card ≤ 2 * S.card := by
    calc
      exceptions.card ≤
          (affineValueParameters N (2 * d) q₀ S).card +
            (affineValueParameters N a r₀ S).card :=
        Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add
        (affineValueParameters_card_le N (2 * d) q₀ S (by omega))
        (affineValueParameters_card_le N a r₀ S ha)
      _ = 2 * S.card := by omega
  change source.card ≤ refined.card + 2 * S.card
  omega
noncomputable def edgeBoundedLabelFiberSwitchedPrimeParameters
    (S : Finset ℕ) (b : ℕ → ℕ) (n z a d : ℕ) : Finset ℕ := by
  classical
  exact (labelFiberSwitchedPrimeParameters S b n z a d).filter fun q =>
    2 * a * q ≤ n
theorem edgeBoundedLabelFiber_card_le_selected_progression
    (S : Finset ℕ) (b : ℕ → ℕ) (n z a d q₀ r₀ : ℕ)
    (hW : 0 < ∏ s ∈ S, s)
    (ha : 0 < a) (hd : 0 < d) (hq₀ : q₀ < 2 * d)
    (hcoprime : Nat.Coprime a (2 * d))
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (edgeBoundedLabelFiberSwitchedPrimeParameters S b n z a d).card ≤
      (((Finset.range
          (affineProgressionLength (n / (2 * a) + 1) (2 * d) q₀)).filter
        fun k =>
          k % (∏ s ∈ S, s) ∈
              actualLabelFiberSelectorResidues S b z a d q₀ ∧
            ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime).card) := by
  classical
  let source := edgeBoundedLabelFiberSwitchedPrimeParameters S b n z a d
  let target :=
    (Finset.range
      (affineProgressionLength (n / (2 * a) + 1) (2 * d) q₀)).filter
        fun k =>
          k % (∏ s ∈ S, s) ∈
              actualLabelFiberSelectorResidues S b z a d q₀ ∧
            ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime
  let parameter : ℕ → ℕ := fun q => q / (2 * d)
  have hrepresentation : ∀ q ∈ source,
      ∃ r : ℕ, r.Prime ∧
        q = q₀ + (2 * d) * parameter q ∧
        r = r₀ + a * parameter q := by
    intro q hq
    have hmember : q ∈ labelFiberSwitchedPrimeParameters S b n z a d :=
      (Finset.mem_filter.mp hq).1
    obtain ⟨_, _, ⟨r, _, hrprime, hequation⟩, _, _⟩ :=
      (mem_labelFiberSwitchedPrimeParameters_iff S b n z a d q).mp hmember
    obtain ⟨hqrepr, hrrepr⟩ :=
      labelFiber_solution_eq_seed_progression
        a d z q₀ r₀ q r hd hq₀ hcoprime hseed hequation
    exact ⟨r, hrprime, hqrepr, hrrepr⟩
  have hinjective : Set.InjOn parameter (↑source : Set ℕ) := by
    intro q hq q' hq' heq
    obtain ⟨r, _, hrepr, _⟩ :=
      hrepresentation q (Finset.mem_coe.mp hq)
    obtain ⟨r', _, hrepr', _⟩ :=
      hrepresentation q' (Finset.mem_coe.mp hq')
    rw [hrepr, hrepr', heq]
  calc
    source.card = (source.image parameter).card :=
      (Finset.card_image_iff.mpr hinjective).symm
    _ ≤ target.card := by
      apply Finset.card_le_card
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hqoriginal, hqbound⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hqprime, _, hfirst, hsecond⟩ :=
        (mem_labelFiberSwitchedPrimeParameters_iff S b n z a d q).mp hqoriginal
      obtain ⟨r, hrprime, hqrepr, hrrepr⟩ := hrepresentation q hq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ?_, ?_, ?_⟩
      · apply (affine_progression_mem_iff
          (n / (2 * a) + 1) (2 * d) q₀ (parameter q)
          (by omega) hq₀).mp
        have hqa : q ≤ n / (2 * a) := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * a)).mpr
          nlinarith
        omega
      · apply (labelFiber_progression_selectors_iff_residue
          S b z a d q₀ (parameter q) hW).mp
        unfold actualLabelFiberProgressionSelectors
        rw [← hqrepr]
        exact ⟨hfirst, hsecond⟩
      · have hvalue : (2 * d) * parameter q + q₀ = q := by omega
        rw [hvalue]
        exact hqprime
      · have hvalue : a * parameter q + r₀ = r := by omega
        rw [hvalue]
        exact hrprime
theorem edgeBoundedLabelFiber_card_le_unit_selected_progression
    (S : Finset ℕ) (b : ℕ → ℕ) (n z a d q₀ r₀ : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hW : 0 < ∏ s ∈ S, s)
    (ha : 0 < a) (hd : 0 < d) (hq₀ : q₀ < 2 * d)
    (hcoprime : Nat.Coprime a (2 * d))
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (edgeBoundedLabelFiberSwitchedPrimeParameters S b n z a d).card ≤
      (((Finset.range
          (affineProgressionLength (n / (2 * a) + 1) (2 * d) q₀)).filter
        fun k =>
          k % (∏ s ∈ S, s) ∈
              actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀ ∧
            ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime).card) +
          2 * S.card := by
  have hinjection := edgeBoundedLabelFiber_card_le_selected_progression
    S b n z a d q₀ r₀ hW ha hd hq₀ hcoprime hseed
  have hrefinement := actualLabelSelectedProgression_card_le_unit_refinement
    S b (affineProgressionLength (n / (2 * a) + 1) (2 * d) q₀)
    z a d q₀ r₀ hsupport ha hd
  omega
theorem edgeBoundedLabelFiber_card_le_unit_selected_sieve
    (S P : Finset ℕ) (b : ℕ → ℕ)
    (M n cutoff z a d q₀ r₀ : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hW : 0 < ∏ s ∈ S, s)
    (hd : 0 < d) (ha : 0 < a) (hq₀ : q₀ < 2 * d)
    (hcoprime : Nat.Coprime a (2 * d))
    (hseed : 2 * d * r₀ = a * q₀ + z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hcutoff : 0 < cutoff)
    (havoidd : ∀ p ∈ P, ¬ p ∣ 2 * d)
    (havoida : ∀ p ∈ P, ¬ p ∣ a)
    (havoidz : ∀ p ∈ P, ¬ p ∣ z)
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hWM : (∏ s ∈ S, s) ∣ M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ cutoff ∧ Nat.Coprime p M)) :
    ((edgeBoundedLabelFiberSwitchedPrimeParameters S b n z a d).card : ℝ) ≤
      ((actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀).card : ℝ) *
        (((affineProgressionLength
            (n / (2 * a) + 1) (2 * d) q₀ : ℝ) /
            (((∏ s ∈ S, s) : ℕ) : ℝ) + 1) /
          twoRootSelbergDenominator M cutoff + (cutoff : ℝ) ^ 4 +
            ((2 * Nat.primeCounting cutoff : ℕ) : ℝ)) +
        ((2 * S.card : ℕ) : ℝ) := by
  classical
  let N := affineProgressionLength (n / (2 * a) + 1) (2 * d) q₀
  let T := actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀
  have hrefinement := edgeBoundedLabelFiber_card_le_unit_selected_progression
    S b n z a d q₀ r₀ hsupport hW ha hd hq₀ hcoprime hseed
  have hreal :
      ((edgeBoundedLabelFiberSwitchedPrimeParameters S b n z a d).card : ℝ) ≤
        ((((Finset.range N).filter fun k =>
          k % (∏ s ∈ S, s) ∈ T ∧
            ((2 * d) * k + q₀).Prime ∧ (a * k + r₀).Prime).card) : ℝ) +
          ((2 * S.card : ℕ) : ℝ) := by
    exact_mod_cast hrefinement
  have hselected := actualAffineSelected_prime_pair_card_le_density
    P T M N cutoff (∏ s ∈ S, s) (2 * d) q₀ a r₀ hW
      (by
        intro r hr
        have hold := (Finset.mem_filter.mp hr).1
        exact Finset.mem_range.mp (Finset.mem_filter.mp hold).1)
      hprime hlarge hcutoff havoidd havoida
      (fun p hp => labelFiber_affine_determinant_nondegenerate
        p a d z q₀ r₀ hseed (havoidz p hp))
      hM hPM hWM hprimes (by omega) ha
  change
    ((edgeBoundedLabelFiberSwitchedPrimeParameters S b n z a d).card : ℝ) ≤
      (T.card : ℝ) *
        (((N : ℝ) / (((∏ s ∈ S, s) : ℕ) : ℝ) + 1) /
          twoRootSelbergDenominator M cutoff + (cutoff : ℝ) ^ 4 +
            ((2 * Nat.primeCounting cutoff : ℕ) : ℝ)) +
        ((2 * S.card : ℕ) : ℝ)
  linarith
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
theorem switchedHits_zero_iff_forall_not_modEq
    (S : Finset ℕ) (b : ℕ → ℕ) (x : ℕ) :
    switchedHits S b x = 0 ↔
      ∀ p ∈ S, ¬ b p ≡ x [MOD p] := by
  classical
  simp [switchedHits, Finset.card_eq_zero]
theorem labelUnit_principal_local_conditions_iff
    (p a d q₀ r₀ z b k : ℕ)
    [Fact p.Prime]
    (ha : ¬ p ∣ a)
    (hd : ¬ p ∣ 2 * d)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (¬ p ∣ (2 * d) * k + q₀) ∧
        (¬ p ∣ a * k + r₀) ∧
        (¬ b ≡ 2 * (a * ((2 * d) * k + q₀)) [MOD p]) ∧
        (¬ b ≡ 2 * (a * ((2 * d) * k + q₀) + z) [MOD p]) ↔
      ((a * ((2 * d) * k + q₀) : ℕ) : ZMod p) ∈
        fixedLabelAdmissibleResidues (ZMod p)
          (z : ZMod p) (b : ZMod p) := by
  classical
  let q := (2 * d) * k + q₀
  let r := a * k + r₀
  let x := a * q
  have haZ : (a : ZMod p) ≠ 0 := by
    intro hzero
    exact ha ((ZMod.natCast_eq_zero_iff a p).mp hzero)
  have hdZ : ((2 * d : ℕ) : ZMod p) ≠ 0 := by
    intro hzero
    exact hd ((ZMod.natCast_eq_zero_iff (2 * d) p).mp hzero)
  have hvalue : x + z = (2 * d) * r := by
    have h := labelFiber_second_prime_progression_value
      a d z q₀ r₀ k hseed
    simpa [x, q, r, Nat.add_comm] using h
  have hq : (¬ p ∣ q) ↔ (x : ZMod p) ≠ 0 := by
    rw [← ZMod.natCast_eq_zero_iff q p]
    change ((q : ZMod p) ≠ 0) ↔
      (((a * q : ℕ) : ZMod p) ≠ 0)
    push_cast
    simp [haZ]
  have hr : (¬ p ∣ r) ↔
      (x : ZMod p) + (z : ZMod p) ≠ 0 := by
    rw [← ZMod.natCast_eq_zero_iff r p]
    have hcast : (x : ZMod p) + (z : ZMod p) =
        ((2 * d : ℕ) : ZMod p) * (r : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using
        congrArg (fun n : ℕ => (n : ZMod p)) hvalue
    constructor
    · intro hrzero hzero
      rw [hcast] at hzero
      exact hrzero ((mul_eq_zero.mp hzero).resolve_left hdZ)
    · intro hzero hrzero
      apply hzero
      rw [hcast, hrzero, mul_zero]
  have hswitch₁ :
      (¬ b ≡ 2 * x [MOD p]) ↔
        (2 : ZMod p) * (x : ZMod p) ≠ (b : ZMod p) := by
    constructor
    · intro h heq
      apply h
      apply (ZMod.natCast_eq_natCast_iff b (2 * x) p).mp
      push_cast
      exact heq.symm
    · intro h hmod
      apply h
      have heq :=
        (ZMod.natCast_eq_natCast_iff b (2 * x) p).mpr hmod
      push_cast at heq
      exact heq.symm
  have hswitch₂ :
      (¬ b ≡ 2 * (x + z) [MOD p]) ↔
        (2 : ZMod p) * ((x : ZMod p) + (z : ZMod p)) ≠
          (b : ZMod p) := by
    constructor
    · intro h heq
      apply h
      apply (ZMod.natCast_eq_natCast_iff b (2 * (x + z)) p).mp
      push_cast
      exact heq.symm
    · intro h hmod
      apply h
      have heq :=
        (ZMod.natCast_eq_natCast_iff b (2 * (x + z)) p).mpr hmod
      push_cast at heq
      exact heq.symm
  change
    (¬ p ∣ q) ∧ (¬ p ∣ r) ∧
        (¬ b ≡ 2 * x [MOD p]) ∧
        (¬ b ≡ 2 * (x + z) [MOD p]) ↔
      (x : ZMod p) ∈
        fixedLabelAdmissibleResidues (ZMod p)
          (z : ZMod p) (b : ZMod p)
  simp only [fixedLabelAdmissibleResidues, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [hq, hr, hswitch₁, hswitch₂]
theorem labelUnit_left_local_conditions_iff
    (p a d q₀ r₀ z b k : ℕ)
    (ha : p ∣ a)
    (hz : ¬ p ∣ z)
    (hb : ¬ p ∣ b)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (¬ p ∣ (2 * d) * k + q₀) ∧
        (¬ p ∣ a * k + r₀) ∧
        (¬ b ≡ 2 * (a * ((2 * d) * k + q₀)) [MOD p]) ∧
        (¬ b ≡ 2 * (a * ((2 * d) * k + q₀) + z) [MOD p]) ↔
      (¬ p ∣ (2 * d) * k + q₀) ∧ (¬ b ≡ 2 * z [MOD p]) := by
  let q := (2 * d) * k + q₀
  let r := a * k + r₀
  let x := a * q
  have hvalue : x + z = (2 * d) * r := by
    have h := labelFiber_second_prime_progression_value
      a d z q₀ r₀ k hseed
    simpa [x, q, r, Nat.add_comm] using h
  have hx : p ∣ x := dvd_mul_of_dvd_left ha q
  have hr : ¬ p ∣ r := by
    intro hrdiv
    have hsum : p ∣ x + z := by
      rw [hvalue]
      exact dvd_mul_of_dvd_right hrdiv (2 * d)
    exact hz ((Nat.dvd_add_iff_right hx).mpr hsum)
  have hfirst : ¬ b ≡ 2 * x [MOD p] := by
    intro hmod
    have htarget : p ∣ 2 * x := dvd_mul_of_dvd_right hx 2
    exact hb (Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr htarget)))
  have hmod : 2 * (x + z) ≡ 2 * z [MOD p] := by
    change (2 * (x + z)) % p = (2 * z) % p
    simp [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hx]
  have hsecond :
      (¬ b ≡ 2 * (x + z) [MOD p]) ↔
        (¬ b ≡ 2 * z [MOD p]) := by
    constructor
    · intro h hzmod
      exact h (hzmod.trans hmod.symm)
    · intro h hxmod
      exact h (hxmod.trans hmod)
  change
    (¬ p ∣ q) ∧ (¬ p ∣ r) ∧
      (¬ b ≡ 2 * x [MOD p]) ∧
      (¬ b ≡ 2 * (x + z) [MOD p]) ↔
        (¬ p ∣ q) ∧ (¬ b ≡ 2 * z [MOD p])
  rw [hsecond]
  tauto
theorem labelUnit_right_local_conditions_iff
    (p a d q₀ r₀ z b k : ℕ)
    (hd : p ∣ d)
    (hz : ¬ p ∣ z)
    (hb : ¬ p ∣ b)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (¬ p ∣ (2 * d) * k + q₀) ∧
        (¬ p ∣ a * k + r₀) ∧
        (¬ b ≡ 2 * (a * ((2 * d) * k + q₀)) [MOD p]) ∧
        (¬ b ≡ 2 * (a * ((2 * d) * k + q₀) + z) [MOD p]) ↔
      (¬ p ∣ a * k + r₀) ∧
        (2 : ZMod p) * (-(z : ZMod p)) ≠ (b : ZMod p) := by
  let q := (2 * d) * k + q₀
  let r := a * k + r₀
  let x := a * q
  have hvalue : x + z = (2 * d) * r := by
    have h := labelFiber_second_prime_progression_value
      a d z q₀ r₀ k hseed
    simpa [x, q, r, Nat.add_comm] using h
  have hcoefficient : p ∣ 2 * d := dvd_mul_of_dvd_right hd 2
  have hsum : p ∣ x + z := by
    rw [hvalue]
    exact dvd_mul_of_dvd_left hcoefficient r
  have hq : ¬ p ∣ q := by
    intro hqdiv
    have hx : p ∣ x := dvd_mul_of_dvd_right hqdiv a
    exact hz ((Nat.dvd_add_iff_right hx).mpr hsum)
  have hsecond : ¬ b ≡ 2 * (x + z) [MOD p] := by
    intro hmod
    have htarget : p ∣ 2 * (x + z) :=
      dvd_mul_of_dvd_right hsum 2
    exact hb (Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr htarget)))
  have hxzero : (x : ZMod p) + (z : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x + z) p).mpr hsum
    simpa only [Nat.cast_add] using h
  have hxneg : (x : ZMod p) = -(z : ZMod p) :=
    eq_neg_of_add_eq_zero_left hxzero
  have hfirst :
      (¬ b ≡ 2 * x [MOD p]) ↔
        (2 : ZMod p) * (-(z : ZMod p)) ≠ (b : ZMod p) := by
    constructor
    · intro h heq
      apply h
      apply (ZMod.natCast_eq_natCast_iff b (2 * x) p).mp
      push_cast
      rw [hxneg]
      exact heq.symm
    · intro h hmod
      apply h
      have heq :=
        (ZMod.natCast_eq_natCast_iff b (2 * x) p).mpr hmod
      push_cast at heq
      rw [hxneg] at heq
      exact heq.symm
  change
    (¬ p ∣ q) ∧ (¬ p ∣ r) ∧
      (¬ b ≡ 2 * x [MOD p]) ∧
      (¬ b ≡ 2 * (x + z) [MOD p]) ↔
        (¬ p ∣ r) ∧
          (2 : ZMod p) * (-(z : ZMod p)) ≠ (b : ZMod p)
  rw [hfirst]
  tauto
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
theorem naturalResidueSelector_card_eq_zmod_filter
    (m : ℕ) [NeZero m]
    (predicate : ZMod m → Prop) [DecidablePred predicate] :
    ((Finset.range m).filter fun r : ℕ => predicate (r : ZMod m)).card =
      (Finset.univ.filter predicate).card := by
  classical
  apply Finset.card_bij
    (s := (Finset.range m).filter fun r : ℕ => predicate (r : ZMod m))
    (t := Finset.univ.filter predicate)
    (fun r _ => (r : ZMod m))
  · intro r hr
    obtain ⟨_, hpredicate⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpredicate⟩
  · intro r hr s hs heq
    have hrlt : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hslt : s < m := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hval := congrArg ZMod.val heq
    simpa [ZMod.val_natCast_of_lt hrlt,
      ZMod.val_natCast_of_lt hslt] using hval
  · intro x hx
    have hpredicate := (Finset.mem_filter.mp hx).2
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr x.val_lt,
      by simpa [ZMod.natCast_zmod_val] using hpredicate⟩
theorem naturalPrimeSupportCrtSelector_card
    (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (T : ∀ p : S, Finset (ZMod (p : ℕ))) :
    ((Finset.range (∏ p : S, (p : ℕ))).filter fun r : ℕ =>
      ∀ p : S, (r : ZMod (p : ℕ)) ∈ T p).card =
        ∏ p : S, (T p).card := by
  classical
  let W := ∏ p : S, (p : ℕ)
  have hW : 0 < W := Finset.prod_pos fun p _ =>
    (hprime p p.property).pos
  let _ : NeZero W := ⟨Nat.ne_of_gt hW⟩
  let hcoprime := affineSelector_primeSupport_pairwise_coprime S hprime
  let e := ZMod.prodEquivPi (fun p : S => (p : ℕ)) hcoprime
  have hcoordinate : ∀ (r : ℕ) (p : S),
      e (r : ZMod W) p = (r : ZMod (p : ℕ)) := by
    intro r p
    exact congrFun (map_natCast e r) p
  let predicate : ZMod W → Prop := fun x => ∀ p : S, e x p ∈ T p
  have hnatural := naturalResidueSelector_card_eq_zmod_filter W predicate
  have hleft :
      ((Finset.range W).filter fun r : ℕ => predicate (r : ZMod W)) =
        (Finset.range W).filter fun r : ℕ =>
          ∀ p : S, (r : ZMod (p : ℕ)) ∈ T p := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    unfold predicate
    simp only [hcoordinate]
  have hright :
      (Finset.univ.filter predicate) =
        affineCrtRestrictedResidues
          (fun p : S => (p : ℕ)) hcoprime T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (affineCrtRestrictedResidues_mem_iff
      (fun p : S => (p : ℕ)) hcoprime T x).symm
  rw [hleft, hright] at hnatural
  rw [affineCrtRestrictedResidues_card] at hnatural
  exact hnatural
theorem zmod_affine_ne_zero_iff_not_dvd
    (p u v k : ℕ) :
    (u : ZMod p) * (k : ZMod p) + (v : ZMod p) ≠ 0 ↔
      ¬ p ∣ u * k + v := by
  have hcast :
      ((u * k + v : ℕ) : ZMod p) =
        (u : ZMod p) * (k : ZMod p) + (v : ZMod p) := by
    push_cast
    rfl
  rw [← hcast]
  exact not_congr (ZMod.natCast_eq_zero_iff (u * k + v) p)
theorem zmod_switched_target_ne_iff_not_modEq
    (p b x : ℕ) :
    (2 : ZMod p) * (x : ZMod p) ≠ (b : ZMod p) ↔
      ¬ b ≡ 2 * x [MOD p] := by
  constructor
  · intro h hmod
    apply h
    have heq :=
      (ZMod.natCast_eq_natCast_iff b (2 * x) p).mpr hmod
    push_cast at heq
    exact heq.symm
  · intro h heq
    apply h
    apply (ZMod.natCast_eq_natCast_iff b (2 * x) p).mp
    push_cast
    exact heq.symm
noncomputable def actualLabelUnitLocalParameterResidues
    (p z bp a d q₀ r₀ : ℕ) : Finset (ZMod p) := by
  classical
  exact if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    Finset.univ.filter fun k : ZMod p =>
      (((2 * d : ℕ) : ZMod p) * k + (q₀ : ZMod p)) ≠ 0 ∧
        ((a : ZMod p) * k + (r₀ : ZMod p)) ≠ 0 ∧
        (2 : ZMod p) *
            ((a : ZMod p) *
              (((2 * d : ℕ) : ZMod p) * k + (q₀ : ZMod p))) ≠
          (bp : ZMod p) ∧
        (2 : ZMod p) *
            ((a : ZMod p) *
                (((2 * d : ℕ) : ZMod p) * k + (q₀ : ZMod p)) +
              (z : ZMod p)) ≠
          (bp : ZMod p)
  else ∅
theorem actualLabelUnitLocalParameterResidues_mem_natCast_iff
    (p z bp a d q₀ r₀ k : ℕ) (hp : p.Prime) :
    (k : ZMod p) ∈ actualLabelUnitLocalParameterResidues
        p z bp a d q₀ r₀ ↔
      (¬ p ∣ (2 * d) * k + q₀) ∧
        (¬ p ∣ a * k + r₀) ∧
        (¬ bp ≡ 2 * (a * ((2 * d) * k + q₀)) [MOD p]) ∧
        (¬ bp ≡ 2 * (a * ((2 * d) * k + q₀) + z) [MOD p]) := by
  classical
  unfold actualLabelUnitLocalParameterResidues
  simp only [hp, ↓reduceDIte, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hq := zmod_affine_ne_zero_iff_not_dvd p (2 * d) q₀ k
  have hr := zmod_affine_ne_zero_iff_not_dvd p a r₀ k
  have hx :
      ((a : ZMod p) *
        (((2 * d : ℕ) : ZMod p) * (k : ZMod p) + (q₀ : ZMod p))) =
          ((a * ((2 * d) * k + q₀) : ℕ) : ZMod p) := by
    push_cast
    rfl
  rw [hq, hr, hx,
    zmod_switched_target_ne_iff_not_modEq]
  have hsum :
      ((a * ((2 * d) * k + q₀) : ℕ) : ZMod p) + (z : ZMod p) =
        ((a * ((2 * d) * k + q₀) + z : ℕ) : ZMod p) := by
    push_cast
    rfl
  rw [hsum, zmod_switched_target_ne_iff_not_modEq]
theorem actualLabelFiberUnitSelectorResidues_mem_iff_all_local
    (S : Finset ℕ) (b : ℕ → ℕ)
    (z a d q₀ r₀ k : ℕ)
    (hprime : ∀ p ∈ S, p.Prime) :
    k ∈ actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀ ↔
      k < (∏ p ∈ S, p) ∧
        ∀ p : S, (k : ZMod (p : ℕ)) ∈
          actualLabelUnitLocalParameterResidues
            (p : ℕ) z (b p) a d q₀ r₀ := by
  classical
  have hfirst (p : ℕ) :
      2 * a * (q₀ + 2 * d * k) =
        2 * (a * ((2 * d) * k + q₀)) := by ring
  have hsecond (p : ℕ) :
      2 * (a * (q₀ + 2 * d * k) + z) =
        2 * (a * ((2 * d) * k + q₀) + z) := by ring
  constructor
  · intro hmember
    unfold actualLabelFiberUnitSelectorResidues at hmember
    obtain ⟨hold, hqunit, hrunit⟩ := Finset.mem_filter.mp hmember
    unfold actualLabelFiberSelectorResidues at hold
    obtain ⟨hcanonical, hselectors⟩ := Finset.mem_filter.mp hold
    refine ⟨Finset.mem_range.mp hcanonical, ?_⟩
    unfold actualLabelFiberProgressionSelectors at hselectors
    have hfirsthits :=
      (switchedHits_zero_iff_forall_not_modEq S b
        (2 * a * (q₀ + 2 * d * k))).mp hselectors.1
    have hsecondhits :=
      (switchedHits_zero_iff_forall_not_modEq S b
        (2 * (a * (q₀ + 2 * d * k) + z))).mp hselectors.2
    unfold affineSupportUnit at hqunit hrunit
    intro p
    apply (actualLabelUnitLocalParameterResidues_mem_natCast_iff
      (p : ℕ) z (b p) a d q₀ r₀ k (hprime p p.property)).mpr
    refine ⟨hqunit p p.property, hrunit p p.property, ?_, ?_⟩
    · rw [← hfirst p]
      exact hfirsthits p p.property
    · rw [← hsecond p]
      exact hsecondhits p p.property
  · rintro ⟨hcanonical, hlocal⟩
    have hconditions (p : ℕ) (hp : p ∈ S) :=
      (actualLabelUnitLocalParameterResidues_mem_natCast_iff
        p z (b p) a d q₀ r₀ k (hprime p hp)).mp
          (hlocal ⟨p, hp⟩)
    unfold actualLabelFiberUnitSelectorResidues
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_, ?_⟩
    · unfold actualLabelFiberSelectorResidues
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hcanonical, ?_⟩
      unfold actualLabelFiberProgressionSelectors
      constructor
      · apply (switchedHits_zero_iff_forall_not_modEq S b
          (2 * a * (q₀ + 2 * d * k))).mpr
        intro p hp
        rw [hfirst p]
        exact (hconditions p hp).2.2.1
      · apply (switchedHits_zero_iff_forall_not_modEq S b
          (2 * (a * (q₀ + 2 * d * k) + z))).mpr
        intro p hp
        rw [hsecond p]
        exact (hconditions p hp).2.2.2
    · intro p hp
      exact (hconditions p hp).1
    · intro p hp
      exact (hconditions p hp).2.1
theorem actualLabelFiberUnitSelectorResidues_card_eq_local_product
    (S : Finset ℕ) (b : ℕ → ℕ)
    (z a d q₀ r₀ : ℕ)
    (hprime : ∀ p ∈ S, p.Prime) :
    (actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀).card =
      ∏ p ∈ S,
        (actualLabelUnitLocalParameterResidues
          p z (b p) a d q₀ r₀).card := by
  classical
  have hset :
      actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀ =
        (Finset.range (∏ p ∈ S, p)).filter fun k : ℕ =>
          ∀ p : S, (k : ZMod (p : ℕ)) ∈
            actualLabelUnitLocalParameterResidues
              (p : ℕ) z (b p) a d q₀ r₀ := by
    ext k
    rw [actualLabelFiberUnitSelectorResidues_mem_iff_all_local
      S b z a d q₀ r₀ k hprime]
    simp only [Finset.mem_filter, Finset.mem_range]
  rw [hset]
  have hcrt := naturalPrimeSupportCrtSelector_card S hprime
    (fun p : S => actualLabelUnitLocalParameterResidues
      (p : ℕ) z (b p) a d q₀ r₀)
  rw [Finset.prod_coe_sort S (fun p : ℕ => p)] at hcrt
  rw [Finset.prod_coe_sort S
    (fun p : ℕ => (actualLabelUnitLocalParameterResidues
      p z (b p) a d q₀ r₀).card)] at hcrt
  exact hcrt
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
noncomputable def sharpLabelLocalSelectorCard
    (p z b a d : ℕ) : ℕ :=
  if p ∣ a then
    if (2 : ZMod p) * (z : ZMod p) = (b : ZMod p)
      then 0 else p - 1
  else if p ∣ d then
    if (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p)
      then 0 else p - 1
  else (fixedLabelNaturalAdmissibleResidues p z b).card
noncomputable def sharpLabelLocalCoefficientFactor
    (p z b a d : ℕ) : ℝ :=
  if p ∣ a then actualFixedLabelLeftFactor p z b
  else if p ∣ d then actualFixedLabelRightFactor p z b
  else actualFixedLabelPrincipalFactor p z b
theorem sharpLabelLocalCoefficientFactor_normalization
    (p z b a d : ℕ) (hp : p.Prime)
    (hdisjoint : ¬ (p ∣ a ∧ p ∣ d)) :
    sharpLabelLocalCoefficientFactor p z b a d *
      (if p ∣ a then (p : ℝ) else 1) *
      (if p ∣ d then (p : ℝ) else 1) *
      ((p : ℝ) - 1) ^ 2 =
        (sharpLabelLocalSelectorCard p z b a d : ℝ) * p := by
  have hpone : (p : ℝ) - 1 ≠ 0 := by
    have hcast : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  by_cases ha : p ∣ a
  · have hd : ¬ p ∣ d := fun h => hdisjoint ⟨ha, h⟩
    by_cases htarget :
        (2 : ZMod p) * (z : ZMod p) = (b : ZMod p)
    · simp [sharpLabelLocalCoefficientFactor,
        sharpLabelLocalSelectorCard, actualFixedLabelLeftFactor,
        ha, hd, htarget]
    · simp only [sharpLabelLocalCoefficientFactor,
        sharpLabelLocalSelectorCard, actualFixedLabelLeftFactor,
        ha, hd, htarget, ↓reduceIte, mul_one]
      rw [Nat.cast_sub hp.one_le]
      norm_num
      field_simp
  · by_cases hd : p ∣ d
    · by_cases htarget :
          (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p)
      · simp [sharpLabelLocalCoefficientFactor,
          sharpLabelLocalSelectorCard, actualFixedLabelRightFactor,
          ha, hd, htarget]
      · simp only [sharpLabelLocalCoefficientFactor,
          sharpLabelLocalSelectorCard, actualFixedLabelRightFactor,
          ha, hd, htarget, ↓reduceIte, mul_one]
        rw [Nat.cast_sub hp.one_le]
        norm_num
        field_simp
    · simp only [sharpLabelLocalCoefficientFactor,
        sharpLabelLocalSelectorCard, actualFixedLabelPrincipalFactor,
        ha, hd, ↓reduceIte, mul_one]
      field_simp
theorem sharpLabel_support_divisor_prime_product
    (S : Finset ℕ) (a : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (ha : a ∣ ∏ p ∈ S, p) :
    (∏ p ∈ S, if p ∣ a then (p : ℝ) else 1) = (a : ℝ) := by
  classical
  have hWpositive : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hsupport p hp).pos
  have hapositive : 0 < a := Nat.pos_of_dvd_of_pos ha hWpositive
  have hWsq : Squarefree (∏ p ∈ S, p) :=
    Sieve.prodDistinctPrimes_squarefree S hsupport
  have hasq : Squarefree a := Squarefree.squarefree_of_dvd ha hWsq
  have hsubset : a.primeFactors ⊆ S := by
    rw [← Nat.primeFactors_prod hsupport]
    exact Nat.primeFactors_mono ha (Nat.ne_of_gt hWpositive)
  have hfilter : S.filter (fun p => p ∣ a) = a.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨hpS, hpdiv⟩ := Finset.mem_filter.mp h
      exact (Nat.mem_primeFactors_of_ne_zero
        (Nat.ne_of_gt hapositive)).mpr ⟨hsupport p hpS, hpdiv⟩
    · intro hp
      apply Finset.mem_filter.mpr
      exact ⟨hsubset hp, Nat.dvd_of_mem_primeFactors hp⟩
  calc
    (∏ p ∈ S, if p ∣ a then (p : ℝ) else 1) =
        ∏ p ∈ S.filter (fun p => p ∣ a), (p : ℝ) := by
      rw [Finset.prod_filter]
    _ = ∏ p ∈ a.primeFactors, (p : ℝ) := by rw [hfilter]
    _ = ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) :=
      (Finset.prod_natCast a.primeFactors (fun p : ℕ => p)).symm
    _ = (a : ℝ) := by rw [Nat.prod_primeFactors_of_squarefree hasq]
theorem sharpLabelLocalCoefficientFactor_product_normalization
    (S : Finset ℕ) (z a d : ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (ha : a ∣ ∏ p ∈ S, p)
    (hd : d ∣ ∏ p ∈ S, p)
    (hcoprime : Nat.Coprime a d) :
    (∏ p ∈ S, sharpLabelLocalCoefficientFactor p z (b p) a d) *
      (a : ℝ) * (d : ℝ) *
        ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 =
          ((∏ p ∈ S,
            sharpLabelLocalSelectorCard p z (b p) a d : ℕ) : ℝ) *
              ((∏ p ∈ S, p : ℕ) : ℝ) := by
  rw [← sharpLabel_support_divisor_prime_product S a hsupport ha,
    ← sharpLabel_support_divisor_prime_product S d hsupport hd,
    prime_support_totient_real_product S hsupport,
    ← Finset.prod_pow,
    Finset.prod_natCast S
      (fun p => sharpLabelLocalSelectorCard p z (b p) a d),
    Finset.prod_natCast S (fun p : ℕ => p)]
  rw [← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  apply sharpLabelLocalCoefficientFactor_normalization
    p z (b p) a d (hsupport p hp)
  rintro ⟨hpa, hpd⟩
  exact ((hsupport p hp).coprime_iff_not_dvd.mp
    (hcoprime.coprime_dvd_left hpa)) hpd
theorem sharpLabelLocalCoefficientFactor_product_eq_actualWeight
    (S : Finset ℕ) (z a d : ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (ha : a ∣ ∏ p ∈ S, p)
    (hd : d ∣ ∏ p ∈ S, p)
    (hcoprime : Nat.Coprime a d) :
    (∏ p ∈ S, sharpLabelLocalCoefficientFactor p z (b p) a d) =
      actualFixedLabelDoubleCoefficientWeight S z b a d := by
  classical
  have hWpositive : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hsupport p hp).pos
  have hapositive : 0 < a := Nat.pos_of_dvd_of_pos ha hWpositive
  have hdpositive : 0 < d := Nat.pos_of_dvd_of_pos hd hWpositive
  have hAsub : a.primeFactors ⊆ S := by
    rw [← Nat.primeFactors_prod hsupport]
    exact Nat.primeFactors_mono ha (Nat.ne_of_gt hWpositive)
  have hDsub : d.primeFactors ⊆ S := by
    rw [← Nat.primeFactors_prod hsupport]
    exact Nat.primeFactors_mono hd (Nat.ne_of_gt hWpositive)
  have hdisjoint := hcoprime.disjoint_primeFactors
  have hDremaining : d.primeFactors ⊆ S \ a.primeFactors :=
    Finset.subset_sdiff.mpr ⟨hDsub, hdisjoint.symm⟩
  have hAprod :
      (∏ p ∈ a.primeFactors,
        sharpLabelLocalCoefficientFactor p z (b p) a d) =
      ∏ p ∈ a.primeFactors, actualFixedLabelLeftFactor p z (b p) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [sharpLabelLocalCoefficientFactor,
      Nat.dvd_of_mem_primeFactors hp]
  have hDprod :
      (∏ p ∈ d.primeFactors,
        sharpLabelLocalCoefficientFactor p z (b p) a d) =
      ∏ p ∈ d.primeFactors, actualFixedLabelRightFactor p z (b p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpa : ¬ p ∣ a := by
      intro hdiv
      have hmember := (Nat.mem_primeFactors_of_ne_zero
        (Nat.ne_of_gt hapositive)).mpr
          ⟨Nat.prime_of_mem_primeFactors hp, hdiv⟩
      exact Finset.disjoint_left.mp hdisjoint hmember hp
    simp [sharpLabelLocalCoefficientFactor, hpa, hpd]
  have hdiff :
      (S \ a.primeFactors) \ d.primeFactors =
        S \ (a.primeFactors ∪ d.primeFactors) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hremaining :
      (∏ p ∈ (S \ a.primeFactors) \ d.primeFactors,
        sharpLabelLocalCoefficientFactor p z (b p) a d) =
      ∏ p ∈ S \ (a.primeFactors ∪ d.primeFactors),
        actualFixedLabelPrincipalFactor p z (b p) := by
    rw [hdiff]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpS, hpnot⟩ := Finset.mem_sdiff.mp hp
    have hpnotA : p ∉ a.primeFactors := by
      intro h
      exact hpnot (Finset.mem_union_left _ h)
    have hpnotD : p ∉ d.primeFactors := by
      intro h
      exact hpnot (Finset.mem_union_right _ h)
    have hpa : ¬ p ∣ a := by
      intro hdiv
      exact hpnotA ((Nat.mem_primeFactors_of_ne_zero
        (Nat.ne_of_gt hapositive)).mpr ⟨hsupport p hpS, hdiv⟩)
    have hpd : ¬ p ∣ d := by
      intro hdiv
      exact hpnotD ((Nat.mem_primeFactors_of_ne_zero
        (Nat.ne_of_gt hdpositive)).mpr ⟨hsupport p hpS, hdiv⟩)
    simp [sharpLabelLocalCoefficientFactor, hpa, hpd]
  unfold actualFixedLabelDoubleCoefficientWeight
  calc
    (∏ p ∈ S, sharpLabelLocalCoefficientFactor p z (b p) a d) =
      (∏ p ∈ S \ a.primeFactors,
        sharpLabelLocalCoefficientFactor p z (b p) a d) *
      ∏ p ∈ a.primeFactors,
        sharpLabelLocalCoefficientFactor p z (b p) a d :=
          (Finset.prod_sdiff hAsub).symm
    _ = ((∏ p ∈ (S \ a.primeFactors) \ d.primeFactors,
          sharpLabelLocalCoefficientFactor p z (b p) a d) *
        ∏ p ∈ d.primeFactors,
          sharpLabelLocalCoefficientFactor p z (b p) a d) *
        ∏ p ∈ a.primeFactors,
          sharpLabelLocalCoefficientFactor p z (b p) a d := by
      rw [Finset.prod_sdiff hDremaining]
    _ = _ := by
      rw [hremaining, hDprod, hAprod]
      split_ifs
      ring
theorem sharpLabel_actual_selector_coefficient_normalization
    (S : Finset ℕ) (z a d q₀ r₀ : ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (ha : a ∣ ∏ p ∈ S, p)
    (hd : d ∣ ∏ p ∈ S, p)
    (hcoprime : Nat.Coprime a d)
    (hcrt :
      (actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀).card =
        ∏ p ∈ S, sharpLabelLocalSelectorCard p z (b p) a d) :
    actualFixedLabelDoubleCoefficientWeight S z b a d =
      (((actualLabelFiberUnitSelectorResidues
        S b z a d q₀ r₀).card : ℕ) : ℝ) *
        (((∏ p ∈ S, p) : ℕ) : ℝ) /
          ((a : ℝ) * (d : ℝ) *
            ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2) := by
  have hWpositive : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hsupport p hp).pos
  have hapositive : 0 < a := Nat.pos_of_dvd_of_pos ha hWpositive
  have hdpositive : 0 < d := Nat.pos_of_dvd_of_pos hd hWpositive
  have htotient : 0 < (∏ p ∈ S, p).totient :=
    Nat.totient_pos.mpr hWpositive
  have hdenominator :
      (0 : ℝ) < (a : ℝ) * (d : ℝ) *
        ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 := by
    exact mul_pos
      (mul_pos (by exact_mod_cast hapositive)
        (by exact_mod_cast hdpositive))
      (sq_pos_of_pos (by exact_mod_cast htotient))
  apply (eq_div_iff (ne_of_gt hdenominator)).mpr
  have hnormalization :=
    sharpLabelLocalCoefficientFactor_product_normalization
      S z a d b hsupport ha hd hcoprime
  rw [sharpLabelLocalCoefficientFactor_product_eq_actualWeight
    S z a d b hsupport ha hd hcoprime, ← hcrt] at hnormalization
  calc
    actualFixedLabelDoubleCoefficientWeight S z b a d *
        ((a : ℝ) * (d : ℝ) *
          ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2) =
      actualFixedLabelDoubleCoefficientWeight S z b a d *
        (a : ℝ) * (d : ℝ) *
          ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 := by ring
    _ = _ := hnormalization
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
theorem zmod_affine_nonzero_residues_card
    (p u v : ℕ) [Fact p.Prime] (hu : ¬ p ∣ u) :
    (Finset.univ.filter fun k : ZMod p =>
      (u : ZMod p) * k + (v : ZMod p) ≠ 0).card = p - 1 := by
  classical
  have huunit : (u : ZMod p) ≠ 0 := fun h =>
    hu ((ZMod.natCast_eq_zero_iff u p).mp h)
  let e : ZMod p ≃ ZMod p :=
    (Equiv.mulLeft₀ (u : ZMod p) huunit).trans
      (Equiv.addRight (v : ZMod p))
  have hcard :
      (Finset.univ.filter fun k : ZMod p =>
        (u : ZMod p) * k + (v : ZMod p) ≠ 0).card =
          (Finset.univ.erase (0 : ZMod p)).card := by
    apply Finset.card_equiv e
    intro k
    simp [e]
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p))] at hcard
  simpa using hcard
theorem actualLabelUnitLocalParameterResidues_card_principal
    (p z b a d q₀ r₀ : ℕ)
    (hp : p.Prime)
    (ha : ¬ p ∣ a)
    (hd : ¬ p ∣ 2 * d)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (actualLabelUnitLocalParameterResidues
      p z b a d q₀ r₀).card =
        (fixedLabelNaturalAdmissibleResidues p z b).card := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have haunit : (a : ZMod p) ≠ 0 := fun h =>
    ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hdunit : ((2 * d : ℕ) : ZMod p) ≠ 0 := fun h =>
    hd ((ZMod.natCast_eq_zero_iff (2 * d) p).mp h)
  have hslope :
      (a : ZMod p) * ((2 * d : ℕ) : ZMod p) ≠ 0 :=
    mul_ne_zero haunit hdunit
  let e : ZMod p ≃ ZMod p :=
    (Equiv.mulLeft₀
      ((a : ZMod p) * ((2 * d : ℕ) : ZMod p)) hslope).trans
        (Equiv.addRight ((a * q₀ : ℕ) : ZMod p))
  apply Finset.card_equiv e
  intro k
  rw [← ZMod.natCast_zmod_val k]
  rw [actualLabelUnitLocalParameterResidues_mem_natCast_iff
    p z b a d q₀ r₀ k.val hp]
  rw [labelUnit_principal_local_conditions_iff
    p a d q₀ r₀ z b k.val ha hd hseed]
  unfold fixedLabelNaturalAdmissibleResidues
  simp only [hp, ↓reduceDIte]
  have hmap :
      e (k.val : ZMod p) =
        ((a * ((2 * d) * k.val + q₀) : ℕ) : ZMod p) := by
    dsimp [e]
    rw [show
      (Equiv.mulLeft₀
        ((a : ZMod p) * ((2 * d : ℕ) : ZMod p)) hslope)
          (k.val : ZMod p) =
        ((a : ZMod p) * ((2 * d : ℕ) : ZMod p)) *
          (k.val : ZMod p) from
        congrFun (Equiv.mulLeft₀_apply _ _) _]
    push_cast
    ring
  rw [hmap]
theorem actualLabelUnitLocalParameterResidues_card_left
    (p z b a d q₀ r₀ : ℕ)
    (hp : p.Prime)
    (ha : p ∣ a)
    (hd : ¬ p ∣ 2 * d)
    (hz : ¬ p ∣ z)
    (hb : ¬ p ∣ b)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (actualLabelUnitLocalParameterResidues
      p z b a d q₀ r₀).card =
        if (2 : ZMod p) * (z : ZMod p) = (b : ZMod p)
          then 0 else p - 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases htarget : (2 : ZMod p) * (z : ZMod p) = (b : ZMod p)
  · simp only [htarget, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    ext k
    simp
    intro hmember
    have hnatural :
        (k.val : ZMod p) ∈
          actualLabelUnitLocalParameterResidues p z b a d q₀ r₀ := by
      simpa only [ZMod.natCast_zmod_val] using hmember
    have hconditions :=
      (actualLabelUnitLocalParameterResidues_mem_natCast_iff
        p z b a d q₀ r₀ k.val hp).mp hnatural
    have hbranch :=
      (labelUnit_left_local_conditions_iff
        p a d q₀ r₀ z b k.val ha hz hb hseed).mp hconditions
    exact ((zmod_switched_target_ne_iff_not_modEq p b z).mpr
      hbranch.2) htarget
  · simp only [htarget, ↓reduceIte]
    have htargetmod : ¬ b ≡ 2 * z [MOD p] :=
      (zmod_switched_target_ne_iff_not_modEq p b z).mp htarget
    have hset :
        actualLabelUnitLocalParameterResidues p z b a d q₀ r₀ =
          Finset.univ.filter fun k : ZMod p =>
            ((2 * d : ℕ) : ZMod p) * k + (q₀ : ZMod p) ≠ 0 := by
      ext k
      rw [← ZMod.natCast_zmod_val k]
      rw [actualLabelUnitLocalParameterResidues_mem_natCast_iff
        p z b a d q₀ r₀ k.val hp]
      rw [labelUnit_left_local_conditions_iff
        p a d q₀ r₀ z b k.val ha hz hb hseed]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [zmod_affine_ne_zero_iff_not_dvd p (2 * d) q₀ k.val]
      simp [htargetmod]
    rw [hset]
    exact zmod_affine_nonzero_residues_card p (2 * d) q₀ hd
theorem actualLabelUnitLocalParameterResidues_card_right
    (p z b a d q₀ r₀ : ℕ)
    (hp : p.Prime)
    (ha : ¬ p ∣ a)
    (hd : p ∣ d)
    (hz : ¬ p ∣ z)
    (hb : ¬ p ∣ b)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (actualLabelUnitLocalParameterResidues
      p z b a d q₀ r₀).card =
        if (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p)
          then 0 else p - 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases htarget :
      (2 : ZMod p) * (-(z : ZMod p)) = (b : ZMod p)
  · simp only [htarget, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    ext k
    simp
    intro hmember
    have hnatural :
        (k.val : ZMod p) ∈
          actualLabelUnitLocalParameterResidues p z b a d q₀ r₀ := by
      simpa only [ZMod.natCast_zmod_val] using hmember
    have hconditions :=
      (actualLabelUnitLocalParameterResidues_mem_natCast_iff
        p z b a d q₀ r₀ k.val hp).mp hnatural
    have hbranch :=
      (labelUnit_right_local_conditions_iff
        p a d q₀ r₀ z b k.val hd hz hb hseed).mp hconditions
    exact hbranch.2 htarget
  · simp only [htarget, ↓reduceIte]
    have hset :
        actualLabelUnitLocalParameterResidues p z b a d q₀ r₀ =
          Finset.univ.filter fun k : ZMod p =>
            (a : ZMod p) * k + (r₀ : ZMod p) ≠ 0 := by
      ext k
      rw [← ZMod.natCast_zmod_val k]
      rw [actualLabelUnitLocalParameterResidues_mem_natCast_iff
        p z b a d q₀ r₀ k.val hp]
      rw [labelUnit_right_local_conditions_iff
        p a d q₀ r₀ z b k.val hd hz hb hseed]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [zmod_affine_ne_zero_iff_not_dvd p a r₀ k.val]
      exact and_iff_left htarget
    rw [hset]
    exact zmod_affine_nonzero_residues_card p a r₀ ha
theorem actualLabelUnitLocalParameterResidues_card_eq_sharp
    (p z b a d q₀ r₀ : ℕ)
    (hp : p.Prime)
    (hodd : p ≠ 2)
    (hz : ¬ p ∣ z)
    (hb : ¬ p ∣ b)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (actualLabelUnitLocalParameterResidues
      p z b a d q₀ r₀).card =
        sharpLabelLocalSelectorCard p z b a d := by
  classical
  by_cases ha : p ∣ a
  · have hd : ¬ p ∣ 2 * d := by
      intro hdiv
      have hsum : p ∣ a * q₀ + z := by
        rw [← hseed]
        exact dvd_mul_of_dvd_left hdiv r₀
      have hleft : p ∣ a * q₀ := dvd_mul_of_dvd_left ha q₀
      exact hz ((Nat.dvd_add_iff_right hleft).mpr hsum)
    simp only [sharpLabelLocalSelectorCard, ha, ↓reduceIte]
    exact actualLabelUnitLocalParameterResidues_card_left
      p z b a d q₀ r₀ hp ha hd hz hb hseed
  · by_cases hd : p ∣ d
    · simp only [sharpLabelLocalSelectorCard, ha, hd, ↓reduceIte]
      exact actualLabelUnitLocalParameterResidues_card_right
        p z b a d q₀ r₀ hp ha hd hz hb hseed
    · have hdoubled : ¬ p ∣ 2 * d := by
        intro hdiv
        rcases (hp.dvd_mul).mp hdiv with htwo | hd'
        · exact hodd
            ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo)
        · exact hd hd'
      simp only [sharpLabelLocalSelectorCard, ha, hd, ↓reduceIte]
      exact actualLabelUnitLocalParameterResidues_card_principal
        p z b a d q₀ r₀ hp ha hdoubled hseed
theorem actualLabelFiberUnitSelectorResidues_card_eq_sharp_product
    (S : Finset ℕ) (b : ℕ → ℕ)
    (z a d q₀ r₀ : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : ∀ p ∈ S, p ≠ 2)
    (hz : ∀ p ∈ S, ¬ p ∣ z)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    (actualLabelFiberUnitSelectorResidues S b z a d q₀ r₀).card =
      ∏ p ∈ S, sharpLabelLocalSelectorCard p z (b p) a d := by
  rw [actualLabelFiberUnitSelectorResidues_card_eq_local_product
    S b z a d q₀ r₀ hsupport]
  apply Finset.prod_congr rfl
  intro p hp
  exact actualLabelUnitLocalParameterResidues_card_eq_sharp
    p z (b p) a d q₀ r₀
    (hsupport p hp) (hodd p hp) (hz p hp) (hb p hp) hseed
theorem sharpLabel_actual_selector_coefficient_normalization_of_seed
    (S : Finset ℕ) (z a d q₀ r₀ : ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : ∀ p ∈ S, p ≠ 2)
    (ha : a ∣ ∏ p ∈ S, p)
    (hd : d ∣ ∏ p ∈ S, p)
    (hcoprime : Nat.Coprime a d)
    (hz : ∀ p ∈ S, ¬ p ∣ z)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hseed : 2 * d * r₀ = a * q₀ + z) :
    actualFixedLabelDoubleCoefficientWeight S z b a d =
      (((actualLabelFiberUnitSelectorResidues
        S b z a d q₀ r₀).card : ℕ) : ℝ) *
        (((∏ p ∈ S, p) : ℕ) : ℝ) /
          ((a : ℝ) * (d : ℝ) *
            ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2) := by
  apply sharpLabel_actual_selector_coefficient_normalization
    S z a d q₀ r₀ b hsupport ha hd hcoprime
  exact actualLabelFiberUnitSelectorResidues_card_eq_sharp_product
    S b z a d q₀ r₀ hsupport hodd hz hb hseed
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
noncomputable def actualFixedLabelSummedSelectorCoefficient
    (S : Finset ℕ) (b : ℕ → ℕ) (z : ℕ)
    (q₀ r₀ : ℕ → ℕ → ℕ) : ℝ :=
  ∑ c ∈ ((∏ p ∈ S, p).divisors.product
        (∏ p ∈ S, p).divisors),
    if Nat.Coprime c.1 c.2 then
      (((actualLabelFiberUnitSelectorResidues
        S b z c.1 c.2 (q₀ c.1 c.2) (r₀ c.1 c.2)).card : ℕ) : ℝ) *
        (((∏ p ∈ S, p) : ℕ) : ℝ) /
          ((c.1 : ℝ) * (c.2 : ℝ) *
            ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2)
    else 0
theorem actualFixedLabelSummedSelectorCoefficient_eq_weight_sum
    (S : Finset ℕ) (b : ℕ → ℕ) (z : ℕ)
    (q₀ r₀ : ℕ → ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hz : ∀ p ∈ S, ¬ p ∣ z)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hseed : ∀ a ∈ (∏ p ∈ S, p).divisors,
      ∀ d ∈ (∏ p ∈ S, p).divisors,
        Nat.Coprime a d → 2 * d * r₀ a d = a * q₀ a d + z) :
    actualFixedLabelSummedSelectorCoefficient S b z q₀ r₀ =
      ∑ c ∈ ((∏ p ∈ S, p).divisors.product
        (∏ p ∈ S, p).divisors),
          actualFixedLabelDoubleCoefficientWeight S z b c.1 c.2 := by
  classical
  unfold actualFixedLabelSummedSelectorCoefficient
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp hc
  by_cases hcoprime : Nat.Coprime c.1 c.2
  · rw [if_pos hcoprime]
    exact (sharpLabel_actual_selector_coefficient_normalization_of_seed
      S z c.1 c.2 (q₀ c.1 c.2) (r₀ c.1 c.2) b
      (fun p hp => (hsupport p hp).1)
      (fun p hp => by have h := (hsupport p hp).2; omega)
      (Nat.mem_divisors.mp ha).1
      (Nat.mem_divisors.mp hd).1
      hcoprime hz hb
      (hseed c.1 ha c.2 hd hcoprime)).symm
  · simp [hcoprime, actualFixedLabelDoubleCoefficientWeight]
theorem actualFixedLabelSummedSelectorCoefficient_le_one
    (S : Finset ℕ) (b : ℕ → ℕ) (z : ℕ)
    (q₀ r₀ : ℕ → ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hz : ∀ p ∈ S, ¬ p ∣ z)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hseed : ∀ a ∈ (∏ p ∈ S, p).divisors,
      ∀ d ∈ (∏ p ∈ S, p).divisors,
        Nat.Coprime a d → 2 * d * r₀ a d = a * q₀ a d + z) :
    actualFixedLabelSummedSelectorCoefficient S b z q₀ r₀ ≤ 1 := by
  rw [actualFixedLabelSummedSelectorCoefficient_eq_weight_sum
    S b z q₀ r₀ hsupport hz hb hseed]
  apply actualFixedLabel_double_divisor_coefficient_sum_le_one
    S z b hsupport
  · intro p hp hzero
    exact hz p hp ((ZMod.natCast_eq_zero_iff z p).mp hzero)
  · intro p hp hzero
    exact hb p hp ((ZMod.natCast_eq_zero_iff (b p) p).mp hzero)
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
theorem oddSupportDivisor_coprime_two
    (S : Finset ℕ) (a : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (ha : a ∣ ∏ p ∈ S, p) :
    Nat.Coprime a 2 := by
  have hsupportOdd : Nat.Coprime 2 (∏ p ∈ S, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes Nat.prime_two (hsupport p hp).1).mpr
      (by have h := (hsupport p hp).2; omega)
  exact (hsupportOdd.coprime_dvd_right ha).symm
theorem coprimeSupportDivisors_coprime_doubled
    (S : Finset ℕ) (a d : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (ha : a ∣ ∏ p ∈ S, p)
    (hcoprime : Nat.Coprime a d) :
    Nat.Coprime a (2 * d) := by
  exact (Nat.coprime_mul_iff_right).mpr
    ⟨oddSupportDivisor_coprime_two S a hsupport ha, hcoprime⟩
noncomputable def actualLabelCanonicalSeedQ (z a d : ℕ) : ℕ :=
  ((-(z : ZMod (2 * d))) * (a : ZMod (2 * d))⁻¹).val
noncomputable def actualLabelCanonicalSeedR (z a d : ℕ) : ℕ :=
  (a * actualLabelCanonicalSeedQ z a d + z) / (2 * d)
theorem actualLabelCanonicalSeeds_spec
    (z a d : ℕ) (hd : 0 < d)
    (hcoprime : Nat.Coprime a (2 * d)) :
    actualLabelCanonicalSeedQ z a d < 2 * d ∧
      2 * d * actualLabelCanonicalSeedR z a d =
        a * actualLabelCanonicalSeedQ z a d + z := by
  let _ : NeZero (2 * d) := ⟨by omega⟩
  have hcanonical :
      ((actualLabelCanonicalSeedQ z a d : ℕ) : ZMod (2 * d)) =
        (-(z : ZMod (2 * d))) * (a : ZMod (2 * d))⁻¹ := by
    exact ZMod.natCast_zmod_val _
  have hzero :
      ((a * actualLabelCanonicalSeedQ z a d + z : ℕ) :
        ZMod (2 * d)) = 0 := by
    push_cast
    rw [hcanonical]
    have hinverse := ZMod.coe_mul_inv_eq_one a hcoprime
    calc
      (a : ZMod (2 * d)) *
          (-(z : ZMod (2 * d)) * (a : ZMod (2 * d))⁻¹) +
          (z : ZMod (2 * d)) =
        -(z : ZMod (2 * d)) *
          ((a : ZMod (2 * d)) * (a : ZMod (2 * d))⁻¹) +
          (z : ZMod (2 * d)) := by ring
      _ = 0 := by rw [hinverse]; ring
  have hdivisor :
      2 * d ∣ a * actualLabelCanonicalSeedQ z a d + z :=
    (ZMod.natCast_eq_zero_iff
      (a * actualLabelCanonicalSeedQ z a d + z) (2 * d)).mp hzero
  constructor
  · exact ZMod.val_lt _
  · exact Nat.mul_div_cancel' hdivisor
theorem coprimeSupportDivisors_actualLabelCanonicalSeeds
    (S : Finset ℕ) (z a d : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (ha : a ∣ ∏ p ∈ S, p)
    (hd : d ∣ ∏ p ∈ S, p)
    (hcoprime : Nat.Coprime a d) :
    actualLabelCanonicalSeedQ z a d < 2 * d ∧
      2 * d * actualLabelCanonicalSeedR z a d =
        a * actualLabelCanonicalSeedQ z a d + z := by
  have hW : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  exact actualLabelCanonicalSeeds_spec z a d
    (Nat.pos_of_dvd_of_pos hd hW)
    (coprimeSupportDivisors_coprime_doubled S a d hsupport ha hcoprime)
theorem actualFixedLabelCanonicalSummedSelectorCoefficient_le_one
    (S : Finset ℕ) (b : ℕ → ℕ) (z : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hz : ∀ p ∈ S, ¬ p ∣ z)
    (hb : ∀ p ∈ S, ¬ p ∣ b p) :
    actualFixedLabelSummedSelectorCoefficient S b z
      (actualLabelCanonicalSeedQ z) (actualLabelCanonicalSeedR z) ≤ 1 := by
  apply actualFixedLabelSummedSelectorCoefficient_le_one
    S b z (actualLabelCanonicalSeedQ z) (actualLabelCanonicalSeedR z)
    hsupport hz hb
  intro a ha d hd hcoprime
  exact (coprimeSupportDivisors_actualLabelCanonicalSeeds
    S z a d hsupport (Nat.mem_divisors.mp ha).1
      (Nat.mem_divisors.mp hd).1 hcoprime).2
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
def actualCanonicalLabelCoefficientPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((∏ p ∈ S, p).divisors.product
    (∏ p ∈ S, p).divisors).filter fun c => Nat.Coprime c.1 c.2
noncomputable def actualCanonicalLabelSelectorCard
    (S : Finset ℕ) (b : ℕ → ℕ) (z a d : ℕ) : ℕ :=
  (actualLabelFiberUnitSelectorResidues S b z a d
    (actualLabelCanonicalSeedQ z a d)
    (actualLabelCanonicalSeedR z a d)).card
noncomputable def actualCanonicalLabelProgressionLength
    (n z a d : ℕ) : ℕ :=
  affineProgressionLength (n / (2 * a) + 1) (2 * d)
    (actualLabelCanonicalSeedQ z a d)
theorem actualLabel_sievePrime_not_dvd_support
    (S P : Finset ℕ) (M p : ℕ)
    (hprime : ∀ q ∈ P, q.Prime)
    (hPM : Nat.Coprime (∏ q ∈ P, q) M)
    (hWM : (∏ s ∈ S, s) ∣ M)
    (hp : p ∈ P) :
    ¬ p ∣ (∏ s ∈ S, s) := by
  intro hdivisor
  have hpP : p ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem (fun q => q) hp
  have hpcoprime : Nat.Coprime p M := hPM.coprime_dvd_left hpP
  exact ((hprime p hp).coprime_iff_not_dvd.mp hpcoprime)
    (dvd_trans hdivisor hWM)
theorem actualCanonicalLabelFiber_sum_le_selected_sieve
    (S P : Finset ℕ) (b : ℕ → ℕ)
    (n z M cutoff : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hcutoff : 0 < cutoff)
    (havoidz : ∀ p ∈ P, ¬ p ∣ z)
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hWM : (∏ s ∈ S, s) ∣ M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ cutoff ∧ Nat.Coprime p M)) :
    (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
      ((edgeBoundedLabelFiberSwitchedPrimeParameters
        S b n z c.1 c.2).card : ℝ)) ≤
      ∑ c ∈ actualCanonicalLabelCoefficientPairs S,
        ((actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
          (((actualCanonicalLabelProgressionLength n z c.1 c.2 : ℝ) /
              (((∏ s ∈ S, s) : ℕ) : ℝ) + 1) /
            twoRootSelbergDenominator M cutoff +
              (cutoff : ℝ) ^ 4 +
                ((2 * Nat.primeCounting cutoff : ℕ) : ℝ)) +
          ((2 * S.card : ℕ) : ℝ)) := by
  classical
  have hW : 0 < ∏ s ∈ S, s :=
    Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  apply Finset.sum_le_sum
  intro c hc
  obtain ⟨hdivisors, hcoprime⟩ := Finset.mem_filter.mp hc
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp hdivisors
  have haW : c.1 ∣ ∏ p ∈ S, p := (Nat.mem_divisors.mp ha).1
  have hdW : c.2 ∣ ∏ p ∈ S, p := (Nat.mem_divisors.mp hd).1
  have hapositive : 0 < c.1 := Nat.pos_of_dvd_of_pos haW hW
  have hdpositive : 0 < c.2 := Nat.pos_of_dvd_of_pos hdW hW
  have hcanonical := coprimeSupportDivisors_actualLabelCanonicalSeeds
    S z c.1 c.2 hsupport haW hdW hcoprime
  have hcoprimeDoubled := coprimeSupportDivisors_coprime_doubled
    S c.1 c.2 hsupport haW hcoprime
  have havoida : ∀ p ∈ P, ¬ p ∣ c.1 := by
    intro p hp hpdivisor
    exact actualLabel_sievePrime_not_dvd_support S P M p hprime hPM hWM hp
      (dvd_trans hpdivisor haW)
  have havoidd : ∀ p ∈ P, ¬ p ∣ 2 * c.2 := by
    intro p hp hpdivisor
    rcases ((hprime p hp).dvd_mul).mp hpdivisor with htwo | hdprime
    · have hpbound : p ≤ 2 := Nat.le_of_dvd (by norm_num) htwo
      have hplarge := hlarge p hp
      omega
    · exact actualLabel_sievePrime_not_dvd_support
        S P M p hprime hPM hWM hp (dvd_trans hdprime hdW)
  exact edgeBoundedLabelFiber_card_le_unit_selected_sieve
    S P b M n cutoff z c.1 c.2
      (actualLabelCanonicalSeedQ z c.1 c.2)
      (actualLabelCanonicalSeedR z c.1 c.2)
      (fun p hp => (hsupport p hp).1)
      hW hdpositive hapositive hcanonical.1 hcoprimeDoubled hcanonical.2
      hprime hlarge hcutoff havoidd havoida havoidz hM hPM hWM hprimes
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
theorem actualCanonicalLabelProgressionLength_le_sharp_endpoint
    (n z a d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    (actualCanonicalLabelProgressionLength n z a d : ℝ) ≤
      (n : ℝ) / (4 * (a : ℝ) * (d : ℝ)) + 2 := by
  have hlength := affine_progression_length_real_le
    (n / (2 * a) + 1) (2 * d) (actualLabelCanonicalSeedQ z a d)
  have hdivision :
      ((n / (2 * a) : ℕ) : ℝ) ≤ (n : ℝ) / ((2 * a : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hareal : (0 : ℝ) < a := by exact_mod_cast ha
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hfraction : (1 : ℝ) / (2 * d) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mpr
    have hdone : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  change (actualCanonicalLabelProgressionLength n z a d : ℝ) ≤ _
  calc
    (actualCanonicalLabelProgressionLength n z a d : ℝ) ≤
        (((n / (2 * a) + 1 : ℕ) : ℝ) /
          ((2 * d : ℕ) : ℝ)) + 1 := hlength
    _ = (((n / (2 * a) : ℕ) : ℝ) + 1) /
          (2 * (d : ℝ)) + 1 := by push_cast; ring
    _ ≤ ((n : ℝ) / (2 * (a : ℝ)) + 1) /
          (2 * (d : ℝ)) + 1 := by
      gcongr
      simpa using hdivision
    _ = (n : ℝ) / (4 * (a : ℝ) * (d : ℝ)) +
          1 / (2 * (d : ℝ)) + 1 := by
      field_simp
      ring
    _ ≤ (n : ℝ) / (4 * (a : ℝ) * (d : ℝ)) + 2 := by
      linarith
theorem actualCanonicalLabelProgressionLength_support_normalized_le
    (S : Finset ℕ) (n z a d : ℕ)
    (hW : 0 < ∏ p ∈ S, p) (ha : 0 < a) (hd : 0 < d) :
    (actualCanonicalLabelProgressionLength n z a d : ℝ) /
        (((∏ p ∈ S, p) : ℕ) : ℝ) + 1 ≤
      (n : ℝ) /
        (4 * (a : ℝ) * (d : ℝ) *
          (((∏ p ∈ S, p) : ℕ) : ℝ)) + 3 := by
  have hWreal : (0 : ℝ) < ((∏ p ∈ S, p) : ℕ) := by
    exact_mod_cast hW
  have hWone : (1 : ℝ) ≤ ((∏ p ∈ S, p) : ℕ) := by
    exact_mod_cast hW
  have hendpoint :=
    actualCanonicalLabelProgressionLength_le_sharp_endpoint n z a d ha hd
  have hquotient :
      (2 : ℝ) / (((∏ p ∈ S, p) : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hWreal).mpr
    nlinarith
  calc
    (actualCanonicalLabelProgressionLength n z a d : ℝ) /
        (((∏ p ∈ S, p) : ℕ) : ℝ) + 1 ≤
      ((n : ℝ) / (4 * (a : ℝ) * (d : ℝ)) + 2) /
        (((∏ p ∈ S, p) : ℕ) : ℝ) + 1 := by
          gcongr
    _ = (n : ℝ) /
          (4 * (a : ℝ) * (d : ℝ) *
            (((∏ p ∈ S, p) : ℕ) : ℝ)) +
          2 / (((∏ p ∈ S, p) : ℕ) : ℝ) + 1 := by
          field_simp
    _ ≤ (n : ℝ) /
          (4 * (a : ℝ) * (d : ℝ) *
            (((∏ p ∈ S, p) : ℕ) : ℝ)) + 3 := by
          linarith
theorem actualCanonicalLabelSelector_normalized_sum_eq
    (S : Finset ℕ) (b : ℕ → ℕ) (z : ℕ) :
    (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
      (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
        (((∏ p ∈ S, p) : ℕ) : ℝ) /
          ((c.1 : ℝ) * (c.2 : ℝ) *
            ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2)) =
      actualFixedLabelSummedSelectorCoefficient S b z
        (actualLabelCanonicalSeedQ z) (actualLabelCanonicalSeedR z) := by
  classical
  unfold actualCanonicalLabelCoefficientPairs
    actualFixedLabelSummedSelectorCoefficient
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with hcoprime
  · rfl
  · rfl
theorem actualCanonicalLabelSelectorCard_le_support
    (S : Finset ℕ) (b : ℕ → ℕ) (z a d : ℕ) :
    actualCanonicalLabelSelectorCard S b z a d ≤ ∏ p ∈ S, p := by
  classical
  unfold actualCanonicalLabelSelectorCard
  rw [← Finset.card_range (∏ p ∈ S, p)]
  apply Finset.card_le_card
  intro k hk
  have hunit := Finset.mem_filter.mp hk
  have hselector := Finset.mem_filter.mp hunit.1
  exact hselector.1
theorem actualCanonicalLabelSelector_sharp_density_sum_le
    (S : Finset ℕ) (b : ℕ → ℕ) (n z : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hz : ∀ p ∈ S, ¬ p ∣ z)
    (hb : ∀ p ∈ S, ¬ p ∣ b p) :
    (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
      (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
        ((n : ℝ) /
          (4 * (c.1 : ℝ) * (c.2 : ℝ) *
            (((∏ p ∈ S, p) : ℕ) : ℝ)))) ≤
      (n : ℝ) * ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 /
        (4 * (((∏ p ∈ S, p) : ℕ) : ℝ) ^ 2) := by
  classical
  have hW : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  have hWreal : (0 : ℝ) < ((∏ p ∈ S, p) : ℕ) := by
    exact_mod_cast hW
  have hphi : 0 < (∏ p ∈ S, p).totient := Nat.totient_pos.mpr hW
  have hphireal : (0 : ℝ) < ((∏ p ∈ S, p).totient : ℕ) := by
    exact_mod_cast hphi
  let A : ℝ :=
    (n : ℝ) * ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 /
      (4 * (((∏ p ∈ S, p) : ℕ) : ℝ) ^ 2)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hnormal := actualFixedLabelCanonicalSummedSelectorCoefficient_le_one
    S b z hsupport hz hb
  calc
    (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
      (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
        ((n : ℝ) /
          (4 * (c.1 : ℝ) * (c.2 : ℝ) *
            (((∏ p ∈ S, p) : ℕ) : ℝ)))) =
      A * (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
        (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
          (((∏ p ∈ S, p) : ℕ) : ℝ) /
            ((c.1 : ℝ) * (c.2 : ℝ) *
              ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨hdivisors, _⟩ := Finset.mem_filter.mp hc
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hdivisors
      have hapositive : 0 < c.1 :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 hW
      have hdpositive : 0 < c.2 :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hW
      have hareal : (0 : ℝ) < c.1 := by exact_mod_cast hapositive
      have hdreal : (0 : ℝ) < c.2 := by exact_mod_cast hdpositive
      dsimp [A]
      field_simp
    _ = A * actualFixedLabelSummedSelectorCoefficient S b z
      (actualLabelCanonicalSeedQ z) (actualLabelCanonicalSeedR z) := by
      rw [actualCanonicalLabelSelector_normalized_sum_eq]
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hnormal hA
    _ = (n : ℝ) * ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 /
        (4 * (((∏ p ∈ S, p) : ℕ) : ℝ) ^ 2) := by
          simp [A]
theorem actualCanonicalLabelFiber_sum_le_sharp_main_and_errors
    (S P : Finset ℕ) (b : ℕ → ℕ)
    (n z M cutoff : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hz : ∀ p ∈ S, ¬ p ∣ z)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 2 < p)
    (hcutoff : 0 < cutoff)
    (havoidz : ∀ p ∈ P, ¬ p ∣ z)
    (hM : 2 ∣ M)
    (hPM : Nat.Coprime (∏ p ∈ P, p) M)
    (hWM : (∏ s ∈ S, s) ∣ M)
    (hprimes : ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ P, q ↔ p ≤ cutoff ∧ Nat.Coprime p M)) :
    (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
      ((edgeBoundedLabelFiberSwitchedPrimeParameters
        S b n z c.1 c.2).card : ℝ)) ≤
      (n : ℝ) * ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 /
          (4 * (((∏ p ∈ S, p) : ℕ) : ℝ) ^ 2 *
            twoRootSelbergDenominator M cutoff) +
        ((actualCanonicalLabelCoefficientPairs S).card : ℝ) *
          ((((∏ p ∈ S, p) : ℕ) : ℝ) *
            (3 / twoRootSelbergDenominator M cutoff +
              (cutoff : ℝ) ^ 4 +
                ((2 * Nat.primeCounting cutoff : ℕ) : ℝ)) +
              ((2 * S.card : ℕ) : ℝ)) := by
  classical
  let W : ℕ := ∏ p ∈ S, p
  let F := actualCanonicalLabelCoefficientPairs S
  let D : ℝ := twoRootSelbergDenominator M cutoff
  let E : ℝ := (cutoff : ℝ) ^ 4 +
    ((2 * Nat.primeCounting cutoff : ℕ) : ℝ)
  let B : ℝ := ((2 * S.card : ℕ) : ℝ)
  have hW : 0 < W := Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  have hD : 0 < D := twoRootSelbergDenominator_pos hM (by omega)
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hstart := actualCanonicalLabelFiber_sum_le_selected_sieve
    S P b n z M cutoff hsupport hprime hlarge hcutoff havoidz
    hM hPM hWM hprimes
  have hterm : ∀ c ∈ F,
      (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
          (((actualCanonicalLabelProgressionLength n z c.1 c.2 : ℝ) /
              (W : ℝ) + 1) / D + E) + B ≤
        (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
            ((n : ℝ) /
              (4 * (c.1 : ℝ) * (c.2 : ℝ) * (W : ℝ))) / D +
          ((W : ℝ) * (3 / D + E) + B) := by
    intro c hc
    obtain ⟨hdivisors, _⟩ := Finset.mem_filter.mp hc
    obtain ⟨ha, hd⟩ := Finset.mem_product.mp hdivisors
    have hapositive : 0 < c.1 :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 hW
    have hdpositive : 0 < c.2 :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hW
    have hendpoint :=
      actualCanonicalLabelProgressionLength_support_normalized_le
        S n z c.1 c.2 hW hapositive hdpositive
    have hselector :
        (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) ≤ W := by
      exact_mod_cast actualCanonicalLabelSelectorCard_le_support
        S b z c.1 c.2
    calc
      (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
          (((actualCanonicalLabelProgressionLength n z c.1 c.2 : ℝ) /
              (W : ℝ) + 1) / D + E) + B ≤
        (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
          (((n : ℝ) /
            (4 * (c.1 : ℝ) * (c.2 : ℝ) * (W : ℝ)) + 3) /
              D + E) + B := by
            gcongr
      _ = (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
            ((n : ℝ) /
              (4 * (c.1 : ℝ) * (c.2 : ℝ) * (W : ℝ))) / D +
          (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
            (3 / D + E) + B := by ring
      _ ≤ (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
            ((n : ℝ) /
              (4 * (c.1 : ℝ) * (c.2 : ℝ) * (W : ℝ))) / D +
          ((W : ℝ) * (3 / D + E) + B) := by
            have herror : 0 ≤ 3 / D + E := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hselector herror]
  have hdensity := actualCanonicalLabelSelector_sharp_density_sum_le
    S b n z hsupport hz hb
  suffices hgoal :
      (∑ c ∈ F,
        ((edgeBoundedLabelFiberSwitchedPrimeParameters
          S b n z c.1 c.2).card : ℝ)) ≤
        (n : ℝ) * (W.totient : ℝ) ^ 2 / (4 * (W : ℝ) ^ 2 * D) +
          (F.card : ℝ) * ((W : ℝ) * (3 / D + E) + B) by
    simpa [F, W, D, E, B, add_assoc] using hgoal
  calc
    (∑ c ∈ F,
      ((edgeBoundedLabelFiberSwitchedPrimeParameters
        S b n z c.1 c.2).card : ℝ)) ≤
      ∑ c ∈ F,
        ((actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
          (((actualCanonicalLabelProgressionLength n z c.1 c.2 : ℝ) /
            (W : ℝ) + 1) / D + E) + B) := by
          simpa [F, W, D, E, B, add_assoc] using hstart
    _ ≤ ∑ c ∈ F,
      ((actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
          ((n : ℝ) /
            (4 * (c.1 : ℝ) * (c.2 : ℝ) * (W : ℝ))) / D +
        ((W : ℝ) * (3 / D + E) + B)) := by
          exact Finset.sum_le_sum hterm
    _ = (∑ c ∈ F,
          (actualCanonicalLabelSelectorCard S b z c.1 c.2 : ℝ) *
            ((n : ℝ) /
              (4 * (c.1 : ℝ) * (c.2 : ℝ) * (W : ℝ)))) / D +
          (F.card : ℝ) * ((W : ℝ) * (3 / D + E) + B) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div]
            simp [nsmul_eq_mul]
            ring
    _ ≤ ((n : ℝ) * (W.totient : ℝ) ^ 2 /
          (4 * (W : ℝ) ^ 2)) / D +
          (F.card : ℝ) * ((W : ℝ) * (3 / D + E) + B) := by
            gcongr
    _ = (n : ℝ) * (W.totient : ℝ) ^ 2 /
          (4 * (W : ℝ) ^ 2 * D) +
          (F.card : ℝ) * ((W : ℝ) * (3 / D + E) + B) := by
            rw [div_div]
end Erdos689
end

section
open Finset
open Filter
open scoped BigOperators
namespace Erdos689
theorem twoRootSelbergDenominator_fixed_fifth_root_eventually_inv_le
    (M : ℕ) (hMeven : 2 ∣ M) (hM : 2 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      (twoRootSelbergDenominator M
        (selbergSquareRootBlockCutoff n ^ 2))⁻¹ ≤
          (121 : ℝ) * (((M : ℝ) / M.totient) ^ 2) /
            (Real.log (n : ℝ)) ^ 2 := by
  have hMpositive : 0 < M := by omega
  filter_upwards [selberg_complete_block_log_lower_eventually M hMpositive,
    eventually_ge_atTop 2] with n hcutoff hn
  have hnreal : (1 : ℝ) < n := by exact_mod_cast hn
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  have htotient : 0 < M.totient := Nat.totient_pos.mpr hMpositive
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hMpositive
  have htotientreal : (0 : ℝ) < M.totient := by exact_mod_cast htotient
  have hbase := twoRootSelbergDenominator_ge_totient_log_sq
    M (selbergSquareRootBlockCutoff n) hMeven hM
  have hlower :
      (1 / 121 : ℝ) * (((M.totient : ℝ) / M) ^ 2) *
        (Real.log (n : ℝ)) ^ 2 ≤
          twoRootSelbergDenominator M (selbergSquareRootBlockCutoff n ^ 2) := by
    calc
      (1 / 121 : ℝ) * (((M.totient : ℝ) / M) ^ 2) *
          (Real.log (n : ℝ)) ^ 2 =
        (((M.totient : ℝ) / M) ^ 2) *
          (Real.log (n : ℝ) / 11) ^ 2 := by ring
      _ ≤ (((M.totient : ℝ) / M) ^ 2) *
          (Real.log
            ((selbergSquareRootBlockCutoff n / M + 1 : ℕ) : ℝ)) ^ 2 := by
        gcongr
      _ ≤ _ := hbase
  have hpositive : 0 <
      (1 / 121 : ℝ) * (((M.totient : ℝ) / M) ^ 2) *
        (Real.log (n : ℝ)) ^ 2 := by positivity
  calc
    (twoRootSelbergDenominator M
        (selbergSquareRootBlockCutoff n ^ 2))⁻¹ ≤
      ((1 / 121 : ℝ) * (((M.totient : ℝ) / M) ^ 2) *
        (Real.log (n : ℝ)) ^ 2)⁻¹ := inv_anti₀ hpositive hlower
    _ = (121 : ℝ) * (((M : ℝ) / M.totient) ^ 2) /
        (Real.log (n : ℝ)) ^ 2 := by
      field_simp
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem actualOddSupport_totient_two_mul
    (S : Finset ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p) :
    (2 * (∏ p ∈ S, p)).totient = (∏ p ∈ S, p).totient := by
  apply Nat.totient_two_mul_of_odd
  exact Nat.coprime_two_right.mp
    (oddSupportDivisor_coprime_two S (∏ p ∈ S, p) hsupport dvd_rfl)
theorem actualFixedLabel_fixedModulus_main_term_eventually_le
    (S : Finset ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * ((((∏ p ∈ S, p).totient : ℕ) : ℝ)) ^ 2 /
          (4 * (((∏ p ∈ S, p) : ℕ) : ℝ) ^ 2 *
            twoRootSelbergDenominator (2 * (∏ p ∈ S, p))
              (selbergSquareRootBlockCutoff n ^ 2)) ≤
        (121 : ℝ) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  let W : ℕ := ∏ p ∈ S, p
  have hW : 0 < W := Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  have hWreal : (0 : ℝ) < W := by exact_mod_cast hW
  have hphi : 0 < W.totient := Nat.totient_pos.mpr hW
  have hphireal : (0 : ℝ) < W.totient := by exact_mod_cast hphi
  have htotient : (2 * W).totient = W.totient :=
    actualOddSupport_totient_two_mul S hsupport
  filter_upwards
    [twoRootSelbergDenominator_fixed_fifth_root_eventually_inv_le
      (2 * W) (by simp) (by omega)] with n hdenominator
  change
    (n : ℝ) * (W.totient : ℝ) ^ 2 /
        (4 * (W : ℝ) ^ 2 *
          twoRootSelbergDenominator (2 * W)
            (selbergSquareRootBlockCutoff n ^ 2)) ≤ _
  rw [htotient] at hdenominator
  have hmain : 0 ≤
      (n : ℝ) * (W.totient : ℝ) ^ 2 / (4 * (W : ℝ) ^ 2) := by
    positivity
  calc
    (n : ℝ) * (W.totient : ℝ) ^ 2 /
        (4 * (W : ℝ) ^ 2 *
          twoRootSelbergDenominator (2 * W)
            (selbergSquareRootBlockCutoff n ^ 2)) =
      ((n : ℝ) * (W.totient : ℝ) ^ 2 / (4 * (W : ℝ) ^ 2)) *
        (twoRootSelbergDenominator (2 * W)
          (selbergSquareRootBlockCutoff n ^ 2))⁻¹ := by
        rw [div_mul_eq_div_mul_one_div]
        rw [one_div]
    _ ≤ ((n : ℝ) * (W.totient : ℝ) ^ 2 / (4 * (W : ℝ) ^ 2)) *
          ((121 : ℝ) * (((2 * W : ℕ) : ℝ) / W.totient) ^ 2 /
            (Real.log (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hdenominator hmain
    _ = (121 : ℝ) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
      push_cast
      field_simp
      ring
theorem actualLabel_log_sq_div_nat_tendsto_zero :
    Tendsto
      (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ))
      atTop (nhds 0) := by
  have hreal :=
    (isLittleO_log_rpow_rpow_atTop 2
      (by norm_num : 0 < (1 : ℝ))).tendsto_div_nhds_zero
  have hnatural := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, Real.rpow_two, Real.rpow_one] using hnatural
theorem actualFixedLabel_fixedModulus_errors_normalized_tendsto_zero
    (S : Finset ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p) :
    Tendsto
      (fun n : ℕ =>
        (((actualCanonicalLabelCoefficientPairs S).card : ℝ) *
          ((((∏ p ∈ S, p) : ℕ) : ℝ) *
            (3 / twoRootSelbergDenominator (2 * (∏ p ∈ S, p))
                (selbergSquareRootBlockCutoff n ^ 2) +
              (((selbergSquareRootBlockCutoff n ^ 2 : ℕ) : ℝ) ^ 4 +
                ((2 * Nat.primeCounting
                  (selbergSquareRootBlockCutoff n ^ 2) : ℕ) : ℝ))) +
            ((2 * S.card : ℕ) : ℝ))) /
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
      atTop (nhds 0) := by
  let W : ℕ := ∏ p ∈ S, p
  let K : ℝ := (121 : ℝ) * (((2 * W : ℕ) : ℝ) / W.totient) ^ 2
  let R : ℕ → ℝ := fun n =>
    (((selbergSquareRootBlockCutoff n ^ 2 : ℕ) : ℝ) ^ 4 +
      ((2 * Nat.primeCounting
        (selbergSquareRootBlockCutoff n ^ 2) : ℕ) : ℝ))
  let A : ℝ := ((actualCanonicalLabelCoefficientPairs S).card : ℝ) * W
  let B : ℝ := ((actualCanonicalLabelCoefficientPairs S).card : ℝ) *
    ((W : ℝ) * (3 * K) + ((2 * S.card : ℕ) : ℝ))
  have hW : 0 < W := Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hscale :
      Tendsto
        (fun n : ℕ =>
          1 / ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
        atTop (nhds 0) := by
    simpa [one_div, inv_div] using actualLabel_log_sq_div_nat_tendsto_zero
  have hmajor :
      Tendsto
        (fun n : ℕ =>
          A * (R n / ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) +
          B * (1 / ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)))
        atTop (nhds 0) := by
    simpa [R] using
      (selberg_block_cutoff_complete_remainder_normalized_tendsto_zero.const_mul A).add
        (hscale.const_mul B)
  apply squeeze_zero'
    (Eventually.of_forall (fun n => by
      have hdenominator := twoRootSelbergDenominator_nonneg
        (M := 2 * (∏ p ∈ S, p)) (by simp)
        (selbergSquareRootBlockCutoff n ^ 2)
      positivity)) _ hmajor
  have hlogtop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards
    [twoRootSelbergDenominator_fixed_fifth_root_eventually_inv_le
      (2 * W) (by simp) (by omega),
      (tendsto_atTop.1 hlogtop 1)] with n hdenominator hlog
  have htotient := actualOddSupport_totient_two_mul S hsupport
  change (2 * W).totient = W.totient at htotient
  rw [htotient] at hdenominator
  change (1 : ℝ) ≤ Real.log (n : ℝ) at hlog
  have hlogpow : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
  have hdenbound :
      (twoRootSelbergDenominator (2 * W)
        (selbergSquareRootBlockCutoff n ^ 2))⁻¹ ≤ K := by
    calc
      (twoRootSelbergDenominator (2 * W)
        (selbergSquareRootBlockCutoff n ^ 2))⁻¹ ≤
        K / Real.log (n : ℝ) ^ 2 := hdenominator
      _ ≤ K / 1 := by gcongr
      _ = K := by simp
  have hthree :
      3 / twoRootSelbergDenominator (2 * W)
        (selbergSquareRootBlockCutoff n ^ 2) ≤ 3 * K := by
    rw [div_eq_mul_inv]
    nlinarith
  change
    (((actualCanonicalLabelCoefficientPairs S).card : ℝ) *
      ((W : ℝ) *
        (3 / twoRootSelbergDenominator (2 * W)
            (selbergSquareRootBlockCutoff n ^ 2) + R n) +
        ((2 * S.card : ℕ) : ℝ))) /
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ _
  calc
    (((actualCanonicalLabelCoefficientPairs S).card : ℝ) *
      ((W : ℝ) *
        (3 / twoRootSelbergDenominator (2 * W)
            (selbergSquareRootBlockCutoff n ^ 2) + R n) +
        ((2 * S.card : ℕ) : ℝ))) /
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
      (((actualCanonicalLabelCoefficientPairs S).card : ℝ) *
        ((W : ℝ) * (3 * K + R n) +
          ((2 * S.card : ℕ) : ℝ))) /
        ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
          gcongr
    _ = A * (R n / ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) +
        B * (1 / ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) := by
          dsimp [A, B]
          ring
theorem actualFixedLabel_fixedModulus_fiber_sum_eventually_le
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hb : ∀ p ∈ S, ¬ p ∣ b p) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (z : ℕ) (P : Finset ℕ),
        (∀ p ∈ S, ¬ p ∣ z) →
        (∀ p ∈ P, p.Prime) →
        (∀ p ∈ P, 2 < p) →
        (∀ p ∈ P, ¬ p ∣ z) →
        Nat.Coprime (∏ p ∈ P, p) (2 * (∏ p ∈ S, p)) →
        (∀ p : ℕ, p.Prime →
          (p ∣ ∏ q ∈ P, q ↔
            p ≤ selbergSquareRootBlockCutoff n ^ 2 ∧
              Nat.Coprime p (2 * (∏ p ∈ S, p)))) →
        (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
          ((edgeBoundedLabelFiberSwitchedPrimeParameters
            S b n z c.1 c.2).card : ℝ)) ≤
          (122 : ℝ) *
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  have hsmall :=
    (actualFixedLabel_fixedModulus_errors_normalized_tendsto_zero
      S hsupport).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards
    [actualFixedLabel_fixedModulus_main_term_eventually_le S hsupport,
      hsmall, eventually_ge_atTop 2] with n hmain herror hn
  intro z P hz hprime hlarge havoidz hPM hprimes
  have hnpositive : 0 < n := by omega
  have hnreal : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  have hscale : 0 < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    positivity
  have hcutoff : 0 < selbergSquareRootBlockCutoff n ^ 2 :=
    selbergSquareRootBlockCutoff_sq_pos_of_pos n hnpositive
  have hWM : (∏ p ∈ S, p) ∣ 2 * (∏ p ∈ S, p) := by
    refine ⟨2, ?_⟩
    ring
  have hfinite := actualCanonicalLabelFiber_sum_le_sharp_main_and_errors
    S P b n z (2 * (∏ p ∈ S, p))
      (selbergSquareRootBlockCutoff n ^ 2)
      hsupport hz hb hprime hlarge hcutoff havoidz
      (by simp) hPM hWM hprimes
  have herror' := (div_lt_one hscale).mp herror
  nlinarith
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
def actualCanonicalLabelSievePrimes (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Nat.primesLE (selbergSquareRootBlockCutoff n ^ 2)).filter fun p =>
    Nat.Coprime p (2 * (∏ q ∈ S, q))
theorem mem_actualCanonicalLabelSievePrimes_iff
    (S : Finset ℕ) (n p : ℕ) :
    p ∈ actualCanonicalLabelSievePrimes S n ↔
      p ≤ selbergSquareRootBlockCutoff n ^ 2 ∧
        p.Prime ∧ Nat.Coprime p (2 * (∏ q ∈ S, q)) := by
  simp [actualCanonicalLabelSievePrimes, Nat.mem_primesLE, and_assoc]
theorem actualCanonicalLabelSievePrimes_prime
    (S : Finset ℕ) (n p : ℕ)
    (hp : p ∈ actualCanonicalLabelSievePrimes S n) :
    p.Prime :=
  ((mem_actualCanonicalLabelSievePrimes_iff S n p).mp hp).2.1
theorem actualCanonicalLabelSievePrimes_product_coprime
    (S : Finset ℕ) (n : ℕ) :
    Nat.Coprime (∏ p ∈ actualCanonicalLabelSievePrimes S n, p)
      (2 * (∏ p ∈ S, p)) := by
  apply Nat.Coprime.prod_left
  intro p hp
  exact ((mem_actualCanonicalLabelSievePrimes_iff S n p).mp hp).2.2
theorem actualCanonicalLabelSievePrimes_gt_two
    (S : Finset ℕ) (n p : ℕ)
    (hp : p ∈ actualCanonicalLabelSievePrimes S n) :
    2 < p := by
  have hpprime := actualCanonicalLabelSievePrimes_prime S n p hp
  have hpcoprime :=
    ((mem_actualCanonicalLabelSievePrimes_iff S n p).mp hp).2.2
  have hpnot : p ≠ 2 := by
    intro heq
    subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hpcoprime)
      (dvd_mul_right 2 (∏ p ∈ S, p))
  have hpbound := hpprime.two_le
  omega
theorem actualCanonicalLabelSievePrimes_dvd_product_iff
    (S : Finset ℕ) (n p : ℕ) (hp : p.Prime) :
    (p ∣ ∏ q ∈ actualCanonicalLabelSievePrimes S n, q) ↔
      p ≤ selbergSquareRootBlockCutoff n ^ 2 ∧
        Nat.Coprime p (2 * (∏ q ∈ S, q)) := by
  constructor
  · intro hdivisor
    obtain ⟨q, hq, hpq⟩ :=
      (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hdivisor
    have hqprime := actualCanonicalLabelSievePrimes_prime S n q hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    subst q
    have hmember := (mem_actualCanonicalLabelSievePrimes_iff S n p).mp hq
    exact ⟨hmember.1, hmember.2.2⟩
  · rintro ⟨hcutoff, hcoprime⟩
    apply Finset.dvd_prod_of_mem (fun q : ℕ => q)
    exact (mem_actualCanonicalLabelSievePrimes_iff S n p).mpr
      ⟨hcutoff, hp, hcoprime⟩
theorem actualCanonicalLabelSieveCutoff_sq_le_endpoint (n : ℕ) :
    (selbergSquareRootBlockCutoff n ^ 2) ^ 2 ≤ n := by
  let r := selbergFifthRootCutoff n
  have hcutoff : selbergSquareRootBlockCutoff n ^ 2 ≤ r :=
    selbergSquareRootBlockCutoff_sq_le n
  have hroot : r ^ 5 ≤ n := selbergFifthRootCutoff_pow_five_le n
  by_cases hzero : r = 0
  · have hblock : selbergSquareRootBlockCutoff n ^ 2 = 0 := by omega
    simp [hblock]
  · have hone : 1 ≤ r := by omega
    calc
      (selbergSquareRootBlockCutoff n ^ 2) ^ 2 ≤ r ^ 2 := by gcongr
      _ ≤ r ^ 5 := Nat.pow_le_pow_right hone (by norm_num)
      _ ≤ n := hroot
theorem actualCanonicalLabelSieveCutoff_lt_linear_eventually
    (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((selbergSquareRootBlockCutoff n ^ 2 : ℕ) : ℝ) < τ * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / τ ^ 2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn1
  have hthreshold : (1 : ℝ) / τ ^ 2 < n := by
    exact lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hscaled : (1 : ℝ) < τ ^ 2 * n := by
    have := (div_lt_iff₀ (sq_pos_of_pos hτ)).mp hthreshold
    nlinarith
  have hsquare : (n : ℝ) < (τ * (n : ℝ)) ^ 2 := by
    have hproduct := mul_lt_mul_of_pos_right hscaled hnreal
    nlinarith
  have hcutoff :
      (((selbergSquareRootBlockCutoff n ^ 2 : ℕ) : ℝ)) ^ 2 ≤ n := by
    exact_mod_cast actualCanonicalLabelSieveCutoff_sq_le_endpoint n
  have hnonnegative :
      (0 : ℝ) ≤ ((selbergSquareRootBlockCutoff n ^ 2 : ℕ) : ℝ) := by
    positivity
  exact (sq_lt_sq₀ hnonnegative
    (mul_nonneg hτ.le (Nat.cast_nonneg n))).mp
      (hcutoff.trans_lt hsquare)
theorem actualSupportProduct_lt_linear_eventually
    (S : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (((∏ p ∈ S, p) : ℕ) : ℝ) < τ * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((((∏ p ∈ S, p) : ℕ) : ℝ) / τ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hthreshold :
      ((((∏ p ∈ S, p) : ℕ) : ℝ) / τ) < n :=
    lt_of_lt_of_le hN (by exact_mod_cast hn)
  simpa [mul_comm] using (div_lt_iff₀ hτ).mp hthreshold
theorem actualFixedLabel_canonical_sieve_fiber_sum_eventually_le
    (S : Finset ℕ) (b : ℕ → ℕ) (τ : ℝ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ z : ℕ, z.Prime → τ * n < (z : ℝ) →
        (∑ c ∈ actualCanonicalLabelCoefficientPairs S,
          ((edgeBoundedLabelFiberSwitchedPrimeParameters
            S b n z c.1 c.2).card : ℝ)) ≤
          (122 : ℝ) *
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  filter_upwards
    [actualFixedLabel_fixedModulus_fiber_sum_eventually_le S b hsupport hb,
      actualCanonicalLabelSieveCutoff_lt_linear_eventually τ hτ,
      actualSupportProduct_lt_linear_eventually S τ hτ] with
      n hbound hcutoff hsupportBound
  intro z hzprime hzlower
  let P := actualCanonicalLabelSievePrimes S n
  have hzsupport : ∀ p ∈ S, ¬ p ∣ z := by
    intro p hp hpz
    have hpprime := (hsupport p hp).1
    have heq : p = z :=
      (Nat.prime_dvd_prime_iff_eq hpprime hzprime).mp hpz
    have hpW : p ∣ ∏ q ∈ S, q :=
      Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    have hWpositive : 0 < ∏ q ∈ S, q :=
      Finset.prod_pos fun q hq => (hsupport q hq).1.pos
    have hpbound : p ≤ ∏ q ∈ S, q :=
      Nat.le_of_dvd hWpositive hpW
    have hpboundreal : (p : ℝ) ≤ ((∏ q ∈ S, q) : ℕ) := by
      exact_mod_cast hpbound
    have hzreal : (z : ℝ) = p := by rw [heq]
    linarith
  have havoidz : ∀ p ∈ P, ¬ p ∣ z := by
    intro p hp hpz
    have hpprime := actualCanonicalLabelSievePrimes_prime S n p hp
    have heq : p = z :=
      (Nat.prime_dvd_prime_iff_eq hpprime hzprime).mp hpz
    have hpbound :=
      ((mem_actualCanonicalLabelSievePrimes_iff S n p).mp hp).1
    have hpboundreal :
        (p : ℝ) ≤ ((selbergSquareRootBlockCutoff n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hpbound
    have hzreal : (z : ℝ) = p := by rw [heq]
    linarith
  exact hbound z P hzsupport
    (fun p hp => actualCanonicalLabelSievePrimes_prime S n p hp)
    (fun p hp => actualCanonicalLabelSievePrimes_gt_two S n p hp)
    havoidz (actualCanonicalLabelSievePrimes_product_coprime S n)
    (fun p hp => actualCanonicalLabelSievePrimes_dvd_product_iff S n p hp)
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
theorem labelFiber_coefficient_coprime_of_label_coprime
    (a d z q r : ℕ)
    (hz : Nat.Coprime z (2 * d))
    (hsolution : 2 * d * r = a * q + z) :
    Nat.Coprime a (2 * d) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpcoefficient
  have hpsum : p ∣ a * q + z := by
    rw [← hsolution]
    exact dvd_mul_of_dvd_left hpcoefficient r
  have hpproduct : p ∣ a * q := dvd_mul_of_dvd_left hpa q
  have hpz : p ∣ z := (Nat.dvd_add_iff_right hpproduct).mpr hpsum
  have hpcoprime : Nat.Coprime p z :=
    hz.symm.coprime_dvd_left hpcoefficient
  exact (hp.coprime_iff_not_dvd.mp hpcoprime) hpz
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem edgeBoundedLabelFiber_eq_empty_of_not_coprime
    (S : Finset ℕ) (b : ℕ → ℕ) (n z a d : ℕ)
    (hz : Nat.Coprime z (2 * d))
    (hcoprime : ¬ Nat.Coprime a d) :
    edgeBoundedLabelFiberSwitchedPrimeParameters S b n z a d = ∅ := by
  classical
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨q, hmember⟩
  have hold := (Finset.mem_filter.mp hmember).1
  obtain ⟨_, _, ⟨r, _, _, hsolution⟩, _, _⟩ :=
    (mem_labelFiberSwitchedPrimeParameters_iff
      S b n z a d q).mp hold
  have hcoefficient := labelFiber_coefficient_coprime_of_label_coprime
    a d z q r hz hsolution
  have hdivisor : d ∣ 2 * d := by
    refine ⟨2, ?_⟩
    ring
  exact hcoprime (hcoefficient.coprime_dvd_right hdivisor)
theorem edgeBoundedLabelFiber_all_pair_sum_eq_coprime_sum
    (S : Finset ℕ) (b : ℕ → ℕ) (n z : ℕ)
    (hz : Nat.Coprime z (2 * (∏ p ∈ S, p))) :
    (∑ c ∈ ((∏ p ∈ S, p).divisors.product
        (∏ p ∈ S, p).divisors),
      ((edgeBoundedLabelFiberSwitchedPrimeParameters
        S b n z c.1 c.2).card : ℝ)) =
      ∑ c ∈ actualCanonicalLabelCoefficientPairs S,
        ((edgeBoundedLabelFiberSwitchedPrimeParameters
          S b n z c.1 c.2).card : ℝ) := by
  classical
  unfold actualCanonicalLabelCoefficientPairs
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hcoprime : Nat.Coprime c.1 c.2
  · simp [hcoprime]
  · have hd := (Nat.mem_divisors.mp
        (Finset.mem_product.mp hc).2).1
    have htwod : 2 * c.2 ∣ 2 * (∏ p ∈ S, p) :=
      mul_dvd_mul_left 2 hd
    have hempty := edgeBoundedLabelFiber_eq_empty_of_not_coprime
      S b n z c.1 c.2 (hz.coprime_dvd_right htwod) hcoprime
    simp [hcoprime, hempty]
theorem actualPrimeLabel_coprime_doubled_support_eventually
    (S : Finset ℕ) (τ : ℝ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ z : ℕ, z.Prime → τ * n < (z : ℝ) →
        Nat.Coprime z (2 * (∏ p ∈ S, p)) := by
  have hhalf : 0 < τ / 2 := by positivity
  filter_upwards
    [actualSupportProduct_lt_linear_eventually S (τ / 2) hhalf] with n hbound
  intro z hz hzlower
  have hW : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  have htwolower :
      (((2 * (∏ p ∈ S, p) : ℕ) : ℝ)) < τ * n := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  have hlarge : 2 * (∏ p ∈ S, p) < z := by
    exact_mod_cast htwolower.trans hzlower
  apply (hz.coprime_iff_not_dvd).mpr
  exact Nat.not_dvd_of_pos_of_lt (by positivity) hlarge
theorem actualFixedLabel_all_pair_fiber_sum_eventually_le
    (S : Finset ℕ) (b : ℕ → ℕ) (τ : ℝ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ z : ℕ, z.Prime → τ * n < (z : ℝ) →
        (∑ c ∈ ((∏ p ∈ S, p).divisors.product
            (∏ p ∈ S, p).divisors),
          ((edgeBoundedLabelFiberSwitchedPrimeParameters
            S b n z c.1 c.2).card : ℝ)) ≤
          (122 : ℝ) *
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  filter_upwards
    [actualFixedLabel_canonical_sieve_fiber_sum_eventually_le
      S b τ hsupport hb hτ,
      actualPrimeLabel_coprime_doubled_support_eventually
        S τ hsupport hτ] with n hbound hcoprime
  intro z hz hzlower
  rw [edgeBoundedLabelFiber_all_pair_sum_eq_coprime_sum
    S b n z (hcoprime z hz hzlower)]
  exact hbound z hz hzlower
theorem manuscriptEdge_label_fiber_card_le_edgeBounded_parameter_sum
    {S : Finset ℕ} {b : ℕ → ℕ} {n : ℕ} {τ ell : ℝ}
    (E : Finset TripleEdge) (z : ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (hactual : ∀ e ∈ E, manuscriptEdge S b n τ ell e) :
    (E.filter fun e => e.2.2 = z).card ≤
      ∑ c ∈ ((∏ s ∈ S, s).divisors.product
          (∏ s ∈ S, s).divisors),
        (edgeBoundedLabelFiberSwitchedPrimeParameters
          S b n z c.1 c.2).card := by
  classical
  let W := ∏ s ∈ S, s
  let fiber := E.filter fun e => e.2.2 = z
  let coefficients := W.divisors.product W.divisors
  let parameterVertices : (ℕ × ℕ) → Finset ℕ := fun c =>
    (edgeBoundedLabelFiberSwitchedPrimeParameters
      S b n z c.1 c.2).image (fun q => c.1 * q)
  have hW : 0 < W := Finset.prod_pos fun s hs => (hsupport s hs).pos
  have hinjective := manuscriptEdge_left_injective_on_label_fiber E z hactual
  have hsubset : fiber.image (fun e : TripleEdge => e.1) ⊆
      coefficients.biUnion parameterVertices := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨heE, hez⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hrelation, hleftbound, hrightbound,
      hleftmiss, hrightmiss, _, _,
      ⟨a, q, ha, hq, hleftrepr⟩,
      ⟨d, r, hd, hr, hrightrepr⟩⟩ := hactual e heE
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hW
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hW
    have hqleft : q ≤ e.1 := by
      rw [hleftrepr]
      exact Nat.le_mul_of_pos_left q hapos
    have hrright : r ≤ e.2.1 := by
      rw [hrightrepr]
      simpa [mul_assoc] using
        (Nat.le_mul_of_pos_left r (Nat.mul_pos (by norm_num) hdpos))
    have hqn : q ≤ n := by omega
    have hrn : r ≤ n := by omega
    have hequation : 2 * d * r = a * q + z := by omega
    have hlefttarget : 2 * e.1 = 2 * a * q := by
      rw [hleftrepr]
      ring
    have hrighttarget : 2 * e.2.1 = 2 * (a * q + z) := by omega
    rw [hlefttarget] at hleftmiss
    rw [hrighttarget] at hrightmiss
    apply Finset.mem_biUnion.mpr
    refine ⟨(a, d), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, Nat.ne_of_gt hW⟩,
        Nat.mem_divisors.mpr ⟨hd, Nat.ne_of_gt hW⟩⟩, ?_⟩
    apply Finset.mem_image.mpr
    have hqmember : q ∈ labelFiberSwitchedPrimeParameters S b n z a d := by
      simp only [labelFiberSwitchedPrimeParameters,
        labelFiberPrimeParameters, Finset.mem_filter]
      exact ⟨⟨Finset.mem_Icc.mpr ⟨hq.one_le, hqn⟩,
        hq, r, Finset.mem_Icc.mpr ⟨hr.one_le, hrn⟩,
          hr, hequation⟩, hleftmiss, hrightmiss⟩
    refine ⟨q, Finset.mem_filter.mpr ⟨hqmember, ?_⟩,
      hleftrepr.symm⟩
    rw [← hlefttarget]
    exact hleftbound
  calc
    fiber.card = (fiber.image fun e : TripleEdge => e.1).card :=
      (Finset.card_image_iff.mpr hinjective).symm
    _ ≤ (coefficients.biUnion parameterVertices).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ c ∈ coefficients, (parameterVertices c).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ c ∈ coefficients,
        (edgeBoundedLabelFiberSwitchedPrimeParameters
          S b n z c.1 c.2).card := by
      apply Finset.sum_le_sum
      intro c _
      exact Finset.card_image_le
theorem manuscriptEdge_actual_label_degree_eventually_le
    (S : Finset ℕ) (b : ℕ → ℕ) (τ ell : ℝ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hb : ∀ p ∈ S, ¬ p ∣ b p)
    (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ E : Finset TripleEdge,
        (∀ e ∈ E, manuscriptEdge S b n τ ell e) →
          ∀ z : ℕ,
            (((E.filter fun e => e.2.2 = z).card : ℕ) : ℝ) ≤
              (122 : ℝ) *
                ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  filter_upwards
    [actualFixedLabel_all_pair_fiber_sum_eventually_le
      S b τ hsupport hb hτ] with n hbound
  intro E hactual z
  by_cases hnonempty : (E.filter fun e => e.2.2 = z).Nonempty
  · obtain ⟨e, he⟩ := hnonempty
    obtain ⟨heE, hez⟩ := Finset.mem_filter.mp he
    have hedge := hactual e heE
    have hzprime : z.Prime := by
      rw [← hez]
      exact hedge.1
    have hzlower : τ * n < (z : ℝ) := by
      rw [← hez]
      exact hedge.2.2.2.2.2.2.1
    have hfiber := manuscriptEdge_label_fiber_card_le_edgeBounded_parameter_sum
      E z (fun p hp => (hsupport p hp).1) hactual
    have hfiberReal :
        (((E.filter fun e => e.2.2 = z).card : ℕ) : ℝ) ≤
          ∑ c ∈ ((∏ p ∈ S, p).divisors.product
              (∏ p ∈ S, p).divisors),
            ((edgeBoundedLabelFiberSwitchedPrimeParameters
              S b n z c.1 c.2).card : ℝ) := by
      exact_mod_cast hfiber
    exact hfiberReal.trans (hbound z hzprime hzlower)
  · have hempty : E.filter (fun e => e.2.2 = z) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hnonempty
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
end Erdos689
end

/-- Step H3 of reductions/erdos-689.R1.H4.R1.lean: the prime-label degree bound (Palomar 54f2725, ActualLabelAllPairTransfer433.lean:201),
for the edge predicate pinned down by `hM`. -/
theorem OMA.solution : OMA.R_erdos_689_R1_H4_R1.H3 := by
  intro M hM
  obtain rfl : M = Erdos689.manuscriptEdge :=
    funext fun S => funext fun b => funext fun n => funext fun τ => funext fun l => funext fun e =>
      propext (hM S b n τ l e)
  exact Erdos689.manuscriptEdge_actual_label_degree_eventually_le
