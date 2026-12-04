import OMAStatements.S_oeis_a120890
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic

open scoped BigOperators Topology
open Filter




namespace D7Legs120890

lemma large_primes (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) ∧ B < ∑ p ∈ S, (1 : ℝ) / p := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset Nat.Primes, B + 1 < ∑ p ∈ T, (1 : ℝ) / (p : ℕ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  let U := T.erase two
  let S := U.image (fun p : Nat.Primes => (p : ℕ))
  have hsum : (∑ p ∈ S, (1 : ℝ) / p) = ∑ p ∈ U, (1 : ℝ) / (p : ℕ) := by
    unfold S
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => Subtype.val_injective h
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hq2 : (q : ℕ) ≠ 2 := by
      intro h
      have : q = two := Subtype.ext h
      exact (Finset.mem_erase.mp hq).1 this
    exact ⟨q.property, by have := q.property.two_le; omega⟩
  · rw [hsum]
    by_cases ht : two ∈ T
    · have he := Finset.sum_erase_add T (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) ht
      change (∑ p ∈ U, (1 : ℝ) / (p : ℕ)) + (1 : ℝ) / 2 = _ at he
      linarith
    · simpa [U, Finset.erase_eq_self.mpr ht] using (lt_trans (lt_add_one B) hT)

def block (p : ℕ) : ℕ := 2 * p ^ 2
def scale (S : Finset ℕ) : ℕ := ∏ p ∈ S, block p
def factor (S : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ S.erase p, block q

lemma scale_factor {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    block p * factor S p = scale S := Finset.mul_prod_erase S block hp

lemma factor_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (p : ℕ) :
    0 < factor S p := by
  apply Finset.prod_pos
  intro q hq
  have hq' := (hS q (Finset.mem_of_mem_erase hq)).2
  unfold block
  positivity

lemma scale_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) : 0 < scale S := by
  apply Finset.prod_pos
  intro p hp
  have hp' := (hS p hp).2
  unfold block
  positivity

def params (S : Finset ℕ) (t : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  S.sigma fun p => (Finset.range (factor S p * t)).product (Finset.range (p / 2))

def pair (a : Σ _ : ℕ, ℕ × ℕ) : ℕ × ℕ :=
  (a.1, 2 * a.1 * (a.2.1 + 1) + 2 * a.2.2 + 1)

lemma residue_lt {p r : ℕ} (hp : p % 2 = 1) (hr : r < p / 2) : 2 * r + 1 < p := by
  have := Nat.mod_add_div p 2
  omega

lemma pair_injective {S : Finset ℕ} {t : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    Set.InjOn pair (params S t : Set (Σ _ : ℕ, ℕ × ℕ)) := by
  rintro ⟨p, k, r⟩ ha ⟨q, l, s⟩ hb he
  have hpq : p = q := congrArg Prod.fst he
  subst q
  have hpa := Finset.mem_sigma.mp ha
  have hpb := Finset.mem_sigma.mp hb
  have hp := (hS p hpa.1).2
  have hr : r < p := by
    have := (Finset.mem_product.mp hpa.2).2
    simp only [Finset.mem_range] at this
    omega
  have hs : s < p := by
    have := (Finset.mem_product.mp hpb.2).2
    simp only [Finset.mem_range] at this
    omega
  have he' : p * (k + 1) + r = p * (l + 1) + s := by
    have := congrArg Prod.snd he
    dsimp [pair] at this
    nlinarith
  have hrs := congrArg (fun n : ℕ => n % p) he'
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hrs
  subst s
  have hkl : k = l := by
    have : p * (k + 1) = p * (l + 1) := Nat.add_right_cancel he'
    have : k + 1 = l + 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  subst l
  rfl

lemma pair_properties {S : Finset ℕ} {t : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    {a : Σ _ : ℕ, ℕ × ℕ} (ha : a ∈ params S t) :
    0 < (pair a).1 ∧ (pair a).1 < (pair a).2 ∧
    (pair a).1 % 2 = 1 ∧ (pair a).2 % 2 = 1 ∧
    (pair a).1.Coprime (pair a).2 ∧ (pair a).1 * (pair a).2 ≤ scale S * (t + 1) := by
  rcases a with ⟨p, k, r⟩
  obtain ⟨hpS, hkr⟩ := Finset.mem_sigma.mp ha
  obtain ⟨hk, hr⟩ := Finset.mem_product.mp hkr
  simp only [Finset.mem_range] at hk hr
  obtain ⟨hpp, hp3⟩ := hS p hpS
  have hpodd : p % 2 = 1 := hpp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hrp := residue_lt hpodd hr
  have hc : p.Coprime (2 * r + 1) :=
    hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hrp)
  have hc' : p.Coprime (2 * p * (k + 1) + 2 * r + 1) := by
    convert! (Nat.coprime_add_mul_left_right p (2 * r + 1) (2 * (k + 1))).mpr hc using 1 <;> ring
  have hf := factor_pos hS p
  have hscale := scale_factor hpS
  dsimp [block] at hscale
  have hlast : p * (2 * r + 1) ≤ scale S := by nlinarith
  have hfirst : 2 * p ^ 2 * (k + 1) ≤ scale S * t := by nlinarith
  dsimp [pair]
  refine ⟨by omega, by nlinarith, hpodd, ?_, hc', ?_⟩
  · have he : 2 * p * (k + 1) + 2 * r + 1 = 2 * (p * (k + 1) + r) + 1 := by ring
    rw [he]
    omega
  · nlinarith

lemma card_params (S : Finset ℕ) (t : ℕ) :
    (params S t).card = ∑ p ∈ S, factor S p * t * (p / 2) := by
  simp [params, Finset.card_sigma, Finset.card_product]

end D7Legs120890

namespace D7Legs120890

open OMA.S_oeis_a120890

def count (X : ℕ) : ℕ := (legsThrough true X).card

lemma samples_le {S : Finset ℕ} {t : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    (∑ p ∈ S, factor S p * t * (p / 2)) ≤ count (scale S * (t + 1)) := by
  rw [← card_params]
  apply Finset.card_le_card_of_injOn pair
  · intro a ha
    obtain ⟨hp, he, hpo, heo, hc, hb⟩ := pair_properties hS ha
    have hpX : (pair a).1 < scale S * (t + 1) + 1 := by nlinarith
    have heX : (pair a).2 < scale S * (t + 1) + 1 := by nlinarith
    change pair a ∈ legsThrough true (scale S * (t + 1))
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hpX, Finset.mem_range.mpr heX⟩,
      hp, he, hpo, heo, hc, by simpa [leg, pair] using hb⟩
  · exact pair_injective hS

lemma samples_ge_t {S : Finset ℕ} {t : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hne : S.Nonempty) : t ≤ count (scale S * (t + 1)) := by
  obtain ⟨p, hp⟩ := hne
  have hf := factor_pos hS p
  have hp3 := (hS p hp).2
  have hdiv : 1 ≤ p / 2 := by omega
  have h1 : t ≤ factor S p * t := by nlinarith
  have h2 : factor S p * t ≤ factor S p * t * (p / 2) := by nlinarith
  calc
    t ≤ factor S p * t * (p / 2) := h1.trans h2
    _ ≤ ∑ q ∈ S, factor S q * t * (q / 2) :=
      Finset.single_le_sum (f := fun q => factor S q * t * (q / 2)) (fun _ _ => Nat.zero_le _) hp
    _ ≤ count (scale S * (t + 1)) := samples_le hS

lemma lane_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) {p : ℕ}
    (hp : p ∈ S) (t : ℕ) :
    ((scale S : ℝ) * t / 6) * (1 / (p : ℝ)) ≤
      (factor S p : ℝ) * t * (p / 2 : ℕ) := by
  obtain ⟨hpp, hp3⟩ := hS p hp
  have hq : p ≤ 3 * (p / 2) := by
    have := hpp.mod_two_eq_one_iff_ne_two.mpr (by omega : p ≠ 2)
    have := Nat.mod_add_div p 2
    omega
  have hqr : (p : ℝ) ≤ 3 * (p / 2 : ℕ) := by exact_mod_cast hq
  have hsf : (scale S : ℝ) = 2 * (p : ℝ)^2 * (factor S p : ℝ) := by
    exact_mod_cast (scale_factor hp).symm
  have hp0 : (0 : ℝ) < p := by positivity
  rw [hsf]
  have hh := mul_le_mul_of_nonneg_left hqr
    (show (0 : ℝ) ≤ (p : ℝ) * (factor S p : ℝ) * t by positivity)
  rw [mul_one_div, div_div]
  apply (div_le_iff₀ (show (0 : ℝ) < 6 * p by positivity)).2
  nlinarith [hh]

lemma counting_bound {S : Finset ℕ} {t : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (ht : 1 ≤ t) :
    ((scale S * (t + 1) : ℕ) : ℝ) / 12 * (∑ p ∈ S, (1 : ℝ) / p) ≤
      count (scale S * (t + 1)) := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsum0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := Finset.sum_nonneg (fun _ _ => by positivity)
  have hL0 : (0 : ℝ) ≤ scale S := by positivity
  calc
    ((scale S * (t + 1) : ℕ) : ℝ) / 12 * (∑ p ∈ S, (1 : ℝ) / p)
        ≤ ((scale S : ℝ) * t / 6) * (∑ p ∈ S, (1 : ℝ) / p) := by
          apply mul_le_mul_of_nonneg_right _ hsum0
          push_cast
          nlinarith
    _ = ∑ p ∈ S, ((scale S : ℝ) * t / 6) * (1 / (p : ℝ)) := Finset.mul_sum ..
    _ ≤ ∑ p ∈ S, (factor S p : ℝ) * t * (p / 2 : ℕ) :=
      Finset.sum_le_sum (fun p hp => lane_bound hS hp t)
    _ ≤ count (scale S * (t + 1)) := by exact_mod_cast samples_le hS

lemma no_positive_limit {a : ℝ} (ha : 0 < a) :
    ¬ Tendsto (fun n : ℕ => (nthLeg true n : ℝ) / n) atTop (nhds a) := by
  intro h
  let c := a / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hca : c < a := by dsimp [c]; linarith
  have hlow : ∀ᶠ n : ℕ in atTop, c < (nthLeg true n : ℝ) / n :=
    (tendsto_order.1 h).1 c hca
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlow
  obtain ⟨S, hS, hsum⟩ := large_primes (12 / c)
  have hne : S.Nonempty := by
    by_contra he
    have := Finset.not_nonempty_iff_eq_empty.mp he
    subst S
    simp only [Finset.sum_empty] at hsum
    have : 0 < (12 : ℝ) / c := by positivity
    linarith
  let t := N + 1
  let X := scale S * (t + 1)
  let M := count X
  have ht : 1 ≤ t := by dsimp [t]; omega
  have htM : t ≤ M := samples_ge_t hS hne
  have hNM : N ≤ M := by dsimp [t] at htM; omega
  have hM : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < t) htM)
  have hlow' : c * (M : ℝ) < nthLeg true M := (lt_div_iff₀ hM).mp (hN M hNM)
  have hupper : nthLeg true M ≤ X := Nat.sInf_le (show M ≤ (legsThrough true X).card from le_rfl)
  have hupperR : (nthLeg true M : ℝ) ≤ X := by exact_mod_cast hupper
  have hcount : (X : ℝ) / 12 * (∑ p ∈ S, (1 : ℝ) / p) ≤ M := counting_bound hS ht
  have hsum' : (12 : ℝ) < (∑ p ∈ S, (1 : ℝ) / p) * c := (div_lt_iff₀ hc).mp hsum
  have hX : (0 : ℝ) < X := by
    have := scale_pos hS
    dsimp [X]
    positivity
  have hmul := mul_lt_mul_of_pos_left hsum' (show (0 : ℝ) < (X : ℝ) / 12 by positivity)
  have hmul' := mul_le_mul_of_nonneg_left hcount hc.le
  nlinarith

theorem whole :
    ¬ (Tendsto (fun n : ℕ => (nthLeg true n : ℝ)/n) atTop (nhds (1/Real.pi)) ∧
       Tendsto (fun n : ℕ => (nthLeg false n : ℝ)/n) atTop (nhds (1/Real.pi))) := by
  intro h
  exact no_positive_limit (by positivity) h.1

end D7Legs120890


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a120890.main) := D7Legs120890.whole
