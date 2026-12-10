import OMAStatements.S_mo_512654
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

-- Source: Decoder.lean
section
namespace WalshAudit

open Finset

/-- A single observation can decode correctly for at most one input. The whole
positive part of the witness on the output alphabet therefore dominates its
sum on correctly decoded inputs. The witness can have negative values. -/
theorem success_witness_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (domain : Finset α) (alphabet : Finset β) (observe : α → β)
    (decode : β → γ) (label : α → γ) (hlabel : Function.Injective label) (score : β → ℝ)
    (hmap : ∀ x ∈ domain, observe x ∈ alphabet) :
    ∑ x ∈ domain.filter (fun x => decode (observe x) = label x), score (observe x) ≤
      ∑ y ∈ alphabet, max (score y) 0 := by
  classical
  let good := domain.filter (fun x => decode (observe x) = label x)
  have hinj : Set.InjOn observe (↑good : Set α) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact hlabel (ha'.symm.trans ((congrArg decode hab).trans hb'))
  have hsub : good.image observe ⊆ alphabet := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hmap x (Finset.mem_filter.mp hx).1
  calc
    _ ≤ ∑ x ∈ good, max (score (observe x)) 0 :=
      Finset.sum_le_sum fun x _ => le_max_left _ _
    _ = ∑ y ∈ good.image observe, max (score y) 0 := (Finset.sum_image (f := fun y => max (score y) 0) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_max_right _ _)

/-- Cardinality form of the witness lower bound. There are no independence
assumptions on observations and the decoder has no computational restriction.
The deficit and second moment here are *unnormalized* sums. -/
theorem decoder_deficit {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (domain : Finset α) (alphabet : Finset β) (observe : α → β)
    (decode : β → γ) (label : α → γ) (hlabel : Function.Injective label) (score : β → ℝ) (gap : ℝ)
    (hmap : ∀ x ∈ domain, observe x ∈ alphabet) (hgap : 0 ≤ gap)
    (hw : gap + ∑ y ∈ alphabet, max (score y) 0 ≤ ∑ x ∈ domain, score (observe x)) :
    gap ^ 2 ≤ ((domain.filter (fun x => decode (observe x) ≠ label x)).card : ℝ) *
      ∑ x ∈ domain, score (observe x) ^ 2 := by
  classical
  let bad := domain.filter (fun x => decode (observe x) ≠ label x)
  have hs := success_witness_le domain alphabet observe decode label hlabel score hmap
  have split := Finset.sum_filter_add_sum_filter_not domain
    (fun x => decode (observe x) = label x) (fun x => score (observe x))
  have hb : gap ≤ ∑ x ∈ bad, score (observe x) := by
    dsimp [bad]
    linarith
  have hsquares : ∑ x ∈ bad, score (observe x) ^ 2 ≤ ∑ x ∈ domain, score (observe x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  calc
    gap ^ 2 ≤ (∑ x ∈ bad, score (observe x)) ^ 2 := by nlinarith [sq_nonneg ((∑ x ∈ bad, score (observe x)) - gap)]
    _ ≤ (bad.card : ℝ) * ∑ x ∈ bad, score (observe x) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquares (by positivity)

/-- If the statistic is normalized by its mean deficit, two finite sum
bounds suffice for a uniform block error of at least one twelfth. -/
theorem rate_le_eleven_twelfths {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (domain : Finset α) (alphabet : Finset β) (observe : α → β)
    (decode : β → γ) (label : α → γ) (hlabel : Function.Injective label)
    (score : β → ℝ) (hne : domain.Nonempty) (hmap : ∀ x ∈ domain, observe x ∈ alphabet)
    (hfirst : (domain.card : ℝ) + ∑ y ∈ alphabet, max (score y) 0 ≤
      ∑ x ∈ domain, score (observe x))
    (hsecond : ∑ x ∈ domain, score (observe x) ^ 2 ≤ 12 * domain.card) :
    (((domain.filter (fun x => decode (observe x) = label x)).card : ℝ) /
      domain.card) ≤ 11 / 12 := by
  classical
  have hpos : 0 < (domain.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  let bad := domain.filter (fun x => decode (observe x) ≠ label x)
  have hdef := decoder_deficit domain alphabet observe decode label hlabel score
    domain.card hmap hpos.le hfirst
  have hp : (domain.card : ℝ) * domain.card ≤ (12 * (bad.card : ℝ)) * domain.card := by
    calc
      _ = (domain.card : ℝ)^2 := by ring
      _ ≤ (bad.card : ℝ) * ∑ x ∈ domain, score (observe x)^2 := hdef
      _ ≤ (bad.card : ℝ) * (12 * domain.card) := mul_le_mul_of_nonneg_left hsecond (by positivity)
      _ = _ := by ring
  have hbad := (mul_le_mul_iff_left₀ hpos).mp hp
  have hcards : (((domain.filter (fun x => decode (observe x) = label x)).card : ℝ) +
      (bad.card : ℝ)) = domain.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := domain)
      (p := fun x => decode (observe x) = label x)
  apply (div_le_iff₀ hpos).mpr
  linarith

end WalshAudit
end

-- Source: Model.lean
section
namespace WalshAudit

open OMA.S_mo_512654

theorem signal_injective (m : ℕ) : Function.Injective (signal m) := by
  intro A B h
  unfold signal at h
  have he := List.ofFn_injective h
  ext t
  simpa using congrFun he t

theorem success_observation_injective (m : ℕ) (decode : List Bool → List Bool) :
    Set.InjOn (observe m)
      (↑((inputs m).filter fun neg => decode (observe m neg) = signal m neg) :
        Set (Finset (Index m))) := by
  intro a ha b hb hab
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  apply signal_injective m
  exact ha'.symm.trans ((congrArg decode hab).trans hb')

theorem successRate_le_imageRatio (m : ℕ) (decode : List Bool → List Bool) :
    successRate decode m ≤
      (((inputs m).image (observe m)).card : ℝ) / (inputs m).card := by
  let good := (inputs m).filter fun neg => decode (observe m neg) = signal m neg
  have he : (good.image (observe m)).card = good.card :=
    Finset.card_image_of_injOn (success_observation_injective m decode)
  have hi : good.image (observe m) ⊆ (inputs m).image (observe m) :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hcard : good.card ≤ ((inputs m).image (observe m)).card :=
    he ▸ Finset.card_le_card hi
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcard

theorem collision_at_two_rows :
    (∅ : Finset (Index 1)) ∈ inputs 1 ∧
    ({1} : Finset (Index 1)) ∈ inputs 1 ∧
    observe 1 ∅ = observe 1 {1} ∧ signal 1 ∅ ≠ signal 1 {1} := by decide

end WalshAudit

namespace WalshAudit

open OMA.S_mo_512654

theorem input_count (m : ℕ) : (inputs m).card = 2 ^ (2 ^ m - 1) := by
  have hi : inputs m = ((Finset.univ : Finset (Index m)).erase 0).powerset := by
    ext A
    simp only [inputs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · intro h i hi
      exact Finset.mem_erase.mpr ⟨fun h0 => h i hi (congrArg Fin.val h0), Finset.mem_univ i⟩
    · intro h i hi hz
      exact (Finset.mem_erase.mp (h hi)).1 (Fin.ext hz)
  rw [hi, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ (0 : Index m))]
  simp [Index]

theorem observe_length (m : ℕ) (A : Finset (Index m)) :
    (observe m A).length = 2 ^ m := by simp [observe]

/-- The full output alphabet, which can contain words that no input produces. -/
def fullAlphabet (m : ℕ) : Finset (List Bool) :=
  Finset.univ.image (List.ofFn : (Index m → Bool) → List Bool)

theorem full_alphabet_count (m : ℕ) : (fullAlphabet m).card = 2 ^ (2 ^ m) := by
  rw [fullAlphabet, Finset.card_image_of_injective _ List.ofFn_injective]
  simp [Index]

theorem observe_mem_fullAlphabet (m : ℕ) (A : Finset (Index m)) :
    observe m A ∈ fullAlphabet m := by
  apply Finset.mem_image.mpr
  exact ⟨_, Finset.mem_univ _, rfl⟩

end WalshAudit
end

-- Source: Score.lean
section
open OMA.S_mo_512654

namespace WalshAudit

/-- Number of output bits equal to true minus number equal to false. -/
def wordScore (w : List Bool) : ℤ :=
  (w.map (fun b => if b then (1 : ℤ) else -1)).sum

theorem wordScore_ofFn {n : ℕ} (f : Fin n → Bool) :
    wordScore (List.ofFn f) = ∑ i, (if f i then (1 : ℤ) else -1) := by
  simp [wordScore, List.map_ofFn, Fin.sum_ofFn, Function.comp_def]

theorem wordScore_observe_eq (m : ℕ) (A : Finset (Index m)) :
    wordScore (observe m A) =
      ∑ k : Index m, if 0 ≤ ∑ t : Index m, walshEntry m k t *
          (if t ∈ A then (-1 : ℤ) else 1) then (1 : ℤ) else -1 := by
  simp [observe, wordScore_ofFn]

end WalshAudit
end

-- Source: Finish.lean
section
namespace WalshAudit

open OMA.S_mo_512654

/-- Convert a pair of exact, integer, first-moment identities into the
real-valued normalized witness needed by the decoder bound. -/
theorem normalize_first (m : ℕ) (d : ℝ) (hd : 0 < d) (C : ℕ)
    (input : (∑ a ∈ inputs m, wordScore (observe m a)) = (2*C : ℕ))
    (output : (∑ y ∈ fullAlphabet m, (wordScore y).toNat) = C)
    (normalizer : d*(inputs m).card = C) :
    (inputs m).card + ∑ y ∈ fullAlphabet m, max ((wordScore y : ℝ)/d) 0 ≤
      ∑ a ∈ inputs m, (wordScore (observe m a) : ℝ)/d := by
  have hi : (∑ a ∈ inputs m, (wordScore (observe m a) : ℝ)) = 2*(C:ℝ) := by exact_mod_cast input
  have ho : (∑ y ∈ fullAlphabet m, ((wordScore y).toNat:ℝ)) = C := by exact_mod_cast output
  have pospart (x : ℤ) : max ((x:ℝ)/d) 0 = (x.toNat:ℝ)/d := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left (div_nonneg (by exact_mod_cast hx) hd.le)]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hx).symm
    · have hr : (x:ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hx))
      rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge hx)), max_eq_right (div_nonpos_of_nonpos_of_nonneg hr hd.le)]
      simp
  simp_rw [pospart]
  rw [← Finset.sum_div, ← Finset.sum_div, hi, ho]
  field_simp
  linarith

/-- This last logical step uses the probability of *block* success from
the proposed source. The polynomial-time conjunct may simply be discarded. -/
theorem no_decoder_of_eventual_bound
    (rate : ∀ D : List Bool → List Bool, ∀ m : ℕ, 2 ≤ m → successRate D m ≤ 11 / 12) :
    ¬ (∃ decode : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id decode) ∧
      Filter.Tendsto (successRate decode) Filter.atTop (nhds 1)) := by
  rintro ⟨D,_,h⟩
  have hu : ∀ᶠ m in Filter.atTop, successRate D m ≤ (11:ℝ)/12 :=
    Filter.eventually_atTop.2 ⟨2,rate D⟩
  have hlim : (1:ℝ) ≤ 11/12 := le_of_tendsto h hu
  norm_num at hlim

end WalshAudit
end

-- Source: Walk.lean
section
namespace WalshWalk

/-- Probability that a symmetric walk returns to zero after `2*n` signs. -/
def center (n : ℕ) : ℚ := (n.centralBinom : ℚ) / 4 ^ n

theorem center_recurrence (n : ℕ) :
    2 * ((n : ℚ) + 1) * center (n+1) = (2 * (n : ℚ) + 1) * center n := by
  have h : ((n : ℚ) + 1) * ((n+1).centralBinom : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold center
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

theorem scaled_lower_step (n : ℕ) :
    4 * (n : ℚ) * center n ^ 2 ≤ 4 * ((n : ℚ) + 1) * center (n+1) ^ 2 := by
  have h := congrArg (fun q : ℚ => q ^ 2) (center_recurrence n)
  have hid : ((n : ℚ) + 1) *
      (4 * ((n : ℚ) + 1) * center (n+1) ^ 2 - 4 * (n : ℚ) * center n ^ 2) =
      center n ^ 2 := by linear_combination h
  have hp : 0 < (n : ℚ) + 1 := by positivity
  have hn : 0 ≤ ((n : ℚ) + 1) *
      (4 * ((n : ℚ) + 1) * center (n+1) ^ 2 - 4 * (n : ℚ) * center n ^ 2) :=
    hid.symm ▸ sq_nonneg (center n)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hp)

theorem scaled_upper_step (n : ℕ) :
    (2 * ((n : ℚ) + 1) + 1) * center (n+1) ^ 2 ≤ (2 * (n : ℚ) + 1) * center n ^ 2 := by
  have h := congrArg (fun q : ℚ => q ^ 2) (center_recurrence n)
  have hid : (2 * ((n : ℚ) + 1)) ^ 2 *
      ((2 * (n : ℚ) + 1) * center n ^ 2 - (2 * ((n : ℚ) + 1) + 1) * center (n+1) ^ 2) =
      (2 * (n : ℚ) + 1) * center n ^ 2 := by linear_combination -(2 * (n : ℚ) + 3) * h
  have hp : 0 < (2 * ((n : ℚ) + 1)) ^ 2 := by positivity
  have hn : 0 ≤ (2 * ((n : ℚ) + 1)) ^ 2 *
      ((2 * (n : ℚ) + 1) * center n ^ 2 - (2 * ((n : ℚ) + 1) + 1) * center (n+1) ^ 2) := by
    rw [hid]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hp)

theorem center_lower (n : ℕ) (hn : 0 < n) : 1 ≤ 4 * (n : ℚ) * center n ^ 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => norm_num [center, Nat.centralBinom, Nat.choose]
    | succ k => exact (ih (Nat.succ_pos k)).trans (by exact_mod_cast scaled_lower_step (k+1))

theorem center_upper (n : ℕ) : (2 * (n : ℚ) + 1) * center n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [center, Nat.centralBinom, Nat.choose]
  | succ n ih => exact (by exact_mod_cast scaled_upper_step n :
      (2 * ((n + 1 : ℕ) : ℚ) + 1) * center (n+1) ^ 2 ≤ (2 * (n : ℚ) + 1) * center n ^ 2).trans ih

/-- Upper central atom (for odd length this is the mass at +1 or -1). -/
def middle (length : ℕ) : ℚ := (length.choose (length / 2) : ℚ) / 2 ^ length

theorem middle_even (n : ℕ) : middle (2*n) = center n := by
  simp [middle, center, Nat.centralBinom, pow_mul]
  norm_num

theorem middle_odd (n : ℕ) : middle (2*n+1) = center (n+1) := by
  have hsym : (2*n+1).choose n = (2*n+1).choose (n+1) := by
    simpa only [show n + (n + 1) = 2*n+1 by omega] using (Nat.choose_symm_add (a := n) (b := n+1))
  have hrec : ((2 * n + 1) + 1).choose (n+1) = 2 * (2*n+1).choose n := by
    rw [Nat.choose_succ_succ', ← hsym]
    omega
  rw [← middle_even, middle, middle]
  rw [show (2*n+1)/2 = n by omega, show (2*(n+1))/2 = n+1 by omega,
      show 2*(n+1) = (2*n+1)+1 by omega, hrec, pow_succ]
  push_cast
  field_simp
  simp only [pow_succ]
  ring

theorem middle_upper (length : ℕ) : (length : ℚ) * middle length ^ 2 ≤ 1 := by
  rcases Nat.even_or_odd length with ⟨h, hh⟩ | ⟨h, hh⟩
  · rw [show length = 2*h by omega, middle_even]
    push_cast
    nlinarith [center_upper h, sq_nonneg (center h)]
  · rw [show length = 2*h+1 by omega, middle_odd]
    push_cast
    have hu := center_upper (h+1)
    push_cast at hu
    nlinarith [sq_nonneg (center (h+1))]

theorem even_middle_lower (length : ℕ) (he : Even length) (hp : 0 < length) :
    1 ≤ 2 * (length : ℚ) * middle length ^ 2 := by
  obtain ⟨h, hh⟩ := he
  rw [show length = 2*h by omega, middle_even]
  push_cast
  nlinarith [center_lower h (by omega)]

/-- The finite information-theoretic error expression is uniformly positive.
    `4*h` is the full length. The result only uses exact rational inequalities. -/
theorem finite_error_floor (h : ℕ) (hp : 0 < h) :
    1/10 ≤ (4 * (h : ℚ) * center (2*h)^2) /
      (1 + 2*(4*(h : ℚ)-1)*center h^2) := by
  have h0 : 0 < (h : ℚ) := by exact_mod_cast hp
  have denom : 0 < 1 + 2*(4*(h : ℚ)-1)*center h^2 := by
    have h1 : 1 ≤ (h : ℚ) := by exact_mod_cast hp
    nlinarith [mul_nonneg (show 0 ≤ 4*(h : ℚ)-1 by linarith) (sq_nonneg (center h))]
  have hl := center_lower (2*h) (by omega)
  push_cast at hl
  rw [le_div_iff₀ denom]
  nlinarith [center_upper h, sq_nonneg (center h)]

end WalshWalk
end

-- Source: Scales.lean
section
namespace WalshAudit

/-- Scales for a full walk of length 4h and its two halves. -/
theorem scales (h : ℕ) (hh : 0<h) :
    let M := 4*h
    let p : ℝ := ((WalshWalk.center (2*h) : ℚ) : ℝ)
    let q : ℝ := ((WalshWalk.center h : ℚ) : ℝ)
    0 < p ∧ 1 ≤ 2*(M:ℝ)*p^2 ∧ (M:ℝ)*q^2 ≤ 2 ∧
      (M:ℝ)*p*(2:ℝ)^(M-1) = ((2*h:ℕ):ℝ)*(M.choose (2*h) : ℝ) ∧
      ((((2*h).choose h : ℕ) : ℝ)^2) = (2:ℝ)^M*q^2 := by
  dsimp only
  have main := WalshWalk.center_lower (2*h) (by omega)
  have half := WalshWalk.center_upper h
  have main' : (1:ℝ) ≤ 4*((2*h:ℕ):ℝ)*(((WalshWalk.center (2*h) : ℚ):ℝ))^2 := by exact_mod_cast main
  have half' : (((2*h+1:ℕ):ℝ))*(((WalshWalk.center h : ℚ):ℝ))^2 ≤ 1 := by exact_mod_cast half
  have cp (n : ℕ) : ((WalshWalk.center n : ℚ):ℝ) =
      ((2*n).choose n : ℝ)/(2:ℝ)^(2*n) := by
    simp [WalshWalk.center, Nat.centralBinom, pow_mul, Nat.cast_ofNat]
    <;> norm_num
  have pos : (0:ℝ)<((WalshWalk.center (2*h) : ℚ):ℝ) := by
    rw [cp]
    exact div_pos (by exact_mod_cast Nat.choose_pos (show 2*h ≤ 2*(2*h) by omega)) (by positivity)
  refine ⟨pos, ?_, ?_, ?_, ?_⟩
  · push_cast at *
    linarith
  · push_cast at *
    nlinarith [sq_nonneg (((WalshWalk.center h : ℚ):ℝ))]
  · rw [cp,show 2*(2*h)=4*h by omega]
    have id : (2:ℝ)^(4*h) = (2:ℝ)^(4*h-1)*2 := by
      rw [←pow_succ]; congr 1; omega
    rw [id]
    field_simp
    push_cast
    ring
  · rw [cp, show 4*h=(2*h)*2 by omega, pow_mul]
    field_simp

end WalshAudit
end

-- Source: RowLaw.lean
section
open scoped symmDiff BigOperators
open OMA.S_mo_512654

namespace WalshAudit

def rowNeg (m : ℕ) (k : Index m) : Finset (Index m) :=
  Finset.univ.filter fun t => walshEntry m k t = -1

theorem zero_not_mem_rowNeg (m : ℕ) (k : Index m) : (0 : Index m) ∉ rowNeg m k := by
  simp [rowNeg, walshEntry]

theorem mem_inputs_iff_zero_not_mem (m : ℕ) (A : Finset (Index m)) :
    A ∈ inputs m ↔ (0 : Index m) ∉ A := by
  simp only [inputs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  constructor
  · intro h hzero
    exact h 0 hzero rfl
  · intro h t ht hz
    have he : t = (0 : Index m) := Fin.ext hz
    exact h (he ▸ ht)

def rowTwist (m : ℕ) (k : Index m) : Equiv.Perm (Finset (Index m)) where
  toFun A := A ∆ rowNeg m k
  invFun A := A ∆ rowNeg m k
  left_inv _ := symmDiff_symmDiff_cancel_right _ _
  right_inv _ := symmDiff_symmDiff_cancel_right _ _

theorem rowTwist_mem_inputs (m : ℕ) (k : Index m) (A : Finset (Index m)) :
    rowTwist m k A ∈ inputs m ↔ A ∈ inputs m := by
  rw [mem_inputs_iff_zero_not_mem, mem_inputs_iff_zero_not_mem]
  change (0 : Index m) ∉ A ∆ rowNeg m k ↔ _
  simp [Finset.mem_symmDiff, zero_not_mem_rowNeg]

def pinnedRowTwist (m : ℕ) (k : Index m) : Equiv.Perm {A // A ∈ inputs m} where
  toFun A := ⟨rowTwist m k A.val, (rowTwist_mem_inputs m k _).2 A.property⟩
  invFun A := ⟨rowTwist m k A.val, (rowTwist_mem_inputs m k _).2 A.property⟩
  left_inv _ := Subtype.ext (symmDiff_symmDiff_cancel_right _ _)
  right_inv _ := Subtype.ext (symmDiff_symmDiff_cancel_right _ _)

theorem row_sum_eq (m : ℕ) (k : Index m) (A : Finset (Index m)) :
    (∑ t : Index m, walshEntry m k t * (if t ∈ A then (-1 : ℤ) else 1)) =
      (2 ^ m : ℕ) - 2 * ((A ∆ rowNeg m k).card : ℤ) := by
  classical
  have hpoint (t : Index m) : walshEntry m k t * (if t ∈ A then (-1 : ℤ) else 1) =
      1 - 2 * (if t ∈ A ∆ rowNeg m k then (1 : ℤ) else 0) := by
    have hsign : walshEntry m k t = 1 ∨ walshEntry m k t = -1 := neg_one_pow_eq_or ℤ _
    rcases hsign with hs | hs <;> by_cases ha : t ∈ A <;>
      simp [ha, hs, Finset.mem_symmDiff, rowNeg]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Index]

end WalshAudit
end

-- Source: FirstMoment.lean
section
namespace WalshFirstMoment

/-- Unnormalized positive first moment of a symmetric walk of length 2h,
truncated at the layer with h+k positive entries. The boundary term telescopes. -/
theorem positive_prefix (h k : ℕ) (hk : k ≤ h + 1) :
    (∑ j ∈ Finset.range k, 2 * j * (2*h).choose (h+j)) +
       (2*h).choose (h+k) * (h+k) = (2*h).choose h * h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ h := by omega
    have step := Nat.choose_succ_right_eq (2*h) (h+k)
    have factors : 2*k + (2*h-(h+k)) = h+k := by omega
    have heq :
        2*k * (2*h).choose (h+k) + (2*h).choose (h+k+1) * (h+k+1)
          = (2*h).choose (h+k) * (h+k) := by
      rw [step, Nat.mul_comm (2*k), ← Nat.mul_add, factors]
    rw [Finset.sum_range_succ, Nat.add_assoc, ← Nat.add_assoc h k 1, heq]
    exact ih (by omega)

/-- A layer with h+j positive signs has displacement 2j. This identity,
divided by the cube size, is E[(S_{2h})_+] = h * P(S_{2h}=0). -/
theorem positive_first_moment (h : ℕ) :
    (∑ j ∈ Finset.range (h+1), 2*j * (2*h).choose (h+j)) =
      (2*h).choose h * h := by
  have H := positive_prefix h (h+1) (by omega)
  simpa [Nat.choose_eq_zero_of_lt (show 2*h < h+(h+1) by omega)] using H

/-- In this encoding T is the set of positive coordinates. Natural
subtraction computes the positive part of the sum of all the signs. -/
theorem cube_positive_total {ι : Type*} (s : Finset ι) (h : ℕ) (hs : s.card = 2*h) :
    (∑ t ∈ s.powerset, (2*t.card - s.card)) = (2*h).choose h * h := by
  classical
  rw [Finset.sum_powerset]
  have layer (k : ℕ) :
      (∑ t ∈ s.powersetCard k, (2*t.card-s.card)) =
      s.card.choose k * (2*k-s.card) := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using Finset.sum_powersetCard k s (fun k => 2*k-s.card)
  simp_rw [layer, hs]
  rw [show 2*h+1 = h+(h+1) by omega, Finset.sum_range_add]
  have zero : (∑ k ∈ Finset.range h, (2*h).choose k * (2*k-2*h)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show 2*k-2*h = 0 by omega, Nat.mul_zero]
  rw [zero, Nat.zero_add]
  convert positive_first_moment h using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show 2*(h+j)-2*h = 2*j by omega, Nat.mul_comm]

end WalshFirstMoment
end

-- Source: ScoreTotals.lean
section
open OMA.S_mo_512654
open scoped symmDiff

namespace WalshAudit

def subsetWord {n : ℕ} (A : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ A))

theorem subsetWord_injective (n : ℕ) : Function.Injective (@subsetWord n) := by
  intro A B h
  unfold subsetWord at h
  have h' := List.ofFn_injective h
  ext i
  simpa using congrFun h' i

theorem alphabet_eq_subset_words (m : ℕ) :
    fullAlphabet m = (Finset.univ : Finset (Index m)).powerset.image subsetWord := by
  ext w
  constructor
  · intro hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun i => f i), by simp, ?_⟩
    unfold subsetWord
    apply congrArg List.ofFn
    funext i
    simp
  · intro hw
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

theorem score_subsetWord {n : ℕ} (A : Finset (Fin n)) :
    wordScore (subsetWord A) = 2*(A.card : ℤ) - n := by
  unfold subsetWord
  rw [wordScore_ofFn]
  calc
    _ = ∑ i : Fin n, ((2 : ℤ) * (if i ∈ A then 1 else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases ha : i ∈ A <;> simp [ha]
    _ = _ := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, mul_comm]

theorem alphabet_positive_total (m h : ℕ) (hd : 2^m = 2*h) :
    (∑ y ∈ fullAlphabet m, (wordScore y).toNat) = (2*h).choose h * h := by
  rw [alphabet_eq_subset_words, Finset.sum_image (fun _ _ _ _ eq => subsetWord_injective _ eq)]
  have hs : (Finset.univ : Finset (Index m)).card = 2*h := by simpa [Index] using hd
  have hf (A : Finset (Index m)) :
      (wordScore (subsetWord A)).toNat = 2*A.card-(Finset.univ : Finset (Index m)).card := by
    rw [score_subsetWord, hs]
    omega
  simp_rw [hf]
  exact WalshFirstMoment.cube_positive_total _ h hs

/-- Signed binomial total for an odd number of free signs and one pinned positive sign.
Reflection pairs opposing sides, leaving only the two middle layers. -/
theorem pinned_binomial_sum (h : ℕ) :
    (∑ k ∈ Finset.range (2*h+2), ((2*h+1).choose k : ℤ) *
      (if k ≤ h+1 then 1 else -1)) = 2 * ((2*h+1).choose h : ℤ) := by
  let b (k : ℕ) : ℤ := ((2*h+1).choose k : ℤ) * (if k ≤ h+1 then 1 else -1)
  let c : ℤ := (2*h+1).choose h
  change (∑ k ∈ Finset.range (2*h+2), b k) = 2*c
  have pair (k : ℕ) (hk : k < 2*h+2) :
      b k + b (2*h+1-k) =
        (if k = h then 2*c else 0) + (if k = h+1 then 2*c else 0) := by
    unfold b c
    rw [Nat.choose_symm (show k ≤ 2*h+1 by omega)]
    by_cases hc : k = h
    · subst k
      simp [show 2*h+1-h = h+1 by omega, Nat.choose_symm_half] <;> ring
    by_cases hd : k = h+1
    · subst k
      simp [show 2*h+1-(h+1) = h by omega, Nat.choose_symm_half] <;> ring
    by_cases he : k < h
    · simp [hc, hd, show k ≤ h+1 by omega, show ¬ 2*h+1-k ≤ h+1 by omega]
    · simp [hc, hd, show ¬ k ≤ h+1 by omega, show 2*h+1-k ≤ h+1 by omega]
  have hr := Finset.sum_range_reflect b (2*h+2)
  have hh : 2*h+2-1 = 2*h+1 := by omega
  rw [hh] at hr
  have haar := Finset.sum_congr (s₁ := Finset.range (2*h+2)) rfl
      (fun k hk => pair k (Finset.mem_range.mp hk))
  rw [Finset.sum_add_distrib, hr, Finset.sum_add_distrib] at haar
  simp [show h < 2*h+2 by omega, show h+1 < 2*h+2 by omega] at haar
  omega

theorem twist_sum (m : ℕ) (k : Index m) (f : Finset (Index m) → ℤ) :
    (∑ A ∈ inputs m, f (rowTwist m k A)) = ∑ A ∈ inputs m, f A := by
  apply Finset.sum_bij (fun A _ => rowTwist m k A)
  · intro A hA
    exact (rowTwist_mem_inputs m k A).2 hA
  · intro A _ B _ eq
    exact (rowTwist m k).injective eq
  · intro B hB
    exact ⟨rowTwist m k B, (rowTwist_mem_inputs m k B).2 hB, symmDiff_symmDiff_cancel_right _ _⟩
  · intro A hA
    rfl

theorem inputs_eq_pinned_powerset (m : ℕ) :
    inputs m = ((Finset.univ : Finset (Index m)).erase 0).powerset := by
  ext A
  rw [mem_inputs_iff_zero_not_mem, Finset.mem_powerset]
  constructor
  · intro h i hi
    exact Finset.mem_erase.mpr ⟨fun hz => h (hz ▸ hi), Finset.mem_univ i⟩
  · intro h hz
    exact (Finset.mem_erase.mp (h hz)).1 rfl

theorem pinned_row_sign_total (m h : ℕ) (hd : 2^m = 2*h+2) (k : Index m) :
    (∑ A ∈ inputs m, if 0 ≤ ∑ t : Index m, walshEntry m k t *
      (if t ∈ A then (-1 : ℤ) else 1) then (1 : ℤ) else -1) =
        ((2*h+2).choose (h+1) : ℤ) := by
  let f (A : Finset (Index m)) : ℤ := if A.card ≤ h+1 then 1 else -1
  let s : Finset (Index m) := Finset.univ.erase 0
  have hs : s.card = 2*h+1 := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ (0 : Index m)), Index, hd] <;> omega
  calc
    _ = ∑ A ∈ inputs m, f (rowTwist m k A) := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [row_sum_eq]
      change (_ = (if (A ∆ rowNeg m k).card ≤ h+1 then (1 : ℤ) else -1))
      split_ifs <;> omega
    _ = ∑ A ∈ inputs m, f A := twist_sum m k f
    _ = ∑ j ∈ Finset.range (2*h+2), ((2*h+1).choose j : ℤ) *
                (if j ≤ h+1 then 1 else -1) := by
      rw [inputs_eq_pinned_powerset]
      change (∑ A ∈ s.powerset, f A) = _
      rw [Finset.sum_powerset, hs]
      apply Finset.sum_congr (by congr 1 <;> omega)
      intro j hj
      simpa [f, hs, nsmul_eq_mul] using
        Finset.sum_powersetCard j s (fun j => if j ≤ h+1 then (1 : ℤ) else -1)
    _ = 2 * ((2*h+1).choose h : ℤ) := pinned_binomial_sum h
    _ = _ := by
      rw [show 2*h+2 = (2*h+1)+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
      push_cast
      ring

theorem pinned_score_total (m h : ℕ) (hd : 2^m = 2*h) :
    (∑ A ∈ inputs m, wordScore (observe m A)) = (((2*h).choose h * (2*h) : ℕ) : ℤ) := by
  cases h with
  | zero =>
    have := pow_pos (by decide : 0 < (2 : ℕ)) m
    omega
  | succ h =>
    have hd' : 2^m = 2*h+2 := by omega
    simp_rw [wordScore_observe_eq]
    rw [Finset.sum_comm]
    simp_rw [pinned_row_sign_total m h hd']
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Index m) = 2^m by simp [Index],
        nsmul_eq_mul, hd', show 2*(h+1)=2*h+2 by omega, Nat.cast_mul, mul_comm]

end WalshAudit
end

-- Source: Balance.lean
section
namespace WalshBalance

/-- Definitionally the `walshEntry` of the proposed statement, on natural values. -/
def entry (m k t : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((Finset.range m).filter fun i => k.testBit i && t.testBit i).card

theorem entry_factor (m k t j : ℕ) (hj : j < m) :
    entry m k t = (if k.testBit j && t.testBit j then (-1 : ℤ) else 1) *
      (-1 : ℤ)^(((Finset.range m).erase j).filter fun i => k.testBit i && t.testBit i).card := by
  unfold entry
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_range.mpr hj)]
  cases hk : k.testBit j <;> cases ht : t.testBit j <;>
    simp [Finset.filter_insert, hk, ht, pow_succ]

theorem entry_toggle (m k t j : ℕ) (hj : j < m) :
    entry m k (t ^^^ 2^j) = (if k.testBit j then -1 else 1) * entry m k t := by
  have hsets : (((Finset.range m).erase j).filter fun i => k.testBit i && (t ^^^ 2^j).testBit i) =
      (((Finset.range m).erase j).filter fun i => k.testBit i && t.testBit i) := by
    ext i
    by_cases hi : j = i
    · subst i; simp
    · simp [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hi]
  rw [entry_factor m k (t ^^^ 2^j) j hj, entry_factor m k t j hj, hsets]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_self]
  cases k.testBit j <;> cases t.testBit j <;> simp

theorem different_bit {m : ℕ} {k l : Fin (2^m)} (h : k ≠ l) :
    ∃ j < m, k.val.testBit j ≠ l.val.testBit j := by
  by_contra! hbad
  apply h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · exact hbad j hj
  · have hpow : 2^m ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (k.isLt.trans_le hpow), Nat.testBit_lt_two_pow (l.isLt.trans_le hpow)]

theorem row_agreement_card {m : ℕ} (k l : Fin (2^m)) (h : k ≠ l) :
    2 * ((Finset.univ : Finset (Fin (2^m))).filter fun t =>
      entry m k.val t.val = entry m l.val t.val).card = 2^m := by
  obtain ⟨j, hj, hd⟩ := different_bit h
  let flip (t : Fin (2^m)) : Fin (2^m) :=
    ⟨t.val ^^^ 2^j, Nat.xor_lt_two_pow t.isLt (Nat.pow_lt_pow_right (by decide) hj)⟩
  have finv (t : Fin (2^m)) : flip (flip t) = t := by
    apply Fin.ext
    simp [flip, Nat.xor_assoc]
  let P (t : Fin (2^m)) := entry m k.val t.val = entry m l.val t.val
  have comp (t : Fin (2^m)) : P t ↔ ¬ P (flip t) := by
    simp only [P, flip, entry_toggle m k.val t.val j hj, entry_toggle m l.val t.val j hj]
    have hk : entry m k.val t.val = 1 ∨ entry m k.val t.val = -1 := neg_one_pow_eq_or ℤ _
    have hl : entry m l.val t.val = 1 ∨ entry m l.val t.val = -1 := neg_one_pow_eq_or ℤ _
    cases hkb : k.val.testBit j <;> cases hlb : l.val.testBit j <;>
      simp_all <;> rcases hk with hk|hk <;> rcases hl with hl|hl <;> simp_all
  classical
  have hcard : (Finset.univ.filter P).card = (Finset.univ.filter fun t => ¬P t).card := by
    apply Finset.card_bijective flip (Function.Involutive.bijective finv)
    intro t
    simpa using comp t
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [← hcard, Finset.card_univ, Fintype.card_fin] at hs
  simpa [two_mul, P] using hs

end WalshBalance
end

-- Source: Pair.lean
section
namespace WalshAudit

open Finset

def tieSign (x : ℤ) : ℤ := if 0 ≤ x then 1 else -1

def rowProduct (a b : ℤ) : ℤ := tieSign (a+b) * tieSign (a-b)

theorem tieSign_add_neg (x : ℤ) : tieSign x + tieSign (-x) = if x=0 then 2 else 0 := by
  unfold tieSign
  split_ifs <;> omega

/-- Orbit cancellation, including the two boundary diagonals a = ±b. -/
theorem four_signs (a b : ℤ) :
    rowProduct a b + rowProduct (-a) (-b) + rowProduct b a + rowProduct (-b) (-a) =
      if a = 0 ∧ b = 0 then 4 else 0 := by
  have hf : rowProduct a b + rowProduct (-a) (-b) + rowProduct b a + rowProduct (-b) (-a) =
      (tieSign (a+b) + tieSign (-(a+b))) * (tieSign (a-b) + tieSign (-(a-b))) := by
    unfold rowProduct
    rw [show -a + -b = -(a+b) by ring, show -a - -b = -(a-b) by ring,
        show b+a = a+b by ring, show b-a = -(a-b) by ring,
        show -b + -a = -(a+b) by ring, show -b - -a = a-b by ring]
    ring
  rw [hf,tieSign_add_neg,tieSign_add_neg]
  split_ifs <;> omega

/-- Two exchangeable symmetric half-walks give only the double-tie term.
The two hypotheses are distributional symmetries for arbitrary tests.
They can be checked by separate bijections on a finite cube. -/
theorem pair_expectation {α : Type*} (space : Finset α) (a b : α → ℤ)
    (swap : ∀ f : ℤ → ℤ → ℤ, ∑ x ∈ space, f (b x) (a x) =
        ∑ x ∈ space, f (a x) (b x))
    (neg : ∀ f : ℤ → ℤ → ℤ, ∑ x ∈ space, f (-(a x)) (-(b x)) =
        ∑ x ∈ space, f (a x) (b x)) :
    ∑ x ∈ space, rowProduct (a x) (b x) =
      ∑ x ∈ space, if a x = 0 ∧ b x = 0 then (1:ℤ) else 0 := by
  have hr : (∑ x ∈ space, rowProduct (-(b x)) (-(a x))) =
      ∑ x ∈ space, rowProduct (a x) (b x) := by
    calc
      _ = ∑ x ∈ space, rowProduct (b x) (a x) := neg (fun u v => rowProduct v u)
      _ = _ := swap rowProduct
  have h4 : (∑ x ∈ space, (rowProduct (a x) (b x) + rowProduct (-(a x)) (-(b x)) +
      rowProduct (b x) (a x) + rowProduct (-(b x)) (-(a x)))) =
      ∑ x ∈ space, 4 * (if a x = 0 ∧ b x = 0 then (1:ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [four_signs]
    split_ifs <;> norm_num
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  rw [neg rowProduct, swap rowProduct, hr] at h4
  omega

end WalshAudit
end

-- Source: JointLaw.lean
section
open scoped BigOperators symmDiff
open OMA.S_mo_512654

namespace WalshAudit

/-- A relabelling of the actual column indices sends the left half to agreement
and the right half to disagreement of the specified two Walsh rows. -/
theorem exists_column_split (m : ℕ) (k l : Index (m+1)) (h : k ≠ l) :
    ∃ e : (Fin (2^m) ⊕ Fin (2^m)) ≃ Index (m+1),
      (∀ j, walshEntry _ k (e (.inl j)) = walshEntry _ l (e (.inl j))) ∧
      (∀ j, walshEntry _ k (e (.inr j)) ≠ walshEntry _ l (e (.inr j))) := by
  classical
  let P (t : Index (m+1)) := walshEntry _ k t = walshEntry _ l t
  have hc : 2 * (Finset.univ.filter P).card = 2^(m+1) :=
    WalshBalance.row_agreement_card k l h
  have hc' : 2 * (Finset.univ.filter P).card = 2 * 2^m :=
    hc.trans ((pow_succ 2 m).trans (Nat.mul_comm _ _))
  have hcount : (Finset.univ.filter P).card = 2^m := by omega
  have h1 : Fintype.card {t // P t} = 2^m :=
    (Fintype.card_subtype P).trans hcount
  have h2 : Fintype.card {t // ¬P t} = 2^m := by
    rw [Fintype.card_subtype_compl, h1]
    simp only [Index, Fintype.card_fin, pow_succ]
    omega
  let L := (Fintype.equivFinOfCardEq h1).symm
  let R := (Fintype.equivFinOfCardEq h2).symm
  refine ⟨(L.sumCongr R).trans (Equiv.sumCompl P), ?_, ?_⟩
  · intro j; exact (L j).property
  · intro j; exact (R j).property

/-- Counting with the full, unrestricted input cube. The result is a sum,
not an independence assumption about the observed output signs. -/
theorem actual_pair_sum (m : ℕ) (k l : Index (m+1)) (h : k ≠ l) :
    (∑ A : Finset (Index (m+1)),
        tieSign (∑ t : Index (m+1), walshEntry _ k t * (if t ∈ A then (-1 : ℤ) else 1)) *
        tieSign (∑ t : Index (m+1), walshEntry _ l t * (if t ∈ A then (-1 : ℤ) else 1))) =
      ∑ x : Finset (Fin (2^m)) × Finset (Fin (2^m)),
        rowProduct ((2^m : ℕ) - 2*(x.1.card : ℤ)) ((2^m : ℕ) - 2*(x.2.card : ℤ)) := by
  classical
  obtain ⟨e,agree,disagree⟩ := exists_column_split m k l h
  let E : (Finset (Fin (2^m)) × Finset (Fin (2^m))) ≃ Finset (Index (m+1)) :=
    (Finset.sumEquiv.symm.toEquiv.trans e.finsetCongr).trans (rowTwist _ k)
  symm
  apply Fintype.sum_equiv E
  intro x
  let C := (x.1.disjSum x.2).map e.toEmbedding
  have hE : E x = C ∆ rowNeg _ k := rfl
  have hflip : (C ∆ rowNeg _ k) ∆ rowNeg _ l = (x.1.disjSum x.2ᶜ).map e.toEmbedding := by
    ext t
    obtain ⟨u,rfl⟩ := e.surjective t
    cases u with
    | inl j =>
      have hl := agree j
      by_cases hx : j ∈ x.1 <;> by_cases hs : walshEntry _ l (e (.inl j)) = -1 <;>
        simp [C, Finset.mem_symmDiff, rowNeg, hl,hx,hs]
    | inr j =>
      have hd := disagree j
      have hk : walshEntry _ k (e (.inr j)) = 1 ∨ walshEntry _ k (e (.inr j)) = -1 := neg_one_pow_eq_or ℤ _
      have hl : walshEntry _ l (e (.inr j)) = 1 ∨ walshEntry _ l (e (.inr j)) = -1 := neg_one_pow_eq_or ℤ _
      rcases hk with hk|hk <;> rcases hl with hl|hl <;> by_cases hx : j ∈ x.2 <;>
        simp_all [C, Finset.mem_symmDiff, rowNeg]
  have hsize : x.2.card ≤ 2^m := by simpa using x.2.card_le_univ
  rw [row_sum_eq, row_sum_eq, hE, symmDiff_symmDiff_cancel_right, hflip]
  simp only [C, Finset.card_map, Finset.card_disjSum, Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub hsize, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ, rowProduct]
  congr 2 <;> push_cast <;> ring

end WalshAudit
end

-- Source: HalfPairs.lean
section
namespace WalshAudit

open Finset

def walkValue {d : ℕ} (a : Finset (Fin d)) : ℤ := d - 2 * (a.card : ℤ)

theorem walkValue_compl {d : ℕ} (a : Finset (Fin d)) : walkValue aᶜ = -walkValue a := by
  have h : a.card ≤ d := by simpa using a.card_le_univ
  simp only [walkValue, Finset.card_compl, Fintype.card_fin, Nat.cast_sub h]
  ring

/-- The double-tie orbit formula on the product of two actual sign cubes,
where a subset encodes the negative coordinates of one half. -/
theorem half_cube_pair (d : ℕ) :
    ∑ x : Finset (Fin d) × Finset (Fin d),
        rowProduct (walkValue x.1) (walkValue x.2) =
      ∑ x : Finset (Fin d) × Finset (Fin d),
        if walkValue x.1 = 0 ∧ walkValue x.2 = 0 then (1:ℤ) else 0 := by
  apply pair_expectation
  · intro f
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  · intro f
    let flip : Finset (Fin d) ≃ Finset (Fin d) :=
      { toFun := fun x => xᶜ, invFun := fun x => xᶜ,
        left_inv := compl_compl, right_inv := compl_compl }
    apply Fintype.sum_equiv (flip.prodCongr flip)
    intro x
    simp [flip, walkValue_compl]

/-- Exact number of half-cube inputs with h negative entries. -/
theorem count_weight (d h : ℕ) :
    ((Finset.univ : Finset (Finset (Fin d))).filter (fun a => a.card=h)).card =
      Nat.choose d h := by
  have sets : (Finset.univ : Finset (Finset (Fin d))).filter (fun a => a.card=h) =
      (Finset.univ : Finset (Fin d)).powersetCard h := by
    ext a
    simp
  rw [sets,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

/-- On two equal blocks of even length, the unnormalized sum of the
products of tie-positive signs is exactly the square of a binomial count. -/
theorem half_cube_even (h : ℕ) :
    ∑ x : Finset (Fin (2*h)) × Finset (Fin (2*h)),
        rowProduct (walkValue x.1) (walkValue x.2) =
      (((2*h).choose h : ℤ)) ^ 2 := by
  rw [half_cube_pair]
  let layer := (Finset.univ : Finset (Finset (Fin (2*h)))).filter (fun a => a.card=h)
  have he (a : Finset (Fin (2*h))) : walkValue a = 0 ↔ a.card=h := by
    unfold walkValue
    push_cast
    omega
  have hs : (Finset.univ.filter (fun x : Finset (Fin (2*h)) × Finset (Fin (2*h)) =>
        walkValue x.1 = 0 ∧ walkValue x.2 = 0)) = layer ×ˢ layer := by
    ext x
    simp [layer,he]
  rw [Finset.sum_boole, hs, Finset.card_product, Nat.cast_mul]
  change ((_ : ℕ) : ℤ) * _ = _
  rw [show layer.card = (2*h).choose h from count_weight _ _]
  ring

end WalshAudit
end

-- Source: SecondMoment.lean
section
namespace WalshAudit

/-- Expanding the square before any probabilistic assumption separates the
    diagonal terms and every ordered pair of different rows. -/
theorem raw_score_square_expand {α ι : Type*} [Fintype ι]
    (cube : Finset α) (s : α → ι → ℤ) :
    ∑ x ∈ cube, (∑ i, s x i)^2 = ∑ i, ∑ j, ∑ x ∈ cube, s x i*s x j := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ x ∈ cube, ∑ i, s x i * s x j := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ x ∈ cube, s x i * s x j := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem raw_second_bound {α ι : Type*} [Fintype ι]
    (cube : Finset α) (s : α → ι → ℤ) (B : ℤ)
    (unit : ∀ x ∈ cube, ∀ i, s x i ^ 2 = 1)
    (pair : ∀ i j, i ≠ j → ∑ x ∈ cube, s x i * s x j ≤ B) :
    ∑ x ∈ cube, (∑ i, s x i)^2 ≤
      (Fintype.card ι : ℤ) * cube.card + Fintype.card ι * ((Fintype.card ι : ℤ)-1) * B := by
  classical
  let N : ℤ := Fintype.card ι
  let A : ℤ := cube.card
  have total (i : ι) : (∑ j : ι, if i=j then A else B) = A + (N-1)*B := by
    calc
      _ = ∑ j : ι, ((if i=j then A-B else 0) + B) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by simp [Finset.sum_add_distrib, N]; ring
  rw [raw_score_square_expand]
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, if i=j then A else B := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i=j
      · subst j
        rw [if_pos rfl]
        have he : (∑ x ∈ cube, s x i*s x i) = ∑ _x ∈ cube, (1:ℤ) := by
          apply Finset.sum_congr rfl
          intro x hx
          simpa [pow_two] using unit x hx i
        simp [he,A]
      · simpa [h] using pair i j h
    _ = _ := by simp_rw [total]; simp [A,N]; ring

/-- Conditioning the uniform cube to a subset only discards nonnegative
    squared scores in the unnormalized sum. If it has mass 1/2, dividing this
    inequality by its cardinality gives at most twice the unconditional mean. -/
theorem restricted_second_bound {α ι : Type*} [Fintype ι]
    (cube domain : Finset α) (hsub : domain ⊆ cube) (s : α → ι → ℤ) (B : ℤ)
    (unit : ∀ x ∈ cube, ∀ i, s x i ^ 2 = 1)
    (pair : ∀ i j, i ≠ j → ∑ x ∈ cube, s x i * s x j ≤ B) :
    ∑ x ∈ domain, (∑ i, s x i)^2 ≤
      (Fintype.card ι : ℤ)*cube.card + Fintype.card ι*((Fintype.card ι : ℤ)-1)*B :=
  (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    (raw_second_bound cube s B unit pair)

/-- Raw second-moment bound after conditioning to half of the full cube.
    `p` is the middle atom at length `M`, `q` the one at half length. -/
theorem second_constant {M p q : ℝ} (hm : 0 ≤ M)
    (main_atom : 1 ≤ 2*M*p^2) (half_atom : M*q^2 ≤ 2) :
    2*(M+M*(M-1)*q^2) ≤ 12*(M*p)^2 := by
  nlinarith [mul_nonneg hm (sub_nonneg.mpr main_atom),
    mul_nonneg hm (sub_nonneg.mpr half_atom), mul_nonneg hm (sq_nonneg q)]

/-- The exact normalized estimate required by `rate_le_eleven_twelfths`, given
    the cardinality of the double ties for two rows on the unrestricted cube. -/
theorem normalized_second_for_decoder {α ι : Type*} [Fintype ι] [Nonempty ι]
    (cube domain : Finset α) (hsub : domain ⊆ cube) (s : α → ι → ℤ) (B : ℤ)
    (unit : ∀ x ∈ cube, ∀ i, s x i ^ 2 = 1)
    (pair : ∀ i j, i ≠ j → ∑ x ∈ cube, s x i * s x j ≤ B)
    (hhalf : cube.card = 2 * domain.card) (p q : ℝ) (ppos : 0 < p)
    (hB : (B : ℝ) ≤ (cube.card : ℝ)*q^2)
    (main_atom : 1 ≤ 2*(Fintype.card ι : ℝ)*p^2)
    (half_atom : (Fintype.card ι : ℝ)*q^2 ≤ 2) :
    ∑ x ∈ domain, (((∑ i, s x i : ℤ) : ℝ)/((Fintype.card ι : ℝ)*p))^2 ≤
      12 * domain.card := by
  let M : ℝ := Fintype.card ι
  have hm1 : 1 ≤ M := by
    dsimp [M]
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hm1
  have hraw : ∑ x ∈ domain, ((∑ i, s x i : ℤ) : ℝ)^2 ≤
      M*cube.card + M*(M-1)*B := by
    dsimp [M]
    exact_mod_cast restricted_second_bound cube domain hsub s B unit pair
  have hhalf' : (cube.card : ℝ) = 2*(domain.card : ℝ) := by exact_mod_cast hhalf
  have hscaled : ∑ x ∈ domain, ((∑ i, s x i : ℤ) : ℝ)^2 ≤
      (domain.card : ℝ) * (12*(M*p)^2) := by
    calc
      _ ≤ M*cube.card + M*(M-1)*B := hraw
      _ ≤ M*cube.card + M*(M-1)*((cube.card : ℝ)*q^2) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hB (mul_nonneg hm.le (sub_nonneg.mpr hm1)))
      _ = (domain.card : ℝ) * (2*(M+M*(M-1)*q^2)) := by rw [hhalf']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (second_constant hm.le main_atom half_atom) (by positivity)
  change (∑ x ∈ domain, (((∑ i, s x i : ℤ) : ℝ)/(M*p))^2) ≤ _
  simp only [div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (pow_pos (mul_pos hm ppos) 2)).mpr
  calc
    _ ≤ (domain.card : ℝ) * (12*(M*p)^2) := hscaled
    _ = _ := by ring

end WalshAudit
end

-- Source: Full.lean
section
namespace WalshAudit

open OMA.S_mo_512654

/-- Finite quantitative block-success ceiling, with the exact input and output
definitions of the proposed site statement. The odd half-length exceptional
case m=1 is unnecessary for the limiting decision. -/
theorem full_rate (j : ℕ) (D : List Bool → List Bool) :
    successRate D (j+2) ≤ 11/12 := by
  classical
  let m := j+2
  let h := 2^j
  have hp : 0<h := by dsimp [h]; positivity
  have hm : 2^m = 4*h := by dsimp [m,h]; rw [pow_add]; ring
  have half : 2^(j+1)=2*h := by dsimp [h]; rw [pow_succ]; omega
  let p : ℝ := ((WalshWalk.center (2*h) : ℚ):ℝ)
  let q : ℝ := ((WalshWalk.center h : ℚ):ℝ)
  obtain ⟨hpos,hmain,hhalf,hscale,hbin⟩ := scales h hp
  let I := Index m
  let cube : Finset (Finset I) := Finset.univ
  have hc : cube.card = 2^(4*h) := by simp [cube,I,Index,hm]
  have hd : (inputs m).card = 2^(4*h-1) := by rw [input_count,hm]
  have hc2 : cube.card=2*(inputs m).card := by
    rw [hc,hd, Nat.mul_comm 2, ← pow_succ]
    congr 1
    omega
  let s := fun (A : Finset I) (k : I) =>
    tieSign (∑ t : Index m, walshEntry m k t * (if t ∈ A then (-1:ℤ) else 1))
  have hu : ∀ A ∈ cube, ∀ k, s A k ^ 2 = 1 := by
    intro A _ k
    simp only [s,tieSign]
    split <;> norm_num
  have hpair (k l : I) (hkl : k≠l) : (∑ A ∈ cube, s A k*s A l) ≤
      (((2*h).choose h : ℤ))^2 := by
    have hresult := actual_pair_sum (j+1) k l hkl
    have heven (d a : ℕ) (hh : d=2*a) :
        (∑ x : Finset (Fin d) × Finset (Fin d),
          rowProduct (walkValue x.1) (walkValue x.2)) = (((2*a).choose a : ℤ))^2 := by
      subst d
      exact half_cube_even a
    exact le_of_eq (hresult.trans (heven _ h half))
  have hsI : Fintype.card I = 4*h := by simp [I,Index,hm]
  have hsec := normalized_second_for_decoder cube (inputs m) (Finset.subset_univ _) s
    ((((2*h).choose h : ℤ))^2) hu hpair hc2 p q hpos
    (by rw [hc]; push_cast; exact hbin.le)
    (by rw [hsI]; exact hmain) (by rw [hsI]; exact hhalf)
  let scale : ℝ := ((4*h:ℕ):ℝ)*p
  have scpos : 0<scale := by dsimp [scale]; positivity
  have hlength : 2^m=2*(2*h) := by omega
  have u := pinned_score_total m (2*h) hlength
  have v := alphabet_positive_total m (2*h) hlength
  let C : ℕ := (4*h).choose (2*h)*(2*h)
  have hfirst := normalize_first m scale scpos C
    (by convert u using 1 <;> dsimp [C] <;> rw [show 2*(2*h)=4*h by omega] <;> push_cast <;> ring)
    (by simpa [C,show 2*(2*h)=4*h by omega] using v)
    (by rw [hd]; dsimp [scale,C,p]; push_cast; push_cast at hscale; linarith)
  have sum_id (A : Finset I) : wordScore (observe m A) = ∑ i, s A i := by
    exact wordScore_observe_eq m A
  apply rate_le_eleven_twelfths (inputs m) (fullAlphabet m) (observe m) D (signal m)
    (signal_injective m) (fun y => (wordScore y : ℝ)/scale)
    (Finset.card_pos.mp (by rw [hd]; positivity)) (fun a _ => observe_mem_fullAlphabet _ _) hfirst
  simp_rw [sum_id]
  simpa only [hsI,scale] using hsec

theorem no_asymptotically_successful_decoder :
    ¬ (∃ decode : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id decode) ∧
      Filter.Tendsto (successRate decode) Filter.atTop (nhds 1)) := by
  apply no_decoder_of_eventual_bound
  intro D m hm
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
  simpa [hj,Nat.add_comm] using full_rate j D

end WalshAudit
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512654.main) := by
  exact WalshAudit.no_asymptotically_successful_decoder
