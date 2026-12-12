import OMAStatements.S_mo_483855
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Gaussian projections and convex separation in growing dimension

Credit: @tsuff10-max (Tsuff Bismuth), with OpenAI Codex.
Source question by Besfort, https://mathoverflow.net/questions/483855
Listed at https://lefttosolve.com/p/mo-483855

This file gives a counterexample for the convex-set interpretation.
The metric in the original question is unspecified. The negative answer here
uses compact convex test sets. A quantitative transport obstruction is included.

See MO483855.verified for the quantitative construction, then OMA.disproof
for the general-covariance statement.
Target d is the product of d standard Gaussian laws. The error is bounded by
(4/3) * (49/50)^d for every one-dimensional Borel event. In the two-coordinate
estimate, a quarter turn reverses the sign product. Two perpendicular Gaussian
projections are independent and identically distributed, giving contraction 1/2.
The proof uses a weighted averaging argument to choose the binary code.

Related work in the problem notes includes samuelmichelich (note 2205912,
a bounded-Lipschitz result with parity blocks and a rotation estimate)
and jaykobdetar (note 2404056, a convex-test suggestion for blocks).
Here the code enforces Gaussian marginals up to a quarter of the dimension
and gives a convex probability gap tending to one with Euclidean separation
on the square-root dimension scale.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace MO483855

/-! ## 1. Boolean signs and characters -/

section
abbrev Bits (ι : Type) := ι → Bool
def pm (b : Bool) : ℝ := if b then -1 else 1
@[simp] lemma pm_false : pm false = 1 := rfl
@[simp] lemma pm_true : pm true = -1 := rfl
@[simp] lemma pm_mul (b : Bool) : pm b * pm b = 1 := by cases b <;> norm_num
lemma pm_xor (b c : Bool) : pm (b ^^ c) = pm b * pm c := by cases b <;> cases c <;> norm_num
@[simp] lemma abs_pm (b : Bool) : |pm b| = 1 := by cases b <;> simp
lemma pm_pow (b : Bool) : pm b ^ 2 = 1 := by rw [sq, pm_mul]
def chi {ι : Type} (s : Finset ι) (x : Bits ι) : ℝ := ∏ i ∈ s, pm (x i)
@[simp] lemma abs_chi {ι : Type} (s : Finset ι) (x : Bits ι) : |chi s x| = 1 := by
  simp [chi, Finset.abs_prod]
lemma chi_cases {ι : Type} (s : Finset ι) (x : Bits ι) : chi s x = 1 ∨ chi s x = -1 := by
  have h := abs_chi s x
  rcases le_total 0 (chi s x) with h1|h1
  · exact Or.inl ((abs_of_nonneg h1).symm.trans h)
  · right; rw [abs_of_nonpos h1] at h; linarith
end

/-! ## 2. Parity checks by weighted averaging -/

section
/-! A binary check matrix is stored by columns. Everything here is exact. -/

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

def toggle (i : ι) (x : Bits ι) : Bits ι := fun j => if j = i then !(x j) else x j

def flip (i : ι) : Bits ι ≃ Bits ι where
  toFun := toggle i
  invFun := toggle i
  left_inv := by intro x; funext j; by_cases h : j = i <;> simp [toggle,h]
  right_inv := by intro x; funext j; by_cases h : j = i <;> simp [toggle,h]

omit [Fintype ι] in
lemma chi_flip (s : Finset ι) (x : Bits ι) {i : ι} (hi : i ∈ s) :
    chi s (flip i x) = -chi s x := by
  unfold chi
  rw [← prod_erase_mul _ _ hi, ← prod_erase_mul s (fun j => pm (x j)) hi]
  have h : (∏ j ∈ s.erase i, pm (flip i x j)) = ∏ j ∈ s.erase i, pm (x j) := by
    apply prod_congr rfl
    intro j hj
    simp [flip, toggle, (mem_erase.mp hj).1]
  rw [h]
  have he : pm (flip i x i) = -pm (x i) := by
    cases hx : x i <;> simp [flip,toggle,hx]
  rw [he,mul_neg]

lemma cancel {s : Finset ι} {i : ι} (hi : i ∈ s) (f : Bits ι → ℝ)
    (hf : ∀ x, f (flip i x) = f x) : ∑ x, chi s x * f x = 0 := by
  have he := Equiv.sum_comp (flip i) (fun x => chi s x * f x)
  simp only [chi_flip s _ hi, hf, neg_mul, sum_neg_distrib] at he
  linarith

lemma sum_chi {s : Finset ι} (hs : s ≠ ∅) : ∑ x, chi s x = 0 := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  simpa using cancel hi (fun _ => 1) (fun _ => rfl)

abbrev Checks (ι ρ : Type) := ι → Bits ρ

def word (A : Checks ι ρ) (s : Finset ρ) : Finset ι := univ.filter (fun i => chi s (A i) = -1)
def active (ρ : Type) [Fintype ρ] [DecidableEq ρ] := (univ : Finset ρ).powerset.erase ∅
@[simp] lemma mem_active (s : Finset ρ) : s ∈ active ρ ↔ s ≠ ∅ := by simp [active]

def score (A : Checks ι ρ) : ℝ :=
  ∑ s ∈ active ρ, (7/8 : ℝ) ^ (word A s).card

lemma weight_sum (s : Finset ρ) (hs : s ≠ ∅) :
    ∑ A : Checks ι ρ, (7/8 : ℝ) ^ (word A s).card =
    (Fintype.card (Checks ι ρ) : ℝ) * (15/16 : ℝ) ^ Fintype.card ι := by
  let f : Bits ρ → ℝ := fun v => (15 + chi s v)/16
  have h : ∀ v, (if chi s v = -1 then (7/8:ℝ) else 1) = f v := by
    intro v
    unfold f
    rcases chi_cases s v with h|h <;> norm_num [h]
  have hw : ∀ A : Checks ι ρ, (7/8 : ℝ) ^ (word A s).card = ∏ i, f (A i) := by
    intro A
    rw [← Finset.prod_const, word, prod_filter]
    exact Finset.prod_congr rfl (fun i _ => h _)
  have hf : (∑ v, f v) = (Fintype.card (Bits ρ) : ℝ) * (15/16) := by
    unfold f
    rw [← sum_div, sum_add_distrib, sum_chi hs, sum_const, nsmul_eq_mul, card_univ]
    ring
  simp_rw [hw]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bits ρ) (fun _ v => f v)]
  rw [prod_const, card_univ, hf, mul_pow]
  simp only [Checks, Fintype.card_fun, Nat.cast_pow]

lemma exists_code {n : ℕ} (h : 32 * n ≤ Fintype.card ι) (hr : Fintype.card ρ = n) :
    ∃ A : Checks ι ρ, score A < (7/8 : ℝ) ^ (Fintype.card ι / 4) := by
  have hc : ((active ρ).card : ℝ) < (2:ℝ)^n := by
    have hlt : (active ρ).card < 2 ^ n := by
      unfold active
      rw [← hr, ← card_univ, ← card_powerset]
      exact card_erase_lt_of_mem (by simp)
    exact_mod_cast hlt
  have hbase : (2:ℝ)*(15/16:ℝ)^32 ≤ (7/8:ℝ)^8 := by norm_num
  have hpow : ((active ρ).card : ℝ) * (15/16:ℝ)^(Fintype.card ι) < (7/8:ℝ)^(Fintype.card ι / 4) := by
    calc
      _ < (2:ℝ)^n * (15/16:ℝ)^(Fintype.card ι) := by gcongr
      _ ≤ (2:ℝ)^n * (15/16:ℝ)^(32*n + 4*(Fintype.card ι / 4 - 8*n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by
        rw [pow_add,← mul_assoc,pow_mul,← mul_pow,pow_mul]
        have he : Fintype.card ι / 4 = 8*n + (Fintype.card ι / 4 - 8*n) := by omega
        conv_rhs => rw [he,pow_add,pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase n)
          (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity) (by positivity)
  by_contra! hall
  have htot := sum_le_sum (s := univ) (fun A _ => hall A)
  unfold score at htot
  rw [sum_comm (s := univ) (t := active ρ),
    sum_congr rfl (fun s hs => weight_sum (ι := ι) s ((mem_active s).mp hs)),
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at htot
  have hp : 0 < (Fintype.card (Checks ι ρ) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (not_lt_of_ge htot)
  convert mul_lt_mul_of_pos_left hpow hp using 1
  ring

omit [DecidableEq ι] in
lemma large_word {A : Checks ι ρ} {k : ℕ} (hA : score A < (7/8 : ℝ)^k)
    {s : Finset ρ} (hs : s ≠ ∅) : k < (word A s).card := by
  have ht : (7/8 : ℝ)^(word A s).card ≤ score A :=
    single_le_sum (f := fun t => (7/8:ℝ)^(word A t).card) (fun t _ => by positivity)
      ((mem_active s).mpr hs)
  by_contra! hh
  exact (not_le_of_gt (ht.trans_lt hA)) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
end

/-! ## 3. The character expansion, exact marginals and a Hamming bound -/

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

def row (A : Checks ι ρ) (j : ρ) : Finset ι := univ.filter (fun i => A i j = true)
def ok (A : Checks ι ρ) (x : Bits ι) : Prop := ∀ j, chi (row A j) x = 1
instance (A : Checks ι ρ) (x : Bits ι) : Decidable (ok A x) := by unfold ok; infer_instance
def code (A : Checks ι ρ) : Finset (Bits ι) := univ.filter (ok A)
def density (A : Checks ι ρ) (x : Bits ι) : ℝ := if ok A x then 2 ^ Fintype.card ρ else 0

omit [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
lemma word_character (A : Checks ι ρ) (s : Finset ρ) (x : Bits ι) :
    chi (word A s) x = ∏ j ∈ s, chi (row A j) x := by
  unfold word row
  unfold chi
  simp only [prod_filter]
  rw [Finset.prod_comm (s := s)]
  apply prod_congr rfl
  intro i _
  cases hx : x i with
  | false => simp
  | true =>
    have f : ∀ j, (if A i j = true then pm true else (1:ℝ)) = pm (A i j) := by
      intro j
      cases A i j <;> simp
    simp_rw [f]
    change (if chi s (A i) = -1 then pm true else 1) = chi s (A i)
    rcases chi_cases s (A i) with h | h <;> norm_num [h]

omit [DecidableEq ι] in
lemma expansion (A : Checks ι ρ) (x : Bits ι) :
    density A x = 1 + ∑ s ∈ active ρ, chi (word A s) x := by
  have h : density A x = ∏ j, (1 + chi (row A j) x) := by
    unfold density
    split_ifs with h
    · unfold ok at h; simp_rw [h]; norm_num
    · unfold ok at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      symm
      apply prod_eq_zero (mem_univ i)
      rw [(chi_cases (row A i) x).resolve_left hi]; ring
  rw [h, prod_one_add]
  simp_rw [word_character]
  unfold active
  rw [← add_sum_erase _ _ (show (∅ : Finset ρ) ∈ univ.powerset by simp)]
  simp

/-- Every test of at most k signs has *exactly* the same expectation. -/
lemma marginal {A : Checks ι ρ} {k : ℕ} (hA : score A < (7/8:ℝ)^k)
    {J : Finset ι} (hj : J.card ≤ k)
    (f : Bits ι → ℝ) (hf : ∀ x y, (∀ i ∈ J, x i = y i) → f x = f y) :
    (∑ x, density A x * f x) = ∑ x, f x := by
  simp_rw [expansion, add_mul, one_mul, Finset.sum_mul]
  rw [sum_add_distrib, add_eq_left, sum_comm]
  apply sum_eq_zero
  intro s hs
  have hn : ¬ word A s ⊆ J := fun h =>
    (not_le_of_gt (large_word hA ((mem_active s).mp hs))) ((card_le_card h).trans hj)
  obtain ⟨i,hi,hij⟩ := not_subset.mp hn
  apply cancel hi
  intro x
  apply hf
  intro j hj'
  have hne : j ≠ i := by rintro rfl; contradiction
  simp [flip,toggle,hne]

lemma code_size {A : Checks ι ρ} {k : ℕ} (hA : score A < (7/8:ℝ)^k) :
    ((code A).card:ℝ) * 2 ^ Fintype.card ρ = 2 ^ Fintype.card ι := by
  have h := marginal hA (J := ∅) (by simp) (fun _ => 1) (by simp)
  have hh : ∑ x, density A x = ∑ _x ∈ code A, (2:ℝ)^Fintype.card ρ := by
    rw [code, sum_filter]; rfl
  simp only [mul_one, hh, sum_const, nsmul_eq_mul, card_univ] at h
  simpa [Bits, Fintype.card_fun] using h

def distBits (x y : Bits ι) := (univ.filter fun i => x i ≠ y i).card

lemma weight_dist (x : Bits ι) (t : ℝ) :
    ∑ y, t ^ distBits x y = (1+t)^Fintype.card ι := by
  let f : ι → Bool → ℝ := fun i b => if x i ≠ b then t else 1
  have h : ∀ y, t ^ distBits x y = ∏ i, f i (y i) := by
    intro y; unfold distBits; rw [← prod_const, prod_filter]
  have hu : ∀ i, (∑ b, f i b) = 1 + t := by
    intro i; unfold f; rw [Fintype.sum_bool]; cases x i <;> simp [add_comm]
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) f]
  simp only [hu,prod_const,card_univ]

def near (A : Checks ι ρ) (m : ℕ) :=
  univ.filter fun y => ∃ x ∈ code A, distBits x y ≤ m

omit [DecidableEq ρ] in
/-- A finite union bound with a tunable Hamming weight. -/
lemma near_bound (A : Checks ι ρ) (m : ℕ) {t : ℝ} (ht : 0 < t) (htu : t ≤ 1) :
    ((near A m).card:ℝ) * t^m ≤ ((code A).card:ℝ) * (1+t)^Fintype.card ι := by
  have h : ∀ y, (if ∃ x ∈ code A, distBits x y ≤ m then t^m else 0)
      ≤ ∑ x ∈ code A, t ^ distBits x y := by
    intro y
    split_ifs with hh
    · obtain ⟨x,hx,hxy⟩ := hh
      exact le_trans (pow_le_pow_of_le_one ht.le htu hxy)
        (single_le_sum (f := fun z => t ^ distBits z y) (fun _ _ => by positivity) hx)
    · exact sum_nonneg fun _ _ => by positivity
  have hh := sum_le_sum (s := univ) (fun y _ => h y)
  rw [← sum_filter, sum_comm (t := code A)] at hh
  simp_rw [weight_dist, sum_const, nsmul_eq_mul] at hh
  exact hh
end

/-! ## 4. Euclidean separation after taking the convex hull -/

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]
def energy (g : ι → ℝ) : ℝ := ∑ i, g i ^ 2
def inner (g x : ι → ℝ) : ℝ := ∑ i, g i * x i
def signVec (g : ι → ℝ) : Bits ι := fun i => decide (g i < 0)
def tiny (g : ι → ℝ) (a : ℝ) : Finset ι := univ.filter fun i => |g i| < a
def orth (w : Bits ι) (x : ι → ℝ) := ∀ i, 0 ≤ pm (w i) * x i
def cut (A : Checks ι ρ) (L : ℝ) :=
  {x : ι → ℝ | energy x ≤ L ∧ ∃ w ∈ code A, orth w x}
def body (A : Checks ι ρ) (L : ℝ) := convexHull ℝ (cut A L)

omit [DecidableEq ρ] in
lemma body_convex (A : Checks ι ρ) (L : ℝ) : Convex ℝ (body A L) :=
  convex_convexHull _ _

omit [DecidableEq ρ] in
lemma mem_body {A : Checks ι ρ} {L : ℝ} {x : ι → ℝ}
    (hx : energy x ≤ L) (ha : ok A (signVec x)) : x ∈ body A L := by
  apply subset_convexHull ℝ
  refine ⟨hx, signVec x, mem_filter.mpr ⟨mem_univ _, ha⟩, ?_⟩
  intro i
  by_cases hi : x i < 0
  · simp [signVec,hi,hi.le]
  · simp [signVec,hi,le_of_not_gt hi]

lemma loss {w : Bits ι} {x g : ι → ℝ} (hx : orth w x)
    {m u : ℕ} {a : ℝ} (ha : 0 ≤ a) (hd : m + u ≤ distBits w (signVec g))
    (ht : (tiny g a).card ≤ u) :
    (m:ℝ) * a^2 ≤ energy g + energy x - 2 * inner g x := by
  let B := univ.filter fun i => w i ≠ signVec g i
  let T := B \ tiny g a
  have hc : m ≤ T.card := by
    change m + u ≤ B.card at hd
    have := le_card_sdiff (tiny g a) B
    unfold T; omega
  have hcoord : ∀ i ∈ T, a^2 ≤ (g i-x i)^2 := by
    intro i hi
    obtain ⟨hb, hg⟩ := mem_sdiff.mp hi
    have hm := (mem_filter.mp hb).2
    have hah : a ≤ |g i| := le_of_not_gt fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hsq : a^2 ≤ (g i)^2 := by simpa using pow_le_pow_left₀ ha hah 2
    have hxi := hx i
    have hnx : g i * x i ≤ 0 := by
      by_cases hgi : g i < 0
      · cases hw : w i <;> simp [hw,signVec,hgi] at hm hxi
        exact mul_nonpos_of_nonpos_of_nonneg hgi.le hxi
      · cases hw : w i <;> simp [hw,signVec,hgi] at hm hxi
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hgi) hxi
    nlinarith [sq_nonneg (x i)]
  calc
    _ ≤ (T.card : ℝ) * a^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = ∑ _i ∈ T, a^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, (g i-x i)^2 := sum_le_sum hcoord
    _ ≤ ∑ i, (g i-x i)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by
      unfold energy inner
      rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intros; ring

omit [DecidableEq ρ] in
lemma support {A : Checks ι ρ} {L : ℝ} {g : ι → ℝ} {m u : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hd : signVec g ∉ near A (m+u)) (ht : (tiny g a).card ≤ u)
    {x : ι → ℝ} (hx : x ∈ body A L) :
    inner g x ≤ (energy g + L - (m:ℝ)*a^2)/2 := by
  have lin : IsLinearMap ℝ (inner g) := by
    constructor
    · intro y z; simp [inner,mul_add,sum_add_distrib]
    · intro c y
      simp only [inner,Pi.smul_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl; intros; ring
  refine convexHull_min ?_ (convex_halfSpace_le lin ((energy g + L - (m:ℝ)*a^2)/2)) hx
  rintro y ⟨hy,w,hw,ho⟩
  have hh : m+u ≤ distBits w (signVec g) := by
    by_contra! h
    exact hd (mem_filter.mpr ⟨mem_univ _, w, hw, h.le⟩)
  change inner g y ≤ _
  linarith [loss ho ha hh ht]

omit [DecidableEq ι] in
lemma sqgap (c : ℝ) (x g : ι → ℝ) :
    2*c*(energy g-inner g x) - c^2*energy g ≤ energy (g-x) := by
  unfold energy inner
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (c * g i - (g i - x i))]

omit [DecidableEq ρ] in
/-- Deterministic separation in squared Euclidean norm, also after taking the convex hull. -/
theorem separated {A : Checks ι ρ} {g : ι → ℝ} {m u : ℕ} {a b D : ℝ}
    (ha : 0 ≤ a) (hd : signVec g ∉ near A (m+u)) (ht : (tiny g a).card ≤ u)
    (hb : 0 < b) (he : b * D ≤ (m:ℝ)*a^2)
    (hl : D - b*D/8 ≤ energy g) (hu : energy g ≤ 2*D)
    {x : ι → ℝ} (hx : x ∈ body A (D + b*D/4)) :
    (b/8)^2*D ≤ energy (g-x) := by
  have hs := support ha hd ht hx
  have he0 : 0 ≤ energy g := sum_nonneg (fun i _ => sq_nonneg _)
  have hD : 0 ≤ D := by linarith
  have hn : b*D/4 ≤ energy g - inner g x := by linarith [mul_nonneg hb.le hD]
  have h1 := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*(b/8) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg (b/8))
  have h3 := sqgap (b/8) x g
  linarith [mul_nonneg (sq_nonneg b) hD]
end

/-! ## 5. Reflections preserve the bivariate standard normal law -/

section
abbrev normal := gaussianReal 0 1
abbrev plane := normal.prod normal
abbrev Pt := ℝ × ℝ
def refl2 (a b : ℝ) : Pt →ₗ[ℝ] Pt where
  toFun p := (a*p.1+b*p.2,b*p.1-a*p.2)
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro c x; ext <;> simp <;> ring

lemma refl_sq {a b : ℝ} (h : a^2 + b^2 = 1) :
    (refl2 a b).comp (refl2 a b) = LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply Prod.ext
  · change a*(a*p.1+b*p.2)+b*(b*p.1-a*p.2) = p.1
    linear_combination p.1 * h
  · change b*(a*p.1+b*p.2)-a*(b*p.1-a*p.2) = p.2
    linear_combination p.2 * h

lemma refl_vol {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (refl2 a b) (volume : Measure Pt) volume := by
  have hh : LinearMap.det (refl2 a b) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, refl_sq h,LinearMap.det_id]
  have hn : LinearMap.det (refl2 a b) ≠ 0 := fun e => by simp [e] at hh
  refine ⟨(refl2 a b).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn]
  rcases sq_eq_one_iff.mp hh with hd | hd <;> simp [hd]

def joint (p : Pt) := gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2
lemma joint_refl {a b : ℝ} (h : a^2 + b^2 = 1) (p : Pt) :
    joint (refl2 a b p) = joint p := by
  unfold joint gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero,mul_one]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp (-(p.1 ^ 2) / 2)),
      ← Real.exp_add, ← Real.exp_add]
  congr 2
  change -((a*p.1+b*p.2)^2)/2 + -((b*p.1-a*p.2)^2)/2 = _
  linear_combination -(p.1^2+p.2^2)/2 * h

theorem refl_preserves {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (refl2 a b) plane plane := by
  have hp : plane = volume.withDensity joint := by
    unfold plane normal
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity
      (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    rfl
  have hm : Measurable joint :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  have hv := refl_vol h
  refine ⟨hv.measurable, ?_⟩
  rw [hp]
  ext s hs
  rw [Measure.map_apply hv.measurable hs, withDensity_apply _ (hv.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hv.measurable hs), ← lintegral_indicator hs,
    ← hv.lintegral_comp (hm.indicator hs)]
  apply lintegral_congr
  intro p
  simp only [Set.indicator, Set.mem_preimage,joint_refl h]
  rfl

def turn (p : Pt) : Pt := (-p.2,p.1)

lemma turn_preserves : MeasurePreserving turn plane plane := by
  have h := (refl_preserves (a := -1) (b := 0) (by norm_num)).comp
    (Measure.measurePreserving_swap (μ := normal) (ν := normal))
  have he : turn = refl2 (-1) 0 ∘ Prod.swap := by
    funext p; ext <;> simp [turn,refl2]
  rw [he]
  exact h

lemma int_mp {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {T : E → F} (h : MeasurePreserving T μ ν)
    {f : F → ℝ} (hf : Measurable f) :
    (∫ z, f (T z) ∂μ) = ∫ z, f z ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
end

/-! ## 6. A two-coordinate estimate via a quarter turn -/

section
def sg (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0
lemma msg : Measurable sg := by
  unfold sg
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
lemma sg_neg (x : ℝ) : sg (-x) = -sg x := by
  unfold sg; split_ifs <;> linarith
lemma sg_le (x : ℝ) : |sg x| ≤ 1 := by unfold sg; split_ifs <;> norm_num

def weight (p : Pt) := sg p.1 * sg p.2
lemma weight_turn (p : Pt) : weight (turn p) = -weight p := by
  simp [weight,turn,sg_neg,mul_comm]
lemma weight_bd (p : Pt) : |weight p| ≤ 1 := by
  rw [weight, abs_mul]
  exact mul_le_one₀ (sg_le _) (abs_nonneg _) (sg_le _)

lemma bounded_int {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

lemma perp_prod (a b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    0 ≤ ∫ p : Pt, f (a*p.1+b*p.2) * f (b*p.1-a*p.2) ∂plane := by
  by_cases h : a^2 + b^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    simp [ha,hb, mul_self_nonneg]
  have hp : 0 < a^2 + b^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  let r := Real.sqrt (a^2 + b^2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hr2 : r^2 = a^2 + b^2 := Real.sq_sqrt hp.le
  have hu : (a/r)^2 + (b/r)^2 = 1 := by field_simp; linarith
  let g := fun z => f (r*z)
  have hg : Measurable g := by unfold g; fun_prop
  have hmp := int_mp (refl_preserves hu)
    (f := fun p => g p.1 * g p.2) ((hg.comp measurable_fst).mul (hg.comp measurable_snd))
  have hx : ∀ p : Pt, g (refl2 (a/r) (b/r) p).1 * g (refl2 (a/r) (b/r) p).2 =
      f (a*p.1+b*p.2) * f (b*p.1-a*p.2) := by
    intro p; unfold g
    change f (r*(a/r*p.1+b/r*p.2)) * f (r*(b/r*p.1-a/r*p.2)) = _
    congr 2 <;> field_simp
  simp_rw [hx] at hmp
  rw [hmp, integral_prod_mul]
  exact mul_self_nonneg _

lemma pair_aux {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    M*|u-v| ≤ M*M-u*v := by
  obtain ⟨u1,u2⟩ := abs_le.mp hu
  obtain ⟨v1,v2⟩ := abs_le.mp hv
  rcases le_total v u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr u2) (show 0 ≤ M+v by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr v2) (show 0 ≤ M+u by linarith)]

/-- Uniform signed two-coordinate projection contraction. The constant is 1/2. -/
theorem pair_bound (a b : ℝ) {M : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ M) :
    |∫ p : Pt, weight p * f (a*p.1+b*p.2) ∂plane| ≤ M/2 := by
  let F : Pt → ℝ := fun p => f (a*p.1+b*p.2)
  let G : Pt → ℝ := fun p => f (b*p.1-a*p.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hw : Measurable weight := by have hsg := msg; unfold weight; fun_prop
  have bf : ∀ p, |F p| ≤ M := fun _ => hb _
  have bg : ∀ p, |G p| ≤ M := fun _ => hb _
  have bw : ∀ p, |weight p * F p| ≤ M := fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bd p)).trans (bf p)
  have bw' : ∀ p, |weight p * G p| ≤ M := fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bd p)).trans (bg p)
  have hi : Integrable (fun p => weight p * F p) plane := bounded_int (hw.mul hF) bw
  have hj : Integrable (fun p => weight p * G p) plane := bounded_int (hw.mul hG) bw'
  have hk : Integrable (fun p => F p * G p) plane := by
    apply bounded_int (hF.mul hG) (M := M*M)
    intro p; rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (bf p) (bg p) (abs_nonneg _) hM.le
  have hsw : ∀ p, F (turn p) = G p := by
    intro p; unfold F G turn; dsimp; congr 1; ring
  have hm := int_mp turn_preserves (f := fun p => weight p * F p) (hw.mul hF)
  simp_rw [weight_turn,hsw,neg_mul] at hm
  rw [integral_neg] at hm
  have hbnd : |∫ p, M * (weight p * F p - weight p * G p) ∂plane| ≤
      ∫ p, M*M - F p * G p ∂plane := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((integrable_const _).sub hk)
    apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hM, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (weight_bd p))
      hM.le).trans (pair_aux (bf p) (bg p))
  rw [integral_const_mul,integral_sub hi hj,integral_sub (integrable_const _) hk,
    integral_const, probReal_univ, one_smul, sub_eq_add_neg, hm, abs_mul,abs_of_pos hM] at hbnd
  have hn : 0 ≤ ∫ p, F p * G p ∂plane := perp_prod a b hf
  change |∫ p, weight p * F p ∂plane| ≤ M/2
  rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hbnd
  apply le_of_mul_le_mul_left _ hM
  linarith
end

/-! ## 7. Resampling two coordinates and treating zero signs -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev gauss (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => normal)
def reset (i j : ι) (z : (ι → ℝ) × Pt) : ι → ℝ :=
  fun k => if k=i then z.2.1 else if k=j then z.2.2 else z.1 k

lemma refresh {i j : ι} (h : i ≠ j) :
    MeasurePreserving (reset i j) ((gauss ι).prod plane) (gauss ι) := by
  have hm : Measurable (reset i j) := by
    apply measurable_pi_lambda
    intro k; unfold reset
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp [hi,hj,h.symm] <;> fun_prop
  refine ⟨hm, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t := fun k => if k = i ∨ k = j then (Set.univ : Set ℝ) else s k
  have he : (reset i j) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi t ×ˢ (s i ×ˢ s j) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_prod]
    constructor
    · intro hz
      refine ⟨?_, ?_, ?_⟩
      · intro k
        by_cases hi : k=i
        · simp [t, hi]
        by_cases hj : k=j
        · simp [t, hj]
        simpa [t,reset,hi,hj] using hz k
      · simpa [reset] using hz i
      · simpa [reset,h.symm] using hz j
    · rintro ⟨hz,hi,hj⟩ k
      by_cases hi' : k=i
      · subst k; simpa [reset] using hi
      by_cases hj' : k=j
      · subst k; simpa [reset,h.symm] using hj
      simpa [t,reset,hi',hj'] using hz k
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    Measure.prod_prod, Measure.pi_pi]
  have hj : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have hx : ∏ k ∈ (univ.erase i).erase j, normal (t k) =
      ∏ k ∈ (univ.erase i).erase j, normal (s k) := by
    apply prod_congr rfl; intro k hk
    obtain ⟨kj,ki⟩ := mem_erase.mp hk
    simp [t,kj,(mem_erase.mp ki).1]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj,
      ← mul_prod_erase univ (fun k => normal (s k)) (mem_univ i),
      ← mul_prod_erase _ (fun k => normal (s k)) hj, hx]
  have hlu : t i = Set.univ := by simp [t]
  have hru : t j = Set.univ := by simp [t]
  rw [hlu,hru,measure_univ,one_mul,one_mul]; ac_rfl

def signBit (x : ℝ) := pm (decide (x < 0))
lemma signBit_eq : ∀ᵐ x ∂normal, signBit x = sg x := by
  have h0 : normal {0} = 0 := (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero)
    (MeasureTheory.measure_singleton (0 : ℝ))
  have hn : ∀ᵐ x ∂normal, x ≠ 0 := by rw [ae_iff]; simpa using h0
  filter_upwards [hn] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [sg,signBit,h]
  · simp [sg,signBit,h,not_lt.mpr h.le]

lemma mbit : Measurable signBit := by
  have he : signBit = fun x : ℝ => if x<0 then (-1:ℝ) else 1 := by
    funext x; by_cases h : x < 0 <;> simp [signBit,h]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

def bitWeight (p : Pt) := signBit p.1 * signBit p.2
lemma pair_bit (a b : ℝ) {M : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ M) :
    |∫ p : Pt, bitWeight p * f (a*p.1+b*p.2) ∂plane| ≤ M/2 := by
  have h : (∫ p : Pt, bitWeight p * f (a*p.1+b*p.2) ∂plane) =
      (∫ p : Pt, weight p * f (a*p.1+b*p.2) ∂plane) := by
    apply integral_congr_ae
    have h1 : ∀ᵐ p ∂plane, signBit p.1 = sg p.1 :=
      Measure.quasiMeasurePreserving_fst.ae signBit_eq
    have h2 : ∀ᵐ p ∂plane, signBit p.2 = sg p.2 :=
      Measure.quasiMeasurePreserving_snd.ae signBit_eq
    filter_upwards [h1,h2] with p hp hq
    simp [bitWeight,weight,hp,hq]
  rw [h]; exact pair_bound a b hM hf hb
end

/-! ## 8. Iterating the two-coordinate contraction -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def test (s : Finset ι) (c : ι → ℝ) (f : ℝ → ℝ) (g : ι → ℝ) :=
  chi s (signVec g) * f (inner c g)

omit [Fintype ι] [DecidableEq ι] in
lemma mchi (s : Finset ι) : Measurable (fun g : ι → ℝ => chi s (signVec g)) :=
  s.measurable_prod (f := fun i (g : ι → ℝ) => signBit (g i)) (fun i _ => mbit.comp (measurable_pi_apply i))

omit [DecidableEq ι] in
lemma minner (c : ι → ℝ) : Measurable (inner c) := by
  unfold inner; fun_prop

omit [DecidableEq ι] in
lemma mtest (s : Finset ι) (c : ι → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (test s c f) := (mchi s).mul (hf.comp (minner c))

omit [DecidableEq ι] in
lemma btest (s : Finset ι) (c : ι → ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hb : ∀ t, |f t| ≤ M) (g : ι → ℝ) : |test s c f g| ≤ M := by
  simpa [test, abs_mul] using hb (inner c g)

def drop2 (i j : ι) (c : ι → ℝ) := fun k => if k=i ∨ k=j then (0:ℝ) else c k
def smoothPair (a b : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  ∫ p, bitWeight p * f (a*p.1+b*p.2 + z) ∂plane

lemma msmooth (a b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (smoothPair a b f) := by
  have hm : Measurable (fun x : ℝ × Pt => bitWeight x.2 *
      f (a*x.2.1+b*x.2.2+x.1)) := by have hbmeas := mbit; unfold bitWeight; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma inner_reset {i j : ι} (h : i ≠ j) (c x : ι → ℝ) (p : Pt) :
    inner c (reset i j (x,p)) = c i*p.1 + c j*p.2 + inner (drop2 i j c) x := by
  unfold inner
  have hi : i ∈ (univ : Finset ι) := mem_univ _
  have hj : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨h.symm,mem_univ j⟩
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj,
    ← add_sum_erase _ (fun k => drop2 i j c k * x k) hi,
    ← add_sum_erase _ (fun k => drop2 i j c k * x k) hj]
  have he : ∑ k ∈ (univ.erase i).erase j, c k * reset i j (x,p) k =
      ∑ k ∈ (univ.erase i).erase j, drop2 i j c k * x k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj,ki⟩ := mem_erase.mp hk
    simp [reset,drop2,kj,(mem_erase.mp ki).1]
  rw [he]; simp [reset,drop2,h.symm,add_assoc]

omit [Fintype ι] in
lemma chi_reset {i j : ι} (h : i ≠ j) {s : Finset ι} (hi : i ∈ s) (hj : j ∈ s)
    (x : ι → ℝ) (p : Pt) :
    chi s (signVec (reset i j (x,p))) =
    chi ((s.erase i).erase j) (signVec x) * bitWeight p := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨h.symm,hj⟩
  unfold chi
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hj']
  have he : ∏ k ∈ (s.erase i).erase j, pm (signVec (reset i j (x,p)) k) =
      ∏ k ∈ (s.erase i).erase j, pm (signVec x k) := by
    apply prod_congr rfl
    intro k hk
    obtain ⟨kj,ki⟩ := mem_erase.mp hk
    simp [reset,signVec,kj,(mem_erase.mp ki).1]
  rw [he]
  simp [reset,bitWeight,signBit,signVec,h.symm]
  ring

lemma reduce_pair {i j : ι} (h : i ≠ j) {s : Finset ι} (hi : i ∈ s) (hj : j ∈ s)
    (c : ι → ℝ) {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ M) :
    (∫ x, test s c f x ∂gauss ι) = ∫ x,
      test ((s.erase i).erase j) (drop2 i j c) (smoothPair (c i) (c j) f) x ∂gauss ι := by
  have hint : Integrable (fun z => test s c f (reset i j z)) ((gauss ι).prod plane) :=
    bounded_int ((mtest s c hf).comp (refresh h).measurable) (fun z => btest s c hb _)
  rw [← int_mp (refresh h) (mtest s c hf), integral_prod _ hint]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [test,chi_reset h hi hj,inner_reset h,mul_assoc,smoothPair,integral_const_mul]

theorem tensor (s : Finset ι) (c : ι → ℝ) {M : ℝ} (hp : 0 < M)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ M) :
    |∫ x, test s c f x ∂gauss ι| ≤ (6/5)*M*(7/8:ℝ)^s.card := by
  by_cases h : 1 < s.card
  · obtain ⟨i,hi,j,hj,hn⟩ := Finset.one_lt_card.mp h
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hn.symm,hj⟩
    have hc : ((s.erase i).erase j).card + 2 = s.card := by
      rw [card_erase_of_mem hj',card_erase_of_mem hi]; omega
    have hsm : ∀ z, |smoothPair (c i) (c j) f z| ≤ M/2 := by
      intro z
      exact pair_bit (c i) (c j) hp (f := fun t => f (t+z)) (by fun_prop) (fun t => hb _)
    rw [reduce_pair hn hi hj c hf hb]
    refine (tensor ((s.erase i).erase j) (drop2 i j c) (by positivity : 0 < M/2)
        (msmooth _ _ hf) hsm).trans ?_
    rw [← hc,pow_add]
    nlinarith [show 0 ≤ M * (7/8 : ℝ)^((s.erase i).erase j).card by positivity]
  · have hx : |∫ x, test s c f x ∂gauss ι| ≤ M := by
      have h1 := norm_integral_le_of_norm_le_const (μ := gauss ι) (f := test s c f)
        (C := M) (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact btest _ _ hb _)
      simpa [Real.norm_eq_abs] using h1
    apply hx.trans
    have hh : s.card = 0 ∨ s.card = 1 := by omega
    rcases hh with h0 | h0 <;> rw [h0] <;> norm_num <;> linarith
termination_by s.card
decreasing_by omega
end

/-! ## 9. The probability law, its marginal laws and its projections -/

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

lemma neg_preserving : MeasurePreserving (fun x : ℝ => -x) normal normal := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
  have h1 : (⟨(-1:ℝ)^2, sq_nonneg _⟩ : NNReal) = 1 := by ext; norm_num
  refine ⟨by fun_prop, ?_⟩
  simpa [h1] using h

def reflect (i : ι) (g : ι → ℝ) := fun j => if j = i then -g j else g j
lemma reflect_preserves (i : ι) : MeasurePreserving (reflect i) (gauss ι) (gauss ι) := by
  apply measurePreserving_pi (fun _ : ι => normal) (fun _ : ι => normal) (f := fun j x => if j = i then -x else x)
  intro j
  by_cases h : j = i
  · simpa [h] using neg_preserving
  · simpa [h] using! MeasurePreserving.id normal

lemma reflected {i : ι} :
    ∀ᵐ g ∂gauss ι, signVec (reflect i g) = flip i (signVec g) := by
  have h0 : normal {0} = 0 := (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero)
    (MeasureTheory.measure_singleton (0 : ℝ))
  have hn : ∀ᵐ g ∂gauss ι, g i ≠ 0 := by
    rw [ae_iff]
    simpa [Function.eval] using! Measure.pi_eval_preimage_null (fun _ : ι => normal) (i := i) h0
  filter_upwards [hn] with x hx
  funext j
  by_cases hj : j = i
  · subst j
    rcases lt_or_gt_of_ne hx with hh|hh
    · simp [signVec,reflect,flip,toggle,hh,not_lt.mpr hh.le]
    · simp [signVec,reflect,flip,toggle,hh,not_lt.mpr hh.le]
  · simp [signVec,reflect,flip,toggle,hj]

def rn (A : Checks ι ρ) (x : ι → ℝ) := density A (signVec x)
def law (A : Checks ι ρ) := (gauss ι).withDensity (fun x => ENNReal.ofReal (rn A x))

omit [DecidableEq ι] [DecidableEq ρ] in
lemma rn_nn (A : Checks ι ρ) (x : ι → ℝ) : 0 ≤ rn A x := by
  unfold rn density; split <;> positivity

omit [DecidableEq ι] in
lemma rn_meas (A : Checks ι ρ) : Measurable (rn A) := by
  unfold rn
  simp_rw [expansion]
  exact measurable_const.add ((active ρ).measurable_sum
    (f := fun s x => chi (word A s) (signVec x)) (fun s _ => mchi _))

omit [DecidableEq ι] in
lemma rn_int (A : Checks ι ρ) : Integrable (rn A) (gauss ι) := by
  apply bounded_int (rn_meas A) (M := (2:ℝ)^Fintype.card ρ)
  intro x
  rw [abs_of_nonneg (rn_nn A x)]
  unfold rn density; split <;> first | exact le_rfl | positivity

omit [DecidableEq ι] in
lemma change_law (A : Checks ι ρ) (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂law A) = ∫ x, rn A x * f x ∂gauss ι := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (rn_meas A).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (rn_nn A _), smul_eq_mul]

omit [DecidableEq ι] in
lemma int_expansion (A : Checks ι ρ) {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂law A) = (∫ x, f x ∂gauss ι) +
      ∑ s ∈ active ρ, ∫ x, chi (word A s) (signVec x) * f x ∂gauss ι := by
  have hi : ∀ s ∈ active ρ, Integrable (fun x => chi (word A s) (signVec x) * f x) (gauss ι) := by
    intro s _
    apply bounded_int ((mchi _).mul hf) (M := 1)
    intro x; simpa [abs_mul] using hb x
  rw [change_law]
  simp only [rn, expansion,add_mul,one_mul,Finset.sum_mul]
  rw [integral_add (bounded_int hf hb) (integrable_finsetSum _ hi),integral_finsetSum _ hi]

lemma invariant {A : Checks ι ρ} {k : ℕ} (hA : score A < (7/8:ℝ)^k)
    {J : Finset ι} (hj : J.card ≤ k) {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (he : ∀ i ∉ J, ∀ x, f (reflect i x) = f x) :
    (∫ x, f x ∂law A) = ∫ x, f x ∂gauss ι := by
  rw [int_expansion A hf hb,add_eq_left]
  apply sum_eq_zero
  intro s hs
  have hn : ¬ word A s ⊆ J := fun h =>
    (not_le_of_gt (large_word hA ((mem_active s).mp hs))) ((card_le_card h).trans hj)
  obtain ⟨i,hi,hij⟩ := not_subset.mp hn
  let F := fun x => chi (word A s) (signVec x) * f x
  have hm : Measurable F := (mchi _).mul hf
  have hfix := int_mp (reflect_preserves i) hm
  have hh : (∫ x, F (reflect i x) ∂gauss ι) = ∫ x, -F x ∂gauss ι := by
    apply integral_congr_ae
    filter_upwards [reflected (i := i)] with x hx
    simp only [F,hx,he i hij,chi_flip _ _ hi,neg_mul]
  rw [integral_neg,hfix] at hh
  change (∫ x, F x ∂gauss ι) = 0
  linarith

theorem probability {A : Checks ι ρ} {k : ℕ} (hA : score A < (7/8:ℝ)^k) :
    IsProbabilityMeasure (law A) := by
  have h := invariant hA (J := ∅) (by simp) (f := fun _ => 1) measurable_const
    (by simp) (by simp)
  rw [change_law, integral_const,probReal_univ,one_smul] at h
  simp only [mul_one] at h
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (rn_int A) (Eventually.of_forall (rn_nn A)),h,
    ENNReal.ofReal_one]

theorem exact_marginal {A : Checks ι ρ} {k : ℕ} (hA : score A < (7/8:ℝ)^k)
    {J : Finset ι} (hj : J.card ≤ k) :
    (law A).map (fun x (i : J) => x i) = (gauss ι).map (fun x (i : J) => x i) := by
  classical
  have := probability hA
  let r := fun (x : ι → ℝ) (i : J) => x i
  have hr : Measurable r := measurable_pi_lambda _ fun i => measurable_pi_apply _
  ext S hS
  rw [Measure.map_apply hr hS,Measure.map_apply hr hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (law A).real (r ⁻¹' S) = (gauss ι).real (r ⁻¹' S)
  rw [← integral_indicator_one (hr hS),← integral_indicator_one (hr hS)]
  apply invariant hA hj (f := (r ⁻¹' S).indicator (1 : (ι → ℝ) → ℝ)) ((measurable_const (a := (1:ℝ))).indicator (hr hS))
  · intro x; simp only [Set.indicator,Pi.one_apply]; split <;> norm_num
  · intro i hi x
    have eq : r (reflect i x) = r x := by
      funext j
      have hj' : j.val ≠ i := fun h => hi (h ▸ j.property)
      simp [r,reflect,hj']
    have hxy : reflect i x ∈ r ⁻¹' S ↔ x ∈ r ⁻¹' S := by
      change r (reflect i x) ∈ S ↔ r x ∈ S
      rw [eq]
    simp only [Set.indicator,Pi.one_apply]
    exact if_congr hxy rfl rfl

theorem proj_test (A : Checks ι ρ) (c : ι → ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ 1) :
    |(∫ x, f (inner c x) ∂law A) - ∫ x, f (inner c x) ∂gauss ι| ≤ (6/5) * score A := by
  rw [int_expansion A (f := fun x => f (inner c x)) (hf.comp (minner c)) (fun _ => hb _),add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [score,mul_sum]
  apply sum_le_sum
  intro s _
  simpa only [mul_one,test] using tensor (word A s) c zero_lt_one hf hb

theorem projection (A : Checks ι ρ) (c : ι → ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    |(law A).real (inner c ⁻¹' B) - (gauss ι).real (inner c ⁻¹' B)| ≤ (6/5) * score A := by
  rw [← integral_indicator_one ((minner c) hB), ← integral_indicator_one ((minner c) hB)]
  have hb : ∀ t : ℝ, |B.indicator (1 : ℝ → ℝ) t| ≤ 1 := by
    intro t; simp only [Set.indicator,Pi.one_apply]; split <;> norm_num
  simpa only [Set.indicator,Set.mem_preimage,Pi.one_apply] using!
    proj_test A c (measurable_const.indicator hB) hb
end

/-! ## 10. A second-moment bound under the product law -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma sample2 {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun x : ι → ℝ => (x i,x j)) (gauss ι) plane := by
  let e := fun x : ι → ℝ => (x i, x j)
  have he : Measurable e := by unfold e; fun_prop
  refine ⟨he, ?_⟩
  change (gauss ι).map e = _
  have heq : e ∘ reset i j = Prod.snd := by
    funext p; simp [e,reset,hij.symm]
  conv_lhs => rw [← (refresh hij).map_eq]
  rw [Measure.map_map he (refresh hij).measurable,heq]
  exact Measure.snd_prod

lemma sample1 (i : ι) :
    MeasurePreserving (fun x : ι → ℝ => x i) (gauss ι) normal := by
  refine ⟨measurable_pi_apply i,?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  change (gauss ι) (Function.eval i ⁻¹' S) = normal S
  rw [← Set.univ_pi_update_univ (α := fun _ : ι => ℝ) i S, Measure.pi_pi, ← mul_prod_erase _ _ (mem_univ i)]
  rw [Function.update_self]
  have he : ∏ j ∈ univ.erase i, normal (Function.update (fun _ : ι => Set.univ) i S j) = 1 := by
    apply prod_eq_one
    intro j hj
    simp [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,mul_one]

def sumObs (f : ℝ → ℝ) (x : ι → ℝ) := ∑ i, f (x i)

lemma square_total {f : ℝ → ℝ} (hf : Measurable f) (hf1 : Integrable f normal)
    (hf2 : Integrable (fun x => f x ^ 2) normal) (h0 : (∫ x, f x ∂normal) = 0)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    Integrable (fun x => sumObs f x ^ 2) (gauss ι) ∧
    (∫ x, sumObs f x ^ 2 ∂gauss ι) = (Fintype.card ι : ℝ)*(∫ y, f y ^ 2 ∂normal) := by
  let a := fun i j (x : ι → ℝ) => f (x i)*f (x j)
  have ha : ∀ i j, Integrable (a i j) (gauss ι) ∧
      (∫ x, a i j x ∂gauss ι) = if i=j then (∫ y, f y ^ 2 ∂normal) else 0 := by
    intro i j
    by_cases h : i=j
    · subst j
      have hsq : Measurable (fun x => f x ^ 2) := by fun_prop
      have hint := ((sample1 i).integrable_comp hsq.aestronglyMeasurable).mpr hf2
      have he := int_mp (sample1 i) hsq
      simp only [a,if_true,← sq]
      exact ⟨hint,he⟩
    · have hp : Measurable (fun p : Pt => f p.1 * f p.2) := by fun_prop
      have hint := ((sample2 h).integrable_comp hp.aestronglyMeasurable).mpr (hf1.mul_prod hf1)
      have he := int_mp (sample2 h) hp
      rw [integral_prod_mul,h0,zero_mul] at he
      rw [if_neg h]; exact ⟨hint,he⟩
  have hi : ∀ i ∈ (univ : Finset ι), Integrable (fun x => ∑ j, a i j x) (gauss ι) :=
    fun i _ => integrable_finsetSum _ (fun j _ => (ha i j).1)
  have he : ∀ x : ι → ℝ, sumObs f x ^ 2 = ∑ i, ∑ j, a i j x := by
    intro x; simp only [sumObs,sq,sum_mul,mul_sum,a]; rw [sum_comm]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  have hrow (i : ι) : (∫ x, ∑ j, a i j x ∂gauss ι) = (∫ y, f y ^ 2 ∂normal) := by
    rw [integral_finsetSum _ (fun j _ => (ha i j).1)]
    simp_rw [fun j => (ha i j).2]; simp
  simp [hrow]

def dev (f : ℝ → ℝ) (r : ℝ) (ι : Type) [Fintype ι] :=
  {x : ι → ℝ | r ≤ |sumObs f x|}
lemma cheb {f : ℝ → ℝ} (hf : Measurable f) (hf1 : Integrable f normal)
    (hf2 : Integrable (fun x => f x ^ 2) normal) (h0 : (∫ x, f x ∂normal) = 0)
    (ι : Type) [Fintype ι] [DecidableEq ι] {r : ℝ} (hr : 0 < r) :
    (gauss ι).real (dev f r ι) * r^2 ≤ (Fintype.card ι : ℝ)*(∫ y, f y ^ 2 ∂normal) := by
  have hm : MeasurableSet (dev f r ι) := by
    apply measurableSet_le measurable_const
    unfold sumObs; fun_prop
  obtain ⟨hi,he⟩ := square_total hf hf1 hf2 h0 ι
  rw [← he, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
  apply integral_mono ((integrable_const _).indicator hm) hi
  intro x
  by_cases h : x ∈ dev f r ι
  · rw [Set.indicator_of_mem h]
    simpa using pow_le_pow_left₀ hr.le (show r ≤ |sumObs f x| from h) 2
  · simp [Set.indicator,h,sq_nonneg]
end

/-! ## 11. Normal moments and the probability of small coordinates -/

section
def avg (f : ℝ → ℝ) := ∫ y, f y ∂normal
def cen (f : ℝ → ℝ) (y : ℝ) := f y - avg f
def V (f : ℝ → ℝ) := ∫ y, cen f y ^ 2 ∂normal
def sqr (x : ℝ) := x^2
def a0 : ℝ := 1/32768
def small : ℝ → ℝ := (Set.Ioo (-a0) a0).indicator 1

lemma int_power (k : ℕ) : Integrable (fun x => x^k) normal := by
  rw [normal,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := (k:ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  convert! hi.const_mul (Real.sqrt (2*Real.pi))⁻¹ using 1
  funext x
  simp only [toReal_gaussianPDF,gaussianPDFReal, Real.rpow_natCast,NNReal.coe_one,
    mul_one,sub_zero,smul_eq_mul]
  rw [show -(x^2)/2 = -(1/2)*x^2 by ring]
  ring

lemma sqr_mem : Integrable sqr normal ∧ Integrable (fun x => sqr x ^ 2) normal := by
  refine ⟨int_power 2, ?_⟩
  convert int_power 4 using 1; funext; unfold sqr; ring

lemma avg_pos : 0 < avg sqr := by
  have hs : Function.support sqr = ({0} : Set ℝ)ᶜ := by
    ext; simp [Function.mem_support,sqr]
  have h0 : normal {0} = 0 := (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero)
    (MeasureTheory.measure_singleton (0 : ℝ))
  unfold avg
  rw [integral_pos_iff_support_of_nonneg (f := sqr) (fun x => sq_nonneg x) sqr_mem.1, hs,
    measure_compl (measurableSet_singleton _) (measure_ne_top _ _),h0,measure_univ]
  simp

lemma msmall : Measurable small := measurable_one.indicator measurableSet_Ioo
lemma small_mem : Integrable small normal ∧ Integrable (fun x => small x ^ 2) normal := by
  have h : Integrable small normal := (integrable_const 1).indicator measurableSet_Ioo
  refine ⟨h,?_⟩
  convert h using 1
  funext x
  simp only [small, Set.indicator,Pi.one_apply]; split <;> norm_num

lemma small_avg : avg small ≤ 1/16384 := by
  unfold avg small
  rw [integral_indicator_one measurableSet_Ioo,Measure.real,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
       (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioo (-a0) a0) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  apply (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hi
    measurableSet_Ioo ?_).trans
  · rw [setIntegral_const,Real.volume_real_Ioo]; norm_num [a0]
  · intro y _
    simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
    apply mul_le_one₀ _ (Real.exp_pos _).le _
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
    · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])

lemma finite_var {f : ℝ → ℝ} (hf : Integrable f normal)
    (hf2 : Integrable (fun x => f x ^ 2) normal) :
    Integrable (fun x => cen f x ^ 2) normal := by
  convert! (hf2.sub (hf.const_mul (2*avg f))).add (integrable_const (avg f ^ 2)) using 1
  funext x; simp only [cen,Pi.add_apply,Pi.sub_apply]; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma deviation {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f normal ∧ Integrable (fun x => f x ^ 2) normal)
    {n : ℕ} (hn : 0 < n) (hd : Fintype.card ι = n)
    {t : ℝ} (ht : 0 < t) :
    (gauss ι).real (dev (cen f) (t*n) ι) ≤ (V f/t^2) / n := by
  have hc : (∫ x, cen f x ∂normal) = 0 := by
    unfold cen
    rw [integral_sub hi.1 (integrable_const _),integral_const,probReal_univ,
      one_smul]
    exact sub_self _
  have hi' : Integrable (cen f) normal := hi.1.sub (integrable_const _)
  have hb := cheb (f := cen f) (by unfold cen; fun_prop) hi' (finite_var hi.1 hi.2) hc ι
    (r := t*n) (by positivity)
  rw [hd] at hb
  change _ ≤ (V f/t^2)/n
  have hn' : 0 < (n : ℝ) := by positivity
  rw [le_div_iff₀ hn', le_div_iff₀ (sq_pos_of_pos ht)]
  apply le_of_mul_le_mul_right _ hn'
  unfold V; linarith
end

/-! ## 12. Gaussian sign cells and distance from the code -/

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

def half (b : Bool) := {x : ℝ | decide (x < 0) = b}
lemma half_meas (b : Bool) : MeasurableSet (half b) := by
  cases b
  · simpa [half,Set.Ici] using (measurableSet_Ici (a := (0:ℝ)))
  · simpa [half,Set.Iio] using (measurableSet_Iio (a := (0:ℝ)))

lemma half_prob (b : Bool) : normal.real (half b) = 1/2 := by
  have hint : (∫ x, sg x ∂normal) = 0 := by
    have h := int_mp neg_preserving msg
    simp_rw [sg_neg] at h
    rw [integral_neg] at h; linarith
  have he : (∫ x, signBit x ∂normal) = 0 := (integral_congr_ae signBit_eq).trans hint
  have hu : ∀ x, signBit x = 1 - 2 * (half true).indicator (1 : ℝ → ℝ) x := by
    intro x
    by_cases h : x < 0 <;> norm_num [signBit,half,Set.indicator,h]
  simp_rw [hu] at he
  have hi : Integrable ((half true).indicator (1 : ℝ → ℝ)) normal :=
    (integrable_const 1).indicator (half_meas true)
  rw [integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_indicator_one (half_meas true), integral_const, probReal_univ,
    one_smul] at he
  cases b
  · have heq : half false = (half true)ᶜ := by ext; simp [half]
    rw [heq,measureReal_compl (half_meas _),probReal_univ]
    linarith
  · linarith

omit [DecidableEq ι] in
lemma cell (y : Bits ι) :
    (gauss ι).real {x | signVec x = y} = (1/2:ℝ)^Fintype.card ι := by
  have he : {x | signVec x = y} = Set.univ.pi (fun i => half (y i)) := by
    ext x
    simp [signVec, funext_iff,half,Set.mem_pi]
  rw [he, Measure.real,Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ i, normal.real (half (y i))) = _
  simp [half_prob]

lemma few_near {A : Checks ι ρ} {k : ℕ} (ha : score A < (7/8:ℝ)^k)
    {n : ℕ} (hd : Fintype.card ι ≤ 4096*n) (hr : Fintype.card ρ = 32*n) :
    (gauss ι).real {x | signVec x ∈ near A (n+n)} ≤ (1/2:ℝ)^n := by
  have hs : {x | signVec x ∈ near A (n+n)} ⊆
      ⋃ y ∈ near A (n+n), {x | signVec x = y} := by
    intro x hx
    exact Set.mem_biUnion hx rfl
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp only [cell,sum_const,nsmul_eq_mul,one_div,inv_pow,← div_eq_mul_inv]
  have hn := near_bound A (n+n) (t := 1/1024) (by norm_num) (by norm_num)
  have hc := code_size ha
  rw [hr] at hc
  have hn' := hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+1/1024) hd) (Nat.cast_nonneg _))
  have hb : (1+1/1024:ℝ)^1024 ≤ 3 := by
    calc
      _ ≤ Real.exp (1/1024) ^ 1024 := by
        apply pow_le_pow_left₀ (by norm_num)
        simpa [add_comm] using Real.add_one_le_exp (1/1024)
      _ ≤ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
        have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 2) (by norm_num)
        norm_num [Finset.sum_range_succ] at h; linarith
  have hb4 : (1+1/1024:ℝ)^4096 ≤ 3^4 := by
    have h := pow_le_pow_left₀ (by positivity) hb 4
    rwa [← pow_mul] at h
  have hu : ((1+1/1024:ℝ)^4096)^n ≤ ((2:ℝ)⁻¹ * 2^32 * (1/1024)^2)^n :=
    pow_le_pow_left₀ (by positivity) (hb4.trans (by norm_num)) n
  rw [← pow_mul, mul_pow,mul_pow,← pow_mul,← pow_mul, two_mul] at hu
  rw [div_le_iff₀ (by positivity), ← hc]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (1/1024)^(n+n) by positivity)
  apply hn'.trans
  convert mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (code A).card) using 1
  simp only [one_div,inv_pow]; ac_rfl
end

/-! ## 13. The compact convex bodies and their Gaussian neighborhoods -/

section
def D0 := avg sqr
def frac := min (a0^2 / (4096*D0)) 1
def eps := frac * D0 / 8
def gap := (frac/8)^2 * D0
def radius2 (n : ℕ) := D0*n + frac * (D0*n)/4
def cost (f : ℝ → ℝ) (t : ℝ) := V f / t^2

lemma Dpos : 0 < D0 := avg_pos
lemma fpos : 0 < frac := by unfold frac a0; have := Dpos; positivity
lemma epos : 0 < eps := div_pos (mul_pos fpos Dpos) (by norm_num)
lemma gpos : 0 < gap := mul_pos (by have := fpos; positivity) Dpos
lemma fbd : frac * (4096*D0) ≤ a0^2 := (le_div_iff₀ (by have := Dpos; positivity)).mp (min_le_left _ _)
lemma ebd : eps ≤ D0 := by
  have h : frac ≤ 1 := min_le_right _ _
  unfold eps; nlinarith [Dpos]

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

omit [DecidableEq ι] in
lemma centered_sum (x : ι → ℝ) (f : ℝ → ℝ) :
    sumObs (cen f) x = sumObs f x - Fintype.card ι * avg f := by
  simp only [sumObs,cen,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]

omit [DecidableEq ι] in
lemma small_sum (x : ι → ℝ) : sumObs small x = ((tiny x a0).card:ℝ) := by
  unfold sumObs tiny
  rw [← Finset.sum_boole]
  apply sum_congr rfl; intro i _
  simp only [small, Set.indicator, Pi.one_apply,Set.mem_Ioo,abs_lt]

omit [DecidableEq ι] in
lemma typical {n : ℕ} (hd : Fintype.card ι = n)
    {x : ι → ℝ} (hx : x ∉ dev (cen sqr) (eps*n) ι) :
    D0*n - frac*(D0*n)/8 ≤ energy x ∧ energy x ≤ 2*(D0*n) ∧ energy x ≤ radius2 n := by
  have h := lt_of_not_ge (show ¬eps*(n:ℝ) ≤ |sumObs (cen sqr) x| from hx)
  rw [centered_sum,hd] at h
  change |energy x - (n:ℝ)*avg sqr| < eps*n at h
  have heq : (n:ℝ)*avg sqr = D0*n := by unfold D0; ring
  rw [heq] at h
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  have h3 := mul_le_mul_of_nonneg_right ebd (Nat.cast_nonneg n)
  have h4 := mul_nonneg epos.le (Nat.cast_nonneg (α := ℝ) n)
  unfold radius2
  unfold eps at h1 h2 h3 h4
  constructor
  · linarith
  constructor <;> linarith

omit [DecidableEq ι] in
lemma few_tiny {n : ℕ} (hn : 2048 ≤ n) (hd : Fintype.card ι = n)
    {x : ι → ℝ} (hx : x ∉ dev (cen small) ((1/8192)*n) ι) :
    (tiny x a0).card ≤ n/2048 := by
  have h := lt_of_not_ge (show ¬(1/8192:ℝ)*n ≤ |sumObs (cen small) x| from hx)
  rw [centered_sum,hd,small_sum] at h
  have hp := mul_le_mul_of_nonneg_left small_avg (Nat.cast_nonneg (α := ℝ) n)
  have hn' : (n:ℝ) ≤ 4096 * ((n/2048 : ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 4096 * (n/2048) by omega)
  have hc : ((tiny x a0).card:ℝ) ≤ ((n/2048 : ℕ):ℝ) :=  by
    linarith [(abs_lt.mp h).2, Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hc

def K (A : Checks ι ρ) (n : ℕ) := closure (body A (radius2 n))

omit [DecidableEq ρ] in
lemma Kcompact (A : Checks ι ρ) (n : ℕ) : IsCompact (K A n) := by
  apply (isCompact_closedBall (0 : ι → ℝ) (Real.sqrt (radius2 n))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  intro x hx
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact (single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hx.1

omit [DecidableEq ρ] in
lemma Kconvex (A : Checks ι ρ) (n : ℕ) : Convex ℝ (K A n) := (body_convex _ _).closure

def danger (C : Set (ι → ℝ)) (r : ℝ) := {x | ∃ y ∈ C, energy (x-y) < r}

lemma danger_bound {n : ℕ} (hn : 2048 ≤ n) (hd : Fintype.card ι = n)
    (hr : Fintype.card ρ = 32*(n/2048)) {A : Checks ι ρ} {k : ℕ} (ha : score A < (7/8:ℝ)^k) :
    (gauss ι).real (danger (K A n) (gap*n)) ≤
      cost sqr eps / n + cost small (1/8192) / n + (1/2:ℝ)^(n/2048) := by
  let E := dev (cen sqr) (eps*n) ι
  let T := dev (cen small) ((1/8192)*n) ι
  let N := {x | signVec x ∈ near A (n/2048+n/2048)}
  have hsub : danger (K A n) (gap*n) ⊆ E ∪ T ∪ N := by
    intro g hg
    by_contra h
    simp only [Set.mem_union,not_or] at h
    obtain ⟨⟨h1,h2⟩,h3⟩ := h
    obtain ⟨x,hx,hx'⟩ := hg
    obtain ⟨hl,hu,-⟩ := typical hd h1
    have hs : body A (radius2 n) ⊆ {y | gap*n ≤ energy (g-y)} := by
      intro y hy
      have hh : frac * (D0*n) ≤ ((n/2048 : ℕ):ℝ) * a0^2 := by
        have hdim : (n:ℝ) ≤ 4096 * ((n/2048 : ℕ):ℝ) := by
          exact_mod_cast (show n ≤ 4096 * (n/2048) by omega)
        linarith [mul_le_mul_of_nonneg_right fbd (Nat.cast_nonneg (α := ℝ) (n/2048:ℕ)),
          mul_le_mul_of_nonneg_left hdim (mul_pos fpos Dpos).le]
      have hz := separated (by norm_num [a0] : 0 ≤ a0)
        (show signVec g ∉ near A (n/2048+n/2048) from h3) (few_tiny hn hd h2) fpos hh hl hu hy
      change gap*n ≤ _
      unfold gap; linarith
    have hclosed : IsClosed {y | gap*n ≤ energy (g-y)} := by
      apply isClosed_le continuous_const
      unfold energy; fun_prop
    exact (not_lt_of_ge (show gap*n ≤ energy (g-x) from closure_minimal hs hclosed hx)) hx'
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_
    (few_near ha (by omega) hr)))
  exact (measureReal_union_le _ _).trans (add_le_add
    (deviation (f := sqr) (by unfold sqr; fun_prop) sqr_mem (by omega) hd epos)
    (deviation msmall small_mem (by omega) hd (by norm_num)))
end

/-! ## 14. The constructed law concentrates inside the bodies -/

section
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

lemma energy_preserved {A : Checks ι ρ} {k : ℕ} (ha : score A < (7/8:ℝ)^k)
    (r : ℝ) : (law A).real {x | r < energy x} = (gauss ι).real {x | r < energy x} := by
  have hm : MeasurableSet {x : ι → ℝ | r < energy x} := by
    apply measurableSet_lt measurable_const
    unfold energy; fun_prop
  rw [← integral_indicator_one hm, ← integral_indicator_one hm]
  apply invariant ha (J := ∅) (by simp) (f := {x : ι → ℝ | r < energy x}.indicator 1)
    (measurable_one.indicator hm)
  · intro x; simp only [Set.indicator,Pi.one_apply]; split <;> norm_num
  · intro i _ x
    have he : energy (reflect i x) = energy x := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=i <;> simp [reflect,h]
    simp only [Set.indicator, Pi.one_apply,Set.mem_ofPred_eq,he]

lemma inside {n : ℕ} (hn : 0 < n) (hd : Fintype.card ι = n)
    {A : Checks ι ρ} {k : ℕ} (ha : score A < (7/8:ℝ)^k) :
    1 - cost sqr eps / n ≤ (law A).real (K A n) := by
  have := probability ha
  let E := {x : ι → ℝ | radius2 n < energy x}
  have hm : MeasurableSet E := by
    apply measurableSet_lt measurable_const; unfold energy; fun_prop
  have hk := (Kcompact A n).isClosed.measurableSet
  have hsub : E ⊆ dev (cen sqr) (eps*n) ι := by
    intro x hx
    by_contra h
    exact (not_lt_of_ge (typical hd h).2.2) hx
  have hmono : (law A).real (K A n)ᶜ ≤ (law A).real E := by
    rw [← integral_indicator_one hk.compl, ← integral_indicator_one hm,change_law,change_law]
    have hi : ∀ S : Set (ι → ℝ), MeasurableSet S →
        Integrable (fun x => rn A x * S.indicator 1 x) (gauss ι) := by
      intro S hs
      apply bounded_int ((rn_meas A).mul (measurable_one.indicator hs)) (M := 2^Fintype.card ρ)
      intro x; simp only [Pi.mul_apply,Set.indicator, Pi.one_apply, rn,density]
      split_ifs <;> simp
    apply integral_mono (hi _ hk.compl) (hi _ hm)
    intro x
    dsimp only
    by_cases ho : ok A (signVec x)
    · by_cases hw : x ∈ E
      · rw [Set.indicator_of_mem hw]
        apply mul_le_mul_of_nonneg_left _ (rn_nn A x)
        simp only [Set.indicator,Pi.one_apply]; split <;> norm_num
      · have hx : x ∈ K A n := subset_closure (mem_body
          (le_of_not_gt (show ¬ radius2 n < energy x from hw)) ho)
        rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem (show x ∉ (K A n)ᶜ from fun h => h hx)]
    · simp [rn,density,ho]
  rw [measureReal_compl hk, probReal_univ, show (law A).real E =
      (gauss ι).real E from energy_preserved ha _] at hmono
  have hp := (measureReal_mono (μ := gauss ι) hsub).trans
    (deviation (f := sqr) (by unfold sqr; fun_prop) sqr_mem hn hd epos)
  unfold cost; linarith
end

/-! ## 15. All dimensions and the asymptotic limits -/

section
abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Rows (d : ℕ) := Fin (32*(d/2048))
abbrev Target (d : ℕ) := gauss (Fin d)
def err (d : ℕ) := (4/3:ℝ) * (49/50:ℝ)^d

lemma matrices (d : ℕ) :
    ∃ A : Checks (Fin d) (Rows d), score A < (7/8:ℝ)^(d/4) := by
  simpa using exists_code (ι := Fin d) (ρ := Rows d) (n := 32*(d/2048))
    (by rw [Fintype.card_fin]; omega) (Fintype.card_fin _)

def matrix (d : ℕ) := Classical.choose (matrices d)
lemma matrix_score (d : ℕ) : score (matrix d) < (7/8:ℝ)^(d/4) :=
  Classical.choose_spec (matrices d)

def Z (d : ℕ) := law (matrix d)
def C (d : ℕ) := K (matrix d) d
instance zprob (d : ℕ) : IsProbabilityMeasure (Z d) := probability (matrix_score d)

lemma joint_subvector (d : ℕ) (J : Finset (Fin d)) (hJ : J.card ≤ d/4) :
    (Z d).map (fun x (i : J) => x i) = (Target d).map (fun x (i : J) => x i) :=
  exact_marginal (matrix_score d) hJ

lemma error_bound (d : ℕ) : (6/5:ℝ)*score (matrix d) ≤ err d := by
  calc
    _ ≤ (6/5:ℝ)*(7/8:ℝ)^(d/4) :=
      mul_le_mul_of_nonneg_left (matrix_score d).le (by norm_num)
    _ ≤ ((4/3:ℝ)*(49/50:ℝ)^4)*((49/50:ℝ)^4)^(d/4) := by
      exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (by positivity)
    _ ≤ err d := by
      rw [mul_assoc, ← pow_mul, ← pow_add]
      unfold err
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)

lemma projected (d : ℕ) (c : Space d) (B : Set ℝ) (hB : MeasurableSet B) :
    |(Z d).real (inner c ⁻¹' B) - (Target d).real (inner c ⁻¹' B)| ≤ err d :=
  (projection (matrix d) c B hB).trans (error_bound d)

theorem superpolynomial (k : ℕ) :
    Tendsto (fun d : ℕ => (d:ℝ)^k * err d) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k (r := 49/50)
    (by norm_num) (by norm_num)).const_mul (4/3:ℝ)
  rw [mul_zero] at h
  convert h using 1
  funext d; unfold err; ring

theorem in_body : Tendsto (fun d => (Z d).real (C d)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (cost sqr eps))
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact inside hd (Fintype.card_fin d) (matrix_score d)
  · exact Eventually.of_forall fun d => measureReal_le_one

theorem away : Tendsto (fun d => (Target d).real (danger (C d) (gap*d))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun d : ℕ => d/2048) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (2048*n)] with d hd
    omega
  have hu := ((tendsto_natCast_atTop_atTop.const_div_atTop (cost sqr eps)).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (cost small (1/8192)))).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
        (by norm_num)).comp hdiv)
  rw [zero_add,zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop 2048] with d hd
    exact danger_bound hd (Fintype.card_fin d) (Fintype.card_fin _) (matrix_score d)

theorem outside : Tendsto (fun d => (Target d).real (C d)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds away
  · exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  · filter_upwards [eventually_gt_atTop 0] with d hd
    refine measureReal_mono ?_
    intro x hx
    refine ⟨x,hx,?_⟩
    simpa [energy] using mul_pos gpos (Nat.cast_pos (α := ℝ) |>.mpr hd)

/-- The growing-dimensional counterexample. Energy is squared Euclidean norm.
The target law is the product of d independent standard normal measures. -/
theorem main :
    ∃ (μ : ∀ d, Measure (Space d)) (L : ∀ d, Set (Space d)) (b : ℝ),
    0 < b ∧
    (∀ d, IsProbabilityMeasure (μ d)) ∧
    (∀ d, IsCompact (L d) ∧ Convex ℝ (L d)) ∧
    (∀ d (J : Finset (Fin d)), J.card ≤ d/4 →
      (μ d).map (fun x (i : J) => x i) = (Target d).map (fun x (i : J) => x i)) ∧
    (∀ d (c : Space d) (B : Set ℝ), MeasurableSet B →
      |(μ d).real (inner c ⁻¹' B) - (Target d).real (inner c ⁻¹' B)| ≤
        (4/3:ℝ) * (49/50:ℝ)^d) ∧
    (∀ k : ℕ, Tendsto (fun d : ℕ => (d:ℝ)^k * ((4/3:ℝ)*(49/50:ℝ)^d)) atTop (𝓝 0)) ∧
    Tendsto (fun d => (μ d).real (L d)) atTop (𝓝 1) ∧
    Tendsto (fun d => (Target d).real (L d)) atTop (𝓝 0) ∧
    Tendsto (fun d => (Target d).real {g | ∃ x ∈ L d, energy (g-x) < b*d}) atTop (𝓝 0) :=
  ⟨Z,C,gap,gpos,zprob,fun d => ⟨Kcompact (matrix d) d, Kconvex (matrix d) d⟩,joint_subvector,
    projected,superpolynomial,in_body,outside,away⟩
end

/-! ## 16. Identifying every projected Gaussian by its characteristic function -/

section
def varianceParam {d : ℕ} (c : Space d) : NNReal :=
  ⟨energy c, sum_nonneg fun _ _ => sq_nonneg _⟩

lemma prod_integral {d : ℕ} (f : Fin d → ℝ → ℂ) :
    (∫ g, ∏ i, f i (g i) ∂Target d) = ∏ i, ∫ x, f i x ∂normal := by
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d => normal) f

theorem gaussian_projection {d : ℕ} (c : Space d) :
    (Target d).map (inner c) = gaussianReal 0 (varianceParam c) := by
  apply Measure.ext_of_charFun
  funext t
  let F : ℝ → ℂ := fun x => Complex.exp (t * (x:ℂ) * Complex.I)
  let f := fun i (x : ℝ) => Complex.exp (((t * c i : ℝ):ℂ) * x * Complex.I)
  have hm : Measurable F := by unfold F; fun_prop
  have he : ∀ x : Space d, F (inner c x) = ∏ i, f i (x i) := by
    intro x
    unfold f F inner
    rw [← Complex.exp_sum, Complex.ofReal_sum,Finset.mul_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    simp only [Complex.ofReal_mul]; ring
  have hp : ∀ i, (∫ x, f i x ∂normal) =
      Complex.exp (- ((c i : ℂ)^2 * (t : ℂ)^2)/2) := by
    intro i
    unfold f
    rw [← charFun_apply_real, normal, charFun_gaussianReal]
    simp only [Complex.ofReal_zero,Complex.ofReal_mul,NNReal.coe_one,Complex.ofReal_one]
    congr 1; ring
  rw [charFun_apply_real, charFun_gaussianReal]
  change (∫ x, F x ∂(Target d).map (inner c)) = _
  rw [integral_map (minner c).aemeasurable hm.aestronglyMeasurable]
  simp_rw [he]
  rw [prod_integral]
  simp_rw [hp]
  rw [← Complex.exp_sum]
  have hv : ((varianceParam c : NNReal):ℝ) = energy c := rfl
  simp only [hv,energy, Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
    Complex.ofReal_sum,Complex.ofReal_pow, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_neg_distrib,neg_div]

theorem scalar_bound (d : ℕ) (c : Space d) (B : Set ℝ) (hB : MeasurableSet B) :
    |(Z d).real (inner c ⁻¹' B) - (gaussianReal 0 (varianceParam c)).real B| ≤ err d := by
  rw [← gaussian_projection c,Measure.real,Measure.real,Measure.map_apply (minner c) hB]
  exact projected d c B hB
end

/-! ## 17. Mean zero and identity covariance -/

section
lemma standard_moments : (∫ x, x ∂normal) = 0 ∧ (∫ x, x^2 ∂normal) = 1 := by
  refine ⟨integral_id_gaussianReal, ?_⟩
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

lemma two_coords {d : ℕ} (hd : 8 ≤ d) (i j : Fin d) (f : Pt → ℝ) (hf : Measurable f) :
    (∫ x, f (x i, x j) ∂Z d) = ∫ x, f (x i, x j) ∂Target d := by
  let J : Finset (Fin d) := {i,j}
  have hj : J.card ≤ d/4 := by
    have h := Finset.card_insert_le i ({j} : Finset (Fin d))
    have hj' : J.card ≤ 2 := by simpa [J] using h
    omega
  let r := fun (x : Space d) (k : J) => x k
  let g := fun x : (J → ℝ) => f (x ⟨i,by simp [J]⟩,x ⟨j,by simp [J]⟩)
  have hr : Measurable r := measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hg : Measurable g := by unfold g; fun_prop
  have h := congrArg (fun ν => ∫ x, g x ∂ν) (joint_subvector d J hj)
  change (∫ x, g x ∂(Z d).map r) = ∫ x, g x ∂(Target d).map r at h
  rw [integral_map hr.aemeasurable hg.aestronglyMeasurable,
      integral_map hr.aemeasurable hg.aestronglyMeasurable] at h
  exact h

theorem isotropy (d : ℕ) (hd : 8 ≤ d) :
    (∀ i, (∫ x, x i ∂Z d) = 0) ∧
    (∀ i j, (∫ x, x i * x j ∂Z d) = if i=j then 1 else 0) := by
  constructor
  · intro i
    exact (two_coords hd i i Prod.fst measurable_fst).trans
      ((int_mp (sample1 i) measurable_id).trans standard_moments.1)
  · intro i j
    refine (two_coords hd i j (fun p => p.1*p.2) (by fun_prop)).trans ?_
    by_cases hij : i=j
    · subst j
      simp only [if_true,← sq]
      exact (int_mp (sample1 i) (f := fun x => x^2) (by fun_prop)).trans standard_moments.2
    · have he := int_mp (sample2 hij) (f := fun p => p.1*p.2) (by fun_prop)
      rw [integral_prod_mul (fun x => x) (fun y => y),standard_moments.1,zero_mul] at he
      rw [if_neg hij]
      exact he
end

/-! ## 18. Expected Euclidean cost of every coupling -/

section
lemma danger_open {d : ℕ} (S : Set (Space d)) (t : ℝ) : IsOpen (danger S t) := by
  have he : danger S t = ⋃ x ∈ S, {y | energy (y-x) < t} := by
    ext; simp [danger]
  rw [he]; apply isOpen_iUnion; intro x; apply isOpen_iUnion; intro _
  apply isOpen_lt _ continuous_const
  unfold energy; fun_prop

lemma finite_energy (d : ℕ) : Integrable energy (Target d) ∧ Integrable energy (Z d) := by
  have h : Integrable energy (Target d) := by
    apply integrable_finsetSum
    intro i _
    exact ((sample1 i).integrable_comp (g := sqr) (by unfold sqr; fun_prop)).mpr sqr_mem.1
  refine ⟨h,?_⟩
  unfold Z law
  rw [integrable_withDensity_iff_integrable_smul' (rn_meas _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (rn_nn _ _),smul_eq_mul]
  apply h.bdd_mul (c := (2:ℝ)^Fintype.card (Rows d)) (rn_meas _).aestronglyMeasurable
  apply Eventually.of_forall
  intro x; rw [Real.norm_eq_abs,abs_of_nonneg (rn_nn _ _)]
  unfold rn density; split <;> first | exact le_rfl | positivity

def price {d : ℕ} (p : Space d × Space d) := Real.sqrt (energy (p.2-p.1))

lemma finite_price {d : ℕ} {π : Measure (Space d × Space d)} [IsProbabilityMeasure π]
    (hx : MeasurePreserving Prod.fst π (Z d)) (hy : MeasurePreserving Prod.snd π (Target d)) :
    Integrable price π := by
  have hm : Measurable (energy (ι := Fin d)) := by unfold energy; fun_prop
  have ha := (hx.integrable_comp hm.aestronglyMeasurable).mpr (finite_energy d).2
  have hb := (hy.integrable_comp hm.aestronglyMeasurable).mpr (finite_energy d).1
  apply ((integrable_const 1).add ((ha.add hb).const_mul 2)).mono'
  · apply Measurable.aestronglyMeasurable; unfold price; exact Real.continuous_sqrt.measurable.comp (hm.comp (measurable_snd.sub measurable_fst))
  apply Eventually.of_forall
  intro p
  simp only [Real.norm_eq_abs,price,abs_of_nonneg (Real.sqrt_nonneg _),Function.comp_apply,
    Pi.add_apply]
  have hh : energy (p.2-p.1) ≤ 2*(energy p.1 + energy p.2) := by
    unfold energy
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (p.1 i+p.2 i)]
  have hnn : 0 ≤ energy (p.2-p.1) := sum_nonneg fun i _ => sq_nonneg _
  nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (energy (p.2-p.1))-1)]

/-- A single lower bound valid for every coupling, hence for the Wasserstein infimum. -/
theorem transport :
    ∀ᶠ d : ℕ in atTop, ∀ (π : Measure (Space d × Space d)), IsProbabilityMeasure π →
    π.map Prod.fst = Z d → π.map Prod.snd = Target d →
    Real.sqrt gap / 2 * Real.sqrt d ≤ ∫ p, price p ∂π := by
  filter_upwards [in_body.eventually (lt_mem_nhds (by norm_num : (3/4:ℝ)<1)),
    away.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with d hd he
  intro π hπ h1 h2
  have hx : MeasurePreserving Prod.fst π (Z d) := ⟨measurable_fst,h1⟩
  have hy : MeasurePreserving Prod.snd π (Target d) := ⟨measurable_snd,h2⟩
  let S : Set (Space d × Space d) := Prod.fst ⁻¹' C d
  let T : Set (Space d × Space d) := Prod.snd ⁻¹' danger (C d) (gap*d)
  have hc : MeasurableSet (C d) := (Kcompact _ _).isClosed.measurableSet
  have ho := (danger_open (C d) (gap*d)).measurableSet
  have hs : MeasurableSet S := measurable_fst hc
  have ht : MeasurableSet T := measurable_snd ho
  have hs' : (3/4:ℝ) < π.real S := (show (3/4:ℝ)< (Z d).real (C d) from hd).trans_eq
    (hx.measureReal_preimage hc.nullMeasurableSet).symm
  have ht' : π.real T < 1/4 := (hy.measureReal_preimage ho.nullMeasurableSet).trans_lt he
  have hp : 1/2 ≤ π.real (S \ T) := by
    have h := measureReal_inter_add_sdiff (μ := π) (s := S) ht
    have hu : π.real (S ∩ T) ≤ π.real T := measureReal_mono Set.inter_subset_right
    linarith
  calc
    _ = (1/2:ℝ) * Real.sqrt (gap*d) := by rw [Real.sqrt_mul gpos.le]; ring
    _ ≤ π.real (S \ T) * Real.sqrt (gap*d) := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [← smul_eq_mul,← setIntegral_const,← integral_indicator (hs.diff ht)]
      apply integral_mono ((integrable_const _).indicator (hs.diff ht)) (finite_price hx hy)
      intro p
      by_cases h : p ∈ S \ T
      · rw [Set.indicator_of_mem h]
        apply Real.sqrt_le_sqrt
        exact le_of_not_gt fun hlt => h.2 ⟨p.1,h.1,hlt⟩
      · rw [Set.indicator_of_notMem h]
        exact Real.sqrt_nonneg _
end

/-! ## 19. The combined statement and explicit negation of the convex-set implication -/

section
lemma rapid (A : ℝ) : Tendsto (fun d : ℕ => (d:ℝ)^A * err d) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (superpolynomial ⌈A⌉₊)
  · filter_upwards with d
    unfold err; positivity
  · filter_upwards [eventually_ge_atTop 1] with d hd
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ err d by unfold err; positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (Nat.le_ceil _)

/-- Full statement in growing dimension. The error bound is uniform over all Borel
sets in the scalar observation and all coefficient vectors, including the zero vector.
The last assertion is a uniform lower bound before taking the infimum over couplings. -/
theorem verified :
    ∃ (μ : ∀ d, Measure (Space d)) (L : ∀ d, Set (Space d)) (b : ℝ),
    0 < b ∧
    (∀ d, IsProbabilityMeasure (μ d)) ∧
    (∀ d, IsCompact (L d) ∧ Convex ℝ (L d)) ∧
    (∀ d, 8 ≤ d →
      (∀ i, (∫ x, x i ∂μ d) = 0) ∧
      (∀ i j, (∫ x, x i * x j ∂μ d) = if i=j then 1 else 0)) ∧
    (∀ d (J : Finset (Fin d)), J.card ≤ d/4 →
      (μ d).map (fun x (i : J) => x i) = (Target d).map (fun x (i : J) => x i)) ∧
    (∀ d (c : Space d) (B : Set ℝ), MeasurableSet B →
      |(μ d).real (inner c ⁻¹' B) - (gaussianReal 0 (varianceParam c)).real B| ≤ err d) ∧
    (∀ A : ℝ, Tendsto (fun d : ℕ => (d:ℝ)^A * err d) atTop (𝓝 0)) ∧
    Tendsto (fun d => (μ d).real (L d)) atTop (𝓝 1) ∧
    Tendsto (fun d => (Target d).real (L d)) atTop (𝓝 0) ∧
    Tendsto (fun d => (Target d).real {g | ∃ x ∈ L d, energy (g-x) < b*d}) atTop (𝓝 0) ∧
    (∀ᶠ d : ℕ in atTop, ∀ (π : Measure (Space d × Space d)), IsProbabilityMeasure π →
      π.map Prod.fst = μ d → π.map Prod.snd = Target d →
      Real.sqrt b / 2 * Real.sqrt d ≤ ∫ p, price p ∂π) :=
  ⟨Z,C,gap,gpos,zprob,fun d => ⟨Kcompact (matrix d) d, Kconvex (matrix d) d⟩,
    isotropy,joint_subvector,scalar_bound,rapid,in_body,outside,away,transport⟩

/-- Direct negative answer to the convex-set interpretation of the question. -/
theorem no_convex_CLT :
    ¬ (∀ μ : ∀ d, Measure (Space d),
      (∀ d, IsProbabilityMeasure (μ d)) →
      (∀ d, 8 ≤ d →
        (∀ i, (∫ x, x i ∂μ d) = 0) ∧
        (∀ i j, (∫ x, x i * x j ∂μ d) = if i=j then 1 else 0)) →
      (∀ A : ℝ, 0 < A → ∀ᶠ d : ℕ in atTop, ∀ (c : Space d) (t : ℝ),
        (d:ℝ)^A * |(μ d).real (inner c ⁻¹' Set.Iic t) -
          (gaussianReal 0 (varianceParam c)).real (Set.Iic t)| ≤ 1) →
      ∀ L : ∀ d, Set (Space d), (∀ d, IsCompact (L d) ∧ Convex ℝ (L d)) →
      Tendsto (fun d => (μ d).real (L d) - (Target d).real (L d)) atTop (𝓝 0)) := by
  intro h
  have disc : ∀ A : ℝ, 0 < A → ∀ᶠ d : ℕ in atTop, ∀ (c : Space d) (t : ℝ),
        (d:ℝ)^A * |(Z d).real (inner c ⁻¹' Set.Iic t) -
          (gaussianReal 0 (varianceParam c)).real (Set.Iic t)| ≤ 1 := by
    intro A _
    filter_upwards [(rapid A).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with d hd
    intro c t
    exact (mul_le_mul_of_nonneg_left (scalar_bound d c _ measurableSet_Iic) (by positivity :
      0 ≤ (d:ℝ)^A)).trans (le_of_lt hd)
  have hh := h Z zprob isotropy disc C (fun d => ⟨Kcompact _ _, Kconvex _ _⟩)
  have bad := tendsto_nhds_unique (in_body.sub outside) hh
  norm_num at bad
end

end MO483855
end

/-! ## 20. Specialize the full covariance formulation to the counterexample.
In the first seven dimensions use the Gaussian itself. -/
namespace MO483855
open OMA.S_mo_483855 MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

def rowsLaw (d : ℕ) : Measure (Space d) := if 8 ≤ d then Z d else Target d

lemma allMoments (d : ℕ) :
    (∀ i, (∫ x, x i ∂rowsLaw d) = 0) ∧
    (∀ i j, second (rowsLaw d) i j = if i=j then 1 else 0) := by
  unfold rowsLaw
  split
  · exact isotropy d ‹8 ≤ d›
  · constructor
    · intro i
      exact (int_mp (sample1 i) measurable_id).trans standard_moments.1
    · intro i j
      unfold second
      by_cases hij : i=j
      · subst j
        simp only [if_true,← sq]
        exact (int_mp (sample1 i) (f := fun x => x^2) (by fun_prop)).trans standard_moments.2
      · have he := int_mp (sample2 hij) (f := fun p => p.1*p.2) (by fun_prop)
        rw [integral_prod_mul (fun x => x) (fun y => y),standard_moments.1,zero_mul] at he
        rw [if_neg hij]
        exact he

lemma fitsRow (d : ℕ) : IsProbabilityMeasure (rowsLaw d) ∧ IsProbabilityMeasure (Target d) ∧
    unitRow (rowsLaw d) ∧ matchingGaussian (rowsLaw d) (Target d) := by
  obtain ⟨hmean, hcov⟩ := allMoments d
  refine ⟨?_,inferInstance,?_,?_⟩
  · unfold rowsLaw
    split <;> infer_instance
  · intro i
    have hii : second (rowsLaw d) i i = 1 := by rw [hcov,if_pos rfl]
    refine ⟨(memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr ?_,
      hmean i,hii⟩
    by_contra bad
    unfold second at hii
    simp_rw [← sq] at hii
    exact zero_ne_one ((integral_undef bad).symm.trans hii)
  · intro c
    change (Target d).map (inner c) = _
    rw [gaussian_projection]
    congr 1
    apply NNReal.eq
    change energy c = _
    simp only [hcov, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, energy, sq]
    rw [Real.coe_toNNReal]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma fitsDirections (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, 0 < d → ∀ (c : Row d) (t : ℝ),
      (d : ℝ)^A * cdfError (rowsLaw d) (Target d) c t ≤ B := by
  obtain ⟨B,hB⟩ := (rapid A).bddAbove_range
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro d _ c t
  have he : cdfError (rowsLaw d) (Target d) c t ≤ err d := by
    unfold cdfError rowsLaw
    split
    · exact projected d c _ measurableSet_Iic
    · rw [sub_self,abs_zero]
      unfold err
      positivity
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
    ((hB (Set.mem_range_self d)).trans (le_max_right _ _))

end
end MO483855

open MO483855 MeasureTheory Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483855.main) := by
  intro claim
  have hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ i j : Fin d, i ≠ j →
      |OMA.S_mo_483855.second (rowsLaw d) i j| ≤ ε := by
    intro ε hε
    filter_upwards with d i j hne
    rw [(allMoments d).2,if_neg hne,abs_zero]; exact hε.le
  obtain ⟨r,hr,hbound⟩ := claim rowsLaw Target (fun d _ => fitsRow d) hc
    (fun A _ => fitsDirections A)
  have ht : Tendsto (fun d => (Z d).real (C d) - (Target d).real (C d)) atTop (𝓝 1) := by
    simpa only [sub_zero] using in_body.sub outside
  have hle : (1:ℝ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto ht hr
    filter_upwards [eventually_ge_atTop 8] with d hd
    have h := hbound d (by omega) (C d) (Kcompact _ _).isClosed.measurableSet (Kconvex _ _)
    rw [rowsLaw,if_pos hd] at h
    exact (le_abs_self _).trans h
  exact one_pos.not_ge hle
